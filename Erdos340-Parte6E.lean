import Mathlib

/-!
# Singer Difference Sets: Causal Greedy Tail, Post-Singer Desert, and Perforated Singer (Part 6E)

Self-contained formalization with zero `sorry`s:
- `IsSingerDiffSet`: abstract modular Singer difference set in `[0, N)`, witnessed on
  `{0, 1, 3, 9} mod 13` by `decide`.
- `singer_isSidonSet`: every Singer difference set is a Sidon set in `ℕ`.
- `card_repSet` / `card_filter_s3_le_two` / `singer_sum_identity` / `singer_sum_s3_le`:
  the exact 10-line combinatorial identity governing modular representations `s₁ + s₂ ≡ x + s₃ (mod N)`.
- `singer_causal_tail_bound` / `singer_causal_blocks` (Theorem A):
  exact causal obstruction count in `[0, x)` with `m₊` cancellation.
- `singer_post_desert_bound` / `singer_post_blocks` / `singer_shift_valid` /
  `singer_shift_blocks_other` (Theorem B):
  post-Singer blocking of `N + t`, forced validity of `N + s₀`, and immediate blocking of `N + s`.
- `perforated_singer_isSidonSet`: exact Sidon preservation for the Perforated Singer construction.
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- A finite subset `S ⊆ [0, N)` is a modular Singer difference set if all nonzero
modular differences are covered and modular pairwise sums are unique up to permutation. -/
structure IsSingerDiffSet (S : Finset ℕ) (N : ℕ) : Prop where
  sub_range : ∀ s ∈ S, s < N
  mod_sidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (a + d) % N = (c + b) % N → (a = b ∧ c = d) ∨ (a = c ∧ b = d)
  complete : ∀ r ∈ Ico 1 N, ∃ a ∈ S, ∃ b ∈ S, (b + r) % N = a

/-- Non-vacuity smoke test: `{0, 1, 3, 9}` is a Singer difference set mod `13` (`q = 3`). -/
example : IsSingerDiffSet ({0, 1, 3, 9} : Finset ℕ) 13 :=
  ⟨by decide, by decide, by decide⟩

/-- Any natural number `< 2 * N` has remainder either `u` or `u - N` modulo `N`. -/
lemma mod_eq_self_or_sub {N u : ℕ} (hu : u < 2 * N) :
    u % N = u ∨ (N ≤ u ∧ u % N = u - N) := by
  by_cases hlt : u < N
  · left; exact Nat.mod_eq_of_lt hlt
  · right
    refine ⟨by omega, ?_⟩
    calc u % N = ((u - N) + N) % N := by congr 1; omega
      _ = (u - N) % N := Nat.add_mod_right (u - N) N
      _ = u - N := Nat.mod_eq_of_lt (by omega)

/-- Version-proof modular trichotomy for sums `< 2 * N`. -/
lemma trichotomy_of_mod_eq {N u v : ℕ} (hu : u < 2 * N) (hv : v < 2 * N)
    (h : u % N = v % N) : u + N = v ∨ u = v ∨ u = v + N := by
  rcases mod_eq_self_or_sub hu with hu1 | ⟨hu_ge, hu2⟩
  · rcases mod_eq_self_or_sub hv with hv1 | ⟨hv_ge, hv2⟩
    · rw [hu1, hv1] at h; omega
    · rw [hu1, hv2] at h; omega
  · rcases mod_eq_self_or_sub hv with hv1 | ⟨hv_ge, hv2⟩
    · rw [hu2, hv1] at h; omega
    · rw [hu2, hv2] at h; omega

/-- Version-proof left cancellation modulo `N`. -/
lemma mod_add_cancel_left {N a b c : ℕ} (hN : 0 < N)
    (h : (a + b) % N = (a + c) % N) : b % N = c % N := by
  have ha : a % N < N := Nat.mod_lt a hN
  have hb : b % N < N := Nat.mod_lt b hN
  have hc : c % N < N := Nat.mod_lt c hN
  have hmod : (a % N + b % N) % N = (a % N + c % N) % N := by
    rw [← Nat.add_mod, h, Nat.add_mod]
  rcases trichotomy_of_mod_eq (by omega) (by omega) hmod with h1 | h2 | h3 <;> omega

/-- Every Singer difference set is a Sidon set in `ℕ`. -/
theorem singer_isSidonSet {S : Finset ℕ} {N : ℕ} (hS : IsSingerDiffSet S N) :
    IsSidonSet (S : Set ℕ) := by
  intro x hx y hy z hz w hw hxy hzw hsum
  have hx' : x ∈ S := Finset.mem_coe.mp hx
  have hy' : y ∈ S := Finset.mem_coe.mp hy
  have hz' : z ∈ S := Finset.mem_coe.mp hz
  have hw' : w ∈ S := Finset.mem_coe.mp hw
  have hmod : (x + y) % N = (z + w) % N := congrArg (· % N) hsum
  rcases hS.mod_sidon x hx' w hw' z hz' y hy' hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · exact ⟨h1, h2.symm⟩

/-- Modular representation triples `ℛ(x) = {(s₁, s₂, s₃) ∈ S³ : s₁ + s₂ ≡ x + s₃ (mod N)}`. -/
def repSet (S : Finset ℕ) (N x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ (S ×ˢ S)).filter (fun t => (t.1 + t.2.1) % N = (x + t.2.2) % N)

def repMinus (S : Finset ℕ) (N x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (repSet S N x).filter (fun t => t.1 + t.2.1 + N = x + t.2.2)

def repZero (S : Finset ℕ) (N x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (repSet S N x).filter (fun t => t.1 + t.2.1 = x + t.2.2)

def repPlus (S : Finset ℕ) (N x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (repSet S N x).filter (fun t => t.1 + t.2.1 = x + t.2.2 + N)

def causalRep (S : Finset ℕ) (N x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (repZero S N x).filter (fun t => t.1 < x ∧ t.2.1 < x ∧ t.2.2 < x)

/-- Swapping the first two coordinates of a representation triple. -/
def swap12 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.1, t.1, t.2.2)

lemma swap12_inj : Function.Injective swap12 := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [swap12, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

lemma image_swap12_repSet (S : Finset ℕ) (N x : ℕ) :
    (repSet S N x).image swap12 = repSet S N x := by
  ext ⟨a, b, c⟩
  simp only [mem_image, repSet, swap12, mem_filter, mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', b', c'⟩, ⟨⟨ha', hb', hc'⟩, heq⟩, rfl, rfl, rfl⟩
    exact ⟨⟨hb', ha', hc'⟩, by rwa [add_comm]⟩
  · rintro ⟨⟨ha, hb, hc⟩, heq⟩
    exact ⟨(b, a, c), ⟨⟨hb, ha, hc⟩, by rwa [add_comm]⟩, rfl, rfl, rfl⟩

/-- The projection `(s₁, s₂, s₃) ↦ s₁` is injective on `ℛ(x)` for `x ∈ [0, N) \ S`. -/
lemma repSet_fst_injOn {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    Set.InjOn Prod.fst (repSet S N x : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨s₁, s₂, s₃⟩ h1 ⟨s₁', s₂', s₃'⟩ h2 heq
  dsimp only at heq
  subst heq
  simp only [Finset.mem_coe, repSet, mem_filter, mem_product] at h1 h2
  rcases h1 with ⟨⟨hs₁, hs₂, hs₃⟩, h1eq⟩
  rcases h2 with ⟨⟨_, hs₂', hs₃'⟩, h2eq⟩
  have hN : 0 < N := by omega
  have hsum : ((s₁ + x) + (s₂ + s₃')) % N = ((s₁ + x) + (s₂' + s₃)) % N := by
    have hL : (s₁ + x) + (s₂ + s₃') = (s₁ + s₂) + (x + s₃') := by omega
    have hR : (s₁ + x) + (s₂' + s₃) = (x + s₃) + (s₁ + s₂') := by omega
    rw [hL, hR, Nat.add_mod (s₁ + s₂), h1eq, ← h2eq, ← Nat.add_mod]
  have hdiff : (s₂ + s₃') % N = (s₂' + s₃) % N := mod_add_cancel_left hN hsum
  rcases hS.mod_sidon s₂ hs₂ s₃ hs₃ s₂' hs₂' s₃' hs₃' hdiff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcancel : (s₂ + s₁) % N = (s₂ + x) % N := by rwa [add_comm s₂ s₁, add_comm s₂ x]
    have hmod : s₁ % N = x % N := mod_add_cancel_left hN hcancel
    have hs1_lt : s₁ < N := hS.sub_range s₁ hs₁
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hx_lt] at hmod
    subst hmod
    exact False.elim (hx_not hs₁)
  · rfl

/-- The projection `(s₁, s₂, s₃) ↦ s₁` maps `ℛ(x)` onto `S` for `x ∈ [0, N) \ S`. -/
lemma image_fst_repSet {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    (repSet S N x).image Prod.fst = S := by
  ext s₁
  simp only [mem_image, repSet, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨⟨ha, _, _⟩, _⟩, rfl⟩
    exact ha
  · intro hs₁
    have hs1_lt : s₁ < N := hS.sub_range s₁ hs₁
    have hneq : x ≠ s₁ := fun heq => hx_not (heq ▸ hs₁)
    let r : ℕ := if s₁ < x then x - s₁ else x + N - s₁
    have hr_mem : r ∈ Ico 1 N := by
      dsimp only [r]
      rw [mem_Ico]
      split_ifs <;> omega
    have hs1r : (s₁ + r) % N = x % N := by
      dsimp only [r]
      split_ifs
      · have : s₁ + (x - s₁) = x := by omega
        rw [this]
      · have : s₁ + (x + N - s₁) = x + N := by omega
        rw [this, Nat.add_mod_right]
    rcases hS.complete r hr_mem with ⟨s₂, hs₂, s₃, hs₃, hdiff⟩
    have hs2_lt : s₂ < N := hS.sub_range s₂ hs₂
    have hcong : (s₁ + s₂) % N = (x + s₃) % N := by
      calc (s₁ + s₂) % N
          = (s₁ % N + s₂ % N) % N := Nat.add_mod s₁ s₂ N
        _ = (s₁ % N + (s₃ + r) % N) % N := by rw [Nat.mod_eq_of_lt hs2_lt, ← hdiff]
        _ = (s₁ + (s₃ + r)) % N := (Nat.add_mod s₁ (s₃ + r) N).symm
        _ = ((s₁ + r) + s₃) % N := by congr 1; omega
        _ = ((s₁ + r) % N + s₃ % N) % N := Nat.add_mod (s₁ + r) s₃ N
        _ = (x % N + s₃ % N) % N := by rw [hs1r]
        _ = (x + s₃) % N := (Nat.add_mod x s₃ N).symm
    exact ⟨(s₁, s₂, s₃), ⟨⟨hs₁, hs₂, hs₃⟩, hcong⟩, rfl⟩

/-- Exact cardinality: `|ℛ(x)| = |S|` for every `x ∈ [0, N) \ S`. -/
theorem card_repSet {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    (repSet S N x).card = S.card := by
  calc (repSet S N x).card
      = ((repSet S N x).image Prod.fst).card :=
          (card_image_of_injOn (repSet_fst_injOn hS hx_lt hx_not)).symm
    _ = S.card := by rw [image_fst_repSet hS hx_lt hx_not]

lemma sum_repSet_fst {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    ∑ t ∈ repSet S N x, (t.1 : ℤ) = ∑ s ∈ S, (s : ℤ) := by
  calc ∑ t ∈ repSet S N x, (t.1 : ℤ)
      = ∑ s ∈ (repSet S N x).image Prod.fst, (s : ℤ) :=
          (Finset.sum_image (f := fun s : ℕ => (s : ℤ)) (repSet_fst_injOn hS hx_lt hx_not)).symm
    _ = ∑ s ∈ S, (s : ℤ) := by rw [image_fst_repSet hS hx_lt hx_not]

lemma sum_repSet_snd {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    ∑ t ∈ repSet S N x, (t.2.1 : ℤ) = ∑ s ∈ S, (s : ℤ) := by
  have hswap : ∑ t ∈ repSet S N x, (t.2.1 : ℤ) = ∑ t ∈ repSet S N x, (t.1 : ℤ) := by
    calc ∑ t ∈ repSet S N x, (t.2.1 : ℤ)
        = ∑ t ∈ repSet S N x, ((swap12 t).1 : ℤ) := rfl
      _ = ∑ t ∈ (repSet S N x).image swap12, (t.1 : ℤ) :=
          (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => (t.1 : ℤ))
            (fun a _ b _ h => swap12_inj h)).symm
      _ = ∑ t ∈ repSet S N x, (t.1 : ℤ) := by rw [image_swap12_repSet]
  rw [hswap, sum_repSet_fst hS hx_lt hx_not]

/-- Every element `s₃ ∈ S` appears at most twice as the third coordinate in `ℛ(x)`. -/
theorem card_filter_s3_le_two {S : Finset ℕ} {N x s₃ : ℕ}
    (hS : IsSingerDiffSet S N) :
    ((repSet S N x).filter (fun t => t.2.2 = s₃)).card ≤ 2 := by
  let F := (repSet S N x).filter (fun t => t.2.2 = s₃)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨⟨a, b, c⟩, h0⟩
    simp only [F, repSet, mem_filter, mem_product] at h0
    rcases h0 with ⟨⟨⟨ha, hb, _⟩, hab⟩, rfl⟩
    have hsub : F ⊆ ({(a, b, c), (b, a, c)} : Finset (ℕ × ℕ × ℕ)) := by
      rintro ⟨a', b', c'⟩ ht
      simp only [F, repSet, mem_filter, mem_product] at ht
      rcases ht with ⟨⟨⟨ha', hb', _⟩, hab'⟩, rfl⟩
      have hmod : (a' + b') % N = (a + b) % N := by rw [hab', hab]
      rcases hS.mod_sidon a' ha' b hb a ha b' hb' hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
    calc F.card ≤ ({(a, b, c), (b, a, c)} : Finset (ℕ × ℕ × ℕ)).card := card_le_card hsub
      _ ≤ ({(b, a, c)} : Finset (ℕ × ℕ × ℕ)).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  · have hemp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change F.card ≤ 2
    rw [hemp]
    simp

/-- Exact partition of `ℛ(x)` into `repMinus`, `repZero`, and `repPlus`. -/
lemma repSet_partition {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) :
    Disjoint (repMinus S N x) (repZero S N x) ∧
      Disjoint (repMinus S N x ∪ repZero S N x) (repPlus S N x) ∧
      (repMinus S N x ∪ repZero S N x) ∪ repPlus S N x = repSet S N x := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro t h1 h2
    simp only [repMinus, repZero, mem_filter] at h1 h2
    omega
  · rw [disjoint_left]
    intro t h1 h2
    simp only [repMinus, repZero, repPlus, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · ext t
    simp only [repMinus, repZero, repPlus, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro ht
      have ht' := ht
      simp only [repSet, mem_filter, mem_product] at ht'
      have h1 := hS.sub_range t.1 ht'.1.1
      have h2 := hS.sub_range t.2.1 ht'.1.2.1
      have h3 := hS.sub_range t.2.2 ht'.1.2.2
      rcases trichotomy_of_mod_eq (by omega) (by omega) ht'.2 with hm | hz | hp
      · left; left; exact ⟨ht, hm⟩
      · left; right; exact ⟨ht, hz⟩
      · right; exact ⟨ht, hp⟩

/-- Fundamental exact Singer sum identity:
`|S| * x + (m₊(x) - m₋(x)) * N = 2 * ∑_{s ∈ S} s - ∑_{t ∈ ℛ(x)} t.2.2`. -/
theorem singer_sum_identity {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    (S.card : ℤ) * (x : ℤ) +
        (((repPlus S N x).card : ℤ) - ((repMinus S N x).card : ℤ)) * (N : ℤ) =
      2 * (∑ s ∈ S, (s : ℤ)) - ∑ t ∈ repSet S N x, (t.2.2 : ℤ) := by
  obtain ⟨hd1, hd2, hunion⟩ := repSet_partition hS hx_lt
  have hcards : (repMinus S N x).card + (repZero S N x).card + (repPlus S N x).card = S.card := by
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_repSet hS hx_lt hx_not] at h
    exact h
  have hcards_z : ((repMinus S N x).card : ℤ) + ((repZero S N x).card : ℤ) +
      ((repPlus S N x).card : ℤ) = (S.card : ℤ) := by
    exact_mod_cast hcards
  let g : ℕ × ℕ × ℕ → ℤ := fun t => (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ)
  have hLHS : ∑ t ∈ repSet S N x, g t =
      2 * (∑ s ∈ S, (s : ℤ)) - ∑ t ∈ repSet S N x, (t.2.2 : ℤ) := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_repSet_fst hS hx_lt hx_not, sum_repSet_snd hS hx_lt hx_not]
    ring
  have hm : ∑ t ∈ repMinus S N x, g t = ((repMinus S N x).card : ℤ) * ((x : ℤ) - (N : ℤ)) := by
    have hcongr : ∑ t ∈ repMinus S N x, g t = ∑ _t ∈ repMinus S N x, ((x : ℤ) - (N : ℤ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hnat : t.1 + t.2.1 + N = x + t.2.2 := (mem_filter.mp ht).2
      have hz : (t.1 : ℤ) + (t.2.1 : ℤ) + (N : ℤ) = (x : ℤ) + (t.2.2 : ℤ) := by exact_mod_cast hnat
      dsimp only [g]; linarith
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hz : ∑ t ∈ repZero S N x, g t = ((repZero S N x).card : ℤ) * (x : ℤ) := by
    have hcongr : ∑ t ∈ repZero S N x, g t = ∑ _t ∈ repZero S N x, (x : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hnat : t.1 + t.2.1 = x + t.2.2 := (mem_filter.mp ht).2
      have hz' : (t.1 : ℤ) + (t.2.1 : ℤ) = (x : ℤ) + (t.2.2 : ℤ) := by exact_mod_cast hnat
      dsimp only [g]; linarith
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hp : ∑ t ∈ repPlus S N x, g t = ((repPlus S N x).card : ℤ) * ((x : ℤ) + (N : ℤ)) := by
    have hcongr : ∑ t ∈ repPlus S N x, g t = ∑ _t ∈ repPlus S N x, ((x : ℤ) + (N : ℤ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hnat : t.1 + t.2.1 = x + t.2.2 + N := (mem_filter.mp ht).2
      have hz' : (t.1 : ℤ) + (t.2.1 : ℤ) = (x : ℤ) + (t.2.2 : ℤ) + (N : ℤ) := by exact_mod_cast hnat
      dsimp only [g]; linarith
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hRHS : ∑ t ∈ repSet S N x, g t =
      (S.card : ℤ) * (x : ℤ) +
        (((repPlus S N x).card : ℤ) - ((repMinus S N x).card : ℤ)) * (N : ℤ) := by
    rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, hm, hz, hp]
    have hlin : ((repMinus S N x).card : ℤ) * ((x : ℤ) - (N : ℤ)) +
          ((repZero S N x).card : ℤ) * (x : ℤ) +
          ((repPlus S N x).card : ℤ) * ((x : ℤ) + (N : ℤ)) =
        (((repMinus S N x).card : ℤ) + ((repZero S N x).card : ℤ) +
          ((repPlus S N x).card : ℤ)) * (x : ℤ) +
          (((repPlus S N x).card : ℤ) - ((repMinus S N x).card : ℤ)) * (N : ℤ) := by ring
    rw [hlin, hcards_z]
  linarith

/-- Universal cutoff upper bound on `∑_{t ∈ ℛ(x)} t.2.2` for any threshold `c ∈ ℕ`.
Taking `c = N / 2` gives the `(3/4) q N` upper bound in the equidistributed regime. -/
theorem singer_sum_s3_le {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) (c : ℕ) :
    ∑ t ∈ repSet S N x, (t.2.2 : ℤ) ≤
      (c : ℤ) * (S.card : ℤ) +
        2 * ∑ s ∈ S.filter (fun s => c ≤ s), ((s : ℤ) - (c : ℤ)) := by
  let R := repSet S N x
  have hfib : ∑ t ∈ R, ((t.2.2 : ℤ) - (c : ℤ)) =
      ∑ s ∈ S, (((R.filter (fun t => t.2.2 = s)).card : ℤ) * ((s : ℤ) - (c : ℤ))) := by
    have h1 : ∀ t ∈ R, ((t.2.2 : ℤ) - (c : ℤ)) =
        ∑ s ∈ S, if t.2.2 = s then ((s : ℤ) - (c : ℤ)) else 0 := by
      intro t ht
      have htS : t.2.2 ∈ S := by
        simp only [R, repSet, mem_filter, mem_product] at ht
        exact ht.1.2.2
      simp [htS]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∑ s ∈ S, (((R.filter (fun t => t.2.2 = s)).card : ℤ) * ((s : ℤ) - (c : ℤ))) ≤
      ∑ s ∈ S, if c ≤ s then 2 * ((s : ℤ) - (c : ℤ)) else 0 := by
    apply Finset.sum_le_sum
    intro s _
    have hk : ((R.filter (fun t => t.2.2 = s)).card : ℤ) ≤ 2 := by
      exact_mod_cast card_filter_s3_le_two (x := x) (s₃ := s) hS
    have hk0 : (0 : ℤ) ≤ ((R.filter (fun t => t.2.2 = s)).card : ℤ) := Nat.cast_nonneg _
    split_ifs with hcs
    · have hnn : (0 : ℤ) ≤ (s : ℤ) - (c : ℤ) := by omega
      nlinarith
    · have hnp : (s : ℤ) - (c : ℤ) ≤ 0 := by omega
      nlinarith
  have hfilt : ∑ s ∈ S, (if c ≤ s then 2 * ((s : ℤ) - (c : ℤ)) else 0) =
      2 * ∑ s ∈ S.filter (fun s => c ≤ s), ((s : ℤ) - (c : ℤ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hsub : ∑ t ∈ R, ((t.2.2 : ℤ) - (c : ℤ)) =
      (∑ t ∈ R, (t.2.2 : ℤ)) - (S.card : ℤ) * (c : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_repSet hS hx_lt hx_not]
  dsimp only [R] at hfib hterm hsub
  linarith

/-- Theorem A (combinatorial core): exact lower bound on the number of causal representations
`s₁ + s₂ = x + s₃` with `s₁, s₂, s₃ < x`, cancelling `m₊(x)` against the upper tail. -/
theorem singer_causal_card_bound {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) :
    S.card + (repPlus S N x).card ≤
      (causalRep S N x).card + 4 * (S.filter (fun s => x ≤ s)).card + (repMinus S N x).card := by
  let R := repSet S N x
  let B₁ := R.filter (fun t => x ≤ t.1)
  let B₂ := R.filter (fun t => x ≤ t.2.1)
  let B₃ := R.filter (fun t => x ≤ t.2.2)
  have hB1_img : B₁.image Prod.fst = S.filter (fun s => x ≤ s) := by
    ext s
    simp only [B₁, R, mem_image, mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, hge⟩, rfl⟩
      have hs : t.1 ∈ S := by
        simp only [repSet, mem_filter, mem_product] at ht
        exact ht.1.1
      exact ⟨hs, hge⟩
    · rintro ⟨hs, hge⟩
      have hmem : s ∈ (repSet S N x).image Prod.fst := by
        rw [image_fst_repSet hS hx_lt hx_not]; exact hs
      rcases mem_image.mp hmem with ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht, hge⟩, rfl⟩
  have hB1 : B₁.card = (S.filter (fun s => x ≤ s)).card := by
    have hinj : Set.InjOn Prod.fst (B₁ : Set (ℕ × ℕ × ℕ)) :=
      (repSet_fst_injOn hS hx_lt hx_not).mono (by
        intro t ht; exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp ht)).1)
    rw [← hB1_img, card_image_of_injOn hinj]
  have hB2_img : B₂.image swap12 = B₁ := by
    ext ⟨a, b, c⟩
    simp only [B₁, B₂, R, swap12, mem_image, repSet, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', b', c'⟩, ⟨⟨⟨ha', hb', hc'⟩, heq⟩, hge⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨hb', ha', hc'⟩, by rwa [add_comm]⟩, hge⟩
    · rintro ⟨⟨⟨ha, hb, hc⟩, heq⟩, hge⟩
      exact ⟨(b, a, c), ⟨⟨⟨hb, ha, hc⟩, by rwa [add_comm]⟩, hge⟩, rfl, rfl, rfl⟩
  have hB2 : B₂.card = (S.filter (fun s => x ≤ s)).card := by
    rw [← hB1, ← hB2_img, card_image_of_injective _ swap12_inj]
  have hB3 : B₃.card ≤ 2 * (S.filter (fun s => x ≤ s)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B₃)
      (t := S.filter (fun s => x ≤ s)) (f := fun t : ℕ × ℕ × ℕ => t.2.2)
      (fun t ht => by
        simp only [Finset.mem_coe, B₃, R, repSet, mem_filter, mem_product] at ht ⊢
        exact ⟨ht.1.1.2.2, ht.2⟩)
    rw [hfib]
    have hle : ∑ s ∈ S.filter (fun s => x ≤ s),
        (B₃.filter (fun t => t.2.2 = s)).card ≤
        ∑ _s ∈ S.filter (fun s => x ≤ s), 2 := by
      apply Finset.sum_le_sum
      intro s _
      have hsub : B₃.filter (fun t => t.2.2 = s) ⊆ R.filter (fun t => t.2.2 = s) := by
        intro t ht
        simp only [B₃, mem_filter] at ht ⊢
        exact ⟨ht.1.1, ht.2⟩
      exact le_trans (card_le_card hsub) (card_filter_s3_le_two (x := x) (s₃ := s) hS)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  have hRplus_sub : repPlus S N x ⊆ B₁ ∩ B₂ := by
    intro t ht
    simp only [repPlus, B₁, B₂, R, mem_inter, mem_filter] at ht ⊢
    have ht' := ht.1
    simp only [repSet, mem_filter, mem_product] at ht'
    have h1 := hS.sub_range t.1 ht'.1.1
    have h2 := hS.sub_range t.2.1 ht'.1.2.1
    exact ⟨⟨ht.1, by omega⟩, ⟨ht.1, by omega⟩⟩
  have hinter : (B₁ ∪ B₂).card + (repPlus S N x).card ≤ B₁.card + B₂.card := by
    have hu := Finset.card_union_add_card_inter B₁ B₂
    have hi := card_le_card hRplus_sub
    omega
  have hcover : R ⊆ causalRep S N x ∪ ((B₁ ∪ B₂) ∪ (B₃ ∪ repMinus S N x)) := by
    intro t ht
    obtain ⟨_, _, hunion⟩ := repSet_partition hS hx_lt
    have ht_part : t ∈ (repMinus S N x ∪ repZero S N x) ∪ repPlus S N x := by
      rw [hunion]; exact ht
    simp only [mem_union] at ht_part ⊢
    rcases ht_part with (hm | hz) | hp
    · right; right; right; exact hm
    · by_cases h1 : x ≤ t.1
      · right; left; left; exact mem_filter.mpr ⟨ht, h1⟩
      · by_cases h2 : x ≤ t.2.1
        · right; left; right; exact mem_filter.mpr ⟨ht, h2⟩
        · by_cases h3 : x ≤ t.2.2
          · right; right; left; exact mem_filter.mpr ⟨ht, h3⟩
          · left; exact mem_filter.mpr ⟨hz, by omega, by omega, by omega⟩
    · right; left; left; exact (mem_inter.mp (hRplus_sub hp)).1
  have hcov_card : R.card ≤
      (causalRep S N x).card + (B₁ ∪ B₂).card + B₃.card + (repMinus S N x).card := by
    have h0 := card_le_card hcover
    have h1 := card_union_le (causalRep S N x) ((B₁ ∪ B₂) ∪ (B₃ ∪ repMinus S N x))
    have h2 := card_union_le (B₁ ∪ B₂) (B₃ ∪ repMinus S N x)
    have h3 := card_union_le B₃ (repMinus S N x)
    omega
  have hRcard : R.card = S.card := card_repSet hS hx_lt hx_not
  omega

/-- Theorem A (explicit tail inequality): for any cutoff `c ∈ ℕ`,
`(N - x - c)|S| - 4N|S ∩ [x, N)| + 2∑S - 2∑_{s ≥ c}(s - c) ≤ N * |causalRep(x)|`. -/
theorem singer_causal_tail_bound {S : Finset ℕ} {N x : ℕ}
    (hS : IsSingerDiffSet S N) (hx_lt : x < N) (hx_not : x ∉ S) (c : ℕ) :
    ((N : ℤ) - (x : ℤ) - (c : ℤ)) * (S.card : ℤ)
        - 4 * (N : ℤ) * ((S.filter (fun s => x ≤ s)).card : ℤ)
        + 2 * (∑ s ∈ S, (s : ℤ))
        - 2 * (∑ s ∈ S.filter (fun s => c ≤ s), ((s : ℤ) - (c : ℤ))) ≤
      (N : ℤ) * ((causalRep S N x).card : ℤ) := by
  have hcard : (S.card : ℤ) + ((repPlus S N x).card : ℤ) ≤
      ((causalRep S N x).card : ℤ) + 4 * ((S.filter (fun s => x ≤ s)).card : ℤ) +
        ((repMinus S N x).card : ℤ) := by
    exact_mod_cast singer_causal_card_bound hS hx_lt hx_not
  have hmul : (N : ℤ) * ((S.card : ℤ) + ((repPlus S N x).card : ℤ)) ≤
      (N : ℤ) * (((causalRep S N x).card : ℤ) + 4 * ((S.filter (fun s => x ≤ s)).card : ℤ) +
        ((repMinus S N x).card : ℤ)) :=
    mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg N)
  have hid := singer_sum_identity hS hx_lt hx_not
  have hs3 := singer_sum_s3_le hS hx_lt hx_not c
  linarith

/-- Any causal representation in `causalRep S N x` blocks `x` from extending `S ∩ [0, x)`. -/
theorem singer_causal_blocks {S : Finset ℕ} {N x : ℕ}
    (hpos : 0 < (causalRep S N x).card) :
    ¬ IsSidonSet (insert x ((S.filter (fun s => s < x) : Finset ℕ) : Set ℕ)) := by
  intro hSid
  rcases Finset.card_pos.mp hpos with ⟨⟨s₁, s₂, s₃⟩, ht⟩
  simp only [causalRep, repZero, repSet, mem_filter, mem_product] at ht
  rcases ht with ⟨⟨⟨⟨hs₁, hs₂, hs₃⟩, _⟩, hsum⟩, h1, h2, h3⟩
  have h1m : s₁ ∈ insert x ((S.filter (fun s => s < x) : Finset ℕ) : Set ℕ) :=
    Set.mem_insert_of_mem x (Finset.mem_coe.mpr (mem_filter.mpr ⟨hs₁, h1⟩))
  have h2m : s₂ ∈ insert x ((S.filter (fun s => s < x) : Finset ℕ) : Set ℕ) :=
    Set.mem_insert_of_mem x (Finset.mem_coe.mpr (mem_filter.mpr ⟨hs₂, h2⟩))
  have h3m : s₃ ∈ insert x ((S.filter (fun s => s < x) : Finset ℕ) : Set ℕ) :=
    Set.mem_insert_of_mem x (Finset.mem_coe.mpr (mem_filter.mpr ⟨hs₃, h3⟩))
  have hxm : x ∈ insert x ((S.filter (fun s => s < x) : Finset ℕ) : Set ℕ) :=
    Set.mem_insert x _
  rcases le_total s₁ s₂ with hle | hle
  · have ⟨_, h⟩ := hSid s₁ h1m s₂ h2m s₃ h3m x hxm hle (le_of_lt h3) (by omega)
    omega
  · have ⟨_, h⟩ := hSid s₂ h2m s₁ h1m s₃ h3m x hxm hle (le_of_lt h3) (by omega)
    omega

/-- Theorem B (post-Singer desert count): for any `t ∈ [0, N) \ S` and cutoff `c ∈ ℕ`,
`2∑S - c|S| - 2∑_{s ≥ c}(s - c) - |S|t ≤ N * m₊(t)`. -/
theorem singer_post_desert_bound {S : Finset ℕ} {N t : ℕ}
    (hS : IsSingerDiffSet S N) (ht_lt : t < N) (ht_not : t ∉ S) (c : ℕ) :
    2 * (∑ s ∈ S, (s : ℤ))
        - (c : ℤ) * (S.card : ℤ)
        - 2 * (∑ s ∈ S.filter (fun s => c ≤ s), ((s : ℤ) - (c : ℤ)))
        - (S.card : ℤ) * (t : ℤ) ≤
      (N : ℤ) * ((repPlus S N t).card : ℤ) := by
  have hid := singer_sum_identity hS ht_lt ht_not
  have hs3 := singer_sum_s3_le hS ht_lt ht_not c
  have hmn : (0 : ℤ) ≤ ((repMinus S N t).card : ℤ) * (N : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Any triple in `repPlus S N t` blocks `N + t` from extending `S`. -/
theorem singer_post_blocks {S : Finset ℕ} {N t : ℕ}
    (hS : IsSingerDiffSet S N) (hpos : 0 < (repPlus S N t).card) :
    ¬ IsSidonSet (insert (N + t) (S : Set ℕ)) := by
  intro hSid
  rcases Finset.card_pos.mp hpos with ⟨⟨s₁, s₂, s₃⟩, ht⟩
  simp only [repPlus, repSet, mem_filter, mem_product] at ht
  rcases ht with ⟨⟨⟨hs₁, hs₂, hs₃⟩, _⟩, hsum⟩
  have h1 := hS.sub_range s₁ hs₁
  have h2 := hS.sub_range s₂ hs₂
  have h3 := hS.sub_range s₃ hs₃
  have h1m : s₁ ∈ insert (N + t) (S : Set ℕ) := Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hs₁)
  have h2m : s₂ ∈ insert (N + t) (S : Set ℕ) := Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hs₂)
  have h3m : s₃ ∈ insert (N + t) (S : Set ℕ) := Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hs₃)
  have hxm : N + t ∈ insert (N + t) (S : Set ℕ) := Set.mem_insert _ _
  rcases le_total s₁ s₂ with hle | hle
  · have ⟨_, h⟩ := hSid s₁ h1m s₂ h2m s₃ h3m (N + t) hxm hle (by omega) (by omega)
    omega
  · have ⟨_, h⟩ := hSid s₂ h2m s₁ h1m s₃ h3m (N + t) hxm hle (by omega) (by omega)
    omega

/-- Theorem B (forced next element): for any `s₀ ∈ S`, `S ∪ {N + s₀}` is always a Sidon set. -/
theorem singer_shift_valid {S : Finset ℕ} {N s₀ : ℕ}
    (hS : IsSingerDiffSet S N) (hs₀ : s₀ ∈ S) :
    IsSidonSet (insert (N + s₀) (S : Set ℕ)) := by
  have hs0_lt : s₀ < N := hS.sub_range s₀ hs₀
  intro u hu v hv w hw z hz huv hwz hsum
  have hltS : ∀ x ∈ (S : Set ℕ), x < N := fun x hx => hS.sub_range x (Finset.mem_coe.mp hx)
  rcases Set.mem_insert_iff.mp hv with rfl | hvS
  · rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact ⟨by omega, rfl⟩
    · have := hltS z hzS
      rcases Set.mem_insert_iff.mp hw with rfl | hwS
      · omega
      · have := hltS w hwS
        rcases Set.mem_insert_iff.mp hu with rfl | huS
        · omega
        · have hu' := Finset.mem_coe.mp huS
          have hw' := Finset.mem_coe.mp hwS
          have hz' := Finset.mem_coe.mp hzS
          have hmod : (u + s₀) % N = (w + z) % N := by
            have : (u + (N + s₀)) % N = (w + z) % N := congrArg (· % N) hsum
            have hre : u + (N + s₀) = (u + s₀) + N := by omega
            rwa [hre, Nat.add_mod_right] at this
          rcases hS.mod_sidon u hu' z hz' w hw' s₀ hs₀ hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hv_lt := hltS v hvS
    have huS : u ∈ (S : Set ℕ) := by
      rcases Set.mem_insert_iff.mp hu with rfl | h
      · omega
      · exact h
    have hu_lt := hltS u huS
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · rcases Set.mem_insert_iff.mp hw with rfl | hwS
      · omega
      · have hu' := Finset.mem_coe.mp huS
        have hv' := Finset.mem_coe.mp hvS
        have hw' := Finset.mem_coe.mp hwS
        have hmod : (u + v) % N = (w + s₀) % N := by
          have : (u + v) % N = (w + (N + s₀)) % N := congrArg (· % N) hsum
          have hre : w + (N + s₀) = (w + s₀) + N := by omega
          rwa [hre, Nat.add_mod_right] at this
        rcases hS.mod_sidon u hu' s₀ hs₀ w hw' v hv' hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hz_lt := hltS z hzS
      have hwS : w ∈ (S : Set ℕ) := by
        rcases Set.mem_insert_iff.mp hw with rfl | h
        · omega
        · exact h
      exact singer_isSidonSet hS u huS v hvS w hwS z hzS huv hwz hsum

/-- Theorem B (immediate cascade): once `N + s₀` is inserted, every other `N + s` (`s ∈ S \ {s₀}`)
is immediately blocked. -/
theorem singer_shift_blocks_other {S : Finset ℕ} {N s₀ s : ℕ}
    (hS : IsSingerDiffSet S N) (hs₀ : s₀ ∈ S) (hs : s ∈ S) (hne : s ≠ s₀) :
    ¬ IsSidonSet (insert (N + s) (insert (N + s₀) (S : Set ℕ))) := by
  intro hSid
  have hs0_lt := hS.sub_range s₀ hs₀
  have hs_lt := hS.sub_range s hs
  have h1m : s ∈ insert (N + s) (insert (N + s₀) (S : Set ℕ)) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hs))
  have h2m : N + s₀ ∈ insert (N + s) (insert (N + s₀) (S : Set ℕ)) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have h3m : s₀ ∈ insert (N + s) (insert (N + s₀) (S : Set ℕ)) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hs₀))
  have h4m : N + s ∈ insert (N + s) (insert (N + s₀) (S : Set ℕ)) :=
    Set.mem_insert _ _
  have ⟨h, _⟩ := hSid s h1m (N + s₀) h2m s₀ h3m (N + s) h4m (by omega) (by omega) (by omega)
  exact hne h

/-- Perforated Singer construction: removing any `E ⊆ S \ {s₀}` and shifting `{s₀} ∪ E`
by `+ N` preserves the Sidon property. -/
theorem perforated_singer_isSidonSet {S E : Finset ℕ} {N s₀ : ℕ}
    (hS : IsSingerDiffSet S N) (hs₀ : s₀ ∈ S) (hE : E ⊆ S.erase s₀) :
    IsSidonSet
      ((insert (N + s₀) ((S \ E) ∪ E.image (fun e => N + e)) : Finset ℕ) : Set ℕ) := by
  let B : Finset ℕ := insert (N + s₀) ((S \ E) ∪ E.image (fun e => N + e))
  have hs0_lt : s₀ < N := hS.sub_range s₀ hs₀
  have hN : 0 < N := by omega
  have hmod_mem : ∀ x ∈ B, x % N ∈ S := by
    intro x hx
    simp only [B, mem_insert, mem_union, mem_sdiff, mem_image] at hx
    rcases hx with rfl | ⟨hxS, _⟩ | ⟨e, heE, rfl⟩
    · rwa [Nat.add_mod_left, Nat.mod_eq_of_lt hs0_lt]
    · rwa [Nat.mod_eq_of_lt (hS.sub_range x hxS)]
    · have heS : e ∈ S := (mem_erase.mp (hE heE)).2
      rwa [Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e heS)]
  have hmod_eq : ∀ x ∈ B, ∀ y ∈ B, x % N = y % N →
      x = y ∨ (x = s₀ ∧ y = N + s₀) ∨ (x = N + s₀ ∧ y = s₀) := by
    intro x hx y hy hxy
    simp only [B, mem_insert, mem_union, mem_sdiff, mem_image] at hx hy
    rcases hx with rfl | ⟨hxS, hxE⟩ | ⟨e₁, he₁, rfl⟩ <;>
      rcases hy with rfl | ⟨hyS, hyE⟩ | ⟨e₂, he₂, rfl⟩
    · left; rfl
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs0_lt,
        Nat.mod_eq_of_lt (hS.sub_range y hyS)] at hxy
      right; right; exact ⟨rfl, hxy.symm⟩
    · have he2 := mem_erase.mp (hE he₂)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs0_lt,
        Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₂ he2.2)] at hxy
      exact False.elim (he2.1 hxy.symm)
    · rw [Nat.mod_eq_of_lt (hS.sub_range x hxS),
        Nat.add_mod_left, Nat.mod_eq_of_lt hs0_lt] at hxy
      right; left; exact ⟨hxy, rfl⟩
    · rw [Nat.mod_eq_of_lt (hS.sub_range x hxS),
        Nat.mod_eq_of_lt (hS.sub_range y hyS)] at hxy
      left; exact hxy
    · have he2 := mem_erase.mp (hE he₂)
      rw [Nat.mod_eq_of_lt (hS.sub_range x hxS),
        Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₂ he2.2)] at hxy
      exact False.elim (hxE (hxy ▸ he₂))
    · have he1 := mem_erase.mp (hE he₁)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₁ he1.2),
        Nat.add_mod_left, Nat.mod_eq_of_lt hs0_lt] at hxy
      exact False.elim (he1.1 hxy)
    · have he1 := mem_erase.mp (hE he₁)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₁ he1.2),
        Nat.mod_eq_of_lt (hS.sub_range y hyS)] at hxy
      exact False.elim (hyE (hxy ▸ he₁))
    · have he1 := mem_erase.mp (hE he₁)
      have he2 := mem_erase.mp (hE he₂)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₁ he1.2),
        Nat.add_mod_left, Nat.mod_eq_of_lt (hS.sub_range e₂ he2.2)] at hxy
      left; rw [hxy]
  intro u hu v hv w hw z hz huv hwz hsum
  have huB : u ∈ B := Finset.mem_coe.mp hu
  have hvB : v ∈ B := Finset.mem_coe.mp hv
  have hwB : w ∈ B := Finset.mem_coe.mp hw
  have hzB : z ∈ B := Finset.mem_coe.mp hz
  have hmod : (u % N + v % N) % N = (w % N + z % N) % N := by
    rw [← Nat.add_mod, hsum, Nat.add_mod]
  rcases hS.mod_sidon (u % N) (hmod_mem u huB) (z % N) (hmod_mem z hzB)
      (w % N) (hmod_mem w hwB) (v % N) (hmod_mem v hvB) hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hmod_eq u huB z hzB h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmod_eq v hvB w hwB h2.symm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      omega
  · rcases hmod_eq u huB w hwB h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmod_eq v hvB z hzB h2.symm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      omega

#print axioms singer_isSidonSet
#print axioms card_repSet
#print axioms card_filter_s3_le_two
#print axioms singer_sum_identity
#print axioms singer_sum_s3_le
#print axioms singer_causal_card_bound
#print axioms singer_causal_tail_bound
#print axioms singer_causal_blocks
#print axioms singer_post_desert_bound
#print axioms singer_post_blocks
#print axioms singer_shift_valid
#print axioms singer_shift_blocks_other
#print axioms perforated_singer_isSidonSet

end SidonLower