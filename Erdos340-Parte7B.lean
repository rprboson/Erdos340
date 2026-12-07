import Mathlib

/-!
# Causal Accounting, Overshoot, Compression, and Upper-Tail Bounds (Part 7B)

Self-contained formalization with zero `sorry`s, refining the cubic ceiling of Part 7A:
- `tripleVal_ne_term`: no ordered triple `(i, j, l)` (`i < j ≤ l < n`) can hit any term `a m`.
- `greedy_exact_accounting`: exact identity in `ℕ`,
  `6 * (a n - a 0 - n) + 6 * |Overshoot(n)| + 6 * Excess(n) = (n + 1) * n * (n - 1)`.
- `greedy_doubling_step_bound`: `a (k + 1) ≤ 2 * a k - a 0 + 1`.
- `greedy_overshoot_block_bound` / `greedy_cubic_saving_of_overshoot`:
  quantitative cubic saving whenever `a n + a m < 2 * a k`.
- `greedy_compression_excess_bound` / `greedy_cubic_compression_bound`:
  pigeonhole compression bound `6 * (a n - a 0 - n) + (r + 1) * r * (r - 1) ≤ (n + 1) * n * (n - 1) + 12 * (a (r - 1) - a 0)`.
- `greedy_upper_tail_bound`: upper-tail covering bound for `(L, a n)`.
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- The first `n` terms `{a 0, a 1, ..., a (n - 1)}` of a sequence `a : ℕ → ℕ`. -/
def seqPrefix (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (range n).image a

lemma card_seqPrefix {a : ℕ → ℕ} (hmono : StrictMono a) (n : ℕ) :
    (seqPrefix a n).card = n := by
  rw [seqPrefix, card_image_of_injective _ hmono.injective, card_range]

lemma isSidon_seqPrefix {a : ℕ → ℕ} (hSidon : IsSidonSet (Set.range a)) (n : ℕ) :
    IsSidonSet ((seqPrefix a n : Finset ℕ) : Set ℕ) := by
  intro x hx y hy z hz w hw hxy hzw hsum
  have hsub : ((seqPrefix a n : Finset ℕ) : Set ℕ) ⊆ Set.range a := by
    intro u hu
    rw [Finset.mem_coe, seqPrefix, mem_image] at hu
    rcases hu with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  exact hSidon x (hsub hx) y (hsub hy) z (hsub hz) w (hsub hw) hxy hzw hsum

lemma seqPrefix_le {a : ℕ → ℕ} (hmono : StrictMono a) (n : ℕ) :
    ∀ x ∈ seqPrefix a (n + 1), x ≤ a n := by
  intro x hx
  rw [seqPrefix, mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [mem_range] at hi
  exact hmono.monotone (by omega)

lemma seqPrefix_subset_of_le {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    seqPrefix a m ⊆ seqPrefix a n := by
  intro x hx
  rw [seqPrefix, mem_image] at hx ⊢
  rcases hx with ⟨i, hi, rfl⟩
  rw [mem_range] at hi
  exact ⟨i, mem_range.mpr (by omega), rfl⟩

/-- A strictly increasing Sidon sequence `a : ℕ → ℕ` is a *causal greedy Sidon sequence*
(such as the Mian–Chowla sequence) if every skipped integer `y ∈ (a k, a (k + 1))`
breaks the Sidon property when adjoined to `{a 0, ..., a k}`. -/
structure IsGreedySidon (a : ℕ → ℕ) : Prop where
  strictMono : StrictMono a
  isSidon : IsSidonSet (Set.range a)
  minimal : ∀ k y, a k < y → y < a (k + 1) →
    ¬ IsSidonSet (insert y ((seqPrefix a (k + 1) : Finset ℕ) : Set ℕ))

/-- Causal 3-term witness for skipped integers in `(a k, a (k + 1))`. -/
lemma greedy_skipped_witness {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {k y : ℕ} (h1 : a k < y) (h2 : y < a (k + 1)) :
    ∃ p ∈ seqPrefix a (k + 1), ∃ q ∈ seqPrefix a (k + 1), ∃ r ∈ seqPrefix a (k + 1),
      p < q ∧ q ≤ r ∧ y + p = q + r := by
  let A := seqPrefix a (k + 1)
  have hlt : ∀ x ∈ (A : Set ℕ), x < y := fun x hx =>
    lt_of_le_of_lt (seqPrefix_le hG.strictMono k x (Finset.mem_coe.mp hx)) h1
  by_contra hno
  apply hG.minimal k y h1 h2
  intro u hu v hv w hw z hz huv hwz hsum
  rcases Set.mem_insert_iff.mp hv with rfl | hvA
  · rcases Set.mem_insert_iff.mp hz with rfl | hzA
    · exact ⟨by omega, rfl⟩
    · have hz_lt := hlt z hzA
      have hwA : w ∈ (A : Set ℕ) := by
        rcases Set.mem_insert_iff.mp hw with rfl | h
        · omega
        · exact h
      have hw_lt := hlt w hwA
      have huA : u ∈ (A : Set ℕ) := by
        rcases Set.mem_insert_iff.mp hu with rfl | h
        · omega
        · exact h
      exact False.elim (hno ⟨u, Finset.mem_coe.mp huA, w, Finset.mem_coe.mp hwA,
        z, Finset.mem_coe.mp hzA, by omega, hwz, by omega⟩)
  · have hv_lt := hlt v hvA
    have huA : u ∈ (A : Set ℕ) := by
      rcases Set.mem_insert_iff.mp hu with rfl | h
      · omega
      · exact h
    have hu_lt := hlt u huA
    rcases Set.mem_insert_iff.mp hz with rfl | hzA
    · have hwA : w ∈ (A : Set ℕ) := by
        rcases Set.mem_insert_iff.mp hw with rfl | h
        · omega
        · exact h
      exact False.elim (hno ⟨w, Finset.mem_coe.mp hwA, u, Finset.mem_coe.mp huA,
        v, Finset.mem_coe.mp hvA, by omega, huv, by omega⟩)
    · have hz_lt := hlt z hzA
      have hwA : w ∈ (A : Set ℕ) := by
        rcases Set.mem_insert_iff.mp hw with rfl | h
        · omega
        · exact h
      exact isSidon_seqPrefix hG.isSidon (k + 1) u huA v hvA w hwA z hzA huv hwz hsum

/-- Global causal covering for skipped integers in `[a 0, a n) \ {a 0, ..., a (n - 1)}`. -/
lemma greedy_global_skipped_witness {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n y : ℕ} (hy0 : a 0 ≤ y) (hyn : y < a n) (hnot : y ∉ seqPrefix a n) :
    ∃ p ∈ seqPrefix a n, ∃ q ∈ seqPrefix a n, ∃ r ∈ seqPrefix a n,
      p < q ∧ q ≤ r ∧ y + p = q + r := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; omega
  have ha0_lt : a 0 < y := by
    by_contra hle
    have heq : y = a 0 := by omega
    apply hnot
    rw [heq, seqPrefix, mem_image]
    exact ⟨0, mem_range.mpr hn_pos, rfl⟩
  let K := (range n).filter (fun i => a i < y)
  have h0K : 0 ∈ K := mem_filter.mpr ⟨mem_range.mpr hn_pos, ha0_lt⟩
  let k := K.max' ⟨0, h0K⟩
  have hk_mem : k ∈ K := Finset.max'_mem K ⟨0, h0K⟩
  have hk_lt : k < n := mem_range.mp (mem_filter.mp hk_mem).1
  have hak_lt : a k < y := (mem_filter.mp hk_mem).2
  have hy_lt_succ : y < a (k + 1) := by
    by_cases hkn : k + 1 < n
    · have hnotK : k + 1 ∉ K := by
        intro hm
        have := Finset.le_max' K (k + 1) hm
        omega
      have hle : y ≤ a (k + 1) := by
        by_contra hlt
        exact hnotK (mem_filter.mpr ⟨mem_range.mpr hkn, by omega⟩)
      have hne : y ≠ a (k + 1) := by
        intro heq
        apply hnot
        rw [heq, seqPrefix, mem_image]
        exact ⟨k + 1, mem_range.mpr hkn, rfl⟩
      omega
    · have heq : k + 1 = n := by omega
      simpa [heq] using hyn
  rcases greedy_skipped_witness hG hak_lt hy_lt_succ with ⟨p, hp, q, hq, r, hr, hpq, hqr, hsum⟩
  have hsub := seqPrefix_subset_of_le (a := a) (m := k + 1) (n := n) (by omega)
  exact ⟨p, hsub hp, q, hsub hq, r, hsub hr, hpq, hqr, hsum⟩

/-- Ordered pairs `i < j < n`. -/
def orderedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter (fun p => p.1 < p.2)

lemma card_orderedPairs (n : ℕ) :
    2 * (orderedPairs n).card = n * (n - 1) := by
  induction n with
  | zero => simp [orderedPairs]
  | succ k ih =>
    let New := (range k).image (fun i => (i, k))
    have hdisj : Disjoint (orderedPairs k) New := by
      rw [disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [orderedPairs, New, mem_filter, mem_product, mem_range, mem_image,
        Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨i', _, rfl, rfl⟩
      omega
    have hunion : orderedPairs k ∪ New = orderedPairs (k + 1) := by
      ext ⟨i, j⟩
      simp only [orderedPairs, New, mem_union, mem_filter, mem_product, mem_range,
        mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨hi, hj⟩, hlt⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hlt⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨hi, hj⟩, hlt⟩
        by_cases hjk : j = k
        · right; exact ⟨i, by omega, rfl, hjk.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
    have hNew : New.card = k := by
      rw [card_image_of_injective _ (fun _ _ h => by simpa using h), card_range]
    have hcard : (orderedPairs (k + 1)).card = (orderedPairs k).card + k := by
      rw [← hunion, card_union_of_disjoint hdisj, hNew]
    have hsub : k + 1 - 1 = k := by omega
    rw [hcard, hsub]
    cases k with
    | zero => simp [orderedPairs]
    | succ m =>
      have hm : m + 1 - 1 = m := by omega
      rw [hm] at ih
      nlinarith

/-- Ordered triples `(i, j, l) ∈ (range n)^3` with `i < j ≤ l`. -/
def orderedTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range n) ×ˢ ((range n) ×ˢ (range n))).filter (fun t => t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2)

lemma card_orderedTriples (n : ℕ) :
    6 * (orderedTriples n).card = (n + 1) * n * (n - 1) := by
  induction n with
  | zero => simp [orderedTriples]
  | succ k ih =>
    let New₁ := (orderedPairs k).image (fun p => (p.1, p.2, k))
    let New₂ := (range k).image (fun i => (i, k, k))
    have hdisj12 : Disjoint New₁ New₂ := by
      rw [disjoint_left]
      rintro ⟨i, j, l⟩ h1 h2
      simp only [New₁, New₂, orderedPairs, mem_image, mem_filter, mem_product,
        mem_range, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨⟨i₁, j₁⟩, ⟨⟨_, hj₁⟩, _⟩, rfl, rfl, rfl⟩
      rcases h2 with ⟨i₂, _, _, hj2, _⟩
      omega
    have hdisj0 : Disjoint (orderedTriples k) (New₁ ∪ New₂) := by
      rw [disjoint_left]
      rintro ⟨i, j, l⟩ h1 h2
      simp only [orderedTriples, New₁, New₂, mem_union, mem_filter, mem_product,
        mem_range, mem_image, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨⟨_, _⟩, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> omega
    have hunion : orderedTriples k ∪ (New₁ ∪ New₂) = orderedTriples (k + 1) := by
      ext ⟨i, j, l⟩
      simp only [orderedTriples, New₁, New₂, orderedPairs, mem_union, mem_filter,
        mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨hi, hj, hl⟩, h1, h2⟩ | ⟨⟨i', j'⟩, ⟨⟨hi', hj'⟩, h1⟩, rfl, rfl, rfl⟩ |
          ⟨i', hi', rfl, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩
        · exact ⟨⟨by omega, by omega, by omega⟩, h1, by omega⟩
        · exact ⟨⟨by omega, by omega, by omega⟩, by omega, le_rfl⟩
      · rintro ⟨⟨hi, hj, hl⟩, h1, h2⟩
        by_cases hlk : l = k
        · subst hlk
          by_cases hjk : j = l
          · subst hjk
            right; right; exact ⟨i, by omega, rfl, rfl, rfl⟩
          · right; left; exact ⟨(i, j), ⟨⟨by omega, by omega⟩, h1⟩, rfl, rfl, rfl⟩
        · left; exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩
    have hNew₁ : New₁.card = (orderedPairs k).card :=
      card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by simpa using h)
    have hNew₂ : New₂.card = k := by
      rw [card_image_of_injective _ (fun _ _ h => by simpa using h), card_range]
    have hcard : (orderedTriples (k + 1)).card =
        (orderedTriples k).card + (orderedPairs k).card + k := by
      rw [← hunion, card_union_of_disjoint hdisj0, card_union_of_disjoint hdisj12, hNew₁, hNew₂]
      omega
    have hp := card_orderedPairs k
    have hsub : k + 1 - 1 = k := by omega
    rw [hcard, hsub]
    cases k with
    | zero => simp [orderedTriples, orderedPairs]
    | succ m =>
      have hm : m + 1 - 1 = m := by omega
      rw [hm] at ih hp
      nlinarith

/-- For any finite `s : Finset ℕ`, `2 * |{(j, l) ∈ s × s : j ≤ l}| = |s| * (|s| + 1)`. -/
lemma card_pairs_le (s : Finset ℕ) :
    2 * ((s ×ˢ s).filter (fun p => p.1 ≤ p.2)).card = s.card * (s.card + 1) := by
  let Le := (s ×ˢ s).filter (fun p => p.1 ≤ p.2)
  let Lt := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let Gt := (s ×ˢ s).filter (fun p => p.2 < p.1)
  let Diag := s.image (fun x => (x, x))
  have hd_lt : Disjoint Lt Diag := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Lt, Diag, mem_filter, mem_image, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨z, _, rfl, rfl⟩
    omega
  have hu_le : Lt ∪ Diag = Le := by
    ext ⟨x, y⟩
    simp only [Lt, Diag, Le, mem_union, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨z, hz, rfl, rfl⟩)
      · exact ⟨⟨hx, hy⟩, le_of_lt hlt⟩
      · exact ⟨⟨hz, hz⟩, le_rfl⟩
    · rintro ⟨⟨hx, hy⟩, hle⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · left; exact ⟨⟨hx, hy⟩, hlt⟩
      · right; exact ⟨x, hx, rfl, rfl⟩
  have hd_all : Disjoint Le Gt := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Le, Gt, mem_filter] at h1 h2
    omega
  have hu_all : Le ∪ Gt = s ×ˢ s := by
    ext ⟨x, y⟩
    simp only [Le, Gt, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : x ≤ y
      · left; exact ⟨h, hle⟩
      · right; exact ⟨h, by omega⟩
  have hGt_eq : Gt = Lt.image (fun p => (p.2, p.1)) := by
    ext ⟨x, y⟩
    simp only [Lt, Gt, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hlt⟩; exact ⟨(y, x), ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hv, hu⟩, hlt⟩
  have hcardGt : Gt.card = Lt.card := by
    rw [hGt_eq]
    exact card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hcardDiag : Diag.card = s.card :=
    card_image_of_injective _ (fun _ _ h => by simpa using h)
  have h1 : Le.card = Lt.card + s.card := by
    rw [← hu_le, card_union_of_disjoint hd_lt, hcardDiag]
  have h2 : Le.card + Gt.card = s.card * s.card := by
    rw [← card_union_of_disjoint hd_all, hu_all, card_product]
  have hmul : s.card * (s.card + 1) = s.card * s.card + s.card := by ring
  change 2 * Le.card = s.card * (s.card + 1)
  omega

/-- Target integer blocked by an ordered triple `t = (i, j, l)`: `a j + a l - a i`. -/
def tripleVal (a : ℕ → ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  a t.2.1 + a t.2.2 - a t.1

/-- Integers skipped by `a` in `[a 0, a n)`. -/
def skippedSet (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Ico (a 0) (a n)).filter (fun y => y ∉ seqPrefix a n)

/-- Ordered triples in `orderedTriples n` landing below the frontier `a n`. -/
def activeTriples (a : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples n).filter (fun t => tripleVal a t < a n)

/-- Ordered triples in `orderedTriples n` overshooting the frontier `a n`. -/
def overshootTriples (a : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples n).filter (fun t => a n < tripleVal a t)

/-- Number of ordered triples in `orderedTriples n` blocking `y`. -/
def causalMult (a : ℕ → ℕ) (n y : ℕ) : ℕ :=
  ((orderedTriples n).filter (fun t => tripleVal a t = y)).card

/-- Total redundant collisions across all skipped integers in `[a 0, a n)`. -/
def causalExcess (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ y ∈ skippedSet a n, (causalMult a n y - 1)

/-- Every ordered triple `(i, j, l)` blocks an integer strictly larger than `a l`. -/
lemma tripleVal_gt_last {a : ℕ → ℕ} (hmono : StrictMono a)
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriples n) :
    a t.2.2 < tripleVal a t := by
  simp only [orderedTriples, mem_filter, mem_product, mem_range] at ht
  have hij : a t.1 < a t.2.1 := hmono ht.2.1
  have hjl : a t.2.1 ≤ a t.2.2 := hmono.monotone ht.2.2
  unfold tripleVal
  omega

/-- No ordered triple `(i, j, l)` (`i < j ≤ l < n`) can ever hit any sequence term `a m`. -/
theorem tripleVal_ne_term {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriples n) (m : ℕ) :
    tripleVal a t ≠ a m := by
  intro heq
  simp only [orderedTriples, mem_filter, mem_product, mem_range] at ht
  have hij : a t.1 < a t.2.1 := hG.strictMono ht.2.1
  have hjl : a t.2.1 ≤ a t.2.2 := hG.strictMono.monotone ht.2.2
  unfold tripleVal at heq
  have hsum : a m + a t.1 = a t.2.1 + a t.2.2 := by omega
  rcases le_total (a m) (a t.1) with hmi | him
  · have ⟨_, h⟩ := hG.isSidon (a m) ⟨m, rfl⟩ (a t.1) ⟨t.1, rfl⟩
      (a t.2.1) ⟨t.2.1, rfl⟩ (a t.2.2) ⟨t.2.2, rfl⟩ hmi hjl hsum
    omega
  · have ⟨h, _⟩ := hG.isSidon (a t.1) ⟨t.1, rfl⟩ (a m) ⟨m, rfl⟩
      (a t.2.1) ⟨t.2.1, rfl⟩ (a t.2.2) ⟨t.2.2, rfl⟩ him hjl (by omega)
    omega

lemma tripleVal_not_mem_seqPrefix {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriples n) :
    tripleVal a t ∉ seqPrefix a n := by
  intro hm
  rw [seqPrefix, mem_image] at hm
  rcases hm with ⟨m, _, heq⟩
  exact tripleVal_ne_term hG ht m heq.symm

lemma card_skippedSet {a : ℕ → ℕ} (hG : IsGreedySidon a) (n : ℕ) :
    (skippedSet a n).card = a n - a 0 - n := by
  have hpref_sub : seqPrefix a n ⊆ Ico (a 0) (a n) := by
    intro x hx
    rw [seqPrefix, mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact mem_Ico.mpr ⟨hG.strictMono.monotone (Nat.zero_le i), hG.strictMono hi⟩
  have hdisj : Disjoint (skippedSet a n) (seqPrefix a n) := by
    rw [disjoint_left]
    intro y h1 h2
    exact (mem_filter.mp h1).2 h2
  have hunion : skippedSet a n ∪ seqPrefix a n = Ico (a 0) (a n) := by
    ext y
    simp only [skippedSet, mem_union, mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact hpref_sub hy
    · intro hy
      by_cases hm : y ∈ seqPrefix a n
      · right; exact hm
      · left; exact ⟨hy, hm⟩
  have htot := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, card_seqPrefix hG.strictMono n, Nat.card_Ico] at htot
  omega

/-- Every skipped integer in `[a 0, a n)` has causal multiplicity at least `1`. -/
lemma causalMult_pos {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n y : ℕ} (hy : y ∈ skippedSet a n) :
    1 ≤ causalMult a n y := by
  rcases mem_filter.mp hy with ⟨hico, hnot⟩
  rw [mem_Ico] at hico
  rcases greedy_global_skipped_witness hG hico.1 hico.2 hnot with
    ⟨p, hp, q, hq, r, hr, hpq, hqr, hsum⟩
  rw [seqPrefix, mem_image] at hp hq hr
  rcases hp with ⟨i, hi, rfl⟩
  rcases hq with ⟨j, hj, rfl⟩
  rcases hr with ⟨l, hl, rfl⟩
  have hij : i < j := hG.strictMono.lt_iff_lt.mp hpq
  have hjl : j ≤ l := hG.strictMono.le_iff_le.mp hqr
  have ht_mem : (i, j, l) ∈ (orderedTriples n).filter (fun t => tripleVal a t = y) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hl⟩⟩,
      hij, hjl⟩, ?_⟩
    unfold tripleVal
    dsimp only
    omega
  exact Finset.card_pos.mpr ⟨(i, j, l), ht_mem⟩

/-- Exact causal accounting identity in `ℕ`:
`6 * (a n - a 0 - n) + 6 * |Overshoot(n)| + 6 * Excess(n) = (n + 1) * n * (n - 1)`. -/
theorem greedy_exact_accounting {a : ℕ → ℕ} (hG : IsGreedySidon a) (n : ℕ) :
    6 * (a n - a 0 - n) + 6 * (overshootTriples a n).card + 6 * causalExcess a n =
      (n + 1) * n * (n - 1) := by
  have hdisj : Disjoint (activeTriples a n) (overshootTriples a n) := by
    rw [disjoint_left]
    intro t h1 h2
    simp only [activeTriples, overshootTriples, mem_filter] at h1 h2
    omega
  have hunion : activeTriples a n ∪ overshootTriples a n = orderedTriples n := by
    ext t
    simp only [activeTriples, overshootTriples, mem_union, mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      have hne : tripleVal a t ≠ a n := tripleVal_ne_term hG ht n
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨ht, hlt⟩
      · right; exact ⟨ht, hgt⟩
  have hpart : (activeTriples a n).card + (overshootTriples a n).card = (orderedTriples n).card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  have hmaps : ∀ t ∈ activeTriples a n, tripleVal a t ∈ skippedSet a n := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htO, hlt⟩
    have hgt := tripleVal_gt_last hG.strictMono htO
    have ha0 : a 0 ≤ a t.2.2 := hG.strictMono.monotone (Nat.zero_le t.2.2)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hlt⟩, tripleVal_not_mem_seqPrefix hG htO⟩
  have hfib : (activeTriples a n).card =
      ∑ y ∈ skippedSet a n, ((activeTriples a n).filter (fun t => tripleVal a t = y)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_eq : ∀ y ∈ skippedSet a n,
      ((activeTriples a n).filter (fun t => tripleVal a t = y)).card = causalMult a n y := by
    intro y hy
    have hylt : y < a n := (mem_Ico.mp (mem_filter.mp hy).1).2
    unfold causalMult
    congr 1
    ext t
    simp only [activeTriples, mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, heq⟩; exact ⟨ht, heq⟩
    · rintro ⟨ht, heq⟩; exact ⟨⟨ht, by omega⟩, heq⟩
  have hdecomp : ∀ y ∈ skippedSet a n, causalMult a n y = 1 + (causalMult a n y - 1) := by
    intro y hy
    have h1 := causalMult_pos hG hy
    omega
  have hact : (activeTriples a n).card = (skippedSet a n).card + causalExcess a n := by
    rw [hfib, Finset.sum_congr rfl hfib_eq, Finset.sum_congr rfl hdecomp,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hskip := card_skippedSet hG n
  have htri := card_orderedTriples n
  have hlin : (a n - a 0 - n) + (overshootTriples a n).card + causalExcess a n =
      (orderedTriples n).card := by omega
  rw [← htri]
  omega

/-- Step-doubling lock for every causal greedy Sidon sequence:
`a (k + 1) ≤ 2 * a k - a 0 + 1`. -/
theorem greedy_doubling_step_bound {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
    a (k + 1) ≤ 2 * a k - a 0 + 1 := by
  have ha0k : a 0 ≤ a k := hG.strictMono.monotone (Nat.zero_le k)
  by_contra hgt
  set y := 2 * a k - a 0 + 1
  have h1 : a k < y := by omega
  have h2 : y < a (k + 1) := by omega
  rcases greedy_skipped_witness hG h1 h2 with ⟨p, hp, q, hq, r, hr, _, _, hsum⟩
  have hp0 : a 0 ≤ p := by
    rw [seqPrefix, mem_image] at hp
    rcases hp with ⟨i, _, rfl⟩
    exact hG.strictMono.monotone (Nat.zero_le i)
  have hqk : q ≤ a k := seqPrefix_le hG.strictMono k q hq
  have hrk : r ≤ a k := seqPrefix_le hG.strictMono k r hr
  omega

/-- Quantitative overshoot block bound: whenever `m < k` and `a n + a m < 2 * a k`,
every triple `(i, j, l)` with `i ≤ m` and `k ≤ j ≤ l < n` overshoots `a n`, yielding
`(m + 1) * (n - k) * (n - k + 1) ≤ 2 * |Overshoot(n)|`. -/
theorem greedy_overshoot_block_bound {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {m k n : ℕ} (hmk : m < k) (hjump : a n + a m < 2 * a k) :
    (m + 1) * (n - k) * (n - k + 1) ≤ 2 * (overshootTriples a n).card := by
  let P := range (m + 1)
  let Q := ((Ico k n) ×ˢ (Ico k n)).filter (fun p => p.1 ≤ p.2)
  have hsub : P ×ˢ Q ⊆ overshootTriples a n := by
    rintro ⟨i, j, l⟩ hmem
    simp only [P, Q, mem_product, mem_range, mem_filter, mem_Ico] at hmem
    rcases hmem with ⟨hi, ⟨⟨hkj, hjn⟩, ⟨hkl, hln⟩⟩, hjl⟩
    have hi_le : a i ≤ a m := hG.strictMono.monotone (by omega)
    have hkj_le : a k ≤ a j := hG.strictMono.monotone hkj
    have hkl_le : a k ≤ a l := hG.strictMono.monotone hkl
    have hi_lt : i < n := by omega
    have hij : i < j := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi_lt,
      mem_product.mpr ⟨mem_range.mpr hjn, mem_range.mpr hln⟩⟩, hij, hjl⟩, ?_⟩
    unfold tripleVal
    dsimp only
    omega
  have hcard : (m + 1) * Q.card ≤ (overshootTriples a n).card := by
    have h := card_le_card hsub
    rw [card_product, card_range] at h
    exact h
  have hQ : 2 * Q.card = (n - k) * (n - k + 1) := by
    have h := card_pairs_le (Ico k n)
    rw [Nat.card_Ico] at h
    exact h
  have hmul : 2 * ((m + 1) * Q.card) ≤ 2 * (overshootTriples a n).card :=
    Nat.mul_le_mul_left 2 hcard
  have hlhs : 2 * ((m + 1) * Q.card) = (m + 1) * (n - k) * (n - k + 1) := by
    calc 2 * ((m + 1) * Q.card) = (m + 1) * (2 * Q.card) := by ring
      _ = (m + 1) * ((n - k) * (n - k + 1)) := by rw [hQ]
      _ = (m + 1) * (n - k) * (n - k + 1) := by ring
  omega

/-- Direct cubic saving from an overshoot block (`a n + a m < 2 * a k`):
`6 * (a n - a 0 - n) + 3 * (m + 1) * (n - k) * (n - k + 1) ≤ (n + 1) * n * (n - 1)`. -/
theorem greedy_cubic_saving_of_overshoot {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {m k n : ℕ} (hmk : m < k) (hjump : a n + a m < 2 * a k) :
    6 * (a n - a 0 - n) + 3 * (m + 1) * (n - k) * (n - k + 1) ≤ (n + 1) * n * (n - 1) := by
  have hacc := greedy_exact_accounting hG n
  have hov := greedy_overshoot_block_bound hG hmk hjump
  have h3 := Nat.mul_le_mul_left 3 hov
  have hlhs : 3 * ((m + 1) * (n - k) * (n - k + 1)) = 3 * (m + 1) * (n - k) * (n - k + 1) := by
    ring
  have hrhs : 3 * (2 * (overshootTriples a n).card) = 6 * (overshootTriples a n).card := by ring
  omega

/-- Pigeonhole compression bound on `Overshoot + Excess` for any prefix size `1 ≤ r ≤ n`:
`(r + 1) * r * (r - 1) ≤ 12 * (a (r - 1) - a 0) + 6 * |Overshoot(n)| + 6 * Excess(n)`. -/
theorem greedy_compression_excess_bound {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (r + 1) * r * (r - 1) ≤
      12 * (a (r - 1) - a 0) + 6 * (overshootTriples a n).card + 6 * causalExcess a n := by
  have hsub_tri : orderedTriples r ⊆ orderedTriples n := by
    rintro ⟨i, j, l⟩ ht
    simp only [orderedTriples, mem_filter, mem_product, mem_range] at ht ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, ht.2⟩
  let A_r := (orderedTriples r).filter (fun t => tripleVal a t < a n)
  let O_r := (orderedTriples r).filter (fun t => a n < tripleVal a t)
  have hdisj : Disjoint A_r O_r := by
    rw [disjoint_left]
    intro t h1 h2
    simp only [A_r, O_r, mem_filter] at h1 h2
    omega
  have hunion : A_r ∪ O_r = orderedTriples r := by
    ext t
    simp only [A_r, O_r, mem_union, mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      have hne : tripleVal a t ≠ a n := tripleVal_ne_term hG (hsub_tri ht) n
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨ht, hlt⟩
      · right; exact ⟨ht, hgt⟩
  have hpart : A_r.card + O_r.card = (orderedTriples r).card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  have hOr_le : O_r.card ≤ (overshootTriples a n).card := by
    apply card_le_card
    intro t ht
    rcases mem_filter.mp ht with ⟨htr, hgt⟩
    exact mem_filter.mpr ⟨hsub_tri htr, hgt⟩
  let Y_r := A_r.image (tripleVal a)
  have hYr_skip : Y_r ⊆ skippedSet a n := by
    intro y hy
    rcases mem_image.mp hy with ⟨t, ht, rfl⟩
    rcases mem_filter.mp ht with ⟨htr, hlt⟩
    have htn := hsub_tri htr
    have hgt := tripleVal_gt_last hG.strictMono htn
    have ha0 : a 0 ≤ a t.2.2 := hG.strictMono.monotone (Nat.zero_le t.2.2)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hlt⟩, tripleVal_not_mem_seqPrefix hG htn⟩
  have hYr_ioc : Y_r ⊆ Ioc (a 0) (2 * a (r - 1) - a 0) := by
    intro y hy
    rcases mem_image.mp hy with ⟨t, ht, rfl⟩
    have htr : t ∈ orderedTriples r := (mem_filter.mp ht).1
    have hgt := tripleVal_gt_last hG.strictMono htr
    simp only [orderedTriples, mem_filter, mem_product, mem_range] at htr
    have ha0i : a 0 ≤ a t.1 := hG.strictMono.monotone (Nat.zero_le t.1)
    have ha0l : a 0 ≤ a t.2.2 := hG.strictMono.monotone (Nat.zero_le t.2.2)
    have hj_le : a t.2.1 ≤ a (r - 1) := hG.strictMono.monotone (by omega)
    have hl_le : a t.2.2 ≤ a (r - 1) := hG.strictMono.monotone (by omega)
    rw [mem_Ioc]
    refine ⟨by omega, ?_⟩
    unfold tripleVal
    omega
  have ha0r : a 0 ≤ a (r - 1) := hG.strictMono.monotone (Nat.zero_le (r - 1))
  have hYr_card : Y_r.card ≤ 2 * (a (r - 1) - a 0) := by
    have h := card_le_card hYr_ioc
    rw [Nat.card_Ioc] at h
    omega
  have hfib : A_r.card = ∑ y ∈ Y_r, (A_r.filter (fun t => tripleVal a t = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => mem_image.mpr ⟨t, ht, rfl⟩)
  have hfib_le : ∑ y ∈ Y_r, (A_r.filter (fun t => tripleVal a t = y)).card ≤
      ∑ y ∈ Y_r, causalMult a n y := by
    apply Finset.sum_le_sum
    intro y _
    unfold causalMult
    apply card_le_card
    intro t ht
    rcases mem_filter.mp ht with ⟨htA, heq⟩
    exact mem_filter.mpr ⟨hsub_tri (mem_filter.mp htA).1, heq⟩
  have hdecomp : ∀ y ∈ Y_r, causalMult a n y = 1 + (causalMult a n y - 1) := by
    intro y hy
    have h1 := causalMult_pos hG (hYr_skip hy)
    omega
  have hsum_split : ∑ y ∈ Y_r, causalMult a n y = Y_r.card + ∑ y ∈ Y_r, (causalMult a n y - 1) := by
    rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hex_le : ∑ y ∈ Y_r, (causalMult a n y - 1) ≤ causalExcess a n :=
    Finset.sum_le_sum_of_subset hYr_skip
  have hAr_le : A_r.card ≤ 2 * (a (r - 1) - a 0) + causalExcess a n := by omega
  have htot : (orderedTriples r).card ≤
      2 * (a (r - 1) - a 0) + (overshootTriples a n).card + causalExcess a n := by omega
  have h6 := Nat.mul_le_mul_left 6 htot
  have htri_r := card_orderedTriples r
  omega

/-- Direct cubic compression bound for every `1 ≤ r ≤ n`:
`6 * (a n - a 0 - n) + (r + 1) * r * (r - 1) ≤ (n + 1) * n * (n - 1) + 12 * (a (r - 1) - a 0)`. -/
theorem greedy_cubic_compression_bound {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    6 * (a n - a 0 - n) + (r + 1) * r * (r - 1) ≤
      (n + 1) * n * (n - 1) + 12 * (a (r - 1) - a 0) := by
  have hacc := greedy_exact_accounting hG n
  have hcomp := greedy_compression_excess_bound hG hr1 hrn
  omega

/-- Upper-tail causal covering bound for any threshold `L ≥ a 0` and `n ≥ 1`:
every skipped integer in `(L, a n)` must be hit by a triple `(i, j, l)` with
`a i + L < 2 * a (n - 1)` and `L + a 0 < a j + a (n - 1)`, `j ≤ l`. -/
theorem greedy_upper_tail_bound {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n L : ℕ} (hn : 1 ≤ n) (hL0 : a 0 ≤ L) :
    let LowIdx := (range n).filter (fun i => a i + L < 2 * a (n - 1))
    let HighIdx := (range n).filter (fun j => L + a 0 < a j + a (n - 1))
    2 * (a n - L - 1 - n) ≤ LowIdx.card * HighIdx.card * (HighIdx.card + 1) := by
  intro LowIdx HighIdx
  let Top := (Ioo L (a n)).filter (fun y => y ∉ seqPrefix a n)
  let InPref := (Ioo L (a n)).filter (fun y => y ∈ seqPrefix a n)
  have hdisj : Disjoint Top InPref := by
    rw [disjoint_left]
    intro y h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : Top ∪ InPref = Ioo L (a n) := by
    ext y
    simp only [Top, InPref, mem_union, mem_filter]
    by_cases h : y ∈ seqPrefix a n <;> simp [h]
  have hInPref_le : InPref.card ≤ n := by
    have hsub : InPref ⊆ seqPrefix a n := fun y hy => (mem_filter.mp hy).2
    calc InPref.card ≤ (seqPrefix a n).card := card_le_card hsub
      _ = n := card_seqPrefix hG.strictMono n
  have hTop_ge : a n - L - 1 - n ≤ Top.card := by
    have htot := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, Nat.card_Ioo] at htot
    omega
  let HighPairs := (HighIdx ×ˢ HighIdx).filter (fun p => p.1 ≤ p.2)
  have hsub : Top ⊆ (LowIdx ×ˢ HighPairs).image (tripleVal a) := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hioo, hnot⟩
    rw [mem_Ioo] at hioo
    rcases greedy_global_skipped_witness hG (by omega) hioo.2 hnot with
      ⟨p, hp, q, hq, r, hr, _, hqr, hsum⟩
    rw [seqPrefix, mem_image] at hp hq hr
    rcases hp with ⟨i, hi, rfl⟩
    rcases hq with ⟨j, hj, rfl⟩
    rcases hr with ⟨l, hl, rfl⟩
    have hi_lt : i < n := mem_range.mp hi
    have hj_lt : j < n := mem_range.mp hj
    have hl_lt : l < n := mem_range.mp hl
    have hjl : j ≤ l := hG.strictMono.le_iff_le.mp hqr
    have ha0i : a 0 ≤ a i := hG.strictMono.monotone (Nat.zero_le i)
    have haj_le : a j ≤ a (n - 1) := hG.strictMono.monotone (by omega)
    have hal_le : a l ≤ a (n - 1) := hG.strictMono.monotone (by omega)
    have hiLow : i ∈ LowIdx := mem_filter.mpr ⟨hi, by omega⟩
    have hjHigh : j ∈ HighIdx := mem_filter.mpr ⟨hj, by omega⟩
    have hlHigh : l ∈ HighIdx := mem_filter.mpr ⟨hl, by omega⟩
    rw [mem_image]
    refine ⟨(i, j, l), mem_product.mpr ⟨hiLow, mem_filter.mpr ⟨mem_product.mpr ⟨hjHigh, hlHigh⟩,
      hjl⟩⟩, ?_⟩
    unfold tripleVal
    dsimp only
    omega
  have hTop_le : Top.card ≤ LowIdx.card * HighPairs.card := by
    calc Top.card ≤ ((LowIdx ×ˢ HighPairs).image (tripleVal a)).card := card_le_card hsub
      _ ≤ (LowIdx ×ˢ HighPairs).card := card_image_le
      _ = LowIdx.card * HighPairs.card := card_product LowIdx HighPairs
  have hHP : 2 * HighPairs.card = HighIdx.card * (HighIdx.card + 1) := card_pairs_le HighIdx
  have hmul : 2 * (a n - L - 1 - n) ≤ 2 * (LowIdx.card * HighPairs.card) := by omega
  have hrhs : 2 * (LowIdx.card * HighPairs.card) =
      LowIdx.card * HighIdx.card * (HighIdx.card + 1) := by
    calc 2 * (LowIdx.card * HighPairs.card) = LowIdx.card * (2 * HighPairs.card) := by ring
      _ = LowIdx.card * (HighIdx.card * (HighIdx.card + 1)) := by rw [hHP]
      _ = LowIdx.card * HighIdx.card * (HighIdx.card + 1) := by ring
  omega

#print axioms tripleVal_ne_term
#print axioms greedy_exact_accounting
#print axioms greedy_doubling_step_bound
#print axioms greedy_overshoot_block_bound
#print axioms greedy_cubic_saving_of_overshoot
#print axioms greedy_compression_excess_bound
#print axioms greedy_cubic_compression_bound
#print axioms greedy_upper_tail_bound

end SidonLower