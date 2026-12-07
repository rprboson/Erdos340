import Mathlib

/-!
# Causal Greedy Axiom and Global Covering for Mian–Chowla Sequences (Part 7A)

Self-contained formalization with zero `sorry`s:
- `IsGreedySidon`: abstract causal greedy Sidon sequence (capturing Mian–Chowla).
- `greedy_skipped_witness`: every skipped `y ∈ (a k, a (k + 1))` has a causal
  3-term witness `p < q ≤ r` in `A_k` with `y + p = q + r` (midpoint collisions
  `2y = q + r` are impossible because `y > max A_k`).
- `greedy_skipped_mem_sum_posDiffs`: every skipped `y ∈ (a k, a (k + 1))` lies in
  `A_k + (A_k - A_k)^+`.
- `greedy_global_skipped_witness`: global causal covering of `[a 0, a n) \ A_{n-1}`.
- `greedy_gap_le_cubic` / `greedy_cubic_upper_bound`:
  exact natural-number local gap bound `6 * (a (k + 1) - a k - 1) ≤ (k + 2) * (k + 1) * k`
  and global cubic bound `6 * (a n - a 0 - n) ≤ (n + 1) * n * (n - 1)`.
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

/-- The set of positive pairwise differences `(A - A)^+`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)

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

/-- Causal 3-term witness: every skipped integer `y ∈ (a k, a (k + 1))` admits
`p, q, r ∈ {a 0, ..., a k}` with `p < q ≤ r` and `y + p = q + r`. -/
theorem greedy_skipped_witness {a : ℕ → ℕ} (hG : IsGreedySidon a)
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

/-- Every skipped integer `y ∈ (a k, a (k + 1))` lies in `A_k + (A_k - A_k)^+`. -/
theorem greedy_skipped_mem_sum_posDiffs {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {k y : ℕ} (h1 : a k < y) (h2 : y < a (k + 1)) :
    ∃ r ∈ seqPrefix a (k + 1), ∃ d ∈ posDiffs (seqPrefix a (k + 1)), y = r + d := by
  rcases greedy_skipped_witness hG h1 h2 with ⟨p, hp, q, hq, r, hr, hpq, _, hsum⟩
  refine ⟨r, hr, q - p, ?_, by omega⟩
  rw [posDiffs, mem_image]
  exact ⟨(q, p), mem_filter.mpr ⟨mem_product.mpr ⟨hq, hp⟩, hpq⟩, rfl⟩

/-- Global causal covering: every integer `y ∈ [a 0, a n) \ {a 0, ..., a (n - 1)}`
has a causal 3-term witness `p < q ≤ r` in `{a 0, ..., a (n - 1)}` with `y + p = q + r`. -/
theorem greedy_global_skipped_witness {a : ℕ → ℕ} (hG : IsGreedySidon a)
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

/-- Local causal gap bound: `6 * (a (k + 1) - a k - 1) ≤ (k + 2) * (k + 1) * k`. -/
theorem greedy_gap_le_cubic {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
    6 * (a (k + 1) - a k - 1) ≤ (k + 2) * (k + 1) * k := by
  let Gap := Ioo (a k) (a (k + 1))
  have hsub : Gap ⊆ (orderedTriples (k + 1)).image (fun t => a t.2.1 + a t.2.2 - a t.1) := by
    intro y hy
    rw [mem_Ioo] at hy
    rcases greedy_skipped_witness hG hy.1 hy.2 with ⟨p, hp, q, hq, r, hr, hpq, hqr, hsum⟩
    rw [seqPrefix, mem_image] at hp hq hr
    rcases hp with ⟨i, hi, rfl⟩
    rcases hq with ⟨j, hj, rfl⟩
    rcases hr with ⟨l, hl, rfl⟩
    have hij : i < j := hG.strictMono.lt_iff_lt.mp hpq
    have hjl : j ≤ l := hG.strictMono.le_iff_le.mp hqr
    have hy_eq : y = a j + a l - a i := by omega
    rw [mem_image]
    refine ⟨(i, j, l), mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hl⟩⟩, hij, hjl⟩, ?_⟩
    dsimp only
    exact hy_eq.symm
  have hcard : Gap.card ≤ (orderedTriples (k + 1)).card :=
    le_trans (card_le_card hsub) card_image_le
  have hGap_card : Gap.card = a (k + 1) - a k - 1 := by
    simp only [Gap, Nat.card_Ioo]
  have htri := card_orderedTriples (k + 1)
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub1] at htri
  have hmul : 6 * Gap.card ≤ 6 * (orderedTriples (k + 1)).card :=
    Nat.mul_le_mul_left 6 hcard
  have htri' : 6 * (orderedTriples (k + 1)).card = (k + 2) * (k + 1) * k := by
    simpa [Nat.add_sub_cancel] using htri
  omega

/-- Exact global cubic upper bound for every causal greedy Sidon sequence:
`6 * (a n - a 0 - n) ≤ (n + 1) * n * (n - 1)` (giving `a n ≤ n^3 / 6 + O(n^2)`). -/
theorem greedy_cubic_upper_bound {a : ℕ → ℕ} (hG : IsGreedySidon a) (n : ℕ) :
    6 * (a n - a 0 - n) ≤ (n + 1) * n * (n - 1) := by
  let Skipped := (Ico (a 0) (a n)).filter (fun y => y ∉ seqPrefix a n)
  have hpref_sub : seqPrefix a n ⊆ Ico (a 0) (a n) := by
    intro x hx
    rw [seqPrefix, mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    rw [mem_Ico]
    exact ⟨hG.strictMono.monotone (Nat.zero_le i), hG.strictMono hi⟩
  have hdisj : Disjoint Skipped (seqPrefix a n) := by
    rw [disjoint_left]
    intro y h1 h2
    exact (mem_filter.mp h1).2 h2
  have hunion : Skipped ∪ seqPrefix a n = Ico (a 0) (a n) := by
    ext y
    simp only [Skipped, mem_union, mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact hpref_sub hy
    · intro hy
      by_cases hm : y ∈ seqPrefix a n
      · right; exact hm
      · left; exact ⟨hy, hm⟩
  have hSkip_card : Skipped.card = a n - a 0 - n := by
    have htot := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_seqPrefix hG.strictMono n, Nat.card_Ico] at htot
    omega
  have hsub : Skipped ⊆ (orderedTriples n).image (fun t => a t.2.1 + a t.2.2 - a t.1) := by
    intro y hy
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
    have hy_eq : y = a j + a l - a i := by omega
    rw [mem_image]
    refine ⟨(i, j, l), mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hl⟩⟩, hij, hjl⟩, ?_⟩
    dsimp only
    exact hy_eq.symm
  have hcard : Skipped.card ≤ (orderedTriples n).card :=
    le_trans (card_le_card hsub) card_image_le
  have htri := card_orderedTriples n
  have hmul : 6 * Skipped.card ≤ 6 * (orderedTriples n).card :=
    Nat.mul_le_mul_left 6 hcard
  omega

#print axioms greedy_skipped_witness
#print axioms greedy_skipped_mem_sum_posDiffs
#print axioms greedy_global_skipped_witness
#print axioms greedy_gap_le_cubic
#print axioms greedy_cubic_upper_bound

end SidonLower