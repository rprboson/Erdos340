import Mathlib

/-!
# Dual-Cut Upper-Tail Covering and Trapezoid Maximization (Part 7C-1)

Self-contained formalization with zero `sorry`s, preparing the strict sub-1/6
cubic bound in Part 7C-2:
- `greedy_lowCut_cubic_lb`: `3 * (a k - a 0) ≤ u0 ^ 3 + 6 * u0`.
- `greedy_midCut_cubic_lb`: `9 * (a k - a 0) ≤ 2 * w0 ^ 3 + 12 * w0`.
- `greedy_refined_upper_tail`: exact dual-cut upper-tail covering bound in `ℕ`,
  `6 * (a n - (a 0 + L0) - 1 - n) + (k + 1) * k * (k - 1) ≤
    (n + 1) * n * (n - 1) + 3 * (u0 * (k - w0) * (k + w0 - 2 * u0 + 1))`.
- `trapezoid_max_real`: algebraic upper bound for `x * (β - z) * (β + z - 2 * x)`.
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

/-- Target integer blocked by an ordered triple `t = (i, j, l)`: `a j + a l - a i`. -/
def tripleVal (a : ℕ → ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  a t.2.1 + a t.2.2 - a t.1

/-- Global cubic upper bound from Part 7A. -/
lemma greedy_cubic_upper_bound {a : ℕ → ℕ} (hG : IsGreedySidon a) (n : ℕ) :
    6 * (a n - a 0 - n) ≤ (n + 1) * n * (n - 1) := by
  let Skipped := (Ico (a 0) (a n)).filter (fun y => y ∉ seqPrefix a n)
  have hpref_sub : seqPrefix a n ⊆ Ico (a 0) (a n) := by
    intro x hx
    rw [seqPrefix, mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact mem_Ico.mpr ⟨hG.strictMono.monotone (Nat.zero_le i), hG.strictMono hi⟩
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
  have hsub : Skipped ⊆ (orderedTriples n).image (tripleVal a) := by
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
    rw [mem_image]
    refine ⟨(i, j, l), mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hl⟩⟩, hij, hjl⟩,
      ?_⟩
    unfold tripleVal
    dsimp only
    omega
  have hcard : Skipped.card ≤ (orderedTriples n).card :=
    le_trans (card_le_card hsub) card_image_le
  have htri := card_orderedTriples n
  have hmul : 6 * Skipped.card ≤ 6 * (orderedTriples n).card :=
    Nat.mul_le_mul_left 6 hcard
  omega

/-- Clean cubic upper bound without subtraction: `6 * (a m - a 0) ≤ m ^ 3 + 6 * m`. -/
lemma greedy_six_mul_le_cube {a : ℕ → ℕ} (hG : IsGreedySidon a) (m : ℕ) :
    6 * (a m - a 0) ≤ m ^ 3 + 6 * m := by
  have h := greedy_cubic_upper_bound hG m
  have hcube : (m + 1) * m * (m - 1) ≤ m ^ 3 := by
    cases m with
    | zero => simp
    | succ s =>
      have hsub : s + 1 - 1 = s := by omega
      rw [hsub]
      nlinarith
  omega

/-- Any downward-closed subset of `range k` equals `range` of its cardinality. -/
lemma downward_closed_eq_range {k : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ u v, u < v → v < k → P v → P u) :
    (range k).filter P = range ((range k).filter P).card := by
  set s := (range k).filter P
  have hsub : s ⊆ range s.card := by
    intro x hx
    rw [mem_range]
    by_contra hge
    have hxk : x < k := mem_range.mp (mem_filter.mp hx).1
    have hPx : P x := (mem_filter.mp hx).2
    have hrsub : range (x + 1) ⊆ s := by
      intro u hu
      rw [mem_range] at hu
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      by_cases hux : u = x
      · rwa [hux]
      · exact hdown u x (by omega) hxk hPx
    have hcard := card_le_card hrsub
    rw [card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_range])

/-- Exact trapezoid count for `{(j, l) ∈ [u0, k) × [w0, k) : j ≤ l}` when `u0 ≤ w0 ≤ k`:
`2 * |Trapezoid| = (k - w0) * (k + w0 - 2 * u0 + 1)`. -/
lemma card_upper_trapezoid {u0 w0 k : ℕ} (huw : u0 ≤ w0) (hwk : w0 ≤ k) :
    2 * (((Ico u0 k) ×ˢ (Ico w0 k)).filter (fun p => p.1 ≤ p.2)).card =
      (k - w0) * (k + w0 - 2 * u0 + 1) := by
  induction k with
  | zero =>
    have hw0 : w0 = 0 := by omega
    have hu0 : u0 = 0 := by omega
    subst hw0; subst hu0; simp
  | succ m ih =>
    by_cases hwm : w0 = m + 1
    · subst hwm
      have hemp : ((Ico u0 (m + 1)) ×ˢ (Ico (m + 1) (m + 1))).filter (fun p => p.1 ≤ p.2) = ∅ := by
        ext ⟨j, l⟩
        simp only [mem_filter, mem_product, mem_Ico, notMem_empty, iff_false]
        omega
      rw [hemp]
      simp
    · have hwm' : w0 ≤ m := by omega
      have hih := ih hwm'
      let Old := ((Ico u0 m) ×ˢ (Ico w0 m)).filter (fun p => p.1 ≤ p.2)
      let New := (Icc u0 m).image (fun j => (j, m))
      have hdisj : Disjoint Old New := by
        rw [disjoint_left]
        rintro ⟨j, l⟩ h1 h2
        simp only [Old, New, mem_filter, mem_product, mem_Ico, mem_image, mem_Icc,
          Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨j', _, rfl, rfl⟩
        omega
      have hunion : Old ∪ New = ((Ico u0 (m + 1)) ×ˢ (Ico w0 (m + 1))).filter (fun p => p.1 ≤ p.2) := by
        ext ⟨j, l⟩
        simp only [Old, New, mem_union, mem_filter, mem_product, mem_Ico, mem_image, mem_Icc,
          Prod.mk.injEq]
        constructor
        · rintro (⟨⟨⟨hj1, hj2⟩, ⟨hl1, hl2⟩⟩, hjl⟩ | ⟨j', ⟨hj1, hj2⟩, rfl, rfl⟩)
          · exact ⟨⟨⟨hj1, by omega⟩, ⟨hl1, by omega⟩⟩, hjl⟩
          · exact ⟨⟨⟨hj1, by omega⟩, ⟨hwm', by omega⟩⟩, hj2⟩
        · rintro ⟨⟨⟨hj1, hj2⟩, ⟨hl1, hl2⟩⟩, hjl⟩
          by_cases hlm : l = m
          · subst hlm
            right; exact ⟨j, ⟨hj1, hjl⟩, rfl, rfl⟩
          · left; exact ⟨⟨⟨hj1, by omega⟩, ⟨hl1, by omega⟩⟩, hjl⟩
      have hNew : New.card = m + 1 - u0 := by
        rw [card_image_of_injective _ (fun _ _ h => by simpa using h), Nat.card_Icc]
      have hcard : (((Ico u0 (m + 1)) ×ˢ (Ico w0 (m + 1))).filter (fun p => p.1 ≤ p.2)).card =
          Old.card + (m + 1 - u0) := by
        rw [← hunion, card_union_of_disjoint hdisj, hNew]
      rw [hcard]
      set d := m - w0
      set e := w0 - u0
      have h1 : m + 1 - u0 = d + e + 1 := by omega
      have h2 : m + 1 - w0 = d + 1 := by omega
      have h3 : m + 1 + w0 - 2 * u0 + 1 = d + 2 * e + 2 := by omega
      have h4 : m + w0 - 2 * u0 + 1 = d + 2 * e + 1 := by omega
      rw [h1, h2, h3]
      change 2 * Old.card = d * (m + w0 - 2 * u0 + 1) at hih
      rw [h4] at hih
      nlinarith

/-- Threshold `L₀ = ⌊(3 * (a k - a 0) + 1) / 2⌋` for the dual-cut upper-tail bound. -/
def tailThresh (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  (3 * (a k - a 0) + 1) / 2

/-- Lower cut `u₀ = |{u < k : a u - a 0 ≤ L₀ - (a k - a 0)}|`. -/
def lowCut (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((range k).filter (fun u => a u - a 0 ≤ tailThresh a k - (a k - a 0))).card

/-- Mid cut `w₀ = |{u < k : 2 * (a u - a 0) ≤ L₀}|`. -/
def midCut (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((range k).filter (fun u => 2 * (a u - a 0) ≤ tailThresh a k)).card

lemma lowCut_eq_range {a : ℕ → ℕ} (hmono : StrictMono a) (k : ℕ) :
    (range k).filter (fun u => a u - a 0 ≤ tailThresh a k - (a k - a 0)) =
      range (lowCut a k) := by
  apply downward_closed_eq_range
  intro u v huv _ hPv
  have hav : a u < a v := hmono huv
  omega

lemma midCut_eq_range {a : ℕ → ℕ} (hmono : StrictMono a) (k : ℕ) :
    (range k).filter (fun u => 2 * (a u - a 0) ≤ tailThresh a k) =
      range (midCut a k) := by
  apply downward_closed_eq_range
  intro u v huv _ hPv
  have hav : a u < a v := hmono huv
  omega

lemma lowCut_le_midCut {a : ℕ → ℕ} (hmono : StrictMono a) (k : ℕ) :
    lowCut a k ≤ midCut a k := by
  cases k with
  | zero => simp [lowCut, midCut]
  | succ m =>
    have hpos : a 0 < a (m + 1) := hmono (Nat.zero_lt_succ m)
    unfold lowCut midCut
    apply card_le_card
    intro u hu
    rcases mem_filter.mp hu with ⟨huR, huL⟩
    refine mem_filter.mpr ⟨huR, ?_⟩
    unfold tailThresh at huL ⊢
    omega

lemma midCut_le_k (a : ℕ → ℕ) (k : ℕ) : midCut a k ≤ k := by
  calc midCut a k ≤ (range k).card := card_le_card (filter_subset _ _)
    _ = k := card_range k

/-- Unconditional cubic lower bound on `lowCut a k`:
`3 * (a k - a 0) ≤ (lowCut a k) ^ 3 + 6 * (lowCut a k)`. -/
theorem greedy_lowCut_cubic_lb {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
    3 * (a k - a 0) ≤ (lowCut a k) ^ 3 + 6 * (lowCut a k) := by
  set u0 := lowCut a k
  have hu0_le : u0 ≤ k := le_trans (lowCut_le_midCut hG.strictMono k) (midCut_le_k a k)
  by_cases hlt : u0 < k
  · have hnot : u0 ∉ (range k).filter (fun u => a u - a 0 ≤ tailThresh a k - (a k - a 0)) := by
      rw [lowCut_eq_range hG.strictMono k]
      simp [u0]
    have hgt : tailThresh a k - (a k - a 0) < a u0 - a 0 := by
      by_contra hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩)
    have h2 : a k - a 0 ≤ 2 * (a u0 - a 0) := by
      unfold tailThresh at hgt
      omega
    have hcub := greedy_six_mul_le_cube hG u0
    omega
  · have heq : u0 = k := by omega
    rw [heq]
    have hcub := greedy_six_mul_le_cube hG k
    omega

/-- Unconditional cubic lower bound on `midCut a k`:
`9 * (a k - a 0) ≤ 2 * (midCut a k) ^ 3 + 12 * (midCut a k)`. -/
theorem greedy_midCut_cubic_lb {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
    9 * (a k - a 0) ≤ 2 * (midCut a k) ^ 3 + 12 * (midCut a k) := by
  set w0 := midCut a k
  have hw0_le : w0 ≤ k := midCut_le_k a k
  by_cases hlt : w0 < k
  · have hnot : w0 ∉ (range k).filter (fun u => 2 * (a u - a 0) ≤ tailThresh a k) := by
      rw [midCut_eq_range hG.strictMono k]
      simp [w0]
    have hgt : tailThresh a k < 2 * (a w0 - a 0) := by
      by_contra hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩)
    have h4 : 3 * (a k - a 0) ≤ 4 * (a w0 - a 0) := by
      unfold tailThresh at hgt
      omega
    have hcub := greedy_six_mul_le_cube hG w0
    omega
  · have heq : w0 = k := by omega
    rw [heq]
    have hcub := greedy_six_mul_le_cube hG k
    omega

/-- Exact dual-cut upper-tail covering bound in `ℕ` for every `k ≤ n`:
`6 * (a n - (a 0 + tailThresh a k) - 1 - n) + (k + 1) * k * (k - 1) ≤
  (n + 1) * n * (n - 1) + 3 * (lowCut a k * (k - midCut a k) * (k + midCut a k - 2 * lowCut a k + 1))`. -/
theorem greedy_refined_upper_tail {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {k n : ℕ} (hkn : k ≤ n) :
    6 * (a n - (a 0 + tailThresh a k) - 1 - n) + (k + 1) * k * (k - 1) ≤
      (n + 1) * n * (n - 1) +
        3 * (lowCut a k * (k - midCut a k) * (k + midCut a k - 2 * lowCut a k + 1)) := by
  set L0 := tailThresh a k
  set u0 := lowCut a k
  set w0 := midCut a k
  have huw : u0 ≤ w0 := lowCut_le_midCut hG.strictMono k
  have hwk : w0 ≤ k := midCut_le_k a k
  let Top := (Ioo (a 0 + L0) (a n)).filter (fun y => y ∉ seqPrefix a n)
  let InPref := (Ioo (a 0 + L0) (a n)).filter (fun y => y ∈ seqPrefix a n)
  have hdisjT : Disjoint Top InPref := by
    rw [disjoint_left]
    intro y h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunionT : Top ∪ InPref = Ioo (a 0 + L0) (a n) := by
    ext y
    simp only [Top, InPref, mem_union, mem_filter]
    by_cases h : y ∈ seqPrefix a n <;> simp [h]
  have hInPref_le : InPref.card ≤ n := by
    have hsub : InPref ⊆ seqPrefix a n := fun y hy => (mem_filter.mp hy).2
    calc InPref.card ≤ (seqPrefix a n).card := card_le_card hsub
      _ = n := card_seqPrefix hG.strictMono n
  have hTop_ge : a n - (a 0 + L0) - 1 - n ≤ Top.card := by
    have htot := congrArg Finset.card hunionT
    rw [card_union_of_disjoint hdisjT, Nat.card_Ioo] at htot
    omega
  let Trap := ((Ico u0 k) ×ˢ (Ico w0 k)).filter (fun p => p.1 ≤ p.2)
  let EarlyBox := (range u0) ×ˢ Trap
  let Late := orderedTriples n \ orderedTriples k
  have hsub_tri : orderedTriples k ⊆ orderedTriples n := by
    rintro ⟨i, j, l⟩ ht
    simp only [orderedTriples, mem_filter, mem_product, mem_range] at ht ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, ht.2⟩
  have hTop_sub : Top ⊆ (EarlyBox ∪ Late).image (tripleVal a) := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hioo, hnot⟩
    rw [mem_Ioo] at hioo
    rcases greedy_global_skipped_witness hG (by omega) hioo.2 hnot with
      ⟨p, hp, q, hq, r, hr, hpq, hqr, hsum⟩
    rw [seqPrefix, mem_image] at hp hq hr
    rcases hp with ⟨i, hi, rfl⟩
    rcases hq with ⟨j, hj, rfl⟩
    rcases hr with ⟨l, hl, rfl⟩
    have hij : i < j := hG.strictMono.lt_iff_lt.mp hpq
    have hjl : j ≤ l := hG.strictMono.le_iff_le.mp hqr
    have ht_mem : (i, j, l) ∈ orderedTriples n :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hl⟩⟩, hij, hjl⟩
    have hval : tripleVal a (i, j, l) = y := by
      unfold tripleVal; dsimp only; omega
    rw [mem_image]
    refine ⟨(i, j, l), ?_, hval⟩
    by_cases htk : (i, j, l) ∈ orderedTriples k
    · apply mem_union_left
      simp only [orderedTriples, mem_filter, mem_product, mem_range] at htk
      have hi_k : i < k := htk.1.1
      have hj_k : j < k := htk.1.2.1
      have hl_k : l < k := htk.1.2.2
      have ha0i : a 0 ≤ a i := hG.strictMono.monotone (Nat.zero_le i)
      have ha0j : a 0 ≤ a j := hG.strictMono.monotone (Nat.zero_le j)
      have ha0l : a 0 ≤ a l := hG.strictMono.monotone (Nat.zero_le l)
      have ha0k : a 0 ≤ a k := hG.strictMono.monotone (Nat.zero_le k)
      have haj_k : a j ≤ a k := hG.strictMono.monotone (le_of_lt hj_k)
      have hal_k : a l ≤ a k := hG.strictMono.monotone (le_of_lt hl_k)
      have hajl : a j ≤ a l := hG.strictMono.monotone hjl
      have hbi : a i - a 0 ≤ L0 - (a k - a 0) := by
        have h3 : 3 * (a k - a 0) ≤ 2 * L0 := by
          dsimp only [L0]; unfold tailThresh; omega
        omega
      have hi_u0 : i ∈ range u0 := by
        rw [← lowCut_eq_range hG.strictMono k]
        exact mem_filter.mpr ⟨mem_range.mpr hi_k, hbi⟩
      have hj_not : j ∉ range u0 := by
        rw [← lowCut_eq_range hG.strictMono k]
        intro hm
        have hle := (mem_filter.mp hm).2
        omega
      have hl_not : l ∉ range w0 := by
        rw [← midCut_eq_range hG.strictMono k]
        intro hm
        have hle := (mem_filter.mp hm).2
        omega
      rw [mem_range] at hj_not hl_not
      have hj_ge : u0 ≤ j := by omega
      have hl_ge : w0 ≤ l := by omega
      exact mem_product.mpr ⟨hi_u0, mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hj_ge, hj_k⟩,
        mem_Ico.mpr ⟨hl_ge, hl_k⟩⟩, hjl⟩⟩
    · exact mem_union_right EarlyBox (mem_sdiff.mpr ⟨ht_mem, htk⟩)
  have hTop_le : Top.card ≤ EarlyBox.card + Late.card := by
    calc Top.card ≤ ((EarlyBox ∪ Late).image (tripleVal a)).card := card_le_card hTop_sub
      _ ≤ (EarlyBox ∪ Late).card := card_image_le
      _ ≤ EarlyBox.card + Late.card := card_union_le EarlyBox Late
  have hLate : Late.card + (orderedTriples k).card = (orderedTriples n).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hsub_tri]
  have hEarly : EarlyBox.card = u0 * Trap.card := by
    rw [card_product, card_range]
  have hTrap : 2 * Trap.card = (k - w0) * (k + w0 - 2 * u0 + 1) :=
    card_upper_trapezoid huw hwk
  have h6Early : 6 * EarlyBox.card = 3 * (u0 * (k - w0) * (k + w0 - 2 * u0 + 1)) := by
    rw [hEarly]
    calc 6 * (u0 * Trap.card) = 3 * (u0 * (2 * Trap.card)) := by ring
      _ = 3 * (u0 * ((k - w0) * (k + w0 - 2 * u0 + 1))) := by rw [hTrap]
      _ = 3 * (u0 * (k - w0) * (k + w0 - 2 * u0 + 1)) := by ring
  have htri_n := card_orderedTriples n
  have htri_k := card_orderedTriples k
  omega

/-- Algebraic maximization of the normalized trapezoid volume `x * (β - z) * (β + z - 2 * x)`
on `x0 ≤ x ≤ z ≤ β` with `z0 ≤ z`, `x0 ≤ z0`, `2 * β ≤ 3 * z0`, and `β + z0 ≤ 4 * x0`. -/
theorem trapezoid_max_real {β x0 z0 x z : ℝ}
    (hx0 : 0 ≤ x0) (hx0z0 : x0 ≤ z0) (hx : x0 ≤ x) (hxz : x ≤ z) (hz : z ≤ β)
    (hz0 : z0 ≤ z) (hz0_lb : 2 * β ≤ 3 * z0) (h4x0 : β + z0 ≤ 4 * x0) :
    x * (β - z) * (β + z - 2 * x) ≤ x0 * (β - z0) * (β + z0 - 2 * x0) := by
  by_cases hle : x ≤ z0
  · have hstep1 : x * (β - z) * (β + z - 2 * x) ≤ x * (β - z0) * (β + z0 - 2 * x) := by
      have hid : x * (β - z0) * (β + z0 - 2 * x) - x * (β - z) * (β + z - 2 * x) =
          x * (z - z0) * (z + z0 - 2 * x) := by ring
      have hnn : 0 ≤ x * (z - z0) * (z + z0 - 2 * x) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hstep2 : x * (β - z0) * (β + z0 - 2 * x) ≤ x0 * (β - z0) * (β + z0 - 2 * x0) := by
      have hid : x0 * (β - z0) * (β + z0 - 2 * x0) - x * (β - z0) * (β + z0 - 2 * x) =
          (β - z0) * (x - x0) * (2 * x + 2 * x0 - β - z0) := by ring
      have hnn : 0 ≤ (β - z0) * (x - x0) * (2 * x + 2 * x0 - β - z0) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    linarith
  · have hgt : z0 < x := by linarith
    have hstep1 : x * (β - z) * (β + z - 2 * x) ≤ x * (β - x) ^ 2 := by
      have hid : x * (β - x) ^ 2 - x * (β - z) * (β + z - 2 * x) = x * (z - x) ^ 2 := by ring
      have hnn : 0 ≤ x * (z - x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hstep2 : x * (β - x) ^ 2 ≤ z0 * (β - z0) ^ 2 := by
      set u := β - x
      set v := β - z0
      have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
      have huv : u ≤ v := by dsimp only [u, v]; linarith
      have hv_ub : 3 * v ≤ β := by dsimp only [v]; linarith
      have hβ_nn : 0 ≤ β := by linarith
      have hid : z0 * (β - z0) ^ 2 - x * (β - x) ^ 2 =
          (v - u) * (β * (v + u) - (v ^ 2 + v * u + u ^ 2)) := by
        dsimp only [u, v]; ring
      have hv2 : 3 * v ^ 2 ≤ β * v := by nlinarith
      have hvu : 3 * (v * u) ≤ β * u := by nlinarith
      have hu2 : 3 * u ^ 2 ≤ β * u := by nlinarith
      have hfac : 0 ≤ β * (v + u) - (v ^ 2 + v * u + u ^ 2) := by
        have hβv : 0 ≤ β * v := mul_nonneg hβ_nn (by linarith)
        have hβu : 0 ≤ β * u := mul_nonneg hβ_nn hu_nn
        linarith
      have hnn : 0 ≤ (v - u) * (β * (v + u) - (v ^ 2 + v * u + u ^ 2)) :=
        mul_nonneg (by linarith) hfac
      linarith
    have hstep3 : z0 * (β - z0) ^ 2 ≤ x0 * (β - z0) * (β + z0 - 2 * x0) := by
      have hid : x0 * (β - z0) * (β + z0 - 2 * x0) - z0 * (β - z0) ^ 2 =
          (β - z0) * (z0 - x0) * (2 * x0 + z0 - β) := by ring
      have hpos : 0 ≤ 2 * x0 + z0 - β := by linarith
      have hnn : 0 ≤ (β - z0) * (z0 - x0) * (2 * x0 + z0 - β) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpos
      linarith
    linarith

#print axioms greedy_lowCut_cubic_lb
#print axioms greedy_midCut_cubic_lb
#print axioms greedy_refined_upper_tail
#print axioms trapezoid_max_real

end SidonLower