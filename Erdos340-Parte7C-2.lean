import Mathlib

/-!
# Explicit Sub-1/6 Cubic Upper Bound for Greedy Sidon Sequences (Part 7C-2)

Self-contained formalization with zero `sorry`s, combining the verified lemmas
from Parts 7A, 7B, and 7C-1 (overshoot, compression, dual-cut upper tail, and
trapezoid maximization) to prove an explicit strict improvement on the classical
`n^3 / 6` ceiling for every causal greedy Sidon sequence (including Mian–Chowla):
- `greedy_sub_sixth_cubic_real`:
  `((a n - a 0 : ℕ) : ℝ) ≤ (1 / 6 - 1 / 4000000) * (n : ℝ) ^ 3` for all `n ≥ 100000`.
- `greedy_sub_sixth_cubic_nat`:
  `12000000 * (a n - a 0) ≤ 1999997 * n ^ 3` for all `n ≥ 100000`.
- `greedy_sub_sixth_cubic_asymptotic`:
  `((a n - a 0 : ℕ) : ℝ) / (n : ℝ) ^ 3 ≤ 1 / 6 - 1 / 4000000` for all `n ≥ 100000`.
-/

open Finset

namespace SidonLower

def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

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

structure IsGreedySidon (a : ℕ → ℕ) : Prop where
  strictMono : StrictMono a
  isSidon : IsSidonSet (Set.range a)
  minimal : ∀ k y, a k < y → y < a (k + 1) →
    ¬ IsSidonSet (insert y ((seqPrefix a (k + 1) : Finset ℕ) : Set ℕ))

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

def tripleVal (a : ℕ → ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  a t.2.1 + a t.2.2 - a t.1

def skippedSet (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Ico (a 0) (a n)).filter (fun y => y ∉ seqPrefix a n)

def activeTriples (a : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples n).filter (fun t => tripleVal a t < a n)

def overshootTriples (a : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples n).filter (fun t => a n < tripleVal a t)

def causalMult (a : ℕ → ℕ) (n y : ℕ) : ℕ :=
  ((orderedTriples n).filter (fun t => tripleVal a t = y)).card

def causalExcess (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ y ∈ skippedSet a n, (causalMult a n y - 1)

lemma tripleVal_gt_last {a : ℕ → ℕ} (hmono : StrictMono a)
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriples n) :
    a t.2.2 < tripleVal a t := by
  simp only [orderedTriples, mem_filter, mem_product, mem_range] at ht
  have hij : a t.1 < a t.2.1 := hmono ht.2.1
  have hjl : a t.2.1 ≤ a t.2.2 := hmono.monotone ht.2.2
  unfold tripleVal
  omega

lemma tripleVal_ne_term {a : ℕ → ℕ} (hG : IsGreedySidon a)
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

lemma greedy_exact_accounting {a : ℕ → ℕ} (hG : IsGreedySidon a) (n : ℕ) :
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

lemma greedy_cubic_saving_of_overshoot {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {m k n : ℕ} (hmk : m < k) (hjump : a n + a m < 2 * a k) :
    6 * (a n - a 0 - n) + 3 * (m + 1) * (n - k) * (n - k + 1) ≤ (n + 1) * n * (n - 1) := by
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
  have h6 : 3 * (m + 1) * (n - k) * (n - k + 1) ≤ 6 * (overshootTriples a n).card := by
    have hmul := Nat.mul_le_mul_left 6 hcard
    have hlhs : 6 * ((m + 1) * Q.card) = 3 * (m + 1) * (n - k) * (n - k + 1) := by
      calc 6 * ((m + 1) * Q.card) = 3 * (m + 1) * (2 * Q.card) := by ring
        _ = 3 * (m + 1) * ((n - k) * (n - k + 1)) := by rw [hQ]
        _ = 3 * (m + 1) * (n - k) * (n - k + 1) := by ring
    omega
  have hacc := greedy_exact_accounting hG n
  omega

lemma greedy_cubic_compression_bound {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    6 * (a n - a 0 - n) + (r + 1) * r * (r - 1) ≤
      (n + 1) * n * (n - 1) + 12 * (a (r - 1) - a 0) := by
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
  have htri_r := card_orderedTriples r
  have hacc := greedy_exact_accounting hG n
  omega

lemma tri_le_cube (n : ℕ) : (n + 1) * n * (n - 1) ≤ n ^ 3 := by
  cases n with
  | zero => simp
  | succ s =>
    have hsub : s + 1 - 1 = s := by omega
    rw [hsub]
    nlinarith

lemma tri_add_eq_cube (n : ℕ) : (n + 1) * n * (n - 1) + n = n ^ 3 := by
  cases n with
  | zero => simp
  | succ s =>
    have hsub : s + 1 - 1 = s := by omega
    rw [hsub]
    ring

lemma greedy_six_mul_le_cube {a : ℕ → ℕ} (hG : IsGreedySidon a) (m : ℕ) :
    6 * (a m - a 0) ≤ m ^ 3 + 6 * m := by
  have hacc := greedy_exact_accounting hG m
  have hcube := tri_le_cube m
  omega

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

def tailThresh (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  (3 * (a k - a 0) + 1) / 2

def lowCut (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((range k).filter (fun u => a u - a 0 ≤ tailThresh a k - (a k - a 0))).card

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

lemma greedy_lowCut_cubic_lb {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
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

lemma greedy_midCut_cubic_lb {a : ℕ → ℕ} (hG : IsGreedySidon a) (k : ℕ) :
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

lemma greedy_refined_upper_tail {a : ℕ → ℕ} (hG : IsGreedySidon a)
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

lemma trapezoid_max_real {β x0 z0 x z : ℝ}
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

lemma pow_three_le_pow_three {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 3 ≤ y ^ 3 := by
  have hy : 0 ≤ y := le_trans hx hxy
  have h : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  have hnn : 0 ≤ (y - x) * (y ^ 2 + y * x + x ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

lemma le_of_pow_three_le_pow_three {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) :
    x ≤ y := by
  by_contra hnot
  have hlt : y < x := lt_of_not_ge hnot
  have hxpos : 0 < x := lt_of_le_of_lt hy hlt
  have hdiff : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have hgt : 0 < (x - y) * (x ^ 2 + x * y + y ^ 2) :=
    mul_pos (by linarith) (by positivity)
  linarith

/-- Part 7C-2 (main theorem in `ℝ`): for every causal greedy Sidon sequence `a`
and every `n ≥ 100000`, `a n - a 0 ≤ (1/6 - 1/4000000) * n^3`. -/
theorem greedy_sub_sixth_cubic_real {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n : ℕ} (hn : 100000 ≤ n) :
    ((a n - a 0 : ℕ) : ℝ) ≤ (1 / 6 - 1 / 4000000) * (n : ℝ) ^ 3 := by
  set k := 399 * n / 400
  set m := n / 10
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_n : k < n := by omega
  have hmk : m < k := by omega
  have hN_ge : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hN_sq : (100000 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hN2_cu : (100000 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hN_cu : (10000000000 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by linarith
  have hn_tri := tri_le_cube n
  have hk_ub : (k : ℝ) ≤ (399 / 400 : ℝ) * (n : ℝ) := by
    have h : 400 * k ≤ 399 * n := by omega
    have hr : (400 : ℝ) * (k : ℝ) ≤ (399 : ℝ) * (n : ℝ) := by exact_mod_cast h
    linarith
  have hk_lb : (99749 / 100000 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
    have h : 399 * n ≤ 400 * k + 399 := by omega
    have hr : (399 : ℝ) * (n : ℝ) ≤ (400 : ℝ) * (k : ℝ) + 399 := by exact_mod_cast h
    linarith
  have hk_cu : (992488 / 1000000 : ℝ) * (n : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := by
    have hpow := pow_three_le_pow_three (by positivity) hk_lb
    have hnum : (992488 / 1000000 : ℝ) ≤ (99749 / 100000 : ℝ) ^ 3 := by norm_num
    have hmul : (992488 / 1000000 : ℝ) * (n : ℝ) ^ 3 ≤
        ((99749 / 100000 : ℝ) * (n : ℝ)) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith
  suffices h6 : 6 * ((a n - a 0 : ℕ) : ℝ) ≤ (1 - 3 / 2000000 : ℝ) * (n : ℝ) ^ 3 by
    linarith
  by_cases hlow : 10000 * (a k - a 0) ≤ 827 * n ^ 3
  · -- Case 1: Compression at r = k + 1
    have hcomp := greedy_cubic_compression_bound hG (r := k + 1) (n := n) (by omega) (by omega)
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1] at hcomp
    have hk3_le : k ^ 3 ≤ (k + 1 + 1) * (k + 1) * k := by nlinarith
    have hnat : 6 * (a n - a 0) + k ^ 3 ≤ n ^ 3 + 6 * n + 12 * (a k - a 0) := by omega
    have hreal : 6 * ((a n - a 0 : ℕ) : ℝ) + (k : ℝ) ^ 3 ≤
        (n : ℝ) ^ 3 + 6 * (n : ℝ) + 12 * ((a k - a 0 : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at h
      exact h
    have hfk_ub : 10000 * ((a k - a 0 : ℕ) : ℝ) ≤ 827 * (n : ℝ) ^ 3 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hlow
      push_cast at h
      exact h
    linarith
  · by_cases hov : a n + a m < 2 * a k
    · -- Case 2: Overshoot block from (m, k, n)
      have hsave := greedy_cubic_saving_of_overshoot hG hmk hov
      have hnat : 6 * (a n - a 0) + 3 * (m + 1) * (n - k) * (n - k + 1) ≤ n ^ 3 + 6 * n := by
        omega
      have hreal : 6 * ((a n - a 0 : ℕ) : ℝ) +
          3 * ((m : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + 1) ≤
          (n : ℝ) ^ 3 + 6 * (n : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at h
        exact h
      have hm1 : (n : ℝ) / 10 ≤ (m : ℝ) + 1 := by
        have h : n ≤ 10 * (m + 1) := by omega
        have hr : (n : ℝ) ≤ 10 * ((m : ℝ) + 1) := by exact_mod_cast h
        linarith
      have hnk : (n : ℝ) / 400 ≤ ((n - k : ℕ) : ℝ) := by
        have h : n ≤ 400 * (n - k) := by omega
        have hr : (n : ℝ) ≤ 400 * ((n - k : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      have hnk1 : (n : ℝ) / 400 ≤ ((n - k : ℕ) : ℝ) + 1 := by linarith
      have hp1 : ((n : ℝ) / 10) * ((n : ℝ) / 400) ≤ ((m : ℝ) + 1) * ((n - k : ℕ) : ℝ) :=
        mul_le_mul hm1 hnk (by positivity) (by positivity)
      have hp2 : (((n : ℝ) / 10) * ((n : ℝ) / 400)) * ((n : ℝ) / 400) ≤
          (((m : ℝ) + 1) * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) + 1) :=
        mul_le_mul hp1 hnk1 (by positivity) (by positivity)
      have hprod_lb : (3 / 1600000 : ℝ) * (n : ℝ) ^ 3 ≤
          3 * ((m : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + 1) := by
        have hrew : (3 / 1600000 : ℝ) * (n : ℝ) ^ 3 =
            3 * ((((n : ℝ) / 10) * ((n : ℝ) / 400)) * ((n : ℝ) / 400)) := by ring
        linarith
      linarith
    · -- Case 3: Dual-cut upper tail + trapezoid maximization
      have hfk_lb_nat : 827 * n ^ 3 < 10000 * (a k - a 0) := by omega
      have hfk_lb : (827 / 10000 : ℝ) * (n : ℝ) ^ 3 ≤ ((a k - a 0 : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (le_of_lt hfk_lb_nat)
        push_cast at h
        linarith
      have ha0k : a 0 ≤ a k := hG.strictMono.monotone (Nat.zero_le k)
      have ha0m : a 0 ≤ a m := hG.strictMono.monotone (Nat.zero_le m)
      have ha0n : a 0 ≤ a n := hG.strictMono.monotone (Nat.zero_le n)
      have h2fk_le : 2 * (a k - a 0) ≤ (a n - a 0) + (a m - a 0) := by omega
      have hn_cub := greedy_six_mul_le_cube hG n
      have hm_cub := greedy_six_mul_le_cube hG m
      have h12fk_nat : 12 * (a k - a 0) ≤ n ^ 3 + m ^ 3 + 6 * n + 6 * m := by omega
      have h12fk_r : 12 * ((a k - a 0 : ℕ) : ℝ) ≤
          (n : ℝ) ^ 3 + (m : ℝ) ^ 3 + 6 * (n : ℝ) + 6 * (m : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr h12fk_nat
        push_cast at h
        exact h
      have hm_ub : (m : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
        have h : 10 * m ≤ n := by omega
        have hr : (10 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        linarith
      have hm_cu : (m : ℝ) ^ 3 ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ 3 := by
        have hpow := pow_three_le_pow_three (Nat.cast_nonneg m) hm_ub
        have hrew : ((1 / 10 : ℝ) * (n : ℝ)) ^ 3 = (1 / 1000 : ℝ) * (n : ℝ) ^ 3 := by ring
        linarith
      set L0 := tailThresh a k
      set u0 := lowCut a k
      set w0 := midCut a k
      have huw : u0 ≤ w0 := lowCut_le_midCut hG.strictMono k
      have hwk : w0 ≤ k := midCut_le_k a k
      have h6L0 : 6 * (L0 : ℝ) ≤ (75075 / 100000 : ℝ) * (n : ℝ) ^ 3 + 6 * (n : ℝ) + 3 := by
        have h2L0 : 2 * L0 ≤ 3 * (a k - a 0) + 1 := by
          dsimp only [L0]; unfold tailThresh; omega
        have h2L0_r : 2 * (L0 : ℝ) ≤ 3 * ((a k - a 0 : ℕ) : ℝ) + 1 := by
          have h := (Nat.cast_le (α := ℝ)).mpr h2L0
          push_cast at h
          exact h
        linarith
      have hu0_lb : (628 / 1000 : ℝ) * (n : ℝ) ≤ (u0 : ℝ) := by
        have hnat := greedy_lowCut_cubic_lb hG k
        have hr : 3 * ((a k - a 0 : ℕ) : ℝ) ≤ (u0 : ℝ) ^ 3 + 6 * (u0 : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at h
          exact h
        have hu0_le_n : (u0 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_trans huw hwk) (le_of_lt hk_lt_n)
        have hnum : (628 / 1000 : ℝ) ^ 3 ≤ (248 / 1000 : ℝ) := by norm_num
        have hpow_le : ((628 / 1000 : ℝ) * (n : ℝ)) ^ 3 ≤ (u0 : ℝ) ^ 3 := by
          rw [mul_pow]
          have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
          linarith
        exact le_of_pow_three_le_pow_three (Nat.cast_nonneg u0) hpow_le
      have hw0_lb : (719 / 1000 : ℝ) * (n : ℝ) ≤ (w0 : ℝ) := by
        have hnat := greedy_midCut_cubic_lb hG k
        have hr : 9 * ((a k - a 0 : ℕ) : ℝ) ≤ 2 * (w0 : ℝ) ^ 3 + 12 * (w0 : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at h
          exact h
        have hw0_le_n : (w0 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans hwk (le_of_lt hk_lt_n)
        have hnum : 2 * (719 / 1000 : ℝ) ^ 3 ≤ (744 / 1000 : ℝ) := by norm_num
        have hpow_le : ((719 / 1000 : ℝ) * (n : ℝ)) ^ 3 ≤ (w0 : ℝ) ^ 3 := by
          rw [mul_pow]
          have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
          linarith
        exact le_of_pow_three_le_pow_three (Nat.cast_nonneg w0) hpow_le
      have hxz : (u0 : ℝ) / (n : ℝ) ≤ (w0 : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have huw_r : (u0 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast huw
        have hrew : (w0 : ℝ) / (n : ℝ) * (n : ℝ) = (w0 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hN_pos)
        linarith
      have hwk_r : (w0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hwk
      have htrap_norm := trapezoid_max_real
        (β := (399 / 400 : ℝ)) (x0 := (628 / 1000 : ℝ)) (z0 := (719 / 1000 : ℝ))
        (x := (u0 : ℝ) / (n : ℝ)) (z := (w0 : ℝ) / (n : ℝ))
        (by norm_num) (by norm_num)
        ((le_div_iff₀ hN_pos).mpr hu0_lb) hxz
        ((div_le_iff₀ hN_pos).mpr (by linarith))
        ((le_div_iff₀ hN_pos).mpr hw0_lb)
        (by norm_num) (by norm_num)
      have htrap_scaled :
          3 * (u0 : ℝ) * ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
            ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) ≤
          (241622 / 1000000 : ℝ) * (n : ℝ) ^ 3 := by
        have hconst : 3 * ((628 / 1000 : ℝ) * ((399 / 400 : ℝ) - (719 / 1000 : ℝ)) *
            ((399 / 400 : ℝ) + (719 / 1000 : ℝ) - 2 * (628 / 1000 : ℝ))) ≤
            (241622 / 1000000 : ℝ) := by norm_num
        have hmul := mul_le_mul_of_nonneg_left htrap_norm
          (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 3)
        have hlhs : 3 * (n : ℝ) ^ 3 *
            ((u0 : ℝ) / (n : ℝ) * ((399 / 400 : ℝ) - (w0 : ℝ) / (n : ℝ)) *
              ((399 / 400 : ℝ) + (w0 : ℝ) / (n : ℝ) - 2 * ((u0 : ℝ) / (n : ℝ)))) =
            3 * (u0 : ℝ) * ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
              ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) := by
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hN_pos
          have hu : (u0 : ℝ) / (n : ℝ) * (n : ℝ) = (u0 : ℝ) := div_mul_cancel₀ _ hne
          have hw : (w0 : ℝ) / (n : ℝ) * (n : ℝ) = (w0 : ℝ) := div_mul_cancel₀ _ hne
          calc 3 * (n : ℝ) ^ 3 *
                ((u0 : ℝ) / (n : ℝ) * ((399 / 400 : ℝ) - (w0 : ℝ) / (n : ℝ)) *
                  ((399 / 400 : ℝ) + (w0 : ℝ) / (n : ℝ) - 2 * ((u0 : ℝ) / (n : ℝ))))
              = 3 * ((u0 : ℝ) / (n : ℝ) * (n : ℝ)) *
                  ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ) / (n : ℝ) * (n : ℝ)) *
                  ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) / (n : ℝ) * (n : ℝ) -
                    2 * ((u0 : ℝ) / (n : ℝ) * (n : ℝ))) := by ring
            _ = 3 * (u0 : ℝ) * ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
                  ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) := by rw [hu, hw]
        rw [hlhs] at hmul
        have hrhs : 3 * (n : ℝ) ^ 3 *
            ((628 / 1000 : ℝ) * ((399 / 400 : ℝ) - (719 / 1000 : ℝ)) *
              ((399 / 400 : ℝ) + (719 / 1000 : ℝ) - 2 * (628 / 1000 : ℝ))) ≤
            (241622 / 1000000 : ℝ) * (n : ℝ) ^ 3 := by
          have hrew : 3 * (n : ℝ) ^ 3 *
              ((628 / 1000 : ℝ) * ((399 / 400 : ℝ) - (719 / 1000 : ℝ)) *
                ((399 / 400 : ℝ) + (719 / 1000 : ℝ) - 2 * (628 / 1000 : ℝ))) =
              (3 * ((628 / 1000 : ℝ) * ((399 / 400 : ℝ) - (719 / 1000 : ℝ)) *
                ((399 / 400 : ℝ) + (719 / 1000 : ℝ) - 2 * (628 / 1000 : ℝ)))) *
                (n : ℝ) ^ 3 := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
        linarith
      have htrap_mono :
          3 * (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) * ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) ≤
          3 * (u0 : ℝ) * ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
            ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) := by
        have huw_r : (u0 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast huw
        have h1 : ((k : ℝ) - (w0 : ℝ)) * ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) ≤
            ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
              ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * (u0 : ℝ))
        calc 3 * (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) * ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ))
            = (3 * (u0 : ℝ)) * (((k : ℝ) - (w0 : ℝ)) * ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ))) := by
              ring
          _ ≤ (3 * (u0 : ℝ)) * (((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
                ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ))) := h2
          _ = 3 * (u0 : ℝ) * ((399 / 400 : ℝ) * (n : ℝ) - (w0 : ℝ)) *
                ((399 / 400 : ℝ) * (n : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) := by ring
      have htrap_err : 3 * (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) ≤ 3 * (n : ℝ) ^ 2 := by
        have h1 : (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul
            (by exact_mod_cast le_trans (le_trans huw hwk) (le_of_lt hk_lt_n))
            (by linarith [show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast le_of_lt hk_lt_n,
                          Nat.cast_nonneg (α := ℝ) w0])
            (by linarith) (le_of_lt hN_pos)
        nlinarith
      have htail := greedy_refined_upper_tail hG (le_of_lt hk_lt_n)
      change 6 * (a n - (a 0 + L0) - 1 - n) + (k + 1) * k * (k - 1) ≤
        (n + 1) * n * (n - 1) + 3 * (u0 * (k - w0) * (k + w0 - 2 * u0 + 1)) at htail
      have hk_tri := tri_add_eq_cube k
      have hnat : 6 * (a n - a 0) + k ^ 3 ≤
          n ^ 3 + 6 * L0 + 6 + 6 * n + k +
            3 * (u0 * (k - w0) * (k + w0 - 2 * u0 + 1)) := by
        omega
      have hreal : 6 * ((a n - a 0 : ℕ) : ℝ) + (k : ℝ) ^ 3 ≤
          (n : ℝ) ^ 3 + 6 * (L0 : ℝ) + 6 + 6 * (n : ℝ) + (k : ℝ) +
            3 * ((u0 : ℝ) * (((k - w0 : ℕ) : ℝ)) * ((((k + w0 - 2 * u0 : ℕ) : ℝ)) + 1)) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at h
        exact h
      rw [Nat.cast_sub hwk, Nat.cast_sub (by omega : 2 * u0 ≤ k + w0)] at hreal
      push_cast at hreal
      have hsplit : 3 * ((u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) *
            ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ) + 1)) =
          3 * (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) * ((k : ℝ) + (w0 : ℝ) - 2 * (u0 : ℝ)) +
            3 * (u0 : ℝ) * ((k : ℝ) - (w0 : ℝ)) := by ring
      rw [hsplit] at hreal
      linarith

/-- Part 7C-2 (exact natural-number form):
`12000000 * (a n - a 0) ≤ 1999997 * n ^ 3` for all `n ≥ 100000`. -/
theorem greedy_sub_sixth_cubic_nat {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n : ℕ} (hn : 100000 ≤ n) :
    12000000 * (a n - a 0) ≤ 1999997 * n ^ 3 := by
  have hr := greedy_sub_sixth_cubic_real hG hn
  have h : ((12000000 * (a n - a 0) : ℕ) : ℝ) ≤ ((1999997 * n ^ 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp h

/-- Part 7C-2 (ratio form):
`((a n - a 0 : ℕ) : ℝ) / (n : ℝ) ^ 3 ≤ 1 / 6 - 1 / 4000000` for all `n ≥ 100000`. -/
theorem greedy_sub_sixth_cubic_asymptotic {a : ℕ → ℕ} (hG : IsGreedySidon a)
    {n : ℕ} (hn : 100000 ≤ n) :
    ((a n - a 0 : ℕ) : ℝ) / (n : ℝ) ^ 3 ≤ 1 / 6 - 1 / 4000000 := by
  have hr := greedy_sub_sixth_cubic_real hG hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact (div_le_iff₀ hpos).mpr hr

#print axioms greedy_sub_sixth_cubic_real
#print axioms greedy_sub_sixth_cubic_nat
#print axioms greedy_sub_sixth_cubic_asymptotic

end SidonLower