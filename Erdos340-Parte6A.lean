import Mathlib

/-!
# Second-Moment Blocking Bound for Sidon Sets (Part 6A)

Self-contained formalization with zero `sorry`s:
- `sidon_blocking_bound`: exact integer second-moment blocking inequality for any
  unblocked candidate set `X ⊆ (N, M₂]`:
  `|X| * (3 * |A|^2 - |A| - 2 * M₂) ≤ (2 * M₂ - |A| * (|A| - 1)) * (|A| - 1)`.
- `sidon_blocking_div_bound`: explicit real division form whenever
  `2 * M₂ < 3 * |A|^2 - |A|` (the `c < 3/2` regime).
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- Version-proof partition of cardinality by a decidable predicate. -/
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [mem_union, mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← card_union_of_disjoint hdisj, hunion]

/-- Version-proof discrete Cauchy–Schwarz inequality on `ℤ`. -/
lemma sq_sum_le_card_mul_sum_sq_int {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℤ) * (f i) ^ 2 - (2 * f i) * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i _
    have hexp : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, (2 * f i) * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

/-- Positive differences in a Sidon set uniquely determine their endpoints. -/
lemma sidon_sub_inj {A : Finset ℕ} (hSidon : IsSidonSet (A : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h1 : b₁ < a₁) (h2 : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁' : a₁ ∈ (A : Set ℕ) := Finset.mem_coe.mpr ha₁
  have hb₁' : b₁ ∈ (A : Set ℕ) := Finset.mem_coe.mpr hb₁
  have ha₂' : a₂ ∈ (A : Set ℕ) := Finset.mem_coe.mpr ha₂
  have hb₂' : b₂ ∈ (A : Set ℕ) := Finset.mem_coe.mpr hb₂
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases le_total a₁ b₂ with hle1 | hle1 <;> rcases le_total a₂ b₁ with hle2 | hle2
  · have ⟨h, _⟩ := hSidon a₁ ha₁' b₂ hb₂' a₂ ha₂' b₁ hb₁' hle1 hle2 hsum
    omega
  · have ⟨h, _⟩ := hSidon a₁ ha₁' b₂ hb₂' b₁ hb₁' a₂ ha₂' hle1 hle2 (by omega)
    omega
  · have ⟨_, h⟩ := hSidon b₂ hb₂' a₁ ha₁' a₂ ha₂' b₁ hb₁' hle1 hle2 (by omega)
    omega
  · have ⟨hb, ha⟩ := hSidon b₂ hb₂' a₁ ha₁' b₁ hb₁' a₂ ha₂' hle1 hle2 (by omega)
    exact ⟨ha, hb.symm⟩

/-- The set of positive pairwise differences `(A - A)^+`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)

/-- Exact count of positive differences in a finite Sidon set:
`2 * |(A - A)^+| + |A| = |A|^2`. -/
lemma two_mul_card_posDiffs {A : Finset ℕ} (hSidon : IsSidonSet (A : Set ℕ)) :
    2 * (posDiffs A).card + A.card = A.card * A.card := by
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Gt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let Diag := A.image (fun x => (x, x))
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Lt, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1 h1.1.2 h2.1.1 h2.1.2 h1.2 h2.2 heq
    exact Prod.ext ha hb
  have hpos_card : (posDiffs A).card = Lt.card := card_image_of_injOn hinj
  have hunion : (Lt ∪ Gt) ∪ Diag = A ×ˢ A := by
    ext ⟨x, y⟩
    simp only [Lt, Gt, Diag, mem_union, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨z, hz, rfl, rfl⟩)
      · exact h
      · exact h
      · exact ⟨hz, hz⟩
    · rintro ⟨hx, hy⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · left; right; exact ⟨⟨hx, hy⟩, hlt⟩
      · right; exact ⟨x, hx, rfl, rfl⟩
      · left; left; exact ⟨⟨hx, hy⟩, hgt⟩
  have hdisj1 : Disjoint Lt Gt := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Lt, Gt, mem_filter] at h1 h2
    omega
  have hdisj2 : Disjoint (Lt ∪ Gt) Diag := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Lt, Gt, Diag, mem_union, mem_filter, mem_image, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨z, _, rfl, rfl⟩
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hGt : Gt = Lt.image (fun p => (p.2, p.1)) := by
    ext ⟨x, y⟩
    simp only [Lt, Gt, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hlt⟩
      exact ⟨(y, x), ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hv, hu⟩, hlt⟩
  have hcardGt : Gt.card = Lt.card := by
    rw [hGt]
    exact card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hcardDiag : Diag.card = A.card :=
    card_image_of_injective _ (fun _ _ h => by simpa using h)
  have htot := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    hcardGt, hcardDiag, card_product] at htot
  omega

/-- Every unblocked difference `x - a` (`x ∈ X`, `a ∈ A`) avoids `(A - A)^+`. -/
lemma disjoint_sub_posDiffs {A X : Finset ℕ} {N M₂ : ℕ}
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ IsSidonSet (insert x (A : Set ℕ))) :
    Disjoint ((X ×ˢ A).image (fun p => p.1 - p.2)) (posDiffs A) := by
  rw [disjoint_left]
  intro d h1 h2
  rcases mem_image.mp h1 with ⟨⟨x, a⟩, hxa, rfl⟩
  rw [mem_product] at hxa
  rcases mem_image.mp h2 with ⟨⟨b, c⟩, hbc, heq⟩
  simp only [mem_filter, mem_product] at hbc
  have hx := hX x hxa.1
  have ha_le : a ≤ N := hA_le a hxa.2
  have hb_le : b ≤ N := hA_le b hbc.1.1
  have hc_le : c ≤ N := hA_le c hbc.1.2
  have hsum : c + x = a + b := by omega
  have hSidX := hx.2.2
  have hc_mem : c ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hbc.1.2)
  have hx_mem : x ∈ insert x (A : Set ℕ) := Set.mem_insert x (A : Set ℕ)
  have ha_mem : a ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hxa.2)
  have hb_mem : b ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hbc.1.1)
  rcases le_total a b with hab | hba
  · have ⟨_, h⟩ := hSidX c hc_mem x hx_mem a ha_mem b hb_mem (by omega) hab hsum
    omega
  · have ⟨_, h⟩ := hSidX c hc_mem x hx_mem b hb_mem a ha_mem (by omega) hba (by omega)
    omega

/-- Representation count `r(d) = |{(x, a) ∈ X × A : x - a = d}|`. -/
def fiberCount (X A : Finset ℕ) (d : ℕ) : ℕ :=
  ((X ×ˢ A).filter (fun p => p.1 - p.2 = d)).card

lemma sum_fiber_card (X A : Finset ℕ) :
    ∑ d ∈ (X ×ˢ A).image (fun p => p.1 - p.2), fiberCount X A d = X.card * A.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := X ×ˢ A)
    (t := (X ×ˢ A).image (fun p => p.1 - p.2))
    (f := fun p : ℕ × ℕ => p.1 - p.2)
    (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩)
  simpa [fiberCount, card_product] using h.symm

lemma sum_sq_fiber_eq (X A : Finset ℕ) :
    ∑ d ∈ (X ×ˢ A).image (fun p => p.1 - p.2), (fiberCount X A d) ^ 2 =
      (((X ×ˢ A) ×ˢ (X ×ˢ A)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).card := by
  let Q := ((X ×ˢ A) ×ˢ (X ×ˢ A)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)
  have h := Finset.card_eq_sum_card_fiberwise (s := Q)
    (t := (X ×ˢ A).image (fun p => p.1 - p.2))
    (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 - q.1.2)
    (fun q hq => mem_image.mpr ⟨q.1, (mem_product.mp (mem_filter.mp hq).1).1, rfl⟩)
  rw [h]
  apply Finset.sum_congr rfl
  intro d _
  have hfib : Q.filter (fun q => q.1.1 - q.1.2 = d) =
      ((X ×ˢ A).filter (fun p => p.1 - p.2 = d)) ×ˢ
      ((X ×ˢ A).filter (fun p => p.1 - p.2 = d)) := by
    ext ⟨p₁, p₂⟩
    simp only [Q, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hd⟩
      exact ⟨⟨h1, hd⟩, ⟨h2, by omega⟩⟩
    · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, hd1⟩
  rw [hfib, card_product, ← sq]
  rfl

/-- Second-moment upper bound: `∑ r(d)^2 + |X| ≤ |X||A| + |X|^2`. -/
lemma sum_sq_fiber_le {A X : Finset ℕ} {N M₂ : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ IsSidonSet (insert x (A : Set ℕ))) :
    ∑ d ∈ (X ×ˢ A).image (fun p => p.1 - p.2), (fiberCount X A d) ^ 2 + X.card ≤
      X.card * A.card + X.card * X.card := by
  rw [sum_sq_fiber_eq]
  set Q := ((X ×ˢ A) ×ˢ (X ×ˢ A)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)
  let Q_diag := Q.filter (fun q => q.1.1 = q.2.1)
  let Q_off := Q.filter (fun q => ¬ q.1.1 = q.2.1)
  have hsplit : Q_diag.card + Q_off.card = Q.card :=
    card_filter_add_not Q (fun q => q.1.1 = q.2.1)
  have hQdiag_inj : Set.InjOn Prod.fst (Q_diag : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩ h1 ⟨⟨x₁', a₁'⟩, ⟨x₂', a₂'⟩⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Q_diag, Q, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    rcases h1 with ⟨⟨⟨⟨hx₁X, ha₁A⟩, ⟨_, ha₂A⟩⟩, heq1⟩, hxeq1⟩
    rcases h2 with ⟨⟨⟨⟨_, _⟩, ⟨_, ha₂'A⟩⟩, heq2⟩, hxeq2⟩
    have hx₁ := (hX x₁ hx₁X).1
    have ha₁ := hA_le a₁ ha₁A
    have ha₂ := hA_le a₂ ha₂A
    have ha₂' := hA_le a₂' ha₂'A
    have hx2_eq : x₂ = x₂' := by omega
    have ha2_eq : a₂ = a₂' := by omega
    subst hx2_eq; subst ha2_eq; rfl
  have hQdiag_card : Q_diag.card ≤ X.card * A.card := by
    have hsub : Q_diag.image Prod.fst ⊆ X ×ˢ A := by
      intro p hp
      rcases mem_image.mp hp with ⟨q, hq, rfl⟩
      simp only [Q_diag, Q, mem_filter, mem_product] at hq
      exact mem_product.mpr hq.1.1.1
    calc Q_diag.card = (Q_diag.image Prod.fst).card := (card_image_of_injOn hQdiag_inj).symm
      _ ≤ (X ×ˢ A).card := card_le_card hsub
      _ = X.card * A.card := card_product X A
  have hQoff_inj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1))
      (Q_off : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩ h1 ⟨⟨x₁', a₁'⟩, ⟨x₂', a₂'⟩⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Q_off, Q, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    rcases h1 with ⟨⟨⟨⟨hx₁X, ha₁A⟩, ⟨hx₂X, ha₂A⟩⟩, heq1⟩, hneq⟩
    rcases h2 with ⟨⟨⟨⟨_, ha₁'A⟩, ⟨_, ha₂'A⟩⟩, heq2⟩, _⟩
    have hx₁ := (hX x₁ hx₁X).1
    have hx₂ := (hX x₂ hx₂X).1
    have ha₁ := hA_le a₁ ha₁A
    have ha₂ := hA_le a₂ ha₂A
    have ha₁' := hA_le a₁' ha₁'A
    have ha₂' := hA_le a₂' ha₂'A
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have ⟨h2eq, h1eq⟩ := sidon_sub_inj hSidon
        ha₂A ha₁A ha₂'A ha₁'A (by omega) (by omega) (by omega)
      subst h1eq; subst h2eq; rfl
    · have ⟨h1eq, h2eq⟩ := sidon_sub_inj hSidon
        ha₁A ha₂A ha₁'A ha₂'A (by omega) (by omega) (by omega)
      subst h1eq; subst h2eq; rfl
  have hQoff_sub :
      Q_off.image (fun q => (q.1.1, q.2.1)) ⊆ (X ×ˢ X).filter (fun p => ¬ p.1 = p.2) := by
    intro p hp
    rcases mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [Q_off, Q, mem_filter, mem_product] at hq ⊢
    exact ⟨⟨hq.1.1.1.1, hq.1.1.2.1⟩, hq.2⟩
  have hdiagX : (X ×ˢ X).filter (fun p => p.1 = p.2) = X.image (fun x => (x, x)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, _⟩, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨hz, hz⟩, rfl⟩
  have hXoff_card :
      ((X ×ˢ X).filter (fun p => ¬ p.1 = p.2)).card + X.card = X.card * X.card := by
    have hXsplit := card_filter_add_not (X ×ˢ X) (fun p => p.1 = p.2)
    rw [hdiagX, card_image_of_injective _ (fun _ _ h => by simpa using h), card_product] at hXsplit
    omega
  have hQoff_card : Q_off.card ≤ ((X ×ˢ X).filter (fun p => ¬ p.1 = p.2)).card := by
    calc Q_off.card = (Q_off.image (fun q => (q.1.1, q.2.1))).card :=
          (card_image_of_injOn hQoff_inj).symm
      _ ≤ ((X ×ˢ X).filter (fun p => ¬ p.1 = p.2)).card := card_le_card hQoff_sub
  omega

/-- Part 6A (exact integer second-moment blocking bound):
for any Sidon set `A ⊆ [0, N]` (`|A| ≥ 1`) and unblocked candidates `X ⊆ (N, M₂]`,
`|X| * (3 * |A|^2 - |A| - 2 * M₂) ≤ (2 * M₂ - |A| * (|A| - 1)) * (|A| - 1)`. -/
theorem sidon_blocking_bound {A X : Finset ℕ} {N M₂ : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_le : N ≤ M₂)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hn : 1 ≤ A.card) :
    (X.card : ℤ) * (3 * (A.card : ℤ) ^ 2 - (A.card : ℤ) - 2 * (M₂ : ℤ)) ≤
      (2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1)) * ((A.card : ℤ) - 1) := by
  set S := (X ×ˢ A).image (fun p => p.1 - p.2) with hS_def
  have hS_sub : S ⊆ Icc 1 M₂ := by
    intro d hd
    rw [hS_def] at hd
    rcases mem_image.mp hd with ⟨⟨x, a⟩, hxa, rfl⟩
    rw [mem_product] at hxa
    have hx := hX x hxa.1
    have ha := hA_le a hxa.2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hD_sub : posDiffs A ⊆ Icc 1 M₂ := by
    intro d hd
    rcases mem_image.mp hd with ⟨⟨b, c⟩, hbc, rfl⟩
    simp only [mem_filter, mem_product] at hbc
    have hb := hA_le b hbc.1.1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint S (posDiffs A) := by
    rw [hS_def]; exact disjoint_sub_posDiffs hA_le hX
  have hcard_union : S.card + (posDiffs A).card ≤ M₂ := by
    have h := card_le_card (Finset.union_subset hS_sub hD_sub)
    rw [card_union_of_disjoint hdisj, Nat.card_Icc] at h
    omega
  have hpos := two_mul_card_posDiffs hSidon
  have hS_nat : 2 * S.card + A.card * A.card ≤ 2 * M₂ + A.card := by omega
  have hS_z : 2 * (S.card : ℤ) + (A.card : ℤ) * (A.card : ℤ) ≤ 2 * (M₂ : ℤ) + (A.card : ℤ) := by
    exact_mod_cast hS_nat
  have hS_nonneg : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
  by_cases hk0 : X.card = 0
  · simp only [hk0, Nat.cast_zero, zero_mul]
    have h1 : (0 : ℤ) ≤ 2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1) := by linarith
    have h2 : (0 : ℤ) ≤ (A.card : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast hn
      linarith
    exact mul_nonneg h1 h2
  · have h1st_z : ∑ d ∈ S, (fiberCount X A d : ℤ) = (X.card : ℤ) * (A.card : ℤ) := by
      rw [hS_def, ← Nat.cast_sum, sum_fiber_card X A, Nat.cast_mul]
    have h2nd_z : ∑ d ∈ S, (fiberCount X A d : ℤ) ^ 2 + (X.card : ℤ) ≤
        (X.card : ℤ) * (A.card : ℤ) + (X.card : ℤ) * (X.card : ℤ) := by
      have hnat := sum_sq_fiber_le hSidon hA_le hX
      have hz : ((∑ d ∈ S, (fiberCount X A d) ^ 2 + X.card : ℕ) : ℤ) ≤
          ((X.card * A.card + X.card * X.card : ℕ) : ℤ) := Nat.cast_le.mpr hnat
      push_cast at hz
      exact hz
    have hCS : ((X.card : ℤ) * (A.card : ℤ)) ^ 2 ≤
        (S.card : ℤ) * ∑ d ∈ S, (fiberCount X A d : ℤ) ^ 2 := by
      rw [← h1st_z]
      exact sq_sum_le_card_mul_sum_sq_int S (fun d => (fiberCount X A d : ℤ))
    have h2nd_fac : ∑ d ∈ S, (fiberCount X A d : ℤ) ^ 2 ≤
        (X.card : ℤ) * ((A.card : ℤ) + (X.card : ℤ) - 1) := by linarith
    have hCS2 : ((X.card : ℤ) * (A.card : ℤ)) ^ 2 ≤
        (S.card : ℤ) * ((X.card : ℤ) * ((A.card : ℤ) + (X.card : ℤ) - 1)) :=
      le_trans hCS (mul_le_mul_of_nonneg_left h2nd_fac hS_nonneg)
    have hk_pos : (0 : ℤ) < (X.card : ℤ) := by
      have : 0 < X.card := Nat.pos_of_ne_zero hk0
      exact_mod_cast this
    have hstep1 : (X.card : ℤ) * (A.card : ℤ) ^ 2 ≤
        (S.card : ℤ) * ((A.card : ℤ) + (X.card : ℤ) - 1) := by
      have hmul : (X.card : ℤ) * ((X.card : ℤ) * (A.card : ℤ) ^ 2) ≤
          (X.card : ℤ) * ((S.card : ℤ) * ((A.card : ℤ) + (X.card : ℤ) - 1)) := by linarith
      exact le_of_mul_le_mul_left hmul hk_pos
    have hnk_nonneg : (0 : ℤ) ≤ (A.card : ℤ) + (X.card : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast hn
      linarith
    have hS_ub : 2 * (S.card : ℤ) ≤ 2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      linarith
    have hstep2 : 2 * (S.card : ℤ) * ((A.card : ℤ) + (X.card : ℤ) - 1) ≤
        (2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1)) * ((A.card : ℤ) + (X.card : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hS_ub hnk_nonneg
    have hid : (2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1)) *
          ((A.card : ℤ) + (X.card : ℤ) - 1) -
        2 * ((X.card : ℤ) * (A.card : ℤ) ^ 2) =
        (2 * (M₂ : ℤ) - (A.card : ℤ) * ((A.card : ℤ) - 1)) * ((A.card : ℤ) - 1) -
        (X.card : ℤ) * (3 * (A.card : ℤ) ^ 2 - (A.card : ℤ) - 2 * (M₂ : ℤ)) := by ring
    linarith

/-- Part 6A (explicit division form in `ℝ` for `2 * M₂ < 3 * |A|^2 - |A|`). -/
theorem sidon_blocking_div_bound {A X : Finset ℕ} {N M₂ : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_le : N ≤ M₂)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hn : 1 ≤ A.card)
    (hden : 2 * M₂ < 3 * A.card ^ 2 - A.card) :
    (X.card : ℝ) ≤
      ((2 * (M₂ : ℝ) - (A.card : ℝ) * ((A.card : ℝ) - 1)) * ((A.card : ℝ) - 1)) /
        (3 * (A.card : ℝ) ^ 2 - (A.card : ℝ) - 2 * (M₂ : ℝ)) := by
  have hint := sidon_blocking_bound hSidon hA_le hN_le hX hn
  have hreal : (X.card : ℝ) * (3 * (A.card : ℝ) ^ 2 - (A.card : ℝ) - 2 * (M₂ : ℝ)) ≤
      (2 * (M₂ : ℝ) - (A.card : ℝ) * ((A.card : ℝ) - 1)) * ((A.card : ℝ) - 1) := by
    have h := (Int.cast_le (R := ℝ)).mpr hint
    push_cast at h
    exact h
  have hden_pos : 0 < 3 * (A.card : ℝ) ^ 2 - (A.card : ℝ) - 2 * (M₂ : ℝ) := by
    have h1 : A.card ≤ 3 * (A.card * A.card) := by
      have := Nat.le_mul_self A.card
      omega
    have h2 : 2 * M₂ + A.card < 3 * A.card ^ 2 := by
      rw [sq] at hden ⊢
      omega
    have h3 : 2 * (M₂ : ℝ) + (A.card : ℝ) < 3 * (A.card : ℝ) ^ 2 := by exact_mod_cast h2
    linarith
  exact (le_div_iff₀ hden_pos).mpr hreal

#print axioms sidon_blocking_bound
#print axioms sidon_blocking_div_bound

end SidonLower