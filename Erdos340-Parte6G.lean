import Mathlib

/-!
# Parity-Refined Second-Moment Blocking at c = 3/2 (Part 6G)

Self-contained formalization with zero `sorry`s:
- `parityFunc_three_halves_sub_one` / `parityFunc_three_halves_ge` /
  `parityFunc_three_halves_eq_one_iff`:
  Exact algebraic identity `F_{3/2}(1/2 + ε) - 1 = 4ε^2(1 - ε)^2 / (1 - 4ε^4) ≥ ε^2`
  with strict equality iff `ε = 0` (Part 4C).
- `card_posDiffs_even` / `card_posDiffs_odd`:
  Exact parity decomposition of `(A - A)^+` for any finite Sidon set `A`.
- `sidon_parity_blocking_real` / `sidon_parity_blocking_three_halves` /
  `sidon_parity_blocking_three_halves_div`:
  Finitary parity second-moment blocking for monochromatic-parity candidates
  `X ⊆ (N, M₂]`, yielding `|X| ≤ (n - 1) / (a_opp / n - 1/2)^2` whenever
  `2 * M₂ + 2 * n ≤ 3 * n^2` and `2 * a_opp ≠ n`.
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- Parity second-moment functional `F_c(p) = 2p^2 / (c - 2p(1-p)) + 2(1-p)^2 / (c - p^2 - (1-p)^2)`. -/
noncomputable def parityFunc (c p : ℝ) : ℝ :=
  2 * p ^ 2 / (c - 2 * p * (1 - p)) + 2 * (1 - p) ^ 2 / (c - p ^ 2 - (1 - p) ^ 2)

/-- Exact identity at `c = 3/2` (Part 4C):
`F_{3/2}(1/2 + ε) - 1 = 4ε^2(1 - ε)^2 / (1 - 4ε^4)`. -/
theorem parityFunc_three_halves_sub_one {ε : ℝ} (hne : 1 - 4 * ε ^ 4 ≠ 0) :
    parityFunc (3 / 2) (1 / 2 + ε) - 1 = 4 * ε ^ 2 * (1 - ε) ^ 2 / (1 - 4 * ε ^ 4) := by
  unfold parityFunc
  have hd1 : (3 / 2 : ℝ) - 2 * (1 / 2 + ε) * (1 - (1 / 2 + ε)) = 1 + 2 * ε ^ 2 := by ring
  have hd2 : (3 / 2 : ℝ) - (1 / 2 + ε) ^ 2 - (1 - (1 / 2 + ε)) ^ 2 = 1 - 2 * ε ^ 2 := by ring
  rw [hd1, hd2]
  have h1 : 1 + 2 * ε ^ 2 ≠ 0 := by nlinarith [sq_nonneg ε]
  have h2 : 1 - 2 * ε ^ 2 ≠ 0 := by
    intro h0
    apply hne
    have : 1 - 4 * ε ^ 4 = (1 + 2 * ε ^ 2) * (1 - 2 * ε ^ 2) := by ring
    rw [this, h0, mul_zero]
  apply mul_right_cancel₀ hne
  rw [div_mul_cancel₀ _ hne]
  have hfac1 : 1 - 4 * ε ^ 4 = (1 + 2 * ε ^ 2) * (1 - 2 * ε ^ 2) := by ring
  have hfac2 : 1 - 4 * ε ^ 4 = (1 - 2 * ε ^ 2) * (1 + 2 * ε ^ 2) := by ring
  have ht1 : 2 * (1 / 2 + ε) ^ 2 / (1 + 2 * ε ^ 2) * (1 - 4 * ε ^ 4) =
      2 * (1 / 2 + ε) ^ 2 * (1 - 2 * ε ^ 2) := by
    rw [hfac1, ← mul_assoc, div_mul_cancel₀ _ h1]
  have ht2 : 2 * (1 - (1 / 2 + ε)) ^ 2 / (1 - 2 * ε ^ 2) * (1 - 4 * ε ^ 4) =
      2 * (1 - (1 / 2 + ε)) ^ 2 * (1 + 2 * ε ^ 2) := by
    rw [hfac2, ← mul_assoc, div_mul_cancel₀ _ h2]
  calc (2 * (1 / 2 + ε) ^ 2 / (1 + 2 * ε ^ 2) +
          2 * (1 - (1 / 2 + ε)) ^ 2 / (1 - 2 * ε ^ 2) - 1) * (1 - 4 * ε ^ 4)
      = 2 * (1 / 2 + ε) ^ 2 / (1 + 2 * ε ^ 2) * (1 - 4 * ε ^ 4) +
          2 * (1 - (1 / 2 + ε)) ^ 2 / (1 - 2 * ε ^ 2) * (1 - 4 * ε ^ 4) -
          1 * (1 - 4 * ε ^ 4) := by ring
    _ = 2 * (1 / 2 + ε) ^ 2 * (1 - 2 * ε ^ 2) +
          2 * (1 - (1 / 2 + ε)) ^ 2 * (1 + 2 * ε ^ 2) -
          1 * (1 - 4 * ε ^ 4) := by rw [ht1, ht2]
    _ = 4 * ε ^ 2 * (1 - ε) ^ 2 := by ring

/-- Quadratic lower bound `ε^2 ≤ F_{3/2}(1/2 + ε) - 1` for all `ε ∈ [-1/2, 1/2]`. -/
theorem parityFunc_three_halves_ge {ε : ℝ} (hlo : -(1 / 2 : ℝ) ≤ ε) (hhi : ε ≤ 1 / 2) :
    ε ^ 2 ≤ parityFunc (3 / 2) (1 / 2 + ε) - 1 := by
  have hsq : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
  have h4_le : ε ^ 4 ≤ 1 / 16 := by rw [h4]; nlinarith [sq_nonneg ε]
  have h4_nn : 0 ≤ ε ^ 4 := by rw [h4]; exact sq_nonneg _
  have hden_pos : 0 < 1 - 4 * ε ^ 4 := by linarith
  rw [parityFunc_three_halves_sub_one (ne_of_gt hden_pos), le_div_iff₀ hden_pos]
  have h1m : 1 / 4 ≤ (1 - ε) ^ 2 := by nlinarith
  have hstep1 : ε ^ 2 * (1 - 4 * ε ^ 4) ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hstep2 : ε ^ 2 ≤ 4 * ε ^ 2 * (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε]
  linarith

/-- Strict equality characterization at `c = 3/2`: `F_{3/2}(1/2 + ε) = 1 ↔ ε = 0`. -/
theorem parityFunc_three_halves_eq_one_iff {ε : ℝ} (hlo : -(1 / 2 : ℝ) ≤ ε) (hhi : ε ≤ 1 / 2) :
    parityFunc (3 / 2) (1 / 2 + ε) = 1 ↔ ε = 0 := by
  constructor
  · intro heq
    have hge := parityFunc_three_halves_ge hlo hhi
    nlinarith
  · rintro rfl
    have hid := parityFunc_three_halves_sub_one (ε := 0) (by norm_num)
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      mul_zero, zero_mul, sub_zero, zero_div] at hid
    linarith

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

/-- Version-proof discrete Cauchy–Schwarz inequality on `ℝ`. -/
lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℝ) * (f i) ^ 2 - (2 * f i) * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i _
    have hexp : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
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

/-- For any `s : Finset ℕ`, `2 * |{(a, b) ∈ s × s : b < a}| + |s| = |s|^2`. -/
lemma card_pairs_lt_self (s : Finset ℕ) :
    2 * ((s ×ˢ s).filter (fun p => p.2 < p.1)).card + s.card = s.card * s.card := by
  let Lt := (s ×ˢ s).filter (fun p => p.2 < p.1)
  let Gt := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let Diag := s.image (fun x => (x, x))
  have hunion : (Lt ∪ Gt) ∪ Diag = s ×ˢ s := by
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
  have hswap_inj : Function.Injective (fun p : ℕ × ℕ => (p.2, p.1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  have hcardGt : Gt.card = Lt.card := by
    rw [hGt]; exact card_image_of_injective _ hswap_inj
  have hcardDiag : Diag.card = s.card :=
    card_image_of_injective _ (fun _ _ h => by simpa using h)
  have htot := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    hcardGt, hcardDiag, card_product] at htot
  change 2 * Lt.card + s.card = s.card * s.card
  omega

/-- Even integers in `[1, M]` have cardinality at most `M / 2`. -/
lemma card_Icc_even_le (M : ℕ) :
    2 * ((Icc 1 M).filter (fun d => d % 2 = 0)).card ≤ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    by_cases hev : (k + 1) % 2 = 0
    · have h : (Icc 1 (k + 1)).filter (fun d => d % 2 = 0) =
          (Icc 1 k).filter (fun d => d % 2 = 0) ∪ {k + 1} := by
        ext d
        simp only [mem_filter, mem_Icc, mem_union, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          by_cases heq : d = k + 1
          · right; exact heq
          · left; exact ⟨⟨h1, by omega⟩, hd⟩
        · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hd⟩
          · exact ⟨⟨by omega, le_rfl⟩, hev⟩
      have hdisj : Disjoint ((Icc 1 k).filter (fun d => d % 2 = 0)) ({k + 1} : Finset ℕ) := by
        rw [disjoint_left]
        intro d h1 h2
        simp only [mem_filter, mem_Icc, mem_singleton] at h1 h2
        omega
      rw [h, card_union_of_disjoint hdisj, card_singleton]
      omega
    · have h : (Icc 1 (k + 1)).filter (fun d => d % 2 = 0) =
          (Icc 1 k).filter (fun d => d % 2 = 0) := by
        ext d
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          have hne : d ≠ k + 1 := fun heq => hev (heq ▸ hd)
          exact ⟨⟨h1, by omega⟩, hd⟩
        · rintro ⟨⟨h1, h2⟩, hd⟩
          exact ⟨⟨h1, by omega⟩, hd⟩
      rw [h]
      omega

/-- Odd integers in `[1, M]` have cardinality at most `(M + 1) / 2`. -/
lemma card_Icc_odd_le (M : ℕ) :
    2 * ((Icc 1 M).filter (fun d => d % 2 = 1)).card ≤ M + 1 := by
  induction M with
  | zero => simp
  | succ k ih =>
    by_cases hodd : (k + 1) % 2 = 1
    · have h : (Icc 1 (k + 1)).filter (fun d => d % 2 = 1) =
          (Icc 1 k).filter (fun d => d % 2 = 1) ∪ {k + 1} := by
        ext d
        simp only [mem_filter, mem_Icc, mem_union, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          by_cases heq : d = k + 1
          · right; exact heq
          · left; exact ⟨⟨h1, by omega⟩, hd⟩
        · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hd⟩
          · exact ⟨⟨by omega, le_rfl⟩, hodd⟩
      have hdisj : Disjoint ((Icc 1 k).filter (fun d => d % 2 = 1)) ({k + 1} : Finset ℕ) := by
        rw [disjoint_left]
        intro d h1 h2
        simp only [mem_filter, mem_Icc, mem_singleton] at h1 h2
        omega
      rw [h, card_union_of_disjoint hdisj, card_singleton]
      omega
    · have h : (Icc 1 (k + 1)).filter (fun d => d % 2 = 1) =
          (Icc 1 k).filter (fun d => d % 2 = 1) := by
        ext d
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          have hne : d ≠ k + 1 := fun heq => hodd (heq ▸ hd)
          exact ⟨⟨h1, by omega⟩, hd⟩
        · rintro ⟨⟨h1, h2⟩, hd⟩
          exact ⟨⟨h1, by omega⟩, hd⟩
      rw [h]
      omega

/-- The set of positive pairwise differences `(A - A)^+`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)

/-- Exact count of even positive differences in a Sidon set:
`2 * |D_even| + |A| = |A_same|^2 + |A_opp|^2`. -/
theorem card_posDiffs_even {A : Finset ℕ} {par : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ)) (hpar : par < 2) :
    2 * ((posDiffs A).filter (fun d => d % 2 = 0)).card + A.card =
      (A.filter (fun a => a % 2 = par)).card ^ 2 +
        (A.filter (fun a => a % 2 ≠ par)).card ^ 2 := by
  let As := A.filter (fun a => a % 2 = par)
  let Ao := A.filter (fun a => a % 2 ≠ par)
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Lt_even := Lt.filter (fun p => (p.1 - p.2) % 2 = 0)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt_even : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, Lt_even, Lt, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1.1 h1.1.1.2 h2.1.1.1 h2.1.1.2 h1.1.2 h2.1.2 heq
    exact Prod.ext ha hb
  have himg : Lt_even.image (fun p => p.1 - p.2) = (posDiffs A).filter (fun d => d % 2 = 0) := by
    ext d
    simp only [Lt_even, Lt, posDiffs, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨p, ⟨⟨hp, hlt⟩, hev⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hlt⟩, rfl⟩, hev⟩
    · rintro ⟨⟨p, ⟨hp, hlt⟩, rfl⟩, hev⟩
      exact ⟨p, ⟨⟨hp, hlt⟩, hev⟩, rfl⟩
  have hcard_eq : ((posDiffs A).filter (fun d => d % 2 = 0)).card = Lt_even.card := by
    rw [← himg, card_image_of_injOn hinj]
  have hdisj : Disjoint ((As ×ˢ As).filter (fun p => p.2 < p.1))
      ((Ao ×ˢ Ao).filter (fun p => p.2 < p.1)) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [As, Ao, mem_filter, mem_product] at h1 h2
    exact h2.1.1.2 h1.1.1.2
  have hunion : ((As ×ˢ As).filter (fun p => p.2 < p.1)) ∪
      ((Ao ×ˢ Ao).filter (fun p => p.2 < p.1)) = Lt_even := by
    ext ⟨a, b⟩
    simp only [As, Ao, Lt_even, Lt, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hlt⟩ | ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hlt⟩)
      · exact ⟨⟨⟨ha, hb⟩, hlt⟩, by omega⟩
      · exact ⟨⟨⟨ha, hb⟩, hlt⟩, by omega⟩
    · rintro ⟨⟨⟨ha, hb⟩, hlt⟩, hev⟩
      by_cases hp : a % 2 = par
      · left; exact ⟨⟨⟨ha, hp⟩, ⟨hb, by omega⟩⟩, hlt⟩
      · right; exact ⟨⟨⟨ha, hp⟩, ⟨hb, by omega⟩⟩, hlt⟩
  have hLt_card : Lt_even.card =
      ((As ×ˢ As).filter (fun p => p.2 < p.1)).card +
        ((Ao ×ˢ Ao).filter (fun p => p.2 < p.1)).card := by
    rw [← hunion, card_union_of_disjoint hdisj]
  have hAs := card_pairs_lt_self As
  have hAo := card_pairs_lt_self Ao
  have hsplit : As.card + Ao.card = A.card := card_filter_add_not A (fun a => a % 2 = par)
  change 2 * ((posDiffs A).filter (fun d => d % 2 = 0)).card + A.card = As.card ^ 2 + Ao.card ^ 2
  rw [hcard_eq, hLt_card, sq, sq]
  omega

/-- Exact count of odd positive differences in a Sidon set:
`|D_odd| = |A_same| * |A_opp|`. -/
theorem card_posDiffs_odd {A : Finset ℕ} {par : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ)) (hpar : par < 2) :
    ((posDiffs A).filter (fun d => d % 2 = 1)).card =
      (A.filter (fun a => a % 2 = par)).card *
        (A.filter (fun a => a % 2 ≠ par)).card := by
  let As := A.filter (fun a => a % 2 = par)
  let Ao := A.filter (fun a => a % 2 ≠ par)
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Lt_odd := Lt.filter (fun p => (p.1 - p.2) % 2 = 1)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt_odd : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, Lt_odd, Lt, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1.1 h1.1.1.2 h2.1.1.1 h2.1.1.2 h1.1.2 h2.1.2 heq
    exact Prod.ext ha hb
  have himg : Lt_odd.image (fun p => p.1 - p.2) = (posDiffs A).filter (fun d => d % 2 = 1) := by
    ext d
    simp only [Lt_odd, Lt, posDiffs, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨p, ⟨⟨hp, hlt⟩, hodd⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hlt⟩, rfl⟩, hodd⟩
    · rintro ⟨⟨p, ⟨hp, hlt⟩, rfl⟩, hodd⟩
      exact ⟨p, ⟨⟨hp, hlt⟩, hodd⟩, rfl⟩
  let P₁ := (As ×ˢ Ao).filter (fun p => p.2 < p.1)
  let P₂ := (Ao ×ˢ As).filter (fun p => p.2 < p.1)
  let P₂' := (As ×ˢ Ao).filter (fun p => p.1 < p.2)
  have hdisj1 : Disjoint P₁ P₂ := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P₁, P₂, As, Ao, mem_filter, mem_product] at h1 h2
    exact h2.1.1.2 h1.1.1.2
  have hunion1 : P₁ ∪ P₂ = Lt_odd := by
    ext ⟨a, b⟩
    simp only [P₁, P₂, As, Ao, Lt_odd, Lt, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hlt⟩ | ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hlt⟩)
      · exact ⟨⟨⟨ha, hb⟩, hlt⟩, by omega⟩
      · exact ⟨⟨⟨ha, hb⟩, hlt⟩, by omega⟩
    · rintro ⟨⟨⟨ha, hb⟩, hlt⟩, hodd⟩
      by_cases hp : a % 2 = par
      · left; exact ⟨⟨⟨ha, hp⟩, ⟨hb, by omega⟩⟩, hlt⟩
      · right; exact ⟨⟨⟨ha, hp⟩, ⟨hb, by omega⟩⟩, hlt⟩
  have hP2_img : P₂.image (fun p => (p.2, p.1)) = P₂' := by
    ext ⟨u, v⟩
    simp only [P₂, P₂', mem_image, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hlt⟩
    · rintro ⟨⟨hu, hv⟩, hlt⟩
      exact ⟨(v, u), ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
  have hswap_inj : Function.Injective (fun p : ℕ × ℕ => (p.2, p.1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  have hP2_card : P₂.card = P₂'.card := by
    rw [← hP2_img, card_image_of_injective _ hswap_inj]
  have hdisj2 : Disjoint P₁ P₂' := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [P₁, P₂', mem_filter] at h1 h2
    omega
  have hunion2 : P₁ ∪ P₂' = As ×ˢ Ao := by
    ext ⟨u, v⟩
    simp only [P₁, P₂', As, Ao, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩
      have hne : u ≠ v := fun heq => hv' (heq ▸ hu')
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; exact ⟨⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩, hlt⟩
      · left; exact ⟨⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩, hgt⟩
  calc ((posDiffs A).filter (fun d => d % 2 = 1)).card
      = Lt_odd.card := by rw [← himg, card_image_of_injOn hinj]
    _ = P₁.card + P₂.card := by rw [← hunion1, card_union_of_disjoint hdisj1]
    _ = P₁.card + P₂'.card := by rw [hP2_card]
    _ = (As ×ˢ Ao).card := by rw [← hunion2, card_union_of_disjoint hdisj2]
    _ = As.card * Ao.card := card_product As Ao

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

/-- General parity-refined second-moment blocking bound (Part 4C):
for any monochromatic-parity candidate set `X ⊆ (N, M₂]` with `M₂ + n ≤ c * n^2`,
`|X| * (F_c(p) - 1) ≤ n - 1`, where `p = |A_opp| / n`. -/
theorem sidon_parity_blocking_real {A X : Finset ℕ} {N M₂ par : ℕ} {c : ℝ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_le : N ≤ M₂)
    (hpar : par < 2)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ x % 2 = par ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hn : 1 ≤ A.card)
    (hM2 : (M₂ : ℝ) + (A.card : ℝ) ≤ c * (A.card : ℝ) ^ 2)
    (hden1 : 0 < c - 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) *
        (1 - ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)))
    (hden2 : 0 < c - (((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)) ^ 2 -
        (1 - ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)) ^ 2) :
    (X.card : ℝ) *
        (parityFunc c (((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)) - 1) ≤
      (A.card : ℝ) - 1 := by
  have hX' : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ IsSidonSet (insert x (A : Set ℕ)) :=
    fun x hx => ⟨(hX x hx).1, (hX x hx).2.1, (hX x hx).2.2.2⟩
  let As := A.filter (fun a => a % 2 = par)
  let Ao := A.filter (fun a => a % 2 ≠ par)
  let S := (X ×ˢ A).image (fun p => p.1 - p.2)
  let S_even := (X ×ˢ As).image (fun p => p.1 - p.2)
  let S_odd := (X ×ˢ Ao).image (fun p => p.1 - p.2)
  set p : ℝ := (Ao.card : ℝ) / (A.card : ℝ)
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn
  have hsplit : As.card + Ao.card = A.card := card_filter_add_not A (fun a => a % 2 = par)
  have hAo_eq : (Ao.card : ℝ) = (A.card : ℝ) * p := by
    dsimp only [p]
    exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
  have hAs_eq : (As.card : ℝ) = (A.card : ℝ) * (1 - p) := by
    have hsplit_r : (As.card : ℝ) + (Ao.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hS_disj : Disjoint S_even S_odd := by
    rw [disjoint_left]
    intro d h1 h2
    rcases mem_image.mp h1 with ⟨⟨x₁, a₁⟩, hxa1, rfl⟩
    rcases mem_image.mp h2 with ⟨⟨x₂, a₂⟩, hxa2, heq⟩
    simp only [As, Ao, mem_product, mem_filter] at hxa1 hxa2
    have hx1 := hX x₁ hxa1.1
    have hx2 := hX x₂ hxa2.1
    have ha1 := hA_le a₁ hxa1.2.1
    have ha2 := hA_le a₂ hxa2.2.1
    omega
  have hS_union : S_even ∪ S_odd = S := by
    ext d
    simp only [S_even, S_odd, S, As, Ao, mem_union, mem_image, mem_product, mem_filter]
    constructor
    · rintro (⟨q, ⟨hx, ha, _⟩, rfl⟩ | ⟨q, ⟨hx, ha, _⟩, rfl⟩)
      · exact ⟨q, ⟨hx, ha⟩, rfl⟩
      · exact ⟨q, ⟨hx, ha⟩, rfl⟩
    · rintro ⟨q, ⟨hx, ha⟩, rfl⟩
      by_cases hp : q.2 % 2 = par
      · left; exact ⟨q, ⟨hx, ha, hp⟩, rfl⟩
      · right; exact ⟨q, ⟨hx, ha, hp⟩, rfl⟩
  have hdisj_all : Disjoint S (posDiffs A) := disjoint_sub_posDiffs hA_le hX'
  have hSeven_card_nat : 2 * S_even.card + As.card ^ 2 + Ao.card ^ 2 ≤ M₂ + A.card := by
    let Deven := (posDiffs A).filter (fun d => d % 2 = 0)
    have hsub1 : S_even ⊆ (Icc 1 M₂).filter (fun d => d % 2 = 0) := by
      intro d hd
      rcases mem_image.mp hd with ⟨⟨x, a⟩, hxa, rfl⟩
      simp only [As, mem_product, mem_filter] at hxa
      have hx := hX x hxa.1
      have ha := hA_le a hxa.2.1
      simp only [mem_filter, mem_Icc]; omega
    have hsub2 : Deven ⊆ (Icc 1 M₂).filter (fun d => d % 2 = 0) := by
      intro d hd
      rcases mem_filter.mp hd with ⟨hdD, hev⟩
      rcases mem_image.mp hdD with ⟨⟨b, c⟩, hbc, rfl⟩
      simp only [mem_filter, mem_product] at hbc
      have hb := hA_le b hbc.1.1
      simp only [mem_filter, mem_Icc]; omega
    have hdisj_e : Disjoint S_even Deven := by
      rw [disjoint_left]
      intro d h1 h2
      have h1' : d ∈ S := by rw [← hS_union]; exact mem_union_left S_odd h1
      exact Finset.disjoint_left.mp hdisj_all h1' (mem_filter.mp h2).1
    have hcard : S_even.card + Deven.card ≤ ((Icc 1 M₂).filter (fun d => d % 2 = 0)).card := by
      rw [← card_union_of_disjoint hdisj_e]
      exact card_le_card (Finset.union_subset hsub1 hsub2)
    have hicc := card_Icc_even_le M₂
    have hDeven := card_posDiffs_even hSidon hpar
    change 2 * Deven.card + A.card = As.card ^ 2 + Ao.card ^ 2 at hDeven
    omega
  have hSodd_card_nat : 2 * S_odd.card + 2 * (As.card * Ao.card) ≤ M₂ + 1 := by
    let Dodd := (posDiffs A).filter (fun d => d % 2 = 1)
    have hsub1 : S_odd ⊆ (Icc 1 M₂).filter (fun d => d % 2 = 1) := by
      intro d hd
      rcases mem_image.mp hd with ⟨⟨x, a⟩, hxa, rfl⟩
      simp only [Ao, mem_product, mem_filter] at hxa
      have hx := hX x hxa.1
      have ha := hA_le a hxa.2.1
      simp only [mem_filter, mem_Icc]; omega
    have hsub2 : Dodd ⊆ (Icc 1 M₂).filter (fun d => d % 2 = 1) := by
      intro d hd
      rcases mem_filter.mp hd with ⟨hdD, hodd⟩
      rcases mem_image.mp hdD with ⟨⟨b, c⟩, hbc, rfl⟩
      simp only [mem_filter, mem_product] at hbc
      have hb := hA_le b hbc.1.1
      simp only [mem_filter, mem_Icc]; omega
    have hdisj_o : Disjoint S_odd Dodd := by
      rw [disjoint_left]
      intro d h1 h2
      have h1' : d ∈ S := by rw [← hS_union]; exact mem_union_right S_even h1
      exact Finset.disjoint_left.mp hdisj_all h1' (mem_filter.mp h2).1
    have hcard : S_odd.card + Dodd.card ≤ ((Icc 1 M₂).filter (fun d => d % 2 = 1)).card := by
      rw [← card_union_of_disjoint hdisj_o]
      exact card_le_card (Finset.union_subset hsub1 hsub2)
    have hicc := card_Icc_odd_le M₂
    have hDodd := card_posDiffs_odd hSidon hpar
    change Dodd.card = As.card * Ao.card at hDodd
    omega
  have hS_even_ub : (S_even.card : ℝ) ≤ (A.card : ℝ) ^ 2 * (c - p ^ 2 - (1 - p) ^ 2) / 2 := by
    have hr : 2 * (S_even.card : ℝ) + (As.card : ℝ) ^ 2 + (Ao.card : ℝ) ^ 2 ≤
        (M₂ : ℝ) + (A.card : ℝ) := by exact_mod_cast hSeven_card_nat
    have hsq : (As.card : ℝ) ^ 2 + (Ao.card : ℝ) ^ 2 =
        (A.card : ℝ) ^ 2 * ((1 - p) ^ 2 + p ^ 2) := by
      rw [hAs_eq, hAo_eq]; ring
    linarith
  have hS_odd_ub : (S_odd.card : ℝ) ≤ (A.card : ℝ) ^ 2 * (c - 2 * p * (1 - p)) / 2 := by
    have hr : 2 * (S_odd.card : ℝ) + 2 * ((As.card : ℝ) * (Ao.card : ℝ)) ≤ (M₂ : ℝ) + 1 := by
      exact_mod_cast hSodd_card_nat
    have h1n : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn
    have hprod : 2 * ((As.card : ℝ) * (Ao.card : ℝ)) =
        (A.card : ℝ) ^ 2 * (2 * p * (1 - p)) := by
      rw [hAs_eq, hAo_eq]; ring
    linarith
  have hfib_even : ∀ d ∈ S_even, fiberCount X A d = fiberCount X As d := by
    intro d hd
    rcases mem_image.mp hd with ⟨⟨x₀, a₀⟩, hxa0, rfl⟩
    simp only [As, mem_product, mem_filter] at hxa0
    have hx0 := hX x₀ hxa0.1
    have ha0 := hA_le a₀ hxa0.2.1
    unfold fiberCount
    congr 1
    ext ⟨x, a⟩
    simp only [As, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hx, ha⟩, heq⟩
      have hx' := hX x hx
      have ha' := hA_le a ha
      exact ⟨⟨hx, ha, by omega⟩, heq⟩
    · rintro ⟨⟨hx, ha, _⟩, heq⟩
      exact ⟨⟨hx, ha⟩, heq⟩
  have hfib_odd : ∀ d ∈ S_odd, fiberCount X A d = fiberCount X Ao d := by
    intro d hd
    rcases mem_image.mp hd with ⟨⟨x₀, a₀⟩, hxa0, rfl⟩
    simp only [Ao, mem_product, mem_filter] at hxa0
    have hx0 := hX x₀ hxa0.1
    have ha0 := hA_le a₀ hxa0.2.1
    unfold fiberCount
    congr 1
    ext ⟨x, a⟩
    simp only [Ao, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hx, ha⟩, heq⟩
      have hx' := hX x hx
      have ha' := hA_le a ha
      exact ⟨⟨hx, ha, by omega⟩, heq⟩
    · rintro ⟨⟨hx, ha, _⟩, heq⟩
      exact ⟨⟨hx, ha⟩, heq⟩
  have hsum_even : ∑ d ∈ S_even, (fiberCount X A d : ℝ) = (X.card : ℝ) * (As.card : ℝ) := by
    have hnat : ∑ d ∈ S_even, fiberCount X A d = X.card * As.card := by
      rw [Finset.sum_congr rfl hfib_even]
      exact sum_fiber_card X As
    rw [← Nat.cast_sum, hnat, Nat.cast_mul]
  have hsum_odd : ∑ d ∈ S_odd, (fiberCount X A d : ℝ) = (X.card : ℝ) * (Ao.card : ℝ) := by
    have hnat : ∑ d ∈ S_odd, fiberCount X A d = X.card * Ao.card := by
      rw [Finset.sum_congr rfl hfib_odd]
      exact sum_fiber_card X Ao
    rw [← Nat.cast_sum, hnat, Nat.cast_mul]
  set Q_even : ℝ := ∑ d ∈ S_even, (fiberCount X A d : ℝ) ^ 2
  set Q_odd : ℝ := ∑ d ∈ S_odd, (fiberCount X A d : ℝ) ^ 2
  have hQ_even_nn : 0 ≤ Q_even := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_odd_nn : 0 ≤ Q_odd := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS_even : ((X.card : ℝ) * (As.card : ℝ)) ^ 2 ≤ (S_even.card : ℝ) * Q_even := by
    rw [← hsum_even]
    exact sq_sum_le_card_mul_sum_sq_real S_even (fun d => (fiberCount X A d : ℝ))
  have hCS_odd : ((X.card : ℝ) * (Ao.card : ℝ)) ^ 2 ≤ (S_odd.card : ℝ) * Q_odd := by
    rw [← hsum_odd]
    exact sq_sum_le_card_mul_sum_sq_real S_odd (fun d => (fiberCount X A d : ℝ))
  have hden1' : 0 < c - 2 * p * (1 - p) := by
    have hrew : c - 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) * (1 - p) =
        c - 2 * p * (1 - p) := by
      dsimp only [p, Ao]
      ring
    rw [← hrew]
    exact hden1
  have hden2' : 0 < c - p ^ 2 - (1 - p) ^ 2 := hden2
  have hQ_even_lb : (X.card : ℝ) ^ 2 * (2 * (1 - p) ^ 2 / (c - p ^ 2 - (1 - p) ^ 2)) ≤ Q_even := by
    rw [← mul_div_assoc, div_le_iff₀ hden2']
    have h1 : ((X.card : ℝ) * (As.card : ℝ)) ^ 2 ≤
        ((A.card : ℝ) ^ 2 * (c - p ^ 2 - (1 - p) ^ 2) / 2) * Q_even :=
      le_trans hCS_even (mul_le_mul_of_nonneg_right hS_even_ub hQ_even_nn)
    have hL : ((X.card : ℝ) * (As.card : ℝ)) ^ 2 =
        (A.card : ℝ) ^ 2 * ((X.card : ℝ) ^ 2 * (1 - p) ^ 2) := by rw [hAs_eq]; ring
    have hR : ((A.card : ℝ) ^ 2 * (c - p ^ 2 - (1 - p) ^ 2) / 2) * Q_even * 2 =
        (A.card : ℝ) ^ 2 * (Q_even * (c - p ^ 2 - (1 - p) ^ 2)) := by ring
    have hmul : (A.card : ℝ) ^ 2 * ((X.card : ℝ) ^ 2 * (2 * (1 - p) ^ 2)) ≤
        (A.card : ℝ) ^ 2 * (Q_even * (c - p ^ 2 - (1 - p) ^ 2)) := by linarith
    exact le_of_mul_le_mul_left hmul (pow_pos hn_pos 2)
  have hQ_odd_lb : (X.card : ℝ) ^ 2 * (2 * p ^ 2 / (c - 2 * p * (1 - p))) ≤ Q_odd := by
    rw [← mul_div_assoc, div_le_iff₀ hden1']
    have h1 : ((X.card : ℝ) * (Ao.card : ℝ)) ^ 2 ≤
        ((A.card : ℝ) ^ 2 * (c - 2 * p * (1 - p)) / 2) * Q_odd :=
      le_trans hCS_odd (mul_le_mul_of_nonneg_right hS_odd_ub hQ_odd_nn)
    have hL : ((X.card : ℝ) * (Ao.card : ℝ)) ^ 2 =
        (A.card : ℝ) ^ 2 * ((X.card : ℝ) ^ 2 * p ^ 2) := by rw [hAo_eq]; ring
    have hR : ((A.card : ℝ) ^ 2 * (c - 2 * p * (1 - p)) / 2) * Q_odd * 2 =
        (A.card : ℝ) ^ 2 * (Q_odd * (c - 2 * p * (1 - p))) := by ring
    have hmul : (A.card : ℝ) ^ 2 * ((X.card : ℝ) ^ 2 * (2 * p ^ 2)) ≤
        (A.card : ℝ) ^ 2 * (Q_odd * (c - 2 * p * (1 - p))) := by linarith
    exact le_of_mul_le_mul_left hmul (pow_pos hn_pos 2)
  have hQ_tot : Q_even + Q_odd + (X.card : ℝ) ≤
      (X.card : ℝ) * (A.card : ℝ) + (X.card : ℝ) * (X.card : ℝ) := by
    have hnat := sum_sq_fiber_le hSidon hA_le hX'
    have hr : ((∑ d ∈ S, (fiberCount X A d) ^ 2 + X.card : ℕ) : ℝ) ≤
        ((X.card * A.card + X.card * X.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have hsum_split : ∑ d ∈ S, (fiberCount X A d : ℝ) ^ 2 = Q_even + Q_odd := by
      rw [← hS_union, Finset.sum_union hS_disj]
    push_cast at hr
    linarith
  have hquad : (X.card : ℝ) ^ 2 * parityFunc c p + (X.card : ℝ) ≤
      (X.card : ℝ) * (A.card : ℝ) + (X.card : ℝ) ^ 2 := by
    unfold parityFunc
    linarith
  by_cases hk0 : X.card = 0
  · simp only [hk0, Nat.cast_zero, zero_mul]
    have : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn
    linarith
  · have hk_pos : (0 : ℝ) < (X.card : ℝ) := by
      have : 0 < X.card := Nat.pos_of_ne_zero hk0
      exact_mod_cast this
    have hmul : (X.card : ℝ) * ((X.card : ℝ) * (parityFunc c p - 1)) ≤
        (X.card : ℝ) * ((A.card : ℝ) - 1) := by linarith
    exact le_of_mul_le_mul_left hmul hk_pos

/-- Exact parity-imbalance blocking at `c = 3/2`: whenever `2 * M₂ + 2 * n ≤ 3 * n^2`,
every monochromatic-parity candidate set `X ⊆ (N, M₂]` satisfies
`|X| * (|A_opp| / n - 1/2)^2 ≤ n - 1`. -/
theorem sidon_parity_blocking_three_halves {A X : Finset ℕ} {N M₂ par : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_le : N ≤ M₂)
    (hpar : par < 2)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ x % 2 = par ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hn : 1 ≤ A.card)
    (hM2 : 2 * M₂ + 2 * A.card ≤ 3 * A.card ^ 2) :
    (X.card : ℝ) *
        (((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) - 1 / 2) ^ 2 ≤
      (A.card : ℝ) - 1 := by
  set p : ℝ := ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)
  set ε : ℝ := p - 1 / 2
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hn_pos]
    exact_mod_cast card_le_card (filter_subset _ A)
  have hlo : -(1 / 2 : ℝ) ≤ ε := by dsimp only [ε]; linarith
  have hhi : ε ≤ 1 / 2 := by dsimp only [ε]; linarith
  have hp_eq : p = 1 / 2 + ε := by dsimp only [ε]; ring
  have hM2_r : (M₂ : ℝ) + (A.card : ℝ) ≤ (3 / 2 : ℝ) * (A.card : ℝ) ^ 2 := by
    have hr : 2 * (M₂ : ℝ) + 2 * (A.card : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by exact_mod_cast hM2
    linarith
  have hden1 : 0 < (3 / 2 : ℝ) - 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) *
      (1 - ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)) := by
    have hrew : (3 / 2 : ℝ) - 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) *
        (1 - ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ)) = 1 + 2 * ε ^ 2 := by
      have : 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) = 2 * p := by
        dsimp only [p]; ring
      rw [this, hp_eq]; ring
    rw [hrew]
    nlinarith [sq_nonneg ε]
  have hden2 : 0 < (3 / 2 : ℝ) - p ^ 2 - (1 - p) ^ 2 := by
    have hrew : (3 / 2 : ℝ) - p ^ 2 - (1 - p) ^ 2 = 1 - 2 * ε ^ 2 := by rw [hp_eq]; ring
    rw [hrew]
    nlinarith
  have hmain := sidon_parity_blocking_real hSidon hA_le hN_le hpar hX hn hM2_r hden1 hden2
  have hge := parityFunc_three_halves_ge hlo hhi
  rw [← hp_eq] at hge
  have hmul : (X.card : ℝ) * ε ^ 2 ≤ (X.card : ℝ) * (parityFunc (3 / 2) p - 1) :=
    mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
  linarith

/-- Explicit division form at `c = 3/2` whenever `A` has any parity imbalance `2 * |A_opp| ≠ n`. -/
theorem sidon_parity_blocking_three_halves_div {A X : Finset ℕ} {N M₂ par : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_le : N ≤ M₂)
    (hpar : par < 2)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ M₂ ∧ x % 2 = par ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hn : 1 ≤ A.card)
    (hM2 : 2 * M₂ + 2 * A.card ≤ 3 * A.card ^ 2)
    (himb : 2 * (A.filter (fun a => a % 2 ≠ par)).card ≠ A.card) :
    (X.card : ℝ) ≤
      ((A.card : ℝ) - 1) /
        (((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) - 1 / 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn
  have hne : ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) - 1 / 2 ≠ 0 := by
    intro h0
    apply himb
    have h1 : ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) = 1 / 2 := by linarith
    have h2 : 2 * ((A.filter (fun a => a % 2 ≠ par)).card : ℝ) = (A.card : ℝ) := by
      have := (div_eq_iff (ne_of_gt hn_pos)).mp h1
      linarith
    exact_mod_cast h2
  have hpos : 0 < (((A.filter (fun a => a % 2 ≠ par)).card : ℝ) / (A.card : ℝ) - 1 / 2) ^ 2 :=
    sq_pos_of_ne_zero hne
  rw [le_div_iff₀ hpos]
  exact sidon_parity_blocking_three_halves hSidon hA_le hN_le hpar hX hn hM2

#print axioms parityFunc_three_halves_sub_one
#print axioms parityFunc_three_halves_ge
#print axioms parityFunc_three_halves_eq_one_iff
#print axioms card_posDiffs_even
#print axioms card_posDiffs_odd
#print axioms sidon_parity_blocking_real
#print axioms sidon_parity_blocking_three_halves
#print axioms sidon_parity_blocking_three_halves_div

end SidonLower