import Mathlib

/-!
# Discrete Parseval Bridge and Periodic Obstruction Impossibility (Part 6H)

Self-contained formalization with zero `sorry`s, closing the last remaining
theorems from Parts 4B and 5B purely finitely (no measure theory):
- `sum_cos_dft_eq_zero` / `sum_cos_dft_mul` / `sum_cos_dft_mul_mod`:
  Exact discrete cosine orthogonality on `range M`.
- `periodic_obstruction_robust` / `periodic_obstruction_density_ge_half` (Part 4B.1):
  No nonempty symmetric subset `R = -R ⊆ {1, ..., q - 1}` of density `< 1/2` can have
  all nonzero Fourier cosine coefficients `≤ 0` (with quantitative error tolerance `η`).
- `four_mul_sum_sub_le_span_mul_sq` (Part 5B, Step 2):
  Exact natural-number pairwise-distance bound `4 * ∑_{x₂ < x₁} (x₁ - x₂) ≤ Δ * |X|^2`.
- `discrete_parseval_sidon_bridge` / `discrete_parseval_S2_lower_bound` (Part 5B):
  Exact finite DFT Parseval identity and `S₂(X)` lower bound linking `winSpectrum`
  directly to Sidon collisions in `X - X`.
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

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

/-- Version-proof telescoping sum on `range M`. -/
lemma sum_range_sub_real (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ range M, (f (j + 1) - f j) = f M - f 0 := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Version-proof `2π`-periodicity of `sin` for natural multiples. -/
lemma sin_add_nat_mul_two_pi (x : ℝ) (d : ℕ) :
    Real.sin (x + (d : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction d with
  | zero => simp
  | succ k ih =>
    push_cast
    have h : x + ((k : ℝ) + 1) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi, ih]

/-- Version-proof `2π`-periodicity of `cos` for natural multiples. -/
lemma cos_add_nat_mul_two_pi (x : ℝ) (d : ℕ) :
    Real.cos (x + (d : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction d with
  | zero => simp
  | succ k ih =>
    push_cast
    have h : x + ((k : ℝ) + 1) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, ih]

/-- Discrete cosine orthogonality: for `1 ≤ d < M`,
`∑_{k < M} cos(2π k / M * d) = 0`. -/
lemma sum_cos_dft_eq_zero {M d : ℕ} (hd1 : 1 ≤ d) (hdM : d < M) :
    ∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_lt : (d : ℝ) < (M : ℝ) := by exact_mod_cast hdM
  set θ : ℝ := 2 * Real.pi * (d : ℝ) / (M : ℝ)
  have hhalf_eq : θ / 2 = Real.pi * (d : ℝ) / (M : ℝ) := by dsimp only [θ]; ring
  have hhalf_pos : 0 < θ / 2 := by
    rw [hhalf_eq]
    exact div_pos (mul_pos Real.pi_pos hd_pos) hM_pos
  have hhalf_lt : θ / 2 < Real.pi := by
    rw [hhalf_eq, div_lt_iff₀ hM_pos]
    exact mul_lt_mul_of_pos_left hd_lt Real.pi_pos
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
  let f : ℕ → ℝ := fun k => Real.sin (θ * (k : ℝ) - θ / 2)
  have htele : 2 * Real.sin (θ / 2) *
      ∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = f M - f 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ range M,
        2 * Real.sin (θ / 2) * Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) =
          f (k + 1) - f k := by
      intro k _
      have harg : 2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) = θ * (k : ℝ) := by
        dsimp only [θ]; ring
      rw [harg]
      dsimp only [f]; push_cast
      have h1 : θ * ((k : ℝ) + 1) - θ / 2 = θ * (k : ℝ) + θ / 2 := by ring
      rw [h1, Real.sin_add, Real.sin_sub]; ring
    rw [Finset.sum_congr rfl hterm, sum_range_sub_real]
  have hfM : f M = f 0 := by
    dsimp only [f]
    have hθM : θ * (M : ℝ) = (d : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]
      rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)]
      ring
    have hrew : θ * (M : ℝ) - θ / 2 = (θ * ((0 : ℕ) : ℝ) - θ / 2) + (d : ℝ) * (2 * Real.pi) := by
      rw [hθM]; push_cast; ring
    rw [hrew, sin_add_nat_mul_two_pi]
  have hzero : 2 * Real.sin (θ / 2) *
      ∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = 0 := by
    rw [htele, hfM, sub_self]
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact False.elim (ne_of_gt (mul_pos two_pos hsin_pos) h1)
  · exact h2

/-- Difference-cosine orthogonality: for `a ≠ b` with `a < M` and `b < M`,
`∑_{k < M} cos(2π k/M * a - 2π k/M * b) = 0`. -/
lemma sum_cos_dft_sub_eq_zero {M a b : ℕ} (haM : a < M) (hbM : b < M) (hne : a ≠ b) :
    ∑ k ∈ range M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (a : ℝ) -
        2 * Real.pi * (k : ℝ) / (M : ℝ) * (b : ℝ)) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcongr : ∀ k ∈ range M,
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (a : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (b : ℝ)) =
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((b - a : ℕ) : ℝ)) := by
      intro k _
      have harg : 2 * Real.pi * (k : ℝ) / (M : ℝ) * (a : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (b : ℝ) =
          -(2 * Real.pi * (k : ℝ) / (M : ℝ) * ((b - a : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; ring
      rw [harg, Real.cos_neg]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_cos_dft_eq_zero (by omega) (by omega)
  · have hcongr : ∀ k ∈ range M,
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (a : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (b : ℝ)) =
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((a - b : ℕ) : ℝ)) := by
      intro k _
      have harg : 2 * Real.pi * (k : ℝ) / (M : ℝ) * (a : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (b : ℝ) =
          2 * Real.pi * (k : ℝ) / (M : ℝ) * ((a - b : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hgt)]; ring
      rw [harg]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_cos_dft_eq_zero (by omega) (by omega)

/-- Product-to-sum cosine orthogonality for `1 ≤ d, h` with `d + h < M`. -/
lemma sum_cos_dft_mul {M d h : ℕ} (hd1 : 1 ≤ d) (hh1 : 1 ≤ h) (hsum : d + h < M) :
    ∑ k ∈ range M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (h : ℝ)) =
      if d = h then (M : ℝ) / 2 else 0 := by
  have h2 : 2 * ∑ k ∈ range M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (h : ℝ)) =
      (∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) -
        2 * Real.pi * (k : ℝ) / (M : ℝ) * (h : ℝ))) +
      (∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((d + h : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hadd : 2 * Real.pi * (k : ℝ) / (M : ℝ) * ((d + h : ℕ) : ℝ) =
        2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) +
        2 * Real.pi * (k : ℝ) / (M : ℝ) * (h : ℝ) := by push_cast; ring
    rw [hadd, Real.cos_sub, Real.cos_add]; ring
  have hplus : ∑ k ∈ range M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((d + h : ℕ) : ℝ)) = 0 :=
    sum_cos_dft_eq_zero (by omega) hsum
  by_cases hdh : d = h
  · subst hdh
    have hrhs : (if d = d then (M : ℝ) / 2 else 0) = (M : ℝ) / 2 := by simp
    have hminus : ∑ k ∈ range M,
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = (M : ℝ) := by
      have hcongr : ∀ k ∈ range M,
          Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) -
            2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = 1 := by
        intro k _; rw [sub_self, Real.cos_zero]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [hrhs]
    linarith
  · have hrhs : (if d = h then (M : ℝ) / 2 else 0) = 0 := by simp [hdh]
    have hminus : ∑ k ∈ range M,
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ) -
          2 * Real.pi * (k : ℝ) / (M : ℝ) * (h : ℝ)) = 0 :=
      sum_cos_dft_sub_eq_zero (by omega) (by omega) hdh
    rw [hrhs]
    linarith

/-- Modular cosine orthogonality for `1 ≤ r₁, r₂ < q`. -/
lemma sum_cos_dft_mul_mod {q r₁ r₂ : ℕ} (h1a : 1 ≤ r₁) (h1b : r₁ < q)
    (h2a : 1 ≤ r₂) (h2b : r₂ < q) :
    ∑ k ∈ range q,
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) *
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ)) =
      ((if r₁ = r₂ then (q : ℝ) else 0) + (if r₁ + r₂ = q then (q : ℝ) else 0)) / 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2 : 2 * ∑ k ∈ range q,
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) *
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ)) =
      (∑ k ∈ range q, Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ) -
        2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ))) +
      (∑ k ∈ range q, Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * ((r₁ + r₂ : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hadd : 2 * Real.pi * (k : ℝ) / (q : ℝ) * ((r₁ + r₂ : ℕ) : ℝ) =
        2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ) +
        2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ) := by push_cast; ring
    rw [hadd, Real.cos_sub, Real.cos_add]; ring
  have hminus : ∑ k ∈ range q,
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ) -
        2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ)) =
      if r₁ = r₂ then (q : ℝ) else 0 := by
    by_cases h12 : r₁ = r₂
    · subst h12
      have hrhs : (if r₁ = r₁ then (q : ℝ) else 0) = (q : ℝ) := by simp
      rw [hrhs]
      have hcongr : ∀ k ∈ range q,
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ) -
            2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) = 1 := by
        intro k _; rw [sub_self, Real.cos_zero]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    · have hrhs : (if r₁ = r₂ then (q : ℝ) else 0) = 0 := by simp [h12]
      rw [hrhs]
      exact sum_cos_dft_sub_eq_zero h1b h2b h12
  have hplus : ∑ k ∈ range q,
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * ((r₁ + r₂ : ℕ) : ℝ)) =
      if r₁ + r₂ = q then (q : ℝ) else 0 := by
    rcases lt_trichotomy (r₁ + r₂) q with hlt | heq | hgt
    · have hne : r₁ + r₂ ≠ q := by omega
      have hrhs : (if r₁ + r₂ = q then (q : ℝ) else 0) = 0 := by simp [hne]
      rw [hrhs]
      exact sum_cos_dft_eq_zero (by omega) hlt
    · have hrhs : (if r₁ + r₂ = q then (q : ℝ) else 0) = (q : ℝ) := by simp [heq]
      rw [hrhs, heq]
      have hcongr : ∀ k ∈ range q,
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (q : ℝ)) = 1 := by
        intro k _
        rw [div_mul_cancel₀ _ (ne_of_gt hq_pos)]
        have harg : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
        rw [harg, cos_add_nat_mul_two_pi, Real.cos_zero]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    · have hne : r₁ + r₂ ≠ q := by omega
      have hrhs : (if r₁ + r₂ = q then (q : ℝ) else 0) = 0 := by simp [hne]
      rw [hrhs]
      set d := r₁ + r₂ - q
      have hcongr : ∀ k ∈ range q,
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * ((r₁ + r₂ : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (d : ℝ)) := by
        intro k _
        have hsum_eq : r₁ + r₂ = d + q := by omega
        have harg : 2 * Real.pi * (k : ℝ) / (q : ℝ) * ((r₁ + r₂ : ℕ) : ℝ) =
            2 * Real.pi * (k : ℝ) / (q : ℝ) * (d : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          rw [hsum_eq]; push_cast
          rw [mul_add, div_mul_cancel₀ _ (ne_of_gt hq_pos)]
          ring
        rw [harg, cos_add_nat_mul_two_pi]
      rw [Finset.sum_congr rfl hcongr]
      exact sum_cos_dft_eq_zero (by omega) (by omega)
  rw [hminus, hplus] at h2
  linarith

/-- Cosine DFT of a residue set `R ⊆ {1, ..., q - 1}` at frequency `k`. -/
noncomputable def dftCos (R : Finset ℕ) (q k : ℕ) : ℝ :=
  ∑ r ∈ R, Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r : ℝ))

/-- Part 4B.1 (robust quantitative form): any nonempty symmetric subset
`R = -R ⊆ {1, ..., q - 1}` with `dftCos R q k ≤ η` for all `1 ≤ k < q`
satisfies `q ≤ 2 * |R| + (q - 2) * η`. -/
theorem periodic_obstruction_robust {R : Finset ℕ} {q : ℕ} {η : ℝ}
    (hR_sub : R ⊆ Ico 1 q)
    (hR_sym : ∀ r ∈ R, q - r ∈ R)
    (hR_ne : R.Nonempty)
    (hbound : ∀ k ∈ Ico 1 q, dftCos R q k ≤ η) :
    (q : ℝ) ≤ 2 * (R.card : ℝ) + ((q : ℝ) - 2) * η := by
  rcases hR_ne with ⟨r₀, hr₀⟩
  have hr0_ico := mem_Ico.mp (hR_sub hr₀)
  have hq2 : 2 ≤ q := by omega
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by
    have : 0 < R.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
    exact_mod_cast this
  have hrange : range q = insert 0 (Ico 1 q) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  have h0not : 0 ∉ Ico 1 q := by simp
  have hdft0 : dftCos R q 0 = (R.card : ℝ) := by
    unfold dftCos
    have hcongr : ∀ r ∈ R, Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (q : ℝ) * (r : ℝ)) = 1 := by
      intro r _; simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_all : ∑ k ∈ range q, dftCos R q k = 0 := by
    unfold dftCos
    rw [Finset.sum_comm]
    have hcongr : ∀ r ∈ R, ∑ k ∈ range q,
        Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r : ℝ)) = 0 := by
      intro r hr
      have hico := mem_Ico.mp (hR_sub hr)
      exact sum_cos_dft_eq_zero hico.1 hico.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
  have hsum_nz : ∑ k ∈ Ico 1 q, dftCos R q k = -(R.card : ℝ) := by
    rw [hrange, Finset.sum_insert h0not, hdft0] at hsum_all
    linarith
  have hparseval_all : ∑ k ∈ range q, (dftCos R q k) ^ 2 = (q : ℝ) * (R.card : ℝ) := by
    have hexp : ∀ k ∈ range q, (dftCos R q k) ^ 2 =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R,
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ)) := by
      intro k _
      unfold dftCos
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r₁ _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hinner : ∀ r₁ ∈ R,
        (∑ k ∈ range q, ∑ r₂ ∈ R,
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ))) = (q : ℝ) := by
      intro r₁ hr₁
      have h1 := mem_Ico.mp (hR_sub hr₁)
      rw [Finset.sum_comm]
      have hterm : ∀ r₂ ∈ R,
          (∑ k ∈ range q,
            Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₁ : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r₂ : ℝ))) =
          ((if r₁ = r₂ then (q : ℝ) else 0) + (if r₁ + r₂ = q then (q : ℝ) else 0)) / 2 := by
        intro r₂ hr₂
        have h2 := mem_Ico.mp (hR_sub hr₂)
        exact sum_cos_dft_mul_mod h1.1 h1.2 h2.1 h2.2
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      have hs1 : ∑ r₂ ∈ R, (if r₁ = r₂ then (q : ℝ) else 0) = (q : ℝ) := by
        have hrew : ∀ r₂ ∈ R, (if r₁ = r₂ then (q : ℝ) else 0) =
            (if r₂ = r₁ then (q : ℝ) else 0) := by
          intro r₂ _
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hrew]
        simp [hr₁]
      have hs2 : ∑ r₂ ∈ R, (if r₁ + r₂ = q then (q : ℝ) else 0) = (q : ℝ) := by
        have hrew : ∀ r₂ ∈ R, (if r₁ + r₂ = q then (q : ℝ) else 0) =
            (if r₂ = q - r₁ then (q : ℝ) else 0) := by
          intro r₂ _
          split_ifs <;> first | rfl | omega
        rw [Finset.sum_congr rfl hrew]
        simp [hR_sym r₁ hr₁]
      rw [hs1, hs2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hparseval_nz : ∑ k ∈ Ico 1 q, (dftCos R q k) ^ 2 =
      (q : ℝ) * (R.card : ℝ) - (R.card : ℝ) ^ 2 := by
    rw [hrange, Finset.sum_insert h0not, hdft0] at hparseval_all
    linarith
  have hquad_le : ∑ k ∈ Ico 1 q,
      ((dftCos R q k) ^ 2 + ((R.card : ℝ) - η) * dftCos R q k - η * (R.card : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    have hub : dftCos R q k ≤ η := hbound k hk
    have hlb : -(R.card : ℝ) ≤ dftCos R q k := by
      unfold dftCos
      have h1 : ∑ _r ∈ R, (-1 : ℝ) ≤
          ∑ r ∈ R, Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) * (r : ℝ)) :=
        Finset.sum_le_sum fun r _ => Real.neg_one_le_cos _
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hfac : (dftCos R q k) ^ 2 + ((R.card : ℝ) - η) * dftCos R q k - η * (R.card : ℝ) =
        (dftCos R q k - η) * (dftCos R q k + (R.card : ℝ)) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hcard_ico : ((Ico 1 q).card : ℝ) = (q : ℝ) - 1 := by
    simp only [Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hcard_ico, hparseval_nz, hsum_nz] at hquad_le
  have hid : (q : ℝ) * (R.card : ℝ) - (R.card : ℝ) ^ 2 + ((R.card : ℝ) - η) * -(R.card : ℝ) -
      ((q : ℝ) - 1) * (η * (R.card : ℝ)) =
      (R.card : ℝ) * ((q : ℝ) - (2 * (R.card : ℝ) + ((q : ℝ) - 2) * η)) := by ring
  rw [hid] at hquad_le
  have hmul : (R.card : ℝ) * (q : ℝ) ≤
      (R.card : ℝ) * (2 * (R.card : ℝ) + ((q : ℝ) - 2) * η) := by linarith
  exact le_of_mul_le_mul_left hmul hR_pos

/-- Part 4B.1 (exact form): no nonempty symmetric `R = -R ⊆ {1, ..., q - 1}` with
all nonzero cosine Fourier coefficients `≤ 0` can have density `< 1/2` (`q ≤ 2 * |R|`). -/
theorem periodic_obstruction_density_ge_half {R : Finset ℕ} {q : ℕ}
    (hR_sub : R ⊆ Ico 1 q)
    (hR_sym : ∀ r ∈ R, q - r ∈ R)
    (hR_ne : R.Nonempty)
    (hbound : ∀ k ∈ Ico 1 q, dftCos R q k ≤ 0) :
    q ≤ 2 * R.card := by
  have h := periodic_obstruction_robust hR_sub hR_sym hR_ne hbound
  have hr : (q : ℝ) ≤ ((2 * R.card : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hr

/-- Squared modulus of an exponential sum `|∑_{a ∈ s} e^{i θ a}|^2`. -/
noncomputable def expSumSq (s : Finset ℕ) (θ : ℝ) : ℝ :=
  (∑ a ∈ s, Real.cos (θ * (a : ℝ))) ^ 2 + (∑ a ∈ s, Real.sin (θ * (a : ℝ))) ^ 2

/-- Expansion of `|∑_{a ∈ s} e^{i θ a}|^2` over positive pairwise differences. -/
lemma expSumSq_eq (s : Finset ℕ) (θ : ℝ) :
    expSumSq s θ =
      (s.card : ℝ) +
        2 * ∑ p ∈ (s ×ˢ s).filter (fun p => p.2 < p.1),
          Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
  unfold expSumSq
  have hsq : ∀ f : ℕ → ℝ, (∑ a ∈ s, f a) ^ 2 = ∑ p ∈ s ×ˢ s, f p.1 * f p.2 := by
    intro f
    rw [sq, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  rw [hsq (fun a => Real.cos (θ * (a : ℝ))), hsq (fun a => Real.sin (θ * (a : ℝ))),
    ← Finset.sum_add_distrib]
  have hcomb : ∑ p ∈ s ×ˢ s,
      (Real.cos (θ * (p.1 : ℝ)) * Real.cos (θ * (p.2 : ℝ)) +
        Real.sin (θ * (p.1 : ℝ)) * Real.sin (θ * (p.2 : ℝ))) =
      ∑ p ∈ s ×ˢ s, Real.cos (θ * (p.1 : ℝ) - θ * (p.2 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact (Real.cos_sub (θ * (p.1 : ℝ)) (θ * (p.2 : ℝ))).symm
  rw [hcomb]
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
  have hDiag_sum : ∑ p ∈ Diag, Real.cos (θ * (p.1 : ℝ) - θ * (p.2 : ℝ)) = (s.card : ℝ) := by
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
    have hcongr : ∑ x ∈ s, Real.cos (θ * (x : ℝ) - θ * (x : ℝ)) = ∑ _x ∈ s, (1 : ℝ) :=
      Finset.sum_congr rfl fun x _ => by rw [sub_self, Real.cos_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hLt_sum : ∑ p ∈ Lt, Real.cos (θ * (p.1 : ℝ) - θ * (p.2 : ℝ)) =
      ∑ p ∈ Lt, Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ h
    simp only [Lt, mem_filter] at h
    have harg : θ * (a : ℝ) - θ * (b : ℝ) = θ * ((a - b : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt h.2)]; ring
    rw [harg]
  have hGt_sum : ∑ p ∈ Gt, Real.cos (θ * (p.1 : ℝ) - θ * (p.2 : ℝ)) =
      ∑ p ∈ Lt, Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
    rw [hGt, Finset.sum_image]
    · apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ h
      simp only [Lt, mem_filter] at h
      have harg : θ * (b : ℝ) - θ * (a : ℝ) = -(θ * ((a - b : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (le_of_lt h.2)]; ring
      rw [harg, Real.cos_neg]
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have htotal : ∑ p ∈ s ×ˢ s, Real.cos (θ * (p.1 : ℝ) - θ * (p.2 : ℝ)) =
      (s.card : ℝ) + 2 * ∑ p ∈ Lt, Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      hDiag_sum, hLt_sum, hGt_sum]
    ring
  exact htotal

/-- Unnormalized sliding-window power spectrum `P_{A,L}(θ) = ∑_{t < B + L} |∑_{a ∈ W_t} e^{i θ a}|^2`. -/
noncomputable def winSpectrum (A : Finset ℕ) (B L : ℕ) (θ : ℝ) : ℝ :=
  ∑ t ∈ range (B + L), expSumSq (A.filter (fun a => a ≤ t ∧ t < a + L)) θ

/-- Expansion of `winSpectrum` over `posDiffs A` truncated to `< L`. -/
lemma winSpectrum_eq_posDiffs {A : Finset ℕ} {B : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B) (L : ℕ) (θ : ℝ) :
    winSpectrum A B L θ =
      (L : ℝ) * (A.card : ℝ) +
        2 * ∑ d ∈ (posDiffs A).filter (fun d => d < L),
          ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
  let W : ℕ → Finset ℕ := fun t => A.filter (fun a => a ≤ t ∧ t < a + L)
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  have hexp : ∀ t ∈ range (B + L),
      expSumSq (W t) θ =
        ((W t).card : ℝ) +
          2 * ∑ p ∈ (W t ×ˢ W t).filter (fun p => p.2 < p.1),
            Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := fun t _ => expSumSq_eq (W t) θ
  unfold winSpectrum
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin : ∑ t ∈ range (B + L), ((W t).card : ℝ) = (L : ℝ) * (A.card : ℝ) := by
    have hcard : ∀ t ∈ range (B + L),
        ((W t).card : ℝ) = ∑ a ∈ A, if a ≤ t ∧ t < a + L then (1 : ℝ) else 0 := by
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    have hinner : ∀ a ∈ A,
        (∑ t ∈ range (B + L), if a ≤ t ∧ t < a + L then (1 : ℝ) else 0) = (L : ℝ) := by
      intro a ha
      have ha_le : a ≤ B := hA_le a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hset : (range (B + L)).filter (fun t => a ≤ t ∧ t < a + L) = Ico a (a + L) := by
        ext t
        simp only [mem_filter, mem_range, mem_Ico]
        constructor <;> intro h <;> omega
      rw [hset]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpair : ∑ t ∈ range (B + L),
      ∑ p ∈ (W t ×ˢ W t).filter (fun p => p.2 < p.1),
        Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
      ∑ p ∈ Lt, ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
    have hfilt : ∀ t ∈ range (B + L),
        (W t ×ˢ W t).filter (fun p => p.2 < p.1) =
          Lt.filter (fun p => p.1 ≤ t ∧ t < p.2 + L) := by
      intro t _
      ext ⟨a, b⟩
      simp only [W, Lt, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, ha1, _⟩, ⟨hb, _, hb2⟩⟩, hlt⟩
        exact ⟨⟨⟨ha, hb⟩, hlt⟩, ha1, hb2⟩
      · rintro ⟨⟨⟨ha, hb⟩, hlt⟩, ha1, hb2⟩
        exact ⟨⟨⟨ha, ha1, by omega⟩, ⟨hb, by omega, hb2⟩⟩, hlt⟩
    have hstep1 : ∀ t ∈ range (B + L),
        ∑ p ∈ (W t ×ˢ W t).filter (fun p => p.2 < p.1),
          Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
        ∑ p ∈ Lt, if p.1 ≤ t ∧ t < p.2 + L
          then Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) else 0 := by
      intro t ht
      rw [hfilt t ht, Finset.sum_filter]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Lt, mem_filter, mem_product] at hp
    have hp1_le : p.1 ≤ B := hA_le p.1 hp.1.1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : (range (B + L)).filter (fun t => p.1 ≤ t ∧ t < p.2 + L) =
        Ico p.1 (p.2 + L) := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico]
      constructor <;> intro h <;> omega
    have hcard : (Ico p.1 (p.2 + L)).card = L - (p.1 - p.2) := by
      simp only [Nat.card_Ico]; omega
    rw [hset, hcard]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Lt, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1 h1.1.2 h2.1.1 h2.1.2 h1.2 h2.2 heq
    exact Prod.ext ha hb
  have himg : ∑ p ∈ Lt, ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
      ∑ d ∈ posDiffs A, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
    change ∑ p ∈ Lt, ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
        ∑ d ∈ Lt.image (fun p => p.1 - p.2), ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))
    exact (Finset.sum_image (f := fun d => ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))) hinj).symm
  have htrim : ∑ d ∈ (posDiffs A).filter (fun d => d < L),
        ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) =
      ∑ d ∈ posDiffs A, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
    apply Finset.sum_subset (filter_subset _ _)
    intro d hd hnot
    have hge : L ≤ d := by
      by_contra hlt
      exact hnot (mem_filter.mpr ⟨hd, by omega⟩)
    have hz : L - d = 0 := by omega
    rw [hz]; simp
  rw [hlin, hpair, himg, ← htrim]

/-- Part 5B (Step 2, exact in `ℕ`): for every `X ⊆ [N₀, N₀ + Δ]`,
`4 * ∑_{x₂ < x₁ ∈ X} (x₁ - x₂) ≤ Δ * |X|^2`. -/
theorem four_mul_sum_sub_le_span_mul_sq {X : Finset ℕ} {N₀ Δ : ℕ}
    (hX : ∀ x ∈ X, N₀ ≤ x ∧ x ≤ N₀ + Δ) :
    4 * ∑ p ∈ (X ×ˢ X).filter (fun p => p.2 < p.1), (p.1 - p.2) ≤ Δ * X.card ^ 2 := by
  let LtX := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hsub_eq : ∀ p ∈ LtX, p.1 - p.2 =
      ∑ t ∈ Ico N₀ (N₀ + Δ), if p.2 ≤ t ∧ t < p.1 then 1 else 0 := by
    intro p hp
    simp only [LtX, mem_filter, mem_product] at hp
    have h1 := hX p.1 hp.1.1
    have h2 := hX p.2 hp.1.2
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hset : (Ico N₀ (N₀ + Δ)).filter (fun t => p.2 ≤ t ∧ t < p.1) = Ico p.2 p.1 := by
      ext t
      simp only [mem_filter, mem_Ico]
      constructor <;> intro h <;> omega
    rw [hset]; simp
  have hswap : ∑ p ∈ LtX, (p.1 - p.2) =
      ∑ t ∈ Ico N₀ (N₀ + Δ),
        (X.filter (fun x => t < x)).card * (X.filter (fun x => x ≤ t)).card := by
    rw [Finset.sum_congr rfl hsub_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hprod : LtX.filter (fun p => p.2 ≤ t ∧ t < p.1) =
        (X.filter (fun x => t < x)) ×ˢ (X.filter (fun x => x ≤ t)) := by
      ext ⟨x₁, x₂⟩
      simp only [LtX, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, hle, hlt⟩
        exact ⟨⟨h1, hlt⟩, ⟨h2, hle⟩⟩
      · rintro ⟨⟨h1, hlt⟩, ⟨h2, hle⟩⟩
        exact ⟨⟨⟨h1, h2⟩, by omega⟩, hle, hlt⟩
    rw [hprod, card_product]
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ t ∈ Ico N₀ (N₀ + Δ),
      4 * ((X.filter (fun x => t < x)).card * (X.filter (fun x => x ≤ t)).card) ≤ X.card ^ 2 := by
    intro t _
    have hdisj : Disjoint (X.filter (fun x => t < x)) (X.filter (fun x => x ≤ t)) := by
      rw [disjoint_left]
      intro x h1 h2
      simp only [mem_filter] at h1 h2
      omega
    have hunion : X.filter (fun x => t < x) ∪ X.filter (fun x => x ≤ t) = X := by
      ext x
      simp only [mem_union, mem_filter]
      by_cases h : t < x
      · simp [h]
      · have hle : x ≤ t := by omega
        simp [h, hle]
    have hadd : (X.filter (fun x => t < x)).card + (X.filter (fun x => x ≤ t)).card = X.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hz : (4 * ((X.filter (fun x => t < x)).card * (X.filter (fun x => x ≤ t)).card) : ℤ) ≤
        ((X.card ^ 2 : ℕ) : ℤ) := by
      have hadd_z : ((X.filter (fun x => t < x)).card : ℤ) +
          ((X.filter (fun x => x ≤ t)).card : ℤ) = (X.card : ℤ) := by exact_mod_cast hadd
      push_cast
      nlinarith [sq_nonneg (((X.filter (fun x => t < x)).card : ℤ) -
        ((X.filter (fun x => x ≤ t)).card : ℤ))]
    exact_mod_cast hz
  calc ∑ t ∈ Ico N₀ (N₀ + Δ),
        4 * ((X.filter (fun x => t < x)).card * (X.filter (fun x => x ≤ t)).card)
      ≤ ∑ _t ∈ Ico N₀ (N₀ + Δ), X.card ^ 2 := Finset.sum_le_sum hterm
    _ = Δ * X.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; simp

/-- Part 5B (exact finite DFT Parseval bridge): for any finite Sidon set `A ⊆ [0, B]`,
any `X ⊆ [N₀, N₀ + Δ]` with `Δ ≤ L`, and any DFT grid `M ≥ max(1, L + Δ)`,
`(1/M) ∑_{k < M} P_{A,L}(2π k/M) * |∑_{x ∈ X} e^{2π i k x / M}|^2 =
  L * |A| * |X| + 2 * ∑_{x₂ < x₁ ∈ X, x₁ - x₂ ∈ D} (L - (x₁ - x₂))`. -/
theorem discrete_parseval_sidon_bridge {A X : Finset ℕ} {B N₀ Δ L M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B)
    (hX : ∀ x ∈ X, N₀ ≤ x ∧ x ≤ N₀ + Δ)
    (hΔL : Δ ≤ L)
    (hM_pos : 1 ≤ M)
    (hM_ge : L + Δ ≤ M) :
    (∑ k ∈ range M,
      winSpectrum A B L (2 * Real.pi * (k : ℝ) / (M : ℝ)) *
      expSumSq X (2 * Real.pi * (k : ℝ) / (M : ℝ))) / (M : ℝ) =
      (L : ℝ) * (A.card : ℝ) * (X.card : ℝ) +
        2 * ∑ p ∈ (X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A),
          ((L - (p.1 - p.2) : ℕ) : ℝ) := by
  let D_L := (posDiffs A).filter (fun d => d < L)
  let LtX := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hDL_rng : ∀ d ∈ D_L, 1 ≤ d ∧ d < L := by
    intro d hd
    rcases mem_filter.mp hd with ⟨hdD, hdL⟩
    rcases mem_image.mp hdD with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [mem_filter] at hab
    omega
  have hLtX_rng : ∀ p ∈ LtX, 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ Δ := by
    intro p hp
    simp only [LtX, mem_filter, mem_product] at hp
    have h1 := hX p.1 hp.1.1
    have h2 := hX p.2 hp.1.2
    omega
  have hexp : ∀ k ∈ range M,
      winSpectrum A B L (2 * Real.pi * (k : ℝ) / (M : ℝ)) *
      expSumSq X (2 * Real.pi * (k : ℝ) / (M : ℝ)) =
        (L : ℝ) * (A.card : ℝ) * (X.card : ℝ) +
        2 * ((L : ℝ) * (A.card : ℝ)) *
          (∑ p ∈ LtX, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ))) +
        2 * (X.card : ℝ) *
          (∑ d ∈ D_L, ((L - d : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ))) +
        4 * ∑ d ∈ D_L, ∑ p ∈ LtX, ((L - d : ℕ) : ℝ) *
          (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ))) := by
    intro k _
    rw [winSpectrum_eq_posDiffs hSidon hA_le L, expSumSq_eq X]
    have hprod :
        (∑ d ∈ D_L, ((L - d : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ))) *
        (∑ p ∈ LtX, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ))) =
        ∑ d ∈ D_L, ∑ p ∈ LtX, ((L - d : ℕ) : ℝ) *
          (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    dsimp only [D_L, LtX] at hprod ⊢
    linarith
  have hT1 : ∑ _k ∈ range M, (L : ℝ) * (A.card : ℝ) * (X.card : ℝ) =
      (M : ℝ) * ((L : ℝ) * (A.card : ℝ) * (X.card : ℝ)) := by
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hT2 : ∑ k ∈ range M,
      ∑ p ∈ LtX, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ)) = 0 := by
    rw [Finset.sum_comm]
    have hcongr : ∀ p ∈ LtX,
        ∑ k ∈ range M, Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ)) = 0 := by
      intro p hp
      have hr := hLtX_rng p hp
      exact sum_cos_dft_eq_zero hr.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
  have hT3 : ∑ k ∈ range M,
      ∑ d ∈ D_L, ((L - d : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = 0 := by
    rw [Finset.sum_comm]
    have hcongr : ∀ d ∈ D_L,
        ∑ k ∈ range M,
          ((L - d : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) = 0 := by
      intro d hd
      have hr := hDL_rng d hd
      rw [← Finset.mul_sum, sum_cos_dft_eq_zero hr.1 (by omega), mul_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
  have hT4 : 4 * ∑ k ∈ range M, ∑ d ∈ D_L, ∑ p ∈ LtX, ((L - d : ℕ) : ℝ) *
      (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
        Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ))) =
      (M : ℝ) * (2 * ∑ p ∈ (X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A),
        ((L - (p.1 - p.2) : ℕ) : ℝ)) := by
    rw [Finset.sum_comm]
    have hstep1 : ∀ d ∈ D_L,
        (∑ k ∈ range M, ∑ p ∈ LtX, ((L - d : ℕ) : ℝ) *
          (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * (d : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) * ((p.1 - p.2 : ℕ) : ℝ)))) =
        ∑ p ∈ LtX, if d = p.1 - p.2 then ((L - d : ℕ) : ℝ) * ((M : ℝ) / 2) else 0 := by
      intro d hd
      have hrd := hDL_rng d hd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      have hrp := hLtX_rng p hp
      rw [← Finset.mul_sum, sum_cos_dft_mul hrd.1 hrp.1 (by omega)]
      by_cases hdp : d = p.1 - p.2 <;> simp [hdp]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    have hstep2 : ∀ p ∈ LtX,
        (∑ d ∈ D_L, if d = p.1 - p.2 then ((L - d : ℕ) : ℝ) * ((M : ℝ) / 2) else 0) =
        if p.1 - p.2 ∈ posDiffs A then ((L - (p.1 - p.2) : ℕ) : ℝ) * ((M : ℝ) / 2) else 0 := by
      intro p _
      have hite : ∑ d ∈ D_L, (if d = p.1 - p.2 then ((L - d : ℕ) : ℝ) * ((M : ℝ) / 2) else 0) =
          if p.1 - p.2 ∈ D_L then ((L - (p.1 - p.2) : ℕ) : ℝ) * ((M : ℝ) / 2) else 0 := by
        simp
      rw [hite]
      dsimp only [D_L]
      by_cases h2 : p.1 - p.2 ∈ posDiffs A
      · by_cases hlt : p.1 - p.2 < L
        · have h1 : p.1 - p.2 ∈ (posDiffs A).filter (fun d => d < L) :=
            mem_filter.mpr ⟨h2, hlt⟩
          simp [h1, h2]
        · have h1 : p.1 - p.2 ∉ (posDiffs A).filter (fun d => d < L) :=
            fun hm => hlt (mem_filter.mp hm).2
          have hz : L - (p.1 - p.2) = 0 := by omega
          simp [h1, h2, hz]
      · have h1 : p.1 - p.2 ∉ (posDiffs A).filter (fun d => d < L) :=
          fun hm => h2 (mem_filter.mp hm).1
        simp [h1, h2]
    rw [Finset.sum_congr rfl hstep2, ← Finset.sum_filter]
    have hfilt : LtX.filter (fun p => p.1 - p.2 ∈ posDiffs A) =
        (X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A) := by
      ext p; simp only [LtX, mem_filter, and_assoc]
    rw [hfilt, ← Finset.sum_mul]
    ring
  have hsum_all : ∑ k ∈ range M,
      winSpectrum A B L (2 * Real.pi * (k : ℝ) / (M : ℝ)) *
      expSumSq X (2 * Real.pi * (k : ℝ) / (M : ℝ)) =
      (M : ℝ) * ((L : ℝ) * (A.card : ℝ) * (X.card : ℝ) +
        2 * ∑ p ∈ (X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A),
          ((L - (p.1 - p.2) : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hT1, ← Finset.mul_sum, hT2, ← Finset.mul_sum, hT3,
      ← Finset.mul_sum, hT4]
    ring
  rw [hsum_all, mul_div_cancel_left₀ _ (ne_of_gt hM_r)]

/-- Part 5B (combined `S₂(X)` lower bound):
`L * |A| * |X| + L * S₂(X) - (Δ / 2) * |X|^2 ≤ (1/M) ∑_{k < M} P_{A,L}(2π k/M) * |∑_X e^{2π i k x/M}|^2`. -/
theorem discrete_parseval_S2_lower_bound {A X : Finset ℕ} {B N₀ Δ L M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B)
    (hX : ∀ x ∈ X, N₀ ≤ x ∧ x ≤ N₀ + Δ)
    (hΔL : Δ ≤ L)
    (hM_pos : 1 ≤ M)
    (hM_ge : L + Δ ≤ M) :
    (L : ℝ) * (A.card : ℝ) * (X.card : ℝ) +
      (L : ℝ) * (2 * (((X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A)).card : ℝ)) -
      (Δ : ℝ) / 2 * (X.card : ℝ) ^ 2 ≤
      (∑ k ∈ range M,
        winSpectrum A B L (2 * Real.pi * (k : ℝ) / (M : ℝ)) *
        expSumSq X (2 * Real.pi * (k : ℝ) / (M : ℝ))) / (M : ℝ) := by
  rw [discrete_parseval_sidon_bridge hSidon hA_le hX hΔL hM_pos hM_ge]
  let Hits := (X ×ˢ X).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ∈ posDiffs A)
  let LtX := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hcast : ∀ p ∈ Hits, ((L - (p.1 - p.2) : ℕ) : ℝ) = (L : ℝ) - ((p.1 - p.2 : ℕ) : ℝ) := by
    intro p hp
    simp only [Hits, mem_filter, mem_product] at hp
    have h1 := hX p.1 hp.1.1
    have h2 := hX p.2 hp.1.2
    exact Nat.cast_sub (by omega)
  have hsplit : ∑ p ∈ Hits, ((L - (p.1 - p.2) : ℕ) : ℝ) =
      (Hits.card : ℝ) * (L : ℝ) - ∑ p ∈ Hits, ((p.1 - p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsub : Hits ⊆ LtX := by
    intro p hp
    simp only [Hits, LtX, mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hmono : ∑ p ∈ Hits, ((p.1 - p.2 : ℕ) : ℝ) ≤ ∑ p ∈ LtX, ((p.1 - p.2 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hspan_nat := four_mul_sum_sub_le_span_mul_sq hX
  have hspan_r : 4 * ∑ p ∈ LtX, ((p.1 - p.2 : ℕ) : ℝ) ≤ (Δ : ℝ) * (X.card : ℝ) ^ 2 := by
    have h : ((4 * ∑ p ∈ LtX, (p.1 - p.2) : ℕ) : ℝ) ≤ ((Δ * X.card ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hspan_nat
    push_cast at h
    exact h
  dsimp only [Hits] at hsplit hmono
  linarith

#print axioms periodic_obstruction_robust
#print axioms periodic_obstruction_density_ge_half
#print axioms four_mul_sum_sub_le_span_mul_sq
#print axioms discrete_parseval_sidon_bridge
#print axioms discrete_parseval_S2_lower_bound

end SidonLower