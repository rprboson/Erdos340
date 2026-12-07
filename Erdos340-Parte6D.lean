import Mathlib

/-!
# Fourier Master Inequality and Harmonic Suppression for Sidon Sets (Part 6D)

Self-contained formalization with zero `sorry`s:
- `fejerKernel_eq` / `sin_sq_mul_fejerKernel` / `fejerKernel_le_inv_sin_sq`:
  Exact Fejér kernel expansion and Dirichlet upper bound `F_L(θ) ≤ 1 / sin(θ/2)^2`.
- `sidon_fourier_master_eq` / `sidon_fourier_master_bound` / `sidon_fourier_master_off_zero`:
  Exact sliding-window Fourier identity and Master Inequality for any finite Sidon set.
- `sidon_harmonic_suppression`:
  Exact finitary harmonic suppression inequality for all `K ≥ 2`.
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

/-- Exact triangular sum: `2 * ∑ d ∈ Ico 1 M, (M - d) = M * (M - 1)`. -/
lemma two_mul_sum_Ico_sub (M : ℕ) :
    2 * ∑ d ∈ Ico 1 M, (M - d) = M * (M - 1) := by
  cases M with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : Ico 1 (k + 2) = insert (k + 1) (Ico 1 (k + 1)) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      have hnotmem : k + 1 ∉ Ico 1 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hshift : ∑ d ∈ Ico 1 (k + 1), (k + 2 - d) =
          (∑ d ∈ Ico 1 (k + 1), (k + 1 - d)) + k := by
        have hcongr : ∑ d ∈ Ico 1 (k + 1), (k + 2 - d) =
            ∑ d ∈ Ico 1 (k + 1), ((k + 1 - d) + 1) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [mem_Ico] at hd
          omega
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        simp
      rw [hshift]
      have h1 : k + 2 - (k + 1) = 1 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      have h3 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      rw [h3] at ih
      nlinarith

/-- Version-proof telescoping sum on `range L`. -/
lemma sum_range_sub_real (f : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ range L, (f (j + 1) - f j) = f L - f 0 := by
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Squared modulus of an exponential sum `|∑_{a ∈ s} e^{i θ a}|^2` expanded over
positive pairwise differences. -/
lemma sq_sum_cos_add_sq_sum_sin (s : Finset ℕ) (θ : ℝ) :
    (∑ a ∈ s, Real.cos (θ * (a : ℝ))) ^ 2 + (∑ a ∈ s, Real.sin (θ * (a : ℝ))) ^ 2 =
      (s.card : ℝ) +
        2 * ∑ p ∈ (s ×ˢ s).filter (fun p => p.2 < p.1),
          Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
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

/-- Counting ordered pairs `b < a < L` grouped by their difference `d = a - b`. -/
lemma sum_pairs_range_lt (f : ℕ → ℝ) (L : ℕ) :
    ∑ p ∈ ((range L) ×ˢ (range L)).filter (fun p => p.2 < p.1), f (p.1 - p.2) =
      ∑ d ∈ Ico 1 L, ((L - d : ℕ) : ℝ) * f d := by
  induction L with
  | zero => simp
  | succ k ih =>
    let S₁ := ((range k) ×ˢ (range k)).filter (fun p => p.2 < p.1)
    let S₂ := (range k).image (fun b => (k, b))
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [S₁, S₂, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨b', _, rfl, rfl⟩
      omega
    have hunion : S₁ ∪ S₂ =
        ((range (k + 1)) ×ˢ (range (k + 1))).filter (fun p => p.2 < p.1) := by
      ext ⟨a, b⟩
      simp only [S₁, S₂, mem_union, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨b', hb', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hlt⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨ha, hb⟩, hlt⟩
        by_cases hak : a = k
        · right; exact ⟨b, by omega, hak.symm, rfl⟩
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
    have hS2 : ∑ p ∈ S₂, f (p.1 - p.2) = ∑ d ∈ Ico 1 (k + 1), f d := by
      have hinj1 : Set.InjOn (fun b : ℕ => (k, b)) ((range k : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [Finset.sum_image hinj1]
      have himg : (range k).image (fun b => k - b) = Ico 1 (k + 1) := by
        ext d
        simp only [mem_image, mem_range, mem_Ico]
        constructor
        · rintro ⟨b, hb, rfl⟩; omega
        · rintro ⟨h1, h2⟩; exact ⟨k - d, by omega, by omega⟩
      have hinj2 : Set.InjOn (fun b : ℕ => k - b) ((range k : Finset ℕ) : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, mem_range] at hb₁ hb₂
        omega
      rw [← himg, Finset.sum_image hinj2]
    have hstep : ∑ d ∈ Ico 1 (k + 1), ((k + 1 - d : ℕ) : ℝ) * f d =
        (∑ d ∈ Ico 1 (k + 1), ((k - d : ℕ) : ℝ) * f d) + ∑ d ∈ Ico 1 (k + 1), f d := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      rw [mem_Ico] at hd
      have hnat : k + 1 - d = (k - d) + 1 := by omega
      rw [hnat]; push_cast; ring
    have htrim : ∑ d ∈ Ico 1 k, ((k - d : ℕ) : ℝ) * f d =
        ∑ d ∈ Ico 1 (k + 1), ((k - d : ℕ) : ℝ) * f d := by
      apply Finset.sum_subset
      · intro d hd; rw [mem_Ico] at hd ⊢; omega
      · intro d hd hnot
        rw [mem_Ico] at hd
        have hge : k ≤ d := by
          by_contra hlt
          exact hnot (mem_Ico.mpr ⟨hd.1, by omega⟩)
        have hz : k - d = 0 := by omega
        rw [hz]; simp
    rw [← hunion, Finset.sum_union hdisj, ih, hS2, hstep, htrim]

/-- Unnormalized Fejér kernel `F_L(θ) = |∑_{j < L} e^{i θ j}|^2`. -/
noncomputable def fejerKernel (L : ℕ) (θ : ℝ) : ℝ :=
  (∑ j ∈ range L, Real.cos (θ * (j : ℝ))) ^ 2 +
    (∑ j ∈ range L, Real.sin (θ * (j : ℝ))) ^ 2

lemma fejerKernel_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ fejerKernel L θ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact trigonometric expansion of the Fejér kernel:
`F_L(θ) = L + 2 * ∑_{1 ≤ d < L} (L - d) * cos(θ * d)`. -/
theorem fejerKernel_eq (L : ℕ) (θ : ℝ) :
    fejerKernel L θ =
      (L : ℝ) + 2 * ∑ d ∈ Ico 1 L, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
  unfold fejerKernel
  rw [sq_sum_cos_add_sq_sum_sin, card_range,
    sum_pairs_range_lt (fun d => Real.cos (θ * (d : ℝ))) L]

/-- Exact Dirichlet–Fejér identity: `sin(θ/2)^2 * F_L(θ) = sin(L * θ / 2)^2`. -/
theorem sin_sq_mul_fejerKernel (L : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) ^ 2 * fejerKernel L θ = Real.sin (θ * (L : ℝ) / 2) ^ 2 := by
  let f : ℕ → ℝ := fun k => Real.sin (θ * (k : ℝ) - θ / 2)
  let g : ℕ → ℝ := fun k => Real.cos (θ * (k : ℝ) - θ / 2)
  have hcos : 2 * Real.sin (θ / 2) * ∑ j ∈ range L, Real.cos (θ * (j : ℝ)) = f L - f 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ range L,
        2 * Real.sin (θ / 2) * Real.cos (θ * (j : ℝ)) = f (j + 1) - f j := by
      intro j _
      dsimp only [f]; push_cast
      have h1 : θ * ((j : ℝ) + 1) - θ / 2 = θ * (j : ℝ) + θ / 2 := by ring
      rw [h1, Real.sin_add, Real.sin_sub]; ring
    rw [Finset.sum_congr rfl hterm, sum_range_sub_real]
  have hsin : 2 * Real.sin (θ / 2) * ∑ j ∈ range L, Real.sin (θ * (j : ℝ)) = -(g L - g 0) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ range L,
        2 * Real.sin (θ / 2) * Real.sin (θ * (j : ℝ)) = -(g (j + 1) - g j) := by
      intro j _
      dsimp only [g]; push_cast
      have h1 : θ * ((j : ℝ) + 1) - θ / 2 = θ * (j : ℝ) + θ / 2 := by ring
      rw [h1, Real.cos_add, Real.cos_sub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_range_sub_real]
  have h4 : 4 * (Real.sin (θ / 2) ^ 2 * fejerKernel L θ) =
      (f L - f 0) ^ 2 + (-(g L - g 0)) ^ 2 := by
    have hL : 4 * (Real.sin (θ / 2) ^ 2 * fejerKernel L θ) =
        (2 * Real.sin (θ / 2) * ∑ j ∈ range L, Real.cos (θ * (j : ℝ))) ^ 2 +
        (2 * Real.sin (θ / 2) * ∑ j ∈ range L, Real.sin (θ * (j : ℝ))) ^ 2 := by
      unfold fejerKernel; ring
    rw [hL, hcos, hsin]
  have hring : (f L - f 0) ^ 2 + (-(g L - g 0)) ^ 2 =
      (f L ^ 2 + g L ^ 2) + (f 0 ^ 2 + g 0 ^ 2) - 2 * (g L * g 0 + f L * f 0) := by ring
  have hsqL : f L ^ 2 + g L ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsq0 : f 0 ^ 2 + g 0 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcosdiff : g L * g 0 + f L * f 0 = Real.cos (θ * (L : ℝ)) := by
    dsimp only [f, g]
    rw [← Real.cos_sub]
    congr 1; push_cast; ring
  have hdouble : Real.cos (θ * (L : ℝ)) = 1 - 2 * Real.sin (θ * (L : ℝ) / 2) ^ 2 := by
    have hcos2 := Real.cos_two_mul (θ * (L : ℝ) / 2)
    have harg : 2 * (θ * (L : ℝ) / 2) = θ * (L : ℝ) := by ring
    rw [harg] at hcos2
    have h1 := Real.sin_sq_add_cos_sq (θ * (L : ℝ) / 2)
    linarith
  rw [hring, hsqL, hsq0, hcosdiff, hdouble] at h4
  linarith

/-- Explicit off-zero upper bound on the Fejér kernel: `F_L(θ) ≤ 1 / sin(θ/2)^2`. -/
theorem fejerKernel_le_inv_sin_sq (L : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    fejerKernel L θ ≤ 1 / Real.sin (θ / 2) ^ 2 := by
  have hpos : 0 < Real.sin (θ / 2) ^ 2 := sq_pos_of_ne_zero hsin
  have hle1 : Real.sin (θ * (L : ℝ) / 2) ^ 2 ≤ 1 := by
    have h1 := Real.sin_sq_add_cos_sq (θ * (L : ℝ) / 2)
    have h2 := sq_nonneg (Real.cos (θ * (L : ℝ) / 2))
    linarith
  have hid := sin_sq_mul_fejerKernel L θ
  rw [le_div_iff₀ hpos]
  linarith

/-- Real and imaginary parts of the sliding-window exponential sum of `A`. -/
noncomputable def winCos (A : Finset ℕ) (L t : ℕ) (θ : ℝ) : ℝ :=
  ∑ a ∈ A.filter (fun a => a ≤ t ∧ t < a + L), Real.cos (θ * (a : ℝ))

noncomputable def winSin (A : Finset ℕ) (L t : ℕ) (θ : ℝ) : ℝ :=
  ∑ a ∈ A.filter (fun a => a ≤ t ∧ t < a + L), Real.sin (θ * (a : ℝ))

/-- Unnormalized sliding-window power spectrum `P_{A,L}(θ) = ∑_{t < B + L} |∑_{a ∈ W_t} e^{i θ a}|^2`. -/
noncomputable def winSpectrum (A : Finset ℕ) (B L : ℕ) (θ : ℝ) : ℝ :=
  ∑ t ∈ range (B + L), (winCos A L t θ ^ 2 + winSin A L t θ ^ 2)

lemma winSpectrum_nonneg (A : Finset ℕ) (B L : ℕ) (θ : ℝ) :
    0 ≤ winSpectrum A B L θ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact expansion of the sliding-window power spectrum for any finite set `A ⊆ [0, B]`. -/
lemma winSpectrum_eq {A : Finset ℕ} {B : ℕ}
    (hA_le : ∀ a ∈ A, a ≤ B) (L : ℕ) (θ : ℝ) :
    winSpectrum A B L θ =
      (L : ℝ) * (A.card : ℝ) +
        2 * ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1),
          ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
  let W : ℕ → Finset ℕ := fun t => A.filter (fun a => a ≤ t ∧ t < a + L)
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  have hexp : ∀ t ∈ range (B + L),
      winCos A L t θ ^ 2 + winSin A L t θ ^ 2 =
        ((W t).card : ℝ) +
          2 * ∑ p ∈ (W t ×ˢ W t).filter (fun p => p.2 < p.1),
            Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) := by
    intro t _
    exact sq_sum_cos_add_sq_sum_sin (W t) θ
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
      rw [hset]
      simp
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
      simp only [Nat.card_Ico]
      omega
    rw [hset, hcard]
  rw [hlin, hpair]

/-- Exact Fourier Master Identity for any finite Sidon set `A ⊆ [0, B]` and angle `θ ∈ ℝ`:
`P_{A,L}(θ) + 2 * ∑_{1 ≤ d < L, d ∉ D} (L - d) * cos(θ * d) = L * (|A| - 1) + F_L(θ)`. -/
theorem sidon_fourier_master_eq {A : Finset ℕ} {B : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B) (L : ℕ) (θ : ℝ) :
    winSpectrum A B L θ +
      2 * ∑ d ∈ (Ico 1 L).filter (fun d => d ∉ posDiffs A),
        ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) =
      (L : ℝ) * ((A.card : ℝ) - 1) + fejerKernel L θ := by
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  have hwin := winSpectrum_eq hA_le L θ
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Lt, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1 h1.1.2 h2.1.1 h2.1.2 h1.2 h2.2 heq
    exact Prod.ext ha hb
  have hdiff_sum :
      ∑ p ∈ Lt, ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
        ∑ d ∈ posDiffs A, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
    change ∑ p ∈ Lt, ((L - (p.1 - p.2) : ℕ) : ℝ) * Real.cos (θ * ((p.1 - p.2 : ℕ) : ℝ)) =
        ∑ d ∈ Lt.image (fun p => p.1 - p.2), ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))
    exact (Finset.sum_image (f := fun d => ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))) hinj).symm
  let Din := (Ico 1 L).filter (fun d => d ∈ posDiffs A)
  let Dout := (Ico 1 L).filter (fun d => d ∉ posDiffs A)
  have hDin_eq : ∑ d ∈ Din, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) =
      ∑ d ∈ posDiffs A, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
    apply Finset.sum_subset
    · intro d hd; exact (mem_filter.mp hd).2
    · intro d hd hnot
      rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [mem_filter, mem_product] at hab
      have hnot_ico : ¬ (1 ≤ a - b ∧ a - b < L) := fun hico =>
        hnot (mem_filter.mpr ⟨mem_Ico.mpr hico, hd⟩)
      have hz : L - (a - b) = 0 := by omega
      rw [hz]; simp
  have hdisj : Disjoint Din Dout := by
    rw [disjoint_left]
    intro d h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : Din ∪ Dout = Ico 1 L := by
    ext d
    simp only [Din, Dout, mem_union, mem_filter]
    by_cases h : d ∈ posDiffs A <;> simp [h]
  have hpart :
      (∑ d ∈ Din, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))) +
        (∑ d ∈ Dout, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ))) =
        ∑ d ∈ Ico 1 L, ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hfej := fejerKernel_eq L θ
  have hmul : (L : ℝ) * ((A.card : ℝ) - 1) = (L : ℝ) * (A.card : ℝ) - (L : ℝ) := by ring
  dsimp only [Lt, Dout] at hdiff_sum hpart
  linarith

/-- Fourier Master Inequality (Part 4A): missing differences of a Sidon set cannot have
a macroscopic positive Fourier peak. -/
theorem sidon_fourier_master_bound {A : Finset ℕ} {B : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B) (L : ℕ) (θ : ℝ) :
    2 * ∑ d ∈ (Ico 1 L).filter (fun d => d ∉ posDiffs A),
      ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) ≤
      (L : ℝ) * ((A.card : ℝ) - 1) + fejerKernel L θ := by
  have heq := sidon_fourier_master_eq hSidon hA_le L θ
  have hnn := winSpectrum_nonneg A B L θ
  linarith

/-- Explicit off-zero Fourier Master Inequality: whenever `sin(θ/2) ≠ 0`,
`2 * ∑_{1 ≤ d < L, d ∉ D} (L - d) * cos(θ * d) ≤ L * (|A| - 1) + 1 / sin(θ/2)^2`. -/
theorem sidon_fourier_master_off_zero {A : Finset ℕ} {B : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B) (L : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    2 * ∑ d ∈ (Ico 1 L).filter (fun d => d ∉ posDiffs A),
      ((L - d : ℕ) : ℝ) * Real.cos (θ * (d : ℝ)) ≤
      (L : ℝ) * ((A.card : ℝ) - 1) + 1 / Real.sin (θ / 2) ^ 2 := by
  have h1 := sidon_fourier_master_bound hSidon hA_le L θ
  have h2 := fejerKernel_le_inv_sin_sq L hsin
  linarith

/-- Exact finitary Harmonic Suppression Inequality (Part 4B) for all `K ≥ 2`:
`2 * (K - 1) * P_{A,L}(θ) ≤ K * μ_L + K * (K - 1) * L * (|A| - 1) + 2 * ∑_{r=1}^{K-1} (K - r) * F_L(r * θ)`. -/
theorem sidon_harmonic_suppression {A : Finset ℕ} {B : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B)
    (L K : ℕ) (hK : 2 ≤ K) (θ : ℝ) :
    2 * ((K - 1 : ℕ) : ℝ) * winSpectrum A B L θ ≤
      (K : ℝ) * (2 * ∑ d ∈ (Ico 1 L).filter (fun d => d ∉ posDiffs A), ((L - d : ℕ) : ℝ)) +
      (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (L : ℝ) * ((A.card : ℝ) - 1) +
      2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * fejerKernel L ((r : ℝ) * θ) := by
  let Dout := (Ico 1 L).filter (fun d => d ∉ posDiffs A)
  let M_L : ℝ → ℝ := fun φ =>
    2 * ∑ d ∈ Dout, ((L - d : ℕ) : ℝ) * Real.cos (φ * (d : ℝ))
  let U : ℕ → ℝ := fun r =>
    (L : ℝ) * ((A.card : ℝ) - 1) + fejerKernel L ((r : ℝ) * θ)
  have hpos : 0 ≤ ∑ d ∈ Dout, 2 * ((L - d : ℕ) : ℝ) * fejerKernel K (θ * (d : ℝ)) :=
    Finset.sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (fejerKernel_nonneg K _)
  have hsum_expand :
      ∑ d ∈ Dout, 2 * ((L - d : ℕ) : ℝ) * fejerKernel K (θ * (d : ℝ)) =
        (K : ℝ) * (2 * ∑ d ∈ Dout, ((L - d : ℕ) : ℝ)) +
        2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * M_L ((r : ℝ) * θ) := by
    have hterm : ∀ d ∈ Dout,
        2 * ((L - d : ℕ) : ℝ) * fejerKernel K (θ * (d : ℝ)) =
          (K : ℝ) * (2 * ((L - d : ℕ) : ℝ)) +
          ∑ r ∈ Ico 1 K,
            2 * ((K - r : ℕ) : ℝ) *
              (2 * ((L - d : ℕ) : ℝ) * Real.cos (((r : ℝ) * θ) * (d : ℝ))) := by
      intro d _
      rw [fejerKernel_eq, mul_add]
      congr 1
      · ring
      · rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        have harg : (θ * (d : ℝ)) * (r : ℝ) = ((r : ℝ) * θ) * (d : ℝ) := by ring
        rw [harg]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [M_L]
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hsplit : Ico 1 K = insert 1 (Ico 2 K) := by
    ext r
    simp only [mem_Ico, mem_insert]
    omega
  have h1not : 1 ∉ Ico 2 K := by simp
  have hr1 : M_L (((1 : ℕ) : ℝ) * θ) = U 1 - winSpectrum A B L θ := by
    dsimp only [M_L, U, Dout]
    have h1θ : ((1 : ℕ) : ℝ) * θ = θ := by simp
    rw [h1θ]
    have heq := sidon_fourier_master_eq hSidon hA_le L θ
    linarith
  have hrest : ∑ r ∈ Ico 2 K, ((K - r : ℕ) : ℝ) * M_L ((r : ℝ) * θ) ≤
      ∑ r ∈ Ico 2 K, ((K - r : ℕ) : ℝ) * U r := by
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sidon_fourier_master_bound hSidon hA_le L ((r : ℝ) * θ)
  have hM_le : ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * M_L ((r : ℝ) * θ) ≤
      (∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * U r) -
        ((K - 1 : ℕ) : ℝ) * winSpectrum A B L θ := by
    rw [hsplit, Finset.sum_insert h1not, Finset.sum_insert h1not, hr1, mul_sub]
    linarith
  have htri_r : 2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) = (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by
    have htri := two_mul_sum_Ico_sub K
    have hcast : ((2 * ∑ r ∈ Ico 1 K, (K - r) : ℕ) : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast htri
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul] at hcast
    exact hcast
  have hU_sum : 2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * U r =
      (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (L : ℝ) * ((A.card : ℝ) - 1) +
      2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * fejerKernel L ((r : ℝ) * θ) := by
    have hsplitU : ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * U r =
        (∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ)) * ((L : ℝ) * ((A.card : ℝ) - 1)) +
        ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * fejerKernel L ((r : ℝ) * θ) := by
      have hcongr : ∀ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ) * U r =
          ((K - r : ℕ) : ℝ) * ((L : ℝ) * ((A.card : ℝ) - 1)) +
          ((K - r : ℕ) : ℝ) * fejerKernel L ((r : ℝ) * θ) := by
        intro r _; dsimp only [U]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplitU, mul_add]
    congr 1
    calc 2 * ((∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ)) * ((L : ℝ) * ((A.card : ℝ) - 1)))
        = (2 * ∑ r ∈ Ico 1 K, ((K - r : ℕ) : ℝ)) * ((L : ℝ) * ((A.card : ℝ) - 1)) := by ring
      _ = ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) * ((L : ℝ) * ((A.card : ℝ) - 1)) := by rw [htri_r]
      _ = (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (L : ℝ) * ((A.card : ℝ) - 1) := by ring
  have hassoc : 2 * (((K - 1 : ℕ) : ℝ) * winSpectrum A B L θ) =
      2 * ((K - 1 : ℕ) : ℝ) * winSpectrum A B L θ := by ring
  dsimp only [Dout] at hsum_expand hpos
  linarith

#print axioms fejerKernel_eq
#print axioms sin_sq_mul_fejerKernel
#print axioms fejerKernel_le_inv_sin_sq
#print axioms sidon_fourier_master_eq
#print axioms sidon_fourier_master_bound
#print axioms sidon_fourier_master_off_zero
#print axioms sidon_harmonic_suppression

end SidonLower