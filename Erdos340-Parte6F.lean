import Mathlib

/-!
# Partitioned Variational Functional and Gap Theorem for c ∈ [1, 2) (Part 6F)

Self-contained formalization with zero `sorry`s, valid for every finite binning
resolution `K ≥ 1` with zero asymptotic error:
- `autoCorr_le_energy_div`: `g(s) ≤ E(ρ) / c` for every shift `s`.
- `variational_cs_lower_bound`: universal Cauchy–Schwarz lower bound
  `2 / (2c - 1) ≤ ℐ_c(ρ)` (Part 2).
- `variational_gap_pos` / `variational_gap_lower_bound` / `variational_functional_gap`:
  explicit positive variational gap `ℐ_c(ρ) ≥ E(ρ) / c + τ(c)^4 * σ(c)^2 / (2c^2)`
  for all `c ∈ [1, 2)` (Part 5A).
-/

open Finset

namespace SidonLower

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

/-- Version-proof Titu's lemma (Cauchy–Schwarz in Engel form) on `ℝ`. -/
lemma sq_sum_le_sum_div_mul_sum_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2 / g i) * ∑ i ∈ s, g i := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 / (g i * g j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hg i hi)) (le_of_lt (hg j hj)))
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 / (g i * g j) =
      ((f i) ^ 2 / g i) * (∑ j ∈ s, g j) - (2 * f i) * (∑ j ∈ s, f j) +
        g i * (∑ j ∈ s, (f j) ^ 2 / g j) := by
    intro i hi
    have hgi : g i ≠ 0 := ne_of_gt (hg i hi)
    have hexp : ∀ j ∈ s, (f i * g j - f j * g i) ^ 2 / (g i * g j) =
        ((f i) ^ 2 / g i) * g j - (2 * f i) * f j + g i * ((f j) ^ 2 / g j) := by
      intro j hj
      have hgj : g j ≠ 0 := ne_of_gt (hg j hj)
      have hL : (((f i) ^ 2 / g i) * g j - (2 * f i) * f j + g i * ((f j) ^ 2 / g j)) *
          (g i * g j) = (f i * g j - f j * g i) ^ 2 := by
        have h1' : ((f i) ^ 2 / g i) * g j * (g i * g j) = (f i) ^ 2 * (g j) ^ 2 := by
          have : ((f i) ^ 2 / g i) * g j * (g i * g j) = ((f i) ^ 2 / g i * g i) * (g j) ^ 2 := by
            ring
          rw [this, div_mul_cancel₀ _ hgi]
        have h2' : g i * ((f j) ^ 2 / g j) * (g i * g j) = (g i) ^ 2 * (f j) ^ 2 := by
          have : g i * ((f j) ^ 2 / g j) * (g i * g j) = (g i) ^ 2 * ((f j) ^ 2 / g j * g j) := by
            ring
          rw [this, div_mul_cancel₀ _ hgj]
        calc (((f i) ^ 2 / g i) * g j - (2 * f i) * f j + g i * ((f j) ^ 2 / g j)) * (g i * g j)
            = ((f i) ^ 2 / g i) * g j * (g i * g j) - (2 * f i) * f j * (g i * g j) +
                g i * ((f j) ^ 2 / g j) * (g i * g j) := by ring
          _ = (f i) ^ 2 * (g j) ^ 2 - (2 * f i) * f j * (g i * g j) +
                (g i) ^ 2 * (f j) ^ 2 := by rw [h1', h2']
          _ = (f i * g j - f j * g i) ^ 2 := by ring
      exact (div_eq_iff (mul_ne_zero hgi hgj)).mpr hL.symm
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 / (g i * g j) =
      2 * ((∑ i ∈ s, (f i) ^ 2 / g i) * (∑ j ∈ s, g j) - (∑ i ∈ s, f i) ^ 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Reversing the summation index on `range K`. -/
lemma sum_range_rev (f : ℕ → ℝ) (K : ℕ) :
    ∑ u ∈ range K, f (K - 1 - u) = ∑ s ∈ range K, f s := by
  have himg : (range K).image (fun u => K - 1 - u) = range K := by
    ext s
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩; omega
    · intro hs; exact ⟨K - 1 - s, by omega, by omega⟩
  have hinj : Set.InjOn (fun u => K - 1 - u) ((range K : Finset ℕ) : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    rw [Finset.mem_coe, mem_range] at ha hb
    omega
  calc ∑ u ∈ range K, f (K - 1 - u)
      = ∑ s ∈ (range K).image (fun u => K - 1 - u), f s :=
          (Finset.sum_image (f := f) hinj).symm
    _ = ∑ s ∈ range K, f s := by rw [himg]

/-- Exact sum of discrete autocorrelation:
`2 * ∑_{s < K} ∑_{w < K - s} ρ(w) ρ(w + s) = (∑ ρ)^2 + ∑ ρ^2`. -/
lemma two_mul_sum_autoCorr_raw (ρ : ℕ → ℝ) (K : ℕ) :
    2 * (∑ s ∈ range K, ∑ w ∈ range (K - s), ρ w * ρ (w + s)) =
      (∑ w ∈ range K, ρ w) ^ 2 + ∑ w ∈ range K, ρ w ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hinner : ∀ s ∈ range (k + 1),
        ∑ w ∈ range (k + 1 - s), ρ w * ρ (w + s) =
          (∑ w ∈ range (k - s), ρ w * ρ (w + s)) + ρ (k - s) * ρ k := by
      intro s hs
      rw [mem_range] at hs
      have hlen : k + 1 - s = (k - s) + 1 := by omega
      have hadd : (k - s) + s = k := by omega
      rw [hlen, Finset.sum_range_succ, hadd]
    have hfirst : ∑ s ∈ range (k + 1), ∑ w ∈ range (k - s), ρ w * ρ (w + s) =
        ∑ s ∈ range k, ∑ w ∈ range (k - s), ρ w * ρ (w + s) := by
      rw [Finset.sum_range_succ]
      simp
    have hsec : ∑ s ∈ range (k + 1), ρ (k - s) * ρ k =
        (∑ j ∈ range k, ρ j) * ρ k + ρ k ^ 2 := by
      have hrev := sum_range_rev (fun j => ρ j * ρ k) (k + 1)
      have hcongr : ∑ s ∈ range (k + 1), ρ (k - s) * ρ k =
          ∑ s ∈ range (k + 1), ρ (k + 1 - 1 - s) * ρ k := by
        apply Finset.sum_congr rfl
        intro s _; rfl
      rw [hcongr, hrev, Finset.sum_range_succ, ← Finset.sum_mul, sq]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hfirst, hsec,
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Discrete L² energy `E(ρ) = (1/K) ∑_{w < K} ρ(w)^2`. -/
noncomputable def energy (ρ : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ w ∈ range K, ρ w ^ 2) / (K : ℝ)

/-- Discrete autocorrelation `g(s) = (1 / (cK)) ∑_{w < K - s} ρ(w) ρ(w + s)`. -/
noncomputable def autoCorr (ρ : ℕ → ℝ) (c : ℝ) (K s : ℕ) : ℝ :=
  (∑ w ∈ range (K - s), ρ w * ρ (w + s)) / (c * (K : ℝ))

/-- Partitioned second-moment functional `ℐ_c(ρ) = (1/(cK)) ∑_{u < K} ρ(u)^2 / (1 - g(K - 1 - u))`. -/
noncomputable def varFunc (ρ : ℕ → ℝ) (c : ℝ) (K : ℕ) : ℝ :=
  (∑ u ∈ range K, ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u))) / (c * (K : ℝ))

/-- Gap threshold `τ(c) = 1 - √((c + 2) / 4)` for `c ∈ [1, 2)`. -/
noncomputable def gapTau (c : ℝ) : ℝ :=
  1 - Real.sqrt ((c + 2) / 4)

/-- Gap excess density `σ(c) = (2 - c) / (4c)` for `c ∈ [1, 2)`. -/
noncomputable def gapSigma (c : ℝ) : ℝ :=
  (2 - c) / (4 * c)

lemma autoCorr_nonneg {ρ : ℕ → ℝ} {c : ℝ} {K s : ℕ}
    (hc : 0 < c) (hρ_nn : ∀ w ∈ range K, 0 ≤ ρ w) :
    0 ≤ autoCorr ρ c K s := by
  unfold autoCorr
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro w hw
    rw [mem_range] at hw
    exact mul_nonneg (hρ_nn w (mem_range.mpr (by omega)))
      (hρ_nn (w + s) (mem_range.mpr (by omega)))
  · exact mul_nonneg (le_of_lt hc) (Nat.cast_nonneg K)

/-- Universal upper bound on the discrete autocorrelation: `g(s) ≤ E(ρ) / c`. -/
theorem autoCorr_le_energy_div {ρ : ℕ → ℝ} {c : ℝ} {K s : ℕ}
    (hc : 0 < c) (hK : 1 ≤ K) :
    autoCorr ρ c K s ≤ energy ρ K / c := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcK_pos : 0 < c * (K : ℝ) := mul_pos hc hK_pos
  have hamgm : 2 * ∑ w ∈ range (K - s), ρ w * ρ (w + s) ≤
      (∑ w ∈ range (K - s), ρ w ^ 2) + ∑ w ∈ range (K - s), ρ (w + s) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    have hsq := sq_nonneg (ρ w - ρ (w + s))
    linarith
  have h1 : ∑ w ∈ range (K - s), ρ w ^ 2 ≤ ∑ w ∈ range K, ρ w ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw; rw [mem_range] at hw ⊢; omega
    · intro w _ _; exact sq_nonneg _
  have h2 : ∑ w ∈ range (K - s), ρ (w + s) ^ 2 ≤ ∑ w ∈ range K, ρ w ^ 2 := by
    have hinj : Set.InjOn (fun w => w + s) ((range (K - s) : Finset ℕ) : Set ℕ) := by
      intro a _ b _ h; dsimp only at h; omega
    have hsub : (range (K - s)).image (fun w => w + s) ⊆ range K := by
      intro v hv
      rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      rw [mem_range] at hw ⊢; omega
    calc ∑ w ∈ range (K - s), ρ (w + s) ^ 2
        = ∑ v ∈ (range (K - s)).image (fun w => w + s), ρ v ^ 2 :=
            (Finset.sum_image (f := fun v => ρ v ^ 2) hinj).symm
      _ ≤ ∑ v ∈ range K, ρ v ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hraw : ∑ w ∈ range (K - s), ρ w * ρ (w + s) ≤ ∑ w ∈ range K, ρ w ^ 2 := by linarith
  unfold autoCorr energy
  rw [div_div, mul_comm (K : ℝ) c]
  exact div_le_div_of_nonneg_right hraw (le_of_lt hcK_pos)

/-- Universal Cauchy–Schwarz lower bound (Part 2): for every `c > 1/2` and every
normalized profile `ρ` with `g(s) < 1`, `2 / (2c - 1) ≤ ℐ_c(ρ)`. -/
theorem variational_cs_lower_bound {ρ : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hc : (1 / 2 : ℝ) < c) (hK : 1 ≤ K)
    (hmean : ∑ w ∈ range K, ρ w = (K : ℝ))
    (hg : ∀ s ∈ range K, autoCorr ρ c K s < 1) :
    2 / (2 * c - 1) ≤ varFunc ρ c K := by
  have hc_pos : 0 < c := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcK_pos : 0 < c * (K : ℝ) := mul_pos hc_pos hK_pos
  have hden_pos : 0 < 2 * c - 1 := by linarith
  have hg_rev : ∀ u ∈ range K, 0 < 1 - autoCorr ρ c K (K - 1 - u) := by
    intro u hu
    rw [mem_range] at hu
    have := hg (K - 1 - u) (mem_range.mpr (by omega))
    linarith
  have hCS := sq_sum_le_sum_div_mul_sum_real (range K) ρ
    (fun u => 1 - autoCorr ρ c K (K - 1 - u)) hg_rev
  rw [hmean] at hCS
  have hsum_g : ∑ u ∈ range K, autoCorr ρ c K (K - 1 - u) =
      ((K : ℝ) + energy ρ K) / (2 * c) := by
    rw [sum_range_rev (fun s => autoCorr ρ c K s) K]
    unfold autoCorr energy
    rw [← Finset.sum_div]
    have hraw := two_mul_sum_autoCorr_raw ρ K
    rw [hmean] at hraw
    have hS : ∑ s ∈ range K, ∑ w ∈ range (K - s), ρ w * ρ (w + s) =
        ((K : ℝ) ^ 2 + ∑ w ∈ range K, ρ w ^ 2) / 2 := by linarith
    rw [hS, div_div, div_eq_div_iff (by positivity) (by positivity)]
    have hE : ((∑ w ∈ range K, ρ w ^ 2) / (K : ℝ)) * (K : ℝ) = ∑ w ∈ range K, ρ w ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hK_pos)
    calc ((K : ℝ) ^ 2 + ∑ w ∈ range K, ρ w ^ 2) * (2 * c)
        = (K : ℝ) * (2 * c * (K : ℝ)) + (∑ w ∈ range K, ρ w ^ 2) * (2 * c) := by ring
      _ = (K : ℝ) * (2 * c * (K : ℝ)) +
            (((∑ w ∈ range K, ρ w ^ 2) / (K : ℝ)) * (K : ℝ)) * (2 * c) := by rw [hE]
      _ = ((K : ℝ) + (∑ w ∈ range K, ρ w ^ 2) / (K : ℝ)) * (2 * (c * (K : ℝ))) := by ring
  have hE_nn : 0 ≤ energy ρ K :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg K)
  have hsum_1mg : ∑ u ∈ range K, (1 - autoCorr ρ c K (K - 1 - u)) ≤
      (K : ℝ) * (2 * c - 1) / (2 * c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one, hsum_g]
    have hstep : (K : ℝ) / (2 * c) ≤ ((K : ℝ) + energy ρ K) / (2 * c) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hrew : (K : ℝ) - (K : ℝ) / (2 * c) = (K : ℝ) * (2 * c - 1) / (2 * c) := by
      have : (K : ℝ) * (2 * c) - (K : ℝ) = (K : ℝ) * (2 * c - 1) := by ring
      rw [← this, sub_div, mul_div_cancel_right₀ _ (by positivity)]
    linarith
  have hI_nn : 0 ≤ ∑ u ∈ range K, ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u)) :=
    Finset.sum_nonneg fun u hu => div_nonneg (sq_nonneg _) (le_of_lt (hg_rev u hu))
  have hmul_le : (K : ℝ) ^ 2 ≤
      (∑ u ∈ range K, ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u))) *
        ((K : ℝ) * (2 * c - 1) / (2 * c)) :=
    le_trans hCS (mul_le_mul_of_nonneg_left hsum_1mg hI_nn)
  have hvar_eq : ∑ u ∈ range K, ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u)) =
      c * (K : ℝ) * varFunc ρ c K := by
    unfold varFunc
    exact (mul_div_cancel₀ _ (ne_of_gt hcK_pos)).symm
  rw [hvar_eq] at hmul_le
  have hsimp : c * (K : ℝ) * varFunc ρ c K * ((K : ℝ) * (2 * c - 1) / (2 * c)) =
      (K : ℝ) ^ 2 * ((2 * c - 1) / 2) * varFunc ρ c K := by
    have h2c : 2 * c ≠ 0 := by positivity
    apply mul_right_cancel₀ h2c
    have hL : c * (K : ℝ) * varFunc ρ c K * ((K : ℝ) * (2 * c - 1) / (2 * c)) * (2 * c) =
        c * (K : ℝ) * varFunc ρ c K * ((K : ℝ) * (2 * c - 1) / (2 * c) * (2 * c)) := by ring
    rw [hL, div_mul_cancel₀ _ h2c]
    ring
  rw [hsimp] at hmul_le
  have hK2_pos : 0 < (K : ℝ) ^ 2 := pow_pos hK_pos 2
  have hcancel : (1 : ℝ) ≤ ((2 * c - 1) / 2) * varFunc ρ c K := by
    have : (K : ℝ) ^ 2 * 1 ≤ (K : ℝ) ^ 2 * (((2 * c - 1) / 2) * varFunc ρ c K) := by
      linarith
    exact le_of_mul_le_mul_left this hK2_pos
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Tail count `|{w ∈ S : b ≤ w}|`. -/
def tailCount (S : Finset ℕ) (b : ℕ) : ℕ :=
  (S.filter (fun w => b ≤ w)).card

lemma tailCount_step (S : Finset ℕ) (b : ℕ) :
    tailCount S b = tailCount S (b + 1) + if b ∈ S then 1 else 0 := by
  split_ifs with hb
  · have h : S.filter (fun w => b ≤ w) = S.filter (fun w => b + 1 ≤ w) ∪ {b} := by
      ext w
      simp only [mem_filter, mem_union, mem_singleton]
      constructor
      · intro ⟨hw, hle⟩
        by_cases heq : w = b
        · right; exact heq
        · left; exact ⟨hw, by omega⟩
      · rintro (⟨hw, hle⟩ | rfl)
        · exact ⟨hw, by omega⟩
        · exact ⟨hb, le_rfl⟩
    have hdisj : Disjoint (S.filter (fun w => b + 1 ≤ w)) ({b} : Finset ℕ) := by
      rw [disjoint_left]
      intro w h1 h2
      simp only [mem_filter, mem_singleton] at h1 h2
      omega
    unfold tailCount
    rw [h, card_union_of_disjoint hdisj, card_singleton]
  · have h : S.filter (fun w => b ≤ w) = S.filter (fun w => b + 1 ≤ w) := by
      ext w
      simp only [mem_filter]
      constructor
      · intro ⟨hw, hle⟩
        have hne : w ≠ b := fun heq => hb (heq ▸ hw)
        exact ⟨hw, by omega⟩
      · intro ⟨hw, hle⟩
        exact ⟨hw, by omega⟩
    unfold tailCount
    rw [h, add_zero]

/-- Discrete intermediate-value cutoff: for any `S ⊆ range K` and `1 ≤ r ≤ |S|`,
there exists `b < K` with `|S ∩ [b, K)| = r` and `|S ∩ [0, b]| + r = |S| + 1`. -/
lemma exists_cutoff_card {S : Finset ℕ} {K r : ℕ}
    (hS : S ⊆ range K) (hr1 : 1 ≤ r) (hr2 : r ≤ S.card) :
    ∃ b < K, tailCount S b = r ∧ (S.filter (fun w => w ≤ b)).card + r = S.card + 1 := by
  have hS_le_K : S.card ≤ K := by
    calc S.card ≤ (range K).card := card_le_card hS
      _ = K := card_range K
  have hK : 0 < K := by omega
  let B := (range K).filter (fun b => r ≤ tailCount S b)
  have h0_tc : tailCount S 0 = S.card := by
    unfold tailCount
    have : S.filter (fun w => 0 ≤ w) = S := by
      ext w; simp
    rw [this]
  have h0 : 0 ∈ B := mem_filter.mpr ⟨mem_range.mpr hK, by omega⟩
  let b := B.max' ⟨0, h0⟩
  have hb_mem : b ∈ B := Finset.max'_mem B ⟨0, h0⟩
  have hb_lt : b < K := mem_range.mp (mem_filter.mp hb_mem).1
  have hb_ge : r ≤ tailCount S b := (mem_filter.mp hb_mem).2
  have hb1_lt : tailCount S (b + 1) < r := by
    by_cases hlt : b + 1 < K
    · by_contra hge
      have hmem : b + 1 ∈ B := mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩
      have hle : b + 1 ≤ b := Finset.le_max' B (b + 1) hmem
      omega
    · have hemp : S.filter (fun w => b + 1 ≤ w) = ∅ := by
        ext w
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hw
        have := mem_range.mp (hS hw)
        omega
      unfold tailCount
      rw [hemp, card_empty]
      omega
  have hstep := tailCount_step S b
  have htb : tailCount S b = r ∧ tailCount S (b + 1) + 1 = r := by
    split_ifs at hstep <;> omega
  have hdisj : Disjoint (S.filter (fun w => w ≤ b)) (S.filter (fun w => b + 1 ≤ w)) := by
    rw [disjoint_left]
    intro w h1 h2
    simp only [mem_filter] at h1 h2
    omega
  have hunion : S.filter (fun w => w ≤ b) ∪ S.filter (fun w => b + 1 ≤ w) = S := by
    ext w
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw
      by_cases hle : w ≤ b
      · left; exact ⟨hw, hle⟩
      · right; exact ⟨hw, by omega⟩
  have hpart : (S.filter (fun w => w ≤ b)).card + tailCount S (b + 1) = S.card := by
    unfold tailCount
    rw [← card_union_of_disjoint hdisj, hunion]
  exact ⟨b, hb_lt, htb.1, by omega⟩

/-- Shift-overlap lower bound on discrete autocorrelation for `u ≥ b`. -/
lemma autoCorr_ge_of_cutoff {ρ : ℕ → ℝ} {c τ : ℝ} {K b u : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hK : 1 ≤ K) (hτ : 0 ≤ τ)
    (hρ_nn : ∀ w ∈ range K, 0 ≤ ρ w)
    (hS : S ⊆ range K)
    (hS_lb : ∀ w ∈ S, τ ≤ ρ w)
    (huS : u ∈ S) (hbu : b ≤ u) :
    let S' := S.filter (fun w => w ≤ b)
    ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2 / (c * (K : ℝ)) ≤
      autoCorr ρ c K (K - 1 - u) := by
  intro S'
  have hu_lt : u < K := mem_range.mp (hS huS)
  set s := K - 1 - u
  let T := S'.image (fun w => w + s)
  have hT_card : T.card = S'.card :=
    card_image_of_injective S' (fun _ _ h => by omega)
  have hS'_sub : S' ⊆ range K := fun w hw => hS (mem_filter.mp hw).1
  have hT_sub : T ⊆ range K := by
    intro v hv
    rcases mem_image.mp hv with ⟨w, hw, rfl⟩
    have hwb : w ≤ b := (mem_filter.mp hw).2
    rw [mem_range]; omega
  have hunion_le : (S' ∪ T).card ≤ K := by
    calc (S' ∪ T).card ≤ (range K).card := card_le_card (Finset.union_subset hS'_sub hT_sub)
      _ = K := card_range K
  have hinter_ge : 2 * S'.card - K ≤ (S' ∩ T).card := by
    have h := Finset.card_union_add_card_inter S' T
    omega
  let W := (S' ∩ T).image (fun v => v - s)
  have hW_inj : Set.InjOn (fun v => v - s) ((S' ∩ T : Finset ℕ) : Set ℕ) := by
    intro v₁ hv₁ v₂ hv₂ heq
    dsimp only at heq
    have h1T : v₁ ∈ T := (mem_inter.mp (Finset.mem_coe.mp hv₁)).2
    have h2T : v₂ ∈ T := (mem_inter.mp (Finset.mem_coe.mp hv₂)).2
    rcases mem_image.mp h1T with ⟨w₁, _, rfl⟩
    rcases mem_image.mp h2T with ⟨w₂, _, rfl⟩
    omega
  have hW_card : W.card = (S' ∩ T).card := card_image_of_injOn hW_inj
  have hW_sub : W ⊆ range (K - s) := by
    intro w hw
    rcases mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv1 : v ∈ S' := (mem_inter.mp hv).1
    have hv2 : v ∈ T := (mem_inter.mp hv).2
    have hvK : v < K := mem_range.mp (hS'_sub hv1)
    rcases mem_image.mp hv2 with ⟨w', _, rfl⟩
    rw [mem_range]; omega
  have hW_ge : ∀ w ∈ W, τ ^ 2 ≤ ρ w * ρ (w + s) := by
    intro w hw
    rcases mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv1 : v ∈ S' := (mem_inter.mp hv).1
    have hv2 : v ∈ T := (mem_inter.mp hv).2
    rcases mem_image.mp hv2 with ⟨w', hw', hws⟩
    have hsub : v - s = w' := by omega
    have hadd : v - s + s = v := by omega
    rw [hadd, hsub]
    have h1 : τ ≤ ρ w' := hS_lb w' (mem_filter.mp hw').1
    have h2 : τ ≤ ρ v := hS_lb v (mem_filter.mp hv1).1
    rw [sq]
    exact mul_le_mul h1 h2 hτ (le_trans hτ h1)
  have hsum_ge : ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2 ≤
      ∑ w ∈ range (K - s), ρ w * ρ (w + s) := by
    calc ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2
        ≤ ((S' ∩ T).card : ℝ) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hinter_ge) (sq_nonneg τ)
      _ = (W.card : ℝ) * τ ^ 2 := by rw [hW_card]
      _ = ∑ _w ∈ W, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, ρ w * ρ (w + s) := Finset.sum_le_sum hW_ge
      _ ≤ ∑ w ∈ range (K - s), ρ w * ρ (w + s) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hW_sub
            intro w hw _
            rw [mem_range] at hw
            exact mul_nonneg (hρ_nn w (mem_range.mpr (by omega)))
              (hρ_nn (w + s) (mem_range.mpr (by omega)))
  have hcK_pos : 0 < c * (K : ℝ) := mul_pos hc (by exact_mod_cast hK)
  unfold autoCorr
  exact div_le_div_of_nonneg_right hsum_ge (le_of_lt hcK_pos)

/-- Strict positivity of the explicit gap constant `τ(c)^4 * σ(c)^2 / (2 c^2)` for `c ∈ [1, 2)`. -/
theorem variational_gap_pos {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c < 2) :
    0 < gapTau c ^ 4 * gapSigma c ^ 2 / (2 * c ^ 2) := by
  have hsq : Real.sqrt ((c + 2) / 4) ^ 2 = (c + 2) / 4 := Real.sq_sqrt (by linarith)
  have hnn : 0 ≤ Real.sqrt ((c + 2) / 4) := Real.sqrt_nonneg _
  have hlt : Real.sqrt ((c + 2) / 4) < 1 := by nlinarith
  have hτ : 0 < gapTau c := by unfold gapTau; linarith
  have hσ : 0 < gapSigma c := by unfold gapSigma; exact div_pos (by linarith) (by linarith)
  positivity

/-- Theorem 5A (core gap bound): for every `K ≥ 1`, `c ∈ [1, 2)`, and every nonnegative
normalized profile `ρ` with `E(ρ) ≤ c`,
`τ(c)^4 * σ(c)^2 / (2 c^2) ≤ (1 / (cK)) ∑_{u < K} ρ(u)^2 * g(K - 1 - u)`. -/
theorem variational_gap_lower_bound {ρ : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c < 2) (hK : 1 ≤ K)
    (hρ_nn : ∀ w ∈ range K, 0 ≤ ρ w)
    (hmean : ∑ w ∈ range K, ρ w = (K : ℝ))
    (henergy : energy ρ K ≤ c) :
    gapTau c ^ 4 * gapSigma c ^ 2 / (2 * c ^ 2) ≤
      (∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u)) / (c * (K : ℝ)) := by
  have hc_pos : 0 < c := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcK_pos : 0 < c * (K : ℝ) := mul_pos hc_pos hK_pos
  set τ := gapTau c
  set σ := gapSigma c
  have hsqrt_sq : Real.sqrt ((c + 2) / 4) ^ 2 = (c + 2) / 4 := Real.sq_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((c + 2) / 4) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt ((c + 2) / 4) < 1 := by nlinarith
  have hτ_pos : 0 < τ := by dsimp only [τ, gapTau]; linarith
  have hτ_lt : τ < 1 := by dsimp only [τ, gapTau]; linarith
  have hσ_pos : 0 < σ := by dsimp only [σ, gapSigma]; exact div_pos (by linarith) (by linarith)
  have h1mτ_sq : (1 - τ) ^ 2 = (c + 2) / 4 := by
    have : 1 - τ = Real.sqrt ((c + 2) / 4) := by dsimp only [τ, gapTau]; ring
    rw [this, hsqrt_sq]
  have hcsig : c * (1 / 2 + σ) = (c + 2) / 4 := by
    dsimp only [σ, gapSigma]
    have h4c : 4 * c ≠ 0 := by positivity
    apply mul_right_cancel₀ h4c
    have hL : c * (1 / 2 + (2 - c) / (4 * c)) * (4 * c) =
        c * (1 / 2) * (4 * c) + c * ((2 - c) / (4 * c) * (4 * c)) := by ring
    rw [hL, div_mul_cancel₀ _ h4c]
    ring
  set S := (range K).filter (fun w => τ ≤ ρ w) with hS_def
  let Sc := (range K).filter (fun w => ¬ τ ≤ ρ w)
  have hS_sub : S ⊆ range K := by rw [hS_def]; exact filter_subset _ _
  have hS_lb : ∀ w ∈ S, τ ≤ ρ w := by
    intro w hw; rw [hS_def] at hw; exact (mem_filter.mp hw).2
  have hdisj : Disjoint S Sc := by
    rw [disjoint_left]
    intro w h1 h2
    rw [hS_def] at h1
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : S ∪ Sc = range K := by
    ext w
    simp only [hS_def, Sc, mem_union, mem_filter]
    by_cases h : τ ≤ ρ w <;> simp [h]
  have hSc_le : ∑ w ∈ Sc, ρ w ≤ (K : ℝ) * τ := by
    calc ∑ w ∈ Sc, ρ w ≤ ∑ _w ∈ Sc, τ := by
          apply Finset.sum_le_sum
          intro w hw
          have := (mem_filter.mp hw).2
          linarith
      _ = (Sc.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * τ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hτ_pos)
          have hle : Sc.card ≤ K := by
            calc Sc.card ≤ (range K).card := card_le_card (filter_subset _ _)
              _ = K := card_range K
          exact_mod_cast hle
  have hS_sum : (K : ℝ) * (1 - τ) ≤ ∑ w ∈ S, ρ w := by
    have hsplit : (∑ w ∈ S, ρ w) + (∑ w ∈ Sc, ρ w) = (K : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion, hmean]
    linarith
  have hsum_sq_le : ∑ w ∈ range K, ρ w ^ 2 ≤ c * (K : ℝ) := by
    unfold energy at henergy
    exact (div_le_iff₀ hK_pos).mp henergy
  have hS_sq_le : ∑ w ∈ S, ρ w ^ 2 ≤ c * (K : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => sq_nonneg _)
      hsum_sq_le
  have hCS := sq_sum_le_card_mul_sum_sq_real S ρ
  have hK1_nn : 0 ≤ (K : ℝ) * (1 - τ) := mul_nonneg (le_of_lt hK_pos) (by linarith)
  have hsq_ineq : ((K : ℝ) * (1 - τ)) ^ 2 ≤ (S.card : ℝ) * (c * (K : ℝ)) := by
    have h1 : ((K : ℝ) * (1 - τ)) ^ 2 ≤ (∑ w ∈ S, ρ w) ^ 2 := by nlinarith
    have h2 : (S.card : ℝ) * ∑ w ∈ S, ρ w ^ 2 ≤ (S.card : ℝ) * (c * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hS_sq_le (Nat.cast_nonneg _)
    linarith
  have hS_card_lb : (1 / 2 + σ) * (K : ℝ) ≤ (S.card : ℝ) := by
    have hid : ((K : ℝ) * (1 - τ)) ^ 2 = (c * (K : ℝ)) * ((1 / 2 + σ) * (K : ℝ)) := by
      calc ((K : ℝ) * (1 - τ)) ^ 2 = (K : ℝ) ^ 2 * (1 - τ) ^ 2 := by ring
        _ = (K : ℝ) ^ 2 * ((c + 2) / 4) := by rw [h1mτ_sq]
        _ = (K : ℝ) ^ 2 * (c * (1 / 2 + σ)) := by rw [hcsig]
        _ = (c * (K : ℝ)) * ((1 / 2 + σ) * (K : ℝ)) := by ring
    have hmul : (c * (K : ℝ)) * ((1 / 2 + σ) * (K : ℝ)) ≤ (c * (K : ℝ)) * (S.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hcK_pos
  have hK_lt_2S : K < 2 * S.card := by
    have hr : (K : ℝ) < 2 * (S.card : ℝ) := by nlinarith
    have hr' : (K : ℝ) < ((2 * S.card : ℕ) : ℝ) := by push_cast; exact hr
    exact Nat.cast_lt.mp hr'
  set D := 2 * S.card - K with hD_def
  have hD_pos : 1 ≤ D := by omega
  have hD_lb : 2 * σ * (K : ℝ) ≤ (D : ℝ) := by
    have hcast : (D : ℝ) = 2 * (S.card : ℝ) - (K : ℝ) := by
      rw [hD_def, Nat.cast_sub (le_of_lt hK_lt_2S), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  set r := (D + 3) / 4 with hr_def
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ S.card := by omega
  obtain ⟨b, hb_lt, htb, hS'card⟩ := exists_cutoff_card hS_sub hr1 hr2
  set S' := S.filter (fun w => w ≤ b) with hS'_def
  let U := S.filter (fun w => b ≤ w)
  have hU_card : U.card = r := htb
  have hS'card' : S'.card + r = S.card + 1 := hS'card
  have hS'_eq : 2 * S'.card - K = D + 2 - 2 * r := by omega
  have h8_nat : D * D ≤ 8 * (r * (2 * S'.card - K)) := by
    have h1 : D ≤ 4 * r := by omega
    have h2 : D ≤ 2 * (D + 2 - 2 * r) := by omega
    have hmul := Nat.mul_le_mul h1 h2
    rw [hS'_eq]
    calc D * D ≤ (4 * r) * (2 * (D + 2 - 2 * r)) := hmul
      _ = 8 * (r * (D + 2 - 2 * r)) := by ring
  have h8 : (D : ℝ) ^ 2 ≤ 8 * ((r : ℝ) * ((2 * S'.card - K : ℕ) : ℝ)) := by
    have hnat : D ^ 2 ≤ 8 * (r * (2 * S'.card - K)) := by simpa [sq] using h8_nat
    exact_mod_cast hnat
  have hrS' : σ ^ 2 * (K : ℝ) ^ 2 / 2 ≤ (r : ℝ) * ((2 * S'.card - K : ℕ) : ℝ) := by
    have h2σK_nn : 0 ≤ 2 * σ * (K : ℝ) := by positivity
    have hsqD : 4 * (σ ^ 2 * (K : ℝ) ^ 2) ≤ (D : ℝ) ^ 2 := by nlinarith
    linarith
  have hU_sub : U ⊆ range K := fun u hu => hS_sub (mem_filter.mp hu).1
  have hU_term : ∀ u ∈ U,
      ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)) ≤
        ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) := by
    intro u hu
    have huS : u ∈ S := (mem_filter.mp hu).1
    have hbu : b ≤ u := (mem_filter.mp hu).2
    have hρu : τ ≤ ρ u := hS_lb u huS
    have hρu_sq : τ ^ 2 ≤ ρ u ^ 2 := by nlinarith
    have hg_lb : ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2 / (c * (K : ℝ)) ≤
        autoCorr ρ c K (K - 1 - u) :=
      autoCorr_ge_of_cutoff hc_pos hK (le_of_lt hτ_pos) hρ_nn hS_sub hS_lb huS hbu
    have hnn1 : 0 ≤ ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2 / (c * (K : ℝ)) := by positivity
    calc ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ))
        = τ ^ 2 * (((2 * S'.card - K : ℕ) : ℝ) * τ ^ 2 / (c * (K : ℝ))) := by
            simp only [div_eq_mul_inv]; ring
      _ ≤ ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) :=
            mul_le_mul hρu_sq hg_lb hnn1 (sq_nonneg _)
  have hsum_U : (r : ℝ) * (((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ))) ≤
      ∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) := by
    calc (r : ℝ) * (((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)))
        = (U.card : ℝ) * (((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ))) := by
            rw [hU_card]
      _ = ∑ _u ∈ U, ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) := Finset.sum_le_sum hU_term
      _ ≤ ∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hU_sub
            intro u _ _
            exact mul_nonneg (sq_nonneg _) (autoCorr_nonneg hc_pos hρ_nn)
  have hdiv_U : (r : ℝ) * ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)) ^ 2 ≤
      (∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u)) / (c * (K : ℝ)) := by
    have hre : (r : ℝ) * ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)) ^ 2 =
        ((r : ℝ) * (((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)))) / (c * (K : ℝ)) := by
      simp only [div_eq_mul_inv, sq, mul_inv]
      ring
    rw [hre]
    exact div_le_div_of_nonneg_right hsum_U (le_of_lt hcK_pos)
  have hfinal_lhs : τ ^ 4 * σ ^ 2 / (2 * c ^ 2) ≤
      (r : ℝ) * ((2 * S'.card - K : ℕ) : ℝ) * τ ^ 4 / (c * (K : ℝ)) ^ 2 := by
    have hre : τ ^ 4 * σ ^ 2 / (2 * c ^ 2) =
        (σ ^ 2 * (K : ℝ) ^ 2 / 2) * τ ^ 4 / (c * (K : ℝ)) ^ 2 := by
      have hc2 : 2 * c ^ 2 ≠ 0 := by positivity
      have hcK2 : (c * (K : ℝ)) ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hc2 hcK2]
      ring
    rw [hre]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrS' (by positivity)) (sq_nonneg _)
  linarith

/-- Theorem 5A (full Variational Gap Theorem): for every `K ≥ 1`, `c ∈ [1, 2)`, and every
nonnegative normalized profile `ρ` with `E(ρ) < c`,
`E(ρ) / c + τ(c)^4 * σ(c)^2 / (2 c^2) ≤ ℐ_c(ρ)`. -/
theorem variational_functional_gap {ρ : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c < 2) (hK : 1 ≤ K)
    (hρ_nn : ∀ w ∈ range K, 0 ≤ ρ w)
    (hmean : ∑ w ∈ range K, ρ w = (K : ℝ))
    (henergy : energy ρ K < c) :
    energy ρ K / c + gapTau c ^ 4 * gapSigma c ^ 2 / (2 * c ^ 2) ≤ varFunc ρ c K := by
  have hc_pos : 0 < c := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcK_pos : 0 < c * (K : ℝ) := mul_pos hc_pos hK_pos
  have hg_lt : ∀ s, autoCorr ρ c K s < 1 := by
    intro s
    have h1 := autoCorr_le_energy_div (ρ := ρ) (c := c) (K := K) (s := s) hc_pos hK
    have h2 : energy ρ K / c < 1 := (div_lt_one hc_pos).mpr henergy
    linarith
  have hdecomp : ∀ u ∈ range K,
      ρ u ^ 2 + ρ u ^ 2 * autoCorr ρ c K (K - 1 - u) ≤
        ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u)) := by
    intro u _
    set g := autoCorr ρ c K (K - 1 - u)
    have hg0 : 0 ≤ g := autoCorr_nonneg hc_pos hρ_nn
    have hg1 : 0 < 1 - g := by linarith [hg_lt (K - 1 - u)]
    have hstep : (ρ u ^ 2 + ρ u ^ 2 * g) * (1 - g) ≤ ρ u ^ 2 := by
      have : ρ u ^ 2 - (ρ u ^ 2 + ρ u ^ 2 * g) * (1 - g) = ρ u ^ 2 * g ^ 2 := by ring
      have hnn : 0 ≤ ρ u ^ 2 * g ^ 2 := by positivity
      linarith
    exact (le_div_iff₀ hg1).mpr hstep
  have hsum_le : (∑ u ∈ range K, ρ u ^ 2) +
      (∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u)) ≤
      ∑ u ∈ range K, ρ u ^ 2 / (1 - autoCorr ρ c K (K - 1 - u)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hdecomp
  have hdiv_le : energy ρ K / c +
      (∑ u ∈ range K, ρ u ^ 2 * autoCorr ρ c K (K - 1 - u)) / (c * (K : ℝ)) ≤
      varFunc ρ c K := by
    have hE_eq : energy ρ K / c = (∑ u ∈ range K, ρ u ^ 2) / (c * (K : ℝ)) := by
      unfold energy
      rw [div_div, mul_comm (K : ℝ) c]
    rw [hE_eq, ← add_div]
    unfold varFunc
    exact div_le_div_of_nonneg_right hsum_le (le_of_lt hcK_pos)
  have hgap := variational_gap_lower_bound hc1 hc2 hK hρ_nn hmean (le_of_lt henergy)
  linarith

#print axioms autoCorr_le_energy_div
#print axioms variational_cs_lower_bound
#print axioms variational_gap_pos
#print axioms variational_gap_lower_bound
#print axioms variational_functional_gap

end SidonLower