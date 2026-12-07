import Mathlib

/-!
# Universal L² Desert, Fejér Blocking Bound, and Quantitative Erdős–Turán (6B + 6C)

Self-contained formalization with zero `sorry`s:
- `sidon_sliding_window_fejer`: exact natural-number sliding-window identity.
- `sidon_l2_desert_real`: Universal L² Desert across two disjoint intervals.
- `sidon_fejer_blocking_real` / `sidon_fejer_blocking_opt`: Universal Fejér blocking bound.
- `erdos_turan_lower_bound_nat` / `seq_erdos_turan_nat` / `seq_erdos_turan_real`:
  Quantitative Erdős–Turán (1941) lower bound for finite Sidon sets and infinite sequences.
- `seq_l2_desert` / `seq_gap_split` / `seq_fejer_blocking_opt`:
  Direct bridge to any strictly increasing Sidon sequence `a : ℕ → ℕ`.
-/

open Finset

namespace SidonLower

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-set) if all unordered pairwise sums
`x + y` (`x ≤ y`) with `x, y ∈ S` are distinct. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- Version-proof discrete Cauchy–Schwarz inequality on `ℤ`. -/
lemma sq_sum_le_card_mul_sum_sq_int {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i _
    have hexp : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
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

/-- Sliding-window count `c_M(A, t) = |{a ∈ A : a ≤ t < a + M}|`. -/
def winCount (A : Finset ℕ) (M t : ℕ) : ℕ :=
  (A.filter (fun a => a ≤ t ∧ t < a + M)).card

lemma winCount_mono {A₁ A : Finset ℕ} (h : A₁ ⊆ A) (M t : ℕ) :
    winCount A₁ M t ≤ winCount A M t := by
  apply card_le_card
  intro a ha
  simp only [mem_filter] at ha ⊢
  exact ⟨h ha.1, ha.2⟩

/-- First-moment identity: if `Ico a (a + M) ⊆ T` for every `a ∈ A`, then
`∑ t ∈ T, winCount A M t = M * |A|`. -/
lemma sum_winCount_eq {A T : Finset ℕ} {M : ℕ}
    (hsub : ∀ a ∈ A, Ico a (a + M) ⊆ T) :
    ∑ t ∈ T, winCount A M t = M * A.card := by
  let P := (T ×ˢ A).filter (fun p => p.2 ≤ p.1 ∧ p.1 < p.2 + M)
  have h1 := Finset.card_eq_sum_card_fiberwise (s := P) (t := T) (f := Prod.fst)
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := P) (t := A) (f := Prod.snd)
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2)
  have hL : ∑ t ∈ T, (P.filter (fun p => p.1 = t)).card = ∑ t ∈ T, winCount A M t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hfib : P.filter (fun p => p.1 = t) =
        (A.filter (fun a => a ≤ t ∧ t < a + M)).image (fun a => (t, a)) := by
      ext ⟨t', a⟩
      simp only [P, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, ha⟩, hle, hlt⟩, rfl⟩
        exact ⟨a, ⟨ha, hle, hlt⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨ha', hle, hlt⟩, rfl, rfl⟩
        exact ⟨⟨⟨ht, ha'⟩, hle, hlt⟩, rfl⟩
    rw [hfib, card_image_of_injective _ (fun _ _ h => by simpa using h)]
    rfl
  have hR : ∑ a ∈ A, (P.filter (fun p => p.2 = a)).card = M * A.card := by
    have hcongr : ∑ a ∈ A, (P.filter (fun p => p.2 = a)).card = ∑ _a ∈ A, M := by
      apply Finset.sum_congr rfl
      intro a ha
      have hfib : P.filter (fun p => p.2 = a) =
          (Ico a (a + M)).image (fun t => (t, a)) := by
        ext ⟨t, a'⟩
        simp only [P, mem_filter, mem_product, mem_image, mem_Ico, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hle, hlt⟩, rfl⟩
          exact ⟨t, ⟨hle, hlt⟩, rfl, rfl⟩
        · rintro ⟨t', ⟨hle, hlt⟩, rfl, rfl⟩
          exact ⟨⟨⟨hsub a ha (mem_Ico.mpr ⟨hle, hlt⟩), ha⟩, hle, hlt⟩, rfl⟩
      rw [hfib, card_image_of_injective _ (fun _ _ h => by simpa using h)]
      simp
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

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

/-- Second-moment identity for any finite set `A ⊆ [0, B]`. -/
lemma sum_sq_winCount_eq {A : Finset ℕ} {B M : ℕ}
    (hA_le : ∀ a ∈ A, a ≤ B) :
    ∑ t ∈ range (B + M), (winCount A M t) ^ 2 =
      M * A.card +
        2 * ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), (M - (p.1 - p.2)) := by
  let T := range (B + M)
  let Q := (T ×ˢ (A ×ˢ A)).filter
    (fun q => q.2.1 ≤ q.1 ∧ q.1 < q.2.1 + M ∧ q.2.2 ≤ q.1 ∧ q.1 < q.2.2 + M)
  have h1 := Finset.card_eq_sum_card_fiberwise (s := Q) (t := T) (f := Prod.fst)
    (fun q hq => (mem_product.mp (mem_filter.mp hq).1).1)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := Q) (t := A ×ˢ A) (f := Prod.snd)
    (fun q hq => (mem_product.mp (mem_filter.mp hq).1).2)
  have hL : ∑ t ∈ T, (Q.filter (fun q => q.1 = t)).card =
      ∑ t ∈ T, (winCount A M t) ^ 2 := by
    apply Finset.sum_congr rfl
    intro t ht
    let W := A.filter (fun a => a ≤ t ∧ t < a + M)
    have hfib : Q.filter (fun q => q.1 = t) = (W ×ˢ W).image (fun p => (t, p)) := by
      ext ⟨t', p⟩
      simp only [Q, W, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, ha, hb⟩, h1a, h2a, h1b, h2b⟩, rfl⟩
        exact ⟨p, ⟨⟨ha, h1a, h2a⟩, ⟨hb, h1b, h2b⟩⟩, rfl, rfl⟩
      · rintro ⟨p', ⟨⟨ha', h1a, h2a⟩, ⟨hb', h1b, h2b⟩⟩, rfl, rfl⟩
        exact ⟨⟨⟨ht, ha', hb'⟩, h1a, h2a, h1b, h2b⟩, rfl⟩
    rw [hfib, card_image_of_injective _ (fun _ _ h => by simpa using h), card_product, ← sq]
    rfl
  have hR_raw : ∑ p ∈ A ×ˢ A, (Q.filter (fun q => q.2 = p)).card =
      ∑ p ∈ A ×ˢ A, (min (p.1 + M) (p.2 + M) - max p.1 p.2) := by
    apply Finset.sum_congr rfl
    intro ⟨a, b⟩ hab
    rw [mem_product] at hab
    have ha_le : a ≤ B := hA_le a hab.1
    have hfib : Q.filter (fun q => q.2 = (a, b)) =
        (Ico (max a b) (min (a + M) (b + M))).image (fun t => (t, (a, b))) := by
      ext ⟨t, ⟨a', b'⟩⟩
      simp only [Q, T, mem_filter, mem_product, mem_image, mem_Ico, mem_range,
        max_le_iff, lt_min_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, _⟩, h1a, h2a, h1b, h2b⟩, rfl, rfl⟩
        exact ⟨t, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl, rfl, rfl⟩
      · rintro ⟨t', ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl, rfl, rfl⟩
        exact ⟨⟨⟨by omega, hab.1, hab.2⟩, h1a, h2a, h1b, h2b⟩, rfl, rfl⟩
    rw [hfib, card_image_of_injective _ (fun _ _ h => by simpa using h)]
    simp
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Gt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let Diag := A.image (fun x => (x, x))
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
  have hDiag_sum : ∑ p ∈ Diag, (min (p.1 + M) (p.2 + M) - max p.1 p.2) = M * A.card := by
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
    have hcongr : ∑ x ∈ A, (min (x + M) (x + M) - max x x) = ∑ _x ∈ A, M :=
      Finset.sum_congr rfl fun x _ => by omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hLt_sum : ∑ p ∈ Lt, (min (p.1 + M) (p.2 + M) - max p.1 p.2) =
      ∑ p ∈ Lt, (M - (p.1 - p.2)) := by
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ h
    simp only [Lt, mem_filter] at h
    omega
  have hGt_sum : ∑ p ∈ Gt, (min (p.1 + M) (p.2 + M) - max p.1 p.2) =
      ∑ p ∈ Lt, (M - (p.1 - p.2)) := by
    rw [hGt, Finset.sum_image]
    · apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ h
      simp only [Lt, mem_filter] at h
      omega
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have hR : ∑ p ∈ A ×ˢ A, (min (p.1 + M) (p.2 + M) - max p.1 p.2) =
      M * A.card + 2 * ∑ p ∈ Lt, (M - (p.1 - p.2)) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      hDiag_sum, hLt_sum, hGt_sum]
    ring
  calc ∑ t ∈ range (B + M), (winCount A M t) ^ 2
      = ∑ t ∈ T, (Q.filter (fun q => q.1 = t)).card := hL.symm
    _ = Q.card := h1.symm
    _ = ∑ p ∈ A ×ˢ A, (Q.filter (fun q => q.2 = p)).card := h2
    _ = ∑ p ∈ A ×ˢ A, (min (p.1 + M) (p.2 + M) - max p.1 p.2) := hR_raw
    _ = M * A.card + 2 * ∑ p ∈ Lt, (M - (p.1 - p.2)) := hR

/-- Exact natural-number Fejér / sliding-window identity for any finite Sidon set `A ⊆ [0, B]`. -/
theorem sidon_sliding_window_fejer {A : Finset ℕ} {B M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ B) :
    (∑ t ∈ range (B + M), (winCount A M t) ^ 2) +
      2 * (∑ d ∈ (Ico 1 M).filter (fun d => d ∉ posDiffs A), (M - d)) =
      M * A.card + M * (M - 1) := by
  let Lt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  have hwin := sum_sq_winCount_eq (B := B) (M := M) hA_le
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (Lt : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Lt, Finset.mem_coe, mem_filter, mem_product] at h1 h2
    have ⟨ha, hb⟩ := sidon_sub_inj hSidon h1.1.1 h1.1.2 h2.1.1 h2.1.2 h1.2 h2.2 heq
    exact Prod.ext ha hb
  have hdiff_sum : ∑ p ∈ Lt, (M - (p.1 - p.2)) = ∑ d ∈ posDiffs A, (M - d) :=
    (Finset.sum_image hinj).symm
  let Din := (Ico 1 M).filter (fun d => d ∈ posDiffs A)
  let Dout := (Ico 1 M).filter (fun d => d ∉ posDiffs A)
  have hDin_eq : ∑ d ∈ Din, (M - d) = ∑ d ∈ posDiffs A, (M - d) := by
    apply Finset.sum_subset
    · intro d hd; exact (mem_filter.mp hd).2
    · intro d hd hnot
      rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [mem_filter, mem_product] at hab
      have hnot_ico : ¬ (1 ≤ a - b ∧ a - b < M) := by
        intro hico
        exact hnot (mem_filter.mpr ⟨mem_Ico.mpr hico, hd⟩)
      omega
  have hdisj : Disjoint Din Dout := by
    rw [disjoint_left]
    intro d h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : Din ∪ Dout = Ico 1 M := by
    ext d
    simp only [Din, Dout, mem_union, mem_filter]
    by_cases h : d ∈ posDiffs A <;> simp [h]
  have hpart : (∑ d ∈ Din, (M - d)) + (∑ d ∈ Dout, (M - d)) = ∑ d ∈ Ico 1 M, (M - d) := by
    rw [← Finset.sum_union hdisj, hunion]
  have htri := two_mul_sum_Ico_sub M
  dsimp only [Lt, Dout] at hdiff_sum hpart
  omega

/-- Universal L² Desert inequality across two disjoint intervals `[0, N]` and `[N + M, N₂]`. -/
theorem sidon_l2_desert_real {A : Finset ℕ} {N N₂ M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N₂)
    (hN : N < N₂)
    (hM : 1 ≤ M) :
    ((A.filter (fun a => a ≤ N)).card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) +
      ((A.filter (fun a => N + M ≤ a ∧ a ≤ N₂)).card : ℝ) ^ 2 / ((N₂ : ℝ) - (N : ℝ)) ≤
      1 + ((A.card : ℝ) - 1) / (M : ℝ) := by
  let A₁ := A.filter (fun a => a ≤ N)
  let A₂ := A.filter (fun a => N + M ≤ a ∧ a ≤ N₂)
  let T₁ := range (N + M)
  let T₂ := Ico (N + M) (N₂ + M)
  have hdisj : Disjoint T₁ T₂ := by
    rw [disjoint_left]
    intro t h1 h2
    simp only [T₁, T₂, mem_range, mem_Ico] at h1 h2
    omega
  have hunion : T₁ ∪ T₂ = range (N₂ + M) := by
    ext t
    simp only [T₁, T₂, mem_union, mem_range, mem_Ico]
    omega
  have hfejer := sidon_sliding_window_fejer (B := N₂) (M := M) hSidon hA_le
  let S₁ : ℕ := ∑ t ∈ T₁, (winCount A M t) ^ 2
  let S₂ : ℕ := ∑ t ∈ T₂, (winCount A M t) ^ 2
  have hS_le : S₁ + S₂ ≤ M * A.card + M * (M - 1) := by
    have hsplit : S₁ + S₂ = ∑ t ∈ range (N₂ + M), (winCount A M t) ^ 2 := by
      dsimp only [S₁, S₂]
      rw [← Finset.sum_union hdisj, hunion]
    omega
  have hsum1 : M * A₁.card ≤ ∑ t ∈ T₁, winCount A M t := by
    have heq : ∑ t ∈ T₁, winCount A₁ M t = M * A₁.card := by
      apply sum_winCount_eq
      intro a ha t ht
      simp only [A₁, mem_filter] at ha
      simp only [T₁, mem_range, mem_Ico] at ht ⊢
      omega
    rw [← heq]
    exact Finset.sum_le_sum fun t _ => winCount_mono (filter_subset _ A) M t
  have hsum2 : M * A₂.card ≤ ∑ t ∈ T₂, winCount A M t := by
    have heq : ∑ t ∈ T₂, winCount A₂ M t = M * A₂.card := by
      apply sum_winCount_eq
      intro a ha t ht
      simp only [A₂, mem_filter] at ha
      simp only [T₂, mem_Ico] at ht ⊢
      omega
    rw [← heq]
    exact Finset.sum_le_sum fun t _ => winCount_mono (filter_subset _ A) M t
  have hCS1_z : ((M : ℤ) * (A₁.card : ℤ)) ^ 2 ≤ ((N + M : ℕ) : ℤ) * (S₁ : ℤ) := by
    have hcs := sq_sum_le_card_mul_sum_sq_int T₁ (fun t => (winCount A M t : ℤ))
    have hcard : T₁.card = N + M := by simp [T₁]
    have hsum1_z : (M : ℤ) * (A₁.card : ℤ) ≤ ∑ t ∈ T₁, (winCount A M t : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum1
    have hS1_z : ∑ t ∈ T₁, (winCount A M t : ℤ) ^ 2 = (S₁ : ℤ) := by
      dsimp only [S₁]; push_cast; rfl
    rw [hcard, hS1_z] at hcs
    have hnn : (0 : ℤ) ≤ (M : ℤ) * (A₁.card : ℤ) := by positivity
    nlinarith
  have hCS2_z : ((M : ℤ) * (A₂.card : ℤ)) ^ 2 ≤ ((N₂ - N : ℕ) : ℤ) * (S₂ : ℤ) := by
    have hcs := sq_sum_le_card_mul_sum_sq_int T₂ (fun t => (winCount A M t : ℤ))
    have hcard : T₂.card = N₂ - N := by simp [T₂]; omega
    have hsum2_z : (M : ℤ) * (A₂.card : ℤ) ≤ ∑ t ∈ T₂, (winCount A M t : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum2
    have hS2_z : ∑ t ∈ T₂, (winCount A M t : ℤ) ^ 2 = (S₂ : ℤ) := by
      dsimp only [S₂]; push_cast; rfl
    rw [hcard, hS2_z] at hcs
    have hnn : (0 : ℤ) ≤ (M : ℤ) * (A₂.card : ℤ) := by positivity
    nlinarith
  have hCS1 : ((M : ℝ) * (A₁.card : ℝ)) ^ 2 ≤ ((N : ℝ) + (M : ℝ)) * (S₁ : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hCS1_z
    push_cast at h
    exact h
  have hCS2 : ((M : ℝ) * (A₂.card : ℝ)) ^ 2 ≤ ((N₂ : ℝ) - (N : ℝ)) * (S₂ : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hCS2_z
    push_cast at h
    rw [Nat.cast_sub (le_of_lt hN)] at h
    exact h
  have hS_r : (S₁ : ℝ) + (S₂ : ℝ) ≤ (M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1) := by
    have h : ((S₁ + S₂ : ℕ) : ℝ) ≤ ((M * A.card + M * (M - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hS_le
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one] at h
    exact h
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hM_pos 2
  have hNM_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hNdiff_pos : (0 : ℝ) < (N₂ : ℝ) - (N : ℝ) := by
    have : (N : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN
    linarith
  have hdiv1 : (A₁.card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) ≤ (S₁ : ℝ) / (M : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hNM_pos hM2_pos]
    nlinarith
  have hdiv2 : (A₂.card : ℝ) ^ 2 / ((N₂ : ℝ) - (N : ℝ)) ≤ (S₂ : ℝ) / (M : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hNdiff_pos hM2_pos]
    nlinarith
  have htop : ((M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 =
      1 + ((A.card : ℝ) - 1) / (M : ℝ) := by
    field_simp [ne_of_gt hM_pos]
    ring
  calc (A₁.card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) + (A₂.card : ℝ) ^ 2 / ((N₂ : ℝ) - (N : ℝ))
      ≤ (S₁ : ℝ) / (M : ℝ) ^ 2 + (S₂ : ℝ) / (M : ℝ) ^ 2 := add_le_add hdiv1 hdiv2
    _ = ((S₁ : ℝ) + (S₂ : ℝ)) / (M : ℝ) ^ 2 := (add_div _ _ _).symm
    _ ≤ ((M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hS_r (le_of_lt hM2_pos)
    _ = 1 + ((A.card : ℝ) - 1) / (M : ℝ) := htop

/-- Rearrangement / stacking bound: among subsets `Y ⊆ {1, ..., Δ}` of fixed cardinality,
the sum of elements is maximized when `Y` is stacked at the top of `[1, Δ]`. -/
lemma sum_le_stacking : ∀ (Δ : ℕ) (Y : Finset ℕ), Y ⊆ Icc 1 Δ →
    2 * (∑ y ∈ Y, y) + Y.card * Y.card ≤ Y.card * (2 * Δ + 1) := by
  intro Δ
  induction Δ with
  | zero =>
    intro Y hY
    have hY0 : Y = ∅ := by
      ext y
      simp only [notMem_empty, iff_false]
      intro hy
      have := hY hy
      simp only [mem_Icc] at this
      omega
    subst hY0
    simp
  | succ Δ ih =>
    intro Y hY
    by_cases hmem : Δ + 1 ∈ Y
    · let Y' := Y.erase (Δ + 1)
      have hY'_sub : Y' ⊆ Icc 1 Δ := by
        intro y hy
        have hne : y ≠ Δ + 1 := (mem_erase.mp hy).1
        have hmemY : y ∈ Y := (mem_erase.mp hy).2
        have hicc := mem_Icc.mp (hY hmemY)
        rw [mem_Icc]; omega
      have hcard : Y'.card + 1 = Y.card := Finset.card_erase_add_one hmem
      have hsum : (Δ + 1) + ∑ y ∈ Y', y = ∑ y ∈ Y, y :=
        Finset.add_sum_erase Y (fun y => y) hmem
      have hih := ih Y' hY'_sub
      nlinarith
    · have hY_sub : Y ⊆ Icc 1 Δ := by
        intro y hy
        have hne : y ≠ Δ + 1 := fun heq => hmem (heq ▸ hy)
        have hicc := mem_Icc.mp (hY hy)
        rw [mem_Icc]; omega
      have hih := ih Y hY_sub
      nlinarith

/-- If `N ∈ A` and `x > N` can be inserted into `A` without breaking Sidon,
then `x - N ∉ (A - A)^+`. -/
lemma sub_max_not_mem_posDiffs {A : Finset ℕ} {N x : ℕ}
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_mem : N ∈ A)
    (hx_gt : N < x)
    (hSidX : IsSidonSet (insert x (A : Set ℕ))) :
    x - N ∉ posDiffs A := by
  intro hmem
  rcases mem_image.mp hmem with ⟨⟨b, c⟩, hbc, heq⟩
  simp only [mem_filter, mem_product] at hbc
  have hb_le : b ≤ N := hA_le b hbc.1.1
  have hc_le : c ≤ N := hA_le c hbc.1.2
  have hsum : c + x = N + b := by omega
  have hc_m : c ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hbc.1.2)
  have hx_m : x ∈ insert x (A : Set ℕ) := Set.mem_insert x (A : Set ℕ)
  have hN_m : N ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hN_mem)
  have hb_m : b ∈ insert x (A : Set ℕ) := Set.mem_insert_of_mem x (Finset.mem_coe.mpr hbc.1.1)
  have ⟨_, h⟩ := hSidX c hc_m x hx_m b hb_m N hN_m (by omega) hb_le (by omega)
  omega

/-- Universal Fejér blocking bound for arbitrary window width `M ≥ Δ`, `M ≥ 1`. -/
theorem sidon_fejer_blocking_real {A X : Finset ℕ} {N Δ M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_mem : N ∈ A)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ N + Δ ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hM_pos : 1 ≤ M)
    (hΔ_le : Δ ≤ M) :
    (A.card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) +
      (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) / (M : ℝ) ^ 2 ≤
      1 + ((A.card : ℝ) - 1) / (M : ℝ) := by
  let Y := X.image (fun x => x - N)
  have hinjY : Set.InjOn (fun x => x - N) (X : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have h1 := (hX x₁ (Finset.mem_coe.mp hx₁)).1
    have h2 := (hX x₂ (Finset.mem_coe.mp hx₂)).1
    omega
  have hY_card : Y.card = X.card := card_image_of_injOn hinjY
  have hY_sub : Y ⊆ Icc 1 Δ := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have := hX x hx
    rw [mem_Icc]; omega
  have hY_miss : ∀ y ∈ Y, y ∉ posDiffs A := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have := hX x hx
    exact sub_max_not_mem_posDiffs hA_le hN_mem this.1 this.2.2
  have hY_sum_le : ∑ y ∈ Y, (M - y) ≤
      ∑ d ∈ (Ico 1 M).filter (fun d => d ∉ posDiffs A), (M - d) := by
    have htrim : ∑ y ∈ Y.filter (fun y => y < M), (M - y) = ∑ y ∈ Y, (M - y) := by
      apply Finset.sum_subset (filter_subset _ Y)
      intro y hy hnot
      have hge : ¬ (y < M) := fun hlt => hnot (mem_filter.mpr ⟨hy, hlt⟩)
      omega
    rw [← htrim]
    apply Finset.sum_le_sum_of_subset
    intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨mem_Ico.mpr ⟨(mem_Icc.mp (hY_sub hy.1)).1, hy.2⟩, hY_miss y hy.1⟩
  have hsub_add : (∑ y ∈ Y, (M - y)) + (∑ y ∈ Y, y) = Y.card * M := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ y ∈ Y, ((M - y) + y) = ∑ _y ∈ Y, M :=
      Finset.sum_congr rfl fun y hy => by
        have hy_le : y ≤ Δ := (mem_Icc.mp (hY_sub hy)).2
        omega
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hstack := sum_le_stacking Δ Y hY_sub
  have hfejer := sidon_sliding_window_fejer (B := N) (M := M) hSidon hA_le
  let T := range (N + M)
  let S : ℕ := ∑ t ∈ T, (winCount A M t) ^ 2
  have hnat : S + 2 * (X.card * M) + X.card * X.card ≤
      M * A.card + M * (M - 1) + X.card * (2 * Δ + 1) := by
    rw [← hY_card]
    dsimp only [S, T]
    omega
  have hsumA : ∑ t ∈ T, winCount A M t = M * A.card := by
    apply sum_winCount_eq
    intro a ha t ht
    have := hA_le a ha
    simp only [T, mem_range, mem_Ico] at ht ⊢
    omega
  have hCS_z : ((M : ℤ) * (A.card : ℤ)) ^ 2 ≤ ((N + M : ℕ) : ℤ) * (S : ℤ) := by
    have hcs := sq_sum_le_card_mul_sum_sq_int T (fun t => (winCount A M t : ℤ))
    have hcard : T.card = N + M := by simp [T]
    have hsum_z : ∑ t ∈ T, (winCount A M t : ℤ) = (M : ℤ) * (A.card : ℤ) := by
      rw [← Nat.cast_sum, hsumA, Nat.cast_mul]
    have hS_z : ∑ t ∈ T, (winCount A M t : ℤ) ^ 2 = (S : ℤ) := by
      dsimp only [S]; push_cast; rfl
    rw [hcard, hsum_z, hS_z] at hcs
    exact hcs
  have hCS : ((M : ℝ) * (A.card : ℝ)) ^ 2 ≤ ((N : ℝ) + (M : ℝ)) * (S : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hCS_z
    push_cast at h
    exact h
  have hreal : (S : ℝ) + (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) ≤
      (M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1) := by
    have h : ((S + 2 * (X.card * M) + X.card * X.card : ℕ) : ℝ) ≤
        ((M * A.card + M * (M - 1) + X.card * (2 * Δ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at h
    rw [Nat.cast_sub hM_pos, Nat.cast_one] at h
    have hexp : (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) =
        2 * ((X.card : ℝ) * (M : ℝ)) + (X.card : ℝ) * (X.card : ℝ) -
          (X.card : ℝ) * (2 * (Δ : ℝ) + 1) := by ring
    linarith
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM2_r : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hM_r 2
  have hNM_r : (0 : ℝ) < (N : ℝ) + (M : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hdivA : (A.card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) ≤ (S : ℝ) / (M : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hNM_r hM2_r]
    nlinarith
  have htop : ((M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 =
      1 + ((A.card : ℝ) - 1) / (M : ℝ) := by
    field_simp [ne_of_gt hM_r]
    ring
  calc (A.card : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ)) +
        (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) / (M : ℝ) ^ 2
      ≤ (S : ℝ) / (M : ℝ) ^ 2 +
        (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) / (M : ℝ) ^ 2 := by
        linarith
    _ = ((S : ℝ) + (X.card : ℝ) * (2 * (M : ℝ) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ))) /
        (M : ℝ) ^ 2 := (add_div _ _ _).symm
    _ ≤ ((M : ℝ) * (A.card : ℝ) + (M : ℝ) * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hreal (le_of_lt hM2_r)
    _ = 1 + ((A.card : ℝ) - 1) / (M : ℝ) := htop

/-- Optimized Universal Fejér blocking bound (choosing `M = 2 * Δ - |X|`). -/
theorem sidon_fejer_blocking_opt {A X : Finset ℕ} {N Δ : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hN_mem : N ∈ A)
    (hX : ∀ x ∈ X, N < x ∧ x ≤ N + Δ ∧ IsSidonSet (insert x (A : Set ℕ)))
    (hΔ : 1 ≤ Δ) :
    (A.card : ℝ) ^ 2 / ((N : ℝ) + 2 * (Δ : ℝ) - (X.card : ℝ)) +
      (X.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) ≤
      1 + (A.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) := by
  have hX_le : X.card ≤ Δ := by
    have hsub : X ⊆ Ioc N (N + Δ) := fun x hx =>
      mem_Ioc.mpr ⟨(hX x hx).1, (hX x hx).2.1⟩
    have hc := card_le_card hsub
    simp only [Nat.card_Ioc] at hc
    omega
  set M := 2 * Δ - X.card
  have hM_pos : 1 ≤ M := by omega
  have hΔ_le : Δ ≤ M := by omega
  have hX_le_M : X.card ≤ M := by omega
  have hraw := sidon_fejer_blocking_real hSidon hA_le hN_mem hX hM_pos hΔ_le
  have hM_cast : (M : ℝ) = 2 * (Δ : ℝ) - (X.card : ℝ) := by
    dsimp only [M]
    rw [Nat.cast_sub (by omega : X.card ≤ 2 * Δ), Nat.cast_mul]
    norm_num
  have hM_pos_r : (0 : ℝ) < 2 * (Δ : ℝ) - (X.card : ℝ) := by
    rw [← hM_cast]; exact_mod_cast hM_pos
  have hX_le_Mr : (X.card : ℝ) ≤ 2 * (Δ : ℝ) - (X.card : ℝ) := by
    rw [← hM_cast]; exact_mod_cast hX_le_M
  rw [hM_cast] at hraw
  have hN_eq : (N : ℝ) + (2 * (Δ : ℝ) - (X.card : ℝ)) =
      (N : ℝ) + 2 * (Δ : ℝ) - (X.card : ℝ) := by ring
  rw [hN_eq] at hraw
  have hmid : (X.card : ℝ) *
      (2 * (2 * (Δ : ℝ) - (X.card : ℝ)) - 2 * (Δ : ℝ) - 1 + (X.card : ℝ)) /
      (2 * (Δ : ℝ) - (X.card : ℝ)) ^ 2 =
      (X.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) -
      (X.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) ^ 2 := by
    field_simp [ne_of_gt hM_pos_r]
    ring
  have herr : (X.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) ^ 2 ≤
      1 / (2 * (Δ : ℝ) - (X.card : ℝ)) := by
    rw [div_le_div_iff₀ (pow_pos hM_pos_r 2) hM_pos_r]
    nlinarith
  have hrhs : ((A.card : ℝ) - 1) / (2 * (Δ : ℝ) - (X.card : ℝ)) +
      1 / (2 * (Δ : ℝ) - (X.card : ℝ)) =
      (A.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) := by
    field_simp [ne_of_gt hM_pos_r]
    ring
  linarith

/-!
## Part 6C: Bridge to Infinite Sidon Sequences and Quantitative Erdős–Turán
-/

/-- Elementary integer sliding-window bound: `M * |A|^2 ≤ (N + M) * (|A| + M - 1)`. -/
lemma sidon_sliding_window_nat_bound {A : Finset ℕ} {N M : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N)
    (hM : 1 ≤ M) :
    M * A.card ^ 2 ≤ (N + M) * (A.card + M - 1) := by
  have hfejer := sidon_sliding_window_fejer (B := N) (M := M) hSidon hA_le
  let T := range (N + M)
  let S : ℕ := ∑ t ∈ T, (winCount A M t) ^ 2
  have hS_le : S ≤ M * A.card + M * (M - 1) := by
    dsimp only [S, T]
    omega
  have hsumA : ∑ t ∈ T, winCount A M t = M * A.card := by
    apply sum_winCount_eq
    intro a ha t ht
    have := hA_le a ha
    simp only [T, mem_range, mem_Ico] at ht ⊢
    omega
  have hCS_z : ((M : ℤ) * (A.card : ℤ)) ^ 2 ≤ ((N + M : ℕ) : ℤ) * (S : ℤ) := by
    have hcs := sq_sum_le_card_mul_sum_sq_int T (fun t => (winCount A M t : ℤ))
    have hcard : T.card = N + M := by simp [T]
    have hsum_z : ∑ t ∈ T, (winCount A M t : ℤ) = (M : ℤ) * (A.card : ℤ) := by
      rw [← Nat.cast_sum, hsumA, Nat.cast_mul]
    have hS_z : ∑ t ∈ T, (winCount A M t : ℤ) ^ 2 = (S : ℤ) := by
      dsimp only [S]; push_cast; rfl
    rw [hcard, hsum_z, hS_z] at hcs
    exact hcs
  have hCS_nat : (M * A.card) ^ 2 ≤ (N + M) * S := by
    have h : (((M * A.card) ^ 2 : ℕ) : ℤ) ≤ (((N + M) * S : ℕ) : ℤ) := by
      push_cast at hCS_z ⊢
      exact hCS_z
    exact Nat.cast_le.mp h
  have hmul_le : M * (M * A.card ^ 2) ≤ M * ((N + M) * (A.card + M - 1)) := by
    have hL : M * (M * A.card ^ 2) = (M * A.card) ^ 2 := by ring
    have hR : M * A.card + M * (M - 1) = M * (A.card + M - 1) := by
      have h1 : M * (A.card + (M - 1)) = M * A.card + M * (M - 1) := Nat.mul_add _ _ _
      have h2 : A.card + M - 1 = A.card + (M - 1) := by omega
      rw [h2, h1]
    have hstep : (N + M) * S ≤ (N + M) * (M * (A.card + M - 1)) := by
      rw [← hR]
      exact Nat.mul_le_mul_left (N + M) hS_le
    calc M * (M * A.card ^ 2) = (M * A.card) ^ 2 := hL
      _ ≤ (N + M) * S := hCS_nat
      _ ≤ (N + M) * (M * (A.card + M - 1)) := hstep
      _ = M * ((N + M) * (A.card + M - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

/-- Quantitative Erdős–Turán (1941) lower bound in pure `ℕ`:
for every finite Sidon set `A ⊆ [0, N]`,
`|A|^2 ≤ N + 2 * ⌊√(|A|^3)⌋ + |A|`. -/
theorem erdos_turan_lower_bound_nat {A : Finset ℕ} {N : ℕ}
    (hSidon : IsSidonSet (A : Set ℕ))
    (hA_le : ∀ a ∈ A, a ≤ N) :
    A.card ^ 2 ≤ N + 2 * Nat.sqrt (A.card ^ 3) + A.card := by
  by_cases hn0 : A.card = 0
  · simp [hn0]
  · by_cases hbig : A.card ^ 2 ≤ N
    · omega
    · set n := A.card with hn_def
      have hn_pos : 1 ≤ n := by omega
      set k := Nat.sqrt (n ^ 3) with hk_def
      set M := k + 1 with hM_def
      have hM : 1 ≤ M := by omega
      have hbound : M * n ^ 2 ≤ (N + M) * (n + M - 1) :=
        sidon_sliding_window_nat_bound hSidon hA_le hM
      have hsqrt : n ^ 3 < M * M := by
        simpa [hM_def, hk_def, sq] using Nat.lt_succ_sqrt (n ^ 3)
      have hN_lt : N < n * n := by
        have : n ^ 2 = n * n := sq n
        omega
      have hN_mul : N * (n - 1) < M * M := by
        have h1 : N * (n - 1) ≤ (n * n) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) (le_of_lt hN_lt)
        have h2 : (n * n) * (n - 1) ≤ n ^ 3 := by
          have hpow : n ^ 3 = (n * n) * n := by ring
          rw [hpow]
          exact Nat.mul_le_mul_left (n * n) (Nat.sub_le n 1)
        omega
      have hexp : (N + M) * (n + M - 1) =
          M * N + N * (n - 1) + M * M + M * (n - 1) := by
        have hsub : n + M - 1 = M + (n - 1) := by omega
        rw [hsub]
        ring
      have hlt : M * (n * n) < M * (N + 2 * M + (n - 1)) := by
        have hsq : n ^ 2 = n * n := sq n
        rw [hsq] at hbound
        rw [hexp] at hbound
        have hR : M * (N + 2 * M + (n - 1)) =
            M * N + M * M + M * M + M * (n - 1) := by ring
        rw [hR]
        omega
      have hcancel : n * n < N + 2 * M + (n - 1) :=
        Nat.lt_of_mul_lt_mul_left hlt
      have hsq : n ^ 2 = n * n := sq n
      omega

/-- Shifting a Sidon set down by a lower bound `c` preserves the Sidon property. -/
lemma isSidon_image_sub {G : Finset ℕ} {c : ℕ}
    (hSidon : IsSidonSet (G : Set ℕ))
    (hge : ∀ x ∈ G, c ≤ x) :
    IsSidonSet ((G.image (fun x => x - c) : Finset ℕ) : Set ℕ) := by
  intro x hx y hy z hz w hw hxy hzw hsum
  rw [Finset.mem_coe, mem_image] at hx hy hz hw
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  rcases hz with ⟨z', hz', rfl⟩
  rcases hw with ⟨w', hw', rfl⟩
  have hx'c := hge x' hx'
  have hy'c := hge y' hy'
  have hz'c := hge z' hz'
  have hw'c := hge w' hw'
  have ⟨h1, h2⟩ := hSidon x' (Finset.mem_coe.mpr hx') y' (Finset.mem_coe.mpr hy')
    z' (Finset.mem_coe.mpr hz') w' (Finset.mem_coe.mpr hw')
    (by omega) (by omega) (by omega)
  subst h1; subst h2; exact ⟨rfl, rfl⟩

/-- Buffer bound: any Sidon set `G ⊆ [c, c + M]` satisfies `|G|^2 ≤ 2(|G| + M - 1)`. -/
lemma sidon_interval_card_bound {G : Finset ℕ} {c M : ℕ}
    (hSidon : IsSidonSet (G : Set ℕ))
    (hG : ∀ x ∈ G, c ≤ x ∧ x ≤ c + M)
    (hM : 1 ≤ M) :
    G.card ^ 2 ≤ 2 * (G.card + M - 1) := by
  let G' := G.image (fun x => x - c)
  have hinj : Set.InjOn (fun x => x - c) (G : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have h1 := (hG x₁ (Finset.mem_coe.mp hx₁)).1
    have h2 := (hG x₂ (Finset.mem_coe.mp hx₂)).1
    omega
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hSid' : IsSidonSet (G' : Set ℕ) :=
    isSidon_image_sub hSidon (fun x hx => (hG x hx).1)
  have hle' : ∀ y ∈ G', y ≤ M := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have := hG x hx
    omega
  have hb := sidon_sliding_window_nat_bound (N := M) (M := M) hSid' hle' hM
  rw [hcard] at hb
  have hR : (M + M) * (G.card + M - 1) = M * (2 * (G.card + M - 1)) := by ring
  rw [hR] at hb
  exact Nat.le_of_mul_le_mul_left hb (by omega)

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

lemma mem_seqPrefix_last (a : ℕ → ℕ) (n : ℕ) :
    a n ∈ seqPrefix a (n + 1) := by
  rw [seqPrefix, mem_image]
  exact ⟨n, mem_range.mpr (Nat.lt_succ_self n), rfl⟩

/-- Quantitative Erdős–Turán lower bound for every strictly increasing Sidon sequence. -/
theorem seq_erdos_turan_nat {a : ℕ → ℕ}
    (hmono : StrictMono a)
    (hSidon : IsSidonSet (Set.range a)) (n : ℕ) :
    (n + 1) ^ 2 ≤ a n + 2 * Nat.sqrt ((n + 1) ^ 3) + (n + 1) := by
  have h := erdos_turan_lower_bound_nat
    (isSidon_seqPrefix hSidon (n + 1)) (seqPrefix_le hmono n)
  rwa [card_seqPrefix hmono (n + 1)] at h

/-- Real-valued quantitative Erdős–Turán lower bound. -/
theorem seq_erdos_turan_real {a : ℕ → ℕ}
    (hmono : StrictMono a)
    (hSidon : IsSidonSet (Set.range a)) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 - 2 * Real.sqrt (((n : ℝ) + 1) ^ 3) - ((n : ℝ) + 1) ≤ (a n : ℝ) := by
  have hnat := seq_erdos_turan_nat hmono hSidon n
  have hr : (((n + 1) ^ 2 : ℕ) : ℝ) ≤
      ((a n + 2 * Nat.sqrt ((n + 1) ^ 3) + (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hr
  have hsqrt : (Nat.sqrt ((n + 1) ^ 3) : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 3) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt ((n + 1) ^ 3)))]
    apply Real.sqrt_le_sqrt
    have hle : (Nat.sqrt ((n + 1) ^ 3)) ^ 2 ≤ (n + 1) ^ 3 := by
      have h := Nat.sqrt_le ((n + 1) ^ 3)
      simpa [sq] using h
    have hler : (((Nat.sqrt ((n + 1) ^ 3)) ^ 2 : ℕ) : ℝ) ≤ (((n + 1) ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hler
    exact hler
  linarith

/-- Universal L² Desert for any strictly increasing Sidon sequence `a : ℕ → ℕ`. -/
theorem seq_l2_desert {a : ℕ → ℕ} {n m M : ℕ}
    (hmono : StrictMono a)
    (hSidon : IsSidonSet (Set.range a))
    (hnm : n < m)
    (hM : 1 ≤ M) :
    ((n : ℝ) + 1) ^ 2 / ((a n : ℝ) + (M : ℝ)) +
      (((seqPrefix a (m + 1)).filter (fun x => a n + M ≤ x)).card : ℝ) ^ 2 /
        ((a m : ℝ) - (a n : ℝ)) ≤
      1 + (m : ℝ) / (M : ℝ) := by
  have h := sidon_l2_desert_real
    (isSidon_seqPrefix hSidon (m + 1)) (seqPrefix_le hmono m) (hmono hnm) hM
  have hA1 : (seqPrefix a (m + 1)).filter (fun x => x ≤ a n) = seqPrefix a (n + 1) := by
    ext x
    simp only [seqPrefix, mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hle⟩
      have : i ≤ n := hmono.le_iff_le.mp hle
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega, rfl⟩, hmono.monotone (by omega)⟩
  have hA2 : (seqPrefix a (m + 1)).filter (fun x => a n + M ≤ x ∧ x ≤ a m) =
      (seqPrefix a (m + 1)).filter (fun x => a n + M ≤ x) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h1, _⟩; exact ⟨hx, h1⟩
    · rintro ⟨hx, h1⟩; exact ⟨hx, h1, seqPrefix_le hmono m x hx⟩
  rw [hA1, hA2, card_seqPrefix hmono (n + 1), card_seqPrefix hmono (m + 1)] at h
  push_cast at h
  simpa [add_sub_cancel_right] using h

/-- Exact partition of the `m - n` terms in `(a n, a m]` into the buffer `(a n, a n + M)`
and the far region `[a n + M, a m]`, with the Sidon buffer bound `|G|^2 ≤ 2(|G| + M - 1)`. -/
theorem seq_gap_split {a : ℕ → ℕ} {n m M : ℕ}
    (hmono : StrictMono a)
    (hSidon : IsSidonSet (Set.range a))
    (hnm : n ≤ m)
    (hM : 1 ≤ M) :
    let G := (seqPrefix a (m + 1)).filter (fun x => a n < x ∧ x < a n + M)
    let A₂ := (seqPrefix a (m + 1)).filter (fun x => a n + M ≤ x)
    G.card + A₂.card = m - n ∧ G.card ^ 2 ≤ 2 * (G.card + M - 1) := by
  intro G A₂
  let A := seqPrefix a (m + 1)
  let A₁ := A.filter (fun x => x ≤ a n)
  have hA1 : A₁ = seqPrefix a (n + 1) := by
    ext x
    simp only [A₁, A, seqPrefix, mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hle⟩
      have : i ≤ n := hmono.le_iff_le.mp hle
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega, rfl⟩, hmono.monotone (by omega)⟩
  have hdisj1 : Disjoint A₁ G := by
    rw [disjoint_left]
    intro x h1 h2
    simp only [A₁, G, mem_filter] at h1 h2
    omega
  have hdisj2 : Disjoint (A₁ ∪ G) A₂ := by
    rw [disjoint_left]
    intro x h1 h2
    simp only [A₁, G, A₂, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hunion : (A₁ ∪ G) ∪ A₂ = A := by
    ext x
    simp only [A₁, G, A₂, A, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      by_cases h1 : x ≤ a n
      · left; left; exact ⟨hx, h1⟩
      · by_cases h2 : x < a n + M
        · left; right; exact ⟨hx, by omega, h2⟩
        · right; exact ⟨hx, by omega⟩
  have hcards := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    hA1, card_seqPrefix hmono (n + 1)] at hcards
  have hAcard : A.card = m + 1 := card_seqPrefix hmono (m + 1)
  have hG_sid : IsSidonSet (G : Set ℕ) := by
    intro x hx y hy z hz w hw hxy hzw hsum
    have hsub : (G : Set ℕ) ⊆ (A : Set ℕ) := by
      intro u hu
      exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp hu)).1
    exact isSidon_seqPrefix hSidon (m + 1)
      x (hsub hx) y (hsub hy) z (hsub hz) w (hsub hw) hxy hzw hsum
  have hG_rng : ∀ x ∈ G, a n ≤ x ∧ x ≤ a n + M := by
    intro x hx
    simp only [G, mem_filter] at hx
    omega
  exact ⟨by omega, sidon_interval_card_bound hG_sid hG_rng hM⟩

/-- Optimized Universal Fejér blocking bound applied directly to the prefix
`{a 0, ..., a n}` of any strictly increasing Sidon sequence. -/
theorem seq_fejer_blocking_opt {a : ℕ → ℕ} {X : Finset ℕ} {n Δ : ℕ}
    (hmono : StrictMono a)
    (hSidon : IsSidonSet (Set.range a))
    (hX : ∀ x ∈ X, a n < x ∧ x ≤ a n + Δ ∧
      IsSidonSet (insert x ((seqPrefix a (n + 1) : Finset ℕ) : Set ℕ)))
    (hΔ : 1 ≤ Δ) :
    ((n : ℝ) + 1) ^ 2 / ((a n : ℝ) + 2 * (Δ : ℝ) - (X.card : ℝ)) +
      (X.card : ℝ) / (2 * (Δ : ℝ) - (X.card : ℝ)) ≤
      1 + ((n : ℝ) + 1) / (2 * (Δ : ℝ) - (X.card : ℝ)) := by
  have h := sidon_fejer_blocking_opt
    (isSidon_seqPrefix hSidon (n + 1)) (seqPrefix_le hmono n)
    (mem_seqPrefix_last a n) hX hΔ
  rw [card_seqPrefix hmono (n + 1)] at h
  push_cast at h
  exact h

#print axioms erdos_turan_lower_bound_nat
#print axioms seq_erdos_turan_nat
#print axioms seq_erdos_turan_real
#print axioms seq_l2_desert
#print axioms seq_gap_split
#print axioms seq_fejer_blocking_opt

end SidonLower