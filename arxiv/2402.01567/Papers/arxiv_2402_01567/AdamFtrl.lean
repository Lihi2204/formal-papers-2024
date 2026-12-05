module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v1), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.Defs

/-!
# Adam is Discounted-FTRL in Disguise & Non-Momentum Baselines (`arXiv:2402.01567v1`)

Formalizes the Adam optimizer updates (both unscaled and scaled learning-rate parameterizations),
scale invariance of scale-free FTRL, the rescaling equivalence between `β`-FTRL and scale-free
FTRL, the main equivalence proving that Adam under Online Learning of Updates (OLU) is coordinate
discounted-FTRL in disguise, and the non-momentum baseline online learners (SGD and AdaGrad),
proved under standard Lean axioms.

## Main declarations

- **Scale invariance & rescaling**: `scaleFreeFtrl_smul_pos`, `dftrl_eq_scaleFreeFtrl_rescaled`,
  `dftrlClip_eq_scaleFreeFtrl_rescaled_clip`.
- **Adam parameterizations**: `adamScaled1D`, `adamUpdate`, `adamUnscaledUpdate`,
  `adamUnscaledUpdate_eq_adamUpdate`, `adamOnlineLearner`.
- **Adam as discounted-FTRL**: `discountedFtrlLoss`, `discountedFtrlStep`, `prop_adam_1d`,
  `prop_adam_minimizer`, `prop_adam_olu`, `prop_adam_olu_trajectory`.
- **Non-momentum baselines**: `noMomentumUpdate`, `sgdUpdate`, `adagradUpdate`.

## Source correspondence

- `main_ICML.tex` `\label{adam}` (L142–148): `adamUnscaledUpdate`, `adamUpdate`,
  `adamUnscaledUpdate_eq_adamUpdate`.
- `main_ICML.tex` `\label{soloftrl}` (L238–244): `scaleFreeFtrl_smul_pos`.
- `main_ICML.tex` `\label{thm:informal_dynamic}` (L258–260), L913:
  `dftrl_eq_scaleFreeFtrl_rescaled`.
- `main_ICML.tex` `\label{eq:discounted_ftrl}` (L262–264), `\label{dftrl_with_beta12}` (L271),
  `\label{prop:adam}` (L268–274): `discountedFtrlLoss`, `discountedFtrlStep`, `prop_adam_1d`,
  `prop_adam_minimizer`, `prop_adam_olu`, `prop_adam_olu_trajectory`.
- `main_ICML.tex` `\label{no-momentum}` (L394–404), `\label{adagrad}`:
  `noMomentumUpdate`, `sgdUpdate`, `adagradUpdate`.
-/

public section

namespace Papers.arxiv_2402_01567

open scoped BigOperators

/-! ### Scale invariance of scale-free FTRL and rescaling of `β`-FTRL -/

/-- Positive scale invariance of `scaleFreeFtrl`: scaling all losses by `c > 0` leaves every
output unchanged. -/
theorem scaleFreeFtrl_smul_pos (α : ℝ) {c : ℝ} (hc : 0 < c) (v : ℕ → ℝ) (t : ℕ) :
    scaleFreeFtrl α (fun s ↦ c * v s) t = scaleFreeFtrl α v t := by
  simp only [scaleFreeFtrl_eq, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
  have hc0 : c ≠ 0 := ne_of_gt hc
  by_cases h : Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) = 0
  · rw [h]; simp
  · field_simp [hc0, h]

/-- Equivalence between `β`-FTRL on `v` and scale-free FTRL on the exponentially rescaled loss
sequence `s ↦ (β⁻¹)^s v_s` for `β > 0`. -/
theorem dftrl_eq_scaleFreeFtrl_rescaled (α : ℝ) {β : ℝ} (hβ : 0 < β) (v : ℕ → ℝ) (t : ℕ) :
    dftrl α β v t = scaleFreeFtrl α (fun s ↦ (β⁻¹) ^ s * v s) t := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hpow_pos : 0 < β ^ t := pow_pos hβ t
  have hnum : ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s =
      β ^ t * ∑ s ∈ Finset.Icc 1 t, (β⁻¹) ^ s * v s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
    have hsplit : β ^ t * (β⁻¹) ^ s = β ^ (t - s) := by
      have ht : t = (t - s) + s := (Nat.sub_add_cancel hs_le).symm
      conv_lhs => rw [ht]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow, mul_one]
    rw [← mul_assoc, hsplit]
  have hden : ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2 =
      (β ^ t) ^ 2 * ∑ s ∈ Finset.Icc 1 t, ((β⁻¹) ^ s * v s) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
    have hsplit : β ^ t * (β⁻¹) ^ s = β ^ (t - s) := by
      have ht : t = (t - s) + s := (Nat.sub_add_cancel hs_le).symm
      conv_lhs => rw [ht]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow, mul_one]
    calc
      (β ^ (t - s) * v s) ^ 2 = (β ^ t * (β⁻¹) ^ s * v s) ^ 2 := by rw [hsplit]
      _ = (β ^ t) ^ 2 * ((β⁻¹) ^ s * v s) ^ 2 := by ring
  rw [dftrl_eq, scaleFreeFtrl_eq, hnum, hden, Real.sqrt_mul (sq_nonneg (β ^ t)),
    Real.sqrt_sq (le_of_lt hpow_pos)]
  have hpt : β ^ t ≠ 0 := ne_of_gt hpow_pos
  by_cases h : Real.sqrt (∑ s ∈ Finset.Icc 1 t, ((β⁻¹) ^ s * v s) ^ 2) = 0
  · rw [h]; simp
  · field_simp [hpt, h]

/-- Clipped `β`-FTRL`_D` on `v` coincides with `clip D` applied to `scaleFreeFtrl` on the rescaled
loss sequence `s ↦ (β⁻¹)^s v_s` for `β > 0`. -/
theorem dftrlClip_eq_scaleFreeFtrl_rescaled_clip (D α : ℝ) {β : ℝ} (hβ : 0 < β)
    (v : ℕ → ℝ) (t : ℕ) :
    dftrlClip D α β v t = clip D (scaleFreeFtrl α (fun s ↦ (β⁻¹) ^ s * v s) t) := by
  rw [dftrlClip_eq_clip_dftrl, dftrl_eq_scaleFreeFtrl_rescaled α hβ v t]

/-! ### Adam as discounted FTRL in disguise -/

/-- One-dimensional scaled Adam update
`Δ_t = -α_t (∑_{s = 1}^t β₁^{t - s} g_s) / √(∑_{s = 1}^t (β₂^{t - s} g_s)^2)`. -/
noncomputable def adamScaled1D (α : ℕ → ℝ) (β₁ β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  -α t * (∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s) /
    Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s) ^ 2)

theorem adamScaled1D_def :
    adamScaled1D = fun α β₁ β₂ g t ↦
      -α t * (∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s) ^ 2) := by rfl

theorem adamScaled1D_eq (α : ℕ → ℝ) (β₁ β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    adamScaled1D α β₁ β₂ g t =
      -α t * (∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s) ^ 2) := by rfl

@[simp, grind =]
theorem adamScaled1D_zero (α : ℕ → ℝ) (β₁ β₂ : ℝ) (g : ℕ → ℝ) :
    adamScaled1D α β₁ β₂ g 0 = 0 := by
  simp [adamScaled1D]

/-- Coordinate-wise `d`-dimensional scaled Adam update on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamUpdate {d : ℕ} (α : ℕ → ℝ) (β₁ β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ adamScaled1D α β₁ β₂ (fun s ↦ g s i) t

theorem adamUpdate_def {d : ℕ} :
    adamUpdate (d := d) = fun α β₁ β₂ g t ↦
      WithLp.toLp 2 fun i ↦ adamScaled1D α β₁ β₂ (fun s ↦ g s i) t := by rfl

@[simp, grind =]
theorem adamUpdate_apply {d : ℕ} (α : ℕ → ℝ) (β₁ β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamUpdate α β₁ β₂ g t i = adamScaled1D α β₁ β₂ (fun s ↦ g s i) t := by rfl

@[simp, grind =]
theorem adamUpdate_zero {d : ℕ} (α : ℕ → ℝ) (β₁ β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamUpdate α β₁ β₂ g 0 = 0 := by
  ext i; simp [adamUpdate]

/-- Unscaled Adam update (without bias correction or denominator offset `ε`):
`Δ_t[i] = -γ_t (1 - β₁) (∑_{s = 1}^t β₁^{t - s} g_s[i]) /
√((1 - β₂^2) ∑_{s = 1}^t (β₂^{t - s} g_s[i])^2)`. -/
noncomputable def adamUnscaledUpdate {d : ℕ} (γ : ℕ → ℝ) (β₁ β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    -γ t * ((1 - β₁) * ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s i) /
      Real.sqrt ((1 - β₂ ^ 2) * ∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s i) ^ 2)

theorem adamUnscaledUpdate_def {d : ℕ} :
    adamUnscaledUpdate (d := d) = fun γ β₁ β₂ g t ↦
      WithLp.toLp 2 fun i ↦
        -γ t * ((1 - β₁) * ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s i) /
          Real.sqrt ((1 - β₂ ^ 2) * ∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s i) ^ 2) := by rfl

/-- Equivalence between `adamUnscaledUpdate` and `adamUpdate` under the scaled learning rate
`α_t = γ_t (1 - β₁) / √(1 - β₂^2)` for `β₂ ∈ (0, 1)`. -/
theorem adamUnscaledUpdate_eq_adamUpdate {d : ℕ} (γ : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adamUnscaledUpdate γ β₁ β₂ g t =
      adamUpdate (fun k ↦ γ k * (1 - β₁) / Real.sqrt (1 - β₂ ^ 2)) β₁ β₂ g t := by
  ext i
  have h1 : 0 < 1 - β₂ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - β₂ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  simp only [adamUnscaledUpdate, adamUpdate, adamScaled1D,
    Real.sqrt_mul (le_of_lt h1)]
  by_cases hs : Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s i) ^ 2) = 0
  · rw [hs]; simp
  · field_simp [hsqrt, hs]

/-- Discounted FTRL internal loss `v_s = β₁^{-s} g_s`. -/
noncomputable def discountedFtrlLoss (β₁ : ℝ) (g : ℕ → ℝ) (s : ℕ) : ℝ :=
  (β₁⁻¹) ^ s * g s

theorem discountedFtrlLoss_def :
    discountedFtrlLoss = fun β₁ g s ↦ (β₁⁻¹) ^ s * g s := by rfl

@[simp, grind =]
theorem discountedFtrlLoss_apply (β₁ : ℝ) (g : ℕ → ℝ) (s : ℕ) :
    discountedFtrlLoss β₁ g s = (β₁⁻¹) ^ s * g s := by rfl

/-- Discounted FTRL effective step size
`η_t = α_t (β₁ / β₂)^t / √(∑_{s = 1}^t (β₂^{-s} g_s)^2)`. -/
noncomputable def discountedFtrlStep (α : ℕ → ℝ) (β₁ β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  α t * (β₁ / β₂) ^ t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2)

theorem discountedFtrlStep_def :
    discountedFtrlStep = fun α β₁ β₂ g t ↦
      α t * (β₁ / β₂) ^ t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2) := by rfl

theorem discountedFtrlStep_eq (α : ℕ → ℝ) (β₁ β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    discountedFtrlStep α β₁ β₂ g t =
      α t * (β₁ / β₂) ^ t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2) := by rfl

/-- **Adam is discounted-FTRL in disguise (1D closed-form equivalence)**: for discounting factors
`β₁, β₂ ∈ (0, 1]` and any learning-rate schedule `α`, running 1D quadratic FTRL with rescaled
losses `v_s = β₁^{-s} g_s` and step size `η_t` from `discountedFtrlStep` yields `adamScaled1D`. -/
theorem prop_adam_1d (α : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 < β₁) (_hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (_hβ₂1 : β₂ ≤ 1)
    (g : ℕ → ℝ) (t : ℕ) :
    ftrlUpdate (discountedFtrlStep α β₁ β₂ g) (discountedFtrlLoss β₁ g) t =
      adamScaled1D α β₁ β₂ g t := by
  have h1 : β₁ ≠ 0 := ne_of_gt hβ₁0
  have h2 : β₂ ≠ 0 := ne_of_gt hβ₂0
  have hpow2 : 0 < β₂ ^ t := pow_pos hβ₂0 t
  have hnum : β₁ ^ t * ∑ s ∈ Finset.Icc 1 t, (β₁⁻¹) ^ s * g s =
      ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * g s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
    have ht : t = (t - s) + s := (Nat.sub_add_cancel hs_le).symm
    have hsplit : β₁ ^ t * (β₁⁻¹) ^ s = β₁ ^ (t - s) := by
      conv_lhs => rw [ht]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ h1, one_pow, mul_one]
    rw [← mul_assoc, hsplit]
  have hden : ∑ s ∈ Finset.Icc 1 t, (β₂ ^ (t - s) * g s) ^ 2 =
      (β₂ ^ t) ^ 2 * ∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
    have ht : t = (t - s) + s := (Nat.sub_add_cancel hs_le).symm
    have hsplit : β₂ ^ t * (β₂⁻¹) ^ s = β₂ ^ (t - s) := by
      conv_lhs => rw [ht]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ h2, one_pow, mul_one]
    calc
      (β₂ ^ (t - s) * g s) ^ 2 = (β₂ ^ t * (β₂⁻¹) ^ s * g s) ^ 2 := by rw [hsplit]
      _ = (β₂ ^ t) ^ 2 * ((β₂⁻¹) ^ s * g s) ^ 2 := by ring
  rw [ftrlUpdate_eq, discountedFtrlStep, adamScaled1D, hden,
    Real.sqrt_mul (sq_nonneg (β₂ ^ t)), Real.sqrt_sq (le_of_lt hpow2), div_pow]
  simp only [discountedFtrlLoss]
  have hp2 : β₂ ^ t ≠ 0 := ne_of_gt hpow2
  by_cases hs : Real.sqrt (∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2) = 0
  · rw [hs]; simp
  · rw [← hnum]
    field_simp [hp2, hs]

/-- **Adam is discounted-FTRL in disguise (1D argmin characterization)**: when `α_t > 0`,
`β₁, β₂ ∈ (0, 1]`, and at least one gradient `g_s` (`1 ≤ s ≤ t`) is nonzero, `adamScaled1D` is the
unique global minimizer of the discounted quadratic FTRL objective on `ℝ`. -/
theorem prop_adam_minimizer {α : ℕ → ℝ} {β₁ β₂ : ℝ} {g : ℕ → ℝ} {t : ℕ}
    (hα : 0 < α t) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (hg : ∃ s ∈ Finset.Icc 1 t, g s ≠ 0) (x : ℝ) :
    IsMinOn (ftrlObj (discountedFtrlStep α β₁ β₂ g t) (discountedFtrlLoss β₁ g) t) Set.univ x ↔
      x = adamScaled1D α β₁ β₂ g t := by
  rcases hg with ⟨s₀, hs₀, hgs₀⟩
  have hterm_pos : 0 < ((β₂⁻¹) ^ s₀ * g s₀) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero s₀ (inv_ne_zero (ne_of_gt hβ₂0))) hgs₀)
  have hle : ((β₂⁻¹) ^ s₀ * g s₀) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ ((β₂⁻¹) ^ s * g s) ^ 2) (fun s _ ↦ sq_nonneg _) hs₀
  have hsum_pos : 0 < ∑ s ∈ Finset.Icc 1 t, ((β₂⁻¹) ^ s * g s) ^ 2 :=
    lt_of_lt_of_le hterm_pos hle
  have hη_pos : 0 < discountedFtrlStep α β₁ β₂ g t := by
    rw [discountedFtrlStep]
    have hdiv : 0 < β₁ / β₂ := div_pos hβ₁0 hβ₂0
    exact div_pos (mul_pos hα (pow_pos hdiv t)) (Real.sqrt_pos.mpr hsum_pos)
  rw [ftrlUpdate_isMinOn_univ_iff (discountedFtrlLoss β₁ g) hη_pos x,
    prop_adam_1d α hβ₁0 hβ₁1 hβ₂0 hβ₂1 g t]

/-- **Adam is discounted-FTRL in disguise (coordinate-wise OLU recovery)**: applying discounted
1D quadratic FTRL independently across coordinates `i : Fin d` recovers `adamUpdate`. -/
theorem prop_adam_olu {d : ℕ} (α : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (WithLp.toLp 2 fun i ↦
      ftrlUpdate (discountedFtrlStep α β₁ β₂ (fun s ↦ g s i))
        (discountedFtrlLoss β₁ (fun s ↦ g s i)) t) =
      adamUpdate α β₁ β₂ g t := by
  ext i
  exact prop_adam_1d α hβ₁0 hβ₁1 hβ₂0 hβ₂1 (fun s ↦ g s i) t

/-- Causal `OnlineLearner` packaged from coordinate-wise discounted FTRL. -/
noncomputable def discountedFtrlOnlineLearner {d : ℕ} (α : ℕ → ℝ) (β₁ β₂ : ℝ) :
    OnlineLearner d :=
  fun t hist ↦
    let gSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ if hs : 1 ≤ s ∧ s ≤ t then hist ⟨s - 1, by omega⟩ else 0
    WithLp.toLp 2 fun i ↦
      ftrlUpdate (discountedFtrlStep α β₁ β₂ (fun s ↦ gSeq s i))
        (discountedFtrlLoss β₁ (fun s ↦ gSeq s i)) t

/-- Causal `OnlineLearner` packaged from `adamUpdate`. -/
noncomputable def adamOnlineLearner {d : ℕ} (α : ℕ → ℝ) (β₁ β₂ : ℝ) :
    OnlineLearner d :=
  fun t hist ↦
    let gSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ if hs : 1 ≤ s ∧ s ≤ t then hist ⟨s - 1, by omega⟩ else 0
    adamUpdate α β₁ β₂ gSeq t

/-- Running `oluUpdate` with `discountedFtrlOnlineLearner` produces the exact `adamUpdate` on the
collected gradient trajectory `oluGrad` at every step `t`. -/
theorem prop_adam_olu_trajectory {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    oluUpdate gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z t =
      adamUpdate α β₁ β₂
        (oluGrad gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z) t := by
  rw [oluUpdate_eq_learner_oluGrad]
  dsimp [discountedFtrlOnlineLearner]
  rw [prop_adam_olu α hβ₁0 hβ₁1 hβ₂0 hβ₂1]
  ext i
  simp only [adamUpdate_apply, adamScaled1D_eq]
  have h1 : (∑ k ∈ Finset.Icc 1 t,
      β₁ ^ (t - k) *
        (if 1 ≤ k ∧ k ≤ t then
          oluGrad gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z (k - 1 + 1)
        else 0) i) =
      ∑ k ∈ Finset.Icc 1 t,
        β₁ ^ (t - k) * oluGrad gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z k i := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    simp [hk1, hk2, Nat.sub_add_cancel hk1]
  have h2 : (∑ k ∈ Finset.Icc 1 t,
      (β₂ ^ (t - k) *
        (if 1 ≤ k ∧ k ≤ t then
          oluGrad gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z (k - 1 + 1)
        else 0) i) ^ 2) =
      ∑ k ∈ Finset.Icc 1 t,
        (β₂ ^ (t - k) *
          oluGrad gradOracle (discountedFtrlOnlineLearner α β₁ β₂) w₀ s z k i) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    simp [hk1, hk2, Nat.sub_add_cancel hk1]
  rw [h1, h2]

/-! ### Non-momentum baseline online learners (SGD and AdaGrad) -/

/-- Generic coordinate-wise non-momentum online learner `Δ_t[i] = -α_t[i] v_t[i]` for `t ≥ 1`
(initialized at `Δ_0 = 0`). -/
noncomputable def noMomentumUpdate {d : ℕ} (αVec : ℕ → Fin d → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else WithLp.toLp 2 fun i ↦ -αVec t i * v t i

theorem noMomentumUpdate_def {d : ℕ} :
    noMomentumUpdate (d := d) = fun αVec v t ↦
      if t = 0 then 0 else WithLp.toLp 2 fun i ↦ -αVec t i * v t i := by rfl

theorem noMomentumUpdate_eq {d : ℕ} (αVec : ℕ → Fin d → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    noMomentumUpdate αVec v t =
      if t = 0 then 0 else WithLp.toLp 2 fun i ↦ -αVec t i * v t i := by rfl

@[simp, grind =]
theorem noMomentumUpdate_zero {d : ℕ} (αVec : ℕ → Fin d → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    noMomentumUpdate αVec v 0 = 0 := by
  simp [noMomentumUpdate]

@[simp, grind =]
theorem noMomentumUpdate_succ_apply {d : ℕ} (αVec : ℕ → Fin d → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    noMomentumUpdate αVec v (t + 1) i = -αVec (t + 1) i * v (t + 1) i := by
  simp [noMomentumUpdate]

/-- Coordinate-independent SGD online learner `Δ_t[i] = -α_t v_t[i]` (`t ≥ 1`, `Δ_0 = 0`). -/
noncomputable def sgdUpdate {d : ℕ} (α : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  noMomentumUpdate (fun k _ ↦ α k) v t

theorem sgdUpdate_def {d : ℕ} :
    sgdUpdate (d := d) = fun α v t ↦ noMomentumUpdate (fun k _ ↦ α k) v t := by rfl

theorem sgdUpdate_eq_noMomentumUpdate {d : ℕ} (α : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    sgdUpdate α v t = noMomentumUpdate (fun k _ ↦ α k) v t := by rfl

/-- Variance-preconditioned AdaGrad non-momentum online learner
`Δ_t[i] = -(α_t / √(∑_{s = 1}^t v_s[i]^2)) v_t[i]` (`t ≥ 1`, `Δ_0 = 0`). -/
noncomputable def adagradUpdate {d : ℕ} (α : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  noMomentumUpdate
    (fun k i ↦ α k / Real.sqrt (∑ s ∈ Finset.Icc 1 k, (v s i) ^ 2)) v t

theorem adagradUpdate_def {d : ℕ} :
    adagradUpdate (d := d) = fun α v t ↦
      noMomentumUpdate
        (fun k i ↦ α k / Real.sqrt (∑ s ∈ Finset.Icc 1 k, (v s i) ^ 2)) v t := by rfl

theorem adagradUpdate_eq_noMomentumUpdate {d : ℕ} (α : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adagradUpdate α v t =
      noMomentumUpdate
        (fun k i ↦ α k / Real.sqrt (∑ s ∈ Finset.Icc 1 k, (v s i) ^ 2)) v t := by rfl

end Papers.arxiv_2402_01567
