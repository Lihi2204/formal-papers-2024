module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.FiniteStateRates
public import Papers.arxiv_2408_14949.HolderRates
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Effort Allocation to Tasks (Sections 2.1 & 5.1, Proposition 5)

Formalizes the CES task-allocation model from Sections 2.1 and 5.1 and Proposition 5
(`\label{lo}`) of Martin W. Cripps, *"The Asymptotic Cost of Complexity"* (`arXiv:2408.14949v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.cesOutput`, `Papers.arxiv_2408_14949.cesCapacityConst`,
  `Papers.arxiv_2408_14949.productivityToDensity`,
  `Papers.arxiv_2408_14949.cesPayoff`, `Papers.arxiv_2408_14949.expectedCesPayoff`,
  `Papers.arxiv_2408_14949.minimaxCesPayoff`,
  `Papers.arxiv_2408_14949.cesOutput_eq_cesCapacityConst_mul_cesPayoff`,
  `Papers.arxiv_2408_14949.cesPayoff_self`, `Papers.arxiv_2408_14949.cesPayoff_le_one`,
  `Papers.arxiv_2408_14949.cesPayoff_nonneg`: CES production aggregation, normalized payoff,
  and Rényi-divergence reduction.
* `Papers.arxiv_2408_14949.proposition_5_lower`,
  `Papers.arxiv_2408_14949.proposition_5_upper`,
  `Papers.arxiv_2408_14949.proposition_5`: Proposition 5 (`\label{lo}`) upper and lower
  maximin CES regret rates on Hölder density classes.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 2.1 (lines 166–185) & Section 5.1 (lines 646–701, Appendix A.6 lines 1285–1396):
  `cesOutput`, `cesCapacityConst`, `productivityToDensity`, `cesPayoff`, `expectedCesPayoff`,
  `minimaxCesPayoff`, `cesOutput_eq_cesCapacityConst_mul_cesPayoff`, `cesPayoff_le_one`,
  `proposition_5_lower`, `proposition_5_upper`, `proposition_5`.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### Effort Allocation to Tasks (Sections 2.1 & 5.1, Proposition 5) -/

section TaskAllocation

/-- CES output `[∫_{[0,1]} (e(x) φ(x))^((σ - 1) / σ) dν]^(σ / (σ - 1))` for effort allocation `e`
and worker productivity `φ` on `[0, 1]` with elasticity of substitution `σ`. -/
@[expose] noncomputable def cesOutput (σ : ℝ) (e φ : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ :=
  (∫ x : Set.Icc (0 : ℝ) 1, (e x * φ x) ^ ((σ - 1) / σ) ∂(intervalLebesgue 0 1)) ^
    (σ / (σ - 1))

theorem cesOutput_def (σ : ℝ) (e φ : Set.Icc (0 : ℝ) 1 → ℝ) :
    cesOutput σ e φ =
      (∫ x : Set.Icc (0 : ℝ) 1, (e x * φ x) ^ ((σ - 1) / σ) ∂(intervalLebesgue 0 1)) ^
        (σ / (σ - 1)) := rfl

/-- Normalization capacity constant `C(φ) = (∫ φ^(σ - 1) dν)^(1 / (σ - 1))` from Section 5.1. -/
@[expose] noncomputable def cesCapacityConst (σ : ℝ) (φ : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ :=
  (∫ x : Set.Icc (0 : ℝ) 1, (φ x) ^ (σ - 1) ∂(intervalLebesgue 0 1)) ^ (1 / (σ - 1))

theorem cesCapacityConst_def (σ : ℝ) (φ : Set.Icc (0 : ℝ) 1 → ℝ) :
    cesCapacityConst σ φ =
      (∫ x : Set.Icc (0 : ℝ) 1, (φ x) ^ (σ - 1) ∂(intervalLebesgue 0 1)) ^ (1 / (σ - 1)) := rfl

/-- Productivity-normalized density `f_φ(x) = φ(x)^(σ - 1) / ∫ φ^(σ - 1) dν` from line 655. -/
@[expose] noncomputable def productivityToDensity {M σ : ℝ} (φ : Set.Icc (0 : ℝ) 1 → ℝ)
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_int : Integrable (fun x ↦ φ x ^ (σ - 1)) (intervalLebesgue 0 1))
    (hlo : ∀ x, M⁻¹ ≤ φ x ^ (σ - 1) / ∫ y, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1))
    (hhi : ∀ x, φ x ^ (σ - 1) / ∫ y, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1) ≤ M) :
    BoundedDensity 0 1 M where
  toFun := fun x ↦ φ x ^ (σ - 1) / ∫ y, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1)
  measurable_toFun := (hφ_meas.pow_const _).div_const _
  lower_bound := hlo
  upper_bound := hhi
  integral_eq_one := by
    have hint_pos : 0 < ∫ y : Set.Icc (0 : ℝ) 1, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1) := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (hφ_pos y) _).le) hφ_int).mpr ?_
      have hsupp : Function.support (fun y ↦ φ y ^ (σ - 1)) = Set.univ := by
        ext y; simp [(Real.rpow_pos_of_pos (hφ_pos y) (σ - 1)).ne']
      rw [hsupp, intervalLebesgue_univ]; norm_num
    rw [integral_div, div_self hint_pos.ne']

/-- Normalized manager CES payoff `(∫ e(x)^(1 - β) f(x)^β dν)^(1 / (1 - β))` between effort
density `e` and true worker ability density `f` (with `β = 1 / σ`). -/
@[expose] noncomputable def cesPayoff {M : ℝ} (β : ℝ) (e f : BoundedDensity 0 1 M) : ℝ :=
  (∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) ^ (1 / (1 - β))

theorem cesPayoff_def {M : ℝ} (β : ℝ) (e f : BoundedDensity 0 1 M) :
    cesPayoff β e f =
      (∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) ^
        (1 / (1 - β)) := rfl

/-- Expected normalized CES payoff `E_f[cesPayoff β (e_t(X^t)) f]` under `t` i.i.d. observations
from `f`. -/
@[expose] noncomputable def expectedCesPayoff {M : ℝ} (β : ℝ) (f : BoundedDensity 0 1 M) (t : ℕ)
    (e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M) : ℝ :=
  ∫ xs : Fin t → Set.Icc (0 : ℝ) 1, cesPayoff β (e_t xs) f ∂(f.iidMeasure t)

theorem expectedCesPayoff_def {M : ℝ} (β : ℝ) (f : BoundedDensity 0 1 M) (t : ℕ)
    (e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M) :
    expectedCesPayoff β f t e_t =
      ∫ xs : Fin t → Set.Icc (0 : ℝ) 1, cesPayoff β (e_t xs) f ∂(f.iidMeasure t) := rfl

/-- Maximin expected normalized CES payoff `sup_{e_t} inf_{f ∈ P} E_f[cesPayoff β (e_t(X^t)) f]`
over `P`-valued measurable estimators `e_t`. -/
@[expose] noncomputable def minimaxCesPayoff {M : ℝ} (β : ℝ) (P : Set (BoundedDensity 0 1 M))
    (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
    Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
      r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)}

theorem minimaxCesPayoff_def {M : ℝ} (β : ℝ) (P : Set (BoundedDensity 0 1 M)) (t : ℕ) :
    minimaxCesPayoff β P t =
      sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
          r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)} := rfl

private lemma rpow_sub_mul_rpow_bounds {M : ℝ} (e f : BoundedDensity 0 1 M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : Set.Icc (0 : ℝ) 1) :
    M⁻¹ ≤ e x ^ (1 - β) * f x ^ β ∧ e x ^ (1 - β) * f x ^ β ≤ M := by
  have hM : 0 < M := e.pos_M zero_lt_one
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hadd : (1 - β) + β = 1 := sub_add_cancel 1 β
  constructor
  · calc M⁻¹ = (M⁻¹) ^ ((1 - β) + β) := by rw [hadd, Real.rpow_one]
      _ = (M⁻¹) ^ (1 - β) * (M⁻¹) ^ β := Real.rpow_add hMinv (1 - β) β
      _ ≤ e x ^ (1 - β) * f x ^ β :=
        mul_le_mul (Real.rpow_le_rpow hMinv.le (e.lower_bound_coe x) h1β)
          (Real.rpow_le_rpow hMinv.le (f.lower_bound_coe x) hβ0)
          (Real.rpow_nonneg hMinv.le _) (Real.rpow_nonneg (e.nonneg zero_lt_one x) _)
  · calc e x ^ (1 - β) * f x ^ β ≤ M ^ (1 - β) * M ^ β :=
        mul_le_mul (Real.rpow_le_rpow (e.nonneg zero_lt_one x) (e.upper_bound_coe x) h1β)
          (Real.rpow_le_rpow (f.nonneg zero_lt_one x) (f.upper_bound_coe x) hβ0)
          (Real.rpow_nonneg (f.nonneg zero_lt_one x) _) (Real.rpow_nonneg hM.le _)
      _ = M ^ ((1 - β) + β) := (Real.rpow_add hM (1 - β) β).symm
      _ = M := by rw [hadd, Real.rpow_one]

private lemma integrable_ces_integrand {M : ℝ} (e f : BoundedDensity 0 1 M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ (1 - β) * f x ^ β) (intervalLebesgue 0 1) := by
  have hM : 0 < M := e.pos_M zero_lt_one
  refine (integrable_const M).mono'
    ((e.measurable_toFun.pow_const _).mul (f.measurable_toFun.pow_const _)).aestronglyMeasurable ?_
  filter_upwards with x
  have hbd := rpow_sub_mul_rpow_bounds e f hβ0 hβ1 x
  rw [Real.norm_of_nonneg ((inv_pos.mpr hM).le.trans hbd.1)]
  exact hbd.2

private lemma cesIntegral_eq_hellingerIntegral {M : ℝ} (e f : BoundedDensity 0 1 M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ENNReal.ofReal (∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) =
      InformationTheory.hellingerIntegral (1 - β) e.toMeasure f.toMeasure := by
  have h1β₀ : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β₁ : 1 - β < 1 := sub_lt_self 1 hβ0
  let ν₀ := intervalLebesgue 0 1
  have hf_ac : f.toMeasure ≪ ν₀ := withDensity_absolutelyContinuous _ _
  rw [InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := ν₀) hf_ac h1β₀ h1β₁,
    sub_sub_cancel,
    ofReal_integral_eq_lintegral_ofReal (integrable_ces_integrand e f hβ0.le hβ1.le)
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (e.nonneg zero_lt_one x) _)
        (Real.rpow_nonneg (f.nonneg zero_lt_one x) _))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ ν₀ e.measurable_toFun.ennreal_ofReal.aemeasurable,
    Measure.rnDeriv_withDensity₀ ν₀ f.measurable_toFun.ennreal_ofReal.aemeasurable] with x hex hfx
  change ENNReal.ofReal (e x ^ (1 - β) * f x ^ β) =
    (ν₀.withDensity fun y ↦ ENNReal.ofReal (e.toFun y)).rnDeriv ν₀ x ^ (1 - β) *
      (ν₀.withDensity fun y ↦ ENNReal.ofReal (f.toFun y)).rnDeriv ν₀ x ^ β
  rw [hex, hfx, BoundedDensity.toFun_eq_coe, BoundedDensity.toFun_eq_coe,
    ENNReal.ofReal_mul (Real.rpow_nonneg (e.nonneg zero_lt_one x) _),
    ENNReal.ofReal_rpow_of_nonneg (e.nonneg zero_lt_one x) h1β₀.le,
    ENNReal.ofReal_rpow_of_nonneg (f.nonneg zero_lt_one x) hβ0.le]

/-- Equivalence between the raw CES output `cesOutput σ e φ` and `cesCapacityConst σ φ *
cesPayoff (1 / σ) e f_φ` from lines 655–665. -/
theorem cesOutput_eq_cesCapacityConst_mul_cesPayoff {M σ : ℝ} (hσ1 : 1 < σ)
    (e : BoundedDensity 0 1 M) (φ : Set.Icc (0 : ℝ) 1 → ℝ)
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_int : Integrable (fun x ↦ φ x ^ (σ - 1)) (intervalLebesgue 0 1))
    (hlo : ∀ x, M⁻¹ ≤ φ x ^ (σ - 1) / ∫ y, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1))
    (hhi : ∀ x, φ x ^ (σ - 1) / ∫ y, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1) ≤ M) :
    cesOutput σ e φ =
      cesCapacityConst σ φ *
        cesPayoff (1 / σ) e (productivityToDensity φ hφ_meas hφ_pos hφ_int hlo hhi) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hsub : 0 < σ - 1 := sub_pos.mpr hσ1
  let f := productivityToDensity φ hφ_meas hφ_pos hφ_int hlo hhi
  let Z : ℝ := ∫ y : Set.Icc (0 : ℝ) 1, φ y ^ (σ - 1) ∂(intervalLebesgue 0 1)
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (hφ_pos y) _).le) hφ_int).mpr ?_
    have hsupp : Function.support (fun y ↦ φ y ^ (σ - 1)) = Set.univ := by
      ext y; simp [(Real.rpow_pos_of_pos (hφ_pos y) (σ - 1)).ne']
    rw [hsupp, intervalLebesgue_univ]; norm_num
  have hpt : ∀ x : Set.Icc (0 : ℝ) 1,
      (e x * φ x) ^ ((σ - 1) / σ) = Z ^ (1 / σ) * (e x ^ (1 - 1 / σ) * f x ^ (1 / σ)) := by
    intro x
    have hex : 0 < e x := e.pos zero_lt_one x
    have hφx : 0 < φ x := hφ_pos x
    have hfx_eq : f x = φ x ^ (σ - 1) / Z := rfl
    rw [Real.mul_rpow hex.le hφx.le, hfx_eq,
      Real.div_rpow (Real.rpow_pos_of_pos hφx _).le hZ_pos.le,
      ← Real.rpow_mul hφx.le]
    have hexp1 : (σ - 1) / σ = 1 - 1 / σ := by field_simp [hσ0.ne']
    have hexp2 : (σ - 1) * (1 / σ) = (σ - 1) / σ := by ring
    rw [hexp1, hexp2]
    field_simp [(Real.rpow_pos_of_pos hZ_pos (1 / σ)).ne']
  have hint_eq :
      ∫ x : Set.Icc (0 : ℝ) 1, (e x * φ x) ^ ((σ - 1) / σ) ∂(intervalLebesgue 0 1) =
        Z ^ (1 / σ) *
          ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - 1 / σ) * f x ^ (1 / σ) ∂(intervalLebesgue 0 1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hint_ces_nn :
      0 ≤ ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - 1 / σ) * f x ^ (1 / σ) ∂(intervalLebesgue 0 1) :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (e.nonneg zero_lt_one x) _)
      (Real.rpow_nonneg (f.nonneg zero_lt_one x) _)
  have hexp_inv : σ / (σ - 1) = 1 / (1 - 1 / σ) := by field_simp [hσ0.ne', hsub.ne']
  rw [cesOutput_def, hint_eq, Real.mul_rpow (Real.rpow_pos_of_pos hZ_pos _).le hint_ces_nn,
    ← Real.rpow_mul hZ_pos.le,
    show (1 / σ) * (σ / (σ - 1)) = 1 / (σ - 1) by field_simp [hσ0.ne', hsub.ne'],
    hexp_inv, ← cesCapacityConst_def, ← cesPayoff_def]

/-- Self-allocation achieves full normalized payoff `cesPayoff β f f = 1`. -/
@[simp]
theorem cesPayoff_self {M : ℝ} (β : ℝ) (f : BoundedDensity 0 1 M) :
    cesPayoff β f f = 1 := by
  rw [cesPayoff_def]
  have hpt : ∀ x : Set.Icc (0 : ℝ) 1, f x ^ (1 - β) * f x ^ β = f x := fun x ↦ by
    rw [← Real.rpow_add (f.pos zero_lt_one x), sub_add_cancel, Real.rpow_one]
  simp_rw [hpt, f.integral_eq_one_coe, Real.one_rpow]

private lemma cesIntegral_le_one {M : ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (e f : BoundedDensity 0 1 M) :
    ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1) ≤ 1 := by
  have h_enn :
      ENNReal.ofReal (∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) ≤
        1 := by
    rw [cesIntegral_eq_hellingerIntegral e f hβ0 hβ1]
    exact InformationTheory.hellingerIntegral_le_one (by linarith)
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h_enn

/-- For `β ∈ (0, 1)`, `cesPayoff β e f ≤ 1` for all densities `e, f`. -/
theorem cesPayoff_le_one {M : ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (e f : BoundedDensity 0 1 M) : cesPayoff β e f ≤ 1 := by
  have hint_nn :
      0 ≤ ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1) :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (e.nonneg zero_lt_one x) _)
      (Real.rpow_nonneg (f.nonneg zero_lt_one x) _)
  rw [cesPayoff_def]
  exact Real.rpow_le_one hint_nn (cesIntegral_le_one hβ0 hβ1 e f)
    (div_nonneg zero_le_one (sub_pos.mpr hβ1).le)

private lemma cesIntegral_pos {M : ℝ} (e f : BoundedDensity 0 1 M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 < ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1) := by
  have hM : 0 < M := e.pos_M zero_lt_one
  calc (0 : ℝ) < M⁻¹ := inv_pos.mpr hM
    _ = ∫ _ : Set.Icc (0 : ℝ) 1, M⁻¹ ∂(intervalLebesgue 0 1) := by simp
    _ ≤ ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1) :=
        integral_mono (integrable_const _) (integrable_ces_integrand e f hβ0 hβ1)
          fun x ↦ (rpow_sub_mul_rpow_bounds e f hβ0 hβ1 x).1

/-- Nonnegativity of `cesPayoff`. -/
theorem cesPayoff_nonneg {M : ℝ} (e f : BoundedDensity 0 1 M) (β : ℝ) : 0 ≤ cesPayoff β e f := by
  rw [cesPayoff_def]
  exact Real.rpow_nonneg (integral_nonneg fun x ↦ mul_nonneg
    (Real.rpow_nonneg (e.nonneg zero_lt_one x) _)
    (Real.rpow_nonneg (f.nonneg zero_lt_one x) _)) _

private lemma rpow_abs_sub_le_lipschitz {a b p : ℝ} (ha : 0 < a) (hp : 0 < p) (hab : a ≤ b) :
    |a ^ p - b ^ p| ≤ p * max (a ^ (p - 1)) (b ^ (p - 1)) * |a - b| := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hderiv : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) (Set.Icc a b) t := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).hasDerivWithinAt
    have hbd : ∀ t ∈ Set.Icc a b,
        ‖p * t ^ (p - 1)‖ ≤ p * max (a ^ (p - 1)) (b ^ (p - 1)) := fun t ht ↦ by
      have ht_pos : 0 < t := ha.trans_le ht.1
      rw [Real.norm_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le _))]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      rcases le_total 0 (p - 1) with hp1 | hp1
      · exact (Real.rpow_le_rpow ht_pos.le ht.2 hp1).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha ht.1 hp1).trans (le_max_left _ _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd (convex_Icc a b) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    simpa only [abs_sub_comm] using hmvt

private lemma rpow_sub_one_le_max_endpoints {a₀ b₀ p t : ℝ} (ha₀ : 0 < a₀)
    (ht_lo : a₀ ≤ t) (ht_hi : t ≤ b₀) :
    t ^ (p - 1) ≤ max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) := by
  rcases le_total 0 (p - 1) with hp1 | hp1
  · exact (Real.rpow_le_rpow (ha₀.trans_le ht_lo).le ht_hi hp1).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha₀ ht_lo hp1).trans (le_max_left _ _)

private lemma continuous_cesIntegral {M : ℝ} (f : BoundedDensity 0 1 M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Continuous (fun e : BoundedDensity 0 1 M ↦
      ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) := by
  have hM : 0 < M := f.pos_M zero_lt_one
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let p : ℝ := 2 * (1 - β)
  have hp : 0 < p := by positivity
  let a₀ : ℝ := Real.sqrt M⁻¹
  let b₀ : ℝ := Real.sqrt M
  have ha₀ : 0 < a₀ := Real.sqrt_pos.mpr (inv_pos.mpr hM)
  have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr hM
  let K : ℝ := p * max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) * M ^ β
  have hK : 0 ≤ K := by positivity
  refine continuous_iff_continuousAt.mpr fun e₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun e he ↦ ?_⟩
  rw [Real.dist_eq]
  have hpt_le : ∀ x : Set.Icc (0 : ℝ) 1,
      |e x ^ (1 - β) * f x ^ β - e₀ x ^ (1 - β) * f x ^ β| ≤
        (p * max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) * M ^ β) *
          |Real.sqrt (e x) - Real.sqrt (e₀ x)| := fun x ↦ by
    have hsq_e : e x ^ (1 - β) = (Real.sqrt (e x)) ^ p := by
      dsimp [p]
      rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (e.nonneg zero_lt_one x)]
    have hsq_e0 : e₀ x ^ (1 - β) = (Real.sqrt (e₀ x)) ^ p := by
      dsimp [p]
      rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (e₀.nonneg zero_lt_one x)]
    have ha_e : a₀ ≤ Real.sqrt (e x) := Real.sqrt_le_sqrt (e.lower_bound_coe x)
    have hb_e : Real.sqrt (e x) ≤ b₀ := Real.sqrt_le_sqrt (e.upper_bound_coe x)
    have ha_e0 : a₀ ≤ Real.sqrt (e₀ x) := Real.sqrt_le_sqrt (e₀.lower_bound_coe x)
    have hb_e0 : Real.sqrt (e₀ x) ≤ b₀ := Real.sqrt_le_sqrt (e₀.upper_bound_coe x)
    have hmax_bd : ∀ t₁ t₂ : ℝ, a₀ ≤ t₁ → t₁ ≤ b₀ → a₀ ≤ t₂ → t₂ ≤ b₀ →
        max (t₁ ^ (p - 1)) (t₂ ^ (p - 1)) ≤ max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) :=
      fun t₁ t₂ h1l h1r h2l h2r ↦ max_le
        (rpow_sub_one_le_max_endpoints ha₀ h1l h1r)
        (rpow_sub_one_le_max_endpoints ha₀ h2l h2r)
    have hlip : |(Real.sqrt (e x)) ^ p - (Real.sqrt (e₀ x)) ^ p| ≤
        p * max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) * |Real.sqrt (e x) - Real.sqrt (e₀ x)| := by
      rcases le_total (Real.sqrt (e x)) (Real.sqrt (e₀ x)) with hle | hle
      · have h1 := rpow_abs_sub_le_lipschitz (ha₀.trans_le ha_e) hp hle
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmax_bd _ _ ha_e hb_e ha_e0 hb_e0) hp.le) (abs_nonneg _))
      · have h1 := rpow_abs_sub_le_lipschitz (ha₀.trans_le ha_e0) hp hle
        rw [abs_sub_comm, abs_sub_comm (Real.sqrt (e₀ x))] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmax_bd _ _ ha_e0 hb_e0 ha_e hb_e) hp.le) (abs_nonneg _))
    rw [hsq_e, hsq_e0, ← sub_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (f.nonneg zero_lt_one x) _)]
    calc |(Real.sqrt (e x)) ^ p - (Real.sqrt (e₀ x)) ^ p| * f x ^ β
        ≤ (p * max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) * |Real.sqrt (e x) - Real.sqrt (e₀ x)|) *
            M ^ β :=
          mul_le_mul hlip (Real.rpow_le_rpow (f.nonneg zero_lt_one x) (f.upper_bound_coe x) hβ0.le)
            (Real.rpow_nonneg (f.nonneg zero_lt_one x) _) (by positivity)
      _ = (p * max (a₀ ^ (p - 1)) (b₀ ^ (p - 1)) * M ^ β) *
            |Real.sqrt (e x) - Real.sqrt (e₀ x)| := by ring
  have hmeas_d : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)|) :=
    continuous_abs.measurable.comp (e.measurable_toFun.sqrt.sub e₀.measurable_toFun.sqrt)
  have hint_d : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)|)
      (intervalLebesgue 0 1) :=
    (integrable_const (2 * b₀)).mono' hmeas_d.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      linarith [abs_sub (Real.sqrt (e x)) (Real.sqrt (e₀ x)),
        abs_of_nonneg (Real.sqrt_nonneg (e x)), abs_of_nonneg (Real.sqrt_nonneg (e₀ x)),
        Real.sqrt_le_sqrt (e.upper_bound_coe x), Real.sqrt_le_sqrt (e₀.upper_bound_coe x)])
  have hint_abs :
      ∫ x : Set.Icc (0 : ℝ) 1, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂(intervalLebesgue 0 1) ≤
        dist e e₀ := by
    let ν₀ := intervalLebesgue 0 1
    have hint_d2 :
        Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2) ν₀ :=
      (integrable_const ((2 * b₀) ^ 2)).mono' (hmeas_d.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          linarith [abs_sub (Real.sqrt (e x)) (Real.sqrt (e₀ x)),
            abs_of_nonneg (Real.sqrt_nonneg (e x)), abs_of_nonneg (Real.sqrt_nonneg (e₀ x)),
            Real.sqrt_le_sqrt (e.upper_bound_coe x), Real.sqrt_le_sqrt (e₀.upper_bound_coe x)])
    have hcs :
        (∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀) ^ 2 ≤
          ∫ x, (Real.sqrt (e x) - Real.sqrt (e₀ x)) ^ 2 ∂ν₀ := by
      have hnonneg : 0 ≤ ∫ x, (|Real.sqrt (e x) - Real.sqrt (e₀ x)| -
          ∫ y, |Real.sqrt (e y) - Real.sqrt (e₀ y)| ∂ν₀) ^ 2 ∂ν₀ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      set m := ∫ y, |Real.sqrt (e y) - Real.sqrt (e₀ y)| ∂ν₀
      have hexp :
          (fun x : Set.Icc (0 : ℝ) 1 ↦ (|Real.sqrt (e x) - Real.sqrt (e₀ x)| - m) ^ 2) =
            fun x ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2 -
              2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)| + m ^ 2 := by ext x; ring
      rw [hexp, integral_add (f := fun x ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2 -
            2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)|) (g := fun _ ↦ m ^ 2)
          (hint_d2.sub (hint_d.const_mul (2 * m))) (integrable_const (m ^ 2)),
        integral_sub (f := fun x ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2)
          (g := fun x ↦ 2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)|)
          hint_d2 (hint_d.const_mul (2 * m)),
        integral_const_mul, integral_const, smul_eq_mul] at hnonneg
      have huniv1 : ν₀.real Set.univ = 1 := by
        dsimp [ν₀]; rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num
      rw [huniv1, one_mul] at hnonneg
      simp_rw [sq_abs] at hnonneg
      nlinarith
    calc ∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀
        ≤ Real.sqrt ((∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀) ^ 2) :=
          Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (∫ x, (Real.sqrt (e x) - Real.sqrt (e₀ x)) ^ 2 ∂ν₀) :=
          Real.sqrt_le_sqrt hcs
      _ = dist e e₀ := rfl
  calc |(∫ x, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) -
        (∫ x, e₀ x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1))|
      = |∫ x, (e x ^ (1 - β) * f x ^ β - e₀ x ^ (1 - β) * f x ^ β) ∂(intervalLebesgue 0 1)| := by
          rw [← integral_sub (integrable_ces_integrand e f hβ0.le hβ1.le)
            (integrable_ces_integrand e₀ f hβ0.le hβ1.le)]
    _ ≤ ∫ x, |e x ^ (1 - β) * f x ^ β - e₀ x ^ (1 - β) * f x ^ β| ∂(intervalLebesgue 0 1) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x, K * |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂(intervalLebesgue 0 1) :=
          integral_mono ((integrable_ces_integrand e f hβ0.le hβ1.le).sub
            (integrable_ces_integrand e₀ f hβ0.le hβ1.le)).abs
            (hint_d.const_mul K) hpt_le
    _ = K * ∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂(intervalLebesgue 0 1) :=
          integral_const_mul _ _
    _ ≤ K * dist e e₀ := mul_le_mul_of_nonneg_left hint_abs hK
    _ ≤ (K + 1) * dist e e₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left he (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma integrable_cesPayoff_comp {M : ℝ} (β : ℝ) (f : BoundedDensity 0 1 M) {t : ℕ}
    (e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M) (he_meas : Measurable e_t)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Integrable (fun xs ↦ cesPayoff β (e_t xs) f) (f.iidMeasure t) := by
  have hmeas_ces : Measurable (fun e : BoundedDensity 0 1 M ↦ cesPayoff β e f) :=
    ((continuous_cesIntegral f hβ0 hβ1).rpow_const
      (fun _ ↦ Or.inr (div_nonneg zero_le_one (sub_pos.mpr hβ1).le))).measurable
  refine (integrable_const (1 : ℝ)).mono' (hmeas_ces.comp he_meas).aestronglyMeasurable ?_
  filter_upwards with xs
  rw [Real.norm_of_nonneg (cesPayoff_nonneg (e_t xs) f β)]
  exact cesPayoff_le_one hβ0 hβ1 (e_t xs) f

/-- Tangent lower bound `1 + p * (u - 1) ≤ u ^ p` for `u ≥ 0` and `p ≥ 1`. -/
theorem rpow_ge_tangent_one {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) :
    1 + p * (u - 1) ≤ u ^ p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hp0 : p ≠ 0 := by linarith
    rw [Real.zero_rpow hp0]
    linarith
  · have hdiff : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    rcases le_total 1 u with h1u | hu1
    · rcases eq_or_lt_of_le h1u with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ p)
          (fun s ↦ p * s ^ (p - 1)) hlt
          (ContinuousOn.rpow_const continuousOn_id
            fun s hs ↦ Or.inl (zero_lt_one.trans_le hs.1).ne')
          (fun s hs ↦ hdiff s (zero_lt_one.trans hs.1))
        have hslope : u ^ p - 1 = p * c ^ (p - 1) * (u - 1) := by
          rw [hmc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; simp
        have hc1 : 1 ≤ c ^ (p - 1) :=
          Real.one_le_rpow hc.1.le (sub_nonneg.mpr hp)
        have hpc : p ≤ p * c ^ (p - 1) := le_mul_of_one_le_right (by linarith) hc1
        nlinarith [sub_pos.mpr hlt]
    · rcases eq_or_lt_of_le hu1 with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ p)
          (fun s ↦ p * s ^ (p - 1)) hlt
          (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hu_pos.trans_le hs.1).ne')
          (fun s hs ↦ hdiff s (hu_pos.trans hs.1))
        have hslope : 1 - u ^ p = p * c ^ (p - 1) * (1 - u) := by
          rw [hmc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; simp
        have hc1 : c ^ (p - 1) ≤ 1 :=
          Real.rpow_le_one (hu_pos.le.trans hc.1.le) hc.2.le (sub_nonneg.mpr hp)
        have hpc : p * c ^ (p - 1) ≤ p := mul_le_of_le_one_right (by linarith) hc1
        nlinarith [sub_pos.mpr hlt]

private lemma cesPayoff_ge_one_sub_div_hellingerSq {M : ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (e f : BoundedDensity 0 1 M) :
    1 - (1 / (1 - β)) * hellingerSqDensity e f ≤ cesPayoff β e f := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hpt : ∀ x : Set.Icc (0 : ℝ) 1,
      Real.sqrt (e x * f x) ≤
        (1 / 2) * (e x ^ (1 - β) * f x ^ β + e x ^ β * f x ^ (1 - β)) := fun x ↦ by
    have he_nn := e.nonneg zero_lt_one x
    have hf_nn := f.nonneg zero_lt_one x
    set u := e x ^ (1 - β) * f x ^ β
    set v := e x ^ β * f x ^ (1 - β)
    have hu_nn : 0 ≤ u := mul_nonneg (Real.rpow_nonneg he_nn _) (Real.rpow_nonneg hf_nn _)
    have hv_nn : 0 ≤ v := mul_nonneg (Real.rpow_nonneg he_nn _) (Real.rpow_nonneg hf_nn _)
    have huv : u * v = e x * f x := by
      dsimp [u, v]
      calc e x ^ (1 - β) * f x ^ β * (e x ^ β * f x ^ (1 - β))
          = (e x ^ (1 - β) * e x ^ β) * (f x ^ β * f x ^ (1 - β)) := by ring
        _ = e x ^ ((1 - β) + β) * f x ^ (β + (1 - β)) := by
            rw [← Real.rpow_add (e.pos zero_lt_one x), ← Real.rpow_add (f.pos zero_lt_one x)]
        _ = e x * f x := by
            rw [sub_add_cancel, add_sub_cancel, Real.rpow_one, Real.rpow_one]
    have hsq : Real.sqrt (e x * f x) ^ 2 ≤ ((1 / 2) * (u + v)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg he_nn hf_nn), ← huv]
      nlinarith [sq_nonneg (u - v)]
    nlinarith [Real.sqrt_nonneg (e x * f x), add_nonneg hu_nn hv_nn]
  have hint_symm : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ β * f x ^ (1 - β))
      (intervalLebesgue 0 1) := by
    have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ β * f x ^ (1 - β)) =
        fun x ↦ f x ^ (1 - β) * e x ^ β := by ext x; exact mul_comm _ _
    rw [heq]
    exact integrable_ces_integrand f e hβ0.le hβ1.le
  have hint_sqrt :
      1 - hellingerSqDensity e f / 2 ≤
        (1 / 2) * ((∫ x, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) +
          (∫ x, e x ^ β * f x ^ (1 - β) ∂(intervalLebesgue 0 1))) := by
    have h1 := integral_mono (integrable_sqrt_mul_density zero_lt_one e f)
      (((integrable_ces_integrand e f hβ0.le hβ1.le).add hint_symm).const_mul (1 / 2)) hpt
    have hadd_int :
        ∫ x : Set.Icc (0 : ℝ) 1,
            (e x ^ (1 - β) * f x ^ β + e x ^ β * f x ^ (1 - β)) ∂(intervalLebesgue 0 1) =
          (∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)) +
            (∫ x : Set.Icc (0 : ℝ) 1, e x ^ β * f x ^ (1 - β) ∂(intervalLebesgue 0 1)) :=
      integral_add (integrable_ces_integrand e f hβ0.le hβ1.le) hint_symm
    rw [integral_const_mul] at h1
    change ∫ x : Set.Icc (0 : ℝ) 1, Real.sqrt (e x * f x) ∂(intervalLebesgue 0 1) ≤
      (1 / 2) * ∫ x : Set.Icc (0 : ℝ) 1,
        (e x ^ (1 - β) * f x ^ β + e x ^ β * f x ^ (1 - β)) ∂(intervalLebesgue 0 1) at h1
    rw [hadd_int] at h1
    have hsqrt_eq : ∫ x : Set.Icc (0 : ℝ) 1, Real.sqrt (e x * f x) ∂(intervalLebesgue 0 1) =
        1 - hellingerSqDensity e f / 2 := by
      rw [hellingerSqDensity_eq_two_sub zero_lt_one e f]; ring
    linarith
  have hsymm_le : ∫ x : Set.Icc (0 : ℝ) 1, e x ^ β * f x ^ (1 - β) ∂(intervalLebesgue 0 1) ≤ 1 := by
    have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ β * f x ^ (1 - β)) =
        fun x ↦ f x ^ (1 - β) * e x ^ β := by ext x; exact mul_comm _ _
    rw [heq]; exact cesIntegral_le_one hβ0 hβ1 f e
  set A := ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg
    (Real.rpow_nonneg (e.nonneg zero_lt_one x) _) (Real.rpow_nonneg (f.nonneg zero_lt_one x) _)
  have hA_ge : 1 - hellingerSqDensity e f ≤ A := by linarith
  have hp_ge : 1 ≤ 1 / (1 - β) := (one_le_div h1β).mpr (by linarith)
  have htan := rpow_ge_tangent_one hA_nn hp_ge
  rw [cesPayoff_def]
  calc 1 - (1 / (1 - β)) * hellingerSqDensity e f
      ≤ 1 + (1 / (1 - β)) * (A - 1) := by
        have : (1 / (1 - β)) * (-hellingerSqDensity e f) ≤ (1 / (1 - β)) * (A - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ ≤ A ^ (1 / (1 - β)) := htan

private lemma renyiDiv_ofReal_lt_one_eq_ofReal {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {H : ℝ} (hH_pos : 0 < H)
    (hHI : InformationTheory.hellingerIntegral γ μ ν = ENNReal.ofReal H) :
    InformationTheory.renyiDiv (ENNReal.ofReal γ) μ ν =
      ENNReal.ofReal ((1 - γ)⁻¹ * (-Real.log H)) := by
  have hlog : ENNReal.log (ENNReal.ofReal H) = (Real.log H : EReal) :=
    (ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr hH_pos).ne' ENNReal.ofReal_ne_top).trans
      (by rw [ENNReal.toReal_ofReal hH_pos.le])
  rw [InformationTheory.renyiDiv_ofReal hγ0 hγ1.ne, hHI, hlog,
    show (γ - 1)⁻¹ = -((1 - γ)⁻¹) by rw [← inv_neg, neg_sub],
    EReal.coe_neg, neg_mul, ← mul_neg, ← EReal.coe_neg, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]

private lemma hellingerIntegral_half_eq {M : ℝ} (p q : BoundedDensity 0 1 M) :
    InformationTheory.hellingerIntegral (1 / 2 : ℝ) p.toMeasure q.toMeasure =
      ENNReal.ofReal (1 - hellingerSqDensity p q / 2) := by
  have h1 := (cesIntegral_eq_hellingerIntegral p q (β := 1 / 2) (by norm_num) (by norm_num)).symm
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [hhalf] at h1
  rw [h1]
  congr 1
  rw [hellingerSqDensity_eq_two_sub zero_lt_one p q]
  have hcongr : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x ^ (1 / 2 : ℝ) * q x ^ (1 / 2 : ℝ)) =
      fun x ↦ Real.sqrt (p x * q x) := by
    ext x
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (p.nonneg zero_lt_one x)]
  rw [hcongr]; ring

private lemma cesPayoff_le_one_sub_half_hellingerSq {M : ℝ} {β : ℝ} (hβ3 : 1 / 3 ≤ β)
    (hβ1 : β < 1) (e f : BoundedDensity 0 1 M) :
    cesPayoff β e f ≤ 1 - (1 / 2) * hellingerSqDensity e f := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hβ0 : 0 < β := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β_lt1 : 1 - β < 1 := sub_lt_self 1 hβ0
  set A := ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - β) * f x ^ β ∂(intervalLebesgue 0 1)
  set B := 1 - hellingerSqDensity e f / 2
  have hA_pos : 0 < A := cesIntegral_pos e f hβ0.le hβ1.le
  have hA_le1 : A ≤ 1 := cesIntegral_le_one hβ0 hβ1 e f
  have hB_eq : B = ∫ x : Set.Icc (0 : ℝ) 1, Real.sqrt (e x * f x) ∂(intervalLebesgue 0 1) := by
    dsimp [B]; rw [hellingerSqDensity_eq_two_sub zero_lt_one e f]; ring
  have hB_pos : 0 < B := by
    rw [hB_eq]
    have hcongr : (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.sqrt (e x * f x)) =
        fun x ↦ e x ^ (1 - (1 / 2 : ℝ)) * f x ^ (1 / 2 : ℝ) := by
      ext x
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (e.nonneg zero_lt_one x)]
    rw [hcongr]
    exact cesIntegral_pos e f (β := 1 / 2) (by norm_num) (by norm_num)
  have hB_le1 : B ≤ 1 := by
    dsimp [B]; linarith [hellingerSqDensity_nonneg e f]
  have hHB : InformationTheory.hellingerIntegral (1 / 2 : ℝ) e.toMeasure f.toMeasure =
      ENNReal.ofReal B := hellingerIntegral_half_eq e f
  have hHB_swap : InformationTheory.hellingerIntegral (1 / 2 : ℝ) f.toMeasure e.toMeasure =
      ENNReal.ofReal B := by
    rw [hellingerIntegral_half_eq f e, hellingerSqDensity_comm f e]
  rw [cesPayoff_def]
  rcases le_total (1 / 2 : ℝ) β with hle | hle
  · have hHA_swap : InformationTheory.hellingerIntegral β f.toMeasure e.toMeasure =
        ENNReal.ofReal A := by
      have h1 := (cesIntegral_eq_hellingerIntegral f e h1β h1β_lt1).symm
      rw [sub_sub_cancel] at h1
      rw [h1]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hmono := InformationTheory.renyiDiv_le_renyiDiv
      (μ := f.toMeasure) (ν := e.toMeasure) (ENNReal.ofReal_le_ofReal hle)
    rw [renyiDiv_ofReal_lt_one_eq_ofReal (by norm_num) (by norm_num) hB_pos hHB_swap,
      renyiDiv_ofReal_lt_one_eq_ofReal hβ0 hβ1 hA_pos hHA_swap,
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (inv_nonneg.mpr h1β.le) (neg_nonneg.mpr (Real.log_nonpos hA_pos.le hA_le1)))]
      at hmono
    have hlog_ineq : (1 / (1 - β)) * Real.log A ≤ 2 * Real.log B := by
      have hhalf : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [hhalf, ← one_div] at hmono
      linarith
    have hArpow : A ^ (1 / (1 - β)) ≤ B ^ 2 := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hA_pos _),
        ← Real.exp_log (sq_pos_of_pos hB_pos), Real.exp_le_exp,
        Real.log_rpow hA_pos, Real.log_pow]
      push_cast; exact hlog_ineq
    have hBsq_le : B ^ 2 ≤ B := by nlinarith
    calc A ^ (1 / (1 - β)) ≤ B ^ 2 := hArpow
      _ ≤ B := hBsq_le
      _ = 1 - (1 / 2) * hellingerSqDensity e f := by dsimp [B]; ring
  · have hHA : InformationTheory.hellingerIntegral (1 - β) e.toMeasure f.toMeasure =
        ENNReal.ofReal A := (cesIntegral_eq_hellingerIntegral e f hβ0 hβ1).symm
    have hmono := InformationTheory.renyiDiv_le_renyiDiv
      (μ := e.toMeasure) (ν := f.toMeasure)
      (ENNReal.ofReal_le_ofReal (by linarith : (1 / 2 : ℝ) ≤ 1 - β))
    rw [renyiDiv_ofReal_lt_one_eq_ofReal (by norm_num) (by norm_num) hB_pos hHB,
      renyiDiv_ofReal_lt_one_eq_ofReal h1β h1β_lt1 hA_pos hHA,
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1 - (1 - β)))
          (neg_nonneg.mpr (Real.log_nonpos hA_pos.le hA_le1)))] at hmono
    have hlog_ineq : (1 / β) * Real.log A ≤ 2 * Real.log B := by
      have hhalf : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [hhalf, sub_sub_cancel, ← one_div] at hmono
      linarith
    have hArpow : A ^ (1 / β) ≤ B ^ 2 := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hA_pos _),
        ← Real.exp_log (sq_pos_of_pos hB_pos), Real.exp_le_exp,
        Real.log_rpow hA_pos, Real.log_pow]
      push_cast; exact hlog_ineq
    have hexp_ge : 1 ≤ 2 * (β / (1 - β)) := by
      rw [← mul_div_assoc, one_le_div h1β]; linarith
    calc A ^ (1 / (1 - β))
        = (A ^ (1 / β)) ^ (β / (1 - β)) := by
          rw [← Real.rpow_mul hA_pos.le,
            show (1 / β) * (β / (1 - β)) = 1 / (1 - β) by field_simp [hβ0.ne', h1β.ne']]
      _ ≤ (B ^ 2) ^ (β / (1 - β)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hArpow (by positivity)
      _ = B ^ (2 * (β / (1 - β))) := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]; push_cast; ring
      _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB_pos hB_le1 hexp_ge
      _ = 1 - (1 / 2) * hellingerSqDensity e f := by rw [Real.rpow_one]; dsimp [B]; ring

/-- **Proposition 5 upper bound (`\label{lo}`)**: for `M ≥ 1`, `0 < α ≤ 1`, `lam ≥ 0`, and
`n : ℕ`, there exists `C > 0` (independent of `β`) such that for all `0 < β < 1` and `t ≥ 1`,
`1 - minimaxCesPayoff β P t ≤ (C / (1 - β)) * t^(-2r / (1 + 2r))`. -/
theorem proposition_5_upper {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ C > 0, ∀ {β : ℝ}, 0 < β → β < 1 → ∀ t : ℕ, 1 ≤ t →
      1 - minimaxCesPayoff β (holderDensitySet M α lam n) t ≤
        (C / (1 - β)) * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := by
  obtain ⟨C, hC, hup⟩ := proposition_4_upper hM hα hα1 hlam n
  refine ⟨C, hC, fun {β} hβ0 hβ1 t ht ↦ ?_⟩
  set P := holderDensitySet M α lam n
  have hP_ne : P.Nonempty := holderDensitySet_nonempty hM hα hlam n
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrisk_le : minimaxRiskSet P t ≤
      C * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := hup t ht
  suffices hrel : 1 - (1 / (1 - β)) * minimaxRiskSet P t ≤ minimaxCesPayoff β P t by
    have : (1 / (1 - β)) * minimaxRiskSet P t ≤
        (1 / (1 - β)) * (C * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α))))) :=
      mul_le_mul_of_nonneg_left hrisk_le (by positivity)
    have hmulC : (1 / (1 - β)) *
        (C * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α))))) =
        (C / (1 - β)) * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := by ring
    linarith
  rw [minimaxCesPayoff_def, minimaxRiskSet_def]
  have hnonempty_risk : {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)}.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    exact ⟨_, fun _ ↦ p₀, measurable_const, fun _ ↦ hp₀, rfl⟩
  have hbdd_payoff : BddAbove {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
        r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)} := by
    obtain ⟨f₀, hf₀⟩ := hP_ne
    refine ⟨1, ?_⟩
    rintro _ ⟨e_t, he_meas, _, rfl⟩
    have hbdd_img : BddBelow ((fun f ↦ expectedCesPayoff β f t e_t) '' P) :=
      ⟨0, by rintro _ ⟨f, _, rfl⟩; exact integral_nonneg fun xs ↦
        cesPayoff_nonneg (e_t xs) f β⟩
    refine (csInf_le hbdd_img ⟨f₀, hf₀, rfl⟩).trans ?_
    calc expectedCesPayoff β f₀ t e_t
        ≤ ∫ _ : Fin t → Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂(f₀.iidMeasure t) :=
          integral_mono (integrable_cesPayoff_comp β f₀ e_t he_meas hβ0 hβ1)
            (integrable_const (1 : ℝ)) fun xs ↦ cesPayoff_le_one hβ0 hβ1 (e_t xs) f₀
      _ = 1 := by simp
  have hstep : ∀ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable est → (∀ xs, est xs ∈ P) →
      1 - (1 / (1 - β)) * sSup ((fun p ↦ expectedHellingerRisk p t est) '' P) ≤
        sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
          Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
            r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)} := by
    intro est hest_meas hest_mem
    refine le_trans ?_ (le_csSup hbdd_payoff ⟨est, hest_meas, hest_mem, rfl⟩)
    refine le_csInf (hP_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hE_ge : 1 - (1 / (1 - β)) * expectedHellingerRisk f t est ≤
        expectedCesPayoff β f t est := by
      have hcomm : (fun xs ↦ hellingerSqDensity f (est xs)) =
          fun xs ↦ hellingerSqDensity (est xs) f :=
        funext fun xs ↦ hellingerSqDensity_comm f (est xs)
      have hint_est : Integrable (fun xs ↦ hellingerSqDensity (est xs) f) (f.iidMeasure t) := by
        rw [← hcomm]
        exact integrable_hellingerSq_comp zero_lt_one f (f.iidMeasure t) hest_meas
      rw [expectedHellingerRisk_def, expectedCesPayoff_def]
      calc 1 - (1 / (1 - β)) * ∫ xs, hellingerSqDensity f (est xs) ∂(f.iidMeasure t)
          = 1 - (1 / (1 - β)) * ∫ xs, hellingerSqDensity (est xs) f ∂(f.iidMeasure t) := by
            rw [hcomm]
        _ = ∫ xs, (1 - (1 / (1 - β)) * hellingerSqDensity (est xs) f) ∂(f.iidMeasure t) := by
            rw [integral_sub (integrable_const (1 : ℝ)) (hint_est.const_mul _),
              integral_const_mul]
            simp only [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ xs, cesPayoff β (est xs) f ∂(f.iidMeasure t) :=
            integral_mono ((integrable_const (1 : ℝ)).sub (hint_est.const_mul _))
              (integrable_cesPayoff_comp β f est hest_meas hβ0 hβ1)
              fun xs ↦ cesPayoff_ge_one_sub_div_hellingerSq hβ0 hβ1 (est xs) f
    have hsup_ge : expectedHellingerRisk f t est ≤
        sSup ((fun p ↦ expectedHellingerRisk p t est) '' P) :=
      le_csSup ⟨2, by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two zero_lt_one q t est⟩
        ⟨f, hf, rfl⟩
    have := mul_le_mul_of_nonneg_left hsup_ge (by positivity : 0 ≤ 1 / (1 - β))
    linarith
  have hle_inf :
      (1 - β) * (1 - sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
          r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)}) ≤
      sInf {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable est ∧ (∀ xs, est xs ∈ P) ∧
          r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} := by
    refine le_csInf hnonempty_risk ?_
    rintro _ ⟨est, hm, hmem, rfl⟩
    have h1 := hstep est hm hmem
    have h2 : 1 - sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
          r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)} ≤
        (1 / (1 - β)) * sSup ((fun p ↦ expectedHellingerRisk p t est) '' P) := by linarith
    calc (1 - β) * (1 - sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
          Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
            r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)})
        ≤ (1 - β) * ((1 / (1 - β)) * sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)) :=
          mul_le_mul_of_nonneg_left h2 h1β.le
        _ = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P) := by
          field_simp [h1β.ne']
  have h1 : 1 - sSup {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
          r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)} ≤
      sInf {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable est ∧ (∀ xs, est xs ∈ P) ∧
          r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} / (1 - β) :=
    (le_div_iff₀' h1β).mpr hle_inf
  linarith [show sInf {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
    Measurable est ∧ (∀ xs, est xs ∈ P) ∧
      r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} / (1 - β) =
    (1 / (1 - β)) * sInf {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} by ring]

/-- **Proposition 5 lower bound (`\label{lo}`)**: for `M > 1`, `0 < α ≤ 1`, `lam > 0`, and
`n : ℕ`, there exist `C' > 0` and `K ≥ 0` (independent of `β`) such that for all `1 / 3 ≤ β < 1`
and `t ≥ 1`, `C' * t^(-2r / (1 + 2r)) - K * t⁻¹ ≤ 1 - minimaxCesPayoff β P t`. -/
theorem proposition_5_lower {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ C' > 0, ∃ K ≥ 0, ∀ {β : ℝ}, 1 / 3 ≤ β → β < 1 → ∀ t : ℕ, 1 ≤ t →
      C' * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) - K * (t : ℝ)⁻¹ ≤
        1 - minimaxCesPayoff β (holderDensitySet M α lam n) t := by
  obtain ⟨C'₀, hC'₀, K₀, hK₀, hlo⟩ := proposition_4_lower hM hα hα1 hlam n
  refine ⟨C'₀ / 2, by positivity, K₀ / 2, by positivity, fun {β} hβ3 hβ1 t ht ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  set P := holderDensitySet M α lam n
  have hP_ne : P.Nonempty := holderDensitySet_nonempty hM.le hα hlam.le n
  suffices hrel : minimaxCesPayoff β P t ≤ 1 - (1 / 2) * minimaxRiskSet P t by
    have := hlo t ht
    linarith [show C'₀ / 2 * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) -
      K₀ / 2 * (t : ℝ)⁻¹ =
      (1 / 2) * (C'₀ * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) -
        K₀ * (t : ℝ)⁻¹) by ring]
  rw [minimaxCesPayoff_def, minimaxRiskSet_def]
  have hnonempty_payoff : {r : ℝ | ∃ e_t : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable e_t ∧ (∀ xs, e_t xs ∈ P) ∧
        r = sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P)}.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    exact ⟨_, fun _ ↦ p₀, measurable_const, fun _ ↦ hp₀, rfl⟩
  refine csSup_le hnonempty_payoff ?_
  rintro _ ⟨e_t, he_meas, he_mem, rfl⟩
  have hbdd_risk : BddBelow {r : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} :=
    ⟨0, by
      rintro _ ⟨est, _, _, rfl⟩
      exact Real.sSup_nonneg fun y hy ↦ by
        obtain ⟨q, _, rfl⟩ := hy
        exact expectedHellingerRisk_nonneg q t est⟩
  have hinf_le_sup :
      sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P) ≤
        1 - (1 / 2) * sSup ((fun p ↦ expectedHellingerRisk p t e_t) '' P) := by
    suffices h : (1 / 2) * sSup ((fun p ↦ expectedHellingerRisk p t e_t) '' P) ≤
        1 - sInf ((fun f ↦ expectedCesPayoff β f t e_t) '' P) by linarith
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hE_le : expectedCesPayoff β f t e_t ≤ 1 - (1 / 2) * expectedHellingerRisk f t e_t := by
      have hcomm : (fun xs ↦ hellingerSqDensity f (e_t xs)) =
          fun xs ↦ hellingerSqDensity (e_t xs) f :=
        funext fun xs ↦ hellingerSqDensity_comm f (e_t xs)
      have hint_e : Integrable (fun xs ↦ hellingerSqDensity (e_t xs) f) (f.iidMeasure t) := by
        rw [← hcomm]
        exact integrable_hellingerSq_comp zero_lt_one f (f.iidMeasure t) he_meas
      rw [expectedCesPayoff_def, expectedHellingerRisk_def]
      calc ∫ xs, cesPayoff β (e_t xs) f ∂(f.iidMeasure t)
          ≤ ∫ xs, (1 - (1 / 2) * hellingerSqDensity (e_t xs) f) ∂(f.iidMeasure t) :=
            integral_mono (integrable_cesPayoff_comp β f e_t he_meas hβ0 hβ1)
              ((integrable_const (1 : ℝ)).sub (hint_e.const_mul _))
              fun xs ↦ cesPayoff_le_one_sub_half_hellingerSq hβ3 hβ1 (e_t xs) f
        _ = 1 - (1 / 2) * ∫ xs, hellingerSqDensity (e_t xs) f ∂(f.iidMeasure t) := by
            rw [integral_sub (integrable_const (1 : ℝ)) (hint_e.const_mul _),
              integral_const_mul]
            simp only [integral_const, probReal_univ, one_smul]
        _ = 1 - (1 / 2) * ∫ xs, hellingerSqDensity f (e_t xs) ∂(f.iidMeasure t) := by
            rw [hcomm]
    have hbdd_ces : BddBelow ((fun g ↦ expectedCesPayoff β g t e_t) '' P) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact integral_nonneg fun xs ↦
        cesPayoff_nonneg (e_t xs) g β⟩
    have hinf_le : sInf ((fun g ↦ expectedCesPayoff β g t e_t) '' P) ≤
        expectedCesPayoff β f t e_t :=
      csInf_le hbdd_ces ⟨f, hf, rfl⟩
    linarith
  exact hinf_le_sup.trans (by
    have hcs := csInf_le hbdd_risk ⟨e_t, he_meas, he_mem, rfl⟩
    linarith)

/-- **Proposition 5 (`\label{lo}`, minimax CES task-allocation regret rate)**: for `M > 1`,
`0 < α ≤ 1`, `lam > 0`, and `n : ℕ`, with $r = n + \alpha$, there exist constants `C' > 0`,
`C > 0`, and `K ≥ 0` (independent of `β`) such that for all `1 / 3 ≤ β < 1` and `t ≥ 1`,
$C' t^{-2r/(1+2r)} - K t^{-1} \le 1 - \sup_{e_t}\inf_{f \in P} E_f[\text{payoff}] \le
\frac{C}{1-\beta} t^{-2r/(1+2r)}$. -/
theorem proposition_5 {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ C' > 0, ∃ C > 0, ∃ K ≥ 0, ∀ {β : ℝ}, 1 / 3 ≤ β → β < 1 → ∀ t : ℕ, 1 ≤ t →
      C' * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) - K * (t : ℝ)⁻¹ ≤
        1 - minimaxCesPayoff β (holderDensitySet M α lam n) t ∧
      1 - minimaxCesPayoff β (holderDensitySet M α lam n) t ≤
        (C / (1 - β)) * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) := by
  obtain ⟨C', hC', K, hK, hlo⟩ := proposition_5_lower hM hα hα1 hlam n
  obtain ⟨C, hC, hup⟩ := proposition_5_upper hM.le hα hα1 hlam.le n
  exact ⟨C', hC', C, hC, K, hK, fun {β} hβ3 hβ1 t ht ↦
    ⟨hlo hβ3 hβ1 t ht, hup (by linarith) hβ1 t ht⟩⟩

end TaskAllocation

end Papers.arxiv_2408_14949
