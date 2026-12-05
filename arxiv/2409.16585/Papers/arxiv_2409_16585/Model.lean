module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Convex.Integral
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Statistics.HighDimensional.LikelihoodFano
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Statistical Models, Minimax Risks, Orlicz Calculus, and Berry–Esseen Bridge
Speckle and additive regression models on `[0, 1]`, bounded Hölder classes, minimax risks,
noise-level monotonicity, Orlicz calculus, and non-i.i.d. Berry–Esseen bridge from
`arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`).

## Main declarations
* Grid & Hölder: `gridPoint`, `holderClass`, `boundedHolderClass`, `boundedHolderClass_nonempty`,
  `linearHolderWitness`, `linearHolderWitness_mem_boundedHolderClass`.
* Sampling & likelihood: `speckleVariance`, `speckleSampleMeasure`, `additiveSampleMeasure`,
  `map_speckleGenerator_pi_gaussianReal`, `map_additiveGenerator_pi_gaussianReal`,
  `rnDeriv_speckleSampleMeasure_ae`, `rnDeriv_speckleSampleMeasure_const_one_ae`.
* Risks & monotonicity: `l2RiskOnUnit`, `lInfRiskOnUnit`, `speckleMinimaxRiskL2`,
  `speckleMinimaxRiskLInf`, `additiveMinimaxRiskL2`, `additiveMinimaxRiskLInf`,
  `measurable_eLpNorm_restrict_Icc`, `l2RiskOnUnit_le_of_integrable`,
  `lInfRiskOnUnit_le_of_integrable`, `speckleMinimaxRiskL2_mono`, `speckleMinimaxRiskLInf_mono`,
  `additiveMinimaxRiskL2_mono`, `additiveMinimaxRiskLInf_mono`.
* Orlicz & Berry–Esseen: `standardNormal_orliczPsi2_bound`, `eLuxemburgNorm_expPowerYoung_one_sq`,
  `eLuxemburgNorm_expPowerYoung_one_sq_ne_top_iff`, `orliczPsiNorm_one_sq_eq`,
  `orliczPsiNorm_one_mul_le_of_finite`, `eLuxemburgNorm_expPowerYoung_one_sub_integral_le`,
  `orliczPsiNorm_one_sub_integral_le`, `hasSubexponentialMGF_of_orliczPsiNorm_one_le`,
  `bernstein_orliczPsi1_centered_tail`, `berryEsseen_non_iid_kappa`,
  `berryEsseen_non_iid_kappa_fin`.

## Source correspondence & errata
`\label{eq:denoise:model}`, `\label{speckle noise model}` (`L109–123`, `L244`), `L148–153`,
`L179–193`, `\label{lr:def}` (`L225–227`, `L659–662`), `\label{lem:risk:monotonicity}` (`L322–364`;
erratum `L323` duplicates `\tilde{R}_\infty`), `\label{lem:basic properties of subgau and subexp}`
(`L366–384`; erratum `L379` omits square on `‖X‖_{\psi_2}^2`), `\label{lem:BE}` (`L412–417`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_16585

/-! ### 1. Equispaced Sampling Grid and Bounded Hölder Classes -/
section GridAndHolder
/-- Equispaced sampling grid point `(i + 1) / n ∈ (0, 1]` on `[0, 1]`. -/
def gridPoint (n : ℕ) (i : Fin n) : ℝ := ((i : ℕ) + 1 : ℝ) / n
/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (n : ℕ) (i : Fin n) : gridPoint n i = ((i : ℕ) + 1 : ℝ) / n := rfl
/-- Pointwise evaluation of `gridPoint`. -/
@[simp, grind =] theorem gridPoint_apply (n : ℕ) (i : Fin n) :
    gridPoint n i = ((i : ℕ) + 1 : ℝ) / n := rfl
/-- For `1 ≤ n`, `gridPoint n i` is strictly positive. -/
theorem gridPoint_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : 0 < gridPoint n i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [gridPoint_apply]; positivity
/-- For `1 ≤ n`, `gridPoint n i` is at most `1`. -/
theorem gridPoint_le_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : gridPoint n i ≤ 1 := by
  rw [gridPoint_apply, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast i.isLt
/-- For `1 ≤ n`, `gridPoint n i` lies in `[0, 1]`. -/
theorem gridPoint_mem_Icc {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    gridPoint n i ∈ Set.Icc (0 : ℝ) 1 := ⟨(gridPoint_pos hn i).le, gridPoint_le_one hn i⟩
/-- The `β`-Hölder class `Σ(β, L)` of functions `f : ℝ → ℝ` on `[0, 1]`. -/
def holderClass (β L : ℝ) : Set (ℝ → ℝ) := {f | Real.IsBetaHolderOn β L 0 1 f}
/-- Definitional unfolding of `holderClass`. -/
theorem holderClass_def (β L : ℝ) : holderClass β L = {f | Real.IsBetaHolderOn β L 0 1 f} := rfl
/-- Membership characterization for `holderClass`. -/
@[simp, grind =] theorem mem_holderClass_iff {β L : ℝ} {f : ℝ → ℝ} :
    f ∈ holderClass β L ↔ Real.IsBetaHolderOn β L 0 1 f := Iff.rfl
/-- The bounded `β`-Hölder class `Σ_h(β, L)` on `[0, 1]`. -/
def boundedHolderClass (h_low β L : ℝ) : Set (ℝ → ℝ) :=
  {f ∈ holderClass β L | ∀ x ∈ Set.Icc (0 : ℝ) 1, h_low ≤ f x ∧ f x ≤ 1}
/-- Definitional unfolding of `boundedHolderClass`. -/
theorem boundedHolderClass_def (h_low β L : ℝ) : boundedHolderClass h_low β L =
    {f ∈ holderClass β L | ∀ x ∈ Set.Icc (0 : ℝ) 1, h_low ≤ f x ∧ f x ≤ 1} := rfl
/-- Membership characterization for `boundedHolderClass`. -/
@[simp, grind =] theorem mem_boundedHolderClass_iff {h_low β L : ℝ} {f : ℝ → ℝ} :
    f ∈ boundedHolderClass h_low β L ↔
      Real.IsBetaHolderOn β L 0 1 f ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, h_low ≤ f x ∧ f x ≤ 1 := Iff.rfl
/-- Every function in `boundedHolderClass h_low β L` belongs to `holderClass β L`. -/
theorem boundedHolderClass_subset_holderClass (h_low β L : ℝ) :
    boundedHolderClass h_low β L ⊆ holderClass β L := fun _ hf ↦ hf.1
/-- The constant `1` belongs to `boundedHolderClass h_low β L` for `h_low ≤ 1`, `0 ≤ L`. -/
theorem const_one_mem_boundedHolderClass {h_low β L : ℝ} (hh₁ : h_low ≤ 1) (hL : 0 ≤ L) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ boundedHolderClass h_low β L :=
  ⟨Real.isBetaHolderOn_const hL 1, fun _ _ ↦ ⟨hh₁, le_rfl⟩⟩
/-- Nonemptiness of `boundedHolderClass h_low β L` for `h_low < 1`, `0 < L`. -/
theorem boundedHolderClass_nonempty {h_low β L : ℝ} (hh₁ : h_low < 1) (hL : 0 < L) :
    (boundedHolderClass h_low β L).Nonempty :=
  ⟨fun _ ↦ 1, const_one_mem_boundedHolderClass hh₁.le hL.le⟩
/-- Concrete non-constant linear witness `x ↦ 1 / 4 + 1 / 2 * x` on `[0, 1]`. -/
def linearHolderWitness (x : ℝ) : ℝ := 1 / 4 + 1 / 2 * x
/-- Definitional unfolding of `linearHolderWitness`. -/
theorem linearHolderWitness_def : linearHolderWitness = fun x ↦ 1 / 4 + 1 / 2 * x := rfl
/-- Pointwise evaluation of `linearHolderWitness`. -/
@[simp, grind =] theorem linearHolderWitness_apply (x : ℝ) :
    linearHolderWitness x = 1 / 4 + 1 / 2 * x := rfl
/-- Non-constant linear witness in `boundedHolderClass (1 / 4) (3 / 2) 1`. -/
theorem linearHolderWitness_mem_boundedHolderClass :
    linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
      linearHolderWitness 0 ≠ linearHolderWitness 1 := by
  have hk : Real.holderOrder (3 / 2 : ℝ) = 1 :=
    (Real.holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hcd : ContDiff ℝ 1 linearHolderWitness := by rw [linearHolderWitness_def]; fun_prop
  have hderiv : ∀ z : ℝ, deriv linearHolderWitness z = 1 / 2 := fun z ↦
    (by simpa [linearHolderWitness_def] using
      ((hasDerivAt_id z).const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ) :
      HasDerivAt linearHolderWitness (1 / 2) z).deriv
  refine ⟨⟨⟨by rw [hk]; exact hcd.contDiffOn, fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩,
    by norm_num [linearHolderWitness_apply]⟩
  · rw [hk, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (zero_lt_one' ℝ))
        hcd.contDiffAt hx, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc
        (zero_lt_one' ℝ)) hcd.contDiffAt hy, iteratedDeriv_one, hderiv x, hderiv y, sub_self,
      abs_zero]; positivity
  · simp only [linearHolderWitness_apply]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
end GridAndHolder

/-! ### 2. Speckle and Additive Gaussian Sampling Measures and Likelihood Ratios -/
section SamplingMeasures
/-- Coordinate-wise variance `f(i / n)^2 + σ^2` of the speckle observation `Y_i`. -/
def speckleVariance (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) : ℝ≥0 :=
  NNReal.mk (f (gridPoint n i) ^ 2 + σ ^ 2) (by positivity)
/-- Definitional unfolding of `speckleVariance`. -/
theorem speckleVariance_def (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    speckleVariance n σ f i = NNReal.mk (f (gridPoint n i) ^ 2 + σ ^ 2) (by positivity) := rfl
/-- Real coercion of `speckleVariance`. -/
@[simp, grind =] theorem coe_speckleVariance (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    (speckleVariance n σ f i : ℝ) = f (gridPoint n i) ^ 2 + σ ^ 2 := rfl
/-- Positivity of `speckleVariance` for `1 ≤ n`, `0 < h_low`, `f ∈ boundedHolderClass`. -/
theorem speckleVariance_pos_of_mem {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) (i : Fin n) :
    0 < speckleVariance n σ f i := by
  rw [← NNReal.coe_pos, coe_speckleVariance]
  have hp : 0 < f (gridPoint n i) := hh.trans_le (hf.2 _ (gridPoint_mem_Icc hn i)).1; positivity
/-- Nonvanishing of `speckleVariance` for `1 ≤ n`, `0 < h_low`, `f ∈ boundedHolderClass`. -/
theorem speckleVariance_ne_zero_of_mem {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) (i : Fin n) :
    speckleVariance n σ f i ≠ 0 := (speckleVariance_pos_of_mem hn σ hh hf i).ne'
/-- Evaluation of `speckleVariance` at `f ≡ 1`. -/
theorem coe_speckleVariance_const_one (n : ℕ) (σ : ℝ) (i : Fin n) :
    (speckleVariance n σ (fun _ ↦ 1) i : ℝ) = 1 + σ ^ 2 := by simp [coe_speckleVariance]
/-- Unconditional nonvanishing of `speckleVariance` at `f ≡ 1`. -/
theorem speckleVariance_const_one_ne_zero (n : ℕ) (σ : ℝ) (i : Fin n) :
    speckleVariance n σ (fun _ ↦ 1) i ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_speckleVariance_const_one]; positivity
/-- Product Gaussian law `⨂_{i=1}^n N(0, f(i/n)^2 + σ^2)` of the speckle observations. -/
def speckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (speckleVariance n σ f i)
/-- Definitional unfolding of `speckleSampleMeasure`. -/
theorem speckleSampleMeasure_def (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) : speckleSampleMeasure n σ f =
    Measure.pi fun i ↦ gaussianReal 0 (speckleVariance n σ f i) := rfl
/-- `speckleSampleMeasure n σ f` is a probability measure. -/
instance instIsProbabilityMeasureSpeckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    IsProbabilityMeasure (speckleSampleMeasure n σ f) := by
  rw [speckleSampleMeasure_def]; infer_instance
/-- Product Gaussian law `⨂_{i=1}^n N(f(i/n), σ^2)` of the additive observations. -/
def additiveSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (f (gridPoint n i)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
/-- Definitional unfolding of `additiveSampleMeasure`. -/
theorem additiveSampleMeasure_def (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) : additiveSampleMeasure n σ f =
    Measure.pi fun i ↦ gaussianReal (f (gridPoint n i)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl
/-- `additiveSampleMeasure n σ f` is a probability measure. -/
instance instIsProbabilityMeasureAdditiveSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    IsProbabilityMeasure (additiveSampleMeasure n σ f) := by
  rw [additiveSampleMeasure_def]; infer_instance
/-- Generative model equivalence for speckle noise (`Y_i = f(i/n) ξ_i + τ_i`). -/
theorem map_speckleGenerator_pi_gaussianReal (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).map
      (fun p i ↦ f (gridPoint n i) * p.1 i + p.2 i) = speckleSampleMeasure n σ f := by
  let v := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let g : Fin n → ℝ × ℝ → ℝ := fun i q ↦ f (gridPoint n i) * q.1 + q.2
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      fun i ↦ f (gridPoint n i) * p.1 i + p.2 i) := measurable_pi_iff.mpr fun i ↦
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 v)).map_eq,
    Measure.map_map hm e.measurable]
  change (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1).prod (gaussianReal 0 v)).map
    (fun z i ↦ g i (z i)) = speckleSampleMeasure n σ f
  rw [Measure.pi_map_pi (f := g) (fun _ ↦ ((measurable_const.mul measurable_fst).add
    measurable_snd).aemeasurable), speckleSampleMeasure_def]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [show g i = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (f (gridPoint n i) * ·) id from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
      (by fun_prop), Measure.map_id]
  change ((gaussianReal 0 1).map (f (gridPoint n i) * ·)) ∗ (gaussianReal 0 v) =
    gaussianReal 0 (speckleVariance n σ f i)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_conv_gaussianReal, zero_add]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective (by simp [v, coe_speckleVariance]))
/-- Generative model equivalence for additive noise (`\widetilde{Y}_i = f(i/n) + w_i`). -/
theorem map_additiveGenerator_pi_gaussianReal (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
      (fun w i ↦ f (gridPoint n i) + w i) = additiveSampleMeasure n σ f := by
  let v := NNReal.mk (σ ^ 2) (sq_nonneg σ); let g : Fin n → ℝ → ℝ := fun i x ↦ f (gridPoint n i) + x
  rw [show (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (fun w i ↦ f (gridPoint n i) + w i) =
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (fun w i ↦ g i (w i)) from rfl,
    Measure.pi_map_pi (f := g) (fun i ↦ (measurable_const_add (f (gridPoint n i))).aemeasurable),
    additiveSampleMeasure_def]
  exact congrArg Measure.pi (funext fun i ↦ by
    simpa [g, v] using gaussianReal_map_const_add (μ := 0) (v := v) (f (gridPoint n i)))

/-- Density representation of `speckleSampleMeasure n σ f` when all variances are nonzero. -/
theorem speckleSampleMeasure_eq_withDensity_of_ne_zero {n : ℕ} (σ : ℝ) {f : ℝ → ℝ}
    (hv : ∀ i : Fin n, speckleVariance n σ f i ≠ 0) :
    speckleSampleMeasure n σ f = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun y ↦ ∏ i : Fin n, gaussianPDF 0 (speckleVariance n σ f i) (y i)) := by
  have hfac : (fun i : Fin n ↦ gaussianReal 0 (speckleVariance n σ f i)) =
      fun i : Fin n ↦ volume.withDensity (gaussianPDF 0 (speckleVariance n σ f i)) :=
    funext fun i ↦ gaussianReal_of_var_ne_zero 0 (hv i)
  have hsf : ∀ i : Fin n, IsProbabilityMeasure (volume.withDensity
      (gaussianPDF 0 (speckleVariance n σ f i))) :=
    fun i ↦ by rw [← gaussianReal_of_var_ne_zero 0 (hv i)]; infer_instance
  rw [speckleSampleMeasure_def, hfac, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    fun i ↦ measurable_gaussianPDF 0 (speckleVariance n σ f i)]
/-- Density representation of `speckleSampleMeasure n σ f` for `f ∈ boundedHolderClass`. -/
theorem speckleSampleMeasure_eq_withDensity {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) :
    speckleSampleMeasure n σ f = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun y ↦ ∏ i : Fin n, gaussianPDF 0 (speckleVariance n σ f i) (y i)) :=
  speckleSampleMeasure_eq_withDensity_of_ne_zero σ (speckleVariance_ne_zero_of_mem hn σ hh hf)
/-- Strict positivity of the joint Gaussian product density when all variances are nonzero. -/
theorem prod_gaussianPDFReal_speckleVariance_pos {n : ℕ} (σ : ℝ) {f : ℝ → ℝ}
    (hv : ∀ i : Fin n, speckleVariance n σ f i ≠ 0) (y : Fin n → ℝ) :
    0 < ∏ i : Fin n, gaussianPDFReal 0 (speckleVariance n σ f i) (y i) :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos 0 (speckleVariance n σ f i) (y i) (hv i)

private lemma rnDeriv_speckleSampleMeasure_ae_of_ne_zero {n : ℕ} (σ : ℝ) {f₀ f₁ : ℝ → ℝ}
    (hv₀ : ∀ i : Fin n, speckleVariance n σ f₀ i ≠ 0)
    (hv₁ : ∀ i : Fin n, speckleVariance n σ f₁ i ≠ 0) :
    ((speckleSampleMeasure n σ f₀).rnDeriv (speckleSampleMeasure n σ f₁)) =ᵐ[
        speckleSampleMeasure n σ f₁]
      fun y ↦ ENNReal.ofReal
        ((∏ i : Fin n, gaussianPDFReal 0 (speckleVariance n σ f₀ i) (y i)) /
          (∏ i : Fin n, gaussianPDFReal 0 (speckleVariance n σ f₁ i) (y i))) := by
  let μ₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let d₀ := fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDF 0 (speckleVariance n σ f₀ i) (y i)
  let d₁ := fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDF 0 (speckleVariance n σ f₁ i) (y i)
  have hm₀ : Measurable d₀ := Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDF 0 (speckleVariance n σ f₀ i)).comp (measurable_pi_apply i)
  have hm₁ : Measurable d₁ := Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDF 0 (speckleVariance n σ f₁ i)).comp (measurable_pi_apply i)
  have h₀ := speckleSampleMeasure_eq_withDensity_of_ne_zero σ hv₀
  have h₁ := speckleSampleMeasure_eq_withDensity_of_ne_zero σ hv₁
  have hfin₀ : IsFiniteMeasure (μ₀.withDensity d₀) := by rw [← h₀]; infer_instance
  rw [h₀, h₁]
  filter_upwards [PaperLib.ProbabilityTheory.rnDeriv_withDensity_div_ae μ₀ hm₀ hm₁
    (fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ gaussianPDF_lt_top) (fun y ↦ pos_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (gaussianPDF_pos 0 (hv₁ i) (y i)).ne'))] with y hy
  change _ = d₀ y / d₁ y at hy; rw [hy,
    (by exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _).symm :
      d₀ y = ENNReal.ofReal (∏ i, gaussianPDFReal 0 (speckleVariance n σ f₀ i) (y i))),
    (by exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _).symm :
      d₁ y = ENNReal.ofReal (∏ i, gaussianPDFReal 0 (speckleVariance n σ f₁ i) (y i))),
    ENNReal.ofReal_div_of_pos (prod_gaussianPDFReal_speckleVariance_pos σ hv₁ y)]
/-- **Likelihood ratio formula (`lr:def`)**: product of Gaussian density ratios `P_{f₁}`-a.e. -/
theorem rnDeriv_speckleSampleMeasure_ae {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f₀ f₁ : ℝ → ℝ}
    (hf₀ : f₀ ∈ boundedHolderClass h_low β L) (hf₁ : f₁ ∈ boundedHolderClass h_low β L) :
    ((speckleSampleMeasure n σ f₀).rnDeriv (speckleSampleMeasure n σ f₁)) =ᵐ[
        speckleSampleMeasure n σ f₁]
      fun y ↦ ENNReal.ofReal
        ((∏ i : Fin n, gaussianPDFReal 0 (speckleVariance n σ f₀ i) (y i)) /
          (∏ i : Fin n, gaussianPDFReal 0 (speckleVariance n σ f₁ i) (y i))) :=
  rnDeriv_speckleSampleMeasure_ae_of_ne_zero σ
    (speckleVariance_ne_zero_of_mem hn σ hh hf₀) (speckleVariance_ne_zero_of_mem hn σ hh hf₁)
/-- Almost everywhere positivity of `(speckleSampleMeasure n σ f₀).rnDeriv` wrt
`speckleSampleMeasure n σ f₁`. -/
theorem rnDeriv_speckleSampleMeasure_pos_ae {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f₀ f₁ : ℝ → ℝ}
    (hf₀ : f₀ ∈ boundedHolderClass h_low β L) (hf₁ : f₁ ∈ boundedHolderClass h_low β L) :
    ∀ᵐ y ∂speckleSampleMeasure n σ f₁,
      0 < (speckleSampleMeasure n σ f₀).rnDeriv (speckleSampleMeasure n σ f₁) y := by
  filter_upwards [rnDeriv_speckleSampleMeasure_ae hn σ hh hf₀ hf₁] with y hy
  rw [hy, ENNReal.ofReal_pos]; exact div_pos
    (prod_gaussianPDFReal_speckleVariance_pos σ (speckleVariance_ne_zero_of_mem hn σ hh hf₀) y)
    (prod_gaussianPDFReal_speckleVariance_pos σ (speckleVariance_ne_zero_of_mem hn σ hh hf₁) y)
/-- **Explicit exponential likelihood ratio against `f₀ ≡ 1`**. -/
theorem rnDeriv_speckleSampleMeasure_const_one_ae {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ boundedHolderClass h_low β L) :
    ((speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv (speckleSampleMeasure n σ f₁)) =ᵐ[
        speckleSampleMeasure n σ f₁]
      fun y ↦ ENNReal.ofReal (Real.exp
        ((∑ i : Fin n, y i ^ 2 / (2 * (1 + σ ^ 2)) *
            ((σ ^ 2 + 1) / (σ ^ 2 + f₁ (gridPoint n i) ^ 2) - 1)) +
          (1 / 2) * ∑ i : Fin n, Real.log
            ((σ ^ 2 + f₁ (gridPoint n i) ^ 2) / (σ ^ 2 + 1)))) := by
  filter_upwards [rnDeriv_speckleSampleMeasure_ae_of_ne_zero σ
    (speckleVariance_const_one_ne_zero n σ)
    (speckleVariance_ne_zero_of_mem hn σ hh hf₁)] with y hy
  rw [hy]; congr 1
  rw [← Finset.prod_div_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum Finset.univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set v₀ : ℝ := 1 + σ ^ 2; set v₁ : ℝ := f₁ (gridPoint n i) ^ 2 + σ ^ 2
  have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
  have hv₁ : 0 < v₁ := by
    simpa [v₁, coe_speckleVariance] using
      NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn σ hh hf₁ i)
  have hs : (Real.sqrt (2 * π * v₀))⁻¹ / (Real.sqrt (2 * π * v₁))⁻¹ =
      Real.exp (1 / 2 * Real.log (v₁ / v₀)) := by
    rw [inv_div_inv, ← Real.sqrt_div (by positivity), show (2 * π * v₁) / (2 * π * v₀) = v₁ / v₀
      by field_simp [Real.pi_pos.ne', hv₀.ne'], Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (div_pos hv₁ hv₀)]; ring_nf
  have he : Real.exp (-((y i - 0) ^ 2) / (2 * v₀)) / Real.exp (-((y i - 0) ^ 2) / (2 * v₁)) =
      Real.exp (y i ^ 2 / (2 * v₀) * (v₀ / v₁ - 1)) := by
    rw [← Real.exp_sub, sub_zero]; congr 1; field_simp [hv₀.ne', hv₁.ne']; ring
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [coe_speckleVariance, one_pow]
  rw [show (1 : ℝ) + σ ^ 2 = v₀ from rfl, show f₁ (gridPoint n i) ^ 2 + σ ^ 2 = v₁ from rfl,
    show σ ^ 2 + 1 = v₀ by dsimp [v₀]; ring, show σ ^ 2 + f₁ (gridPoint n i) ^ 2 = v₁ by
      dsimp [v₁]; ring, ← div_mul_div_comm, hs, he, ← Real.exp_add, add_comm]
end SamplingMeasures

/-! ### 3. Losses, Risks, Minimax Risks, and Measurability/Integrability Bridges -/
section LossesAndRisks

/-- Expected squared `L^2([0, 1])` risk `E_μ[‖νHat y - f‖_{L^2([0, 1])}^2]`. -/
def l2RiskOnUnit {n : ℕ} (μ : Measure (Fin n → ℝ)) (νHat : (Fin n → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) :
    ℝ≥0∞ := ∫⁻ y, (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2)) ∂μ
/-- Definitional unfolding of `l2RiskOnUnit`. -/
theorem l2RiskOnUnit_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (νHat : (Fin n → ℝ) → ℝ → ℝ)
    (f : ℝ → ℝ) : l2RiskOnUnit μ νHat f =
    ∫⁻ y, (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2)) ∂μ := rfl
/-- Expected `L^\infty([0, 1])` risk `E_μ[‖νHat y - f‖_{L^\infty([0, 1])}]`. -/
def lInfRiskOnUnit {n : ℕ} (μ : Measure (Fin n → ℝ)) (νHat : (Fin n → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) :
    ℝ≥0∞ := ∫⁻ y, eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∂μ
/-- Definitional unfolding of `lInfRiskOnUnit`. -/
theorem lInfRiskOnUnit_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (νHat : (Fin n → ℝ) → ℝ → ℝ)
    (f : ℝ → ℝ) : lInfRiskOnUnit μ νHat f =
    ∫⁻ y, eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∂μ := rfl
/-- Minimax `L^2` risk `R_2(Σ_h(β, L), σ)` under the speckle noise model. -/
def speckleMinimaxRiskL2 (n : ℕ) (σ h_low β L : ℝ) : ℝ≥0∞ := ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
  (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
    l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f
/-- Definitional unfolding of `speckleMinimaxRiskL2`. -/
theorem speckleMinimaxRiskL2_def (n : ℕ) (σ h_low β L : ℝ) : speckleMinimaxRiskL2 n σ h_low β L =
    ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
      ⨆ f ∈ boundedHolderClass h_low β L, l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f := rfl
/-- Minimax `L^\infty` risk `R_\infty(Σ_h(β, L), σ)` under the speckle noise model. -/
def speckleMinimaxRiskLInf (n : ℕ) (σ h_low β L : ℝ) : ℝ≥0∞ := ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
  (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
    lInfRiskOnUnit (speckleSampleMeasure n σ f) νHat f
/-- Definitional unfolding of `speckleMinimaxRiskLInf`. -/
theorem speckleMinimaxRiskLInf_def (n : ℕ) (σ h_low β L : ℝ) :
    speckleMinimaxRiskLInf n σ h_low β L = ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
      (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
        lInfRiskOnUnit (speckleSampleMeasure n σ f) νHat f := rfl
/-- Minimax `L^2` risk `\widetilde{R}_2(Σ_h(β, L), σ)` under the additive noise model. -/
def additiveMinimaxRiskL2 (n : ℕ) (σ h_low β L : ℝ) : ℝ≥0∞ := ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
  (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
    l2RiskOnUnit (additiveSampleMeasure n σ f) νHat f
/-- Definitional unfolding of `additiveMinimaxRiskL2`. -/
theorem additiveMinimaxRiskL2_def (n : ℕ) (σ h_low β L : ℝ) : additiveMinimaxRiskL2 n σ h_low β L =
    ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
      ⨆ f ∈ boundedHolderClass h_low β L, l2RiskOnUnit (additiveSampleMeasure n σ f) νHat f := rfl
/-- Minimax `L^\infty` risk `\widetilde{R}_\infty(Σ_h(β, L), σ)` under the additive model. -/
def additiveMinimaxRiskLInf (n : ℕ) (σ h_low β L : ℝ) : ℝ≥0∞ := ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
  (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
    lInfRiskOnUnit (additiveSampleMeasure n σ f) νHat f
/-- Definitional unfolding of `additiveMinimaxRiskLInf`. -/
theorem additiveMinimaxRiskLInf_def (n : ℕ) (σ h_low β L : ℝ) :
    additiveMinimaxRiskLInf n σ h_low β L = ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
      (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
        lInfRiskOnUnit (additiveSampleMeasure n σ f) νHat f := rfl
private lemma essSup_eq_iSup_rat {α : Type*} [MeasurableSpace α] (ν₀ : Measure α)
    (h : α → ℝ≥0∞) :
    essSup h ν₀ = ⨆ q : ℚ, if ν₀ {x | ENNReal.ofReal (q : ℝ) < h x} = 0 then (0 : ℝ≥0∞)
      else ENNReal.ofReal (q : ℝ) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ ?_)
  · by_contra! hlt
    set R := ⨆ q : ℚ, if ν₀ {x | ENNReal.ofReal (q : ℝ) < h x} = 0 then (0 : ℝ≥0∞)
      else ENNReal.ofReal (q : ℝ)
    have hRt : R < ⊤ := hlt.trans_le le_top
    obtain ⟨q, hRq, hqe⟩ : ∃ q : ℚ,
        R < ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < essSup h ν₀ := by
      rcases eq_or_lt_of_le (le_top : essSup h ν₀ ≤ ⊤) with ht | hf
      · obtain ⟨k : ℕ, hk⟩ := ENNReal.exists_nat_gt hRt.ne
        exact ⟨(k : ℚ), by simpa using hk, ht ▸ ENNReal.ofReal_lt_top⟩
      · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn ((ENNReal.toReal_lt_toReal hRt.ne hf.ne).mpr hlt)
        exact ⟨r, (ENNReal.ofReal_toReal hRt.ne ▸ (ENNReal.ofReal_lt_ofReal_iff
          (ENNReal.toReal_nonneg.trans_lt hr₁)).mpr hr₁), (ENNReal.ofReal_toReal hf.ne ▸
          (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt (hr₁.trans hr₂))).mpr hr₂)⟩
    have hne : ν₀ {x | ENNReal.ofReal (q : ℝ) < h x} ≠ 0 :=
      fun hz ↦ not_lt_of_ge (by rw [essSup_eq_sInf]; exact sInf_le hz) hqe
    exact not_lt_of_ge (by simpa [hne] using le_iSup (fun r : ℚ ↦ if ν₀ {x |
      ENNReal.ofReal (r : ℝ) < h x} = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (r : ℝ)) q) hRq
  · split_ifs with hq
    · exact zero_le
    · rw [essSup_eq_sInf]; exact le_sInf fun a ha ↦ not_lt.mp fun haq ↦
        hq (measure_mono_null (fun _ hx ↦ haq.trans hx) ha)
/-- For any jointly measurable `νHat` and measurable `f`, the `L^\infty([0, 1])` loss
`y ↦ eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Icc 0 1))` is measurable. -/
theorem measurable_eLpNorm_restrict_Icc {n : ℕ} {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) (hf : Measurable f) :
    Measurable fun y ↦
      eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hsub : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ νHat p.1 p.2 - f p.2) :=
    hν.sub (hf.comp measurable_snd)
  rw [show (fun y ↦ eLpNorm (fun x ↦ νHat y x - f x) ⊤ ν₀) = fun y ↦ ⨆ q : ℚ,
      if ∫⁻ x, {p : (Fin n → ℝ) × ℝ | ENNReal.ofReal (q : ℝ) <
          ‖νHat p.1 p.2 - f p.2‖ₑ}.indicator 1 (y, x) ∂ν₀ = 0
      then (0 : ℝ≥0∞) else ENNReal.ofReal (q : ℝ) from funext fun y ↦ by
    have hy : AEStronglyMeasurable (fun x ↦ νHat y x - f x) ν₀ :=
      ((hν.comp measurable_prodMk_left).sub hf).aestronglyMeasurable
    rw [eLpNorm_exponent_top hy, eLpNormEssSup_eq_essSup_eNorm, essSup_eq_iSup_rat]
    refine iSup_congr fun q ↦ ?_
    have hSq : MeasurableSet {x : ℝ | ENNReal.ofReal (q : ℝ) < ‖νHat y x - f x‖ₑ} :=
      measurableSet_lt measurable_const ((hν.comp measurable_prodMk_left).sub hf).eNorm
    rw [show (fun x ↦ {p : (Fin n → ℝ) × ℝ | ENNReal.ofReal (q : ℝ) <
          ‖νHat p.1 p.2 - f p.2‖ₑ}.indicator (1 : (Fin n → ℝ) × ℝ → ℝ≥0∞) (y, x)) =
        {x : ℝ | ENNReal.ofReal (q : ℝ) < ‖νHat y x - f x‖ₑ}.indicator 1 by
          ext x; by_cases hx : ENNReal.ofReal (q : ℝ) < ‖νHat y x - f x‖ₑ <;> simp [hx],
      lintegral_indicator_one hSq]]
  exact Measurable.iSup fun q ↦ Measurable.ite (measurableSet_eq_fun ((measurable_const.indicator
    (measurableSet_lt measurable_const hsub.eNorm)).lintegral_prod_right') measurable_const)
    measurable_const measurable_const
/-- `L^\infty([0, 1])` loss measurability when `f` is `AEStronglyMeasurable` on `[0, 1]`. -/
theorem measurable_eLpNorm_restrict_Icc_of_ae {n : ℕ} {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat))
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Measurable fun y ↦
      eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [show (fun y ↦ eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      fun y ↦ eLpNorm (fun x ↦ νHat y x - hf.mk f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) from
    funext fun y ↦ eLpNorm_congr_ae (hf.ae_eq_mk.mono fun x hx ↦ by simp [hx])]
  exact measurable_eLpNorm_restrict_Icc hν hf.measurable_mk

/-- Bridge from an integrable real upper bound `g` to `l2RiskOnUnit`. -/
theorem l2RiskOnUnit_le_of_integrable {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g μ)
    (hgnn : ∀ᵐ y ∂μ, 0 ≤ g y) (hbound : ∀ᵐ y ∂μ, (∫⁻ x in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((νHat y x - f x) ^ 2)) ≤ ENNReal.ofReal (g y)) :
    l2RiskOnUnit μ νHat f ≤ ENNReal.ofReal (∫ y, g y ∂μ) := by
  rw [l2RiskOnUnit_def, ofReal_integral_eq_lintegral_ofReal hg hgnn]; exact lintegral_mono_ae hbound
/-- Exact Bochner-integral identity for `l2RiskOnUnit` under inner and outer integrability. -/
theorem l2RiskOnUnit_eq_of_integrable {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (h_inner : ∀ᵐ y ∂μ, IntegrableOn (fun x ↦ (νHat y x - f x) ^ 2) (Set.Icc (0 : ℝ) 1))
    (h_outer : Integrable (fun y ↦ ∫ x in Set.Icc (0 : ℝ) 1, (νHat y x - f x) ^ 2) μ) :
    l2RiskOnUnit μ νHat f = ENNReal.ofReal
      (∫ y, (∫ x in Set.Icc (0 : ℝ) 1, (νHat y x - f x) ^ 2) ∂μ) := by
  rw [l2RiskOnUnit_def, ofReal_integral_eq_lintegral_ofReal h_outer (ae_of_all _ fun _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  exact lintegral_congr_ae (h_inner.mono fun y hy ↦ (ofReal_integral_eq_lintegral_ofReal hy
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm)
/-- Bridge from an integrable real upper bound `g` to `lInfRiskOnUnit`. -/
theorem lInfRiskOnUnit_le_of_integrable {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g μ)
    (hgnn : ∀ᵐ y ∂μ, 0 ≤ g y) (hbound : ∀ᵐ y ∂μ, eLpNorm (fun x ↦ νHat y x - f x) ⊤
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (g y)) :
    lInfRiskOnUnit μ νHat f ≤ ENNReal.ofReal (∫ y, g y ∂μ) := by
  rw [lInfRiskOnUnit_def, ofReal_integral_eq_lintegral_ofReal hg hgnn]
  exact lintegral_mono_ae hbound
/-- Exact Bochner-integral identity for `lInfRiskOnUnit`. -/
theorem lInfRiskOnUnit_eq_of_integrable {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (h_mem : ∀ᵐ y ∂μ, MemLp (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (h_outer : Integrable (fun y ↦
      (eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal) μ) :
    lInfRiskOnUnit μ νHat f = ENNReal.ofReal (∫ y,
      (eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ∂μ) := by
  rw [lInfRiskOnUnit_def, ofReal_integral_eq_lintegral_ofReal h_outer (ae_of_all _ fun _ ↦
    ENNReal.toReal_nonneg)]
  exact lintegral_congr_ae (h_mem.mono fun y hy ↦ (ENNReal.ofReal_toReal hy.ne).symm)
private lemma l2RiskOnUnit_zero_le_one {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) :
    l2RiskOnUnit μ 0 f ≤ 1 := by
  rw [l2RiskOnUnit_def]
  refine (lintegral_mono fun _ ↦ (setLIntegral_mono' measurableSet_Icc fun x hx ↦
    ENNReal.ofReal_le_one.mpr (by
      simp only [Pi.zero_apply, zero_sub, neg_sq]; rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hf.2 x hx).1],
        (hf.2 x hx).2⟩) 2).trans_eq (one_pow 2))).trans_eq
    (by rw [setLIntegral_const, one_mul, Real.volume_Icc, sub_zero, ENNReal.ofReal_one])).trans
    (by simp)
private lemma lInfRiskOnUnit_zero_le_one {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) :
    lInfRiskOnUnit μ 0 f ≤ 1 := by
  rw [lInfRiskOnUnit_def]
  have hfa := hf.1.contDiffOn.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hinner : ∀ y : Fin n → ℝ, eLpNorm (fun x ↦ (0 : (Fin n → ℝ) → ℝ → ℝ) y x - f x) ⊤
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ 1 := fun y ↦ by
    rw [show (fun x ↦ (0 : (Fin n → ℝ) → ℝ → ℝ) y x - f x) = -f by ext x; simp,
      eLpNorm_neg, eLpNorm_exponent_top hfa]
    exact eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      Real.eNorm_eq_ofReal_abs (f x) ▸ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (abs_le.mpr ⟨by linarith [(hf.2 x hx).1], (hf.2 x hx).2⟩))
  exact (lintegral_mono hinner).trans (by simp)
/-- Trivial upper bound `speckleMinimaxRiskL2 ≤ 1` obtained via the zero estimator. -/
theorem speckleMinimaxRiskL2_le_one (n : ℕ) (σ : ℝ) {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) :
    speckleMinimaxRiskL2 n σ h_low β L ≤ 1 :=
  iInf₂_le_of_le (0 : (Fin n → ℝ) → ℝ → ℝ) measurable_const
    (iSup₂_le fun f hf ↦ l2RiskOnUnit_zero_le_one (speckleSampleMeasure n σ f) hh₀ hf)
/-- Trivial upper bound `speckleMinimaxRiskLInf ≤ 1` obtained via the zero estimator. -/
theorem speckleMinimaxRiskLInf_le_one (n : ℕ) (σ : ℝ) {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) :
    speckleMinimaxRiskLInf n σ h_low β L ≤ 1 :=
  iInf₂_le_of_le (0 : (Fin n → ℝ) → ℝ → ℝ) measurable_const
    (iSup₂_le fun f hf ↦ lInfRiskOnUnit_zero_le_one (speckleSampleMeasure n σ f) hh₀ hf)
/-- Trivial upper bound `additiveMinimaxRiskL2 ≤ 1` obtained via the zero estimator. -/
theorem additiveMinimaxRiskL2_le_one (n : ℕ) (σ : ℝ) {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) :
    additiveMinimaxRiskL2 n σ h_low β L ≤ 1 :=
  iInf₂_le_of_le (0 : (Fin n → ℝ) → ℝ → ℝ) measurable_const
    (iSup₂_le fun f hf ↦ l2RiskOnUnit_zero_le_one (additiveSampleMeasure n σ f) hh₀ hf)
/-- Trivial upper bound `additiveMinimaxRiskLInf ≤ 1` obtained via the zero estimator. -/
theorem additiveMinimaxRiskLInf_le_one (n : ℕ) (σ : ℝ) {h_low β L : ℝ} (hh₀ : 0 ≤ h_low) :
    additiveMinimaxRiskLInf n σ h_low β L ≤ 1 :=
  iInf₂_le_of_le (0 : (Fin n → ℝ) → ℝ → ℝ) measurable_const
    (iSup₂_le fun f hf ↦ lInfRiskOnUnit_zero_le_one (additiveSampleMeasure n σ f) hh₀ hf)
end LossesAndRisks

/-! ### 4. Risk Monotonicity in Additive Noise Level (`lem:risk:monotonicity`) -/
section RiskMonotonicity

private lemma pi_conv_pi {n : ℕ} (μ₁ μ₂ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)] :
    (Measure.pi μ₁) ∗ (Measure.pi μ₂) = Measure.pi fun i ↦ (μ₁ i) ∗ (μ₂ i) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  rw [Measure.conv, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ₁ μ₂).map_eq,
    Measure.map_map (by fun_prop) e.measurable]
  let g : Fin n → ℝ × ℝ → ℝ := fun _ q ↦ q.1 + q.2
  change (Measure.pi fun i ↦ (μ₁ i).prod (μ₂ i)).map (fun z i ↦ g i (z i)) = _
  rw [Measure.pi_map_pi (f := g) (fun _ ↦ (measurable_fst.add measurable_snd).aemeasurable)]
  rfl
/-- Additive Gaussian convolution identity for `speckleSampleMeasure`. -/
theorem speckleSampleMeasure_conv_gaussianReal {n : ℕ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (f : ℝ → ℝ) :
    speckleSampleMeasure n σ₁ f ∗ (Measure.pi fun _ : Fin n ↦ gaussianReal 0
        (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) =
      speckleSampleMeasure n σ₂ f := by
  rw [speckleSampleMeasure_def, speckleSampleMeasure_def, pi_conv_pi]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_conv_gaussianReal, zero_add]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective (by simp [coe_speckleVariance]))
/-- Additive Gaussian convolution identity for `additiveSampleMeasure`. -/
theorem additiveSampleMeasure_conv_gaussianReal {n : ℕ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (f : ℝ → ℝ) :
    additiveSampleMeasure n σ₁ f ∗ (Measure.pi fun _ : Fin n ↦ gaussianReal 0
        (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) =
      additiveSampleMeasure n σ₂ f := by
  rw [additiveSampleMeasure_def, additiveSampleMeasure_def, pi_conv_pi]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_conv_gaussianReal, add_zero]
  exact congrArg (gaussianReal _) (NNReal.coe_injective (by simp))
private def clampInterval (a t : ℝ) : ℝ := max a (min 1 t)
private lemma abs_clampInterval_le {a : ℝ} (ha : a ≤ 1) (t : ℝ) :
    |clampInterval a t| ≤ max |a| 1 := by
  have h1 : a ≤ clampInterval a t := le_max_left _ _
  have h2 : clampInterval a t ≤ 1 := max_le ha (min_le_left _ _)
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| 1], by linarith [le_max_right |a| 1]⟩
private lemma abs_clampInterval_sub_le {a y : ℝ} (hy₁ : a ≤ y) (hy₂ : y ≤ 1) (t : ℝ) :
    |clampInterval a t - y| ≤ |t - y| := by
  simp only [clampInterval]; rcases le_or_gt t a with hta | hat
  · rw [min_eq_right (hta.trans (hy₁.trans hy₂)), max_eq_left hta,
      abs_of_nonpos (sub_nonpos.mpr hy₁), abs_of_nonpos (sub_nonpos.mpr (hta.trans hy₁))]; linarith
  · rcases le_or_gt t 1 with ht1 | h1t
    · rw [min_eq_right ht1, max_eq_right hat.le]
    · rw [min_eq_left h1t.le, max_eq_right (hy₁.trans hy₂), abs_of_nonneg (sub_nonneg.mpr hy₂),
        abs_of_nonneg (sub_nonneg.mpr (hy₂.trans h1t.le))]; linarith
private lemma measurable_clampInterval (a : ℝ) : Measurable (clampInterval a) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable
private def clampedAvgEstimator {n : ℕ} (a : ℝ) (νHat : (Fin n → ℝ) → ℝ → ℝ)
    (γ : Measure (Fin n → ℝ)) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, clampInterval a (νHat (y + ω) x) ∂γ
private lemma measurable_clampedAvgEstimator {n : ℕ} (a : ℝ) {νHat : (Fin n → ℝ) → ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) (γ : Measure (Fin n → ℝ)) [SFinite γ] :
    Measurable (Function.uncurry (clampedAvgEstimator a νHat γ)) :=
  ((measurable_clampInterval a).comp (hν.comp (((measurable_fst.comp measurable_fst).add
    measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable
private lemma integrable_clamped_slice {n : ℕ} {a : ℝ} (ha : a ≤ 1)
    {νHat : (Fin n → ℝ) → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat))
    (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ] (y : Fin n → ℝ) (x : ℝ) :
    Integrable (fun ω ↦ clampInterval a (νHat (y + ω) x)) γ :=
  Integrable.of_bound ((measurable_clampInterval a).comp (hν.comp
    ((measurable_const_add y).prodMk measurable_const))).aestronglyMeasurable (max |a| 1)
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_clampInterval_le ha _)
private lemma l2RiskOnUnit_clampedAvg_le {n : ℕ} {μ₁ μ₂ γ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure γ] (hconv : μ₁ ∗ γ = μ₂) {h_low β L : ℝ}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat))
    {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) :
    l2RiskOnUnit μ₁ (clampedAvgEstimator (min h_low 1) νHat γ) f ≤ l2RiskOnUnit μ₂ νHat f := by
  set a : ℝ := min h_low 1; have ha : a ≤ 1 := min_le_right h_low 1
  let h : (Fin n → ℝ) → ℝ → ℝ := fun z x ↦ clampInterval a (νHat z x)
  have hh : Measurable (Function.uncurry h) := (measurable_clampInterval a).comp hν
  have hfa := hf.1.contDiffOn.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  let f' : ℝ → ℝ := hfa.mk f; have hf'm : Measurable f' := hfa.measurable_mk
  have hf_ae : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f' := hfa.ae_eq_mk
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hpt : ∀ (y : Fin n → ℝ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ENNReal.ofReal ((clampedAvgEstimator a νHat γ y x - f x) ^ 2) ≤
        ∫⁻ ω, ENNReal.ofReal ((h (y + ω) x - f x) ^ 2) ∂γ := fun y x _ ↦ by
    have h2 : Integrable (fun ω ↦ (h (y + ω) x - f x) ^ 2) γ := Integrable.of_bound (((hh.comp
      ((measurable_const_add y).prodMk measurable_const)).sub measurable_const).pow_const
      2).aestronglyMeasurable ((max |a| 1 + |f x|) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (abs_clampInterval_le ha _) le_rfl)) 2)
    have hm : clampedAvgEstimator a νHat γ y x - f x = ∫ ω, (h (y + ω) x - f x) ∂γ := by
      rw [integral_sub (integrable_clamped_slice ha hν γ y x) (integrable_const (f x)),
        integral_const, probReal_univ, one_smul]; rfl
    have hj := (Even.convexOn_pow (by decide : Even 2)).map_integral_le (g := fun t : ℝ ↦ t ^ 2)
      (f := fun ω ↦ h (y + ω) x - f x) (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _
      fun _ ↦ Set.mem_univ _) ((integrable_clamped_slice ha hν γ y x).sub (integrable_const _)) h2
    rw [← hm] at hj
    exact (ENNReal.ofReal_le_ofReal hj).trans_eq
      (ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ sq_nonneg _))
  let G := fun z ↦ ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((h z x - f' x) ^ 2)
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp
    ((hh.sub (hf'm.comp measurable_snd)).pow_const 2)).lintegral_prod_right'
  calc l2RiskOnUnit μ₁ (clampedAvgEstimator a νHat γ) f
      ≤ ∫⁻ y, (∫⁻ ω, G (y + ω) ∂γ) ∂μ₁ := by
        rw [l2RiskOnUnit_def]; exact lintegral_mono fun y ↦
          ((setLIntegral_mono' measurableSet_Icc fun x hx ↦ hpt y x hx).trans_eq (lintegral_congr_ae
            (hf_ae.mono fun x hx ↦ by dsimp; rw [hx]))).trans_eq (lintegral_lintegral_swap
              (ENNReal.measurable_ofReal.comp (((hh.comp (((measurable_const_add y).comp
                measurable_snd).prodMk measurable_fst)).sub (hf'm.comp measurable_fst)).pow_const
                  2)).aemeasurable)
    _ = ∫⁻ z, G z ∂(μ₁ ∗ γ) := (Measure.lintegral_conv hGm).symm
    _ = ∫⁻ z, (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((h z x - f x) ^ 2)) ∂μ₂ := by
        rw [hconv]
        exact lintegral_congr fun z ↦ lintegral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp; rw [hx])
    _ ≤ l2RiskOnUnit μ₂ νHat f := lintegral_mono fun z ↦ setLIntegral_mono' measurableSet_Icc
        fun x hx ↦ ENNReal.ofReal_le_ofReal (by
          have hfx := hf.2 x hx; have habs := abs_clampInterval_sub_le
            (min_le_left h_low 1 |>.trans hfx.1) hfx.2 (νHat z x)
          rw [← sq_abs, ← sq_abs (νHat z x - f x)]; gcongr)
private lemma lInfRiskOnUnit_clampedAvg_le {n : ℕ} {μ₁ μ₂ γ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure γ] (hconv : μ₁ ∗ γ = μ₂) {h_low β L : ℝ}
    {νHat : (Fin n → ℝ) → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat))
    {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) :
    lInfRiskOnUnit μ₁ (clampedAvgEstimator (min h_low 1) νHat γ) f ≤
      lInfRiskOnUnit μ₂ νHat f := by
  set a : ℝ := min h_low 1; have ha : a ≤ 1 := min_le_right h_low 1
  let h : (Fin n → ℝ) → ℝ → ℝ := fun z x ↦ clampInterval a (νHat z x)
  have hh : Measurable (Function.uncurry h) := (measurable_clampInterval a).comp hν
  have hfa := hf.1.contDiffOn.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  let f' : ℝ → ℝ := hfa.mk f; have hf'm : Measurable f' := hfa.measurable_mk
  have hf_ae : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f' := hfa.ae_eq_mk
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let M : (Fin n → ℝ) → ℝ≥0∞ := fun z ↦ eLpNorm (fun x ↦ h z x - f' x) ⊤ ν₀
  have hMm : Measurable M := measurable_eLpNorm_restrict_Icc hh hf'm
  have hin : ∀ y : Fin n → ℝ, eLpNorm (fun x ↦ clampedAvgEstimator a νHat γ y x - f x) ⊤ ν₀ ≤
      ∫⁻ ω, M (y + ω) ∂γ := fun y ↦ by
    have hcongr : eLpNorm (fun x ↦ clampedAvgEstimator a νHat γ y x - f x) ⊤ ν₀ =
        eLpNorm (fun x ↦ clampedAvgEstimator a νHat γ y x - f' x) ⊤ ν₀ :=
      eLpNorm_congr_ae (hf_ae.mono fun x hx ↦ show clampedAvgEstimator a νHat γ y x - f x =
        clampedAvgEstimator a νHat γ y x - f' x by rw [hx])
    have hy_a : AEStronglyMeasurable (fun x ↦ clampedAvgEstimator a νHat γ y x - f' x) ν₀ :=
      (((measurable_clampedAvgEstimator a hν γ).comp measurable_prodMk_left).sub
        hf'm).aestronglyMeasurable
    rw [hcongr, eLpNorm_exponent_top hy_a]
    let E : Set ((Fin n → ℝ) × ℝ) := {p | M (y + p.1) < ‖h (y + p.1) p.2 - f' p.2‖ₑ}
    have hEm : MeasurableSet E := measurableSet_lt (hMm.comp ((measurable_const_add y).comp
      measurable_fst)) (((hh.comp (((measurable_const_add y).comp measurable_fst).prodMk
      measurable_snd)).sub (hf'm.comp measurable_snd)).eNorm)
    have hsl : ∀ ω : Fin n → ℝ, ν₀ (Prod.mk ω ⁻¹' E) = 0 := fun ω ↦ by
      have hms : AEStronglyMeasurable (fun x ↦ h (y + ω) x - f' x) ν₀ :=
        ((hh.comp (measurable_const.prodMk measurable_id)).sub hf'm).aestronglyMeasurable
      have hae : ∀ᵐ x ∂ν₀, ‖h (y + ω) x - f' x‖ₑ ≤ M (y + ω) := by
        simpa only [M, eLpNorm_exponent_top hms, eLpNormEssSup_eq_essSup_eNorm] using
          ENNReal.ae_le_essSup (μ := ν₀) fun x ↦ ‖h (y + ω) x - f' x‖ₑ
      simpa only [ae_iff, not_le, E, Set.preimage_ofPred_eq, Set.mem_ofPred_eq] using hae
    have hsx : ∀ᵐ x ∂ν₀, γ {ω | (ω, x) ∈ E} = 0 := by
      have hp0 : (γ.prod ν₀) E = 0 := by
        rw [Measure.prod_apply hEm, lintegral_congr fun ω ↦ hsl ω, lintegral_zero]
      rw [Measure.prod_apply_symm hEm] at hp0
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hEm)).mp hp0
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hsx.mono fun x hxn ↦ ?_)
    have haω : ∀ᵐ ω ∂γ, ‖h (y + ω) x - f' x‖ₑ ≤ M (y + ω) := by
      simpa only [ae_iff, not_le, E, Set.mem_ofPred_eq] using hxn
    have hin_n : Integrable (fun ω ↦ ‖h (y + ω) x - f' x‖) γ := ((integrable_clamped_slice ha
      hν γ y x).sub (integrable_const (f' x))).norm.congr (ae_of_all _ fun _ ↦ rfl)
    have hmx : clampedAvgEstimator a νHat γ y x - f' x = ∫ ω, (h (y + ω) x - f' x) ∂γ := by
      rw [integral_sub (integrable_clamped_slice ha hν γ y x) (integrable_const (f' x)),
        integral_const, probReal_univ, one_smul]; rfl
    calc ‖clampedAvgEstimator a νHat γ y x - f' x‖ₑ
        ≤ ENNReal.ofReal (∫ ω, ‖h (y + ω) x - f' x‖ ∂γ) := by
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, hmx]
          exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ ω, ‖h (y + ω) x - f' x‖ₑ ∂γ := by
          rw [ofReal_integral_eq_lintegral_ofReal hin_n (ae_of_all _ fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ∫⁻ ω, M (y + ω) ∂γ := lintegral_mono_ae haω
  calc lInfRiskOnUnit μ₁ (clampedAvgEstimator a νHat γ) f
      ≤ ∫⁻ y, (∫⁻ ω, M (y + ω) ∂γ) ∂μ₁ := lintegral_mono hin
    _ = ∫⁻ z, M z ∂(μ₁ ∗ γ) := (Measure.lintegral_conv hMm).symm
    _ = ∫⁻ z, eLpNorm (fun x ↦ h z x - f x) ⊤ ν₀ ∂μ₂ := by
        rw [hconv]
        exact lintegral_congr fun z ↦ eLpNorm_congr_ae (hf_ae.mono fun x hx ↦ by dsimp; rw [hx])
    _ ≤ lInfRiskOnUnit μ₂ νHat f := lintegral_mono fun z ↦ eLpNorm_mono_ae
        (((hh.comp (measurable_const.prodMk measurable_id)).sub hf'm).aestronglyMeasurable.congr
          (hf_ae.symm.mono fun x hx ↦ show h z x - f' x = h z x - f x by rw [hx]))
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
          have hfx := hf.2 x hx; simpa only [Real.norm_eq_abs] using abs_clampInterval_sub_le
            (min_le_left h_low 1 |>.trans hfx.1) hfx.2 (νHat z x))

private lemma l2MonoHelper {n : ℕ} {M₁ M₂ : (ℝ → ℝ) → Measure (Fin n → ℝ)} {h_low β L : ℝ}
    (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ] (hconv : ∀ f, M₁ f ∗ γ = M₂ f) :
    (⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈
      boundedHolderClass h_low β L, l2RiskOnUnit (M₁ f) νHat f) ≤ ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
        (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
          l2RiskOnUnit (M₂ f) νHat f :=
  le_iInf₂ fun νHat hν ↦ iInf₂_le_of_le (clampedAvgEstimator (min h_low 1) νHat γ)
    (measurable_clampedAvgEstimator (min h_low 1) hν γ)
    (iSup₂_mono fun f hf ↦ l2RiskOnUnit_clampedAvg_le (hconv f) hν hf)
private lemma lInfMonoHelper {n : ℕ} {M₁ M₂ : (ℝ → ℝ) → Measure (Fin n → ℝ)} {h_low β L : ℝ}
    (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ] (hconv : ∀ f, M₁ f ∗ γ = M₂ f) :
    (⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈
      boundedHolderClass h_low β L, lInfRiskOnUnit (M₁ f) νHat f) ≤ ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ)
        (_ : Measurable (Function.uncurry νHat)), ⨆ f ∈ boundedHolderClass h_low β L,
          lInfRiskOnUnit (M₂ f) νHat f :=
  le_iInf₂ fun νHat hν ↦ iInf₂_le_of_le (clampedAvgEstimator (min h_low 1) νHat γ)
    (measurable_clampedAvgEstimator (min h_low 1) hν γ)
    (iSup₂_mono fun f hf ↦ lInfRiskOnUnit_clampedAvg_le (hconv f) hν hf)
/-- **Speckle $L^2$ minimax risk monotonicity**. -/
theorem speckleMinimaxRiskL2_mono {n : ℕ} {σ₁ σ₂ h_low β L : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    speckleMinimaxRiskL2 n σ₁ h_low β L ≤ speckleMinimaxRiskL2 n σ₂ h_low β L :=
  l2MonoHelper (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2)
    (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) (speckleSampleMeasure_conv_gaussianReal hσ₁ hσ)
/-- **Speckle $L^\infty$ minimax risk monotonicity**. -/
theorem speckleMinimaxRiskLInf_mono {n : ℕ} {σ₁ σ₂ h_low β L : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    speckleMinimaxRiskLInf n σ₁ h_low β L ≤ speckleMinimaxRiskLInf n σ₂ h_low β L :=
  lInfMonoHelper (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2)
    (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) (speckleSampleMeasure_conv_gaussianReal hσ₁ hσ)
/-- **Additive $L^2$ minimax risk monotonicity**. -/
theorem additiveMinimaxRiskL2_mono {n : ℕ} {σ₁ σ₂ h_low β L : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    additiveMinimaxRiskL2 n σ₁ h_low β L ≤ additiveMinimaxRiskL2 n σ₂ h_low β L :=
  l2MonoHelper (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2)
    (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) (additiveSampleMeasure_conv_gaussianReal hσ₁ hσ)
/-- **Additive $L^\infty$ minimax risk monotonicity**. -/
theorem additiveMinimaxRiskLInf_mono {n : ℕ} {σ₁ σ₂ h_low β L : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    additiveMinimaxRiskLInf n σ₁ h_low β L ≤ additiveMinimaxRiskLInf n σ₂ h_low β L :=
  lInfMonoHelper (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2)
    (sub_nonneg.mpr (sq_le_sq' (by linarith) hσ)))) (additiveSampleMeasure_conv_gaussianReal hσ₁ hσ)
end RiskMonotonicity

/-! ### 5. Sub-Gaussian and Sub-Exponential Orlicz Calculus -/
section OrliczCalculus
/-- Standard normal random variable `N(0, 1)` has `ψ_2`-Orlicz norm at most `2`. -/
theorem standardNormal_orliczPsi2_bound :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id (gaussianReal 0 1) ≤ ENNReal.ofReal 2 ∧
      orliczPsiNorm 2 id (gaussianReal 0 1) ≤ 2 := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2))) (gaussianReal 0 1) :=
    by simpa [integrableExpSet] using
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / 4)).mpr (by norm_num)
  have hmgf : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) ∂gaussianReal 0 1 = Real.sqrt 2 := by
    have h := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := 1 / 4) (by norm_num)
    simp only [mgf] at h; rw [h, show (1 - 2 * (1 / 4 : ℝ) * 1) = (2 : ℝ)⁻¹ by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, ← Real.sqrt_eq_rpow]
  have hfun : (fun x : ℝ ↦ Real.exp (x ^ 2 / 4) - 1) =
      fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) - 1 := by ext x; ring_nf
  have hmod : ∫⁻ x : ℝ, expPowerYoung 2 (‖(id : ℝ → ℝ) x‖₊ / 2) ∂gaussianReal 0 1 ≤ 1 := by
    have hv : ∫ x : ℝ, (Real.exp (x ^ 2 / 4) - 1) ∂gaussianReal 0 1 = Real.sqrt 2 - 1 := by
      rw [hfun, integral_sub hint (integrable_const 1), hmgf, integral_const, probReal_univ,
        one_smul]
    have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show ∫⁻ x : ℝ, expPowerYoung 2 (‖(id : ℝ → ℝ) x‖₊ / 2) ∂gaussianReal 0 1 =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2 / 4) - 1) ∂gaussianReal 0 1 from lintegral_congr
      fun x ↦ by rw [expPowerYoung_apply, id_eq, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, Real.rpow_two, div_pow, sq_abs]; norm_num,
      ← ofReal_integral_eq_lintegral_ofReal (hfun ▸ hint.sub (integrable_const 1))
        (ae_of_all _ fun _ ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id (gaussianReal 0 1) ≤
      ENNReal.ofReal 2 := (show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by simp) ▸
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung one_le_two)
      aestronglyMeasurable_id (by norm_num : (0 : ℝ≥0) < 2)).mpr hmod
  exact ⟨he, (orliczPsiNorm_def 2 id (gaussianReal 0 1)).symm ▸
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal zero_le_two)⟩
private lemma eLuxemburgNorm_id_map {Ω : Type*} [MeasurableSpace Ω] {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : Measurable Φ) {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) :
    MeasureTheory.eLuxemburgNorm Φ id (μ.map X) = MeasureTheory.eLuxemburgNorm Φ X μ := by
  simp only [MeasureTheory.eLuxemburgNorm_def]
  congr 1; funext c
  congr 1; funext _
  rw [lintegral_map' (f := fun x : ℝ ↦ Φ (‖id x‖₊ / c))
    (hΦ.comp (measurable_id.nnNorm.div_const c)).aemeasurable hX]
  rfl
/-- Explicit `ψ_2`-Orlicz scaling for `gaussianReal 0 v`. -/
theorem eLuxemburgNorm_expPowerYoung_two_gaussianReal_le (v : ℝ≥0) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id (gaussianReal 0 v) ≤
      ENNReal.ofReal (2 * Real.sqrt (v : ℝ)) := by
  have hm : gaussianReal 0 v = (gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg).symm)
  rw [hm, eLuxemburgNorm_id_map (isYoungFunction_expPowerYoung one_le_two).measurable (by fun_prop),
    show (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) = (Real.sqrt (v : ℝ)) • (id : ℝ → ℝ) by ext z; simp,
    MeasureTheory.eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero two_pos),
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (2 : ℝ),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left standardNormal_orliczPsi2_bound.1 zero_le
/-- Real-valued `ψ_2`-Orlicz norm bound for `gaussianReal 0 v`. -/
theorem orliczPsiNorm_two_gaussianReal_le (v : ℝ≥0) :
    orliczPsiNorm 2 id (gaussianReal 0 v) ≤ 2 * Real.sqrt (v : ℝ) :=
  (orliczPsiNorm_def 2 (id : ℝ → ℝ) (gaussianReal 0 v)).symm ▸ (ENNReal.toReal_mono
    ENNReal.ofReal_ne_top (eLuxemburgNorm_expPowerYoung_two_gaussianReal_le v)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
/-- Any random variable with law `gaussianReal 0 v` has `ψ_2` norm at most `2 * √v`. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_of_hasLaw_gaussianReal {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤
      ENNReal.ofReal (2 * Real.sqrt (v : ℝ)) := by
  rw [← eLuxemburgNorm_id_map (isYoungFunction_expPowerYoung one_le_two).measurable hX.aemeasurable,
    hX.map_eq]; exact eLuxemburgNorm_expPowerYoung_two_gaussianReal_le v
/-- **Squaring identity (extended Luxemburg form)**:
`‖X^2‖_{ψ_1}^{ext} = (‖X‖_{ψ_2}^{ext})^2` unconditionally. -/
theorem eLuxemburgNorm_expPowerYoung_one_sq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω ^ 2) μ =
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ^ 2 := by
  have hmod : ∀ (c : ℝ≥0) (ω : Ω),
      expPowerYoung 1 (‖X ω ^ 2‖₊ / c ^ 2) = expPowerYoung 2 (‖X ω‖₊ / c) := fun c ω ↦ by
    simp only [expPowerYoung_apply, NNReal.coe_div, NNReal.coe_pow, coe_nnNorm,
      Real.norm_eq_abs, abs_pow, Real.rpow_one, Real.rpow_two, div_pow]
  refine le_antisymm ?_ ?_
  · have hs : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω ^ 2) μ ^ (1 / 2 : ℝ) ≤
        MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ := by
      conv_rhs => rw [MeasureTheory.eLuxemburgNorm_def]
      refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
      have hle : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω ^ 2) μ ≤
          (c : ℝ≥0∞) ^ (2 : ℝ) := by
        rw [show (c : ℝ≥0∞) ^ (2 : ℝ) = ((c ^ 2 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_pow]; norm_cast,
          MeasureTheory.eLuxemburgNorm_def]
        exact le_trans (iInf_le _ (c ^ 2)) (le_trans (iInf_le _ (pow_pos hc 2))
          (iInf_le _ (by simpa only [hmod c] using hint)))
      exact (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq
        (by rw [← ENNReal.rpow_mul]; norm_num)
    have hq := ENNReal.rpow_le_rpow hs zero_le_two
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_two] at hq
  · simp_rw [MeasureTheory.eLuxemburgNorm_def]
    refine le_iInf fun d ↦ le_iInf fun hd ↦ le_iInf fun hint ↦ ?_
    set c : ℝ≥0 := NNReal.sqrt d; have hcd : c ^ 2 = d := NNReal.sq_sqrt d
    exact (pow_le_pow_left' (le_trans (iInf_le _ c) (le_trans (iInf_le _ (NNReal.sqrt_pos.mpr hd))
      (iInf_le _ (by simpa only [← hmod c, hcd] using hint)))) 2).trans_eq
      (by rw [← ENNReal.coe_pow, hcd])
/-- Finiteness of the `ψ_1` Luxemburg norm of `X^2` is equivalent to finiteness of the `ψ_2`
Luxemburg norm of `X`. -/
theorem eLuxemburgNorm_expPowerYoung_one_sq_ne_top_iff {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω ^ 2) μ ≠ ⊤ ↔
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ⊤ := by
  rw [eLuxemburgNorm_expPowerYoung_one_sq, ne_eq, ENNReal.pow_eq_top_iff]
  simp
/-- **Orlicz squaring identity**: `‖X^2‖_{ψ_1} = ‖X‖_{ψ_2}^2`. -/
theorem orliczPsiNorm_one_sq_eq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    orliczPsiNorm 1 (fun ω ↦ X ω ^ 2) μ = orliczPsiNorm 2 X μ ^ 2 := by
  rw [orliczPsiNorm_def, orliczPsiNorm_def, eLuxemburgNorm_expPowerYoung_one_sq, ENNReal.toReal_pow]
/-- **Product of sub-Gaussian variables**:
`X * Y` has finite `ψ_1` norm and `‖X * Y‖_{ψ_1} ≤ ‖X‖_{ψ_2} * ‖Y‖_{ψ_2}`. -/
theorem orliczPsiNorm_one_mul_le_of_finite {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {μ : Measure Ω} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ⊤)
    (hYfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Y μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω * Y ω) μ ≠ ⊤ ∧
      orliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ orliczPsiNorm 2 X μ * orliczPsiNorm 2 Y μ :=
  ⟨((eLuxemburgNorm_expPowerYoung_one_mul_le hX hY).trans_lt
      (ENNReal.mul_lt_top hXfin.lt_top hYfin.lt_top)).ne,
    orliczPsiNorm_one_mul_le hX hY hXfin hYfin⟩
private lemma eLuxemburgNorm_expPowerYoung_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (c : ℝ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun _ ↦ c) μ ≤
      ENNReal.ofReal (|c| / Real.log 2 ^ (1 / p)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_div, ENNReal.ofReal_zero]
    exact (MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero hp) μ).le
  · have hlog2 := Real.log_pos one_lt_two
    have hrp : 0 < |c| / Real.log 2 ^ (1 / p) := by positivity
    set r := Real.toNNReal (|c| / Real.log 2 ^ (1 / p))
    have hr : (r : ℝ) = |c| / Real.log 2 ^ (1 / p) := Real.coe_toNNReal _ hrp.le
    have hpt : ∀ _ : Ω, expPowerYoung p (‖c‖₊ / r) ≤ 1 := fun _ ↦ by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hr,
        div_div_cancel₀ (abs_pos.2 hc).ne', ← Real.rpow_mul hlog2.le, one_div_mul_cancel hp.ne',
        Real.rpow_one, Real.exp_log zero_lt_two]; norm_num
    rw [← hr, ENNReal.ofReal_coe_nnreal, MeasureTheory.eLuxemburgNorm_def]
    exact iInf₂_le_of_le r (Real.toNNReal_pos.2 hrp)
      (iInf_le _ ((lintegral_mono hpt).trans (by simp)))
private lemma integral_abs_le_orliczPsiNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≠ ⊤) :
    Integrable X μ ∧ ∫ ω, |X ω| ∂μ ≤ orliczPsiNorm p X μ := by
  have hY := isYoungFunction_expPowerYoung hp; have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ) 0 with h0 | hne0
  · have hae0 := (MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero hY hX).1 h0
    rw [integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ by simp [hω]), orliczPsiNorm_def, h0,
      ENNReal.toReal_zero]; exact ⟨(integrable_zero _ _ _).congr hae0.symm, le_rfl⟩
  · lift MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ to ℝ≥0 using hfin with c hc
    have hcp : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hne0); have hcr : (0 : ℝ) < c := hcp
    have hrpow_le : ∫⁻ ω, ENNReal.ofReal ((|X ω| / c) ^ p) ∂μ ≤ 1 := (lintegral_mono fun ω ↦
      ENNReal.ofReal_le_ofReal (by simpa only [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm,
        Real.norm_eq_abs] using (by linarith [Real.add_one_le_exp ((|X ω| / c) ^ p)] :
          (|X ω| / c) ^ p ≤ Real.exp ((|X ω| / c) ^ p) - 1))).trans
      ((MeasureTheory.eLuxemburgNorm_le_coe_iff hY hX hcp).1 hc.symm.le)
    have hrpow_int : Integrable (fun ω ↦ (|X ω| / c) ^ p) μ :=
      (lintegral_ofReal_ne_top_iff_integrable (hX.norm.aemeasurable.div_const c |>.pow_const
        p).aestronglyMeasurable (ae_of_all _ fun _ ↦ Real.rpow_nonneg
        (div_nonneg (abs_nonneg _) hcr.le) p)).1 (hrpow_le.trans_lt ENNReal.one_lt_top).ne
    have hdiv_int : Integrable (fun ω ↦ |X ω| / (c : ℝ)) μ := ((integrable_const (1 : ℝ)).add
      hrpow_int).mono' (hX.norm.aemeasurable.div_const c).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have hu0 : 0 ≤ |X ω| / (c : ℝ) := div_nonneg (abs_nonneg _) hcr.le
        rw [Real.norm_of_nonneg hu0, Pi.add_apply]
        rcases le_or_gt (|X ω| / (c : ℝ)) 1 with hu1 | h1u
        · linarith [Real.rpow_nonneg hu0 p]
        · have hle := Real.rpow_le_rpow_of_exponent_le h1u.le hp
          rw [Real.rpow_one] at hle; linarith)
    have hrpow_val : ∫ ω, (|X ω| / c) ^ p ∂μ ≤ 1 := by
      rw [← ENNReal.ofReal_le_one, ofReal_integral_eq_lintegral_ofReal hrpow_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) hcr.le) p)]
      exact hrpow_le
    have hjen := (convexOn_rpow hp).map_integral_le (continuousOn_id.rpow_const fun _ _ ↦
      Or.inr hp0.le) isClosed_Ici (ae_of_all _ fun _ ↦ mem_Ici.mpr (div_nonneg (abs_nonneg _)
        hcr.le)) hdiv_int hrpow_int
    have hm1 : ∫ ω, |X ω| / (c : ℝ) ∂μ ≤ 1 := by
      by_contra! hgt; exact not_lt_of_ge (hjen.trans hrpow_val) (Real.one_lt_rpow hgt hp0)
    rw [integral_div] at hm1
    exact ⟨(hdiv_int.const_mul (c : ℝ)).mono' hX (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, mul_div_cancel₀ _ hcr.ne']), ((div_le_one hcr).mp hm1).trans_eq
        (by rw [orliczPsiNorm_def, ← hc, ENNReal.coe_toReal])⟩
private lemma one_half_lt_log_two : 1 / 2 < Real.log 2 := by
  refine (Real.lt_log_iff_exp_lt two_pos).mpr ?_; rw [← neg_neg (1 / 2 : ℝ), Real.exp_neg]
  have hexp := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
private lemma one_add_inv_log_two_lt_three : 1 + 1 / Real.log 2 < 3 := by
  have hinv : 1 / Real.log 2 < 2 := (div_lt_iff₀ (Real.log_pos one_lt_two)).mpr
    (by linarith [one_half_lt_log_two]); linarith
private lemma one_add_inv_sqrt_log_two_lt_three : 1 + 1 / Real.sqrt (Real.log 2) < 3 := by
  have hs : 1 / 2 < Real.sqrt (Real.log 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [one_half_lt_log_two]
  have hinv : 1 / Real.sqrt (Real.log 2) < 2 := (div_lt_iff₀ (Real.sqrt_pos.mpr
    (Real.log_pos one_lt_two))).mpr (by linarith); linarith
private lemma eLuxemburgNorm_expPowerYoung_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
      ENNReal.ofReal (1 + 1 / Real.log 2 ^ (1 / p)) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmean : |∫ x, X x ∂μ| ≤ orliczPsiNorm p X μ :=
    (abs_integral_le_integral_abs).trans (integral_abs_le_orliczPsiNorm hp hX hfin).2
  have hc' : MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun _ ↦ -(∫ x, X x ∂μ)) μ ≤
      ENNReal.ofReal (1 / Real.log 2 ^ (1 / p)) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ := by
    refine ((eLuxemburgNorm_expPowerYoung_const (μ := μ) hp0 (-(∫ x, X x ∂μ))).trans_eq
      (by rw [abs_neg])).trans ?_
    rw [← ENNReal.ofReal_toReal hfin, ← orliczPsiNorm_def, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hmean (by positivity))
  have htri : MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
      MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ +
        MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun _ ↦ -(∫ x, X x ∂μ)) μ := by
    rw [show (fun ω ↦ X ω - ∫ x, X x ∂μ) = X + (fun _ ↦ -(∫ x, X x ∂μ)) by
      ext ω; simp [sub_eq_add_neg]]
    exact MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung hp) hX
      aestronglyMeasurable_const
  refine (htri.trans (add_le_add le_rfl hc')).trans_eq ?_
  rw [show MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ + ENNReal.ofReal
      (1 / Real.log 2 ^ (1 / p)) * MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ =
      (1 + ENNReal.ofReal (1 / Real.log 2 ^ (1 / p))) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ by rw [add_mul, one_mul],
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
/-- **Centering inequality for `eLuxemburgNorm (expPowerYoung 1)`**. -/
theorem eLuxemburgNorm_expPowerYoung_one_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
      ENNReal.ofReal (1 + 1 / Real.log 2) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ := by
  simpa only [div_one, Real.rpow_one] using
    eLuxemburgNorm_expPowerYoung_sub_integral_le le_rfl hX hfin
/-- **Centering inequality for `orliczPsiNorm 1`**. -/
theorem orliczPsiNorm_one_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≠ ⊤ ∧
      orliczPsiNorm 1 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
        (1 + 1 / Real.log 2) * orliczPsiNorm 1 X μ ∧
      orliczPsiNorm 1 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 3 * orliczPsiNorm 1 X μ := by
  have he := eLuxemburgNorm_expPowerYoung_one_sub_integral_le hX hfin
  have htop : ENNReal.ofReal (1 + 1 / Real.log 2) *
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hto := ENNReal.toReal_mono htop he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← orliczPsiNorm_def,
    ← orliczPsiNorm_def] at hto
  exact ⟨(he.trans_lt htop.lt_top).ne, hto,
    hto.trans (mul_le_mul_of_nonneg_right one_add_inv_log_two_lt_three.le
      (orliczPsiNorm_nonneg 1 X μ))⟩
/-- **Centering inequality for `eLuxemburgNorm (expPowerYoung 2)`**. -/
theorem eLuxemburgNorm_expPowerYoung_two_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
      ENNReal.ofReal (1 + 1 / Real.sqrt (Real.log 2)) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ := by
  simpa only [← Real.sqrt_eq_rpow] using
    eLuxemburgNorm_expPowerYoung_sub_integral_le one_le_two hX hfin
/-- **Centering inequality for `ψ_2`-Orlicz norm**. -/
theorem orliczPsiNorm_two_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ⊤) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≠ ⊤ ∧
      orliczPsiNorm 2 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤
        (1 + 1 / Real.sqrt (Real.log 2)) * orliczPsiNorm 2 X μ ∧
      orliczPsiNorm 2 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 3 * orliczPsiNorm 2 X μ := by
  have he := eLuxemburgNorm_expPowerYoung_two_sub_integral_le hX hfin
  have htop : ENNReal.ofReal (1 + 1 / Real.sqrt (Real.log 2)) *
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hto := ENNReal.toReal_mono htop he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← orliczPsiNorm_def,
    ← orliczPsiNorm_def] at hto
  exact ⟨(he.trans_lt htop.lt_top).ne, hto,
    hto.trans (mul_le_mul_of_nonneg_right one_add_inv_sqrt_log_two_lt_three.le
      (orliczPsiNorm_nonneg 2 X μ))⟩
/-- **Bridge from finite `orliczPsiNorm 1` to `TauCeti.Probability.HasSubexponentialMGF`**. -/
theorem hasSubexponentialMGF_of_orliczPsiNorm_one_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 < K) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≠ ⊤)
    (hnorm : orliczPsiNorm 1 X μ ≤ K) :
    TauCeti.Probability.HasSubexponentialMGF X (9 * K) μ := by
  obtain ⟨hX_int, _⟩ := integral_abs_le_orliczPsiNorm le_rfl hX hfin
  let Y : Ω → ℝ := fun ω ↦ X ω - ∫ x, X x ∂μ
  have hY_meas : AEStronglyMeasurable Y μ := hX.sub aestronglyMeasurable_const
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by dsimp [Y]; rw [integral_sub hX_int (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]
  have hY_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≤ ENNReal.ofReal (3 * K) :=
    ((eLuxemburgNorm_expPowerYoung_one_sub_integral_le hX hfin).trans (mul_le_mul
      (ENNReal.ofReal_le_ofReal one_add_inv_log_two_lt_three.le)
      ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff hK.le).mpr ⟨hfin, hnorm⟩)
      zero_le zero_le)).trans_eq (by rw [← ENNReal.ofReal_mul (by norm_num)])
  have hsg := hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one (by positivity : 0 < 3 * K)
    hY_meas hY_mean hY_norm
  refine ⟨by positivity, hX_int, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hsg.integrable_exp_mul_centered t (by rwa [show (3 * (3 * K)) = 9 * K by ring])).congr
      (ae_of_all _ fun ω ↦ by dsimp; rw [hY_mean, sub_zero])
  · have hmgf := hsg.centered_mgf_le t (by rwa [show (3 * (3 * K)) = 9 * K by ring])
    rwa [show 3 * (3 * K) = 9 * K by ring,
      show (fun ω ↦ Y ω - ∫ x, Y x ∂μ) = fun ω ↦ X ω - ∫ x, X x ∂μ by ext ω; rw [hY_mean, sub_zero]]
      at hmgf
/-- **Centered sub-exponential Bernstein tail for uncentered `ψ_1` random variables**. -/
theorem bernstein_orliczPsi1_centered_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {K x : ℝ} (hK : 0 < K) (hx : 0 < x)
    {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hfin : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (X i) μ ≠ ⊤)
    (hnorm : ∀ i, orliczPsiNorm 1 (X i) μ ≤ K) :
    μ.real {ω | 36 * K * (Real.sqrt (x / n) + x / n) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤ 2 * Real.exp (-x) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep : iIndepFun Y μ := h_indep.comp (fun i u ↦ u - ∫ ω', X i ω' ∂μ) fun _ ↦
    measurable_sub_const _
  have hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ := fun i ↦ (hX i).sub aestronglyMeasurable_const
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    obtain ⟨hi, _⟩ := integral_abs_le_orliczPsiNorm le_rfl (hX i) (hfin i); dsimp [Y]
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hY_norm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Y i) μ ≤
      ENNReal.ofReal (3 * K) := fun i ↦ ((eLuxemburgNorm_expPowerYoung_one_sub_integral_le
    (hX i) (hfin i)).trans (mul_le_mul (ENNReal.ofReal_le_ofReal one_add_inv_log_two_lt_three.le)
      ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff hK.le).mpr ⟨hfin i, hnorm i⟩) zero_le
      zero_le)).trans_eq (by rw [← ENNReal.ofReal_mul (by norm_num)])
  simpa only [show 12 * (3 * K) = 36 * K by ring] using bernstein_orliczPsi1_tail hn
    (by positivity : 0 < 3 * K) hx hY_indep hY_meas hY_mean hY_norm
end OrliczCalculus

/-! ### 6. Non-i.i.d. Berry–Esseen Bridge (`lem:BE`) -/
section BerryEsseenBridge
/-- **Non-i.i.d. Berry–Esseen bridge** with explicit constant `C_0 = 27`. -/
theorem berryEsseen_non_iid_kappa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)
    {κ : ℝ} (hκ : ∀ j < n, ∫ ω, |X j ω| ^ 3 ∂P ≤ κ * ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | (∑ j ∈ Finset.range n, X j ω) /
        Real.sqrt (∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P) ≤ x} -
      cdf (gaussianReal 0 1) x| ≤
      27 * κ / Real.sqrt (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) := by
  let B : ℝ := ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | (Real.sqrt B)⁻¹ *
      ∑ j ∈ Finset.range n, X j ω ≤ t} - cdf (gaussianReal 0 1) t|) := ⟨1, fun _ ⟨t, ht⟩ ↦ by
    have h0 : 0 ≤ P.real {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} :=
      measureReal_nonneg
    have h1 : P.real {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} ≤ 1 :=
      measureReal_le_one
    rw [← ht]; exact abs_le.mpr ⟨by linarith [h0, cdf_le_one (gaussianReal 0 1) t],
      by linarith [h1, cdf_nonneg (gaussianReal 0 1) t]⟩⟩
  have hcube : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤ κ * B := (Finset.sum_le_sum fun j hj ↦
    hκ j (Finset.mem_range.mp hj)).trans_eq (Finset.mul_sum _ _ _).symm
  rw [show {ω | (∑ j ∈ Finset.range n, X j ω) / Real.sqrt B ≤ x} =
      {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ x} by ext ω; simp [div_eq_inv_mul]]
  refine ((le_csSup hbdd ⟨x, rfl⟩).trans (sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    hX hind hint3 hmean hB)).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube
      (by positivity)) (by positivity)).trans_eq (by rw [pow_succ, Real.sq_sqrt hB.le, show 27 *
      (κ * B) / (B * Real.sqrt B) = (27 * κ / Real.sqrt B) * (B / B) by ring, div_self hB.ne',
      mul_one]))
/-- `Fin n`-indexed specialization of `berryEsseen_non_iid_kappa`. -/
theorem berryEsseen_non_iid_kappa_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ j : Fin n, AEMeasurable (X j) P)
    (hind : iIndepFun X P) (hint3 : ∀ j : Fin n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j : Fin n, ∫ ω, X j ω ∂P = 0) (hB : 0 < ∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P)
    {κ : ℝ} (hκ : ∀ j : Fin n, ∫ ω, |X j ω| ^ 3 ∂P ≤ κ * ∫ ω, X j ω ^ 2 ∂P) (x : ℝ) :
    |P.real {ω | (∑ j : Fin n, X j ω) / Real.sqrt (∑ j : Fin n, ∫ ω', X j ω' ^ 2 ∂P) ≤ x} -
      cdf (gaussianReal 0 1) x| ≤ 27 * κ / Real.sqrt (∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P) := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ if hj : j < n then X ⟨j, hj⟩ ω else 0
  have hY_indep : iIndepFun ((Finset.range n).restrict Y) P := by
    rw [show ((Finset.range n).restrict Y) = fun (j : Finset.range n) ↦ X ⟨j.1,
      Finset.mem_range.mp j.2⟩ from funext fun ⟨j, hj⟩ ↦ funext fun ω ↦ by
        simp [Y, Finset.mem_range.mp hj]]
    exact hind.precomp fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
  have hsum_fin : ∀ (g : Fin n → ℝ), (∑ j ∈ Finset.range n,
      if hj : j < n then g ⟨j, hj⟩ else 0) = ∑ j : Fin n, g j := fun g ↦ Finset.sum_bij
    (fun j hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
    (fun j hj ↦ by simp [Finset.mem_range.mp hj])
  have hsum_X : ∀ ω, ∑ j ∈ Finset.range n, Y j ω = ∑ j : Fin n, X j ω := fun ω ↦
    hsum_fin (X · ω)
  have hsum_sq : ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P = ∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P := by
    rw [show (∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P) = ∑ j ∈ Finset.range n, if hj : j < n then
        ∫ ω, X ⟨j, hj⟩ ω ^ 2 ∂P else 0 from Finset.sum_congr rfl fun j hj ↦ by
      dsimp [Y]; simp [Finset.mem_range.mp hj]]; exact hsum_fin (fun j ↦ ∫ ω, X j ω ^ 2 ∂P)
  simpa only [hsum_X, hsum_sq] using berryEsseen_non_iid_kappa
    (fun j hj ↦ by simpa [Y, hj] using hX ⟨j, hj⟩) hY_indep (fun j hj ↦ by
      simpa [Y, hj] using hint3 ⟨j, hj⟩) (fun j hj ↦ by simpa [Y, hj] using hmean ⟨j, hj⟩)
    (hsum_sq ▸ hB) (fun j hj ↦ by simpa [Y, hj] using hκ ⟨j, hj⟩) x
end BerryEsseenBridge
end Papers.arxiv_2409_16585
end
