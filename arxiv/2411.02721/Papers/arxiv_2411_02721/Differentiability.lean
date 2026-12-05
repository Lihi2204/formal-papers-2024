module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Papers.arxiv_2411_02721.Errata
public import Papers.arxiv_2411_02721.RadialFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiability of Radial and Unconditional GMM Probability Functions

Formalizes the piecewise radial gradient integrand `radialProbGrad` (`\eqref{grad_form}`),
Theorem 3 (`\label{theorem01}`, `\label{grad_form}`, `\label{gra_bound}`) via Claims 1–3, and
Theorem 1 (`\label{thm:gradient}`, `\label{Formula_gradient_PHI}`) from `arXiv:2411.02721`
(2026-07-08).

## Main declarations

* `Papers.«arxiv-2411.02721».radialProbGrad`: piecewise gradient integrand `\eqref{grad_form}`,
  equal to `χ_m(ρ_c(x, v)) ∇_x ρ_c(x, v)` on `F(x)` and `0` otherwise.
* `Papers.«arxiv-2411.02721».measurable_radialProbGrad_prod`,
  `Papers.«arxiv-2411.02721».measurable_radialProbGrad_prod_ite`: joint measurability of
  `(v, c) ↦ ∇_x e_c(x, v)` on `S^{m-1} × C`.
* `Papers.«arxiv-2411.02721».hasStrictFDerivAt_radialProb_of_finDirSet`,
  `Papers.«arxiv-2411.02721».innerFrechetSubdiff_radialProb_subset_finDirSet`,
  `Papers.«arxiv-2411.02721».innerFrechetSubdiff_radialProb_subset_infDirSet`: Claim 1
  (`\label{subgrad_form}`), Fréchet subdifferential inclusions on `F(x)` and `I(x)`.
* `Papers.«arxiv-2411.02721».radialProbGradBound`,
  `Papers.«arxiv-2411.02721».norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff`,
  `Papers.«arxiv-2411.02721».lipschitzOnWith_radialProb_ball`: Claim 2 (`\label{ineqxast}`),
  uniform gradient bound `κ̂` (with repaired constants `c₀` and `γ₀⁻¹`) and `κ̂`-Lipschitz
  continuity of `x ↦ e_c(x, v)` on `B_ε(x̄)`.
* `Papers.«arxiv-2411.02721».contDiffOn_radialProb_ball`,
  `Papers.«arxiv-2411.02721».theorem01`: Claim 3 and Theorem 3 (`\label{theorem01}`,
  `\label{grad_form}`, `\label{gra_bound}`).
* `Papers.«arxiv-2411.02721».theorem1_probFun_gradient`: Theorem 1 (`\label{thm:gradient}`,
  `\label{Formula_gradient_PHI}`), `C¹` regularity and spherical-radial gradient formula for `Φ`.

## Source correspondence

`Differentiability_Gaussian_Mixture_Models.tex` (`arXiv:2411.02721`,
2026-07-08):

* `\label{thm:gradient}`, `\label{Formula_gradient_PHI}` (Theorem 1): `theorem1_probFun_gradient`.
* `\label{theorem01}`, `\label{grad_form}`, `\label{gra_bound}` (Theorem 3): `radialProbGrad`,
  `contDiffOn_radialProb_ball`, `theorem01`.
* `\label{subgrad_form}` (Claim 1): `hasStrictFDerivAt_radialProb_of_finDirSet`,
  `innerFrechetSubdiff_radialProb_subset_finDirSet`,
  `innerFrechetSubdiff_radialProb_subset_infDirSet`.
* `\label{ineqxast}` (Claim 2): `radialProbGradBound`,
  `norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff`, `lipschitzOnWith_radialProb_ball`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace Matrix ENNReal NNReal ContDiff

namespace Papers.arxiv_2411_02721

/-! ### 1. Piecewise Radial Gradient Integrand (`\eqref{grad_form}`) and Measurability -/

section RadialProbGrad

variable {n m : ℕ} {C : Type*}

/-- Piecewise radial gradient integrand `\eqref{grad_form}`:
`∇_x e_c(x, v) = χ_m(ρ_c(x, v)) ∇_x ρ_c(x, v)` when `(v, c) ∈ F(x)`, and `0` otherwise. -/
def radialProbGrad (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  @ite _ ((v, c) ∈ finDirSet z L g x) (Classical.propDecidable _)
    ((TauCeti.Probability.chiPDFReal m 1 (radialRadius z L g c x v).toReal) •
      gradient (fun y ↦ (radialRadius z L g c y v).toReal) x)
    0

/-- Definitional unfolding of `radialProbGrad`. -/
theorem radialProbGrad_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialProbGrad z L g c x v =
      @ite _ ((v, c) ∈ finDirSet z L g x) (Classical.propDecidable _)
        ((TauCeti.Probability.chiPDFReal m 1 (radialRadius z L g c x v).toReal) •
          gradient (fun y ↦ (radialRadius z L g c y v).toReal) x)
        0 := by
  rw [radialProbGrad]

/-- Evaluation of `radialProbGrad` on finite radial directions `(v, c) ∈ F(x)`. -/
@[simp]
theorem radialProbGrad_of_mem_finDirSet {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c : C} {x : EuclideanSpace ℝ (Fin n)} {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hfin : (v, c) ∈ finDirSet z L g x) :
    radialProbGrad z L g c x v =
      (TauCeti.Probability.chiPDFReal m 1 (radialRadius z L g c x v).toReal) •
        gradient (fun y ↦ (radialRadius z L g c y v).toReal) x := by
  classical
  rw [radialProbGrad_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfin h

/-- Evaluation of `radialProbGrad` on infinite radial directions `(v, c) ∈ I(x)`. -/
@[simp]
theorem radialProbGrad_of_mem_infDirSet {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c : C} {x : EuclideanSpace ℝ (Fin n)} {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hinf : (v, c) ∈ infDirSet z L g x) :
    radialProbGrad z L g c x v = 0 := by
  classical
  have hnot : (v, c) ∉ finDirSet z L g x := fun hfin ↦
    Set.disjoint_left.mp (disjoint_finDirSet_infDirSet z L g x) hfin hinf
  rw [radialProbGrad_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma measurable_apply_euclideanLin_diff {α : Type*} [MeasurableSpace α]
    {L : α → Matrix (Fin m) (Fin m) ℝ} {v : α → EuclideanSpace ℝ (Fin m)}
    (hL : Measurable L) (hv : Measurable v) :
    Measurable fun a ↦ (L a).toEuclideanLin (v a) := by
  have hcoord : ∀ i : Fin m, Measurable fun a : α ↦ (L a).toEuclideanLin (v a) i := fun i ↦ by
    have heq : (fun a : α ↦ (L a).toEuclideanLin (v a) i) =
        fun a ↦ ∑ j : Fin m, L a i j * v a j := by
      ext a
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hv
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have heq_all :
      (fun a : α ↦ (L a).toEuclideanLin (v a)) =
        fun a ↦ WithLp.toLp 2 (fun i ↦ (L a).toEuclideanLin (v a) i) := by
    ext a i; rfl
  rw [heq_all]
  exact htoLp.comp (measurable_pi_iff.mpr hcoord)

private lemma continuous_gradient_snd_at
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) ↦ gradient (g x) ξ := by
  have hgx : ContDiff ℝ 1 (g x) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hfderiv : Continuous (fderiv ℝ (g x)) := hgx.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp hfderiv

private lemma continuous_gradient_fst_at
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) ↦ gradient (fun y ↦ g y ξ) x := by
  have hfderiv_pair : Continuous fun ξ : EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (Function.uncurry g) (x, ξ) :=
    (hg.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
  have hcomp : Continuous fun ξ : EuclideanSpace ℝ (Fin m) ↦
      (fderiv ℝ (Function.uncurry g) (x, ξ)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)))).continuous.comp hfderiv_pair
  have heq : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun y ↦ g y ξ) x) =
      fun ξ ↦ (fderiv ℝ (Function.uncurry g) (x, ξ)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) := by
    ext ξ dx
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (x, ξ) :=
      (hg.differentiable one_ne_zero).differentiableAt
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g y ξ)
        ((fderiv ℝ (Function.uncurry g) (x, ξ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) x :=
      hdiff.hasFDerivAt.comp (g := Function.uncurry g)
        (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, ξ)) x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))
    exact DFunLike.congr_fun hf.fderiv dx
  have hgrad_eq : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ gradient (fun y ↦ g y ξ) x) =
      fun ξ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (Function.uncurry g) (x, ξ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) := by
    funext ξ
    dsimp only [gradient]
    rw [congrFun heq ξ]
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hcomp

/-- Joint measurability of `(v, c) ↦ radialProbGrad z L g c x v` on `S^{m-1} × C` when
`g(x, z(c)) < 0` for all `c : C`. -/
theorem measurable_radialProbGrad_prod [MeasurableSpace C]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {x : EuclideanSpace ℝ (Fin n)} (hsl : ∀ c : C, g x (z c) < 0) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C ↦
      radialProbGrad z L g p.2 x p.1) := by
  classical
  let P := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  have hrad_sub := measurable_radialRadius_subtype hz hL hg.continuous hg_cvx
    ({x} : Set (EuclideanSpace ℝ (Fin n))) (Set.univ : Set C)
    (fun y hy c _ ↦ by rw [Set.mem_singleton_iff] at hy; exact hy ▸ hsl c)
  let x₀_sub : ({x} : Set (EuclideanSpace ℝ (Fin n))) := ⟨x, Set.mem_singleton x⟩
  have hrad : Measurable (fun p : P ↦ radialRadius z L g p.2 x p.1) :=
    hrad_sub.comp (((measurable_const (a := x₀_sub)).prodMk measurable_fst).prodMk
      (measurable_snd.subtype_mk (p := (· ∈ (Set.univ : Set C)))
        (h := fun _ ↦ Set.mem_univ _)))
  have hfin_set : MeasurableSet {p : P | p ∈ finDirSet z L g x} := by
    have heq : {p : P | p ∈ finDirSet z L g x} =
        (fun p : P ↦ radialRadius z L g p.2 x p.1) ⁻¹' Set.Iio ⊤ := by
      ext p
      exact (radialRadius_lt_top_iff (hg_cvx x) (hsl p.2) p.1).symm
    rw [heq]
    exact measurableSet_Iio.preimage hrad
  have hrad_real : Measurable (fun p : P ↦ (radialRadius z L g p.2 x p.1).toReal) :=
    ENNReal.measurable_toReal.comp hrad
  have hchi : Measurable (fun p : P ↦
      TauCeti.Probability.chiPDFReal m 1 (radialRadius z L g p.2 x p.1).toReal) :=
    (TauCeti.Probability.measurable_chiPDFReal m 1).comp hrad_real
  let Lv : P → EuclideanSpace ℝ (Fin m) := fun p ↦ (L p.2).toEuclideanLin (p.1 : _)
  have hLv : Measurable Lv :=
    measurable_apply_euclideanLin_diff (hL.comp measurable_snd)
      (continuous_subtype_val.measurable.comp measurable_fst)
  let ξ : P → EuclideanSpace ℝ (Fin m) := fun p ↦
    z p.2 + (radialRadius z L g p.2 x p.1).toReal • Lv p
  have hξ : Measurable ξ := (hz.comp measurable_snd).add (hrad_real.smul hLv)
  have hgz : Measurable (fun p : P ↦ gradient (g x) (ξ p)) :=
    (continuous_gradient_snd_at hg x).measurable.comp hξ
  have hgx : Measurable (fun p : P ↦ gradient (fun y ↦ g y (ξ p)) x) :=
    (continuous_gradient_fst_at hg x).measurable.comp hξ
  have hdenom : Measurable (fun p : P ↦ inner ℝ (gradient (g x) (ξ p)) (Lv p)) :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (hgz.prodMk hLv)
  let G : P → EuclideanSpace ℝ (Fin n) := fun p ↦
    (TauCeti.Probability.chiPDFReal m 1 (radialRadius z L g p.2 x p.1).toReal) •
      ((-(inner ℝ (gradient (g x) (ξ p)) (Lv p))⁻¹) • gradient (fun y ↦ g y (ξ p)) x)
  have hG : Measurable G := hchi.smul (hdenom.inv.neg.smul hgx)
  have heq_fun : (fun p : P ↦ radialProbGrad z L g p.2 x p.1) =
      fun p : P ↦ if p ∈ finDirSet z L g x then G p else 0 := by
    ext p
    by_cases hp : p ∈ finDirSet z L g x
    · rw [radialProbGrad_of_mem_finDirSet hp, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      dsimp only [G, ξ, Lv]
      rw [gradient_radialRadius_toReal_eq hg hg_cvx (hsl p.2) hp]
    · rw [radialProbGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  rw [heq_fun]
  exact Measurable.ite hfin_set hG measurable_const

/-- Joint measurability on `S^{m-1} × C` of the truncated integrand
`fun p ↦ if p.2 ∈ C_sl then radialProbGrad z L g p.2 x p.1 else 0` when `C_sl` is measurable
and `g(x, z(c)) < 0` holds on `C_sl`. -/
theorem measurable_radialProbGrad_prod_ite [MeasurableSpace C]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {C_sl : Set C} (hC_meas : MeasurableSet C_sl)
    {x : EuclideanSpace ℝ (Fin n)} (hsl : ∀ c ∈ C_sl, g x (z c) < 0) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C ↦
      @ite _ (p.2 ∈ C_sl) (Classical.propDecidable _) (radialProbGrad z L g p.2 x p.1) 0) := by
  classical
  let P := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  let P_sub := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C_sl
  let f_sub : P_sub → EuclideanSpace ℝ (Fin n) := fun q ↦
    radialProbGrad (fun c' : C_sl ↦ z c'.1) (fun c' : C_sl ↦ L c'.1) g q.2 x q.1
  have hsub : Measurable f_sub :=
    measurable_radialProbGrad_prod (hz.comp measurable_subtype_coe)
      (hL.comp measurable_subtype_coe) hg hg_cvx fun c ↦ hsl c.1 c.2
  have hval_eq : ∀ (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : C) (hc : c ∈ C_sl),
      radialProbGrad z L g c x v = f_sub (v, ⟨c, hc⟩) := by
    intro v c hc
    dsimp only [f_sub]
    have hrad_eq : (fun y ↦ (radialRadius z L g c y v).toReal) =
        fun y ↦ (radialRadius (fun c' : C_sl ↦ z c'.1) (fun c' : C_sl ↦ L c'.1) g
          ⟨c, hc⟩ y v).toReal := by
      funext y; congr 1; rw [radialRadius_def, radialRadius_def]
    rw [radialProbGrad_def, radialProbGrad_def, finDirSet_def, finDirSet_def,
      radialRadius_def, radialRadius_def, hrad_eq]
    simp only [Set.mem_ofPred_eq]
  let ι_sub : P_sub → P := Prod.map id Subtype.val
  have hemb : MeasurableEmbedding ι_sub :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hC_meas)
  have heq : (fun p : P ↦ if p.2 ∈ C_sl then radialProbGrad z L g p.2 x p.1 else 0) =
      Function.extend ι_sub f_sub (fun _ : P ↦ (0 : EuclideanSpace ℝ (Fin n))) := by
    ext p
    by_cases hc : p.2 ∈ C_sl
    · have hp_eq : ι_sub (p.1, ⟨p.2, hc⟩) = p := rfl
      have hext : Function.extend ι_sub f_sub (fun _ : P ↦ (0 : EuclideanSpace ℝ (Fin n))) p =
          f_sub (p.1, ⟨p.2, hc⟩) := by
        simpa [hp_eq] using
          hemb.injective.extend_apply f_sub (fun _ : P ↦ (0 : EuclideanSpace ℝ (Fin n)))
            (p.1, ⟨p.2, hc⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hval_eq p.1 p.2 hc, hext]
    · have hnot_range : p ∉ Set.range ι_sub := by
        rintro ⟨q, rfl⟩
        exact hc q.2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Function.extend_apply' _ _ _ hnot_range]
  rw [heq]
  exact hemb.measurable_extend hsub measurable_const

end RadialProbGrad

/-! ### 2. Theorem 3 (`\label{theorem01}`, `\label{grad_form}`, `\label{gra_bound}`) -/

section TheoremThree

variable {n m : ℕ} {C : Type*}

private lemma contDiffOn_chiPDFReal_one_Ioi [NeZero m] :
    ContDiffOn ℝ 1 (TauCeti.Probability.chiPDFReal m 1) (Ioi (0 : ℝ)) := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let c₀ : ℝ := 1 / ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))
  let h : ℝ → ℝ := fun r ↦ c₀ * r ^ ((m : ℝ) - 1) * Real.exp (-r ^ 2 / 2)
  have hh_cd : ContDiffOn ℝ 1 h (Ioi (0 : ℝ)) := fun r hr ↦
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hr).ne')).mul
      (by fun_prop)).contDiffWithinAt
  exact hh_cd.congr fun r hr ↦ chiPDFReal_one_eq_div hm (Set.mem_Ioi.mp hr)

private lemma contDiffOn_one_of_hasFDerivAt_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hderiv : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hcont : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  have hdiff_on : DifferentiableOn ℝ f s := fun x hx ↦
    (hderiv x hx).differentiableAt.differentiableWithinAt
  rw [show (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) from rfl,
    contDiffOn_iff_continuousOn_differentiableOn (n := (1 : ℕ∞)) hs.uniqueDiffOn]
  refine ⟨?_, ?_⟩
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ENat.natCast_le_natCast.mp hk) with rfl | rfl
    · exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_continuousOn
        hdiff_on.continuousOn).congr fun x _ ↦ by ext m_vec; simp [iteratedFDerivWithin_zero_apply]
    · have h1 : ContinuousOn (fun x : E ↦
          (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderivWithin ℝ f s x)) s :=
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm.continuous.comp_continuousOn
          (hcont.congr fun x hx ↦ by rw [fderivWithin_of_isOpen hs hx, (hderiv x hx).fderiv])
      exact h1.congr fun x hx ↦ by
        ext m_vec; exact iteratedFDerivWithin_one_apply (hs.uniqueDiffOn x hx) m_vec
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp hk)
    subst hk0
    have h0 : (fun x : E ↦ iteratedFDerivWithin ℝ 0 f s x) =
        fun x ↦ ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
          ℝ →L[ℝ] (E [×0]→L[ℝ] ℝ)) (f x) := by
      ext x m_vec; simp [iteratedFDerivWithin_zero_apply]
    rw [h0]
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
      ℝ →L[ℝ] (E [×0]→L[ℝ] ℝ)).differentiable.comp_differentiableOn hdiff_on

private lemma contDiffAt_chiIntegral_of_pos [NeZero m] {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiffAt ℝ 1 (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, TauCeti.Probability.chiPDFReal m 1 r) r₀ ∧
      HasStrictDerivAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, TauCeti.Probability.chiPDFReal m 1 r)
        (TauCeti.Probability.chiPDFReal m 1 r₀) r₀ := by
  let F : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, TauCeti.Probability.chiPDFReal m 1 r
  have hint_all : ∀ u : ℝ, IntervalIntegrable (TauCeti.Probability.chiPDFReal m 1) volume 0 u :=
    fun _ ↦ (integrable_chiPDFReal (m := m)).intervalIntegrable
  have hcont_on : ContinuousOn (TauCeti.Probability.chiPDFReal m 1) (Ioi (0 : ℝ)) :=
    contDiffOn_chiPDFReal_one_Ioi.continuousOn
  have hcont_at : ContinuousAt (TauCeti.Probability.chiPDFReal m 1) r₀ :=
    hcont_on.continuousAt (Ioi_mem_nhds hr₀)
  have hstrict : HasStrictDerivAt F (TauCeti.Probability.chiPDFReal m 1 r₀) r₀ :=
    intervalIntegral.integral_hasStrictDerivAt_right (hint_all r₀)
      (TauCeti.Probability.measurable_chiPDFReal m 1).stronglyMeasurable.stronglyMeasurableAtFilter
      hcont_at
  have hcd_on : ContDiffOn ℝ 1 F (Ioi (0 : ℝ)) :=
    contDiffOn_one_of_hasFDerivAt_continuousOn isOpen_Ioi
      (f' := fun u : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (TauCeti.Probability.chiPDFReal m 1 u))
      (fun u hu ↦ (intervalIntegral.integral_hasDerivAt_right (hint_all u)
        (TauCeti.Probability.measurable_chiPDFReal m
          1).stronglyMeasurable.stronglyMeasurableAtFilter
        (hcont_on.continuousAt (Ioi_mem_nhds (Set.mem_Ioi.mp hu)))).hasFDerivAt)
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn
        hcont_on)
  exact ⟨hcd_on.contDiffAt (Ioi_mem_nhds hr₀), hstrict⟩

/-- **Claim 1a (Smoothness and gradient on `F(x)`)**:
When `g` is `C¹`, convex in `ξ`, `g(x, z(c)) < 0`, and `(v, c) ∈ F(x)`, `y ↦ e_c(y, v)` is
`C¹` and strictly differentiable at `x` with gradient `radialProbGrad z L g c x v`. -/
theorem hasStrictFDerivAt_radialProb_of_finDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {x : EuclideanSpace ℝ (Fin n)} {c : C} (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    HasStrictFDerivAt (fun y ↦ radialProb z L g c y v)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (radialProbGrad z L g c x v)) x ∧
      ContDiffAt ℝ 1 (fun y ↦ radialProb z L g c y v) x ∧
      gradient (fun y ↦ radialProb z L g c y v) x = radialProbGrad z L g c x v := by
  have hg_cont : Continuous (Function.uncurry g) := hg.continuous
  have hgx_cont : Continuous (g x) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hr₀_pos : 0 < (radialRadius z L g c x v).toReal :=
    radialRadius_toReal_pos hgx_cont (hg_cvx x) hneg hfin
  obtain ⟨hstrict_rho, hcd_rho, _⟩ :=
    hasStrictFDerivAt_and_contDiffAt_radialRadius_toReal hg hg_cvx hneg hfin
  obtain ⟨hcd_chi, hstrict_chi⟩ := contDiffAt_chiIntegral_of_pos (m := m) hr₀_pos
  let F_chi : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, TauCeti.Probability.chiPDFReal m 1 r
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (radialRadius z L g c y v).toReal
  have hcomp_strict : HasStrictFDerivAt (F_chi ∘ ρ)
      ((TauCeti.Probability.chiPDFReal m 1 (ρ x)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient ρ x)) x := by
    have hc := hstrict_chi.hasStrictFDerivAt.comp x hstrict_rho
    refine hc.congr_fderiv ?_
    ext dx
    have hgrad_rho := gradient_radialRadius_toReal_eq hg hg_cvx hneg hfin
    dsimp only [ρ]
    rw [hgrad_rho]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hderiv_eq : (TauCeti.Probability.chiPDFReal m 1 (ρ x)) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient ρ x) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (radialProbGrad z L g c x v) := by
    rw [radialProbGrad_of_mem_finDirSet hfin, map_smul]
  rw [hderiv_eq] at hcomp_strict
  have hcomp_cd : ContDiffAt ℝ 1 (F_chi ∘ ρ) x := hcd_chi.comp x hcd_rho
  have hfin_nhds : ∀ᶠ y in 𝓝 x, (v, c) ∈ finDirSet z L g y :=
    (isOpen_finDirSet_preimage
      (fun ξ ↦ hg_cont.comp (continuous_id.prodMk continuous_const)) c v).mem_nhds hfin
  have hneg_nhds : ∀ᶠ y in 𝓝 x, g y (z c) < 0 :=
    (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (Iio_mem_nhds hneg)
  have hev : (fun y ↦ radialProb z L g c y v) =ᶠ[𝓝 x] F_chi ∘ ρ := by
    filter_upwards [hfin_nhds, hneg_nhds] with y hy_fin hy_neg
    exact radialProb_eq_intervalIntegral_of_finDirSet
      (hg_cont.comp (continuous_const.prodMk continuous_id)) (hg_cvx y) hy_neg hy_fin
  have hstrict_e : HasStrictFDerivAt (fun y ↦ radialProb z L g c y v)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (radialProbGrad z L g c x v)) x :=
    hcomp_strict.congr_of_eventuallyEq hev.symm
  have hcd_e : ContDiffAt ℝ 1 (fun y ↦ radialProb z L g c y v) x :=
    hcomp_cd.congr_of_eventuallyEq hev
  have hgrad_e : gradient (fun y ↦ radialProb z L g c y v) x = radialProbGrad z L g c x v := by
    rw [gradient, hstrict_e.hasFDerivAt.fderiv, LinearIsometryEquiv.symm_apply_apply]
  exact ⟨hstrict_e, hcd_e, hgrad_e⟩

private lemma radialProbGrad_mem_innerFrechetSubdiff_of_finDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {x : EuclideanSpace ℝ (Fin n)} {c : C} (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    radialProbGrad z L g c x v ∈
      VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (radialProb z L g c y v : EReal)) x := by
  obtain ⟨hstrict, _, _⟩ := hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg hfin
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    hstrict.hasFDerivAt) hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp hlo
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hy_dist : dist (y - x) 0 < δ := by simpa [dist_zero_right] using hy
  have ineq := h2 hy_dist
  rw [Real.norm_eq_abs, abs_le] at ineq
  simp only [add_sub_cancel, InnerProductSpace.toDual_apply_apply] at ineq
  linarith [ineq.1]

/-- **Claim 1b (`\label{subgrad_form}` on `F(x)`)**:
When `(v, c) ∈ F(x)`, `innerFrechetSubdiff (fun y ↦ (e_c(y, v) : EReal)) x` is contained in
`{radialProbGrad z L g c x v}`. -/
theorem innerFrechetSubdiff_radialProb_subset_finDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {x : EuclideanSpace ℝ (Fin n)} {c : C} (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (radialProb z L g c y v : EReal)) x ⊆
      {radialProbGrad z L g c x v} := by
  intro g_sub hg_sub
  rw [Set.mem_singleton_iff]
  obtain ⟨_, _, hex⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp hg_sub
  obtain ⟨hstrict, _, _⟩ := hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg hfin
  let grad_e := radialProbGrad z L g c x v
  have hfderiv_def := hasFDerivAt_iff_isLittleO_nhds_zero.mp hstrict.hasFDerivAt
  have hzero : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin n),
      ‖h‖ < δ → inner ℝ (g_sub - grad_e) h ≤ ε * ‖h‖ := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hex (ε / 2) (half_pos hε)
    have hlo := Asymptotics.isLittleO_iff.mp hfderiv_def (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
    have hh1 : ‖(x + h) - x‖ < δ₁ := by simpa using lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : dist h 0 < δ₂ := by
      simpa [dist_zero_right] using lt_of_lt_of_le hh (min_le_right _ _)
    have ineq1 := EReal.coe_le_coe_iff.mp (h1 (x + h) hh1)
    simp only [EReal.toReal_coe, add_sub_cancel_left] at ineq1
    have ineq2 := h2 hh2
    rw [Real.norm_eq_abs, abs_le] at ineq2
    simp only [InnerProductSpace.toDual_apply_apply] at ineq2
    have hsub_inner : inner ℝ (g_sub - grad_e) h = inner ℝ g_sub h - inner ℝ grad_e h :=
      inner_sub_left g_sub grad_e h
    linarith [ineq1, ineq2.2]
  have hdiff_zero : g_sub - grad_e = 0 := by
    by_contra hne
    have hnorm_pos : 0 < ‖g_sub - grad_e‖ := norm_pos_iff.mpr hne
    obtain ⟨δ, hδ, hb⟩ := hzero (‖g_sub - grad_e‖ / 2) (half_pos hnorm_pos)
    let t : ℝ := (δ / 2) / ‖g_sub - grad_e‖
    have ht_pos : 0 < t := div_pos (half_pos hδ) hnorm_pos
    let h : EuclideanSpace ℝ (Fin n) := t • (g_sub - grad_e)
    have hh_norm : ‖h‖ = δ / 2 := by
      dsimp only [h, t]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hδ).le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hh_lt : ‖h‖ < δ := by linarith
    have hineq := hb h hh_lt
    dsimp only [h] at hineq
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hh_norm] at hineq
    have h1 : t * ‖g_sub - grad_e‖ ^ 2 = (δ / 2) * ‖g_sub - grad_e‖ := by
      dsimp only [t]
      field_simp [hnorm_pos.ne']
    rw [h1] at hineq
    nlinarith
  exact sub_eq_zero.mp hdiff_zero

/-- **Claim 1c (`\label{subgrad_form}` on `I(x)`)**:
When `(v, c) ∈ I(x)`, `e_c(x, v) = 1` is a global maximum of `y ↦ e_c(y, v)`, hence
`innerFrechetSubdiff (fun y ↦ (e_c(y, v) : EReal)) x ⊆ {0}`. -/
theorem innerFrechetSubdiff_radialProb_subset_infDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hinf : (v, c) ∈ infDirSet z L g x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (radialProb z L g c y v : EReal)) x ⊆ {0} := by
  intro g_sub hg_sub
  rw [Set.mem_singleton_iff]
  obtain ⟨_, _, hex⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp hg_sub
  have hmax : radialProb z L g c x v = 1 := radialProb_eq_one_of_infDirSet hinf
  by_contra hne
  have hnorm_pos : 0 < ‖g_sub‖ := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ, hb⟩ := hex (‖g_sub‖ / 2) (half_pos hnorm_pos)
  let t : ℝ := (δ / 2) / ‖g_sub‖
  have ht_pos : 0 < t := div_pos (half_pos hδ) hnorm_pos
  let y : EuclideanSpace ℝ (Fin n) := x + t • g_sub
  have hy_norm : ‖y - x‖ = δ / 2 := by
    dsimp only [y, t]
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg (half_pos hδ).le hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']
  have hy_lt : ‖y - x‖ < δ := by linarith
  have hineq := EReal.coe_le_coe_iff.mp (hb y hy_lt)
  simp only [EReal.toReal_coe, hmax] at hineq
  have hle1 : radialProb z L g c y v ≤ 1 := radialProb_le_one z L g c y v
  have hsub : y - x = t • g_sub := add_sub_cancel_left x (t • g_sub)
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hineq
  have h1 : t * ‖g_sub‖ ^ 2 = (δ / 2) * ‖g_sub‖ := by
    dsimp only [t]
    field_simp [hnorm_pos.ne']
  have h2 : t * ‖g_sub‖ = δ / 2 := by
    dsimp only [t]
    exact div_mul_cancel₀ _ hnorm_pos.ne'
  rw [h1, h2] at hineq
  nlinarith

/-- Explicit uniform gradient bound `κ̂` from Claim 2 (`\label{ineqxast}`) with the repaired
chi-density normalizing constant `c₀ = (2^{m/2 - 1} Γ(m/2))⁻¹` and `γ₀⁻¹`. -/
def radialProbGradBound (m : ℕ) (γ₀ a b η₀ : ℝ) : ℝ :=
  sSup ((fun r : ℝ ↦
    a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
      Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r)) ''
    Set.Ici (0 : ℝ))

/-- Definitional unfolding of `radialProbGradBound`. -/
theorem radialProbGradBound_def (m : ℕ) (γ₀ a b η₀ : ℝ) :
    radialProbGradBound m γ₀ a b η₀ =
      sSup ((fun r : ℝ ↦
        a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
          Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r)) ''
        Set.Ici (0 : ℝ)) := by
  rw [radialProbGradBound]

private lemma tendsto_radial_exp_tail_zero (m : ℕ) (α : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (α * r)) atTop (𝓝 0) := by
  let R₀ : ℝ := 2 * |α| + 2
  have h_ev : ∀ᶠ r : ℝ in atTop,
      0 ≤ r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (α * r) ∧
        r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (α * r) ≤ r ^ m * Real.exp (-r) := by
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hr_nonneg : 0 ≤ r := by dsimp only [R₀] at hr; linarith [abs_nonneg α]
    refine ⟨by positivity, ?_⟩
    have hexp_le : Real.exp (-r ^ 2 / 2) * Real.exp (α * r) ≤ Real.exp (-r) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : α * r ≤ |α| * r := mul_le_mul_of_nonneg_right (le_abs_self α) hr_nonneg
      have h2 : |α| + 1 ≤ r / 2 := by dsimp only [R₀] at hr; linarith
      nlinarith
    calc r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (α * r)
        = r ^ m * (Real.exp (-r ^ 2 / 2) * Real.exp (α * r)) := by ring
      _ ≤ r ^ m * Real.exp (-r) := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hr_nonneg m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m)
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- The image set defining `radialProbGradBound m γ₀ a b η₀` is bounded above. -/
theorem bddAbove_radialProbGradBound_set (m : ℕ) {γ₀ a b η₀ : ℝ}
    (hγ₀ : 0 < γ₀) (ha : 0 ≤ a) :
    BddAbove ((fun r : ℝ ↦
      a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
        Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r)) ''
      Set.Ici (0 : ℝ)) := by
  let C₀ : ℝ := a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
    Real.exp (b * η₀)
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀]
    have hgamma : 0 ≤ Real.Gamma ((m : ℝ) / 2) :=
      Real.Gamma_nonneg_of_nonneg (div_nonneg (Nat.cast_nonneg m) zero_le_two)
    positivity
  let φ : ℝ → ℝ := fun r ↦ C₀ * (r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r))
  have htend : Tendsto φ atTop (𝓝 0) := by
    simpa only [φ, mul_zero] using (tendsto_radial_exp_tail_zero m (b * η₀)).const_mul C₀
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  let R₁ : ℝ := max R 0
  have hcont : Continuous φ := by dsimp only [φ]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max M 1, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  dsimp only
  have heq_φ : a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
      Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r) = φ r := by
    dsimp only [φ, C₀]; ring
  rw [heq_φ]
  by_cases hr_le : r ≤ R₁
  · exact le_trans (hM ⟨r, ⟨hr, hr_le⟩, rfl⟩) (le_max_left M 1)
  · have hr_ge : R ≤ r := le_trans (le_max_left R 0) (not_le.mp hr_le).le
    exact le_trans (hR r hr_ge).le (le_max_right M 1)

/-- The uniform gradient bound `radialProbGradBound m γ₀ a b η₀` is nonnegative. -/
theorem radialProbGradBound_nonneg (m : ℕ) {γ₀ a b η₀ : ℝ}
    (hγ₀ : 0 < γ₀) (ha : 0 ≤ a) :
    0 ≤ radialProbGradBound m γ₀ a b η₀ := by
  have hbdd := bddAbove_radialProbGradBound_set m (b := b) (η₀ := η₀) hγ₀ ha
  have h0_le : 0 ≤ a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
      Real.exp (b * η₀) * (0 : ℝ) ^ m * Real.exp (-(0 : ℝ) ^ 2 / 2) * Real.exp (b * η₀ * 0) := by
    have hgamma : 0 ≤ Real.Gamma ((m : ℝ) / 2) :=
      Real.Gamma_nonneg_of_nonneg (div_nonneg (Nat.cast_nonneg m) zero_le_two)
    have hpow : (0 : ℝ) ≤ (0 : ℝ) ^ m := pow_nonneg le_rfl m
    positivity
  rw [radialProbGradBound_def]
  exact h0_le.trans (le_csSup hbdd ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)

/-- **Claim 2a (`\label{ineqxast}`)**:
On `ball xBar ε × S^{m-1} × C_sl`, every Fréchet subgradient `x* ∈ ∂̂_x e_c(x, v)` satisfies
`‖x*‖ ≤ radialProbGradBound m γ₀ a b η₀`. -/
theorem norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {xBar : EuclideanSpace ℝ (Fin n)} {C_sl : Set C}
    {ε γ₀ a b η₀ : ℝ} (hγ₀ : 0 < γ₀) (ha : 0 < a) (hb : 0 ≤ b)
    (hη : ∀ c ∈ C_sl, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀)
    (hsl : ∀ c ∈ C_sl, ∀ x ∈ ball xBar ε, g x (z c) < -γ₀)
    (hexp : ∀ x ∈ ball xBar ε, ∀ ξ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y ξ) x‖ ≤ a * Real.exp (b * ‖ξ‖))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball xBar ε)
    {c : C} (hc : c ∈ C_sl) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (radialProb z L g c y v : EReal)) x) :
    ‖xStar‖ ≤ radialProbGradBound m γ₀ a b η₀ := by
  have hneg : g x (z c) < 0 := (hsl c hc x hx).trans (neg_lt_zero.mpr hγ₀)
  rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx x) hneg v with hfin | hinf
  · have hmem := innerFrechetSubdiff_radialProb_subset_finDirSet hg hg_cvx hneg hfin hxStar
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    rw [radialProbGrad_of_mem_finDirSet hfin,
      gradient_radialRadius_toReal_eq hg hg_cvx hneg hfin]
    let r₀ : ℝ := (radialRadius z L g c x v).toReal
    let Lv : EuclideanSpace ℝ (Fin m) := (L c).toEuclideanLin (v : _)
    let ξ₀ : EuclideanSpace ℝ (Fin m) := z c + r₀ • Lv
    let denom : ℝ := inner ℝ (gradient (g x) ξ₀) Lv
    let grad_x : EuclideanSpace ℝ (Fin n) := gradient (fun y ↦ g y ξ₀) x
    have hg_cont : Continuous (Function.uncurry g) := hg.continuous
    have hgx_cont : Continuous (g x) := hg_cont.comp (continuous_const.prodMk continuous_id)
    have hr₀_pos : 0 < r₀ := radialRadius_toReal_pos hgx_cont (hg_cvx x) hneg hfin
    have hgx_diff : DifferentiableAt ℝ (g x) ξ₀ :=
      (hg.differentiable one_ne_zero).differentiableAt.comp _
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hdenom := (inner_gradient_radial_ge_of_finDirSet hgx_cont (hg_cvx x) hgx_diff hneg hfin).2
    have hξ_norm : ‖ξ₀‖ ≤ η₀ + r₀ * η₀ := by
      obtain ⟨hz_le, hLv_le⟩ := norm_le_of_boundedMixtureParams
        (z := fun _ : Unit ↦ z c) (L := fun _ : Unit ↦ L c) (fun _ ↦ hη c hc) () v
      calc ‖z c + r₀ • Lv‖ ≤ ‖z c‖ + ‖r₀ • Lv‖ := norm_add_le _ _
        _ = ‖z c‖ + r₀ * ‖Lv‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
        _ ≤ η₀ + r₀ * η₀ := add_le_add hz_le (mul_le_mul_of_nonneg_left hLv_le hr₀_pos.le)
    have hgrad_le : ‖grad_x‖ ≤ a * Real.exp (b * (η₀ + r₀ * η₀)) :=
      (hexp x hx ξ₀).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ_norm hb)) ha.le)
    have hchi_nn : 0 ≤ TauCeti.Probability.chiPDFReal m 1 r₀ :=
      TauCeti.Probability.chiPDFReal_nonneg m 1 r₀
    have hnorm_eq :
        ‖(TauCeti.Probability.chiPDFReal m 1 r₀) • ((-denom⁻¹) • grad_x)‖ =
          TauCeti.Probability.chiPDFReal m 1 r₀ * (‖grad_x‖ / |denom|) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hchi_nn, Real.norm_eq_abs, abs_neg,
        abs_inv, div_eq_mul_inv]
      ring
    rw [hnorm_eq]
    have hrepair := erratum4_claim2_bound_repair (m := m) (r := r₀) (γ₀ := γ₀) (a := a) (b := b)
      (η₀ := η₀) (g_val := g x (z c)) (denom := denom) (norm_grad_x := ‖grad_x‖)
      hr₀_pos hγ₀ (hsl c hc x hx) hdenom (norm_nonneg _) hgrad_le
    exact hrepair.trans (le_csSup (bddAbove_radialProbGradBound_set m hγ₀ ha.le)
      ⟨r₀, hr₀_pos.le, rfl⟩)
  · have hmem := innerFrechetSubdiff_radialProb_subset_infDirSet hinf hxStar
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    rw [norm_zero]
    exact radialProbGradBound_nonneg m hγ₀ ha.le

private lemma norm_sub_le_of_continuousOn_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  have hmvt : ∀ u ∈ Ioo a b, ∀ w ∈ Ioo a b, ‖f w - f u‖ ≤ C * ‖w - u‖ := fun u hu w hw ↦
    (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound hu hw
  let u : ℕ → ℝ := fun k ↦ a + (b - a) / ((k : ℝ) + 3)
  let w : ℕ → ℝ := fun k ↦ b - (b - a) / ((k : ℝ) + 3)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo a b := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hk_gt2 : (2 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos hba hk_pos
    have hdiv_lt : (b - a) / ((k : ℝ) + 3) < b - a := div_lt_self hba (by linarith)
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hw_mem : ∀ k : ℕ, w k ∈ Ioo a b := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hdiv_pos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos hba hk_pos
    have hdiv_lt : (b - a) / ((k : ℝ) + 3) < b - a := div_lt_self hba (by linarith)
    exact ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
  have h_step : ∀ k : ℕ, ‖f (w k) - f (u k)‖ ≤ C * (w k - u k) := fun k ↦ by
    have hle : u k ≤ w k := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2div : 2 * ((b - a) / ((k : ℝ) + 3)) ≤ b - a := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hk_pos).mpr (by nlinarith)
      dsimp only [u, w]; linarith
    have hnorm_wu : ‖w k - u k‖ = w k - u k := Real.norm_of_nonneg (sub_nonneg.mpr hle)
    simpa only [hnorm_wu] using hmvt (u k) (hu_mem k) (w k) (hw_mem k)
  have hdiv_tend : Tendsto (fun k : ℕ ↦ (b - a) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_tend : Tendsto u atTop (𝓝 a) := by
    simpa only [u, add_zero] using tendsto_const_nhds.add hdiv_tend
  have hw_tend : Tendsto w atTop (𝓝 b) := by
    simpa only [w, sub_zero] using tendsto_const_nhds.sub hdiv_tend
  have hfu : Tendsto (fun k : ℕ ↦ f (u k)) atTop (𝓝 (f a)) :=
    (hcont.continuousWithinAt (Set.left_mem_Icc.mpr hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Filter.Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hu_mem k)))
  have hfw : Tendsto (fun k : ℕ ↦ f (w k)) atTop (𝓝 (f b)) :=
    (hcont.continuousWithinAt (Set.right_mem_Icc.mpr hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw_tend
        (Filter.Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hw_mem k)))
  exact le_of_tendsto_of_tendsto ((hfw.sub hfu).norm)
    ((hw_tend.sub hu_tend).const_mul C) (Filter.Eventually.of_forall h_step)

/-- **Claim 2b (Lipschitz continuity on `ball xBar ε`)**:
For every `(v, c) ∈ S^{m-1} × C_sl`, `x ↦ e_c(x, v)` is `κ̂`-Lipschitz on `ball xBar ε`. -/
theorem lipschitzOnWith_radialProb_ball [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {xBar : EuclideanSpace ℝ (Fin n)} {C_sl : Set C}
    {ε γ₀ a b η₀ : ℝ} (hγ₀ : 0 < γ₀) (ha : 0 < a) (hb : 0 ≤ b)
    (hη : ∀ c ∈ C_sl, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀)
    (hsl : ∀ c ∈ C_sl, ∀ x ∈ ball xBar ε, g x (z c) < -γ₀)
    (hexp : ∀ x ∈ ball xBar ε, ∀ ξ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y ξ) x‖ ≤ a * Real.exp (b * ‖ξ‖))
    {c : C} (hc : c ∈ C_sl) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    LipschitzOnWith (Real.toNNReal (radialProbGradBound m γ₀ a b η₀))
      (fun y ↦ radialProb z L g c y v) (ball xBar ε) := by
  rw [lipschitzOnWith_iff_dist_le_mul,
    Real.coe_toNNReal _ (radialProbGradBound_nonneg m hγ₀ ha.le)]
  intro x₁ hx₁ x₂ hx₂
  let κHat : ℝ := radialProbGradBound m γ₀ a b η₀
  have hκHat : 0 ≤ κHat := radialProbGradBound_nonneg m hγ₀ ha.le
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x₁ + t • x₂
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball xBar ε := fun t ht ↦
    (convex_ball xBar ε) hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x₂ - x₁) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ x₁ + s • (x₂ - x₁) := by
      ext s; dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (x₂ - x₁)).const_add x₁
  let φ : ℝ → ℝ := fun t ↦ radialProb z L g c (γ t) v
  have hg_cont : Continuous (Function.uncurry g) := hg.continuous
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have hneg_t : g (γ t) (z c) < 0 := (hsl c hc (γ t) (hγ_ball t ht)).trans (neg_lt_zero.mpr hγ₀)
    have hcont_e := continuousAt_radialProb_of_neg (L := L)
      (fun ξ ↦ (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
      (fun y ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable)
      (hg_cvx (γ t)) hneg_t v
    exact ((hcont_e.comp (f := γ) (x := t) (hγ_deriv t).continuousAt :
      ContinuousAt φ t)).continuousWithinAt
  have hφ_fin : ∀ t ∈ Icc (0 : ℝ) 1, (v, c) ∈ finDirSet z L g (γ t) →
      HasDerivAt φ (inner ℝ (radialProbGrad z L g c (γ t) v) (x₂ - x₁)) t ∧
        ‖inner ℝ (radialProbGrad z L g c (γ t) v) (x₂ - x₁)‖ ≤ κHat * ‖x₂ - x₁‖ := by
    intro t ht hfin
    have hneg_t : g (γ t) (z c) < 0 := (hsl c hc (γ t) (hγ_ball t ht)).trans (neg_lt_zero.mpr hγ₀)
    obtain ⟨hstrict, _, _⟩ := hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg_t hfin
    have hd : HasDerivAt φ (inner ℝ (radialProbGrad z L g c (γ t) v) (x₂ - x₁)) t := by
      have hc_d := hstrict.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc_d
    have hgrad_mem := radialProbGrad_mem_innerFrechetSubdiff_of_finDirSet hg hg_cvx hneg_t hfin
    have hgrad_le := norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff hg hg_cvx hγ₀ ha hb
      hη hsl hexp (hγ_ball t ht) hc v hgrad_mem
    have hbnd : ‖inner ℝ (radialProbGrad z L g c (γ t) v) (x₂ - x₁)‖ ≤ κHat * ‖x₂ - x₁‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
    exact ⟨hd, hbnd⟩
  let S_inf : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (v, c) ∈ infDirSet z L g (γ t)}
  have hS_closed : IsClosed S_inf := by
    have heq : S_inf = Icc (0 : ℝ) 1 ∩ (γ ⁻¹' {y | (v, c) ∈ finDirSet z L g y}ᶜ) := by
      ext t
      simp only [S_inf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      refine and_congr_right fun ht ↦ ?_
      have hneg_t : g (γ t) (z c) < 0 := (hsl c hc (γ t) (hγ_ball t ht)).trans (neg_lt_zero.mpr hγ₀)
      constructor
      · intro hinf hfin
        exact Set.disjoint_left.mp (disjoint_finDirSet_infDirSet z L g (γ t)) hfin hinf
      · intro hnot
        exact (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_left hnot
    rw [heq]
    exact isClosed_Icc.inter ((isOpen_finDirSet_preimage
      (fun ξ ↦ hg_cont.comp (continuous_id.prodMk continuous_const)) c v).isClosed_compl.preimage
      (by fun_prop))
  have h0_eq : φ 0 = radialProb z L g c x₁ v := by
    dsimp only [φ, γ]; simp
  have h1_eq : φ 1 = radialProb z L g c x₂ v := by
    dsimp only [φ, γ]; simp
  rw [dist_eq_norm, dist_eq_norm, ← h0_eq, ← h1_eq, norm_sub_rev]
  rcases S_inf.eq_empty_or_nonempty with hemp | hne
  · refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun t ↦ inner ℝ (radialProbGrad z L g c (γ t) v) (x₂ - x₁)) ?_ ?_
    · intro t ht
      have hnot : t ∉ S_inf := by rw [hemp]; exact Set.notMem_empty t
      have hneg_t : g (γ t) (z c) < 0 := (hsl c hc (γ t) (hγ_ball t ht)).trans (neg_lt_zero.mpr hγ₀)
      have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
        (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
          fun hinf ↦ hnot ⟨ht, hinf⟩
      exact (hφ_fin t ht hfin).1.hasDerivWithinAt
    · intro t ht
      have hnot : t ∉ S_inf := by rw [hemp]; exact Set.notMem_empty t
      have hneg_t : g (γ t) (z c) < 0 :=
        (hsl c hc (γ t) (hγ_ball t (Ico_subset_Icc_self ht))).trans (neg_lt_zero.mpr hγ₀)
      have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
        (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
          fun hinf ↦ hnot ⟨Ico_subset_Icc_self ht, hinf⟩
      simpa only [norm_sub_rev x₁ x₂] using (hφ_fin t (Ico_subset_Icc_self ht) hfin).2
  · have hS_bddBelow : BddBelow S_inf := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_bddAbove : BddAbove S_inf := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t₁ : ℝ := sInf S_inf
    let t₂ : ℝ := sSup S_inf
    have ht₁_mem : t₁ ∈ S_inf := hS_closed.csInf_mem hne hS_bddBelow
    have ht₂_mem : t₂ ∈ S_inf := hS_closed.csSup_mem hne hS_bddAbove
    have hφ_t₁ : φ t₁ = 1 := radialProb_eq_one_of_infDirSet ht₁_mem.2
    have hφ_t₂ : φ t₂ = 1 := radialProb_eq_one_of_infDirSet ht₂_mem.2
    have h_left : 1 - φ 0 ≤ κHat * ‖x₂ - x₁‖ * t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with ht₁_0 | ht₁_pos
      · have hφ0 : φ 0 = 1 := by simpa [← ht₁_0] using hφ_t₁
        have hprod_nonneg : 0 ≤ κHat * ‖x₂ - x₁‖ * t₁ := by
          have := ht₁_mem.1.1; positivity
        linarith
      · have hmvt1 := norm_sub_le_of_continuousOn_hasDerivAt_Ioo ht₁_pos
          (hφ_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
          (fun t ht ↦ by
            have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
            have hnot : t ∉ S_inf := notMem_of_lt_csInf ht.2 hS_bddBelow
            have hneg_t : g (γ t) (z c) < 0 :=
              (hsl c hc (γ t) (hγ_ball t ht_icc)).trans (neg_lt_zero.mpr hγ₀)
            have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
              (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
                fun hinf ↦ hnot ⟨ht_icc, hinf⟩
            exact (hφ_fin t ht_icc hfin).1)
          (fun t ht ↦ by
            have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
            have hnot : t ∉ S_inf := notMem_of_lt_csInf ht.2 hS_bddBelow
            have hneg_t : g (γ t) (z c) < 0 :=
              (hsl c hc (γ t) (hγ_ball t ht_icc)).trans (neg_lt_zero.mpr hγ₀)
            have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
              (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
                fun hinf ↦ hnot ⟨ht_icc, hinf⟩
            exact (hφ_fin t ht_icc hfin).2)
        rw [hφ_t₁, sub_zero, Real.norm_eq_abs] at hmvt1
        exact (le_abs_self _).trans hmvt1
    have h_right : 1 - φ 1 ≤ κHat * ‖x₂ - x₁‖ * (1 - t₂) := by
      rcases eq_or_lt_of_le ht₂_mem.1.2 with ht₂_1 | ht₂_lt1
      · have hφ1 : φ 1 = 1 := by simpa [ht₂_1] using hφ_t₂
        have hprod_nonneg : 0 ≤ κHat * ‖x₂ - x₁‖ * (1 - t₂) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr ht₂_mem.1.2)
        linarith
      · have hmvt2 := norm_sub_le_of_continuousOn_hasDerivAt_Ioo ht₂_lt1
          (hφ_cont.mono (Icc_subset_Icc_left ht₂_mem.1.1))
          (fun t ht ↦ by
            have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht₂_mem.1.1.trans ht.1.le, ht.2.le⟩
            have hnot : t ∉ S_inf := notMem_of_csSup_lt ht.1 hS_bddAbove
            have hneg_t : g (γ t) (z c) < 0 :=
              (hsl c hc (γ t) (hγ_ball t ht_icc)).trans (neg_lt_zero.mpr hγ₀)
            have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
              (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
                fun hinf ↦ hnot ⟨ht_icc, hinf⟩
            exact (hφ_fin t ht_icc hfin).1)
          (fun t ht ↦ by
            have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht₂_mem.1.1.trans ht.1.le, ht.2.le⟩
            have hnot : t ∉ S_inf := notMem_of_csSup_lt ht.1 hS_bddAbove
            have hneg_t : g (γ t) (z c) < 0 :=
              (hsl c hc (γ t) (hγ_ball t ht_icc)).trans (neg_lt_zero.mpr hγ₀)
            have hfin : (v, c) ∈ finDirSet z L g (γ t) :=
              (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
                fun hinf ↦ hnot ⟨ht_icc, hinf⟩
            exact (hφ_fin t ht_icc hfin).2)
        rw [hφ_t₂, Real.norm_eq_abs] at hmvt2
        exact (neg_le_abs _).trans_eq' (by ring) |>.trans hmvt2
    have h0_le1 : 0 ≤ 1 - φ 0 := sub_nonneg.mpr (radialProb_le_one z L g c (γ 0) v)
    have h1_le1 : 0 ≤ 1 - φ 1 := sub_nonneg.mpr (radialProb_le_one z L g c (γ 1) v)
    have ht₁_le : κHat * ‖x₂ - x₁‖ * t₁ ≤ κHat * ‖x₂ - x₁‖ :=
      mul_le_of_le_one_right (by positivity) ht₁_mem.1.2
    have ht₂_le : κHat * ‖x₂ - x₁‖ * (1 - t₂) ≤ κHat * ‖x₂ - x₁‖ :=
      mul_le_of_le_one_right (by positivity) (by linarith [ht₂_mem.1.1])
    have hnorm_symm : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
    rw [hnorm_symm] at h_left h_right ht₁_le ht₂_le
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩ <;> linarith

private lemma fderivAt_and_continuousAt_radialProbGrad_of_infDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {xBar : EuclideanSpace ℝ (Fin n)} {C_sl : Set C}
    {ε γ₀ a b η₀ : ℝ} (_hε : 0 < ε) (hγ₀ : 0 < γ₀) (ha : 0 < a) (hb : 0 ≤ b)
    (hη : ∀ c ∈ C_sl, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀)
    (hsl : ∀ c ∈ C_sl, ∀ x ∈ ball xBar ε, g x (z c) < -γ₀)
    (hexp : ∀ x ∈ ball xBar ε, ∀ ξ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y ξ) x‖ ≤ a * Real.exp (b * ‖ξ‖))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball xBar ε)
    {c : C} (hc : c ∈ C_sl) {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hinf : (v, c) ∈ infDirSet z L g x) :
    HasFDerivAt (fun y ↦ radialProb z L g c y v)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (radialProbGrad z L g c x v)) x ∧
      ContinuousAt (fun y ↦ radialProbGrad z L g c y v) x := by
  let C₀ : ℝ := a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
    Real.exp (b * η₀)
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀]
    have hgamma : 0 ≤ Real.Gamma ((m : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
    positivity
  let φ_tail : ℝ → ℝ := fun r ↦ C₀ * (r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r))
  have htend_tail : Tendsto φ_tail atTop (𝓝 0) := by
    simpa only [φ_tail, mul_zero] using (tendsto_radial_exp_tail_zero m (b * η₀)).const_mul C₀
  have hg_cont : Continuous (Function.uncurry g) := hg.continuous
  have hneg_x : g x (z c) < 0 := (hsl c hc x hx).trans (neg_lt_zero.mpr hγ₀)
  have hrad_top : radialRadius z L g c x v = ⊤ :=
    (radialRadius_eq_top_iff (hg_cvx x) hneg_x v).mpr hinf
  have hrad_cont : ContinuousAt (fun y ↦ radialRadius z L g c y v) x :=
    (continuousAt_radialRadius hg_cont hg_cvx isOpen_ball
      (fun y hy ↦ (hsl c hc y hy).trans (neg_lt_zero.mpr hγ₀)) hx v).comp
      (f := fun y ↦ (y, v)) (continuousAt_id.prodMk continuousAt_const)
  have h_small : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ball x δ ⊆ ball xBar ε ∧
      ∀ y ∈ ball x δ, ‖radialProbGrad z L g c y v‖ ≤ η := by
    intro η hη_pos
    obtain ⟨R, hR⟩ := eventually_atTop.mp (htend_tail.eventually (Iio_mem_nhds hη_pos))
    let R₁ : ℝ := max R 1
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hlt_top : ENNReal.ofReal R₁ < radialRadius z L g c x v := by
      rw [hrad_top]; exact ENNReal.ofReal_lt_top
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    obtain ⟨δ₂, hδ₂, hrad_ev⟩ := Metric.eventually_nhds_iff.mp
      (hrad_cont.eventually (Ioi_mem_nhds hlt_top))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub, fun y hy ↦ ?_⟩
    have hy_ball : y ∈ ball xBar ε :=
      hball_sub (Metric.ball_subset_ball (min_le_left _ _) hy)
    have hneg_y : g y (z c) < 0 := (hsl c hc y hy_ball).trans (neg_lt_zero.mpr hγ₀)
    rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx y) hneg_y v with hfin_y | hinf_y
    · have hrad_lt_top : radialRadius z L g c y v < ⊤ :=
        (radialRadius_lt_top_iff (hg_cvx y) hneg_y v).mpr hfin_y
      have hrad_gt : ENNReal.ofReal R₁ < radialRadius z L g c y v :=
        hrad_ev (lt_of_lt_of_le (by simpa [dist_eq_norm] using hy) (min_le_right _ _))
      have hr_gt : R₁ < (radialRadius z L g c y v).toReal := by
        have h1 : ENNReal.ofReal R₁ < ENNReal.ofReal (radialRadius z L g c y v).toReal := by
          simpa only [ENNReal.ofReal_toReal hrad_lt_top.ne] using hrad_gt
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
          (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR₁_pos) hrad_gt.le).ne'
          hrad_lt_top.ne)).mp h1
      rw [radialProbGrad_of_mem_finDirSet hfin_y,
        gradient_radialRadius_toReal_eq hg hg_cvx hneg_y hfin_y]
      let r₀ : ℝ := (radialRadius z L g c y v).toReal
      let Lv : EuclideanSpace ℝ (Fin m) := (L c).toEuclideanLin (v : _)
      let ξ₀ : EuclideanSpace ℝ (Fin m) := z c + r₀ • Lv
      let denom : ℝ := inner ℝ (gradient (g y) ξ₀) Lv
      let grad_y : EuclideanSpace ℝ (Fin n) := gradient (fun w ↦ g w ξ₀) y
      have hgy_cont : Continuous (g y) := hg_cont.comp (continuous_const.prodMk continuous_id)
      have hr₀_pos : 0 < r₀ := radialRadius_toReal_pos hgy_cont (hg_cvx y) hneg_y hfin_y
      have hgy_diff : DifferentiableAt ℝ (g y) ξ₀ :=
        (hg.differentiable one_ne_zero).differentiableAt.comp _
          ((differentiableAt_const y).prodMk differentiableAt_id)
      have hdenom :=
        (inner_gradient_radial_ge_of_finDirSet hgy_cont (hg_cvx y) hgy_diff hneg_y hfin_y).2
      have hξ_norm : ‖ξ₀‖ ≤ η₀ + r₀ * η₀ := by
        obtain ⟨hz_le, hLv_le⟩ := norm_le_of_boundedMixtureParams
          (z := fun _ : Unit ↦ z c) (L := fun _ : Unit ↦ L c) (fun _ ↦ hη c hc) () v
        calc ‖z c + r₀ • Lv‖ ≤ ‖z c‖ + ‖r₀ • Lv‖ := norm_add_le _ _
          _ = ‖z c‖ + r₀ * ‖Lv‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
          _ ≤ η₀ + r₀ * η₀ := add_le_add hz_le (mul_le_mul_of_nonneg_left hLv_le hr₀_pos.le)
      have hgrad_le : ‖grad_y‖ ≤ a * Real.exp (b * (η₀ + r₀ * η₀)) :=
        (hexp y hy_ball ξ₀).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ_norm hb)) ha.le)
      have hchi_nn : 0 ≤ TauCeti.Probability.chiPDFReal m 1 r₀ :=
        TauCeti.Probability.chiPDFReal_nonneg m 1 r₀
      have hnorm_eq :
          ‖(TauCeti.Probability.chiPDFReal m 1 r₀) • ((-denom⁻¹) • grad_y)‖ =
            TauCeti.Probability.chiPDFReal m 1 r₀ * (‖grad_y‖ / |denom|) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hchi_nn, Real.norm_eq_abs, abs_neg,
          abs_inv, div_eq_mul_inv]
        ring
      rw [hnorm_eq]
      have hrepair := erratum4_claim2_bound_repair (m := m) (r := r₀) (γ₀ := γ₀) (a := a) (b := b)
        (η₀ := η₀) (g_val := g y (z c)) (denom := denom) (norm_grad_x := ‖grad_y‖)
        hr₀_pos hγ₀ (hsl c hc y hy_ball) hdenom (norm_nonneg _) hgrad_le
      have heq_tail : a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
          Real.exp (b * η₀) * r₀ ^ m * Real.exp (-r₀ ^ 2 / 2) * Real.exp (b * η₀ * r₀) =
          φ_tail r₀ := by
        dsimp only [φ_tail, C₀]; ring
      rw [heq_tail] at hrepair
      exact hrepair.trans (hR r₀ (le_trans (le_max_left R 1) hr_gt.le)).le
    · rw [radialProbGrad_of_mem_infDirSet hinf_y, norm_zero]
      exact hη_pos.le
  refine ⟨?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro η hη_pos
    obtain ⟨δ, hδ, hball_sub, hgrad_small⟩ := h_small η hη_pos
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    have hw_ball_δ : x + h ∈ ball x δ := by simpa [dist_eq_norm, dist_zero_right] using hh
    have hw_ball : x + h ∈ ball xBar ε := hball_sub hw_ball_δ
    have hneg_w : g (x + h) (z c) < 0 := (hsl c hc (x + h) hw_ball).trans (neg_lt_zero.mpr hγ₀)
    have hgrad_x0 : radialProbGrad z L g c x v = 0 := radialProbGrad_of_mem_infDirSet hinf
    rw [hgrad_x0, map_zero, zero_apply, sub_zero]
    rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (x + h)) hneg_w v with hfin_w | hinf_w
    · let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • (x + h) + t • x
      have hγ_ball_δ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x δ := fun t ht ↦
        (convex_ball x δ) hw_ball_δ (mem_ball_self hδ) (sub_nonneg.mpr ht.2) ht.1
          (sub_add_cancel 1 t)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (-h) t := fun t ↦ by
        have heq : γ = fun s : ℝ ↦ (x + h) + s • (-h) := by
          ext s; dsimp only [γ]; rw [sub_smul, one_smul, smul_add, smul_neg]; abel
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (-h)).const_add (x + h)
      let φ : ℝ → ℝ := fun t ↦ radialProb z L g c (γ t) v
      have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun t ht ↦ by
        have hneg_t : g (γ t) (z c) < 0 :=
          (hsl c hc (γ t) (hball_sub (hγ_ball_δ t ht))).trans (neg_lt_zero.mpr hγ₀)
        have hcont_e := continuousAt_radialProb_of_neg (L := L)
          (fun ξ ↦ (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
          (fun y ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable)
          (hg_cvx (γ t)) hneg_t v
        exact ((hcont_e.comp (f := γ) (x := t) (hγ_deriv t).continuousAt :
          ContinuousAt φ t)).continuousWithinAt
      let S_inf : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (v, c) ∈ infDirSet z L g (γ t)}
      have hS_closed : IsClosed S_inf := by
        have heq : S_inf = Icc (0 : ℝ) 1 ∩ (γ ⁻¹' {y | (v, c) ∈ finDirSet z L g y}ᶜ) := by
          ext t
          simp only [S_inf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_compl_iff]
          refine and_congr_right fun ht ↦ ?_
          have hneg_t : g (γ t) (z c) < 0 :=
            (hsl c hc (γ t) (hball_sub (hγ_ball_δ t ht))).trans (neg_lt_zero.mpr hγ₀)
          constructor
          · intro hi hf
            exact Set.disjoint_left.mp (disjoint_finDirSet_infDirSet z L g (γ t)) hf hi
          · intro hnot
            exact (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_left hnot
        rw [heq]
        exact isClosed_Icc.inter ((isOpen_finDirSet_preimage
          (fun ξ ↦ hg_cont.comp (continuous_id.prodMk continuous_const))
          c v).isClosed_compl.preimage (by fun_prop))
      have h1_mem : (1 : ℝ) ∈ S_inf := ⟨Set.right_mem_Icc.mpr zero_le_one, by
        simpa [γ] using hinf⟩
      have hS_ne : S_inf.Nonempty := ⟨1, h1_mem⟩
      have hS_bddBelow : BddBelow S_inf := ⟨0, fun _ ht ↦ ht.1.1⟩
      let t₁ : ℝ := sInf S_inf
      have ht₁_mem : t₁ ∈ S_inf := hS_closed.csInf_mem hS_ne hS_bddBelow
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁_mem.1.1 with ht0 | hpos
        · exfalso
          have h0_inf : (v, c) ∈ infDirSet z L g (x + h) := by
            simpa [γ, ← ht0] using ht₁_mem.2
          exact Set.disjoint_left.mp (disjoint_finDirSet_infDirSet z L g (x + h)) hfin_w h0_inf
        · exact hpos
      have hmvt := norm_sub_le_of_continuousOn_hasDerivAt_Ioo ht₁_pos
        (hφ_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
        (fun t ht ↦ by
          have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
          have hnot : t ∉ S_inf := notMem_of_lt_csInf ht.2 hS_bddBelow
          have hneg_t : g (γ t) (z c) < 0 :=
            (hsl c hc (γ t) (hball_sub (hγ_ball_δ t ht_icc))).trans (neg_lt_zero.mpr hγ₀)
          have hfin_t : (v, c) ∈ finDirSet z L g (γ t) :=
            (mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx (γ t)) hneg_t v).resolve_right
              fun hi ↦ hnot ⟨ht_icc, hi⟩
          obtain ⟨hstrict_t, _, _⟩ :=
            hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg_t hfin_t
          have hc_d := hstrict_t.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc_d)
        (fun t ht ↦ by
          have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (by
            rw [norm_neg]
            exact mul_le_mul_of_nonneg_right (hgrad_small (γ t) (hγ_ball_δ t ht_icc))
              (norm_nonneg h)))
      have hφ_t₁ : φ t₁ = 1 := radialProb_eq_one_of_infDirSet ht₁_mem.2
      have hφ_x : radialProb z L g c x v = 1 := radialProb_eq_one_of_infDirSet hinf
      have hφ_0 : φ 0 = radialProb z L g c (x + h) v := by dsimp only [φ, γ]; simp
      rw [hφ_t₁, hφ_0, sub_zero, norm_sub_rev] at hmvt
      rw [hφ_x]
      exact hmvt.trans (mul_le_of_le_one_right (by positivity) ht₁_mem.1.2)
    · rw [radialProb_eq_one_of_infDirSet hinf_w, radialProb_eq_one_of_infDirSet hinf,
        sub_self, norm_zero]
      positivity
  · rw [Metric.continuousAt_iff]
    intro η hη_pos
    obtain ⟨δ, hδ, _, hgrad_small⟩ := h_small (η / 2) (half_pos hη_pos)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [radialProbGrad_of_mem_infDirSet hinf, dist_zero_right]
    exact lt_of_le_of_lt (hgrad_small y hy) (half_lt_self hη_pos)

/-- **Claim 3 (Continuous differentiability and gradient bound on `ball xBar ε`)**:
For every `(v, c) ∈ S^{m-1} × C_sl`, `y ↦ e_c(y, v)` is `C¹` (`ContDiffOn ℝ 1` and
`ContDiffAt ℝ 1`) on `ball xBar ε` with gradient `radialProbGrad z L g c x v` bounded in norm by
`radialProbGradBound m γ₀ a b η₀`. -/
theorem contDiffOn_radialProb_ball [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {xBar : EuclideanSpace ℝ (Fin n)} {C_sl : Set C}
    {ε γ₀ a b η₀ : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀) (ha : 0 < a) (hb : 0 ≤ b)
    (hη : ∀ c ∈ C_sl, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀)
    (hsl : ∀ c ∈ C_sl, ∀ x ∈ ball xBar ε, g x (z c) < -γ₀)
    (hexp : ∀ x ∈ ball xBar ε, ∀ ξ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y ξ) x‖ ≤ a * Real.exp (b * ‖ξ‖))
    {c : C} (hc : c ∈ C_sl) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ContDiffOn ℝ 1 (fun y ↦ radialProb z L g c y v) (ball xBar ε) ∧
      ∀ x ∈ ball xBar ε,
        ContDiffAt ℝ 1 (fun y ↦ radialProb z L g c y v) x ∧
        HasFDerivAt (fun y ↦ radialProb z L g c y v)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (radialProbGrad z L g c x v)) x ∧
        gradient (fun y ↦ radialProb z L g c y v) x = radialProbGrad z L g c x v ∧
        ‖gradient (fun y ↦ radialProb z L g c y v) x‖ ≤ radialProbGradBound m γ₀ a b η₀ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialProb z L g c y v
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ radialProbGrad z L g c y v
  have hpoint : ∀ x ∈ ball xBar ε,
      HasFDerivAt f ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (G x)) x ∧
        ContinuousAt G x := by
    intro x hx
    have hneg : g x (z c) < 0 := (hsl c hc x hx).trans (neg_lt_zero.mpr hγ₀)
    rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx x) hneg v with hfin | hinf
    · obtain ⟨hstrict, hcd, _⟩ := hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg hfin
      have hfin_nhds : ∀ᶠ y in 𝓝 x, (v, c) ∈ finDirSet z L g y :=
        (isOpen_finDirSet_preimage
          (fun ξ ↦ hg.continuous.comp (continuous_id.prodMk continuous_const)) c v).mem_nhds hfin
      have hgrad_ev : G =ᶠ[𝓝 x] gradient f := by
        filter_upwards [isOpen_ball.mem_nhds hx, hfin_nhds] with y hy_ball hy_fin
        have hneg_y : g y (z c) < 0 := (hsl c hc y hy_ball).trans (neg_lt_zero.mpr hγ₀)
        exact (hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg_y hy_fin).2.2.symm
      have hcont_grad : ContinuousAt (gradient f) x :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
          (hcd.continuousAt_fderiv one_ne_zero)
      exact ⟨hstrict.hasFDerivAt, hcont_grad.congr_of_eventuallyEq hgrad_ev⟩
    · exact fderivAt_and_continuousAt_radialProbGrad_of_infDirSet hg hg_cvx hε hγ₀ ha hb
        hη hsl hexp hx hc hinf
  have hG_cont : ContinuousOn G (ball xBar ε) := fun x hx ↦ (hpoint x hx).2.continuousWithinAt
  have hcd_on : ContDiffOn ℝ 1 f (ball xBar ε) :=
    contDiffOn_one_of_hasFDerivAt_continuousOn isOpen_ball (fun x hx ↦ (hpoint x hx).1)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hG_cont)
  refine ⟨hcd_on, fun x hx ↦ ?_⟩
  have hgrad_eq : gradient f x = G x := by
    rw [gradient, (hpoint x hx).1.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hnorm_le : ‖gradient f x‖ ≤ radialProbGradBound m γ₀ a b η₀ := by
    rw [hgrad_eq]
    have hneg : g x (z c) < 0 := (hsl c hc x hx).trans (neg_lt_zero.mpr hγ₀)
    rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx x) hneg v with hfin | hinf
    · exact norm_le_radialProbGradBound_of_mem_innerFrechetSubdiff hg hg_cvx hγ₀ ha hb
        hη hsl hexp hx hc v
        (radialProbGrad_mem_innerFrechetSubdiff_of_finDirSet hg hg_cvx hneg hfin)
    · dsimp only [G]
      rw [radialProbGrad_of_mem_infDirSet hinf, norm_zero]
      exact radialProbGradBound_nonneg m hγ₀ ha.le
  exact ⟨hcd_on.contDiffAt (isOpen_ball.mem_nhds hx), (hpoint x hx).1, hgrad_eq, hnorm_le⟩

/-- **Theorem 3 (`\label{theorem01}`, `\label{grad_form}`, `\label{gra_bound}`)**:
At a `z`-uniform Slater point `x̄` where `g` is `C¹`, convex in `ξ`, and satisfies the exponential
growth condition with bounded mixture parameters, there exist `ε > 0`, a measurable full-measure
subset `C_sl ⊆ C` (`ν C_slᶜ = 0`), and `κ̂ ≥ 0` such that on `B_ε(x̄) × S^{m-1} × C_sl`,
`x ↦ e_c(x, v)` is `C¹` with gradient `radialProbGrad z L g c x v`, is `κ̂`-Lipschitz on
`B_ε(x̄)`, and satisfies `‖∇_x e_c(x, v)‖ ≤ κ̂`. -/
theorem theorem01 [NeZero m] [MeasurableSpace C] {ν : Measure C}
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    (hsl : IsUniformSlaterAt ν z g xBar)
    (hexp : HasExpGrowthAt g xBar) :
    ∃ ε > (0 : ℝ), ∃ C_sl : Set C, ∃ κHat ≥ (0 : ℝ),
      MeasurableSet C_sl ∧ ν C_slᶜ = 0 ∧
      (∀ x ∈ ball xBar ε, ∀ c ∈ C_sl, g x (z c) < 0) ∧
      (∀ c ∈ C_sl, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ContDiffOn ℝ 1 (fun y ↦ radialProb z L g c y v) (ball xBar ε) ∧
        LipschitzOnWith (Real.toNNReal κHat) (fun y ↦ radialProb z L g c y v) (ball xBar ε)) ∧
      (∀ x ∈ ball xBar ε, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ c ∈ C_sl,
        ContDiffAt ℝ 1 (fun y ↦ radialProb z L g c y v) x ∧
        gradient (fun y ↦ radialProb z L g c y v) x = radialProbGrad z L g c x v ∧
        ‖gradient (fun y ↦ radialProb z L g c y v) x‖ ≤ κHat) ∧
      (∀ x ∈ ball xBar ε, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ c : C,
        ‖@ite _ (c ∈ C_sl) (Classical.propDecidable _)
          (radialProbGrad z L g c x v) 0‖ ≤ κHat) := by
  classical
  obtain ⟨η₀, _, hη_bound⟩ := (boundedMixtureParams_iff).mp hη
  obtain ⟨U, hU, hxBarU, γ₀, hγ₀, h_ae⟩ := (isUniformSlaterAt_iff).mp hsl
  obtain ⟨ε₁, hε₁, a, ha, b, hb, hexp_bound⟩ := (hasExpGrowthAt_iff).mp hexp
  obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU xBar hxBarU
  let ε : ℝ := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  have hball_sub₁ : ball xBar ε ⊆ ball xBar ε₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hball_subU : ball xBar ε ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball_U
  let C_raw : Set C := {c : C | ∀ x ∈ U, g x (z c) < -γ₀}
  have hae_compl : ν C_rawᶜ = 0 := by rwa [ae_iff] at h_ae
  let C_sl : Set C := (toMeasurable ν C_rawᶜ)ᶜ
  have hC_meas : MeasurableSet C_sl := (measurableSet_toMeasurable ν C_rawᶜ).compl
  have hC_null : ν C_slᶜ = 0 := by
    dsimp only [C_sl]; rw [compl_compl, measure_toMeasurable]; exact hae_compl
  have hC_sub : C_sl ⊆ C_raw := fun c hc ↦ by
    by_contra hnot; exact hc (subset_toMeasurable ν C_rawᶜ hnot)
  let κHat : ℝ := radialProbGradBound m γ₀ a b η₀
  have hκHat : 0 ≤ κHat := radialProbGradBound_nonneg m hγ₀ ha.le
  have hsl_ball : ∀ c ∈ C_sl, ∀ x ∈ ball xBar ε, g x (z c) < -γ₀ := fun c hc x hx ↦
    hC_sub hc x (hball_subU hx)
  have hexp_ball : ∀ x ∈ ball xBar ε, ∀ ξ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y ξ) x‖ ≤ a * Real.exp (b * ‖ξ‖) := fun x hx ξ ↦
    hexp_bound x (hball_sub₁ hx) ξ
  refine ⟨ε, hε, C_sl, κHat, hκHat, hC_meas, hC_null,
    fun x hx c hc ↦ (hsl_ball c hc x hx).trans (neg_lt_zero.mpr hγ₀),
    fun c hc v ↦ ⟨(contDiffOn_radialProb_ball hg hg_cvx hε hγ₀ ha hb.le
      (fun c' _ ↦ hη_bound c') hsl_ball hexp_ball hc v).1,
      lipschitzOnWith_radialProb_ball hg hg_cvx hγ₀ ha hb.le
        (fun c' _ ↦ hη_bound c') hsl_ball hexp_ball hc v⟩,
    fun x hx v c hc ↦ by
      obtain ⟨hcd, _, hgrad_eq, hnorm_le⟩ := (contDiffOn_radialProb_ball hg hg_cvx hε hγ₀ ha hb.le
        (fun c' _ ↦ hη_bound c') hsl_ball hexp_ball hc v).2 x hx
      exact ⟨hcd, hgrad_eq, hnorm_le⟩,
    fun x hx v c ↦ by
      by_cases hc : c ∈ C_sl
      · split_ifs
        obtain ⟨_, _, hgrad_eq, hnorm_le⟩ := (contDiffOn_radialProb_ball hg hg_cvx hε hγ₀ ha hb.le
          (fun c' _ ↦ hη_bound c') hsl_ball hexp_ball hc v).2 x hx
        rwa [← hgrad_eq]
      · split_ifs; rw [norm_zero]; exact hκHat⟩

end TheoremThree

/-! ### 3. Theorem 1 (`\label{thm:gradient}`, `\label{Formula_gradient_PHI}`) -/

section TheoremOne

variable {n m : ℕ} {C : Type*}

/-- **Theorem 1 (`\label{thm:gradient}`, `\label{Formula_gradient_PHI}`)**:
If `z` and `L` are measurable with bounded parameters, `g` is `C¹`, convex in `ξ`, and satisfies
the exponential growth condition at a `z`-uniform Slater point `x̄`, then on an open ball `B_ε(x̄)`,
the unconditional probability function `Φ(x)` is `C¹` (`ContDiffOn ℝ 1` and `ContDiffAt ℝ 1`),
has uniformly bounded gradient, and satisfies
`∇Φ(x) = ∫_{S^{m-1} × C} ∇_x e_c(x, v) d(ν_Θ ⊗ ν) = ∫_C ∫_{S^{m-1}} ∇_x e_c(x, v) dν_Θ(v) dν(c)`.
-/
theorem theorem1_probFun_gradient [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsFiniteMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hz : Measurable z) (hL : Measurable L)
    (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    (hsl : IsUniformSlaterAt ν z g xBar)
    (hexp : HasExpGrowthAt g xBar) :
    ∃ ε > (0 : ℝ), ∃ κHat ≥ (0 : ℝ),
      ContDiffOn ℝ 1 (probFun ν z L g) (ball xBar ε) ∧
      (∀ x ∈ ball xBar ε, ContDiffAt ℝ 1 (probFun ν z L g) x) ∧
      (∀ x ∈ ball xBar ε, ‖gradient (probFun ν z L g) x‖ ≤ κHat) ∧
      (∀ x ∈ ball xBar ε, gradient (probFun ν z L g) x =
        ∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, radialProbGrad z L g p.2 x p.1
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) ∧
      (∀ x ∈ ball xBar ε, gradient (probFun ν z L g) x =
        ∫ c, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, radialProbGrad z L g c x v
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) ∂ν) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  obtain ⟨ε, hε, C_sl, κ₀, hκ₀, hC_meas, hC_null, hsl_Csl, h_cd_lip, h_grad, h_bound⟩ :=
    theorem01 hη hg hg_cvx hsl hexp
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let μ := μs.prod ν
  let P := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  have hS_null : μ {p : P | p.2 ∈ C_sl}ᶜ = 0 := by
    have heq : {p : P | p.2 ∈ C_sl}ᶜ = Set.univ ×ˢ C_slᶜ := by
      ext ⟨v, c⟩
      change c ∉ C_sl ↔ v ∈ Set.univ ∧ c ∈ C_slᶜ
      simp only [Set.mem_univ, Set.mem_compl_iff, true_and]
    rw [heq, Measure.prod_prod, hC_null, mul_zero]
  have hS_ae : ∀ᵐ p ∂μ, p.2 ∈ C_sl := by
    rw [ae_iff]
    exact hS_null
  have hC_ae : ∀ᵐ c ∂ν, c ∈ C_sl := by
    rw [ae_iff]
    exact hC_null
  let F : EuclideanSpace ℝ (Fin n) → P → ℝ := fun x p ↦
    if p.2 ∈ C_sl then radialProb z L g p.2 x p.1 else 0
  let G : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n) := fun x p ↦
    if p.2 ∈ C_sl then radialProbGrad z L g p.2 x p.1 else 0
  let F' : EuclideanSpace ℝ (Fin n) → P → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x p ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (G x p)
  have hgx_meas : ∀ x : EuclideanSpace ℝ (Fin n), Measurable (g x) := fun x ↦
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) μ := fun x ↦
    (Measurable.ite (hC_meas.preimage measurable_snd)
      (measurable_radialProb_prod hz hL (hgx_meas x)) measurable_const).aestronglyMeasurable
  have hF_int : ∀ x, Integrable (F x) μ := fun x ↦ by
    refine Integrable.of_bound (hF_meas x) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g p.2 x p.1)]
      exact radialProb_le_one z L g p.2 x p.1
    · simp
  have hG_meas : ∀ x ∈ ball xBar ε, AEStronglyMeasurable (G x) μ := fun x hx ↦
    (measurable_radialProbGrad_prod_ite hz hL hg hg_cvx hC_meas (hsl_Csl x hx)).aestronglyMeasurable
  have hG_int : ∀ x ∈ ball xBar ε, Integrable (G x) μ := fun x hx ↦
    Integrable.of_bound (hG_meas x hx) κ₀ (Filter.Eventually.of_forall fun p ↦ h_bound x hx p.1 p.2)
  have hprob_eq : probFun ν z L g = fun x ↦ ∫ p, F x p ∂μ := by
    ext x
    rw [probFun_eq_integral_prod_radialProb hz hL (hgx_meas x)]
    refine integral_congr_ae ?_
    filter_upwards [hS_ae] with p hp
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
  have hpoint : ∀ x₀ ∈ ball xBar ε,
      HasFDerivAt (probFun ν z L g)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∫ p, G x₀ p ∂μ)) x₀ := by
    intro x₀ hx₀
    have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
        (hG_meas x₀ hx₀)
    have h_lip : ∀ᵐ p ∂μ, LipschitzOnWith (nnabs κ₀) (fun x ↦ F x p) (ball xBar ε) := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      rw [Real.nnabs_of_nonneg hκ₀]
      by_cases hc : p.2 ∈ C_sl
      · have heq_f : (fun x ↦ F x p) = fun x ↦ radialProb z L g p.2 x p.1 := by
          ext x; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
        rw [heq_f]
        exact (h_cd_lip p.2 hc p.1).2
      · have heq_f : (fun x ↦ F x p) = fun _ ↦ (0 : ℝ) := by
          ext x; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
        rw [heq_f]
        exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken (by simp)
    have h_diff : ∀ᵐ p ∂μ, HasFDerivAt (fun x ↦ F x p) (F' x₀ p) x₀ := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      by_cases hc : p.2 ∈ C_sl
      · have heq_f : (fun x ↦ F x p) = fun x ↦ radialProb z L g p.2 x p.1 := by
          ext x; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
        have heq_f' : F' x₀ p = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (radialProbGrad z L g p.2 x₀ p.1) := by
          dsimp only [F', G]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        rw [heq_f, heq_f']
        have hneg₀ : g x₀ (z p.2) < 0 := hsl_Csl x₀ hx₀ p.2 hc
        rcases mem_finDirSet_or_mem_infDirSet_of_neg (hg_cvx x₀) hneg₀ p.1 with hfin | hinf
        · exact (hasStrictFDerivAt_radialProb_of_finDirSet hg hg_cvx hneg₀ hfin).1.hasFDerivAt
        · have hgrad_eq := (h_grad x₀ hx₀ p.1 p.2 hc).2.1
          have hd := ((h_cd_lip p.2 hc p.1).1.differentiableOn one_ne_zero x₀ hx₀).differentiableAt
            (isOpen_ball.mem_nhds hx₀)
          have hfd := hd.hasGradientAt.hasFDerivAt
          rwa [hgrad_eq] at hfd
      · have heq_f : (fun x ↦ F x p) = fun _ ↦ (0 : ℝ) := by
          ext x; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
        have heq_f' : F' x₀ p = 0 := by
          dsimp only [F', G]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, map_zero]
        rw [heq_f, heq_f']
        exact hasFDerivAt_const (0 : ℝ) x₀
    obtain ⟨_, hint_deriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
      (isOpen_ball.mem_nhds hx₀) (Filter.Eventually.of_forall hF_meas) (hF_int x₀)
      hF'_meas h_lip (integrable_const κ₀) h_diff
    have hcomm : ∫ p, F' x₀ p ∂μ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∫ p, G x₀ p ∂μ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry.integral_comp_comm
        (G x₀)
    rw [hprob_eq, ← hcomm]
    exact hint_deriv
  have hcont_int : ContinuousOn (fun x ↦ ∫ p, G x p ∂μ) (ball xBar ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun _ : P ↦ κ₀)
      (fun x ↦ hG_meas x.1 x.2)
      (fun x ↦ Filter.Eventually.of_forall fun p ↦ h_bound x.1 x.2 p.1 p.2)
      (integrable_const κ₀) ?_
    filter_upwards [hS_ae] with p hp
    have hcont_on : ContinuousOn (fun x ↦ radialProbGrad z L g p.2 x p.1) (ball xBar ε) := by
      have hcd_f := (h_cd_lip p.2 hp p.1).1
      have hcont_grad : ContinuousOn (gradient (fun y ↦ radialProb z L g p.2 y p.1))
          (ball xBar ε) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
          (hcd_f.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      exact hcont_grad.congr fun x hx ↦ (h_grad x hx p.1 p.2 hp).2.1.symm
    have heq_sub : (fun x : ball xBar ε ↦ G x.1 p) =
        fun x : ball xBar ε ↦ radialProbGrad z L g p.2 x.1 p.1 := by
      ext x
      have hite : G x.1 p = radialProbGrad z L g p.2 x.1 p.1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hp h
      rw [hite]
    rw [heq_sub]
    exact continuousOn_iff_continuous_domRestrict.mp hcont_on
  have hcd_on : ContDiffOn ℝ 1 (probFun ν z L g) (ball xBar ε) :=
    contDiffOn_one_of_hasFDerivAt_continuousOn isOpen_ball hpoint
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
        hcont_int)
  let κHat : ℝ := κ₀ * μ.real Set.univ
  have hκHat : 0 ≤ κHat := mul_nonneg hκ₀ measureReal_nonneg
  have hgrad_prod : ∀ x ∈ ball xBar ε,
      gradient (probFun ν z L g) x = ∫ p : P, radialProbGrad z L g p.2 x p.1 ∂μ := by
    intro x hx
    have h1 : gradient (probFun ν z L g) x = ∫ p, G x p ∂μ := by
      rw [gradient, (hpoint x hx).fderiv, LinearIsometryEquiv.symm_apply_apply]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hS_ae] with p hp
    exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  refine ⟨ε, hε, κHat, hκHat, hcd_on, fun x hx ↦ hcd_on.contDiffAt (isOpen_ball.mem_nhds hx),
    ?_, hgrad_prod, ?_⟩
  · intro x hx
    have h1 : gradient (probFun ν z L g) x = ∫ p, G x p ∂μ := by
      rw [gradient, (hpoint x hx).fderiv, LinearIsometryEquiv.symm_apply_apply]
    rw [h1]
    calc ‖∫ p, G x p ∂μ‖ ≤ ∫ p, ‖G x p‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : P, κ₀ ∂μ :=
          integral_mono (hG_int x hx).norm (integrable_const κ₀) fun p ↦ h_bound x hx p.1 p.2
      _ = κHat := by rw [integral_const, smul_eq_mul, mul_comm]
  · intro x hx
    rw [hgrad_prod x hx]
    have h1 : ∫ p : P, radialProbGrad z L g p.2 x p.1 ∂μ = ∫ p : P, G x p ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hS_ae] with p hp
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
    rw [h1, integral_prod_symm _ (hG_int x hx)]
    refine integral_congr_ae ?_
    filter_upwards [hC_ae] with c hc
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    exact ite_eq_left_iff.mpr fun h ↦ absurd hc h

end TheoremOne

end Papers.arxiv_2411_02721

