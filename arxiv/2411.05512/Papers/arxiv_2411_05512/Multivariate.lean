module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismihan Bayramoglu, Pelin Ersin, "The
   multivariate local dependence function", arXiv:2411.05512 (arXiv:2411.05512v1),
   https://arxiv.org/abs/2411.05512. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_05512.Bivariate
public import Papers.arxiv_2411_05512.Predictor

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# The Multivariate Local Dependence Function: Definitions and Expansions

This module formalizes under standard Lean axioms the $n$-variate extension of the
Bairamov–Kotz local dependence function, its $2^n$ central-moment subset expansion, its explicit
$12$-term four-variate specialization, its consistency with `bivLocalDep` at $n = 2$, and
product-copula vanishing under mutual independence from Bayramoglu and Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`).

## Main declarations

* `Papers.«arxiv-2411.05512».leaveOneOut`, `Papers.«arxiv-2411.05512».leaveOneOutPt`,
  `Papers.«arxiv-2411.05512».multivResid`, `Papers.«arxiv-2411.05512».multivStdResid`:
  leave-one-out conditioning maps and conditional residuals.
* `Papers.«arxiv-2411.05512».multivSubCorr`, `Papers.«arxiv-2411.05512».multivCorr`,
  `Papers.«arxiv-2411.05512».multivLocalDepNum`, `Papers.«arxiv-2411.05512».multivLocalDepDenom`,
  `Papers.«arxiv-2411.05512».multivLocalDep`: standardized central subset correlations and the
  $n$-variate local dependence function $H(x_1, \dots, x_n)$.
* `Papers.«arxiv-2411.05512».condExpAt_comp_measurableEquiv_ae_eq`,
  `Papers.«arxiv-2411.05512».multivLocalDep_two_ae_eq_bivLocalDep`: invariance of `condExpAt`
  under measurable equivalences and consistency of `multivLocalDep` with `bivLocalDep` at $n = 2$.
* `Papers.«arxiv-2411.05512».integrable_finset_prod_of_memLp`,
  `Papers.«arxiv-2411.05512».multivLocalDepNum_eq_sum_powerset`,
  `Papers.«arxiv-2411.05512».multivLocalDep_eq_stdResid_div`,
  `Papers.«arxiv-2411.05512».multivLocalDep_four_eq`: $L^n$ subset-product integrability, master
  $2^n$ subset expansions, and explicit $12$-term four-variate formula.
* `Papers.«arxiv-2411.05512».jointCDF_eq_prod_of_iIndepFun`,
  `Papers.«arxiv-2411.05512».multivLocalDep_ae_eq_zero_pi_of_iIndepFun`,
  `Papers.«arxiv-2411.05512».multivLocalDep_ae_eq_zero_joint_of_iIndepFun`: product-copula
  factorization and almost-everywhere vanishing under mutual independence.

## Source correspondence

* Section 4 (`The_multivariate_local_dependence_function.tex`, lines 975–1033) of
  `arXiv:2411.05512v1`: `leaveOneOut`, `leaveOneOutPt`, `multivResid`, `multivStdResid`,
  `multivSubCorr`, `multivCorr`, `multivLocalDepNum`, `multivLocalDepDenom`, `multivLocalDep`,
  `condExpAt_comp_measurableEquiv_ae_eq`, `multivStdResid_two_ae_eq_bivStdResid`,
  `multivLocalDep_two_ae_eq_bivLocalDep`, `integrable_finset_prod_of_memLp`,
  `multivLocalDepNum_eq_sum_powerset`, `multivLocalDep_eq_sum_univ_div`,
  `multivLocalDep_eq_stdResid_div`, `measurable_multivLocalDep_of_memLp`, `multivLocalDep_four_eq`.
* Section 4.1, Theorem 3, Part 1 (lines 1039–1042) of `arXiv:2411.05512v1`:
  `jointCDF_eq_prod_of_iIndepFun`, `indepFun_leaveOneOut_of_iIndepFun`,
  `integral_prod_sub_eq_zero_of_iIndepFun_subtype`, `multivSubCorr_eq_zero_of_iIndepFun_subtype`,
  `multivLocalDep_ae_eq_zero_joint_of_iIndepFun`, `multivLocalDep_ae_eq_zero_pi_of_iIndepFun`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2411_05512

/-! ### 1. Leave-One-Out Predictors, Subset Moments, and `n = 2` Consistency Bridge -/

section DefinitionsAndTwoBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Leave-one-out conditioning tuple omitting coordinate `i` of `X : Fin n → Ω → ℝ`. -/
def leaveOneOut {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : {j : Fin n // j ≠ i} → ℝ :=
  fun j ↦ X j.1 ω

/-- Definitional unfolding of `leaveOneOut`. -/
theorem leaveOneOut_def {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    leaveOneOut X i ω = fun j ↦ X j.1 ω := by rfl

/-- Coordinate evaluation of `leaveOneOut`. -/
@[simp, grind =]
theorem leaveOneOut_apply {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω)
    (j : {j : Fin n // j ≠ i}) : leaveOneOut X i ω j = X j.1 ω := by rfl

/-- Measurability of `leaveOneOut X i` when all coordinates `X j` are measurable. -/
@[fun_prop]
theorem measurable_leaveOneOut {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (i : Fin n) : Measurable (leaveOneOut X i) := Measurable.of_eval fun j ↦ hX j.1

/-- Almost-everywhere measurability of `leaveOneOut X i` under coordinate `AEMeasurable`. -/
theorem aemeasurable_leaveOneOut {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ j, AEMeasurable (X j) P) (i : Fin n) : AEMeasurable (leaveOneOut X i) P :=
  AEMeasurable.of_eval fun j ↦ hX j.1

/-- Leave-one-out evaluation point $(x_j)_{j \ne i}$ omitting coordinate `i` of `x : Fin n → ℝ`. -/
def leaveOneOutPt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : {j : Fin n // j ≠ i} → ℝ := fun j ↦ x j.1

/-- Definitional unfolding of `leaveOneOutPt`. -/
theorem leaveOneOutPt_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    leaveOneOutPt x i = fun j ↦ x j.1 := by rfl

/-- Coordinate evaluation of `leaveOneOutPt`. -/
@[simp, grind =]
theorem leaveOneOutPt_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : {j : Fin n // j ≠ i}) :
    leaveOneOutPt x i j = x j.1 := by rfl

/-- Continuity of `x ↦ leaveOneOutPt x i` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_leaveOneOutPt {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ leaveOneOutPt x i) := continuous_pi fun j ↦ continuous_apply j.1

/-- Measurability of `x ↦ leaveOneOutPt x i` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_leaveOneOutPt {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ leaveOneOutPt x i) := (continuous_leaveOneOutPt i).measurable

/-- Factorization of `leaveOneOut X i` through `leaveOneOutPt · i` composed with `ω ↦ (X k ω)_k`. -/
theorem leaveOneOut_eq_comp {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) :
    leaveOneOut X i = (fun x : Fin n → ℝ ↦ leaveOneOutPt x i) ∘ (fun ω k ↦ X k ω) := by rfl

/-- Unstandardized $i$th leave-one-out conditional residual
$\mathbb{E}[X_i] - \mathbb{E}[X_i \mid X_{\ne i} = x_{\ne i}]$. -/
def multivResid {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  (∫ ω, X i ω ∂P) - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i)

/-- Definitional unfolding of `multivResid`. -/
theorem multivResid_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) (x : Fin n → ℝ) : multivResid X P i x =
      (∫ ω, X i ω ∂P) - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) := by rfl

/-- Measurability of `multivResid X P i` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_multivResid {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) : Measurable (multivResid X P i) :=
  measurable_const.sub
    ((measurable_condExpAt (X i) (leaveOneOut X i) P).comp (measurable_leaveOneOutPt i))

/-- Standardized $i$th leave-one-out conditional residual `multivResid X P i x / √Var[X i; P]`. -/
def multivStdResid {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) (x : Fin n → ℝ) : ℝ := multivResid X P i x / √Var[X i; P]

/-- Definitional unfolding of `multivStdResid`. -/
theorem multivStdResid_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) (x : Fin n → ℝ) : multivStdResid X P i x = multivResid X P i x / √Var[X i; P] := by
  rfl

/-- Measurability of `multivStdResid X P i` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_multivStdResid {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (i : Fin n) : Measurable (multivStdResid X P i) := (measurable_multivResid X P i).div_const _

/-- Standardized central subset moment
$\rho_S = \mathbb{E}[\prod_{i \in S} (X_i - \mathbb{E}[X_i])] / \prod_{i \in S} \sigma_i$. -/
def multivSubCorr {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) (S : Finset (Fin n)) : ℝ :=
  (∫ ω, (∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) / (∏ i ∈ S, √Var[X i; P])

/-- Definitional unfolding of `multivSubCorr`. -/
theorem multivSubCorr_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) (S : Finset (Fin n)) :
    multivSubCorr X P S =
      (∫ ω, (∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) / (∏ i ∈ S, √Var[X i; P]) := by rfl

/-- On `∅`, `multivSubCorr X P ∅ = 1` under any probability measure `P`. -/
@[simp, grind =]
theorem multivSubCorr_empty {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    multivSubCorr X P ∅ = 1 := by simp [multivSubCorr]

/-- On `{i}`, `multivSubCorr X P {i} = 0` whenever `X i` is `P`-integrable. -/
theorem multivSubCorr_singleton {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (i : Fin n) (hXi : Integrable (X i) P) :
    multivSubCorr X P {i} = 0 := by
  simp only [multivSubCorr, Finset.prod_singleton]
  rw [integral_sub hXi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
    zero_div]

/-- On `{i, j}` with `i ≠ j`, `multivSubCorr X P {i, j} = pearsonCorr (X i) (X j) P`. -/
theorem multivSubCorr_pair {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) {i j : Fin n}
    (hij : i ≠ j) : multivSubCorr X P {i, j} = ProbabilityTheory.pearsonCorr (X i) (X j) P := by
  rw [multivSubCorr, Finset.prod_pair hij, ProbabilityTheory.pearsonCorr_def, covariance]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ Finset.prod_pair hij)

/-- Full $n$-way standardized central moment `multivSubCorr X P Finset.univ`. -/
def multivCorr {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) : ℝ := multivSubCorr X P Finset.univ

/-- Definitional unfolding of `multivCorr`. -/
theorem multivCorr_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) :
    multivCorr X P = multivSubCorr X P Finset.univ := by rfl

/-- For `X : Fin 2 → Ω → ℝ`, `multivCorr X P` equals `pearsonCorr (X 0) (X 1) P`. -/
theorem multivCorr_two (X : Fin 2 → Ω → ℝ) (P : Measure Ω) :
    multivCorr X P = ProbabilityTheory.pearsonCorr (X 0) (X 1) P := by
  rw [multivCorr, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact multivSubCorr_pair X P (by decide)

/-- Numerator $\mathbb{E}[\prod_{i=1}^n (X_i - \mathbb{E}[X_i \mid X_{\ne i} = x_{\ne i}])]$ of the
$n$-variate local dependence function. -/
def multivLocalDepNum {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : ℝ :=
  ∫ ω, (∏ i : Fin n, (X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i))) ∂P

/-- Definitional unfolding of `multivLocalDepNum`. -/
theorem multivLocalDepNum_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : multivLocalDepNum X P x =
      ∫ ω, (∏ i : Fin n, (X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i))) ∂P := by
  rfl

/-- Denominator $\prod_{i=1}^n \sqrt{\mathbb{E}[(X_i -
\mathbb{E}[X_i \mid X_{\ne i} = x_{\ne i}])^2]}$ of the $n$-variate local dependence function. -/
def multivLocalDepDenom {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, √(∫ ω, (X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i)) ^ 2 ∂P)

/-- Definitional unfolding of `multivLocalDepDenom`. -/
theorem multivLocalDepDenom_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : multivLocalDepDenom X P x =
      ∏ i : Fin n,
        √(∫ ω, (X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i)) ^ 2 ∂P) := by rfl

/-- **Multivariate local dependence function**
`multivLocalDepNum X P x / multivLocalDepDenom X P x`. -/
def multivLocalDep {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : ℝ := multivLocalDepNum X P x / multivLocalDepDenom X P x

/-- Definitional unfolding of `multivLocalDep`. -/
theorem multivLocalDep_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Fin n → ℝ) : multivLocalDep X P x = multivLocalDepNum X P x / multivLocalDepDenom X P x :=
  by rfl

/-- **Invariance of `condExpAt` under measurable equivalences**: for `e : E ≃ᵐ F`,
`w ↦ condExpAt U (e ∘ W) P (e w)` agrees `P.map W`-almost everywhere with `condExpAt U W P`. -/
theorem condExpAt_comp_measurableEquiv_ae_eq {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {U : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (e : E ≃ᵐ F) :
    (fun w ↦ condExpAt U (e ∘ W) P (e w)) =ᵐ[P.map W] condExpAt U W P := by
  let κ : Kernel F ℝ := (condDistrib U W P).comap e.symm e.symm.measurable
  have hmap_e : (P.map W).map e = P.map (e ∘ W) :=
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hW
  have hcomp : P.map (fun ω ↦ ((e ∘ W) ω, U ω)) = P.map (e ∘ W) ⊗ₘ κ := by
    have h1 : P.map (fun ω ↦ ((e ∘ W) ω, U ω)) =
        (P.map (fun ω ↦ (W ω, U ω))).map (Prod.map e id) := by
      rw [AEMeasurable.map_map_of_aemeasurable (e.measurable.prodMap measurable_id).aemeasurable
        (hW.prodMk hU)]; rfl
    rw [h1, ← compProd_map_condDistrib hW hU, ← hmap_e]; ext s hs
    rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply (hs.preimage (e.measurable.prodMap measurable_id)),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
    refine lintegral_congr fun w ↦ ?_
    simp only [κ, Kernel.comap_apply, e.symm_apply_apply]; rfl
  have hcond : condDistrib U (e ∘ W) P =ᵐ[P.map (e ∘ W)] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd (e.measurable.comp_aemeasurable hW) hU hcomp
  have hae_F : condExpAt U (e ∘ W) P =ᵐ[P.map (e ∘ W)] fun f ↦ condExpAt U W P (e.symm f) := by
    filter_upwards [condExpAt_ae_eq_of_condDistrib_ae_eq hcond] with f hf
    rw [hf, condExpAt_def]; rfl
  have hmp : MeasurePreserving e (P.map W) (P.map (e ∘ W)) := ⟨e.measurable, hmap_e⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae_F] with w hw
  simpa [Function.comp_apply] using hw

private def finTwoComplZeroEquiv : ℝ ≃ᵐ ({j : Fin 2 // j ≠ 0} → ℝ) where
  toFun y _ := y
  invFun w := w ⟨1, one_ne_zero⟩
  left_inv _ := rfl
  right_inv w := by ext ⟨j, hj⟩; fin_cases j; exacts [(hj rfl).elim, rfl]
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
  measurable_invFun := measurable_pi_apply _

private def finTwoComplOneEquiv : ℝ ≃ᵐ ({j : Fin 2 // j ≠ 1} → ℝ) where
  toFun x _ := x
  invFun w := w ⟨0, zero_ne_one⟩
  left_inv _ := rfl
  right_inv w := by ext ⟨j, hj⟩; fin_cases j; exacts [rfl, (hj rfl).elim]
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
  measurable_invFun := measurable_pi_apply _

private lemma condExpAt_two_ae {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∀ᵐ p : ℝ × ℝ ∂(P.map X).prod (P.map Y),
      condExpAt X (leaveOneOut ![X, Y] 0) P (leaveOneOutPt ![p.1, p.2] 0) = condExpAt X Y P p.2 ∧
      condExpAt Y (leaveOneOut ![X, Y] 1) P (leaveOneOutPt ![p.1, p.2] 1) =
        condExpAt Y X P p.1 := by
  have hc0 : finTwoComplZeroEquiv ∘ Y = leaveOneOut ![X, Y] 0 := by
    ext ω ⟨j, hj⟩; fin_cases j; exacts [(hj rfl).elim, rfl]
  have hc1 : finTwoComplOneEquiv ∘ X = leaveOneOut ![X, Y] 1 := by
    ext ω ⟨j, hj⟩; fin_cases j; exacts [rfl, (hj rfl).elim]
  have haeY := (Measure.quasiMeasurePreserving_snd (μ := P.map X) (ν := P.map Y)).ae_eq_comp
    (condExpAt_comp_measurableEquiv_ae_eq hX hY finTwoComplZeroEquiv)
  have haeX := (Measure.quasiMeasurePreserving_fst (μ := P.map X) (ν := P.map Y)).ae_eq_comp
    (condExpAt_comp_measurableEquiv_ae_eq hY hX finTwoComplOneEquiv)
  filter_upwards [haeY, haeX] with ⟨x, y⟩ hy hx
  have hp0 : finTwoComplZeroEquiv y = leaveOneOutPt ![x, y] 0 := by
    ext ⟨j, hj⟩; fin_cases j; exacts [(hj rfl).elim, rfl]
  have hp1 : finTwoComplOneEquiv x = leaveOneOutPt ![x, y] 1 := by
    ext ⟨j, hj⟩; fin_cases j; exacts [rfl, (hj rfl).elim]
  exact ⟨by dsimp only; rw [← hc0, ← hp0]; exact hy, by dsimp only; rw [← hc1, ← hp1]; exact hx⟩

/-- Consistency of `multivStdResid ![X, Y] P` with `(bivStdResidX, bivStdResidY)` almost
everywhere on `(P.map X).prod (P.map Y)`. -/
theorem multivStdResid_two_ae_eq_bivStdResid {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∀ᵐ p : ℝ × ℝ ∂(P.map X).prod (P.map Y),
      multivStdResid ![X, Y] P 0 ![p.1, p.2] = bivStdResidX X Y P p.2 ∧
      multivStdResid ![X, Y] P 1 ![p.1, p.2] = bivStdResidY X Y P p.1 := by
  filter_upwards [condExpAt_two_ae hX.aemeasurable hY.aemeasurable] with p ⟨hy, hx⟩
  rw [multivStdResid_def, multivResid_def, multivStdResid_def, multivResid_def,
    bivStdResidX_def, bivResidX_def, bivStdResidY_def, bivResidY_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hy, hx]; exact ⟨rfl, rfl⟩

/-- **`n = 2` consistency bridge**: for square-integrable `X` and `Y` under `P`,
`(x, y) ↦ multivLocalDep ![X, Y] P ![x, y]` agrees a.e. on `(P.map X).prod (P.map Y)` with
`bivLocalDep X Y P`. -/
theorem multivLocalDep_two_ae_eq_bivLocalDep {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (fun p : ℝ × ℝ ↦ multivLocalDep ![X, Y] P ![p.1, p.2]) =ᵐ[(P.map X).prod (P.map Y)]
      bivLocalDep X Y P := by
  filter_upwards [condExpAt_two_ae hX.aemeasurable hY.aemeasurable] with p ⟨hy, hx⟩
  rw [multivLocalDep_def, multivLocalDepNum_def, multivLocalDepDenom_def, bivLocalDep_def]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hy, hx]

end DefinitionsAndTwoBridge

/-! ### 2. Subset Product Integrability, Master $2^n$ Expansion, and $n = 4$ Formula -/

section SubsetExpansionAndFour

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma aestronglyMeasurable_finset_prod {ι : Type*} {U : ι → Ω → ℝ} {P : Measure Ω}
    (S : Finset ι) (hU : ∀ i ∈ S, AEStronglyMeasurable (U i) P) :
    AEStronglyMeasurable (fun ω ↦ ∏ i ∈ S, U i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hU i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hU j (Finset.mem_insert_of_mem hj))

/-- **Subset product integrability**: if every `U i` (`i : Fin n`) belongs to $L^n(P)$ under a
finite measure `P`, then $\omega \mapsto \prod_{i \in S} U_i(\omega)$ is `P`-integrable for every
subset `S : Finset (Fin n)`. -/
theorem integrable_finset_prod_of_memLp {n : ℕ} {U : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : ∀ i : Fin n, MemLp (U i) n P)
    (S : Finset (Fin n)) : Integrable (fun ω ↦ ∏ i ∈ S, U i ω) P := by
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + ∑ i ∈ S, ‖U i ω‖ ^ n) P :=
    (integrable_const 1).add (integrable_finsetSum S fun i _ ↦ (hU i).integrable_norm_pow')
  refine hdom.mono' (aestronglyMeasurable_finset_prod S fun i _ ↦ (hU i).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  have hsum_nn : 0 ≤ ∑ i ∈ S, ‖U i ω‖ ^ n :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) n
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i ↦ |U i ω|) hne
    have hprod_le : ∏ i ∈ S, |U i ω| ≤ |U i₀ ω| ^ S.card :=
      (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (U i ω)) fun i hi ↦ hmax i hi).trans_eq
        (Finset.prod_const _)
    have hcard : S.card ≤ n := (S.card_le_univ).trans_eq (Fintype.card_fin n)
    rcases le_total |U i₀ ω| 1 with hle1 | hge1
    · linarith [pow_le_one₀ (n := S.card) (abs_nonneg (U i₀ ω)) hle1]
    · have hpown : |U i₀ ω| ^ S.card ≤ |U i₀ ω| ^ n := pow_le_pow_right₀ hge1 hcard
      have hmem_le : |U i₀ ω| ^ n ≤ ∑ i ∈ S, ‖U i ω‖ ^ n := by
        simpa only [Real.norm_eq_abs] using Finset.single_le_sum (f := fun i ↦ |U i ω| ^ n)
          (fun i _ ↦ pow_nonneg (abs_nonneg _) n) hi₀
      linarith

/-- **Master $2^n$ powerset expansion of `multivLocalDepNum`**: for `∀ i, MemLp (X i) n P`,
`multivLocalDepNum X P x` equals the sum over all `S : Finset (Fin n)` of
$\mathbb{E}[\prod_{i \in S} (X_i - \mathbb{E}[X_i])] \prod_{i \in S^c} \mathrm{multivResid}_i(x)$.
-/
theorem multivLocalDepNum_eq_sum_powerset {n : ℕ} {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i : Fin n, MemLp (X i) n P)
    (x : Fin n → ℝ) : multivLocalDepNum X P x = ∑ S : Finset (Fin n),
      (∫ ω, (∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) * (∏ i ∈ Sᶜ, multivResid X P i x) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hY : ∀ i : Fin n, MemLp (Y i) n P := fun i ↦ (hX i).sub (memLp_const _)
  have hexpand (ω : Ω) :
      (∏ i : Fin n, (X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i))) =
        ∑ S : Finset (Fin n), (∏ i ∈ S, Y i ω) * (∏ i ∈ Sᶜ, multivResid X P i x) := by
    simp_rw [show ∀ i : Fin n,
        X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) =
          Y i ω + multivResid X P i x from fun i ↦ by dsimp only [Y, multivResid]; ring]
    rw [Finset.prod_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.compl_eq_univ_sdiff]
  rw [multivLocalDepNum_def, integral_congr_ae (.of_forall hexpand),
    integral_finsetSum Finset.univ fun S _ ↦
      (integrable_finset_prod_of_memLp hY S).mul_const _]
  exact Finset.sum_congr rfl fun S _ ↦ integral_mul_const _ _

/-- **Full standardized powerset expansion of `multivLocalDep`** over all `S : Finset (Fin n)`. -/
theorem multivLocalDep_eq_sum_univ_div {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i : Fin n, MemLp (X i) n P)
    (hV : ∀ i : Fin n, Var[X i; P] ≠ 0) (x : Fin n → ℝ) :
    multivLocalDep X P x =
      (∑ S : Finset (Fin n), multivSubCorr X P S * (∏ i ∈ Sᶜ, multivStdResid X P i x)) /
        (∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2)) := by
  let σ : Fin n → ℝ := fun i ↦ √Var[X i; P]
  have hV_pos (i : Fin n) : 0 < Var[X i; P] := (variance_nonneg (X i) P).lt_of_ne' (hV i)
  have hσ_pos (i : Fin n) : 0 < σ i := Real.sqrt_pos.mpr (hV_pos i)
  have hX2 (i : Fin n) : MemLp (X i) 2 P := (hX i).mono_exponent (by exact_mod_cast hn)
  have hnum : multivLocalDepNum X P x = (∏ i : Fin n, σ i) *
      ∑ S : Finset (Fin n), multivSubCorr X P S * (∏ i ∈ Sᶜ, multivStdResid X P i x) := by
    rw [multivLocalDepNum_eq_sum_powerset hX x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hS_ne : (∏ i ∈ S, σ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ_pos i).ne'
    have hm : (∫ ω, (∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) =
        multivSubCorr X P S * (∏ i ∈ S, σ i) := by
      rw [multivSubCorr_def]; exact (div_mul_cancel₀ _ hS_ne).symm
    have hr : (∏ i ∈ Sᶜ, multivResid X P i x) =
        (∏ i ∈ Sᶜ, multivStdResid X P i x) * (∏ i ∈ Sᶜ, σ i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [multivStdResid_def, div_mul_cancel₀ _ (hσ_pos i).ne']
    rw [hm, hr, show multivSubCorr X P S * (∏ i ∈ S, σ i) *
        ((∏ i ∈ Sᶜ, multivStdResid X P i x) * (∏ i ∈ Sᶜ, σ i)) =
        ((∏ i ∈ S, σ i) * (∏ i ∈ Sᶜ, σ i)) *
          (multivSubCorr X P S * (∏ i ∈ Sᶜ, multivStdResid X P i x)) by ring,
      Finset.prod_mul_prod_compl S σ]
  have hden : multivLocalDepDenom X P x =
      (∏ i : Fin n, σ i) * (∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2)) := by
    rw [multivLocalDepDenom_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_sub_condExpAt_sq (hX2 i) (leaveOneOutPt x i), ← multivResid_def]
    have hfac : Var[X i; P] + multivResid X P i x ^ 2 =
        σ i ^ 2 * (1 + multivStdResid X P i x ^ 2) := by
      dsimp only [σ]
      rw [multivStdResid_def, div_pow, mul_add, mul_one,
        mul_div_cancel₀ _ (pow_ne_zero 2 (hσ_pos i).ne'), Real.sq_sqrt (hV_pos i).le]
    rw [hfac, Real.sqrt_mul (sq_nonneg (σ i)), Real.sqrt_sq (hσ_pos i).le]
  rw [multivLocalDep_def, hnum, hden,
    mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ_pos i).ne')]

private lemma sum_powerset_split_two_le {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h1 : ∀ i : Fin n, f {i} = 0) : (∑ S : Finset (Fin n), f S) =
      f ∅ + ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ 2 ≤ S.card), f S := by
  rw [← Finset.powerset_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ.powerset
    (fun S : Finset (Fin n) ↦ 2 ≤ S.card), add_comm]
  congr 1
  have hempty : (∅ : Finset (Fin n)) ∈
      Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ ¬ 2 ≤ S.card) := by simp
  rw [Finset.sum_eq_single ∅]
  · intro S hS hSne
    rw [Finset.mem_filter] at hS
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    exact h1 i
  · exact fun hnot ↦ (hnot hempty).elim

/-- **Standardized subset-moment expansion of `multivLocalDep`**: all singleton subset terms vanish
and only `S = ∅` plus subsets with `2 ≤ S.card` remain. -/
theorem multivLocalDep_eq_stdResid_div {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i : Fin n, MemLp (X i) n P)
    (hV : ∀ i : Fin n, Var[X i; P] ≠ 0) (x : Fin n → ℝ) :
    multivLocalDep X P x =
      ((∏ i : Fin n, multivStdResid X P i x) +
        ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ 2 ≤ S.card),
          multivSubCorr X P S * (∏ i ∈ Sᶜ, multivStdResid X P i x)) /
        (∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2)) := by
  have hXi (i : Fin n) : Integrable (X i) P :=
    (hX i).integrable (by exact_mod_cast (by omega : 1 ≤ n))
  rw [multivLocalDep_eq_sum_univ_div hn hX hV x,
    sum_powerset_split_two_le (fun i ↦ by rw [multivSubCorr_singleton i (hXi i), zero_mul])]
  simp

/-- Measurability of `multivLocalDep X P` on `Fin n → ℝ` when `2 ≤ n` and `∀ i, MemLp (X i) n P`. -/
theorem measurable_multivLocalDep_of_memLp {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i : Fin n, MemLp (X i) n P) :
    Measurable (multivLocalDep X P) := by
  have hX2 (i : Fin n) : MemLp (X i) 2 P := (hX i).mono_exponent (by exact_mod_cast hn)
  have hnum : Measurable (multivLocalDepNum X P) := by
    rw [funext (multivLocalDepNum_eq_sum_powerset hX)]
    exact Finset.measurable_sum Finset.univ fun S _ ↦
      measurable_const.mul (Finset.measurable_prod Sᶜ fun i _ ↦ measurable_multivResid X P i)
  have hden : Measurable (multivLocalDepDenom X P) := by
    rw [show multivLocalDepDenom X P = fun x ↦
        ∏ i : Fin n, √(Var[X i; P] + multivResid X P i x ^ 2) by
      ext x; rw [multivLocalDepDenom_def]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [integral_sub_condExpAt_sq (hX2 i) (leaveOneOutPt x i), ← multivResid_def]]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_const.add ((measurable_multivResid X P i).pow_const 2)).sqrt
  exact hnum.div hden

/-- **Explicit $12$-term specialization of `multivLocalDep` at $n = 4$**. -/
theorem multivLocalDep_four_eq {X : Fin 4 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin 4, MemLp (X i) 4 P) (hV : ∀ i : Fin 4, Var[X i; P] ≠ 0) (x : Fin 4 → ℝ) :
    multivLocalDep X P x =
      (multivCorr X P +
        multivSubCorr X P {0, 1, 2} * multivStdResid X P 3 x +
        multivSubCorr X P {1, 2, 3} * multivStdResid X P 0 x +
        multivSubCorr X P {0, 2, 3} * multivStdResid X P 1 x +
        multivSubCorr X P {0, 1, 3} * multivStdResid X P 2 x +
        ProbabilityTheory.pearsonCorr (X 0) (X 1) P *
          multivStdResid X P 2 x * multivStdResid X P 3 x +
        ProbabilityTheory.pearsonCorr (X 0) (X 2) P *
          multivStdResid X P 1 x * multivStdResid X P 3 x +
        ProbabilityTheory.pearsonCorr (X 0) (X 3) P *
          multivStdResid X P 1 x * multivStdResid X P 2 x +
        ProbabilityTheory.pearsonCorr (X 1) (X 2) P *
          multivStdResid X P 0 x * multivStdResid X P 3 x +
        ProbabilityTheory.pearsonCorr (X 1) (X 3) P *
          multivStdResid X P 0 x * multivStdResid X P 2 x +
        ProbabilityTheory.pearsonCorr (X 2) (X 3) P *
          multivStdResid X P 0 x * multivStdResid X P 1 x +
        multivStdResid X P 0 x * multivStdResid X P 1 x *
          multivStdResid X P 2 x * multivStdResid X P 3 x) /
      (√(1 + multivStdResid X P 0 x ^ 2) * √(1 + multivStdResid X P 1 x ^ 2) *
        √(1 + multivStdResid X P 2 x ^ 2) * √(1 + multivStdResid X P 3 x ^ 2)) := by
  rw [multivLocalDep_eq_stdResid_div (by decide : 2 ≤ 4) hX hV x,
    show (Finset.univ : Finset (Fin 4)).powerset.filter (fun S ↦ 2 ≤ S.card) =
      {{0, 1, 2, 3}, {0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3},
        {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide,
    Finset.compl_univ, Finset.prod_empty, mul_one, ← multivCorr_def,
    show ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} by decide,
    show ({1, 2, 3} : Finset (Fin 4))ᶜ = {0} by decide,
    show ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} by decide,
    show ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} by decide,
    show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide,
    show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide,
    show ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} by decide,
    show ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} by decide,
    show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} by decide,
    show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} by decide]
  simp only [Finset.prod_singleton, Fin.prod_univ_four]
  rw [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    multivSubCorr_pair X P (by decide), multivSubCorr_pair X P (by decide),
    multivSubCorr_pair X P (by decide), multivSubCorr_pair X P (by decide),
    multivSubCorr_pair X P (by decide), multivSubCorr_pair X P (by decide)]
  congr 1; ring

end SubsetExpansionAndFour

/-! ### 3. Joint Independence and Product-Copula Factorization -/

section JointIndependence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Joint CDF product-copula identity under mutual independence**. -/
theorem jointCDF_eq_prod_of_iIndepFun {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω}
    (hind : iIndepFun X P) (t : Fin n → ℝ) :
    P.real {ω | ∀ i : Fin n, X i ω ≤ t i} = ∏ i : Fin n, P.real {ω | X i ω ≤ t i} := by
  have hset : {ω | ∀ i : Fin n, X i ω ≤ t i} = ⋂ i : Fin n, {ω | X i ω ≤ t i} := by ext ω; simp
  have hmeas (i : Fin n) :
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (X i)] {ω | X i ω ≤ t i} :=
    ⟨Set.Iic (t i), measurableSet_Iic, rfl⟩
  rw [Measure.real, hset, hind.meas_iInter hmeas, ENNReal.toReal_prod]; rfl

/-- Under `iIndepFun X P` and coordinate `AEMeasurable`, `X i` is independent of
`leaveOneOut X i`. -/
theorem indepFun_leaveOneOut_of_iIndepFun {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω}
    (hind : iIndepFun X P) (hX : ∀ j : Fin n, AEMeasurable (X j) P) (i : Fin n) :
    X i ⟂ᵢ[P] leaveOneOut X i := by
  have hfin := hind.indepFun_finset₀ ({i} : Finset (Fin n)) ({i}ᶜ : Finset (Fin n))
    (Finset.disjoint_singleton_left.mpr (by simp)) hX
  let πL : (({i} : Finset (Fin n)) → ℝ) → ℝ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  let πR : (({i}ᶜ : Finset (Fin n)) → ℝ) → ({j : Fin n // j ≠ i} → ℝ) :=
    fun f j ↦ f ⟨j.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr j.2)⟩
  have hπL : Measurable πL := measurable_pi_apply _
  have hπR : Measurable πR := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hfin.comp hπL hπR

/-- Vanishing central product moment over any nonempty mutually independent integrable subset `S`.
-/
theorem integral_prod_sub_eq_zero_of_iIndepFun_subtype {n : ℕ} {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Fin n)} (hne : S.Nonempty)
    (hindS : iIndepFun (fun j : S ↦ X j.1) P) (hX : ∀ j ∈ S, Integrable (X j) P) :
    ∫ ω, (∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) ∂P = 0 := by
  have hind_sub : iIndepFun (fun j : S ↦ fun ω ↦ X j.1 ω - ∫ ω', X j.1 ω' ∂P) P :=
    hindS.comp (fun j u ↦ u - ∫ ω', X j.1 ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have hm (j : S) : AEStronglyMeasurable (fun ω ↦ X j.1 ω - ∫ ω', X j.1 ω' ∂P) P :=
    (hX j.1 j.2).aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [show (fun ω ↦ ∏ i ∈ S, (X i ω - ∫ ω', X i ω' ∂P)) =
      fun ω ↦ ∏ j : S, (X j.1 ω - ∫ ω', X j.1 ω' ∂P) by
      ext ω; exact (Finset.prod_coe_sort S (fun i ↦ X i ω - ∫ ω', X i ω' ∂P)).symm,
    hind_sub.integral_fun_prod_eq_prod_integral hm]
  obtain ⟨i₀, hi₀⟩ := hne
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : S)) ?_
  rw [integral_sub (hX i₀ hi₀) (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self]

/-- Vanishing of `multivSubCorr X P S` for any nonempty mutually independent integrable subset `S`.
-/
theorem multivSubCorr_eq_zero_of_iIndepFun_subtype {n : ℕ} {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Fin n)} (hne : S.Nonempty)
    (hindS : iIndepFun (fun j : S ↦ X j.1) P) (hX : ∀ j ∈ S, Integrable (X j) P) :
    multivSubCorr X P S = 0 := by
  rw [multivSubCorr_def, integral_prod_sub_eq_zero_of_iIndepFun_subtype hne hindS hX, zero_div]

/-- **Joint-law almost-everywhere vanishing under mutual independence**. -/
theorem multivLocalDep_ae_eq_zero_joint_of_iIndepFun {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (X i) n P) (hind : iIndepFun X P) :
    ∀ᵐ x ∂P.map (fun ω i ↦ X i ω), multivLocalDep X P x = 0 := by
  have hXi (i : Fin n) : Integrable (X i) P :=
    (hX i).integrable (by exact_mod_cast (by omega : 1 ≤ n))
  have hXm (i : Fin n) : AEMeasurable (X i) P := (hX i).aemeasurable
  have hres_ae (i : Fin n) : ∀ᵐ x ∂P.map (fun ω k ↦ X k ω), multivResid X P i x = 0 := by
    have hcond := condExpAt_ae_eq_integral_of_indepFun
      (aemeasurable_leaveOneOut hXm i) (hXi i) (indepFun_leaveOneOut_of_iIndepFun hind hXm i)
    have hmp : MeasurePreserving (fun x ↦ leaveOneOutPt x i)
        (P.map (fun ω k ↦ X k ω)) (P.map (leaveOneOut X i)) :=
      ⟨measurable_leaveOneOutPt i, by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_leaveOneOutPt i).aemeasurable
          (.of_eval hXm), ← leaveOneOut_eq_comp]⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hcond] with x hx
    change (∫ ω, X i ω ∂P) - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) = 0
    change condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) = ∫ ω, X i ω ∂P at hx
    rw [hx, sub_self]
  filter_upwards [ae_all_iff.mpr hres_ae] with x hx
  rw [multivLocalDep_def, multivLocalDepNum_eq_sum_powerset hX x, Finset.sum_eq_zero (fun S _ ↦ ?_),
    zero_div]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.prod_eq_zero (by simp : (⟨0, by omega⟩ : Fin n) ∈ (∅ : Finset (Fin n))ᶜ) (hx _),
      mul_zero]
  · rw [integral_prod_sub_eq_zero_of_iIndepFun_subtype hne (hind.precomp Subtype.val_injective)
      (fun j _ ↦ hXi j), zero_mul]

/-- **Product-marginal almost-everywhere vanishing under mutual independence**. -/
theorem multivLocalDep_ae_eq_zero_pi_of_iIndepFun {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (X i) n P) (hind : iIndepFun X P) :
    ∀ᵐ x ∂Measure.pi (fun i ↦ P.map (X i)), multivLocalDep X P x = 0 := by
  rw [← hind.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
  exact multivLocalDep_ae_eq_zero_joint_of_iIndepFun hn hX hind

end JointIndependence

end Papers.arxiv_2411_05512

end

end
