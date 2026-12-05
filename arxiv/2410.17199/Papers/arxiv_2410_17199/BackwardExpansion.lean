module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v1),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.SecondDerivFlow
public import Papers.arxiv_2410_17199.LinearControl
public import Papers.arxiv_2410_17199.Representations
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Backward Chronological Expansion and Nominal/Initial-State Synthesis

Backward chronological series expansion (`pro:smooth and Lipschitz activation function`),
summability and sharp `O(t³)` remainder bounds (`lem:well-defined xi and chi`), implicit backward
nominal-state synthesis (`thm:backward nominal-state synthesis`) with a non-sufficiency witness,
Moore–Penrose solvability
(`thm:necessary and sufficient cond for solvability nonlinear backward`), and backward
initial-state synthesis (Section 3.3(ii)), proved under standard Lean axioms.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v1`):
  * `\label{lem:well-defined xi and chi}` (L1170–1223), `\label{pro:smooth and Lipschitz
    activation function}` (L626–642, L1225–1262): `backwardDriftZDeriv`, `backwardPowerZDeriv`,
    `backwardXi`, `backwardChi`, `backwardZeta`, `norm_deriv_stateSol_le`, `summable_backwardXi`,
    `summable_backwardChi`, `norm_backwardZeta_le`, `exists_norm_backwardZeta_le_on_Icc`,
    `stateSol_backward_expansion`, `stateSol_backward_expansion_oneSubExp`.
  * `\label{thm:backward nominal-state synthesis}` (L644–685) & remark (L661–663):
    `backwardSynthOp`, `isUnit_backwardSynthOp`, `stateSol_eq_imp_backward_synthesis`,
    `backward_synthesis_not_sufficient`.
  * `\label{thm:necessary and sufficient cond for solvability nonlinear backward}` (L702–712):
    `backwardExplicitRhs`, `exists_inputOp_eq_backwardExplicitRhs_iff`,
    `mem_range_backwardExplicitRhs_iff_pinv`, `leastNorm_backwardExplicitRhs_solves_and_unique`.
  * Section 3.3(ii) (L754–755): `backwardInitXi`, `backwardInitChi`, `backwardInitZeta`,
    `stateSol_backward_init_expansion`, `backwardInitSynthOp`,
    `stateSol_eq_iff_backward_init_synthesis`.

## Formalization Notes

* In `\label{lem:well-defined xi and chi}` (L1212), the paper omits `|x'(s)|` on `‖W‖` in
  `(d/ds) |x'(s)| ≤ -λ_min(D) |x'(s)| + ‖W‖` and states `‖ζ_u(t)‖ ≤ C e^{3Λt} t³` with
  `t`-dependent `C`. Using `logNorm_fderiv_drift_le` on `x''(s) = DN(x(s)) x'(s)`, we prove
  `‖x'(s)‖ ≤ (Λ ‖x₀‖ + ‖B u‖) e^{Λ s}` (and `≤ Λ ‖x₀‖ + ‖B u‖` when `‖W‖ ≤ λ_min(D)`), yielding
  the global `e^{4Λt} t³` bound and the `[0, T]` and dissipative `e^{3Λt} t³` bounds.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

open HopfieldNetwork

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Op (d : ℕ) := Vec d →L[ℝ] Vec d

section BackwardSeriesOperators

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Derivative `d/ds [DN(ψ_s(x(s)))] = D²N(ψ_s(x(s))) (Dψ_s(x(s)) B u)`. -/
noncomputable def HopfieldNetwork.backwardDriftZDeriv (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.driftSecondDeriv (net.invFlow s (net.stateSol u s x₀))
    (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u))
theorem HopfieldNetwork.backwardDriftZDeriv_def (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : net.backwardDriftZDeriv u x₀ s =
      net.driftSecondDeriv (net.invFlow s (net.stateSol u s x₀))
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u)) := by rfl
@[simp] theorem HopfieldNetwork.backwardDriftZDeriv_apply (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    net.backwardDriftZDeriv u x₀ s v = Matrix.toEuclideanCLM (𝕜 := ℝ) net.W
      (net.firingRateSecondDeriv (net.invFlow s (net.stateSol u s x₀))
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (net.B.toEuclideanLin u)) v) := by
  simp [backwardDriftZDeriv_def]

/-- Derivative `d/ds [DN(ψ_s(x(s)))^n] = ∑_{j=0}^{n-1} Z_s^j Z'_s Z_s^{n-1-j}`. -/
noncomputable def HopfieldNetwork.backwardPowerZDeriv (n : ℕ) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.range n, (fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ j).comp
    ((net.backwardDriftZDeriv u x₀ s).comp
      (fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ (n - 1 - j)))
theorem HopfieldNetwork.backwardPowerZDeriv_def (n : ℕ) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : net.backwardPowerZDeriv n u x₀ s =
      ∑ j ∈ Finset.range n, (fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ j).comp
        ((net.backwardDriftZDeriv u x₀ s).comp
          (fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ (n - 1 - j))) := by rfl
@[simp] theorem HopfieldNetwork.backwardPowerZDeriv_apply (n : ℕ) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    net.backwardPowerZDeriv n u x₀ s v = ∑ j ∈ Finset.range n,
      (fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ j)
        (net.backwardDriftZDeriv u x₀ s
          ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ (n - 1 - j)) v)) := by
  simp [backwardPowerZDeriv_def]

/-- Generalized backward remainder series `ξ_u(t)` (`eq:xi`). -/
noncomputable def HopfieldNetwork.backwardXi (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ s in (0 : ℝ)..t, (s ^ (m + 2) / ((m + 2).factorial : ℝ)) •
    ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
      (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀)))
theorem HopfieldNetwork.backwardXi_def (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.backwardXi u t x₀ = ∑' m : ℕ, ∫ s in (0 : ℝ)..t,
      (s ^ (m + 2) / ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀))) := by rfl
@[simp] theorem HopfieldNetwork.backwardXi_apply (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardXi u t x₀ v = (∑' m : ℕ, ∫ s in (0 : ℝ)..t,
      (s ^ (m + 2) / ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀)))) v := by rw [backwardXi_def]

/-- Generalized backward remainder series `χ_u(t)` (`eq:chi`). -/
noncomputable def HopfieldNetwork.backwardChi (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ s in (0 : ℝ)..t, (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
    ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ m).comp
      (net.invFlowSecondDeriv s (net.stateSol u s x₀)
        (net.drift (net.stateSol u s x₀) + inputOp net.B u)))
theorem HopfieldNetwork.backwardChi_def (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.backwardChi u t x₀ = ∑' m : ℕ, ∫ s in (0 : ℝ)..t,
      (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ m).comp
          (net.invFlowSecondDeriv s (net.stateSol u s x₀)
            (net.drift (net.stateSol u s x₀) + inputOp net.B u))) := by rfl
@[simp] theorem HopfieldNetwork.backwardChi_apply (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardChi u t x₀ v = (∑' m : ℕ, ∫ s in (0 : ℝ)..t,
      (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ m).comp
          (net.invFlowSecondDeriv s (net.stateSol u s x₀)
            (net.drift (net.stateSol u s x₀) + net.B.toEuclideanLin u)))) v := by
  simp [backwardChi_def]

/-- Combined backward remainder operator `ζ_u(t) = ξ_u(t) + χ_u(t)`. -/
noncomputable def HopfieldNetwork.backwardZeta (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.backwardXi u t x₀ + net.backwardChi u t x₀
theorem HopfieldNetwork.backwardZeta_def (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.backwardZeta u t x₀ = net.backwardXi u t x₀ + net.backwardChi u t x₀ := by rfl
@[simp] theorem HopfieldNetwork.backwardZeta_apply (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) :
    net.backwardZeta u t x₀ v = net.backwardXi u t x₀ v + net.backwardChi u t x₀ v := by
  simp [backwardZeta_def]

/-- Derivative of `s ↦ ψ_s(x(s))`: `Dψ_s(x(s)) B u`. -/
theorem HopfieldNetwork.hasDerivAt_invFlow_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r ↦ net.invFlow r (net.stateSol u r x₀))
      (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u)) s := by
  refine (net.hasDerivAt_invFlow_comp (hasDerivAt_id s)
    (net.hasDerivAt_stateSol u x₀ s)).congr_deriv ?_
  simp only [id_eq, neg_one_smul, map_add, net.fderiv_invFlow_drift s (net.stateSol u s x₀)]; abel

/-- Derivative of `s ↦ DN(ψ_s(x(s)))`. -/
theorem HopfieldNetwork.hasDerivAt_fderiv_drift_invFlow_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ net.drift (net.invFlow r (net.stateSol u r x₀)))
      (net.backwardDriftZDeriv u x₀ s) s :=
  (net.hasFDerivAt_fderiv_drift (net.invFlow s (net.stateSol u s x₀))).comp_hasDerivAt s
    (net.hasDerivAt_invFlow_stateSol u x₀ s)

/-- Derivative of `s ↦ DN(ψ_s(x(s)))^n`. -/
theorem HopfieldNetwork.hasDerivAt_fderiv_drift_invFlow_stateSol_pow (n : ℕ)
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ net.drift (net.invFlow r (net.stateSol u r x₀)) ^ n)
      (net.backwardPowerZDeriv n u x₀ s) s := by
  let Z := fun r ↦ fderiv ℝ net.drift (net.invFlow r (net.stateSol u r x₀))
  let Z' := net.backwardDriftZDeriv u x₀ s
  induction n with
  | zero => simpa [Z, backwardPowerZDeriv_def] using hasDerivAt_const s 1
  | succ m ih =>
    rw [show (fun r ↦ Z r ^ (m + 1)) = fun r ↦ Z r ^ m * Z r from funext fun r ↦ pow_succ _ m]
    refine (ih.mul (net.hasDerivAt_fderiv_drift_invFlow_stateSol u x₀ s)).congr_deriv ?_
    rw [backwardPowerZDeriv_def, Finset.sum_mul, backwardPowerZDeriv_def, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      (by simp only [Nat.add_sub_cancel, tsub_self, pow_zero]; exact (mul_one _).symm)
    have hexp : m - 1 - j + 1 = m + 1 - 1 - j := by have := Finset.mem_range.mp hj; omega
    change (Z s ^ j * (Z' * Z s ^ (m - 1 - j))) * Z s = Z s ^ j * (Z' * Z s ^ (m + 1 - 1 - j))
    rw [mul_assoc (Z s ^ j), mul_assoc Z', ← pow_succ, hexp]

/-- Explicit `deriv` equality for `s ↦ DN(ψ_s(x(s)))^n`. -/
theorem HopfieldNetwork.deriv_fderiv_drift_invFlow_stateSol_pow (n : ℕ)
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (fun r ↦ fderiv ℝ net.drift (net.invFlow r (net.stateSol u r x₀)) ^ n) s =
      net.backwardPowerZDeriv n u x₀ s :=
  (net.hasDerivAt_fderiv_drift_invFlow_stateSol_pow n u x₀ s).deriv

/-- Derivative of `s ↦ Dψ_s(x(s))`. -/
theorem HopfieldNetwork.hasDerivAt_fderiv_invFlow_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ (net.invFlow r) (net.stateSol u r x₀))
      (-((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀))).comp
          (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀))) +
        net.invFlowSecondDeriv s (net.stateSol u s x₀)
          (net.drift (net.stateSol u s x₀) + inputOp net.B u)) s := by
  refine (net.hasDerivAt_fderiv_invFlow_comp (hasDerivAt_id s)
    (net.hasDerivAt_stateSol u x₀ s)).congr_deriv ?_; simp only [id_eq, one_smul]

private noncomputable abbrev bwdZ (u : Vec k) (x₀ : Vec d) (s : ℝ) : Op d :=
  fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀))
private noncomputable abbrev bwdP (u : Vec k) (x₀ : Vec d) (s : ℝ) : Op d :=
  fderiv ℝ (net.invFlow s) (net.stateSol u s x₀)
private noncomputable abbrev bwdInv2 (u : Vec k) (x₀ : Vec d) (s : ℝ) : Op d :=
  net.invFlowSecondDeriv s (net.stateSol u s x₀)
    (net.drift (net.stateSol u s x₀) + inputOp net.B u)
private noncomputable def bwdMainTerm (u : Vec k) (x₀ : Vec d) (t c : ℝ) (n : ℕ) : Op d :=
  ((t - c) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
    ((bwdZ net u x₀ t ^ n).comp (bwdP net u x₀ t)) - ((-c) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
    ((fderiv ℝ net.drift x₀ ^ n).comp (ContinuousLinearMap.id ℝ _))
private noncomputable def bwdXiTerm (u : Vec k) (x₀ : Vec d) (t c : ℝ) (m : ℕ) : Op d :=
  ∫ s in (0 : ℝ)..t, ((s - c) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
    ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp (bwdP net u x₀ s))
private noncomputable def bwdChiTerm (u : Vec k) (x₀ : Vec d) (t c : ℝ) (m : ℕ) : Op d :=
  ∫ s in (0 : ℝ)..t, ((s - c) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
    ((bwdZ net u x₀ s ^ m).comp (bwdInv2 net u x₀ s))
private noncomputable def bwdRemTerm (u : Vec k) (x₀ : Vec d) (t c : ℝ) (N : ℕ) : Op d :=
  ∫ s in (0 : ℝ)..t, ((s - c) ^ N / (N.factorial : ℝ)) •
    ((bwdZ net u x₀ s ^ N).comp (bwdP net u x₀ s))
private lemma bwdXiTerm_eq_fun (u : Vec k) (x₀ : Vec d) (t c : ℝ) :
    bwdXiTerm net u x₀ t c = fun m : ℕ ↦ ∫ s in (0 : ℝ)..t, ((s - c) ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
        (bwdP net u x₀ s)) := rfl
private lemma bwdChiTerm_eq_fun (u : Vec k) (x₀ : Vec d) (t c : ℝ) :
    bwdChiTerm net u x₀ t c = fun m : ℕ ↦ ∫ s in (0 : ℝ)..t, ((s - c) ^ (m + 1) /
      ((m + 1).factorial : ℝ)) • ((bwdZ net u x₀ s ^ m).comp (bwdInv2 net u x₀ s)) := rfl
private lemma continuous_bwdP (u : Vec k) (x₀ : Vec d) : Continuous (bwdP net u x₀) :=
  net.continuous_uncurry_fderiv_invFlow.comp (continuous_id.prodMk (net.continuous_stateSol u x₀))
private lemma continuous_bwdZ (u : Vec k) (x₀ : Vec d) : Continuous (bwdZ net u x₀) :=
  net.continuous_fderiv_drift.comp (net.contDiff_invFlow_uncurry.continuous.comp
    (continuous_id.prodMk (net.continuous_stateSol u x₀)))
private lemma continuous_backwardPowerZDeriv (n : ℕ) (u : Vec k) (x₀ : Vec d) :
    Continuous fun s ↦ net.backwardPowerZDeriv n u x₀ s := by
  have hDZ : Continuous fun s ↦ net.backwardDriftZDeriv u x₀ s :=
    (net.continuous_driftSecondDeriv.comp (net.contDiff_invFlow_uncurry.continuous.comp
      (continuous_id.prodMk (net.continuous_stateSol u x₀)))).clm_apply
      ((continuous_bwdP net u x₀).clm_apply continuous_const)
  simp only [backwardPowerZDeriv_def]; exact continuous_finsetSum _ fun j _ ↦
    ((continuous_bwdZ net u x₀).pow j).clm_comp (hDZ.clm_comp ((continuous_bwdZ net u x₀).pow
      (n - 1 - j)))
private lemma continuous_bwdInv2 (u : Vec k) (x₀ : Vec d) : Continuous (bwdInv2 net u x₀) :=
  (net.continuous_invFlowSecondDeriv_uncurry.comp (continuous_id.prodMk
    (net.continuous_stateSol u x₀))).clm_apply ((net.lipschitzWith_drift_base.continuous.comp
    (net.continuous_stateSol u x₀)).add continuous_const)

end BackwardSeriesOperators

section BackwardBoundsAndSummability

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma clm_eq_zero_of_dim_zero (L : Op 0) : L = 0 := by ext v i; exact Fin.elim0 i
private lemma norm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : ∀ n : ℕ, ‖L ^ n‖ ≤ ‖L‖ ^ n
  | 0 => by rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | m + 1 => norm_pow_le' L m.succ_pos

/-- Dissipativity-gap bound for `‖x'(s)‖` along `x''(s) = DN(x(s)) x'(s)`, fixing the missing
`‖x'(s)‖` factor on `‖W‖` in `lem:well-defined xi and chi`. -/
theorem HopfieldNetwork.norm_deriv_stateSol_le_exp_neg_dissipativityGap [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ‖net.drift (net.stateSol u s x₀) + inputOp net.B u‖ ≤
      (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) *
        Real.exp (-net.dissipativityGap * s) := by
  let z := fun r ↦ net.drift (net.stateSol u r x₀) + inputOp net.B u
  let A := fun r ↦ fderiv ℝ net.drift (net.stateSol u r x₀)
  have hAc : Continuous A := net.continuous_fderiv_drift.comp (net.continuous_stateSol u x₀)
  have hzc : Continuous z := (net.lipschitzWith_drift_base.continuous.comp
    (net.continuous_stateSol u x₀)).add continuous_const
  have hzd (r : ℝ) : HasDerivAt z (A r (z r)) r := (((net.hasFDerivAt_drift
    (net.stateSol u r x₀)).comp_hasDerivAt r (net.hasDerivAt_stateSol u x₀ r)).add
      (hasDerivAt_const r _)).congr_deriv (by rw [add_zero, ← net.fderiv_drift])
  have hz_ac : AbsolutelyContinuousOnInterval z 0 s := ((LipschitzWith.const
    (z 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add (((hAc.clm_apply
      hzc).intervalIntegrable 0 s).absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc)).congr fun r _ ↦ by simp only [Pi.add_apply,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hzd τ)
          ((hAc.clm_apply hzc).intervalIntegrable 0 r)]; abel
  have hz0 : ‖z 0‖ ≤ net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖ := by
    have h := net.lipschitzWith_drift.dist_le_mul x₀ 0
    rw [net.drift_zero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _
      net.driftLipschitzConst_pos.le] at h; simpa [z] using (norm_add_le _ _).trans (by gcongr)
  have hint : ∫ r in (0 : ℝ)..s, (A r).logNorm ≤ -net.dissipativityGap * s := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hs
        ((ContinuousLinearMap.continuous_logNorm.comp hAc).intervalIntegrable 0 s)
        (intervalIntegrable_const (μ := volume)) fun r _ ↦
          net.logNorm_fderiv_drift_le (net.stateSol u r x₀)
  exact (ODE.norm_le_mul_exp_integral_logNorm hs hAc.aestronglyMeasurable
    hAc.norm.continuousOn.integrableOn_Icc hz_ac (Eventually.of_forall hzd) s ⟨hs, le_rfl⟩).trans
    (mul_le_mul hz0 (Real.exp_le_exp.mpr hint) (Real.exp_nonneg _)
      (by have := net.driftLipschitzConst_pos.le; positivity))

/-- Uniform exponential bound for `‖x'(s)‖` for all `s ≥ 0`. -/
theorem HopfieldNetwork.norm_deriv_stateSol_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ‖net.drift (net.stateSol u s x₀) + inputOp net.B u‖ ≤ (net.driftLipschitzConst * ‖x₀‖ +
      ‖inputOp net.B u‖) * Real.exp (net.driftLipschitzConst * s) :=
  (net.norm_deriv_stateSol_le_exp_neg_dissipativityGap u x₀ hs).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      net.neg_dissipativityGap_le_driftLipschitzConst hs))
    (by have := net.driftLipschitzConst_pos.le; positivity))

/-- Uniform constant bound for `‖x'(s)‖` under dissipativity `‖W‖ ≤ λ_min(D)`. -/
theorem HopfieldNetwork.norm_deriv_stateSol_le_of_norm_W_le [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ‖net.drift (net.stateSol u s x₀) + inputOp net.B u‖ ≤
      net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖ := by
  have hgap : 0 ≤ net.dissipativityGap := by rw [dissipativityGap_def]; linarith
  simpa only [mul_one] using (net.norm_deriv_stateSol_le_exp_neg_dissipativityGap u x₀ hs).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
      (by have := net.driftLipschitzConst_pos.le; positivity))

private lemma norm_backwardPowerZDeriv_le [NeZero d] (n : ℕ) (u : Vec k) (x₀ : Vec d) (s : ℝ) :
    ‖net.backwardPowerZDeriv n u x₀ s‖ ≤ (n : ℝ) * net.driftLipschitzConst ^ (n - 1) *
      (net.secondDerivBound * ‖inputOp net.B u‖ * Real.exp (net.driftLipschitzConst * |s|)) := by
  let y := net.invFlow s (net.stateSol u s x₀); let Z := bwdZ net u x₀ s
  have hSB := net.secondDerivBound_nonneg
  have hDZ : ‖net.backwardDriftZDeriv u x₀ s‖ ≤ net.secondDerivBound * ‖inputOp net.B u‖ *
      Real.exp (net.driftLipschitzConst * |s|) := by
    rw [backwardDriftZDeriv_def]
    exact ((((net.driftSecondDeriv y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (net.norm_driftSecondDeriv_le y) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
      (((bwdP net u x₀ s).le_opNorm (inputOp net.B u)).trans (mul_le_mul_of_nonneg_right
      (net.norm_fderiv_invFlow_le s _) (norm_nonneg _))) hSB)).trans_eq (by ring)
  have hZp (j : ℕ) : ‖Z ^ j‖ ≤ net.driftLipschitzConst ^ j :=
    (norm_clm_pow_le Z j).trans (pow_le_pow_left₀ (norm_nonneg Z) (net.norm_fderiv_drift_le y) j)
  rw [backwardPowerZDeriv_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ net.driftLipschitzConst ^
      (n - 1) * (net.secondDerivBound * ‖inputOp net.B u‖ * Real.exp (net.driftLipschitzConst *
        |s|))) fun j hj ↦ ?_).trans_eq
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]))
  have hexp : j + (n - 1 - j) = n - 1 := by have := Finset.mem_range.mp hj; omega
  refine (((Z ^ j).opNorm_comp_le ((net.backwardDriftZDeriv u x₀ s).comp (Z ^ (n - 1 - j)))).trans
    (mul_le_mul_of_nonneg_left ((net.backwardDriftZDeriv u x₀ s).opNorm_comp_le (Z ^ (n - 1 - j)))
      (norm_nonneg _))).trans ((mul_le_mul (hZp j) (mul_le_mul hDZ (hZp (n - 1 - j))
    (norm_nonneg _) (by positivity)) (by positivity)
    (pow_nonneg net.driftLipschitzConst_pos.le j)).trans_eq ?_)
  rw [mul_left_comm, ← pow_add, hexp, mul_comm]

private lemma abs_sub_le_abs_of_mem_uIcc {s t c : ℝ} (hc : c = 0 ∨ c = t) (hs : s ∈ uIcc 0 t) :
    |s - c| ≤ |t| := by
  have hc' : c ∈ uIcc 0 t := by rcases hc with rfl | rfl <;> simp
  have h : max (0 : ℝ) t - min 0 t = |t| := by
    rcases le_total 0 t with ht | ht <;> simp [ht, abs_of_nonneg, abs_of_nonpos]
  rw [← h, abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, hc'.1, hc'.2]

private lemma uIoc_bwd_bounds [NeZero d] {s t : ℝ} (hs : s ∈ uIoc 0 t) : |s| ≤ |t| ∧
    Real.exp (net.driftLipschitzConst * |s|) ≤ Real.exp (net.driftLipschitzConst * |t|) :=
  have h : |s| ≤ |t| := by
    simpa only [sub_zero] using abs_sub_le_abs_of_mem_uIcc (Or.inl rfl) (uIoc_subset_uIcc hs)
  ⟨h, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h net.driftLipschitzConst_pos.le)⟩

private lemma norm_integral_sub_pow_div_fact_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t c C₀ : ℝ} {p : ℕ} (hc : c = 0 ∨ c = t)
    (hf : ∀ s ∈ uIoc 0 t, ‖f s‖ ≤ C₀) : ‖∫ s in (0 : ℝ)..t, ((s - c) ^ p / (p.factorial : ℝ)) •
      f s‖ ≤ C₀ * |t| ^ (p + 1) / (p.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s ↦ ((s - c) ^ p / (p.factorial : ℝ)) • f s) fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_le_abs_of_mem_uIcc hc (uIoc_subset_uIcc hs)) p) hfac.le) (hf s hs)
        (norm_nonneg _) (by positivity)
  rw [sub_zero] at hint; exact hint.trans_eq (by rw [pow_succ]; ring)

private lemma mul_pow_div_fact_le {L t C k : ℝ} {p m q : ℕ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hp : p + 1 = m + q) (hk : k / (p.factorial : ℝ) ≤ (m.factorial : ℝ)⁻¹) :
    (k * L ^ m * C) * |t| ^ (p + 1) / (p.factorial : ℝ) ≤
      (C * |t| ^ q) * ((L * |t|) ^ m / (m.factorial : ℝ)) := by
  rw [hp, pow_add, div_eq_mul_inv, show k * L ^ m * C * (|t| ^ m * |t| ^ q) * (p.factorial : ℝ)⁻¹
      = (C * |t| ^ q) * ((L * |t|) ^ m * (k / (p.factorial : ℝ))) by
    rw [mul_pow, div_eq_mul_inv]; ring, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk
    (pow_nonneg (mul_nonneg hL (abs_nonneg t)) m)) (mul_nonneg hC (pow_nonneg (abs_nonneg t) q))

private lemma norm_shiftedXiTerm_le [NeZero d] (u : Vec k) (x₀ : Vec d) {t c : ℝ}
    (hc : c = 0 ∨ c = t) (m : ℕ) : ‖bwdXiTerm net u x₀ t c m‖ ≤
      (net.secondDerivBound * ‖inputOp net.B u‖ * |t| ^ 3) * Real.exp (2 *
        (net.driftLipschitzConst * |t|)) * ((net.driftLipschitzConst * |t|) ^ m /
          (m.factorial : ℝ)) := by
  have hL := net.driftLipschitzConst_pos.le; have hSB := net.secondDerivBound_nonneg
  let α := net.driftLipschitzConst * |t|
  let C := net.secondDerivBound * ‖inputOp net.B u‖ * Real.exp (2 * α)
  have hbd := norm_integral_sub_pow_div_fact_le (p := m + 2) hc
    (C₀ := (m + 1 : ℝ) * net.driftLipschitzConst ^ m * C)
    (f := fun s ↦ (net.backwardPowerZDeriv (m + 1) u x₀ s).comp (bwdP net u x₀ s)) fun s hs ↦ by
      obtain ⟨_, hexp⟩ := uIoc_bwd_bounds net hs
      have hp := norm_backwardPowerZDeriv_le net (m + 1) u x₀ s
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
      refine ((net.backwardPowerZDeriv (m + 1) u x₀ s).opNorm_comp_le _).trans ((mul_le_mul
        (hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by positivity))) ((net.norm_fderiv_invFlow_le s _).trans hexp) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [C, α]; rw [two_mul, Real.exp_add]; ring))
  have hfac : ((m + 1 : ℝ) / ((m + 2).factorial : ℝ)) ≤ (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (m.factorial : ℝ) by positivity]
  exact (hbd.trans (mul_pow_div_fact_le hL (by positivity) (q := 3) rfl hfac)).trans_eq
    (by dsimp only [C, α]; ring)

private lemma norm_shiftedChiTerm_le [NeZero d] (u : Vec k) (x₀ : Vec d) {t c M : ℝ}
    (hc : c = 0 ∨ c = t) (hM_nn : 0 ≤ M) (hM : ∀ s ∈ uIcc 0 t,
      ‖net.drift (net.stateSol u s x₀) + inputOp net.B u‖ ≤ M) (m : ℕ) :
    ‖bwdChiTerm net u x₀ t c m‖ ≤ (net.secondDerivBound * M * |t| ^ 3) * Real.exp (2 *
      (net.driftLipschitzConst * |t|)) * ((net.driftLipschitzConst * |t|) ^ m /
        (m.factorial : ℝ)) := by
  have hL := net.driftLipschitzConst_pos.le; have hSB := net.secondDerivBound_nonneg
  let α := net.driftLipschitzConst * |t|
  let C := net.secondDerivBound * |t| * Real.exp (2 * α) * M
  have hbd := norm_integral_sub_pow_div_fact_le (p := m + 1) hc
    (C₀ := 1 * net.driftLipschitzConst ^ m * C)
    (f := fun s ↦ (bwdZ net u x₀ s ^ m).comp (bwdInv2 net u x₀ s)) fun s hs ↦ by
      obtain ⟨hs_abs, _⟩ := uIoc_bwd_bounds net hs
      have hexp : Real.exp (2 * net.driftLipschitzConst * |s|) ≤ Real.exp (2 * α) :=
        Real.exp_le_exp.mpr (by dsimp only [α]; nlinarith [hL, hs_abs])
      have hZp : ‖bwdZ net u x₀ s ^ m‖ ≤ net.driftLipschitzConst ^ m :=
        (norm_clm_pow_le _ m).trans (pow_le_pow_left₀ (norm_nonneg _)
          (net.norm_fderiv_drift_le _) m)
      have hinv2 := (((net.invFlowSecondDeriv s (net.stateSol u s x₀)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (net.norm_invFlowSecondDeriv_le_abs s _)
          (norm_nonneg _))).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs_abs hSB)
            hexp (Real.exp_nonneg _) (mul_nonneg hSB (abs_nonneg t)))
            (hM s (uIoc_subset_uIcc hs)) (norm_nonneg _) (by positivity))
      exact ((bwdZ net u x₀ s ^ m).opNorm_comp_le _).trans
        ((mul_le_mul hZp hinv2 (norm_nonneg _) (pow_nonneg hL m)).trans_eq (by dsimp [C]; ring))
  have hfac : ((1 : ℝ) / ((m + 1).factorial : ℝ)) ≤ (m.factorial : ℝ)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
  exact (hbd.trans (mul_pow_div_fact_le hL (by positivity) (q := 2) rfl hfac)).trans_eq
    (by dsimp only [C, α]; ring)

private lemma summable_shiftedXi (u : Vec k) (x₀ : Vec d) {t c : ℝ} (hc : c = 0 ∨ c = t) :
    Summable (bwdXiTerm net u x₀ t c) := by
  by_cases hd : d = 0
  · subst hd; rw [bwdXiTerm_eq_fun]; simp only [clm_eq_zero_of_dim_zero]; exact summable_zero
  · have : NeZero d := ⟨hd⟩
    exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _)
      (norm_shiftedXiTerm_le net u x₀ hc)

private lemma summable_shiftedChi (u : Vec k) (x₀ : Vec d) {t c : ℝ} (hc : c = 0 ∨ c = t) :
    Summable (bwdChiTerm net u x₀ t c) := by
  by_cases hd : d = 0
  · subst hd; rw [bwdChiTerm_eq_fun]; simp only [clm_eq_zero_of_dim_zero]; exact summable_zero
  · have : NeZero d := ⟨hd⟩; obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0 : ℝ))
      (b := t)).bddAbove_image ((net.lipschitzWith_drift_base.continuous.comp
        (net.continuous_stateSol u x₀)).add continuous_const).norm.continuousOn
    exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _)
      (norm_shiftedChiTerm_le net u x₀ hc ((norm_nonneg _).trans (hM ⟨0, left_mem_uIcc, rfl⟩))
        fun s hs ↦ hM ⟨s, hs, rfl⟩)

/-- Summability of the `ξ_u(t)` series (`lem:well-defined xi and chi`) for all `t : ℝ`. -/
theorem HopfieldNetwork.summable_backwardXi (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Summable fun m : ℕ ↦ ∫ s in (0 : ℝ)..t, (s ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀))) := by
  simpa only [bwdXiTerm_eq_fun, sub_zero] using summable_shiftedXi net u x₀ (t := t) (Or.inl rfl)

/-- Summability of the `χ_u(t)` series (`lem:well-defined xi and chi`) for all `t : ℝ`. -/
theorem HopfieldNetwork.summable_backwardChi (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Summable fun m : ℕ ↦ ∫ s in (0 : ℝ)..t, (s ^ (m + 1) /
      ((m + 1).factorial : ℝ)) • ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^
        m).comp (net.invFlowSecondDeriv s (net.stateSol u s x₀)
          (net.drift (net.stateSol u s x₀) + inputOp net.B u))) := by
  simpa only [bwdChiTerm_eq_fun, sub_zero] using
    summable_shiftedChi net u x₀ (t := t) (Or.inl rfl)

/-- Summability of the leading series `∑ (t^{n+1}/(n+1)!) Z_t^n P_t` for all `t : ℝ`. -/
theorem HopfieldNetwork.summable_backward_mainSeries (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Summable fun n : ℕ ↦ (t ^ (n + 1) /
      ((n + 1).factorial : ℝ)) • ((fderiv ℝ net.drift (net.invFlow t (net.stateSol u t x₀)) ^
        n).comp (fderiv ℝ (net.invFlow t) (net.stateSol u t x₀))) := by
  let Z := bwdZ net u x₀ t; let P := bwdP net u x₀ t
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * ‖Z‖)).mul_left
    (|t| * ‖P‖)) fun n ↦ ?_
  have hfac : (((n + 1).factorial : ℝ))⁻¹ ≤ ((n.factorial : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left (((Z ^ n).opNorm_comp_le P).trans (mul_le_mul_of_nonneg_right
    (norm_clm_pow_le Z n) (norm_nonneg _))) (by positivity)).trans ?_
  rw [div_eq_mul_inv (a := |t| ^ (n + 1)), show |t| ^ (n + 1) * ((n + 1).factorial : ℝ)⁻¹ *
      (‖Z‖ ^ n * ‖P‖) = (|t| * ‖P‖) * ((|t| * ‖Z‖) ^ n * ((n + 1).factorial : ℝ)⁻¹) by
    rw [mul_pow, pow_succ _ n]; ring, div_eq_mul_inv (a := (|t| * ‖Z‖) ^ n)]; gcongr

private lemma norm_tsum_le_exp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℕ → E} {C₀ α : ℝ} (hs : Summable f)
    (hf : ∀ m : ℕ, ‖f m‖ ≤ C₀ * Real.exp (2 * α) * (α ^ m / (m.factorial : ℝ))) :
    ‖∑' m : ℕ, f m‖ ≤ C₀ * Real.exp (3 * α) := by
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((Summable.tsum_le_tsum hf hs.norm
    ((Real.summable_pow_div_factorial _).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, show ∑' m : ℕ, α ^ m / (m.factorial : ℝ) = Real.exp α by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tsum_shiftedXi_norm_le [NeZero d] (u : Vec k) (x₀ : Vec d) {t c : ℝ} (ht : 0 ≤ t)
    (hc : c = 0 ∨ c = t) : ‖∑' m : ℕ, bwdXiTerm net u x₀ t c m‖ ≤
      net.secondDerivBound * ‖inputOp net.B u‖ * t ^ 3 *
        Real.exp (3 * net.driftLipschitzConst * t) :=
  (norm_tsum_le_exp3 (summable_shiftedXi net u x₀ hc) fun m ↦ (norm_shiftedXiTerm_le net u x₀ hc
    m).trans_eq (by rw [abs_of_nonneg ht])).trans_eq (by rw [mul_assoc (3 : ℝ)])

private lemma tsum_shiftedChi_norm_le [NeZero d] (u : Vec k) (x₀ : Vec d) {t c M : ℝ}
    (ht : 0 ≤ t) (hc : c = 0 ∨ c = t) (hM_nn : 0 ≤ M) (hM : ∀ s ∈ uIcc 0 t,
      ‖net.drift (net.stateSol u s x₀) + inputOp net.B u‖ ≤ M) :
    ‖∑' m : ℕ, bwdChiTerm net u x₀ t c m‖ ≤ net.secondDerivBound * M * t ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * t) :=
  (norm_tsum_le_exp3 (summable_shiftedChi net u x₀ hc) fun m ↦ (norm_shiftedChiTerm_le net u x₀ hc
    hM_nn hM m).trans_eq (by rw [abs_of_nonneg ht])).trans_eq (by rw [mul_assoc (3 : ℝ)])

private lemma tsum_shiftedChi_norm_le_exp4 [NeZero d] (u : Vec k) (x₀ : Vec d) {t c : ℝ}
    (ht : 0 ≤ t) (hc : c = 0 ∨ c = t) : ‖∑' m : ℕ, bwdChiTerm net u x₀ t c m‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) * t ^ 3 *
        Real.exp (4 * net.driftLipschitzConst * t) := by
  let A := net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖
  have hA : 0 ≤ A := by have := net.driftLipschitzConst_pos.le; positivity
  refine (tsum_shiftedChi_norm_le net u x₀ ht hc (mul_nonneg hA (Real.exp_nonneg _)) fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; exact (net.norm_deriv_stateSol_le u x₀ hs.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2
        net.driftLipschitzConst_pos.le)) hA)).trans_eq ?_
  rw [show 4 * net.driftLipschitzConst * t = net.driftLipschitzConst * t +
    3 * net.driftLipschitzConst * t by ring, Real.exp_add]; ring

private lemma zeta_norm_add_le [NeZero d] (u : Vec k) {xi chi : Op d} {t M : ℝ} (ht : 0 ≤ t)
    (hxi : ‖xi‖ ≤ net.secondDerivBound * ‖inputOp net.B u‖ * t ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * t)) (hchi : ‖chi‖ ≤
      net.secondDerivBound * M * t ^ 3 * Real.exp (4 * net.driftLipschitzConst * t)) :
    ‖xi + chi‖ ≤ net.secondDerivBound * (M + ‖inputOp net.B u‖) * t ^ 3 *
      Real.exp (4 * net.driftLipschitzConst * t) := by
  have hSB := net.secondDerivBound_nonneg; have hL := net.driftLipschitzConst_pos.le
  have hexp : Real.exp (3 * net.driftLipschitzConst * t) ≤
      Real.exp (4 * net.driftLipschitzConst * t) := Real.exp_le_exp.mpr (by nlinarith)
  exact (norm_add_le _ _).trans ((add_le_add (hxi.trans (mul_le_mul_of_nonneg_left
    hexp (by positivity))) hchi).trans_eq (by ring))

private lemma exists_pos_mul_exp_cube {f : ℝ → ℝ} {C₀ α : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ t ≥ 0, f t ≤ C₀ * t ^ 3 * Real.exp (α * t)) :
    ∃ C > 0, ∀ t ≥ 0, f t ≤ C * Real.exp (α * t) * t ^ 3 :=
  ⟨C₀ + 1, by linarith, fun t ht ↦ (h t ht).trans (by
    nlinarith [mul_nonneg (Real.exp_nonneg (α * t)) (pow_nonneg ht 3)])⟩

/-- Sharp `t`-independent bound on `‖ξ_u(t)‖` (`lem:well-defined xi and chi`). -/
theorem HopfieldNetwork.norm_backwardXi_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : ‖net.backwardXi u t x₀‖ ≤
      net.secondDerivBound * ‖inputOp net.B u‖ * t ^ 3 *
        Real.exp (3 * net.driftLipschitzConst * t) := by
  simpa only [backwardXi_def, bwdXiTerm_eq_fun, sub_zero] using
    tsum_shiftedXi_norm_le net u x₀ ht (c := 0) (Or.inl rfl)

/-- Sharp `t`-independent bound on `‖χ_u(t)‖` (`lem:well-defined xi and chi`). -/
theorem HopfieldNetwork.norm_backwardChi_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : ‖net.backwardChi u t x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) * t ^ 3 *
        Real.exp (4 * net.driftLipschitzConst * t) := by
  simpa only [backwardChi_def, bwdChiTerm_eq_fun, sub_zero] using
    tsum_shiftedChi_norm_le_exp4 net u x₀ ht (c := 0) (Or.inl rfl)

/-- Sharp `e^{3Λt}` bound on `‖χ_u(t)‖` under dissipativity `‖W‖ ≤ λ_min(D)`. -/
theorem HopfieldNetwork.norm_backwardChi_le_of_norm_W_le [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : ‖net.backwardChi u t x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) * t ^ 3 *
        Real.exp (3 * net.driftLipschitzConst * t) := by
  simpa only [backwardChi_def, bwdChiTerm_eq_fun, sub_zero] using
    tsum_shiftedChi_norm_le net u x₀ ht (c := 0) (Or.inl rfl)
      (M := net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖)
      (by have := net.driftLipschitzConst_pos.le; positivity) fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; exact net.norm_deriv_stateSol_le_of_norm_W_le hW u x₀ hs.1

/-- Sharp `t`-independent bound on `‖ζ_u(t)‖` for all `t ≥ 0`. -/
theorem HopfieldNetwork.norm_backwardZeta_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : ‖net.backwardZeta u t x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + 2 * ‖inputOp net.B u‖) * t ^ 3 *
        Real.exp (4 * net.driftLipschitzConst * t) := by
  rw [backwardZeta_def]; exact (zeta_norm_add_le net u ht (net.norm_backwardXi_le u x₀ ht)
    (net.norm_backwardChi_le u x₀ ht)).trans_eq (by ring)

/-- Sharp `e^{3Λt}` bound on `‖ζ_u(t)‖` under dissipativity `‖W‖ ≤ λ_min(D)`. -/
theorem HopfieldNetwork.norm_backwardZeta_le_of_norm_W_le [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : ‖net.backwardZeta u t x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + 2 * ‖inputOp net.B u‖) * t ^ 3 *
        Real.exp (3 * net.driftLipschitzConst * t) := by
  rw [backwardZeta_def]; exact (norm_add_le _ _).trans ((add_le_add (net.norm_backwardXi_le u x₀
    ht) (net.norm_backwardChi_le_of_norm_W_le hW u x₀ ht)).trans_eq (by ring))

/-- Global `t`-independent `O(t³ exp(4Λt))` bound (`lem:well-defined xi and chi`). -/
theorem HopfieldNetwork.exists_norm_backwardZeta_le [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) : ∃ C > 0, ∀ t ≥ 0,
      ‖net.backwardZeta u t x₀‖ ≤ C * Real.exp (4 * net.driftLipschitzConst * t) * t ^ 3 :=
  exists_pos_mul_exp_cube (by
    have := net.driftLipschitzConst_pos.le; have := net.secondDerivBound_nonneg; positivity)
    fun _ ht ↦ net.norm_backwardZeta_le u x₀ ht

/-- Bounded-horizon `[0, T]` `e^{3Λt} t³` bound (`lem:well-defined xi and chi`). -/
theorem HopfieldNetwork.exists_norm_backwardZeta_le_on_Icc [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ∃ C > 0,
      ∀ t ∈ Icc 0 T, ‖net.backwardZeta u t x₀‖ ≤ C * Real.exp (3 * net.driftLipschitzConst * t) *
        t ^ 3 := by
  obtain ⟨C₀, hC₀, hbd⟩ := net.exists_norm_backwardZeta_le u x₀
  refine ⟨C₀ * Real.exp (net.driftLipschitzConst * T), mul_pos hC₀ (Real.exp_pos _),
    fun t ht ↦ ?_⟩
  have h4 : Real.exp (4 * net.driftLipschitzConst * t) ≤ Real.exp (net.driftLipschitzConst * T) *
      Real.exp (3 * net.driftLipschitzConst * t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left ht.2 net.driftLipschitzConst_pos.le])
  exact (hbd t ht.1).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC₀.le)
    (pow_nonneg ht.1 3)).trans_eq (by ring))

/-- Global `t`-independent `e^{3Λt} t³` bound under dissipativity `‖W‖ ≤ λ_min(D)`. -/
theorem HopfieldNetwork.exists_norm_backwardZeta_le_of_norm_W_le [NeZero d]
    (hW : ‖net.W‖ ≤ net.lambdaMinD) (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ∃ C > 0, ∀ t ≥ 0,
      ‖net.backwardZeta u t x₀‖ ≤ C * Real.exp (3 * net.driftLipschitzConst * t) * t ^ 3 :=
  exists_pos_mul_exp_cube (by
    have := net.driftLipschitzConst_pos.le; have := net.secondDerivBound_nonneg; positivity)
    fun _ ht ↦ net.norm_backwardZeta_le_of_norm_W_le hW u x₀ ht

end BackwardBoundsAndSummability

section BackwardExpansionTheorem

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma backward_ibp_step (u : Vec k) (x₀ : Vec d) (t c : ℝ) (n : ℕ) :
    bwdRemTerm net u x₀ t c n = bwdMainTerm net u x₀ t c n -
      (∫ s in (0 : ℝ)..t, ((s - c) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((net.backwardPowerZDeriv n u x₀ s).comp (bwdP net u x₀ s))) -
      bwdChiTerm net u x₀ t c n + bwdRemTerm net u x₀ t c (n + 1) := by
  let Z := bwdZ net u x₀; let P := bwdP net u x₀; let inv2 := bwdInv2 net u x₀
  let w : ℝ → ℝ := fun s ↦ (s - c) ^ (n + 1) / ((n + 1).factorial : ℝ)
  let w' : ℝ → ℝ := fun s ↦ (s - c) ^ n / (n.factorial : ℝ)
  let η := fun s ↦ (Z s ^ n).comp (P s)
  let η' := fun s ↦ (net.backwardPowerZDeriv n u x₀ s).comp (P s) +
    (Z s ^ n).comp (inv2 s) - (Z s ^ (n + 1)).comp (P s)
  have hw_d (s : ℝ) : HasDerivAt w (w' s) s := by
    refine ((((hasDerivAt_id s).sub_const c).pow (n + 1)).div_const _).congr_deriv ?_
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ n, Nat.cast_mul]; push_cast; simp only [id_eq, mul_one, w']; field_simp
  have hη_d (s : ℝ) : HasDerivAt η (η' s) s := by
    refine ((net.hasDerivAt_fderiv_drift_invFlow_stateSol_pow n u x₀ s).mul
      (net.hasDerivAt_fderiv_invFlow_stateSol u x₀ s)).congr_deriv ?_
    have hpow : (Z s ^ n).comp ((Z s).comp (P s)) = (Z s ^ (n + 1)).comp (P s) := by
      change Z s ^ n * (Z s * P s) = Z s ^ (n + 1) * P s; rw [← mul_assoc, ← pow_succ]
    change (net.backwardPowerZDeriv n u x₀ s).comp (P s) + (Z s ^ n).comp
      (-(Z s).comp (P s) + inv2 s) = η' s
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg, hpow]; dsimp only [η']; abel
  have hZc := continuous_bwdZ net u x₀; have hPc := continuous_bwdP net u x₀
  have h2c : Continuous fun s ↦ (net.backwardPowerZDeriv n u x₀ s).comp (P s) :=
    (continuous_backwardPowerZDeriv net n u x₀).clm_comp hPc
  have h3c : Continuous fun s ↦ (Z s ^ n).comp (inv2 s) :=
    (hZc.pow n).clm_comp (continuous_bwdInv2 net u x₀)
  have h4c : Continuous fun s ↦ (Z s ^ (n + 1)).comp (P s) := (hZc.pow (n + 1)).clm_comp hPc
  have hi {f : ℝ → Op d} (hf : Continuous f) : IntervalIntegrable (fun s ↦ w s • f s)
      volume 0 t := ((by fun_prop : Continuous w).smul hf).intervalIntegrable 0 t
  have h1i : IntervalIntegrable (fun s ↦ w' s • η s) volume 0 t :=
    ((by fun_prop : Continuous w').smul ((hZc.pow n).clm_comp hPc)).intervalIntegrable 0 t
  have h234i : IntervalIntegrable (fun s ↦ w s • η' s) volume 0 t := hi ((h2c.add h3c).sub h4c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hw_d s).smul (hη_d s))
    (h234i.add h1i)
  have heq : (fun s ↦ w s • η' s) = fun s ↦ (w s • ((net.backwardPowerZDeriv n u x₀ s).comp
      (P s)) + w s • ((Z s ^ n).comp (inv2 s))) - w s • ((Z s ^ (n + 1)).comp (P s)) := by
    funext s; simp only [η', smul_add, smul_sub]
  rw [intervalIntegral.integral_add h234i h1i, heq, intervalIntegral.integral_sub
    ((hi h2c).add (hi h3c)) (hi h4c), intervalIntegral.integral_add (hi h2c) (hi h3c),
    add_comm] at hftc
  have h0_eq : w 0 • η 0 = ((-c) ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((fderiv ℝ net.drift x₀ ^
      n).comp (ContinuousLinearMap.id ℝ _)) := by
    dsimp only [w, η, Z, P, bwdZ, bwdP]
    simp only [zero_sub, net.stateSol_zero_time, net.invFlow_zero, net.fderiv_invFlow_zero]
  change _ = w t • η t - w 0 • η 0 at hftc; rw [h0_eq] at hftc
  dsimp only [bwdRemTerm, bwdMainTerm, bwdChiTerm]; dsimp only [w, w', η, Z, P, inv2] at hftc
  rw [eq_sub_of_add_eq hftc]; abel

private lemma backward_ibp_partialSum (u : Vec k) (x₀ : Vec d) (t c : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∫ s in (0 : ℝ)..t, bwdP net u x₀ s = (∑ n ∈ Finset.range N, bwdMainTerm net u x₀ t c n) -
      (∑ m ∈ Finset.range (N - 1), bwdXiTerm net u x₀ t c m) -
      (∑ m ∈ Finset.range N, bwdChiTerm net u x₀ t c m) + bwdRemTerm net u x₀ t c N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 := backward_ibp_step net u x₀ t c 0
    have hxi0 : ∫ s in (0 : ℝ)..t, ((s - c) ^ (0 + 1) / ((0 + 1).factorial : ℝ)) •
        ((net.backwardPowerZDeriv 0 u x₀ s).comp (bwdP net u x₀ s)) = 0 := by
      simp [backwardPowerZDeriv_def]
    have hrem0 : bwdRemTerm net u x₀ t c 0 = ∫ s in (0 : ℝ)..t, bwdP net u x₀ s := by
      simp [bwdRemTerm, ContinuousLinearMap.one_def]
    rw [hxi0, hrem0, sub_zero] at h0; simpa only [Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero] using h0
  | succ m hm ih =>
    have hstep := backward_ibp_step net u x₀ t c m
    have hxi : bwdXiTerm net u x₀ t c (m - 1) = ∫ s in (0 : ℝ)..t, ((s - c) ^ (m + 1) /
        ((m + 1).factorial : ℝ)) • ((net.backwardPowerZDeriv m u x₀ s).comp
          (bwdP net u x₀ s)) := by
      rw [bwdXiTerm, show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
    rw [← hxi] at hstep; rw [ih, hstep, show m + 1 - 1 = (m - 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; abel

private lemma tendsto_shifted_integral_remainder (u : Vec k) (x₀ : Vec d) {t c : ℝ}
    (hc : c = 0 ∨ c = t) : Tendsto (bwdRemTerm net u x₀ t c) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd; rw [show bwdRemTerm net u x₀ t c = 0 from funext fun _ ↦ clm_eq_zero_of_dim_zero _]
    exact tendsto_const_nhds
  · have : NeZero d := ⟨hd⟩
    have hlim : Tendsto (fun N : ℕ ↦ (|t| * Real.exp (net.driftLipschitzConst * |t|)) *
        ((|t| * net.driftLipschitzConst) ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Real.summable_pow_div_factorial
        (|t| * net.driftLipschitzConst)).tendsto_atTop_zero.const_mul
        (|t| * Real.exp (net.driftLipschitzConst * |t|))
    refine squeeze_zero_norm (fun N ↦ ?_) hlim
    refine (norm_integral_sub_pow_div_fact_le (p := N) hc (C₀ := net.driftLipschitzConst ^ N *
      Real.exp (net.driftLipschitzConst * |t|)) (f := fun s ↦ (bwdZ net u x₀ s ^ N).comp
        (bwdP net u x₀ s)) fun s hs ↦ ?_).trans_eq (by rw [mul_pow]; ring)
    obtain ⟨_, hexp⟩ := uIoc_bwd_bounds net hs
    exact ((bwdZ net u x₀ s ^ N).opNorm_comp_le _).trans (mul_le_mul ((norm_clm_pow_le _ N).trans
      (pow_le_pow_left₀ (norm_nonneg _) (net.norm_fderiv_drift_le _) N))
      ((net.norm_fderiv_invFlow_le s _).trans hexp) (norm_nonneg _)
      (pow_nonneg net.driftLipschitzConst_pos.le N))

private lemma integral_fderiv_invFlow_stateSol_shifted_eq (u : Vec k) (t c : ℝ) (x₀ : Vec d)
    (hc : c = 0 ∨ c = t) (main xi chi : Op d)
    (hS1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bwdMainTerm net u x₀ t c n) atTop (𝓝 main))
    (hS2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N - 1), bwdXiTerm net u x₀ t c m) atTop
      (𝓝 xi)) (hS3 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, bwdChiTerm net u x₀ t c m)
        atTop (𝓝 chi)) : ∫ s in (0 : ℝ)..t, bwdP net u x₀ s = main - (xi + chi) := by
  have hEq : ∀ᶠ N : ℕ in atTop, (∑ n ∈ Finset.range N, bwdMainTerm net u x₀ t c n) -
      (∑ m ∈ Finset.range (N - 1), bwdXiTerm net u x₀ t c m) -
      (∑ m ∈ Finset.range N, bwdChiTerm net u x₀ t c m) + bwdRemTerm net u x₀ t c N =
      ∫ s in (0 : ℝ)..t, bwdP net u x₀ s :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ (backward_ibp_partialSum net u x₀ t c N hN).symm⟩
  rw [tendsto_nhds_unique (tendsto_const_nhds.congr' (hEq.mono fun _ h ↦ h.symm))
    (((hS1.sub hS2).sub hS3).add (tendsto_shifted_integral_remainder net u x₀ hc))]; abel

/-- Expansion of `∫₀ᵗ Dψ_s(x(s)) ds` as a power series minus `backwardZeta`
(`pro:smooth and Lipschitz activation function`). -/
theorem HopfieldNetwork.integral_fderiv_invFlow_stateSol_eq (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ∫ s in (0 : ℝ)..t, fderiv ℝ (net.invFlow s)
      (net.stateSol u s x₀) = (∑' n : ℕ, (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((fderiv ℝ
        net.drift (net.invFlow t (net.stateSol u t x₀)) ^ n).comp (fderiv ℝ (net.invFlow t)
          (net.stateSol u t x₀)))) - net.backwardZeta u t x₀ := by
  rw [backwardZeta_def, backwardXi_def, backwardChi_def]
  refine integral_fderiv_invFlow_stateSol_shifted_eq net u t 0 x₀ (Or.inl rfl) _ _ _ ?_ ?_ ?_
  · have hm (n : ℕ) : bwdMainTerm net u x₀ t 0 n = (t ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((bwdZ net u x₀ t ^ n).comp (bwdP net u x₀ t)) := by
      dsimp only [bwdMainTerm]; rw [sub_zero, neg_zero, zero_pow (Nat.succ_ne_zero n), zero_div]
      apply ContinuousLinearMap.ext; intro v; simp
    simpa only [hm] using (net.summable_backward_mainSeries u t x₀).hasSum.tendsto_sum_nat
  · simpa only [bwdXiTerm_eq_fun, sub_zero, Function.comp_def] using
      (net.summable_backwardXi u t x₀).hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  · simpa only [bwdChiTerm_eq_fun, sub_zero] using
      (net.summable_backwardChi u t x₀).hasSum.tendsto_sum_nat

private lemma tsum_pow_comp_eq_oneSubExpNegDivSelf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (Z P : E →L[ℝ] E) (t : ℝ) :
    (∑' n : ℕ, (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((Z ^ n).comp P)) =
      (t • oneSubExpNegDivSelf ℝ (-(t • Z))).comp P := by
  let compP : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E E E).flip P
  have hsum : Summable fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℝ) • (t • Z) ^ n := by
    simpa only [neg_neg] using summable_oneSubExpNegDivSelf (-(t • Z))
  rw [oneSubExpNegDivSelf_eq_tsum (𝕂 := ℝ) (-(t • Z)), neg_neg, ContinuousLinearMap.smul_comp]
  change _ = t • compP (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • (t • Z) ^ n)
  rw [← ((hsum.hasSum.map compP compP.continuous).const_smul t).tsum_eq]
  refine tsum_congr fun n ↦ ?_; dsimp only [Function.comp_def, compP]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, map_smul,
    smul_pow, smul_smul, pow_succ', div_eq_mul_inv]; congr 1; ring

/-- Compact `oneSubExpNegDivSelf` form of `integral_fderiv_invFlow_stateSol_eq`. -/
theorem HopfieldNetwork.integral_fderiv_invFlow_stateSol_eq_oneSubExp
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ s in (0 : ℝ)..t, fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) =
      (t • oneSubExpNegDivSelf ℝ (-(t • fderiv ℝ net.drift (net.invFlow t
        (net.stateSol u t x₀))))).comp (fderiv ℝ (net.invFlow t) (net.stateSol u t x₀)) -
          net.backwardZeta u t x₀ := by
  rw [net.integral_fderiv_invFlow_stateSol_eq u t x₀, tsum_pow_comp_eq_oneSubExpNegDivSelf]

private lemma stateSol_eq_flow_add_integral_apply (u : Vec k) (t : ℝ) (x₀ : Vec d) :
    net.stateSol u t x₀ = net.flow t (x₀ + (∫ s in (0 : ℝ)..t, fderiv ℝ (net.invFlow s)
      (net.stateSol u s x₀)) (inputOp net.B u)) := by
  have hev := (ContinuousLinearMap.apply ℝ (Vec d) (inputOp net.B u)).intervalIntegral_comp_comm
    ((continuous_bwdP net u x₀).intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearMap.apply_apply] at hev
  rw [net.stateSol_backward_representation u x₀ t, ← hev]

/-- Backward trajectory expansion (`pro:smooth and Lipschitz activation function`,
`eq:sol expansion with remainder`). -/
theorem HopfieldNetwork.stateSol_backward_expansion (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u t x₀ = net.flow t (x₀ + (∑' n : ℕ,
      (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((fderiv ℝ net.drift (net.invFlow t
        (net.stateSol u t x₀)) ^ n).comp (fderiv ℝ (net.invFlow t) (net.stateSol u t x₀))))
          (inputOp net.B u) - net.backwardZeta u t x₀ (inputOp net.B u)) := by
  conv_lhs =>
    rw [stateSol_eq_flow_add_integral_apply, net.integral_fderiv_invFlow_stateSol_eq u t x₀]
  simp only [sub_apply]; congr 1; abel

/-- Compact `oneSubExpNegDivSelf` form of `stateSol_backward_expansion`. -/
theorem HopfieldNetwork.stateSol_backward_expansion_oneSubExp (u : EuclideanSpace ℝ (Fin k))
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u t x₀ = net.flow t (x₀ +
      ((t • oneSubExpNegDivSelf ℝ (-(t • fderiv ℝ net.drift (net.invFlow t
        (net.stateSol u t x₀))))).comp (fderiv ℝ (net.invFlow t) (net.stateSol u t x₀)))
          (inputOp net.B u) - net.backwardZeta u t x₀ (inputOp net.B u)) := by
  conv_lhs =>
    rw [stateSol_eq_flow_add_integral_apply, net.integral_fderiv_invFlow_stateSol_eq_oneSubExp]
  simp only [sub_apply]; congr 1; abel

end BackwardExpansionTheorem

section BackwardNominalSynthesis

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma toEuclideanCLM_driftDerivMatrix (y : Vec d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (-net.decayMatrix + net.W * net.actDerivDiag y) =
      fderiv ℝ net.drift y := by
  rw [net.fderiv_drift y, driftDeriv_def, map_add, map_neg, map_mul]; rfl

private lemma isUnit_fderiv_drift_of_spectralNonResonance {T : ℝ} {y : Vec d}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    IsUnit (fderiv ℝ net.drift y) := by
  rw [← toEuclideanCLM_driftDerivMatrix net y, isUnit_toEuclideanCLM_iff]; exact hspec.isUnit

private lemma isUnit_exp_sub_one_fderiv_drift_of_spectralNonResonance {T : ℝ} (hT : T ≠ 0)
    {y : Vec d} (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    IsUnit (NormedSpace.exp (T • fderiv ℝ net.drift y) - 1) := by
  have h := ((spectralNonResonance_iff_isUnit_exp_sub_one_and _ hT).mp hspec).2.map
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toRingHom
  change IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • _) - 1)) at h
  rwa [map_sub, map_one, Matrix.toEuclideanCLM_exp_smul, toEuclideanCLM_driftDerivMatrix] at h

private lemma isUnit_one_sub_exp_neg_fderiv_drift_of_spectralNonResonance {T : ℝ} (hT : T ≠ 0)
    {y : Vec d} (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    IsUnit (1 - NormedSpace.exp (-(T • fderiv ℝ net.drift y))) := by
  have h := ((spectralNonResonance_iff_isUnit_one_sub_exp_neg_and _ hT).mp hspec).2.map
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toRingHom
  change IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - NormedSpace.exp (-(T • _)))) at h
  rwa [← neg_smul, map_sub, map_one, Matrix.toEuclideanCLM_exp_smul,
    toEuclideanCLM_driftDerivMatrix, neg_smul] at h

/-- Implicit backward synthesis operator
`B_T(x¹) = Dφ_T(ψ_T(x¹)) ∘ (exp(T V_T(x¹)) - I)⁻¹ ∘ V_T(x¹)` (`eq:matrix B_T(x^1)`). -/
noncomputable def HopfieldNetwork.backwardSynthOp (T : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ (net.flow T) (net.invFlow T x₁)).comp ((Ring.inverse
    (NormedSpace.exp (T • fderiv ℝ net.drift (net.invFlow T x₁)) - 1)).comp
      (fderiv ℝ net.drift (net.invFlow T x₁)))
theorem HopfieldNetwork.backwardSynthOp_def (T : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    net.backwardSynthOp T x₁ = (fderiv ℝ (net.flow T) (net.invFlow T x₁)).comp ((Ring.inverse
      (NormedSpace.exp (T • fderiv ℝ net.drift (net.invFlow T x₁)) - 1)).comp
        (fderiv ℝ net.drift (net.invFlow T x₁))) := by rfl
@[simp] theorem HopfieldNetwork.backwardSynthOp_apply (T : ℝ) (x₁ v : EuclideanSpace ℝ (Fin d)) :
    net.backwardSynthOp T x₁ v = fderiv ℝ (net.flow T) (net.invFlow T x₁) (Ring.inverse
      (NormedSpace.exp (T • fderiv ℝ net.drift (net.invFlow T x₁)) - 1)
        (fderiv ℝ net.drift (net.invFlow T x₁) v)) := by simp [backwardSynthOp_def]

/-- Invertibility of `backwardSynthOp T x₁` under `SpectralNonResonance`. -/
theorem HopfieldNetwork.isUnit_backwardSynthOp {T : ℝ} (hT : T ≠ 0)
    (x₁ : EuclideanSpace ℝ (Fin d)) (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) :
    IsUnit (net.backwardSynthOp T x₁) := by
  obtain ⟨u, hu⟩ := isUnit_exp_sub_one_fderiv_drift_of_spectralNonResonance net hT hspec
  have hQ : IsUnit (fderiv ℝ (net.flow T) (net.invFlow T x₁)) := ⟨⟨_, _,
    net.fderiv_flow_comp_fderiv_invFlow_self T x₁, net.fderiv_invFlow_comp_fderiv_flow_self T x₁⟩,
    rfl⟩
  rw [backwardSynthOp_def, ← hu, Ring.inverse_unit]
  exact hQ.mul (u⁻¹.isUnit.mul (isUnit_fderiv_drift_of_spectralNonResonance net hspec))

private lemma backwardSynthOp_comp_oneSubExp {T : ℝ} (hT : T ≠ 0) {x₁ : Vec d}
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T) (v : Vec d) :
    net.backwardSynthOp T x₁ ((T • oneSubExpNegDivSelf ℝ
      (-(T • fderiv ℝ net.drift (net.invFlow T x₁)))).comp
        (fderiv ℝ (net.invFlow T) x₁) v) = v := by
  let V := fderiv ℝ net.drift (net.invFlow T x₁); let P := fderiv ℝ (net.invFlow T) x₁
  let Q := fderiv ℝ (net.flow T) (net.invFlow T x₁); let E := NormedSpace.exp (T • V) - 1
  have hE := isUnit_exp_sub_one_fderiv_drift_of_spectralNonResonance net hT hspec
  have hVE : V * (T • oneSubExpNegDivSelf ℝ (-(T • V))) = E := by
    have hmul : (-(T • V)) * oneSubExpNegDivSelf ℝ (-(T • V)) = 1 - NormedSpace.exp (T • V) := by
      simpa only [neg_neg] using mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-(T • V))
    rw [show V * (T • oneSubExpNegDivSelf ℝ (-(T • V))) = -((-(T • V)) *
        oneSubExpNegDivSelf ℝ (-(T • V))) by
      apply ContinuousLinearMap.ext; intro x; simp [-mul_oneSubExpNegDivSelf]]
    rw [hmul, neg_sub]
  have h1 := congrArg (fun L : Op d ↦ L (P v)) (show (Q * (Ring.inverse E * V)) *
      (T • oneSubExpNegDivSelf ℝ (-(T • V))) = Q by
    rw [mul_assoc, mul_assoc (Ring.inverse E), hVE, Ring.inverse_mul_cancel E hE, mul_one])
  rw [mul_apply_eq_comp] at h1; rw [backwardSynthOp_def]
  exact h1.trans (DFunLike.congr_fun (net.fderiv_flow_comp_fderiv_invFlow_self T x₁) v)

/-- Implicit backward nominal-state synthesis (`thm:backward nominal-state synthesis`):
achieving `x(T) = x₁` implies `(I - B_T(x¹) ζ_u(T)) B u = B_T(x¹) (ψ_T(x¹) - x⁰)`. -/
theorem HopfieldNetwork.stateSol_eq_imp_backward_synthesis {T : ℝ} (hT : 0 < T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T)
    {u : EuclideanSpace ℝ (Fin k)} (hsol : net.stateSol u T x₀ = x₁) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (net.backwardSynthOp T x₁).comp (net.backwardZeta u T x₀)) (inputOp net.B u) =
      net.backwardSynthOp T x₁ (net.invFlow T x₁ - x₀) := by
  let V := fderiv ℝ net.drift (net.invFlow T x₁); let P := fderiv ℝ (net.invFlow T) x₁
  have hrep := congrArg (net.invFlow T) (net.stateSol_backward_expansion_oneSubExp u T x₀)
  rw [net.invFlow_flow, hsol] at hrep
  have hB := congrArg (net.backwardSynthOp T x₁) (show net.invFlow T x₁ - x₀ =
      ((T • oneSubExpNegDivSelf ℝ (-(T • V))).comp P) (inputOp net.B u) -
        net.backwardZeta u T x₀ (inputOp net.B u) by rw [hrep]; abel)
  conv_rhs at hB => rw [map_sub, backwardSynthOp_comp_oneSubExp net hT.ne' hspec]
  simpa only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    using hB.symm

/-- Explicit backward approximation RHS `(1 - exp(-τ V_τ(x¹)))⁻¹ V_τ(x¹) (ψ_τ(x¹) - y₀)`
(`thm:necessary and sufficient cond for solvability nonlinear backward`). -/
noncomputable def HopfieldNetwork.backwardExplicitRhs (τ : ℝ) (y₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow τ x₁))))).comp
    (fderiv ℝ net.drift (net.invFlow τ x₁))) (net.invFlow τ x₁ - y₀)
theorem HopfieldNetwork.backwardExplicitRhs_def (τ : ℝ) (y₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.backwardExplicitRhs τ y₀ x₁ = ((Ring.inverse
      (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift (net.invFlow τ x₁))))).comp
        (fderiv ℝ net.drift (net.invFlow τ x₁))) (net.invFlow τ x₁ - y₀) := by rfl

/-- Solvability criterion for the explicit backward control equation
(`thm:necessary and sufficient cond for solvability nonlinear backward`). -/
theorem HopfieldNetwork.exists_inputOp_eq_backwardExplicitRhs_iff (T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (∃ u : EuclideanSpace ℝ (Fin k), inputOp net.B u = net.backwardExplicitRhs T x₀ x₁) ↔
      net.backwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap :=
  exists_inputOp_eq_iff_mem_range net.B _

/-- Moore–Penrose pseudoinverse solvability equivalence for `backwardExplicitRhs`. -/
theorem HopfieldNetwork.mem_range_backwardExplicitRhs_iff_pinv (T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.backwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap ↔
      inputOp net.B (WithLp.toLp 2 (net.B.pinv *ᵥ (net.backwardExplicitRhs T x₀ x₁).ofLp)) =
        net.backwardExplicitRhs T x₀ x₁ :=
  mem_range_inputOp_iff_pinv net.B _

/-- Unique least-norm property of the Moore–Penrose backward control
(`thm:necessary and sufficient cond for solvability nonlinear backward`). -/
theorem HopfieldNetwork.leastNorm_backwardExplicitRhs_solves_and_unique {T : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hrange : net.backwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap) :
    let u₀ : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (net.B.pinv *ᵥ (net.backwardExplicitRhs T x₀ x₁).ofLp)
    inputOp net.B u₀ = net.backwardExplicitRhs T x₀ x₁ ∧ ∀ u : EuclideanSpace ℝ (Fin k),
      inputOp net.B u = net.backwardExplicitRhs T x₀ x₁ → ‖u₀‖ ≤ ‖u‖ ∧ (‖u‖ = ‖u₀‖ ↔ u = u₀) :=
  ⟨(net.mem_range_backwardExplicitRhs_iff_pinv T x₀ x₁).mp hrange,
    fun _ hu ↦ ⟨norm_pinv_le_of_inputOp_eq hu, norm_pinv_eq_iff_of_inputOp_eq hu⟩⟩

end BackwardNominalSynthesis

section BackwardNonSufficiencyWitness

private lemma arctan_deriv_abs_le_one (s : ℝ) : |deriv Real.arctan s| ≤ 1 := by
  rw [Real.deriv_arctan, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)

private noncomputable def arctanWitnessNet : HopfieldNetwork 1 1 where
  decay := fun _ ↦ 1; W := !![(1 / 2 : ℝ)]; B := 1; act := fun _ ↦ Real.arctan
  decayPos := fun _ ↦ zero_lt_one; actContDiff := fun _ ↦ Real.contDiff_arctan
  actZero := fun _ ↦ Real.arctan_zero; actDerivBound := fun _ ↦ arctan_deriv_abs_le_one
  actDerivNormOne := fun _ ↦ le_antisymm (csSup_le ⟨1, 0, by simp [Real.deriv_arctan]⟩
    fun _ ⟨_, hs⟩ ↦ hs ▸ arctan_deriv_abs_le_one _) (le_csSup ⟨1, fun _ ⟨_, hs⟩ ↦
      hs ▸ arctan_deriv_abs_le_one _⟩ ⟨0, by simp [Real.deriv_arctan]⟩)
  actSecondDerivBdd := fun _ ↦ ⟨1, fun _ ⟨s, hs⟩ ↦ by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + ↑2 * s ^ (2 - 1)) s :=
      (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x ^ 2)) (-(2 * s) / (1 + s ^ 2) ^ 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).div hden (by positivity : 1 + s ^ 2 ≠ 0)).congr_deriv
        (by ring)
    rw [← hs, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_arctan]; dsimp only
    rw [hd2.deriv, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 + s ^ 2) ^ 2)]
    have : |2 * s| ≤ 1 + s ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]; nlinarith [sq_nonneg (1 - |s|), sq_abs s]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)⟩
  kLeD := le_rfl

private lemma arctanWitnessNet_drift (x : Vec 1) :
    (arctanWitnessNet.drift x) 0 = -(x 0) + (1 / 2 : ℝ) * Real.arctan (x 0) := by
  simp only [drift_def, PiLp.add_apply, PiLp.neg_apply, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_one, decayMatrix_apply, ↓reduceIte, firingRate_apply]
  change -(1 * x 0) + (1 / 2 : ℝ) * Real.arctan (x 0) = _; ring

private lemma arctanWitnessNet_flow_zero (s : ℝ) : arctanWitnessNet.flow s 0 = 0 := by
  rw [flow_def]; exact (TauCeti.eq_flowOfLipschitz arctanWitnessNet.lipschitzWith_drift_base
    (fun r ↦ by rw [arctanWitnessNet.drift_zero]; exact hasDerivAt_const r 0) s).symm

private lemma arctanWitnessNet_fderiv_drift (y v : Vec 1) :
    (fderiv ℝ arctanWitnessNet.drift y v) 0 = (-1 + (1 / 2 : ℝ) * (1 + (y 0) ^ 2)⁻¹) * v 0 := by
  simp only [arctanWitnessNet.fderiv_drift y, driftDeriv_apply, PiLp.add_apply, PiLp.neg_apply,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one, decayMatrix_apply, ↓reduceIte,
    actDerivDiag_apply]; change -(1 * v 0) + (1 / 2 : ℝ) * (deriv Real.arctan (y 0) * v 0) = _
  rw [Real.deriv_arctan]; dsimp only; ring

private lemma continuous_pos_of_pos_at_zero {g : ℝ → ℝ} (hg : Continuous g) (hg0 : 0 < g 0)
    (hne : ∀ r : ℝ, g r ≠ 0) (r : ℝ) : 0 < g r := by
  by_contra hle; push Not at hle; rcases le_total 0 r with hr | hr
  · exact (intermediate_value_Icc' hr hg.continuousOn ⟨hle, hg0.le⟩).elim fun _ h ↦ hne _ h.2
  · exact (intermediate_value_Icc hr hg.continuousOn ⟨hle, hg0.le⟩).elim fun _ h ↦ hne _ h.2

private lemma arctanWitnessNet_flow_lower {z : Vec 1} (hz : 0 < z 0) {s : ℝ} (hs : 0 ≤ s) :
    z 0 * Real.exp (-s) ≤ (arctanWitnessNet.flow s z) 0 := by
  have hpos := continuous_pos_of_pos_at_zero (g := fun r ↦ (arctanWitnessNet.flow r z) 0)
    ((PiLp.continuous_apply 2 _ 0).comp (arctanWitnessNet.flow.continuous continuous_id
      continuous_const)) (by simpa using hz) fun r hr ↦ by
      have h0 := congrArg (fun v : Vec 1 ↦ v 0) (congrArg (arctanWitnessNet.invFlow r) (by
        ext i; fin_cases i; rw [arctanWitnessNet_flow_zero]; exact hr :
        arctanWitnessNet.flow r z = arctanWitnessNet.flow r 0))
      simp only [invFlow_flow, PiLp.zero_apply] at h0; linarith
  let g (r : ℝ) : ℝ := (arctanWitnessNet.flow r z) 0 * Real.exp r
  have hg (r : ℝ) : HasDerivAt g
      (((1 / 2 : ℝ) * Real.arctan ((arctanWitnessNet.flow r z) 0)) * Real.exp r) r := by
    refine (((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt r
      (arctanWitnessNet.hasDerivAt_flow z r)).mul (Real.hasDerivAt_exp r)).congr_deriv ?_
    change (arctanWitnessNet.drift (arctanWitnessNet.flow r z)) 0 * Real.exp r +
      (arctanWitnessNet.flow r z) 0 * Real.exp r = _; rw [arctanWitnessNet_drift]; ring
  have hle := monotone_of_deriv_nonneg (fun r ↦ (hg r).differentiableAt) (fun r ↦ by
    rw [(hg r).deriv]; have : 0 ≤ Real.arctan ((arctanWitnessNet.flow r z) 0) :=
      (Real.arctan_strictMono (hpos r)).le.trans' (by simp); positivity) hs
  simp only [g, flow_zero, Real.exp_zero, mul_one] at hle
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

private lemma arctanWitnessNet_spectralNonResonance {T : ℝ} (hT : 0 < T) (z : Vec 1) :
    SpectralNonResonance (-arctanWitnessNet.decayMatrix +
      arctanWitnessNet.W * arctanWitnessNet.actDerivDiag z) T := by
  let netz := linearNetwork (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    !![(1 / 2 : ℝ) * (1 + (z 0) ^ 2)⁻¹] 1 le_rfl
  have hsys : netz.systemMatrix = -arctanWitnessNet.decayMatrix +
      arctanWitnessNet.W * arctanWitnessNet.actDerivDiag z := by
    ext i j; fin_cases i; fin_cases j; dsimp only [netz]
    rw [systemMatrix_def, Matrix.add_apply, Matrix.neg_apply, decayMatrix_apply,
      linearNetwork_decay, linearNetwork_W, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_one, actDerivDiag_apply, decayMatrix_apply]
    simp [arctanWitnessNet, Real.deriv_arctan]
  have hlam : netz.lambdaMinD = 1 := by rw [lambdaMinD_def]; simp [netz]
  have hWn : ‖netz.W‖ ≤ 1 / 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hpos : (1 + (z 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (z 0)])
    have hW0 : netz.W 0 0 = 1 / 2 * (1 + z 0 ^ 2)⁻¹ := by simp [netz]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs, Matrix.toEuclideanCLM_apply_apply, hW0, abs_mul,
      abs_of_nonneg (show 0 ≤ 1 / 2 * (1 + z 0 ^ 2)⁻¹ by positivity)]
    nlinarith [abs_nonneg (v 0)]
  rw [← hsys]; exact netz.spectralNonResonance_of_norm_lt (by linarith) hT

private lemma arctanWitnessNet_fderiv_flow_mul_exp_deriv (z : Vec 1) (c r : ℝ) :
    HasDerivAt (fun τ ↦ (fderiv ℝ (arctanWitnessNet.flow τ) z (EuclideanSpace.single 0 1)) 0 *
      Real.exp (c * τ)) (((-1 + (1 / 2 : ℝ) * (1 + ((arctanWitnessNet.flow r z) 0) ^ 2)⁻¹ + c) *
        (fderiv ℝ (arctanWitnessNet.flow r) z (EuclideanSpace.single 0 1)) 0) *
      Real.exp (c * r)) r := by
  have hd1 := ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt r
    ((arctanWitnessNet.hasDerivAt_fderiv_flow z r).clm_apply
      (hasDerivAt_const r (EuclideanSpace.single 0 1)))).congr_deriv (by
    simpa [ContinuousLinearMap.comp_apply] using
      arctanWitnessNet_fderiv_drift (arctanWitnessNet.flow r z) _)
  change HasDerivAt (fun τ ↦ (fderiv ℝ (arctanWitnessNet.flow τ) z
    (EuclideanSpace.single 0 1)) 0) _ r at hd1
  have hd2 := ((hasDerivAt_id r).const_mul c).exp
  change HasDerivAt (fun τ ↦ Real.exp (c * τ)) (Real.exp (c * r) * (c * 1)) r at hd2
  exact (hd1.mul hd2).congr_deriv (by ring)

private lemma arctanWitnessNet_fderiv_flow_pos (z : Vec 1) (s : ℝ) :
    0 < (fderiv ℝ (arctanWitnessNet.flow s) z (EuclideanSpace.single 0 1)) 0 :=
  continuous_pos_of_pos_at_zero (g := fun r ↦ (fderiv ℝ (arctanWitnessNet.flow r) z
    (EuclideanSpace.single 0 1)) 0) ((PiLp.continuous_apply 2 _ 0).comp
      ((arctanWitnessNet.continuous_fderiv_flow z).clm_apply continuous_const)) (by simp)
    (fun r hr ↦ by
      let e₀ : Vec 1 := EuclideanSpace.single 0 1
      have h0 : fderiv ℝ (arctanWitnessNet.flow r) z e₀ = 0 := by ext i; fin_cases i; exact hr
      have hinv := DFunLike.congr_fun (arctanWitnessNet.fderiv_invFlow_comp_fderiv_flow r z) e₀
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero]
        at hinv
      have he0 := congrArg (fun v : Vec 1 ↦ v 0) hinv; simp [e₀] at he0) s

private noncomputable def arctanHfn (T : ℝ) (z : Vec 1) : ℝ :=
  ((T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ arctanWitnessNet.drift z))).comp
    (fderiv ℝ (arctanWitnessNet.invFlow T) (arctanWitnessNet.flow T z))
    (EuclideanSpace.single 0 1)) 0

private lemma arctanHfn_eq (T : ℝ) (z : Vec 1) : arctanHfn T z =
    ((Real.exp (T * (-1 + (1 / 2 : ℝ) * (1 + (z 0) ^ 2)⁻¹)) - 1) /
      (-1 + (1 / 2 : ℝ) * (1 + (z 0) ^ 2)⁻¹)) *
      ((fderiv ℝ (arctanWitnessNet.flow T) z (EuclideanSpace.single 0 1)) 0)⁻¹ := by
  let c : ℝ := -1 + (1 / 2 : ℝ) * (1 + (z 0) ^ 2)⁻¹
  have hc_ne : c ≠ 0 := by
    have : (1 + (z 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (z 0)])
    dsimp only [c]; linarith
  have hL : fderiv ℝ arctanWitnessNet.drift z = algebraMap ℝ (Op 1) c := by
    apply ContinuousLinearMap.ext; intro v; ext i; fin_cases i; dsimp only [c]
    simpa [Algebra.algebraMap_eq_smul_one, smul_eq_mul] using arctanWitnessNet_fderiv_drift z v
  have hmap := map_oneSubExpNegDivSelf (𝕂 := ℝ) (algebraMap ℝ (Op 1))
    (continuous_algebraMap ℝ _) (-(T * c))
  have hval : T * oneSubExpNegDivSelf ℝ (-(T * c)) = (Real.exp (T * c) - 1) / c := by
    have hmul : (-(T * c)) * oneSubExpNegDivSelf ℝ (-(T * c)) = 1 - Real.exp (T * c) := by
      simp [neg_neg, Real.exp_eq_exp_ℝ]
    field_simp [hc_ne]; linarith
  have hp_eq : (fderiv ℝ (arctanWitnessNet.invFlow T) (arctanWitnessNet.flow T z)
      (EuclideanSpace.single 0 1)) 0 =
      ((fderiv ℝ (arctanWitnessNet.flow T) z (EuclideanSpace.single 0 1)) 0)⁻¹ := by
    let e₀ : Vec 1 := EuclideanSpace.single 0 1
    have hid := DFunLike.congr_fun (arctanWitnessNet.fderiv_invFlow_comp_fderiv_flow T z) e₀
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, show fderiv ℝ
      (arctanWitnessNet.flow T) z e₀ = ((fderiv ℝ (arctanWitnessNet.flow T) z e₀) 0) • e₀ from by
        ext i; fin_cases i; simp [e₀], map_smul] at hid
    have h0 := congrArg (fun v : Vec 1 ↦ v 0) hid
    simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, ite_true] at h0
    exact eq_inv_of_mul_eq_one_right h0
  rw [arctanHfn, hL, Algebra.algebraMap_eq_smul_one, ← neg_smul, smul_smul, neg_mul,
    ← Algebra.algebraMap_eq_smul_one, ← hmap, Algebra.algebraMap_eq_smul_one, smul_smul, hval,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, hp_eq]

private lemma arctanHfn_zero : arctanHfn (2 * Real.log 2) 0 = 2 := by
  let T : ℝ := 2 * Real.log 2; let e₀ : Vec 1 := EuclideanSpace.single 0 1
  have hq0 : (fderiv ℝ (arctanWitnessNet.flow T) 0 e₀) 0 = 1 / 2 := by
    have hg (r : ℝ) : HasDerivAt (fun τ ↦ (fderiv ℝ (arctanWitnessNet.flow τ) 0 e₀) 0 *
        Real.exp ((1 / 2 : ℝ) * τ)) 0 r :=
      (arctanWitnessNet_fderiv_flow_mul_exp_deriv 0 (1 / 2) r).congr_deriv
        (by dsimp only [e₀]; rw [arctanWitnessNet_flow_zero, PiLp.zero_apply]; norm_num)
    have hc := is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt)
      (fun r ↦ (hg r).deriv) T 0
    simp only [fderiv_flow_zero, ContinuousLinearMap.id_apply, e₀, PiLp.single_apply, ite_true,
      mul_zero, Real.exp_zero, mul_one] at hc
    rw [show Real.exp ((1 / 2 : ℝ) * T) = 2 by
      rw [show (1 / 2 : ℝ) * T = Real.log 2 by dsimp [T]; ring, Real.exp_log zero_lt_two]] at hc
    linarith
  rw [arctanHfn_eq T 0, PiLp.zero_apply, show Real.exp (T * (-1 + (1 / 2 : ℝ) *
      (1 + (0 : ℝ) ^ 2)⁻¹)) = 1 / 2 by
    rw [show T * (-1 + (1 / 2 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹) = -Real.log 2 by dsimp [T]; ring,
      Real.exp_neg, Real.exp_log zero_lt_two]; norm_num, hq0]; norm_num

private lemma arctanHfn_gt : 2 < arctanHfn (2 * Real.log 2) (WithLp.toLp 2 fun _ ↦ (4 : ℝ)) := by
  let T : ℝ := 2 * Real.log 2; let e₀ : Vec 1 := EuclideanSpace.single 0 1
  let z₁ : Vec 1 := WithLp.toLp 2 (fun _ ↦ (4 : ℝ))
  have hT_pos : 0 < T := mul_pos two_pos (Real.log_pos one_lt_two)
  have hexp_T : Real.exp (-T) = 1 / 4 := by
    rw [show -T = -Real.log (2 ^ 2) by dsimp [T]; rw [Real.log_pow]; norm_num, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hq_bd : (fderiv ℝ (arctanWitnessNet.flow T) z₁ e₀) 0 * Real.exp ((3 / 4 : ℝ) * T) ≤ 1 := by
    let g (r : ℝ) : ℝ := (fderiv ℝ (arctanWitnessNet.flow r) z₁ e₀) 0 * Real.exp ((3 / 4 : ℝ) * r)
    have hg (r : ℝ) := arctanWitnessNet_fderiv_flow_mul_exp_deriv z₁ (3 / 4) r
    have hg_anti : AntitoneOn g (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun r _ ↦ (hg r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hg r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
        rw [interior_Icc] at hr
        have h1 := arctanWitnessNet_flow_lower (by simp [z₁] : 0 < z₁ 0) hr.1.le
        have h2 := Real.exp_le_exp.mpr (by linarith [hr.2] : -T ≤ -r)
        have hfl : 1 ≤ (arctanWitnessNet.flow r z₁) 0 := by
          rw [show z₁ 0 = 4 from rfl] at h1; rw [hexp_T] at h2; nlinarith
        have hinv : (1 + ((arctanWitnessNet.flow r z₁) 0) ^ 2)⁻¹ ≤ 1 / 2 := by
          simpa using inv_anti₀ (by norm_num) (by
            nlinarith : (2 : ℝ) ≤ 1 + ((arctanWitnessNet.flow r z₁) 0) ^ 2)
        rw [(hg r).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by linarith) (arctanWitnessNet_fderiv_flow_pos z₁ r).le) (Real.exp_nonneg _)
    simpa [g, fderiv_flow_zero, ContinuousLinearMap.id_apply, e₀] using
      hg_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  have hinv_q : Real.exp ((3 / 4 : ℝ) * T) ≤
      ((fderiv ℝ (arctanWitnessNet.flow T) z₁ e₀) 0)⁻¹ := by
    rw [← one_div, le_div_iff₀ (arctanWitnessNet_fderiv_flow_pos z₁ T)]; linarith
  have hexp_c : Real.exp (T * (-1 + (1 / 2 : ℝ) * (1 + (z₁ 0) ^ 2)⁻¹)) < 37 / 136 := by
    refine lt_of_pow_lt_pow_left₀ 17 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show (17 : ℕ) * (T * (-1 + (1 / 2 : ℝ) * (1 + (z₁ 0) ^ 2)⁻¹)) =
        -Real.log (2 ^ 33) by dsimp [T, z₁]; rw [Real.log_pow]; norm_num; ring,
      Real.exp_neg, Real.exp_log (by positivity)]; norm_num
  have hfac1 : 3 / 4 < (Real.exp (T * (-1 + (1 / 2 : ℝ) * (1 + (z₁ 0) ^ 2)⁻¹)) - 1) /
      (-1 + (1 / 2 : ℝ) * (1 + (z₁ 0) ^ 2)⁻¹) := by
    rw [show (z₁ 0 : ℝ) = 4 from rfl, show (-1 + (1 / 2 : ℝ) * (1 + (4 : ℝ) ^ 2)⁻¹) = -33 / 34
      by norm_num] at hexp_c ⊢; linarith
  have hexp_sq : (Real.exp ((3 / 4 : ℝ) * T)) ^ 2 = 8 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((3 / 4 : ℝ) * T) = Real.log (2 ^ 3) by
      dsimp [T]; rw [Real.log_pow]; norm_num; ring, Real.exp_log (by norm_num)]; norm_num
  have hlow : 2 < 3 / 4 * Real.exp ((3 / 4 : ℝ) * T) := by
    have : 2 ^ 2 < (3 / 4 * Real.exp ((3 / 4 : ℝ) * T)) ^ 2 := by rw [mul_pow, hexp_sq]; norm_num
    nlinarith [Real.exp_pos ((3 / 4 : ℝ) * T)]
  rw [arctanHfn_eq T z₁]
  exact hlow.trans_le (mul_le_mul hfac1.le hinv_q (Real.exp_pos _).le (by linarith))

/-- Concrete 1D witness for the Section 3.2 remark: `thm:backward nominal-state synthesis`
gives only a necessary condition (`stateSol_eq_imp_backward_synthesis`) and is not sufficient in
general. -/
theorem backward_synthesis_not_sufficient :
    ∃ (net : HopfieldNetwork 1 1) (T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1)), 0 < T ∧ SpectralNonResonance
        (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T ∧
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
          (net.backwardSynthOp T x₁).comp (net.backwardZeta u T x₀)) (inputOp net.B u) =
        net.backwardSynthOp T x₁ (net.invFlow T x₁ - x₀) ∧ net.stateSol u T x₀ ≠ x₁ := by
  let net := arctanWitnessNet; let T : ℝ := 2 * Real.log 2
  have hT_pos : 0 < T := mul_pos two_pos (Real.log_pos one_lt_two)
  let e₀ : Vec 1 := EuclideanSpace.single 0 1; let z₁ : Vec 1 := WithLp.toLp 2 (fun _ ↦ (4 : ℝ))
  let x₁ : Vec 1 := net.flow T z₁; let u₀ : ℝ := 4 / (arctanHfn T z₁ - arctanHfn T 0)
  have hdiff_ne : arctanHfn T z₁ - arctanHfn T 0 ≠ 0 := by linarith [arctanHfn_zero, arctanHfn_gt]
  let u : Vec 1 := u₀ • e₀; let x₀ : Vec 1 := net.stateSol u (-T) 0
  have hsol0 : net.stateSol u T x₀ = 0 := by
    simp only [x₀, stateSol_def, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hinv0 : net.invFlow T 0 = 0 := by rw [invFlow_def]; exact arctanWitnessNet_flow_zero (-T)
  have hx₁_ne : net.stateSol u T x₀ ≠ x₁ := by
    rw [hsol0]; intro heq; have hinv := congrArg (net.invFlow T) heq
    rw [hinv0, invFlow_flow] at hinv; have h0 := congrArg (fun v : Vec 1 ↦ v 0) hinv
    simp [z₁] at h0
  have hBu : inputOp net.B u = u := by
    ext i; rw [inputOp_apply]; change (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) u) i = u i; rw [map_one]; rfl
  have hterm (y : Vec 1) : (((T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift y))).comp
      (fderiv ℝ (net.invFlow T) (net.flow T y))) (inputOp net.B u)) 0 = u₀ * arctanHfn T y := by
    rw [hBu]; dsimp only [u, net, e₀]; rw [arctanHfn]
    simp only [ContinuousLinearMap.comp_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  have h0_val : -u₀ * arctanHfn T 0 = x₀ 0 - (net.backwardZeta u T x₀ (inputOp net.B u)) 0 := by
    have h0 := congrArg (fun v : Vec 1 ↦ v 0) (by
      simpa only [net.invFlow_flow, hsol0, hinv0] using
        congrArg (net.invFlow T) (net.stateSol_backward_expansion_oneSubExp u T x₀))
    have ht0 := hterm 0; rw [arctanWitnessNet_flow_zero] at ht0
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, ht0] at h0; linarith
  have hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.invFlow T x₁)) T := by
    rw [net.invFlow_flow]; exact arctanWitnessNet_spectralNonResonance hT_pos z₁
  have hBvec := congrArg (net.backwardSynthOp T x₁) (show net.invFlow T x₁ - x₀ = ((T •
      oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.invFlow T x₁)))).comp
        (fderiv ℝ (net.invFlow T) x₁)) (inputOp net.B u) -
      net.backwardZeta u T x₀ (inputOp net.B u) by
    have ht1 : (((T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.invFlow T x₁)))).comp
        (fderiv ℝ (net.invFlow T) x₁)) (inputOp net.B u)) 0 = u₀ * arctanHfn T z₁ := by
      rw [net.invFlow_flow]; exact hterm z₁
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp only [PiLp.sub_apply, ht1]
    rw [show (net.invFlow T x₁) 0 = 4 from by rw [net.invFlow_flow], show x₀ 0 =
      (net.backwardZeta u T x₀ (inputOp net.B u)) 0 - u₀ * arctanHfn T 0 by linarith]
    dsimp only [u₀]; field_simp [hdiff_ne]; ring)
  conv_rhs at hBvec => rw [map_sub, backwardSynthOp_comp_oneSubExp net hT_pos.ne' hspec]
  have hB_eq : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
      (net.backwardSynthOp T x₁).comp (net.backwardZeta u T x₀)) (inputOp net.B u) =
      net.backwardSynthOp T x₁ (net.invFlow T x₁ - x₀) := by
    simpa only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
      using hBvec.symm
  exact ⟨net, T, x₀, x₁, u, hT_pos, hspec, hB_eq, hx₁_ne⟩

end BackwardNonSufficiencyWitness

section BackwardInitialSynthesis

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Backward initial-state remainder `ξ_u^{init}(T)` from integration by parts with
`(s - T)' = 1`. -/
noncomputable def HopfieldNetwork.backwardInitXi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
    ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
      (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀)))
theorem HopfieldNetwork.backwardInitXi_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.backwardInitXi u T x₀ = ∑' m : ℕ, ∫ s in (0 : ℝ)..T,
      ((s - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀
        s).comp (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀))) := by rfl
@[simp] theorem HopfieldNetwork.backwardInitXi_apply (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardInitXi u T x₀ v =
      (∑' m : ℕ, ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
        ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
          (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀)))) v := by rw [backwardInitXi_def]

/-- Backward initial-state remainder `χ_u^{init}(T)`. -/
noncomputable def HopfieldNetwork.backwardInitChi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
    ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ m).comp (net.invFlowSecondDeriv s
      (net.stateSol u s x₀) (net.drift (net.stateSol u s x₀) + inputOp net.B u)))
theorem HopfieldNetwork.backwardInitChi_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.backwardInitChi u T x₀ = ∑' m : ℕ, ∫ s in (0 : ℝ)..T,
      ((s - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) • ((fderiv ℝ net.drift (net.invFlow s
        (net.stateSol u s x₀)) ^ m).comp (net.invFlowSecondDeriv s (net.stateSol u s x₀)
          (net.drift (net.stateSol u s x₀) + inputOp net.B u))) := by rfl
@[simp] theorem HopfieldNetwork.backwardInitChi_apply (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardInitChi u T x₀ v =
      (∑' m : ℕ, ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^ m).comp
          (net.invFlowSecondDeriv s (net.stateSol u s x₀)
            (net.drift (net.stateSol u s x₀) + net.B.toEuclideanLin u)))) v := by
  simp [backwardInitChi_def]

/-- Combined backward initial-state remainder `ζ_u^{init}(T) = ξ_u^{init}(T) + χ_u^{init}(T)`. -/
noncomputable def HopfieldNetwork.backwardInitZeta (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.backwardInitXi u T x₀ + net.backwardInitChi u T x₀
theorem HopfieldNetwork.backwardInitZeta_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.backwardInitZeta u T x₀ = net.backwardInitXi u T x₀ + net.backwardInitChi u T x₀ := by rfl
@[simp] theorem HopfieldNetwork.backwardInitZeta_apply (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardInitZeta u T x₀ v =
      net.backwardInitXi u T x₀ v + net.backwardInitChi u T x₀ v := by simp [backwardInitZeta_def]

/-- Summability of the initial-state remainder series `ξ_u^{init}(T)`. -/
theorem HopfieldNetwork.summable_backwardInitXi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Summable fun m : ℕ ↦ ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • ((net.backwardPowerZDeriv (m + 1) u x₀ s).comp
        (fderiv ℝ (net.invFlow s) (net.stateSol u s x₀))) := by
  simpa only [bwdXiTerm_eq_fun] using summable_shiftedXi net u x₀ (t := T) (c := T) (Or.inr rfl)

/-- Summability of the initial-state remainder series `χ_u^{init}(T)`. -/
theorem HopfieldNetwork.summable_backwardInitChi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Summable fun m : ℕ ↦ ∫ s in (0 : ℝ)..T, ((s - T) ^ (m + 1) /
      ((m + 1).factorial : ℝ)) • ((fderiv ℝ net.drift (net.invFlow s (net.stateSol u s x₀)) ^
        m).comp (net.invFlowSecondDeriv s (net.stateSol u s x₀)
          (net.drift (net.stateSol u s x₀) + inputOp net.B u))) := by
  simpa only [bwdChiTerm_eq_fun] using summable_shiftedChi net u x₀ (t := T) (c := T) (Or.inr rfl)

private lemma smul_neg_smul_pow_eq (T : ℝ) (A : Op d) (n : ℕ) :
    T • ((n + 1).factorial⁻¹ : ℝ) • (-(T • A)) ^ n =
      ((-1 : ℝ) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ)) • A ^ n := by
  rw [← neg_smul, smul_pow, smul_smul, smul_smul, show -T = (-1 : ℝ) * T by ring, mul_pow,
    pow_succ _ n, div_eq_mul_inv]; congr 1; ring

/-- Summability of the leading alternating series in the initial-state expansion. -/
theorem HopfieldNetwork.summable_backwardInit_mainSeries (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Summable fun n : ℕ ↦ ((-1 : ℝ) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ)) •
      (fderiv ℝ net.drift x₀ ^ n) :=
  ((summable_oneSubExpNegDivSelf (𝕂 := ℝ) (T • fderiv ℝ net.drift x₀)).const_smul T).congr
    (smul_neg_smul_pow_eq T (fderiv ℝ net.drift x₀))

/-- Sharp `O(T³)` bound on `‖backwardInitXi‖` for `0 ≤ T`. -/
theorem HopfieldNetwork.norm_backwardInitXi_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) : ‖net.backwardInitXi u T x₀‖ ≤
      net.secondDerivBound * ‖inputOp net.B u‖ * T ^ 3 * Real.exp (3 * net.driftLipschitzConst *
        T) := by
  simpa only [backwardInitXi_def, bwdXiTerm_eq_fun] using
    tsum_shiftedXi_norm_le net u x₀ hT (c := T) (Or.inr rfl)

/-- Sharp `O(T³)` bound on `‖backwardInitChi‖` for `0 ≤ T`. -/
theorem HopfieldNetwork.norm_backwardInitChi_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) : ‖net.backwardInitChi u T x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) * T ^ 3 *
        Real.exp (4 * net.driftLipschitzConst * T) := by
  simpa only [backwardInitChi_def, bwdChiTerm_eq_fun] using
    tsum_shiftedChi_norm_le_exp4 net u x₀ hT (c := T) (Or.inr rfl)

/-- Sharp `O(T³)` bound on `‖backwardInitZeta‖` for `0 ≤ T`. -/
theorem HopfieldNetwork.norm_backwardInitZeta_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) : ‖net.backwardInitZeta u T x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + 2 * ‖inputOp net.B u‖) * T ^ 3 *
        Real.exp (4 * net.driftLipschitzConst * T) := by
  rw [backwardInitZeta_def]; exact (zeta_norm_add_le net u hT (net.norm_backwardInitXi_le u x₀ hT)
    (net.norm_backwardInitChi_le u x₀ hT)).trans_eq (by ring)

/-- Global `O(T³ exp(4ΛT))` bound for `backwardInitZeta`. -/
theorem HopfieldNetwork.exists_norm_backwardInitZeta_le [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) : ∃ C > 0, ∀ T ≥ 0,
      ‖net.backwardInitZeta u T x₀‖ ≤ C * Real.exp (4 * net.driftLipschitzConst * T) * T ^ 3 :=
  exists_pos_mul_exp_cube (by
    have := net.driftLipschitzConst_pos.le; have := net.secondDerivBound_nonneg; positivity)
    fun _ hT ↦ net.norm_backwardInitZeta_le u x₀ hT

/-- Expansion of `∫₀ᵀ Dψ_s(x(s)) ds` using the initial-state weight `(s - T)' = 1`. -/
theorem HopfieldNetwork.integral_fderiv_invFlow_stateSol_eq_init (u : EuclideanSpace ℝ (Fin k))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ s in (0 : ℝ)..T, fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) =
      (∑' n : ℕ, ((-1 : ℝ) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          (fderiv ℝ net.drift x₀ ^ n)) - net.backwardInitZeta u T x₀ := by
  rw [backwardInitZeta_def]; change ∫ s in (0 : ℝ)..T, bwdP net u x₀ s = _ - (_ + _)
  refine integral_fderiv_invFlow_stateSol_shifted_eq net u T T x₀ (Or.inr rfl) _ _ _ ?_ ?_ ?_
  · have hsum_eq (n : ℕ) : bwdMainTerm net u x₀ T T n = ((-1 : ℝ) ^ n * T ^ (n + 1) /
        ((n + 1).factorial : ℝ)) • (fderiv ℝ net.drift x₀ ^ n) := by
      dsimp only [bwdMainTerm]; rw [sub_self, zero_pow (Nat.succ_ne_zero n), zero_div]
      apply ContinuousLinearMap.ext; intro v; simp only [zero_smul, zero_sub, neg_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [← neg_one_smul ℝ, smul_smul]; congr 1
      rw [show -T = (-1 : ℝ) * T by ring, mul_pow, pow_succ (-1 : ℝ) n]; ring
    simpa only [hsum_eq] using (net.summable_backwardInit_mainSeries T x₀).hasSum.tendsto_sum_nat
  · rw [backwardInitXi_def]; simpa only [bwdXiTerm_eq_fun, Function.comp_def] using
      (net.summable_backwardInitXi u T x₀).hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  · rw [backwardInitChi_def]; simpa only [bwdChiTerm_eq_fun] using
      (net.summable_backwardInitChi u T x₀).hasSum.tendsto_sum_nat

/-- Compact `oneSubExpNegDivSelf` form of `integral_fderiv_invFlow_stateSol_eq_init`. -/
theorem HopfieldNetwork.integral_fderiv_invFlow_stateSol_eq_init_oneSubExp
    (u : EuclideanSpace ℝ (Fin k)) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ s in (0 : ℝ)..T, fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) =
      T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift x₀) - net.backwardInitZeta u T x₀ := by
  have hsum := summable_oneSubExpNegDivSelf (𝕂 := ℝ) (T • fderiv ℝ net.drift x₀)
  rw [net.integral_fderiv_invFlow_stateSol_eq_init, oneSubExpNegDivSelf_eq_tsum (𝕂 := ℝ)
    (T • fderiv ℝ net.drift x₀), ← (hsum.hasSum.const_smul T).tsum_eq]
  exact congrArg (· - net.backwardInitZeta u T x₀) <|
    tsum_congr fun n ↦ (smul_neg_smul_pow_eq T (fderiv ℝ net.drift x₀) n).symm

/-- Backward initial-state trajectory expansion. -/
theorem HopfieldNetwork.stateSol_backward_init_expansion (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u T x₀ = net.flow T (x₀ + (∑' n : ℕ,
      ((-1 : ℝ) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ)) • (fderiv ℝ net.drift x₀ ^ n))
        (inputOp net.B u) - net.backwardInitZeta u T x₀ (inputOp net.B u)) := by
  rw [stateSol_eq_flow_add_integral_apply, net.integral_fderiv_invFlow_stateSol_eq_init]
  simp only [sub_apply]; congr 1; abel

/-- Compact `oneSubExpNegDivSelf` form of `stateSol_backward_init_expansion`. -/
theorem HopfieldNetwork.stateSol_backward_init_expansion_oneSubExp (u : EuclideanSpace ℝ (Fin k))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u T x₀ = net.flow T (x₀ +
      (T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift x₀)) (inputOp net.B u) -
        net.backwardInitZeta u T x₀ (inputOp net.B u)) := by
  rw [stateSol_eq_flow_add_integral_apply, net.integral_fderiv_invFlow_stateSol_eq_init_oneSubExp]
  simp only [sub_apply]; congr 1; abel

/-- Implicit backward initial-state synthesis operator `(I - exp(-T DN(x⁰)))⁻¹ DN(x⁰)`. -/
noncomputable def HopfieldNetwork.backwardInitSynthOp (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Ring.inverse (1 - NormedSpace.exp (-(T • fderiv ℝ net.drift x₀)))).comp (fderiv ℝ net.drift x₀)
theorem HopfieldNetwork.backwardInitSynthOp_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.backwardInitSynthOp T x₀ = (Ring.inverse
      (1 - NormedSpace.exp (-(T • fderiv ℝ net.drift x₀)))).comp (fderiv ℝ net.drift x₀) := by rfl
@[simp] theorem HopfieldNetwork.backwardInitSynthOp_apply (T : ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin d)) : net.backwardInitSynthOp T x₀ v = Ring.inverse
      (1 - NormedSpace.exp (-(T • fderiv ℝ net.drift x₀))) (fderiv ℝ net.drift x₀ v) := by
  simp [backwardInitSynthOp_def]

/-- Invertibility of `backwardInitSynthOp T x₀` under `SpectralNonResonance` at `x₀`. -/
theorem HopfieldNetwork.isUnit_backwardInitSynthOp {T : ℝ} (hT : T ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x₀) T) :
    IsUnit (net.backwardInitSynthOp T x₀) := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_exp_neg_fderiv_drift_of_spectralNonResonance net hT hspec
  rw [backwardInitSynthOp_def, ← hu, Ring.inverse_unit]
  exact u⁻¹.isUnit.mul (isUnit_fderiv_drift_of_spectralNonResonance net hspec)

/-- Necessary and sufficient implicit backward initial-state synthesis condition: under
`SpectralNonResonance` at `x₀`, `x(T) = x₁` iff
`(I - B_T^{init}(x⁰) ζ_u^{init}(T)) B u = B_T^{init}(x⁰) (ψ_T(x¹) - x⁰)`. -/
theorem HopfieldNetwork.stateSol_eq_iff_backward_init_synthesis {T : ℝ} (hT : 0 < T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x₀) T)
    (u : EuclideanSpace ℝ (Fin k)) : net.stateSol u T x₀ = x₁ ↔
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.backwardInitSynthOp T x₀).comp (net.backwardInitZeta u T x₀)) (inputOp net.B u) =
        net.backwardInitSynthOp T x₀ (net.invFlow T x₁ - x₀) := by
  let A₀ := fderiv ℝ net.drift x₀; let E := 1 - NormedSpace.exp (-(T • A₀))
  have hE := isUnit_one_sub_exp_neg_fderiv_drift_of_spectralNonResonance net hT.ne' hspec
  have hB_inj := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (net.isUnit_backwardInitSynthOp hT.ne' x₀ hspec)).1
  have hmul : A₀ * (T • oneSubExpNegDivSelf ℝ (T • A₀)) = E :=
    (show A₀ * (T • oneSubExpNegDivSelf ℝ (T • A₀)) = (T • A₀) * oneSubExpNegDivSelf ℝ (T • A₀)
      by apply ContinuousLinearMap.ext; intro x; simp [-mul_oneSubExpNegDivSelf]).trans
      (mul_oneSubExpNegDivSelf (𝕂 := ℝ) (T • A₀))
  have hca : net.backwardInitSynthOp T x₀ ((T • oneSubExpNegDivSelf ℝ (T • A₀))
      (inputOp net.B u)) = inputOp net.B u := by
    simpa [backwardInitSynthOp_def, mul_apply_eq_comp] using congrArg (fun L : Op d ↦
      L (inputOp net.B u)) (show (Ring.inverse E * A₀) * (T • oneSubExpNegDivSelf ℝ
        (T • A₀)) = 1 by rw [mul_assoc, hmul, Ring.inverse_mul_cancel E hE])
  let rhs := (T • oneSubExpNegDivSelf ℝ (T • A₀)) (inputOp net.B u) -
    net.backwardInitZeta u T x₀ (inputOp net.B u)
  have hBrhs : net.backwardInitSynthOp T x₀ rhs = inputOp net.B u -
      (net.backwardInitSynthOp T x₀).comp (net.backwardInitZeta u T x₀) (inputOp net.B u) := by
    simp only [rhs, map_sub, hca, ContinuousLinearMap.comp_apply]
  constructor
  · intro hsol
    have hrep := congrArg (net.invFlow T) (net.stateSol_backward_init_expansion_oneSubExp u T x₀)
    rw [net.invFlow_flow, hsol] at hrep
    have hB := congrArg (net.backwardInitSynthOp T x₀) (show net.invFlow T x₁ - x₀ = rhs by
      rw [hrep]; dsimp only [rhs]; abel)
    rw [hBrhs] at hB; simpa only [sub_apply, ContinuousLinearMap.id_apply] using hB.symm
  · intro heq; have hvec : net.invFlow T x₁ - x₀ = rhs :=
      hB_inj (by rw [hBrhs]; simpa only [sub_apply, ContinuousLinearMap.id_apply] using heq.symm)
    have hflow := congrArg (net.flow T) (show net.invFlow T x₁ = x₀ + rhs by rw [← hvec]; abel)
    rw [net.flow_invFlow] at hflow; dsimp only [rhs] at hflow
    rw [net.stateSol_backward_init_expansion_oneSubExp, add_sub_assoc, ← hflow]

end BackwardInitialSynthesis

end Papers.arxiv_2410_17199
