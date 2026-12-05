module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Beckett Y. Zhou, Tim
   Albring, Nicolas R. Gauger, "Windowing Regularization Techniques for Unsteady Aerodynamic
   Shape Optimization", arXiv:2412.00604, https://arxiv.org/abs/2412.00604, DOI:
   https://doi.org/10.2514/1.J059983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Adjoint Optimization Framework for Windowed Time Averages

Formalization of Section 3 (*The Optimization Framework*) of *Windowing Regularization Techniques
for Unsteady Aerodynamic Shape Optimization* (`arXiv:2412.00604`, lines 146–240) on real Hilbert
spaces: BDF2 residual equivalence with `LinearMultistep.bdf2`, linearized dual-time stepping and
Banach contraction (`pseudoTimeIterate`), windowed midpoint objective and Lagrangian KKT adjoint
equivalence (`kktStationary_iff_isDiscreteAdjointSolution`), backward adjoint contraction and
unique solvability (`exists_unique_isDiscreteAdjointSolution`), total design gradient sensitivity
elimination (`totalDesignGradient_eq_design_eq`), and a coupled 2D instantiation
(`concrete_euclidean_fin2_verification`).

## Source correspondence

- `main.tex` (`\label{sec_OPT}`, lines 146–240):
  `bdf2Residual`, `bdf2Residual_eq_bdf2` (line 149); `dualTimeLinearizedMap`
  (`\label{eq_ficTimeODE}`, lines 159–169); `pseudoTimeIterate`, `contractingWith_pseudoTime`,
  `tendsto_pseudoTimeIterate` (line 176); `seedingWeight`, `discreteWindowedObjective`
  (`\label{eq_OCP}`–`\label{eq_state}`, lines 184–189); `totalDesignGradient`,
  `totalDesignGradient_eq_sens` (`\label{eq_sens}`, line 195); `discreteLagrangian`
  (`\label{eq_lag}`, lines 202–208); `discreteAdjointRHS`, `IsDiscreteAdjointSolution`,
  `kktStationary_iff_isDiscreteAdjointSolution` (`\label{eq_adj}`,
  lines 211–221); `adjointFixedPointStep`, `opNorm_adjoint_step_eq`,
  `contractingWith_adjointFixedPointStep`, `tendsto_adjointFixedPointIterate`,
  `exists_unique_isDiscreteAdjointSolution` (`\label{eq_adjIter}`, lines 223–235);
  `lagrangianDesignGradient`, `lagrangianDesignGradient_eq`, `totalDesignGradient_eq_design_eq`
  (`\label{eq_design_eq}`, lines 236–239).

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Topology
open scoped NNReal

namespace Papers.arxiv_2412_00604

/-! ### 1. Second-Order BDF Residual and Pseudo-Time Fixed-Point Solver -/

section BDF2AndPseudoTime

/-- Extended $\mathrm{BDF}2$ residual operator
$R^*(u; u^{(1)}, u^{(2)}, \sigma) = \frac{3}{2\Delta t} u + R(u, \sigma) -
\frac{2}{\Delta t} u^{(1)} + \frac{1}{2\Delta t} u^{(2)}$. -/
noncomputable def bdf2Residual {State Param : Type*} [AddCommGroup State] [Module ℝ State]
    (R : State → Param → State) (dt : ℝ) (u uPrev1 uPrev2 : State) (σ : Param) : State :=
  (3 / (2 * dt)) • u + R u σ - (2 / dt) • uPrev1 + (1 / (2 * dt)) • uPrev2

/-- Definitional expansion of `bdf2Residual`. -/
theorem bdf2Residual_def {State Param : Type*} [AddCommGroup State] [Module ℝ State]
    (R : State → Param → State) (dt : ℝ) (u uPrev1 uPrev2 : State) (σ : Param) :
    bdf2Residual R dt u uPrev1 uPrev2 σ =
      (3 / (2 * dt)) • u + R u σ - (2 / dt) • uPrev1 + (1 / (2 * dt)) • uPrev2 := rfl

/-- Exact algebraic equivalence between `bdf2Residual` and `LinearMultistep.bdf2.multistepDefect`
for $\partial_t y = -R(y, \sigma)$ when $\Delta t \ne 0$. -/
theorem bdf2Residual_eq_bdf2 {State Param : Type*} [AddCommGroup State] [Module ℝ State]
    (R : State → Param → State) {dt : ℝ} (hdt : dt ≠ 0) (y : ℝ → State) (t : ℝ) (σ : Param) :
    bdf2Residual R dt (y (t + 2 * dt)) (y (t + dt)) (y t) σ =
      (3 / (2 * dt)) • LinearMultistep.bdf2.multistepDefect y (fun s ↦ - R (y s) σ) t dt := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, add_zero, one_mul, mul_zero, zero_smul, smul_neg, sub_neg_eq_add, one_smul,
    smul_add, smul_smul, show LinearMultistep.bdf2.alpha 0 = 1 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 1 = -4 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 2 = 1 from rfl, show LinearMultistep.bdf2.beta 0 = 0 from rfl,
    show LinearMultistep.bdf2.beta 1 = 0 from rfl,
    show LinearMultistep.bdf2.beta 2 = 2 / 3 from rfl]
  rw [show (3 / (2 * dt)) * (1 / 3 : ℝ) = 1 / (2 * dt) by field_simp,
    show (3 / (2 * dt)) * (-4 / 3 : ℝ) = -(2 / dt) by field_simp; ring,
    show (3 / (2 * dt)) * (dt * (2 / 3 : ℝ)) = 1 by field_simp,
    one_smul, neg_smul, bdf2Residual_def]; abel

/-- Vanishing of `bdf2Residual` is equivalent to vanishing of `LinearMultistep.bdf2.multistepDefect`
when $\Delta t \ne 0$. -/
theorem bdf2Residual_eq_zero_iff_bdf2 {State Param : Type*} [AddCommGroup State] [Module ℝ State]
    (R : State → Param → State) {dt : ℝ} (hdt : dt ≠ 0) (y : ℝ → State) (t : ℝ) (σ : Param) :
    bdf2Residual R dt (y (t + 2 * dt)) (y (t + dt)) (y t) σ = 0 ↔
      LinearMultistep.bdf2.multistepDefect y (fun s ↦ - R (y s) σ) t dt = 0 := by
  rw [bdf2Residual_eq_bdf2 R hdt y t σ]; exact smul_eq_zero_iff_right (by positivity)

/-- Discrete-sequence correspondence between `bdf2Residual` at $(U_{n+2}, U_{n+1}, U_n)$ and
`LinearMultistep.bdf2.multistepDefect`. -/
theorem bdf2Residual_seq_eq_bdf2 {State Param : Type*} [AddCommGroup State] [Module ℝ State]
    (R : State → Param → State) {dt : ℝ} (hdt : dt ≠ 0) (U : ℕ → State) (n : ℕ) (σ : Param) :
    ∃ y : ℝ → State, bdf2Residual R dt (U (n + 2)) (U (n + 1)) (U n) σ = (3 / (2 * dt)) •
      LinearMultistep.bdf2.multistepDefect y (fun s ↦ - R (y s) σ) ((n : ℝ) * dt) dt := by
  classical
  let y : ℝ → State := fun s ↦ if s = ((n : ℝ) + 2) * dt then U (n + 2)
    else if s = ((n : ℝ) + 1) * dt then U (n + 1) else U n
  have hy0 : y ((n : ℝ) * dt) = U n := by
    dsimp [y]; split_ifs with h1 h2
    · exact False.elim (hdt (by linear_combination - (1 / 2 : ℝ) * h1))
    · exact False.elim (hdt (by linear_combination -h2))
    · rfl
  have hy1 : y ((n : ℝ) * dt + dt) = U (n + 1) := by
    dsimp [y]; split_ifs with h1 h2
    · exact False.elim (hdt (by linear_combination -h1))
    · rfl
    · exact False.elim (h2 (by ring))
  have hy2 : y ((n : ℝ) * dt + 2 * dt) = U (n + 2) := by
    dsimp [y]; split_ifs with h1 h2 <;> first | rfl | exact False.elim (h1 (by ring))
  refine ⟨y, ?_⟩
  have hEq := bdf2Residual_eq_bdf2 R hdt y ((n : ℝ) * dt) σ; rwa [hy0, hy1, hy2] at hEq

/-- Linearized implicit-Euler dual-time step operator
$G_{\mathrm{dual}}(u, u^{(1)}, u^{(2)}, \sigma) =
u - \Delta\tau (I + \Delta\tau P)^{-1} R^*(u; u^{(1)}, u^{(2)}, \sigma)$. -/
noncomputable def dualTimeLinearizedMap {State Param : Type*}
    [NormedAddCommGroup State] [NormedSpace ℝ State]
    (R : State → Param → State) (dt dtau : ℝ) (P : State →L[ℝ] State)
    (u uPrev1 uPrev2 : State) (σ : Param) : State :=
  u - dtau • Ring.inverse (ContinuousLinearMap.id ℝ State + dtau • P)
    (bdf2Residual R dt u uPrev1 uPrev2 σ)

/-- When $I + \Delta\tau P$ is invertible, `dualTimeLinearizedMap` satisfies
$(u_{\mathrm{new}} - u) + \Delta\tau (R^*(u) + P(u_{\mathrm{new}} - u)) = 0$. -/
theorem dualTimeLinearizedMap_eq {State Param : Type*}
    [NormedAddCommGroup State] [NormedSpace ℝ State]
    (R : State → Param → State) (dt dtau : ℝ) (P : State →L[ℝ] State)
    (hInv : IsUnit (ContinuousLinearMap.id ℝ State + dtau • P))
    (u uPrev1 uPrev2 : State) (σ : Param) :
    let uNew := dualTimeLinearizedMap R dt dtau P u uPrev1 uPrev2 σ
    (uNew - u) + dtau • (bdf2Residual R dt u uPrev1 uPrev2 σ + P (uNew - u)) = 0 := by
  intro uNew; let A := ContinuousLinearMap.id ℝ State + dtau • P
  let r := bdf2Residual R dt u uPrev1 uPrev2 σ
  have hAB : A (Ring.inverse A r) = r := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (Ring.mul_inverse_cancel A hInv) r
  rw [show uNew - u = - (dtau • Ring.inverse A r) by simp [uNew, dualTimeLinearizedMap, A, r]]
  calc - (dtau • Ring.inverse A r) + dtau • (r + P (- (dtau • Ring.inverse A r)))
      = dtau • (r - (Ring.inverse A r + dtau • P (Ring.inverse A r))) := by
          rw [map_neg, map_smul]; module
    _ = dtau • (r - A (Ring.inverse A r)) := by simp [A]
    _ = 0 := by rw [hAB, sub_self, smul_zero]

/-- When $\Delta\tau \ne 0$ and $I + \Delta\tau P$ is invertible, fixed points of
`dualTimeLinearizedMap` coincide with zeros of `bdf2Residual`. -/
theorem dualTimeLinearizedMap_fixedPoint_iff {State Param : Type*}
    [NormedAddCommGroup State] [NormedSpace ℝ State]
    (R : State → Param → State) (dt : ℝ) {dtau : ℝ} (hdtau : dtau ≠ 0)
    (P : State →L[ℝ] State) (hInv : IsUnit (ContinuousLinearMap.id ℝ State + dtau • P))
    (u uPrev1 uPrev2 : State) (σ : Param) :
    dualTimeLinearizedMap R dt dtau P u uPrev1 uPrev2 σ = u ↔
      bdf2Residual R dt u uPrev1 uPrev2 σ = 0 := by
  let A := ContinuousLinearMap.id ℝ State + dtau • P
  simp only [dualTimeLinearizedMap, sub_eq_self, smul_eq_zero, hdtau, false_or]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel A hInv)
    (bdf2Residual R dt u uPrev1 uPrev2 σ)
  simp only [mul_apply_eq_comp, one_apply_eq_self, A, h, map_zero] at hmul; exact hmul.symm

/-- Pseudo-time fixed-point iteration $u^n_{p+1} = G^n(u^n_p, u^{n-1}, u^{n-2}, \sigma)$. -/
def pseudoTimeIterate {State Param : Type*} (G : State → State → State → Param → State)
    (uPrev1 uPrev2 : State) (σ : Param) (u0 : State) (p : ℕ) : State :=
  (fun u ↦ G u uPrev1 uPrev2 σ)^[p] u0

@[simp, grind =] theorem pseudoTimeIterate_zero {State Param : Type*}
    (G : State → State → State → Param → State) (uPrev1 uPrev2 : State) (σ : Param) (u0 : State) :
    pseudoTimeIterate G uPrev1 uPrev2 σ u0 0 = u0 := rfl

@[simp, grind =] theorem pseudoTimeIterate_succ {State Param : Type*}
    (G : State → State → State → Param → State) (uPrev1 uPrev2 : State) (σ : Param) (u0 : State)
    (p : ℕ) : pseudoTimeIterate G uPrev1 uPrev2 σ u0 (p + 1) =
      G (pseudoTimeIterate G uPrev1 uPrev2 σ u0 p) uPrev1 uPrev2 σ :=
  Function.iterate_succ_apply' (fun u ↦ G u uPrev1 uPrev2 σ) p u0

/-- If $u \mapsto G(u, u^{(1)}, u^{(2)}, \sigma)$ is $K$-Lipschitz with $K < 1$, then it is
`ContractingWith K`. -/
theorem contractingWith_pseudoTime {State Param : Type*}
    [NormedAddCommGroup State]
    (G : State → State → State → Param → State) (uPrev1 uPrev2 : State) (σ : Param) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun u ↦ G u uPrev1 uPrev2 σ)) (hK : K < 1) :
    ContractingWith K (fun u ↦ G u uPrev1 uPrev2 σ) := ⟨hK, hLip⟩

/-- Banach fixed-point convergence of `pseudoTimeIterate` with geometric rate $K^p$. -/
theorem tendsto_pseudoTimeIterate {State Param : Type*}
    [NormedAddCommGroup State] [CompleteSpace State]
    (G : State → State → State → Param → State) (uPrev1 uPrev2 : State) (σ : Param) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun u ↦ G u uPrev1 uPrev2 σ)) (hK : K < 1) (u0 : State) :
    ∃! uStar : State, G uStar uPrev1 uPrev2 σ = uStar ∧
      Tendsto (pseudoTimeIterate G uPrev1 uPrev2 σ u0) atTop (𝓝 uStar) ∧
      ∀ p : ℕ, ‖pseudoTimeIterate G uPrev1 uPrev2 σ u0 p - uStar‖ ≤
        ‖u0 - G u0 uPrev1 uPrev2 σ‖ * (K : ℝ) ^ p / (1 - (K : ℝ)) := by
  have hc := contractingWith_pseudoTime G uPrev1 uPrev2 σ hLip hK
  let uStar := hc.fixedPoint (fun u ↦ G u uPrev1 uPrev2 σ)
  refine ⟨uStar, ⟨hc.fixedPoint_isFixedPt, hc.tendsto_iterate_fixedPoint u0, fun p ↦ ?_⟩,
    fun y ⟨hy, _⟩ ↦ hc.fixedPoint_unique hy⟩
  simpa [pseudoTimeIterate, dist_eq_norm] using hc.apriori_dist_iterate_fixedPoint_le u0 p

end BDF2AndPseudoTime

/-! ### 2. Windowed Objective, Discrete Lagrangian, and KKT Adjoint Equivalence -/

section WindowedObjectiveDefs

/-- Window seeding weight
$\omega_n = \mathbf{1}_{\{n \ge n_{\mathrm{tr}}\}} \frac{1}{N - n_{\mathrm{tr}}}
w\!\left(\frac{n - n_{\mathrm{tr}}}{N - n_{\mathrm{tr}}}\right)$. -/
noncomputable def seedingWeight (w : ℝ → ℝ) (nTr N n : ℕ) : ℝ :=
  if nTr ≤ n then (1 / ((N : ℝ) - (nTr : ℝ))) * w (((n : ℝ) - (nTr : ℝ)) / ((N : ℝ) - (nTr : ℝ)))
  else 0

@[simp, grind =] theorem seedingWeight_of_le (w : ℝ → ℝ) {nTr N n : ℕ} (hn : nTr ≤ n) :
    seedingWeight w nTr N n =
      (1 / ((N : ℝ) - (nTr : ℝ))) * w (((n : ℝ) - (nTr : ℝ)) / ((N : ℝ) - (nTr : ℝ))) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hn)

@[simp, grind =] theorem seedingWeight_of_lt (w : ℝ → ℝ) {nTr N n : ℕ} (hn : n < nTr) :
    seedingWeight w nTr N n = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hn.not_ge h)

@[simp, grind =] theorem seedingWeight_zero_of_one_le (w : ℝ → ℝ) {nTr : ℕ} (hnTr : 1 ≤ nTr)
    (N : ℕ) : seedingWeight w nTr N 0 = 0 := seedingWeight_of_lt w hnTr

/-- Discrete midpoint-rule windowed objective $J_w$. -/
noncomputable def discreteWindowedObjective {State Param : Type*}
    (w : ℝ → ℝ) (J : State → Param → ℝ) (nTr N : ℕ) (U : ℕ → State) (σ : Param) : ℝ :=
  ∑ n ∈ Finset.Icc nTr N, seedingWeight w nTr N n * J (U n) σ

/-- Explicit midpoint-rule sum formula for `discreteWindowedObjective`. -/
theorem discreteWindowedObjective_eq_sum {State Param : Type*}
    (w : ℝ → ℝ) (J : State → Param → ℝ) (nTr N : ℕ) (U : ℕ → State) (σ : Param) :
    discreteWindowedObjective w J nTr N U σ = ∑ n ∈ Finset.Icc nTr N,
      (1 / ((N : ℝ) - (nTr : ℝ))) * w (((n : ℝ) - (nTr : ℝ)) / ((N : ℝ) - (nTr : ℝ))) *
        J (U n) σ :=
  Finset.sum_congr rfl fun _ hn ↦ by rw [seedingWeight_of_le w (Finset.mem_Icc.mp hn).1]

private lemma discreteWindowedObjective_eq_sum_Icc_of_le {State Param : Type*}
    (w : ℝ → ℝ) (J : State → Param → ℝ) (a nTr : ℕ) (ha : a ≤ nTr) (N : ℕ)
    (U : ℕ → State) (σ : Param) :
    discreteWindowedObjective w J nTr N U σ =
      ∑ n ∈ Finset.Icc a N, seedingWeight w nTr N n * J (U n) σ := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left ha) fun n hn1 hn2 ↦ ?_
  rw [Finset.mem_Icc] at hn1 hn2
  rw [seedingWeight_of_lt w (lt_of_not_ge fun hle ↦ hn2 ⟨hle, hn1.2⟩), zero_mul]

/-- For $n_{\mathrm{tr}} \ge 1$, `discreteWindowedObjective` equals the sum over
$n \in \{1, \dots, N\}$. -/
theorem discreteWindowedObjective_eq_sum_Icc_one {State Param : Type*}
    (w : ℝ → ℝ) (J : State → Param → ℝ) {nTr : ℕ} (hnTr : 1 ≤ nTr) (N : ℕ)
    (U : ℕ → State) (σ : Param) :
    discreteWindowedObjective w J nTr N U σ =
      ∑ n ∈ Finset.Icc 1 N, seedingWeight w nTr N n * J (U n) σ :=
  discreteWindowedObjective_eq_sum_Icc_of_le w J 1 nTr hnTr N U σ

/-- `discreteWindowedObjective` equals the `seedingWeight`-weighted sum over
$n \in \{0, \dots, N\}$. -/
theorem discreteWindowedObjective_eq_sum_Icc_zero {State Param : Type*}
    (w : ℝ → ℝ) (J : State → Param → ℝ) (nTr N : ℕ) (U : ℕ → State) (σ : Param) :
    discreteWindowedObjective w J nTr N U σ =
      ∑ n ∈ Finset.Icc 0 N, seedingWeight w nTr N n * J (U n) σ :=
  discreteWindowedObjective_eq_sum_Icc_of_le w J 0 nTr (Nat.zero_le nTr) N U σ

end WindowedObjectiveDefs

section GradientHelpers

private lemma hasGradientAt_inner_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : E → F} {g' : E →L[ℝ] F} {x : E} (y : F) (hg : HasFDerivAt g g' x) :
    HasGradientAt (fun u ↦ inner ℝ y (g u)) (g'.adjoint y) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_apply_eq_toDualMap_apply]
  exact ((innerSL ℝ y).hasFDerivAt.comp x hg).congr_fderiv
    (ContinuousLinearMap.innerSL_apply_comp y g')

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun u ↦ f u - g u) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_const_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun u ↦ c * f u) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_smul c

private lemma hasGradientAt_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x := by
  have h : HasFDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, toDual ℝ E (f' i)) x :=
    (HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (Finset.sum_apply u s f).symm)
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]; exact h

end GradientHelpers

section DiscreteLagrangianAndKKT

variable {State Param : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
  [CompleteSpace State]

omit [CompleteSpace State] in
/-- Discrete Lagrangian of the windowed optimal control problem:
$L(U, \overline{U}, \sigma) = J_w(U, \sigma) -
\sum_{n=0}^N \langle \overline{U}^n, U^n - G^n(U^n, U^{n-1}, U^{n-2}, \sigma) \rangle$. -/
noncomputable def discreteLagrangian (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param) : ℝ :=
  discreteWindowedObjective w J nTr N U σ -
    ∑ n ∈ Finset.Icc 0 N, inner ℝ (Ubar n) (U n - G n (U n) (U (n - 1)) (U (n - 2)) σ)

/-- Right-hand side of the discrete adjoint equation at physical time step $n$. -/
noncomputable def discreteAdjointRHS (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U : ℕ → State) (σ : Param) (n : ℕ)
    (uBarCurr uBarNext1 uBarNext2 : State) : State :=
  (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint uBarCurr +
    (fderiv ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n)).adjoint uBarNext1 +
    (fderiv ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n)).adjoint uBarNext2 +
    seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n)

/-- Predicate expressing that $\overline{U}$ solves the backward discrete adjoint system on
$n \in \{1, \dots, N\}$. -/
def IsDiscreteAdjointSolution (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param) : Prop :=
  ∀ n ∈ Finset.Icc 1 N,
    Ubar n = discreteAdjointRHS w J G nTr N U σ n (Ubar n) (Ubar (n + 1)) (Ubar (n + 2))

private lemma hasGradientAt_objective_update (w : ℝ → ℝ) (J : State → Param → ℝ)
    (nTr N : ℕ) (U : ℕ → State) (σ : Param) {n : ℕ} (hn : n ≤ N)
    (hJ : DifferentiableAt ℝ (fun u ↦ J u σ) (U n)) :
    HasGradientAt (fun u ↦ discreteWindowedObjective w J nTr N (Function.update U n u) σ)
      (seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n)) (U n) := by
  have hterm : ∀ k ∈ Finset.Icc nTr N,
      HasGradientAt (fun u ↦ seedingWeight w nTr N k * J (Function.update U n u k) σ)
        (if k = n then seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n) else 0)
        (U n) := fun k _ ↦ by
    by_cases hk : k = n
    · subst hk; simpa using hasGradientAt_const_smul (seedingWeight w nTr N k) hJ.hasGradientAt
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk]; exact hasGradientAt_const _ _
  have hsum := hasGradientAt_sum (Finset.Icc nTr N) hterm
  have hsumEq : (∑ k ∈ Finset.Icc nTr N,
      if k = n then seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n) else 0) =
      seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n) := by
    rw [Finset.sum_ite_eq']; split_ifs with hmem
    · rfl
    · rw [seedingWeight_of_lt w (lt_of_not_ge fun hle ↦ hmem (Finset.mem_Icc.mpr ⟨hle, hn⟩)),
        zero_smul]
  rwa [hsumEq] at hsum

private lemma hasGradientAt_constraint_term (G : ℕ → State → State → State → Param → State)
    (N : ℕ) (U Ubar : ℕ → State) (σ : Param) {n : ℕ} (hn1 : 1 ≤ n)
    (hG0 : DifferentiableAt ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n))
    (hG1 : n + 1 ≤ N → DifferentiableAt ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n))
    (hG2 : n + 2 ≤ N → DifferentiableAt ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n))
    {k : ℕ} (hk : k ∈ Finset.Icc 0 N) :
    HasGradientAt
      (fun u ↦ inner ℝ (Ubar k) (Function.update U n u k -
        G k (Function.update U n u k) (Function.update U n u (k - 1))
          (Function.update U n u (k - 2)) σ))
      (if k = n then
        Ubar n - (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint (Ubar n)
      else if k = n + 1 then
        - (fderiv ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n)).adjoint (Ubar (n + 1))
      else if k = n + 2 then
        - (fderiv ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n)).adjoint (Ubar (n + 2))
      else 0) (U n) := by
  have hkLe : k ≤ N := (Finset.mem_Icc.mp hk).2
  by_cases hk0 : k = n
  · subst hk0
    simpa [ContinuousLinearMap.adjoint_id, Function.update_of_ne (by omega : k - 1 ≠ k),
      Function.update_of_ne (by omega : k - 2 ≠ k)] using
      hasGradientAt_inner_comp (Ubar k) ((hasFDerivAt_id (U k)).sub hG0.hasFDerivAt)
  · by_cases hk1 : k = n + 1
    · subst hk1
      simpa [hk0, Function.update_of_ne (by omega : n + 1 ≠ n), show (n + 1) - 1 = n by omega,
        show (n + 1) - 2 = n - 1 by omega, Function.update_of_ne (by omega : n - 1 ≠ n)] using
        hasGradientAt_inner_comp (Ubar (n + 1))
          (((hasFDerivAt_const (U (n + 1)) (U n)).sub (hG1 hkLe).hasFDerivAt).congr_fderiv
            (zero_sub _))
    · by_cases hk2 : k = n + 2
      · subst hk2
        simpa [hk0, hk1, Function.update_of_ne (by omega : n + 2 ≠ n),
          show (n + 2) - 1 = n + 1 by omega, Function.update_of_ne (by omega : n + 1 ≠ n),
          show (n + 2) - 2 = n by omega] using
          hasGradientAt_inner_comp (Ubar (n + 2))
            (((hasFDerivAt_const (U (n + 2)) (U n)).sub (hG2 hkLe).hasFDerivAt).congr_fderiv
              (zero_sub _))
      · simp only [hk0, hk1, hk2, ↓reduceIte, Function.update_of_ne hk0,
          Function.update_of_ne (by omega : k - 1 ≠ n),
          Function.update_of_ne (by omega : k - 2 ≠ n)]
        exact hasGradientAt_const _ _

private lemma sum_Icc_zero_ite {M : Type*} [AddCommMonoid M] (N m : ℕ) (v : M)
    (hv : ¬ m ≤ N → v = 0) : (∑ k ∈ Finset.Icc 0 N, if k = m then v else 0) = v := by
  rw [Finset.sum_ite_eq']; by_cases hm : m ≤ N
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩))
  · rw [hv hm]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hm (Finset.mem_Icc.mp h).2)

/-- Exact partial gradient of `discreteLagrangian` with respect to $U^n$ ($1 \le n \le N$) under
terminal adjoint conditions $\overline{U}^{N+1} = \overline{U}^{N+2} = 0$. -/
theorem gradient_discreteLagrangian_state (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param) {n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hJ : DifferentiableAt ℝ (fun u ↦ J u σ) (U n))
    (hG0 : DifferentiableAt ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n))
    (hG1 : n + 1 ≤ N → DifferentiableAt ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n))
    (hG2 : n + 2 ≤ N → DifferentiableAt ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n))
    (hN1 : Ubar (N + 1) = 0) (hN2 : Ubar (N + 2) = 0) :
    gradient (fun u ↦ discreteLagrangian w J G nTr N (Function.update U n u) Ubar σ) (U n) =
      discreteAdjointRHS w J G nTr N U σ n (Ubar n) (Ubar (n + 1)) (Ubar (n + 2)) - Ubar n := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hObj := hasGradientAt_objective_update w J nTr N U σ hnN hJ
  have hCon := hasGradientAt_sum (Finset.Icc 0 N) fun k hk ↦
    hasGradientAt_constraint_term G N U Ubar σ hn1 hG0 hG1 hG2 hk
  set t0 := Ubar n - (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint (Ubar n)
  set t1 :=
    - (fderiv ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n)).adjoint (Ubar (n + 1))
  set t2 :=
    - (fderiv ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n)).adjoint (Ubar (n + 2))
  have hSumCon : (∑ k ∈ Finset.Icc 0 N,
      if k = n then t0 else if k = n + 1 then t1 else if k = n + 2 then t2 else 0) =
      t0 + t1 + t2 := by
    have hsplit : ∀ k : ℕ,
        (if k = n then t0 else if k = n + 1 then t1 else if k = n + 2 then t2 else 0) =
          (if k = n then t0 else 0) + (if k = n + 1 then t1 else 0) +
            (if k = n + 2 then t2 else 0) := fun k ↦ by
      by_cases h0 : k = n; · simp [h0]
      · by_cases h1 : k = n + 1; · simp [h1]
        · by_cases h2 : k = n + 2 <;> simp [h0, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_Icc_zero_ite N n t0 (fun h ↦ False.elim (h hnN)),
      sum_Icc_zero_ite N (n + 1) t1 (fun _ ↦ by simp [t1, (by omega : n = N), hN1]),
      sum_Icc_zero_ite N (n + 2) t2 (fun _ ↦ by
        rcases (by omega : n + 2 = N + 1 ∨ n + 2 = N + 2) with h | h <;> simp [t2, h, hN1, hN2])]
  rw [hSumCon] at hCon; have hLag := (hasGradientAt_sub hObj hCon).gradient
  change gradient (fun u ↦ discreteLagrangian w J G nTr N (Function.update U n u) Ubar σ) (U n) =
    seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n) - (t0 + t1 + t2) at hLag
  rw [hLag, discreteAdjointRHS]; dsimp [t0, t1, t2]; abel

/-- Equivalence between KKT stationarity of `discreteLagrangian` with respect to $U^n$ for all
$n \in \{1, \dots, N\}$ and `IsDiscreteAdjointSolution`. -/
theorem kktStationary_iff_isDiscreteAdjointSolution (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param)
    (hJ : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fun u ↦ J u σ) (U n))
    (hG0 : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n))
    (hG1 : ∀ n ∈ Finset.Icc 1 N, n + 1 ≤ N →
      DifferentiableAt ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n))
    (hG2 : ∀ n ∈ Finset.Icc 1 N, n + 2 ≤ N →
      DifferentiableAt ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n))
    (hN1 : Ubar (N + 1) = 0) (hN2 : Ubar (N + 2) = 0) :
    (∀ n ∈ Finset.Icc 1 N,
      gradient (fun u ↦ discreteLagrangian w J G nTr N (Function.update U n u) Ubar σ)
        (U n) = 0) ↔
      IsDiscreteAdjointSolution w J G nTr N U Ubar σ := by
  refine forall₂_congr fun n hn ↦ ?_
  rw [gradient_discreteLagrangian_state w J G nTr N U Ubar σ hn
    (hJ n hn) (hG0 n hn) (hG1 n hn) (hG2 n hn) hN1 hN2, sub_eq_zero, eq_comm]

end DiscreteLagrangianAndKKT

/-! ### 3. Adjoint Fixed-Point Operator and Backward Contraction -/

section AdjointContraction

variable {State Param : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
  [CompleteSpace State]

/-- Adjoint pseudo-time fixed-point step $H_U^n(\overline{U}_p^n, \overline{U}^{n+1},
\overline{U}^{n+2}, \sigma)$. -/
noncomputable def adjointFixedPointStep (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarCurr uBarNext1 uBarNext2 : State) (σ : Param) : State :=
  discreteAdjointRHS w J G nTr N U σ n uBarCurr uBarNext1 uBarNext2

/-- Adjoint pseudo-time fixed-point iteration
$\overline{U}_{p+1}^n = H_U^n(\overline{U}_p^n, \overline{U}^{n+1}, \overline{U}^{n+2}, \sigma)$. -/
noncomputable def adjointFixedPointIterate (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarNext1 uBarNext2 : State) (σ : Param) (uBar0 : State) (p : ℕ) : State :=
  (fun v ↦ adjointFixedPointStep w J G nTr N U n v uBarNext1 uBarNext2 σ)^[p] uBar0

@[simp, grind =] theorem adjointFixedPointIterate_zero (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarNext1 uBarNext2 : State) (σ : Param) (uBar0 : State) :
    adjointFixedPointIterate w J G nTr N U n uBarNext1 uBarNext2 σ uBar0 0 = uBar0 := rfl

@[simp, grind =] theorem adjointFixedPointIterate_succ (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarNext1 uBarNext2 : State) (σ : Param) (uBar0 : State) (p : ℕ) :
    adjointFixedPointIterate w J G nTr N U n uBarNext1 uBarNext2 σ uBar0 (p + 1) =
      adjointFixedPointStep w J G nTr N U n
        (adjointFixedPointIterate w J G nTr N U n uBarNext1 uBarNext2 σ uBar0 p)
        uBarNext1 uBarNext2 σ :=
  Function.iterate_succ_apply'
    (fun v ↦ adjointFixedPointStep w J G nTr N U n v uBarNext1 uBarNext2 σ) p uBar0

/-- Exact Fréchet derivative $\partial_{\overline{U}^n} H_U^n = (\partial_{U^n} G^n)^*$. -/
theorem fderiv_adjointFixedPointStep (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (v uBarNext1 uBarNext2 : State) (σ : Param) :
    fderiv ℝ (fun uBar ↦ adjointFixedPointStep w J G nTr N U n uBar uBarNext1 uBarNext2 σ) v =
      (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint := by
  let A := (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint
  let b := (fderiv ℝ (fun u ↦ G (n + 1) (U (n + 1)) u (U (n - 1)) σ) (U n)).adjoint uBarNext1 +
    (fderiv ℝ (fun u ↦ G (n + 2) (U (n + 2)) (U (n + 1)) u σ) (U n)).adjoint uBarNext2 +
    seedingWeight w nTr N n • gradient (fun u ↦ J u σ) (U n)
  have h1 : HasFDerivAt (fun uBar ↦ A uBar + b) (A + 0) v :=
    A.hasFDerivAt.add (hasFDerivAt_const b v)
  rw [show (fun uBar ↦ A uBar + b) =
      fun uBar ↦ adjointFixedPointStep w J G nTr N U n uBar uBarNext1 uBarNext2 σ from
    funext fun _ ↦ by simp [adjointFixedPointStep, discreteAdjointRHS, A, b, add_assoc],
    add_zero] at h1
  exact h1.fderiv

/-- Operator-norm equality $\|(\partial_{U^n} G^n)^*\| = \|\partial_{U^n} G^n\|$. -/
theorem opNorm_adjoint_step_eq (G : ℕ → State → State → State → Param → State)
    (U : ℕ → State) (σ : Param) (n : ℕ) :
    ‖(fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint‖ =
      ‖fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)‖ :=
  ContinuousLinearMap.adjoint.norm_map _

/-- Operator-norm equality $\|\partial_{\overline{U}^n} H_U^n\| = \|\partial_{U^n} G^n\|$. -/
theorem opNorm_fderiv_adjointFixedPointStep_eq (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (v uBarNext1 uBarNext2 : State) (σ : Param) :
    ‖fderiv ℝ (fun uBar ↦ adjointFixedPointStep w J G nTr N U n uBar uBarNext1 uBarNext2 σ) v‖ =
      ‖fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)‖ := by
  rw [fderiv_adjointFixedPointStep, opNorm_adjoint_step_eq]

private theorem norm_fderiv_le_of_lipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {q : ℝ≥0} (hf : LipschitzWith q f) (x : E) : ‖fderiv ℝ f x‖ ≤ (q : ℝ) := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ q.coe_nonneg fun v ↦ ?_
    let c : ℕ → ℝ := fun k ↦ (k : ℝ) + 1; let d : ℕ → E := fun k ↦ ((k : ℝ) + 1)⁻¹ • v
    have hc_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ by positivity
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      simpa [d] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul_const v
    have hcd_lim : Tendsto (fun k ↦ c k • d k) atTop (𝓝 v) := by
      rw [show (fun k : ℕ ↦ c k • d k) = fun _ ↦ v from
        funext fun k ↦ by simp [c, d, smul_smul, mul_inv_cancel₀ (hc_pos k).ne']]
      exact tendsto_const_nhds
    refine le_of_tendsto (hdiff.hasFDerivAt.hasFDerivWithinAt.lim hd_lim
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hcd_lim).norm
      (Eventually.of_forall fun k ↦ ?_)
    have hk := (hc_pos k).le; rw [norm_smul, Real.norm_of_nonneg hk, ← dist_eq_norm]
    calc ((k : ℝ) + 1) * dist (f (x + d k)) (f x)
        ≤ ((k : ℝ) + 1) * ((q : ℝ) * dist (x + d k) x) :=
          mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) hk
      _ = (q : ℝ) * ‖v‖ := by
          simp [d, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk)]; field_simp
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]; exact q.coe_nonneg

/-- Whenever $u \mapsto G^n(u, U^{n-1}, U^{n-2}, \sigma)$ is $q$-Lipschitz ($q < 1$),
`adjointFixedPointStep` is `ContractingWith q`. -/
theorem contractingWith_adjointFixedPointStep (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarNext1 uBarNext2 : State) (σ : Param) {q : ℝ≥0}
    (hLip : LipschitzWith q (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ)) (hq : q < 1) :
    ContractingWith q
      (fun v ↦ adjointFixedPointStep w J G nTr N U n v uBarNext1 uBarNext2 σ) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  let A := (fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)).adjoint
  have hsub : adjointFixedPointStep w J G nTr N U n v₁ uBarNext1 uBarNext2 σ -
      adjointFixedPointStep w J G nTr N U n v₂ uBarNext1 uBarNext2 σ = A (v₁ - v₂) := by
    simp only [adjointFixedPointStep, discreteAdjointRHS, map_sub, A]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub]
  calc ‖A (v₁ - v₂)‖ ≤ ‖A‖ * ‖v₁ - v₂‖ := A.le_opNorm (v₁ - v₂)
    _ = ‖fderiv ℝ (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ) (U n)‖ * ‖v₁ - v₂‖ := by
        rw [opNorm_adjoint_step_eq]
    _ ≤ (q : ℝ) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith hLip (U n)) (norm_nonneg _)

/-- Geometric convergence of `adjointFixedPointIterate` with rate $q^p$. -/
theorem tendsto_adjointFixedPointIterate (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (n : ℕ)
    (uBarNext1 uBarNext2 : State) (σ : Param) {q : ℝ≥0}
    (hLip : LipschitzWith q (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ)) (hq : q < 1)
    (uBar0 : State) :
    ∃! uBarStar : State,
      uBarStar = discreteAdjointRHS w J G nTr N U σ n uBarStar uBarNext1 uBarNext2 ∧
      Tendsto (adjointFixedPointIterate w J G nTr N U n uBarNext1 uBarNext2 σ uBar0)
        atTop (𝓝 uBarStar) ∧
      ∀ p : ℕ,
        ‖adjointFixedPointIterate w J G nTr N U n uBarNext1 uBarNext2 σ uBar0 p - uBarStar‖ ≤
          ‖uBar0 - discreteAdjointRHS w J G nTr N U σ n uBar0 uBarNext1 uBarNext2‖ *
            (q : ℝ) ^ p / (1 - (q : ℝ)) := by
  have hc := contractingWith_adjointFixedPointStep w J G nTr N U n uBarNext1 uBarNext2 σ hLip hq
  let uBarStar := hc.fixedPoint
    (fun v ↦ adjointFixedPointStep w J G nTr N U n v uBarNext1 uBarNext2 σ)
  refine ⟨uBarStar, ⟨hc.fixedPoint_isFixedPt.symm, hc.tendsto_iterate_fixedPoint uBar0, fun p ↦ ?_⟩,
    fun y ⟨hy, _⟩ ↦ hc.fixedPoint_unique hy.symm⟩
  simpa [adjointFixedPointIterate, adjointFixedPointStep, dist_eq_norm, uBarStar] using
    hc.apriori_dist_iterate_fixedPoint_le uBar0 p

private noncomputable def backwardAdjointSeq (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (σ : Param)
    (q : ℕ → ℝ≥0)
    (hLip : ∀ n ∈ Finset.Icc 1 N, LipschitzWith (q n) (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ))
    (hq : ∀ n ∈ Finset.Icc 1 N, q n < 1) : ℕ → State
  | n =>
    if hn : 1 ≤ n ∧ n ≤ N then
      let u1 := backwardAdjointSeq w J G nTr N U σ q hLip hq (n + 1)
      let u2 := backwardAdjointSeq w J G nTr N U σ q hLip hq (n + 2)
      let hnMem := Finset.mem_Icc.mpr hn
      (contractingWith_adjointFixedPointStep w J G nTr N U n u1 u2 σ
        (hLip n hnMem) (hq n hnMem)).fixedPoint
        (fun v ↦ adjointFixedPointStep w J G nTr N U n v u1 u2 σ)
    else 0
termination_by n => N + 1 - n
decreasing_by all_goals omega

/-- Global backward-in-time existence and uniqueness of `IsDiscreteAdjointSolution` with
$\overline{U}^0 = 0$ and $\overline{U}^m = 0$ for all $m > N$. -/
theorem exists_unique_isDiscreteAdjointSolution (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State) (nTr N : ℕ) (U : ℕ → State) (σ : Param)
    (q : ℕ → ℝ≥0)
    (hLip : ∀ n ∈ Finset.Icc 1 N, LipschitzWith (q n) (fun u ↦ G n u (U (n - 1)) (U (n - 2)) σ))
    (hq : ∀ n ∈ Finset.Icc 1 N, q n < 1) :
    ∃! Ubar : ℕ → State,
      IsDiscreteAdjointSolution w J G nTr N U Ubar σ ∧
      Ubar 0 = 0 ∧ ∀ m : ℕ, N < m → Ubar m = 0 := by
  let Ubar := backwardAdjointSeq w J G nTr N U σ q hLip hq
  have hSol : IsDiscreteAdjointSolution w J G nTr N U Ubar σ := fun n hn ↦ by
    have hEq : Ubar n =
        (contractingWith_adjointFixedPointStep w J G nTr N U n (Ubar (n + 1)) (Ubar (n + 2)) σ
          (hLip n hn) (hq n hn)).fixedPoint
          (fun v ↦ adjointFixedPointStep w J G nTr N U n v (Ubar (n + 1)) (Ubar (n + 2)) σ) := by
      dsimp [Ubar]
      rw [backwardAdjointSeq, dite_eq_left_of_eq_true (eq_true (Finset.mem_Icc.mp hn))]
    rw [hEq]
    exact (contractingWith_adjointFixedPointStep w J G nTr N U n (Ubar (n + 1)) (Ubar (n + 2)) σ
      (hLip n hn) (hq n hn)).fixedPoint_isFixedPt.symm
  have hZero : Ubar 0 = 0 := by
    dsimp [Ubar]; rw [backwardAdjointSeq, dite_eq_right_of_eq_false (eq_false (by omega))]
  have hTop : ∀ m : ℕ, N < m → Ubar m = 0 := fun m hm ↦ by
    dsimp [Ubar]; rw [backwardAdjointSeq, dite_eq_right_of_eq_false (eq_false (by omega))]
  refine ⟨Ubar, ⟨hSol, hZero, hTop⟩, fun V ⟨hVSol, hVZero, hVTop⟩ ↦ ?_⟩; ext n
  have hBack : ∀ k n : ℕ, N + 1 - n ≤ k → V n = Ubar n := fun k ↦ by
    induction k with
    | zero => intro n _; rw [hVTop n (by omega), hTop n (by omega)]
    | succ k ih =>
      intro n hk; by_cases hn0 : n = 0
      · subst hn0; rw [hVZero, hZero]
      · by_cases hnGt : N < n
        · rw [hVTop n hnGt, hTop n hnGt]
        · have hnMem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact (contractingWith_adjointFixedPointStep w J G nTr N U n
            (Ubar (n + 1)) (Ubar (n + 2)) σ (hLip n hnMem) (hq n hnMem)).fixedPoint_unique'
            (by rw [← ih (n + 1) (by omega), ← ih (n + 2) (by omega)]; exact (hVSol n hnMem).symm)
            (hSol n hnMem).symm
  exact hBack (N + 1 - n) n le_rfl

end AdjointContraction

/-! ### 4. Total Design Gradient and Elimination of State Sensitivities -/

section ChainRuleHelpers

private lemma fderiv_comp_four {State Param : Type*}
    [NormedAddCommGroup State] [NormedSpace ℝ State]
    [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    (F : State → State → State → Param → State) (u₀ u₁ u₂ : Param → State) (σ : Param)
    (hF : DifferentiableAt ℝ
      (fun x : State × State × State × Param ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (u₀ σ, u₁ σ, u₂ σ, σ))
    (hu₀ : DifferentiableAt ℝ u₀ σ) (hu₁ : DifferentiableAt ℝ u₁ σ)
    (hu₂ : DifferentiableAt ℝ u₂ σ) :
    fderiv ℝ (fun p ↦ F (u₀ p) (u₁ p) (u₂ p) p) σ =
      (fderiv ℝ (fun x ↦ F x (u₁ σ) (u₂ σ) σ) (u₀ σ)).comp (fderiv ℝ u₀ σ) +
        (fderiv ℝ (fun x ↦ F (u₀ σ) x (u₂ σ) σ) (u₁ σ)).comp (fderiv ℝ u₁ σ) +
        (fderiv ℝ (fun x ↦ F (u₀ σ) (u₁ σ) x σ) (u₂ σ)).comp (fderiv ℝ u₂ σ) +
        fderiv ℝ (fun p ↦ F (u₀ σ) (u₁ σ) (u₂ σ) p) σ := by
  let G4 : State × State × State × Param → State := fun x ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2
  let I := ContinuousLinearMap.id ℝ State
  have h0 := HasFDerivAt.comp (f := fun p ↦ (u₀ p, u₁ p, u₂ p, p)) (g := G4) σ hF.hasFDerivAt
    (hu₀.hasFDerivAt.prodMk (hu₁.hasFDerivAt.prodMk (hu₂.hasFDerivAt.prodMk (hasFDerivAt_id σ))))
  have h1 := HasFDerivAt.comp (f := fun x : State ↦ (x, u₁ σ, u₂ σ, σ)) (g := G4) (u₀ σ)
    hF.hasFDerivAt ((hasFDerivAt_id (u₀ σ)).prodMk (hasFDerivAt_const _ (u₀ σ)))
  have h2 := HasFDerivAt.comp (f := fun x : State ↦ (u₀ σ, x, u₂ σ, σ)) (g := G4) (u₁ σ)
    hF.hasFDerivAt ((hasFDerivAt_const (u₀ σ) (u₁ σ)).prodMk
      ((hasFDerivAt_id (u₁ σ)).prodMk (hasFDerivAt_const _ (u₁ σ))))
  have h3 := HasFDerivAt.comp (f := fun x : State ↦ (u₀ σ, u₁ σ, x, σ)) (g := G4) (u₂ σ)
    hF.hasFDerivAt ((hasFDerivAt_const (u₀ σ) (u₂ σ)).prodMk
      ((hasFDerivAt_const (u₁ σ) (u₂ σ)).prodMk
        ((hasFDerivAt_id (u₂ σ)).prodMk (hasFDerivAt_const σ (u₂ σ)))))
  have h4 := HasFDerivAt.comp (f := fun p : Param ↦ (u₀ σ, u₁ σ, u₂ σ, p)) (g := G4) σ
    hF.hasFDerivAt ((hasFDerivAt_const (u₀ σ) σ).prodMk ((hasFDerivAt_const (u₁ σ) σ).prodMk
      ((hasFDerivAt_const (u₂ σ) σ).prodMk (hasFDerivAt_id σ))))
  change fderiv ℝ (G4 ∘ fun p ↦ (u₀ p, u₁ p, u₂ p, p)) σ =
    (fderiv ℝ (G4 ∘ fun x : State ↦ (x, u₁ σ, u₂ σ, σ)) (u₀ σ)).comp (fderiv ℝ u₀ σ) +
      (fderiv ℝ (G4 ∘ fun x : State ↦ (u₀ σ, x, u₂ σ, σ)) (u₁ σ)).comp (fderiv ℝ u₁ σ) +
      (fderiv ℝ (G4 ∘ fun x : State ↦ (u₀ σ, u₁ σ, x, σ)) (u₂ σ)).comp (fderiv ℝ u₂ σ) +
      fderiv ℝ (G4 ∘ fun p : Param ↦ (u₀ σ, u₁ σ, u₂ σ, p)) σ
  rw [h0.fderiv, h1.fderiv, h2.fderiv, h3.fderiv, h4.fderiv]; ext v
  have hv : ((fderiv ℝ u₀ σ).prod
      ((fderiv ℝ u₁ σ).prod ((fderiv ℝ u₂ σ).prod (ContinuousLinearMap.id ℝ Param)))) v =
      (I.prod 0) (fderiv ℝ u₀ σ v) + ((0 : State →L[ℝ] State).prod (I.prod 0)) (fderiv ℝ u₁ σ v) +
        ((0 : State →L[ℝ] State).prod ((0 : State →L[ℝ] State).prod (I.prod 0)))
          (fderiv ℝ u₂ σ v) +
        ((0 : Param →L[ℝ] State).prod ((0 : Param →L[ℝ] State).prod
          ((0 : Param →L[ℝ] State).prod (ContinuousLinearMap.id ℝ Param)))) v := by
    ext <;> simp [I]
  simp only [ContinuousLinearMap.comp_apply, add_apply]; rw [hv, map_add, map_add, map_add]

private lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.range N, f (n + 1) := by
  have hMap : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hMap, Finset.sum_map]; rfl

private lemma sum_Icc_one_shift1 {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M)
    (hg1 : g 1 = 0) (hgN1 : g (N + 1) = 0) :
    (∑ n ∈ Finset.Icc 1 N, g (n + 1)) = ∑ n ∈ Finset.Icc 1 N, g n := by
  rw [sum_Icc_one_eq_range N (fun n ↦ g (n + 1)), sum_Icc_one_eq_range N g]
  have h1 := (Finset.sum_range_succ (fun n ↦ g (n + 1)) N).symm.trans
    (Finset.sum_range_succ' (fun n ↦ g (n + 1)) N)
  rw [hgN1, hg1, add_zero, add_zero] at h1; exact h1.symm

private lemma sum_Icc_one_shift2 {M : Type*} [AddCommMonoid M] (N : ℕ) (h : ℕ → M)
    (hh1 : h 1 = 0) (hh2 : h 2 = 0) (hhN1 : h (N + 1) = 0) (hhN2 : h (N + 2) = 0) :
    (∑ n ∈ Finset.Icc 1 N, h (n + 2)) = ∑ n ∈ Finset.Icc 1 N, h n :=
  (sum_Icc_one_shift1 N (fun k ↦ h (k + 1)) hh2 hhN2).trans (sum_Icc_one_shift1 N h hh1 hhN1)

end ChainRuleHelpers

section DesignSensitivity

variable {State Param : Type*}
  [NormedAddCommGroup State] [InnerProductSpace ℝ State] [CompleteSpace State]
  [NormedAddCommGroup Param] [InnerProductSpace ℝ Param] [CompleteSpace Param]

omit [NormedAddCommGroup State] [InnerProductSpace ℝ State] [CompleteSpace State] in
/-- Total design gradient
$\frac{\mathrm{d}}{\mathrm{d}\sigma} J_w([U^1, \dots, U^N](\sigma), \sigma)$. -/
noncomputable def totalDesignGradient (w : ℝ → ℝ) (J : State → Param → ℝ) (nTr N : ℕ)
    (U : ℕ → Param → State) (σ : Param) : Param :=
  gradient (fun p ↦ discreteWindowedObjective w J nTr N (fun n ↦ U n p) p) σ

omit [CompleteSpace State] in
/-- Partial design gradient $\nabla_\sigma L(U, \overline{U}, \sigma)$ of `discreteLagrangian`. -/
noncomputable def lagrangianDesignGradient (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param) : Param :=
  gradient (fun p ↦ discreteLagrangian w J G nTr N U Ubar p) σ

/-- Explicit design-equation formula for `lagrangianDesignGradient`:
$\nabla_\sigma L = \sum_{n=0}^N \left[ \omega_n \nabla_\sigma J(U^n, \sigma) +
(\partial_\sigma G^n)^* \overline{U}^n \right]$. -/
theorem lagrangianDesignGradient_eq (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U Ubar : ℕ → State) (σ : Param) (hnTr : 1 ≤ nTr) (hUbar0 : Ubar 0 = 0)
    (hJ : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fun p ↦ J (U n) p) σ)
    (hG : ∀ n ∈ Finset.Icc 1 N,
      DifferentiableAt ℝ (fun p ↦ G n (U n) (U (n - 1)) (U (n - 2)) p) σ) :
    lagrangianDesignGradient w J G nTr N U Ubar σ =
      ∑ n ∈ Finset.Icc 0 N,
        (seedingWeight w nTr N n • gradient (fun p ↦ J (U n) p) σ +
          (fderiv ℝ (fun p ↦ G n (U n) (U (n - 1)) (U (n - 2)) p) σ).adjoint (Ubar n)) := by
  have hObj : HasGradientAt (fun p ↦ discreteWindowedObjective w J nTr N U p)
      (∑ n ∈ Finset.Icc 0 N, seedingWeight w nTr N n • gradient (fun p ↦ J (U n) p) σ) σ := by
    rw [show (fun p ↦ discreteWindowedObjective w J nTr N U p) =
        fun p ↦ ∑ n ∈ Finset.Icc 0 N, seedingWeight w nTr N n * J (U n) p from
      funext fun p ↦ discreteWindowedObjective_eq_sum_Icc_zero w J nTr N U p]
    refine hasGradientAt_sum (Finset.Icc 0 N) fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [seedingWeight_zero_of_one_le w hnTr N, zero_mul, zero_smul]
      exact hasGradientAt_const _ _
    · exact hasGradientAt_const_smul _ (hJ n (Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hn0, (Finset.mem_Icc.mp hn).2⟩)).hasGradientAt
  have hCon : HasGradientAt
      (fun p ↦ ∑ n ∈ Finset.Icc 0 N, inner ℝ (Ubar n) (U n - G n (U n) (U (n - 1)) (U (n - 2)) p))
      (∑ n ∈ Finset.Icc 0 N,
        - (fderiv ℝ (fun p ↦ G n (U n) (U (n - 1)) (U (n - 2)) p) σ).adjoint (Ubar n)) σ := by
    refine hasGradientAt_sum (Finset.Icc 0 N) fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [hUbar0, inner_zero_left, map_zero, neg_zero]; exact hasGradientAt_const _ _
    · have hfd : HasFDerivAt (fun p ↦ U n - G n (U n) (U (n - 1)) (U (n - 2)) p)
          (- fderiv ℝ (fun p ↦ G n (U n) (U (n - 1)) (U (n - 2)) p) σ) σ :=
        ((hasFDerivAt_const (U n) σ).sub (hG n (Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hn0, (Finset.mem_Icc.mp hn).2⟩)).hasFDerivAt).congr_fderiv
          (zero_sub _)
      simpa only [map_neg, neg_apply] using hasGradientAt_inner_comp (Ubar n) hfd
  rw [lagrangianDesignGradient, show (fun p ↦ discreteLagrangian w J G nTr N U Ubar p) =
      fun p ↦ discreteWindowedObjective w J nTr N U p -
        ∑ n ∈ Finset.Icc 0 N, inner ℝ (Ubar n) (U n - G n (U n) (U (n - 1)) (U (n - 2)) p) from rfl,
    (hasGradientAt_sub hObj hCon).gradient, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; abel

private lemma hasGradientAt_comp_state_param (J : State → Param → ℝ) (u : Param → State) (σ : Param)
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (u σ, σ)) (hu : DifferentiableAt ℝ u σ) :
    HasGradientAt (fun p ↦ J (u p) p)
      ((fderiv ℝ u σ).adjoint (gradient (fun x ↦ J x σ) (u σ)) +
        gradient (fun p ↦ J (u σ) p) σ) σ := by
  let J2 := Function.uncurry J; let DF := fderiv ℝ J2 (u σ, σ)
  have hFDState := HasFDerivAt.comp (f := fun x : State ↦ (x, σ)) (g := J2) (u σ)
    hJ.hasFDerivAt ((hasFDerivAt_id (u σ)).prodMk (hasFDerivAt_const σ (u σ)))
  have hFDParam := HasFDerivAt.comp (f := fun p : Param ↦ (u σ, p)) (g := J2) σ
    hJ.hasFDerivAt ((hasFDerivAt_const (u σ) σ).prodMk (hasFDerivAt_id σ))
  have hComp := HasFDerivAt.comp (f := fun p ↦ (u p, p)) (g := J2) σ
    hJ.hasFDerivAt (hu.hasFDerivAt.prodMk (hasFDerivAt_id σ))
  have hDecomp : DF.comp ((fderiv ℝ u σ).prod (ContinuousLinearMap.id ℝ Param)) =
      (fderiv ℝ (fun x ↦ J x σ) (u σ)).comp (fderiv ℝ u σ) +
        fderiv ℝ (fun p ↦ J (u σ) p) σ := by
    change DF.comp ((fderiv ℝ u σ).prod (ContinuousLinearMap.id ℝ Param)) =
      (fderiv ℝ (J2 ∘ fun x : State ↦ (x, σ)) (u σ)).comp (fderiv ℝ u σ) +
        fderiv ℝ (J2 ∘ fun p : Param ↦ (u σ, p)) σ
    rw [hFDState.fderiv, hFDParam.fderiv]; ext v
    have hv : ((fderiv ℝ u σ).prod (ContinuousLinearMap.id ℝ Param)) v =
        ((ContinuousLinearMap.id ℝ State).prod 0) (fderiv ℝ u σ v) +
          ((0 : Param →L[ℝ] State).prod (ContinuousLinearMap.id ℝ Param)) v := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, add_apply]; rw [hv, map_add]
  have hG1 : (toDual ℝ State) (gradient (fun x ↦ J x σ) (u σ)) =
      fderiv ℝ (fun x ↦ J x σ) (u σ) := toDual_gradient
  have hG2 : (toDual ℝ Param) (gradient (fun p ↦ J (u σ) p) σ) =
      fderiv ℝ (fun p ↦ J (u σ) p) σ := toDual_gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hComp.congr_fderiv ?_; rw [hDecomp, ← hG1, ← hG2, map_add]
  change (innerSL ℝ (gradient (fun x ↦ J x σ) (u σ))).comp (fderiv ℝ u σ) +
      innerSL ℝ (gradient (fun p ↦ J (u σ) p) σ) =
    innerSL ℝ ((fderiv ℝ u σ).adjoint (gradient (fun x ↦ J x σ) (u σ))) +
      innerSL ℝ (gradient (fun p ↦ J (u σ) p) σ)
  rw [ContinuousLinearMap.innerSL_apply_comp]

/-- Chain-rule expansion of `totalDesignGradient` for $n_{\mathrm{tr}} \ge 1$. -/
theorem totalDesignGradient_eq_sens (w : ℝ → ℝ) (J : State → Param → ℝ) (nTr N : ℕ)
    (U : ℕ → Param → State) (σ : Param) (hnTr : 1 ≤ nTr)
    (hUDiff : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (U n) σ)
    (hJDiff : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (Function.uncurry J) (U n σ, σ)) :
    totalDesignGradient w J nTr N U σ =
      ∑ n ∈ Finset.Icc 1 N, seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ +
        ∑ n ∈ Finset.Icc 1 N,
          seedingWeight w nTr N n • (fderiv ℝ (U n) σ).adjoint
            (gradient (fun u ↦ J u σ) (U n σ)) := by
  have hGrad : HasGradientAt (fun p ↦ discreteWindowedObjective w J nTr N (fun n ↦ U n p) p)
      (∑ n ∈ Finset.Icc 1 N, (seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ +
        seedingWeight w nTr N n • (fderiv ℝ (U n) σ).adjoint
          (gradient (fun u ↦ J u σ) (U n σ)))) σ := by
    rw [show (fun p ↦ discreteWindowedObjective w J nTr N (fun n ↦ U n p) p) =
        fun p ↦ ∑ n ∈ Finset.Icc 1 N, seedingWeight w nTr N n * J (U n p) p from
      funext fun p ↦ discreteWindowedObjective_eq_sum_Icc_one w J hnTr N (fun n ↦ U n p) p]
    refine hasGradientAt_sum (Finset.Icc 1 N) fun n hn ↦ ?_
    simpa [smul_add, add_comm] using hasGradientAt_const_smul (seedingWeight w nTr N n)
      (hasGradientAt_comp_state_param J (U n) σ (hJDiff n hn) (hUDiff n hn))
  rw [totalDesignGradient, hGrad.gradient, Finset.sum_add_distrib]

/-- Fundamental discrete-adjoint design sensitivity identity eliminating all
$\mathrm{d}U^n / \mathrm{d}\sigma$ state sensitivities. -/
theorem totalDesignGradient_eq_design_eq (w : ℝ → ℝ) (J : State → Param → ℝ)
    (G : ℕ → State → State → State → Param → State)
    (nTr N : ℕ) (U : ℕ → Param → State) (Ubar : ℕ → State) (σ : Param)
    (hnTr : 1 ≤ nTr) (hU0 : ∀ p : Param, U 0 p = U 0 σ)
    (hState : ∀ᶠ p in 𝓝 σ, ∀ n ∈ Finset.Icc 1 N,
      U n p = G n (U n p) (U (n - 1) p) (U (n - 2) p) p)
    (hUDiff : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (U n) σ)
    (hJDiff : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (Function.uncurry J) (U n σ, σ))
    (hGDiff : ∀ n ∈ Finset.Icc 1 N,
      DifferentiableAt ℝ
        (fun x : State × State × State × Param ↦ G n x.1 x.2.1 x.2.2.1 x.2.2.2)
        (U n σ, U (n - 1) σ, U (n - 2) σ, σ))
    (hAdj : IsDiscreteAdjointSolution w J G nTr N (fun n ↦ U n σ) Ubar σ)
    (hUbar0 : Ubar 0 = 0) (hUbarN1 : Ubar (N + 1) = 0) (hUbarN2 : Ubar (N + 2) = 0) :
    totalDesignGradient w J nTr N U σ =
      lagrangianDesignGradient w J G nTr N (fun n ↦ U n σ) Ubar σ ∧
    totalDesignGradient w J nTr N U σ =
      ∑ n ∈ Finset.Icc 0 N,
        (seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ +
          (fderiv ℝ
            (fun p ↦ G n (U n σ) (U (n - 1) σ) (U (n - 2) σ) p) σ).adjoint (Ubar n)) := by
  have hUDiffAll : ∀ k : ℕ, k ≤ N → DifferentiableAt ℝ (U k) σ := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show U 0 = fun _ ↦ U 0 σ from funext hU0]; exact differentiableAt_const (U 0 σ)
    · exact hUDiff k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩)
  have hS0 : fderiv ℝ (U 0) σ = 0 := by rw [show U 0 = fun _ ↦ U 0 σ from funext hU0]; simp
  have hLagEq := lagrangianDesignGradient_eq w J G nTr N (fun n ↦ U n σ) Ubar σ hnTr hUbar0
    (fun n hn ↦ (hJDiff n hn).comp σ
      ((differentiableAt_const (U n σ)).prodMk (differentiableAt_id : DifferentiableAt ℝ id σ)))
    (fun n hn ↦ DifferentiableAt.comp
      (f := fun p : Param ↦ (U n σ, U (n - 1) σ, U (n - 2) σ, p))
      (g := fun x : State × State × State × Param ↦ G n x.1 x.2.1 x.2.2.1 x.2.2.2) σ
      (hGDiff n hn) ((differentiableAt_const (U n σ)).prodMk
        ((differentiableAt_const (U (n - 1) σ)).prodMk
          ((differentiableAt_const (U (n - 2) σ)).prodMk
            (differentiableAt_id : DifferentiableAt ℝ id σ)))))
  have hSensEq := totalDesignGradient_eq_sens w J nTr N U σ hnTr hUDiff hJDiff
  let S := fun k ↦ fderiv ℝ (U k) σ; let gU := fun n ↦ gradient (fun u ↦ J u σ) (U n σ)
  let dG0 := fun n ↦ fderiv ℝ (fun u ↦ G n u (U (n - 1) σ) (U (n - 2) σ) σ) (U n σ)
  let dG1 := fun n ↦ fderiv ℝ (fun u ↦ G n (U n σ) u (U (n - 2) σ) σ) (U (n - 1) σ)
  let dG2 := fun n ↦ fderiv ℝ (fun u ↦ G n (U n σ) (U (n - 1) σ) u σ) (U (n - 2) σ)
  let dGp := fun n ↦ fderiv ℝ (fun p ↦ G n (U n σ) (U (n - 1) σ) (U (n - 2) σ) p) σ
  have hStateDeriv : ∀ n ∈ Finset.Icc 1 N,
      (S n).adjoint (Ubar n) - (S n).adjoint ((dG0 n).adjoint (Ubar n)) -
        (S (n - 1)).adjoint ((dG1 n).adjoint (Ubar n)) -
        (S (n - 2)).adjoint ((dG2 n).adjoint (Ubar n)) = (dGp n).adjoint (Ubar n) := fun n hn ↦ by
    have hev : (fun p ↦ U n p) =ᶠ[𝓝 σ] fun p ↦ G n (U n p) (U (n - 1) p) (U (n - 2) p) p :=
      Filter.Eventually.mono hState fun p hp ↦ hp n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hAdjEq := congr_arg (fun L : Param →L[ℝ] State ↦ L.adjoint (Ubar n))
      (hev.fderiv_eq.trans (fderiv_comp_four (G n) (U n) (U (n - 1)) (U (n - 2)) σ (hGDiff n hn)
        (hUDiffAll n hnN) (hUDiffAll (n - 1) (by omega))
        (hUDiffAll (n - 2) (by omega))))
    simp only [map_add, add_apply, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply] at hAdjEq
    change (S n).adjoint (Ubar n) = (S n).adjoint ((dG0 n).adjoint (Ubar n)) +
      (S (n - 1)).adjoint ((dG1 n).adjoint (Ubar n)) +
      (S (n - 2)).adjoint ((dG2 n).adjoint (Ubar n)) + (dGp n).adjoint (Ubar n) at hAdjEq
    rw [hAdjEq]; abel
  have hAdjTerm : ∀ n ∈ Finset.Icc 1 N,
      seedingWeight w nTr N n • (S n).adjoint (gU n) =
        (S n).adjoint (Ubar n) - (S n).adjoint ((dG0 n).adjoint (Ubar n)) -
          (S n).adjoint ((dG1 (n + 1)).adjoint (Ubar (n + 1))) -
          (S n).adjoint ((dG2 (n + 2)).adjoint (Ubar (n + 2))) := fun n hn ↦ by
    have hDisc := hAdj n hn; rw [discreteAdjointRHS] at hDisc
    have hwg : seedingWeight w nTr N n • gU n = Ubar n - (dG0 n).adjoint (Ubar n) -
        (dG1 (n + 1)).adjoint (Ubar (n + 1)) - (dG2 (n + 2)).adjoint (Ubar (n + 2)) := by
      simp only [dG0, dG1, dG2, gU, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      nth_rw 1 [hDisc]; abel
    rw [← map_smul, hwg]; simp only [map_sub]
  have hShift1 : (∑ n ∈ Finset.Icc 1 N, (S n).adjoint ((dG1 (n + 1)).adjoint (Ubar (n + 1)))) =
      ∑ n ∈ Finset.Icc 1 N, (S (n - 1)).adjoint ((dG1 n).adjoint (Ubar n)) := by
    simpa using sum_Icc_one_shift1 N (fun k ↦ (S (k - 1)).adjoint ((dG1 k).adjoint (Ubar k)))
      (by simp [S, hS0]) (by simp [hUbarN1])
  have hShift2 : (∑ n ∈ Finset.Icc 1 N, (S n).adjoint ((dG2 (n + 2)).adjoint (Ubar (n + 2)))) =
      ∑ n ∈ Finset.Icc 1 N, (S (n - 2)).adjoint ((dG2 n).adjoint (Ubar n)) := by
    simpa using sum_Icc_one_shift2 N (fun k ↦ (S (k - 2)).adjoint ((dG2 k).adjoint (Ubar k)))
      (by simp [S, hS0]) (by simp [S, hS0]) (by simp [hUbarN1]) (by simp [hUbarN2])
  have hSensSum : (∑ n ∈ Finset.Icc 1 N, seedingWeight w nTr N n • (S n).adjoint (gU n)) =
      ∑ n ∈ Finset.Icc 0 N, (dGp n).adjoint (Ubar n) := by
    rw [Finset.sum_congr rfl hAdjTerm]; simp only [Finset.sum_sub_distrib]
    rw [hShift1, hShift2]; simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hStateDeriv]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn1 hn2 ↦ ?_
    rw [Finset.mem_Icc] at hn1 hn2; rcases (by omega : n = 0) with rfl; simp [hUbar0]
  have hTotal : totalDesignGradient w J nTr N U σ = ∑ n ∈ Finset.Icc 0 N,
      (seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ + (dGp n).adjoint (Ubar n)) := by
    rw [hSensEq, hSensSum]
    have hJExt :
        (∑ n ∈ Finset.Icc 1 N, seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ) =
          ∑ n ∈ Finset.Icc 0 N, seedingWeight w nTr N n • gradient (fun p ↦ J (U n σ) p) σ := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn1 hn2 ↦ ?_
      rw [Finset.mem_Icc] at hn1 hn2; rcases (by omega : n = 0) with rfl
      simp [seedingWeight_zero_of_one_le w hnTr N]
    rw [hJExt, ← Finset.sum_add_distrib]
  exact ⟨hTotal.trans hLagEq.symm, hTotal⟩

end DesignSensitivity

/-! ### 5. Concrete Finite-Dimensional Instantiation on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteInstantiation

/-- Strictly accretive operator $M(x_0, x_1) = (2 x_0 - x_1, x_0 + 3 x_1)$ on $\mathbb{R}^2$. -/
noncomputable def dissipativeMatrixOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[2 * x 0 - x 1, x 0 + 3 * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp, grind =] theorem dissipativeMatrixOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dissipativeMatrixOp x = !₂[2 * x 0 - x 1, x 0 + 3 * x 1] := by ext i; fin_cases i <;> rfl

/-- Strict dissipativity: $\langle -M x, x \rangle \le -2 \|x\|^2$ on $\mathbb{R}^2$. -/
theorem inner_neg_dissipativeMatrixOp_self (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (- dissipativeMatrixOp x) x ≤ -2 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp [PiLp.neg_apply, dissipativeMatrixOp_apply, sq_abs]; nlinarith [sq_nonneg (x 1)]

/-- Exact inverse operator $\left(\frac{3}{2} I + M\right)^{-1}$ on $\mathbb{R}^2$. -/
noncomputable def dissipativeSystemInverseOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ !₂[(18 / 67 : ℝ) * y 0 + (4 / 67 : ℝ) * y 1,
        -(4 / 67 : ℝ) * y 0 + (14 / 67 : ℝ) * y 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp, grind =] theorem dissipativeSystemInverseOp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    dissipativeSystemInverseOp y = !₂[(18 / 67 : ℝ) * y 0 + (4 / 67 : ℝ) * y 1,
      -(4 / 67 : ℝ) * y 0 + (14 / 67 : ℝ) * y 1] := by ext i; fin_cases i <;> rfl

private lemma dissipativeSystem_cancel (y : EuclideanSpace ℝ (Fin 2)) :
    (3 / 2 : ℝ) • dissipativeSystemInverseOp y +
      dissipativeMatrixOp (dissipativeSystemInverseOp y) = y := by
  ext i; fin_cases i <;> simp <;> ring

/-- Concrete spatial residual $R(u, \sigma) = M u - \sigma$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def concreteResidual (u σ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := dissipativeMatrixOp u - σ

/-- Concrete dual-time fixed-point map
$G(u, u^{(1)}, u^{(2)}, \sigma) = u - \frac{1}{5} R^*(u; u^{(1)}, u^{(2)}, \sigma)$. -/
noncomputable def concreteG (_ : ℕ) (u uPrev1 uPrev2 σ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  u - (1 / 5 : ℝ) • bdf2Residual concreteResidual 1 u uPrev1 uPrev2 σ

/-- Exact BDF2 discrete trajectory $U^n(\sigma)$ on `EuclideanSpace ℝ (Fin 2)` ($U^0 = 0$). -/
noncomputable def concreteStateTrajectory :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | n + 1, σ => dissipativeSystemInverseOp ((2 : ℝ) • concreteStateTrajectory n σ -
      (1 / 2 : ℝ) • concreteStateTrajectory (n - 1) σ + σ)

/-- Concrete objective $J(u, \sigma) = \frac{1}{2}\|u\|^2 + \frac{1}{2}\|\sigma\|^2$. -/
noncomputable def concreteObjective (u σ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖σ‖ ^ 2

/-- Concrete Hann-type window weight $w(s) = 1 - \cos(2\pi s)$. -/
noncomputable def concreteWindow (s : ℝ) : ℝ := 1 - Real.cos (2 * Real.pi * s)

private lemma linear_concreteStateTrajectory (n : ℕ) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      concreteStateTrajectory n = L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · exact ⟨0, funext fun σ ↦ by simp [concreteStateTrajectory]⟩
    · obtain ⟨L1, hL1⟩ := ih k (Nat.lt_succ_self k)
      obtain ⟨L2, hL2⟩ := ih (k - 1) (Nat.lt_succ_of_le (Nat.sub_le k 1))
      refine ⟨dissipativeSystemInverseOp.comp
        ((2 : ℝ) • L1 - (1 / 2 : ℝ) • L2 + ContinuousLinearMap.id ℝ _), funext fun σ ↦ ?_⟩
      rw [concreteStateTrajectory.eq_2, hL1, hL2]
      ext i; fin_cases i <;> simp <;> ring

private lemma lipschitzWith_concreteG (n : ℕ) (uPrev1 uPrev2 σ : EuclideanSpace ℝ (Fin 2)) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun u ↦ concreteG n u uPrev1 uPrev2 σ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let d := concreteG n u uPrev1 uPrev2 σ - concreteG n v uPrev1 uPrev2 σ
  have hDiff : d = !₂[(3 / 10 : ℝ) * (u - v) 0 + (1 / 5 : ℝ) * (u - v) 1,
      -(1 / 5 : ℝ) * (u - v) 0 + (1 / 10 : ℝ) * (u - v) 1] := by
    simp only [d, concreteG, bdf2Residual_def, concreteResidual, dissipativeMatrixOp_apply]
    ext i; fin_cases i <;> simp <;> ring
  have hSq : ‖d‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u - v‖) ^ 2 := by
    rw [hDiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]; nlinarith [sq_nonneg ((u - v) 0 - (1 / 2 : ℝ) * (u - v) 1),
      sq_nonneg ((u - v) 0), sq_nonneg ((u - v) 1)]
  rw [dist_eq_norm, dist_eq_norm]; change ‖d‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
  nlinarith [norm_nonneg d, norm_nonneg (u - v)]

private lemma concreteStateTrajectory_fixedPoint (n : ℕ) (hn : 1 ≤ n)
    (σ : EuclideanSpace ℝ (Fin 2)) :
    concreteG n (concreteStateTrajectory n σ)
      (concreteStateTrajectory (n - 1) σ) (concreteStateTrajectory (n - 2) σ) σ =
      concreteStateTrajectory n σ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hRes : bdf2Residual concreteResidual 1 (concreteStateTrajectory (k + 1) σ)
      (concreteStateTrajectory k σ) (concreteStateTrajectory (k - 1) σ) σ = 0 := by
    rw [concreteStateTrajectory.eq_2]
    simp only [bdf2Residual_def, concreteResidual, mul_one, div_one]
    have hCan := dissipativeSystem_cancel ((2 : ℝ) • concreteStateTrajectory k σ -
      (1 / 2 : ℝ) • concreteStateTrajectory (k - 1) σ + σ)
    calc _ = ((3 / 2 : ℝ) • dissipativeSystemInverseOp _ +
          dissipativeMatrixOp (dissipativeSystemInverseOp _)) -
        ((2 : ℝ) • concreteStateTrajectory k σ -
          (1 / 2 : ℝ) • concreteStateTrajectory (k - 1) σ + σ) := by module
      _ = 0 := by rw [hCan, sub_self]
  simp [concreteG, hRes]

private lemma gradient_concreteObjective_left (u σ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ concreteObjective x σ) u = u := by
  refine HasGradientAt.gradient ?_
  rw [HasGradientAt, show (fun x ↦ concreteObjective x σ) =
      fun x ↦ (1 / 2 : ℝ) * inner ℝ x x + (1 / 2 : ℝ) * ‖σ‖ ^ 2 from
    funext fun x ↦ by simp [concreteObjective]]
  refine (((HasFDerivAt.inner ℝ (hasFDerivAt_id u) (hasFDerivAt_id u)).const_smul
    (1 / 2 : ℝ)).add (hasFDerivAt_const _ u)).congr_fderiv ?_
  ext v; simp [real_inner_comm v u]; ring

private lemma gradient_concreteObjective_right (u σ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun p ↦ concreteObjective u p) σ = σ := by
  rw [show (fun p ↦ concreteObjective u p) = fun p ↦ concreteObjective p u from
    funext fun p ↦ by simp [concreteObjective, add_comm]]
  exact gradient_concreteObjective_left σ u

private lemma differentiable_concreteObjective :
    Differentiable ℝ (Function.uncurry concreteObjective) := by
  rw [show Function.uncurry concreteObjective =
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * inner ℝ p.1 p.1 + (1 / 2 : ℝ) * inner ℝ p.2 p.2 from
    funext fun ⟨u, σ⟩ ↦ by simp [concreteObjective]]
  exact ((differentiable_const (1 / 2 : ℝ)).mul
    (Differentiable.inner ℝ differentiable_fst differentiable_fst)).add
    ((differentiable_const (1 / 2 : ℝ)).mul
      (Differentiable.inner ℝ differentiable_snd differentiable_snd))

private lemma differentiable_concreteG (n : ℕ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      concreteG n x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have h1 : Differentiable ℝ (fun x : E2 × E2 × E2 × E2 ↦ x.1) := differentiable_fst
  have h2 : Differentiable ℝ (fun x : E2 × E2 × E2 × E2 ↦ x.2.1) :=
    differentiable_fst.comp differentiable_snd
  have h3 : Differentiable ℝ (fun x : E2 × E2 × E2 × E2 ↦ x.2.2.1) :=
    differentiable_fst.comp (differentiable_snd.comp differentiable_snd)
  have h4 : Differentiable ℝ (fun x : E2 × E2 × E2 × E2 ↦ x.2.2.2) :=
    differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
  exact h1.sub (((((h1.const_smul (3 / (2 * 1 : ℝ))).add
    ((dissipativeMatrixOp.differentiable.comp h1).sub h4)).sub
    (h2.const_smul (2 / 1 : ℝ))).add (h3.const_smul (1 / (2 * 1 : ℝ)))).const_smul (1 / 5 : ℝ))

private lemma differentiableAt_concreteG_slots (n : ℕ) (u₀ u₁ u₂ σ : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun u ↦ concreteG n u u₁ u₂ σ) u₀ ∧
    DifferentiableAt ℝ (fun u ↦ concreteG n u₀ u u₂ σ) u₁ ∧
    DifferentiableAt ℝ (fun u ↦ concreteG n u₀ u₁ u σ) u₂ := by
  let E2 := EuclideanSpace ℝ (Fin 2); have hG4 := differentiable_concreteG n (u₀, u₁, u₂, σ)
  refine ⟨DifferentiableAt.comp (f := fun u : E2 ↦ (u, u₁, u₂, σ)) u₀ hG4
      ((differentiableAt_id : DifferentiableAt ℝ id u₀).prodMk (differentiableAt_const _)),
    DifferentiableAt.comp (f := fun u : E2 ↦ (u₀, u, u₂, σ)) u₁ hG4
      ((differentiableAt_const u₀).prodMk
        ((differentiableAt_id : DifferentiableAt ℝ id u₁).prodMk (differentiableAt_const _))),
    DifferentiableAt.comp (f := fun u : E2 ↦ (u₀, u₁, u, σ)) u₂ hG4
      ((differentiableAt_const u₀).prodMk ((differentiableAt_const u₁).prodMk
        ((differentiableAt_id : DifferentiableAt ℝ id u₂).prodMk (differentiableAt_const σ))))⟩

private lemma concreteWindow_weights :
    seedingWeight concreteWindow 2 5 1 = 0 ∧ seedingWeight concreteWindow 2 5 2 = 0 ∧
    seedingWeight concreteWindow 2 5 3 = 1 / 2 ∧ seedingWeight concreteWindow 2 5 4 = 1 / 2 ∧
    seedingWeight concreteWindow 2 5 5 = 0 := by
  refine ⟨seedingWeight_of_lt concreteWindow (by omega), ?_, ?_, ?_, ?_⟩
  · rw [seedingWeight_of_le concreteWindow (by omega)]; simp [concreteWindow]
  · rw [seedingWeight_of_le concreteWindow (by omega)]; simp only [concreteWindow, Nat.cast_ofNat]
    rw [show 2 * Real.pi * ((3 - 2 : ℝ) / (5 - 2)) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [seedingWeight_of_le concreteWindow (by omega)]; simp only [concreteWindow, Nat.cast_ofNat]
    rw [show 2 * Real.pi * ((4 - 2 : ℝ) / (5 - 2)) = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [seedingWeight_of_le concreteWindow (by omega)]; simp only [concreteWindow, Nat.cast_ofNat]
    rw [show 2 * Real.pi * ((5 - 2 : ℝ) / (5 - 2)) = 2 * Real.pi by norm_num, Real.cos_two_pi]
    norm_num

/-- Simultaneous concrete finite-dimensional verification on `EuclideanSpace ℝ (Fin 2)` of all
main theorems in Section 3 of `arXiv:2412.00604`. -/
theorem concrete_euclidean_fin2_verification :
    let σ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      bdf2Residual concreteResidual 1 (y (t + 2 * 1)) (y (t + 1)) (y t) σ₀ = (3 / 2 : ℝ) •
        LinearMultistep.bdf2.multistepDefect y (fun s ↦ - concreteResidual (y s) σ₀) t 1) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ u0 : EuclideanSpace ℝ (Fin 2),
      ContractingWith (1 / 2 : ℝ≥0) (fun u ↦ concreteG n u (concreteStateTrajectory (n - 1) σ₀)
        (concreteStateTrajectory (n - 2) σ₀) σ₀) ∧
      Tendsto (pseudoTimeIterate (concreteG n) (concreteStateTrajectory (n - 1) σ₀)
        (concreteStateTrajectory (n - 2) σ₀) σ₀ u0) atTop (𝓝 (concreteStateTrajectory n σ₀))) ∧
    (∃ Ubar : ℕ → EuclideanSpace ℝ (Fin 2),
      IsDiscreteAdjointSolution concreteWindow concreteObjective concreteG 2 5
        (fun n ↦ concreteStateTrajectory n σ₀) Ubar σ₀ ∧
      Ubar 0 = 0 ∧ Ubar 6 = 0 ∧ Ubar 7 = 0 ∧
      (∀ n ∈ Finset.Icc 1 5,
        ‖(fderiv ℝ (fun u ↦ concreteG n u (concreteStateTrajectory (n - 1) σ₀)
          (concreteStateTrajectory (n - 2) σ₀) σ₀) (concreteStateTrajectory n σ₀)).adjoint‖ =
        ‖fderiv ℝ (fun u ↦ concreteG n u (concreteStateTrajectory (n - 1) σ₀)
          (concreteStateTrajectory (n - 2) σ₀) σ₀) (concreteStateTrajectory n σ₀)‖ ∧
        ContractingWith (1 / 2 : ℝ≥0)
          (fun v ↦ adjointFixedPointStep concreteWindow concreteObjective concreteG 2 5
            (fun k ↦ concreteStateTrajectory k σ₀) n v (Ubar (n + 1)) (Ubar (n + 2)) σ₀)) ∧
      (∀ n ∈ Finset.Icc 1 5,
        gradient (fun u ↦ discreteLagrangian concreteWindow concreteObjective concreteG 2 5
          (Function.update (fun k ↦ concreteStateTrajectory k σ₀) n u) Ubar σ₀)
          (concreteStateTrajectory n σ₀) = 0) ∧
      totalDesignGradient concreteWindow concreteObjective 2 5 concreteStateTrajectory σ₀ =
        lagrangianDesignGradient concreteWindow concreteObjective concreteG 2 5
          (fun n ↦ concreteStateTrajectory n σ₀) Ubar σ₀ ∧
      totalDesignGradient concreteWindow concreteObjective 2 5 concreteStateTrajectory σ₀ ≠ 0) := by
  intro σ₀; have hq : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let U₀ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ concreteStateTrajectory n σ₀
  have hDiffTraj : ∀ n : ℕ, DifferentiableAt ℝ (concreteStateTrajectory n) σ₀ := fun n ↦ by
    obtain ⟨L, hL⟩ := linear_concreteStateTrajectory n; rw [hL]; exact L.differentiableAt
  have hBDF2 : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      bdf2Residual concreteResidual 1 (y (t + 2 * 1)) (y (t + 1)) (y t) σ₀ = (3 / 2 : ℝ) •
        LinearMultistep.bdf2.multistepDefect y (fun s ↦ - concreteResidual (y s) σ₀) t 1 :=
    fun y t ↦ by simpa using bdf2Residual_eq_bdf2 concreteResidual one_ne_zero y t σ₀
  have hPrimal : ∀ (n : ℕ), 1 ≤ n → ∀ u0 : EuclideanSpace ℝ (Fin 2),
      ContractingWith (1 / 2 : ℝ≥0) (fun u ↦ concreteG n u (U₀ (n - 1)) (U₀ (n - 2)) σ₀) ∧
      Tendsto (pseudoTimeIterate (concreteG n) (U₀ (n - 1)) (U₀ (n - 2)) σ₀ u0)
        atTop (𝓝 (U₀ n)) := fun n hn u0 ↦ by
    have hLip := lipschitzWith_concreteG n (U₀ (n - 1)) (U₀ (n - 2)) σ₀
    have hc := contractingWith_pseudoTime (concreteG n) (U₀ (n - 1)) (U₀ (n - 2)) σ₀ hLip hq
    obtain ⟨uStar, ⟨hFix, hTend, _⟩, _⟩ :=
      tendsto_pseudoTimeIterate (concreteG n) (U₀ (n - 1)) (U₀ (n - 2)) σ₀ hLip hq u0
    exact ⟨hc, by
      dsimp only [U₀]
      rwa [hc.fixedPoint_unique' (concreteStateTrajectory_fixedPoint n hn σ₀) hFix]⟩
  obtain ⟨Ubar, ⟨hAdjSol, hUbar0, hUbarTop⟩, _⟩ :=
    exists_unique_isDiscreteAdjointSolution concreteWindow concreteObjective concreteG 2 5 U₀ σ₀
      (fun _ ↦ 1 / 2) (fun n _ ↦ lipschitzWith_concreteG n (U₀ (n - 1)) (U₀ (n - 2)) σ₀)
      (fun _ _ ↦ hq)
  have hAdjStep : ∀ n ∈ Finset.Icc 1 5,
      ‖(fderiv ℝ (fun u ↦ concreteG n u (U₀ (n - 1)) (U₀ (n - 2)) σ₀) (U₀ n)).adjoint‖ =
      ‖fderiv ℝ (fun u ↦ concreteG n u (U₀ (n - 1)) (U₀ (n - 2)) σ₀) (U₀ n)‖ ∧
      ContractingWith (1 / 2 : ℝ≥0)
        (fun v ↦ adjointFixedPointStep concreteWindow concreteObjective concreteG 2 5
          U₀ n v (Ubar (n + 1)) (Ubar (n + 2)) σ₀) :=
    fun n _ ↦ ⟨opNorm_adjoint_step_eq concreteG U₀ σ₀ n,
      contractingWith_adjointFixedPointStep concreteWindow concreteObjective concreteG 2 5 U₀ n
        (Ubar (n + 1)) (Ubar (n + 2)) σ₀
        (lipschitzWith_concreteG n (U₀ (n - 1)) (U₀ (n - 2)) σ₀) hq⟩
  have hKKT : ∀ n ∈ Finset.Icc 1 5,
      gradient (fun u ↦ discreteLagrangian concreteWindow concreteObjective concreteG 2 5
        (Function.update U₀ n u) Ubar σ₀) (U₀ n) = 0 :=
    (kktStationary_iff_isDiscreteAdjointSolution concreteWindow concreteObjective concreteG 2 5
      U₀ Ubar σ₀
      (fun n _ ↦ DifferentiableAt.comp (f := fun u ↦ (u, σ₀))
        (g := Function.uncurry concreteObjective) (U₀ n)
        (differentiable_concreteObjective (U₀ n, σ₀))
        ((differentiableAt_id : DifferentiableAt ℝ id (U₀ n)).prodMk (differentiableAt_const σ₀)))
      (fun n _ ↦ (differentiableAt_concreteG_slots n (U₀ n) (U₀ (n - 1)) (U₀ (n - 2)) σ₀).1)
      (fun n _ _ ↦
        (differentiableAt_concreteG_slots (n + 1) (U₀ (n + 1)) (U₀ n) (U₀ (n - 1)) σ₀).2.1)
      (fun n _ _ ↦
        (differentiableAt_concreteG_slots (n + 2) (U₀ (n + 2)) (U₀ (n + 1)) (U₀ n) σ₀).2.2)
      (hUbarTop 6 (by omega)) (hUbarTop 7 (by omega))).mpr hAdjSol
  have hSens := (totalDesignGradient_eq_design_eq concreteWindow concreteObjective concreteG
    2 5 concreteStateTrajectory Ubar σ₀ (by omega)
    (fun p ↦ by rw [concreteStateTrajectory.eq_1, concreteStateTrajectory.eq_1])
    (Eventually.of_forall fun p n hn ↦
      (concreteStateTrajectory_fixedPoint n (Finset.mem_Icc.mp hn).1 p).symm)
    (fun n _ ↦ hDiffTraj n) (fun n _ ↦ differentiable_concreteObjective (U₀ n, σ₀))
    (fun n _ ↦ differentiable_concreteG n (U₀ n, U₀ (n - 1), U₀ (n - 2), σ₀))
    hAdjSol hUbar0 (hUbarTop 6 (by omega)) (hUbarTop 7 (by omega))).1
  have hNonzero :
      totalDesignGradient concreteWindow concreteObjective 2 5 concreteStateTrajectory σ₀ ≠ 0 := by
    intro hZero
    have hInner0 : inner ℝ (totalDesignGradient concreteWindow concreteObjective 2 5
        concreteStateTrajectory σ₀) σ₀ = 0 := by rw [hZero, inner_zero_left]
    rw [totalDesignGradient_eq_sens concreteWindow concreteObjective 2 5 concreteStateTrajectory σ₀
      (by omega) (fun n _ ↦ hDiffTraj n) (fun n _ ↦ differentiable_concreteObjective (U₀ n, σ₀)),
      inner_add_left] at hInner0
    obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := concreteWindow_weights
    have hFirst : inner ℝ (∑ n ∈ Finset.Icc 1 5, seedingWeight concreteWindow 2 5 n •
        gradient (fun p ↦ concreteObjective (U₀ n) p) σ₀) σ₀ = 5 := by
      simp_rw [gradient_concreteObjective_right, sum_inner, inner_smul_left, conj_trivial]
      rw [show inner ℝ σ₀ σ₀ = 5 from by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [σ₀]; norm_num,
        ← Finset.sum_mul, Finset.sum_Icc_succ_top (by omega : 1 ≤ 5),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 4), Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
        hw1, hw2, hw3, hw4, hw5]
      norm_num
    have hSecond : 0 ≤ inner ℝ (∑ n ∈ Finset.Icc 1 5, seedingWeight concreteWindow 2 5 n •
        (fderiv ℝ (concreteStateTrajectory n) σ₀).adjoint
          (gradient (fun u ↦ concreteObjective u σ₀) (U₀ n))) σ₀ := by
      rw [sum_inner]; refine Finset.sum_nonneg fun n hn ↦ ?_
      obtain ⟨Ln, hLn⟩ := linear_concreteStateTrajectory n
      have hw_nn : 0 ≤ seedingWeight concreteWindow 2 5 n := by
        rcases Finset.mem_Icc.mp hn with ⟨h1, h5⟩
        interval_cases n <;> linarith
      dsimp only [U₀]
      rw [inner_smul_left, conj_trivial, gradient_concreteObjective_left,
        ContinuousLinearMap.adjoint_inner_left, hLn, Ln.fderiv]
      exact mul_nonneg hw_nn real_inner_self_nonneg
    linarith
  exact ⟨hBDF2, hPrimal, Ubar, hAdjSol, hUbar0, hUbarTop 6 (by omega), hUbarTop 7 (by omega),
    hAdjStep, hKKT, hSens, hNonzero⟩

end ConcreteInstantiation

end Papers.arxiv_2412_00604
