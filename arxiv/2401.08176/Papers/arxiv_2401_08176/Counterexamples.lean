module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08176.BestApproximation
public import Papers.arxiv_2401_08176.CriticalFeasibility
public import Papers.arxiv_2401_08176.DoubleIntegrator
public import Papers.arxiv_2401_08176.Examples

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Counterexamples for Source Statement Discrepancies

Constructs concrete counterexamples on canonical carriers for the statement discrepancies in
Section 3 and Section 4.1--4.3 of Burachik, Kaya, and Moursi, *Infeasible and Critically Feasible
Optimal Control* (`arXiv:2401.08176v1`):

1. **Frozen-time propagator typo in Section 3.3 (`\label{contr_Gram}`, lines 405 & 410)**:
   `paperGramianErroneous`, `counterexample_frozen_propagator_not_ode_solution`, and
   `counterexample_erroneous_gramian_doubleIntegrator` on the controllable double integrator.
2. **Sign discrepancy in Remark 2 (Section 3.4, line 505)**:
   `counterexample_remark2_silvermanMeadows_sign` at $k = 0$ on the double integrator.
3. **Smooth ($C^\infty$) LTV fat-Cantor counterexamples to Theorems 3
   and 4 without real-analyticity**:
   `fatCantorBump`, `fatCantorSet`, `fatCantorA`, `fatCantorB`,
   `counterexample_thm3_not_ae_bangBang`, and `counterexample_thm4_not_ae_bangBang` on $[0, 1]$.
4. **Initial-sign restriction in Corollaries 1 and 2 and $t_c = 0$ sign typo in Theorem 5(b)
   (`\eqref{u_crit2}`)**:
   `counterexample_cor1_di_sign`, `counterexample_cor2_di_sign`, and `counterexample_thm5b_sign`
   on Problem~(PDI).

## Main declarations

- `paperGramianErroneous`, `paperGramianErroneous_def`,
  `counterexample_frozen_propagator_not_ode_solution`,
  `counterexample_erroneous_gramian_doubleIntegrator`,
  `counterexample_remark2_silvermanMeadows_sign`.
- `fatCantorOpenUnion`, `fatCantorSet`, `isCompact_fatCantorSet`,
  `interior_fatCantorSet_eq_empty`, `volume_fatCantorSet_ge`,
  `volume_fatCantorSet_inter_Ioo_ge`, `fatCantorBump`, `contDiff_fatCantorBump`,
  `zeroLocus_fatCantorBump_Icc`, `fatCantorA`, `fatCantorB`, `contDiff_fatCantorA`,
  `contDiff_fatCantorB`, `isComponentControllableOn_fatCantor`,
  `counterexample_thm3_not_ae_bangBang`, `counterexample_thm4_not_ae_bangBang`.
- `counterexample_cor1_di_sign`, `counterexample_cor2_di_sign`, `counterexample_thm5b_sign`.

## Source correspondence & errata

Corresponds to `infeas_OC.tex` (`arXiv:2401.08176v1`): lines 405,
407--413, line 505 (Remark 2), lines 443--452,
lines 597--608, lines 684--708, and lines 741--752 (`\eqref{u_crit2}`). See
`README.md#formalization-notes`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2401_08176

/-! ### 1. Erratum 1 & Remark 2: Frozen-time propagator and Silverman--Meadows sign -/

section PropagatorAndSign

/-- Integral matrix formed with frozen endpoint propagator arguments $\Phi_A(t_0, t_f)$ inside the
integrand rather than the running integration variable $\Phi_A(t_0, s)$. -/
def paperGramianErroneous {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t_f : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in t₀..t_f, Matrix.stateTransitionMatrix A t₀ t_f * B s * (B s)ᵀ *
    (Matrix.stateTransitionMatrix A t₀ t_f)ᵀ

/-- Definitional formula for `paperGramianErroneous`. -/
theorem paperGramianErroneous_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t_f : ℝ) :
    paperGramianErroneous A B t₀ t_f =
      ∫ s in t₀..t_f, Matrix.stateTransitionMatrix A t₀ t_f * B s * (B s)ᵀ *
        (Matrix.stateTransitionMatrix A t₀ t_f)ᵀ := by rfl

private lemma doubleIntegratorA_sq_eq_zero : doubleIntegratorA ^ 2 = 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [doubleIntegratorA_apply]

private lemma exp_smul_doubleIntegratorA (c : ℝ) :
    NormedSpace.exp (c • doubleIntegratorA) = 1 + c • doubleIntegratorA := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    have hge : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [smul_pow, ← Nat.sub_add_cancel hge, pow_add doubleIntegratorA,
      doubleIntegratorA_sq_eq_zero, mul_zero, smul_zero, smul_zero]]
  simp [Finset.sum_range_succ]

private lemma stateTransitionMatrix_doubleIntegrator_zero_one :
    Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) 0 1 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else 1) := by
  rw [Matrix.stateTransitionMatrix_const, show (0 : ℝ) - 1 = -1 by ring,
    exp_smul_doubleIntegratorA (-1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [doubleIntegratorA_apply]

/-- Counterexample to the frozen-time homogeneous formula $x(t) = \Phi_A(t_0, t_f) x_0$: for the
double integrator on $[0, 1]$ with $x_0 = (0, 1)$, the constant map $t \mapsto \Phi_A(0, 1) x_0$
equals $(-1, 1)$, so it neither satisfies $x(0) = x_0$ nor solves $\dot{x}(t) = A x(t)$. -/
theorem counterexample_frozen_propagator_not_ode_solution :
    let xFrozen : ℝ → Fin 2 → ℝ := fun _ ↦
      Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) 0 1 *ᵥ doubleIntegratorX0
    (∀ t : ℝ, xFrozen t = fun i : Fin 2 ↦ if i = 0 then -1 else 1) ∧
    xFrozen 0 ≠ doubleIntegratorX0 ∧
    ¬ HasDerivAt xFrozen (doubleIntegratorA *ᵥ xFrozen 0) 0 := by
  intro xFrozen
  have hval : ∀ t : ℝ, xFrozen t = fun i : Fin 2 ↦ if i = 0 then -1 else 1 := fun _ ↦ by
    ext i; dsimp only [xFrozen]; rw [stateTransitionMatrix_doubleIntegrator_zero_one]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, doubleIntegratorX0_apply]
  refine ⟨hval, fun h0 ↦ ?_, fun hderiv ↦ ?_⟩
  · have h00 := congrFun h0 0; rw [hval 0] at h00; simp [doubleIntegratorX0_apply] at h00
  · have h0 := congrFun (hderiv.unique (funext hval ▸ hasDerivAt_const 0 _)) 0
    rw [hval 0] at h0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, doubleIntegratorA_apply] at h0

/-- Counterexample to positive definiteness of the frozen-propagator Gramian: the double integrator
on $[0, 1]$ is continuously controllable, yet `paperGramianErroneous` evaluates to the rank-$1$
matrix $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ of determinant $0$, so it is neither
invertible nor positive definite. -/
theorem counterexample_erroneous_gramian_doubleIntegrator :
    Matrix.IsContinuousControllableOn (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) 0 1 ∧
    paperGramianErroneous (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) 0 1 =
      (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -1) ∧
    (paperGramianErroneous (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) 0 1).det = 0 ∧
    ¬ IsUnit (paperGramianErroneous (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) 0 1) ∧
    ¬ (paperGramianErroneous (fun _ ↦ doubleIntegratorA)
        (fun _ ↦ doubleIntegratorB) 0 1).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -1
  have hgram : paperGramianErroneous (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) 0 1 = M := by
    rw [paperGramianErroneous_def, intervalIntegral.integral_const, sub_zero, one_smul,
      stateTransitionMatrix_doubleIntegrator_zero_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, doubleIntegratorB_apply]
  have hdet : M.det = 0 := by rw [Matrix.det_fin_two]; simp [M]
  have hnot_unit : ¬ IsUnit M := by rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  exact ⟨isContinuousControllableOn_doubleIntegrator_unit, hgram, hgram ▸ hdet,
    hgram ▸ hnot_unit, fun hpos ↦ hnot_unit ((hgram ▸ hpos).isUnit)⟩

/-- Discrepancy of the shifted sign factor $(-1)^{k+1} A^k b_i$ at $k = 0$: for the double
integrator, $K_0(t) = B$ has bottom entry $1$, whereas $(-1)^{0+1} A^0 B = -B$ has bottom entry
$-1$. -/
theorem counterexample_remark2_silvermanMeadows_sign (t : ℝ) :
    Matrix.silvermanMeadows (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) 0 t 1 0 = 1 ∧
    (((-1 : ℝ) ^ (0 + 1) • (doubleIntegratorA ^ 0 * doubleIntegratorB)) :
      Matrix (Fin 2) (Fin 1) ℝ) 1 0 = -1 ∧
    Matrix.silvermanMeadows (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) 0 t 1 0 ≠
      (((-1 : ℝ) ^ (0 + 1) • (doubleIntegratorA ^ 0 * doubleIntegratorB)) :
        Matrix (Fin 2) (Fin 1) ℝ) 1 0 := by
  refine ⟨by simp [doubleIntegratorB_apply], by simp [doubleIntegratorB_apply], ?_⟩
  simp [doubleIntegratorB_apply]; norm_num

end PropagatorAndSign

/-! ### 2. Smooth ($C^\infty$) fat-Cantor LTV system on $[0, 1]$ -/

section FatCantorSystem

private def ratEnum (k : ℕ) : ℝ := ((Classical.choose (exists_surjective_nat ℚ) k : ℚ) : ℝ)

private lemma exists_ratEnum_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ k : ℕ, ratEnum k ∈ Set.Ioo a b := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
  obtain ⟨k, hk⟩ := Classical.choose_spec (exists_surjective_nat ℚ) q
  exact ⟨k, by rw [Set.mem_Ioo, ratEnum, hk]; exact ⟨hq1, hq2⟩⟩

private def fatCantorRadius (k : ℕ) : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k

private lemma fatCantorRadius_pos (k : ℕ) : 0 < fatCantorRadius k := by
  dsimp only [fatCantorRadius]; positivity

/-- Open dense union $U = \bigcup_{k \in \mathbb{N}} (q_k - r_k, q_k + r_k)$ covering $\mathbb{Q}$
with total Lebesgue measure at most $1/4$. -/
def fatCantorOpenUnion : Set ℝ :=
  ⋃ k : ℕ, Set.Ioo (ratEnum k - fatCantorRadius k) (ratEnum k + fatCantorRadius k)

private lemma fatCantorOpenUnion_eq :
    fatCantorOpenUnion =
      ⋃ k : ℕ, Set.Ioo (ratEnum k - fatCantorRadius k) (ratEnum k + fatCantorRadius k) := by rfl

/-- Fat Cantor subset $[0, 1] \setminus U$ of positive Lebesgue measure $\ge 3/4$ and empty
interior. -/
def fatCantorSet : Set ℝ := Set.Icc (0 : ℝ) 1 \ fatCantorOpenUnion

/-- Definitional formula for `fatCantorSet`. -/
theorem fatCantorSet_def : fatCantorSet = Set.Icc (0 : ℝ) 1 \ fatCantorOpenUnion := by rfl

/-- `fatCantorSet` is compact. -/
theorem isCompact_fatCantorSet : IsCompact fatCantorSet :=
  isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-- `fatCantorSet` has empty interior in $\mathbb{R}$. -/
theorem interior_fatCantorSet_eq_empty : interior fatCantorSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨k, hk⟩ := exists_ratEnum_mem_Ioo (by linarith : t - ε < t + ε)
  have hmem : ratEnum k ∈ fatCantorSet := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  rw [fatCantorSet_def, Set.mem_sdiff, fatCantorOpenUnion_eq, Set.mem_iUnion] at hmem
  exact hmem.2 ⟨k, by linarith [fatCantorRadius_pos k], by linarith [fatCantorRadius_pos k]⟩

private lemma volume_fatCantorOpenUnion_le :
    MeasureTheory.volume fatCantorOpenUnion ≤ ENNReal.ofReal (1 / 4) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩
  calc MeasureTheory.volume fatCantorOpenUnion
      ≤ ∑' k : ℕ, MeasureTheory.volume
          (Set.Ioo (ratEnum k - fatCantorRadius k) (ratEnum k + fatCantorRadius k)) :=
        MeasureTheory.measure_iUnion_le _
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        congr 1; ext k; rw [Real.volume_Ioo]; congr 1; dsimp only [fatCantorRadius]; ring
    _ = ENNReal.ofReal (∑' k : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one hhalf.1 hhalf.2).mul_left _)).symm
    _ = ENNReal.ofReal (1 / 4) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hhalf.1 hhalf.2]; norm_num

/-- `fatCantorSet ∩ (0, 1)` has Lebesgue measure at least $3/4$ (hence strictly positive). -/
theorem volume_fatCantorSet_inter_Ioo_ge :
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (fatCantorSet ∩ Set.Ioo (0 : ℝ) 1) := by
  have heq : fatCantorSet ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 \ fatCantorOpenUnion := by
    ext t; simp only [fatCantorSet_def, Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨_, htU⟩, htIoo⟩ ↦ ⟨htIoo, htU⟩,
      fun ⟨htIoo, htU⟩ ↦ ⟨⟨Ioo_subset_Icc_self htIoo, htU⟩, htIoo⟩⟩
  rw [heq]
  have h1 : (1 : ℝ≥0∞) ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 \ fatCantorOpenUnion) +
      MeasureTheory.volume fatCantorOpenUnion := by
    rw [show (1 : ℝ≥0∞) = MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) by simp [Real.volume_Ioo]]
    exact (MeasureTheory.measure_mono fun x hx ↦ by
      by_cases h : x ∈ fatCantorOpenUnion <;> simp [hx, h]).trans
      (MeasureTheory.measure_union_le _ _)
  have h2 := h1.trans (add_le_add_right volume_fatCantorOpenUnion_le _)
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2

/-- `fatCantorSet` has Lebesgue measure at least $3/4$. -/
theorem volume_fatCantorSet_ge :
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume fatCantorSet :=
  volume_fatCantorSet_inter_Ioo_ge.trans (MeasureTheory.measure_mono Set.inter_subset_left)

private def unitBump (x : ℝ) : ℝ := expNegInvGlue (x + 1) * expNegInvGlue (1 - x)

private lemma contDiff_unitBump : ContDiff ℝ (⊤ : ℕ∞) unitBump :=
  (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma unitBump_nonneg (x : ℝ) : 0 ≤ unitBump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma unitBump_pos_iff (x : ℝ) : 0 < unitBump x ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  dsimp only [unitBump]
  refine ⟨fun hpos ↦ ?_, fun ⟨h1, h2⟩ ↦ mul_pos (expNegInvGlue.pos_of_pos (by linarith))
    (expNegInvGlue.pos_of_pos (by linarith))⟩
  by_contra hmem; rw [Set.mem_Ioo, not_and_or] at hmem; rcases hmem with h1 | h2
  · rw [expNegInvGlue.zero_of_nonpos (by linarith [not_lt.mp h1] : x + 1 ≤ 0), zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · rw [expNegInvGlue.zero_of_nonpos (by linarith [not_lt.mp h2] : 1 - x ≤ 0), mul_zero] at hpos
    exact lt_irrefl 0 hpos

private def scaledBump (k : ℕ) (t : ℝ) : ℝ := unitBump ((t - ratEnum k) / fatCantorRadius k)

private lemma contDiff_scaledBump (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (scaledBump k) :=
  contDiff_unitBump.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma hasCompactSupport_scaledBump (k : ℕ) : HasCompactSupport (scaledBump k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := ratEnum k - fatCantorRadius k) (b := ratEnum k + fatCantorRadius k))
    fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := (unitBump_pos_iff _).mp
    (lt_of_le_of_ne (unitBump_nonneg _) (Ne.symm (Function.mem_support.mp ht)))
  have hr := fatCantorRadius_pos k
  rw [lt_div_iff₀ hr] at h1; rw [div_lt_iff₀ hr] at h2; exact ⟨by linarith, by linarith⟩

private def bumpBound (k : ℕ) : ℝ :=
  Classical.choose ((hasCompactSupport_scaledBump k).exists_bound_iteratedFDeriv
    (contDiff_scaledBump k) k)

private lemma bumpBound_spec (k : ℕ) :
    0 ≤ bumpBound k ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j (scaledBump k) t‖ ≤ bumpBound k :=
  Classical.choose_spec ((hasCompactSupport_scaledBump k).exists_bound_iteratedFDeriv
    (contDiff_scaledBump k) k)

private def bumpWeight (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k / (bumpBound k + 1)

private lemma bumpWeight_pos (k : ℕ) : 0 < bumpWeight k := by
  dsimp only [bumpWeight]; have _ : 0 < bumpBound k + 1 := by linarith [(bumpBound_spec k).1]
  positivity

private def bumpTerm (k : ℕ) (t : ℝ) : ℝ := bumpWeight k * scaledBump k t

private lemma contDiff_bumpTerm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpTerm k) :=
  contDiff_const.mul (contDiff_scaledBump k)

private lemma bumpTerm_nonneg (k : ℕ) (t : ℝ) : 0 ≤ bumpTerm k t :=
  mul_nonneg (bumpWeight_pos k).le (unitBump_nonneg _)

private lemma bumpTerm_pos_iff (k : ℕ) (t : ℝ) :
    0 < bumpTerm k t ↔
      t ∈ Set.Ioo (ratEnum k - fatCantorRadius k) (ratEnum k + fatCantorRadius k) := by
  dsimp only [bumpTerm, scaledBump]
  rw [mul_pos_iff_of_pos_left (bumpWeight_pos k), unitBump_pos_iff]
  have hr := fatCantorRadius_pos k; rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma norm_iteratedFDeriv_bumpTerm_le {j k : ℕ} (hjk : j ≤ k) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (bumpTerm k) t‖ ≤ (1 / 2 : ℝ) ^ k := by
  have heq : bumpTerm k = fun s ↦ bumpWeight k • scaledBump k s := rfl
  rw [heq, iteratedFDeriv_const_smul_apply'
      ((contDiff_scaledBump k).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (bumpWeight_pos k).le]
  refine (mul_le_mul_of_nonneg_left ((bumpBound_spec k).2 j hjk t) (bumpWeight_pos k).le).trans ?_
  dsimp only [bumpWeight]; have hden : 0 < bumpBound k + 1 := by linarith [(bumpBound_spec k).1]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

private lemma summable_bumpTerm (t : ℝ) : Summable (fun k : ℕ ↦ bumpTerm k t) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k ↦ bumpTerm_nonneg k t) (fun k ↦ ?_) hgeom
  have h0 := norm_iteratedFDeriv_bumpTerm_le (Nat.zero_le k) t
  rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (bumpTerm_nonneg k t)] at h0

/-- Smooth nonnegative function $b : \mathbb{R} \to \mathbb{R}$ vanishing precisely outside
`fatCantorOpenUnion` (so its zero set on $[0, 1]$ is `fatCantorSet`). -/
def fatCantorBump (t : ℝ) : ℝ := ∑' k : ℕ, bumpTerm k t

/-- Nonnegativity of `fatCantorBump`. -/
theorem fatCantorBump_nonneg (t : ℝ) : 0 ≤ fatCantorBump t :=
  tsum_nonneg fun k ↦ bumpTerm_nonneg k t

/-- Smoothness ($C^\infty$) of `fatCantorBump` on $\mathbb{R}$. -/
theorem contDiff_fatCantorBump : ContDiff ℝ (⊤ : ℕ∞) fatCantorBump := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine contDiff_tsum_of_eventually (v := fun _ k ↦ (1 / 2 : ℝ) ^ k) contDiff_bumpTerm
    (fun _ _ ↦ hgeom) fun j _ ↦ ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  exact ⟨j, fun k hjk t ↦ norm_iteratedFDeriv_bumpTerm_le hjk t⟩

/-- `fatCantorBump t` is strictly positive if and only if `t ∈ fatCantorOpenUnion`. -/
theorem fatCantorBump_pos_iff (t : ℝ) : 0 < fatCantorBump t ↔ t ∈ fatCantorOpenUnion := by
  rw [fatCantorOpenUnion_eq, Set.mem_iUnion]; change (0 < ∑' k : ℕ, bumpTerm k t) ↔ _
  refine ⟨fun hpos ↦ ?_, fun ⟨k, hk⟩ ↦ (summable_bumpTerm t).tsum_pos
    (fun j ↦ bumpTerm_nonneg j t) k ((bumpTerm_pos_iff k t).mpr hk)⟩
  by_contra hall; push Not at hall
  have hzero : ∀ k : ℕ, bumpTerm k t = 0 := fun k ↦
    le_antisymm (not_lt.mp fun hk ↦ hall k ((bumpTerm_pos_iff k t).mp hk)) (bumpTerm_nonneg k t)
  simp_rw [hzero, tsum_zero] at hpos; exact lt_irrefl 0 hpos

/-- `fatCantorBump t = 0` if and only if `t ∉ fatCantorOpenUnion`. -/
theorem fatCantorBump_eq_zero_iff (t : ℝ) : fatCantorBump t = 0 ↔ t ∉ fatCantorOpenUnion := by
  rw [← fatCantorBump_pos_iff]
  exact ⟨fun h0 hp ↦ hp.ne' h0, fun hn ↦ le_antisymm (not_lt.mp hn) (fatCantorBump_nonneg t)⟩

/-- On $[0, 1]$, the zero locus of `fatCantorBump` equals `fatCantorSet`. -/
theorem zeroLocus_fatCantorBump_Icc :
    {t ∈ Set.Icc (0 : ℝ) 1 | fatCantorBump t = 0} = fatCantorSet := by
  ext t; simp only [Set.mem_ofPred_eq, fatCantorBump_eq_zero_iff, fatCantorSet_def, Set.mem_sdiff]

private lemma exists_pos_fatCantorBump_on_Ioo {t' t'' : ℝ} (ht : t' < t'') :
    ∃ s ∈ Set.Ioo t' t'', 0 < fatCantorBump s := by
  obtain ⟨k, hk⟩ := exists_ratEnum_mem_Ioo ht
  refine ⟨ratEnum k, hk, (fatCantorBump_pos_iff _).mpr ?_⟩
  rw [fatCantorOpenUnion_eq, Set.mem_iUnion]
  exact ⟨k, by linarith [fatCantorRadius_pos k], by linarith [fatCantorRadius_pos k]⟩

private lemma integral_pos_of_continuous_nonneg_exists_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_cont : Continuous f) (hf_nn : ∀ s, 0 ≤ f s)
    (hex : ∃ s₀ ∈ Set.Ioo a b, 0 < f s₀) : 0 < ∫ s in a..b, f s := by
  have hnn : 0 ≤ ∫ s in a..b, f s := intervalIntegral.integral_nonneg hab.le fun s _ ↦ hf_nn s
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  obtain ⟨s₀, hs₀, hfs₀⟩ := hex
  have hae0 : f =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Eventually.of_forall hf_nn) (hf_cont.intervalIntegrable a b)).mp hzero.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hf_cont.continuousAt.eventually (Ioi_mem_nhds hfs₀)).and (Ioo_mem_nhds hs₀.1 hs₀.2))
  have hsub : Set.Ioo (s₀ - δ) (s₀ + δ) ⊆ {r : ℝ | ¬(r ∈ Set.Ioc a b → f r = 0)} := fun r hr ↦ by
    obtain ⟨hfr, hrIoo⟩ := @hδ r
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact fun h ↦ hfr.ne' (h (Set.Ioo_subset_Ioc_self hrIoo))
  have hnull : volume {r : ℝ | ¬(r ∈ Set.Ioc a b → f r = 0)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp hae0)
  have hpos_vol : 0 < volume (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact ((measure_mono hsub).trans_eq hnull).not_gt hpos_vol

/-- Strict positivity of $\int_0^1 b(s)\,ds$ for `fatCantorBump`. -/
theorem integral_fatCantorBump_pos : 0 < ∫ s in (0 : ℝ)..1, fatCantorBump s :=
  integral_pos_of_continuous_nonneg_exists_pos zero_lt_one contDiff_fatCantorBump.continuous
    fatCantorBump_nonneg (exists_pos_fatCantorBump_on_Ioo zero_lt_one)

/-- Strict positivity of $\int_{t'}^{t''} b(s)^2\,ds$ whenever $t' < t''$. -/
theorem integral_fatCantorBump_sq_pos {t' t'' : ℝ} (ht : t' < t'') :
    0 < ∫ s in t'..t'', (fatCantorBump s) ^ 2 := by
  obtain ⟨s₀, hs₀, hpos⟩ := exists_pos_fatCantorBump_on_Ioo ht
  exact integral_pos_of_continuous_nonneg_exists_pos ht (contDiff_fatCantorBump.continuous.pow 2)
    (fun _ ↦ sq_nonneg _) ⟨s₀, hs₀, sq_pos_of_pos hpos⟩

/-- Zero $1 \times 1$ state matrix $A(t) \equiv 0$ for the smooth fat-Cantor LTV system. -/
def fatCantorA : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional formula for `fatCantorA`. -/
theorem fatCantorA_def : fatCantorA = (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Smooth $1 \times 1$ input matrix $B(t) = (b(t))$ for the fat-Cantor LTV system. -/
def fatCantorB (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ fatCantorBump t

/-- Definitional formula for `fatCantorB`. -/
theorem fatCantorB_def (t : ℝ) :
    fatCantorB t = Matrix.of fun (_ _ : Fin 1) ↦ fatCantorBump t := by rfl

/-- Entrywise evaluation of `fatCantorB`. -/
@[simp, grind =] theorem fatCantorB_apply (t : ℝ) (i j : Fin 1) :
    fatCantorB t i j = fatCantorBump t := by rfl

/-- Smoothness ($C^\infty$) of `fatCantorA`. -/
theorem contDiff_fatCantorA : ContDiff ℝ (⊤ : ℕ∞) fatCantorA := contDiff_const

/-- Smoothness ($C^\infty$) of `fatCantorB`. -/
theorem contDiff_fatCantorB : ContDiff ℝ (⊤ : ℕ∞) fatCantorB :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun c ↦ Matrix.of fun _ _ ↦ c, map_add' := fun _ _ ↦ by ext; rfl,
      map_smul' := fun _ _ ↦ by ext; rfl }).contDiff.comp contDiff_fatCantorBump

private lemma stateTransitionMatrix_fatCantorA (t s : ℝ) :
    Matrix.stateTransitionMatrix fatCantorA t s = 1 := by
  rw [fatCantorA_def, show (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) = fun _ ↦ 0 by rfl,
    Matrix.stateTransitionMatrix_const, smul_zero, NormedSpace.exp_zero]

/-- Component-wise controllability of `(fatCantorA, fatCantorB)` on every nontrivial subinterval
$[t', t'']$ ($t' < t''$). -/
theorem isComponentControllableOn_fatCantor {t' t'' : ℝ} (ht : t' < t'') :
    IsComponentControllableOn fatCantorA fatCantorB 0 t' t'' := by
  rw [isComponentControllableOn_iff, show (fun t ↦ Matrix.replicateCol (Fin 1)
      (inputCol fatCantorB 0 t)) = fatCantorB by ext; simp,
    Matrix.isContinuousControllableOn_iff_posDef_timeVaryingGramian
      contDiff_fatCantorA.continuous contDiff_fatCantorB.continuous ht.le]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isSymm_timeVaryingGramian fatCantorA fatCantorB t' t'', fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; rw [Subsingleton.elim i 0, h0]; rfl)
  rw [star_trivial, Matrix.dotProduct_timeVaryingGramian_mulVec
    contDiff_fatCantorA.continuous contDiff_fatCantorB.continuous t' t'' x]
  have hcongr : (∫ s in t'..t'',
      ((fatCantorB s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix fatCantorA t' s)ᵀ *ᵥ x)) ⬝ᵥ
        ((fatCantorB s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix fatCantorA t' s)ᵀ *ᵥ x))) =
      (x 0) ^ 2 * ∫ s in t'..t'', (fatCantorBump s) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [stateTransitionMatrix_fatCantorA, Matrix.transpose_one, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]; ring
  rw [hcongr]; exact mul_pos (sq_pos_of_ne_zero hx0) (integral_fatCantorBump_sq_pos ht)

/-! ### 3. Counterexamples to Theorems 3 (`thm:gap&bbang`) and 4 (`theo:crit`) -/

private lemma integrable_control_coord0 (u : ControlSpace 1) :
    Integrable (fun s ↦ u s 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp_memLp'
    (Lp.memLp u)).integrable one_le_two

private lemma duhamelTerminalState_fatCantor_apply (u : ControlSpace 1) :
    duhamelTerminalState fatCantorA fatCantorB u 0 =
      ∫ s in (0 : ℝ)..1, fatCantorBump s * u s 0 := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hbm := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrable_control_coord0 u)).continuousOn_smul
    contDiff_fatCantorBump.continuous.continuousOn
  let s0 := (LinearMap.single ℝ (fun _ : Fin 1 ↦ ℝ) 0).toContinuousLinearMap
  have hint : IntervalIntegrable
      (fun s ↦ Matrix.stateTransitionMatrix fatCantorA 1 s *ᵥ (fatCantorB s *ᵥ ⇑(u s)))
      volume 0 1 := by
    rw [show (fun s ↦ Matrix.stateTransitionMatrix fatCantorA 1 s *ᵥ (fatCantorB s *ᵥ ⇑(u s))) =
        fun s ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 (fatCantorBump s • u s 0) by
      ext s i; rw [Subsingleton.elim i 0, stateTransitionMatrix_fatCantorA, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct]]
    exact ⟨s0.integrable_comp hbm.1, s0.integrable_comp hbm.2⟩
  change proj0 (duhamelTerminalState fatCantorA fatCantorB u) = _
  rw [duhamelTerminalState_def, ← proj0.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ContinuousLinearMap.proj_apply, stateTransitionMatrix_fatCantorA, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct]

private def fatCantorTargetAff (target : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  let L : (Fin 1 → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p k ↦ if k = 0 then p.1 0 else p.2 0
      map_add' := fun p q ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c p ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl }
  { toFun := fun p ↦ L p - fun k ↦ if k = 0 then 0 else target, linear := L,
    map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }

private lemma mem_setA_fatCantorTargetAff_iff (target : ℝ) (u : ControlSpace 1) :
    u ∈ setA fatCantorA fatCantorB (fatCantorTargetAff target) ↔
      duhamelTerminalState fatCantorA fatCantorB u 0 = target := by
  rw [mem_setA_iff_exists_duhamel contDiff_fatCantorA.continuous contDiff_fatCantorB.continuous,
    stateTransitionMatrix_fatCantorA]
  refine ⟨fun ⟨x₀, hφ⟩ ↦ ?_,
    fun hdu ↦ ⟨0, by ext k; fin_cases k <;> simp [fatCantorTargetAff, hdu]⟩⟩
  have h0 := congrFun hφ 0; have h1 := congrFun hφ 1
  simp only [fatCantorTargetAff, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Fin.isValue, ↓reduceIte, sub_zero, one_ne_zero, Matrix.one_mulVec,
    Pi.add_apply, Pi.zero_apply] at h0 h1
  linarith

private def fatCantorUBFun (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if 0 < fatCantorBump t then (1 : ℝ) else 0

private lemma memLp_fatCantorUBFun :
    MemLp fatCantorUBFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hmeas : Measurable fatCantorUBFun :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Measurable.ite
        (isOpen_Ioi.measurableSet.preimage contDiff_fatCantorBump.continuous.measurable)
        measurable_const measurable_const)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  rw [← sq_le_one_iff₀ (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Finset.univ_unique,
    Finset.sum_singleton]
  change ‖if 0 < fatCantorBump t then (1 : ℝ) else 0‖ ^ 2 ≤ 1; split_ifs <;> norm_num

private def fatCantorUB : ControlSpace 1 := memLp_fatCantorUBFun.toLp fatCantorUBFun

private lemma fatCantorUB_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
    fatCantorUB t 0 = if 0 < fatCantorBump t then 1 else 0 := by
  filter_upwards [memLp_fatCantorUBFun.coeFn_toLp] with t ht
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht

private lemma fatCantorUB_mem_symmBox_one : fatCantorUB ∈ symmBox 1 := by
  rw [mem_symmBox_iff]; filter_upwards [fatCantorUB_ae] with t ht i
  rw [Subsingleton.elim i 0, ht]; split_ifs <;> norm_num

private lemma duhamelTerminalState_fatCantorUB :
    duhamelTerminalState fatCantorA fatCantorB fatCantorUB 0 =
      ∫ s in (0 : ℝ)..1, fatCantorBump s := by
  rw [duhamelTerminalState_fatCantor_apply]; refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [fatCantorUB_ae] with s hs; rw [hs]; split_ifs with hpos
  · exact mul_one _
  · rw [mul_zero, le_antisymm (not_lt.mp hpos) (fatCantorBump_nonneg s)]

private def fatCantorBumpControlFun (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ fatCantorBump t

private lemma memLp_fatCantorBumpControlFun :
    MemLp fatCantorBumpControlFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun _ ↦ contDiff_fatCantorBump.continuous)).continuousOn
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def fatCantorBumpControl : ControlSpace 1 :=
  memLp_fatCantorBumpControlFun.toLp fatCantorBumpControlFun

private lemma fatCantorBumpControl_ae :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), fatCantorBumpControl t 0 = fatCantorBump t := by
  filter_upwards [memLp_fatCantorBumpControlFun.coeFn_toLp] with t ht
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht

private lemma duhamelTerminalState_fatCantor_le_of_mem_symmBox {a : ℝ}
    {u : ControlSpace 1} (hu : u ∈ symmBox a) :
    duhamelTerminalState fatCantorA fatCantorB u 0 ≤
      a * ∫ s in (0 : ℝ)..1, fatCantorBump s := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [duhamelTerminalState_fatCantor_apply, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hb_mem : MemLp fatCantorBump 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    contDiff_fatCantorBump.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine integral_mono_ae (hb_mem.integrable_mul (proj0.comp_memLp' (Lp.memLp u)))
    ((hb_mem.integrable one_le_two).const_mul a) ?_
  filter_upwards [(mem_symmBox_iff a u).mp hu] with s hs
  linarith [mul_le_mul_of_nonneg_left (hs 0).2 (fatCantorBump_nonneg s),
    mul_comm (fatCantorBump s) a]

private lemma not_ae_of_volume_ge {P : ℝ → Prop}
    (hge : ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ P t}) :
    ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), P t) := fun hae ↦ by
  have h0 : MeasureTheory.volume {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ P t} = 0 := by
    rw [show {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ P t} = {t : ℝ | ¬(t ∈ Set.Ioo (0 : ℝ) 1 → P t)} by
      ext t; simp only [Set.mem_ofPred_eq, not_imp]]
    exact ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae)
  exact ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4)).trans_le hge).ne' h0

/-- **Smooth ($C^\infty$) LTV counterexample to almost-everywhere bang-bang best approximation
without real-analyticity**: `(fatCantorA, fatCantorB)` is $C^\infty$ and component-wise
controllable on every nontrivial subinterval $[t', t''] \subseteq [0, 1]$, the problem with
symmetric box $\mathcal{B}_1$ and terminal target $2 \int_0^1 b(s)\,ds$ is infeasible with
nonempty $\mathcal{A}$, and `(uA, uB)` is a best approximation pair, yet $u_{\mathcal{B}}$ differs
from the $\pm 1$ gap-sign formula on a subset of $(0, 1)$ of Lebesgue measure at least $3/4$. -/
theorem counterexample_thm3_not_ae_bangBang :
    ∃ (φ : (Fin 1 → ℝ) × (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) (uA uB : ControlSpace 1),
      ContDiff ℝ (⊤ : ℕ∞) fatCantorA ∧ ContDiff ℝ (⊤ : ℕ∞) fatCantorB ∧
      (∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 →
        IsComponentControllableOn fatCantorA fatCantorB 0 t' t'') ∧
      (setA fatCantorA fatCantorB φ).Nonempty ∧
      ¬ IsFeasible fatCantorA fatCantorB φ (fun _ _ ↦ -1) (fun _ _ ↦ 1) ∧
      IsBestApproxPair fatCantorA fatCantorB φ (fun _ _ ↦ -1) (fun _ _ ↦ 1) uA uB ∧
      ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume
        {t ∈ Set.Ioo (0 : ℝ) 1 |
          uB t 0 ≠ (if 0 ≤ gapVector uA uB t 0 then (1 : ℝ) else -1)} ∧
      ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          uB t 0 = if 0 ≤ gapVector uA uB t 0 then (1 : ℝ) else -1) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let I : ℝ := ∫ s in (0 : ℝ)..1, fatCantorBump s
  let J : ℝ := ∫ s in (0 : ℝ)..1, (fatCantorBump s) ^ 2
  have hI_pos : 0 < I := integral_fatCantorBump_pos
  have hJ_pos : 0 < J := integral_fatCantorBump_sq_pos zero_lt_one
  let φ := fatCantorTargetAff (2 * I); let c : ℝ := I / J
  have hc_pos : 0 < c := div_pos hI_pos hJ_pos
  let uB : ControlSpace 1 := fatCantorUB; let uA : ControlSpace 1 := uB + c • fatCantorBumpControl
  have hA_c := contDiff_fatCantorA.continuous; have hB_c := contDiff_fatCantorB.continuous
  have hdu_bump : duhamelTerminalState fatCantorA fatCantorB fatCantorBumpControl 0 = J := by
    rw [duhamelTerminalState_fatCantor_apply]; refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [fatCantorBumpControl_ae] with s hs; rw [hs, sq]
  have huA_mem : uA ∈ setA fatCantorA fatCantorB φ := by
    rw [mem_setA_fatCantorTargetAff_iff]
    have hlin : duhamelTerminalState fatCantorA fatCantorB uA =
        duhamelTerminalState fatCantorA fatCantorB uB +
          c • duhamelTerminalState fatCantorA fatCantorB fatCantorBumpControl := by
      rw [← duhamelControlOp_apply hA_c hB_c, ← duhamelControlOp_apply hA_c hB_c,
        ← duhamelControlOp_apply hA_c hB_c]; dsimp only [uA]; rw [map_add, map_smul]
    rw [congrFun hlin 0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      duhamelTerminalState_fatCantorUB, hdu_bump]
    change I + c * J = 2 * I; dsimp only [c]; field_simp [hJ_pos.ne']; ring
  have huB_mem : uB ∈ setB (fun _ _ ↦ -1) (fun _ _ ↦ 1) := by
    simpa [symmBox_def] using fatCantorUB_mem_symmBox_one
  have hInfeas : ¬ IsFeasible fatCantorA fatCantorB φ (fun _ _ ↦ -1) (fun _ _ ↦ 1) := by
    rw [isFeasible_iff]; rintro ⟨u, huA', huB'⟩
    linarith [(mem_setA_fatCantorTargetAff_iff (2 * I) u).mp huA',
      duhamelTerminalState_fatCantor_le_of_mem_symmBox (by rwa [symmBox_def])]
  have hBest : IsBestApproxPair fatCantorA fatCantorB φ (fun _ _ ↦ -1) (fun _ _ ↦ 1) uA uB := by
    rw [isBestApproxPair_iff_inner_nonneg]; refine ⟨huA_mem, huB_mem, fun wA hwA wB hwB ↦ ?_⟩
    have hwA_eq := (mem_setA_fatCantorTargetAff_iff (2 * I) wA).mp hwA
    have huA_eq := (mem_setA_fatCantorTargetAff_iff (2 * I) uA).mp huA_mem
    have hint_eq : ∀ z : ControlSpace 1, inner ℝ (c • fatCantorBumpControl) z =
        c * duhamelTerminalState fatCantorA fatCantorB z 0 := fun z ↦ by
      rw [MeasureTheory.L2.inner_def, duhamelTerminalState_fatCantor_apply,
        intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c fatCantorBumpControl, fatCantorBumpControl_ae] with t hsm hb
      have h0 : (c • fatCantorBumpControl) t 0 = c * fatCantorBump t := by
        simpa [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hb] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsm
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Finset.univ_unique, Finset.sum_singleton]
      change z t 0 * (c • fatCantorBumpControl) t 0 = c * (fatCantorBump t * z t 0); rw [h0]; ring
    rw [show (wA - wB) - (uA - uB) = (wA - uA) + (uB - wB) by abel,
      show uA - uB = c • fatCantorBumpControl from add_sub_cancel_left uB _,
      inner_add_right, hint_eq (wA - uA), hint_eq (uB - wB)]
    have hdu_wA_uA : duhamelTerminalState fatCantorA fatCantorB (wA - uA) 0 = 0 := by
      have hsub_du : duhamelTerminalState fatCantorA fatCantorB (wA - uA) =
          duhamelTerminalState fatCantorA fatCantorB wA -
            duhamelTerminalState fatCantorA fatCantorB uA := by
        rw [← duhamelControlOp_apply hA_c hB_c, ← duhamelControlOp_apply hA_c hB_c,
          ← duhamelControlOp_apply hA_c hB_c, map_sub]
      rw [congrFun hsub_du 0, Pi.sub_apply, hwA_eq, huA_eq, sub_self]
    have hdu_uB_wB : 0 ≤ duhamelTerminalState fatCantorA fatCantorB (uB - wB) 0 := by
      rw [duhamelTerminalState_fatCantor_apply, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_nonneg_of_ae ?_
      filter_upwards [Lp.coeFn_sub uB wB, fatCantorUB_ae, (mem_setB_iff _ _ wB).mp hwB]
        with t hsub huBt hwBt
      change 0 ≤ fatCantorBump t * (uB - wB) t 0
      have hdiff : (uB - wB) t 0 = uB t 0 - wB t 0 := by
        simpa [Pi.sub_apply, PiLp.sub_apply] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsub
      rw [hdiff, huBt]; split_ifs with hpos
      · exact mul_nonneg hpos.le (sub_nonneg.mpr (hwBt 0).2)
      · rw [le_antisymm (not_lt.mp hpos) (fatCantorBump_nonneg t), zero_mul]
    nlinarith [hc_pos]
  have hgap_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      gapVector uA uB t 0 = c * fatCantorBump t := by
    rw [show gapVector uA uB = c • fatCantorBumpControl by
      rw [gapVector_apply]; exact add_sub_cancel_left uB _]
    filter_upwards [Lp.coeFn_smul c fatCantorBumpControl, fatCantorBumpControl_ae] with t hsm hb
    simpa [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hb] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsm
  have hsub_bad : ∀ᵐ t ∂volume, t ∈ fatCantorSet ∩ Set.Ioo (0 : ℝ) 1 →
      t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
        uB t 0 ≠ (if 0 ≤ gapVector uA uB t 0 then (1 : ℝ) else -1)} := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (fatCantorUB_ae.and hgap_ae)]
      with t ht ⟨htFC, htIoo⟩
    obtain ⟨huBt, hgt⟩ := ht htIoo; rw [fatCantorSet_def, Set.mem_sdiff] at htFC
    refine ⟨htIoo, ?_⟩; rw [huBt, hgt, (fatCantorBump_eq_zero_iff t).mpr htFC.2]; norm_num
  have hvol_bad := volume_fatCantorSet_inter_Ioo_ge.trans (MeasureTheory.measure_mono_ae hsub_bad)
  exact ⟨φ, uA, uB, contDiff_fatCantorA, contDiff_fatCantorB,
    fun _ _ _ ht _ ↦ isComponentControllableOn_fatCantor ht, ⟨uA, huA_mem⟩,
    hInfeas, hBest, hvol_bad, not_ae_of_volume_ge hvol_bad⟩

/-- **Smooth ($C^\infty$) LTV counterexample to almost-everywhere bang-bang critical feasibility
without real-analyticity**: `(fatCantorA, fatCantorB)` is $C^\infty$ and component-wise
controllable on every nontrivial subinterval $[t', t''] \subseteq [0, 1]$, the problem with
terminal target $\int_0^1 b(s)\,ds > 0$ has positive critical bound $a_c = 1$, and `u` is
critically feasible, yet for *every* adjoint solution $\lambda$ on $[0, 1]$, $u$ differs from the
$\pm 1$ switching-sign formula on a subset of $(0, 1)$ of Lebesgue measure at least $3/4$. -/
theorem counterexample_thm4_not_ae_bangBang :
    ∃ (φ : (Fin 1 → ℝ) × (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) (u : ControlSpace 1),
      ContDiff ℝ (⊤ : ℕ∞) fatCantorA ∧ ContDiff ℝ (⊤ : ℕ∞) fatCantorB ∧
      (∀ t' t'', 0 ≤ t' → t' < t'' → t'' ≤ 1 →
        IsComponentControllableOn fatCantorA fatCantorB 0 t' t'') ∧
      criticalBound fatCantorA fatCantorB φ = 1 ∧
      IsCriticallyFeasible fatCantorA fatCantorB φ 1 u ∧
      ∀ lmd : ℝ → Fin 1 → ℝ, IsAdjointSolution fatCantorA lmd →
        ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume
          {t ∈ Set.Ioo (0 : ℝ) 1 |
            u t 0 ≠ (if ((fatCantorB t)ᵀ *ᵥ lmd t) 0 ≤ 0 then (1 : ℝ) else -1)} ∧
        ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
            u t 0 = if ((fatCantorB t)ᵀ *ᵥ lmd t) 0 ≤ 0 then (1 : ℝ) else -1) := by
  let I : ℝ := ∫ s in (0 : ℝ)..1, fatCantorBump s
  have hI_pos : 0 < I := integral_fatCantorBump_pos
  let φ := fatCantorTargetAff I; let u : ControlSpace 1 := fatCantorUB
  have huA : u ∈ setA fatCantorA fatCantorB φ :=
    (mem_setA_fatCantorTargetAff_iff I u).mpr duhamelTerminalState_fatCantorUB
  have huB : u ∈ symmBox 1 := fatCantorUB_mem_symmBox_one
  have hcrit : criticalBound fatCantorA fatCantorB φ = 1 := by
    rw [criticalBound_def]
    refine le_antisymm
      (csInf_le ⟨0, fun _ ha ↦ ha.1⟩ ⟨zero_le_one, u, huA, huB⟩)
      (le_csInf ⟨1, zero_le_one, u, huA, huB⟩ fun a ⟨_, w, hwA, hwB⟩ ↦ ?_)
    nlinarith [(mem_setA_fatCantorTargetAff_iff I w).mp hwA,
      duhamelTerminalState_fatCantor_le_of_mem_symmBox hwB, hI_pos]
  have hcf : IsCriticallyFeasible fatCantorA fatCantorB φ 1 u :=
    (isCriticallyFeasible_iff fatCantorA fatCantorB φ 1 u).mpr ⟨hcrit.symm, huA, huB⟩
  refine ⟨φ, u, contDiff_fatCantorA, contDiff_fatCantorB,
    fun _ _ _ ht _ ↦ isComponentControllableOn_fatCantor ht, hcrit, hcf, fun lmd _ ↦ ?_⟩
  have hsub_bad : ∀ᵐ t ∂volume, t ∈ fatCantorSet ∩ Set.Ioo (0 : ℝ) 1 →
      t ∈ {t ∈ Set.Ioo (0 : ℝ) 1 |
        u t 0 ≠ (if ((fatCantorB t)ᵀ *ᵥ lmd t) 0 ≤ 0 then (1 : ℝ) else -1)} := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp fatCantorUB_ae]
      with t huBt ⟨htFC, htIoo⟩
    rw [fatCantorSet_def, Set.mem_sdiff] at htFC
    refine ⟨htIoo, ?_⟩; rw [huBt htIoo, (fatCantorBump_eq_zero_iff t).mpr htFC.2]
    simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> norm_num
  have hvol_bad := volume_fatCantorSet_inter_Ioo_ge.trans (MeasureTheory.measure_mono_ae hsub_bad)
  exact ⟨hvol_bad, not_ae_of_volume_ge hvol_bad⟩

end FatCantorSystem

/-! ### 4. Errata 3 & 4: Double integrator sign restrictions and Theorem 5(b) $t_c = 0$ branch -/

section DoubleIntegratorSignCounterexamples

private lemma ae_uIoc_of_ae_Ioo_ce {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → P t := by
  rwa [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma integral_affine_ce (a b c₀ c₁ : ℝ) :
    (∫ s in a..b, (c₀ + c₁ * s)) = c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ c₁ * s) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]; ring

private lemma diPiecewiseControl_moments_ce {r t_c : ℝ} (ht_c : t_c ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, diPiecewiseControl r t_c s 0) = r * (2 * t_c - 1) ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * diPiecewiseControl r t_c s 0) =
      r * (-t_c ^ 2 + 2 * t_c - 1 / 2) := by
  let f : ℝ → ℝ := fun s ↦ if s < t_c then r else -r
  have hae := ae_uIoc_of_ae_Ioo_ce (coeFn_diPiecewiseControl r t_c)
  have hf_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable f volume a b := fun a b hab ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
    exact (MemLp.of_bound (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable |r|
      (Eventually.of_forall fun _ ↦ by dsimp [f]; split_ifs <;> simp)).integrable one_le_two
  have hg_int : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun s ↦ (1 - s) * f s) volume a b := fun a b hab ↦ by
    simpa only [smul_eq_mul] using (hf_int a b hab).continuousOn_smul
      (f := fun s : ℝ ↦ 1 - s) (continuous_const.sub continuous_id).continuousOn
  have hae_lt : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t_c → f s = r := by
    rw [Set.uIoc_of_le ht_c.1, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; simp only [f, hs.2, ↓reduceIte]
  have hae_ge : ∀ᵐ s ∂volume, s ∈ Set.uIoc t_c 1 → f s = -r := by
    rw [Set.uIoc_of_le ht_c.2, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [f, not_lt.mpr hs.1.le, ↓reduceIte]
  have hg1 : (∫ s in (0 : ℝ)..t_c, (1 - s) * f s) = r * (t_c - t_c ^ 2 / 2) := by
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [hae_lt] with s hs hm; rw [hs hm]; ring :
      ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t_c → (1 - s) * f s = r + (-r) * s), integral_affine_ce]; ring
  have hg2 : (∫ s in t_c..1, (1 - s) * f s) = -r * ((1 - t_c) ^ 2 / 2) := by
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [hae_ge] with s hs hm; rw [hs hm]; ring :
      ∀ᵐ s ∂volume, s ∈ Set.uIoc t_c 1 → (1 - s) * f s = (-r) + r * s), integral_affine_ce]; ring
  refine ⟨by
    rw [intervalIntegral.integral_congr_ae hae, ← intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 t_c ht_c.1) (hf_int t_c 1 ht_c.2), intervalIntegral.integral_congr_ae hae_lt,
      intervalIntegral.integral_congr_ae hae_ge]; simp [smul_eq_mul]; ring, ?_⟩
  rw [intervalIntegral.integral_congr_ae (by filter_upwards [hae] with s hs hm; rw [hs hm] :
      ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        (1 - s) * diPiecewiseControl r t_c s 0 = (1 - s) * f s),
    ← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t_c ht_c.1)
      (hg_int t_c 1 ht_c.2), hg1, hg2]; ring

private lemma inner_control_unconstrained0_neg1 (u : ControlSpace 1) :
    inner ℝ u (diUnconstrainedOptimalControl 0 (-1) 0 0) =
      6 * (∫ s in (0 : ℝ)..1, u s 0) - 12 * ∫ s in (0 : ℝ)..1, (1 - s) * u s 0 := by
  let wA := diUnconstrainedOptimalControl 0 (-1) 0 0
  have hu_int : IntervalIntegrable (fun s ↦ u s 0) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrable_control_coord0 u)
  have hg_int : IntervalIntegrable (fun s ↦ (1 - s) * u s 0) volume 0 1 := by
    simpa only [smul_eq_mul] using hu_int.continuousOn_smul
      (f := fun s : ℝ ↦ 1 - s) (continuous_const.sub continuous_id).continuousOn
  have hae : (fun t ↦ inner ℝ (u t) (wA t)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ 6 * u t 0 - 12 * ((1 - t) * u t 0) := by
    filter_upwards [coeFn_diUnconstrainedOptimalControl 0 (-1) 0 0] with t hwt
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.univ_unique, Finset.sum_singleton]
    change wA t 0 * u t 0 = _; have hw' : wA t 0 = _ := hwt; rw [hw']; ring
  rw [MeasureTheory.L2.inner_def, integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (hu_int.const_mul 6) (hg_int.const_mul 12),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Counterexample to restricting critically feasible double-integrator controls to positive
initial sign $+a_c$**: for $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$, a critically feasible control
exists at $a_c = 1 + \sqrt{2}$, yet no control equal a.e. to `if t < t_c then a_c else -a_c`
($t_c \in [0, 1]$) belongs to $\mathcal{A}$ or is critically feasible. -/
theorem counterexample_cor1_di_sign :
    let ac := criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi 0 0 1 0)
    (∃ u_c : ControlSpace 1, IsCriticallyFeasible (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) (diBoundaryPhi 0 0 1 0) ac u_c) ∧
    ∀ t_c ∈ Set.Icc (0 : ℝ) 1, ∀ u : ControlSpace 1,
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t 0 = if t < t_c then ac else -ac) →
      u ∉ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) (diBoundaryPhi 0 0 1 0) ∧
      ¬ IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
          (diBoundaryPhi 0 0 1 0) ac u := by
  intro ac; obtain ⟨hac_eq, _, _, hcf_ex, _⟩ := di_example_criticalBound
  have hac_val : ac = 1 + Real.sqrt 2 := hac_eq
  refine ⟨⟨_, hac_val.symm ▸ hcf_ex⟩, fun t_c htc u hu_ae ↦ ?_⟩
  have hnotA : u ∉ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi 0 0 1 0) := fun huA ↦ by
    rw [(diPiecewiseControl_def ac t_c u).mpr hu_ae, mem_setA_di_iff] at huA
    obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments_ce htc (r := ac); rw [hm1, hm2] at huA
    have hac_pos : 0 < ac := by rw [hac_val]; positivity
    nlinarith [htc.1, show t_c ^ 2 = 1 / 2 by nlinarith [huA.1, huA.2, hac_pos], huA.1, hac_pos]
  exact ⟨hnotA, fun hcf ↦ hnotA ((isCriticallyFeasible_iff _ _ _ ac u).mp hcf).2.1⟩

/-- **Counterexample to restricting infeasible double-integrator best approximation controls to
positive initial sign $+a$**: for $(s_0, s_f, v_0, v_f) = (0, -1, 0, 0)$ and symmetric box bound
$a = 1$, Problem~(PDI) is infeasible and admits a best approximation pair, yet for *every*
$t_s \in [0, 1]$, *every* $u_{\mathcal{A}}$, and *every* $u_{\mathcal{B}}$ equal a.e. to
`if t < t_s then 1 else -1`, $(u_{\mathcal{A}}, u_{\mathcal{B}})$ is not a best approximation
pair. -/
theorem counterexample_cor2_di_sign :
    let φ := diBoundaryPhi 0 (-1) 0 0
    ¬ IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
        (fun _ _ ↦ -1) (fun _ _ ↦ 1) ∧
    (∃ uA uB : ControlSpace 1, IsBestApproxPair (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) φ (fun _ _ ↦ -1) (fun _ _ ↦ 1) uA uB) ∧
    ∀ t_s ∈ Set.Icc (0 : ℝ) 1, ∀ uA uB : ControlSpace 1,
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        uB t 0 = if t < t_s then (1 : ℝ) else -1) →
      ¬ IsBestApproxPair (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
          (fun _ _ ↦ -1) (fun _ _ ↦ 1) uA uB := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  intro φ; let wA : ControlSpace 1 := diUnconstrainedOptimalControl 0 (-1) 0 0
  let wB : ControlSpace 1 := diPiecewiseControl (-1) (1 / 2)
  have hwA_mem : wA ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ :=
    diUnconstrainedOptimalControl_mem_setA 0 (-1) 0 0
  have hwB_mem : wB ∈ setB (fun _ _ ↦ -1) (fun _ _ ↦ 1) := by
    rw [← symmBox_def, mem_symmBox_iff]
    filter_upwards [coeFn_diPiecewiseControl (-1) (1 / 2)] with t ht i
    rw [Subsingleton.elim i 0, ht]; split_ifs <;> norm_num
  obtain ⟨hac, _, _⟩ := di_critical_case_aii (s₀ := 0) (s_f := -1) (v₀ := 0) (v_f := 0) rfl
  have hInfeas : ¬ IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ
      (fun _ _ ↦ -1) (fun _ _ ↦ 1) :=
    not_isFeasible_symmBox_of_lt_criticalBound _ _ φ zero_le_one (by rw [hac]; norm_num)
  have hexBest := exists_isBestApproxPair (A := fun _ ↦ doubleIntegratorA)
    (B := fun _ ↦ doubleIntegratorB) (φ := φ) continuousOn_const continuousOn_const
    (haLo := (continuousOn_const : ContinuousOn (fun _ _ ↦ (-1 : ℝ)) _))
    (haHi := (continuousOn_const : ContinuousOn (fun _ _ ↦ (1 : ℝ)) _))
    (fun _ _ _ ↦ by norm_num) ⟨wA, hwA_mem⟩
  have hnorm_wA : ‖wA‖ ^ 2 = 12 := by
    obtain ⟨hm1, hm2⟩ := (mem_setA_di_iff 0 (-1) 0 0 wA).mp hwA_mem
    have hin := inner_control_unconstrained0_neg1 wA
    rw [real_inner_self_eq_norm_sq, hm1, hm2] at hin; linarith
  have hnorm_wB : ‖wB‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
      integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (by
        filter_upwards [coeFn_diPiecewiseControl (-1) (1 / 2)] with t ht
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Finset.univ_unique, Finset.sum_singleton]
        change wB t 0 * wB t 0 = 1; rw [ht]; split_ifs <;> norm_num)]
    simp
  have hinner_wA_wB : inner ℝ wA wB = 3 := by
    rw [real_inner_comm]
    obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments_ce (t_c := 1 / 2) ⟨by norm_num, by norm_num⟩
      (r := -1)
    rw [inner_control_unconstrained0_neg1, hm1, hm2]; ring
  have hwAwB_sq : ‖wA - wB‖ ^ 2 = 7 := by
    rw [norm_sub_sq_real, hnorm_wA, hinner_wA_wB, hnorm_wB]; norm_num
  refine ⟨hInfeas, hexBest, fun t_s hts uA uB huB_ae hBest ↦ ?_⟩
  obtain ⟨huA_mem, _, hmin⟩ := (isBestApproxPair_iff _ _ _ _ _ uA uB).mp hBest
  have hle_obj := hmin wA hwA_mem wB hwB_mem
  rw [bestApproxObj_apply, bestApproxObj_apply, hwAwB_sq] at hle_obj
  obtain ⟨huA1, huA2⟩ := (mem_setA_di_iff 0 (-1) 0 0 uA).mp huA_mem
  have hinner_uA : inner ℝ uA wA = 12 := by
    rw [inner_control_unconstrained0_neg1, huA1, huA2]; norm_num
  have hinner_uB : inner ℝ uB wA ≤ 0 := by
    obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments_ce hts (r := 1)
    rw [(diPiecewiseControl_def 1 t_s uB).mpr huB_ae, inner_control_unconstrained0_neg1, hm1, hm2]
    nlinarith [hts.1, hts.2]
  have hsq_nonneg : 0 ≤ ‖(uA - uB) - wA‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_sub_left, hinner_uA, hnorm_wA] at hsq_nonneg
  linarith [hle_obj, hinner_uB, hsq_nonneg]

/-- **Counterexample to the reversed constant-control sign $v_0 - v_f$ on the $t_c = 0$ branch**:
for $(s_0, s_f, v_0, v_f) = (0, 1 / 2, 0, 1)$, $s_f - s_0 = (v_0 + v_f) / 2$, the critical bound
is $|v_f - v_0| = 1$, and the constant control $v_f - v_0 = 1$ is critically feasible, whereas
any control equal a.e. to $v_0 - v_f = -1$ neither belongs to $\mathcal{A}$ nor is critically
feasible. -/
theorem counterexample_thm5b_sign :
    let φ := diBoundaryPhi 0 (1 / 2) 0 1
    (1 / 2 : ℝ) - 0 = (0 + 1) / 2 ∧
    criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ = 1 ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ 1
      (diPiecewiseControl (1 - 0) 1) ∧
    ∀ u : ControlSpace 1,
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), u t 0 = (0 : ℝ) - 1) →
      u ∉ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ ∧
      ¬ IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ 1 u := by
  intro φ
  obtain ⟨_, _, hac, hcf, _⟩ := di_critical_case_b (s₀ := 0) (s_f := 1 / 2) (v₀ := 0) (v_f := 1)
    (by norm_num)
  rw [show |(1 : ℝ) - 0| = 1 by norm_num] at hac hcf
  refine ⟨by norm_num, hac, hcf, fun u hu_ae ↦ ?_⟩
  have hnotA : u ∉ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) φ := fun huA ↦ by
    obtain ⟨hu1, _⟩ := (mem_setA_di_iff 0 (1 / 2) 0 1 u).mp huA
    rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo_ce hu_ae),
      intervalIntegral.integral_const, smul_eq_mul] at hu1
    linarith
  exact ⟨hnotA, fun hcf' ↦ hnotA ((isCriticallyFeasible_iff _ _ _ 1 u).mp hcf').2.1⟩

end DoubleIntegratorSignCounterexamples

end Papers.arxiv_2401_08176
