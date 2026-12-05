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

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2401_08176.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Duhamel Operator, Constraint Set Geometry, and Lemma 1

This module develops the continuous linear Duhamel control-to-state operator, the
variation-of-constants characterization and convexity/closedness/nonemptiness of the affine set
$\mathcal{A}$, the convexity/closedness/boundedness/nonemptiness of the box sets $\mathcal{B}$
and $\mathcal{B}_a$, and Lemma 1 (`lem:D1`) on the constraint set $\mathcal{D}$ of Problem~(Pf) in
Burachik, Kaya, and Moursi, *Infeasible and Critically Feasible Optimal Control*
(`arXiv:2401.08176v1`).

## Main declarations

- `Papers.arxiv_2401_08176.duhamelControlOp`,
  `Papers.arxiv_2401_08176.duhamelControlOp_def`,
  `Papers.arxiv_2401_08176.duhamelControlOp_apply`,
  `Papers.arxiv_2401_08176.mem_setA_iff_exists_duhamel`: Duhamel control-to-state operator and
  variation-of-constants characterization of $\mathcal{A}$.
- `Papers.arxiv_2401_08176.convex_setA`, `Papers.arxiv_2401_08176.isClosed_setA`,
  `Papers.arxiv_2401_08176.isWeakSeqClosed_setA`,
  `Papers.arxiv_2401_08176.nonempty_setA_of_isContinuousControllableOn`: convexity, strong and
  weak closedness, and controllability-driven nonemptiness of $\mathcal{A}$.
- `Papers.arxiv_2401_08176.convex_setB`, `Papers.arxiv_2401_08176.isClosed_setB`,
  `Papers.arxiv_2401_08176.isWeakSeqClosed_setB`, `Papers.arxiv_2401_08176.isBounded_setB`,
  `Papers.arxiv_2401_08176.nonempty_setB`, `Papers.arxiv_2401_08176.symmBox_mono`,
  `Papers.arxiv_2401_08176.convex_symmBox`, `Papers.arxiv_2401_08176.isClosed_symmBox`,
  `Papers.arxiv_2401_08176.isBounded_symmBox`, `Papers.arxiv_2401_08176.nonempty_symmBox`.
- `Papers.arxiv_2401_08176.convex_setD`, `Papers.arxiv_2401_08176.isClosed_setD`,
  `Papers.arxiv_2401_08176.isWeakSeqClosed_setD`,
  `Papers.arxiv_2401_08176.isClosed_toWeakSpace_setD`,
  `Papers.arxiv_2401_08176.isBestApproxPair_iff_min_setD`,
  `Papers.arxiv_2401_08176.isBestApproxPair_iff_mem_solSetPf`: Lemma 1 on convexity and
  strong/weak closedness of $\mathcal{D}$ and equivalence of Problem~(Pf) with distance
  minimization.

## Source correspondence

Formalizes Section 2 (`\eqref{eq:A closed}`) and Section 3 (`\label{lem:D1}`, `\eqref{rem:pro}`)
of `infeas_OC.tex` (lines 234–316):
- `\eqref{A}` and `\eqref{eq:A closed}`: `mem_setA_iff_exists_duhamel`, `convex_setA`,
  `isClosed_setA`, `isWeakSeqClosed_setA`, `nonempty_setA_of_isContinuousControllableOn`.
- `\eqref{B}`: `convex_setB`, `isClosed_setB`, `isWeakSeqClosed_setB`, `isBounded_setB`,
  `nonempty_setB`, `symmBox_mono`, `convex_symmBox`, `isClosed_symmBox`, `isBounded_symmBox`,
  `nonempty_symmBox`.
- Lemma 1 (`\label{lem:D1}`, `\eqref{rem:pro}`): `convex_setD`, `isClosed_setD`,
  `isWeakSeqClosed_setD`, `isClosed_toWeakSpace_setD`, `isBestApproxPair_iff_min_setD`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2401_08176

/-! ### 1. Duhamel control-to-state operator and variation of constants -/

section Duhamel

private lemma isFiniteMeasure_unitIoo :
    IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma continuousOn_matrix_entry {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {s : Set ℝ} (hM : ContinuousOn M s) (i : Fin a) (j : Fin b) :
    ContinuousOn (fun t ↦ M t i j) s :=
  ((continuous_apply j).comp (continuous_apply i :
    Continuous fun N : Matrix (Fin a) (Fin b) ℝ ↦ N i)).comp_continuousOn hM

private lemma continuous_matrix_entry {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hM : Continuous M) (i : Fin a) (j : Fin b) :
    Continuous (fun t ↦ M t i j) :=
  ((continuous_apply j).comp (continuous_apply i :
    Continuous fun N : Matrix (Fin a) (Fin b) ℝ ↦ N i)).comp hM

private lemma continuous_matrix_mul {a b c : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {N : ℝ → Matrix (Fin b) (Fin c) ℝ} (hM : Continuous M) (hN : Continuous N) :
    Continuous fun t ↦ M t * N t := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun t ↦ (M t * N t) i j) = fun t ↦ ∑ k : Fin b, M t i k * N t k j from by
    ext t; simp [Matrix.mul_apply]]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_matrix_entry hM i k).mul (continuous_matrix_entry hN k j)

private lemma continuous_matrix_transpose {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hM : Continuous M) : Continuous fun t ↦ (M t)ᵀ :=
  continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_matrix_entry hM i j

private lemma continuous_stateTransitionMatrix_left_mul {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (t : ℝ) :
    Continuous fun s ↦ Matrix.stateTransitionMatrix A t s * B s :=
  continuous_matrix_mul
    ((Matrix.continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)) hB

private lemma exists_bound_mulVec_of_continuousOn {n m : ℕ} {M : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hM : ContinuousOn M (Set.Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖M s *ᵥ ⇑v‖ ≤ C * ‖v‖ := by
  have hex : ∀ i : Fin n, ∃ Cᵢ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ j : Fin m, |M s i j| ≤ Cᵢ := by
    intro i
    obtain ⟨Cᵢ, hCᵢ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_finsetSum Finset.univ fun j _ ↦ (continuousOn_matrix_entry hM i j).abs)
    refine ⟨max Cᵢ 0, fun s hs ↦ ?_⟩
    have hnorm : abs (∑ j : Fin m, |M s i j|) ≤ Cᵢ := by
      simpa [Real.norm_eq_abs] using hCᵢ s hs
    exact (le_abs_self _).trans (hnorm.trans (le_max_left _ _))
  choose Cᵢ hCᵢ using hex
  let C : ℝ := max 0 (∑ i : Fin n, max (Cᵢ i) 0)
  refine ⟨C, le_max_left _ _, fun s hs v ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have h1 : |∑ j : Fin m, M s i j * v j| ≤ (∑ j : Fin m, |M s i j|) * ‖v‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
      (abs_nonneg _)
  have h3 : ∑ j : Fin m, |M s i j| ≤ C :=
    (hCᵢ i s hs).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun k _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans
        (le_max_right _ _)))
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))

private lemma memLp_continuousOn_mulVec_control {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hM : ContinuousOn M (Set.Icc (0 : ℝ) 1))
    (u : ControlSpace m) :
    MemLp (fun s ↦ M s *ᵥ ⇑(u s)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ := isFiniteMeasure_unitIoo
  obtain ⟨C, hC0, hC⟩ := exists_bound_mulVec_of_continuousOn hM
  have hMij_meas : ∀ i : Fin n, ∀ j : Fin m,
      AEStronglyMeasurable (fun s ↦ M s i j) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun i j ↦
    ((continuousOn_matrix_entry hM i j).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hu_coord_meas : ∀ j : Fin m,
      AEStronglyMeasurable (fun s ↦ u s j) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro j
    let projj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j
    exact projj.continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun s ↦ M s *ᵥ ⇑(u s))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show (fun s ↦ M s *ᵥ ⇑(u s)) =
        fun s ↦ ∑ i : Fin n, Pi.single (M := fun _ : Fin n ↦ ℝ) i ((M s *ᵥ ⇑(u s)) i) from by
      ext s i; simp [Pi.single_apply]]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    let si : ℝ →L[ℝ] (Fin n → ℝ) :=
      (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap
    have hcoord : AEStronglyMeasurable (fun s ↦ (M s *ᵥ ⇑(u s)) i)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [show (fun s ↦ (M s *ᵥ ⇑(u s)) i) = fun s ↦ ∑ j : Fin m, M s i j * u s j from by
        ext s; simp [Matrix.mulVec, dotProduct]]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hMij_meas i j).mul (hu_coord_meas j)
    exact si.continuous.comp_aestronglyMeasurable hcoord
  refine ((Lp.memLp u).norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0] using
    hC s (Ioo_subset_Icc_self hs) (u s)

private lemma intervalIntegrable_continuousOn_mulVec_control {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hM : ContinuousOn M (Set.Icc (0 : ℝ) 1))
    (u : ControlSpace m) :
    IntervalIntegrable (fun s ↦ M s *ᵥ ⇑(u s)) volume 0 1 := by
  have _ := isFiniteMeasure_unitIoo
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((memLp_continuousOn_mulVec_control hM u).integrable one_le_two)

private lemma duhamelTerminalState_add {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (u v : ControlSpace m) :
    duhamelTerminalState A B (u + v) =
      duhamelTerminalState A B u + duhamelTerminalState A B v := by
  let M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun s ↦ Matrix.stateTransitionMatrix A 1 s * B s
  have hM := continuous_stateTransitionMatrix_left_mul hA hB 1
  have hrew (w : ControlSpace m) :
      duhamelTerminalState A B w = ∫ s in (0 : ℝ)..1, M s *ᵥ ⇑(w s) := by
    rw [duhamelTerminalState_def]; congr 1; funext s; rw [← Matrix.mulVec_mulVec]
  have hae_Ioc : ∀ᵐ s, s ∈ Set.uIoc (0 : ℝ) 1 →
      M s *ᵥ ⇑((u + v) s) = M s *ᵥ ⇑(u s) + M s *ᵥ ⇑(v s) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [Lp.coeFn_add u v] with s hs
    have hvec : ⇑((u + v) s) = ⇑(u s) + ⇑(v s) := by
      ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hs
      rw [Pi.add_apply, PiLp.add_apply] at hj; exact hj
    rw [hvec, Matrix.mulVec_add]
  rw [hrew (u + v), hrew u, hrew v, intervalIntegral.integral_congr_ae hae_Ioc,
    intervalIntegral.integral_add
      (intervalIntegrable_continuousOn_mulVec_control hM.continuousOn u)
      (intervalIntegrable_continuousOn_mulVec_control hM.continuousOn v)]

private lemma duhamelTerminalState_smul {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (c : ℝ) (u : ControlSpace m) :
    duhamelTerminalState A B (c • u) = c • duhamelTerminalState A B u := by
  let M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun s ↦ Matrix.stateTransitionMatrix A 1 s * B s
  have hrew (w : ControlSpace m) :
      duhamelTerminalState A B w = ∫ s in (0 : ℝ)..1, M s *ᵥ ⇑(w s) := by
    rw [duhamelTerminalState_def]; congr 1; funext s; rw [← Matrix.mulVec_mulVec]
  have hae_Ioc : ∀ᵐ s, s ∈ Set.uIoc (0 : ℝ) 1 →
      M s *ᵥ ⇑((c • u) s) = c • (M s *ᵥ ⇑(u s)) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [Lp.coeFn_smul c u] with s hs
    have hvec : ⇑((c • u) s) = c • ⇑(u s) := by
      ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) hs
      rw [Pi.smul_apply, PiLp.smul_apply] at hj; exact hj
    rw [hvec, Matrix.mulVec_smul]
  rw [hrew (c • u), hrew u, intervalIntegral.integral_congr_ae hae_Ioc,
    intervalIntegral.integral_smul]

/-- Continuous linear Duhamel control-to-state operator $L^2((0, 1); \mathbb{R}^m) \to
\mathbb{R}^n$ mapping $u$ to $\int_0^1 \Phi_A(1, s) B(s) u(s)\,ds$. -/
def duhamelControlOp {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) : ControlSpace m →L[ℝ] (Fin n → ℝ) :=
  let M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun s ↦ Matrix.stateTransitionMatrix A 1 s * B s
  have hM : ContinuousOn M (Set.Icc (0 : ℝ) 1) :=
    (continuous_stateTransitionMatrix_left_mul hA hB 1).continuousOn
  LinearMap.mkContinuous
    { toFun := duhamelTerminalState A B
      map_add' := duhamelTerminalState_add hA hB
      map_smul' := duhamelTerminalState_smul A B }
    (Classical.choose (exists_bound_mulVec_of_continuousOn hM))
    (fun u ↦ by
      have _ := isFiniteMeasure_unitIoo
      have hC := Classical.choose_spec (exists_bound_mulVec_of_continuousOn hM)
      have h_int : ∫ s in Set.Ioo (0 : ℝ) 1, ‖u s‖ ≤ ‖u‖ := by
        simpa [Measure.restrict_apply_univ, Real.volume_Ioo] using
          MeasureTheory.Lp.integral_norm_le_mul_norm u
      have h_norm_int :
          Integrable (fun s ↦ ‖Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s))‖)
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
        have hcongr : (fun s ↦ ‖Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s))‖) =
            fun s ↦ ‖M s *ᵥ ⇑(u s)‖ := by funext s; rw [← Matrix.mulVec_mulVec]
        rw [hcongr]
        exact ((intervalIntegrable_continuousOn_mulVec_control hM u).1.congr_set_ae
          Ioo_ae_eq_Ioc).norm
      have h_le : ‖duhamelTerminalState A B u‖ ≤
          ∫ s in Set.Ioo (0 : ℝ) 1, Classical.choose (exists_bound_mulVec_of_continuousOn hM) *
            ‖u s‖ := by
        rw [duhamelTerminalState_def, intervalIntegral.integral_of_le zero_le_one,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono_ae h_norm_int
            (((Lp.memLp u).integrable one_le_two).norm.const_mul _) ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hbd := hC.2 s (Ioo_subset_Icc_self hs) (u s)
        simpa only [M, Matrix.mulVec_mulVec] using hbd
      rw [integral_const_mul] at h_le
      exact h_le.trans (mul_le_mul_of_nonneg_left h_int hC.1))

/-- Applying `duhamelControlOp` yields `duhamelTerminalState`. -/
@[simp, grind =] theorem duhamelControlOp_apply {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (u : ControlSpace m) :
    duhamelControlOp hA hB u = duhamelTerminalState A B u := by
  dsimp only [duhamelControlOp]
  rw [LinearMap.mkContinuous_apply]
  rfl

/-- Definitional formula for `duhamelControlOp`. -/
theorem duhamelControlOp_def {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    (duhamelControlOp hA hB : ControlSpace m → (Fin n → ℝ)) = duhamelTerminalState A B :=
  funext (duhamelControlOp_apply hA hB)

private lemma hasDerivAt_mulVec_of_hasDerivAt {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ M s *ᵥ y s) (M' *ᵥ y t + M t *ᵥ y') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [show (fun s ↦ (M s *ᵥ y s) i) = fun s ↦ ∑ j : Fin n, M s i j * y s j from by
    ext s; simp [Matrix.mulVec, dotProduct]]
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp hy j)).congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma absolutelyContinuousOnInterval_pi_iff {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ} :
    (∀ i : Fin n, AbsolutelyContinuousOnInterval (fun t ↦ f t i) a b) →
      AbsolutelyContinuousOnInterval f a b := by
  intro hf
  rw [show f = fun s ↦ ∑ i : Fin n, Pi.single (M := fun _ : Fin n ↦ ℝ) i (f s i) from by
    ext s i; simp [Pi.single_apply]]
  have hsum_ac : ∀ S : Finset (Fin n),
      AbsolutelyContinuousOnInterval
        (fun s ↦ ∑ i ∈ S, Pi.single (M := fun _ : Fin n ↦ ℝ) i (f s i)) a b := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty =>
      have hconst : LipschitzWith 0 (fun _ : ℝ ↦ (0 : Fin n → ℝ)) := LipschitzWith.const 0
      simpa using (hconst.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b))
    | @insert i S hi ih =>
      let si : ℝ →L[ℝ] (Fin n → ℝ) :=
        (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap
      have hterm : AbsolutelyContinuousOnInterval
          (fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i (f s i)) a b := by
        have hcomp := si.lipschitzWith.comp_absolutelyContinuousOnInterval (hf i)
        simpa [Function.comp_def, si] using hcomp
      rw [show (fun s ↦ ∑ j ∈ insert i S, Pi.single (M := fun _ : Fin n ↦ ℝ) j (f s j)) =
          fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i (f s i) +
            ∑ j ∈ S, Pi.single (M := fun _ : Fin n ↦ ℝ) j (f s j) from by
        ext s k; simp [Finset.sum_insert hi]]
      exact hterm.add ih
  exact hsum_ac Finset.univ

/-- Variation-of-constants characterization of $\mathcal{A}$: for continuous $A, B$, a control
$u \in L^2((0, 1); \mathbb{R}^m)$ lies in $\mathcal{A}$ if and only if there exists an initial
state $x_0 \in \mathbb{R}^n$ satisfying
$\varphi(x_0, \Phi_A(1, 0) x_0 + \int_0^1 \Phi_A(1, s) B(s) u(s)\,ds) = 0$. -/
theorem mem_setA_iff_exists_duhamel {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (u : ControlSpace m) :
    u ∈ setA A B φ ↔
      ∃ x₀ : Fin n → ℝ,
        φ (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B u) = 0 := by
  rw [mem_setA_iff]
  constructor
  · rintro ⟨x, hx_ode, hx_bc⟩
    rw [solvesStateODE_iff] at hx_ode
    let xRep : ℝ → Fin n → ℝ := fun t i ↦
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i) (Set.projIcc 0 1 zero_le_one t)
    have hxRep_ac : AbsolutelyContinuousOnInterval xRep 0 1 :=
      absolutelyContinuousOnInterval_pi_iff fun i ↦
        TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one (x i)
    have hval_ae : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → ∀ j : Fin n,
        TauCeti.W1p.value (x j) t = xRep t j :=
      (ae_restrict_iff' measurableSet_Ioo).mp
        (ae_all_iff.mpr fun j ↦ TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (x j))
    have hgrad_all : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt xRep (fun i ↦ TauCeti.W1p.gradient (x i) t) t := by
      have hx_g (i : Fin n) := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one (x i)
      filter_upwards [ae_all_iff.mpr hx_g] with t ht htIoo
      refine hasDerivAt_pi.mpr fun i ↦ ht i ?_
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioo_subset_Ioc_self htIoo
    have hx_deriv : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt xRep (A t *ᵥ xRep t + B t *ᵥ ⇑(u t)) t := by
      filter_upwards [hgrad_all, (ae_restrict_iff' measurableSet_Ioo).mp hx_ode, hval_ae]
        with t hgt hode hvt htIoo
      have hfun : (fun i ↦ TauCeti.W1p.gradient (x i) t) = A t *ᵥ xRep t + B t *ᵥ ⇑(u t) := by
        ext i
        rw [hode htIoo i, show (fun j ↦ TauCeti.W1p.value (x j) t) = xRep t from funext (hvt htIoo)]
      exact hfun ▸ hgt htIoo
    have hduhamel := Matrix.eq_stateTransitionMatrix_of_ae_hasDerivAt hA zero_le_one
      (intervalIntegrable_continuousOn_mulVec_control hB.continuousOn u) hxRep_ac hx_deriv 1
      (Set.right_mem_Icc.mpr zero_le_one)
    refine ⟨xRep 0, ?_⟩
    have hpair : (xRep 0, Matrix.stateTransitionMatrix A 1 0 *ᵥ xRep 0 +
        duhamelTerminalState A B u) = stateEndpointPair x := by
      ext i
      · simp [xRep, stateEndpointPair_fst, TauCeti.W1p.intervalTraceL_apply]
      · change (Matrix.stateTransitionMatrix A 1 0 *ᵥ xRep 0 +
            duhamelTerminalState A B u) i = (stateEndpointPair x).2 i
        rw [duhamelTerminalState_def, ← congrFun hduhamel i]
        simp [xRep, stateEndpointPair_snd, TauCeti.W1p.intervalTraceL_apply]
    rwa [hpair]
  · rintro ⟨x₀, hφ⟩
    have _ := isFiniteMeasure_unitIoo
    let g : ℝ → Fin n → ℝ := fun s ↦ Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s))
    have hg_int : IntervalIntegrable g volume 0 1 := by
      simpa [g, Matrix.mulVec_mulVec] using intervalIntegrable_continuousOn_mulVec_control
        (continuous_stateTransitionMatrix_left_mul hA hB 0).continuousOn u
    obtain ⟨y, hy_def⟩ : ∃ y : ℝ → Fin n → ℝ, ∀ t, y t = x₀ + ∫ s in (0 : ℝ)..t, g s :=
      ⟨_, fun _ ↦ rfl⟩
    have hy_ac : AbsolutelyContinuousOnInterval y 0 1 := by
      rw [show y = fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s from funext hy_def]
      exact ((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hg_int.absolutelyContinuousOnInterval_intervalIntegral'
          (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1)))
    have hy_deriv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt y (g t) t := by
      rw [show y = fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s from funext hy_def]
      filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht htIcc
      exact (ht htIcc 0 Set.left_mem_uIcc).const_add x₀
    obtain ⟨xTilde, hxTilde_def⟩ : ∃ xTilde : ℝ → Fin n → ℝ,
        ∀ t, xTilde t = Matrix.stateTransitionMatrix A t 0 *ᵥ y t := ⟨_, fun _ ↦ rfl⟩
    have hxTilde_coord_ac : ∀ i : Fin n,
        AbsolutelyContinuousOnInterval (fun t ↦ xTilde t i) 0 1 := by
      have hΦ_cont : Continuous fun t ↦ Matrix.stateTransitionMatrix A t 0 :=
        (Matrix.continuous_stateTransitionMatrix hA).comp (continuous_id.prodMk continuous_const)
      have hΦ_entry_ac : ∀ i j : Fin n,
          AbsolutelyContinuousOnInterval (fun t ↦ Matrix.stateTransitionMatrix A t 0 i j) 0 1 := by
        intro i j
        exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          (s := ∅) (continuousOn_matrix_entry hΦ_cont.continuousOn i j) Set.countable_empty
          (fun t _ ↦ hasDerivAt_pi.mp
            (hasDerivAt_pi.mp (Matrix.hasDerivAt_stateTransitionMatrix_left hA t 0) i) j)
          (continuousOn_matrix_entry
            (continuous_matrix_mul hA hΦ_cont).continuousOn i j).intervalIntegrable
      have hy_coord_ac : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun t ↦ y t j) 0 1 := by
        intro j
        let projj : (Fin n → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
        exact projj.lipschitzWith.comp_absolutelyContinuousOnInterval hy_ac
      intro i
      have hsum_ac : ∀ S : Finset (Fin n),
          AbsolutelyContinuousOnInterval
            (fun t ↦ ∑ j ∈ S, Matrix.stateTransitionMatrix A t 0 i j * y t j) 0 1 := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty =>
          have hconst : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const 0
          simpa using
            (hconst.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := 1))
        | @insert j S hj ih =>
          rw [show (fun t ↦ ∑ k ∈ insert j S, Matrix.stateTransitionMatrix A t 0 i k * y t k) =
              fun t ↦ Matrix.stateTransitionMatrix A t 0 i j * y t j +
                ∑ k ∈ S, Matrix.stateTransitionMatrix A t 0 i k * y t k from by
            ext t; exact Finset.sum_insert hj]
          exact ((hΦ_entry_ac i j).mul (hy_coord_ac j)).add ih
      rw [show (fun t ↦ xTilde t i) =
          fun t ↦ ∑ j ∈ Finset.univ, Matrix.stateTransitionMatrix A t 0 i j * y t j from by
        ext t; simp [hxTilde_def, Matrix.mulVec, dotProduct]]
      exact hsum_ac Finset.univ
    have hxTilde_deriv_ae : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt xTilde (A t *ᵥ xTilde t + B t *ᵥ ⇑(u t)) t := by
      filter_upwards [hy_deriv] with t ht htIoo
      have h1 : HasDerivAt (fun s ↦ Matrix.stateTransitionMatrix A s 0 *ᵥ y s)
          ((A t * Matrix.stateTransitionMatrix A t 0) *ᵥ y t +
            Matrix.stateTransitionMatrix A t 0 *ᵥ g t) t :=
        hasDerivAt_mulVec_of_hasDerivAt (Matrix.hasDerivAt_stateTransitionMatrix_left hA t 0)
          (ht (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self htIoo)))
      rw [← show xTilde = fun s ↦ Matrix.stateTransitionMatrix A s 0 *ᵥ y s from
        funext hxTilde_def] at h1
      refine h1.congr_deriv ?_
      rw [hxTilde_def t]
      dsimp only [g]
      rw [Matrix.mulVec_mulVec (y t) (A t) (Matrix.stateTransitionMatrix A t 0),
        Matrix.mulVec_mulVec (B t *ᵥ ⇑(u t))
          (Matrix.stateTransitionMatrix A t 0) (Matrix.stateTransitionMatrix A 0 t),
        Matrix.stateTransitionMatrix_mul_swap hA t 0, Matrix.one_mulVec]
    have hxTilde_cont : ContinuousOn xTilde (Set.Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun i ↦ by
        simpa [Set.uIcc_of_le zero_le_one] using (hxTilde_coord_ac i).continuousOn
    have hxTilde_deriv_memLp : ∀ i : Fin n,
        MemLp (deriv fun t ↦ xTilde t i) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      intro i
      have hAx_cont : ContinuousOn (fun t ↦ (A t *ᵥ xTilde t) i) (Set.Icc (0 : ℝ) 1) := by
        rw [show (fun t ↦ (A t *ᵥ xTilde t) i) = fun t ↦ ∑ j : Fin n, A t i j * xTilde t j from by
          ext t; simp [Matrix.mulVec, dotProduct]]
        exact continuousOn_finsetSum Finset.univ fun j _ ↦
          (continuousOn_matrix_entry hA.continuousOn i j).mul ((continuousOn_pi.mp hxTilde_cont) j)
      have hAx_memLp : MemLp (fun t ↦ (A t *ᵥ xTilde t) i) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hAx_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2
      have hBu_memLp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp_memLp'
        (memLp_continuousOn_mulVec_control hB.continuousOn u)
      refine (hAx_memLp.add hBu_memLp).ae_eq ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hxTilde_deriv_ae] with t ht htIoo
      exact (hasDerivAt_pi.mp (ht htIoo) i).deriv.symm
    choose x_comp hx_comp using fun i : Fin n ↦
      (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one
        (hxTilde_coord_ac i) (hxTilde_deriv_memLp i)).exists
    let x : StateSpace n := WithLp.toLp 2 x_comp
    refine ⟨x, (solvesStateODE_iff A B _ _).mpr ?_, ?_⟩
    · have hval_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ j : Fin n,
          TauCeti.W1p.value (x j) t = xTilde t j := by
        refine ae_all_iff.mpr fun j ↦ ?_
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (x j),
          ae_restrict_mem measurableSet_Ioo] with t ht hmem
        have hxj : x j = x_comp j := rfl
        rw [ht, hxj, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
          hx_comp j ⟨t, Ioo_subset_Icc_self hmem⟩]
      have hgrad_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin n,
          TauCeti.W1p.gradient (x i) t = (A t *ᵥ xTilde t + B t *ᵥ ⇑(u t)) i := by
        refine ae_all_iff.mpr fun i ↦ ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one (x i),
          hxTilde_deriv_ae] with t h1 h2 htIoo
        have hev : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i)
            (Set.projIcc 0 1 zero_le_one s)) =ᶠ[𝓝 t] fun s ↦ xTilde s i := by
          filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
          have hxi : x i = x_comp i := rfl
          rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs), hxi,
            hx_comp i ⟨s, Ioo_subset_Icc_self hs⟩]
        have htIoc : t ∈ Set.uIoc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioo_subset_Ioc_self htIoo
        exact ((h1 htIoc).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_pi.mp (h2 htIoo) i)
      filter_upwards [hval_ae, hgrad_ae] with t hvt hgt i
      rw [hgt i, show (fun j ↦ TauCeti.W1p.value (x j) t) = xTilde t from funext hvt]
    · have hx0 : (stateEndpointPair x).1 = x₀ := by
        ext i; have hxi : x i = x_comp i := rfl
        rw [stateEndpointPair_fst]; dsimp only
        rw [TauCeti.W1p.intervalTraceL_apply, hxi,
          hx_comp i ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩]
        simp [hxTilde_def, hy_def, Matrix.stateTransitionMatrix_self hA 0]
      have hx1 : (stateEndpointPair x).2 =
          Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B u := by
        let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
          (Matrix.stateTransitionMatrix A 1 0).mulVecLin.toContinuousLinearMap
        have hxTilde1 : xTilde 1 =
            Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B u := by
          rw [hxTilde_def, hy_def, Matrix.mulVec_add]; congr 1
          change L (∫ s in (0 : ℝ)..1, g s) = duhamelTerminalState A B u
          rw [← L.intervalIntegral_comp_comm hg_int, duhamelTerminalState_def]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, g,
            Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.stateTransitionMatrix_mul_stateTransitionMatrix hA 1 0 s]
        ext i; have hxi : x i = x_comp i := rfl
        rw [stateEndpointPair_snd]; dsimp only
        rw [TauCeti.W1p.intervalTraceL_apply, hxi,
          hx_comp i ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩]
        exact congrFun hxTilde1 i
      rwa [show stateEndpointPair x = (x₀, Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ +
          duhamelTerminalState A B u) from Prod.ext hx0 hx1]

end Duhamel

/-! ### 2. Properties of the affine set $\mathcal{A}$ -/

section SetAProperties

private lemma control_add_smul_ae {m : ℕ} (c d : ℝ) (u v : ControlSpace m) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      (c • u + d • v) t i = c * u t i + d * v t i := by
  filter_upwards [Lp.coeFn_add (c • u) (d • v), Lp.coeFn_smul c u, Lp.coeFn_smul d v]
    with t ht hcu hdv i
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) ht
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hcu
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hdv
  rw [Pi.add_apply, PiLp.add_apply] at h1
  rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, h3]

/-- The affine ODE-and-boundary constraint set $\mathcal{A}$ is convex. -/
theorem convex_setA {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    Convex ℝ (setA A B φ) := by
  rw [setA_def]
  rintro u₁ ⟨x₁, hx₁_ode, hx₁_bc⟩ u₂ ⟨x₂, hx₂_ode, hx₂_bc⟩ a b _ _ hab
  rw [solvesStateODE_iff] at hx₁_ode hx₂_ode
  refine ⟨a • x₁ + b • x₂, (solvesStateODE_iff A B _ _).mpr ?_, ?_⟩
  · have hval1 : ∀ j : Fin n,
        TauCeti.W1p.value ((a • x₁ + b • x₂) j) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun t ↦ a * TauCeti.W1p.value (x₁ j) t + b * TauCeti.W1p.value (x₂ j) t := fun j ↦ by
      filter_upwards [TauCeti.W1p.value_add_ae (a • x₁ j) (b • x₂ j),
        TauCeti.W1p.value_smul_ae a (x₁ j), TauCeti.W1p.value_smul_ae b (x₂ j)] with t ht h1 h2
      change TauCeti.W1p.value (a • x₁ j + b • x₂ j) t = _
      rw [ht, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hgrad1 : ∀ i : Fin n,
        TauCeti.W1p.gradient ((a • x₁ + b • x₂) i) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun t ↦ a * TauCeti.W1p.gradient (x₁ i) t + b * TauCeti.W1p.gradient (x₂ i) t :=
      fun i ↦ by
      have hlin : TauCeti.W1p.gradient ((a • x₁ + b • x₂) i) =
          a • TauCeti.W1p.gradient (x₁ i) + b • TauCeti.W1p.gradient (x₂ i) := by
        change TauCeti.W1p.gradient (a • x₁ i + b • x₂ i) = _
        rw [TauCeti.W1p.gradient_add, ← TauCeti.W1p.gradientL_apply, map_smul,
          ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
          TauCeti.W1p.gradientL_apply]
      filter_upwards [Lp.coeFn_add (a • TauCeti.W1p.gradient (x₁ i))
          (b • TauCeti.W1p.gradient (x₂ i)),
        Lp.coeFn_smul a (TauCeti.W1p.gradient (x₁ i)),
        Lp.coeFn_smul b (TauCeti.W1p.gradient (x₂ i))] with t ht h1 h2
      rw [hlin, ht, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [hx₁_ode, hx₂_ode, ae_all_iff.mpr hval1, ae_all_iff.mpr hgrad1,
      control_add_smul_ae a b u₁ u₂] with t h1 h2 hv hg hu i
    rw [hg i, h1 i, h2 i]
    have hval_vec : (fun j ↦ TauCeti.W1p.value ((a • x₁ + b • x₂) j) t) =
        a • (fun j ↦ TauCeti.W1p.value (x₁ j) t) +
          b • (fun j ↦ TauCeti.W1p.value (x₂ j) t) := funext hv
    have hu_vec : ⇑((a • u₁ + b • u₂) t) = a • ⇑(u₁ t) + b • ⇑(u₂ t) := funext hu
    rw [hval_vec, hu_vec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [stateEndpointPair_add, stateEndpointPair_smul, stateEndpointPair_smul]
    have haff := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ))
      (a • stateEndpointPair x₁ + b • stateEndpointPair x₂)
    have h1 := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ)) (stateEndpointPair x₁)
    have h2 := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ)) (stateEndpointPair x₂)
    simp only [vadd_eq_add, add_zero] at haff h1 h2
    rw [haff, map_add, map_smul, map_smul]
    ext j
    have h1j : φ.linear (stateEndpointPair x₁) j = -φ 0 j := by
      have := congrFun h1 j; rw [hx₁_bc] at this; exact eq_neg_of_add_eq_zero_left this.symm
    have h2j : φ.linear (stateEndpointPair x₂) j = -φ 0 j := by
      have := congrFun h2 j; rw [hx₂_bc] at this; exact eq_neg_of_add_eq_zero_left this.symm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, h1j, h2j]
    calc a * -φ 0 j + b * -φ 0 j + φ 0 j = (1 - (a + b)) * φ 0 j := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]

/-- The affine ODE-and-boundary constraint set $\mathcal{A}$ is closed in $L^2((0, 1);
\mathbb{R}^m)$ whenever $A$ and $B$ are continuous on $[0, 1]$, since $\mathcal{A}$ is the
preimage of a finite-dimensional closed linear subspace under a continuous affine map. -/
theorem isClosed_setA {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    IsClosed (setA A B φ) := by
  let A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A (Set.projIcc 0 1 zero_le_one t)
  let B' : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ B (Set.projIcc 0 1 zero_le_one t)
  have hA' : Continuous A' := hA.comp_continuous continuous_projIcc.subtype_val fun t ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  have hB' : Continuous B' := hB.comp_continuous continuous_projIcc.subtype_val fun t ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  have hEq : setA A B φ = setA A' B' φ := by
    ext u; simp only [mem_setA_iff, solvesStateODE_iff]
    refine exists_congr fun x ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
      have hp : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htIoo))
      simpa [A', B', hp] using ht i
  rw [hEq]
  let L₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x₀ ↦ φ.linear (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀)
      map_add' := fun x₁ x₂ ↦ by
        have hp : (x₁ + x₂, Matrix.stateTransitionMatrix A' 1 0 *ᵥ (x₁ + x₂)) =
            (x₁, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₁) +
              (x₂, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₂) :=
          Prod.ext rfl (Matrix.mulVec_add (Matrix.stateTransitionMatrix A' 1 0) x₁ x₂)
        rw [hp, map_add]
      map_smul' := fun c x₀ ↦ by
        have hp : (c • x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ (c • x₀)) =
            c • (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀) :=
          Prod.ext rfl (Matrix.mulVec_smul (Matrix.stateTransitionMatrix A' 1 0) c x₀)
        rw [hp, map_smul]; rfl }
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.range L₀
  let Ψ : ControlSpace m → Fin r → ℝ := fun u ↦ φ (0, duhamelControlOp hA' hB' u)
  have hΨ_cont : Continuous Ψ := by
    have hφ_cont : Continuous (φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin r → ℝ) := by
      have hdecomp : (φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin r → ℝ) =
          fun p ↦ φ.linear p + φ 0 := by
        ext p j
        have hv := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ)) p
        simp only [vadd_eq_add, add_zero] at hv; exact congrFun hv j
      rw [hdecomp]; exact φ.linear.continuous_of_finiteDimensional.add continuous_const
    exact hφ_cont.comp (continuous_const.prodMk (duhamelControlOp hA' hB').continuous)
  have hpre : setA A' B' φ = Ψ ⁻¹' (W : Set (Fin r → ℝ)) := by
    ext u
    rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range,
      mem_setA_iff_exists_duhamel hA' hB' φ u]
    have hsplit_eval : ∀ x₀ : Fin n → ℝ,
        φ (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ + duhamelTerminalState A' B' u) =
          L₀ x₀ + Ψ u := fun x₀ ↦ by
      have h1 := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ))
        (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ + duhamelTerminalState A' B' u)
      have h2 := φ.map_vadd (0 : (Fin n → ℝ) × (Fin n → ℝ)) (0, duhamelTerminalState A' B' u)
      simp only [vadd_eq_add, add_zero] at h1 h2
      have hsplit : (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀ +
          duhamelTerminalState A' B' u) =
          (x₀, Matrix.stateTransitionMatrix A' 1 0 *ᵥ x₀) +
            (0, duhamelTerminalState A' B' u) := by ext <;> simp
      rw [h1, hsplit, map_add, add_assoc, ← h2]
      dsimp only [L₀, Ψ]; rw [duhamelControlOp_apply]; rfl
    constructor
    · rintro ⟨x₀, hx₀⟩
      rw [hsplit_eval] at hx₀
      exact ⟨-x₀, by rw [map_neg]; exact add_eq_zero_iff_neg_eq.mp hx₀⟩
    · rintro ⟨y₀, hy₀⟩
      refine ⟨-y₀, ?_⟩
      rw [hsplit_eval, map_neg, ← hy₀, neg_add_cancel]
  rw [hpre]
  exact W.isClosed_of_finiteDimensional.preimage hΨ_cont

/-- Sequential weak closedness of $\mathcal{A}$ in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem isWeakSeqClosed_setA {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    TauCeti.IsWeakSeqClosed (setA A B φ) :=
  (isClosed_setA hA hB φ).isWeakSeqClosed_of_convex (convex_setA A B φ)

/-- Nonemptiness of $\mathcal{A}$ from continuous-time controllability on $[0, 1]$ and
consistency of the boundary condition $\exists p,\ \varphi(p) = 0$, constructed explicitly via
the controllability Gramian steering control. -/
theorem nonempty_setA_of_isContinuousControllableOn {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (hctrl : Matrix.IsContinuousControllableOn A B 0 1)
    (hφ : ∃ p : (Fin n → ℝ) × (Fin n → ℝ), φ p = 0) :
    (setA A B φ).Nonempty := by
  have _ := isFiniteMeasure_unitIoo
  obtain ⟨⟨x₀, x₁⟩, hxφ⟩ := hφ
  let W := Matrix.timeVaryingGramian A B 0 1
  have hW_unit : IsUnit W :=
    (Matrix.isContinuousControllableOn_iff_isUnit_timeVaryingGramian hA hB zero_le_one).mp hctrl
  let η : Fin n → ℝ := W⁻¹ *ᵥ (Matrix.stateTransitionMatrix A 0 1 *ᵥ x₁ - x₀)
  have hΦ_cont : Continuous fun s ↦ Matrix.stateTransitionMatrix A 0 s :=
    (Matrix.continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  let uFun : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦
    WithLp.toLp 2 ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ η))
  have huFun_cont : Continuous uFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun j ↦ ?_
    rw [show (fun s ↦ ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ η)) j) =
        fun s ↦ ∑ i : Fin n, (B s)ᵀ j i *
          ∑ k : Fin n, (Matrix.stateTransitionMatrix A 0 s)ᵀ i k * η k from by
      ext s; simp [Matrix.mulVec, dotProduct]]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_matrix_entry (continuous_matrix_transpose hB) j i).mul
        (continuous_finsetSum Finset.univ fun k _ ↦
          (continuous_matrix_entry (continuous_matrix_transpose hΦ_cont) i k).mul continuous_const)
  have hu_mem : MemLp uFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    huFun_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let u : ControlSpace m := hu_mem.toLp uFun
  refine ⟨u, (mem_setA_iff_exists_duhamel hA hB φ u).mpr ⟨x₀, ?_⟩⟩
  have hM0_cont := continuous_stateTransitionMatrix_left_mul hA hB 0
  let evalη : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun M ↦ M *ᵥ η
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ η
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M η
      cont := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * η j
        exact continuous_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply j).comp
            (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i))).mul
            continuous_const }
  have hW_int : IntervalIntegrable
      (fun s ↦ evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
        (Matrix.stateTransitionMatrix A 0 s)ᵀ)) volume 0 1 :=
    (evalη.continuous.comp (continuous_matrix_mul
      (continuous_matrix_mul hM0_cont (continuous_matrix_transpose hB))
      (continuous_matrix_transpose hΦ_cont))).intervalIntegrable 0 1
  have hgram_eq :
      (∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s))) = W *ᵥ η := by
    have hae_Ioc : ∀ᵐ s, s ∈ Set.uIoc (0 : ℝ) 1 →
        Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s)) =
          evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
            (Matrix.stateTransitionMatrix A 0 s)ᵀ) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [hu_mem.coeFn_toLp] with s hs
      rw [congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ ⇑v) hs]
      simp [evalη, uFun, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [intervalIntegral.integral_congr_ae hae_Ioc]
    let qv (v : Fin n → ℝ) : ℝ → ℝ := fun s ↦
      ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ v)) ⬝ᵥ
        ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ v))
    have hqv_int (v : Fin n → ℝ) : IntervalIntegrable (qv v) volume 0 1 := by
      have hv_cont : Continuous fun s ↦
          (B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ v) := by
        refine continuous_pi fun j ↦ ?_
        change Continuous fun s ↦ ∑ i : Fin n, (B s)ᵀ j i *
          ∑ k : Fin n, (Matrix.stateTransitionMatrix A 0 s)ᵀ i k * v k
        exact continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_matrix_entry (continuous_matrix_transpose hB) j i).mul
            (continuous_finsetSum Finset.univ fun k _ ↦
              (continuous_matrix_entry (continuous_matrix_transpose hΦ_cont) i k).mul
                continuous_const)
      have hdot_cont : Continuous (qv v) := by
        change Continuous fun s ↦ ∑ j : Fin m,
          ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ v)) j *
            ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ v)) j
        exact continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp hv_cont).mul ((continuous_apply j).comp hv_cont)
      exact hdot_cont.intervalIntegrable 0 1
    ext i
    let e : Fin n → ℝ := Pi.single i (1 : ℝ)
    have he_lhs : e ⬝ᵥ (∫ s in (0 : ℝ)..1,
        evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
          (Matrix.stateTransitionMatrix A 0 s)ᵀ)) =
        (∫ s in (0 : ℝ)..1,
          evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
            (Matrix.stateTransitionMatrix A 0 s)ᵀ)) i := by
      simp [e, dotProduct, Pi.single_apply]
    have he_rhs : e ⬝ᵥ (W *ᵥ η) = (W *ᵥ η) i := by
      simp [e, dotProduct, Pi.single_apply]
    rw [← he_lhs, ← he_rhs]
    let dotE : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomm : e ⬝ᵥ (∫ s in (0 : ℝ)..1,
        evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
          (Matrix.stateTransitionMatrix A 0 s)ᵀ)) =
        ∫ s in (0 : ℝ)..1, e ⬝ᵥ evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
          (Matrix.stateTransitionMatrix A 0 s)ᵀ) := by
      have h1 := dotE.intervalIntegral_comp_comm hW_int
      have h2 : ∀ x : Fin n → ℝ, dotE x = e ⬝ᵥ x := fun x ↦ by
        simp [dotE, e, dotProduct, Pi.single_apply]
      simpa only [h2] using h1.symm
    rw [hcomm]
    have hpol_int :
        (∫ s in (0 : ℝ)..1, e ⬝ᵥ evalη (Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
          (Matrix.stateTransitionMatrix A 0 s)ᵀ)) =
        (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..1, qv (e + η) s) -
          (∫ s in (0 : ℝ)..1, qv e s) - (∫ s in (0 : ℝ)..1, qv η s)) := by
      rw [← intervalIntegral.integral_sub (hqv_int (e + η)) (hqv_int e),
        ← intervalIntegral.integral_sub ((hqv_int (e + η)).sub (hqv_int e)) (hqv_int η),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [evalη, qv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : e ⬝ᵥ ((Matrix.stateTransitionMatrix A 0 s * B s * (B s)ᵀ *
          (Matrix.stateTransitionMatrix A 0 s)ᵀ) *ᵥ η) =
          ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ e)) ⬝ᵥ
            ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ η)) := by
        rw [Matrix.mul_assoc (Matrix.stateTransitionMatrix A 0 s * B s) (B s)ᵀ
            (Matrix.stateTransitionMatrix A 0 s)ᵀ,
          ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
          Matrix.transpose_mul,
          ← Matrix.mulVec_mulVec η ((B s)ᵀ) (Matrix.stateTransitionMatrix A 0 s)ᵀ,
          ← Matrix.mulVec_mulVec e ((B s)ᵀ) (Matrix.stateTransitionMatrix A 0 s)ᵀ]
      have hlin : (B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ (e + η)) =
          ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ e)) +
            ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ η)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add]
      rw [h1, hlin, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm ((B s)ᵀ *ᵥ ((Matrix.stateTransitionMatrix A 0 s)ᵀ *ᵥ η))]
      ring
    have hpol_W : e ⬝ᵥ (W *ᵥ η) =
        (1 / 2 : ℝ) * ((e + η) ⬝ᵥ (W *ᵥ (e + η)) - e ⬝ᵥ (W *ᵥ e) - η ⬝ᵥ (W *ᵥ η)) := by
      have hsym : e ⬝ᵥ (W *ᵥ η) = η ⬝ᵥ (W *ᵥ e) := by
        rw [← Matrix.dotProduct_transpose_mulVec, Matrix.isSymm_timeVaryingGramian A B 0 1,
          dotProduct_comm]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
      ring
    rw [hpol_int, hpol_W,
      Matrix.dotProduct_timeVaryingGramian_mulVec hA hB 0 1 (e + η),
      Matrix.dotProduct_timeVaryingGramian_mulVec hA hB 0 1 e,
      Matrix.dotProduct_timeVaryingGramian_mulVec hA hB 0 1 η]
  have hWη : W *ᵥ η = Matrix.stateTransitionMatrix A 0 1 *ᵥ x₁ - x₀ := by
    dsimp [η]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit), Matrix.one_mulVec]
  have hduhamel_eq : duhamelTerminalState A B u =
      Matrix.stateTransitionMatrix A 1 0 *ᵥ (W *ᵥ η) := by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      (Matrix.stateTransitionMatrix A 1 0).mulVecLin.toContinuousLinearMap
    have hg0_int : IntervalIntegrable
        (fun s ↦ Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s))) volume 0 1 := by
      simpa [Matrix.mulVec_mulVec] using
        intervalIntegrable_continuousOn_mulVec_control hM0_cont.continuousOn u
    rw [duhamelTerminalState_def, ← hgram_eq]
    change _ = L (∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s)))
    rw [← L.intervalIntegral_comp_comm hg0_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s)) =
      Matrix.stateTransitionMatrix A 1 0 *ᵥ
        (Matrix.stateTransitionMatrix A 0 s *ᵥ (B s *ᵥ ⇑(u s)))
    rw [Matrix.mulVec_mulVec (B s *ᵥ ⇑(u s))
        (Matrix.stateTransitionMatrix A 1 0) (Matrix.stateTransitionMatrix A 0 s),
      Matrix.stateTransitionMatrix_mul_stateTransitionMatrix hA 1 0 s]
  have hx_end : Matrix.stateTransitionMatrix A 1 0 *ᵥ x₀ + duhamelTerminalState A B u = x₁ := by
    rw [hduhamel_eq, hWη, ← Matrix.mulVec_add, add_sub_cancel, Matrix.mulVec_mulVec,
      Matrix.stateTransitionMatrix_mul_swap hA 1 0, Matrix.one_mulVec]
  rwa [hx_end]

end SetAProperties

/-! ### 3. Properties of the control box $\mathcal{B}$ and symmetric box -/

section SetBProperties

/-- The box constraint set $\mathcal{B}$ is convex. -/
theorem convex_setB {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) : Convex ℝ (setB aLo aHi) := by
  rintro u hu v hv c d hc hd hcd
  rw [mem_setB_iff] at hu hv ⊢
  filter_upwards [hu, hv, control_add_smul_ae c d u v] with t htu htv hcoord i
  rw [hcoord i]
  obtain ⟨hlo_u, hhi_u⟩ := htu i
  obtain ⟨hlo_v, hhi_v⟩ := htv i
  refine ⟨?_, ?_⟩
  · calc aLo t i = c * aLo t i + d * aLo t i := by rw [← add_mul, hcd, one_mul]
      _ ≤ c * u t i + d * v t i :=
        add_le_add (mul_le_mul_of_nonneg_left hlo_u hc) (mul_le_mul_of_nonneg_left hlo_v hd)
  · calc c * u t i + d * v t i ≤ c * aHi t i + d * aHi t i :=
        add_le_add (mul_le_mul_of_nonneg_left hhi_u hc) (mul_le_mul_of_nonneg_left hhi_v hd)
      _ = aHi t i := by rw [← add_mul, hcd, one_mul]

/-- The box constraint set $\mathcal{B}$ is closed in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem isClosed_setB {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) : IsClosed (setB aLo aHi) := by
  refine IsSeqClosed.isClosed fun uSeq u hmem hlim ↦ ?_
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hsub : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      aLo t i ≤ uSeq (ns k) t i ∧ uSeq (ns k) t i ≤ aHi t i :=
    fun k ↦ (mem_setB_iff aLo aHi _).mp (hmem (ns k))
  rw [mem_setB_iff]
  filter_upwards [hae, ae_all_iff.mpr hsub] with t ht hk i
  have hcoord : Tendsto (fun k ↦ uSeq (ns k) t i) atTop (𝓝 (u t i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).tendsto (u t)).comp ht
  exact ⟨ge_of_tendsto hcoord (Eventually.of_forall fun k ↦ (hk k i).1),
    le_of_tendsto hcoord (Eventually.of_forall fun k ↦ (hk k i).2)⟩

/-- Sequential weak closedness of $\mathcal{B}$ in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem isWeakSeqClosed_setB {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) :
    TauCeti.IsWeakSeqClosed (setB aLo aHi) :=
  (isClosed_setB aLo aHi).isWeakSeqClosed_of_convex (convex_setB aLo aHi)

/-- Boundedness of $\mathcal{B}$ in $L^2((0, 1); \mathbb{R}^m)$ when $\underline{a}, \overline{a}$
are continuous on $[0, 1]$. -/
theorem isBounded_setB {m : ℕ} {aLo aHi : ℝ → Fin m → ℝ}
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1)) :
    Bornology.IsBounded (setB aLo aHi) := by
  have _ := isFiniteMeasure_unitIoo
  obtain ⟨MLo, hMLo⟩ := isCompact_Icc.exists_bound_of_continuousOn haLo
  obtain ⟨MHi, hMHi⟩ := isCompact_Icc.exists_bound_of_continuousOn haHi
  let M : ℝ := max 0 (max MLo MHi)
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt m * M, fun u hu ↦ ?_⟩
  have hae_norm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖u t‖ ≤ Real.sqrt m * M := by
    filter_upwards [(mem_setB_iff aLo aHi u).mp hu, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    have hcoord : ∀ i : Fin m, ‖u t i‖ ≤ M := fun i ↦ by
      have h1 : |aLo t i| ≤ M := by
        have hlo_n : |aLo t i| ≤ ‖aLo t‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (aLo t) i
        exact hlo_n.trans ((hMLo t htIcc).trans ((le_max_left MLo MHi).trans (le_max_right 0 _)))
      have h2 : |aHi t i| ≤ M := by
        have hhi_n : |aHi t i| ≤ ‖aHi t‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (aHi t) i
        exact hhi_n.trans ((hMHi t htIcc).trans ((le_max_right MLo MHi).trans (le_max_right 0 _)))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_of_abs_le h1).trans (ht i).1, (ht i).2.trans (le_of_abs_le h2)⟩
    have hsq : ‖u t‖ ^ 2 ≤ (Real.sqrt m * M) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin m, ‖u t i‖ ^ 2
          ≤ ∑ _i : Fin m, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = (Real.sqrt m * M) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hle := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity) hae_norm
  have hm : (measureUnivNNReal (volume.restrict (Set.Ioo (0 : ℝ) 1)) : ℝ) ^ (2 : ℝ)⁻¹ = 1 := by
    simp [measureUnivNNReal, Real.volume_Ioo]
  simpa [hm] using hle

/-- Nonemptiness of $\mathcal{B}$ when $\underline{a}, \overline{a}$ are continuous on $[0, 1]$
and $\underline{a}(t) \le \overline{a}(t)$ for all $t \in [0, 1]$. -/
theorem nonempty_setB {m : ℕ} {aLo aHi : ℝ → Fin m → ℝ}
    (haLo : ContinuousOn aLo (Set.Icc (0 : ℝ) 1)) (haHi : ContinuousOn aHi (Set.Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, aLo t ≤ aHi t) : (setB aLo aHi).Nonempty := by
  have _ := isFiniteMeasure_unitIoo
  let uMid : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    WithLp.toLp 2 (fun i ↦ (aLo t i + aHi t i) / 2)
  have huMid_cont : ContinuousOn uMid (Set.Icc (0 : ℝ) 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
      (((haLo.add haHi).const_smul (1 / 2 : ℝ)).congr fun t _ ↦ by ext i; simp [div_eq_inv_mul])
  have huMid_mem : MemLp uMid 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    huMid_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  refine ⟨huMid_mem.toLp uMid, ?_⟩
  rw [mem_setB_iff]
  filter_upwards [huMid_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem i
  rw [congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) ht]
  have hti : aLo t i ≤ aHi t i := hle t (Ioo_subset_Icc_self hmem) i
  change aLo t i ≤ (aLo t i + aHi t i) / 2 ∧ (aLo t i + aHi t i) / 2 ≤ aHi t i
  constructor <;> linarith

/-- Monotonicity of symmetric boxes $\mathcal{B}_a$ in $a$. -/
theorem symmBox_mono {m : ℕ} {a b : ℝ} (hab : a ≤ b) :
    symmBox (m := m) a ⊆ symmBox (m := m) b := by
  intro u hu; rw [symmBox_def, mem_setB_iff] at hu ⊢
  filter_upwards [hu] with t ht i; exact ⟨(neg_le_neg hab).trans (ht i).1, (ht i).2.trans hab⟩

/-- Convexity of the symmetric box $\mathcal{B}_a$. -/
theorem convex_symmBox {m : ℕ} (a : ℝ) : Convex ℝ (symmBox (m := m) a) := by
  rw [symmBox_def]; exact convex_setB _ _

/-- Closedness of the symmetric box $\mathcal{B}_a$ in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem isClosed_symmBox {m : ℕ} (a : ℝ) : IsClosed (symmBox (m := m) a) := by
  rw [symmBox_def]; exact isClosed_setB _ _

/-- Boundedness of the symmetric box $\mathcal{B}_a$ in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem isBounded_symmBox {m : ℕ} (a : ℝ) : Bornology.IsBounded (symmBox (m := m) a) := by
  rw [symmBox_def]; exact isBounded_setB continuousOn_const continuousOn_const

/-- Nonemptiness of the symmetric box $\mathcal{B}_a$ when $a \ge 0$. -/
theorem nonempty_symmBox {m : ℕ} {a : ℝ} (ha : 0 ≤ a) : (symmBox (m := m) a).Nonempty := by
  refine ⟨0, ?_⟩; rw [mem_symmBox_iff]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
    (volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht i
  have h0 : (0 : ControlSpace m) t i = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) ht
  rw [h0]; exact ⟨neg_nonpos.mpr ha, ha⟩

end SetBProperties

/-! ### 4. Properties of $\mathcal{D}$ (Lemma 1) -/

section SetDProperties

/-- Convexity of the constraint set $\mathcal{D}$ of Problem~(Pf). -/
theorem convex_setD {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    Convex ℝ (setD A B φ aLo aHi) := by
  let Ψ : ControlSpace m × ControlSpace m →ₗ[ℝ] ControlSpace m × ControlSpace m :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      map_add' := fun p q ↦ Prod.ext (add_add_add_comm p.1 q.1 p.2 q.2) rfl
      map_smul' := fun c p ↦ Prod.ext (smul_add c p.1 p.2).symm rfl }
  rw [show setD A B φ aLo aHi = Ψ ⁻¹' ((setA A B φ) ×ˢ (setB aLo aHi)) from by ext p; simp [Ψ]]
  exact ((convex_setA A B φ).prod (convex_setB aLo aHi)).linear_preimage Ψ

/-- Strong (norm) closedness of the constraint set $\mathcal{D}$ of Problem~(Pf) when $A, B$ are
continuous on $[0, 1]$. -/
theorem isClosed_setD {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    IsClosed (setD A B φ aLo aHi) := by
  let Ψ : ControlSpace m × ControlSpace m → ControlSpace m × ControlSpace m :=
    fun p ↦ (p.1 + p.2, p.2)
  rw [show setD A B φ aLo aHi = Ψ ⁻¹' ((setA A B φ) ×ˢ (setB aLo aHi)) from by ext p; simp [Ψ]]
  exact ((isClosed_setA hA hB φ).prod (isClosed_setB aLo aHi)).preimage
    ((continuous_fst.add continuous_snd).prodMk continuous_snd)

/-- Sequential weak closedness of $\mathcal{D}$ in $L^2 \times L^2$. -/
theorem isWeakSeqClosed_setD {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    TauCeti.IsWeakSeqClosed (setD A B φ aLo aHi) :=
  (isClosed_setD hA hB φ aLo aHi).isWeakSeqClosed_of_convex (convex_setD A B φ aLo aHi)

/-- Topological weak closedness of $\mathcal{D}$ in the weak topology of $L^2 \times L^2$. -/
theorem isClosed_toWeakSpace_setD {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    IsClosed (toWeakSpace ℝ (ControlSpace m × ControlSpace m) '' setD A B φ aLo aHi) := by
  rw [← (isClosed_setD hA hB φ aLo aHi).closure_eq,
    (convex_setD A B φ aLo aHi).toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- Equivalence between best approximation pairs for $(\mathcal{A}, \mathcal{B})$ and minimizers
of $(v, u_{\mathcal{B}}) \mapsto \frac{1}{2} \|v\|_{L^2}^2$ over $\mathcal{D}$. -/
theorem isBestApproxPair_iff_min_setD {n m r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔
      (uA - uB, uB) ∈ setD A B φ aLo aHi ∧
        ∀ p ∈ setD A B φ aLo aHi,
          (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := by
  rw [isBestApproxPair_iff]
  constructor
  · rintro ⟨huA, huB, hmin⟩
    refine ⟨(mem_setD_iff A B φ aLo aHi _).mpr ⟨by simpa [sub_add_cancel] using huA, huB⟩,
      fun p hp ↦ ?_⟩
    obtain ⟨hpA, hpB⟩ := (mem_setD_iff A B φ aLo aHi p).mp hp
    simpa [bestApproxObj_apply] using hmin (p.1 + p.2) hpA p.2 hpB
  · rintro ⟨hmem, hmin⟩
    obtain ⟨hsum, huB⟩ := (mem_setD_iff A B φ aLo aHi _).mp hmem
    refine ⟨by simpa [sub_add_cancel] using hsum, huB, fun wA hwA wB hwB ↦ ?_⟩
    simpa [bestApproxObj_apply] using
      hmin (wA - wB, wB) ((mem_setD_iff A B φ aLo aHi _).mpr
        ⟨by simpa [sub_add_cancel] using hwA, hwB⟩)

/-- Equivalence between best approximation pairs $(u_{\mathcal{A}}, u_{\mathcal{B}})$ and
membership of $(u_{\mathcal{A}} - u_{\mathcal{B}}, u_{\mathcal{B}})$ in $S_f$. -/
theorem isBestApproxPair_iff_mem_solSetPf {n m r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔
      (uA - uB, uB) ∈ solSetPf A B φ aLo aHi := by
  rw [isBestApproxPair_iff_min_setD, mem_solSetPf_iff]

end SetDProperties

end Papers.arxiv_2401_08176
