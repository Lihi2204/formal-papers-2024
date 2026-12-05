module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2407_07601.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.ODE.MatrixRiccati
import PaperLib.Analysis.Variational.EulerLagrange
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening

/-!
# First and Second Variations, Jacobi Operator, and Accessory Uniqueness

First-order Euler–Lagrange and natural boundary conditions, second directional derivative of
fixed-free and fixed-endpoint actions, integration by parts and formal self-adjointness of the
vector Jacobi operator, and accessory extremal uniqueness on `[0, l]`.

## Main declarations

* `dotProductCLM`, `dotProductCLM_apply`, `mulVecCLM`, `mulVecCLM_apply`.
* `hasDerivAt_fixedFreeAction`, `hasDerivAt_fixedFreeAction_of_continuous`,
  `hasDerivAt_fixedEndAction`, `isEulerLagrangeOn_of_fixedEnd_stationary`,
  `isEulerLagrangeOn_of_fixedEnd_isLocalMin`, `eulerLagrange_and_naturalBC_of_fixedFree_stationary`,
  `eulerLagrange_and_naturalBC_of_fixedFree_isLocalMin`.
* `hasDerivAt_second_fixedFreeAction`, `secondVariation_nonneg_of_isLocalMin_fixedFreeAction`,
  `secondVariationFixed_nonneg_of_isLocalMin_fixedEndAction`,
  `secondVariation_eq_jacobiOp_add_boundary`, `secondVariationFixed_eq_jacobiOp_of_fixedFixedBC`,
  `secondVariation_eq_jacobiOp_of_linearizedBC`, `jacobiOp_selfAdjoint_of_linearizedBC`,
  `eq_zero_on_of_isAccessoryExtremalOn`, `not_isConjugateToFreeEnd_self`,
  `lt_of_isConjugateToFreeEnd`, `not_isFixedConjugatePoint_zero`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`):
* `\label{eqn:Functional}`–`\label{eqn:conjugate_points}` (lines 118–158): fixed-endpoint first and
  second variations, `secondVariationFixed_eq_jacobiOp_of_fixedFixedBC`,
  `not_isFixedConjugatePoint_zero`.
* `\label{eqn:Functional_fixed_free}`–`\label{eqn:conjugate_point}` (lines 162–193): fixed-free
  first and second variations, `jacobiOp_selfAdjoint_of_linearizedBC`, accessory uniqueness, and
  `not_isConjugateToFreeEnd_self`, `lt_of_isConjugateToFreeEnd`.

## Formalization Notes
None.
-/

public section
noncomputable section
open ContinuousLinearMap Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2407_07601

/-! ### 0. Continuous Linear Maps and Matrix/Vector Calculus Helpers -/
section Helpers

/-- Continuous linear functional `x ↦ v ⬝ᵥ x` on `Fin p → ℝ`. -/
def dotProductCLM {p : ℕ} (v : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ v ⬝ᵥ x, map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] } (∑ i : Fin p, |v i|) fun x ↦ calc
    ‖v ⬝ᵥ x‖ ≤ ∑ i : Fin p, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, |v i| * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _)
    _ = (∑ i : Fin p, |v i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Pointwise evaluation of `dotProductCLM`. -/
@[simp] theorem dotProductCLM_apply {p : ℕ} (v x : Fin p → ℝ) : dotProductCLM v x = v ⬝ᵥ x := by
  simp [dotProductCLM]

/-- Continuous linear map `x ↦ M *ᵥ x` on `Fin p → ℝ`. -/
def mulVecCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.mkContinuous M.mulVecLin (∑ i : Fin p, ∑ j : Fin p, |M i j|) fun x ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ calc
      ‖(M.mulVecLin x) i‖ = |∑ j : Fin p, M i j * x j| := rfl
      _ ≤ ∑ j : Fin p, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin p, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _)
      _ = (∑ j : Fin p, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ r : Fin p, ∑ j : Fin p, |M r j|) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M r j))
          (Finset.mem_univ i)) (norm_nonneg x)

/-- Pointwise evaluation of `mulVecCLM`. -/
@[simp] theorem mulVecCLM_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    mulVecCLM M x = M *ᵥ x := by simp [mulVecCLM]

private def evalMatrixCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖; rw [one_mul, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
private lemma matrix_eq_sum_smul_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) : (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single M).symm
private lemma hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' S t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n; classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) S t := HasDerivWithinAt.fun_sum fun i _ ↦
    HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))
  simpa only [matrix_eq_sum_smul_single] using hd
private lemma continuousOn_matrix_iff {α : Type*} [TopologicalSpace α] {m n : Type*}
    [Finite m] [Finite n] {A : α → Matrix m n ℝ} {S : Set α} :
    ContinuousOn A S ↔ ∀ i j, ContinuousOn (fun t ↦ A t i j) S := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n; classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).continuous.comp_continuousOn h, fun h ↦ ?_⟩
  have hc : ContinuousOn (fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ)) S :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ (h i j).smul continuousOn_const
  simpa only [matrix_eq_sum_smul_single] using hc
private lemma contDiffOn_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix m n ℝ} {S : Set ℝ} :
    ContDiffOn ℝ k A S ↔ ∀ i j, ContDiffOn ℝ k (fun s ↦ A s i j) S := by
  classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).contDiff.comp_contDiffOn h, fun h ↦ ?_⟩
  have hc : ContDiffOn ℝ k (fun s ↦ ∑ i, ∑ j, A s i j • Matrix.single i j (1 : ℝ)) S :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (h i j).smul contDiffOn_const
  simpa only [matrix_eq_sum_smul_single] using hc

private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin p)
private def eucEquiv (p : ℕ) : Euc p ≃L[ℝ] (Fin p → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv
private lemma inner_toLp_eq_dotProduct {p : ℕ} (u : Fin p → ℝ) (v : Euc p) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma contDiffOn_toLp_iff {p : ℕ} {n : WithTop ℕ∞} {ζ : ℝ → Fin p → ℝ} {S : Set ℝ} :
    ContDiffOn ℝ n (fun s ↦ (WithLp.toLp 2 (ζ s) : Euc p)) S ↔ ContDiffOn ℝ n ζ S :=
  ⟨fun h ↦ (eucEquiv p).contDiff.comp_contDiffOn h,
   fun h ↦ (eucEquiv p).symm.contDiff.comp_contDiffOn h⟩
private lemma derivWithin_toLp {p : ℕ} {ζ : ℝ → Fin p → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hζ : ContDiffOn ℝ 1 ζ S) {s : ℝ} (hs : s ∈ S) :
    derivWithin (fun τ ↦ (WithLp.toLp 2 (ζ τ) : Euc p)) S s =
      WithLp.toLp 2 (derivWithin ζ S s) :=
  ((eucEquiv p).symm.hasFDerivAt.comp_hasDerivWithinAt s
    (hζ.differentiableOn one_ne_zero s hs).hasDerivWithinAt).derivWithin (hS s hs)
private lemma hasDerivAt_dotProduct_fn {p : ℕ} {f g : ℝ → Fin p → ℝ} {f' g' : Fin p → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin p, f τ i * g τ i)
      (∑ i : Fin p, (f' i * g s i + f s i * g' i)) s :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.1 hf) i).mul ((hasDerivAt_pi.1 hg) i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum
private lemma continuousOn_dotProduct_fn {α : Type*} [TopologicalSpace α] {p : ℕ}
    {f g : α → Fin p → ℝ} {S : Set α} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s ↦ f s ⬝ᵥ g s) S :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_pi.1 hf i).mul (continuousOn_pi.1 hg i)
private lemma continuousOn_mulVec_fn {α : Type*} [TopologicalSpace α] {p : ℕ}
    {M : α → Matrix (Fin p) (Fin p) ℝ} {v : α → Fin p → ℝ} {S : Set α}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) : ContinuousOn (fun s ↦ M s *ᵥ v s) S :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_matrix_iff.1 hM i j).mul (continuousOn_pi.1 hv j)
private lemma dotProduct_mulVec_of_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (u v : Fin p → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
private lemma dotProduct_transpose_mulVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin p → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, dotProduct_comm]
private lemma posDef_nonsing_inv_mul {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
private lemma contDiffOn_matrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix m n ℝ} {S : Set ℝ} (hA : ContDiffOn ℝ k A S) :
    ContDiffOn ℝ k (fun s ↦ (A s)ᵀ) S :=
  contDiffOn_matrix_iff.2 fun i j ↦ (contDiffOn_matrix_iff.1 hA) j i
private lemma contDiffOn_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hA : ContDiffOn ℝ k A S) (hB : ContDiffOn ℝ k B S) : ContDiffOn ℝ k (fun s ↦ A s * B s) S :=
  contDiffOn_matrix_iff.2 fun i j ↦ ContDiffOn.sum fun r _ ↦
    ((contDiffOn_matrix_iff.1 hA) i r).mul ((contDiffOn_matrix_iff.1 hB) r j)
private lemma contDiffOn_matrix_det {n : Type*} [Fintype n] [DecidableEq n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix n n ℝ} {S : Set ℝ} (hA : ContDiffOn ℝ k A S) :
    ContDiffOn ℝ k (fun s ↦ (A s).det) S := by
  have hdet : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A s (σ i) i := by
    ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]; exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_prod fun i _ ↦ (contDiffOn_matrix_iff.1 hA) (σ i) i)
private lemma contDiffOn_matrix_inv_of_posDef {p : ℕ} {l : ℝ} {P : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) :
    ContDiffOn ℝ 1 (fun s ↦ (P s)⁻¹) (Icc 0 l) := by
  have hadj : ContDiffOn ℝ 1 (fun s ↦ (P s).adjugate) (Icc 0 l) := by
    rw [contDiffOn_matrix_iff]; intro i j
    have hupd : ContDiffOn ℝ 1 (fun s ↦ (P s).updateRow j (Pi.single i (1 : ℝ))) (Icc 0 l) := by
      rw [contDiffOn_matrix_iff]; intro r c; by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne hr]; exact (contDiffOn_matrix_iff.1 hP) r c
    simpa only [Matrix.adjugate_apply] using contDiffOn_matrix_det hupd
  rw [contDiffOn_matrix_iff]; intro i j
  have hinv : (fun s ↦ (P s)⁻¹ i j) = fun s ↦ ((P s).det)⁻¹ * (P s).adjugate i j := by
    ext s; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]; exact ((contDiffOn_matrix_det hP).inv fun s hs ↦ (hP_pos s hs).det_pos.ne').mul
    ((contDiffOn_matrix_iff.1 hadj) i j)

private def vecToMat {p : ℕ} (v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i _ ↦ v i
private lemma mul_vecToMat {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    M * vecToMat v = vecToMat (M *ᵥ v) := by
  ext i j; simp [vecToMat, Matrix.mul_apply, mulVec, dotProduct]
private lemma vecToMat_eq_zero_iff {p : ℕ} (v : Fin p → ℝ) : vecToMat v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ by simpa [vecToMat] using congrFun (congrFun h i) i,
   fun h ↦ by subst h; ext; simp [vecToMat]⟩
private lemma derivWithin_vecToMat {p : ℕ} {x : ℝ → Fin p → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hx : DifferentiableOn ℝ x S) {s : ℝ} (hs : s ∈ S) :
    derivWithin (fun τ ↦ vecToMat (x τ)) S s = vecToMat (derivWithin x S s) :=
  (hasDerivWithinAt_matrix_iff.2 fun i _ ↦
    (hasDerivWithinAt_pi.1 (hx s hs).hasDerivWithinAt) i).derivWithin (hS s hs)
private def jacobiM11 {p : ℕ} (P C : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := -(P s)⁻¹ * (C s)ᵀ
private def jacobiM12 {p : ℕ} (P : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := (P s)⁻¹
private def jacobiM21 {p : ℕ} (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :=
  Q s - C s * (P s)⁻¹ * (C s)ᵀ
private def jacobiM22 {p : ℕ} (P C : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := C s * (P s)⁻¹

end Helpers

/-! ### 1. First Variation, Euler–Lagrange, and Natural Boundary Conditions -/

section FirstVariation

variable {p : ℕ} {L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ}
  {gradQ gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ}
  {Bterm : (Fin p → ℝ) → ℝ} {gradB : (Fin p → ℝ) → Fin p → ℝ} {l : ℝ} (hl : 0 < l)
  (hgradQ : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ gradQ x.1 x.2.1 x.2.2)
  (hgradV : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ gradV x.1 x.2.1 x.2.2)

private def toEucGrad (g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ) :
    ℝ × Euc p × Euc p → Euc p := fun x ↦ WithLp.toLp 2 (g x.2.1.ofLp x.2.2.ofLp x.1)
private lemma continuous_toEucGrad {g : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ}
    (hg : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ g x.1 x.2.1 x.2.2) :
    Continuous (toEucGrad g) := (eucEquiv p).symm.continuous.comp
  (hg.comp ((eucEquiv p).continuous.comp continuous_snd.fst |>.prodMk
    (((eucEquiv p).continuous.comp continuous_snd.snd).prodMk continuous_fst)))
include hl in
private lemma firstVariation_toLp_eq {ζ h : ℝ → Fin p → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l)) :
    TauCeti.firstVariation (toEucGrad gradQ) (toEucGrad gradV)
        (fun s ↦ WithLp.toLp 2 (ζ s)) (fun s ↦ WithLp.toLp 2 (h s)) 0 l =
      ∫ s in (0 : ℝ)..l, ((gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ h s) +
        (gradV (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ derivWithin h (Icc 0 l) s)) := by
  rw [TauCeti.firstVariation_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hl.le] at hs
  rw [derivWithin_toLp (uniqueDiffOn_Icc hl) hζ hs, derivWithin_toLp (uniqueDiffOn_Icc hl) hh hs]
  simp [toEucGrad, inner_toLp_eq_dotProduct]

include hl hgradQ hgradV in
/-- Directional derivative of `fixedFreeAction L Bterm l` along `ε ↦ ζ + ε • h` at `ε = 0`. -/
theorem hasDerivAt_fixedFreeAction
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ h : ℝ → Fin p → ℝ} (hB : HasFDerivAt Bterm (dotProductCLM (gradB (ζ l))) (ζ l))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l) :
    HasDerivAt (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h))
      ((∫ s in (0 : ℝ)..l, ((gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ h s) +
        (gradV (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ derivWithin h (Icc 0 l) s))) +
        (gradB (ζ l) ⬝ᵥ h l)) 0 := by
  let Ltilde : ℝ × Euc p × Euc p → ℝ := fun x ↦ L x.2.1.ofLp x.2.2.ofLp x.1
  let u : ℝ → Euc p := fun s ↦ WithLp.toLp 2 (ζ s); let η : ℝ → Euc p := fun s ↦ WithLp.toLp 2 (h s)
  have hLtilde : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Euc p, HasFDerivAt (fun uv : Euc p × Euc p ↦
      Ltilde (s, uv.1, uv.2)) ((innerSL ℝ (toEucGrad gradQ (s, q, v))).coprod
        (innerSL ℝ (toEucGrad gradV (s, q, v)))) (q, v) := fun s hs q v ↦ by
    let lin := (eucEquiv p).toContinuousLinearMap.prodMap (eucEquiv p).toContinuousLinearMap
    refine ((hL s hs q.ofLp v.ofLp).comp (q, v) lin.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
    simp [lin, eucEquiv, toEucGrad, inner_toLp_eq_dotProduct]
  have hact := TauCeti.hasDerivAt_intervalAction hl (continuous_toEucGrad hgradQ)
    (continuous_toEucGrad hgradV) hLtilde (contDiffOn_toLp_iff.2 hζ) (contDiffOn_toLp_iff.2 hh)
    (hLint.congr fun s hs ↦ by
      rw [uIoc_of_le hl.le] at hs
      simp [Ltilde, derivWithin_toLp (uniqueDiffOn_Icc hl) hζ (Ioc_subset_Icc_self hs)])
  have hact_eq : (fun ε : ℝ ↦ TauCeti.intervalAction Ltilde (fun s ↦ u s + ε • η s) 0 l) =
      fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h) := funext fun ε ↦ by
    rw [TauCeti.intervalAction_def, fixedEndAction_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hl.le] at hs
    have hcd : ContDiffOn ℝ 1 (ζ + ε • h) (Icc 0 l) := hζ.add (hh.const_smul ε)
    have hfun : (fun τ ↦ u τ + ε • η τ) = fun τ ↦ (WithLp.toLp 2 ((ζ + ε • h) τ) : Euc p) := rfl
    rw [hfun, derivWithin_toLp (uniqueDiffOn_Icc hl) hcd hs]; rfl
  rw [hact_eq, firstVariation_toLp_eq hl hζ hh] at hact
  have hB0 : HasFDerivAt Bterm (dotProductCLM (gradB (ζ l))) (ζ l + (0 : ℝ) • h l) := by
    simpa only [zero_smul, add_zero] using hB
  have hline : HasDerivAt (fun ε : ℝ ↦ ζ l + ε • h l) (h l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h l)).const_add (ζ l)
  have hBderiv : HasDerivAt (fun ε : ℝ ↦ Bterm ((ζ + ε • h) l)) (gradB (ζ l) ⬝ᵥ h l) 0 := by
    simpa [Function.comp_def] using hB0.comp_hasDerivAt 0 hline
  have hfun : (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h)) =
      fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h) + Bterm ((ζ + ε • h) l) :=
    funext fun ε ↦ by rw [fixedFreeAction_def, fixedEndAction_def]
  rw [hfun]; exact hact.add hBderiv

include hl in
/-- Directional derivative of `fixedFreeAction L Bterm l` when `L` is jointly continuous. -/
theorem hasDerivAt_fixedFreeAction_of_continuous
    (hL_cont : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ L x.1 x.2.1 x.2.2)
    (hgradQ : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ gradQ x.1 x.2.1 x.2.2)
    (hgradV : Continuous fun x : (Fin p → ℝ) × (Fin p → ℝ) × ℝ ↦ gradV x.1 x.2.1 x.2.2)
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ h : ℝ → Fin p → ℝ} (hB : HasFDerivAt Bterm (dotProductCLM (gradB (ζ l))) (ζ l))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l)) :
    HasDerivAt (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h))
      ((∫ s in (0 : ℝ)..l, ((gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ h s) +
        (gradV (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ derivWithin h (Icc 0 l) s))) +
        (gradB (ζ l) ⬝ᵥ h l)) 0 :=
  hasDerivAt_fixedFreeAction hl hgradQ hgradV hL hB hζ hh ((hL_cont.comp_continuousOn
    (hζ.continuousOn.prodMk ((hζ.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl).prodMk
      continuousOn_id))).intervalIntegrable_of_Icc hl.le)

include hl hgradQ hgradV in
/-- Directional derivative of `fixedEndAction L l` along `ε ↦ ζ + ε • h` at `ε = 0`. -/
theorem hasDerivAt_fixedEndAction
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ h : ℝ → Fin p → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l) :
    HasDerivAt (fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h))
      (∫ s in (0 : ℝ)..l, ((gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ h s) +
        (gradV (ζ s) (derivWithin ζ (Icc 0 l) s) s ⬝ᵥ derivWithin h (Icc 0 l) s))) 0 := by
  have h0 : HasFDerivAt (fun _ : Fin p → ℝ ↦ (0 : ℝ)) (dotProductCLM (0 : Fin p → ℝ)) (ζ l) := by
    rw [show dotProductCLM (0 : Fin p → ℝ) = 0 from by ext; simp]; exact hasFDerivAt_const 0 (ζ l)
  have hres := hasDerivAt_fixedFreeAction (Bterm := fun _ ↦ (0 : ℝ)) (gradB := fun _ ↦ 0)
    hl hgradQ hgradV hL h0 hζ hh hLint
  have hfun : (fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h)) =
      fun ε : ℝ ↦ fixedFreeAction L (fun _ ↦ 0) l (ζ + ε • h) :=
    funext fun ε ↦ by rw [fixedFreeAction_def, fixedEndAction_def, add_zero]
  rw [hfun]; simpa only [zero_dotProduct, add_zero] using hres

include hl hgradQ hgradV in
/-- Stationarity of `fixedEndAction L l` against `C¹` fixed-fixed variations yields
`IsEulerLagrangeOn gradQ gradV l ζ`. -/
theorem isEulerLagrangeOn_of_fixedEnd_stationary
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ : ℝ → Fin p → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l)
    (hstat : ∀ h : ℝ → Fin p → ℝ, ContDiffOn ℝ 1 h (Icc 0 l) → SatisfiesFixedFixedBC l h →
      HasDerivAt (fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h)) 0 0) :
    IsEulerLagrangeOn gradQ gradV l ζ := by
  let Gq := toEucGrad gradQ; let Gv := toEucGrad gradV
  let u : ℝ → Euc p := fun s ↦ WithLp.toLp 2 (ζ s)
  have hstat' : ∀ η : ℝ → Euc p, ContDiffOn ℝ 1 η (Icc 0 l) → η 0 = 0 → η l = 0 →
      TauCeti.firstVariation Gq Gv u η 0 l = 0 := fun η hη hη0 hηl ↦ by
    let h : ℝ → Fin p → ℝ := fun s ↦ (η s).ofLp; have hh := contDiffOn_toLp_iff.1 hη
    have hh0 : h 0 = 0 := by rw [show h 0 = (η 0).ofLp from rfl, hη0, WithLp.ofLp_zero]
    have hhl : h l = 0 := by rw [show h l = (η l).ofLp from rfl, hηl, WithLp.ofLp_zero]
    have hd := (hasDerivAt_fixedEndAction hl hgradQ hgradV hL hζ hh hLint).unique
      (hstat h hh (satisfiesFixedFixedBC_iff.2 ⟨hh0, hhl⟩))
    have hfv := firstVariation_toLp_eq (gradQ := gradQ) (gradV := gradV) hl hζ hh
    rw [show (fun s ↦ WithLp.toLp 2 (h s)) = η from funext fun s ↦ WithLp.toLp_ofLp 2 (η s)] at hfv
    exact hfv.trans hd
  obtain ⟨hMom_cd, hEL⟩ := TauCeti.contDiffOn_momentum_and_eulerLagrange hl
    (continuous_toEucGrad hgradQ) (continuous_toEucGrad hgradV) (contDiffOn_toLp_iff.2 hζ) hstat'
  rw [isEulerLagrangeOn_iff]; intro s hs
  have hMom_hd : HasDerivWithinAt (fun τ ↦ Gv (τ, u τ, derivWithin u (Icc 0 l) τ))
      (Gq (s, u s, derivWithin u (Icc 0 l) s)) (Icc 0 l) s := by
    dsimp only [Gq, Gv, u]; rw [← hEL s hs]
    exact (hMom_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hfun : (fun τ ↦ gradV (ζ τ) (derivWithin ζ (Icc 0 l) τ) τ) =
      fun τ ↦ (Gv (τ, u τ, derivWithin u (Icc 0 l) τ)).ofLp := funext fun τ ↦ by
    by_cases hτ : τ ∈ Icc (0 : ℝ) l
    · simp [Gv, toEucGrad, u, derivWithin_toLp (uniqueDiffOn_Icc hl) hζ hτ]
    · have hτc : τ ∉ closure (Icc (0 : ℝ) l) := by rwa [closure_Icc]
      simp [Gv, toEucGrad, u, derivWithin_zero_of_notMem_closure hτc]
  have hval : gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s =
      (Gq (s, u s, derivWithin u (Icc 0 l) s)).ofLp := by
    simp [Gq, toEucGrad, u, derivWithin_toLp (uniqueDiffOn_Icc hl) hζ hs]
  rw [hfun, hval]; exact (eucEquiv p).hasFDerivAt.comp_hasDerivWithinAt s hMom_hd

include hl hgradQ hgradV in
/-- Local minimality of `ζ` for `fixedEndAction L l` along `C¹` fixed-fixed variations yields
`IsEulerLagrangeOn gradQ gradV l ζ`. -/
theorem isEulerLagrangeOn_of_fixedEnd_isLocalMin
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ : ℝ → Fin p → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l)
    (hmin : ∀ h : ℝ → Fin p → ℝ, ContDiffOn ℝ 1 h (Icc 0 l) → SatisfiesFixedFixedBC l h →
      IsLocalMin (fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h)) 0) :
    IsEulerLagrangeOn gradQ gradV l ζ :=
  isEulerLagrangeOn_of_fixedEnd_stationary hl hgradQ hgradV hL hζ hLint fun h hh hbc ↦ by
    have hd := hasDerivAt_fixedEndAction hl hgradQ hgradV hL hζ hh hLint
    rwa [(hmin h hh hbc).hasDerivAt_eq_zero hd] at hd

include hl hgradQ hgradV in
/-- Stationarity of `fixedFreeAction L Bterm l` against `C¹` variations with `h 0 = 0` implies
`IsEulerLagrangeOn gradQ gradV l ζ` and `SatisfiesNaturalBC gradV gradB l ζ`. -/
theorem eulerLagrange_and_naturalBC_of_fixedFree_stationary
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ : ℝ → Fin p → ℝ} (hB : HasFDerivAt Bterm (dotProductCLM (gradB (ζ l))) (ζ l))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l)
    (hstat : ∀ h : ℝ → Fin p → ℝ, ContDiffOn ℝ 1 h (Icc 0 l) → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h)) 0 0) :
    IsEulerLagrangeOn gradQ gradV l ζ ∧ SatisfiesNaturalBC gradV gradB l ζ := by
  have hEL : IsEulerLagrangeOn gradQ gradV l ζ :=
    isEulerLagrangeOn_of_fixedEnd_stationary hl hgradQ hgradV hL hζ hLint fun h hh hbc ↦ by
      rw [satisfiesFixedFixedBC_iff] at hbc
      have hd := (hasDerivAt_fixedFreeAction hl hgradQ hgradV hL hB hζ hh hLint).unique
        (hstat h hh hbc.1)
      rw [hbc.2, dotProduct_zero, add_zero] at hd
      have hd_end := hasDerivAt_fixedEndAction hl hgradQ hgradV hL hζ hh hLint; rwa [hd] at hd_end
  refine ⟨hEL, satisfiesNaturalBC_iff.2 ?_⟩; have hEL' := isEulerLagrangeOn_iff.1 hEL
  let w := gradV (ζ l) (derivWithin ζ (Icc 0 l) l) l + gradB (ζ l)
  let h : ℝ → Fin p → ℝ := fun s ↦ (s / l) • w
  have hh : ContDiffOn ℝ 1 h (Icc 0 l) := (contDiffOn_id.div_const l).smul contDiffOn_const
  have hh0 : h 0 = 0 := by simp [h]
  have hhl : h l = w := by simp [h, div_self hl.ne']
  have hstat_h :=
    (hasDerivAt_fixedFreeAction hl hgradQ hgradV hL hB hζ hh hLint).unique (hstat h hh hh0)
  let pMom : ℝ → Fin p → ℝ := fun s ↦ gradV (ζ s) (derivWithin ζ (Icc 0 l) s) s
  have hp_cont : ContinuousOn pMom (Icc 0 l) := fun s hs ↦ (hEL' s hs).continuousWithinAt
  have hq_cont : ContinuousOn (fun s ↦ gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s) (Icc 0 l) :=
    hgradQ.comp_continuousOn (hζ.continuousOn.prodMk
      ((hζ.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl).prodMk continuousOn_id))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le
    (continuousOn_dotProduct_fn hp_cont hh.continuousOn) (fun s hs ↦ hasDerivAt_dotProduct_fn
      ((hEL' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((hh.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)))
    (((continuousOn_dotProduct_fn hq_cont hh.continuousOn).add (continuousOn_dotProduct_fn hp_cont
      (hh.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl))).intervalIntegrable_of_Icc hl.le)
  rw [hh0, dotProduct_zero, sub_zero, hhl] at hibp
  exact dotProduct_self_eq_zero.1 (by
    have hsum : pMom l ⬝ᵥ w + gradB (ζ l) ⬝ᵥ w = 0 := by rw [← hibp, ← hhl]; exact hstat_h
    simpa only [w, add_dotProduct] using hsum)

include hl hgradQ hgradV in
/-- Local minimality of `ζ` for `fixedFreeAction L Bterm l` along `C¹` variations with `h 0 = 0`
implies both `IsEulerLagrangeOn gradQ gradV l ζ` and `SatisfiesNaturalBC gradV gradB l ζ`. -/
theorem eulerLagrange_and_naturalBC_of_fixedFree_isLocalMin
    (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ q v : Fin p → ℝ, HasFDerivAt
      (fun uv : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv.1 uv.2 s)
      ((dotProductCLM (gradQ q v s)).coprod (dotProductCLM (gradV q v s))) (q, v))
    {ζ : ℝ → Fin p → ℝ} (hB : HasFDerivAt Bterm (dotProductCLM (gradB (ζ l))) (ζ l))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l))
    (hLint : IntervalIntegrable (fun s ↦ L (ζ s) (derivWithin ζ (Icc 0 l) s) s) volume 0 l)
    (hmin : ∀ h : ℝ → Fin p → ℝ, ContDiffOn ℝ 1 h (Icc 0 l) → h 0 = 0 →
      IsLocalMin (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h)) 0) :
    IsEulerLagrangeOn gradQ gradV l ζ ∧ SatisfiesNaturalBC gradV gradB l ζ :=
  eulerLagrange_and_naturalBC_of_fixedFree_stationary hl hgradQ hgradV hL hB hζ hLint
    fun h hh hh0 ↦ by
      have hd := hasDerivAt_fixedFreeAction hl hgradQ hgradV hL hB hζ hh hLint
      rwa [(hmin h hh hh0).hasDerivAt_eq_zero hd] at hd

end FirstVariation

/-! ### 2. Nonlinear Second Directional Derivative and Local-Min Positivity -/

section SecondDirectionalDerivative

variable {p : ℕ} {L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ}
  {gradQ gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ}
  {Qhess Chess Phess : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Matrix (Fin p) (Fin p) ℝ}
  {Bterm : (Fin p → ℝ) → ℝ} {gradB : (Fin p → ℝ) → Fin p → ℝ} {B : Matrix (Fin p) (Fin p) ℝ}

private lemma exists_tube_mem_open {l : ℝ} (hl : 0 < l) {Ω : Set ((Fin p → ℝ) × (Fin p → ℝ))}
    (hΩ : IsOpen Ω) {ζ h : ℝ → Fin p → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l))
    (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hζ_mem : ∀ s ∈ Icc (0 : ℝ) l, (ζ s, derivWithin ζ (Icc 0 l) s) ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ, ∀ s ∈ Icc (0 : ℝ) l,
      (ζ s + ε • h s, derivWithin ζ (Icc 0 l) s + ε • derivWithin h (Icc 0 l) s) ∈ Ω := by
  have huniq := uniqueDiffOn_Icc hl
  let γ₀ : ℝ → (Fin p → ℝ) × (Fin p → ℝ) := fun s ↦ (ζ s, derivWithin ζ (Icc 0 l) s)
  let η₀ : ℝ → (Fin p → ℝ) × (Fin p → ℝ) := fun s ↦ (h s, derivWithin h (Icc 0 l) s)
  obtain ⟨r, hr, hr_sub⟩ := (isCompact_Icc.image_of_continuousOn (hζ.continuousOn.prodMk
    (hζ.continuousOn_derivWithin huniq le_rfl))).exists_thickening_subset_open hΩ
      (by rintro _ ⟨s, hs, rfl⟩; exact hζ_mem s hs)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hh.continuousOn.prodMk (hh.continuousOn_derivWithin huniq le_rfl)).norm
  let Mpos : ℝ := max M 0 + 1; have hMpos : 0 < Mpos := by positivity
  refine ⟨r / (2 * Mpos), by positivity, fun ε hε s hs ↦
    hr_sub (Metric.mem_thickening_iff.2 ⟨γ₀ s, ⟨s, hs, rfl⟩, ?_⟩)⟩
  have hsub : (ζ s + ε • h s, derivWithin ζ (Icc 0 l) s + ε • derivWithin h (Icc 0 l) s) -
      γ₀ s = ε • η₀ s := by ext <;> simp [γ₀, η₀]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
  calc |ε| * ‖η₀ s‖ ≤ (r / (2 * Mpos)) * Mpos := mul_le_mul (abs_le.2 hε)
        ((hM (mem_image_of_mem (fun τ ↦ ‖η₀ τ‖) hs)).trans ((le_max_left M 0).trans (by linarith)))
        (norm_nonneg _) (by positivity)
    _ = r / 2 := by field_simp [hMpos.ne']
    _ < r := by linarith

private lemma hasDerivAt_intervalIntegral_of_continuousOn {l δ : ℝ} (hl : 0 < l) {F G : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn F.uncurry (Icc (-δ) δ ×ˢ Icc 0 l))
    (hG_cont : ContinuousOn G.uncurry (Icc (-δ) δ ×ˢ Icc 0 l))
    (hF_deriv : ∀ ε ∈ Icc (-δ) δ, ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun τ ↦ F τ s) (G ε s) ε)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..l, F τ s) (∫ s in (0 : ℝ)..l, G ε₀ s) ε₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hG_cont.norm
  have hint_fn : ∀ {H : ℝ → ℝ → ℝ}, ContinuousOn H.uncurry (Icc (-δ) δ ×ˢ Icc 0 l) →
      ∀ ε ∈ Icc (-δ) δ, Integrable (H ε) (volume.restrict (Ioc 0 l)) := fun hH ε hε ↦
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hε, hs⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_eq : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..l, F τ s) =
      fun τ : ℝ ↦ ∫ s, F τ s ∂(volume.restrict (Ioc 0 l)) :=
    funext fun τ ↦ intervalIntegral.integral_of_le hl.le
  rw [h_eq, intervalIntegral.integral_of_le hl.le]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (bound := fun _ ↦ M)
    (Icc_mem_nhds hε₀.1 hε₀.2)
    (eventually_of_mem (Icc_mem_nhds hε₀.1 hε₀.2) fun ε hε ↦ (hint_fn hF_cont ε hε).1)
    (hint_fn hF_cont ε₀ (Ioo_subset_Icc_self hε₀)) (hint_fn hG_cont ε₀ (Ioo_subset_Icc_self hε₀)).1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs ε hε
        exact hM (mem_image_of_mem _ (mk_mem_prod hε (Ioc_subset_Icc_self hs))))
    (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs ε hε
        exact hF_deriv ε hε s (Ioc_subset_Icc_self hs))).2

section SecondOrderHypotheses

variable {l : ℝ} (hl : 0 < l) {Ω : Set ((Fin p → ℝ) × (Fin p → ℝ))} (hΩ : IsOpen Ω)
  (hL_cont : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ L x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hgradQ : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ gradQ x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hgradV : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ gradV x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hQhess : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ Qhess x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hChess : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ Chess x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hPhess : ContinuousOn (fun x : ((Fin p → ℝ) × (Fin p → ℝ)) × ℝ ↦ Phess x.1.1 x.1.2 x.2)
    (Ω ×ˢ Icc 0 l))
  (hL : ∀ s ∈ Icc (0 : ℝ) l, ∀ uv ∈ Ω, HasFDerivAt
    (fun uv' : (Fin p → ℝ) × (Fin p → ℝ) ↦ L uv'.1 uv'.2 s)
    ((dotProductCLM (gradQ uv.1 uv.2 s)).coprod (dotProductCLM (gradV uv.1 uv.2 s))) uv)
  (hgradQ_d : ∀ s ∈ Icc (0 : ℝ) l, ∀ uv ∈ Ω, HasFDerivAt
    (fun uv' : (Fin p → ℝ) × (Fin p → ℝ) ↦ gradQ uv'.1 uv'.2 s)
    ((mulVecCLM (Qhess uv.1 uv.2 s)).coprod (mulVecCLM (Chess uv.1 uv.2 s))) uv)
  (hgradV_d : ∀ s ∈ Icc (0 : ℝ) l, ∀ uv ∈ Ω, HasFDerivAt
    (fun uv' : (Fin p → ℝ) × (Fin p → ℝ) ↦ gradV uv'.1 uv'.2 s)
    ((mulVecCLM (Chess uv.1 uv.2 s)ᵀ).coprod (mulVecCLM (Phess uv.1 uv.2 s))) uv)

include hl hΩ hL_cont hgradQ hgradV hQhess hChess hPhess hL hgradQ_d hgradV_d in
/-- Second directional derivative of `fixedFreeAction L Bterm l` along `ε ↦ ζ + ε • h` near
`ε = 0`, matching `2 * secondVariation l P C Q B h`. -/
theorem hasDerivAt_second_fixedFreeAction
    {ζ h : ℝ → Fin p → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hζ_mem : ∀ s ∈ Icc (0 : ℝ) l, (ζ s, derivWithin ζ (Icc 0 l) s) ∈ Ω)
    (hB1 : ∀ᶠ q in 𝓝 (ζ l), HasFDerivAt Bterm (dotProductCLM (gradB q)) q)
    (hB2 : HasFDerivAt gradB (mulVecCLM B) (ζ l)) :
    let ζ' := derivWithin ζ (Icc 0 l)
    let P : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Phess (ζ s) (ζ' s) s
    let C : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Chess (ζ s) (ζ' s) s
    let Q : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Qhess (ζ s) (ζ' s) s
    ∃ φ' : ℝ → ℝ, (∀ᶠ ε in 𝓝 (0 : ℝ),
        HasDerivAt (fun τ : ℝ ↦ fixedFreeAction L Bterm l (ζ + τ • h)) (φ' ε) ε) ∧
      HasDerivAt φ' (2 * secondVariation l P C Q B h) 0 := by
  have huniq := uniqueDiffOn_Icc hl
  let ζ' := derivWithin ζ (Icc 0 l); let h' := derivWithin h (Icc 0 l)
  obtain ⟨δ, hδ, hmem⟩ := exists_tube_mem_open hl hΩ hζ hh hζ_mem
  let γ : ℝ → ℝ → (Fin p → ℝ) × (Fin p → ℝ) := fun ε s ↦ (ζ s + ε • h s, ζ' s + ε • h' s)
  let Sbox := Icc (-δ) δ ×ˢ Icc (0 : ℝ) l
  have hsnd : MapsTo Prod.snd Sbox (Icc 0 l) := fun _ hp ↦ hp.2
  have hh_p : ContinuousOn (fun x : ℝ × ℝ ↦ h x.2) Sbox :=
    hh.continuousOn.comp continuousOn_snd hsnd
  have hh'_p : ContinuousOn (fun x : ℝ × ℝ ↦ h' x.2) Sbox :=
    (hh.continuousOn_derivWithin huniq le_rfl).comp continuousOn_snd hsnd
  have hγ_cont : ContinuousOn (fun x : ℝ × ℝ ↦ (γ x.1 x.2, x.2)) Sbox :=
    (((hζ.continuousOn.comp continuousOn_snd hsnd).add (continuousOn_fst.smul hh_p)).prodMk
      (((hζ.continuousOn_derivWithin huniq le_rfl).comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul hh'_p))).prodMk (continuousOn_id.comp continuousOn_snd hsnd)
  have hγ_maps : MapsTo (fun x : ℝ × ℝ ↦ (γ x.1 x.2, x.2)) Sbox (Ω ×ˢ Icc 0 l) :=
    fun x hx ↦ ⟨hmem x.1 hx.1 x.2 hx.2, hx.2⟩
  let F : ℝ → ℝ → ℝ := fun ε s ↦ L (γ ε s).1 (γ ε s).2 s
  let G : ℝ → ℝ → ℝ := fun ε s ↦
    (gradQ (γ ε s).1 (γ ε s).2 s ⬝ᵥ h s) + (gradV (γ ε s).1 (γ ε s).2 s ⬝ᵥ h' s)
  let H : ℝ → ℝ → ℝ := fun ε s ↦
    ((Qhess (γ ε s).1 (γ ε s).2 s *ᵥ h s + Chess (γ ε s).1 (γ ε s).2 s *ᵥ h' s) ⬝ᵥ h s) +
    (((Chess (γ ε s).1 (γ ε s).2 s)ᵀ *ᵥ h s + Phess (γ ε s).1 (γ ε s).2 s *ᵥ h' s) ⬝ᵥ h' s)
  have hCh := hChess.comp hγ_cont hγ_maps
  have hF_cont : ContinuousOn F.uncurry Sbox := hL_cont.comp hγ_cont hγ_maps
  have hG_cont : ContinuousOn G.uncurry Sbox :=
    (continuousOn_dotProduct_fn (hgradQ.comp hγ_cont hγ_maps) hh_p).fun_add
      (continuousOn_dotProduct_fn (hgradV.comp hγ_cont hγ_maps) hh'_p)
  have hH_cont : ContinuousOn H.uncurry Sbox :=
    (continuousOn_dotProduct_fn ((continuousOn_mulVec_fn (hQhess.comp hγ_cont hγ_maps) hh_p).fun_add
      (continuousOn_mulVec_fn hCh hh'_p)) hh_p).fun_add (continuousOn_dotProduct_fn
      ((continuousOn_mulVec_fn (continuousOn_matrix_iff.2 fun i j ↦
        continuousOn_matrix_iff.1 hCh j i) hh_p).fun_add
      (continuousOn_mulVec_fn (hPhess.comp hγ_cont hγ_maps) hh'_p)) hh'_p)
  have hline : ∀ ε s, HasDerivAt (fun τ ↦ γ τ s) (h s, h' s) ε := fun ε s ↦ by
    simpa [γ] using (((hasDerivAt_id ε).smul_const (h s)).const_add (ζ s)).prodMk
      (((hasDerivAt_id ε).smul_const (h' s)).const_add (ζ' s))
  have hF_deriv : ∀ ε ∈ Icc (-δ) δ, ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun τ ↦ F τ s) (G ε s) ε :=
    fun ε hε s hs ↦ by
      simpa [F, G, Function.comp_def] using
        (hL s hs (γ ε s) (hmem ε hε s hs)).comp_hasDerivAt ε (hline ε s)
  have hG_deriv : ∀ ε ∈ Icc (-δ) δ, ∀ s ∈ Icc (0 : ℝ) l, HasDerivAt (fun τ ↦ G τ s) (H ε s) ε :=
    fun ε hε s hs ↦
      (show HasDerivAt (fun τ ↦ gradQ (γ τ s).1 (γ τ s).2 s ⬝ᵥ h s) _ ε from by
        simpa only [Function.comp_def, dotProductCLM_apply, ContinuousLinearMap.coprod_apply,
          mulVecCLM_apply, dotProduct_comm (h s)] using (dotProductCLM (h s)).hasFDerivAt
          |>.comp_hasDerivAt ε ((hgradQ_d s hs (γ ε s) (hmem ε hε s hs)).comp_hasDerivAt ε
            (hline ε s))).fun_add
      (show HasDerivAt (fun τ ↦ gradV (γ τ s).1 (γ τ s).2 s ⬝ᵥ h' s) _ ε from by
        simpa only [Function.comp_def, dotProductCLM_apply, ContinuousLinearMap.coprod_apply,
          mulVecCLM_apply, dotProduct_comm (h' s)] using (dotProductCLM (h' s)).hasFDerivAt
          |>.comp_hasDerivAt ε ((hgradV_d s hs (γ ε s) (hmem ε hε s hs)).comp_hasDerivAt ε
            (hline ε s)))
  have haction_eq : (fun ε : ℝ ↦ ∫ s in (0 : ℝ)..l, F ε s) =
      fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h) := funext fun ε ↦ by
    rw [fixedEndAction_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hl.le] at hs
    have hd : derivWithin (fun τ ↦ (ζ + ε • h) τ) (Icc 0 l) s = ζ' s + ε • h' s :=
      ((hζ.differentiableOn one_ne_zero s hs).hasDerivWithinAt.add
        ((hh.differentiableOn one_ne_zero s hs).hasDerivWithinAt.const_smul ε)).derivWithin
        (huniq s hs)
    simp [F, γ, hd]
  have hline_l : ∀ ε, HasDerivAt (fun τ : ℝ ↦ ζ l + τ • h l) (h l) ε := fun ε ↦ by
    simpa using ((hasDerivAt_id ε).smul_const (h l)).const_add (ζ l)
  have hB_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      HasDerivAt (fun τ : ℝ ↦ Bterm (ζ l + τ • h l)) (gradB (ζ l + ε • h l) ⬝ᵥ h l) ε := by
    have hc : Continuous (fun ε : ℝ ↦ ζ l + ε • h l) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun ε : ℝ ↦ ζ l + ε • h l) (𝓝 0) (𝓝 (ζ l)) := by
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    exact (htend.eventually hB1).mono fun ε hBε ↦ by
      simpa [Function.comp_def] using hBε.comp_hasDerivAt ε (hline_l ε)
  have hB_second : HasDerivAt (fun ε : ℝ ↦ gradB (ζ l + ε • h l) ⬝ᵥ h l) ((B *ᵥ h l) ⬝ᵥ h l) 0 := by
    have hB2' : HasFDerivAt gradB (mulVecCLM B) (ζ l + (0 : ℝ) • h l) := by
      simpa only [zero_smul, add_zero] using hB2
    simpa [Function.comp_def, dotProduct_comm (h l)] using
      (dotProductCLM (h l)).hasFDerivAt.comp_hasDerivAt 0 (hB2'.comp_hasDerivAt 0 (hline_l 0))
  refine ⟨fun ε ↦ (∫ s in (0 : ℝ)..l, G ε s) + (gradB (ζ l + ε • h l) ⬝ᵥ h l), ?_, ?_⟩
  · filter_upwards [eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      (fun ε hε ↦ hasDerivAt_intervalIntegral_of_continuousOn hl hF_cont hG_cont hF_deriv hε),
      hB_ev] with ε h1 h2
    have hfun : (fun τ : ℝ ↦ fixedFreeAction L Bterm l (ζ + τ • h)) =
        fun τ : ℝ ↦ (∫ s in (0 : ℝ)..l, F τ s) + Bterm (ζ l + τ • h l) := funext fun τ ↦ by
      have hτ := congrFun haction_eq τ; rw [fixedEndAction_def] at hτ
      rw [fixedFreeAction_def, ← hτ]; rfl
    rw [hfun]; exact h1.add h2
  · have hsum := (hasDerivAt_intervalIntegral_of_continuousOn hl hG_cont hH_cont hG_deriv
      ⟨neg_lt_zero.2 hδ, hδ⟩).add hB_second
    have hH0 : (∫ s in (0 : ℝ)..l, H 0 s) + ((B *ᵥ h l) ⬝ᵥ h l) =
        2 * secondVariation l (fun s ↦ Phess (ζ s) (ζ' s) s)
          (fun s ↦ Chess (ζ s) (ζ' s) s) (fun s ↦ Qhess (ζ s) (ζ' s) s) B h := by
      rw [secondVariation_def]
      have hint_eq : (∫ s in (0 : ℝ)..l, H 0 s) = ∫ s in (0 : ℝ)..l, secondVariationIntegrand l
          (fun s ↦ Phess (ζ s) (ζ' s) s) (fun s ↦ Chess (ζ s) (ζ' s) s)
          (fun s ↦ Qhess (ζ s) (ζ' s) s) h s := intervalIntegral.integral_congr fun s _ ↦ by
        simp only [H, γ, zero_smul, add_zero, secondVariationIntegrand_apply, add_dotProduct]
        rw [dotProduct_comm _ (h s), dotProduct_comm _ (h s),
          dotProduct_comm _ (h' s), dotProduct_comm _ (h' s)]; dsimp only [h']; ring
      rw [hint_eq]; ring
    rwa [hH0] at hsum

include hl hΩ hL_cont hgradQ hgradV hQhess hChess hPhess hL hgradQ_d hgradV_d in
/-- Second-order necessary condition for a local minimum of the fixed-free action. -/
theorem secondVariation_nonneg_of_isLocalMin_fixedFreeAction {ζ h : ℝ → Fin p → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hζ_mem : ∀ s ∈ Icc (0 : ℝ) l, (ζ s, derivWithin ζ (Icc 0 l) s) ∈ Ω)
    (hB1 : ∀ᶠ q in 𝓝 (ζ l), HasFDerivAt Bterm (dotProductCLM (gradB q)) q)
    (hB2 : HasFDerivAt gradB (mulVecCLM B) (ζ l))
    (hmin : IsLocalMin (fun ε : ℝ ↦ fixedFreeAction L Bterm l (ζ + ε • h)) 0) :
    let ζ' := derivWithin ζ (Icc 0 l)
    0 ≤ secondVariation l (fun s ↦ Phess (ζ s) (ζ' s) s)
      (fun s ↦ Chess (ζ s) (ζ' s) s) (fun s ↦ Qhess (ζ s) (ζ' s) s) B h := by
  obtain ⟨φ', hφ1, hφ2⟩ := hasDerivAt_second_fixedFreeAction hl hΩ hL_cont hgradQ hgradV
    hQhess hChess hPhess hL hgradQ_d hgradV_d hζ hh hζ_mem hB1 hB2
  have hd2 := hφ2.congr_of_eventuallyEq (hφ1.mono fun ε hε ↦ hε.deriv)
  have hnn := ContDiff.second_deriv_nonneg_of_isLocalMin
    (hφ1.mono fun ε hε ↦ hε.differentiableAt) hd2.differentiableAt hmin
  rw [hd2.deriv] at hnn; linarith

include hl hΩ hL_cont hgradQ hgradV hQhess hChess hPhess hL hgradQ_d hgradV_d in
/-- Second-order necessary condition for a local minimum of the fixed-endpoint action. -/
theorem secondVariationFixed_nonneg_of_isLocalMin_fixedEndAction {ζ h : ℝ → Fin p → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 l)) (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hζ_mem : ∀ s ∈ Icc (0 : ℝ) l, (ζ s, derivWithin ζ (Icc 0 l) s) ∈ Ω)
    (hmin : IsLocalMin (fun ε : ℝ ↦ fixedEndAction L l (ζ + ε • h)) 0) :
    let ζ' := derivWithin ζ (Icc 0 l)
    0 ≤ secondVariationFixed l (fun s ↦ Phess (ζ s) (ζ' s) s)
      (fun s ↦ Chess (ζ s) (ζ' s) s) (fun s ↦ Qhess (ζ s) (ζ' s) s) h := by
  have hB1 : ∀ᶠ q in 𝓝 (ζ l), HasFDerivAt (0 : (Fin p → ℝ) → ℝ) (dotProductCLM (0 : Fin p → ℝ)) q :=
    Eventually.of_forall fun q ↦ by
      rw [show dotProductCLM (0 : Fin p → ℝ) = 0 from by ext; simp]; exact hasFDerivAt_const 0 q
  have hB2 : HasFDerivAt (0 : (Fin p → ℝ) → Fin p → ℝ) (mulVecCLM (0 : Matrix (Fin p) (Fin p) ℝ))
      (ζ l) := by
    rw [show mulVecCLM (0 : Matrix (Fin p) (Fin p) ℝ) = 0 from by ext _ _; simp]
    exact hasFDerivAt_const (0 : Fin p → ℝ) (ζ l)
  simpa only [secondVariation_zero_boundary] using
    secondVariation_nonneg_of_isLocalMin_fixedFreeAction hl hΩ hL_cont hgradQ hgradV hQhess hChess
      hPhess hL hgradQ_d hgradV_d hζ hh hζ_mem hB1 hB2
      (by simpa only [fixedFreeAction_zero_boundary] using hmin)

end SecondOrderHypotheses

end SecondDirectionalDerivative

/-! ### 3. Integration by Parts and Self-Adjointness of the Jacobi Operator -/

section SecondVariationIBP

variable {p : ℕ} {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
  {B : Matrix (Fin p) (Fin p) ℝ} (hP : ContDiffOn ℝ 1 P (Icc 0 l))
  (hC : ContDiffOn ℝ 1 C (Icc 0 l)) (hQ : ContinuousOn Q (Icc 0 l))

include hl hP hC in
private lemma contDiffOn_jacobiMomentum {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 2 h (Icc 0 l)) :
    ContDiffOn ℝ 1 (jacobiMomentum l P C h) (Icc 0 l) := by
  have hh' := hh.derivWithin (uniqueDiffOn_Icc hl) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hh1 := hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h1 : ContDiffOn ℝ 1 (fun s ↦ P s *ᵥ derivWithin h (Icc 0 l) s) (Icc 0 l) := by
    rw [contDiffOn_pi]; intro i; simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hP) i j).mul ((contDiffOn_pi.1 hh') j)
  have h2 : ContDiffOn ℝ 1 (fun s ↦ (C s)ᵀ *ᵥ h s) (Icc 0 l) := by
    rw [contDiffOn_pi]; intro i; simp only [mulVec, dotProduct, transpose_apply]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hC) j i).mul ((contDiffOn_pi.1 hh1) j)
  rw [funext (jacobiMomentum_apply l P C h)]; exact h1.add h2

include hl hP hC hQ in
private lemma bilinear_secondVariation_eq_jacobiOp_add_boundary
    {u v : ℝ → Fin p → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 l)) (hv : ContDiffOn ℝ 2 v (Icc 0 l))
    (hP_uv : ∀ s ∈ Icc (0 : ℝ) l, derivWithin u (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin v (Icc 0 l) s) =
      (P s *ᵥ derivWithin u (Icc 0 l) s) ⬝ᵥ derivWithin v (Icc 0 l) s)
    (hQ_uv : ∀ s ∈ Icc (0 : ℝ) l, u s ⬝ᵥ (Q s *ᵥ v s) = (Q s *ᵥ u s) ⬝ᵥ v s) :
    (∫ s in (0 : ℝ)..l,
      ((derivWithin u (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin v (Icc 0 l) s)) +
        (u s ⬝ᵥ (C s *ᵥ derivWithin v (Icc 0 l) s)) +
        (derivWithin u (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ v s)) + (u s ⬝ᵥ (Q s *ᵥ v s)))) +
      ((B *ᵥ u l) ⬝ᵥ v l) = (∫ s in (0 : ℝ)..l, (jacobiOp l P C Q u s ⬝ᵥ v s)) +
        ((jacobiMomentum l P C u l + B *ᵥ u l) ⬝ᵥ v l) - (jacobiMomentum l P C u 0 ⬝ᵥ v 0) := by
  have huniq := uniqueDiffOn_Icc hl
  let m := jacobiMomentum l P C u; have hm := contDiffOn_jacobiMomentum hl hP hC hu
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu' := hu1.continuousOn_derivWithin huniq le_rfl
  have hm' := hm.continuousOn_derivWithin huniq le_rfl
  have hint_prod : IntervalIntegrable
      (fun s ↦ derivWithin m (Icc 0 l) s ⬝ᵥ v s + m s ⬝ᵥ derivWithin v (Icc 0 l) s) volume 0 l :=
    ((continuousOn_dotProduct_fn hm' hv1.continuousOn).add
      (continuousOn_dotProduct_fn hm.continuousOn
        (hv1.continuousOn_derivWithin huniq le_rfl))).intervalIntegrable_of_Icc hl.le
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le
    (continuousOn_dotProduct_fn hm.continuousOn hv1.continuousOn) (fun s hs ↦
      hasDerivAt_dotProduct_fn
        ((hm.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))
        ((hv1.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))) hint_prod
  have hOp : ContinuousOn (jacobiOp l P C Q u) (Icc 0 l) := by
    rw [funext (jacobiOp_def l P C Q u)]
    exact (hm'.neg.add (continuousOn_mulVec_fn hC.continuousOn hu')).add
      (continuousOn_mulVec_fn hQ hu1.continuousOn)
  have hpt : ∀ s ∈ Icc (0 : ℝ) l,
      (derivWithin u (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin v (Icc 0 l) s)) +
        (u s ⬝ᵥ (C s *ᵥ derivWithin v (Icc 0 l) s)) +
        (derivWithin u (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ v s)) + (u s ⬝ᵥ (Q s *ᵥ v s)) =
      (jacobiOp l P C Q u s ⬝ᵥ v s) +
        (derivWithin m (Icc 0 l) s ⬝ᵥ v s + m s ⬝ᵥ derivWithin v (Icc 0 l) s) := fun s hs ↦ by
    dsimp only [m]; rw [jacobiOp_def, jacobiMomentum_apply]
    simp only [add_dotProduct, neg_dotProduct]
    have h1 := hP_uv s hs; have h4 := hQ_uv s hs
    have h2 := (dotProduct_transpose_mulVec (C s) (u s) (derivWithin v (Icc 0 l) s)).symm
    have h3 : derivWithin u (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ v s) =
        (C s *ᵥ derivWithin u (Icc 0 l) s) ⬝ᵥ v s := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]
    linarith
  rw [intervalIntegral.integral_congr fun s hs ↦ hpt s (uIcc_of_le hl.le ▸ hs),
    intervalIntegral.integral_add
      ((continuousOn_dotProduct_fn hOp hv1.continuousOn).intervalIntegrable_of_Icc hl.le)
      hint_prod, hibp, add_dotProduct]
  ring

include hl hP hC hQ in
/-- Integration by parts identity expressing `secondVariation l P C Q B h` via `jacobiOp` and
endpoint boundary terms at `s = 0` and `s = l`. -/
theorem secondVariation_eq_jacobiOp_add_boundary {h : ℝ → Fin p → ℝ}
    (hh : ContDiffOn ℝ 2 h (Icc 0 l)) :
    secondVariation l P C Q B h =
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..l, (jacobiOp l P C Q h s ⬝ᵥ h s)) +
        (1 / 2 : ℝ) * ((jacobiMomentum l P C h l + B *ᵥ h l) ⬝ᵥ h l) -
        (1 / 2 : ℝ) * (jacobiMomentum l P C h 0 ⬝ᵥ h 0) := by
  have hbil := bilinear_secondVariation_eq_jacobiOp_add_boundary (B := B) hl hP hC hQ hh hh
    (fun _ _ ↦ dotProduct_comm _ _) (fun _ _ ↦ dotProduct_comm _ _)
  rw [secondVariation_def]
  have hint : (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s) + ((B *ᵥ h l) ⬝ᵥ h l) =
      (∫ s in (0 : ℝ)..l, (jacobiOp l P C Q h s ⬝ᵥ h s)) +
        ((jacobiMomentum l P C h l + B *ᵥ h l) ⬝ᵥ h l) - (jacobiMomentum l P C h 0 ⬝ᵥ h 0) := by
    simpa only [secondVariationIntegrand_apply] using hbil
  linarith

include hl hP hC hQ in
/-- Simplified Jacobi-operator form of `secondVariationFixed` under `SatisfiesFixedFixedBC l h`. -/
theorem secondVariationFixed_eq_jacobiOp_of_fixedFixedBC {h : ℝ → Fin p → ℝ}
    (hh : ContDiffOn ℝ 2 h (Icc 0 l)) (hbc : SatisfiesFixedFixedBC l h) :
    secondVariationFixed l P C Q h =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l, (jacobiOp l P C Q h s ⬝ᵥ h s) := by
  rw [satisfiesFixedFixedBC_iff] at hbc
  have h0 := secondVariation_eq_jacobiOp_add_boundary (B := 0) hl hP hC hQ hh
  rw [secondVariation_zero_boundary, hbc.1, hbc.2, dotProduct_zero, dotProduct_zero] at h0; linarith

include hl hP hC hQ in
/-- Simplified Jacobi-operator form of `secondVariation` under `SatisfiesLinearizedBC l P C B h`. -/
theorem secondVariation_eq_jacobiOp_of_linearizedBC {h : ℝ → Fin p → ℝ}
    (hh : ContDiffOn ℝ 2 h (Icc 0 l)) (hbc : SatisfiesLinearizedBC l P C B h) :
    secondVariation l P C Q B h =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l, (jacobiOp l P C Q h s ⬝ᵥ h s) := by
  rw [satisfiesLinearizedBC_iff, ← jacobiMomentum_apply] at hbc
  have h0 := secondVariation_eq_jacobiOp_add_boundary (B := B) hl hP hC hQ hh
  rw [hbc.1, hbc.2, zero_dotProduct, dotProduct_zero] at h0; linarith

/-- Formal self-adjointness of `jacobiOp l P C Q` on `C²` variations satisfying
`SatisfiesLinearizedBC l P C B` when `P(s)`, `Q(s)`, and `B` are symmetric. -/
theorem jacobiOp_selfAdjoint_of_linearizedBC {l : ℝ} (hl : 0 < l)
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_symm : ∀ s ∈ Icc (0 : ℝ) l, (P s).IsSymm)
    (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm) (hB_symm : B.IsSymm)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) {u v : ℝ → Fin p → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 l))
    (hv : ContDiffOn ℝ 2 v (Icc 0 l)) (hbc_u : SatisfiesLinearizedBC l P C B u)
    (hbc_v : SatisfiesLinearizedBC l P C B v) :
    (∫ s in (0 : ℝ)..l, (jacobiOp l P C Q u s ⬝ᵥ v s)) =
      ∫ s in (0 : ℝ)..l, (u s ⬝ᵥ jacobiOp l P C Q v s) := by
  rw [satisfiesLinearizedBC_iff, ← jacobiMomentum_apply] at hbc_u hbc_v
  have hPsym : ∀ x y : ℝ → Fin p → ℝ, ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin x (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin y (Icc 0 l) s) =
        (P s *ᵥ derivWithin x (Icc 0 l) s) ⬝ᵥ derivWithin y (Icc 0 l) s := fun x y s hs ↦ by
    rw [dotProduct_comm, dotProduct_mulVec_of_isSymm (hP_symm s hs), dotProduct_comm]
  have hQsym : ∀ x y : ℝ → Fin p → ℝ, ∀ s ∈ Icc (0 : ℝ) l,
      x s ⬝ᵥ (Q s *ᵥ y s) = (Q s *ᵥ x s) ⬝ᵥ y s := fun x y s hs ↦ by
    rw [dotProduct_comm, dotProduct_mulVec_of_isSymm (hQ_symm s hs), dotProduct_comm]
  have huv := bilinear_secondVariation_eq_jacobiOp_add_boundary (B := B) hl hP hC hQ hu hv
    (hPsym u v) (hQsym u v)
  have hvu := bilinear_secondVariation_eq_jacobiOp_add_boundary (B := B) hl hP hC hQ hv hu
    (hPsym v u) (hQsym v u)
  rw [hbc_u.2, hbc_v.1, zero_dotProduct, dotProduct_zero, add_zero, sub_zero] at huv
  rw [hbc_v.2, hbc_u.1, zero_dotProduct, dotProduct_zero, add_zero, sub_zero] at hvu
  have hsym_int : (∫ s in (0 : ℝ)..l,
      ((derivWithin u (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin v (Icc 0 l) s)) +
        (u s ⬝ᵥ (C s *ᵥ derivWithin v (Icc 0 l) s)) +
        (derivWithin u (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ v s)) + (u s ⬝ᵥ (Q s *ᵥ v s)))) =
      ∫ s in (0 : ℝ)..l,
      ((derivWithin v (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin u (Icc 0 l) s)) +
        (v s ⬝ᵥ (C s *ᵥ derivWithin u (Icc 0 l) s)) +
        (derivWithin v (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ u s)) + (v s ⬝ᵥ (Q s *ᵥ u s))) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hl.le] at hs
    have h1 := hPsym u v s hs; have h4 := hQsym u v s hs
    have h2 := (dotProduct_transpose_mulVec (C s) (u s) (derivWithin v (Icc 0 l) s)).symm.trans
      (dotProduct_comm _ _)
    have h3 : derivWithin u (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ v s) =
        v s ⬝ᵥ (C s *ᵥ derivWithin u (Icc 0 l) s) := by
      rw [dotProduct_comm (derivWithin u (Icc 0 l) s), dotProduct_transpose_mulVec]
    rw [dotProduct_comm (P s *ᵥ _)] at h1; rw [dotProduct_comm (Q s *ᵥ _)] at h4; linarith
  have hsym_bd : (B *ᵥ u l) ⬝ᵥ v l = (B *ᵥ v l) ⬝ᵥ u l := by
    rw [dotProduct_mulVec_of_isSymm hB_symm, dotProduct_comm]
  have hcomm : (∫ s in (0 : ℝ)..l, (jacobiOp l P C Q v s ⬝ᵥ u s)) =
      ∫ s in (0 : ℝ)..l, (u s ⬝ᵥ jacobiOp l P C Q v s) :=
    intervalIntegral.integral_congr fun s _ ↦ dotProduct_comm _ _
  linarith

end SecondVariationIBP

/-! ### 4. Accessory Extremal Uniqueness and Non-Conjugacy -/

section AccessoryUniqueness

variable {p : ℕ} {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
  {B : Matrix (Fin p) (Fin p) ℝ} (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
  (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
  (hQ : ContinuousOn Q (Icc 0 l))

include hl hP hC in
private lemma contDiffOn_jacobiMatrixMomentum {U : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hU : ContDiffOn ℝ 2 U (Icc 0 l)) :
    ContDiffOn ℝ 1 (jacobiMatrixMomentum l P C U) (Icc 0 l) := by
  have hU' := hU.derivWithin (uniqueDiffOn_Icc hl) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  rw [funext (jacobiMatrixMomentum_apply l P C U)]; exact (contDiffOn_matrix_mul hP hU').add
    (contDiffOn_matrix_mul (contDiffOn_matrix_transpose hC)
      (hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
include hl hP_pos hP hC in
private lemma isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero {U : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hU : ContDiffOn ℝ 2 U (Icc 0 l)) (hOp : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0) :
    ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
      U (jacobiMatrixMomentum l P C U) (Icc 0 l) := by
  have hMom_cd := contDiffOn_jacobiMatrixMomentum hl hP hC hU
  have hU'_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin U (Icc 0 l) s =
      jacobiM11 P C s * U s + jacobiM12 P s * jacobiMatrixMomentum l P C U s := fun s hs ↦ by
    calc derivWithin U (Icc 0 l) s = ((P s)⁻¹ * P s) * derivWithin U (Icc 0 l) s := by
          rw [posDef_nonsing_inv_mul (hP_pos s hs), Matrix.one_mul]
      _ = jacobiM11 P C s * U s + jacobiM12 P s * jacobiMatrixMomentum l P C U s := by
          rw [jacobiMatrixMomentum_apply]
          simp only [jacobiM11, jacobiM12, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc]; abel
  refine ⟨fun s hs ↦ ((hU.differentiableOn (by norm_num) s hs).hasDerivWithinAt).congr_deriv
      (hU'_eq s hs), fun s hs ↦ ?_⟩
  have hVd : HasDerivWithinAt (jacobiMatrixMomentum l P C U)
      (derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s) (Icc 0 l) s :=
    (hMom_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hOps := hOp s hs; rw [jacobiMatrixOp_def] at hOps
  have hV' : derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s =
      C s * derivWithin U (Icc 0 l) s + Q s * U s :=
    neg_add_eq_zero.1 (by simpa only [add_assoc] using hOps)
  refine hVd.congr_deriv ?_; rw [hV', hU'_eq s hs]
  simp only [jacobiM21, jacobiM22, jacobiM11, jacobiM12, Matrix.mul_add, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
include hl hP hC in
private lemma vecToMat_isAccessoryExtremal_data {h : ℝ → Fin p → ℝ}
    (hh : IsAccessoryExtremalOn l P C Q h) :
    ContDiffOn ℝ 2 (fun s ↦ vecToMat (h s)) (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q (fun τ ↦ vecToMat (h τ)) s = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ)) s =
        vecToMat (jacobiMomentum l P C h s) := by
  rw [isAccessoryExtremalOn_iff] at hh; have huniq := uniqueDiffOn_Icc hl
  have hderiv_vec : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin (fun τ ↦ vecToMat (h τ)) (Icc 0 l) s = vecToMat (derivWithin h (Icc 0 l) s) :=
    fun s hs ↦ derivWithin_vecToMat huniq (hh.1.differentiableOn (by norm_num)) hs
  have hMom_eq : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ)) s =
      vecToMat (jacobiMomentum l P C h s) := fun s hs ↦ by
    rw [jacobiMatrixMomentum_apply, jacobiMomentum_apply, hderiv_vec s hs,
      mul_vecToMat, mul_vecToMat]; ext i j; simp [vecToMat]
  refine ⟨contDiffOn_matrix_iff.2 fun i _ ↦ (contDiffOn_pi.1 hh.1) i, fun s hs ↦ ?_, hMom_eq⟩
  have hd := (((contDiffOn_jacobiMomentum hl hP hC hh.1).differentiableOn one_ne_zero)
    s hs).hasDerivWithinAt
  have hMom_deriv : derivWithin (jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ))) (Icc 0 l) s =
      vecToMat (derivWithin (jacobiMomentum l P C h) (Icc 0 l) s) :=
    ((hasDerivWithinAt_matrix_iff.2 fun i _ ↦ (hasDerivWithinAt_pi.1 hd) i).congr
      hMom_eq (hMom_eq s hs)).derivWithin (huniq s hs)
  rw [jacobiMatrixOp_def, hMom_deriv, hderiv_vec s hs, mul_vecToMat, mul_vecToMat]
  have hOps := hh.2 s hs; rw [jacobiOp_def] at hOps; ext i j; simpa [vecToMat] using congrFun hOps i

include hl hP_pos hP hC hQ in
/-- Uniqueness of solutions to the homogeneous Jacobi differential equations on `[0, l]`. -/
theorem eq_zero_on_of_isAccessoryExtremalOn {h : ℝ → Fin p → ℝ}
    (hh : IsAccessoryExtremalOn l P C Q h) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) l) (hh₀ : h s₀ = 0)
    (hh'₀ : derivWithin h (Icc 0 l) s₀ = 0) : ∀ s ∈ Icc (0 : ℝ) l, h s = 0 := by
  obtain ⟨hU2, hOpU, hMomU⟩ := vecToMat_isAccessoryExtremal_data hl hP hC hh
  have hRadon := isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hU2 hOpU
  have hPinv := contDiffOn_matrix_inv_of_posDef hP_pos hP
  have hV₀ : jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ)) s₀ = 0 := by
    rw [hMomU s₀ hs₀, vecToMat_eq_zero_iff, jacobiMomentum_apply, hh₀, hh'₀,
      mulVec_zero, mulVec_zero, add_zero]
  obtain ⟨hUeq, _⟩ := ODE.eqOn_Icc_of_isRadonLinearSolOn
    (contDiffOn_matrix_mul hPinv.neg (contDiffOn_matrix_transpose hC)).continuousOn
    hPinv.continuousOn (hQ.sub (contDiffOn_matrix_mul (contDiffOn_matrix_mul hC hPinv)
      (contDiffOn_matrix_transpose hC)).continuousOn) (contDiffOn_matrix_mul hC hPinv).continuousOn
    hs₀ hRadon (ODE.isRadonLinearSolOn_zero _ _ _ _ _) ((vecToMat_eq_zero_iff (h s₀)).2 hh₀) hV₀
  exact fun s hs ↦ (vecToMat_eq_zero_iff (h s)).1 (hUeq hs)

include hl hP_pos hP hC hQ in
/-- Under `P(s) > 0`, the free endpoint `s = l` cannot be conjugate to itself. -/
theorem not_isConjugateToFreeEnd_self : ¬ IsConjugateToFreeEnd l P C Q B l := by
  rw [isConjugateToFreeEnd_iff]; rintro ⟨hl_mem, h, hh_ext, ⟨s₁, hs₁, hs₁_ne⟩, hhl, hh_bc⟩
  rw [hhl, mulVec_zero, mulVec_zero, add_zero, add_zero] at hh_bc
  have hh'l : derivWithin h (Icc 0 l) l = 0 := by
    calc derivWithin h (Icc 0 l) l = ((P l)⁻¹ * P l) *ᵥ derivWithin h (Icc 0 l) l := by
          rw [posDef_nonsing_inv_mul (hP_pos l hl_mem), one_mulVec]
      _ = (P l)⁻¹ *ᵥ (P l *ᵥ derivWithin h (Icc 0 l) l) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hh_bc, mulVec_zero]
  exact hs₁_ne
    (eq_zero_on_of_isAccessoryExtremalOn hl hP_pos hP hC hQ hh_ext hl_mem hhl hh'l s₁ hs₁)

include hl hP_pos hP hC hQ in
/-- Any point `lStar` conjugate to the free endpoint `s = l` lies strictly in `[0, l)`. -/
theorem lt_of_isConjugateToFreeEnd {lStar : ℝ} (hconj : IsConjugateToFreeEnd l P C Q B lStar) :
    0 ≤ lStar ∧ lStar < l := by
  refine ⟨(isConjugateToFreeEnd_iff.1 hconj).1.1,
    lt_of_le_of_ne (isConjugateToFreeEnd_iff.1 hconj).1.2 ?_⟩
  rintro rfl; exact not_isConjugateToFreeEnd_self hl hP_pos hP hC hQ hconj

/-- The left fixed endpoint `σ = 0` is never a fixed-fixed conjugate point. -/
theorem not_isFixedConjugatePoint_zero (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    ¬ IsFixedConjugatePoint l P C Q 0 := by
  rw [isFixedConjugatePoint_def]; rintro ⟨_, h, _, ⟨s, hs, hne⟩, h0, _⟩
  exact hne ((le_antisymm hs.2 hs.1) ▸ h0)

end AccessoryUniqueness

end Papers.arxiv_2407_07601
