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
public import Papers.arxiv_2407_07601.VariationalJacobi

import PaperLib.Analysis.ODE.MatrixRiccati
import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Necessary Jacobi Condition and Matrix Riccati Theory

Fundamental matrix Jacobi solutions, the variational matrix Riccati equation, the Legendre–Clebsch
perfect-square transformation, and the necessary Jacobi second-variation positivity theorems for
both fixed-free and fixed-endpoint variational problems on `[0, l]`.

## Main declarations

* Terminal matrix Jacobi uniqueness, existence, and non-conjugacy criterion:
  `eq_on_of_jacobiMatrix_terminal`,
  `not_hasFreeEndConjugatePointOn_iff_det_ne_zero_of_jacobiMatrix_terminal`,
  `exists_fundamental_jacobiMatrix_terminal`.
* Variational matrix Riccati existence and perfect-square identities:
  `exists_isVariationalRiccatiSolOn_of_no_conjugatePoint`, `secondVariation_eq_riccati_square`,
  `secondVariationFixed_eq_riccati_square`.
* Necessary Jacobi positivity for fixed-free and fixed-endpoint problems:
  `secondVariation_nonneg_of_no_conjugatePoint`,
  `secondVariation_pos_of_no_conjugatePoint_of_zero_left`,
  `secondVariation_pos_of_no_conjugatePoint`, `secondVariation_eq_zero_iff_eq_zero_on`,
  `secondVariationFixed_pos_of_no_fixedConjugatePoint`,
  `secondVariationFixed_nonneg_of_no_fixedConjugatePoint`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`):
* `\label{eqn:conjugate_points}` (lines 154–158): fixed-endpoint Jacobi positivity
  `secondVariationFixed_pos_of_no_fixedConjugatePoint`,
  `secondVariationFixed_nonneg_of_no_fixedConjugatePoint`.
* `\label{eqn:second_variation_integral}`–`\label{eqn:Ricatti_BCs}` (lines 196–246, Theorem 1):
  `eq_on_of_jacobiMatrix_terminal`, `exists_fundamental_jacobiMatrix_terminal`,
  `exists_isVariationalRiccatiSolOn_of_no_conjugatePoint`, `secondVariation_eq_riccati_square`,
  `secondVariation_nonneg_of_no_conjugatePoint`,
  `secondVariation_pos_of_no_conjugatePoint_of_zero_left`,
  `secondVariation_pos_of_no_conjugatePoint`, `secondVariation_eq_zero_iff_eq_zero_on`.
  In the prose proof of Theorem 1 (line 208), `W(l) + B = O` corresponds to `W l = -B` whereas
  Eqs. (15) and (17) (lines 233 and 243) require `W l = B`; the formal theorems follow Eqs. (15)
  and (17) with `W l = B`.

## Formalization Notes
None.
-/

public section
noncomputable section

open ContinuousLinearMap Filter Matrix MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Interval Matrix.Norms.Elementwise

namespace Papers.arxiv_2407_07601

/-! ### 0. Matrix, Bilinear-Map, and Radon Helpers -/
section Helpers

private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin p)
private def eucEquiv (p : ℕ) : Euc p ≃L[ℝ] (Fin p → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv
private lemma hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' S t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 h i) j,
    fun h ↦ hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_pi.2 fun j ↦ h i j⟩
private lemma hd_inst_to_normed {m n : Type*} [Finite m] [Finite n] {X : ℝ → Matrix m n ℝ}
    {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ}
    (h : @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix instContinuousSMulMatrix X X' S t) :
    HasDerivWithinAt X X' S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n; exact h
private lemma hd_normed_to_inst {m n : Type*} [Finite m] [Finite n] {X : ℝ → Matrix m n ℝ}
    {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt X X' S t) :
    @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix instContinuousSMulMatrix X X' S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n; exact h
private lemma continuousOn_matrix_iff {α : Type*} [TopologicalSpace α] {m n : Type*}
    [Finite m] [Finite n] {A : α → Matrix m n ℝ} {S : Set α} :
    ContinuousOn A S ↔ ∀ i j, ContinuousOn (fun t ↦ A t i j) S := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ continuousOn_pi.1 (continuousOn_pi.1 h i) j,
    fun h ↦ continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ h i j⟩
private lemma contDiffOn_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix m n ℝ} {S : Set ℝ} :
    ContDiffOn ℝ k A S ↔ ∀ i j, ContDiffOn ℝ k (fun s ↦ A s i j) S :=
  ⟨fun h i j ↦ (contDiffOn_pi.1 (contDiffOn_pi.1 h i)) j,
   fun h ↦ contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ h i j⟩
private lemma continuousOn_matrix_mul {α : Type*} [TopologicalSpace α] {k m n : Type*}
    [Finite k] [Fintype m] [Finite n] {A : α → Matrix k m ℝ} {B : α → Matrix m n ℝ}
    {S : Set α} (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun s ↦ A s * B s) S :=
  continuousOn_matrix_iff.2 fun i j ↦ continuousOn_finsetSum Finset.univ fun r _ ↦
    (continuousOn_matrix_iff.1 hA i r).mul (continuousOn_matrix_iff.1 hB r j)
private lemma hasDerivWithinAt_mulVec_const {p : ℕ} {M : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {M' : Matrix (Fin p) (Fin p) ℝ} {c : Fin p → ℝ} {S : Set ℝ} {s : ℝ}
    (hM : HasDerivWithinAt M M' S s) : HasDerivWithinAt (fun τ ↦ M τ *ᵥ c) (M' *ᵥ c) S s :=
  hasDerivWithinAt_pi.2 fun i ↦ by
    simpa only [mulVec, dotProduct] using HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_matrix_iff.1 hM i j).mul_const (c j)
private lemma hasDerivWithinAt_mulVec {p : ℕ} {M : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {M' : Matrix (Fin p) (Fin p) ℝ} {x : ℝ → Fin p → ℝ} {x' : Fin p → ℝ} {S : Set ℝ} {s : ℝ}
    (hM : HasDerivWithinAt M M' S s) (hx : HasDerivWithinAt x x' S s) :
    HasDerivWithinAt (fun τ ↦ M τ *ᵥ x τ) (M' *ᵥ x s + M s *ᵥ x') S s :=
  hasDerivWithinAt_pi.2 fun i ↦ by
    simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_matrix_iff.1 hM i j).mul
        ((hasDerivWithinAt_pi.1 hx) j) : HasDerivWithinAt (fun τ ↦ ∑ j : Fin p, M τ i j * x τ j)
          (∑ j : Fin p, (M' i j * x s j + M s i j * x' j)) S s)
private lemma hasDerivWithinAt_matrix_transpose {p : ℕ} {A : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {A' : Matrix (Fin p) (Fin p) ℝ} {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) :
    HasDerivWithinAt (fun τ ↦ (A τ)ᵀ) A'ᵀ S s :=
  hasDerivWithinAt_matrix_iff.2 fun i j ↦ hasDerivWithinAt_matrix_iff.1 hA j i
private lemma hasDerivWithinAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) (hB : HasDerivWithinAt B B' S s) :
    HasDerivWithinAt (fun τ ↦ A τ * B τ) (A' * B s + A s * B') S s := by
  rw [hasDerivWithinAt_matrix_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.add_apply]
  simpa only [Finset.sum_add_distrib] using (HasDerivWithinAt.fun_sum fun k _ ↦
    (hasDerivWithinAt_matrix_iff.1 hA i k).mul (hasDerivWithinAt_matrix_iff.1 hB k j) :
    HasDerivWithinAt (fun τ ↦ ∑ k : m, A τ i k * B τ k j)
      (∑ k : m, (A' i k * B s k j + A s i k * B' k j)) S s)
private lemma hasDerivAt_dotProduct_fn {p : ℕ} {f g : ℝ → Fin p → ℝ} {f' g' : Fin p → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  simpa only [dotProduct, Finset.sum_add_distrib] using (HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_pi.1 hf) i).mul ((hasDerivAt_pi.1 hg) i) :
    HasDerivAt (fun τ ↦ ∑ i : Fin p, f τ i * g τ i) (∑ i : Fin p, (f' i * g s i + f s i * g' i)) s)
private lemma continuousOn_dotProduct_fn {α : Type*} [TopologicalSpace α] {p : ℕ}
    {f g : α → Fin p → ℝ} {S : Set α} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s ↦ f s ⬝ᵥ g s) S :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_pi.1 hf i).mul (continuousOn_pi.1 hg i)
private lemma continuousOn_mulVec_fn {α : Type*} [TopologicalSpace α] {p : ℕ}
    {M : α → Matrix (Fin p) (Fin p) ℝ} {v : α → Fin p → ℝ} {S : Set α}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) : ContinuousOn (fun s ↦ M s *ᵥ v s) S :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_matrix_iff.1 hM i j).mul (continuousOn_pi.1 hv j)
private lemma dotProduct_mulVec_of_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (u v : Fin p → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
private lemma dotProduct_transpose_mulVec' {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin p → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, dotProduct_comm]
private lemma posDef_nonsing_inv_mul {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
private lemma posDef_mul_nonsing_inv {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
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
private lemma contDiffOn_matrix_inv_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {S : Set ℝ} (hA_det : ∀ s ∈ S, (A s).det ≠ 0)
    (hA : ContDiffOn ℝ 1 A S) : ContDiffOn ℝ 1 (fun s ↦ (A s)⁻¹) S := by
  have hadj : ContDiffOn ℝ 1 (fun s ↦ (A s).adjugate) S := contDiffOn_matrix_iff.2 fun i j ↦ by
    have hupd : ContDiffOn ℝ 1 (fun s ↦ (A s).updateRow j (Pi.single i (1 : ℝ))) S :=
      contDiffOn_matrix_iff.2 fun r c ↦ by
        by_cases hr : r = j
        · subst hr; simpa only [Matrix.updateRow_self] using contDiffOn_const
        · simpa only [Matrix.updateRow_ne hr] using (contDiffOn_matrix_iff.1 hA) r c
    simpa only [Matrix.adjugate_apply] using contDiffOn_matrix_det hupd
  rw [contDiffOn_matrix_iff]; intro i j
  have hinv : (fun s ↦ (A s)⁻¹ i j) = fun s ↦ ((A s).det)⁻¹ * (A s).adjugate i j := by
    ext s; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]; exact ((contDiffOn_matrix_det hA).inv hA_det).mul ((contDiffOn_matrix_iff.1 hadj) i j)
private lemma contDiffOn_matrix_inv_of_posDef {p : ℕ} {l : ℝ} {P : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) :
    ContDiffOn ℝ 1 (fun s ↦ (P s)⁻¹) (Icc 0 l) :=
  contDiffOn_matrix_inv_of_det_ne_zero (fun s hs ↦ (hP_pos s hs).det_pos.ne') hP
private def vecToMat {p : ℕ} (v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i _ ↦ v i
private lemma mul_vecToMat {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    M * vecToMat v = vecToMat (M *ᵥ v) := by
  ext i j; simp [vecToMat, Matrix.mul_apply, mulVec, dotProduct]
private lemma derivWithin_vecToMat {p : ℕ} {x : ℝ → Fin p → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hx : DifferentiableOn ℝ x S) {s : ℝ} (hs : s ∈ S) :
    derivWithin (fun τ ↦ vecToMat (x τ)) S s = vecToMat (derivWithin x S s) :=
  (hasDerivWithinAt_matrix_iff.2 fun i _ ↦
    (hasDerivWithinAt_pi.1 (hx s hs).hasDerivWithinAt) i).derivWithin (hS s hs)
private def mulLeftMatBilin (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun X ↦ A * X, map_add' := fun X Y ↦ Matrix.mul_add A X Y
          map_smul' := fun c X ↦ by simp [Matrix.mul_smul] }
      map_add' := fun A B ↦ by ext X i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext X i j; simp [Matrix.smul_mul] }
    (Fintype.card m : ℝ) fun A X ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ calc
        ‖(A * X) i j‖ = |∑ k : m, A i k * X k j| := rfl
        _ ≤ ∑ k : m, |A i k * X k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : m, ‖A‖ * ‖X‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
            ((norm_le_pi_norm (X k) j).trans (norm_le_pi_norm X k)) (abs_nonneg _) (norm_nonneg A)
        _ = (Fintype.card m : ℝ) * ‖A‖ * ‖X‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
private lemma exists_linear_matrix_ivp_Icc {m n : Type*} [Fintype m] [Finite n]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → Matrix m m ℝ} (hA : ContinuousOn A (Icc a b))
    (Y₀ : Matrix m n ℝ) :
    ∃ Y : ℝ → Matrix m n ℝ, Y a = Y₀ ∧ ∀ t ∈ Icc a b,
      @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.addCommGroup Matrix.module
        instTopologicalSpaceMatrix instContinuousSMulMatrix Y (A t * Y t) (Icc a b) t := by
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨Y, hYa, hYd, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc hab
    ((mulLeftMatBilin m n).continuous.comp_continuousOn hA)
    (continuousOn_const (c := (0 : Matrix m n ℝ))) Y₀
  exact ⟨Y, hYa, fun t ht ↦ hd_normed_to_inst ((hYd t ht).congr_deriv (by
    change (mulLeftMatBilin m n (A t)) (Y t) + 0 = A t * Y t
    rw [add_zero]; rfl))⟩
private lemma eqOn_Icc_of_hasDerivWithinAt_const_matrix {p : ℕ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {Y : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y 0 (Icc a b) t) (h0 : Y t₀ = 0) :
    EqOn Y 0 (Icc a b) := by
  have h1 : ODE.IsRadonLinearSolOn (0 : ℝ → Matrix (Fin p) (Fin p) ℝ) 0 0 0 Y 0 (Icc a b) :=
    ⟨fun t ht ↦ hd_normed_to_inst ((hY t ht).congr_deriv (by simp)),
     fun t _ ↦ hd_normed_to_inst
       ((hasDerivWithinAt_const t (Icc a b) (0 : Matrix (Fin p) (Fin p) ℝ)).congr_deriv (by simp))⟩
  exact (ODE.eqOn_Icc_of_isRadonLinearSolOn continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const ht₀ h1 (ODE.isRadonLinearSolOn_zero _ _ _ _ _)
    (by simp [h0]) rfl).1
private lemma eqOn_Icc_of_hasDerivWithinAt_zero_euc {p : ℕ} {a b : ℝ}
    {Y : ℝ → Fin p → ℝ} (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y 0 (Icc a b) t) (h0 : Y a = 0) :
    ∀ s ∈ Icc a b, Y s = 0 := fun s hs ↦
  congrArg WithLp.ofLp (ODE.eqOn_Icc_of_hasDerivWithinAt_linear
    (X := Euc p) (𝕜 := ℝ) (A := 0) (f := 0) continuousOn_const
    (fun t ht ↦ by simpa using (eucEquiv p).symm.hasFDerivAt.comp_hasDerivWithinAt t (hY t ht))
    (fun t _ ↦ by simpa using hasDerivWithinAt_const t (Icc a b) (0 : Euc p)) (by simp [h0]) hs)

private def jacobiM11 {p : ℕ} (P C : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := -(P s)⁻¹ * (C s)ᵀ
private def jacobiM12 {p : ℕ} (P : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := (P s)⁻¹
private def jacobiM21 {p : ℕ} (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :=
  Q s - C s * (P s)⁻¹ * (C s)ᵀ
private def jacobiM22 {p : ℕ} (P C : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) := C s * (P s)⁻¹

section JacobiMatrixHelpers
variable {p : ℕ} {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
  (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
  (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
  (hQ : ContinuousOn Q (Icc 0 l))
include hl hP hC in
private lemma contDiffOn_jacobiMomentum_aux {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 2 h (Icc 0 l)) :
    ContDiffOn ℝ 1 (jacobiMomentum l P C h) (Icc 0 l) := by
  have hh' := hh.derivWithin (uniqueDiffOn_Icc hl) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  rw [funext (jacobiMomentum_apply l P C h)]
  exact (contDiffOn_pi.2 fun i ↦ by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hP) i j).mul
      ((contDiffOn_pi.1 hh') j)).add
    (contDiffOn_pi.2 fun i ↦ by
      simp only [mulVec, dotProduct, transpose_apply]
      exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hC) j i).mul
        ((contDiffOn_pi.1 (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))) j))
include hl hP hC in
private lemma contDiffOn_jacobiMatrixMomentum {U : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hU : ContDiffOn ℝ 2 U (Icc 0 l)) :
    ContDiffOn ℝ 1 (jacobiMatrixMomentum l P C U) (Icc 0 l) := by
  have hU' := hU.derivWithin (uniqueDiffOn_Icc hl) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  rw [funext (jacobiMatrixMomentum_apply l P C U)]
  exact (contDiffOn_matrix_mul hP hU').add (contDiffOn_matrix_mul (contDiffOn_matrix_transpose hC)
    (hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
include hl hP_pos hP hC in
private lemma isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero {U : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hU : ContDiffOn ℝ 2 U (Icc 0 l)) (hOp : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0) :
    ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
      U (jacobiMatrixMomentum l P C U) (Icc 0 l) := by
  have hU'_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin U (Icc 0 l) s =
      jacobiM11 P C s * U s + jacobiM12 P s * jacobiMatrixMomentum l P C U s := fun s hs ↦ by
    calc derivWithin U (Icc 0 l) s = ((P s)⁻¹ * P s) * derivWithin U (Icc 0 l) s := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hP_pos s hs).det_pos.ne'),
            Matrix.one_mul]
      _ = jacobiM11 P C s * U s + jacobiM12 P s * jacobiMatrixMomentum l P C U s := by
          rw [jacobiMatrixMomentum_apply]
          simp only [jacobiM11, jacobiM12, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc]; abel
  refine ⟨fun s hs ↦ hd_normed_to_inst
      ((hU.differentiableOn (by norm_num) s hs).hasDerivWithinAt.congr_deriv (hU'_eq s hs)),
    fun s hs ↦ hd_normed_to_inst ?_⟩
  have hOps := hOp s hs; rw [jacobiMatrixOp_def] at hOps
  have hV' : derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s =
      C s * derivWithin U (Icc 0 l) s + Q s * U s :=
    neg_add_eq_zero.1 (by simpa only [add_assoc] using hOps)
  refine ((contDiffOn_jacobiMatrixMomentum hl hP hC hU).differentiableOn
    one_ne_zero s hs).hasDerivWithinAt.congr_deriv ?_
  change derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s =
    jacobiM21 P C Q s * U s + jacobiM22 P C s * jacobiMatrixMomentum l P C U s
  rw [hV', hU'_eq s hs]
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
    rw [jacobiMatrixMomentum_apply, jacobiMomentum_apply, hderiv_vec s hs, mul_vecToMat,
      mul_vecToMat]; ext i j; simp [vecToMat]
  refine ⟨contDiffOn_matrix_iff.2 fun i _ ↦ (contDiffOn_pi.1 hh.1) i, fun s hs ↦ ?_, hMom_eq⟩
  have hd := ((contDiffOn_jacobiMomentum_aux hl hP hC hh.1).differentiableOn
    one_ne_zero s hs).hasDerivWithinAt
  have hMom_deriv : derivWithin (jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ))) (Icc 0 l) s =
      vecToMat (derivWithin (jacobiMomentum l P C h) (Icc 0 l) s) :=
    ((hasDerivWithinAt_matrix_iff.2 fun i _ ↦ (hasDerivWithinAt_pi.1 hd) i).congr
      hMom_eq (hMom_eq s hs)).derivWithin (huniq s hs)
  rw [jacobiMatrixOp_def, hMom_deriv, hderiv_vec s hs, mul_vecToMat, mul_vecToMat]
  have hOps := hh.2 s hs; rw [jacobiOp_def] at hOps; ext i j; simpa [vecToMat] using congrFun hOps i
include hP_pos hP hC hQ in
private lemma radon_coeff_continuous :
    ContinuousOn (jacobiM11 P C) (Icc 0 l) ∧ ContinuousOn (jacobiM12 P) (Icc 0 l) ∧
      ContinuousOn (jacobiM21 P C Q) (Icc 0 l) ∧ ContinuousOn (jacobiM22 P C) (Icc 0 l) := by
  have hPinv := contDiffOn_matrix_inv_of_posDef hP_pos hP
  exact ⟨(contDiffOn_matrix_mul hPinv.neg (contDiffOn_matrix_transpose hC)).continuousOn,
    hPinv.continuousOn, hQ.sub (contDiffOn_matrix_mul (contDiffOn_matrix_mul hC hPinv)
      (contDiffOn_matrix_transpose hC)).continuousOn, (contDiffOn_matrix_mul hC hPinv).continuousOn⟩
include hl hP_pos hP hC hQ in
private lemma radon_sol_to_jacobiMatrixOp {U V : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hRadon : ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
      U V (Icc 0 l)) :
    ContDiffOn ℝ 2 U (Icc 0 l) ∧ ContDiffOn ℝ 1 V (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C U s = V s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0) := by
  have huniq := uniqueDiffOn_Icc hl
  have hPinv := contDiffOn_matrix_inv_of_posDef hP_pos hP
  obtain ⟨h11c, h12c, h21c, h22c⟩ := radon_coeff_continuous hP_pos hP hC hQ
  have hU' : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin U (Icc 0 l) s = jacobiM11 P C s * U s + jacobiM12 P s * V s :=
    fun s hs ↦ (hd_inst_to_normed (hRadon.1 s hs)).derivWithin (huniq s hs)
  have hV' : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin V (Icc 0 l) s = jacobiM21 P C Q s * U s + jacobiM22 P C s * V s :=
    fun s hs ↦ (hd_inst_to_normed (hRadon.2 s hs)).derivWithin (huniq s hs)
  have hU1 : ContDiffOn ℝ 1 U (Icc 0 l) := (contDiffOn_one_iff_derivWithin huniq).2
    ⟨fun s hs ↦ (hd_inst_to_normed (hRadon.1 s hs)).differentiableWithinAt,
      ((continuousOn_matrix_mul h11c hRadon.continuousOn.1).add
        (continuousOn_matrix_mul h12c hRadon.continuousOn.2)).congr fun s hs ↦ by
          change derivWithin U (Icc 0 l) s = _; exact hU' s hs⟩
  have hV1 : ContDiffOn ℝ 1 V (Icc 0 l) := (contDiffOn_one_iff_derivWithin huniq).2
    ⟨fun s hs ↦ (hd_inst_to_normed (hRadon.2 s hs)).differentiableWithinAt,
      ((continuousOn_matrix_mul h21c hRadon.continuousOn.1).add
        (continuousOn_matrix_mul h22c hRadon.continuousOn.2)).congr fun s hs ↦ by
          change derivWithin V (Icc 0 l) s = _; exact hV' s hs⟩
  have hU2 : ContDiffOn ℝ 2 U (Icc 0 l) := (contDiffOn_succ_iff_derivWithin huniq).2
    ⟨hU1.differentiableOn one_ne_zero, by simp,
      ((contDiffOn_matrix_mul (contDiffOn_matrix_mul hPinv.neg (contDiffOn_matrix_transpose hC))
        hU1).add (contDiffOn_matrix_mul hPinv hV1)).congr fun s hs ↦ by
          change derivWithin U (Icc 0 l) s = _; exact hU' s hs⟩
  have hMom : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C U s = V s := fun s hs ↦ by
    rw [jacobiMatrixMomentum_apply, hU' s hs]
    simp only [jacobiM11, jacobiM12, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hP_pos s hs).det_pos.ne'),
      Matrix.one_mul]; abel
  refine ⟨hU2, hV1, hMom, fun s hs ↦ ?_⟩
  have hMd : derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s = derivWithin V (Icc 0 l) s :=
    ((hV1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.congr hMom
      (hMom s hs)).derivWithin (huniq s hs)
  rw [jacobiMatrixOp_def, hMd, hV' s hs, hU' s hs]
  simp only [jacobiM21, jacobiM22, jacobiM11, jacobiM12, Matrix.mul_add, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
include hl in
private lemma isAccessoryExtremalOn_radon_mulVec_const {U V : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hRadon : ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
      U V (Icc 0 l)) (hU2 : ContDiffOn ℝ 2 U (Icc 0 l)) (hV1 : ContDiffOn ℝ 1 V (Icc 0 l))
    (hMomU : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C U s = V s) (c : Fin p → ℝ) :
    IsAccessoryExtremalOn l P C Q (fun s ↦ U s *ᵥ c) ∧
      ∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l P C (fun τ ↦ U τ *ᵥ c) s = V s *ᵥ c := by
  have huniq := uniqueDiffOn_Icc hl
  let h : ℝ → Fin p → ℝ := fun s ↦ U s *ᵥ c
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 l) := contDiffOn_pi.2 fun i ↦ by
    simp only [h, mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hU2) i j).mul contDiffOn_const
  have hh_d : ∀ s ∈ Icc (0 : ℝ) l, derivWithin h (Icc 0 l) s = derivWithin U (Icc 0 l) s *ᵥ c :=
    fun s hs ↦ (hasDerivWithinAt_mulVec_const
      ((hU2.differentiableOn (by norm_num) s hs).hasDerivWithinAt)).derivWithin (huniq s hs)
  have hh_mom : ∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l P C h s = V s *ᵥ c := fun s hs ↦ by
    rw [jacobiMomentum_apply, hh_d s hs, ← hMomU s hs, jacobiMatrixMomentum_apply]
    simp [h, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  refine ⟨isAccessoryExtremalOn_iff.2 ⟨hh2, fun s hs ↦ ?_⟩, hh_mom⟩
  have hMd : derivWithin (jacobiMomentum l P C h) (Icc 0 l) s = derivWithin V (Icc 0 l) s *ᵥ c :=
    ((hasDerivWithinAt_mulVec_const (c := c) ((hV1.differentiableOn
      one_ne_zero s hs).hasDerivWithinAt)).congr hh_mom (hh_mom s hs)).derivWithin (huniq s hs)
  have hU' : derivWithin U (Icc 0 l) s = jacobiM11 P C s * U s + jacobiM12 P s * V s :=
    (hd_inst_to_normed (hRadon.1 s hs)).derivWithin (huniq s hs)
  have hV' : derivWithin V (Icc 0 l) s = jacobiM21 P C Q s * U s + jacobiM22 P C s * V s :=
    (hd_inst_to_normed (hRadon.2 s hs)).derivWithin (huniq s hs)
  rw [jacobiOp_def, hMd, hh_d s hs, hV', hU']
  simp only [jacobiM21, jacobiM22, jacobiM11, jacobiM12, Matrix.mulVec_mulVec]
  rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
  rw [show -((Q s - C s * (P s)⁻¹ * (C s)ᵀ) * U s + C s * (P s)⁻¹ * V s) +
        C s * (-(P s)⁻¹ * (C s)ᵀ * U s + (P s)⁻¹ * V s) + Q s * U s = 0 by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]; abel, Matrix.zero_mulVec]

end JacobiMatrixHelpers
end Helpers

/-! ### 1. Terminal Matrix Jacobi Existence, Uniqueness & Non-Conjugacy -/

section TerminalMatrixJacobi

variable {p : ℕ}

private lemma exists_radon_terminal_ivp {l : ℝ} (hl : 0 < l)
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} (B : Matrix (Fin p) (Fin p) ℝ)
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) :
    ∃ U V : ℝ → Matrix (Fin p) (Fin p) ℝ,
      ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
        U V (Icc 0 l) ∧ U l = 1 ∧ V l = -B := by
  obtain ⟨h11c, h12c, h21c, h22c⟩ := radon_coeff_continuous hP_pos hP hC hQ
  let A : ℝ → Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := fun s ↦
    Matrix.fromBlocks (jacobiM11 P C s) (jacobiM12 P s) (jacobiM21 P C Q s) (jacobiM22 P C s)
  have hA_cont : ContinuousOn A (Icc 0 l) := by
    rw [continuousOn_matrix_iff]; rintro (i | i) (j | j)
    · exact continuousOn_matrix_iff.1 h11c i j
    · exact continuousOn_matrix_iff.1 h12c i j
    · exact continuousOn_matrix_iff.1 h21c i j
    · exact continuousOn_matrix_iff.1 h22c i j
  have hmaps : MapsTo (fun τ : ℝ ↦ l - τ) (Icc 0 l) (Icc 0 l) :=
    fun τ hτ ↦ ⟨sub_nonneg.2 hτ.2, sub_le_self l hτ.1⟩
  obtain ⟨Y_rev, hY0, hY_deriv⟩ := exists_linear_matrix_ivp_Icc hl.le
    (hA_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
    (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (-B))
  let Y : ℝ → Matrix (Fin p ⊕ Fin p) (Fin p) ℝ := fun s ↦ Y_rev (l - s)
  have hY_d : ∀ s ∈ Icc (0 : ℝ) l,
      @HasDerivWithinAt ℝ _ (Matrix (Fin p ⊕ Fin p) (Fin p) ℝ) Matrix.addCommGroup Matrix.module
        instTopologicalSpaceMatrix instContinuousSMulMatrix Y (A s * Y s) (Icc 0 l) s :=
    fun s hs ↦ by
      have hsub : HasDerivWithinAt (fun τ : ℝ ↦ l - τ) (-1 : ℝ) (Icc 0 l) s := by
        simpa using ((hasDerivAt_id s).const_sub l).hasDerivWithinAt
      refine hd_normed_to_inst
        (((hd_inst_to_normed (hY_deriv (l - s) (hmaps hs))).scomp s hsub hmaps).congr_deriv ?_)
      change (-1 : ℝ) • (-A (l - (l - s)) * Y_rev (l - s)) = A s * Y s
      simp only [Y, sub_sub_cancel, neg_smul, one_smul, Matrix.neg_mul, neg_neg]
  refine ⟨fun s ↦ (Y s).toRows₁, fun s ↦ (Y s).toRows₂,
    ODE.hasDerivWithinAt_fromBlocks_mul_iff_isRadonLinearSolOn.1 hY_d,
    by simp [Y, hY0], by simp [Y, hY0]⟩

/-- Uniqueness for the terminal matrix Jacobi problem on `[0, l]`: any two `C²` matrix solutions
`U₁, U₂` of `jacobiMatrixOp l P C Q U = 0` with `U(l) = 1` and `SatisfiesMatrixTerminalBC l P C B U`
agree everywhere on `[0, l]`. -/
theorem eq_on_of_jacobiMatrix_terminal
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l))
    (hC : ContDiffOn ℝ 1 C (Icc 0 l)) (hQ : ContinuousOn Q (Icc 0 l))
    {U₁ U₂ : ℝ → Matrix (Fin p) (Fin p) ℝ} (hU₁ : ContDiffOn ℝ 2 U₁ (Icc 0 l))
    (hOp₁ : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U₁ s = 0)
    (hUl₁ : U₁ l = 1) (hTerm₁ : SatisfiesMatrixTerminalBC l P C B U₁)
    (hU₂ : ContDiffOn ℝ 2 U₂ (Icc 0 l))
    (hOp₂ : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U₂ s = 0)
    (hUl₂ : U₂ l = 1) (hTerm₂ : SatisfiesMatrixTerminalBC l P C B U₂) :
    EqOn U₁ U₂ (Icc 0 l) := by
  obtain ⟨h11c, h12c, h21c, h22c⟩ := radon_coeff_continuous hP_pos hP hC hQ
  have hMom_eq : jacobiMatrixMomentum l P C U₁ l = jacobiMatrixMomentum l P C U₂ l := by
    have h1 := satisfiesMatrixTerminalBC_iff.1 hTerm₁
    have h2 := satisfiesMatrixTerminalBC_iff.1 hTerm₂
    rw [← jacobiMatrixMomentum_apply, hUl₁, Matrix.mul_one] at h1
    rw [← jacobiMatrixMomentum_apply, hUl₂, Matrix.mul_one] at h2
    rw [add_eq_zero_iff_eq_neg.1 h1, add_eq_zero_iff_eq_neg.1 h2]
  exact (ODE.eqOn_Icc_of_isRadonLinearSolOn h11c h12c h21c h22c ⟨hl.le, le_rfl⟩
    (isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hU₁ hOp₁)
    (isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hU₂ hOp₂)
    (hUl₁.trans hUl₂.symm) hMom_eq).1

/-- Criterion for absence of free-end conjugate points on `[0, l]` in terms of any terminal matrix
Jacobi solution `U` satisfying `U(l) = 1` and `SatisfiesMatrixTerminalBC l P C B U`. -/
theorem not_hasFreeEndConjugatePointOn_iff_det_ne_zero_of_jacobiMatrix_terminal
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l))
    (hC : ContDiffOn ℝ 1 C (Icc 0 l)) (hQ : ContinuousOn Q (Icc 0 l))
    {U : ℝ → Matrix (Fin p) (Fin p) ℝ} (hU2 : ContDiffOn ℝ 2 U (Icc 0 l))
    (hOp : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0)
    (hUl : U l = 1) (hTerm : SatisfiesMatrixTerminalBC l P C B U) :
    ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l) ↔ ∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0 := by
  have huniq := uniqueDiffOn_Icc hl
  have hRadon := isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hU2 hOp
  let V := jacobiMatrixMomentum l P C U
  have hV1 : ContDiffOn ℝ 1 V (Icc 0 l) := contDiffOn_jacobiMatrixMomentum hl hP hC hU2
  have hVl : V l = -B := by
    have hT := satisfiesMatrixTerminalBC_iff.1 hTerm
    rw [← jacobiMatrixMomentum_apply, hUl, Matrix.mul_one] at hT
    exact add_eq_zero_iff_eq_neg.1 hT
  have hU' : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin U (Icc 0 l) s = jacobiM11 P C s * U s + jacobiM12 P s * V s :=
    fun s hs ↦ (hd_inst_to_normed (hRadon.1 s hs)).derivWithin (huniq s hs)
  have hV' : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin V (Icc 0 l) s = jacobiM21 P C Q s * U s + jacobiM22 P C s * V s :=
    fun s hs ↦ (hd_inst_to_normed (hRadon.2 s hs)).derivWithin (huniq s hs)
  constructor
  · intro h_no_conj lStar hlStar; by_contra hdet
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    let h : ℝ → Fin p → ℝ := fun s ↦ U s *ᵥ c
    have hh2 : ContDiffOn ℝ 2 h (Icc 0 l) := by
      rw [contDiffOn_pi]; intro i; simp only [h, mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hU2) i j).mul contDiffOn_const
    have hh_d : ∀ s ∈ Icc (0 : ℝ) l, derivWithin h (Icc 0 l) s = derivWithin U (Icc 0 l) s *ᵥ c :=
      fun s hs ↦ (hasDerivWithinAt_mulVec_const
        ((hU2.differentiableOn (by norm_num) s hs).hasDerivWithinAt)).derivWithin (huniq s hs)
    have hh_mom : ∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l P C h s = V s *ᵥ c := fun s hs ↦ by
      rw [jacobiMomentum_apply, hh_d s hs]; dsimp only [V]; rw [jacobiMatrixMomentum_apply]
      simp [h, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have hh_ext : IsAccessoryExtremalOn l P C Q h := by
      rw [isAccessoryExtremalOn_iff]; refine ⟨hh2, fun s hs ↦ ?_⟩
      have hMd : derivWithin (jacobiMomentum l P C h) (Icc 0 l) s =
          derivWithin V (Icc 0 l) s *ᵥ c :=
        ((hasDerivWithinAt_mulVec_const (c := c)
          ((hV1.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).congr hh_mom
          (hh_mom s hs)).derivWithin (huniq s hs)
      rw [jacobiOp_def, hMd, hh_d s hs, hV' s hs, hU' s hs]
      simp only [h, jacobiM21, jacobiM22, jacobiM11, jacobiM12, Matrix.mulVec_mulVec]
      rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
      rw [show -((Q s - C s * (P s)⁻¹ * (C s)ᵀ) * U s + C s * (P s)⁻¹ * V s) +
            C s * (-(P s)⁻¹ * (C s)ᵀ * U s + (P s)⁻¹ * V s) + Q s * U s = 0 by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]; abel, Matrix.zero_mulVec]
    have hhl : h l = c := by simp [h, hUl]
    have hh_bc : P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0 := by
      rw [← jacobiMomentum_apply, hh_mom l ⟨hl.le, le_rfl⟩, hhl, hVl, Matrix.neg_mulVec,
        neg_add_cancel]
    exact h_no_conj (hasFreeEndConjugatePointOn_iff.2 ⟨lStar, hlStar, isConjugateToFreeEnd_iff.2
      ⟨hlStar, h, hh_ext, ⟨l, ⟨hl.le, le_rfl⟩, hhl ▸ hc_ne⟩, hc_ker, hh_bc⟩⟩)
  · intro hdet hconj
    obtain ⟨lStar, hlStar, hconj'⟩ := hasFreeEndConjugatePointOn_iff.1 hconj
    obtain ⟨_, h, hh_ext, ⟨s₁, hs₁, hs₁_ne⟩, hh_lStar, hh_bc⟩ := isConjugateToFreeEnd_iff.1 hconj'
    obtain ⟨hH2, hOpH, hMomH⟩ := vecToMat_isAccessoryExtremal_data hl hP hC hh_ext
    have hRadonH := isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hH2 hOpH
    let Cmat := vecToMat (h l)
    have hl_mem : l ∈ Icc (0 : ℝ) l := ⟨hl.le, le_rfl⟩
    have hVl_eq : jacobiMatrixMomentum l P C (fun τ ↦ vecToMat (h τ)) l = V l * Cmat := by
      rw [hMomH l hl_mem, hVl, Matrix.neg_mul, mul_vecToMat]
      have hbc' := add_eq_zero_iff_eq_neg.1 hh_bc
      rw [← jacobiMomentum_apply] at hbc'
      rw [hbc']; ext i j; simp [vecToMat]
    obtain ⟨h11c, h12c, h21c, h22c⟩ := radon_coeff_continuous hP_pos hP hC hQ
    obtain ⟨hHeq, _⟩ := ODE.eqOn_Icc_of_isRadonLinearSolOn h11c h12c h21c h22c hl_mem hRadonH
      (hRadon.mul_const Cmat) (by rw [hUl, Matrix.one_mul]) hVl_eq
    have hrep : ∀ s ∈ Icc (0 : ℝ) l, h s = U s *ᵥ h l := fun s hs ↦ by
      have hmat := hHeq hs; dsimp only at hmat; rw [mul_vecToMat] at hmat
      exact funext fun i ↦ by simpa [vecToMat] using congrFun (congrFun hmat i) i
    have hUhl : U lStar *ᵥ h l = 0 := by rw [← hrep lStar hlStar, hh_lStar]
    have hinvU : (U lStar)⁻¹ * U lStar = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet lStar hlStar))
    have hhl0 : h l = 0 := by
      calc h l = ((U lStar)⁻¹ * U lStar) *ᵥ h l := by rw [hinvU, one_mulVec]
        _ = (U lStar)⁻¹ *ᵥ (U lStar *ᵥ h l) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hUhl, mulVec_zero]
    exact hs₁_ne (by rw [hrep s₁ hs₁, hhl0, mulVec_zero])

/-- Existence of the fundamental matrix solution `U : ℝ → Matrix (Fin p) (Fin p) ℝ` to the
terminal-value matrix Jacobi problem `jacobiMatrixOp l P C Q U = 0`, `U(l) = 1`,
`P(l) U'(l) + C(l)ᵀ U(l) + B U(l) = 0`, together with the non-conjugacy determinant criterion
on `[0, l]`. -/
theorem exists_fundamental_jacobiMatrix_terminal
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} (B : Matrix (Fin p) (Fin p) ℝ)
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) :
    ∃ U : ℝ → Matrix (Fin p) (Fin p) ℝ,
      ContDiffOn ℝ 2 U (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0) ∧ U l = 1 ∧
      SatisfiesMatrixTerminalBC l P C B U ∧
      (¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l) ↔ ∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0) := by
  obtain ⟨U, V, hRadon, hUl, hVl⟩ := exists_radon_terminal_ivp hl B hP_pos hP hC hQ
  obtain ⟨hU2, _, hMom, hOp⟩ := radon_sol_to_jacobiMatrixOp hl hP_pos hP hC hQ hRadon
  have hTerm : SatisfiesMatrixTerminalBC l P C B U := by
    rw [satisfiesMatrixTerminalBC_iff, ← jacobiMatrixMomentum_apply,
      hMom l ⟨hl.le, le_rfl⟩, hVl, hUl, Matrix.mul_one, neg_add_cancel]
  exact ⟨U, hU2, hOp, hUl, hTerm,
    not_hasFreeEndConjugatePointOn_iff_det_ne_zero_of_jacobiMatrix_terminal
      hl hP_pos hP hC hQ hU2 hOp hUl hTerm⟩

end TerminalMatrixJacobi

/-! ### 2. Variational Matrix Riccati Existence & Perfect-Square Identities -/

section RiccatiAndPerfectSquare

variable {p : ℕ}

private lemma isVariationalRiccatiSolOn_of_symm_radon
    {l : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    {U V : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hRadon : ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
      U V (Icc 0 l)) (hU_det : ∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) l) (hΩ₀ : (U s₀)ᵀ * V s₀ - (V s₀)ᵀ * U s₀ = 0) :
    IsVariationalRiccatiSolOn l P C Q (fun s ↦ -V s * (U s)⁻¹) := by
  let W : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ -V s * (U s)⁻¹
  have hRadonNeg : ODE.IsRadonLinearSolOn (jacobiM11 P C) (fun s ↦ -jacobiM12 P s)
      (fun s ↦ -jacobiM21 P C Q s) (jacobiM22 P C) U (fun s ↦ -V s) (Icc 0 l) :=
    ⟨fun s hs ↦ hd_normed_to_inst ((hd_inst_to_normed (hRadon.1 s hs)).congr_deriv (by simp)),
     fun s hs ↦ hd_normed_to_inst
       ((hd_inst_to_normed (hRadon.2 s hs)).neg.congr_deriv (by simp; abel))⟩
  have hRicc := ODE.isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hRadonNeg hU_det
  have hW_d : ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt W ((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) (Icc 0 l) s := by
    intro s hs; refine (hd_inst_to_normed (hRicc s hs)).congr_deriv ?_
    simp only [W, jacobiM11, jacobiM12, jacobiM21, jacobiM22, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  let Ω : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ (U s)ᵀ * V s - (V s)ᵀ * U s
  have hΩ_d : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt Ω 0 (Icc 0 l) s := fun s hs ↦ by
    have hU' := hd_inst_to_normed (hRadon.1 s hs); have hV' := hd_inst_to_normed (hRadon.2 s hs)
    refine ((hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_transpose hU') hV').sub
      (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_transpose hV') hU')).congr_deriv ?_
    have hPinvT : ((P s)⁻¹)ᵀ = (P s)⁻¹ := (hP_pos s hs).inv.isHermitian.eq
    have hQT : (Q s)ᵀ = Q s := (hQ_symm s hs).eq
    simp only [jacobiM11, jacobiM12, jacobiM21, jacobiM22, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hPinvT, hQT, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hΩ_zero := eqOn_Icc_of_hasDerivWithinAt_const_matrix hs₀ hΩ_d hΩ₀
  refine isVariationalRiccatiSolOn_iff.2 ⟨fun s hs ↦ ?_, hW_d⟩
  have hΩs : (U s)ᵀ * V s = (V s)ᵀ * U s := sub_eq_zero.1 (hΩ_zero hs)
  have hinvU : U s * (U s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hU_det s hs))
  have hinvUt : ((U s)⁻¹)ᵀ * (U s)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinvU, Matrix.transpose_one]
  rw [Matrix.IsSymm]
  rw [Matrix.transpose_mul, Matrix.transpose_neg]
  calc ((U s)⁻¹)ᵀ * -(V s)ᵀ = -(((U s)⁻¹)ᵀ * (V s)ᵀ) := Matrix.mul_neg _ _
    _ = -(((U s)⁻¹)ᵀ * ((V s)ᵀ * U s) * (U s)⁻¹) := by
        simp only [Matrix.mul_assoc, hinvU, Matrix.mul_one]
    _ = -(((U s)⁻¹)ᵀ * ((U s)ᵀ * V s) * (U s)⁻¹) := by rw [hΩs]
    _ = -((((U s)⁻¹)ᵀ * (U s)ᵀ) * V s * (U s)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = -V s * (U s)⁻¹ := by rw [hinvUt, Matrix.one_mul, Matrix.neg_mul]

/-- Existence of a symmetric solution `W` to `IsVariationalRiccatiSolOn l P C Q W` with terminal
value `W(l) = B` on `[0, l]` whenever `[0, l]` contains no point conjugate to `s = l`, related
to any terminal fundamental matrix `U` by `W = -(P U' + Cᵀ U) U⁻¹`. -/
theorem exists_isVariationalRiccatiSolOn_of_no_conjugatePoint
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hB_symm : B.IsSymm) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (h_no_conj : ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l)) :
    ∃ W : ℝ → Matrix (Fin p) (Fin p) ℝ, IsVariationalRiccatiSolOn l P C Q W ∧ W l = B ∧
      ∀ U : ℝ → Matrix (Fin p) (Fin p) ℝ, ContDiffOn ℝ 2 U (Icc 0 l) →
        (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l P C Q U s = 0) → U l = 1 →
        SatisfiesMatrixTerminalBC l P C B U → (∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0) ∧
        (∀ s ∈ Icc (0 : ℝ) l, W s = -jacobiMatrixMomentum l P C U s * (U s)⁻¹) ∧
        (∀ s ∈ Icc (0 : ℝ) l, P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s + W s * U s = 0) := by
  obtain ⟨U₀, hU₀2, hOp₀, hU₀l, hTerm₀, hconj_iff⟩ :=
    exists_fundamental_jacobiMatrix_terminal hl B hP_pos hP hC hQ
  have hU₀_det := hconj_iff.1 h_no_conj
  let V₀ := jacobiMatrixMomentum l P C U₀
  have hRadon₀ := isRadonLinearSolOn_of_jacobiMatrixOp_eq_zero hl hP_pos hP hC hU₀2 hOp₀
  have hl_mem : l ∈ Icc (0 : ℝ) l := ⟨hl.le, le_rfl⟩
  have hV₀l : V₀ l = -B := by
    have hT := satisfiesMatrixTerminalBC_iff.1 hTerm₀
    rw [← jacobiMatrixMomentum_apply, hU₀l, Matrix.mul_one] at hT
    exact add_eq_zero_iff_eq_neg.1 hT
  have hΩl : (U₀ l)ᵀ * V₀ l - (V₀ l)ᵀ * U₀ l = 0 := by
    simp only [hU₀l, hV₀l, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.transpose_neg, hB_symm.eq]; abel
  have hW := isVariationalRiccatiSolOn_of_symm_radon hP_pos hQ_symm hRadon₀ hU₀_det hl_mem hΩl
  let W : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ -V₀ s * (U₀ s)⁻¹
  refine ⟨W, hW, by simp [W, hV₀l, hU₀l], fun U hU2 hOpU hUl hTermU ↦ ?_⟩
  have hUeq := eq_on_of_jacobiMatrix_terminal hl hP_pos hP hC hQ hU2 hOpU hUl hTermU
    hU₀2 hOp₀ hU₀l hTerm₀
  have huniq := uniqueDiffOn_Icc hl
  have hMom_eq : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C U s = V₀ s := fun s hs ↦ by
    have hdU : derivWithin U (Icc 0 l) s = derivWithin U₀ (Icc 0 l) s :=
      ((hU₀2.differentiableOn (by norm_num) s hs).hasDerivWithinAt.congr hUeq
        (hUeq hs)).derivWithin (huniq s hs)
    rw [jacobiMatrixMomentum_apply]; dsimp only [V₀]; rw [jacobiMatrixMomentum_apply, hdU, hUeq hs]
  have hW_rep : ∀ s ∈ Icc (0 : ℝ) l, W s = -jacobiMatrixMomentum l P C U s * (U s)⁻¹ :=
    fun s hs ↦ by simp only [W, hUeq hs, hMom_eq s hs]
  refine ⟨fun s hs ↦ by rw [hUeq hs]; exact hU₀_det s hs, hW_rep, fun s hs ↦ ?_⟩
  have hinvU : (U s)⁻¹ * U s = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hUeq hs]; exact hU₀_det s hs))
  rw [hW_rep s hs, jacobiMatrixMomentum_apply]
  calc P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s +
        -(P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s) * (U s)⁻¹ * U s
      = P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s -
          (P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s) * ((U s)⁻¹ * U s) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
    _ = 0 := by rw [hinvU, Matrix.mul_one, sub_self]

private lemma secondVariationFixed_add_boundary_eq_riccati_square
    {l : ℝ} (hl : 0 < l) {P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hW : IsVariationalRiccatiSolOn l P C Q W)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0) :
    secondVariationFixed l P C Q h + (1 / 2 : ℝ) * ((W l *ᵥ h l) ⬝ᵥ h l) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l,
        let w := derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
        w ⬝ᵥ (P s *ᵥ w) := by
  obtain ⟨hW_symm, hW_deriv⟩ := isVariationalRiccatiSolOn_iff.1 hW
  have huniq := uniqueDiffOn_Icc hl
  have hW_cont : ContinuousOn W (Icc 0 l) := fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  have hh'_cont : ContinuousOn (derivWithin h (Icc 0 l)) (Icc 0 l) :=
    hh.continuousOn_derivWithin huniq le_rfl
  let W' : ℝ → Matrix (Fin p) (Fin p) ℝ :=
    fun s ↦ (C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s
  have hW'_cont : ContinuousOn W' (Icc 0 l) :=
    (continuousOn_matrix_mul (continuousOn_matrix_mul (hC.continuousOn.add hW_cont)
      (contDiffOn_matrix_inv_of_posDef hP_pos hP).continuousOn)
      ((contDiffOn_matrix_transpose hC).continuousOn.add hW_cont)).sub hQ
  let g : ℝ → ℝ := fun s ↦ (W s *ᵥ h s) ⬝ᵥ h s
  let g' : ℝ → ℝ := fun s ↦
    (W' s *ᵥ h s) ⬝ᵥ h s + (W s *ᵥ derivWithin h (Icc 0 l) s) ⬝ᵥ h s +
      (W s *ᵥ h s) ⬝ᵥ derivWithin h (Icc 0 l) s
  have hg'_cont : ContinuousOn g' (Icc 0 l) :=
    ((continuousOn_dotProduct_fn (continuousOn_mulVec_fn hW'_cont hh.continuousOn)
      hh.continuousOn).add
      (continuousOn_dotProduct_fn (continuousOn_mulVec_fn hW_cont hh'_cont) hh.continuousOn)).add
      (continuousOn_dotProduct_fn (continuousOn_mulVec_fn hW_cont hh.continuousOn) hh'_cont)
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) l, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hs' := Ioo_subset_Icc_self hs; have hnhds := Icc_mem_nhds hs.1 hs.2
    have hWh := (hasDerivWithinAt_mulVec (hW_deriv s hs')
      (hh.differentiableOn one_ne_zero s hs').hasDerivWithinAt).hasDerivAt hnhds
    have hha := (hh.differentiableOn one_ne_zero s hs').hasDerivWithinAt.hasDerivAt hnhds
    refine (hasDerivAt_dotProduct_fn hWh hha).congr_deriv ?_
    dsimp only [W', g']
    rw [add_dotProduct]
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le
    (continuousOn_dotProduct_fn (continuousOn_mulVec_fn hW_cont hh.continuousOn) hh.continuousOn)
    hg_deriv (hg'_cont.intervalIntegrable_of_Icc hl.le)
  have hg0 : g 0 = 0 := by simp [g, hh0]
  change ∫ (y : ℝ) in 0..l, g' y = g l - g 0 at hibp; rw [hg0, sub_zero] at hibp
  have hint_sv : IntervalIntegrable (secondVariationIntegrand l P C Q h) volume 0 l := by
    have h1 := continuousOn_dotProduct_fn hh'_cont (continuousOn_mulVec_fn hP.continuousOn hh'_cont)
    have h2 := continuousOn_dotProduct_fn hh.continuousOn
      (continuousOn_mulVec_fn hC.continuousOn hh'_cont)
    have h3 := continuousOn_dotProduct_fn hh'_cont
      (continuousOn_mulVec_fn (contDiffOn_matrix_transpose hC).continuousOn hh.continuousOn)
    have h4 := continuousOn_dotProduct_fn hh.continuousOn
      (continuousOn_mulVec_fn hQ hh.continuousOn)
    rw [funext (secondVariationIntegrand_apply l P C Q h)]
    exact (((h1.add h2).add h3).add h4).intervalIntegrable_of_Icc hl.le
  have hpt : ∀ s ∈ Icc (0 : ℝ) l, secondVariationIntegrand l P C Q h s + g' s =
      let w := derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
      w ⬝ᵥ (P s *ᵥ w) := fun s hs ↦ by
    dsimp only; rw [secondVariationIntegrand_apply]
    set u := h s; set v := derivWithin h (Icc 0 l) s; set M := C s + W s
    have hMT : Mᵀ = (C s)ᵀ + W s := by simp only [M, Matrix.transpose_add, (hW_symm s hs).eq]
    have hP_symm : (P s).IsSymm := (hP_pos s hs).isHermitian.eq
    have hPPinv : P s * (P s)⁻¹ = 1 := posDef_mul_nonsing_inv (hP_pos s hs)
    have hPw : P s *ᵥ (v + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ u)) = P s *ᵥ v + Mᵀ *ᵥ u := by
      rw [← hMT, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPPinv, one_mulVec]
    rw [hPw]; simp only [g', W', add_dotProduct, dotProduct_add]
    have hc1 : ((P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ u)) ⬝ᵥ (P s *ᵥ v) = u ⬝ᵥ (M *ᵥ v) := by
      rw [← hMT, dotProduct_comm _ (P s *ᵥ v), dotProduct_mulVec_of_isSymm hP_symm,
        Matrix.mulVec_mulVec, hPPinv, one_mulVec, dotProduct_comm, dotProduct_transpose_mulVec']
    have hc2 : ((P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ u)) ⬝ᵥ (Mᵀ *ᵥ u) =
        ((M * (P s)⁻¹ * Mᵀ) *ᵥ u) ⬝ᵥ u := by
      rw [← hMT, dotProduct_comm, dotProduct_transpose_mulVec', Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have hQ1 : (((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) *ᵥ u) ⬝ᵥ u =
        ((M * (P s)⁻¹ * Mᵀ) *ᵥ u) ⬝ᵥ u - u ⬝ᵥ (Q s *ᵥ u) := by
      rw [← hMT, Matrix.sub_mulVec, sub_dotProduct, dotProduct_comm (Q s *ᵥ u) u]
    have hM1 : u ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (C s *ᵥ v) + u ⬝ᵥ (W s *ᵥ v) := by
      simp only [M, Matrix.add_mulVec, dotProduct_add]
    have hM2 : v ⬝ᵥ (Mᵀ *ᵥ u) = v ⬝ᵥ ((C s)ᵀ *ᵥ u) + v ⬝ᵥ (W s *ᵥ u) := by
      rw [hMT]; simp only [Matrix.add_mulVec, dotProduct_add]
    have hW1 : (W s *ᵥ v) ⬝ᵥ u = u ⬝ᵥ (W s *ᵥ v) := dotProduct_comm _ _
    have hW2 : (W s *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (W s *ᵥ u) := dotProduct_comm _ _
    change v ⬝ᵥ (P s *ᵥ v) + u ⬝ᵥ (C s *ᵥ v) + v ⬝ᵥ ((C s)ᵀ *ᵥ u) + u ⬝ᵥ (Q s *ᵥ u) +
      (((((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) *ᵥ u) ⬝ᵥ u) +
        (W s *ᵥ v) ⬝ᵥ u + (W s *ᵥ u) ⬝ᵥ v) =
      v ⬝ᵥ (P s *ᵥ v) + ((P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ u)) ⬝ᵥ (P s *ᵥ v) +
        (v ⬝ᵥ (Mᵀ *ᵥ u) + ((P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ u)) ⬝ᵥ (Mᵀ *ᵥ u))
    rw [hc1, hc2, hW1, hW2, hQ1, hM1, hM2]; ring
  rw [secondVariationFixed_def, show (W l *ᵥ h l) ⬝ᵥ h l = g l from rfl, ← hibp, ← mul_add,
    ← intervalIntegral.integral_add hint_sv (hg'_cont.intervalIntegrable_of_Icc hl.le)]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hl.le] at hs; exact hpt s hs

/-- Legendre–Clebsch–Jacobi perfect-square identity for the fixed-free second variation: if `W` is
a symmetric variational Riccati solution on `[0, l]` with `W(l) = B`, then for every `C¹` variation
`h` with `h(0) = 0`, `secondVariation l P C Q B h = (1 / 2) ∫₀ˡ w(s) · P(s) w(s) ds`. -/
theorem secondVariation_eq_riccati_square
    {l : ℝ} (hl : 0 < l) {P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l))
    (hW : IsVariationalRiccatiSolOn l P C Q W) (hWl : W l = B)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0) :
    secondVariation l P C Q B h =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l,
        let w := derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
        w ⬝ᵥ (P s *ᵥ w) := by
  rw [secondVariation_def, ← secondVariationFixed_def, ← hWl]
  exact secondVariationFixed_add_boundary_eq_riccati_square hl hP_pos hP hC hQ hW hh hh0

/-- Legendre–Clebsch–Jacobi perfect-square identity for the fixed-endpoint second variation
`secondVariationFixed l P C Q h` for any symmetric variational Riccati solution `W` on `[0, l]`
and any `C¹` variation `h` satisfying `SatisfiesFixedFixedBC l h`. -/
theorem secondVariationFixed_eq_riccati_square
    {l : ℝ} (hl : 0 < l) {P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hW : IsVariationalRiccatiSolOn l P C Q W)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hbc : SatisfiesFixedFixedBC l h) :
    secondVariationFixed l P C Q h =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l,
        let w := derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
        w ⬝ᵥ (P s *ᵥ w) := by
  rw [satisfiesFixedFixedBC_iff] at hbc
  have hsq := secondVariationFixed_add_boundary_eq_riccati_square hl hP_pos hP hC hQ hW hh hbc.1
  rwa [hbc.2, mulVec_zero, zero_dotProduct, mul_zero, add_zero] at hsq

end RiccatiAndPerfectSquare

/-! ### 3. Fixed-Free Necessary Jacobi Positivity (Theorem 1) -/

section FixedFreeNecessary

variable {p : ℕ}

private lemma integral_riccati_square_pos_of_fundamental
    {l : ℝ} (hl : 0 < l) {P C Q W U : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l))
    (hC : ContDiffOn ℝ 1 C (Icc 0 l)) (hW : IsVariationalRiccatiSolOn l P C Q W)
    (hU2 : ContDiffOn ℝ 2 U (Icc 0 l)) (hU_det : ∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0)
    (hRicc_U : ∀ s ∈ Icc (0 : ℝ) l,
      P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s + W s * U s = 0)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0)
    (hh_ne : ∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) :
    0 < (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l,
      let w := derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
      w ⬝ᵥ (P s *ᵥ w) := by
  have huniq := uniqueDiffOn_Icc hl
  let w : ℝ → Fin p → ℝ :=
    fun s ↦ derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s)
  have hw_cont : ContinuousOn w (Icc 0 l) := (hh.continuousOn_derivWithin huniq le_rfl).add
    (continuousOn_mulVec_fn (contDiffOn_matrix_inv_of_posDef hP_pos hP).continuousOn
      (continuousOn_mulVec_fn ((contDiffOn_matrix_transpose hC).continuousOn.add
        (fun s hs ↦ ((isVariationalRiccatiSolOn_iff.1 hW).2 s hs).continuousWithinAt))
        hh.continuousOn))
  have hquad_cont : ContinuousOn (fun s ↦ w s ⬝ᵥ (P s *ᵥ w s)) (Icc 0 l) :=
    continuousOn_dotProduct_fn hw_cont (continuousOn_mulVec_fn hP.continuousOn hw_cont)
  have hquad_nn : ∀ s ∈ Icc (0 : ℝ) l, 0 ≤ w s ⬝ᵥ (P s *ᵥ w s) := fun s hs ↦ by
    simpa using (hP_pos s hs).posSemidef.dotProduct_mulVec_nonneg (w s)
  refine mul_pos (by norm_num) ?_; by_contra hle; push Not at hle
  have hw_zero : ∀ s ∈ Icc (0 : ℝ) l, w s = 0 := fun s hs ↦ by
    by_contra hne
    have hpos : 0 < w s ⬝ᵥ (P s *ᵥ w s) := by simpa using (hP_pos s hs).dotProduct_mulVec_pos hne
    have hint := intervalIntegral.integral_pos hl hquad_cont
      (fun τ hτ ↦ hquad_nn τ (Ioc_subset_Icc_self hτ)) ⟨s, hs, hpos⟩
    linarith
  have hU_inv := contDiffOn_matrix_inv_of_det_ne_zero hU_det
    (hU2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  let k : ℝ → Fin p → ℝ := fun s ↦ (U s)⁻¹ *ᵥ h s
  have hk_cd : ContDiffOn ℝ 1 k (Icc 0 l) := by
    rw [contDiffOn_pi]; intro i; simp only [k, mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hU_inv) i j).mul
      ((contDiffOn_pi.1 hh) j)
  have hUk : ∀ s ∈ Icc (0 : ℝ) l, U s *ᵥ k s = h s := fun s hs ↦ by
    simp only [k, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hU_det s hs)), one_mulVec]
  have hk'_zero : ∀ s ∈ Icc (0 : ℝ) l, derivWithin k (Icc 0 l) s = 0 := fun s hs ↦ by
    have hd_p : derivWithin (fun τ ↦ U τ *ᵥ k τ) (Icc 0 l) s =
        derivWithin U (Icc 0 l) s *ᵥ k s + U s *ᵥ derivWithin k (Icc 0 l) s :=
      (hasDerivWithinAt_mulVec ((hU2.differentiableOn (by norm_num) s hs).hasDerivWithinAt)
        ((hk_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).derivWithin (huniq s hs)
    have hh' : derivWithin h (Icc 0 l) s =
        derivWithin U (Icc 0 l) s *ᵥ k s + U s *ᵥ derivWithin k (Icc 0 l) s := by
      rw [← hd_p]
      exact (Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hUk)
        (hUk s hs)).symm
    have hU_eq : P s * derivWithin U (Icc 0 l) s = -((C s)ᵀ + W s) * U s := by
      have hR : P s * derivWithin U (Icc 0 l) s + ((C s)ᵀ * U s + W s * U s) = 0 := by
        simpa only [add_assoc] using hRicc_U s hs
      calc P s * derivWithin U (Icc 0 l) s = -((C s)ᵀ * U s + W s * U s) :=
            eq_neg_of_add_eq_zero_left hR
        _ = -((C s)ᵀ + W s) * U s := by simp [Matrix.add_mul]
    have hPUk : U s *ᵥ derivWithin k (Icc 0 l) s = w s := by
      have hPPinv : (P s)⁻¹ * P s = 1 := posDef_nonsing_inv_mul (hP_pos s hs)
      have hstep : P s *ᵥ derivWithin h (Icc 0 l) s + ((C s)ᵀ + W s) *ᵥ h s =
          (P s * U s) *ᵥ derivWithin k (Icc 0 l) s := by
        rw [hh', Matrix.mulVec_add]; simp only [Matrix.mulVec_mulVec]
        rw [hU_eq, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hUk s hs]; abel
      calc U s *ᵥ derivWithin k (Icc 0 l) s
          = ((P s)⁻¹ * P s) *ᵥ (U s *ᵥ derivWithin k (Icc 0 l) s) := by rw [hPPinv, one_mulVec]
        _ = (P s)⁻¹ *ᵥ ((P s * U s) *ᵥ derivWithin k (Icc 0 l) s) := by
            simp only [← Matrix.mulVec_mulVec]
        _ = (P s)⁻¹ *ᵥ (P s *ᵥ derivWithin h (Icc 0 l) s + ((C s)ᵀ + W s) *ᵥ h s) := by rw [hstep]
        _ = w s := by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hPPinv, one_mulVec]
    have hUwk : U s *ᵥ derivWithin k (Icc 0 l) s = 0 := by rw [hPUk, hw_zero s hs]
    have hinvU : (U s)⁻¹ * U s = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hU_det s hs))
    calc derivWithin k (Icc 0 l) s
        = ((U s)⁻¹ * U s) *ᵥ derivWithin k (Icc 0 l) s := by rw [hinvU, one_mulVec]
      _ = (U s)⁻¹ *ᵥ (U s *ᵥ derivWithin k (Icc 0 l) s) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hUwk, mulVec_zero]
  have hk_zero := eqOn_Icc_of_hasDerivWithinAt_zero_euc
    (fun s hs ↦ (hk_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt.congr_deriv
      (hk'_zero s hs))
    (by simp [k, hh0])
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := hh_ne
  exact hs₀_ne (by rw [← hUk s₀ hs₀, hk_zero s₀ hs₀, mulVec_zero])

/-- Non-negativity of the fixed-free second variation `secondVariation l P C Q B h` for every `C¹`
variation `h` with `h(0) = 0` when `P(s) > 0` and `[0, l]` contains no conjugate point. -/
theorem secondVariation_nonneg_of_no_conjugatePoint
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hB_symm : B.IsSymm) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (h_no_conj : ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l))
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0) :
    0 ≤ secondVariation l P C Q B h := by
  obtain ⟨W, hW, hWl, -⟩ := exists_isVariationalRiccatiSolOn_of_no_conjugatePoint
    hl hP_pos hQ_symm hB_symm hP hC hQ h_no_conj
  rw [secondVariation_eq_riccati_square hl hP_pos hP hC hQ hW hWl hh hh0]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hl.le fun s hs ↦ ?_)
  dsimp only
  simpa using (hP_pos s hs).posSemidef.dotProduct_mulVec_nonneg
    (derivWithin h (Icc 0 l) s + (P s)⁻¹ *ᵥ (((C s)ᵀ + W s) *ᵥ h s))

/-- Strict positivity of the fixed-free second variation `secondVariation l P C Q B h` for every
non-trivial `C¹` variation `h` with `h(0) = 0` when `P(s) > 0` and `[0, l]` contains no point
conjugate to `s = l`. -/
theorem secondVariation_pos_of_no_conjugatePoint_of_zero_left
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hB_symm : B.IsSymm) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (h_no_conj : ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l))
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0)
    (hh_ne : ∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) : 0 < secondVariation l P C Q B h := by
  obtain ⟨W, hW, hWl, hW_rep⟩ := exists_isVariationalRiccatiSolOn_of_no_conjugatePoint
    hl hP_pos hQ_symm hB_symm hP hC hQ h_no_conj
  obtain ⟨U, hU2, hOpU, hUl, hTermU, -⟩ :=
    exists_fundamental_jacobiMatrix_terminal hl B hP_pos hP hC hQ
  obtain ⟨hU_det, _, hRicc_U⟩ := hW_rep U hU2 hOpU hUl hTermU
  rw [secondVariation_eq_riccati_square hl hP_pos hP hC hQ hW hWl hh hh0]
  exact integral_riccati_square_pos_of_fundamental
    hl hP_pos hP hC hW hU2 hU_det hRicc_U hh hh0 hh_ne

/-- Necessary Jacobi condition for fixed-free ends: if `P(s) > 0` on `[0, l]` and `[0, l]`
contains no point conjugate to the free endpoint `s = l`, then `secondVariation l P C Q B h` is
strictly positive for every non-trivial `C¹` variation `h` satisfying `SatisfiesLinearizedBC`. -/
theorem secondVariation_pos_of_no_conjugatePoint
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hB_symm : B.IsSymm) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (h_no_conj : ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l))
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hbc : SatisfiesLinearizedBC l P C B h) (hh_ne : ∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) :
    0 < secondVariation l P C Q B h :=
  secondVariation_pos_of_no_conjugatePoint_of_zero_left hl hP_pos hQ_symm hB_symm hP hC hQ
    h_no_conj hh (satisfiesLinearizedBC_iff.1 hbc).1 hh_ne

/-- Characterization of zero fixed-free second variation: under `P(s) > 0` and no free-end
conjugate points on `[0, l]`, a `C¹` variation `h` with `h(0) = 0` gives
`secondVariation l P C Q B h = 0` iff `h` vanishes identically on `[0, l]`. -/
theorem secondVariation_eq_zero_iff_eq_zero_on
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hB_symm : B.IsSymm) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (h_no_conj : ¬ HasFreeEndConjugatePointOn l P C Q B (Icc 0 l))
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hh0 : h 0 = 0) :
    secondVariation l P C Q B h = 0 ↔ ∀ s ∈ Icc (0 : ℝ) l, h s = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hall; push Not at hall
    have hpos := secondVariation_pos_of_no_conjugatePoint_of_zero_left hl hP_pos hQ_symm hB_symm
      hP hC hQ h_no_conj hh hh0 hall
    linarith
  · have hhl : h l = 0 := h0 l ⟨hl.le, le_rfl⟩
    have hh'_z : ∀ s ∈ Icc (0 : ℝ) l, derivWithin h (Icc 0 l) s = 0 := fun s hs ↦ by
      simpa using Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall h0) (h0 s hs)
    rw [secondVariation_def, hhl, mulVec_zero, zero_dotProduct, mul_zero, add_zero]
    have hint0 : (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s) = 0 := by
      calc (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s)
          = ∫ _ in (0 : ℝ)..l, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hl.le] at hs; simp [secondVariationIntegrand_apply, h0 s hs, hh'_z s hs]
        _ = 0 := intervalIntegral.integral_zero
    rw [hint0, mul_zero]

end FixedFreeNecessary

/-! ### 4. Fixed-Endpoint Classical Jacobi Positivity -/

section FixedFixedNecessary

variable {p : ℕ}

private lemma exists_radon_forward_ivp {l : ℝ} (hl : 0 < l)
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (Uinit Vinit : Matrix (Fin p) (Fin p) ℝ) :
    ∃ U V : ℝ → Matrix (Fin p) (Fin p) ℝ,
      ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
        U V (Icc 0 l) ∧ U 0 = Uinit ∧ V 0 = Vinit := by
  obtain ⟨h11c, h12c, h21c, h22c⟩ := radon_coeff_continuous hP_pos hP hC hQ
  let A : ℝ → Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := fun s ↦
    Matrix.fromBlocks (jacobiM11 P C s) (jacobiM12 P s) (jacobiM21 P C Q s) (jacobiM22 P C s)
  have hA_cont : ContinuousOn A (Icc 0 l) := by
    rw [continuousOn_matrix_iff]; rintro (i | i) (j | j)
    · exact continuousOn_matrix_iff.1 h11c i j
    · exact continuousOn_matrix_iff.1 h12c i j
    · exact continuousOn_matrix_iff.1 h21c i j
    · exact continuousOn_matrix_iff.1 h22c i j
  obtain ⟨Y, hY0, hY_d⟩ := exists_linear_matrix_ivp_Icc hl.le hA_cont
    (Matrix.fromRows Uinit Vinit)
  refine ⟨fun s ↦ (Y s).toRows₁, fun s ↦ (Y s).toRows₂,
    ODE.hasDerivWithinAt_fromBlocks_mul_iff_isRadonLinearSolOn.1 hY_d,
    by simp [hY0], by simp [hY0]⟩

private lemma exists_perturbed_invertible_radon_of_no_fixedConj {l : ℝ} (hl : 0 < l)
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l))
    (h_no_conj : ∀ σ ∈ Icc (0 : ℝ) l, ¬ IsFixedConjugatePoint l P C Q σ) :
    ∃ (U V : ℝ → Matrix (Fin p) (Fin p) ℝ),
      ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q) (jacobiM22 P C)
        U V (Icc 0 l) ∧ (U 0)ᵀ * V 0 - (V 0)ᵀ * U 0 = 0 ∧
      ContDiffOn ℝ 2 U (Icc 0 l) ∧ (∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0) := by
  have huniq := uniqueDiffOn_Icc hl
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) l := ⟨le_rfl, hl.le⟩
  obtain ⟨U₀, V₀, hRad₀, hU₀0, hV₀0⟩ := exists_radon_forward_ivp hl hP_pos hP hC hQ 0 1
  obtain ⟨U₁, V₁, hRad₁, hU₁0, hV₁0⟩ := exists_radon_forward_ivp hl hP_pos hP hC hQ 1 0
  obtain ⟨hU₀2, hV₀1, hMom₀, _⟩ := radon_sol_to_jacobiMatrixOp hl hP_pos hP hC hQ hRad₀
  obtain ⟨hU₁2, _, _, _⟩ := radon_sol_to_jacobiMatrixOp hl hP_pos hP hC hQ hRad₁
  have hU₀_det : ∀ σ ∈ Ioc (0 : ℝ) l, (U₀ σ).det ≠ 0 := by
    intro σ hσ; by_contra hdet
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    let η : ℝ → Fin p → ℝ := fun s ↦ U₀ s *ᵥ c
    have hη2 : ContDiffOn ℝ 2 η (Icc 0 l) := by
      rw [contDiffOn_pi]; intro i; simp only [η, mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_matrix_iff.1 hU₀2) i j).mul contDiffOn_const
    have hη_d : ∀ s ∈ Icc (0 : ℝ) l, derivWithin η (Icc 0 l) s = derivWithin U₀ (Icc 0 l) s *ᵥ c :=
      fun s hs ↦ (hasDerivWithinAt_mulVec_const
        ((hU₀2.differentiableOn (by norm_num) s hs).hasDerivWithinAt)).derivWithin (huniq s hs)
    have hU₀' : ∀ s ∈ Icc (0 : ℝ) l,
        derivWithin U₀ (Icc 0 l) s = jacobiM11 P C s * U₀ s + jacobiM12 P s * V₀ s :=
      fun s hs ↦ (hd_inst_to_normed (hRad₀.1 s hs)).derivWithin (huniq s hs)
    have hV₀' : ∀ s ∈ Icc (0 : ℝ) l,
        derivWithin V₀ (Icc 0 l) s = jacobiM21 P C Q s * U₀ s + jacobiM22 P C s * V₀ s :=
      fun s hs ↦ (hd_inst_to_normed (hRad₀.2 s hs)).derivWithin (huniq s hs)
    have hη_mom : ∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l P C η s = V₀ s *ᵥ c := fun s hs ↦ by
      rw [jacobiMomentum_apply, hη_d s hs, ← hMom₀ s hs, jacobiMatrixMomentum_apply]
      simp [η, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have hη_ext : IsAccessoryExtremalOn l P C Q η := by
      rw [isAccessoryExtremalOn_iff]; refine ⟨hη2, fun s hs ↦ ?_⟩
      have hMd : derivWithin (jacobiMomentum l P C η) (Icc 0 l) s =
          derivWithin V₀ (Icc 0 l) s *ᵥ c :=
        ((hasDerivWithinAt_mulVec_const (c := c)
          ((hV₀1.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).congr hη_mom
          (hη_mom s hs)).derivWithin (huniq s hs)
      rw [jacobiOp_def, hMd, hη_d s hs, hV₀' s hs, hU₀' s hs]
      simp only [η, jacobiM21, jacobiM22, jacobiM11, jacobiM12, Matrix.mulVec_mulVec]
      rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
      rw [show -((Q s - C s * (P s)⁻¹ * (C s)ᵀ) * U₀ s + C s * (P s)⁻¹ * V₀ s) +
            C s * (-(P s)⁻¹ * (C s)ᵀ * U₀ s + (P s)⁻¹ * V₀ s) + Q s * U₀ s = 0 by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]; abel, Matrix.zero_mulVec]
    have hη0 : η 0 = 0 := by simp [η, hU₀0]
    have hη'0 : derivWithin η (Icc 0 l) 0 ≠ 0 := by
      have hm := hη_mom 0 h0_mem
      rw [jacobiMomentum_apply, hη0, mulVec_zero, add_zero, hV₀0, one_mulVec] at hm
      have : ((P 0)⁻¹ * P 0) *ᵥ derivWithin η (Icc 0 l) 0 = (P 0)⁻¹ *ᵥ c := by
        rw [← Matrix.mulVec_mulVec, hm]
      rw [posDef_nonsing_inv_mul (hP_pos 0 h0_mem), one_mulVec] at this
      rw [this]; intro hc0; apply hc_ne
      have hPc : P 0 *ᵥ ((P 0)⁻¹ *ᵥ c) = 0 := by rw [hc0, mulVec_zero]
      rwa [Matrix.mulVec_mulVec, posDef_mul_nonsing_inv (hP_pos 0 h0_mem), one_mulVec] at hPc
    have hη_ne : ∃ s ∈ Icc (0 : ℝ) σ, η s ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hdiff : HasDerivWithinAt η (derivWithin η (Icc 0 l) 0) (Icc 0 σ) 0 :=
        ((hη2.differentiableOn (by norm_num) 0 h0_mem).hasDerivWithinAt).mono
          (Icc_subset_Icc_right hσ.2)
      have hconst : HasDerivWithinAt η 0 (Icc 0 σ) 0 :=
        (hasDerivWithinAt_const 0 (Icc 0 σ) (0 : Fin p → ℝ)).congr (fun s hs ↦ hzero s hs)
          (hzero 0 ⟨le_rfl, hσ.1.le⟩)
      exact hη'0 ((uniqueDiffOn_Icc hσ.1 0 ⟨le_rfl, hσ.1.le⟩).eq_deriv _ hdiff hconst)
    exact h_no_conj σ ⟨hσ.1.le, hσ.2⟩ (by
      rw [isFixedConjugatePoint_def]; exact ⟨⟨hσ.1.le, hσ.2⟩, η, hη_ext, hη_ne, hη0, hc_ker⟩)
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨U₀, V₀, hRad₀, by ext i; exact Fin.elim0 i, hU₀2, fun s _ ↦ by
      simp [Matrix.det_isEmpty]⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    let A₀ : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ P 0 * U₀ s
    let A₁ : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ P 0 * U₁ s
    have hU₀_deriv0 : HasDerivWithinAt U₀ (P 0)⁻¹ (Icc 0 l) 0 := by
      have hd := hd_inst_to_normed (hRad₀.1 0 h0_mem)
      rwa [hU₀0, hV₀0, Matrix.mul_zero, Matrix.mul_one, zero_add] at hd
    have hA₀_deriv0 : HasDerivWithinAt A₀ 1 (Icc 0 l) 0 := by
      have hd := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_const 0 (Icc 0 l) (P 0)) hU₀_deriv0
      rwa [Matrix.zero_mul, zero_add, posDef_mul_nonsing_inv (hP_pos 0 h0_mem)] at hd
    have hA₀_0 : A₀ 0 = 0 := by simp [A₀, hU₀0]
    have hA₀_entry : ∀ i j, Tendsto (fun s ↦ s⁻¹ * A₀ s i j) (𝓝[Ioc 0 l] 0)
        (𝓝 ((1 : Matrix (Fin p) (Fin p) ℝ) i j)) := fun i j ↦ by
      have hi := (hasDerivWithinAt_matrix_iff.1 (hA₀_deriv0.mono Ioc_subset_Icc_self)) i j
      have ht := hasDerivWithinAt_iff_tendsto_slope.1 hi
      rw [show Ioc 0 l \ {(0 : ℝ)} = Ioc 0 l from sdiff_eq_left.2
        (disjoint_singleton_right.2 fun hx ↦ lt_irrefl _ hx.1)] at ht
      exact ht.congr (fun s ↦ by simp [slope_def_module, hA₀_0])
    have hδ₁_ex : ∃ δ₁ > 0, ∀ s ∈ Ioc (0 : ℝ) l, s < δ₁ → ∀ i j,
        |s⁻¹ * A₀ s i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j| ≤ 1 / (2 * (p : ℝ) ^ 2) := by
      have hall : ∀ᶠ s in 𝓝[Ioc 0 l] 0, ∀ i j, s⁻¹ * A₀ s i j ∈
          Metric.closedBall ((1 : Matrix (Fin p) (Fin p) ℝ) i j) (1 / (2 * (p : ℝ) ^ 2)) :=
        Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
          (hA₀_entry i j) (Metric.closedBall_mem_nhds _ (by positivity))
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 hall
      refine ⟨δ₁, hδ₁_pos, fun s hs hslt i j ↦ ?_⟩
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₁ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hslt
      have hcb := Metric.mem_closedBall.1 (hδ₁_sub ⟨hs_ball, hs⟩ i j)
      rwa [Real.dist_eq] at hcb
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ₁_ex
    let S₁ : Set (Euc p) := Metric.sphere 0 1
    have hS₁_ne : S₁.Nonempty := ⟨WithLp.toLp 2 (Pi.single ⟨0, hp_pos⟩ 1), by simp [S₁]⟩
    have hmin_u₀ : ∃ c₀ > 0, ∀ u ∈ S₁, c₀ ≤ u.ofLp ⬝ᵥ (P 0 *ᵥ u.ofLp) := by
      have hcont : Continuous (fun u : Euc p ↦ u.ofLp ⬝ᵥ (P 0 *ᵥ u.ofLp)) :=
        continuousOn_univ.1 (continuousOn_dotProduct_fn (eucEquiv p).continuous.continuousOn
          (continuousOn_mulVec_fn continuousOn_const (eucEquiv p).continuous.continuousOn))
      obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Euc p) 1).exists_isMinOn hS₁_ne
        hcont.continuousOn
      have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
        have h1 := mem_sphere_zero_iff_norm.1 hu₀
        rw [show u₀ = 0 from WithLp.ofLp_injective (p := 2) h, norm_zero] at h1; norm_num at h1
      exact ⟨u₀.ofLp ⬝ᵥ (P 0 *ᵥ u₀.ofLp),
        by simpa using (hP_pos 0 h0_mem).dotProduct_mulVec_pos hu₀_ne, fun u hu ↦ hmin hu⟩
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := hmin_u₀
    have hA₁_cont : ContinuousOn A₁ (Icc 0 l) :=
      continuousOn_matrix_mul continuousOn_const hU₁2.continuousOn
    have hA₁_0 : A₁ 0 = P 0 := by simp [A₁, hU₁0]
    have hδ₂_ex : ∃ δ₂ > 0, ∀ s ∈ Icc (0 : ℝ) l, s < δ₂ → ∀ i j,
        |A₁ s i j - P 0 i j| ≤ c₀ / (2 * (p : ℝ) ^ 2) := by
      have hall : ∀ᶠ s in 𝓝[Icc 0 l] 0, ∀ i j,
          A₁ s i j ∈ Metric.closedBall (P 0 i j) (c₀ / (2 * (p : ℝ) ^ 2)) :=
        Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ by
          have ht := (continuousOn_matrix_iff.1 hA₁_cont i j 0 h0_mem).tendsto
          rw [hA₁_0] at ht; exact ht (Metric.closedBall_mem_nhds _ (by positivity))
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.1 hall
      refine ⟨δ₂, hδ₂_pos, fun s hs hslt i j ↦ ?_⟩
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₂ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using hslt
      have hcb := Metric.mem_closedBall.1 (hδ₂_sub ⟨hs_ball, hs⟩ i j)
      rwa [Real.dist_eq] at hcb
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hδ₂_ex
    set δ := min (min δ₁ δ₂) (l / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (half_pos hl)
    have hδ_lt_l : δ < l := (min_le_right _ _).trans_lt (half_lt_self hl)
    have hdet_min : ∃ m > 0, ∀ s ∈ Icc δ l, m ≤ |(U₀ s).det| := by
      have hcont_det : ContinuousOn (fun s ↦ |(U₀ s).det|) (Icc δ l) :=
        continuous_abs.comp_continuousOn
          ((contDiffOn_matrix_det hU₀2).continuousOn.mono (Icc_subset_Icc_left hδ_pos.le))
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ, le_rfl, hδ_lt_l.le⟩ hcont_det
      exact ⟨|(U₀ s₀).det|, abs_pos.2 (hU₀_det s₀ ⟨hδ_pos.trans_le hs₀.1, hs₀.2⟩),
        fun s hs ↦ hmin hs⟩
    obtain ⟨m, hm_pos, hm⟩ := hdet_min
    let Fdet : ℝ × ℝ → ℝ := fun q ↦ (q.2 • U₁ q.1 + U₀ q.1).det
    have hF_cont : ContinuousOn Fdet (Icc 0 l ×ˢ Icc (-1) 1) := by
      have hM : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 • U₁ q.1 + U₀ q.1) (Icc 0 l ×ˢ Icc (-1) 1) :=
        (continuousOn_snd.smul (hU₁2.continuousOn.comp continuousOn_fst
          fun (_ : ℝ × ℝ) (hq : _ ∈ Icc 0 l ×ˢ Icc (-1) 1) ↦ hq.1)).add
          (hU₀2.continuousOn.comp continuousOn_fst
            fun (_ : ℝ × ℝ) (hq : _ ∈ Icc 0 l ×ˢ Icc (-1) 1) ↦ hq.1)
      rw [continuousOn_matrix_iff] at hM
      have hF : Fdet = fun q ↦ ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (q.2 • U₁ q.1 + U₀ q.1) (σ i) i := by
        ext q; simp [Fdet, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hF]; exact continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul
        (continuousOn_finsetProd Finset.univ fun i _ ↦ hM (σ i) i)
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, huc⟩ := huc (m / 2) (half_pos hm_pos)
    set ε := min (1 / 2 : ℝ) (η / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hη)
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let U : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ ε • U₁ s + U₀ s
    let V : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ ε • V₁ s + V₀ s
    have hRadU : ODE.IsRadonLinearSolOn (jacobiM11 P C) (jacobiM12 P) (jacobiM21 P C Q)
        (jacobiM22 P C) U V (Icc 0 l) := by
      refine ⟨fun s hs ↦ hd_normed_to_inst
          (((hd_inst_to_normed (hRad₁.1 s hs)).const_smul ε).add
            (hd_inst_to_normed (hRad₀.1 s hs)) |>.congr_deriv ?_),
        fun s hs ↦ hd_normed_to_inst
          (((hd_inst_to_normed (hRad₁.2 s hs)).const_smul ε).add
            (hd_inst_to_normed (hRad₀.2 s hs)) |>.congr_deriv ?_)⟩
      · simp only [U, V, Matrix.mul_add, Matrix.mul_smul, smul_add]; abel
      · simp only [U, V, Matrix.mul_add, Matrix.mul_smul, smul_add]; abel
    have hΩ0 : (U 0)ᵀ * V 0 - (V 0)ᵀ * U 0 = 0 := by simp [U, V, hU₁0, hU₀0, hV₁0, hV₀0]
    have hU2 : ContDiffOn ℝ 2 U (Icc 0 l) := (contDiffOn_const (c := ε).smul hU₁2).add hU₀2
    have hU_det : ∀ s ∈ Icc (0 : ℝ) l, (U s).det ≠ 0 := by
      intro s hs; rcases lt_or_ge s δ with hlt | hge
      · intro hdet
        obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
        set u : Euc p := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
          intro h; exact hv_ne (WithLp.toLp_injective (p := 2) (norm_eq_zero.1 h))
        have hu_S₁ : u ∈ S₁ := mem_sphere_zero_iff_norm.2 hu_norm
        have hu_ker : U s *ᵥ u.ofLp = 0 := by
          simp only [u, WithLp.ofLp_smul, Matrix.mulVec_smul, hv_ker, smul_zero]
        have hdot0 : u.ofLp ⬝ᵥ ((P 0 * U s) *ᵥ u.ofLp) = 0 := by
          rw [← Matrix.mulVec_mulVec, hu_ker, mulVec_zero, dotProduct_zero]
        have hsq : ∀ i j, |u.ofLp i * u.ofLp j| ≤ 1 := fun i j ↦ by
          have hi : |u.ofLp i| ≤ 1 := by
            simpa [Real.norm_eq_abs, hu_norm] using PiLp.norm_apply_le u i
          have hj : |u.ofLp j| ≤ 1 := by
            simpa [Real.norm_eq_abs, hu_norm] using PiLp.norm_apply_le u j
          simpa [abs_mul, mul_one] using mul_le_mul hi hj (abs_nonneg _) zero_le_one
        have hdiff₁ : |u.ofLp ⬝ᵥ (A₁ s *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (P 0 *ᵥ u.ofLp)| ≤ c₀ / 2 := by
          have hsub : u.ofLp ⬝ᵥ (A₁ s *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (P 0 *ᵥ u.ofLp) =
              ∑ i : Fin p, ∑ j : Fin p, (A₁ s i j - P 0 i j) * (u.ofLp i * u.ofLp j) := by
            simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsub]
          calc |∑ i : Fin p, ∑ j : Fin p, (A₁ s i j - P 0 i j) * (u.ofLp i * u.ofLp j)|
              ≤ ∑ i : Fin p, ∑ j : Fin p, |(A₁ s i j - P 0 i j) * (u.ofLp i * u.ofLp j)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ i : Fin p, ∑ j : Fin p, (c₀ / (2 * (p : ℝ) ^ 2)) * 1 := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
                exact mul_le_mul
                  (hδ₂ s hs (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) i j)
                  (hsq i j) (abs_nonneg _) (by positivity)
            _ = c₀ / 2 := by
                simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]; field_simp
        have hA₁_pos : 0 < ε * (u.ofLp ⬝ᵥ (A₁ s *ᵥ u.ofLp)) := by
          have hP0_ge : c₀ ≤ u.ofLp ⬝ᵥ (P 0 *ᵥ u.ofLp) := hc₀ u hu_S₁
          have h1 := neg_le_of_abs_le hdiff₁; exact mul_pos hε (by linarith)
        have hA₀_nn : 0 ≤ u.ofLp ⬝ᵥ (A₀ s *ᵥ u.ofLp) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · simp [A₀, hU₀0]
          · have hsub : s⁻¹ * (u.ofLp ⬝ᵥ (A₀ s *ᵥ u.ofLp)) - 1 =
                ∑ i : Fin p, ∑ j : Fin p, (s⁻¹ * A₀ s i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) *
                  (u.ofLp i * u.ofLp j) := by
              have hu_sq : u.ofLp ⬝ᵥ u.ofLp = 1 := by
                have h2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
                simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
                  star_trivial, dotProduct] using h2
              have h1m : u.ofLp ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ u.ofLp) = 1 := by
                simpa [one_mulVec] using hu_sq
              conv_lhs => rw [← h1m]
              simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            have hdiff₀ : |s⁻¹ * (u.ofLp ⬝ᵥ (A₀ s *ᵥ u.ofLp)) - 1| ≤ 1 / 2 := by
              rw [hsub]
              calc |∑ i : Fin p, ∑ j : Fin p,
                    (s⁻¹ * A₀ s i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) *
                      (u.ofLp i * u.ofLp j)|
                  ≤ ∑ i : Fin p, ∑ j : Fin p,
                    |(s⁻¹ * A₀ s i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) *
                      (u.ofLp i * u.ofLp j)| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
                _ ≤ ∑ i : Fin p, ∑ j : Fin p, (1 / (2 * (p : ℝ) ^ 2)) * 1 := by
                    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
                    exact mul_le_mul
                      (hδ₁ s ⟨hs_pos, hs.2⟩
                        (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) i j)
                      (hsq i j) (abs_nonneg _) (by positivity)
                _ = 1 / 2 := by
                    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul]; field_simp
            have hinv_ge : (0 : ℝ) ≤ s⁻¹ * (u.ofLp ⬝ᵥ (A₀ s *ᵥ u.ofLp)) := by
              linarith [neg_le_of_abs_le hdiff₀]
            have := mul_nonneg hs_pos.le hinv_ge
            rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
        have hsum_eq : u.ofLp ⬝ᵥ ((P 0 * U s) *ᵥ u.ofLp) =
            ε * (u.ofLp ⬝ᵥ (A₁ s *ᵥ u.ofLp)) + u.ofLp ⬝ᵥ (A₀ s *ᵥ u.ofLp) := by
          simp only [U, A₁, A₀, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec,
            Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
      · have h1 : (s, ε) ∈ Icc 0 l ×ˢ Icc (-1) 1 := ⟨hs, ⟨by linarith, hε_le1⟩⟩
        have h2 : (s, (0 : ℝ)) ∈ Icc 0 l ×ˢ Icc (-1) 1 := ⟨hs, ⟨by norm_num, by norm_num⟩⟩
        have hdist : dist (s, ε) (s, (0 : ℝ)) < η := by
          simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, abs_of_pos hε,
            max_lt_iff]
          exact ⟨hη, (min_le_right _ _).trans_lt (half_lt_self hη)⟩
        have hFdiff := huc (s, ε) h1 (s, (0 : ℝ)) h2 hdist
        rw [Real.dist_eq] at hFdiff
        have hF0 : Fdet (s, (0 : ℝ)) = (U₀ s).det := by simp [Fdet]
        have hFs : Fdet (s, ε) = (U s).det := rfl
        have hm_s := hm s ⟨hge, hs.2⟩
        rw [hFs, hF0] at hFdiff; intro hdet; rw [hdet, zero_sub, abs_neg] at hFdiff; linarith
    exact ⟨U, V, hRadU, hΩ0, hU2, hU_det⟩

/-- **Classical Jacobi necessary/sufficient positivity for fixed endpoints**: if `0 < l`,
`P(s) > 0`, `Q(s)` is symmetric, `P, C` are `C¹`, `Q` is continuous, and `[0, l]` contains no
fixed-endpoint conjugate point (`∀ σ ∈ Icc 0 l, ¬ IsFixedConjugatePoint l P C Q σ`), then
`0 < secondVariationFixed l P C Q h` for every non-trivial `C¹` variation `h` satisfying
`SatisfiesFixedFixedBC l h`. -/
theorem secondVariationFixed_pos_of_no_fixedConjugatePoint
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l))
    (h_no_conj : ∀ σ ∈ Icc (0 : ℝ) l, ¬ IsFixedConjugatePoint l P C Q σ)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l))
    (hbc : SatisfiesFixedFixedBC l h) (hh_ne : ∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) :
    0 < secondVariationFixed l P C Q h := by
  obtain ⟨U, V, hRadU, hΩ0, hU2, hU_det⟩ :=
    exists_perturbed_invertible_radon_of_no_fixedConj hl hP_pos hP hC hQ h_no_conj
  have hW := isVariationalRiccatiSolOn_of_symm_radon hP_pos hQ_symm hRadU hU_det ⟨le_rfl, hl.le⟩ hΩ0
  let W : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ -V s * (U s)⁻¹
  have huniq := uniqueDiffOn_Icc hl
  have hMomU : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixMomentum l P C U s = V s := fun s hs ↦ by
    have hU' : derivWithin U (Icc 0 l) s = jacobiM11 P C s * U s + jacobiM12 P s * V s :=
      (hd_inst_to_normed (hRadU.1 s hs)).derivWithin (huniq s hs)
    rw [jacobiMatrixMomentum_apply, hU']
    simp only [jacobiM11, jacobiM12, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, posDef_mul_nonsing_inv (hP_pos s hs), Matrix.one_mul]; abel
  have hRicc_U : ∀ s ∈ Icc (0 : ℝ) l,
      P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s + W s * U s = 0 := fun s hs ↦ by
    have hinvU : (U s)⁻¹ * U s = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hU_det s hs))
    calc P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s + W s * U s
        = (P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s) + (-V s * (U s)⁻¹) * U s := rfl
      _ = V s + (-V s * (U s)⁻¹) * U s := by rw [← jacobiMatrixMomentum_apply, hMomU s hs]
      _ = V s - V s * ((U s)⁻¹ * U s) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hinvU, Matrix.mul_one, sub_self]
  rw [secondVariationFixed_eq_riccati_square hl hP_pos hP hC hQ hW hh hbc]
  exact integral_riccati_square_pos_of_fundamental hl hP_pos hP hC hW hU2 hU_det hRicc_U hh
    (satisfiesFixedFixedBC_iff.1 hbc).1 hh_ne

/-- Non-negativity of the fixed-endpoint second variation `secondVariationFixed l P C Q h` for
every `C¹` variation `h` satisfying `SatisfiesFixedFixedBC l h` when `P(s) > 0` and `[0, l]`
contains no fixed-endpoint conjugate point. -/
theorem secondVariationFixed_nonneg_of_no_fixedConjugatePoint
    {l : ℝ} (hl : 0 < l) {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hP_pos : ∀ s ∈ Icc (0 : ℝ) l, (P s).PosDef) (hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q s).IsSymm)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l))
    (h_no_conj : ∀ σ ∈ Icc (0 : ℝ) l, ¬ IsFixedConjugatePoint l P C Q σ)
    {h : ℝ → Fin p → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 l)) (hbc : SatisfiesFixedFixedBC l h) :
    0 ≤ secondVariationFixed l P C Q h := by
  by_cases hh_ne : ∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0
  · exact (secondVariationFixed_pos_of_no_fixedConjugatePoint hl hP_pos hQ_symm hP hC hQ
      h_no_conj hh hbc hh_ne).le
  · push Not at hh_ne
    have hh'_z : ∀ s ∈ Icc (0 : ℝ) l, derivWithin h (Icc 0 l) s = 0 := fun s hs ↦ by
      simpa using Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hh_ne)
        (hh_ne s hs)
    rw [secondVariationFixed_def]
    have hint0 : (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s) = 0 := by
      calc (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s)
          = ∫ _ in (0 : ℝ)..l, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hl.le] at hs
            simp [secondVariationIntegrand_apply, hh_ne s hs, hh'_z s hs]
        _ = 0 := intervalIntegral.integral_zero
    rw [hint0, mul_zero]

end FixedFixedNecessary

end Papers.arxiv_2407_07601
