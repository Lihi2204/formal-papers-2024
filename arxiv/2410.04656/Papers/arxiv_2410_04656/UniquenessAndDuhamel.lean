module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2410_04656.TransitionMatrix

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniqueness, Duhamel Perturbation Identities, and Observability Gramians

This module proves Carathéodory integral-equation uniqueness, constant-coefficient exponential
specialization, left and right Duhamel perturbation identities for `transitionMatrix`, and the
Section 1 observability definitions and Gramian properties in `arXiv:2410.04656v1`.

## Main declarations

* `Papers.arxiv_2410_04656.eq_transitionMatrix_mul_of_integral`,
  `Papers.arxiv_2410_04656.eq_transitionMatrix_mulVec_of_integral`,
  `Papers.arxiv_2410_04656.transitionMatrix_const`,
  `Papers.arxiv_2410_04656.transitionMatrix_sub_eq_sub_integral`,
  `Papers.arxiv_2410_04656.transitionMatrix_sub_eq_sub_integral_right`.
* `Papers.arxiv_2410_04656.ltiObservabilityGramian`,
  `Papers.arxiv_2410_04656.observabilityGramian`, `Papers.arxiv_2410_04656.IsObservableOn`,
  `Papers.arxiv_2410_04656.IsObservableAt`, `Papers.arxiv_2410_04656.IsCompletelyObservable`,
  `Papers.arxiv_2410_04656.ltvObsDerivBlock`, `Papers.arxiv_2410_04656.ltvObsDerivMatrix`,
  `Papers.arxiv_2410_04656.IsUniformlyCompletelyObservable`.

## Source correspondence

* Section 1 (`\eqref{gramianobservability}`, Definition 1.1 / `\eqref{UCO}`): LTI and LTV
  observability Gramians, trajectory observability, differentiable observability blocks, and UCO.
* Section 4 (`\eqref{SolucionA-KC}`): variation-of-constants / Duhamel identities for
  $\Phi_{A - P}(t_2, t_1)$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section UniquenessAndDuhamel

private lemma intervalIntegrable_of_mem_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {a b p q : ℝ} (hg : IntegrableOn g (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hq : q ∈ Set.Icc a b) : IntervalIntegrable g volume p q := by
  rcases le_total p q with hpq | hqp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      (hg.mono_set (Set.Icc_subset_Icc hp.1 hq.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hqp).mpr
      (hg.mono_set (Set.Icc_subset_Icc hq.1 hp.2))).symm

private lemma integrableOn_matrix_mul_continuousOn {l n m : Type*} [Fintype l] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : ℝ → Matrix l n ℝ} {X : ℝ → Matrix n m ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hA : IsLocBoundedMeasurable A)
    (hX : ContinuousOn X (Set.Icc a b)) : IntegrableOn (fun τ ↦ A τ * X τ) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  refine ((hA.integrableOn_norm_Icc ha hab).mul_const (max M 0)).mono'
    ((continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable_Icc ha).prodMk (hX.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (Matrix.l2_opNorm_mul (A τ) (X τ)).trans
    (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left _ _)) (norm_nonneg _))

private noncomputable def matrixMulRightCLM {l n m : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (R : Matrix n m ℝ) : Matrix l n ℝ →L[ℝ] Matrix l m ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X * R, map_add' := fun X Y ↦ Matrix.add_mul X Y R,
      map_smul' := fun c X ↦ Matrix.smul_mul c X R }
    ‖R‖ fun X ↦ (Matrix.l2_opNorm_mul X R).trans_eq (mul_comm _ _)

private noncomputable def matrixTransposeLI {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : Matrix m n ℝ →ₗᵢ[ℝ] Matrix n m ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
  norm_map' M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private noncomputable def replicateColUnitCLM {n : Type*} [Fintype n] :
    (n → ℝ) →L[ℝ] Matrix n Unit ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.replicateCol Unit, map_add' := fun _ _ ↦ by ext i _; simp,
      map_smul' := fun _ _ ↦ by ext i _; simp }

private noncomputable def evalColUnitCLM {n : Type*} [Fintype n] :
    Matrix n Unit ℝ →L[ℝ] (n → ℝ) :=
  let _ : FiniteDimensional ℝ (Matrix n Unit ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → Unit → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (n → Unit → ℝ)).injective
  LinearMap.toContinuousLinearMap
    { toFun := fun M i ↦ M i (), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma absolutelyContinuousOnInterval_matrix_mul {P Q : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hP : AbsolutelyContinuousOnInterval P a b) (hQ : AbsolutelyContinuousOnInterval Q a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ P t * Q t) a b :=
  (hP.prodMk hQ).comp_of_contDiffAt (φ := fun q : Matrix n n ℝ × Matrix n n ℝ ↦ q.1 * q.2)
    fun _ _ ↦ contDiff_mul.contDiffAt

private lemma integrableOn_mul_transitionMatrix_fst {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun τ ↦ A τ * transitionMatrix A τ s) (Set.Icc a b) :=
  integrableOn_matrix_mul_continuousOn ha hab hA (continuous_transitionMatrix_fst A s).continuousOn

/-- Matrix integral-equation uniqueness on $[a, b] \subseteq [0, +\infty)$. -/
theorem eq_transitionMatrix_mul_of_integral {m : Type*} [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} (hA : IsLocBoundedMeasurable A) {X : ℝ → Matrix n m ℝ}
    {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Set.Icc a b)
    (hX : ContinuousOn X (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b, X t = X s + ∫ τ in s..t, A τ * X τ) :
    ∀ t ∈ Set.Icc a b, X t = transitionMatrix A t s * X s := by
  let Z : ℝ → Matrix n m ℝ := fun t ↦ X t - transitionMatrix A t s * X s
  have hZ_cont : ContinuousOn Z (Set.Icc a b) :=
    hX.sub (((continuous_transitionMatrix_fst A s).matrix_mul continuous_const).continuousOn)
  have hAX_int := integrableOn_matrix_mul_continuousOn ha hab hA hX
  have hAZ_int : IntegrableOn (fun τ ↦ ‖A τ‖ * ‖Z τ‖) (Set.Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ_cont
    refine ((hA.integrableOn_norm_Icc ha hab).mul_const (max M 0)).mono'
      ((hA.integrableOn_norm_Icc ha hab).aestronglyMeasurable.mul
        (hZ_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left _ _)) (norm_nonneg _)
  have hAY_int : IntegrableOn (fun τ ↦ A τ * (transitionMatrix A τ s * X s)) (Set.Icc a b) := by
    have h1 : IntegrableOn (fun τ ↦ matrixMulRightCLM (l := n) (X s)
        (A τ * transitionMatrix A τ s)) (Set.Icc a b) :=
      (matrixMulRightCLM (l := n) (X s)).integrable_comp
        (integrableOn_mul_transitionMatrix_fst hA s ha hab)
    exact h1.congr_fun (fun _ _ ↦ Matrix.mul_assoc _ _ _) measurableSet_Icc
  have hZ_eq : ∀ t ∈ Set.Icc a b, Z t = ∫ τ in s..t, A τ * Z τ := fun t ht ↦ by
    have hiv_Φ := intervalIntegrable_of_mem_Icc
      (integrableOn_mul_transitionMatrix_fst hA s ha hab) hs ht
    have hcomm := (matrixMulRightCLM (l := n) (X s)).intervalIntegral_comp_comm hiv_Φ
    have hY_eq : transitionMatrix A t s * X s =
        X s + ∫ τ in s..t, A τ * (transitionMatrix A τ s * X s) := by
      rw [transitionMatrix_eq_one_add_integral hA (ha.trans ht.1) (ha.trans hs.1),
        Matrix.add_mul, Matrix.one_mul]
      change X s + matrixMulRightCLM (l := n) (X s) (∫ τ in s..t, A τ * transitionMatrix A τ s) = _
      rw [← hcomm]
      exact congrArg (X s + ·) (intervalIntegral.integral_congr fun _ _ ↦ Matrix.mul_assoc _ _ _)
    dsimp only [Z]
    rw [hsol t ht, hY_eq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_of_mem_Icc hAX_int hs ht)
        (intervalIntegrable_of_mem_Icc hAY_int hs ht)]
    exact intervalIntegral.integral_congr fun τ _ ↦ (Matrix.mul_sub (A τ) _ _).symm
  intro t ht
  suffices hZ0 : Z t = 0 from sub_eq_zero.mp hZ0
  rcases le_total s t with hst | hts
  · have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
    simpa only [zero_mul, norm_le_zero_iff] using
      ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0)
        (hZ_cont.norm.mono hsub) ((hA.integrableOn_norm_Icc ha hab).mono_set hsub)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (fun r hr ↦ by
          rw [zero_add, hZ_eq r (hsub hr)]
          exact intervalIntegral.norm_integral_le_of_norm_le hr.1
            (Eventually.of_forall fun τ _ ↦ Matrix.l2_opNorm_mul (A τ) (Z τ))
            (intervalIntegrable_of_mem_Icc hAZ_int hs (hsub hr))) t ⟨hst, ht.2⟩
  · have hsub : Set.Icc a s ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hs.2
    simpa only [zero_mul, norm_le_zero_iff] using
      ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0)
        (hZ_cont.norm.mono hsub) ((hA.integrableOn_norm_Icc ha hab).mono_set hsub)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (fun r hr ↦ by
          rw [zero_add, hZ_eq r (hsub hr), intervalIntegral.integral_symm, norm_neg]
          exact intervalIntegral.norm_integral_le_of_norm_le hr.2
            (Eventually.of_forall fun τ _ ↦ Matrix.l2_opNorm_mul (A τ) (Z τ))
            (intervalIntegrable_of_mem_Icc hAZ_int (hsub hr) hs)) t ⟨ht.1, hts⟩

/-- Vector integral-equation uniqueness on $[a, b] \subseteq [0, +\infty)$. -/
theorem eq_transitionMatrix_mulVec_of_integral {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) {x : ℝ → n → ℝ} {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Set.Icc a b) (hx : ContinuousOn x (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b, x t = x s + ∫ τ in s..t, A τ *ᵥ x τ) :
    ∀ t ∈ Set.Icc a b, x t = transitionMatrix A t s *ᵥ x s := by
  let X : ℝ → Matrix n Unit ℝ := fun t ↦ replicateColUnitCLM (x t)
  have hX_cont : ContinuousOn X (Set.Icc a b) :=
    replicateColUnitCLM.continuous.comp_continuousOn hx
  have hAx_int : IntegrableOn (fun τ ↦ A τ *ᵥ x τ) (Set.Icc a b) := by
    have h1 : IntegrableOn (fun τ ↦ evalColUnitCLM (n := n) (A τ * X τ)) (Set.Icc a b) :=
      (evalColUnitCLM (n := n)).integrable_comp
        (integrableOn_matrix_mul_continuousOn ha hab hA hX_cont)
    exact h1.congr_fun
      (fun τ _ ↦ by
        ext i; change (A τ * X τ) i () = (A τ *ᵥ x τ) i
        simp [X, replicateColUnitCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct])
      measurableSet_Icc
  have hX_sol : ∀ t ∈ Set.Icc a b, X t = X s + ∫ τ in s..t, A τ * X τ := fun t ht ↦ by
    have hcomm := replicateColUnitCLM.intervalIntegral_comp_comm
      (intervalIntegrable_of_mem_Icc hAx_int hs ht)
    dsimp only [X]; rw [hsol t ht, map_add, ← hcomm]
    exact congrArg (X s + ·) (intervalIntegral.integral_congr fun τ _ ↦ by
      ext i _; simp [replicateColUnitCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct])
  have huniq := eq_transitionMatrix_mul_of_integral hA ha hab hs hX_cont hX_sol
  intro t ht; ext i
  simpa [X, replicateColUnitCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    congrFun (congrFun (huniq t ht) i) ()

/-- For a constant matrix $A_0$, $\Phi_{A_0}(t, s) = e^{(t - s) A_0}$ for $t, s \ge 0$. -/
theorem transitionMatrix_const (A₀ : Matrix n n ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transitionMatrix (fun _ ↦ A₀) t s = NormedSpace.exp ((t - s) • A₀) := by
  set b : ℝ := max t s
  have hb : 0 ≤ b := ht.trans (le_max_left t s)
  let X : ℝ → Matrix n n ℝ := fun r ↦ NormedSpace.exp ((r - s) • A₀)
  have hderiv : ∀ r : ℝ, HasDerivAt X (A₀ * X r) r := fun r ↦ by
    have hd := (hasDerivAt_exp_smul_const' A₀ (r - s)).scomp r ((hasDerivAt_id r).sub_const s)
    simpa only [Function.comp_def, id_eq, one_smul] using hd
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun r ↦ (hderiv r).continuousAt
  have hsol : ∀ r ∈ Set.Icc 0 b, X r = X s + ∫ τ in s..r, A₀ * X τ := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
      ((continuous_const.mul hX_cont).intervalIntegrable s r), add_sub_cancel]
  have huniq := eq_transitionMatrix_mul_of_integral (isLocBoundedMeasurable_const A₀) le_rfl hb
    ⟨hs, le_max_right t s⟩ hX_cont.continuousOn hsol t ⟨ht, le_max_left t s⟩
  have hXs : X s = 1 := by simp [X]
  rw [hXs, mul_one] at huniq; exact huniq.symm

/-- Duhamel identity
$\Phi_{A - P}(t_2, t_1) = \Phi_A(t_2, t_1) - \int_{t_1}^{t_2} \Phi_A(t_2, s)\,P(s)\,
\Phi_{A - P}(s, t_1)\,ds$. -/
theorem transitionMatrix_sub_eq_sub_integral {A P : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (hP : IsLocBoundedMeasurable P)
    {t₂ t₁ : ℝ} (ht₂ : 0 ≤ t₂) (ht₁ : 0 ≤ t₁) :
    transitionMatrix (fun s ↦ A s - P s) t₂ t₁ = transitionMatrix A t₂ t₁ -
      ∫ s in t₁..t₂, transitionMatrix A t₂ s * P s * transitionMatrix (fun r ↦ A r - P r) s t₁ := by
  set a : ℝ := min t₁ t₂; set b : ℝ := max t₁ t₂
  have ha : 0 ≤ a := le_min ht₁ ht₂
  have hab : a ≤ b := min_le_max
  have ht₁_mem : t₁ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₂_mem : t₂ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hAP : IsLocBoundedMeasurable (fun r ↦ A r - P r) := hA.sub hP
  let F : ℝ → Matrix n n ℝ :=
    fun s ↦ transitionMatrix A t₂ s * transitionMatrix (fun r ↦ A r - P r) s t₁
  let G : ℝ → Matrix n n ℝ :=
    fun s ↦ -(transitionMatrix A t₂ s * P s * transitionMatrix (fun r ↦ A r - P r) s t₁)
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    absolutelyContinuousOnInterval_matrix_mul
      (absolutelyContinuousOnInterval_transitionMatrix_snd hA t₂ ha hab)
      (absolutelyContinuousOnInterval_transitionMatrix_fst hAP t₁ ha hab)
  have hG_int : IntegrableOn G (Set.Icc a b) :=
    ((((IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_snd A t₂)).mul hP).mul
      (IsLocBoundedMeasurable.of_continuous
        (continuous_transitionMatrix_fst (fun r ↦ A r - P r) t₁))).neg).integrableOn_Icc ha hab
  have hF_deriv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b), HasDerivAt F (G s) s := by
    filter_upwards [ae_hasDerivAt_transitionMatrix_snd hA t₂ ha hab,
      ae_hasDerivAt_transitionMatrix_fst hAP t₁ ha hab] with s hs₁ hs₂
    refine (hs₁.mul hs₂).congr_deriv ?_
    dsimp only [G]; rw [Matrix.sub_mul, Matrix.mul_sub, neg_mul]; simp only [Matrix.mul_assoc]; abel
  have hF_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hG_int).mp ⟨hF_ac, hF_deriv⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hG_int ⟨le_rfl, hab⟩ ht₁_mem)
    (intervalIntegrable_of_mem_Icc hG_int ht₁_mem ht₂_mem)
  have hdiff : F t₂ - F t₁ = ∫ s in t₁..t₂, G s := by
    rw [hF_int t₂ ht₂_mem, hF_int t₁ ht₁_mem, ← hadj]; abel
  have hFt₂ : F t₂ = transitionMatrix (fun r ↦ A r - P r) t₂ t₁ := by simp [F]
  have hFt₁ : F t₁ = transitionMatrix A t₂ t₁ := by simp [F]
  rw [hFt₂, hFt₁, intervalIntegral.integral_neg] at hdiff
  calc transitionMatrix (fun s ↦ A s - P s) t₂ t₁
    _ = transitionMatrix A t₂ t₁ + (transitionMatrix (fun r ↦ A r - P r) t₂ t₁ -
          transitionMatrix A t₂ t₁) := by abel
    _ = _ := by rw [hdiff, sub_eq_add_neg]

/-- Symmetric Duhamel identity
$\Phi_{A - P}(t_2, t_1) = \Phi_A(t_2, t_1) - \int_{t_1}^{t_2} \Phi_{A - P}(t_2, s)\,P(s)\,
\Phi_A(s, t_1)\,ds$. -/
theorem transitionMatrix_sub_eq_sub_integral_right {A P : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (hP : IsLocBoundedMeasurable P)
    {t₂ t₁ : ℝ} (ht₂ : 0 ≤ t₂) (ht₁ : 0 ≤ t₁) :
    transitionMatrix (fun s ↦ A s - P s) t₂ t₁ = transitionMatrix A t₂ t₁ -
      ∫ s in t₁..t₂, transitionMatrix (fun r ↦ A r - P r) t₂ s * P s * transitionMatrix A s t₁ := by
  have hsymm := transitionMatrix_sub_eq_sub_integral (hA.sub hP) hP.neg ht₂ ht₁
  have hcancel : (fun s ↦ A s - P s - -P s) = A := by ext s i j; simp
  rw [hcancel] at hsymm
  have hneg : (∫ s in t₁..t₂,
      transitionMatrix (fun r ↦ A r - P r) t₂ s * (-P s) * transitionMatrix A s t₁) =
      -∫ s in t₁..t₂,
        transitionMatrix (fun r ↦ A r - P r) t₂ s * P s * transitionMatrix A s t₁ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_neg, neg_mul]
  rw [hneg, sub_neg_eq_add] at hsymm
  exact eq_sub_of_add_eq hsymm.symm

end UniquenessAndDuhamel

/-! ### Section 1 Observability Gramians and Predicates -/

section GramianHelpers

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Matrix n n ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (n → n → ℝ)).injective
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v),
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma dotProduct_transpose_mul_self_eq_norm_sq {n k : Type*} [Fintype n] [Fintype k]
    (F : Matrix k n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Fᵀ * F) *ᵥ v) = ‖(EuclideanSpace.equiv k ℝ).symm (F *ᵥ v)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv]

private lemma transpose_intervalIntegral_symm {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} (hG : ∀ s, (G s)ᵀ = G s) (a b : ℝ) :
    (∫ s in a..b, G s)ᵀ = ∫ s in a..b, G s := by
  change (matrixTransposeLI (m := n) (n := n)) (∫ s in a..b, G s) = _
  rw [← (matrixTransposeLI (m := n) (n := n)).intervalIntegral_comp_comm]
  exact intervalIntegral.integral_congr fun s _ ↦ hG s

private lemma dotProduct_intervalIntegral_gramian {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {F : ℝ → Matrix k n ℝ} {G : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hFG : ∀ s, G s = (F s)ᵀ * F s) (hint : IntervalIntegrable G volume a b) (v : n → ℝ) :
    v ⬝ᵥ ((∫ s in a..b, G s) *ᵥ v) =
      ∫ s in a..b, ‖(EuclideanSpace.equiv k ℝ).symm (F s *ᵥ v)‖ ^ 2 := by
  change quadFormCLM v (∫ s in a..b, G s) = _
  rw [← (quadFormCLM v).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change v ⬝ᵥ (G s *ᵥ v) = _; rw [hFG s, dotProduct_transpose_mul_self_eq_norm_sq]

private lemma posSemidef_intervalIntegral_gramian {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {F : ℝ → Matrix k n ℝ} {G : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFG : ∀ s, G s = (F s)ᵀ * F s) (hint : IntervalIntegrable G volume a b) :
    (∫ s in a..b, G s).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨transpose_intervalIntegral_symm
    (fun s ↦ by rw [hFG s, Matrix.transpose_mul, Matrix.transpose_transpose]) a b, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_intervalIntegral_gramian hFG hint v]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

end GramianHelpers

section Section1ObsGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Continuous-time LTI observability Gramian
$W_{\mathcal{O}}(t_0, t_1) = \int_{t_0}^{t_1} e^{(s - t_0) A^\top} C^\top C e^{(s - t_0) A}\,ds$. -/
@[expose] noncomputable def ltiObservabilityGramian (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t₁, (NormedSpace.exp ((s - t₀) • A))ᵀ * Cᵀ * C * NormedSpace.exp ((s - t₀) • A)
/-- Definitional integral formula for `ltiObservabilityGramian`. -/
theorem ltiObservabilityGramian_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (t₀ t₁ : ℝ) :
    ltiObservabilityGramian A C t₀ t₁ =
      ∫ s in t₀..t₁,
        (NormedSpace.exp ((s - t₀) • A))ᵀ * Cᵀ * C * NormedSpace.exp ((s - t₀) • A) := rfl
/-- On $[t_0, t_0]$, `ltiObservabilityGramian` vanishes. -/
@[simp, grind =] theorem ltiObservabilityGramian_self (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (t₀ : ℝ) : ltiObservabilityGramian A C t₀ t₀ = 0 := by simp [ltiObservabilityGramian]

/-- LTV observability Gramian $M(t_0, t_f) = \int_{t_0}^{t_f} \Phi_A(s, t_0)^\top C(s)^\top C(s)
\Phi_A(s, t_0)\,ds$. -/
@[expose] noncomputable def observabilityGramian (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t_f, (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀
/-- Definitional integral formula for `observabilityGramian`. -/
theorem observabilityGramian_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ t_f : ℝ) :
    observabilityGramian A C t₀ t_f =
      ∫ s in t₀..t_f, (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀ := rfl
/-- On $[t_0, t_0]$, `observabilityGramian` vanishes. -/
@[simp, grind =] theorem observabilityGramian_self (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ : ℝ) : observabilityGramian A C t₀ t₀ = 0 := by simp [observabilityGramian]

/-- Constant-matrix specialization of `observabilityGramian` to `ltiObservabilityGramian`. -/
theorem observabilityGramian_const (A : Matrix n n ℝ) (C : Matrix m n ℝ) {t₀ t_f : ℝ}
    (ht₀ : 0 ≤ t₀) (ht_f : 0 ≤ t_f) :
    observabilityGramian (fun _ ↦ A) (fun _ ↦ C) t₀ t_f = ltiObservabilityGramian A C t₀ t_f :=
  intervalIntegral.integral_congr fun s hs ↦ by
    have hs0 := (Set.uIcc_subset_Icc ⟨ht₀, le_max_left t₀ t_f⟩ ⟨ht_f, le_max_right t₀ t_f⟩ hs).1
    rw [transitionMatrix_const A hs0 ht₀]

private lemma obsIntegrand_eq_transpose_mul_self (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ s : ℝ) : (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀ =
      (C s * transitionMatrix A s t₀)ᵀ * (C s * transitionMatrix A s t₀) := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma integrableOn_obsIntegrand {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (_hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) (t₀ : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀)
      (Set.Icc a b) := by
  classical
  exact ((((IsLocBoundedMeasurable.of_continuous
    (continuous_transitionMatrix_fst A t₀).matrix_transpose).mul hC.transpose).mul hC).mul
    (IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_fst A t₀))).integrableOn_Icc
    ha hab

/-- Transposing `observabilityGramian` leaves it invariant. -/
@[simp] theorem transpose_observabilityGramian (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f : ℝ) : (observabilityGramian A C t₀ t_f)ᵀ = observabilityGramian A C t₀ t_f :=
  transpose_intervalIntegral_symm (fun s ↦ by
    rw [obsIntegrand_eq_transpose_mul_self, Matrix.transpose_mul, Matrix.transpose_transpose])
    t₀ t_f
/-- Symmetry of `observabilityGramian`. -/
theorem isSymm_observabilityGramian (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ t_f : ℝ) :
    (observabilityGramian A C t₀ t_f).IsSymm := transpose_observabilityGramian A C t₀ t_f
/-- Hermitian symmetry of `observabilityGramian`. -/
theorem isHermitian_observabilityGramian (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f : ℝ) : (observabilityGramian A C t₀ t_f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_observabilityGramian A C t₀ t_f

/-- Output-energy identity $v^\top M(t_0, t_f) v = \int_{t_0}^{t_f} \|C(s)\,\Phi_A(s, t_0) v\|_2^2
\,ds$. -/
theorem dotProduct_observabilityGramian_mulVec {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) {t₀ t_f : ℝ}
    (ht₀ : 0 ≤ t₀) (ht_f : 0 ≤ t_f) (v : n → ℝ) :
    v ⬝ᵥ (observabilityGramian A C t₀ t_f *ᵥ v) =
      ∫ s in t₀..t_f,
        ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t₀ *ᵥ v))‖ ^ 2 := by
  have hint := intervalIntegrable_of_mem_Icc
    (integrableOn_obsIntegrand hA hC t₀ (le_min ht₀ ht_f) (min_le_max (a := t₀) (b := t_f)))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [observabilityGramian_def, dotProduct_intervalIntegral_gramian
    (obsIntegrand_eq_transpose_mul_self A C t₀) hint v]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [Matrix.mulVec_mulVec]

/-- Positive semidefiniteness of $M(t_0, t_f)$ for $0 \le t_0 \le t_f$. -/
theorem posSemidef_observabilityGramian {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) {t₀ t_f : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t_f) : (observabilityGramian A C t₀ t_f).PosSemidef :=
  posSemidef_intervalIntegral_gramian ht (obsIntegrand_eq_transpose_mul_self A C t₀)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_obsIntegrand hA hC t₀ ht₀ ht))

/-- Loewner monotonicity of `observabilityGramian` in its upper endpoint. -/
theorem observabilityGramian_mono_right {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) {t₀ t₁ t₂ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂) :
    observabilityGramian A C t₀ t₁ ≤ observabilityGramian A C t₀ t₂ := by
  rw [Matrix.le_iff]
  have hint := integrableOn_obsIntegrand hA hC t₀ ht₀ (ht₁.trans ht₂)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hint ⟨le_rfl, ht₁.trans ht₂⟩ ⟨ht₁, ht₂⟩)
    (intervalIntegrable_of_mem_Icc hint ⟨ht₁, ht₂⟩ ⟨ht₁.trans ht₂, le_rfl⟩)
  have hsub : observabilityGramian A C t₀ t₂ - observabilityGramian A C t₀ t₁ =
      ∫ s in t₁..t₂, (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀ := by
    rw [observabilityGramian_def, observabilityGramian_def, ← hadj]; abel
  rw [hsub]
  exact posSemidef_intervalIntegral_gramian ht₂ (obsIntegrand_eq_transpose_mul_self A C t₀)
    (intervalIntegrable_of_mem_Icc hint ⟨ht₁, ht₂⟩ ⟨ht₁.trans ht₂, le_rfl⟩)

/-- Quadratic-form characterization of $c I \le M(t_0, t_f)$. -/
theorem smul_one_le_observabilityGramian_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f c : ℝ) :
    c • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t₀ t_f ↔
      ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (observabilityGramian A C t₀ t_f *ᵥ v) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (observabilityGramian A C t₀ t_f - c • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, transpose_observabilityGramian]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hherm, fun v ↦ ?_⟩⟩
  · have hv := h v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact h v

/-- Quadratic-form characterization of $M(t_0, t_f) \le c I$. -/
theorem observabilityGramian_le_smul_one_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f c : ℝ) :
    observabilityGramian A C t₀ t_f ≤ c • (1 : Matrix n n ℝ) ↔
      ∀ v : n → ℝ, v ⬝ᵥ (observabilityGramian A C t₀ t_f *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (c • (1 : Matrix n n ℝ) - observabilityGramian A C t₀ t_f).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, transpose_observabilityGramian]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hherm, fun v ↦ ?_⟩⟩
  · have hv := h v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact h v

/-- Uniform complete observability (UCO) of $(A, C)$ on $[0, +\infty)$. -/
@[expose] def IsUniformlyCompletelyObservable (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    Prop :=
  ∃ σ α₀ α₁ : ℝ, 0 < σ ∧ 0 < α₀ ∧ 0 < α₁ ∧ ∀ t : ℝ, 0 ≤ t →
    α₀ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
      observabilityGramian A C t (t + σ) ≤ α₁ • (1 : Matrix n n ℝ)
/-- Definitional unfolding of `IsUniformlyCompletelyObservable`. -/
theorem isUniformlyCompletelyObservable_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsUniformlyCompletelyObservable A C =
      (∃ σ α₀ α₁ : ℝ, 0 < σ ∧ 0 < α₀ ∧ 0 < α₁ ∧ ∀ t : ℝ, 0 ≤ t →
        α₀ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
          observabilityGramian A C t (t + σ) ≤ α₁ • (1 : Matrix n n ℝ)) := rfl
/-- Characterization of `IsUniformlyCompletelyObservable`. -/
@[simp, grind =] theorem isUniformlyCompletelyObservable_iff (A : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix m n ℝ) : IsUniformlyCompletelyObservable A C ↔
      ∃ σ α₀ α₁ : ℝ, 0 < σ ∧ 0 < α₀ ∧ 0 < α₁ ∧ ∀ t : ℝ, 0 ≤ t →
        α₀ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
          observabilityGramian A C t (t + σ) ≤ α₁ • (1 : Matrix n n ℝ) := Iff.rfl

end Section1ObsGramian

section Section1TrajectoryObs
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Trajectory observability of $(A, C)$ on $[t_0, t_f]$ ($t_0 < t_f$). -/
@[expose] def IsObservableOn (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ t_f : ℝ) : Prop :=
  t₀ < t_f ∧ ∀ x₁ x₂ : n → ℝ,
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
      C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₁) = C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₂)) → x₁ = x₂
/-- Definitional unfolding of `IsObservableOn`. -/
theorem isObservableOn_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ t_f : ℝ) :
    IsObservableOn A C t₀ t_f = (t₀ < t_f ∧ ∀ x₁ x₂ : n → ℝ,
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
        C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₁) = C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₂)) →
      x₁ = x₂) := rfl
/-- Characterization of `IsObservableOn`. -/
@[simp, grind =] theorem isObservableOn_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t_f : ℝ) : IsObservableOn A C t₀ t_f ↔ t₀ < t_f ∧ ∀ x₁ x₂ : n → ℝ,
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
        C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₁) = C t *ᵥ (transitionMatrix A t t₀ *ᵥ x₂)) →
      x₁ = x₂ := Iff.rfl

/-- Trajectory observability of $(A, C)$ at initial time $t_0$. -/
@[expose] def IsObservableAt (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ : ℝ) : Prop :=
  ∃ t_f : ℝ, IsObservableOn A C t₀ t_f
/-- Definitional unfolding of `IsObservableAt`. -/
theorem isObservableAt_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (t₀ : ℝ) :
    IsObservableAt A C t₀ = ∃ t_f : ℝ, IsObservableOn A C t₀ t_f := rfl
/-- Characterization of `IsObservableAt`. -/
@[simp, grind =] theorem isObservableAt_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ : ℝ) : IsObservableAt A C t₀ ↔ ∃ t_f : ℝ, IsObservableOn A C t₀ t_f := Iff.rfl

/-- Complete observability of $(A, C)$ on $[0, +\infty)$. -/
@[expose] def IsCompletelyObservable (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → IsObservableAt A C t₀
/-- Definitional unfolding of `IsCompletelyObservable`. -/
theorem isCompletelyObservable_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsCompletelyObservable A C = ∀ t₀ : ℝ, 0 ≤ t₀ → IsObservableAt A C t₀ := rfl
/-- Characterization of `IsCompletelyObservable`. -/
@[simp, grind =] theorem isCompletelyObservable_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsCompletelyObservable A C ↔ ∀ t₀ : ℝ, 0 ≤ t₀ → IsObservableAt A C t₀ := Iff.rfl

end Section1TrajectoryObs

section Section1DerivMatrix
variable {n m : Type*} [Fintype n]

/-- Recursive derivative blocks $\mathbf{L}_0 = C$, $\mathbf{L}_{i+1} = \mathbf{L}_i A +
\dot{\mathbf{L}}_i$ for differentiable LTV observability testing. -/
@[expose] noncomputable def ltvObsDerivBlock (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    ℕ → ℝ → Matrix m n ℝ
  | 0 => C
  | i + 1 => fun t ↦ ltvObsDerivBlock A C i t * A t +
      Matrix.of fun r c ↦ deriv (fun s ↦ ltvObsDerivBlock A C i s r c) t
/-- Unfolding equation for `ltvObsDerivBlock`. -/
theorem ltvObsDerivBlock_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (k : ℕ) :
    ltvObsDerivBlock A C k = match k with
      | 0 => C
      | i + 1 => fun t ↦ ltvObsDerivBlock A C i t * A t +
          Matrix.of fun r c ↦ deriv (fun s ↦ ltvObsDerivBlock A C i s r c) t := by cases k <;> rfl
/-- Base block $\mathbf{L}_0(t) = C(t)$ of `ltvObsDerivBlock`. -/
@[simp, grind =] theorem ltvObsDerivBlock_zero (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t : ℝ) : ltvObsDerivBlock A C 0 t = C t := rfl
/-- Successor recurrence of `ltvObsDerivBlock`. -/
@[simp, grind =] theorem ltvObsDerivBlock_succ (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (i : ℕ) (t : ℝ) : ltvObsDerivBlock A C (i + 1) t = ltvObsDerivBlock A C i t * A t +
      Matrix.of fun r c ↦ deriv (fun s ↦ ltvObsDerivBlock A C i s r c) t := rfl

/-- Stacked LTV observability matrix $\mathcal{L}(t)$ of order $q$. -/
@[expose] noncomputable def ltvObsDerivMatrix (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (q : ℕ) (t : ℝ) : Matrix (Fin (q + 1) × m) n ℝ :=
  Matrix.of fun p c ↦ ltvObsDerivBlock A C p.1 t p.2 c
/-- Definitional formula for `ltvObsDerivMatrix`. -/
theorem ltvObsDerivMatrix_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) (q : ℕ) (t : ℝ) :
    ltvObsDerivMatrix A C q t = Matrix.of fun p c ↦ ltvObsDerivBlock A C p.1 t p.2 c := rfl
/-- Matrix-entry evaluation of `ltvObsDerivMatrix`. -/
@[simp, grind =] theorem ltvObsDerivMatrix_apply (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (q : ℕ) (t : ℝ) (p : Fin (q + 1) × m) (c : n) :
    ltvObsDerivMatrix A C q t p c = ltvObsDerivBlock A C p.1 t p.2 c := rfl

end Section1DerivMatrix

end Papers.arxiv_2410_04656
