module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2405_06190.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critical Points, Invexity, and Global Łojasiewicz Bound for Unbalanced Energy

This module formalizes the calculus, critical-point classification, optimization geometry, and
explicit global $\theta = 3/4$ Łojasiewicz inequality for the unbalanced energy $B$ in §4.1 of
Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`, `main.tex:697-764`), under standard Lean axioms.

## Main declarations

* Smoothness and Euclidean gradient: `contDiff_unbalancedEnergy`, `contDiff_gradBenergy`,
  `frobInnerSL`, `hasFDerivAt_frobenius_norm_sq`, `hasFDerivAt_unbalancedEnergy`,
  `hasDerivAt_unbalancedEnergy_comp`, `hasGradientAt_unbalancedEnergy`,
  `gradient_unbalancedEnergy`, `gradBenergy_apply`, `inner_gradBenergy_self`,
  `inner_self_gradBenergy`.
* Critical points: `criticalPoint_unbalancedEnergy_iff`,
  `gradient_unbalancedEnergy_eq_zero_iff`.
* Non-quasiconvexity and invexity: `not_quasiconvexOn_unbalancedEnergy_witness`,
  `not_quasiconvexOn_unbalancedEnergy`, `isInvex_unbalancedEnergy`.
* Explicit global $\theta = 3/4$ Łojasiewicz inequality: `benergyLojasiewiczConst`,
  `benergyLojasiewiczConst_pos`, `lojasiewicz_unbalancedEnergy`.

## Source correspondence

* §4.1 (`thm:torus critical points`, `eq:grad benergy`, `eq:grad benergy entries`,
  `main.tex:701-736`): Euclidean gradient $\nabla B(A) = -4[A, \mathrm{diag}([A, A^\ast])]$,
  entrywise formula, and equivalence between $\nabla B(A) = 0$ and balancedness $B(A) = 0$.
* §4.1 Remark (`main.tex:738-763`): invexity of $B$ and failure of quasiconvexity for $d \ge 3$
  via the 3-cycle and 2-cycle matrices with $B((1 - t) A_0 + t A_1) = 8 t^2 (1 - t)^2$.
* §4.1 (`main.tex:769`): explicit global $\theta = 3/4$ Łojasiewicz inequality for $B$.

## Formalization Notes

None in §4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Smoothness, Adjoint Identities, and Euclidean Gradient of $B$ -/

section GradientCalculus

private lemma real_smul_conjTranspose {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma trace_conjTranspose_re {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Mᴴ.trace.re = M.trace.re := by
  rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]

private def rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  (∑ j : Fin d, ‖A i j‖ ^ 2) - ∑ j : Fin d, ‖A j i‖ ^ 2

private lemma diag_commutator_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    (A * Aᴴ - Aᴴ * A).diag i = (rowColDiff A i : ℂ) := by
  rw [Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, rowColDiff]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj']

private lemma sum_rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin d, rowColDiff A i = 0 := by
  simp only [rowColDiff, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

private def entryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma entryCLM_apply {d : ℕ} (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℂ) :
    entryCLM i j A = A i j := rfl

private def conjTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ real_smul_conjTranspose r M }

@[simp]
private lemma conjTransposeCLM_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    conjTransposeCLM d A = Aᴴ := rfl

private def diagLinearMap (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.diagonal M.diag
      map_add' := fun M N ↦ by ext i j; by_cases h : i = j <;> simp [h]
      map_smul' := fun r M ↦ by ext i j; by_cases h : i = j <;> simp [h] }

@[simp]
private lemma diagLinearMap_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    diagLinearMap d M = Matrix.diagonal M.diag := rfl

private lemma diagLinearMap_selfAdjoint {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ⟪diagLinearMap d X, Y⟫_ℝ = ⟪X, diagLinearMap d Y⟫_ℝ := by
  rw [frobInner_eq_re_trace_conjTranspose_mul, frobInner_eq_re_trace_conjTranspose_mul]
  simp only [diagLinearMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp only [ite_true, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma diagLinearMap_idempotent {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    diagLinearMap d (diagLinearMap d X) = diagLinearMap d X := by
  ext i j
  by_cases h : i = j <;> simp [diagLinearMap_apply, h]

private def selfCommutatorFDeriv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ A * Bᴴ + B * Aᴴ - (Aᴴ * B + Bᴴ * A)
      map_add' := fun _ _ ↦ by
        simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun r B ↦ by
        simp only [real_smul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
          ← smul_add, ← smul_sub] }

@[simp]
private lemma selfCommutatorFDeriv_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    selfCommutatorFDeriv A B = A * Bᴴ + B * Aᴴ - (Aᴴ * B + Bᴴ * A) := rfl

private lemma hasFDerivAt_diagSelfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ diagLinearMap d (X * Xᴴ - Xᴴ * X))
      ((diagLinearMap d).comp (selfCommutatorFDeriv A)) A := by
  have h1 := (hasFDerivAt_id A).mul' (conjTransposeCLM d).hasFDerivAt
  have h2 := (conjTransposeCLM d).hasFDerivAt.mul' (hasFDerivAt_id A)
  have hsc : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X * Xᴴ - Xᴴ * X)
      (selfCommutatorFDeriv A) A :=
    (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact (diagLinearMap d).hasFDerivAt.comp A hsc

/-- Continuous real-linear functional $H \mapsto \langle G, H \rangle_{\mathbb{R}}$ on
$M_d(\mathbb{C})$ under the standard Frobenius normed space structure. -/
@[expose]
def frobInnerSL {d : ℕ} (G : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ ⟪G, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ inner_add_right G H₁ H₂
      map_smul' := fun r H ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
          RingHom.id_apply, smul_eq_mul] }

/-- Evaluation formula for `frobInnerSL`. -/
@[simp]
theorem frobInnerSL_apply {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℂ) :
    frobInnerSL G H = ⟪G, H⟫_ℝ := rfl

private def traceReCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.trace.re
      map_add' := fun M N ↦ by simp [Matrix.trace_add]
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul, Complex.real_smul] }

/-- Fréchet derivative of the squared Frobenius norm $X \mapsto \|X\|_{\mathrm{F}}^2$ at $A$. -/
theorem hasFDerivAt_frobenius_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ ‖X‖ ^ 2) ((2 : ℝ) • frobInnerSL A) A := by
  have heq : (fun X : Matrix (Fin d) (Fin d) ℂ ↦ ‖X‖ ^ 2) =
      fun X ↦ traceReCLM d ((conjTransposeCLM d X) * X) := by
    ext X
    rw [← real_inner_self_eq_norm_sq, frobInner_eq_re_trace_conjTranspose_mul]
    rfl
  rw [heq]
  have hmul := (conjTransposeCLM d).hasFDerivAt.mul' (hasFDerivAt_id A)
  refine ((traceReCLM d).hasFDerivAt.comp A hmul).congr_fderiv ?_
  ext H
  change (Aᴴ * H + Hᴴ * A).trace.re = 2 * ⟪A, H⟫_ℝ
  rw [Matrix.trace_add, Complex.add_re, ← frobInner_eq_re_trace_conjTranspose_mul H A,
    ← frobInner_eq_re_trace_conjTranspose_mul A H, real_inner_comm A H]
  ring

/-- Fréchet derivative of `unbalancedEnergy` at `A`, proved via $B = N \circ \mathrm{diag} \circ
\mu$ using the self-adjointness and idempotence of $\mathrm{diag}$. -/
theorem hasFDerivAt_unbalancedEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt unbalancedEnergy (frobInnerSL (gradBenergy A)) A := by
  have heq_B : unbalancedEnergy (d := d) = fun X ↦ ‖diagLinearMap d (X * Xᴴ - Xᴴ * X)‖ ^ 2 :=
    funext unbalancedEnergy_def
  rw [heq_B]
  have hcomp := (hasFDerivAt_frobenius_norm_sq (diagLinearMap d (A * Aᴴ - Aᴴ * A))).comp A
    (hasFDerivAt_diagSelfCommutator A)
  refine hcomp.congr_fderiv ?_
  ext H
  change 2 * ⟪diagLinearMap d (A * Aᴴ - Aᴴ * A), diagLinearMap d (selfCommutatorFDeriv A H)⟫_ℝ =
    ⟪gradBenergy A, H⟫_ℝ
  set D := diagLinearMap d (A * Aᴴ - Aᴴ * A)
  have hD_sa : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.conjTranspose_apply, show D = Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag from rfl,
        Matrix.diagonal_apply_eq, diag_commutator_apply, RCLike.star_def, Complex.conj_ofReal]
    · simp [D, diagLinearMap_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hidem : ⟪D, diagLinearMap d (selfCommutatorFDeriv A H)⟫_ℝ =
      ⟪D, selfCommutatorFDeriv A H⟫_ℝ := by
    rw [real_inner_comm, diagLinearMap_selfAdjoint, diagLinearMap_idempotent, real_inner_comm]
  rw [hidem, real_inner_comm _ D, frobInner_eq_re_trace_conjTranspose_mul,
    real_inner_comm H (gradBenergy A), frobInner_eq_re_trace_conjTranspose_mul,
    gradBenergy_def, selfCommutatorFDeriv_apply]
  have hgrad_ct : ((-4 : ℝ) • (A * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag -
      Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag * A))ᴴ =
      (-4 : ℝ) • (D * Aᴴ - Aᴴ * D) := by
    change ((-4 : ℝ) • (A * D - D * A))ᴴ = (-4 : ℝ) • (D * Aᴴ - Aᴴ * D)
    rw [real_smul_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hD_sa]
  rw [hgrad_ct, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hD_sa]
  have h1 : (D * (A * Hᴴ)).trace.re = (Aᴴ * D * H).trace.re := by
    rw [← trace_conjTranspose_re (D * (A * Hᴴ)), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_sa, Matrix.mul_assoc,
      Matrix.trace_mul_comm H (Aᴴ * D)]
  have h2 : (D * (H * Aᴴ)).trace.re = (Aᴴ * D * H).trace.re := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (D * H) Aᴴ, ← Matrix.mul_assoc]
  have h3 : (D * (Aᴴ * H)).trace.re = (D * Aᴴ * H).trace.re := by
    rw [Matrix.mul_assoc]
  have h4 : (D * (Hᴴ * A)).trace.re = (D * Aᴴ * H).trace.re := by
    rw [← trace_conjTranspose_re (D * (Hᴴ * A)), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_sa,
      Matrix.trace_mul_comm (Aᴴ * H) D, ← Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.add_re, h1, h2, h3, h4]
  simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  ring

/-- Chain rule for `unbalancedEnergy` along a differentiable curve $\gamma : \mathbb{R} \to
M_d(\mathbb{C})$. -/
theorem hasDerivAt_unbalancedEnergy_comp {d : ℕ} {γ : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {γ' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ unbalancedEnergy (γ s)) ⟪gradBenergy (γ t), γ'⟫_ℝ t :=
  (hasFDerivAt_unbalancedEnergy (γ t)).comp_hasDerivAt t hγ

private lemma frobeniusInnerProductSpace_toNormedSpace_eq (d : ℕ) :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℂ) (m := Fin d)
      (n := Fin d)).toNormedSpace = Matrix.frobeniusNormedSpace := by
  have hsm : ∀ (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ),
      @SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A = r • A := by
    intro r A
    refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    have hperp : ∀ B : Matrix (Fin d) (Fin d) ℂ,
        ⟪@SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
            Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A - r • A,
          B⟫_ℝ = 0 := fun B ↦ by
      rw [inner_sub_left]
      have h1 : ⟪@SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
          Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A, B⟫_ℝ =
          r * ⟪A, B⟫_ℝ := real_inner_smul_left A B r
      have h2 : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
        simpa using Matrix.frobenius_inner_smul_left r A B
      rw [h1, h2, sub_self]
    exact hperp _
  have hmod :
      @NormedSpace.toModule ℝ (Matrix (Fin d) (Fin d) ℂ) _ _
        Matrix.frobeniusInnerProductSpace.toNormedSpace =
      @NormedSpace.toModule ℝ (Matrix (Fin d) (Fin d) ℂ) _ _ Matrix.frobeniusNormedSpace :=
    Module.ext' _ _ hsm
  have hns_ext : ∀ (I₁ I₂ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ)),
      I₁.toModule = I₂.toModule → I₁ = I₂ := fun I₁ I₂ hm ↦ by
    cases I₁
    cases I₂
    congr 1
  exact hns_ext _ _ hmod

private lemma hasFDerivAt_unbalancedEnergy_of_normedSpace {d : ℕ}
    (ns : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hns : ns = Matrix.frobeniusNormedSpace) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
        (Matrix (Fin d) (Fin d) ℂ) _ _ ℝ _ _ ns.toModule inferInstance,
      (∀ H, L H = ⟪gradBenergy A, H⟫_ℝ) ∧
      @HasFDerivAt ℝ _ (Matrix (Fin d) (Fin d) ℂ) _ ns.toModule _
        ℝ _ _ _ unbalancedEnergy L A := by
  subst hns
  exact ⟨frobInnerSL (gradBenergy A), fun _ ↦ rfl, hasFDerivAt_unbalancedEnergy A⟩

private lemma clm_ext_frobenius {d : ℕ}
    (ns : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ))
    {f g : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix (Fin d) (Fin d) ℂ) _ _ ℝ _ _ ns.toModule inferInstance}
    (h : ∀ B, f B = g B) : f = g :=
  let _ : Module ℝ (Matrix (Fin d) (Fin d) ℂ) := ns.toModule
  DFunLike.ext f g h

/-- The Euclidean gradient of `unbalancedEnergy` at `A` is `gradBenergy A`. -/
theorem hasGradientAt_unbalancedEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasGradientAt unbalancedEnergy (gradBenergy A) A := by
  rw [hasGradientAt_iff_hasFDerivAt]
  obtain ⟨L, hL, hfd⟩ := hasFDerivAt_unbalancedEnergy_of_normedSpace
    Matrix.frobeniusInnerProductSpace.toNormedSpace
    (frobeniusInnerProductSpace_toNormedSpace_eq d) A
  have hL_eq : InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℂ) (gradBenergy A) = L :=
    clm_ext_frobenius Matrix.frobeniusInnerProductSpace.toNormedSpace fun H ↦ (hL H).symm
  rw [hL_eq]
  exact hfd

/-- Explicit formula `gradient unbalancedEnergy A = gradBenergy A`. -/
theorem gradient_unbalancedEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradient unbalancedEnergy A = gradBenergy A :=
  (hasGradientAt_unbalancedEnergy A).gradient

/-- `unbalancedEnergy` is $C^\infty$ on $\mathbb{C}^{d \times d}$. -/
theorem contDiff_unbalancedEnergy (d : ℕ) : ContDiff ℝ ⊤ (unbalancedEnergy (d := d)) := by
  have heq : (unbalancedEnergy (d := d)) = fun A : Matrix (Fin d) (Fin d) ℂ ↦
      ∑ i : Fin d, ((∑ j : Fin d, Complex.normSq (A i j)) -
        ∑ j : Fin d, Complex.normSq (A j i)) ^ 2 := by
    ext A
    rw [unbalancedEnergy_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_eq_norm_sq]
  rw [heq]
  have hentry (i j : Fin d) :
      ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ Complex.normSq (A i j)) := by
    have hns : (fun A : Matrix (Fin d) (Fin d) ℂ ↦ Complex.normSq (A i j)) =
        fun A ↦ (Complex.reCLM (entryCLM i j A)) ^ 2 + (Complex.imCLM (entryCLM i j A)) ^ 2 := by
      ext A
      simp [entryCLM_apply, Complex.normSq_apply, sq]
    rw [hns]
    exact ((Complex.reCLM.comp (entryCLM i j)).contDiff.pow 2).add
      ((Complex.imCLM.comp (entryCLM i j)).contDiff.pow 2)
  exact ContDiff.sum fun i _ ↦
    ((ContDiff.sum fun j _ ↦ hentry i j).sub (ContDiff.sum fun j _ ↦ hentry j i)).pow 2

/-- The Euclidean gradient vector field `gradBenergy` is $C^\infty$ on $\mathbb{C}^{d \times d}$. -/
theorem contDiff_gradBenergy (d : ℕ) : ContDiff ℝ ⊤ (gradBenergy (d := d)) := by
  let mulCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ →L[ℝ]
      Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ A * B
            map_add' := Matrix.mul_add A
            map_smul' := fun r B ↦ by simp }
        map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
        map_smul' := fun r A ↦ by ext B i j; simp }
  have heq : (gradBenergy (d := d)) = fun A ↦
      (-4 : ℝ) •
        (mulCLM A (diagLinearMap d (mulCLM A (conjTransposeCLM d A) -
          mulCLM (conjTransposeCLM d A) A)) -
         mulCLM (diagLinearMap d (mulCLM A (conjTransposeCLM d A) -
          mulCLM (conjTransposeCLM d A) A)) A) :=
    funext gradBenergy_def
  rw [heq]
  have hmul1 : ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ mulCLM A (conjTransposeCLM d A)) :=
    (mulCLM.contDiff.comp contDiff_id).clm_apply (conjTransposeCLM d).contDiff
  have hmul2 : ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ mulCLM (conjTransposeCLM d A) A) :=
    (mulCLM.contDiff.comp (conjTransposeCLM d).contDiff).clm_apply contDiff_id
  have hD : ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦
      diagLinearMap d (mulCLM A (conjTransposeCLM d A) - mulCLM (conjTransposeCLM d A) A)) :=
    (diagLinearMap d).contDiff.comp (hmul1.sub hmul2)
  exact (((mulCLM.contDiff.comp contDiff_id).clm_apply hD).sub
    ((mulCLM.contDiff.comp hD).clm_apply contDiff_id)).const_smul (-4 : ℝ)

/-- Entrywise formula for `gradBenergy A`:
$(\nabla B(A))_{ij} = 4 A_{ij}\big((\|A_i\|^2 - \|A^i\|^2) - (\|A_j\|^2 - \|A^j\|^2)\big)$. -/
theorem gradBenergy_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    gradBenergy A i j =
      4 * A i j *
        ((((∑ k : Fin d, ‖A i k‖ ^ 2) - ∑ k : Fin d, ‖A k i‖ ^ 2) -
          ((∑ k : Fin d, ‖A j k‖ ^ 2) - ∑ k : Fin d, ‖A k j‖ ^ 2) : ℝ) : ℂ) := by
  rw [gradBenergy_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Complex.real_smul]
  have h1 : ∑ x : Fin d, A i x * (if x = j then (A * Aᴴ - Aᴴ * A).diag x else 0) =
      A i j * (rowColDiff A j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      rw [diag_commutator_apply]
    · intro k _ hkj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h2 : ∑ x : Fin d, (if i = x then (A * Aᴴ - Aᴴ * A).diag i else 0) * A x j =
      (rowColDiff A i : ℂ) * A i j := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [diag_commutator_apply]
    · intro k _ hki
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, rowColDiff, rowColDiff]
  push_cast
  ring

/-- Euler homogeneity identity $\langle \nabla B(A), A \rangle_{\mathbb{R}} = 4 B(A)$ for the
quartic homogeneous functional `unbalancedEnergy`. -/
theorem inner_gradBenergy_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ⟪gradBenergy A, A⟫_ℝ = 4 * unbalancedEnergy A := by
  rw [Matrix.frobenius_inner_def, unbalancedEnergy_eq_sum]
  have hentry (i j : Fin d) :
      ⟪gradBenergy A i j, A i j⟫_ℝ = 4 * (rowColDiff A i - rowColDiff A j) * ‖A i j‖ ^ 2 := by
    rw [gradBenergy_apply]
    change ⟪4 * A i j * ((rowColDiff A i - rowColDiff A j : ℝ) : ℂ), A i j⟫_ℝ = _
    rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hentry]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, 4 * (rowColDiff A i - rowColDiff A j) * ‖A i j‖ ^ 2) =
      4 * ∑ i : Fin d, rowColDiff A i * ∑ j : Fin d, ‖A i j‖ ^ 2 -
      4 * ∑ i : Fin d, ∑ j : Fin d, rowColDiff A j * ‖A i j‖ ^ 2 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.sum_comm (f := fun i j ↦ rowColDiff A j * ‖A i j‖ ^ 2)]
  have h2 : 4 * (∑ i : Fin d, rowColDiff A i * ∑ j : Fin d, ‖A i j‖ ^ 2) -
      4 * (∑ j : Fin d, ∑ i : Fin d, rowColDiff A j * ‖A i j‖ ^ 2) =
      4 * ∑ i : Fin d, rowColDiff A i ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_sub]
    change rowColDiff A i * rowColDiff A i = rowColDiff A i ^ 2
    ring
  rw [h2]
  rfl

/-- Symmetric form $\langle A, \nabla B(A) \rangle_{\mathbb{R}} = 4 B(A)$. -/
theorem inner_self_gradBenergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ⟪A, gradBenergy A⟫_ℝ = 4 * unbalancedEnergy A := by
  rw [real_inner_comm, inner_gradBenergy_self]

/-! ### Critical Points, Non-Quasiconvexity, and Invexity -/

/-- The critical points of `unbalancedEnergy` are precisely its global minima, namely the balanced
matrices (`gradBenergy A = 0 ↔ A ∈ balancedMatrices d`). -/
theorem criticalPoint_unbalancedEnergy_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradBenergy A = 0 ↔ A ∈ balancedMatrices d := by
  classical
  constructor
  · intro hgrad
    rw [mem_balancedMatrices_iff_forall]
    let R : Fin d → Fin d → Prop := Relation.EqvGen fun i j ↦ A i j ≠ 0
    have hconst : ∀ i j : Fin d, R i j → rowColDiff A i = rowColDiff A j := fun i j hij ↦ by
      induction hij with
      | rel x y hxy =>
        have h0 : gradBenergy A x y = 0 := by rw [hgrad]; simp
        rw [gradBenergy_apply] at h0
        have hdiff := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hxy)
        exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa [rowColDiff] using hdiff))
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    intro i₀
    let C : Finset (Fin d) := Finset.univ.filter fun j ↦ R i₀ j
    have hi₀C : i₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl i₀⟩
    have hcross : ∀ i ∈ C, ∀ j ∉ C, A i j = 0 ∧ A j i = 0 := fun i hi j hj ↦ by
      have hiR := (Finset.mem_filter.mp hi).2
      have hjR : ¬ R i₀ j := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ⟨by by_contra hne; exact hjR (Relation.EqvGen.trans _ _ _ hiR
          (Relation.EqvGen.rel i j hne)),
        by by_contra hne; exact hjR (Relation.EqvGen.trans _ _ _ hiR
          (Relation.EqvGen.symm j i (Relation.EqvGen.rel j i hne)))⟩
    have hsumC : ∑ i ∈ C, rowColDiff A i = 0 := by
      simp only [rowColDiff, Finset.sum_sub_distrib]
      have hrow (i : Fin d) (hi : i ∈ C) : ∑ j : Fin d, ‖A i j‖ ^ 2 = ∑ j ∈ C, ‖A i j‖ ^ 2 := by
        rw [← Finset.sum_add_sum_compl C (fun j ↦ ‖A i j‖ ^ 2)]
        have h0 : ∑ j ∈ Cᶜ, ‖A i j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [(hcross i hi j (Finset.mem_compl.mp hj)).1]
          simp
        rw [h0, add_zero]
      have hcol (i : Fin d) (hi : i ∈ C) : ∑ j : Fin d, ‖A j i‖ ^ 2 = ∑ j ∈ C, ‖A j i‖ ^ 2 := by
        rw [← Finset.sum_add_sum_compl C (fun j ↦ ‖A j i‖ ^ 2)]
        have h0 : ∑ j ∈ Cᶜ, ‖A j i‖ ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [(hcross i hi j (Finset.mem_compl.mp hj)).2]
          simp
        rw [h0, add_zero]
      rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl hcol, Finset.sum_comm, sub_self]
    have hsum_eq : ∑ i ∈ C, rowColDiff A i = (C.card : ℝ) * rowColDiff A i₀ := by
      calc ∑ i ∈ C, rowColDiff A i
          = ∑ _i ∈ C, rowColDiff A i₀ := Finset.sum_congr rfl fun i hi ↦
            (hconst i₀ i (Finset.mem_filter.mp hi).2).symm
        _ = (C.card : ℝ) * rowColDiff A i₀ := by simp
    have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀C⟩)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hsum_eq.symm.trans hsumC)).resolve_left hcard_pos.ne')
  · intro hbal
    rw [mem_balancedMatrices_iff_forall] at hbal
    ext i j
    rw [gradBenergy_apply, hbal i, hbal j]
    simp

/-- `gradient unbalancedEnergy A = 0` iff `A` is balanced. -/
theorem gradient_unbalancedEnergy_eq_zero_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradient unbalancedEnergy A = 0 ↔ A ∈ balancedMatrices d := by
  rw [gradient_unbalancedEnergy, criticalPoint_unbalancedEnergy_iff]

/-- Explicit segment formula for the 3-cycle and 2-cycle balanced matrices $A_0, A_1$ in dimension
$d \ge 3$: $B(A_0) = B(A_1) = 0$ and $B((1 - t) A_0 + t A_1) = 8 t^2 (1 - t)^2$. -/
theorem not_quasiconvexOn_unbalancedEnergy_witness {d : ℕ} (hd : 3 ≤ d) :
    ∃ A₀ A₁ : Matrix (Fin d) (Fin d) ℂ,
      unbalancedEnergy A₀ = 0 ∧ unbalancedEnergy A₁ = 0 ∧
      ∀ t : ℝ, unbalancedEnergy ((1 - t) • A₀ + t • A₁) = 8 * t ^ 2 * (1 - t) ^ 2 := by
  let A₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 2) ∨
      ((i : ℕ) = 2 ∧ (j : ℕ) = 0) then 1 else 0
  let A₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦
    if ((i : ℕ) = 1 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) then 1 else 0
  have hform (t : ℝ) : unbalancedEnergy ((1 - t) • A₀ + t • A₁) = 8 * t ^ 2 * (1 - t) ^ 2 := by
    let M := (1 - t) • A₀ + t • A₁
    have hM_entry (i j : Fin d) : M i j =
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 0) then ((1 - t : ℝ) : ℂ)
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then (1 : ℂ)
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then (t : ℂ) else 0 := by
      dsimp only [M, A₀, A₁]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hi0 : (i : ℕ) = 0 <;> by_cases hi1 : (i : ℕ) = 1 <;>
        by_cases hi2 : (i : ℕ) = 2 <;> by_cases hj0 : (j : ℕ) = 0 <;>
        by_cases hj1 : (j : ℕ) = 1 <;> by_cases hj2 : (j : ℕ) = 2 <;>
        simp [hi0, hi1, hi2, hj0, hj1, hj2, Complex.real_smul]
    have hM (i j : Fin d) : ‖M i j‖ ^ 2 =
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 0) then (1 - t) ^ 2
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 1
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then t ^ 2 else 0 := by
      rw [← Complex.normSq_eq_norm_sq, hM_entry i j]
      split_ifs <;> simp [Complex.normSq_apply] <;> ring
    let f0 : Fin d := ⟨0, by omega⟩
    let f1 : Fin d := ⟨1, by omega⟩
    let f2 : Fin d := ⟨2, by omega⟩
    have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
    have hf02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
    have hf12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
    have hsplit (f : Fin d → ℝ)
        (hf_out : ∀ k : Fin d, (k : ℕ) ≠ 0 → (k : ℕ) ≠ 1 → (k : ℕ) ≠ 2 → f k = 0) :
        ∑ k : Fin d, f k = f f0 + f f1 + f f2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hf01.symm, Finset.mem_univ f1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hf12.symm,
          Finset.mem_erase.mpr ⟨hf02.symm, Finset.mem_univ f2⟩⟩)]
      have h0 : ∑ k ∈ ((Finset.univ.erase f0).erase f1).erase f2, f k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hf_out k
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
            (Fin.ext h))
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h))
          (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))
      rw [h0, add_zero]
      ring
    have hrow (i : Fin d) : ∑ j : Fin d, ‖M i j‖ ^ 2 =
        if (i : ℕ) = 0 then (1 - t) ^ 2 else if (i : ℕ) = 1 then 1
        else if (i : ℕ) = 2 then (1 - t) ^ 2 + t ^ 2 else 0 := by
      rw [hsplit _ fun k hk0 hk1 hk2 ↦ by simp [hM, hk0, hk1, hk2]]
      simp only [hM, f0, f1, f2]
      by_cases hi0 : (i : ℕ) = 0 <;> by_cases hi1 : (i : ℕ) = 1 <;>
        by_cases hi2 : (i : ℕ) = 2 <;> simp [hi0, hi1, hi2]
    have hcol (j : Fin d) : ∑ i : Fin d, ‖M i j‖ ^ 2 =
        if (j : ℕ) = 0 then (1 - t) ^ 2 else if (j : ℕ) = 1 then (1 - t) ^ 2 + t ^ 2
        else if (j : ℕ) = 2 then 1 else 0 := by
      rw [hsplit _ fun k hk0 hk1 hk2 ↦ by simp [hM, hk0, hk1, hk2]]
      simp only [hM, f0, f1, f2]
      by_cases hj0 : (j : ℕ) = 0 <;> by_cases hj1 : (j : ℕ) = 1 <;>
        by_cases hj2 : (j : ℕ) = 2 <;> simp [hj0, hj1, hj2]
    rw [unbalancedEnergy_eq_sum]
    change ∑ i : Fin d, ((∑ j : Fin d, ‖M i j‖ ^ 2) - ∑ j : Fin d, ‖M j i‖ ^ 2) ^ 2 = _
    rw [hsplit _ fun k hk0 hk1 hk2 ↦ by simp [hrow, hcol, hk0, hk1, hk2]]
    simp only [hrow, hcol, f0, f1, f2]
    norm_num
    ring
  exact ⟨A₀, A₁, by simpa using hform 0, by simpa using hform 1, hform⟩

/-- `unbalancedEnergy` is not quasiconvex on $\mathbb{C}^{d \times d}$ for $d \ge 3$. -/
theorem not_quasiconvexOn_unbalancedEnergy {d : ℕ} (hd : 3 ≤ d) :
    ¬ QuasiconvexOn ℝ Set.univ (unbalancedEnergy (d := d)) := by
  intro hq
  obtain ⟨A₀, A₁, h0, h1, hform⟩ := not_quasiconvexOn_unbalancedEnergy_witness hd
  have hmid := hq 0 ⟨Set.mem_univ A₀, le_of_eq h0⟩ ⟨Set.mem_univ A₁, le_of_eq h1⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hval := hform (1 / 2)
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hval
  have hle : unbalancedEnergy ((1 / 2 : ℝ) • A₀ + (1 / 2 : ℝ) • A₁) ≤ 0 := hmid.2
  rw [hval] at hle
  norm_num at hle

private lemma isInvex_of_forall_gradient_eq_zero_imp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f)
    (hmin : ∀ u : E, gradient f u = 0 → ∀ x : E, f u ≤ f x) : IsInvex f := by
  classical
  refine ⟨hf, fun x u ↦
    if gradient f u = 0 then 0 else ((f x - f u) / ‖gradient f u‖ ^ 2) • gradient f u,
    fun x u ↦ ?_⟩
  dsimp only
  by_cases hu : gradient f u = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, inner_zero_left]
    exact sub_nonneg.mpr (hmin u hu x)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, real_inner_smul_left,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]

/-- `unbalancedEnergy` is an invex function on $\mathbb{C}^{d \times d}$. -/
theorem isInvex_unbalancedEnergy (d : ℕ) : IsInvex (unbalancedEnergy (d := d)) := by
  refine isInvex_of_forall_gradient_eq_zero_imp_le
    (fun u ↦ (hasGradientAt_unbalancedEnergy u).differentiableAt) fun u hu x ↦ ?_
  rw [gradient_unbalancedEnergy_eq_zero_iff, mem_balancedMatrices_iff] at hu
  rw [hu]
  exact unbalancedEnergy_nonneg x

end GradientCalculus

/-! ### Explicit Global $\theta = 3/4$ Łojasiewicz Inequality -/

section GlobalLojasiewicz

/-- Explicit global $\theta = 3/4$ Łojasiewicz constant
$c_d = \frac{4}{\max(d - 1, 1)\,\max(d, 1)^{3/4}}$ for `unbalancedEnergy`. -/
def benergyLojasiewiczConst (d : ℕ) : ℝ :=
  4 / (max ((d : ℝ) - 1) 1 * max (d : ℝ) 1 ^ (3 / 4 : ℝ))

/-- Definitional expansion of `benergyLojasiewiczConst`. -/
theorem benergyLojasiewiczConst_def (d : ℕ) :
    benergyLojasiewiczConst d = 4 / (max ((d : ℝ) - 1) 1 * max (d : ℝ) 1 ^ (3 / 4 : ℝ)) := by
  rfl

/-- `benergyLojasiewiczConst d` is strictly positive for every `d : ℕ`. -/
theorem benergyLojasiewiczConst_pos (d : ℕ) : 0 < benergyLojasiewiczConst d :=
  div_pos (by norm_num) (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _))

private lemma rowColDiff_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    rowColDiff Aᴴ i = -rowColDiff A i := by
  simp only [rowColDiff, Matrix.conjTranspose_apply, norm_star]
  ring

private lemma unbalancedEnergy_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    unbalancedEnergy Aᴴ = unbalancedEnergy A := by
  rw [unbalancedEnergy_eq_sum, unbalancedEnergy_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change rowColDiff Aᴴ i ^ 2 = rowColDiff A i ^ 2
    rw [rowColDiff_conjTranspose]
    ring

private lemma norm_sq_gradBenergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖gradBenergy A‖ ^ 2 =
      16 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 * (rowColDiff A i - rowColDiff A j) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, gradBenergy_apply]
  change ‖4 * A i j * ((rowColDiff A i - rowColDiff A j : ℝ) : ℂ)‖ ^ 2 = _
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma norm_gradBenergy_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖gradBenergy Aᴴ‖ = ‖gradBenergy A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_gradBenergy, norm_sq_gradBenergy, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowColDiff_conjTranspose, rowColDiff_conjTranspose, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.norm_conj]
  ring

private lemma lojasiewicz_unbalancedEnergy_of_max_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (i₀ : Fin d) (hmax : ∀ i : Fin d, rowColDiff A i ≤ rowColDiff A i₀)
    (hpos : 0 < rowColDiff A i₀) (hbd : ∀ i : Fin d, |rowColDiff A i| ≤ rowColDiff A i₀) :
    benergyLojasiewiczConst d * unbalancedEnergy A ^ (3 / 4 : ℝ) ≤ ‖gradBenergy A‖ := by
  classical
  set M := rowColDiff A i₀
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hle1 : d ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    have huniv : (Finset.univ : Finset (Fin d)) = {i₀} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    have hsum := sum_rowColDiff A
    rw [huniv, Finset.sum_singleton] at hsum
    linarith
  let V : Finset ℝ := Finset.univ.image fun i : Fin d ↦ max (rowColDiff A i) 0
  have hM_mem : M ∈ V := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, max_eq_left hpos.le⟩
  have h0_mem : (0 : ℝ) ∈ V := by
    by_contra hnot
    have hall : ∀ i : Fin d, 0 < rowColDiff A i := fun i ↦ by
      by_contra hle
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, max_eq_right (not_lt.mp hle)⟩)
    linarith [sum_rowColDiff A, Finset.sum_pos (fun i _ ↦ hall i) ⟨i₀, Finset.mem_univ _⟩]
  have hV_card_ge2 : 2 ≤ V.card := Finset.one_lt_card.mpr ⟨0, h0_mem, M, hM_mem, hpos.ne⟩
  have hV_card_le : V.card ≤ d := (Finset.card_image_le).trans (by simp)
  let f := V.orderEmbOfFin (rfl : V.card = V.card)
  let m := V.card - 1
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ d - 1 := by omega
  have hV_pos : 0 < V.card := by omega
  have hf0 : f ⟨0, hV_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl hV_pos]
    refine le_antisymm (Finset.min'_le _ _ h0_mem) ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem V ⟨0, h0_mem⟩)
    linarith [le_max_right (rowColDiff A i) 0]
  have hfm : f ⟨m, Nat.sub_lt hV_pos zero_lt_one⟩ = M := by
    rw [Finset.orderEmbOfFin_last rfl hV_pos]
    refine le_antisymm ?_ (Finset.le_max' _ _ hM_mem)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem V ⟨M, hM_mem⟩)
    rw [← hi]
    exact max_le (hmax i) hpos.le
  have htelesc_aux : ∀ k (hk : k < V.card),
      ∑ r : Fin k, (f ⟨r.1 + 1, by omega⟩ - f ⟨r.1, by omega⟩) =
        f ⟨k, hk⟩ - f ⟨0, hV_pos⟩ := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
      linarith
  have htelesc : ∑ r : Fin m, (f ⟨r.1 + 1, by omega⟩ - f ⟨r.1, by omega⟩) = M := by
    rw [htelesc_aux m (Nat.sub_lt hV_pos zero_lt_one), hfm, hf0, sub_zero]
  have hd_cast2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hgap : ∃ r : Fin m, M / ((d : ℝ) - 1) ≤ f ⟨r.1 + 1, by omega⟩ - f ⟨r.1, by omega⟩ := by
    by_contra hnone
    push Not at hnone
    have hsum_lt := Finset.sum_lt_sum (fun r _ ↦ (hnone r).le)
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hnone _⟩
    have hm_cast : (m : ℝ) ≤ (d : ℝ) - 1 := by
      have : (m : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at this
    have hrhs : ∑ _r : Fin m, (M / ((d : ℝ) - 1)) ≤ M := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc (m : ℝ) * (M / ((d : ℝ) - 1))
          ≤ ((d : ℝ) - 1) * (M / ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hm_cast (div_nonneg hpos.le hd1_pos.le)
        _ = M := mul_div_cancel₀ M hd1_pos.ne'
    linarith
  obtain ⟨r, hr⟩ := hgap
  let a := f ⟨r.1, by omega⟩
  let b := f ⟨r.1 + 1, by omega⟩
  have ha_nn : 0 ≤ a := by
    simpa [a, hf0] using f.monotone (show (⟨0, hV_pos⟩ : Fin V.card) ≤ ⟨r.1, by omega⟩ from
      Nat.zero_le _)
  have hb_pos : 0 < b := by
    have := div_pos hpos hd1_pos
    linarith
  have hsplit : ∀ i : Fin d, rowColDiff A i ≤ a ∨ b ≤ rowColDiff A i := fun i ↦ by
    by_cases hi0 : rowColDiff A i ≤ 0
    · exact Or.inl (hi0.trans ha_nn)
    · have hiV : rowColDiff A i ∈ (V : Set ℝ) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, max_eq_left (lt_of_not_ge hi0).le⟩
      rw [← Finset.range_orderEmbOfFin V rfl] at hiV
      obtain ⟨s, hs⟩ := hiV
      change f s = rowColDiff A i at hs
      rcases le_or_gt s.1 r.1 with hsle | hsgt
      · exact Or.inl (hs ▸ f.monotone (show s ≤ ⟨r.1, by omega⟩ from hsle))
      · exact Or.inr (hs ▸ f.monotone (show ⟨r.1 + 1, by omega⟩ ≤ s from hsgt))
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ b ≤ rowColDiff A i
  have hM_ge_b : b ≤ M := by
    simpa [b, hfm] using f.monotone
      (show (⟨r.1 + 1, by omega⟩ : Fin V.card) ≤ ⟨m, Nat.sub_lt hV_pos zero_lt_one⟩ from
        Nat.le_of_lt_succ (show r.1 + 1 < m + 1 by omega))
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_ge_b⟩
  have hcut_diff : ∀ i ∈ S, ∀ j ∉ S, M / ((d : ℝ) - 1) ≤ rowColDiff A i - rowColDiff A j := by
    intro i hi j hj
    have hbi := (Finset.mem_filter.mp hi).2
    have hja := (hsplit j).resolve_right fun hbj ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩)
    linarith
  have hS_sum : M ≤ ∑ i ∈ S, rowColDiff A i := by
    rw [← Finset.add_sum_erase S (fun i ↦ rowColDiff A i) hi₀S]
    have hrest_nn : 0 ≤ ∑ i ∈ S.erase i₀, rowColDiff A i := Finset.sum_nonneg fun i hi ↦
      (hb_pos.trans_le (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2).le
    linarith
  have hS_cut : ∑ i ∈ S, rowColDiff A i ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 := by
    simp only [rowColDiff, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ S, ∑ j : Fin d, ‖A i j‖ ^ 2 =
        (∑ i ∈ S, ∑ j ∈ S, ‖A i j‖ ^ 2) + ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S (fun j ↦ ‖A i j‖ ^ 2)).symm
    have h2 : ∑ i ∈ S, ∑ j : Fin d, ‖A j i‖ ^ 2 =
        (∑ i ∈ S, ∑ j ∈ S, ‖A j i‖ ^ 2) + ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A j i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S (fun j ↦ ‖A j i‖ ^ 2)).symm
    rw [h1, h2, Finset.sum_comm (s := S) (t := S)]
    have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A j i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hgrad_sq : 16 * (M / ((d : ℝ) - 1)) ^ 2 * M ≤ ‖gradBenergy A‖ ^ 2 := by
    rw [norm_sq_gradBenergy]
    have hsub : ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 * (rowColDiff A i - rowColDiff A j) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 * (rowColDiff A i - rowColDiff A j) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcut_grad : (M / ((d : ℝ) - 1)) ^ 2 * M ≤
        ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 * (rowColDiff A i - rowColDiff A j) ^ 2 := by
      calc (M / ((d : ℝ) - 1)) ^ 2 * M
          ≤ (M / ((d : ℝ) - 1)) ^ 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hS_sum.trans hS_cut) (sq_nonneg _)
        _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 * (M / ((d : ℝ) - 1)) ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖A i j‖ ^ 2 * (rowColDiff A i - rowColDiff A j) ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (sq_le_sq' (by
                have := div_nonneg hpos.le hd1_pos.le
                linarith [hcut_diff i hi j (Finset.mem_compl.mp hj)])
                (hcut_diff i hi j (Finset.mem_compl.mp hj))) (sq_nonneg _)
    linarith
  have hB_le_M : unbalancedEnergy A ≤ M ^ 2 * (d : ℝ) := by
    rw [unbalancedEnergy_eq_sum]
    change ∑ i : Fin d, rowColDiff A i ^ 2 ≤ M ^ 2 * (d : ℝ)
    calc ∑ i : Fin d, rowColDiff A i ^ 2
        ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (rowColDiff A i)]
          exact sq_le_sq' (by linarith [abs_nonneg (rowColDiff A i), hbd i]) (hbd i)
      _ = M ^ 2 * (d : ℝ) := by simp [mul_comm]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hB_nn : 0 ≤ unbalancedEnergy A := unbalancedEnergy_nonneg A
  have hM_rpow : (unbalancedEnergy A / d) ^ (3 / 4 : ℝ) ≤ M ^ (3 / 2 : ℝ) := by
    have h2 := Real.rpow_le_rpow (div_nonneg hB_nn hd_pos.le) ((div_le_iff₀ hd_pos).mpr hB_le_M)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h3 : (M ^ 2) ^ (3 / 4 : ℝ) = M ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hpos.le]
      norm_num
    exact h3 ▸ h2
  have hgrad_M : 4 / ((d : ℝ) - 1) * M ^ (3 / 2 : ℝ) ≤ ‖gradBenergy A‖ := by
    have hM3 : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
      rw [← Real.rpow_natCast (M ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le,
        ← Real.rpow_natCast M 3]
      norm_num
    have hsq_eq : (4 / ((d : ℝ) - 1)) ^ 2 * M ^ 3 = 16 * (M / ((d : ℝ) - 1)) ^ 2 * M := by ring
    exact le_of_sq_le_sq (by rw [mul_pow, hM3, hsq_eq]; exact hgrad_sq) (norm_nonneg _)
  have hd_sub : 1 ≤ (d : ℝ) - 1 := by linarith
  have hconst_eq : benergyLojasiewiczConst d = 4 / ((d : ℝ) - 1) / (d : ℝ) ^ (3 / 4 : ℝ) := by
    rw [benergyLojasiewiczConst, max_eq_left hd_sub,
      max_eq_left (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)]
    field_simp [hd1_pos.ne']
  rw [hconst_eq]
  rw [Real.div_rpow hB_nn hd_pos.le] at hM_rpow
  calc 4 / ((d : ℝ) - 1) / (d : ℝ) ^ (3 / 4 : ℝ) * unbalancedEnergy A ^ (3 / 4 : ℝ)
      = 4 / ((d : ℝ) - 1) * (unbalancedEnergy A ^ (3 / 4 : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ)) := by ring
    _ ≤ 4 / ((d : ℝ) - 1) * M ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hM_rpow (div_nonneg (by norm_num) hd1_pos.le)
    _ ≤ ‖gradBenergy A‖ := hgrad_M

/-- Global $\theta = 3/4$ Łojasiewicz inequality for `unbalancedEnergy`:
`benergyLojasiewiczConst d * unbalancedEnergy A ^ (3 / 4 : ℝ) ≤ ‖gradBenergy A‖`. -/
theorem lojasiewicz_unbalancedEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    benergyLojasiewiczConst d * unbalancedEnergy A ^ (3 / 4 : ℝ) ≤ ‖gradBenergy A‖ := by
  by_cases hB : unbalancedEnergy A = 0
  · rw [hB, Real.zero_rpow (by norm_num), mul_zero]
    exact norm_nonneg _
  · have hB_pos : 0 < unbalancedEnergy A :=
      lt_of_le_of_ne (unbalancedEnergy_nonneg A) (Ne.symm hB)
    have hne_d : d ≠ 0 := by
      rintro rfl
      rw [unbalancedEnergy_eq_sum] at hB
      simp at hB
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |rowColDiff A i|)
      ⟨⟨0, Nat.pos_of_ne_zero hne_d⟩, Finset.mem_univ _⟩
    have hM_pos : 0 < |rowColDiff A i₀| := by
      by_contra hle
      have h0 : ∀ i : Fin d, rowColDiff A i = 0 := fun i ↦ abs_eq_zero.mp
        (le_antisymm ((hi₀ i (Finset.mem_univ _)).trans (not_lt.mp hle)) (abs_nonneg _))
      rw [unbalancedEnergy_eq_sum] at hB_pos
      change 0 < ∑ i : Fin d, rowColDiff A i ^ 2 at hB_pos
      simp [h0] at hB_pos
    rcases le_or_gt 0 (rowColDiff A i₀) with hge | hlt
    · rw [abs_of_nonneg hge] at hM_pos hi₀
      exact lojasiewicz_unbalancedEnergy_of_max_pos A i₀
        (fun i ↦ (le_abs_self _).trans (hi₀ i (Finset.mem_univ _))) hM_pos
        (fun i ↦ hi₀ i (Finset.mem_univ _))
    · rw [← unbalancedEnergy_conjTranspose A, ← norm_gradBenergy_conjTranspose A]
      have hpos' : 0 < rowColDiff Aᴴ i₀ := by
        rw [rowColDiff_conjTranspose]
        linarith
      refine lojasiewicz_unbalancedEnergy_of_max_pos Aᴴ i₀ (fun i ↦ ?_) hpos' (fun i ↦ ?_)
      · rw [rowColDiff_conjTranspose, rowColDiff_conjTranspose]
        have hthis := hi₀ i (Finset.mem_univ _)
        rw [abs_of_neg hlt] at hthis
        exact (le_abs_self (-rowColDiff A i)).trans (by simpa [abs_neg] using hthis)
      · rw [rowColDiff_conjTranspose, rowColDiff_conjTranspose, abs_neg]
        have hthis := hi₀ i (Finset.mem_univ _)
        rw [abs_of_neg hlt] at hthis
        exact hthis

end GlobalLojasiewicz

end Papers.arxiv_2405_06190

end
