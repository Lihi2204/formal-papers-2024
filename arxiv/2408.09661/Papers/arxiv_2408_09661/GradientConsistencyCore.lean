module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.ProjectionJacobian
public import Papers.arxiv_2408_09661.SmoothingError
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradient Consistency Core: Nonemptiness, Implicit Differentiation, and Perturbation Bounds

Core algebraic and analytic building blocks for Theorem 3.2 and EBSA sensitivity error analysis:
nonemptiness of the Bouligand and Clarke upper-bound sets, continuity of lower-level partial
derivatives, the implicit differentiation identity
$\tilde{b}^{r,\rho} + \tilde{B}^{r,\rho} D_x (y, s) = 0$, the quantitative operator perturbation
bound, and diagonal weight approximation on active, inactive, and biactive index sets.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.isNonempty_bouligandBoundSet`,
  `BilevelProblem.isNonempty_clarkeBoundSet`,
  `BilevelProblem.isNonempty_bouligandPrimalBoundSet`,
  `BilevelProblem.isNonempty_clarkePrimalBoundSet`.
- `Papers.arxiv_2408_09661.BilevelProblem.contPartialDerivs`,
  `BilevelProblem.sbalOperator_comp_fderiv_add_rhs_eq_zero`,
  `Papers.arxiv_2408_09661.BilevelProblem.norm_sub_kktSol_le`,
  `BilevelProblem.sbalOps_eq_kktOps`, `BilevelProblem.kktOps_sub_uniform_le`.
- `Papers.arxiv_2408_09661.BilevelProblem.exists_sbalWeight_approx`,
  `BilevelProblem.exists_bouligand_wB_approx`.

## Source correspondence

- `arXiv:2408.09661v1`, Section 3.1–3.2 (`\label{diff-C}`, lines 1506–1815).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)
private abbrev Tot (d l m : ℕ) := WithLp 2 (Euc d × Sol l m)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem norm_blockCLM_le {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ →L[ℝ] F₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂) (D : E₂ →L[ℝ] F₂) :
    ‖blockCLM A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [blockCLM_apply]
  have h1 := WithLp.norm_fst_le (x := v)
  have h2 := WithLp.norm_snd_le (x := v)
  have hrow1 : ‖A v.ofLp.1 + B v.ofLp.2‖ ≤ (‖A‖ + ‖B‖) * ‖v‖ := by
    calc ‖A v.ofLp.1 + B v.ofLp.2‖ ≤ ‖A‖ * ‖v.ofLp.1‖ + ‖B‖ * ‖v.ofLp.2‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm A _)
            (ContinuousLinearMap.le_opNorm B _))
      _ ≤ ‖A‖ * ‖v‖ + ‖B‖ * ‖v‖ := add_le_add
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖A‖ + ‖B‖) * ‖v‖ := by ring
  have hrow2 : ‖C v.ofLp.1 + D v.ofLp.2‖ ≤ (‖C‖ + ‖D‖) * ‖v‖ := by
    calc ‖C v.ofLp.1 + D v.ofLp.2‖ ≤ ‖C‖ * ‖v.ofLp.1‖ + ‖D‖ * ‖v.ofLp.2‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm C _)
            (ContinuousLinearMap.le_opNorm D _))
      _ ≤ ‖C‖ * ‖v‖ + ‖D‖ * ‖v‖ := add_le_add
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖C‖ + ‖D‖) * ‖v‖ := by ring
  exact (lpNormLe _ _).trans (by linarith)

theorem norm_colCLM_le {D F₁ F₂ : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : D →L[ℝ] F₁) (B : D →L[ℝ] F₂) :
    ‖colCLM A B‖ ≤ ‖A‖ + ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [colCLM_apply]
  exact (lpNormLe _ _).trans ((add_le_add (ContinuousLinearMap.le_opNorm A v)
    (ContinuousLinearMap.le_opNorm B v)).trans_eq (by ring))

theorem norm_diagEuclideanCLM_le {m : ℕ} {a : Fin m → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i : Fin m, |a i| ≤ M) :
    ‖diagEuclideanCLM a‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [diagEuclideanCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using ha i))
    (sq_nonneg _)

private lemma continuous_finset_sum {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : ι → α → E} (s : Finset ι)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem exists_pos_le_fin {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i : Fin m, 0 < f i) :
    ∃ δ > (0 : ℝ), ∀ i : Fin m, δ ≤ f i := by
  classical
  have h : ∀ s : Finset (Fin m), ∃ δ > (0 : ℝ), ∀ i ∈ s, δ ≤ f i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a t ha ih =>
      obtain ⟨δt, hδt, ht⟩ := ih
      exact ⟨min (f a) δt, lt_min (hf a) hδt, fun i hi ↦
        (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ min_le_left _ _)
          (fun h ↦ (min_le_right _ _).trans (ht i h))⟩
  obtain ⟨δ, hδ, hle⟩ := h Finset.univ
  exact ⟨δ, hδ, fun i ↦ hle i (Finset.mem_univ i)⟩

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Nonemptiness of Generalized Jacobian Upper-Bound Sets -/

theorem isNonempty_bouligandBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    (P.bouligandBoundSet x y u).Nonempty := by
  let w : Fin m → ℝ := fun i ↦ if (u + P.lowerIneq x y) i < 0 then 1 else 0
  let W : Euc m →L[ℝ] Euc m := diagEuclideanCLM w
  have hWB : W ∈ bouligandJacobian (negOrthantProj m) (u + P.lowerIneq x y) :=
    mem_bouligandJacobian_negOrthantProj_iff.mpr ⟨w, rfl,
      fun i hi ↦ by dsimp only [w]; split_ifs with h <;> [exact absurd h (not_lt.mpr hi.le); rfl],
      fun i hi ↦ by dsimp only [w]; split_ifs with h <;> [rfl; exact absurd hi h],
      fun i hi ↦ by dsimp only [w]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
  have hWC : W ∈ clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y) :=
    bouligandJacobian_subset_clarkeJacobian _ _ hWB
  let e : Sol l m ≃L[ℝ] Sol l m :=
    (LinearEquiv.ofBijective (P.kktOperatorA x y u W).toLinearMap
      (P.bijective_kktOperatorA hsmooth hkkt hsr hWC)).toContinuousLinearEquiv
  exact ⟨-e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W),
    (P.mem_bouligandBoundSet_iff).mpr ⟨W, hWB, e, ContinuousLinearMap.ext fun _ ↦ rfl, rfl⟩⟩

theorem isNonempty_clarkeBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    (P.clarkeBoundSet x y u).Nonempty :=
  (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr).mono
    (P.bouligandBoundSet_subset_clarkeBoundSet x y u)

theorem isNonempty_bouligandPrimalBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    (P.bouligandPrimalBoundSet x y u).Nonempty := by
  rw [P.bouligandPrimalBoundSet_def]
  exact (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr).image _

theorem isNonempty_clarkePrimalBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    (P.clarkePrimalBoundSet x y u).Nonempty := by
  rw [P.clarkePrimalBoundSet_def]
  exact (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr).image _

/-! ### Operator Continuity, Implicit Differentiation, and Perturbation Bound -/

private lemma fdSlicePair {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 1 Φ) (a : A) (b : B) :
    fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', b))) a =
      (fderiv ℝ Φ (WithLp.toLp 2 (a, b))).comp (colCLM (.id ℝ A) 0) ∧
    fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (a, b'))) b =
      (fderiv ℝ Φ (WithLp.toLp 2 (a, b))).comp (colCLM 0 (.id ℝ B)) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm
  have hlineX : HasFDerivAt (fun a' ↦ WithLp.toLp 2 (a', b)) (colCLM (.id ℝ A) 0) a := by
    have he : (fun a' ↦ (WithLp.toLp 2 (a', b) : WithLp 2 (A × B))) =
        fun a' ↦ e (0, b) + colCLM (.id ℝ A) 0 a' := by
      ext a' : 1; apply WithLp.ofLp_injective 2; simp [e]
    rw [he]; exact (colCLM (.id ℝ A) 0).hasFDerivAt.const_add _
  have hlineY : HasFDerivAt (fun b' ↦ WithLp.toLp 2 (a, b')) (colCLM 0 (.id ℝ B)) b := by
    have he : (fun b' ↦ (WithLp.toLp 2 (a, b') : WithLp 2 (A × B))) =
        fun b' ↦ e (a, 0) + colCLM 0 (.id ℝ B) b' := by
      ext b' : 1; apply WithLp.ofLp_injective 2; simp [e]
    rw [he]; exact (colCLM 0 (.id ℝ B)).hasFDerivAt.const_add _
  exact
    ⟨((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp a
        hlineX).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.fderiv,
     ((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp b
        hlineY).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.fderiv⟩

theorem contPartialDerivs (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) :
    Continuous (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (P.lowerIneq xy.1) xy.2) ∧
    Continuous (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun x' ↦ P.lowerIneq x' xy.2) xy.1) ∧
    Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ×
        EuclideanSpace ℝ (Fin m) ↦
      P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ×
        EuclideanSpace ℝ (Fin m) ↦
      P.lowerLagrangianHessianXY p.1.1 p.1.2 p.2) := by
  let toLP : (Euc d × Euc l) → WithLp 2 (Euc d × Euc l) := fun p ↦ WithLp.toLp 2 p
  have htoLP : Continuous toLP :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hg2 := (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2
  have hg1 := hg2.of_le (m := 1) (by norm_num)
  have hfg := (hg2.continuous_fderiv (by norm_num)).comp htoLP
  have hgy : Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.lowerIneq xy.1) xy.2) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.lowerIneq xy.1) xy.2) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          P.lowerIneq z.ofLp.1 z.ofLp.2) (toLP xy)).comp (colCLM 0 (.id ℝ _)) :=
      funext fun xy ↦ (fdSlicePair hg1 xy.1 xy.2).2
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ (Euc m)).flip
      (colCLM 0 (.id ℝ _))).continuous).comp hfg
  have hgx : Continuous (fun xy : Euc d × Euc l ↦
      fderiv ℝ (fun x' ↦ P.lowerIneq x' xy.2) xy.1) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ P.lowerIneq x' xy.2) xy.1) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          P.lowerIneq z.ofLp.1 z.ofLp.2) (toLP xy)).comp (colCLM (.id ℝ _) 0) :=
      funext fun xy ↦ (fdSlicePair hg1 xy.1 xy.2).1
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ (Euc m)).flip
      (colCLM (.id ℝ _) 0)).continuous).comp hfg
  have hgf := P.contDiff_grad_lowerObj_sm hsmooth
  have hgi := P.contDiff_grad_lowerIneq_sm hsmooth
  have hfy : Continuous (fun xy : Euc d × Euc l ↦
      fderiv ℝ (fun y' ↦ ∇ (P.lowerObj xy.1) y') xy.2) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun y' ↦ ∇ (P.lowerObj xy.1) y') xy.2) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          ∇ (P.lowerObj z.ofLp.1) z.ofLp.2) (toLP xy)).comp (colCLM 0 (.id ℝ _)) :=
      funext fun xy ↦ (fdSlicePair hgf xy.1 xy.2).2
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ (Euc l)).flip
      (colCLM 0 (.id ℝ _))).continuous).comp ((hgf.continuous_fderiv one_ne_zero).comp htoLP)
  have hfx : Continuous (fun xy : Euc d × Euc l ↦
      fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') xy.2) xy.1) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') xy.2) xy.1) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          ∇ (P.lowerObj z.ofLp.1) z.ofLp.2) (toLP xy)).comp (colCLM (.id ℝ _) 0) :=
      funext fun xy ↦ (fdSlicePair hgf xy.1 xy.2).1
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ (Euc l)).flip
      (colCLM (.id ℝ _) 0)).continuous).comp ((hgf.continuous_fderiv one_ne_zero).comp htoLP)
  have hgiy (i : Fin m) : Continuous (fun xy : Euc d × Euc l ↦
      fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xy.1 z i) y') xy.2) := by
    have heq : (fun xy : Euc d × Euc l ↦
          fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xy.1 z i) y') xy.2) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          ∇ (fun w ↦ P.lowerIneq z.ofLp.1 w i) z.ofLp.2) (toLP xy)).comp
            (colCLM 0 (.id ℝ _)) :=
      funext fun xy ↦ (fdSlicePair (hgi i) xy.1 xy.2).2
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ (Euc l)).flip
      (colCLM 0 (.id ℝ _))).continuous).comp (((hgi i).continuous_fderiv one_ne_zero).comp htoLP)
  have hgix (i : Fin m) : Continuous (fun xy : Euc d × Euc l ↦
      fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) xy.2) xy.1) := by
    have heq : (fun xy : Euc d × Euc l ↦
          fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) xy.2) xy.1) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦
          ∇ (fun w ↦ P.lowerIneq z.ofLp.1 w i) z.ofLp.2) (toLP xy)).comp
            (colCLM (.id ℝ _) 0) :=
      funext fun xy ↦ (fdSlicePair (hgi i) xy.1 xy.2).1
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ (Euc l)).flip
      (colCLM (.id ℝ _) 0)).continuous).comp (((hgi i).continuous_fderiv one_ne_zero).comp htoLP)
  refine ⟨hgy, hgx, ?_, ?_⟩
  · simp_rw [P.lowerLagrangianHessianYY_def]
    exact (hfy.comp continuous_fst).add (continuous_finset_sum Finset.univ fun i _ ↦
      (((ep i).continuous.comp continuous_snd).smul ((hgiy i).comp continuous_fst)))
  · simp_rw [P.lowerLagrangianHessianXY_def]
    exact (hfx.comp continuous_fst).add (continuous_finset_sum Finset.univ fun i _ ↦
      (((ep i).continuous.comp continuous_snd).smul ((hgix i).comp continuous_fst)))

/-- Implicit differentiation identity $\tilde{b}^{r,\rho}(x, y, s) + \tilde{B}^{r,\rho}(x, y, s)
\circ D_x (y, s)(x) = 0$ for any locally root-solving differentiable mapping `(ySm, sSm)`. -/
theorem sbalOperator_comp_fderiv_add_rhs_eq_zero (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin d)}
    {ySm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hroot : ∀ᶠ x' in 𝓝 x, P.sbalMapC r ρ x' (ySm x') (sSm x') = 0)
    (hdiff : DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm x', sSm x')) x) :
    P.sbalOperatorRhs r ρ x (ySm x) (sSm x) +
      (P.sbalOperatorB r ρ x (ySm x) (sSm x)).comp
        (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm x', sSm x')) x) = 0 := by
  let cys : Sol l m := WithLp.toLp 2 (ySm x, sSm x)
  let e3 := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Sol l m)).symm
  let F : Tot d l m → Sol l m := fun z ↦ P.sbalMapC r ρ z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2
  have hF_cd : DifferentiableAt ℝ F (WithLp.toLp 2 (x, cys)) :=
    (P.contDiff_sbalMapC hr hρ hsmooth).differentiable one_ne_zero (WithLp.toLp 2 (x, cys))
  have hx_fd : HasFDerivAt (fun x' ↦ P.sbalMapC r ρ x' (ySm x) (sSm x))
      ((fderiv ℝ F (WithLp.toLp 2 (x, cys))).comp (colCLM (.id ℝ _) 0)) x := by
    have hline : HasFDerivAt (fun x' ↦ WithLp.toLp 2 (x', cys)) (colCLM (.id ℝ _) 0) x := by
      have he : (fun x' : Euc d ↦ (WithLp.toLp 2 (x', cys) : Tot d l m)) =
          fun x' ↦ e3 (0, cys) + colCLM (.id ℝ _) 0 x' := by
        ext x' : 1; apply lpInj <;> simp [e3]
      rw [he]; exact (colCLM (.id ℝ _) 0).hasFDerivAt.const_add _
    exact (hF_cd.hasFDerivAt.comp x hline).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hys_fd : HasFDerivAt (fun ys : Sol l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
      ((fderiv ℝ F (WithLp.toLp 2 (x, cys))).comp (colCLM 0 (.id ℝ _))) cys := by
    have hline : HasFDerivAt (fun ys : Sol l m ↦ WithLp.toLp 2 (x, ys))
        (colCLM 0 (.id ℝ _)) cys := by
      have he : (fun ys : Sol l m ↦ (WithLp.toLp 2 (x, ys) : Tot d l m)) =
          fun ys ↦ e3 (x, 0) + colCLM 0 (.id ℝ _) ys := by
        ext ys : 1; apply lpInj <;> simp [e3]
      rw [he]; exact (colCLM 0 (.id ℝ _)).hasFDerivAt.const_add _
    exact (hF_cd.hasFDerivAt.comp cys hline).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hcomp_zero : HasFDerivAt (fun x' ↦ P.sbalMapC r ρ x' (ySm x') (sSm x'))
      (0 : Euc d →L[ℝ] Sol l m) x :=
    (hasFDerivAt_const (0 : Sol l m) x).congr_of_eventuallyEq hroot
  have hcomp_sum : HasFDerivAt (fun x' ↦ P.sbalMapC r ρ x' (ySm x') (sSm x'))
      (fderiv ℝ (fun x' ↦ P.sbalMapC r ρ x' (ySm x) (sSm x)) x +
        (fderiv ℝ (fun ys : Sol l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) cys).comp
          (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm x', sSm x')) x)) x := by
    have h1 := (hF_cd.hasFDerivAt.comp x (e3.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hdiff.hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    rw [hx_fd.fderiv, hys_fd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add]
    exact congr_arg _ (lpInj (by simp [e3]) (by simp [e3]))
  have hsum0 := hcomp_sum.unique hcomp_zero
  rw [P.fderiv_sbalMapC_x_eq hsmooth hr hρ x (ySm x) (sSm x),
    P.fderiv_sbalMapC_ys_eq hsmooth hr hρ x (ySm x) (sSm x), ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_add] at hsum0
  ext dx
  have h1 := DFunLike.congr_fun hsum0 dx
  rw [ContinuousLinearMap.comp_apply, zero_apply] at h1
  exact (P.sbalScaleEquiv r ρ x (ySm x) (sSm x) hr hρ).injective
    (h1.trans (map_zero _).symm)

/-- Quantitative operator perturbation bound: if $\tilde{b} + \tilde{B} V = 0$ and
$A \widetilde{V} + a = 0$ with $\|A^{-1}\| \le \mu$, then
$\|V - \widetilde{V}\| \le \mu (\|\tilde{B} - A\| \|V\| + \|\tilde{b} - a\|)$. -/
theorem norm_sub_kktSol_le
    {B A : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))}
    {b a V Vtilde : EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))}
    {μ : ℝ} (hμ : 0 ≤ μ)
    (he : ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      e.toContinuousLinearMap = A ∧ ‖e.symm.toContinuousLinearMap‖ ≤ μ)
    (hBV : b + B.comp V = 0) (hAV : a + A.comp Vtilde = 0) :
    ‖V - Vtilde‖ ≤ μ * (‖B - A‖ * ‖V‖ + ‖b - a‖) := by
  rcases he with ⟨e, heA, he_norm⟩
  have hA_diff : A.comp (V - Vtilde) = (A - B).comp V + (a - b) := by
    have hBV' : B.comp V = -b := eq_neg_of_add_eq_zero_right hBV
    have hAV' : A.comp Vtilde = -a := eq_neg_of_add_eq_zero_right hAV
    ext dx
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]
    have h1 := DFunLike.congr_fun hBV' dx
    have h2 := DFunLike.congr_fun hAV' dx
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1 h2
    rw [h1, h2]; abel
  have hcomp : V - Vtilde = e.symm.toContinuousLinearMap.comp ((A - B).comp V + (a - b)) := by
    ext dx
    have h1 := DFunLike.congr_fun hA_diff dx
    simp only [ContinuousLinearMap.comp_apply, add_apply] at h1 ⊢
    rw [← h1, ← heA]
    exact (e.symm_apply_apply _).symm
  rw [hcomp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul he_norm ?_ (norm_nonneg _) hμ
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev B A]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [norm_sub_rev b a]

theorem sbalOps_eq_kktOps (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin l)} {s : EuclideanSpace ℝ (Fin m)}
    (hC : P.sbalMapC r ρ x y s = 0) :
    P.sbalOperatorB r ρ x y s = P.kktOperatorA x y s (P.sbalDiagW r ρ x y s) ∧
    P.sbalOperatorRhs r ρ x y s = P.kktOperatorRhs x y s (P.sbalDiagW r ρ x y s) := by
  have hpsi : ∀ i : Fin m, P.sbalPsi r ρ x y s i = 0 := fun i ↦ by
    have h1 : P.sbalPsi r ρ x y s = 0 := by
      rw [← P.sbalMapC_snd, hC, WithLp.ofLp_zero, Prod.snd_zero]
    rw [h1]; rfl
  have hκ : (WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ) = s := by
    ext i
    have hsub := P.sbalZ_add_lowerIneq_eq_sub r ρ x y s i
    have hps := hpsi i
    rw [P.sbalPsi_apply] at hps
    have hκi : P.sbalKappa r ρ x y s i = ρ * s i := by linarith
    change P.sbalKappa r ρ x y s i / ρ = s i
    rw [hκi, mul_div_cancel_left₀ _ hρ.ne']
  refine ⟨?_, ?_⟩
  · rw [P.sbalOperatorB_def, P.kktOperatorA_def]; dsimp only; rw [hκ]
  · rw [P.sbalOperatorRhs_def, P.kktOperatorRhs_def]; dsimp only; rw [hκ]

theorem kktOps_sub_uniform_le (P : BilevelProblem d l m p q)
    {x xBar : EuclideanSpace ℝ (Fin d)} {y yBar : EuclideanSpace ℝ (Fin l)}
    {s uBar : EuclideanSpace ℝ (Fin m)}
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) {wTilde : Fin m → ℝ}
    (hw : ∀ i : Fin m, wTilde i ∈ Set.Icc (0 : ℝ) 1) :
    let WT := diagEuclideanCLM wTilde
    ‖P.kktOperatorA x y s W - P.kktOperatorA xBar yBar uBar WT‖ ≤
      (‖fderiv ℝ (P.lowerIneq x) y‖ + 1) * ‖W - WT‖ +
      ‖P.lowerLagrangianHessianYY x y s - P.lowerLagrangianHessianYY xBar yBar uBar‖ +
      2 * ‖fderiv ℝ (P.lowerIneq x) y - fderiv ℝ (P.lowerIneq xBar) yBar‖ ∧
    ‖P.kktOperatorRhs x y s W - P.kktOperatorRhs xBar yBar uBar WT‖ ≤
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x‖ * ‖W - WT‖ +
      ‖P.lowerLagrangianHessianXY x y s - P.lowerLagrangianHessianXY xBar yBar uBar‖ +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x -
        fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ := by
  intro WT
  have hWT_id : ‖WT - ContinuousLinearMap.id ℝ (Euc m)‖ ≤ 1 := by
    have heq : WT - ContinuousLinearMap.id ℝ (Euc m) =
        diagEuclideanCLM (fun i ↦ wTilde i - 1) := by
      ext v i; simp [WT, diagEuclideanCLM_apply]; ring
    rw [heq]
    exact norm_diagEuclideanCLM_le zero_le_one fun i ↦ abs_le.mpr
      ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩
  have hA1 : P.kktOperatorA x y s W - P.kktOperatorA x y s WT =
      blockCLM (0 : Euc l →L[ℝ] Euc l) (0 : Euc m →L[ℝ] Euc l)
        ((W - WT).comp (fderiv ℝ (P.lowerIneq x) y)) (W - WT) := by
    ext v : 1
    apply lpInj
    · simp only [WithLp.ofLp_sub, Prod.fst_sub, sub_apply, P.kktOperatorA_apply,
        WithLp.ofLp_toLp, blockCLM_apply, zero_apply, zero_add, sub_self]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_apply, P.kktOperatorA_apply,
        WithLp.ofLp_toLp, blockCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      abel
  have hA2 : P.kktOperatorA x y s WT - P.kktOperatorA xBar yBar uBar WT =
      blockCLM
        (P.lowerLagrangianHessianYY x y s - P.lowerLagrangianHessianYY xBar yBar uBar)
        (fderiv ℝ (P.lowerIneq x) y - fderiv ℝ (P.lowerIneq xBar) yBar).adjoint
        ((WT - ContinuousLinearMap.id ℝ (Euc m)).comp
          (fderiv ℝ (P.lowerIneq x) y - fderiv ℝ (P.lowerIneq xBar) yBar))
        (0 : Euc m →L[ℝ] Euc m) := by
    ext v : 1
    apply lpInj
    · simp only [WithLp.ofLp_sub, Prod.fst_sub, sub_apply, P.kktOperatorA_apply,
        WithLp.ofLp_toLp, blockCLM_apply, map_sub]
      abel
    · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_apply, P.kktOperatorA_apply,
        WithLp.ofLp_toLp, blockCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, zero_apply, add_zero, map_sub]
      abel
  have hR1 : P.kktOperatorRhs x y s W - P.kktOperatorRhs x y s WT =
      colCLM (0 : Euc d →L[ℝ] Euc l) ((W - WT).comp (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x)) := by
    ext dx : 1
    apply lpInj
    · simp only [WithLp.ofLp_sub, Prod.fst_sub, sub_apply, P.kktOperatorRhs_apply,
        WithLp.ofLp_toLp, colCLM_apply, zero_apply, sub_self]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_apply, P.kktOperatorRhs_apply,
        WithLp.ofLp_toLp, colCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      abel
  have hR2 : P.kktOperatorRhs x y s WT - P.kktOperatorRhs xBar yBar uBar WT =
      colCLM
        (P.lowerLagrangianHessianXY x y s - P.lowerLagrangianHessianXY xBar yBar uBar)
        ((WT - ContinuousLinearMap.id ℝ (Euc m)).comp
          (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x -
            fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)) := by
    ext dx : 1
    apply lpInj
    · simp only [WithLp.ofLp_sub, Prod.fst_sub, sub_apply, P.kktOperatorRhs_apply,
        WithLp.ofLp_toLp, colCLM_apply]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_apply, P.kktOperatorRhs_apply,
        WithLp.ofLp_toLp, colCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub]
  refine ⟨?_, ?_⟩
  · have htri : P.kktOperatorA x y s W - P.kktOperatorA xBar yBar uBar WT =
        (P.kktOperatorA x y s W - P.kktOperatorA x y s WT) +
        (P.kktOperatorA x y s WT - P.kktOperatorA xBar yBar uBar WT) := by abel
    have hb1 : ‖P.kktOperatorA x y s W - P.kktOperatorA x y s WT‖ ≤
        (‖fderiv ℝ (P.lowerIneq x) y‖ + 1) * ‖W - WT‖ := by
      rw [hA1]; refine (norm_blockCLM_le _ _ _ _).trans ?_
      simp only [norm_zero, zero_add]
      calc ‖(W - WT).comp (fderiv ℝ (P.lowerIneq x) y)‖ + ‖W - WT‖
          ≤ ‖W - WT‖ * ‖fderiv ℝ (P.lowerIneq x) y‖ + ‖W - WT‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
        _ = (‖fderiv ℝ (P.lowerIneq x) y‖ + 1) * ‖W - WT‖ := by ring
    have hb2 : ‖P.kktOperatorA x y s WT - P.kktOperatorA xBar yBar uBar WT‖ ≤
        ‖P.lowerLagrangianHessianYY x y s - P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq x) y - fderiv ℝ (P.lowerIneq xBar) yBar‖ := by
      rw [hA2]; refine (norm_blockCLM_le _ _ _ _).trans ?_
      rw [norm_zero, add_zero, ContinuousLinearMap.adjoint.norm_map]
      have hc := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hWT_id
          (norm_nonneg (fderiv ℝ (P.lowerIneq x) y - fderiv ℝ (P.lowerIneq xBar) yBar)))
      linarith
    rw [htri]; exact (norm_add_le _ _).trans (by linarith)
  · have htri : P.kktOperatorRhs x y s W - P.kktOperatorRhs xBar yBar uBar WT =
        (P.kktOperatorRhs x y s W - P.kktOperatorRhs x y s WT) +
        (P.kktOperatorRhs x y s WT - P.kktOperatorRhs xBar yBar uBar WT) := by abel
    have hb1 : ‖P.kktOperatorRhs x y s W - P.kktOperatorRhs x y s WT‖ ≤
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x‖ * ‖W - WT‖ := by
      rw [hR1]; refine (norm_colCLM_le _ _).trans ?_
      rw [norm_zero, zero_add]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)
    have hb2 : ‖P.kktOperatorRhs x y s WT - P.kktOperatorRhs xBar yBar uBar WT‖ ≤
        ‖P.lowerLagrangianHessianXY x y s - P.lowerLagrangianHessianXY xBar yBar uBar‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x -
          fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ := by
      rw [hR2]; refine (norm_colCLM_le _ _).trans (add_le_add le_rfl ?_)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right hWT_id
          (norm_nonneg (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x -
            fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar))).trans_eq (one_mul _))
    rw [htri]; exact (norm_add_le _ _).trans (by linarith)

/-! ### Diagonal Weight Approximation on Non-Biactive and Biactive Indices -/

theorem exists_sbalWeight_approx (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} (hkkt : P.IsLowerKKT xBar yBar uBar)
    {ηw : ℝ} (hηw : 0 < ηw) :
    ∃ δw > (0 : ℝ), ∀ {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
      {y : EuclideanSpace ℝ (Fin l)} {s : EuclideanSpace ℝ (Fin m)},
      0 < r → 0 < ρ → P.sbalMapC r ρ x y s = 0 →
      ‖P.lowerIneq x y - P.lowerIneq xBar yBar‖ < δw → ‖s - uBar‖ < δw →
      ∃ wTilde : Fin m → ℝ,
        (∀ i : Fin m, wTilde i ∈ Set.Icc (0 : ℝ) 1) ∧
        diagEuclideanCLM wTilde ∈
          clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) ∧
        (∀ i : Fin m, i ∉ P.biactiveSet xBar yBar uBar →
          |P.sbalWeight r ρ x y s i - wTilde i| ≤ ηw) ∧
        (∀ i : Fin m, i ∈ P.biactiveSet xBar yBar uBar →
          wTilde i = P.sbalWeight r ρ x y s i) := by
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  let τ : Fin m → ℝ := fun i ↦
    if 0 < uBar i then uBar i / 2
    else if P.lowerIneq xBar yBar i < 0 then -P.lowerIneq xBar yBar i / 2
    else 1
  have hτ_pos : ∀ i : Fin m, 0 < τ i := fun i ↦ by
    dsimp [τ]; split_ifs with h1 h2 <;> [exact half_pos h1; exact half_pos (by linarith);
      exact zero_lt_one]
  obtain ⟨δw, hδw, hδw_le⟩ :=
    exists_pos_le_fin fun i ↦ lt_min (hτ_pos i) (mul_pos (hτ_pos i) hηw)
  refine ⟨δw, hδw, fun {r ρ x y s} hr hρ hC hg_close hs_close ↦ ?_⟩
  let wTilde : Fin m → ℝ := fun i ↦
    if 0 < uBar i then 0
    else if P.lowerIneq xBar yBar i < 0 then 1
    else P.sbalWeight r ρ x y s i
  have hwT_icc : ∀ i : Fin m, wTilde i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp [wTilde]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact P.sbalWeight_mem_Icc hr hρ x y s i
  have hwT_cj : diagEuclideanCLM wTilde ∈
      clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) := by
    refine mem_clarkeJacobian_negOrthantProj_iff.mpr ⟨wTilde, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun i _ ↦ hwT_icc i⟩
    · have hui : 0 < uBar i := by
        have hgi := hg_le i; change 0 < uBar i + P.lowerIneq xBar yBar i at hi; linarith
      simp [wTilde, hui]
    · have hgi : P.lowerIneq xBar yBar i < 0 := by
        have hui := hu_nn i; change uBar i + P.lowerIneq xBar yBar i < 0 at hi; linarith
      have hui0 : ¬ 0 < uBar i := by
        have hc := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
        linarith
      simp [wTilde, hui0, hgi]
  refine ⟨wTilde, hwT_icc, hwT_cj, fun i hnbi ↦ ?_, fun i hbi ↦ ?_⟩
  · obtain ⟨hden_pos, hw_eq⟩ := P.sbalWeight_eq_neg_div_of_mapC_eq_zero hr hρ hC i
    have hsol := (P.sbalMapC_eq_zero_iff hr.le hρ x y s).mp hC
    have hg_neg : 0 ≤ -P.lowerIneq x y i := neg_nonneg.mpr (hsol.2 i).1
    have hs_nn : 0 ≤ s i := (hsol.2 i).2.1
    have hg_i : |P.lowerIneq x y i - P.lowerIneq xBar yBar i| < δw :=
      (show |P.lowerIneq x y i - P.lowerIneq xBar yBar i| ≤
          ‖P.lowerIneq x y - P.lowerIneq xBar yBar‖ by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (P.lowerIneq x y - P.lowerIneq xBar yBar) i).trans_lt hg_close
    have hs_i : |s i - uBar i| < δw :=
      (show |s i - uBar i| ≤ ‖s - uBar‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s - uBar) i).trans_lt hs_close
    have hδi := hδw_le i
    by_cases hui : 0 < uBar i
    · have hτi : τ i = uBar i / 2 := by simp [τ, hui]
      have hgi_bar : P.lowerIneq xBar yBar i = 0 := (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'
      have hs_lb : τ i < s i := by linarith [(abs_lt.mp hs_i).1, hδi.trans (min_le_left _ _)]
      have hg_ub : -P.lowerIneq x y i < τ i * ηw := by
        rw [hgi_bar, sub_zero] at hg_i
        linarith [(abs_lt.mp hg_i).1, hδi.trans (min_le_right _ _)]
      have hw_nn : 0 ≤ P.sbalWeight r ρ x y s i := (P.sbalWeight_mem_Icc hr hρ x y s i).1
      have hw_le : P.sbalWeight r ρ x y s i ≤ ηw := by
        rw [hw_eq, div_le_iff₀ hden_pos]
        calc -P.lowerIneq x y i ≤ τ i * ηw := hg_ub.le
          _ ≤ s i * ηw := mul_le_mul_of_nonneg_right hs_lb.le hηw.le
          _ ≤ (s i - P.lowerIneq x y i) * ηw :=
              mul_le_mul_of_nonneg_right (by linarith) hηw.le
          _ = ηw * (s i - P.lowerIneq x y i) := mul_comm _ _
      simpa [wTilde, hui, abs_of_nonneg hw_nn] using hw_le
    · have hgi_lt : P.lowerIneq xBar yBar i < 0 := by
        by_contra hnot
        have hge : 0 ≤ P.lowerIneq xBar yBar i := not_lt.mp hnot
        exact hnbi ((P.mem_biactiveSet_iff).mpr ⟨le_antisymm (hg_le i) hge,
          le_antisymm (not_lt.mp hui) (hu_nn i)⟩)
      have hτi : τ i = -P.lowerIneq xBar yBar i / 2 := by simp [τ, hui, hgi_lt]
      have hui_bar : uBar i = 0 := (mul_eq_zero.mp (hcompl i)).resolve_right hgi_lt.ne
      have hg_lb : τ i < -P.lowerIneq x y i := by
        linarith [(abs_lt.mp hg_i).2, hδi.trans (min_le_left _ _)]
      have hs_ub : s i < τ i * ηw := by
        rw [hui_bar, sub_zero] at hs_i
        linarith [(abs_lt.mp hs_i).2, hδi.trans (min_le_right _ _)]
      have hw_icc := P.sbalWeight_mem_Icc hr hρ x y s i
      have h1_sub : 1 - P.sbalWeight r ρ x y s i = s i / (s i - P.lowerIneq x y i) := by
        rw [hw_eq, one_sub_div hden_pos.ne']; ring
      have hw_le : 1 - P.sbalWeight r ρ x y s i ≤ ηw := by
        rw [h1_sub, div_le_iff₀ hden_pos]
        calc s i ≤ τ i * ηw := hs_ub.le
          _ ≤ (-P.lowerIneq x y i) * ηw := mul_le_mul_of_nonneg_right hg_lb.le hηw.le
          _ ≤ (s i - P.lowerIneq x y i) * ηw :=
              mul_le_mul_of_nonneg_right (by linarith) hηw.le
          _ = ηw * (s i - P.lowerIneq x y i) := mul_comm _ _
      rw [show wTilde i = 1 by simp [wTilde, hui, hgi_lt], abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hw_icc.2)]
      exact hw_le
  · rw [P.mem_biactiveSet_iff] at hbi
    simp [wTilde, hbi.1, hbi.2]

theorem exists_bouligand_wB_approx (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} (hkkt : P.IsLowerKKT xBar yBar uBar)
    {r ρ ρMax ηw : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ_ub : ρ ≤ ρMax) (hηw : 0 < ηw)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} {wTilde : Fin m → ℝ}
    (hwT_icc : ∀ i : Fin m, wTilde i ∈ Set.Icc (0 : ℝ) 1)
    (hwT_cj : diagEuclideanCLM wTilde ∈
      clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar))
    (hwT_nbi : ∀ i : Fin m, i ∉ P.biactiveSet xBar yBar uBar →
      |P.sbalWeight r ρ x y s i - wTilde i| ≤ ηw)
    (hlittleO : ∀ i ∈ P.biactiveSet xBar yBar uBar,
      r ≤ (ηw / (2 * max 1 (ρMax ^ 2))) * (P.lowerIneq x y i + ρ * s i) ^ 2) :
    ∃ wB : Fin m → ℝ,
      (∀ i : Fin m, wB i ∈ Set.Icc (0 : ℝ) 1) ∧
      diagEuclideanCLM wB ∈
        bouligandJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) ∧
      ‖P.sbalDiagW r ρ x y s - diagEuclideanCLM wB‖ ≤ ηw := by
  classical
  let c₀ : ℝ := ηw / (2 * max 1 (ρMax ^ 2))
  have hc₀ : 0 ≤ c₀ := by positivity
  let wB : Fin m → ℝ := fun i ↦
    if i ∈ P.biactiveSet xBar yBar uBar then
      if P.sbalWeight r ρ x y s i ≤ 1 / 2 then 0 else 1
    else wTilde i
  have hwB_icc : ∀ i : Fin m, wB i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [wB]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hwT_icc i
  have hwB_diff : ∀ i : Fin m, |P.sbalWeight r ρ x y s i - wB i| ≤ ηw := fun i ↦ by
    by_cases hbi : i ∈ P.biactiveSet xBar yBar uBar
    · have hw_icc := P.sbalWeight_mem_Icc hr hρ x y s i
      let wi := P.sbalWeight r ρ x y s i
      have hprod : wi * (1 - wi) ≤ ηw / 2 := by
        let zi := P.sbalZ r ρ x y s i
        let κi := P.sbalKappa r ρ x y s i
        have hzi := P.sbalZ_pos hr hρ x y s i
        have hκi := P.sbalKappa_pos hr hρ x y s i
        have hden : 0 < zi + κi / ρ := by positivity
        have h1mw : 1 - wi = (κi / ρ) / (zi + κi / ρ) := by
          dsimp [wi]; rw [P.sbalWeight_def, one_sub_div hden.ne', add_sub_cancel_left]
        have hwi_eq : wi * (1 - wi) = r / (zi + κi / ρ) ^ 2 := by
          have hzκ : zi * (κi / ρ) = r := by
            have hz := P.sbalZ_mul_sbalKappa hr.le hρ x y s i
            dsimp [zi, κi]; rw [mul_div_assoc', div_eq_iff hρ.ne']; linarith
          change wi * (1 - wi) = r / (zi + κi / ρ) ^ 2
          rw [h1mw]; dsimp [wi]; rw [P.sbalWeight_def, div_mul_div_comm, hzκ, ← sq]
        let ti := ρ * s i + P.lowerIneq x y i
        have hzk_sum : ti ^ 2 ≤ (zi + κi) ^ 2 := by
          have hs := P.sbalZ_add_sbalKappa_apply r ρ x y s i
          have hsq : (zi + κi) ^ 2 = (ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ := by
            change (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i) ^ 2 = _
            rw [hs, Real.sq_sqrt (by positivity)]
          have hrρ : 0 ≤ 4 * r * ρ := by positivity
          dsimp [ti]; linarith
        have hscale : (zi + κi) ^ 2 ≤ max 1 (ρ ^ 2) * (zi + κi / ρ) ^ 2 := by
          have h1 : zi + κi ≤ max 1 ρ * (zi + κi / ρ) := by
            have hκ_le : κi ≤ max 1 ρ * (κi / ρ) := by
              calc κi = ρ * (κi / ρ) := by field_simp [hρ.ne']
                _ ≤ max 1 ρ * (κi / ρ) := mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (div_nonneg hκi.le hρ.le)
            calc zi + κi ≤ max 1 ρ * zi + max 1 ρ * (κi / ρ) :=
                  add_le_add (le_mul_of_one_le_left hzi.le (le_max_left _ _)) hκ_le
              _ = max 1 ρ * (zi + κi / ρ) := by ring
          have hmax_sq : (max (1 : ℝ) ρ) ^ 2 = max 1 (ρ ^ 2) := by
            rcases le_total 1 ρ with h | h
            · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
            · rw [max_eq_left h, max_eq_left (pow_le_one₀ hρ.le h), one_pow]
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [mul_pow, hmax_sq])
        have hr_le := hlittleO i hbi
        have hti_eq : (P.lowerIneq x y i + ρ * s i) ^ 2 = ti ^ 2 := by dsimp [ti]; ring
        rw [hti_eq] at hr_le
        have hmax_le : max 1 (ρ ^ 2) ≤ max 1 (ρMax ^ 2) :=
          max_le_max le_rfl (pow_le_pow_left₀ hρ.le hρ_ub 2)
        have hdenom_pos : 0 < max 1 (ρMax ^ 2) := by positivity
        calc wi * (1 - wi) = r / (zi + κi / ρ) ^ 2 := hwi_eq
          _ ≤ (c₀ * ti ^ 2) / (zi + κi / ρ) ^ 2 := div_le_div_of_nonneg_right hr_le (sq_nonneg _)
          _ ≤ (c₀ * (max 1 (ρ ^ 2) * (zi + κi / ρ) ^ 2)) / (zi + κi / ρ) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hzk_sum.trans hscale) hc₀) (sq_nonneg _)
          _ = c₀ * max 1 (ρ ^ 2) := by
              rw [← mul_assoc, mul_div_cancel_right₀ _ (sq_pos_of_pos hden).ne']
          _ ≤ c₀ * max 1 (ρMax ^ 2) := mul_le_mul_of_nonneg_left hmax_le hc₀
          _ = ηw / 2 := by dsimp [c₀]; field_simp [hdenom_pos.ne']
      by_cases hw_le : wi ≤ 1 / 2
      · have hwB_0 : wB i = 0 := by dsimp only [wB]; split_ifs; rfl
        rw [hwB_0, sub_zero, abs_of_nonneg hw_icc.1]
        have hhalf : (1 / 2 : ℝ) * wi ≤ wi * (1 - wi) := by nlinarith [hw_icc.1]
        linarith
      · have hwB_1 : wB i = 1 := by dsimp only [wB]; split_ifs; rfl
        rw [hwB_1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw_icc.2)]
        have hhalf : (1 / 2 : ℝ) * (1 - wi) ≤ wi * (1 - wi) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hw_icc.2)
        linarith
    · have hwB_nbi : wB i = wTilde i := by dsimp only [wB]; split_ifs; rfl
      rw [hwB_nbi]; exact hwT_nbi i hbi
  have hwB_bj : diagEuclideanCLM wB ∈
      bouligandJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) := by
    rcases mem_clarkeJacobian_negOrthantProj_iff.mp hwT_cj with ⟨w₀, hW₀, hw₀_pos, hw₀_neg, _⟩
    have hwT_eq_w₀ : wTilde = w₀ := funext fun i ↦ by
      have h1 := congr_arg (fun T : Euc m →L[ℝ] Euc m ↦ T (EuclideanSpace.single i (1 : ℝ)) i) hW₀
      simpa [diagEuclideanCLM_apply] using h1
    rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
    refine mem_bouligandJacobian_negOrthantProj_iff.mpr ⟨wB, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hui : 0 < uBar i := by
        have := hg_le i; change 0 < uBar i + P.lowerIneq xBar yBar i at hi; linarith
      have hnbi : i ∉ P.biactiveSet xBar yBar uBar := fun h ↦ hui.ne' (P.mem_biactiveSet_iff.mp h).2
      have hwB_nbi : wB i = wTilde i := by dsimp only [wB]; split_ifs; rfl
      rw [hwB_nbi, hwT_eq_w₀]; exact hw₀_pos i hi
    · have hgi : P.lowerIneq xBar yBar i < 0 := by
        have := hu_nn i; change uBar i + P.lowerIneq xBar yBar i < 0 at hi; linarith
      have hnbi : i ∉ P.biactiveSet xBar yBar uBar :=
        fun h ↦ hgi.ne (P.mem_biactiveSet_iff.mp h).1
      have hwB_nbi : wB i = wTilde i := by dsimp only [wB]; split_ifs; rfl
      rw [hwB_nbi, hwT_eq_w₀]; exact hw₀_neg i hi
    · have hbi : i ∈ P.biactiveSet xBar yBar uBar := by
        change uBar i + P.lowerIneq xBar yBar i = 0 at hi
        rcases mul_eq_zero.mp (hcompl i) with hu0 | hg0
        · exact P.mem_biactiveSet_iff.mpr ⟨by linarith, hu0⟩
        · exact P.mem_biactiveSet_iff.mpr ⟨hg0, by linarith⟩
      dsimp only [wB]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hW_diff : ‖P.sbalDiagW r ρ x y s - diagEuclideanCLM wB‖ ≤ ηw := by
    rw [P.sbalDiagW_def, show diagEuclideanCLM (P.sbalWeight r ρ x y s) - diagEuclideanCLM wB =
        diagEuclideanCLM (fun i ↦ P.sbalWeight r ρ x y s i - wB i) by
      ext v i; simp [diagEuclideanCLM_apply]; ring]
    exact norm_diagEuclideanCLM_le hηw.le hwB_diff
  exact ⟨wB, hwB_icc, hwB_bj, hW_diff⟩

end BilevelProblem

end Papers.arxiv_2408_09661
