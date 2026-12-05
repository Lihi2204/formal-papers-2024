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
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Implicit KKT Sensitivity Analysis and Clarke Solution Mapping

Local existence, uniqueness, Lipschitz continuity, persistence of strong regularity, and
Bouligand/Clarke generalized Jacobian inclusions for the lower-level KKT solution mapping
$(y(x), u(x))$ near a strongly regular KKT point $(\bar{x}, \bar{y}, \bar{u})$ (Lemma 2.1),
together with a genuine counterexample to the unconvexified Clarke inclusion.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.exists_local_kkt_solution_mapping`: Lemma 2.1.
- `Papers.arxiv_2408_09661.exists_counterexample_lemma_2_1_clarke_not_subset`: genuine
  strictly convex counterexample to $\partial_C(y(x), u(x))^T \subseteq M(x)$ without outer
  convex hull.

## Source correspondence

- `arXiv:2408.09661v1`, Section 2.1 (`\label{strongregular}`,
  lines 495-650).

## Formalization Notes

- In `arXiv:2408.09661v1`, Section 2.1, Lemma 2.1 (`\label{implicit-sub}`, lines 624-634),
  $\partial_C (y(x), u(x))^T \subseteq M(x)$ omits the outer convex hull; we prove the sharp
  inclusions into $\mathrm{co}\, M^B(x)$ and $\mathrm{co}\, M(x)$ and exhibit a genuine smooth
  strictly convex counterexample at $(\bar{x}, \bar{y}, \bar{u}) = (0, 0, 0)$.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open ContinuousLinearMap (compL adjoint smulRight)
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
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]

private lemma subseqInv {X : Type*} [PseudoMetricSpace X] {f : ℕ → X} {a : X}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hf : ∀ k, dist (f k) a < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k ↦ f (φ k)) atTop (𝓝 a) :=
  Metric.tendsto_nhds.mpr fun _ hε ↦ (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    hφ.tendsto_atTop).eventually (gt_mem_nhds hε)).mono fun k hk ↦ (hf (φ k)).trans hk

private noncomputable def diagLin (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Euc m →L[ℝ] Euc m) where
  toFun := diagEuclideanCLM
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [mul_assoc]

private lemma tendstoConstIf {n : ℕ} {f : ℕ → Euc n} {a : Euc n} {w : ℕ → Fin n → ℝ}
    {w₀ : Fin n → ℝ} (hf : Tendsto f atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 w₀)) (i : Fin n)
    {c : ℝ} (hev : ∀ᶠ y in 𝓝 (a i), ∀ k, f k i = y → w k i = c) : w₀ i = c :=
  tendsto_nhds_unique (((continuous_apply i).tendsto w₀).comp hw) <| tendsto_const_nhds.congr' <|
    (((ep i).continuous.tendsto a).comp hf |>.eventually hev).mono fun k hk ↦ (hk k rfl).symm

private noncomputable def toCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (h : Function.Bijective T) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective T.toLinearMap h).toContinuousLinearEquiv


namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma activeLeftInv (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l}
    (hlicq : (P.lowerLevelNLP x).HasLICQ y) :
    let F : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq x y i = 0
    ∃ L : Euc l →L[ℝ] (F → ℝ),
      ∀ c : F → ℝ, L (∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y) = c := by
  classical
  intro F
  let A₀ : (F → ℝ) →ₗ[ℝ] Euc l :=
    { toFun := fun c ↦ ∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker A₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    let lam : Fin m → ℝ := fun j ↦ if hj : j ∈ F then c ⟨j, hj⟩ else 0
    have hsum : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y = 0 := by
      have heq : A₀ c = ∑ j ∈ F, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y :=
        Finset.sum_bij (fun (i : F) _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ by simp [lam, i.2])
      rw [← Finset.sum_subset (Finset.subset_univ F) fun j _ hj ↦ by simp [lam, hj], ← heq]
      exact LinearMap.mem_ker.mp hc
    ext i; simpa [lam, i.2] using (P.lowerLevelNLP_hasLICQ_iff x y).mp hlicq lam
      (fun j hj ↦ by simp [lam, F, hj]) hsum i.1
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective A₀ hker
  exact ⟨L₀.toContinuousLinearMap, fun c ↦ LinearMap.congr_fun hL₀ c⟩


private lemma fdToLp {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D → A} {g : D → B} {df : D →L[ℝ] A} {dg : D →L[ℝ] B} {x : D}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun x' ↦ WithLp.toLp 2 (f x', g x')) (colCLM df dg) x :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.hasFDerivAt.comp x (hf.prodMk hg)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

private lemma fdCompToLp {D A B C : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} {f : D → A} {g : D → B} {df : D →L[ℝ] A} {dg : D →L[ℝ] B} {x : D}
    (hΦ : DifferentiableAt ℝ Φ (WithLp.toLp 2 (f x, g x)))
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun x' ↦ Φ (WithLp.toLp 2 (f x', g x')))
      ((fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x)).comp df +
        (fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x)).comp dg) x := by
  have h1 : fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x) =
      (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM (.id ℝ A) 0) :=
    (hΦ.hasFDerivAt.comp (f x)
      (fdToLp (hasFDerivAt_id (f x)) (hasFDerivAt_const (g x) (f x)))).fderiv
  have h2 : fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x) =
      (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM 0 (.id ℝ B)) :=
    (hΦ.hasFDerivAt.comp (g x)
      (fdToLp (hasFDerivAt_const (f x) (g x)) (hasFDerivAt_id (g x)))).fderiv
  have heq : (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM df dg) =
      (fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x)).comp df +
        (fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x)).comp dg := by
    rw [h1, h2]; refine ContinuousLinearMap.ext fun dx ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add]
    exact congr_arg _ (lpInj (by simp) (by simp))
  exact heq ▸ hΦ.hasFDerivAt.comp x (fdToLp hf hg)

private lemma cdSlice {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) ∧
    ContDiff ℝ 1 (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', ab.ofLp.2))) ab.ofLp.1) := by
  let hy := (compL ℝ B (WithLp 2 (A × B)) C).flip (colCLM 0 (.id ℝ B))
  let hx := (compL ℝ A (WithLp 2 (A × B)) C).flip (colCLM (.id ℝ A) 0)
  have h1 : (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) = ⇑hy ∘ fderiv ℝ Φ :=
    funext fun ab ↦ ((hΦ.differentiable (by norm_num) ab).hasFDerivAt.comp ab.ofLp.2
      (fdToLp (hasFDerivAt_const ab.ofLp.1 ab.ofLp.2) (hasFDerivAt_id ab.ofLp.2))).fderiv
  have h2 : (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', ab.ofLp.2))) ab.ofLp.1) = ⇑hx ∘ fderiv ℝ Φ :=
    funext fun ab ↦ ((hΦ.differentiable (by norm_num) ab).hasFDerivAt.comp ab.ofLp.1
      (fdToLp (hasFDerivAt_id ab.ofLp.1) (hasFDerivAt_const ab.ofLp.2 ab.ofLp.1))).fderiv
  exact ⟨h1 ▸ hy.contDiff.comp (hΦ.fderiv_right (m := 1) (by norm_num)),
    h2 ▸ hx.contDiff.comp (hΦ.fderiv_right (m := 1) (by norm_num))⟩

private lemma adjIneqY (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l}
    (hg : DifferentiableAt ℝ (P.lowerIneq x) y) (du : Euc m) :
    (fderiv ℝ (P.lowerIneq x) y).adjoint du =
      ∑ i : Fin m, du i • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (ep i).hasFDerivAt.comp y hg.hasFDerivAt
  rw [real_inner_smul_left, inner_gradient_left]; simp only [RCLike.inner_apply, conj_trivial]
  have hfi := congr_arg (fun T : Euc l →L[ℝ] ℝ ↦ T z) hi.fderiv
  change (fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y) z = ((fderiv ℝ (P.lowerIneq x) y) z) i at hfi
  rw [hfi, mul_comm]

private noncomputable def fstT (d l m : ℕ) : Tot d l m →L[ℝ] Euc d := WithLp.fstL 2 ℝ _ _
private noncomputable def yOfT (d l m : ℕ) : Tot d l m →L[ℝ] Euc l :=
  (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
private noncomputable def uOfT (d l m : ℕ) : Tot d l m →L[ℝ] Euc m :=
  (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
private noncomputable def totXY (d l m : ℕ) : Tot d l m →L[ℝ] WithLp 2 (Euc d × Euc l) :=
  colCLM (fstT d l m) (yOfT d l m)
private noncomputable def embX (d l m : ℕ) : Euc d →L[ℝ] Tot d l m := colCLM (.id ℝ _) 0
private noncomputable def embY (d l m : ℕ) : Euc l →L[ℝ] Tot d l m := colCLM 0 (colCLM (.id ℝ _) 0)
private noncomputable def embU (d l m : ℕ) : Euc m →L[ℝ] Tot d l m := colCLM 0 (colCLM 0 (.id ℝ _))

@[simp] private lemma fstT_apply (z : Tot d l m) : fstT d l m z = z.ofLp.1 := rfl
@[simp] private lemma yOfT_apply (z : Tot d l m) : yOfT d l m z = z.ofLp.2.ofLp.1 := rfl
@[simp] private lemma uOfT_apply (z : Tot d l m) : uOfT d l m z = z.ofLp.2.ofLp.2 := rfl
@[simp] private lemma totXY_apply (z : Tot d l m) :
    totXY d l m z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2.ofLp.1) := by simp [totXY]
@[simp] private lemma embX_apply (v : Euc d) :
    embX d l m v = WithLp.toLp 2 (v, (0 : Sol l m)) := by simp [embX]
@[simp] private lemma embY_apply (v : Euc l) :
    embY d l m v = WithLp.toLp 2 (0, WithLp.toLp 2 (v, 0)) := by simp [embY]
@[simp] private lemma embU_apply (v : Euc m) :
    embU d l m v = WithLp.toLp 2 (0, WithLp.toLp 2 (0, v)) := by simp [embU]

private noncomputable def psi1 (P : BilevelProblem d l m p q) (z : Tot d l m) : Euc l :=
  ∇ (P.lowerObj z.ofLp.1) z.ofLp.2.ofLp.1 +
    ∑ i : Fin m, z.ofLp.2.ofLp.2 i • ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2.ofLp.1

private lemma cdGrads (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) ∧
    ∀ i : Fin m, ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦
      ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) :=
  ⟨(InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (cdSlice (P.hasStandingSmoothness_def ▸ hs).2.2.2.1).1,
   fun i ↦ (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (cdSlice ((ep i).contDiff.comp (P.hasStandingSmoothness_def ▸ hs).2.2.2.2)).1⟩

private lemma diffAtIneqY (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    (x : Euc d) (y : Euc l) : DifferentiableAt ℝ (P.lowerIneq x) y := by
  have h1 : HasFDerivAt (fun xy : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2)
      (fderiv ℝ (fun xy : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2)
        (WithLp.toLp 2 (x, y))) (WithLp.toLp 2 (x, y)) :=
    ((P.hasStandingSmoothness_def ▸ hs).2.2.2.2.differentiable (by norm_num) _).hasFDerivAt
  exact (h1.comp y (fdToLp (hasFDerivAt_const x y) (hasFDerivAt_id y))).differentiableAt

private lemma fdPsi1 (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    (z : Tot d l m) :
    HasFDerivAt P.psi1
      ((P.lowerLagrangianHessianXY z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2).comp (fstT d l m) +
        (P.lowerLagrangianHessianYY z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2).comp (yOfT d l m) +
        (fderiv ℝ (P.lowerIneq z.ofLp.1) z.ofLp.2.ofLp.1).adjoint.comp (uOfT d l m)) z := by
  let x := z.ofLp.1; let y := z.ofLp.2.ofLp.1; let u := z.ofLp.2.ofLp.2
  have hg := P.diffAtIneqY hs x y; rcases P.cdGrads hs with ⟨hgf_cd, hgi_cd⟩
  have hf := fdCompToLp (hgf_cd.differentiable one_ne_zero (WithLp.toLp 2 (x, y)))
    (fstT d l m).hasFDerivAt (yOfT d l m).hasFDerivAt
  have hgi : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun z' : Tot d l m ↦ z'.ofLp.2.ofLp.2 i •
        ∇ (fun y' ↦ P.lowerIneq z'.ofLp.1 y' i) z'.ofLp.2.ofLp.1)
      (u i • ((fderiv ℝ (fun x' ↦ ∇ (fun w ↦ P.lowerIneq x' w i) y) x).comp (fstT d l m) +
          (fderiv ℝ (fun y' ↦ ∇ (fun w ↦ P.lowerIneq x w i) y') y).comp (yOfT d l m)) +
        ((ep i).comp (uOfT d l m)).smulRight (∇ (fun y' ↦ P.lowerIneq x y' i) y)) z := fun i _ ↦
    (((ep i).comp (uOfT d l m)).hasFDerivAt).smul
      (fdCompToLp ((hgi_cd i).differentiable one_ne_zero (WithLp.toLp 2 (x, y)))
        (fstT d l m).hasFDerivAt (yOfT d l m).hasFDerivAt)
  refine (hf.add (HasFDerivAt.fun_sum hgi)).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, P.lowerLagrangianHessianXY_apply,
    P.lowerLagrangianHessianYY_apply, EuclideanSpace.coe_proj, Finset.sum_add_distrib, fstT_apply,
    yOfT_apply, uOfT_apply, smul_add]
  dsimp only [x, y, u]; rw [P.adjIneqY hg]; abel

private lemma cdPsi1 (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 P.psi1 := by
  rcases P.cdGrads hs with ⟨hgf_cd, hgi_cd⟩
  have hxy : (fun z : Tot d l m ↦ WithLp.toLp 2 (z.ofLp.1, z.ofLp.2.ofLp.1)) = ⇑(totXY d l m) :=
    funext fun _ ↦ by simp
  exact (hgf_cd.comp (hxy ▸ (totXY d l m).contDiff)).add (ContDiff.sum (s := Finset.univ)
    (f := fun (i : Fin m) (z : Tot d l m) ↦
      z.ofLp.2.ofLp.2 i • ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2.ofLp.1)
    fun i _ ↦ (((ep i).comp (uOfT d l m)).contDiff).smul
      ((hgi_cd i).comp (hxy ▸ (totXY d l m).contDiff)))

private lemma contHessOps (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    Continuous (fun p : (Euc d × Euc l) × Euc m ↦ P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.kktOperatorA p.1.1.1 p.1.1.2 p.1.2 p.2) ∧
    Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.kktOperatorRhs p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hpsi := (P.cdPsi1 hs).continuous_fderiv one_ne_zero
  let toT3 : (Euc d × Euc l) × Euc m → Tot d l m :=
    fun p ↦ WithLp.toLp 2 (p.1.1, WithLp.toLp 2 (p.1.2, p.2))
  have htoT3 : Continuous toT3 := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hYY : Continuous (fun p : (Euc d × Euc l) × Euc m ↦
      P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2) :=
    (((compL ℝ _ _ _).flip (embY d l m)).continuous.comp (hpsi.comp htoT3)).congr fun p ↦ by
      change (fderiv ℝ P.psi1 (toT3 p)).comp _ = _; rw [(P.fdPsi1 hs (toT3 p)).fderiv]
      exact ContinuousLinearMap.ext fun _ ↦ by simp [toT3]
  have hXY : Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.lowerLagrangianHessianXY p.1.1.1 p.1.1.2 p.1.2) :=
    (((compL ℝ _ _ _).flip (embX d l m)).continuous.comp
      (hpsi.comp (htoT3.comp continuous_fst))).congr fun p ↦ by
        change (fderiv ℝ P.psi1 (toT3 p.1)).comp _ = _; rw [(P.fdPsi1 hs (toT3 p.1)).fderiv]
        exact ContinuousLinearMap.ext fun _ ↦ by simp [toT3]
  let hg2 := (P.hasStandingSmoothness_def ▸ hs).2.2.2.2
  have hxy : Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      WithLp.toLp 2 (p.1.1.1, p.1.1.2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      (continuous_fst.comp continuous_fst)
  have hfgy := (cdSlice hg2).1.continuous.comp hxy; have hfgx := (cdSlice hg2).2.continuous.comp hxy
  let B : (((Euc l →L[ℝ] Euc l) × (Euc m →L[ℝ] Euc l)) ×
      ((Euc l →L[ℝ] Euc m) × (Euc m →L[ℝ] Euc m))) →ₗ[ℝ] (Sol l m →L[ℝ] Sol l m) :=
    { toFun := fun q ↦ blockCLM q.1.1 q.1.2 q.2.1 q.2.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp; abel) (by simp; abel)
      map_smul' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ lpInj (by simp [smul_add]) (by simp [smul_add]) }
  let C : ((Euc d →L[ℝ] Euc l) × (Euc d →L[ℝ] Euc m)) →ₗ[ℝ] (Euc d →L[ℝ] Sol l m) :=
    { toFun := fun q ↦ colCLM q.1 q.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp) (by simp)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp) (by simp) }
  refine ⟨hYY, (B.continuous_of_finiteDimensional.comp
    (((hYY.comp continuous_fst).prodMk (adjoint.continuous.comp hfgy)).prodMk
      ((((compL ℝ (Euc l) (Euc m) (Euc m)).continuous₂).comp₂
        (continuous_snd.sub continuous_const) hfgy).prodMk continuous_snd))).congr
      fun p ↦ (P.kktOperatorA_def p.1.1.1 p.1.1.2 p.1.2 p.2).symm,
    (C.continuous_of_finiteDimensional.comp
      ((hXY.prodMk (((compL ℝ (Euc d) (Euc m) (Euc m)).continuous₂).comp₂
        (continuous_snd.sub continuous_const) hfgx)))).congr
      fun p ↦ (P.kktOperatorRhs_def p.1.1.1 p.1.1.2 p.1.2 p.2).symm⟩


private lemma existsBallHasLICQ (P : BilevelProblem d l m p q) {xBar : Euc d} {yBar : Euc l}
    (hs : P.HasStandingSmoothness) (hlicq : (P.lowerLevelNLP xBar).HasLICQ yBar) :
    ∃ ρ₁ > (0 : ℝ), ∀ (x : Euc d) (y : Euc l),
      x ∈ Metric.ball xBar ρ₁ → y ∈ Metric.ball yBar ρ₁ → (P.lowerLevelNLP x).HasLICQ y := by
  by_contra hno; push Not at hno
  choose xs ys hxs hys hnot using fun k : ℕ ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
  have hex : ∀ k : ℕ, ∃ c ∈ Metric.sphere (0 : Fin m → ℝ) 1,
      (∀ i, P.lowerIneq (xs k) (ys k) i ≠ 0 → c i = 0) ∧
      ∑ i : Fin m, c i • ∇ (fun y' ↦ P.lowerIneq (xs k) y' i) (ys k) = 0 := fun k ↦ by
    have hnk := hnot k; rw [P.lowerLevelNLP_hasLICQ_iff] at hnk; push Not at hnk
    rcases hnk with ⟨lam, hsupp, hsum, i₀, hi₀⟩
    have hne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hi₀ (congr_fun h0 i₀)
    exact ⟨‖lam‖⁻¹ • lam, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hne],
      fun i hi ↦ by simp [hsupp i hi], by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hsum, smul_zero]⟩
  choose cs hcs_sph hcs_supp hcs_sum using hex
  obtain ⟨cBar, hcBar_sph, φ, hφ, hc_t⟩ :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).tendsto_subseq hcs_sph
  have hxy_t := ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto
    (xBar, yBar)).comp ((subseqInv hφ fun k ↦ Metric.mem_ball.mp (hxs k)).prodMk_nhds
      (subseqInv hφ fun k ↦ Metric.mem_ball.mp (hys k)))
  have hcBar_supp : ∀ i : Fin m, P.lowerIneq xBar yBar i ≠ 0 → cBar i = 0 := fun i hi ↦ by
    have hgi_t := (((ep i).continuous.comp
      (P.hasStandingSmoothness_def ▸ hs).2.2.2.2.continuous).tendsto
        (WithLp.toLp 2 (xBar, yBar))).comp hxy_t
    refine tendsto_nhds_unique (((continuous_apply i).tendsto cBar).comp hc_t)
      (tendsto_const_nhds.congr' <|
        (hgi_t.eventually_ne hi).mono fun k hk ↦ (hcs_supp (φ k) i hk).symm)
  have hsum_t := tendsto_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).tendsto cBar).comp
    hc_t).smul ((((P.cdGrads hs).2 i).continuous.tendsto _).comp hxy_t)
  have hcBar0 : cBar = 0 := funext <| (P.lowerLevelNLP_hasLICQ_iff xBar yBar).mp hlicq cBar
    hcBar_supp (tendsto_nhds_unique hsum_t (tendsto_const_nhds.congr fun k ↦ (hcs_sum (φ k)).symm))
  simp [hcBar0] at hcBar_sph

private lemma existsBallHasSR (P : BilevelProblem d l m p q)
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m} (hs : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ ρ₂ > (0 : ℝ), ∀ (x : Euc d) (y : Euc l) (u : Euc m), x ∈ Metric.ball xBar ρ₂ →
      WithLp.toLp 2 (y, u) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ρ₂ →
      P.IsLowerKKT x y u → P.HasLowerStrongRegularity x y u := by
  rcases P.hasLowerStrongRegularity_iff.mp hsr with ⟨hlicqBar, hssoscBar⟩
  obtain ⟨ρ₁, hρ₁, hlicq_ball⟩ := P.existsBallHasLICQ hs hlicqBar
  by_contra hno; push Not at hno
  choose xs ys us hxs hyus hkkt_s hnot using fun k : ℕ ↦
    hno (min (ρ₁ / 2) (1 / ((k : ℝ) + 1))) (lt_min (half_pos hρ₁) (by positivity))
  have hlicq_k : ∀ k, (P.lowerLevelNLP (xs k)).HasLICQ (ys k) := fun k ↦ hlicq_ball (xs k) (ys k)
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hρ₁.le)) (hxs k))
    (Metric.mem_ball.mpr <| ((WithLp.norm_fst_le (x := WithLp.toLp 2 (ys k, us k) -
      WithLp.toLp 2 (yBar, uBar))).trans_lt (hyus k)).trans_le
        ((min_le_left _ _).trans (half_le_self hρ₁.le)))
  have hex : ∀ k : ℕ, ∃ v ∈ Metric.sphere (0 : Euc l) 1,
      (∀ i, 0 < us k i → inner ℝ (∇ (fun y' ↦ P.lowerIneq (xs k) y' i) (ys k)) v = 0) ∧
      inner ℝ (P.lowerLagrangianHessianYY (xs k) (ys k) (us k) v) v ≤ 0 := fun k ↦ by
    have hnk := hnot k; rw [P.hasLowerStrongRegularity_iff] at hnk; push Not at hnk
    obtain ⟨dy, hdy_aff, hdy_ne, hle⟩ := hnk (hlicq_k k)
    rw [P.affineSpan_criticalCone_eq (hkkt_s k) (hlicq_k k)] at hdy_aff
    refine ⟨‖dy‖⁻¹ • dy, ?_, fun i hi ↦ by rw [real_inner_smul_right, hdy_aff i hi, mul_zero], ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdy_ne)]
    · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
  choose vs hvs_sph hvs_orth hvs_le using hex
  obtain ⟨vBar, hvBar_sph, φ, hφ, hv_t⟩ := (isCompact_sphere (0 : Euc l) 1).tendsto_subseq hvs_sph
  have hx_t := subseqInv hφ fun k ↦ (Metric.mem_ball.mp (hxs k)).trans_le (min_le_right _ _)
  have hyu_t := subseqInv hφ (f := fun k ↦ WithLp.toLp 2 (ys k, us k))
    fun k ↦ (Metric.mem_ball.mp (hyus k)).trans_le (min_le_right _ _)
  have hy_t := ((WithLp.fstL 2 ℝ _ _).continuous.tendsto (WithLp.toLp 2 (yBar, uBar))).comp hyu_t
  have hu_t := ((WithLp.sndL 2 ℝ _ _).continuous.tendsto (WithLp.toLp 2 (yBar, uBar))).comp hyu_t
  have hxy_t := ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto
    (xBar, yBar)).comp (hx_t.prodMk_nhds hy_t)
  have hvBar_aff : vBar ∈ (affineSpan ℝ (P.criticalCone xBar yBar) : Set _) := by
    rw [P.affineSpan_criticalCone_eq hkkt hlicqBar]; intro i hui
    exact tendsto_nhds_unique (Filter.Tendsto.inner (E := Euc l) (𝕜 := ℝ)
      ((((P.cdGrads hs).2 i).continuous.tendsto _).comp hxy_t) hv_t)
      (tendsto_const_nhds.congr' <|
        (((ep i).continuous.tendsto uBar).comp hu_t |>.eventually (lt_mem_nhds hui)).mono
          fun k hk ↦ (hvs_orth (φ k) i hk).symm)
  have hH_t := Filter.Tendsto.inner (E := Euc l) (𝕜 := ℝ)
    (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc l) (F := Euc l)).continuous.tendsto
      (_, _)).comp ((((P.contHessOps hs).1.tendsto ((xBar, yBar), uBar)).comp
        ((hx_t.prodMk_nhds hy_t).prodMk_nhds hu_t)).prodMk_nhds hv_t)) hv_t
  linarith [le_of_tendsto hH_t (Eventually.of_forall fun k ↦ hvs_le (φ k)),
    hssoscBar vBar hvBar_aff (fun h0 ↦ by simp [h0] at hvBar_sph)]

private noncomputable def vTot (P : BilevelProblem d l m p q) (z : Tot d l m) : Euc m :=
  z.ofLp.2.ofLp.2 + P.lowerIneq z.ofLp.1 z.ofLp.2.ofLp.1

private noncomputable def kktSm (P : BilevelProblem d l m p q) (z : Tot d l m) : Tot d l m :=
  WithLp.toLp 2 (z.ofLp.1, WithLp.toLp 2 (P.psi1 z, -P.lowerIneq z.ofLp.1 z.ofLp.2.ofLp.1))

private noncomputable def kktMap (P : BilevelProblem d l m p q) (z : Tot d l m) : Tot d l m :=
  embU d l m (negOrthantProj m (P.vTot z)) + P.kktSm z

private lemma kktMapSndZero (P : BilevelProblem d l m p q) (z : Tot d l m) :
    P.kktMap z = WithLp.toLp 2 (z.ofLp.1, 0) ↔
      P.IsLowerKKT z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2 := by
  rw [P.isLowerKKT_iff_negOrthantProj]; constructor
  · intro h
    have h1 : P.psi1 z = 0 := by
      simpa [kktMap, kktSm] using congr_arg (fun w : Tot d l m ↦ w.ofLp.2.ofLp.1) h
    have h2 : negOrthantProj m (P.vTot z) + -P.lowerIneq z.ofLp.1 z.ofLp.2.ofLp.1 = 0 := by
      simpa [kktMap, kktSm] using congr_arg (fun w : Tot d l m ↦ w.ofLp.2.ofLp.2) h
    exact ⟨h1, by rwa [sub_eq_add_neg]⟩
  · rintro ⟨h1, h2⟩
    exact lpInj (by simp [kktMap, kktSm])
      (lpInj (by simpa [kktMap, kktSm, psi1] using h1)
        (by simpa [kktMap, kktSm, vTot, ← sub_eq_add_neg] using h2))

private lemma cdVTotKktSm (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 P.vTot ∧ ContDiff ℝ 1 P.kktSm := by
  have hxy : (fun z : Tot d l m ↦ WithLp.toLp 2 (z.ofLp.1, z.ofLp.2.ofLp.1)) = ⇑(totXY d l m) :=
    funext fun _ ↦ by simp
  have hg : ContDiff ℝ 1 (fun z : Tot d l m ↦ P.lowerIneq z.ofLp.1 z.ofLp.2.ofLp.1) :=
    ((P.hasStandingSmoothness_def ▸ hs).2.2.2.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (hxy ▸ (totXY d l m).contDiff)
  have hkkt : P.kktSm = fun z ↦ embX d l m (fstT d l m z) + embY d l m (P.psi1 z) +
      embU d l m (-P.lowerIneq z.ofLp.1 z.ofLp.2.ofLp.1) :=
    funext fun z ↦ lpInj (by simp [kktSm]) (lpInj (by simp [kktSm]) (by simp [kktSm]))
  exact ⟨(uOfT d l m).contDiff.add hg, hkkt ▸
    (((embX d l m).comp (fstT d l m)).contDiff.add ((embY d l m).contDiff.comp (P.cdPsi1 hs))).add
      ((embU d l m).contDiff.comp hg.neg)⟩

private lemma cjKktMapSub (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    (z : Tot d l m) {M : Tot d l m →L[ℝ] Tot d l m} (hM : M ∈ clarkeJacobian P.kktMap z) :
    ∃ W ∈ clarkeJacobian (negOrthantProj m) (P.vTot z),
      ∀ dz : Tot d l m, M dz = WithLp.toLp 2 (dz.ofLp.1,
        P.kktOperatorRhs z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2 W dz.ofLp.1 +
          P.kktOperatorA z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2 W dz.ofLp.2) := by
  rcases P.cdVTotKktSm hs with ⟨hv_cd, hsm_cd⟩
  let x := z.ofLp.1; let y := z.ofLp.2.ofLp.1; let u := z.ofLp.2.ofLp.2
  have hg_fd := fdCompToLp (((P.hasStandingSmoothness_def ▸ hs).2.2.2.2).differentiable
    (by norm_num) (WithLp.toLp 2 (x, y))) (fstT d l m).hasFDerivAt (yOfT d l m).hasFDerivAt
  have hv_fd : HasFDerivAt P.vTot ((uOfT d l m) +
      ((fderiv ℝ (fun a' ↦ P.lowerIneq a' y) x).comp (fstT d l m) +
        (fderiv ℝ (P.lowerIneq x) y).comp (yOfT d l m))) z := (uOfT d l m).hasFDerivAt.add hg_fd
  have hsm_fd : HasFDerivAt P.kktSm (colCLM (fstT d l m)
      (colCLM ((P.lowerLagrangianHessianXY x y u).comp (fstT d l m) +
          (P.lowerLagrangianHessianYY x y u).comp (yOfT d l m) +
          (fderiv ℝ (P.lowerIneq x) y).adjoint.comp (uOfT d l m))
        (-((fderiv ℝ (fun a' ↦ P.lowerIneq a' y) x).comp (fstT d l m) +
          (fderiv ℝ (P.lowerIneq x) y).comp (yOfT d l m))))) z :=
    fdToLp (fstT d l m).hasFDerivAt (fdToLp (P.fdPsi1 hs z) hg_fd.neg)
  have hns_lip : LocallyLipschitzAt (fun z' ↦ embU d l m (negOrthantProj m (P.vTot z'))) z :=
    ((embU d l m).lipschitzWith.locallyLipschitzAt _).comp
      (((lipschitzWith_one_negOrthantProj m).locallyLipschitzAt _).comp
        hv_cd.contDiffAt.locallyLipschitzAt)
  change M ∈ clarkeJacobian (fun z' ↦ embU d l m (negOrthantProj m (P.vTot z')) + P.kktSm z')
    z at hM
  rw [hsm_cd.contDiffAt.clarkeJacobian_add_right hns_lip] at hM; rcases hM with ⟨M₁, hM₁, rfl⟩
  change M₁ ∈ clarkeJacobian ((embU d l m) ∘ (negOrthantProj m ∘ P.vTot)) z at hM₁
  rw [(embU d l m).hasStrictFDerivAt.clarkeJacobian_comp
    (((lipschitzWith_one_negOrthantProj m).locallyLipschitzAt _).comp
      hv_cd.contDiffAt.locallyLipschitzAt)] at hM₁
  rcases hM₁ with ⟨B, hB, hM₁_eq⟩
  have hchain := clarkeJacobian_comp_subset hv_cd.contDiffAt.locallyLipschitzAt
    ((lipschitzWith_one_negOrthantProj m).locallyLipschitzAt (P.vTot z)) hB
  let Dv := fderiv ℝ P.vTot z
  let φ : (Euc m →L[ℝ] Euc m) →ₗ[ℝ] (Tot d l m →L[ℝ] Euc m) :=
    { toFun := fun W ↦ W.comp Dv, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hset : {T | ∃ W ∈ clarkeJacobian (negOrthantProj m) (P.vTot z),
      ∃ B' ∈ clarkeJacobian P.vTot z, T = W.comp B'} =
      ⇑φ '' clarkeJacobian (negOrthantProj m) (P.vTot z) := by
    ext T; rw [hv_cd.contDiffAt.clarkeJacobian_eq_singleton]
    exact ⟨fun ⟨W, hW, _, rfl, hT⟩ ↦ ⟨W, hW, hT.symm⟩,
      fun ⟨W, hW, hT⟩ ↦ ⟨W, hW, Dv, rfl, hT.symm⟩⟩
  rw [hset, ((convex_clarkeJacobian (negOrthantProj m) (P.vTot z)).linear_image φ).convexHull_eq]
    at hchain
  rcases hchain with ⟨W, hW, hBW⟩; refine ⟨W, hW, fun dz ↦ ?_⟩
  rw [← hM₁_eq, ← hBW]; change ((embU d l m).comp (W.comp Dv) + fderiv ℝ P.kktSm z) dz = _
  rw [show Dv = fderiv ℝ P.vTot z from rfl, hv_fd.fderiv, hsm_fd.fderiv]
  refine lpInj (by simp [x, y, u]) (lpInj ?_ ?_)
  · simp only [add_apply, ContinuousLinearMap.comp_apply, colCLM_apply, P.kktOperatorRhs_apply,
      P.kktOperatorA_apply, WithLp.ofLp_add, Prod.fst_add, embU_apply, fstT_apply, yOfT_apply,
      uOfT_apply]
    change (0 : Euc l) + (P.lowerLagrangianHessianXY x y u dz.ofLp.1 +
      P.lowerLagrangianHessianYY x y u dz.ofLp.2.ofLp.1 +
      (fderiv ℝ (P.lowerIneq x) y).adjoint dz.ofLp.2.ofLp.2) = _
    abel
  · simp only [add_apply, ContinuousLinearMap.comp_apply, colCLM_apply,
      ContinuousLinearMap.id_apply,
      neg_apply, P.kktOperatorRhs_apply, P.kktOperatorA_apply, sub_apply, WithLp.ofLp_add,
      Prod.snd_add, embU_apply, fstT_apply, yOfT_apply, uOfT_apply, map_add]
    change W dz.ofLp.2.ofLp.2 + (W (fderiv ℝ (fun a' ↦ P.lowerIneq a' y) x dz.ofLp.1) +
        W (fderiv ℝ (P.lowerIneq x) y dz.ofLp.2.ofLp.1)) +
      -(fderiv ℝ (fun a' ↦ P.lowerIneq a' y) x dz.ofLp.1 +
        fderiv ℝ (P.lowerIneq x) y dz.ofLp.2.ofLp.1) = _
    abel

private lemma bjSolSub (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    {xBar : Euc d} {δ₀ : ℝ} {K₀ : ℝ≥0} {ySol : Euc d → Euc l} {uSol : Euc d → Euc m}
    (hlip : LipschitzOnWith K₀ (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) (Metric.ball xBar δ₀))
    (hkkt_on : ∀ x ∈ Metric.ball xBar δ₀, P.IsLowerKKT x (ySol x) (uSol x))
    (hsr_on : ∀ x ∈ Metric.ball xBar δ₀, P.HasLowerStrongRegularity x (ySol x) (uSol x))
    {x : Euc d} (hx : x ∈ Metric.ball xBar δ₀) :
    bouligandJacobian (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) x ⊆
      P.bouligandBoundSet x (ySol x) (uSol x) := by
  classical
  let sol : Euc d → Sol l m := fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')
  let prY := WithLp.fstL 2 ℝ (Euc l) (Euc m); let prU := WithLp.sndL 2 ℝ (Euc l) (Euc m)
  rintro V ⟨xs₀, hxs₀, hdiff₀, hfderiv₀⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs₀.eventually (Metric.isOpen_ball.mem_nhds hx))
  let xs : ℕ → Euc d := fun k ↦ xs₀ (k + N)
  have hxs_b : ∀ k, xs k ∈ Metric.ball xBar δ₀ := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hxs_t : Tendsto xs atTop (𝓝 x) := hxs₀.comp (tendsto_add_atTop_nat N)
  have hdiff : ∀ k, DifferentiableAt ℝ sol (xs k) := fun k ↦ hdiff₀ (k + N)
  let gMap : Euc d → Euc m := fun x' ↦ P.lowerIneq x' (ySol x')
  let vMap : Euc d → Euc m := fun x' ↦ uSol x' + gMap x'
  let wk : ℕ → Fin m → ℝ := fun k i ↦
    if 0 < vMap (xs k) i then 0 else if vMap (xs k) i < 0 then 1 else if vMap x i < 0 then 1 else 0
  have heq_k : ∀ k, P.kktOperatorRhs (xs k) (ySol (xs k)) (uSol (xs k)) (diagEuclideanCLM (wk k)) +
      (P.kktOperatorA (xs k) (ySol (xs k)) (uSol (xs k))
        (diagEuclideanCLM (wk k))).comp (fderiv ℝ sol (xs k)) = 0 := fun k ↦ by
    let xk := xs k; let yk := ySol xk; let uk := uSol xk; let Vk := fderiv ℝ sol xk
    have hy_fd := prY.hasFDerivAt.comp xk (hdiff k).hasFDerivAt
    have hu_fd := prU.hasFDerivAt.comp xk (hdiff k).hasFDerivAt
    have hpsi_ev : (fun x' ↦ P.psi1 (WithLp.toLp 2 (x', sol x'))) =ᶠ[𝓝 xk] 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hxs_b k))
        fun x' hx' ↦ (P.isLowerKKT_iff_negOrthantProj.mp (hkkt_on x' hx')).1
    have hpsi_fd := ((P.fdPsi1 hs (WithLp.toLp 2 (xk, sol xk))).comp xk
      (fdToLp (hasFDerivAt_id xk) (hdiff k).hasFDerivAt)).congr_of_eventuallyEq hpsi_ev.symm
    have hrow1 : ∀ dx, P.lowerLagrangianHessianXY xk yk uk dx +
        P.lowerLagrangianHessianYY xk yk uk (prY (Vk dx)) +
        (fderiv ℝ (P.lowerIneq xk) yk).adjoint (prU (Vk dx)) = 0 := fun dx ↦ by
      simpa [colCLM_apply, yk, uk, prY, prU, Vk, sol] using
        congr_arg (· dx) ((hasFDerivAt_const (0 : Euc l) xk).unique hpsi_fd).symm
    have hg_fd : HasFDerivAt gMap ((fderiv ℝ (fun x' ↦ P.lowerIneq x' yk) xk).comp (.id ℝ _) +
        (fderiv ℝ (P.lowerIneq xk) yk).comp (prY.comp Vk)) xk :=
      fdCompToLp (((P.hasStandingSmoothness_def ▸ hs).2.2.2.2).differentiable
        (by norm_num) (WithLp.toLp 2 (xk, yk))) (hasFDerivAt_id xk) hy_fd
    have hv_fd : HasFDerivAt vMap (prU.comp Vk + fderiv ℝ gMap xk) xk :=
      hg_fd.fderiv ▸ hu_fd.add hg_fd
    have hrow2_i : ∀ i : Fin m, (ep i).comp (fderiv ℝ gMap xk) =
        wk k i • ((ep i).comp (fderiv ℝ vMap xk)) := fun i ↦ by
      have hgi_fd : HasFDerivAt (fun x' ↦ gMap x' i) ((ep i).comp (fderiv ℝ gMap xk)) xk :=
        hg_fd.fderiv ▸ (ep i).hasFDerivAt.comp xk hg_fd
      have hvi_fd : HasFDerivAt (fun x' ↦ vMap x' i) ((ep i).comp (fderiv ℝ vMap xk)) xk :=
        hv_fd.fderiv ▸ (ep i).hasFDerivAt.comp xk hv_fd
      have hui_fd : HasFDerivAt (fun x' ↦ uSol x' i) ((ep i).comp (prU.comp Vk)) xk :=
        (ep i).hasFDerivAt.comp xk hu_fd
      have hmin_on : ∀ x' ∈ Metric.ball xBar δ₀, min (vMap x' i) 0 = gMap x' i := fun x' hx' ↦ by
        have h2 := congr_arg (fun z : Euc m ↦ z i)
          (P.isLowerKKT_iff_negOrthantProj.mp (hkkt_on x' hx')).2
        simp only [PiLp.sub_apply, negOrthantProj_apply, PiLp.add_apply, PiLp.zero_apply] at h2
        exact sub_eq_zero.mp h2
      rcases lt_trichotomy (vMap xk i) 0 with hlt | heq | hgt
      · have hwk1 : wk k i = 1 := by simp [wk, xk, not_lt.mpr hlt.le, hlt]
        have hx_ball : ∀ᶠ x' in 𝓝 xk, x' ∈ Metric.ball xBar δ₀ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hxs_b k)) fun _ h ↦ h
        have hx_lt : ∀ᶠ x' in 𝓝 xk, vMap x' i < 0 :=
          hvi_fd.differentiableAt.continuousAt.eventually (gt_mem_nhds hlt)
        have hev : (fun x' ↦ gMap x' i) =ᶠ[𝓝 xk] fun x' ↦ vMap x' i := by
          filter_upwards [hx_ball, hx_lt] with x' hx' hlt'
          rw [← hmin_on x' hx', min_eq_left hlt'.le]
        rw [hwk1, one_smul, ← hgi_fd.fderiv, ← hvi_fd.fderiv, hev.fderiv_eq]
      · have hnhd := Metric.isOpen_ball.mem_nhds (hxs_b k)
        rcases P.isLowerKKT_iff_gradient.mp (hkkt_on xk (hxs_b k)) with ⟨_, _, hcompl_k, _⟩
        have hgk0 : gMap xk i = 0 := (mul_eq_zero.mp (hcompl_k i)).elim
          (fun h ↦ by change P.lowerIneq xk (ySol xk) i = 0
                      linarith [show uSol xk i + P.lowerIneq xk (ySol xk) i = 0 from heq]) id
        have huk0 : uSol xk i = 0 := by
          have : P.lowerIneq xk (ySol xk) i = 0 := hgk0
          linarith [show uSol xk i + P.lowerIneq xk (ySol xk) i = 0 from heq]
        have hmax : IsLocalMax (fun x' ↦ gMap x' i) xk :=
          Filter.eventually_of_mem hnhd fun x' hx' ↦ by
            change P.lowerIneq x' (ySol x') i ≤ gMap xk i
            rw [hgk0]; exact (P.isLowerKKT_iff_gradient.mp (hkkt_on x' hx')).1 i
        have hmin : IsLocalMin (fun x' ↦ uSol x' i) xk :=
          Filter.eventually_of_mem hnhd fun x' hx' ↦ by
            change uSol xk i ≤ uSol x' i
            rw [huk0]; exact (P.isLowerKKT_iff_gradient.mp (hkkt_on x' hx')).2.1 i
        have hgi0 := hgi_fd.fderiv ▸ hmax.fderiv_eq_zero
        have hui0 := hui_fd.fderiv ▸ hmin.fderiv_eq_zero
        have hvi0 : (ep i).comp (fderiv ℝ vMap xk) = 0 := by
          rw [hv_fd.fderiv, ContinuousLinearMap.comp_add, hui0, hgi0, add_zero]
        rw [hgi0, hvi0, smul_zero]
      · have hwk0 : wk k i = 0 := by simp [wk, xk, hgt]
        have hx_ball : ∀ᶠ x' in 𝓝 xk, x' ∈ Metric.ball xBar δ₀ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hxs_b k)) fun _ h ↦ h
        have hx_gt : ∀ᶠ x' in 𝓝 xk, 0 < vMap x' i :=
          hvi_fd.differentiableAt.continuousAt.eventually (lt_mem_nhds hgt)
        have hev : (fun x' ↦ gMap x' i) =ᶠ[𝓝 xk] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hx_ball, hx_gt] with x' hx' hgt'
          change gMap x' i = 0; rw [← hmin_on x' hx', min_eq_right hgt'.le]
        rw [hwk0, zero_smul, ← hgi_fd.fderiv, hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) xk).fderiv]
    refine ContinuousLinearMap.ext fun dx ↦ lpInj ?_ ?_
    · have hr := hrow1 dx
      simp only [add_apply, ContinuousLinearMap.comp_apply, P.kktOperatorRhs_apply,
        P.kktOperatorA_apply, zero_apply, WithLp.ofLp_add, Prod.fst_add]
      change P.lowerLagrangianHessianXY xk yk uk dx + (P.lowerLagrangianHessianYY xk yk uk
        (prY (Vk dx)) + (fderiv ℝ (P.lowerIneq xk) yk).adjoint (prU (Vk dx))) = 0
      rw [← add_assoc]; exact hr
    · ext i; have hi := congr_arg (· dx) (hrow2_i i)
      rw [hg_fd.fderiv, hv_fd.fderiv, hg_fd.fderiv] at hi
      change fderiv ℝ (fun x' ↦ P.lowerIneq x' yk) xk dx i +
          fderiv ℝ (P.lowerIneq xk) yk (prY (Vk dx)) i =
        wk k i * ((prU (Vk dx)) i + (fderiv ℝ (fun x' ↦ P.lowerIneq x' yk) xk dx i +
          fderiv ℝ (P.lowerIneq xk) yk (prY (Vk dx)) i)) at hi
      simp only [add_apply, ContinuousLinearMap.comp_apply, P.kktOperatorRhs_apply,
        P.kktOperatorA_apply, zero_apply, sub_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add,
        Prod.snd_add, PiLp.add_apply, PiLp.sub_apply, diagEuclideanCLM_apply]
      change (wk k i * fderiv ℝ (fun x' ↦ P.lowerIneq x' yk) xk dx i -
          fderiv ℝ (fun x' ↦ P.lowerIneq x' yk) xk dx i) +
        ((wk k i * fderiv ℝ (P.lowerIneq xk) yk (prY (Vk dx)) i -
            fderiv ℝ (P.lowerIneq xk) yk (prY (Vk dx)) i) + wk k i * (prU (Vk dx)) i) = 0
      linarith
  obtain ⟨w, hw_mem, φ, hφ, hw_t⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ (isCompact_singleton (x := (0 : ℝ))).union
      (isCompact_singleton (x := (1 : ℝ)))).tendsto_subseq (x := wk) fun k i _ ↦ by
      dsimp only [wk]; split_ifs <;> simp
  have hsol_t := (hlip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hx)).tendsto.comp
    (hxs_t.comp hφ.tendsto_atTop)
  have hy_t := (prY.continuous.tendsto (sol x)).comp hsol_t
  have hu_t := (prU.continuous.tendsto (sol x)).comp hsol_t
  have hv_t : Tendsto (fun k ↦ vMap (xs (φ k))) atTop (𝓝 (vMap x)) :=
    hu_t.add ((((P.hasStandingSmoothness_def ▸ hs).2.2.2.2).continuous.tendsto _).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
        ((hxs_t.comp hφ.tendsto_atTop).prodMk_nhds hy_t)))
  have hW_bou : diagEuclideanCLM w ∈ bouligandJacobian (negOrthantProj m) (vMap x) :=
    mem_bouligandJacobian_negOrthantProj_iff.mpr ⟨w, rfl,
      fun i hpos ↦ tendstoConstIf hv_t hw_t i <|
        (lt_mem_nhds hpos).mono fun y hy k hk ↦ by simp [wk, hk ▸ hy],
      fun i hneg ↦ tendstoConstIf hv_t hw_t i <|
        (gt_mem_nhds hneg).mono fun y hy k hk ↦ by simp [wk, hk ▸ hy, not_lt.mpr (hk ▸ hy).le],
      fun i _ ↦ hw_mem i (Set.mem_univ i)⟩
  let W := diagEuclideanCLM w
  have hp_t := (((hxs_t.comp hφ.tendsto_atTop).prodMk_nhds hy_t).prodMk_nhds hu_t).prodMk_nhds
    (((diagLin m).continuous_of_finiteDimensional.tendsto w).comp hw_t)
  have hcomp_t := ((compL ℝ (Euc d) (Sol l m) (Sol l m)).continuous₂.tendsto (_, _)).comp
    ((((P.contHessOps hs).2.1.tendsto _).comp hp_t).prodMk_nhds
      ((hfderiv₀.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop))
  have hlim_eq : P.kktOperatorRhs x (ySol x) (uSol x) W +
      (P.kktOperatorA x (ySol x) (uSol x) W).comp V = 0 := tendsto_nhds_unique
    ((((P.contHessOps hs).2.2.tendsto _).comp hp_t).add hcomp_t)
    (tendsto_const_nhds.congr fun k ↦ (heq_k (φ k)).symm)
  let e := toCLE (P.bijective_kktOperatorA hs (hkkt_on x hx) (hsr_on x hx)
    (bouligandJacobian_subset_clarkeJacobian _ _ hW_bou))
  refine P.mem_bouligandBoundSet_iff.mpr ⟨W, hW_bou, e, rfl, ContinuousLinearMap.ext fun dx ↦ ?_⟩
  have h1 : e (V dx) = -(P.kktOperatorRhs x (ySol x) (uSol x) W dx) := by
    have h0 := congr_arg (· dx) hlim_eq
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [← e.symm_apply_apply (V dx), h1, map_neg]; rfl

private lemma fdZeroLipMul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b : D → ℝ} {z₀ : D} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ᶠ x' in 𝓝 z₀, |a x'| ≤ C * ‖x' - z₀‖)
    (hb : Tendsto b (𝓝 z₀) (𝓝 0)) (hb0 : b z₀ = 0) :
    HasFDerivAt (fun x' ↦ a x' * b x') (0 : D →L[ℝ] ℝ) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hadd : Tendsto (fun h : D ↦ z₀ + h) (𝓝 0) (𝓝 z₀) := by
    have h0 : ContinuousAt (fun h : D ↦ z₀ + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa using h0.tendsto
  have habs_t : Tendsto (fun h : D ↦ |b (z₀ + h)|) (𝓝 0) (𝓝 0) := by
    have h1 := (continuous_abs.tendsto (0 : ℝ)).comp (hb.comp hadd); rwa [abs_zero] at h1
  have hpos : 0 < ε / (C + 1) := div_pos hε (by linarith)
  filter_upwards [hadd.eventually ha, habs_t.eventually (gt_mem_nhds hpos)] with h hah hbh
  rw [add_sub_cancel_left] at hah
  simp only [hb0, mul_zero, sub_zero, zero_apply, Real.norm_eq_abs, abs_mul]
  calc |a (z₀ + h)| * |b (z₀ + h)| ≤ (C * ‖h‖) * (ε / (C + 1)) :=
      mul_le_mul hah hbh.le (abs_nonneg _) (mul_nonneg hC (norm_nonneg h))
    _ ≤ ((C + 1) * (ε / (C + 1))) * ‖h‖ := by
      nlinarith [norm_nonneg h, mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hpos.le]
    _ = ε * ‖h‖ := by field_simp [show C + 1 ≠ 0 by positivity]

private lemma diffAtUSol (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    {xBar : Euc d} {δ₀ : ℝ} {K₀ : ℝ≥0} {ySol : Euc d → Euc l} {uSol : Euc d → Euc m}
    (hlip : LipschitzOnWith K₀ (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) (Metric.ball xBar δ₀))
    (hkkt_on : ∀ x ∈ Metric.ball xBar δ₀, P.IsLowerKKT x (ySol x) (uSol x))
    {z₀ : Euc d} (hz₀ : z₀ ∈ Metric.ball xBar δ₀)
    (hlicq : (P.lowerLevelNLP z₀).HasLICQ (ySol z₀)) (hy_diff : DifferentiableAt ℝ ySol z₀) :
    DifferentiableAt ℝ uSol z₀ := by
  classical
  obtain ⟨L, hLA⟩ := P.activeLeftInv hlicq
  let F : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq z₀ (ySol z₀) i = 0
  have hxy_diff := (fdToLp (hasFDerivAt_id z₀) hy_diff.hasFDerivAt).differentiableAt
  have hinact_ev : ∀ j : Fin m, j ∉ F → (fun x' ↦ uSol x' j) =ᶠ[𝓝 z₀] 0 := fun j hj ↦ by
    have hgj_cont : ContinuousAt (fun x' ↦ P.lowerIneq x' (ySol x') j) z₀ :=
      (((ep j).continuous.comp ((P.hasStandingSmoothness_def ▸
        hs).2.2.2.2).continuous : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
          P.lowerIneq xy.ofLp.1 xy.ofLp.2 j)).continuousAt).comp hxy_diff.continuousAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀,
      hgj_cont.eventually_ne (by simpa [F] using hj)] with x' hx' hgj_ne
    exact (mul_eq_zero.mp ((P.isLowerKKT_iff_gradient.mp (hkkt_on x' hx')).2.2.1 j)).resolve_right
      hgj_ne
  have hall_inact : ∀ᶠ x' in 𝓝 z₀, ∀ j : Fin m, j ∉ F → uSol x' j = 0 := Filter.eventually_all.mpr
    fun j ↦ if hj : j ∈ F then Eventually.of_forall fun _ h ↦ absurd hj h
      else (hinact_ev j hj).mono fun _ h _ ↦ h
  have hu_lip : ∀ j : Fin m, ∀ᶠ x' in 𝓝 z₀, |uSol x' j - uSol z₀ j| ≤
      (‖ep j‖ * (K₀ : ℝ)) * ‖x' - z₀‖ :=
    fun j ↦ Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀) fun x' hx' ↦ by
      have hd := hlip.dist_le_mul x' hx' z₀ hz₀; rw [dist_eq_norm, dist_eq_norm] at hd
      have hpj : |uSol x' j - uSol z₀ j| ≤ ‖ep j‖ * ‖uSol x' - uSol z₀‖ := by
        simpa [Real.norm_eq_abs] using (ep j).le_opNorm (uSol x' - uSol z₀)
      exact hpj.trans ((mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le (x :=
        WithLp.toLp 2 (ySol x', uSol x') - WithLp.toLp 2 (ySol z₀, uSol z₀))).trans hd)
          (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  rcases P.cdGrads hs with ⟨hgf_cd, hgi_cd⟩
  have hcoord : ∀ j : Fin m, DifferentiableAt ℝ (fun x' ↦ uSol x' j) z₀ := fun j ↦ by
    by_cases hj : j ∈ F
    · let k₀ : F := ⟨j, hj⟩; let Lk : Euc l →L[ℝ] ℝ := (ContinuousLinearMap.proj k₀).comp L
      let gf : Euc d → ℝ := fun x' ↦ Lk (-∇ (P.lowerObj x') (ySol x'))
      let ψ : F → Euc d → ℝ := fun i x' ↦ Lk (∇ (fun y' ↦ P.lowerIneq x' y' i.1) (ySol x') -
        ∇ (fun y' ↦ P.lowerIneq z₀ y' i.1) (ySol z₀))
      have hgf_d := Lk.differentiableAt.comp z₀
        ((hgf_cd.differentiable one_ne_zero _).comp z₀ hxy_diff).neg
      have hψ_d : ∀ i : F, DifferentiableAt ℝ (ψ i) z₀ := fun i ↦ Lk.differentiableAt.comp z₀
        ((((hgi_cd i.1).differentiable one_ne_zero _).comp z₀ hxy_diff).sub_const _)
      have hprod_d : ∀ i : F, DifferentiableAt ℝ
          (fun x' ↦ (uSol x' i.1 - uSol z₀ i.1) * ψ i x') z₀ :=
        fun i ↦ (fdZeroLipMul (by positivity) (hu_lip i.1)
          (by simpa [ψ, sub_self] using (hψ_d i).continuousAt.tendsto)
          (by simp [ψ])).differentiableAt
      refine ((hgf_d.sub (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hψ_d i).const_mul (uSol z₀ i.1))).sub (DifferentiableAt.fun_sum (u := Finset.univ)
          fun i _ ↦ hprod_d i)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀, hall_inact] with x' hx' hinact'
      have hstat := eq_neg_of_add_eq_zero_right
        (P.isLowerKKT_iff_gradient.mp (hkkt_on x' hx')).2.2.2
      have hsum_act : (∑ r : Fin m, uSol x' r • ∇ (fun y' ↦ P.lowerIneq x' y' r) (ySol x')) =
          ∑ i : F, uSol x' i.1 • ∇ (fun y' ↦ P.lowerIneq x' y' i.1) (ySol x') := by
        rw [← Finset.sum_subset (Finset.subset_univ F) fun r _ hr ↦ by simp [hinact' r hr]]
        exact (Finset.sum_bij (fun (i : F) _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun r hr ↦ ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
      have hLk : gf x' = ∑ i : F, uSol x' i.1 *
          Lk (∇ (fun y' ↦ P.lowerIneq x' y' i.1) (ySol x')) := by
        dsimp [gf]; rw [← hstat, hsum_act, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      have hLA_u : ∑ i : F, uSol x' i.1 * Lk (∇ (fun y' ↦ P.lowerIneq z₀ y' i.1) (ySol z₀)) =
          uSol x' j := by
        have h1 := congr_fun (hLA fun i : F ↦ uSol x' i.1) k₀
        change Lk (∑ i : F, uSol x' i.1 • ∇ (fun y' ↦ P.lowerIneq z₀ y' i.1) (ySol z₀)) =
          uSol x' j at h1
        rwa [map_sum, Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]] at h1
      have hsplit : (∑ i : F, uSol z₀ i.1 * ψ i x') +
          (∑ i : F, (uSol x' i.1 - uSol z₀ i.1) * ψ i x') = gf x' - uSol x' j := by
        rw [hLk, ← hLA_u, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ψ]; rw [map_sub]; ring
      change uSol x' j = (gf x' - ∑ i : F, uSol z₀ i.1 * ψ i x') -
        ∑ i : F, (uSol x' i.1 - uSol z₀ i.1) * ψ i x'
      linarith
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hinact_ev j hj)
  rw [show uSol = fun x' ↦ ∑ j : Fin m, uSol x' j • EuclideanSpace.single j (1 : ℝ) by
    ext x' i; simp [Pi.single_apply]]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).smul_const _

private lemma bjYSolSub (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    {xBar : Euc d} {δ₀ : ℝ} {K₀ : ℝ≥0} {ySol : Euc d → Euc l} {uSol : Euc d → Euc m}
    (hlip : LipschitzOnWith K₀ (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) (Metric.ball xBar δ₀))
    (hkkt_on : ∀ x ∈ Metric.ball xBar δ₀, P.IsLowerKKT x (ySol x) (uSol x))
    (hsr_on : ∀ x ∈ Metric.ball xBar δ₀, P.HasLowerStrongRegularity x (ySol x) (uSol x))
    {x : Euc d} (hx : x ∈ Metric.ball xBar δ₀) :
    bouligandJacobian ySol x ⊆ P.bouligandPrimalBoundSet x (ySol x) (uSol x) := by
  let sol : Euc d → Sol l m := fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')
  let prY := WithLp.fstL 2 ℝ (Euc l) (Euc m)
  rintro Vy ⟨xs₀, hxs₀, hdiff₀, hfderiv₀⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs₀.eventually (Metric.isOpen_ball.mem_nhds hx))
  let xs : ℕ → Euc d := fun k ↦ xs₀ (k + N)
  have hxs_b : ∀ k, xs k ∈ Metric.ball xBar δ₀ := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hdiff : ∀ k, DifferentiableAt ℝ sol (xs k) := fun k ↦
    (fdToLp (hdiff₀ (k + N)).hasFDerivAt (P.diffAtUSol hs hlip hkkt_on (hxs_b k)
      (P.hasLowerStrongRegularity_iff.mp (hsr_on (xs k) (hxs_b k))).1
      (hdiff₀ (k + N))).hasFDerivAt).differentiableAt
  obtain ⟨V, _, φ, hφ, hV_t⟩ :=
    (isCompact_closedBall (0 : Euc d →L[ℝ] Sol l m) (K₀ : ℝ)).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds (hxs_b k)) hlip
  refine P.mem_bouligandPrimalBoundSet_iff.mpr ⟨V, P.bjSolSub hs hlip hkkt_on hsr_on hx
    ⟨xs ∘ φ, (hxs₀.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
      fun k ↦ hdiff (φ k), hV_t⟩, ?_⟩
  rw [show (primalProjCLM (Euc l) (Euc m)).comp V = prY.comp V from
    ContinuousLinearMap.ext fun _ ↦ by simp [prY]]
  exact tendsto_nhds_unique (((compL ℝ _ _ _ prY).continuous.tendsto V).comp hV_t)
    (((hfderiv₀.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop).congr fun k ↦
      (prY.hasFDerivAt.comp (xs (φ k)) (hdiff (φ k)).hasFDerivAt :
        HasFDerivAt ySol _ (xs (φ k))).fderiv)

/-- Local existence, uniqueness, Lipschitz continuity, persistence of strong regularity, and
Bouligand/Clarke generalized Jacobian inclusions for the lower-level KKT solution mapping
$(y(x), u(x))$ near a strongly regular KKT point $(\bar{x}, \bar{y}, \bar{u})$. -/
theorem exists_local_kkt_solution_mapping (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ K₀ : ℝ≥0,
      ∃ (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
        (uSol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
        (ySol xBar = yBar ∧ uSol xBar = uBar) ∧
        LipschitzOnWith K₀ (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) (Metric.ball xBar δ₀) ∧
        ∀ x ∈ Metric.ball xBar δ₀,
          WithLp.toLp 2 (ySol x, uSol x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ ∧
          P.IsLowerKKT x (ySol x) (uSol x) ∧
          (∀ (y' : EuclideanSpace ℝ (Fin l)) (u' : EuclideanSpace ℝ (Fin m)),
            WithLp.toLp 2 (y', u') ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ →
            P.IsLowerKKT x y' u' → y' = ySol x ∧ u' = uSol x) ∧
          P.HasLowerStrongRegularity x (ySol x) (uSol x) ∧
          VariationalAnalysis.bouligandJacobian
              (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) x ⊆
            P.bouligandBoundSet x (ySol x) (uSol x) ∧
          VariationalAnalysis.clarkeJacobian
              (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) x ⊆
            convexHull ℝ (P.bouligandBoundSet x (ySol x) (uSol x)) ∧
          VariationalAnalysis.clarkeJacobian
              (fun x' ↦ WithLp.toLp 2 (ySol x', uSol x')) x ⊆
            convexHull ℝ (P.clarkeBoundSet x (ySol x) (uSol x)) ∧
          VariationalAnalysis.bouligandJacobian ySol x ⊆
            P.bouligandPrimalBoundSet x (ySol x) (uSol x) ∧
          VariationalAnalysis.clarkeJacobian ySol x ⊆
            convexHull ℝ (P.clarkePrimalBoundSet x (ySol x) (uSol x)) := by
  let zBar : Tot d l m := WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))
  rcases P.cdVTotKktSm hsmooth with ⟨hv_cd, hsm_cd⟩
  have hG_lip : LocallyLipschitzAt P.kktMap zBar :=
    (((embU d l m).lipschitzWith.locallyLipschitzAt _).comp
      (((lipschitzWith_one_negOrthantProj m).locallyLipschitzAt _).comp
        hv_cd.contDiffAt.locallyLipschitzAt)).add hsm_cd.contDiffAt.locallyLipschitzAt
  have hG_max : HasMaximalRankClarkeJacobian P.kktMap zBar := by
    rw [hasMaximalRankClarkeJacobian_iff_forall_injective rfl]; intro M hM dz₁ dz₂ hMeq
    obtain ⟨W, hW, hM_eq⟩ := P.cjKktMapSub hsmooth zBar hM
    have h0 := hM_eq (dz₁ - dz₂) ▸ (by rw [map_sub, hMeq, sub_self] : M (dz₁ - dz₂) = 0)
    have hdx : (dz₁ - dz₂).ofLp.1 = 0 := congr_arg (fun w : Tot d l m ↦ w.ofLp.1) h0
    have h2 : P.kktOperatorRhs xBar yBar uBar W (dz₁ - dz₂).ofLp.1 +
        P.kktOperatorA xBar yBar uBar W (dz₁ - dz₂).ofLp.2 = 0 :=
      congr_arg (fun w : Tot d l m ↦ w.ofLp.2) h0
    rw [hdx, map_zero, zero_add] at h2
    have hdsol : (dz₁ - dz₂).ofLp.2 = 0 :=
      (P.bijective_kktOperatorA hsmooth hkkt hsr hW).1 (by rw [h2, map_zero])
    exact sub_eq_zero.mp (lpInj hdx hdsol)
  obtain ⟨r, hr, r', hr', H, _, hinj, hH_spec, hH_left, K₀, hH_lip⟩ :=
    hG_lip.clarke_inverse_function rfl hG_max
  obtain ⟨ρ₂, hρ₂, hsr_ball⟩ := P.existsBallHasSR hsmooth hkkt hsr
  have hGzBar : P.kktMap zBar = WithLp.toLp 2 (xBar, 0) := (P.kktMapSndZero zBar).mpr hkkt
  let ε₀ : ℝ := min (r / 2) ρ₂; have hε₀ : 0 < ε₀ := lt_min (half_pos hr) hρ₂
  let δ₀ : ℝ := min (min r' ρ₂) (min (r / 2) (ε₀ / ((K₀ : ℝ) + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hr' hρ₂) (lt_min (half_pos hr) (div_pos hε₀ (by positivity)))
  let in0 : Euc d → Tot d l m := fun x ↦ WithLp.toLp 2 (x, 0)
  let sol : Euc d → Sol l m := fun x ↦ (H (in0 x)).ofLp.2
  let ySol : Euc d → Euc l := fun x ↦ (sol x).ofLp.1
  let uSol : Euc d → Euc m := fun x ↦ (sol x).ofLp.2
  have hin0_dist : ∀ x₁ x₂, dist (in0 x₁) (in0 x₂) = dist x₁ x₂ := fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      show in0 x₁ - in0 x₂ = WithLp.toLp 2 (x₁ - x₂, (0 : Sol l m)) from
        lpInj (by simp [in0]) (by simp [in0]),
      WithLp.norm_toLp_fst]
  have hin0_maps : Set.MapsTo in0 (Metric.ball xBar δ₀) (Metric.ball (P.kktMap zBar) r') :=
    fun x hx ↦ by
    rw [Metric.mem_ball, hGzBar, hin0_dist]
    exact (Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hHzBar : H (in0 xBar) = zBar := by
    have h1 := hH_left zBar (Metric.mem_ball_self hr) (Metric.mem_ball_self hr'); rwa [hGzBar] at h1
  have hlip_sol : LipschitzOnWith K₀ sol (Metric.ball xBar δ₀) :=
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
      have h1 := hH_lip.dist_le_mul (in0 x₁) (hin0_maps hx₁) (in0 x₂) (hin0_maps hx₂)
      rw [hin0_dist, dist_eq_norm] at h1
      rw [dist_eq_norm]; exact (WithLp.norm_snd_le (x := H (in0 x₁) - H (in0 x₂))).trans h1
  have hH_eq : ∀ x ∈ Metric.ball xBar δ₀, H (in0 x) = WithLp.toLp 2 (x, sol x) ∧
      H (in0 x) ∈ Metric.ball zBar r ∧ P.IsLowerKKT x (ySol x) (uSol x) := fun x hx ↦ by
    obtain ⟨hz_r, hGz⟩ := hH_spec (in0 x) (hin0_maps hx)
    have hfst : (H (in0 x)).ofLp.1 = x := by
      simpa [kktMap, kktSm, in0] using congr_arg (fun w : Tot d l m ↦ w.ofLp.1) hGz
    have heq : H (in0 x) = WithLp.toLp 2 (x, sol x) := lpInj hfst rfl
    exact ⟨heq, hz_r, (P.kktMapSndZero (WithLp.toLp 2 (x, sol x))).mp
      (by simpa [heq, in0] using hGz)⟩
  have hsol_ball : ∀ x ∈ Metric.ball xBar δ₀, sol x ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ :=
    fun x hx ↦ by
      rw [Metric.mem_ball, ← show sol xBar = WithLp.toLp 2 (yBar, uBar) by simp [sol, hHzBar, zBar]]
      have hd := hlip_sol.dist_le_mul x hx xBar (Metric.mem_ball_self hδ₀)
      have hx_lt : dist x xBar < ε₀ / ((K₀ : ℝ) + 1) :=
        (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc dist (sol x) (sol xBar) ≤ ((K₀ : ℝ) + 1) * dist x xBar :=
            hd.trans (mul_le_mul_of_nonneg_right (by linarith [K₀.coe_nonneg]) dist_nonneg)
        _ < ((K₀ : ℝ) + 1) * (ε₀ / ((K₀ : ℝ) + 1)) := mul_lt_mul_of_pos_left hx_lt (by positivity)
        _ = ε₀ := mul_div_cancel₀ ε₀ (by positivity)
  have hsr_on : ∀ x ∈ Metric.ball xBar δ₀, P.HasLowerStrongRegularity x (ySol x) (uSol x) :=
    fun x hx ↦ hsr_ball x (ySol x) (uSol x)
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
      (Metric.ball_subset_ball (min_le_right _ _) (hsol_ball x hx)) (hH_eq x hx).2.2
  refine ⟨δ₀, hδ₀, ε₀, hε₀, K₀, ySol, uSol, by simp [ySol, uSol, sol, hHzBar, zBar], hlip_sol,
    fun x hx ↦ ?_⟩
  have hbou_sol := P.bjSolSub hsmooth hlip_sol (fun x' hx' ↦ (hH_eq x' hx').2.2) hsr_on hx
  have hcl_bou : clarkeJacobian sol x ⊆ convexHull ℝ (P.bouligandBoundSet x (ySol x) (uSol x)) := by
    rw [clarkeJacobian_def]; exact convexHull_mono hbou_sol
  have hbou_y := P.bjYSolSub hsmooth hlip_sol (fun x' hx' ↦ (hH_eq x' hx').2.2) hsr_on hx
  refine ⟨hsol_ball x hx, (hH_eq x hx).2.2, ?_, hsr_on x hx, hbou_sol, hcl_bou,
    hcl_bou.trans (convexHull_mono (P.bouligandBoundSet_subset_clarkeBoundSet _ _ _)), hbou_y, ?_⟩
  · intro y' u' hyu' hkkt'
    let z' : Tot d l m := WithLp.toLp 2 (x, WithLp.toLp 2 (y', u'))
    let dsol : Sol l m := WithLp.toLp 2 (y', u') - WithLp.toLp 2 (yBar, uBar)
    have hz'_r : z' ∈ Metric.ball zBar r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show z' - zBar = WithLp.toLp 2 (x - xBar, dsol) from
          lpInj (by simp [z', zBar]) (by simp [z', zBar, dsol])]
      have hx_r2 : ‖x - xBar‖ < r / 2 := dist_eq_norm x xBar ▸
        (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy_r2 : ‖dsol‖ < r / 2 :=
        (dist_eq_norm (WithLp.toLp 2 (y', u')) (WithLp.toLp 2 (yBar, uBar))).symm.trans_lt
          ((Metric.mem_ball.mp hyu').trans_le (min_le_left _ _))
      linarith [lpNormLe (x - xBar) dsol]
    have heq_z : z' = H (in0 x) := hinj hz'_r (hH_eq x hx).2.1
      (((P.kktMapSndZero z').mpr hkkt').trans (hH_spec (in0 x) (hin0_maps hx)).2.symm)
    rw [(hH_eq x hx).1] at heq_z
    have heq_sol : WithLp.toLp 2 (y', u') = sol x := congr_arg (fun w : Tot d l m ↦ w.ofLp.2) heq_z
    exact ⟨congr_arg (fun s : Sol l m ↦ s.ofLp.1) heq_sol,
      congr_arg (fun s : Sol l m ↦ s.ofLp.2) heq_sol⟩
  · rw [clarkeJacobian_def]
    exact (convexHull_mono hbou_y).trans
      (convexHull_mono (P.bouligandPrimalBoundSet_subset_clarkePrimalBoundSet _ _ _))

end BilevelProblem

private def vec2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 fun i ↦ if i = 0 then a else b
@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private noncomputable def lin2 (a b c d : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vec2 (a * z 0 + b * z 1) (c * z 0 + d * z 1)
      map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring }

@[simp] private lemma lin2_0 (a b c d : ℝ) (z : Euc 2) : lin2 a b c d z 0 = a * z 0 + b * z 1 := rfl
@[simp] private lemma lin2_1 (a b c d : ℝ) (z : Euc 2) : lin2 a b c d z 1 = c * z 0 + d * z 1 := rfl

private lemma lipVec2 {D : Type*} [PseudoMetricSpace D] {a b : D → ℝ} {Ka Kb : ℝ≥0}
    (ha : LipschitzWith Ka a) (hb : LipschitzWith Kb b) :
    LipschitzWith (Ka + Kb) (fun x ↦ vec2 (a x) (b x)) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    have hnorm (u v : ℝ) : ‖vec2 u v‖ ≤ |u| + |v| := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [vec2_zero, vec2_one, Real.norm_eq_abs]
      nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg v)]
    have hsub : vec2 (a x₁) (b x₁) - vec2 (a x₂) (b x₂) = vec2 (a x₁ - a x₂) (b x₁ - b x₂) :=
      PiLp.ext fun i ↦ by fin_cases i <;> simp
    rw [dist_eq_norm, hsub, NNReal.coe_add, add_mul]
    exact (hnorm _ _).trans (add_le_add (by simpa [Real.dist_eq] using ha.dist_le_mul x₁ x₂)
      (by simpa [Real.dist_eq] using hb.dist_le_mul x₁ x₂))

private def cexProblem : BilevelProblem 2 2 2 1 1 where
  upperObj _ _ := 0
  upperIneq _ _ := 0
  upperEq _ _ := 0
  lowerObj x y := y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2 - x 0 * y 0 - x 1 * y 1
  lowerIneq _ y := y

private noncomputable def cexY0 (x : Euc 2) : ℝ := min (max (x 0 / 2) ((2 * x 0 - x 1) / 3)) 0
private noncomputable def cexY1 (x : Euc 2) : ℝ := min (max (x 1 / 2) ((2 * x 1 - x 0) / 3)) 0
private noncomputable def cexYSol (x : Euc 2) : Euc 2 := vec2 (cexY0 x) (cexY1 x)
private noncomputable def cexUSol (x : Euc 2) : Euc 2 :=
  vec2 (x 0 - 2 * cexY0 x - cexY1 x) (x 1 - cexY0 x - 2 * cexY1 x)

private lemma cexGradG (x y : Euc 2) (i : Fin 2) :
    ∇ (fun y' ↦ cexProblem.lowerIneq x y' i) y = EuclideanSpace.single i 1 :=
  ext_inner_right ℝ fun z ↦ by
    have h1 : HasFDerivAt (fun y' : Euc 2 ↦ y' i) (ep i) y := (ep i).hasFDerivAt
    rw [inner_gradient_left]; change (fderiv ℝ (fun y' : Euc 2 ↦ y' i) y) z =
      inner ℝ (EuclideanSpace.single i 1) z
    rw [h1.fderiv, PiLp.inner_apply]; simp [PiLp.single_apply]

private lemma cexGradF (x y : Euc 2) :
    ∇ (cexProblem.lowerObj x) y = vec2 (2 * y 0 + y 1 - x 0) (y 0 + 2 * y 1 - x 1) :=
  ext_inner_right ℝ fun z ↦ by
    let p0 : Euc 2 →L[ℝ] ℝ := ep 0; let p1 : Euc 2 →L[ℝ] ℝ := ep 1
    have h0 := p0.hasFDerivAt (x := y); have h1 := p1.hasFDerivAt (x := y)
    have hfd : HasFDerivAt (cexProblem.lowerObj x) ((y 0 • p0 + y 0 • p0) + (y 0 • p1 + y 1 • p0)
        + (y 1 • p1 + y 1 • p1) - x 0 • p0 - x 1 • p1) y :=
      ((((((h0.mul h0).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ sq (y' 0))).add
        (h0.mul h1)).add ((h1.mul h1).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦
          sq (y' 1)))).sub (h0.const_mul (x 0))).sub (h1.const_mul (x 1)))
    rw [inner_gradient_left, hfd.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
    change (y 0 * z 0 + y 0 * z 0 + (y 0 * z 1 + y 1 * z 0) + (y 1 * z 1 + y 1 * z 1) -
      x 0 * z 0 - x 1 * z 1) = z 0 * (2 * y 0 + y 1 - x 0) + z 1 * (y 0 + 2 * y 1 - x 1)
    ring

private lemma cexKKT (x : Euc 2) : cexProblem.IsLowerKKT x (cexYSol x) (cexUSol x) := by
  rw [cexProblem.isLowerKKT_iff_gradient]
  have hc : (0 ≤ x 0 - 2 * cexY0 x - cexY1 x ∧ 0 ≤ x 1 - cexY0 x - 2 * cexY1 x) ∧
      ((x 0 - 2 * cexY0 x - cexY1 x) * cexY0 x = 0 ∧
        (x 1 - cexY0 x - 2 * cexY1 x) * cexY1 x = 0) := by
    by_cases h1 : 2 * x 0 ≤ x 1 ∧ 2 * x 1 ≤ x 0
    · rw [show cexY0 x = (2 * x 0 - x 1) / 3 by
          simp only [cexY0]; rw [max_eq_right (by linarith), min_eq_left (by linarith)],
        show cexY1 x = (2 * x 1 - x 0) / 3 by
          simp only [cexY1]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]]
      exact ⟨⟨by linarith, by linarith⟩, by ring, by ring⟩
    · by_cases h2 : x 0 ≤ 0 ∧ x 0 ≤ 2 * x 1
      · rw [show cexY0 x = x 0 / 2 by
            simp only [cexY0]; rw [max_eq_left (by linarith), min_eq_left (by linarith)],
          show cexY1 x = 0 from min_eq_right (le_trans (by linarith) (le_max_right _ _))]
        exact ⟨⟨by linarith, by linarith⟩, by ring, by ring⟩
      · by_cases h3 : x 1 ≤ 0 ∧ x 1 ≤ 2 * x 0
        · rw [show cexY0 x = 0 from min_eq_right (le_trans (by linarith) (le_max_right _ _)),
            show cexY1 x = x 1 / 2 by
              simp only [cexY1]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]]
          exact ⟨⟨by linarith, by linarith⟩, by ring, by ring⟩
        · have hnn : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
            by_cases h : 2 * x 0 ≤ x 1
            · have : x 0 < 2 * x 1 := lt_of_not_ge fun h' ↦ h1 ⟨h, h'⟩
              have hx0 : 0 < x 0 := lt_of_not_ge fun h0 ↦ h2 ⟨h0, by linarith⟩
              exact ⟨hx0.le, by linarith⟩
            · have : x 1 < 2 * x 0 := lt_of_not_ge h
              have hx1 : 0 < x 1 := lt_of_not_ge fun h0 ↦ h3 ⟨h0, by linarith⟩
              exact ⟨by linarith, hx1.le⟩
          rw [show cexY0 x = 0 from min_eq_right (le_trans (by linarith) (le_max_left (x 0 / 2) _)),
            show cexY1 x = 0 from min_eq_right (le_trans (by linarith) (le_max_left (x 1 / 2) _))]
          exact ⟨⟨by linarith, by linarith⟩, by simp, by simp⟩
  refine ⟨Fin.forall_fin_two.mpr ⟨by simp [cexProblem, cexYSol, cexY0],
      by simp [cexProblem, cexYSol, cexY1]⟩,
    Fin.forall_fin_two.mpr (by simpa [cexUSol] using hc.1),
    Fin.forall_fin_two.mpr (by simpa [cexProblem, cexYSol, cexUSol] using hc.2), ?_⟩
  rw [cexGradF, Fin.sum_univ_two, cexGradG, cexGradG]
  exact PiLp.ext fun j ↦ by fin_cases j <;> simp [cexYSol, cexUSol] <;> ring

private lemma cexBouSeq {u : ℕ → Euc 2} {U : Set (Euc 2)} {J : Euc 2 →L[ℝ] Sol 2 2}
    (hu_t : Tendsto u atTop (𝓝 0)) (hU : IsOpen U) (huU : ∀ k, u k ∈ U)
    (heq : ∀ z ∈ U, WithLp.toLp 2 (cexYSol z, cexUSol z) = J z) :
    J ∈ bouligandJacobian (fun x ↦ WithLp.toLp 2 (cexYSol x, cexUSol x)) 0 :=
  ⟨u, hu_t, fun k ↦ (J.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds (huU k)) heq)).differentiableAt,
    tendsto_const_nhds.congr fun k ↦ (J.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds (huU k)) heq)).fderiv.symm⟩

/-- Explicit smooth strictly convex two-dimensional bilevel problem and global Lipschitz KKT
solution mapping at $(0, 0, 0)$ whose Clarke generalized Jacobian is not contained in the
unconvexified set $M(0)$. -/
theorem exists_counterexample_lemma_2_1_clarke_not_subset :
    ∃ (P : BilevelProblem 2 2 2 1 1)
      (ySol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uSol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : ℝ≥0),
      P.HasStandingSmoothness ∧
      ySol 0 = 0 ∧ uSol 0 = 0 ∧
      P.IsLowerKKT 0 0 0 ∧
      P.HasLowerStrongRegularity 0 0 0 ∧
      LipschitzWith K (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) ∧
      (∀ x, P.IsLowerKKT x (ySol x) (uSol x)) ∧
      ¬ (VariationalAnalysis.clarkeJacobian (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) 0 ⊆
          P.clarkeBoundSet 0 (ySol 0) (uSol 0)) := by
  let p0 : Euc 2 →L[ℝ] ℝ := ep 0; let p1 : Euc 2 →L[ℝ] ℝ := ep 1
  have hsm : cexProblem.HasStandingSmoothness := by
    rw [cexProblem.hasStandingSmoothness_def]
    let x0 := p0.comp (WithLp.fstL 2 ℝ (Euc 2) (Euc 2))
    let x1 := p1.comp (WithLp.fstL 2 ℝ (Euc 2) (Euc 2))
    let y0 := p0.comp (WithLp.sndL 2 ℝ (Euc 2) (Euc 2))
    let y1 := p1.comp (WithLp.sndL 2 ℝ (Euc 2) (Euc 2))
    exact ⟨contDiff_const, contDiff_const, contDiff_const,
      (((((y0.contDiff (n := 2)).pow 2).add (y0.contDiff.mul y1.contDiff)).add
        ((y1.contDiff (n := 2)).pow 2)).sub (x0.contDiff.mul y0.contDiff)).sub
        (x1.contDiff.mul y1.contDiff), (WithLp.sndL 2 ℝ (Euc 2) (Euc 2)).contDiff⟩
  have hy0 : cexYSol 0 = 0 := PiLp.ext fun i ↦ by fin_cases i <;> simp [cexYSol, cexY0, cexY1]
  have hu0 : cexUSol 0 = 0 := PiLp.ext fun i ↦ by fin_cases i <;> simp [cexUSol, cexY0, cexY1]
  have hkkt0 : cexProblem.IsLowerKKT 0 0 0 := by simpa [hy0, hu0] using cexKKT 0
  have hsr0 : cexProblem.HasLowerStrongRegularity 0 0 0 := by
    rw [cexProblem.hasLowerStrongRegularity_iff]; refine ⟨?_, fun dy _ hdy_ne ↦ ?_⟩
    · rw [cexProblem.lowerLevelNLP_hasLICQ_iff]; intro lam _ hsum j
      rw [Fin.sum_univ_two, cexGradG, cexGradG] at hsum; fin_cases j
      · simpa [PiLp.single_apply] using congr_arg (fun z : Euc 2 ↦ z 0) hsum
      · simpa [PiLp.single_apply] using congr_arg (fun z : Euc 2 ↦ z 1) hsum
    · let linYY := lin2 2 1 1 2
      have hgrad : (fun y' : Euc 2 ↦ ∇ (cexProblem.lowerObj 0) y') = linYY := by
        ext y' j; rw [cexGradF]; fin_cases j <;> simp [linYY]
      rw [cexProblem.lowerLagrangianHessianYY_apply, hgrad, linYY.hasFDerivAt.fderiv,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Finset.sum_const_zero, PiLp.zero_apply, zero_smul, add_zero, linYY, lin2_0,
        lin2_1, RCLike.inner_apply, conj_trivial]
      have hnz : dy 0 ≠ 0 ∨ dy 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hdy_ne (PiLp.ext fun j ↦ by fin_cases j <;> simp [h.1, h.2])
      have hsq : 0 < dy 0 ^ 2 + dy 1 ^ 2 := hnz.elim
        (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
        (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
      nlinarith [sq_nonneg (dy 0 + dy 1)]
  let Ky0 := ‖(1 / 2 : ℝ) • p0‖₊ ⊔ ‖(2 / 3 : ℝ) • p0 - (1 / 3 : ℝ) • p1‖₊
  let Ky1 := ‖(1 / 2 : ℝ) • p1‖₊ ⊔ ‖(2 / 3 : ℝ) • p1 - (1 / 3 : ℝ) • p0‖₊
  have hKy0 : LipschitzWith Ky0 cexY0 := by
    convert (((1 / 2 : ℝ) • p0).lipschitzWith.max
      ((2 / 3 : ℝ) • p0 - (1 / 3 : ℝ) • p1).lipschitzWith).min_const 0 using 1
    ext x; simp [cexY0, p0, p1]; congr 2 <;> ring
  have hKy1 : LipschitzWith Ky1 cexY1 := by
    convert (((1 / 2 : ℝ) • p1).lipschitzWith.max
      ((2 / 3 : ℝ) • p1 - (1 / 3 : ℝ) • p0).lipschitzWith).min_const 0 using 1
    ext x; simp [cexY1, p0, p1]; congr 2 <;> ring
  let Ky := Ky0 + Ky1
  let Ku := (‖p0‖₊ + 2 * Ky0 + Ky1) + (‖p1‖₊ + Ky0 + 2 * Ky1)
  have hY_lip : LipschitzWith Ky cexYSol := lipVec2 hKy0 hKy1
  have hU_lip : LipschitzWith Ku cexUSol := lipVec2
    (by simpa [p0, two_mul, add_assoc] using (p0.lipschitzWith.sub (hKy0.add hKy0)).sub hKy1)
    (by simpa [p1, two_mul, add_assoc] using (p1.lipschitzWith.sub hKy0).sub (hKy1.add hKy1))
  have hsol_lip : LipschitzWith (Ky + Ku) (fun x ↦ WithLp.toLp 2 (cexYSol x, cexUSol x)) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, show WithLp.toLp 2 (cexYSol x₁, cexUSol x₁) -
          WithLp.toLp 2 (cexYSol x₂, cexUSol x₂) =
          WithLp.toLp 2 (cexYSol x₁ - cexYSol x₂, cexUSol x₁ - cexUSol x₂) from
          lpInj (by simp) (by simp),
        NNReal.coe_add, add_mul]
      exact (lpNormLe _ _).trans (add_le_add
        (by simpa [dist_eq_norm] using hY_lip.dist_le_mul x₁ x₂)
        (by simpa [dist_eq_norm] using hU_lip.dist_le_mul x₁ x₂))
  let J₁ : Euc 2 →L[ℝ] Sol 2 2 := colCLM (lin2 (1 / 2) 0 0 0) (lin2 0 0 (-1 / 2) 1)
  let J₂ : Euc 2 →L[ℝ] Sol 2 2 := colCLM (lin2 0 0 0 (1 / 2)) (lin2 1 (-1 / 2) 0 0)
  have hvec_t : ∀ a b : ℝ,
      Tendsto (fun k : ℕ ↦ vec2 (a / ((k : ℝ) + 1)) (b / ((k : ℝ) + 1))) atTop (𝓝 0) :=
    fun a b ↦ ((PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto 0).comp
      (tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;>
        simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _)
  have hJ₁ : J₁ ∈ bouligandJacobian (fun x ↦ WithLp.toLp 2 (cexYSol x, cexUSol x)) 0 := by
    refine cexBouSeq (U := {z | z 0 < 0 ∧ 0 < 2 * z 1 - z 0}) (hvec_t (-2) 3)
      ((isOpen_lt p0.continuous continuous_const).inter
        (isOpen_lt continuous_const ((2 : ℝ) • p1 - p0).continuous))
      (fun k ↦ ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity),
        by change 0 < 2 * (3 / ((k : ℝ) + 1)) - (-2) / ((k : ℝ) + 1); ring_nf; positivity⟩)
      fun z ⟨hz0, hz1⟩ ↦ ?_
    have hy0z : cexY0 z = z 0 / 2 := by
      simp only [cexY0]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hy1z : cexY1 z = 0 := min_eq_right (le_trans (by linarith) (le_max_right _ _))
    exact lpInj (PiLp.ext fun i ↦ by fin_cases i <;> simp [cexYSol, hy0z, hy1z, J₁]; ring)
      (PiLp.ext fun i ↦ by fin_cases i <;> simp [cexUSol, hy0z, hy1z, J₁] <;> ring)
  have hJ₂ : J₂ ∈ bouligandJacobian (fun x ↦ WithLp.toLp 2 (cexYSol x, cexUSol x)) 0 := by
    refine cexBouSeq (U := {z | z 1 < 0 ∧ 0 < 2 * z 0 - z 1}) (hvec_t 3 (-2))
      ((isOpen_lt p1.continuous continuous_const).inter
        (isOpen_lt continuous_const ((2 : ℝ) • p0 - p1).continuous))
      (fun k ↦ ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity),
        by change 0 < 2 * (3 / ((k : ℝ) + 1)) - (-2) / ((k : ℝ) + 1); ring_nf; positivity⟩)
      fun z ⟨hz1, hz0⟩ ↦ ?_
    have hy0z : cexY0 z = 0 := min_eq_right (le_trans (by linarith) (le_max_right _ _))
    have hy1z : cexY1 z = z 1 / 2 := by
      simp only [cexY1]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    exact lpInj (PiLp.ext fun i ↦ by fin_cases i <;> simp [cexYSol, hy0z, hy1z, J₂]; ring)
      (PiLp.ext fun i ↦ by fin_cases i <;> simp [cexUSol, hy0z, hy1z, J₂] <;> ring)
  refine ⟨cexProblem, cexYSol, cexUSol, _, hsm, hy0, hu0, hkkt0, hsr0, hsol_lip, cexKKT,
    fun hsub ↦ ?_⟩
  let Jmid := (1 / 2 : ℝ) • J₁ + (1 / 2 : ℝ) • J₂
  have hJmid_mem : Jmid ∈ clarkeJacobian (fun x ↦ WithLp.toLp 2 (cexYSol x, cexUSol x)) 0 :=
    (convex_clarkeJacobian _ 0) (bouligandJacobian_subset_clarkeJacobian _ _ hJ₁)
      (bouligandJacobian_subset_clarkeJacobian _ _ hJ₂)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  obtain ⟨W, hW, e, he, hJmid_eq⟩ := cexProblem.mem_clarkeBoundSet_iff.mp (hsub hJmid_mem)
  rcases mem_clarkeJacobian_negOrthantProj_iff.mp (by simpa [hy0, hu0, cexProblem] using hW)
    with ⟨w, hWw, _, _, _⟩
  have hsys : ∀ j : Fin 2, cexProblem.kktOperatorA 0 0 0 (diagEuclideanCLM w)
      (Jmid (EuclideanSpace.single j 1)) + cexProblem.kktOperatorRhs 0 0 0 (diagEuclideanCLM w)
      (EuclideanSpace.single j 1) = 0 := fun j ↦ by
    have hj : Jmid (EuclideanSpace.single j 1) = -e.symm (cexProblem.kktOperatorRhs 0 0 0
        (diagEuclideanCLM w) (EuclideanSpace.single j 1)) := by
      simpa [hy0, hu0, hWw] using congr_arg (· (EuclideanSpace.single j 1)) hJmid_eq
    have he0 : e.toContinuousLinearMap = cexProblem.kktOperatorA 0 0 0 (diagEuclideanCLM w) := by
      simpa [hy0, hu0, hWw] using he
    rw [hj, map_neg, ← he0]; change -(e (e.symm _)) + _ = 0; simp
  have hg_x : fderiv ℝ (fun x' ↦ cexProblem.lowerIneq x' 0) 0 = 0 := by
    change fderiv ℝ (fun _ : Euc 2 ↦ (0 : Euc 2)) 0 = 0; simp
  have hg_y : fderiv ℝ (cexProblem.lowerIneq 0) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
    (ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.fderiv
  have hrow2 : ∀ (j i : Fin 2), (w i - 1) * (Jmid (EuclideanSpace.single j 1)).ofLp.1 i +
      w i * (Jmid (EuclideanSpace.single j 1)).ofLp.2 i = 0 := fun j i ↦ by
    have h0 := congr_arg (fun z : Sol 2 2 ↦ z.ofLp.2 i) (hsys j)
    rw [cexProblem.kktOperatorA_apply, cexProblem.kktOperatorRhs_apply, hg_x, hg_y] at h0
    simp only [WithLp.ofLp_add, Prod.snd_add, PiLp.add_apply, sub_apply,
      ContinuousLinearMap.id_apply,
      zero_apply, map_zero, PiLp.sub_apply, diagEuclideanCLM_apply, add_zero] at h0
    have h0r : (0 : Sol 2 2).ofLp.2 i = 0 := rfl; linarith
  have h01 := hrow2 0 1; have h00 := hrow2 0 0; have h11 := hrow2 1 1
  simp [Jmid, J₁, J₂] at h01 h00 h11; norm_num at h01 h00 h11; linarith

end Papers.arxiv_2408_09661
