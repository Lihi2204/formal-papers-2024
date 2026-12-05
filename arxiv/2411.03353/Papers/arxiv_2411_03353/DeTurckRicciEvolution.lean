module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Evolution of
   Functionals Under Extended Ricci Flow", arXiv:2411.03353, https://arxiv.org/abs/2411.03353.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03353.ExtendedRicciEvolution

import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Ricci and Scalar Curvature Evolution Under Extended and DeTurck Ricci Flow

This module completes the Section 5, Theorem 1 curvature evolution equations of `arXiv:2411.03353`
for both Bernard List's pure extended Ricci flow and the DeTurck-modified gauge-fixed flow:

1. **Gradient outer product rough Laplacian & pure extended Ricci flow Ricci evolution**:
   - `bilinTensorLaplacian_gradOuter`: rough Laplacian $\Delta (d\Phi \otimes d\Phi)$ via the
     contracted Ricci identity for $\nabla\Phi$.
   - `IsSmoothExtendedRicciFlowOn.hasDerivAt_ricciTensor`:
     $$\partial_t R_{ij} = \Delta R_{ij} + 2 R_{kij\ell} R^{k\ell} - 2 R_{ik} R^k_j
       - 2 R_{kij\ell} \nabla^k \Phi \nabla^\ell \Phi + 2 (\Delta\Phi) \nabla_i \nabla_j \Phi
       - 2 \nabla_i \nabla_k \Phi \nabla_j \nabla^k \Phi.$$
2. **Lie-derivative gauge calculus & Yano commutation identities**:
   - `lieDerivMetricBilin` (continuous bilinear metric Lie derivative $\mathcal{L}_W g$), its
     symmetry, smoothness, trace (`2 div W`), and bridge to `TauCeti.Manifold.lieDerivMetric`.
   - `lieDerivRicci` ($(\mathcal{L}_W \mathrm{Ric})(v, w) = (\nabla_W \mathrm{Ric})(v, w) +
     \mathrm{Ric}(\nabla_v W, w) + \mathrm{Ric}(v, \nabla_w W)$) and its intrinsic Lie-bracket
     expression `lieDerivRicci_eq_mlieBracket`.
   - `lichnerowicz_lieDerivMetricBilin`: the Lichnerowicz first-variation operator evaluated on
     $h = \mathcal{L}_W g$ equals $\mathcal{L}_W \mathrm{Ric}$.
   - `scalarVariation_lieDerivMetricBilin`: the first-variation scalar curvature operator evaluated
     on $h = \mathcal{L}_W g$ equals $dR(W)$.
3. **DeTurck-modified extended Ricci flow evolution equations (Section 5, Theorem 1)**:
   - `IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_ricciTensor`: repaired Theorem 1 Ricci
     evolution equation with gauge term $+\mathcal{L}_W \mathrm{Ric}$.
   - `IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_scalarCurvature`: Theorem 1 Eq. (4) scalar
     curvature evolution equation with gauge term $+dR(W)$.

## Source correspondence

- `main.tex` (`arXiv:2411.03353`), Section 5, Theorem 1.

## Formalization notes

- In Section 5, Theorem 1, the Ricci evolution equation under the DeTurck-modified flow omits
  the sign/structure of the Lie-derivative gauge term $\mathcal{L}_W \mathrm{Ric}$ (writing
  extraneous $-(\nabla_i R_{jk} + \nabla_j R_{ik}) W^k + \nabla_i \nabla_j Q$ terms). The
  repaired statement `IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_ricciTensor` establishes the
  exact identity with $+\mathcal{L}_W \mathrm{Ric}$. See `README.md#formalization-notes`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

/-! ### 1. Rough Laplacian of `dΦ ⊗ dΦ` & Pure Extended Ricci Flow Ricci Evolution -/

section GradOuterAndPureFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def lichnerowiczOp {ι : Type*} [Fintype ι]
    (h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) : ℝ :=
  -(1 / 2 : ℝ) * bilinTensorLaplacian I M h x v w -
    (1 / 2 : ℝ) * hessian I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w +
    (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
      (leviCivitaConnection I M) h x v (b i) w (b i) +
    (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
      (leviCivitaConnection I M) h x w (b i) v (b i) +
    (1 / 2 : ℝ) * ∑ j,
      ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
        (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) -
    ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
      h x (b i) (b j)

private def scalarVarOp {ι : Type*} [Fintype ι]
    (h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  -laplaceBeltrami I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
    ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
      (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
    bilinTensorInner I M (ricciTensorCLM I M x) (h x)

omit [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_eq_sum_mvfderiv {ι : Type*} [Fintype ι] (Φ : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    mgradient I Φ x = ∑ i, mvfderiv I Φ x (b i) • b i := by
  conv_lhs => rw [← b.sum_repr' (mgradient I Φ x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

private theorem sum_riemannCurvatureTensor_diag {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor x u (b k) (b k) v =
      (leviCivitaConnection I M).ricciTensor x u v := by
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b u v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x u (b k) (b k) v
  have h2 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
    (leviCivitaConnection I M) hmc x (b k) u (b k) v
  linarith

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_gradOuter {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) :
    CMDiff ∞ (bilinTensorSection I M (fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y))) := by
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  apply (TauCeti.Manifold.contMDiff_hom_iff T).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ T y (X y))).2
  intro Y hY z
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have h2 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hX) z
  have h3 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hY) z
  exact (h2.mul h3).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      dsimp only [T, Function.comp_def]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      rfl)

private theorem bilinTensorConn_gradOuter {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (u v w : TangentSpace I x) :
    bilinTensorConn I M (fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)) x u v w =
      hessian I Φ x u v * mvfderiv I Φ x w + mvfderiv I Φ x v * hessian I Φ x u w := by
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  have hT_smooth : CMDiff ∞ (bilinTensorSection I M T) := contMDiff_gradOuter I hΦ
  obtain ⟨U, hU, hUx⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq I E ∞ w
  have hV_diff : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hW_diff : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hconn := bilinTensorConn_apply I M ((hT_smooth x).mdifferentiableAt (by simp))
    hV_diff hW_diff u
  simp only [hVx, hWx] at hconn
  have ha : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I Φ y (V y)) x :=
    (((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hV) x).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I Φ y (W y)) x :=
    (((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hW) x).mdifferentiableAt (by simp)
  have hcongr : (fun y ↦ T y (V y) (W y)) =
      fun y ↦ mvfderiv I Φ y (V y) * mvfderiv I Φ y (W y) := by
    funext y
    simp only [T, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hd_prod := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_fun_mul ha hb)
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hVx, hWx] at hd_prod
  have hhess1 := hessian_apply_eq_mvfderiv_sub x ((hΦ x).of_le (m := 2) (by simp)) U V hV_diff
  have hhess2 := hessian_apply_eq_mvfderiv_sub x ((hΦ x).of_le (m := 2) (by simp)) U W hW_diff
  simp only [hUx, hVx, hWx] at hhess1 hhess2
  rw [hconn, hcongr, hd_prod, hhess1, hhess2]
  simp only [T, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

private theorem secondCovariantDerivative_gradOuter {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (u₁ u₂ v w : TangentSpace I x) :
    (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)) x u₁ u₂ v w =
      inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
          (mgradient I Φ) x u₁ u₂) v * mvfderiv I Φ x w +
        hessian I Φ x u₂ v * hessian I Φ x u₁ w +
        hessian I Φ x u₁ v * hessian I Φ x u₂ w +
        mvfderiv I Φ x v * inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) (mgradient I Φ) x u₁ u₂) w := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  let G := mgradient I Φ
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  have hT_smooth : CMDiff ∞ (bilinTensorSection I M T) := contMDiff_gradOuter I hΦ
  have hG_smooth : CMDiff ∞ (T% G) := contMDiff_mgradient (n := ∞) hΦ
  obtain ⟨U₂, hU₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ u₂
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ bilinTensorConn I M T y (U₂ y)
  have hβ_smooth : CMDiff ∞ (bilinTensorSection I M β) :=
    (bilinTensorConn I M).contMDiff_apply hU₂ hT_smooth
  have hsec := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B (V x) (W x))
    (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M) cov hT_smooth x
      hU₂ u₁)
  simp only [FunLike.coe_sub, Pi.sub_apply] at hsec
  have hconn := bilinTensorConn_apply I M ((hβ_smooth x).mdifferentiableAt (by simp))
    ((hV x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp)) u₁
  have hGU₂_diff : MDiffAt (T% (fun y ↦ cov G y (U₂ y))) x :=
    ((cov.contMDiff_apply hU₂ hG_smooth) x).mdifferentiableAt (by simp)
  have hG_diff : MDiffAt (T% G) x := (hG_smooth x).mdifferentiableAt (by simp)
  have hV_diff : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hW_diff : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hf12 : MDiffAt (fun y ↦ inner ℝ (cov G y (U₂ y)) (V y) * inner ℝ (G y) (W y)) x :=
    (mdifferentiableAt_inner hGU₂_diff hV_diff).mul (mdifferentiableAt_inner hG_diff hW_diff)
  have hf34 : MDiffAt (fun y ↦ inner ℝ (G y) (V y) * inner ℝ (cov G y (U₂ y)) (W y)) x :=
    (mdifferentiableAt_inner hG_diff hV_diff).mul (mdifferentiableAt_inner hGU₂_diff hW_diff)
  have hβ_eq : (fun y ↦ β y (V y) (W y)) =
      fun y ↦ inner ℝ (cov G y (U₂ y)) (V y) * inner ℝ (G y) (W y) +
        inner ℝ (G y) (V y) * inner ℝ (cov G y (U₂ y)) (W y) := by
    funext y
    dsimp only [β]
    rw [bilinTensorConn_gradOuter I hΦ y (U₂ y) (V y) (W y), hessian_def, hessian_def,
      inner_mgradient, inner_mgradient]
  have hd_add := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u₁) (mvfderiv_fun_add hf12 hf34)
  have hd_mul1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u₁)
    (mvfderiv_fun_mul (mdifferentiableAt_inner hGU₂_diff hV_diff)
      (mdifferentiableAt_inner hG_diff hW_diff))
  have hd_mul2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u₁)
    (mvfderiv_fun_mul (mdifferentiableAt_inner hG_diff hV_diff)
      (mdifferentiableAt_inner hGU₂_diff hW_diff))
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hd_add hd_mul1 hd_mul2
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hm1 := hmc.mvfderiv_inner_eq (FiberBundle.extend E u₁) hGU₂_diff hV_diff
  have hm2 := hmc.mvfderiv_inner_eq (FiberBundle.extend E u₁) hG_diff hW_diff
  have hm3 := hmc.mvfderiv_inner_eq (FiberBundle.extend E u₁) hG_diff hV_diff
  have hm4 := hmc.mvfderiv_inner_eq (FiberBundle.extend E u₁) hGU₂_diff hW_diff
  simp only [extend_apply_self] at hm1 hm2 hm3 hm4
  have hsecG := cov.secondCovariantDerivative_apply cov hG_smooth x hU₂ u₁
  have hinner_secG_V :
      inner ℝ (cov.secondCovariantDerivative cov G x u₁ (U₂ x)) (V x) =
        inner ℝ (cov (fun y ↦ cov G y (U₂ y)) x u₁) (V x) -
          inner ℝ (cov G x (cov U₂ x u₁)) (V x) := by rw [hsecG, inner_sub_left]
  have hinner_secG_W :
      inner ℝ (cov.secondCovariantDerivative cov G x u₁ (U₂ x)) (W x) =
        inner ℝ (cov (fun y ↦ cov G y (U₂ y)) x u₁) (W x) -
          inner ℝ (cov G x (cov U₂ x u₁)) (W x) := by rw [hsecG, inner_sub_left]
  change (bilinTensorConn I M).secondCovariantDerivative cov T x u₁ (U₂ x) (V x) (W x) = _
  rw [hsec]
  change bilinTensorConn I M β x u₁ (V x) (W x) -
    bilinTensorConn I M T x (cov U₂ x u₁) (V x) (W x) = _
  rw [hconn, hβ_eq, hd_add, hd_mul1, hd_mul2, hm1, hm2, hm3, hm4]
  dsimp only [β]
  rw [bilinTensorConn_gradOuter I hΦ x (U₂ x) (cov V x u₁) (W x),
    bilinTensorConn_gradOuter I hΦ x (U₂ x) (V x) (cov W x u₁),
    bilinTensorConn_gradOuter I hΦ x (cov U₂ x u₁) (V x) (W x)]
  dsimp only [cov, G] at hinner_secG_V hinner_secG_W ⊢
  rw [hinner_secG_V, hinner_secG_W]
  simp only [hessian_def, ← inner_mgradient]
  ring

/-- **Rough Laplacian of the gradient outer product `dΦ ⊗ dΦ`**:
`Δ(dΦ ⊗ dΦ)(v, w) = d(ΔΦ)(v) dΦ(w) + dΦ(v) d(ΔΦ)(w) + Ric(v, ∇Φ) dΦ(w)`
`  + Ric(w, ∇Φ) dΦ(v) + 2 ∑_i Hess Φ(v, b_i) Hess Φ(w, b_i)`. -/
theorem bilinTensorLaplacian_gradOuter {ι : Type*} [Fintype ι]
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)) x v w =
      mvfderiv I (laplaceBeltrami I Φ) x v * mvfderiv I Φ x w +
        mvfderiv I Φ x v * mvfderiv I (laplaceBeltrami I Φ) x w +
        (leviCivitaConnection I M).ricciTensor x v (mgradient I Φ x) * mvfderiv I Φ x w +
        (leviCivitaConnection I M).ricciTensor x w (mgradient I Φ x) * mvfderiv I Φ x v +
        2 * ∑ i, hessian I Φ x v (b i) * hessian I Φ x w (b i) := by
  rw [bilinTensorLaplacian_eq_sum I M _ x b]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [secondCovariantDerivative_gradOuter I hΦ x _ _ v w]
  have hsym_v (i : ι) : hessian I Φ x (b i) v = hessian I Φ x v (b i) :=
    hessian_symm x ((hΦ x).of_le (m := 2) (by simp)) (b i) v
  have hsym_w (i : ι) : hessian I Φ x (b i) w = hessian I Φ x w (b i) :=
    hessian_symm x ((hΦ x).of_le (m := 2) (by simp)) (b i) w
  simp_rw [hsym_v, hsym_w]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_inner_secondCovariantDerivative_mgradient_self hΦ x b v,
    sum_inner_secondCovariantDerivative_mgradient_self hΦ x b w]
  ring

private theorem lichnerowiczOp_neg_two_extendedRicciTensor {ι : Type*} [Fintype ι]
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    lichnerowiczOp I ((-2 : ℝ) • extendedRicciTensor I Φ) x b v w =
      bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) -
        2 * (leviCivitaConnection I M).riemannCurvatureTensor x
          (mgradient I Φ x) v w (mgradient I Φ x) +
        2 * laplaceBeltrami I Φ x * hessian I Φ x v w -
        2 * ∑ i, hessian I Φ x v (b i) * hessian I Φ x w (b i) := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I Φ
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  have hT_smooth : CMDiff ∞ (bilinTensorSection I M T) := contMDiff_gradOuter I hΦ
  have hS_eq : extendedRicciTensor I Φ = ricciTensorCLM I M + (-1 : ℝ) • T := by
    funext y; ext a c
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul,
      extendedRicciTensor_apply, ricciTensorCLM_apply, T, ContinuousLinearMap.smulRight_apply]
    ring
  have h2_smul (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x a c d f =
        -2 * (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (extendedRicciTensor I Φ) x a c d f := by
    have hsm := (bilinTensorConn I M).secondCovariantDerivative_const_smul
      (leviCivitaConnection I M) (σ := extendedRicciTensor I Φ) (-2 : ℝ) x
    simpa only [h, LinearMap.smul_apply, smul_apply, smul_eq_mul] using
      congrArg (fun L ↦ L a c d f) hsm
  have h2_sub (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (extendedRicciTensor I Φ) x a c d f =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (ricciTensorCLM I M) x a c d f -
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) T x a c d f := by
    have hnegT : CMDiff ∞ (bilinTensorSection I M ((-1 : ℝ) • T)) :=
      (contMDiff_const (c := (-1 : ℝ))).smul_section hT_smooth
    have hadd := (bilinTensorConn I M).secondCovariantDerivative_add (leviCivitaConnection I M)
      (contMDiff_ricciTensorCLM I M) hnegT x
    have hneg := (bilinTensorConn I M).secondCovariantDerivative_const_smul
      (leviCivitaConnection I M) (σ := T) (-1 : ℝ) x
    rw [hS_eq]
    have happ := congrArg (fun L ↦ L a c d f) (hadd.trans (by rw [hneg]))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
      smul_eq_mul] at happ
    linarith
  have hlap_h : bilinTensorLaplacian I M h x v w =
      -2 * bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * bilinTensorLaplacian I M T x v w := by
    rw [bilinTensorLaplacian_eq_sum I M h x b,
      bilinTensorLaplacian_eq_sum I M (ricciTensorCLM I M) x b,
      bilinTensorLaplacian_eq_sum I M T x b]
    simp only [FunLike.coe_sum, Finset.sum_apply, h2_smul, h2_sub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (-2 : ℝ) • extendedScalarCurvature I Φ := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul,
      extendedScalarCurvature_eq_sum I Φ y by_, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [h]
  have hhess_h : hessian I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w =
      -2 * hessian I (extendedScalarCurvature I Φ) x v w := by
    rw [htr_eq]
    exact hessian_smul I (-2 : ℝ)
      ((contMDiff_extendedScalarCurvature I hΦ).of_le (m := 2) (by simp)) x v w
  have hric_sum (u : TangentSpace I x) :
      ∑ j, (leviCivitaConnection I M).ricciTensor x u (b j) * mvfderiv I Φ x (b j) =
        (leviCivitaConnection I M).ricciTensor x u (mgradient I Φ x) := by
    conv_rhs => rw [mgradient_eq_sum_mvfderiv I Φ x b]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hric_term :
      ∑ j, ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
          (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) =
        -4 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
            (leviCivitaConnection I M).ricciTensor x w (b j) +
          2 * (leviCivitaConnection I M).ricciTensor x v (mgradient I Φ x) * mvfderiv I Φ x w +
          2 * (leviCivitaConnection I M).ricciTensor x w (mgradient I Φ x) * mvfderiv I Φ x v := by
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, extendedRicciTensor_apply]
    rw [← hric_sum v, ← hric_sum w]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrm_grad :
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (mvfderiv I Φ x (b i) * mvfderiv I Φ x (b j)) =
        (leviCivitaConnection I M).riemannCurvatureTensor x
          (mgradient I Φ x) v w (mgradient I Φ x) := by
    conv_rhs => rw [mgradient_eq_sum_mvfderiv I Φ x b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrm_term :
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          h x (b i) (b j) =
        -2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
          2 * (leviCivitaConnection I M).riemannCurvatureTensor x
            (mgradient I Φ x) v w (mgradient I Φ x) := by
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, extendedRicciTensor_apply]
    rw [← hrm_grad]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hhess_S_symm : hessian I (extendedScalarCurvature I Φ) x w v =
      hessian I (extendedScalarCurvature I Φ) x v w :=
    hessian_symm x ((contMDiff_extendedScalarCurvature I hΦ x).of_le (m := 2) (by simp)) w v
  have hhess_Φ_symm : hessian I Φ x w v = hessian I Φ x v w :=
    hessian_symm x ((hΦ x).of_le (m := 2) (by simp)) w v
  change lichnerowiczOp I h x b v w = _
  rw [lichnerowiczOp]
  simp_rw [h2_smul, ← Finset.mul_sum]
  rw [hlap_h, bilinTensorLaplacian_gradOuter I hΦ x b v w, hhess_h,
    sum_secondCovariantDerivative_extendedRicciTensor I hΦ x b v w,
    sum_secondCovariantDerivative_extendedRicciTensor I hΦ x b w v,
    hhess_S_symm, hhess_Φ_symm, hric_term, hrm_term]
  ring

omit [T2Space M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma let_bundle_congr' {α : Sort*}
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [instRB : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [instCB : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hgt : ∀ y (v w : TangentSpace I y), g₀.inner y v w = inner ℝ v w)
    (F : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
           [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)], α) :
    (let _ := RiemannianBundle.mk g₀.toRiemannianMetric
     let _ := Bundle.instIsContMDiffRiemannianBundle g₀
     F) = F := by
  have hbund : RiemannianBundle.mk g₀.toRiemannianMetric = instRB := by
    rcases instRB with ⟨⟨inn, _, _, _, _⟩⟩
    congr 1
    rcases hrm : g₀.toRiemannianMetric with ⟨inn₀, _, _, _, _⟩
    congr 1
    funext z; ext u v
    exact (congrArg (fun m ↦ m.inner z u v) hrm).symm.trans (hgt z u v)
  subst hbund
  have hinst : Bundle.instIsContMDiffRiemannianBundle g₀ = instCB := Subsingleton.elim _ _
  rw [hinst]

/-- **Ricci curvature evolution equation under pure extended Ricci flow**
(`∂_t g = -2 (Ric - dΦ ⊗ dΦ)`, `∂_t Φ = Δ Φ`):
`∂_t Ric(v, w) = (Δ Ric)(v, w) + 2 ∑_{i,j} Rm(b_i, v, w, b_j) Ric(b_i, b_j)`
`  - 2 ∑_j Ric(v, b_j) Ric(w, b_j) - 2 Rm(∇Φ, v, w, ∇Φ)`
`  + 2 (Δ Φ) Hess Φ(v, w) - 2 ∑_i Hess Φ(v, b_i) Hess Φ(w, b_i)`. -/
theorem IsSmoothExtendedRicciFlowOn.hasDerivAt_ricciTensor {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) -
        2 * (leviCivitaConnection I M).riemannCurvatureTensor x
          (mgradient I (Φ t) x) v w (mgradient I (Φ t) x) +
        2 * laplaceBeltrami I (Φ t) x * hessian I (Φ t) x v w -
        2 * ∑ i, hessian I (Φ t) x v (b i) * hessian I (Φ t) x w (b i)) t := by
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦt)
  have hderiv : ∀ y (a c : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y a c) (h y a c) t :=
    fun y a c ↦ by
      have hd := hg.deriv_g t ht y a c
      have heq : (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
                        let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
                        extendedRicciTensor I (Φ t) y a c)) = h y a c := by
        rw [let_bundle_congr' I (g t) hgt (fun [RiemannianBundle _]
          [IsContMDiffRiemannianBundle I ∞ E _] ↦ extendedRicciTensor I (Φ t) y a c)]
        simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
      rwa [heq] at hd
  rw [← lichnerowiczOp_neg_two_extendedRicciTensor I hΦt x b v w]
  exact hasDerivAt_ricci_variation hU hg.smooth_g ht hgt hh hderiv x b v w

end GradOuterAndPureFlow

/-! ### 2. Lie-Derivative Gauge Calculus & Yano Curvature Commutation -/

section LieDerivGaugeCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- The **metric Lie derivative as a continuous bilinear form**
`(ℒ_W g)_x(u, v) = ⟪∇_u W, v⟫ + ⟪u, ∇_v W⟫`. -/
def lieDerivMetricBilin (W : Π y : M, TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
  g.comp (leviCivitaConnection I M W x) + (g.comp (leviCivitaConnection I M W x)).flip

omit [T2Space M] in
/-- Evaluation formula for `lieDerivMetricBilin`:
`(ℒ_W g)_x(u, v) = ⟪∇_u W, v⟫ + ⟪u, ∇_v W⟫`. -/
@[simp, grind =]
theorem lieDerivMetricBilin_apply (W : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) :
    lieDerivMetricBilin I W x u v =
      inner ℝ (leviCivitaConnection I M W x u) v +
        inner ℝ u (leviCivitaConnection I M W x v) := by
  simp only [lieDerivMetricBilin, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change inner ℝ _ v + inner ℝ _ u = _
  rw [real_inner_comm _ u]

omit [T2Space M] in
/-- Symmetry of `lieDerivMetricBilin`: `(ℒ_W g)_x(u, v) = (ℒ_W g)_x(v, u)`. -/
theorem lieDerivMetricBilin_comm (W : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) :
    lieDerivMetricBilin I W x u v = lieDerivMetricBilin I W x v u := by
  simp only [lieDerivMetricBilin_apply, real_inner_comm]; ring

/-- Smoothness of `x ↦ lieDerivMetricBilin I W x` for a smooth vector field `W`. -/
theorem contMDiff_bilinTensorSection_lieDerivMetricBilin
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
    CMDiff ∞ (bilinTensorSection I M (lieDerivMetricBilin I W)) := by
  set cov := leviCivitaConnection I M
  have hhom : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov W y)) :=
    contMDiffOn_univ.mp
      ((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hW.contMDiffOn)
  apply (TauCeti.Manifold.contMDiff_hom_iff (lieDerivMetricBilin I W)).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ lieDerivMetricBilin I W y (X y))).2
  intro Y hY x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) ((hhom x).clm_bundle_apply (hX x)) (hY x)
  have h2 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) (hX x) ((hhom x).clm_bundle_apply (hY x))
  exact (h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      change lieDerivMetricBilin I W y (X y) (Y y) = _
      exact lieDerivMetricBilin_apply I W y (X y) (Y y))

omit [T2Space M] in
/-- Trace of `lieDerivMetricBilin`: `∑ i, (ℒ_W g)_x(b i, b i) = 2 * div W(x)`. -/
theorem sum_lieDerivMetricBilin_eq_two_mul_divergence {ι : Type*} [Fintype ι]
    (W : Π y : M, TangentSpace I y) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, lieDerivMetricBilin I W x (b i) (b i) = 2 * divergence I W x := by
  rw [divergence_eq_sum_inner I W x b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lieDerivMetricBilin_apply, real_inner_comm (b i)]; ring

omit [T2Space M] in
/-- Bridge between `TauCeti.Manifold.lieDerivMetric` and `lieDerivMetricBilin` when `g` matches
the installed `RiemannianBundle`. -/
theorem lieDerivMetric_eq_lieDerivMetricBilin
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (u z : TangentSpace I y), g.inner y u z = inner ℝ u z)
    {W : Π y : M, TangentSpace I y} {x : M} (hW : MDiffAt (T% W) x)
    (v w : TangentSpace I x) :
    lieDerivMetric g W x v w = lieDerivMetricBilin I W x v w := by
  rw [lieDerivMetric_eq_leviCivita g hg hW v w, lieDerivMetricBilin_apply]

/-- The **Lie derivative of the Ricci tensor** along a vector field `W`:
`(ℒ_W Ric)_x(v, w) = (∇_{W x} Ric)_x(v, w) + Ric_x(∇_v W, w) + Ric_x(v, ∇_w W)`. -/
def lieDerivRicci (W : Π y : M, TangentSpace I y) (x : M) (v w : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).derivRicciTensor x v w (W x) +
    (leviCivitaConnection I M).ricciTensor x (leviCivitaConnection I M W x v) w +
    (leviCivitaConnection I M).ricciTensor x v (leviCivitaConnection I M W x w)

/-- Unfolding lemma for `lieDerivRicci`. -/
theorem lieDerivRicci_def (W : Π y : M, TangentSpace I y) (x : M) (v w : TangentSpace I x) :
    lieDerivRicci I W x v w =
      (leviCivitaConnection I M).derivRicciTensor x v w (W x) +
        (leviCivitaConnection I M).ricciTensor x (leviCivitaConnection I M W x v) w +
        (leviCivitaConnection I M).ricciTensor x v (leviCivitaConnection I M W x w) := by
  rw [lieDerivRicci]

/-- **Intrinsic Lie-bracket formula for `lieDerivRicci`**: for smooth vector fields `W, Y, Z`,
`(ℒ_W Ric)_x(Y x, Z x) = W(Ric(Y, Z)) - Ric([W, Y], Z) - Ric(Y, [W, Z])`. -/
theorem lieDerivRicci_eq_mlieBracket {W Y Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivRicci I W x (Y x) (Z x) =
      mvfderiv I (fun y ↦ (leviCivitaConnection I M).ricciTensor y (Y y) (Z y)) x (W x) -
        (leviCivitaConnection I M).ricciTensor x (mlieBracket I W Y x) (Z x) -
        (leviCivitaConnection I M).ricciTensor x (Y x) (mlieBracket I W Z x) := by
  set cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I)
  have hWY : mlieBracket I W Y x = cov Y x (W x) - cov W x (Y x) :=
    ((isTorsionFree_iff cov).1 ht (hW.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp))).symm
  have hWZ : mlieBracket I W Z x = cov Z x (W x) - cov W x (Z x) :=
    ((isTorsionFree_iff cov).1 ht (hW.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp))).symm
  rw [lieDerivRicci_def,
    cov.derivRicciTensor_apply (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    hWY, hWZ, map_sub, LinearMap.sub_apply, map_sub]
  ring

private def lieDerivConn (W : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M) W x u v +
    (leviCivitaConnection I M).curvatureTensor x (W x) u v

private theorem lieDerivConn_sub_left (W : Π y : M, TangentSpace I y) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    lieDerivConn I W x (u₁ - u₂) v = lieDerivConn I W x u₁ v - lieDerivConn I W x u₂ v := by
  simp only [lieDerivConn, map_sub, LinearMap.sub_apply]; abel

private theorem lieDerivConn_eq_mlieBracket {W X Y : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivConn I W x (X x) (Y x) =
      mlieBracket I W (fun y ↦ leviCivitaConnection I M Y y (X y)) x -
        leviCivitaConnection I M (mlieBracket I W Y) x (X x) -
        leviCivitaConnection I M Y x (mlieBracket I W X x) := by
  set cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I)
  have hXY : CMDiff ∞ (T% (fun y ↦ cov Y y (X y))) := cov.contMDiff_apply hX hY
  have hbr1 : mlieBracket I W (fun y ↦ cov Y y (X y)) x =
      cov (fun y ↦ cov Y y (X y)) x (W x) - cov W x (cov Y x (X x)) :=
    ((isTorsionFree_iff cov).1 ht (hW.mdifferentiableAt (by simp))
      (hXY.mdifferentiableAt (by simp))).symm
  have hbr2 : cov (mlieBracket I W Y) x (X x) =
      cov (fun y ↦ cov Y y (W y)) x (X x) - cov (fun y ↦ cov W y (Y y)) x (X x) :=
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free ht hW hY x (X x)
  rw [lieDerivConn, cov.secondCovariantDerivative_apply cov hW x hY (X x),
    cov.curvatureTensor_apply x hW hX hY, curvatureOperator_apply, hbr1, hbr2]
  abel

private theorem lieDerivConn_comm {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (x : M) (u v : TangentSpace I x) :
    lieDerivConn I W x u v = lieDerivConn I W x v u := by
  set cov := leviCivitaConnection I M
  have ht0 : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 ht0
  have hricci := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hW x u v
  have hbianchi := cov.curvatureTensor_cyclic_eq_zero ht0 x u v (W x)
  have hanti : cov.curvatureTensor x v (W x) u = -cov.curvatureTensor x (W x) v u := by
    rw [cov.curvatureTensor_antisymm x v (W x), LinearMap.neg_apply]
  apply sub_eq_zero.mp
  calc
    lieDerivConn I W x u v - lieDerivConn I W x v u
      = (cov.secondCovariantDerivative cov W x u v -
          cov.secondCovariantDerivative cov W x v u) +
          cov.curvatureTensor x (W x) u v - cov.curvatureTensor x (W x) v u := by
        simp only [lieDerivConn]; abel
    _ = cov.curvatureTensor x u v (W x) + cov.curvatureTensor x v (W x) u +
          cov.curvatureTensor x (W x) u v := by
        rw [hricci, hanti]; abel
    _ = 0 := hbianchi

private theorem bilinTensorConn_lieDerivMetricBilin {W : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (x : M) (w u v : TangentSpace I x) :
    bilinTensorConn I M (lieDerivMetricBilin I W) x w u v =
      inner ℝ (lieDerivConn I W x w u) v + inner ℝ u (lieDerivConn I W x w v) := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hh := contMDiff_bilinTensorSection_lieDerivMetricBilin I hW
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hWUd : MDiffAt (T% (fun y ↦ cov W y (U y))) x :=
    (cov.contMDiff_apply hU hW).mdifferentiableAt (by simp)
  have hWVd : MDiffAt (T% (fun y ↦ cov W y (V y))) x :=
    (cov.contMDiff_apply hV hW).mdifferentiableAt (by simp)
  have hsum : (fun y ↦ lieDerivMetricBilin I W y (U y) (V y)) =
      (fun y ↦ inner ℝ (cov W y (U y)) (V y)) + fun y ↦ inner ℝ (U y) (cov W y (V y)) :=
    funext fun y ↦ lieDerivMetricBilin_apply I W y (U y) (V y)
  have hm1 := hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hWUd hVd
  have hm2 := hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hUd hWVd
  simp only [extend_apply_self] at hm1 hm2
  rw [bilinTensorConn_apply I M ((hh x).mdifferentiableAt (by simp)) hUd hVd w,
    hsum, mvfderiv_add (mdifferentiableAt_inner hWUd hVd) (mdifferentiableAt_inner hUd hWVd),
    add_apply, hm1, hm2, lieDerivMetricBilin_apply, lieDerivMetricBilin_apply,
    lieDerivConn, lieDerivConn,
    cov.secondCovariantDerivative_apply cov hW x hU w,
    cov.secondCovariantDerivative_apply cov hW x hV w,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  have hskew := hcov.inner_curvatureTensor_eq_neg x (W x) w (U x) (V x)
  linarith

private theorem connVariation_lieDerivMetricBilin {W : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (x : M) (u v : TangentSpace I x) :
    connVariation (lieDerivMetricBilin I W) x u v = lieDerivConn I W x u v := by
  apply ext_inner_right ℝ
  intro z
  have h2 := two_mul_inner_connVariation (lieDerivMetricBilin I W) x u v z
  rw [bilinTensorConn_lieDerivMetricBilin I hW x u v z,
    bilinTensorConn_lieDerivMetricBilin I hW x v u z,
    bilinTensorConn_lieDerivMetricBilin I hW x z u v,
    lieDerivConn_comm I hW x v u, lieDerivConn_comm I hW x z u,
    lieDerivConn_comm I hW x z v, real_inner_comm (lieDerivConn I W x u z) v] at h2
  linarith

private theorem sub_covDeriv_lieDerivConn_eq_lieDerivCurvature
    {W X Y Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (leviCivitaConnection I M (fun y ↦ lieDerivConn I W y (Y y) (Z y)) x (X x) -
        lieDerivConn I W x (leviCivitaConnection I M Y x (X x)) (Z x) -
        lieDerivConn I W x (Y x) (leviCivitaConnection I M Z x (X x))) -
      (leviCivitaConnection I M (fun y ↦ lieDerivConn I W y (X y) (Z y)) x (Y x) -
        lieDerivConn I W x (leviCivitaConnection I M X x (Y x)) (Z x) -
        lieDerivConn I W x (X x) (leviCivitaConnection I M Z x (Y x))) =
      mlieBracket I W
          (fun y ↦ (leviCivitaConnection I M).curvatureTensor y (X y) (Y y) (Z y)) x -
        (leviCivitaConnection I M).curvatureTensor x (mlieBracket I W X x) (Y x) (Z x) -
        (leviCivitaConnection I M).curvatureTensor x (X x) (mlieBracket I W Y x) (Z x) -
        (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (mlieBracket I W Z x) := by
  set cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I)
  have hcovL {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ lieDerivConn I W y (B y) (Z y)) x (A x) =
        mlieBracket I W (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConn I W x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I W A x) -
          cov (fun y ↦ cov (mlieBracket I W Z) y (B y)) x (A x) -
          cov (fun y ↦ cov Z y (mlieBracket I W B y)) x (A x) := by
    have hBZ : CMDiff ∞ (T% (fun y ↦ cov Z y (B y))) := cov.contMDiff_apply hB hZ
    have h1 : CMDiff ∞ (T% (mlieBracket I W (fun y ↦ cov Z y (B y)))) :=
      contMDiff_mlieBracket hW hBZ
    have h2 : CMDiff ∞ (T% (fun y ↦ cov (mlieBracket I W Z) y (B y))) :=
      cov.contMDiff_apply hB (contMDiff_mlieBracket hW hZ)
    have h3 : CMDiff ∞ (T% (fun y ↦ cov Z y (mlieBracket I W B y))) :=
      cov.contMDiff_apply (contMDiff_mlieBracket hW hB) hZ
    have hfun : (fun y ↦ lieDerivConn I W y (B y) (Z y)) =
        (mlieBracket I W (fun y ↦ cov Z y (B y)) -
          fun y ↦ cov (mlieBracket I W Z) y (B y)) -
        fun y ↦ cov Z y (mlieBracket I W B y) :=
      funext fun y ↦ lieDerivConn_eq_mlieBracket I hW hB hZ y
    have hsub1 := cov.isCovariantDerivativeOnUniv.sub (x := x)
      ((h1.sub_section h2).mdifferentiableAt (x := x) (by simp))
      (h3.mdifferentiableAt (x := x) (by simp))
    have hsub2 := cov.isCovariantDerivativeOnUniv.sub (x := x)
      (h1.mdifferentiableAt (x := x) (by simp)) (h2.mdifferentiableAt (x := x) (by simp))
    have hL_ABZ := lieDerivConn_eq_mlieBracket I hW hA hBZ x
    rw [hfun, hsub1, sub_apply, hsub2, sub_apply]
    have hsolve : cov (mlieBracket I W (fun y ↦ cov Z y (B y))) x (A x) =
        mlieBracket I W (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConn I W x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I W A x) := by
      rw [hL_ABZ]; abel
    rw [hsolve]
  have hYZ : CMDiff ∞ (T% (fun y ↦ cov Z y (Y y))) := cov.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun y ↦ cov Z y (X y))) := cov.contMDiff_apply hX hZ
  have hX_YZ : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y))) :=
    cov.contMDiff_apply hX hYZ
  have hY_XZ : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y))) :=
    cov.contMDiff_apply hY hXZ
  have hbrXY := contMDiff_mlieBracket hX hY
  have hXY_Z := cov.contMDiff_apply hbrXY hZ
  have hRfun : (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) =
      ((fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) -
        fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) -
      fun y ↦ cov Z y (mlieBracket I X Y y) := by
    funext y; rw [cov.curvatureTensor_apply y hX hY hZ, curvatureOperator_apply]; rfl
  have hbrR : mlieBracket I W (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) x =
      mlieBracket I W (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) x -
        mlieBracket I W (fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) x -
        mlieBracket I W (fun y ↦ cov Z y (mlieBracket I X Y y)) x := by
    rw [hRfun, sub_eq_add_neg, mlieBracket_add_right
        ((hX_YZ.sub_section hY_XZ).mdifferentiableAt (by simp))
        (hXY_Z.neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right, sub_eq_add_neg, mlieBracket_add_right
        (hX_YZ.mdifferentiableAt (by simp)) (hY_XZ.neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right]
    abel
  have hR1 := cov.curvatureTensor_apply x (contMDiff_mlieBracket hW hX) hY hZ
  have hR2 := cov.curvatureTensor_apply x hX (contMDiff_mlieBracket hW hY) hZ
  have hR3 := cov.curvatureTensor_apply x hX hY (contMDiff_mlieBracket hW hZ)
  have hLbr : lieDerivConn I W x (cov Y x (X x)) (Z x) -
      lieDerivConn I W x (cov X x (Y x)) (Z x) =
      lieDerivConn I W x (mlieBracket I X Y x) (Z x) := by
    rw [← lieDerivConn_sub_left,
      (isTorsionFree_iff cov).1 ht (hX.mdifferentiableAt (by simp))
        (hY.mdifferentiableAt (by simp))]
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hleib : mlieBracket I W (mlieBracket I X Y) x =
      mlieBracket I (mlieBracket I W X) Y x + mlieBracket I X (mlieBracket I W Y) x :=
    leibniz_identity_mlieBracket_apply
      (hW.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hX.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hY.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
  have hLbr_eq := lieDerivConn_eq_mlieBracket I hW hbrXY hZ x
  rw [hleib, map_add] at hLbr_eq
  rw [hcovL hX hY, hcovL hY hX, hbrR, hR1, hR2, hR3,
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply]
  have hLsub : lieDerivConn I W x (cov Y x (X x)) (Z x) =
      lieDerivConn I W x (cov X x (Y x)) (Z x) +
        lieDerivConn I W x (mlieBracket I X Y x) (Z x) := by
    rw [← hLbr]; abel
  rw [hLsub, hLbr_eq]; abel

private theorem lichnerowiczOp_eq_sum_inner_deriv_connVariation {ι : Type*} [Fintype ι]
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hsymm : ∀ y (a c : TangentSpace I y), h y a c = h y c a)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {X : ι → Π y : M, TangentSpace I y} (hX : ∀ i, CMDiff ∞ (T% (X i)))
    (hXx : ∀ i, X i x = b i)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    lichnerowiczOp I h x b (Y x) (Z x) =
      ∑ i, inner ℝ (b i)
        ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X i x) -
            connVariation h x (leviCivitaConnection I M Y x (X i x)) (Z x) -
            connVariation h x (Y x) (leviCivitaConnection I M Z x (X i x))) -
          (leviCivitaConnection I M (fun y ↦ connVariation h y (X i y) (Z y)) x (Y x) -
            connVariation h x (leviCivitaConnection I M (X i) x (Y x)) (Z x) -
            connVariation h x (X i x) (leviCivitaConnection I M Z x (Y x)))) := by
  have hterm (i : ι) :
      inner ℝ (b i)
        ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X i x) -
            connVariation h x (leviCivitaConnection I M Y x (X i x)) (Z x) -
            connVariation h x (Y x) (leviCivitaConnection I M Z x (X i x))) -
          (leviCivitaConnection I M (fun y ↦ connVariation h y (X i y) (Z y)) x (Y x) -
            connVariation h x (leviCivitaConnection I M (X i) x (Y x)) (Z x) -
            connVariation h x (X i x) (leviCivitaConnection I M Z x (Y x)))) =
        (1 / 2 : ℝ) *
          ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Y x) (Z x) (b i) +
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Z x) (Y x) (b i) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (b i) (Y x) (Z x) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (Y x) (Z x) (b i) (b i)) := by
    rw [hXx i, inner_sub_right, real_inner_comm _ (b i), real_inner_comm _ (b i)]
    have h1 := two_mul_inner_deriv_connVariation hh hY hZ x (b i) (b i)
    have h2 := two_mul_inner_deriv_connVariation hh (hX i) hZ x (Y x) (b i)
    rw [hXx i] at h2
    have hsym_cancel := secondCovariantDerivative_bilinTensor_comm_args hsymm hh x
      (Y x) (b i) (Z x) (b i)
    linarith
  have hricci_term (a c : TangentSpace I x) :
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (b i) a c (b i) =
        ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            a (b i) c (b i) +
          ∑ j, (leviCivitaConnection I M).ricciTensor x a (b j) * h x c (b j) -
          ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) a c (b j) *
            h x (b i) (b j) := by
    have hstep (i : ι) :
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (b i) a c (b i) =
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              a (b i) c (b i) -
            h x ((leviCivitaConnection I M).curvatureTensor x (b i) a c) (b i) -
            h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) := by
      have hsw := secondCovariantDerivative_bilinTensor_sub_swap I M hh x (b i) a c (b i)
      linarith
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hR1 : ∑ i, h x ((leviCivitaConnection I M).curvatureTensor x (b i) a c) (b i) =
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) a c (b j) *
          h x (b i) (b j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x (b i) a c)]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm _ (b j), hsymm x (b j) (b i),
        ← (leviCivitaConnection I M).riemannCurvatureTensor_apply]
    have hR2 : ∑ i, h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) =
        -∑ j, (leviCivitaConnection I M).ricciTensor x a (b j) * h x c (b j) := by
      have hterm2 (i : ι) :
          h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) =
            ∑ j, -((leviCivitaConnection I M).riemannCurvatureTensor x (b i) a (b j) (b i)) *
              h x c (b j) := by
        conv_lhs => rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i))]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hanti := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
          (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
          x (b i) a (b i) (b j)
        rw [real_inner_comm _ (b j),
          ← (leviCivitaConnection I M).riemannCurvatureTensor_apply, hanti]
      simp_rw [hterm2]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b a (b j),
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hR1, hR2]; ring
  have hRm_symm :
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Z x) (Y x) (b j) *
          h x (b i) (b j) =
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Y x) (Z x) (b j) *
          h x (b i) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have ht0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
    have hswap := IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (leviCivitaConnection I M) hmc ht0 x (b j) (Z x) (Y x) (b i)
    have ha1 := (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x
      (Y x) (b i) (b j) (Z x)
    have ha2 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) hmc x (b i) (Y x) (b j) (Z x)
    rw [hsymm x (b j) (b i)]
    have heq : (leviCivitaConnection I M).riemannCurvatureTensor x (b j) (Z x) (Y x) (b i) =
        (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Y x) (Z x) (b j) := by
      linarith
    rw [heq]
  have hlap : ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
        (b i) (b i) (Y x) (Z x) = bilinTensorLaplacian I M h x (Y x) (Z x) := by
    rw [bilinTensorLaplacian_eq_sum I M h x b]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have hhess := hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh x b (Y x) (Z x)
  rw [lichnerowiczOp]
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hricci_term (Y x) (Z x), hricci_term (Z x) (Y x), hRm_symm, hlap, ← hhess]
  ring

/-- **Lichnerowicz first variation on a Lie derivative metric perturbation**:
for any smooth vector field `W`, evaluating the Lichnerowicz Ricci-variation operator at
`h = lieDerivMetricBilin I W` produces `lieDerivRicci I W x v w`. -/
theorem lichnerowicz_lieDerivMetricBilin {ι : Type*} [Fintype ι]
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    -(1 / 2 : ℝ) * bilinTensorLaplacian I M (lieDerivMetricBilin I W) x v w -
      (1 / 2 : ℝ) * hessian I
        (fun y ↦ TauCeti.bilinFormTrace
          (ContinuousLinearMap.toLinearMap₁₂ (lieDerivMetricBilin I W y))) x v w +
      (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) (lieDerivMetricBilin I W) x v (b i) w (b i) +
      (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) (lieDerivMetricBilin I W) x w (b i) v (b i) +
      (1 / 2 : ℝ) * ∑ j,
        ((leviCivitaConnection I M).ricciTensor x v (b j) * lieDerivMetricBilin I W x w (b j) +
          (leviCivitaConnection I M).ricciTensor x w (b j) * lieDerivMetricBilin I W x v (b j)) -
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
        lieDerivMetricBilin I W x (b i) (b j) =
      lieDerivRicci I W x v w := by
  let h := lieDerivMetricBilin I W
  set cov := leviCivitaConnection I M
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_bilinTensorSection_lieDerivMetricBilin I hW
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I)
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  choose X hX hXx using fun i : ι ↦ exists_contMDiff_section_eq I E ∞ (b i)
  change lichnerowiczOp I h x b (Y x) (Z x) = _
  rw [lichnerowiczOp_eq_sum_inner_deriv_connVariation I hh (lieDerivMetricBilin_comm I W)
    x b hX hXx hY hZ]
  have hterm (i : ι) :
      inner ℝ (b i)
        ((cov (fun y ↦ connVariation h y (Y y) (Z y)) x (X i x) -
            connVariation h x (cov Y x (X i x)) (Z x) -
            connVariation h x (Y x) (cov Z x (X i x))) -
          (cov (fun y ↦ connVariation h y (X i y) (Z y)) x (Y x) -
            connVariation h x (cov (X i) x (Y x)) (Z x) -
            connVariation h x (X i x) (cov Z x (Y x)))) =
        inner ℝ (b i) (cov.derivCurvatureTensor cov x (W x) (b i) (Y x) (Z x)) -
          inner ℝ (b i) (cov W x (cov.curvatureTensor x (b i) (Y x) (Z x))) +
          inner ℝ (b i) (cov.curvatureTensor x (cov W x (b i)) (Y x) (Z x)) +
          inner ℝ (b i) (cov.curvatureTensor x (b i) (cov W x (Y x)) (Z x)) +
          inner ℝ (b i) (cov.curvatureTensor x (b i) (Y x) (cov W x (Z x))) := by
    have hfun1 : (fun y ↦ connVariation h y (Y y) (Z y)) =
        fun y ↦ lieDerivConn I W y (Y y) (Z y) :=
      funext fun y ↦ connVariation_lieDerivMetricBilin I hW y (Y y) (Z y)
    have hfun2 : (fun y ↦ connVariation h y (X i y) (Z y)) =
        fun y ↦ lieDerivConn I W y (X i y) (Z y) :=
      funext fun y ↦ connVariation_lieDerivMetricBilin I hW y (X i y) (Z y)
    rw [hfun1, hfun2, connVariation_lieDerivMetricBilin I hW,
      connVariation_lieDerivMetricBilin I hW, connVariation_lieDerivMetricBilin I hW,
      connVariation_lieDerivMetricBilin I hW,
      sub_covDeriv_lieDerivConn_eq_lieDerivCurvature I hW (hX i) hY hZ x]
    have hR_sm : CMDiff ∞ (T% (fun y ↦ cov.curvatureTensor y (X i y) (Y y) (Z y))) := by
      have hYZ : CMDiff ∞ (T% (fun y ↦ cov Z y (Y y))) := cov.contMDiff_apply hY hZ
      have hXiZ : CMDiff ∞ (T% (fun y ↦ cov Z y (X i y))) := cov.contMDiff_apply (hX i) hZ
      have hbr : CMDiff ∞ (T% (mlieBracket I (X i) Y)) := contMDiff_mlieBracket (hX i) hY
      have h1 : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X i y))) :=
        cov.contMDiff_apply (hX i) hYZ
      have h2 : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (X i z)) y (Y y))) :=
        cov.contMDiff_apply hY hXiZ
      have h3 : CMDiff ∞ (T% (fun y ↦ cov Z y (mlieBracket I (X i) Y y))) :=
        cov.contMDiff_apply hbr hZ
      refine ((h1.sub_section h2).sub_section h3).congr fun y ↦ ?_
      exact TotalSpace.ext rfl (heq_of_eq
        (by rw [cov.curvatureTensor_apply y (hX i) hY hZ, curvatureOperator_apply]; rfl))
    have hbrR := ((isTorsionFree_iff cov).1 ht ((hW x).mdifferentiableAt (by simp))
      ((hR_sm x).mdifferentiableAt (by simp))).symm
    have hbrX := ((isTorsionFree_iff cov).1 ht ((hW x).mdifferentiableAt (by simp))
      ((hX i x).mdifferentiableAt (by simp))).symm
    have hbrY := ((isTorsionFree_iff cov).1 ht ((hW x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp))).symm
    have hbrZ := ((isTorsionFree_iff cov).1 ht ((hW x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp))).symm
    have hderivR := cov.derivCurvatureTensor_apply (covT := cov) x (W x) (hX i) hY hZ
    have hcurv_eq : curvatureOperator cov (X i) Y Z =
        fun y ↦ cov.curvatureTensor y (X i y) (Y y) (Z y) :=
      funext fun y ↦ (cov.curvatureTensor_apply y (hX i) hY hZ).symm
    rw [hcurv_eq] at hderivR
    have hvec :
        mlieBracket I W (fun y ↦ cov.curvatureTensor y (X i y) (Y y) (Z y)) x -
          cov.curvatureTensor x (mlieBracket I W (X i) x) (Y x) (Z x) -
          cov.curvatureTensor x (X i x) (mlieBracket I W Y x) (Z x) -
          cov.curvatureTensor x (X i x) (Y x) (mlieBracket I W Z x) =
        cov.derivCurvatureTensor cov x (W x) (X i x) (Y x) (Z x) -
          cov W x (cov.curvatureTensor x (X i x) (Y x) (Z x)) +
          cov.curvatureTensor x (cov W x (X i x)) (Y x) (Z x) +
          cov.curvatureTensor x (X i x) (cov W x (Y x)) (Z x) +
          cov.curvatureTensor x (X i x) (Y x) (cov W x (Z x)) := by
      rw [hbrR, hbrX, hbrY, hbrZ, hderivR]
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [hvec, hXx i, inner_add_right, inner_add_right, inner_add_right, inner_sub_right]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel :
      ∑ i, inner ℝ (b i) (cov W x (cov.curvatureTensor x (b i) (Y x) (Z x))) =
        ∑ i, inner ℝ (b i) (cov.curvatureTensor x (cov W x (b i)) (Y x) (Z x)) := by
    have hL :
        ∑ i, inner ℝ (b i) (cov W x (cov.curvatureTensor x (b i) (Y x) (Z x))) =
          ∑ i, ∑ j, inner ℝ (b j) (cov.curvatureTensor x (b i) (Y x) (Z x)) *
            inner ℝ (b i) (cov W x (b j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' (cov.curvatureTensor x (b i) (Y x) (Z x))]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    have hR :
        ∑ i, inner ℝ (b i) (cov.curvatureTensor x (cov W x (b i)) (Y x) (Z x)) =
          ∑ i, ∑ j, inner ℝ (b j) (cov W x (b i)) *
            inner ℝ (b i) (cov.curvatureTensor x (b j) (Y x) (Z x)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' (cov W x (b i))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
        inner_smul_right]
    rw [hL, hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [cov.sum_inner_derivCurvatureTensor_eq_derivRicciTensor x b (Y x) (Z x) (W x),
    ← cov.ricciTensor_eq_sum_inner x b (cov W x (Y x)) (Z x),
    ← cov.ricciTensor_eq_sum_inner x b (Y x) (cov W x (Z x)), hcancel, lieDerivRicci_def]
  ring

private theorem sum_lichnerowiczOp_sub_inner_eq_scalarVarOp {ι : Type*} [Fintype ι]
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ k, lichnerowiczOp I h x b (b k) (b k)) - bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      scalarVarOp I h x b := by
  have hRm_cancel :
      ∑ k, ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor
            x (b i) (b k) (b k) (b j) * h x (b i) (b j) =
        ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_riemannCurvatureTensor_diag I x b (b i) (b j)]
  have hlap_tr := sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M hh x b
  have hhess_tr := laplaceBeltrami_eq_sum_hessian I
    (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x b
  dsimp only [lichnerowiczOp, scalarVarOp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlap_tr, ← hhess_tr, hRm_cancel]
  ring

/-- **First variation of scalar curvature on a Lie derivative metric perturbation**:
for any smooth vector field `W`, evaluating Besse's scalar-curvature variation operator at
`h = lieDerivMetricBilin I W` produces `d(Scal)_x (W x)`. -/
theorem scalarVariation_lieDerivMetricBilin {ι : Type*} [Fintype ι]
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    -laplaceBeltrami I
        (fun y ↦ TauCeti.bilinFormTrace
          (ContinuousLinearMap.toLinearMap₁₂ (lieDerivMetricBilin I W y))) x +
      ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) (lieDerivMetricBilin I W) x (b i) (b j) (b i) (b j) -
      bilinTensorInner I M (ricciTensorCLM I M x) (lieDerivMetricBilin I W x) =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x (W x) := by
  let h := lieDerivMetricBilin I W
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_bilinTensorSection_lieDerivMetricBilin I hW
  change scalarVarOp I h x b = _
  rw [← sum_lichnerowiczOp_sub_inner_eq_scalarVarOp I hh x b]
  have hlich (k : ι) : lichnerowiczOp I h x b (b k) (b k) = lieDerivRicci I W x (b k) (b k) :=
    lichnerowicz_lieDerivMetricBilin I hW x b (b k) (b k)
  simp_rw [hlich, lieDerivRicci_def]
  simp only [Finset.sum_add_distrib]
  have hscal :=
    (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b (W x)
  have hinner :
      bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
        ∑ k, (leviCivitaConnection I M).ricciTensor x (leviCivitaConnection I M W x (b k)) (b k) +
          ∑ k, (leviCivitaConnection I M).ricciTensor x (b k)
            (leviCivitaConnection I M W x (b k)) := by
    rw [bilinTensorInner_eq_sum I M b]
    simp only [h, ricciTensorCLM_apply, lieDerivMetricBilin_apply, mul_add,
      Finset.sum_add_distrib]
    have h1 :
        ∑ k, ∑ j, (leviCivitaConnection I M).ricciTensor x (b k) (b j) *
            inner ℝ (leviCivitaConnection I M W x (b k)) (b j) =
          ∑ k, (leviCivitaConnection I M).ricciTensor x (b k)
            (leviCivitaConnection I M W x (b k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [← b.sum_repr' (leviCivitaConnection I M W x (b k))]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; ring
    have h2 :
        ∑ k, ∑ j, (leviCivitaConnection I M).ricciTensor x (b k) (b j) *
            inner ℝ (b k) (leviCivitaConnection I M W x (b j)) =
          ∑ j, (leviCivitaConnection I M).ricciTensor x
            (leviCivitaConnection I M W x (b j)) (b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_rhs => rw [← b.sum_repr' (leviCivitaConnection I M W x (b j))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  rw [hscal, hinner]; ring

end LieDerivGaugeCalculus

/-! ### 3. Section 5, Theorem 1: DeTurck-Modified Extended Ricci Flow Evolution Equations -/

section DeTurckFlowEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem lichnerowiczOp_add {ι : Type*} [Fintype ι]
    {h₁ h₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh₁ : CMDiff ∞ (bilinTensorSection I M h₁))
    (hh₂ : CMDiff ∞ (bilinTensorSection I M h₂))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    lichnerowiczOp I (h₁ + h₂) x b v w =
      lichnerowiczOp I h₁ x b v w + lichnerowiczOp I h₂ x b v w := by
  have hh : CMDiff ∞ (bilinTensorSection I M (h₁ + h₂)) := hh₁.add_section hh₂
  have h2_add (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (h₁ + h₂) x a c d f =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h₁ x a c d f +
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h₂ x a c d f :=
    congrArg (fun L ↦ L a c d f)
      ((bilinTensorConn I M).secondCovariantDerivative_add (leviCivitaConnection I M) hh₁ hh₂ x)
  have hlap_add : bilinTensorLaplacian I M (h₁ + h₂) x v w =
      bilinTensorLaplacian I M h₁ x v w + bilinTensorLaplacian I M h₂ x v w := by
    rw [bilinTensorLaplacian_eq_sum I M (h₁ + h₂) x b, bilinTensorLaplacian_eq_sum I M h₁ x b,
      bilinTensorLaplacian_eq_sum I M h₂ x b]
    simp only [FunLike.coe_sum, Finset.sum_apply, h2_add, Finset.sum_add_distrib]
  have hhess_add :
      hessian I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ ((h₁ + h₂) y)))
          x v w =
        hessian I (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h₁ y)))
          x v w +
        hessian I (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h₂ y)))
          x v w := by
    rw [hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh x b v w,
      hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh₁ x b v w,
      hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh₂ x b v w]
    simp only [h2_add, Finset.sum_add_distrib]
  dsimp only [lichnerowiczOp]
  rw [hlap_add, hhess_add]
  simp only [h2_add, Pi.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem scalarVarOp_add {ι : Type*} [Fintype ι]
    {h₁ h₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh₁ : CMDiff ∞ (bilinTensorSection I M h₁))
    (hh₂ : CMDiff ∞ (bilinTensorSection I M h₂))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    scalarVarOp I (h₁ + h₂) x b = scalarVarOp I h₁ x b + scalarVarOp I h₂ x b := by
  have hh : CMDiff ∞ (bilinTensorSection I M (h₁ + h₂)) := hh₁.add_section hh₂
  have h2_add (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (h₁ + h₂) x a c d f =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h₁ x a c d f +
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h₂ x a c d f :=
    congrArg (fun L ↦ L a c d f)
      ((bilinTensorConn I M).secondCovariantDerivative_add (leviCivitaConnection I M) hh₁ hh₂ x)
  have hlap_add :
      laplaceBeltrami I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ ((h₁ + h₂) y))) x =
        laplaceBeltrami I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h₁ y))) x +
        laplaceBeltrami I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h₂ y))) x := by
    rw [← sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M hh x b,
      ← sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M hh₁ x b,
      ← sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M hh₂ x b,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bilinTensorLaplacian_eq_sum I M (h₁ + h₂) x b, bilinTensorLaplacian_eq_sum I M h₁ x b,
      bilinTensorLaplacian_eq_sum I M h₂ x b]
    simp only [FunLike.coe_sum, Finset.sum_apply, h2_add, Finset.sum_add_distrib]
  have hinner_add :
      bilinTensorInner I M (ricciTensorCLM I M x) ((h₁ + h₂) x) =
        bilinTensorInner I M (ricciTensorCLM I M x) (h₁ x) +
        bilinTensorInner I M (ricciTensorCLM I M x) (h₂ x) := by
    rw [bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b,
      bilinTensorInner_eq_sum I M b]
    simp only [Pi.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
  simp only [scalarVarOp, h2_add, hlap_add, hinner_add, Finset.sum_add_distrib]
  ring

private theorem scalarVarOp_neg_two_extendedRicciTensor {ι : Type*} [Fintype ι]
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    scalarVarOp I ((-2 : ℝ) • extendedRicciTensor I Φ) x b =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        4 * (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) -
        2 * hessianNormSq I Φ x +
        2 * laplaceBeltrami I Φ x ^ 2 := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I Φ
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦ)
  change scalarVarOp I h x b = _
  rw [← sum_lichnerowiczOp_sub_inner_eq_scalarVarOp I hh x b]
  simp_rw [h, lichnerowiczOp_neg_two_extendedRicciTensor I hΦ x b]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlapR : ∑ k, bilinTensorLaplacian I M (ricciTensorCLM I M) x (b k) (b k) =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    have htr : (fun y ↦ TauCeti.bilinFormTrace
        (ContinuousLinearMap.toLinearMap₁₂ (ricciTensorCLM I M y))) =
        (leviCivitaConnection I M).scalarCurvature := by
      funext y
      let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
      rw [TauCeti.bilinFormTrace_eq_sum _ by_,
        (leviCivitaConnection I M).scalarCurvature_eq_sum y by_]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ricciTensorCLM_apply]
    simpa only [htr] using
      sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M (contMDiff_ricciTensorCLM I M) x b
  have hRm_ric :
      ∑ k, ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (b k) (b k) (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_riemannCurvatureTensor_diag I x b (b i) (b j)]
  have hhess_sq : ∑ k, ∑ i, hessian I Φ x (b k) (b i) * hessian I Φ x (b k) (b i) =
      hessianNormSq I Φ x := by
    rw [hessianNormSq_eq_sum I Φ x b]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hric_grad :
      ∑ i, ∑ j, mvfderiv I Φ x (b i) *
          (mvfderiv I Φ x (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j)) =
        (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) := by
    conv_rhs => rw [mgradient_eq_sum_mvfderiv I Φ x b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
      x (b i) (b j)]
  have hinner_S : bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      -2 * bilinTensorNormSq I M (ricciTensorCLM I M x) +
        2 * (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b]
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, extendedRicciTensor_apply,
      ricciTensorCLM_apply]
    rw [← hric_grad]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlapR, hRm_ric, sum_riemannCurvatureTensor_diag I x b, hhess_sq,
    ← laplaceBeltrami_eq_sum_hessian I Φ x b, hinner_S]
  ring

private lemma IsSmoothDeTurckExtendedRicciFlowOn.deriv_g_congr [I.Boundaryless]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hg : IsSmoothDeTurckExtendedRicciFlowOn g₀ g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (y : M) (a c : TangentSpace I y) :
    HasDerivAt (fun r ↦ (g r).inner y a c)
      (((-2 : ℝ) • extendedRicciTensor I (Φ t) +
        lieDerivMetricBilin I (deTurckField (g t) g₀)) y a c) t := by
  have hd := hg.deriv_g t ht y a c
  have hW_md : MDiffAt (T% (deTurckField (g t) g₀)) y :=
    (contMDiff_deTurckField (g t) g₀ y).mdifferentiableAt (by simp)
  have heq :
      (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
             let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
             extendedRicciTensor I (Φ t) y a c) +
        lieDerivMetric (g t) (deTurckField (g t) g₀) y a c) =
      (((-2 : ℝ) • extendedRicciTensor I (Φ t) +
        lieDerivMetricBilin I (deTurckField (g t) g₀)) y a c) := by
    rw [let_bundle_congr' I (g t) hgt (fun [RiemannianBundle _]
        [IsContMDiffRiemannianBundle I ∞ E _] ↦ extendedRicciTensor I (Φ t) y a c),
      lieDerivMetric_eq_lieDerivMetricBilin I (g t) hgt hW_md a c]
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
  rwa [heq] at hd

/-- **Section 5, Theorem 1 (repaired Ricci evolution under DeTurck-modified extended Ricci flow)**:
under `∂_t g = -2 (Ric - dΦ ⊗ dΦ) + ℒ_W g`, `∂_t Φ = Δ Φ + dΦ(W)` with `W = deTurckField (g t) g₀`,
`∂_t Ric(v, w) = (Δ Ric)(v, w) + 2 ∑_{i,j} Rm(b_i, v, w, b_j) Ric(b_i, b_j)`
`  - 2 ∑_j Ric(v, b_j) Ric(w, b_j) - 2 Rm(∇Φ, v, w, ∇Φ)`
`  + 2 (Δ Φ) Hess Φ(v, w) - 2 ∑_i Hess Φ(v, b_i) Hess Φ(w, b_i) + (ℒ_W Ric)(v, w)`. -/
theorem IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_ricciTensor [I.Boundaryless]
    {ι : Type*} [Fintype ι]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : IsSmoothDeTurckExtendedRicciFlowOn g₀ g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) -
        2 * (leviCivitaConnection I M).riemannCurvatureTensor x
          (mgradient I (Φ t) x) v w (mgradient I (Φ t) x) +
        2 * laplaceBeltrami I (Φ t) x * hessian I (Φ t) x v w -
        2 * ∑ i, hessian I (Φ t) x v (b i) * hessian I (Φ t) x w (b i) +
        lieDerivRicci I (deTurckField (g t) g₀) x v w) t := by
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  have hW : CMDiff ∞ (T% (deTurckField (g t) g₀)) := contMDiff_deTurckField (g t) g₀
  let h₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  let h₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    lieDerivMetricBilin I (deTurckField (g t) g₀)
  have hh₁ : CMDiff ∞ (bilinTensorSection I M h₁) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦt)
  have hh₂ : CMDiff ∞ (bilinTensorSection I M h₂) :=
    contMDiff_bilinTensorSection_lieDerivMetricBilin I hW
  have hh : CMDiff ∞ (bilinTensorSection I M (h₁ + h₂)) := hh₁.add_section hh₂
  have hlich : HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (lichnerowiczOp I (h₁ + h₂) x b v w) t :=
    hasDerivAt_ricci_variation hU hg.smooth_g ht hgt hh (hg.deriv_g_congr ht hgt) x b v w
  have h2 : lichnerowiczOp I h₂ x b v w = lieDerivRicci I (deTurckField (g t) g₀) x v w :=
    lichnerowicz_lieDerivMetricBilin I hW x b v w
  rw [lichnerowiczOp_add hh₁ hh₂ x b v w,
    lichnerowiczOp_neg_two_extendedRicciTensor I hΦt x b v w, h2] at hlich
  exact hlich

/-- **Section 5, Theorem 1 Eq. (4) (scalar curvature evolution under DeTurck-modified extended
Ricci flow)**:
`∂_t R = Δ R + 2 |Ric|² - 4 Ric(∇Φ, ∇Φ) - 2 |∇² Φ|² + 2 (Δ Φ)² + dR(W)`. -/
theorem IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_scalarCurvature [I.Boundaryless]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : IsSmoothDeTurckExtendedRicciFlowOn g₀ g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        4 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2 +
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x (deTurckField (g t) g₀ x)) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  have hW : CMDiff ∞ (T% (deTurckField (g t) g₀)) := contMDiff_deTurckField (g t) g₀
  let h₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  let h₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    lieDerivMetricBilin I (deTurckField (g t) g₀)
  have hh₁ : CMDiff ∞ (bilinTensorSection I M h₁) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦt)
  have hh₂ : CMDiff ∞ (bilinTensorSection I M h₂) :=
    contMDiff_bilinTensorSection_lieDerivMetricBilin I hW
  have hh : CMDiff ∞ (bilinTensorSection I M (h₁ + h₂)) := hh₁.add_section hh₂
  have hscal : HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (scalarVarOp I (h₁ + h₂) x b) t :=
    hasDerivAt_scalarCurvature_variation hU hg.smooth_g ht hgt hh
      (hg.deriv_g_congr ht hgt) x b
  have h2 : scalarVarOp I h₂ x b =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x (deTurckField (g t) g₀ x) :=
    scalarVariation_lieDerivMetricBilin I hW x b
  rw [scalarVarOp_add hh₁ hh₂ x b,
    scalarVarOp_neg_two_extendedRicciTensor hΦt x b, h2] at hscal
  exact hscal

end DeTurckFlowEvolution

end Papers.arxiv_2411_03353
