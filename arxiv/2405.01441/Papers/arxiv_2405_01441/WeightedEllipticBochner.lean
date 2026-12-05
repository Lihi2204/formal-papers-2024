module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.WeightedSobolev
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Weighted Drift-Laplacian and Smooth Bochner $H^2(\mu)$ Coercivity

Weighted drift-Laplacian $L\eta := -\Delta\eta + \langle \nabla\phi, \nabla\eta \rangle$
under $d\mu = e^{-\phi}\,dx$, weighted integration by parts, and smooth weighted Reilly--Bochner
$H^2(\mu)$ coercivity under $\phi \in C^2(\mathbb{R}^n)$ satisfying
$\|\nabla^2\phi\|_{\mathrm{HS}}^2 \le \varepsilon \|\nabla\phi\|^2 + C_\varepsilon$ and
`Measure.PoincareInequality μ C_P`, supporting Proposition 1 Part B of Thomas A. Courtade and
Max Fathi, *Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.weightedEllipticOp`: weighted drift-Laplacian
  $L\eta = -\Delta\eta + \langle \nabla\phi, \nabla\eta \rangle$.
- `Papers.arxiv_2405_01441.integral_mul_weightedEllipticOp`,
  `Papers.arxiv_2405_01441.integral_weightedEllipticOp_eq_zero`: weighted integration by parts
  $\int \zeta (L\eta)\,d\mu = \int \langle \nabla\zeta, \nabla\eta \rangle\,d\mu$ and centering.
- `Papers.arxiv_2405_01441.smooth_weighted_bochner_identity`,
  `Papers.arxiv_2405_01441.exists_bochner_h2_coercivity`: smooth weighted Reilly--Bochner
  identity and $H^2(\mu)$ coercivity under $\phi \in C^2$.

## Source correspondence

- `main.tex`, Proposition 1 (`lines 109--113`), citing
  Carrapatoso--Dolbeault--Hérau--Mischler--Mouhot `[CDHMM, Theorem 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

private lemma hasCompactSupport_of_zero_off {α β : Type*} [TopologicalSpace α] [T2Space α]
    [Zero β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
    by_contra fun hxK ↦ hx (hf x hxK)

/-! ### 1. Weighted Drift-Laplacian and Integration by Parts -/

/-- Weighted drift-Laplacian $L\eta(x) := -\Delta\eta(x) + \langle \nabla\phi(x), \nabla\eta(x)
\rangle$ associated with the probability measure $d\mu = e^{-\phi}\,dx$. -/
def weightedEllipticOp {n : ℕ}
    (φ η : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Δ η x + ⟪gradient φ x, gradient η x⟫_ℝ

@[simp]
theorem weightedEllipticOp_apply {n : ℕ}
    (φ η : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedEllipticOp φ η x = -Δ η x + ⟪gradient φ x, gradient η x⟫_ℝ := by
  rfl

private lemma laplacian_eq_trace_fderiv_gradient {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ (gradient u) x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap) := by
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

/-- Trace representation $L\eta(x) = -\mathrm{Tr}(D(\nabla\eta)(x)) + \langle \nabla\phi(x),
\nabla\eta(x) \rangle$. -/
theorem weightedEllipticOp_eq_neg_trace_add {n : ℕ}
    (φ η : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedEllipticOp φ η x =
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (gradient η) x).toLinearMap +
        ⟪gradient φ x, gradient η x⟫_ℝ := by
  rw [weightedEllipticOp_apply, laplacian_eq_trace_fderiv_gradient]

private lemma contDiff_gradient_of_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) :
    ContDiff ℝ k (gradient u) :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hu.fderiv_right (m := k) (by norm_cast))

private lemma contDiff_laplacian_of_add_two {n : ℕ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k + 2) u) :
    ContDiff ℝ k (fun x ↦ Δ u x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgu : ContDiff ℝ (k + 1) (gradient u) := contDiff_gradient_of_succ hu
  have hfgu : ContDiff ℝ k (fderiv ℝ (gradient u)) :=
    hgu.fderiv_right (m := k) (by norm_cast)
  have heq : (fun x : E ↦ Δ u x) =
      fun x ↦ ∑ i : Fin n, ⟪b i, fderiv ℝ (gradient u) x (b i)⟫_ℝ := by
    funext x
    rw [laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient u) x).toLinearMap b]
    rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.inner ℝ (hfgu.clm_apply contDiff_const)

private lemma hasCompactSupport_gradient_of {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (gradient u) :=
  hasCompactSupport_of_zero_off (hu.fderiv ℝ).isCompact fun x hx ↦ by
    have hf0 : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [gradient, hf0]

private lemma hasCompactSupport_laplacian_of {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ Δ u x) := by
  have hg := (hasCompactSupport_gradient_of hu).fderiv ℝ
  refine hasCompactSupport_of_zero_off hg.isCompact fun x hx ↦ ?_
  have hf0 : fderiv ℝ (gradient u) x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [laplacian_eq_trace_fderiv_gradient, hf0]
  simp

/-- Symmetry of the gradient Hessian `fderiv ℝ (gradient u) x` for $C^2$ scalar functions. -/
private lemma inner_fderiv_gradient_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (gradient u) x w⟫_ℝ := by
  let toDualInv := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgu : DifferentiableAt ℝ (gradient u) x :=
    (toDualInv.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by decide))).differentiableAt one_ne_zero
  have hfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hlhs : ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
    have h1 : HasFDerivAt (fun y ↦ ⟪w, gradient u y⟫_ℝ)
        ((innerSL ℝ w).comp (fderiv ℝ (gradient u) x)) x :=
      (innerSL ℝ w).hasFDerivAt.comp x hgu.hasFDerivAt
    have h1' : HasFDerivAt (fun y ↦ fderiv ℝ u y w)
        ((innerSL ℝ w).comp (fderiv ℝ (gradient u) x)) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [real_inner_comm, inner_gradient_left])
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfu.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using
      congrArg (fun L ↦ L v) (h1'.unique h2)
  have hrhs : ⟪v, fderiv ℝ (gradient u) x w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x w v := by
    have h1 : HasFDerivAt (fun y ↦ ⟪v, gradient u y⟫_ℝ)
        ((innerSL ℝ v).comp (fderiv ℝ (gradient u) x)) x :=
      (innerSL ℝ v).hasFDerivAt.comp x hgu.hasFDerivAt
    have h1' : HasFDerivAt (fun y ↦ fderiv ℝ u y v)
        ((innerSL ℝ v).comp (fderiv ℝ (gradient u) x)) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [real_inner_comm, inner_gradient_left])
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfu.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      congrArg (fun L ↦ L w) (h1'.unique h2)
  rw [hlhs, hrhs]
  exact (hu.isSymmSndFDerivAt (by simp)).eq v w

/-- **Weighted integration by parts for `weightedEllipticOp`**: under $d\mu = e^{-\phi}\,dx$ with
$\phi \in C^1$, $\zeta \in C^1$, $\eta \in C^2$, and compact support of either $\zeta$ or $\eta$,
$$\int \zeta(x)\, L\eta(x)\,d\mu = \int \langle \nabla\zeta(x), \nabla\eta(x) \rangle\,d\mu.$$ -/
theorem integral_mul_weightedEllipticOp {n : ℕ}
    {φ ζ η : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (hζ : ContDiff ℝ 1 ζ) (hη : ContDiff ℝ 2 η)
    (hsupp : HasCompactSupport ζ ∨ HasCompactSupport η) :
    ∫ x, ζ x * weightedEllipticOp φ η x ∂μ =
      ∫ x, ⟪gradient ζ x, gradient η x⟫_ℝ ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgradη_cd : ContDiff ℝ 1 (gradient η) := contDiff_gradient_of_succ hη
  have hΔη_cont : Continuous (fun x ↦ Δ η x) := (contDiff_laplacian_of_add_two hη).continuous
  have hgradζ_cont : Continuous (gradient ζ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hζ.continuous_fderiv one_ne_zero)
  have hgradφ_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨K, hK, hK_zero⟩ : ∃ K : Set E, IsCompact K ∧
      ∀ x ∉ K, (ζ x = 0 ∧ gradient ζ x = 0) ∨
        (gradient η x = 0 ∧ fderiv ℝ (gradient η) x = 0) := by
    rcases hsupp with hζc | hηc
    · refine ⟨tsupport ζ ∪ tsupport (gradient ζ),
        hζc.isCompact.union (hasCompactSupport_gradient_of hζc).isCompact,
        fun x hx ↦ Or.inl ⟨?_, ?_⟩⟩
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_union_left _ h)
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_union_right _ h)
    · refine ⟨tsupport (gradient η) ∪ tsupport (fderiv ℝ (gradient η)),
        (hasCompactSupport_gradient_of hηc).isCompact.union
          ((hasCompactSupport_gradient_of hηc).fderiv ℝ).isCompact,
        fun x hx ↦ Or.inr ⟨?_, ?_⟩⟩
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_union_left _ h)
      · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_union_right _ h)
  have hg_cd (i : Fin n) : ContDiff ℝ 1 (fun x ↦ ζ x * ⟪gradient η x, b i⟫_ℝ) :=
    hζ.mul (hgradη_cd.inner ℝ contDiff_const)
  have hg_supp (i : Fin n) : HasCompactSupport (fun x ↦ ζ x * ⟪gradient η x, b i⟫_ℝ) :=
    hasCompactSupport_of_zero_off hK fun x hx ↦ by
      rcases hK_zero x hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hfderiv_g (i : Fin n) (x : E) :
      fderiv ℝ (fun y ↦ ζ y * ⟪gradient η y, b i⟫_ℝ) x (b i) =
        ⟪gradient ζ x, b i⟫_ℝ * ⟪gradient η x, b i⟫_ℝ +
          ζ x * ⟪b i, fderiv ℝ (gradient η) x (b i)⟫_ℝ := by
    have hd1 : HasFDerivAt ζ (fderiv ℝ ζ x) x :=
      (hζ.differentiable one_ne_zero x).hasFDerivAt
    have hd2' : HasFDerivAt (fun y ↦ ⟪b i, gradient η y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient η) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hgradη_cd.differentiable one_ne_zero x).hasFDerivAt)
    have hd2 : HasFDerivAt (fun y ↦ ⟪gradient η y, b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient η) x)) x := by
      simpa only [real_inner_comm (b i)] using hd2'
    change fderiv ℝ (ζ * fun y ↦ ⟪gradient η y, b i⟫_ℝ) x (b i) = _
    rw [(hd1.mul hd2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← inner_gradient_left (f := ζ), real_inner_comm (b i) (gradient η x)]
    ring
  have hibp (i : Fin n) :
      ∫ x, fderiv ℝ (fun y ↦ ζ y * ⟪gradient η y, b i⟫_ℝ) x (b i) ∂μ =
        ∫ x, (ζ x * ⟪gradient η x, b i⟫_ℝ) * fderiv ℝ φ x (b i) ∂μ :=
    integral_fderiv_apply_mul_exp_neg_eq hφ hμ (hg_cd i) (hg_supp i) (b i)
  have hint_lhs (i : Fin n) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ ζ y * ⟪gradient η y, b i⟫_ℝ) x (b i)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((hg_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hasCompactSupport_of_zero_off hK fun x hx ↦ by
        rw [hfderiv_g i x]
        rcases hK_zero x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  have hint_rhs (i : Fin n) :
      Integrable (fun x ↦ (ζ x * ⟪gradient η x, b i⟫_ℝ) * fderiv ℝ φ x (b i)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hζ.continuous.mul (hgradη_cd.continuous.inner continuous_const)).mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (hasCompactSupport_of_zero_off hK fun x hx ↦ by
        rcases hK_zero x hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1])
  have hi_grad : Integrable (fun x ↦ ⟪gradient ζ x, gradient η x⟫_ℝ) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hgradζ_cont.inner hgradη_cd.continuous)
      (hasCompactSupport_of_zero_off hK fun x hx ↦ by
        rcases hK_zero x hx with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp [h2])
  have hi_lap : Integrable (fun x ↦ ζ x * Δ η x) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hζ.continuous.mul hΔη_cont)
      (hasCompactSupport_of_zero_off hK fun x hx ↦ by
        rcases hK_zero x hx with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [h1]
        · rw [laplacian_eq_trace_fderiv_gradient, h2]
          simp)
  have hi_drift : Integrable (fun x ↦ ζ x * ⟪gradient φ x, gradient η x⟫_ℝ) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hζ.continuous.mul (hgradφ_cont.inner hgradη_cd.continuous))
      (hasCompactSupport_of_zero_off hK fun x hx ↦ by
        rcases hK_zero x hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1])
  have hsum := Finset.sum_congr rfl fun (i : Fin n) (_ : i ∈ Finset.univ) ↦ hibp i
  rw [← integral_finsetSum _ fun i _ ↦ hint_lhs i,
    ← integral_finsetSum _ fun i _ ↦ hint_rhs i] at hsum
  have hlhs_pt (x : E) :
      (∑ i : Fin n, fderiv ℝ (fun y ↦ ζ y * ⟪gradient η y, b i⟫_ℝ) x (b i)) =
        ⟪gradient ζ x, gradient η x⟫_ℝ + ζ x * Δ η x := by
    simp_rw [hfderiv_g, Finset.sum_add_distrib]
    congr 1
    · calc ∑ i : Fin n, ⟪gradient ζ x, b i⟫_ℝ * ⟪gradient η x, b i⟫_ℝ
          = ∑ i : Fin n, ⟪gradient ζ x, b i⟫_ℝ * ⟪b i, gradient η x⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (gradient η x) (b i)]
        _ = ⟪gradient ζ x, gradient η x⟫_ℝ := b.sum_inner_mul_inner _ _
    · rw [← Finset.mul_sum, laplacian_eq_trace_fderiv_gradient,
        LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient η) x).toLinearMap b]
      rfl
  have hrhs_pt (x : E) :
      (∑ i : Fin n, (ζ x * ⟪gradient η x, b i⟫_ℝ) * fderiv ℝ φ x (b i)) =
        ζ x * ⟪gradient φ x, gradient η x⟫_ℝ := by
    calc ∑ i : Fin n, (ζ x * ⟪gradient η x, b i⟫_ℝ) * fderiv ℝ φ x (b i)
        = ζ x * ∑ i : Fin n, ⟪gradient φ x, b i⟫_ℝ * ⟪b i, gradient η x⟫_ℝ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← inner_gradient_left (f := φ), real_inner_comm (gradient η x) (b i)]
            ring
      _ = ζ x * ⟪gradient φ x, gradient η x⟫_ℝ := by rw [b.sum_inner_mul_inner]
  rw [integral_congr_ae (ae_of_all _ hlhs_pt), integral_congr_ae (ae_of_all _ hrhs_pt),
    integral_add hi_grad hi_lap] at hsum
  have hrew : (fun x : E ↦ ζ x * weightedEllipticOp φ η x) =
      fun x ↦ ζ x * ⟪gradient φ x, gradient η x⟫_ℝ - ζ x * Δ η x :=
    funext fun x ↦ by simp [weightedEllipticOp_apply]; ring
  rw [hrew, integral_sub hi_drift hi_lap]
  linarith

/-- Centering identity $\int L\eta\,d\mu = 0$ for compactly supported $C^2$ functions $\eta$. -/
theorem integral_weightedEllipticOp_eq_zero {n : ℕ}
    {φ η : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∫ x, weightedEllipticOp φ η x ∂μ = 0 := by
  have h := integral_mul_weightedEllipticOp hφ hμ (contDiff_const (c := (1 : ℝ))) hη (Or.inr hηc)
  simpa [gradient_const] using h

/-! ### 2. Smooth Weighted Bochner Identity and $H^2(\mu)$ Coercivity -/

/-- **Smooth weighted Reilly--Bochner identity**: for $\phi \in C^2(\mathbb{R}^n)$ and
$\eta \in \mathcal{D}(\top, \mathbb{R})$ under $d\mu = e^{-\phi}\,dx$,
$$\int (L\eta)^2\,d\mu = \int \|D(\nabla\eta)\|_{\mathrm{HS}}^2\,d\mu +
\int \langle D(\nabla\phi)(\nabla\eta), \nabla\eta \rangle\,d\mu.$$ -/
theorem smooth_weighted_bochner_identity {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x, (weightedEllipticOp φ (η : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ∂μ =
      ∫ x, TauCeti.PDE.eucHsSq
          (fderiv ℝ (gradient (η : EuclideanSpace ℝ (Fin n) → ℝ)) x) ∂μ +
        ∫ x, ⟪fderiv ℝ (gradient φ) x (gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x),
          gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ηf : E → ℝ := η
  have hη_cd : ContDiff ℝ ∞ ηf := η.contDiff
  have hη_supp : HasCompactSupport ηf := η.hasCompactSupport
  have hgradφ_cd : ContDiff ℝ 1 (gradient φ) := contDiff_gradient_of_succ hφ
  have hgradη_cd : ContDiff ℝ ∞ (gradient ηf) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hη_cd.fderiv_right (m := ∞) (by simp))
  have hΔη_cd : ContDiff ℝ ∞ (fun x ↦ Δ ηf x) := by
    have heq : (fun x : E ↦ Δ ηf x) =
        fun x ↦ ∑ j : Fin n, ⟪b j, fderiv ℝ (gradient ηf) x (b j)⟫_ℝ := by
      funext x
      rw [laplacian_eq_trace_fderiv_gradient,
        LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient ηf) x).toLinearMap b]
      rfl
    rw [heq]
    exact ContDiff.sum fun j _ ↦ contDiff_const.inner ℝ
      ((hgradη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  let Lη : E → ℝ := weightedEllipticOp φ ηf
  have hLη_cd : ContDiff ℝ 1 Lη :=
    (hΔη_cd.of_le (by simp)).neg.add (hgradφ_cd.inner ℝ (hgradη_cd.of_le (by simp)))
  have hibp0 : ∫ x, (Lη x) ^ 2 ∂μ = ∫ x, ⟪gradient Lη x, gradient ηf x⟫_ℝ ∂μ := by
    simpa only [Lη, sq] using integral_mul_weightedEllipticOp (hφ.of_le one_le_two) hμ hLη_cd
      (hη_cd.of_le (by decide)) (Or.inr hη_supp)
  let g : Fin n → E → ℝ := fun i x ↦ ⟪gradient ηf x, b i⟫_ℝ
  have hg_cd (i : Fin n) : ContDiff ℝ ∞ (g i) := hgradη_cd.inner ℝ contDiff_const
  have hg_supp (i : Fin n) : HasCompactSupport (g i) :=
    hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact fun x hx ↦ by
      have h0 : gradient ηf x = 0 := image_eq_zero_of_notMem_tsupport hx
      dsimp only [g]; rw [h0]; simp
  have hgrad_g (i : Fin n) (x : E) : gradient (g i) x = fderiv ℝ (gradient ηf) x (b i) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd' : HasFDerivAt (fun y ↦ ⟪b i, gradient ηf y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hgradη_cd.differentiable (by simp) x).hasFDerivAt)
    have hd : HasFDerivAt (g i)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x := by
      simpa only [g, real_inner_comm (b i)] using hd'
    rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm (fderiv ℝ (gradient ηf) x v) (b i),
      inner_fderiv_gradient_comm ((hη_cd.of_le (m := 2) (by simp)).contDiffAt) v (b i),
      real_inner_comm (fderiv ℝ (gradient ηf) x (b i)) v]
  have hlap_g (i : Fin n) (x : E) :
      fderiv ℝ (fun y ↦ Δ ηf y) x (b i) = Δ (g i) x := by
    have hΔ_sum : (fun y : E ↦ Δ ηf y) = fun y ↦ ∑ j : Fin n, fderiv ℝ (g j) y (b j) := by
      funext y
      rw [laplacian_eq_trace_fderiv_gradient,
        LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient ηf) y).toLinearMap b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪b j, fderiv ℝ (gradient ηf) y (b j)⟫_ℝ = _
      rw [← hgrad_g j y, real_inner_comm (gradient (g j) y) (b j), inner_gradient_left]
    have hterm (j : Fin n) :
        fderiv ℝ (fun y ↦ fderiv ℝ (g j) y (b j)) x (b i) =
          ⟪b j, fderiv ℝ (gradient (g i)) x (b j)⟫_ℝ := by
      have hfgj : ContDiff ℝ ∞ (fderiv ℝ (g j)) := (hg_cd j).fderiv_right (m := ∞) (by simp)
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (g j) y (b j))
          ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ (g j)) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp x
          ((hfgj.differentiable (by simp) x).hasFDerivAt)
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (g j) y (b i))
          ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ (g j)) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x
          ((hfgj.differentiable (by simp) x).hasFDerivAt)
      have heq_y (y : E) : fderiv ℝ (g j) y (b i) = ⟪b j, gradient (g i) y⟫_ℝ := by
        rw [← inner_gradient_left, hgrad_g j y, hgrad_g i y,
          inner_fderiv_gradient_comm ((hη_cd.of_le (m := 2) (by simp)).contDiffAt) (b j) (b i)]
      have hggi : ContDiff ℝ ∞ (gradient (g i)) :=
        ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
          ((hg_cd i).fderiv_right (m := ∞) (by simp))
      have h3 : HasFDerivAt (fun y ↦ ⟪b j, gradient (g i) y⟫_ℝ)
          ((innerSL ℝ (b j)).comp (fderiv ℝ (gradient (g i)) x)) x :=
        (innerSL ℝ (b j)).hasFDerivAt.comp x ((hggi.differentiable (by simp) x).hasFDerivAt)
      have h23 := (h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (heq_y y).symm)).unique h3
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        (((hg_cd j).of_le (m := 2) (by simp)).contDiffAt.isSymmSndFDerivAt
          (by simp)).eq (b i) (b j)]
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        congrArg (fun L ↦ L (b j)) h23
    have hdiff_j (j : Fin n) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (g j) y (b j)) x :=
      ((((hg_cd j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)) x
    have hsum_d : HasFDerivAt (fun y ↦ ∑ j : Fin n, fderiv ℝ (g j) y (b j))
        (∑ j : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (g j) y (b j)) x) x :=
      (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hdiff_j j).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦
          (Finset.sum_apply y Finset.univ fun j z ↦ fderiv ℝ (g j) z (b j)).symm)
    rw [hΔ_sum, hsum_d.fderiv, FunLike.coe_sum, Finset.sum_apply,
      laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient (g i)) x).toLinearMap b]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  have hcomm (i : Fin n) (x : E) :
      ⟪gradient Lη x, b i⟫_ℝ =
        weightedEllipticOp φ (g i) x +
          ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ := by
    rw [inner_gradient_left]
    have hd_lap : HasFDerivAt (fun y ↦ -Δ ηf y) (-fderiv ℝ (fun y ↦ Δ ηf y) x) x :=
      (hΔη_cd.differentiable (by simp) x).hasFDerivAt.neg
    have hd_in := ((hgradφ_cd.differentiable one_ne_zero x).hasFDerivAt).inner ℝ
      ((hgradη_cd.differentiable (by simp) x).hasFDerivAt)
    have hd_L := hd_lap.add hd_in
    change fderiv ℝ ((fun y ↦ -Δ ηf y) + fun y ↦ ⟪gradient φ y, gradient ηf y⟫_ℝ) x (b i) = _
    rw [hd_L.fderiv]
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    rw [hlap_g i x, ← hgrad_g i x]
    simp only [weightedEllipticOp_apply]
    ring
  have hibp_gi (i : Fin n) :
      ∫ x, g i x * weightedEllipticOp φ (g i) x ∂μ =
        ∫ x, ‖fderiv ℝ (gradient ηf) x (b i)‖ ^ 2 ∂μ := by
    rw [integral_mul_weightedEllipticOp (hφ.of_le one_le_two) hμ ((hg_cd i).of_le (by simp))
      ((hg_cd i).of_le (by decide)) (Or.inr (hg_supp i))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, hgrad_g i x]
  have hint_gi_L (i : Fin n) : Integrable (fun x ↦ g i x * weightedEllipticOp φ (g i) x) μ := by
    have hggi_cont : Continuous (gradient (g i)) :=
      (contDiff_gradient_of_succ (k := 0) ((hg_cd i).of_le (by simp))).continuous
    have hLgi_cont : Continuous (weightedEllipticOp φ (g i)) :=
      (contDiff_laplacian_of_add_two (k := 0) ((hg_cd i).of_le (by simp))).continuous.neg.add
        (hgradφ_cd.continuous.inner hggi_cont)
    refine integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hg_cd i).continuous.mul hLgi_cont)
      (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact
        fun x hx ↦ ?_)
    have h0 : gradient ηf x = 0 := image_eq_zero_of_notMem_tsupport hx
    dsimp only [g]; rw [h0]; simp
  have hint_gi_φ (i : Fin n) :
      Integrable (fun x ↦ g i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hg_cd i).continuous.mul
        (((hgradφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
          hgradη_cd.continuous))
      (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact
        fun x hx ↦ by
          have h0 : gradient ηf x = 0 := image_eq_zero_of_notMem_tsupport hx
          dsimp only [g]; rw [h0]; simp)
  have hint_hs_i (i : Fin n) : Integrable (fun x ↦ ‖fderiv ℝ (gradient ηf) x (b i)‖ ^ 2) μ := by
    have hf_cont : Continuous (fun x ↦ fderiv ℝ (gradient ηf) x (b i)) :=
      ((hgradη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hf_cont.norm.pow 2)
      (hasCompactSupport_of_zero_off
        ((hasCompactSupport_gradient_of hη_supp).fderiv ℝ).isCompact fun x hx ↦ by
          have h0 : fderiv ℝ (gradient ηf) x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [h0])
  have hpt_decomp (x : E) :
      ⟪gradient Lη x, gradient ηf x⟫_ℝ =
        (∑ i : Fin n, g i x * weightedEllipticOp φ (g i) x) +
          ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ := by
    have h1 : ⟪gradient Lη x, gradient ηf x⟫_ℝ =
        ∑ i : Fin n, g i x * ⟪gradient Lη x, b i⟫_ℝ := by
      calc ⟪gradient Lη x, gradient ηf x⟫_ℝ
          = ∑ i : Fin n, ⟪gradient Lη x, b i⟫_ℝ * ⟪b i, gradient ηf x⟫_ℝ :=
            (b.sum_inner_mul_inner _ _).symm
        _ = ∑ i : Fin n, g i x * ⟪gradient Lη x, b i⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [g]; rw [real_inner_comm (gradient ηf x) (b i), mul_comm]
    rw [h1]
    simp_rw [hcomm, mul_add, Finset.sum_add_distrib]
    congr 1
    have hsum_v : ∑ i : Fin n, g i x • b i = gradient ηf x := by
      simpa only [g, real_inner_comm (b _)] using b.sum_repr' (gradient ηf x)
    calc ∑ i : Fin n, g i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ
        = ∑ i : Fin n, ⟪fderiv ℝ (gradient φ) x (g i x • b i), gradient ηf x⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
      _ = ⟪fderiv ℝ (gradient φ) x (∑ i : Fin n, g i x • b i), gradient ηf x⟫_ℝ := by
          rw [map_sum, sum_inner]
      _ = ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ := by rw [hsum_v]
  have hint_sum1 : Integrable (fun x ↦ ∑ i : Fin n, g i x * weightedEllipticOp φ (g i) x) μ :=
    integrable_finsetSum _ fun i _ ↦ hint_gi_L i
  have hint_sum2 :
      Integrable (fun x ↦ ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ) μ := by
    have heq : (fun x : E ↦ ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ) =
        fun x ↦ ∑ i : Fin n, g i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ := by
      funext x
      have hsum_v : ∑ i : Fin n, g i x • b i = gradient ηf x := by
        simpa only [g, real_inner_comm (b _)] using b.sum_repr' (gradient ηf x)
      calc ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ
          = ⟪fderiv ℝ (gradient φ) x (∑ i : Fin n, g i x • b i), gradient ηf x⟫_ℝ := by
            rw [hsum_v]
        _ = ∑ i : Fin n, g i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ := by
            rw [map_sum, sum_inner]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hint_gi_φ i
  rw [hibp0, integral_congr_ae (ae_of_all _ hpt_decomp), integral_add hint_sum1 hint_sum2]
  congr 1
  rw [integral_finsetSum _ fun i _ ↦ hint_gi_L i,
    Finset.sum_congr rfl fun i _ ↦ hibp_gi i,
    ← integral_finsetSum _ fun i _ ↦ hint_hs_i i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b (fderiv ℝ (gradient ηf) x)).symm

/-- **Smooth Bochner $H^2(\mu)$ coercivity**: under $\phi \in C^2$, `hφ_hess`, and
`Measure.PoincareInequality μ C_P`, there exists $C_2 > 0$ such that for all
$\eta \in \mathcal{D}(\top, \mathbb{R})$,
$$\int \|\nabla\eta\|^2\,d\mu + \int \|D(\nabla\eta)\|_{\mathrm{HS}}^2\,d\mu \le
C_2 \int (L\eta)^2\,d\mu.$$ -/
theorem exists_bochner_h2_coercivity {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂μ +
        ∫ x, TauCeti.PDE.eucHsSq
          (fderiv ℝ (gradient (η : EuclideanSpace ℝ (Fin n) → ℝ)) x) ∂μ ≤
        C₂ * ∫ x, (weightedEllipticOp φ (η : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨C_A, hCA_pos, hAg⟩ := agmon_ineq_of_hasCompactSupport hφ hφ_hess
  obtain ⟨Cε, hCε_pos, hbd⟩ := hφ_hess (1 / 16) (by norm_num)
  let M_P : ℝ := max C_P 1
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_right C_P 1)
  let K₁ : ℝ := (1 / 4 : ℝ) * C_A + Cε + 1 / 4
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨2 + (2 * K₁ + 1) * M_P, by positivity, fun η ↦ ?_⟩
  let ηf : E → ℝ := η
  have hη_cd : ContDiff ℝ ∞ ηf := η.contDiff
  have hη_supp : HasCompactSupport ηf := η.hasCompactSupport
  have hgradη_cd : ContDiff ℝ ∞ (gradient ηf) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hη_cd.fderiv_right (m := ∞) (by simp))
  let Lη : E → ℝ := weightedEllipticOp φ ηf
  have hLη_cd : ContDiff ℝ 1 Lη :=
    ((contDiff_laplacian_of_add_two (hη_cd.of_le (by decide))).neg).add
      ((contDiff_gradient_of_succ hφ).inner ℝ (hgradη_cd.of_le (by simp)))
  have hLη_supp : HasCompactSupport Lη :=
    hasCompactSupport_of_zero_off
      ((hasCompactSupport_laplacian_of hη_supp).isCompact.union
        (hasCompactSupport_gradient_of hη_supp).isCompact) fun x hx ↦ by
        have h1 : Δ ηf x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hx (Set.mem_union_left _ h)
        have h2 : gradient ηf x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hx (Set.mem_union_right _ h)
        simp [Lη, weightedEllipticOp_apply, h1, h2]
  -- Step 1: First-order Poincaré-energy bound `∫ ‖∇η‖² dμ ≤ M_P * ∫ (Lη)² dμ`.
  have hgrad_le_L : ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ ≤ M_P * ∫ x, (Lη x) ^ 2 ∂μ := by
    let m : ℝ := ∫ y, ηf y ∂μ
    have hL0 : ∫ x, Lη x ∂μ = 0 :=
      integral_weightedEllipticOp_eq_zero (hφ.of_le one_le_two) hμ
        (hη_cd.of_le (by decide)) hη_supp
    have hibp : ∫ x, ηf x * Lη x ∂μ = ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := by
      simpa only [Lη, real_inner_self_eq_norm_sq] using
        integral_mul_weightedEllipticOp (hφ.of_le one_le_two) hμ (hη_cd.of_le (by simp))
          (hη_cd.of_le (by decide)) (Or.inr hη_supp)
    have hint_L : Integrable Lη μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ hLη_cd.continuous hLη_supp
    have hint_ηL : Integrable (fun x ↦ ηf x * Lη x) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (hη_cd.continuous.mul hLη_cd.continuous)
        (hasCompactSupport_of_zero_off hη_supp.isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hint_L2 : Integrable (fun x ↦ (Lη x) ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (hLη_cd.continuous.pow 2)
        (hasCompactSupport_of_zero_off hLη_supp.isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hint_η : MemLp ηf 2 μ := hη_cd.continuous.memLp_of_hasCompactSupport hη_supp
    have hint_fη : MemLp (fun x ↦ ‖fderiv ℝ ηf x‖) 2 μ :=
      ((hη_cd.continuous_fderiv (by simp)).norm).memLp_of_hasCompactSupport
        ((hη_supp.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ ‖L‖) norm_zero)
    have hvar_int : Integrable (fun x ↦ (ηf x - m) ^ 2) μ := by
      have hsub : MemLp (fun x ↦ ηf x - m) 2 μ := hint_η.sub (memLp_const m)
      simpa using hsub.integrable_sq
    have hcenter : ∫ x, (ηf x - m) * Lη x ∂μ = ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := by
      have hpt : (fun x : E ↦ (ηf x - m) * Lη x) = fun x ↦ ηf x * Lη x - m * Lη x :=
        funext fun x ↦ by ring
      rw [hpt, integral_sub hint_ηL (hint_L.const_mul m), integral_const_mul, hL0, mul_zero,
        sub_zero, hibp]
    have hyoung (x : E) :
        2 * M_P * ((ηf x - m) * Lη x) ≤
          (ηf x - m) ^ 2 + M_P ^ 2 * (Lη x) ^ 2 := by
      nlinarith [sq_nonneg ((ηf x - m) - M_P * Lη x)]
    have hint_y1 : Integrable (fun x ↦ 2 * M_P * ((ηf x - m) * Lη x)) μ :=
      ((hint_ηL.sub (hint_L.const_mul m)).const_mul (2 * M_P)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_y2 : Integrable (fun x ↦ (ηf x - m) ^ 2 + M_P ^ 2 * (Lη x) ^ 2) μ :=
      hvar_int.add (hint_L2.const_mul (M_P ^ 2))
    have hint_le := integral_mono hint_y1 hint_y2 hyoung
    rw [integral_const_mul, hcenter, integral_add hvar_int (hint_L2.const_mul (M_P ^ 2)),
      integral_const_mul] at hint_le
    have hvar_eq : ∫ x, (ηf x - m) ^ 2 ∂μ = variance ηf μ :=
      (variance_eq_integral hη_cd.continuous.aemeasurable).symm
    have hpoinc : ∫ x, (ηf x - m) ^ 2 ∂μ ≤ M_P * ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := by
      rw [hvar_eq]
      have hp1 := hP.apply ηf hη_cd hint_η hint_fη
      have hfg : ∫ x, ‖fderiv ℝ ηf x‖ ^ 2 ∂μ = ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [TauCeti.norm_gradient_eq_norm_fderiv])
      rw [hfg] at hp1
      exact hp1.trans (mul_le_mul_of_nonneg_right (le_max_left C_P 1)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    nlinarith
  -- Step 2: Agmon summed over coordinates of `gradient ηf`.
  let gi : Fin n → E → ℝ := fun i x ↦ ⟪gradient ηf x, b i⟫_ℝ
  have hgi_cd (i : Fin n) : ContDiff ℝ 1 (gi i) :=
    (hgradη_cd.of_le (by simp)).inner ℝ contDiff_const
  have hgi_supp (i : Fin n) : HasCompactSupport (gi i) :=
    hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact fun x hx ↦ by
      have h0 : gradient ηf x = 0 := image_eq_zero_of_notMem_tsupport hx
      dsimp only [gi]; rw [h0]; simp
  have hgrad_gi (i : Fin n) (x : E) : gradient (gi i) x = fderiv ℝ (gradient ηf) x (b i) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd' : HasFDerivAt (fun y ↦ ⟪b i, gradient ηf y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hgradη_cd.differentiable (by simp) x).hasFDerivAt)
    have hd : HasFDerivAt (gi i)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x := by
      simpa only [gi, real_inner_comm (b i)] using hd'
    rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm (fderiv ℝ (gradient ηf) x v) (b i),
      inner_fderiv_gradient_comm ((hη_cd.of_le (m := 2) (by simp)).contDiffAt) v (b i),
      real_inner_comm (fderiv ℝ (gradient ηf) x (b i)) v]
  have hag_sum :
      ∫ x, ‖gradient ηf x‖ ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) ∂μ +
          4 * C_A * ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := by
    have hgradφ_cont : Continuous (gradient φ) := (contDiff_gradient_of_succ hφ).continuous
    have hi_lhs (i : Fin n) : Integrable (fun x ↦ gi i x ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (((hgi_cd i).continuous.pow 2).mul (hgradφ_cont.norm.pow 2))
        (hasCompactSupport_of_zero_off (hgi_supp i).isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hi_g1 (i : Fin n) : Integrable (fun x ↦ ‖gradient (gi i) x‖ ^ 2) μ := by
      have hgi2 : ContDiff ℝ 2 (gi i) := (hgradη_cd.of_le (by decide)).inner ℝ contDiff_const
      exact integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        ((contDiff_gradient_of_succ hgi2).continuous.norm.pow 2)
        (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of (hgi_supp i)).isCompact
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    have hi_g0 (i : Fin n) : Integrable (fun x ↦ gi i x ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        ((hgi_cd i).continuous.pow 2)
        (hasCompactSupport_of_zero_off (hgi_supp i).isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hsum_le :
        (∑ i : Fin n, ∫ x, gi i x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ) ≤
          ∑ i : Fin n, (8 * ∫ x, ‖gradient (gi i) x‖ ^ 2 ∂μ +
            4 * C_A * ∫ x, gi i x ^ 2 ∂μ) :=
      Finset.sum_le_sum fun i _ ↦ hAg hμ (hgi_cd i) (hgi_supp i)
    rw [← integral_finsetSum _ fun i _ ↦ hi_lhs i, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hi_g1 i,
      ← integral_finsetSum _ fun i _ ↦ hi_g0 i] at hsum_le
    have hlhs_eq : (fun x : E ↦ ∑ i : Fin n, gi i x ^ 2 * ‖gradient φ x‖ ^ 2) =
        fun x ↦ ‖gradient ηf x‖ ^ 2 * ‖gradient φ x‖ ^ 2 := by
      funext x
      rw [← Finset.sum_mul, ← b.sum_sq_inner_left (gradient ηf x)]
    have hrhs1_eq : (fun x : E ↦ ∑ i : Fin n, ‖gradient (gi i) x‖ ^ 2) =
        fun x ↦ TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) := by
      funext x
      simp_rw [hgrad_gi]
      exact (TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b (fderiv ℝ (gradient ηf) x)).symm
    have hrhs2_eq : (fun x : E ↦ ∑ i : Fin n, gi i x ^ 2) = fun x ↦ ‖gradient ηf x‖ ^ 2 :=
      funext fun x ↦ b.sum_sq_inner_left (gradient ηf x)
    rwa [hlhs_eq, hrhs1_eq, hrhs2_eq] at hsum_le
  -- Step 3: Pointwise Hessian quadratic bound and Bochner combination.
  have hquad_pt (x : E) :
      -(⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ) ≤
        (1 / 16 : ℝ) * (‖gradient ηf x‖ ^ 2 * ‖gradient φ x‖ ^ 2) +
          (Cε + 1 / 4) * ‖gradient ηf x‖ ^ 2 := by
    let T : E →L[ℝ] E := fderiv ℝ (gradient φ) x
    let v : E := gradient ηf x
    have hTv_sq : ‖T v‖ ^ 2 ≤ TauCeti.PDE.eucHsSq T * ‖v‖ ^ 2 := by
      have hv_eq : v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
      have hnorm_le : ‖T v‖ ≤ ∑ i : Fin n, |⟪b i, v⟫_ℝ| * ‖T (b i)‖ := by
        conv_lhs => rw [hv_eq, map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_smul, norm_smul, Real.norm_eq_abs]
      calc ‖T v‖ ^ 2
          ≤ (∑ i : Fin n, |⟪b i, v⟫_ℝ| * ‖T (b i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑ i : Fin n, |⟪b i, v⟫_ℝ| ^ 2) * ∑ i : Fin n, ‖T (b i)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ‖v‖ ^ 2 * TauCeti.PDE.eucHsSq T := by
            have h1 : (∑ i : Fin n, |⟪b i, v⟫_ℝ| ^ 2) = ‖v‖ ^ 2 := by
              rw [← b.sum_sq_inner_left v]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, real_inner_comm]
            rw [h1, TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b T]
        _ = TauCeti.PDE.eucHsSq T * ‖v‖ ^ 2 := mul_comm _ _
    have hin_sq : |⟪T v, v⟫_ℝ| ^ 2 ≤ TauCeti.PDE.eucHsSq T * (‖v‖ ^ 2) ^ 2 := by
      calc |⟪T v, v⟫_ℝ| ^ 2
          ≤ (‖T v‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖T v‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ (TauCeti.PDE.eucHsSq T * ‖v‖ ^ 2) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hTv_sq (sq_nonneg _)
        _ = TauCeti.PDE.eucHsSq T * (‖v‖ ^ 2) ^ 2 := by ring
    have hhs_nn : 0 ≤ TauCeti.PDE.eucHsSq T := by
      rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b T]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h16 : (4 * |⟪T v, v⟫_ℝ|) ^ 2 ≤
        ((4 * TauCeti.PDE.eucHsSq T + 1) * ‖v‖ ^ 2) ^ 2 := by
      have h1 : 16 * TauCeti.PDE.eucHsSq T ≤ (4 * TauCeti.PDE.eucHsSq T + 1) ^ 2 := by
        nlinarith [sq_nonneg (4 * TauCeti.PDE.eucHsSq T - 1)]
      calc (4 * |⟪T v, v⟫_ℝ|) ^ 2 = 16 * |⟪T v, v⟫_ℝ| ^ 2 := by ring
        _ ≤ 16 * (TauCeti.PDE.eucHsSq T * (‖v‖ ^ 2) ^ 2) := by linarith
        _ = (16 * TauCeti.PDE.eucHsSq T) * (‖v‖ ^ 2) ^ 2 := by ring
        _ ≤ (4 * TauCeti.PDE.eucHsSq T + 1) ^ 2 * (‖v‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ((4 * TauCeti.PDE.eucHsSq T + 1) * ‖v‖ ^ 2) ^ 2 := by ring
    have habs_le : 4 * |⟪T v, v⟫_ℝ| ≤ (4 * TauCeti.PDE.eucHsSq T + 1) * ‖v‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪T v, v⟫_ℝ, sq_nonneg ‖v‖]
    have hT_bd : TauCeti.PDE.eucHsSq T * ‖v‖ ^ 2 ≤
        ((1 / 16 : ℝ) * ‖gradient φ x‖ ^ 2 + Cε) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hbd x) (sq_nonneg _)
    have hneg : -(⟪T v, v⟫_ℝ) ≤ |⟪T v, v⟫_ℝ| := neg_le_abs _
    dsimp [T, v] at hneg habs_le hT_bd
    linarith
  have hgradφ_cd : ContDiff ℝ 1 (gradient φ) := contDiff_gradient_of_succ hφ
  have hint_q_lhs :
      Integrable (fun x ↦ -(⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ)) μ := by
    have hcont : Continuous
        (fun x : E ↦ ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ) := by
      have heq : (fun x : E ↦ ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ) =
          fun x ↦ ∑ i : Fin n, gi i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ := by
        funext x
        have hsum_v : ∑ i : Fin n, gi i x • b i = gradient ηf x := by
          simpa only [gi, real_inner_comm (b _)] using b.sum_repr' (gradient ηf x)
        calc ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ
            = ⟪fderiv ℝ (gradient φ) x (∑ i : Fin n, gi i x • b i), gradient ηf x⟫_ℝ := by
              rw [hsum_v]
          _ = ∑ i : Fin n, gi i x * ⟪fderiv ℝ (gradient φ) x (b i), gradient ηf x⟫_ℝ := by
              rw [map_sum, sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
      rw [heq]
      exact continuous_finsetSum _ fun i _ ↦ (hgi_cd i).continuous.mul
        (((hgradφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
          hgradη_cd.continuous)
    exact (integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ hcont
      (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])).neg
  have hint_gφ : Integrable (fun x ↦ ‖gradient ηf x‖ ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hgradη_cd.continuous.norm.pow 2).mul (hgradφ_cd.continuous.norm.pow 2))
      (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint_g2 : Integrable (fun x ↦ ‖gradient ηf x‖ ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hgradη_cd.continuous.norm.pow 2)
      (hasCompactSupport_of_zero_off (hasCompactSupport_gradient_of hη_supp).isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint_q_rhs :
      Integrable (fun x ↦ (1 / 16 : ℝ) * (‖gradient ηf x‖ ^ 2 * ‖gradient φ x‖ ^ 2) +
        (Cε + 1 / 4) * ‖gradient ηf x‖ ^ 2) μ :=
    (hint_gφ.const_mul (1 / 16)).add (hint_g2.const_mul (Cε + 1 / 4))
  have hquad_int := integral_mono hint_q_lhs hint_q_rhs hquad_pt
  rw [integral_neg, integral_add (hint_gφ.const_mul _) (hint_g2.const_mul _),
    integral_const_mul, integral_const_mul] at hquad_int
  have hboch := smooth_weighted_bochner_identity hφ hμ η
  change ∫ x, (Lη x) ^ 2 ∂μ =
    ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) ∂μ +
      ∫ x, ⟪fderiv ℝ (gradient φ) x (gradient ηf x), gradient ηf x⟫_ℝ ∂μ at hboch
  have hhs_le :
      ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) ∂μ ≤
        2 * ∫ x, (Lη x) ^ 2 ∂μ + 2 * K₁ * ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := by
    dsimp [K₁]
    linarith
  have hmul_g : (2 * K₁ + 1) * ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ ≤
      (2 * K₁ + 1) * (M_P * ∫ x, (Lη x) ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left hgrad_le_L (by positivity)
  linarith

end Papers.arxiv_2405_01441
