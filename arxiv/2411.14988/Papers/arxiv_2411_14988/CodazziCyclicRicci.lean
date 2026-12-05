module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. De, U. C. De, "$\eta$-Ricci Solitons on
   Kenmotsu 3-Manifolds", arXiv:2411.14988, https://arxiv.org/abs/2411.14988. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import Papers.arxiv_2411_14988.HyperbolicLocalIsometry
public import Papers.arxiv_2411_14988.Preliminaries
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Codazzi-Type and Cyclic Parallel Ricci Tensors on Kenmotsu 3-Manifolds

Formalization of Sections 3 and 4 of K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu
3-Manifolds* (`arXiv:2411.14988`) under standard Lean axioms.

We formalize Gray's notions of Codazzi-type Ricci tensor (reusing
`TauCeti.Manifold.HasCodazziRicci` and `HasHarmonicCurvature`) and cyclic parallel Ricci tensor,
compute the covariant derivative of the Ricci tensor for an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on
a Kenmotsu manifold, and prove Theorems 3.1 and 4.1 both along the paper's soliton-algebra
derivation for `V = ξ` and in the strengthened geometric form (valid without assuming `V = ξ` or
even the existence of a soliton) via the twice-contracted second Bianchi identity.

## Main declarations

- `Papers.arxiv_2411_14988.IsCodazziRicciTensor`: non-vanishing Ricci tensor satisfying
  `HasCodazziRicci` (equivalently `(∇_u Ric)(v, w) = (∇_v Ric)(u, w)`).
- `Papers.arxiv_2411_14988.IsCyclicParallelRicciTensor`: non-vanishing cyclic-Ricci parallel
  tensor satisfying `(∇_u Ric)(v, w) + (∇_v Ric)(w, u) + (∇_w Ric)(u, v) = 0`.
- `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_derivRicciTensor`: equation `(3.3)` for
  `(∇_w Ric)(u, v)` of an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a Kenmotsu manifold.
- `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_codazzi_eq_3_5`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_mu_eq_one_of_codazzi`,
  `Papers.arxiv_2411_14988.theorem_3_1`: Section 3 and Theorem 3.1 for `(g, ξ, λ, μ)`.
- `Papers.arxiv_2411_14988.kenmotsu_three_mvfderiv_scalarCurvature_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_three_hyperbolic_of_codazzi`,
  `Papers.arxiv_2411_14988.theorem_3_1_general_V`: contracted-Bianchi strengthening and literal
  general-`V` Theorem 3.1.
- `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_cyclicParallel_eq_4_2`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_mu_eq_one_of_cyclicParallel`,
  `Papers.arxiv_2411_14988.theorem_4_1`: Section 4 and Theorem 4.1 for `(g, ξ, λ, μ)`.
- `Papers.arxiv_2411_14988.kenmotsu_three_hyperbolic_of_cyclicParallel`,
  `Papers.arxiv_2411_14988.theorem_4_1_general_V`: contracted-Bianchi strengthening and literal
  general-`V` Theorem 4.1.
- `Papers.arxiv_2411_14988.isCodazziRicciTensor_of_isEinsteinWith_ne_zero`,
  `Papers.arxiv_2411_14988.isCyclicParallelRicciTensor_of_isEinsteinWith_ne_zero`: non-vacuity
  witnesses on Einstein manifolds with nonzero Einstein constant.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Equations `(3.1)`–`(3.7)` (`\label{c1}`–`\label{c7}`) and Theorem 3.1 (lines 155–188).
  - Equations `(4.1)`–`(4.3)` (`\label{d1}`–`\label{d3}`) and Theorem 4.1 (lines 190–209).
  - Note: the source derives `V = ξ` while stating Theorems 3.1 and 4.1 for a potential field `V`;
    both the `(g, ξ, λ, μ)` derivations (`theorem_3_1`, `theorem_4_1`) and the arbitrary-`V`
    versions (`theorem_3_1_general_V`, `theorem_4_1_general_V`) hold unconditionally via the
    twice-contracted second Bianchi identity.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A smooth Hausdorff Riemannian manifold `(M, g)` has **Codazzi type of Ricci tensor** if its
Ricci tensor is not identically zero and satisfies `HasCodazziRicci I M`, equivalently
`(∇_u Ric)(v, w) = (∇_v Ric)(u, w)` for all tangent vectors `u, v, w`. -/
def IsCodazziRicciTensor (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
    HasCodazziRicci I M

/-- Unfolding lemma for `IsCodazziRicciTensor`. -/
theorem isCodazziRicciTensor_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsCodazziRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        HasCodazziRicci I M :=
  Iff.rfl

/-- Characterization of `IsCodazziRicciTensor` as `(∇_u Ric)(v, w) = (∇_v Ric)(u, w)`. -/
@[simp, grind =]
theorem isCodazziRicciTensor_iff (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsCodazziRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).derivRicciTensor x v w u =
            (leviCivitaConnection I M).derivRicciTensor x u w v := by
  rw [isCodazziRicciTensor_def]
  refine and_congr_right fun _ ↦
    ⟨fun h x u v w ↦ h.derivRicciTensor_swap_first_last x v w u, fun h ↦ ?_⟩
  rw [hasCodazziRicci_iff]
  intro x u v w
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) (hmc.derivRicciTensor_comm ht x u v)
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (hmc.derivRicciTensor_comm ht x w u)
  exact h1.trans ((h x w v u).trans h2)

/-- A smooth Hausdorff Riemannian manifold `(M, g)` has **cyclic parallel Ricci tensor** if its
Ricci tensor is not identically zero and satisfies
`(∇_u Ric)(v, w) + (∇_v Ric)(w, u) + (∇_w Ric)(u, v) = 0`. -/
def IsCyclicParallelRicciTensor (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
    (leviCivitaConnection I M).IsCyclicRicciParallel

/-- Unfolding lemma for `IsCyclicParallelRicciTensor`. -/
theorem isCyclicParallelRicciTensor_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsCyclicParallelRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        (leviCivitaConnection I M).IsCyclicRicciParallel :=
  Iff.rfl

/-- Characterization of `IsCyclicParallelRicciTensor` in terms of `derivRicciTensor`. -/
@[simp, grind =]
theorem isCyclicParallelRicciTensor_iff (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsCyclicParallelRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).derivRicciTensor x v w u +
            (leviCivitaConnection I M).derivRicciTensor x w u v +
            (leviCivitaConnection I M).derivRicciTensor x u v w = 0 := by
  rw [isCyclicParallelRicciTensor_def, CovariantDerivative.isCyclicRicciParallel_iff]

end Definitions

section CovariantDerivativeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- For an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a smooth Hausdorff Kenmotsu manifold,
`(∇_w Ric)(u, v) = -(μ - 1) (⟪u, w⟫ η(v) + ⟪v, w⟫ η(u) - 2 η(u) η(v) η(w))`. -/
theorem kenmotsu_etaRicciSoliton_derivRicciTensor (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u v w =
      -(mu - 1) * (inner ℝ u w * S.η x v + inner ℝ v w * S.η x u -
        2 * S.η x u * S.η x v * S.η x w) := by
  let cov := leviCivitaConnection I M
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hXm : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYm : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hηX : MDiffAt (fun y ↦ S.η y (X y)) x := S.mdifferentiableAt_η_apply hX x
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY x
  have hinner : MDiffAt (fun y ↦ inner ℝ (X y) (Y y)) x := mdifferentiableAt_inner hXm hYm
  have hterm1 : MDiffAt (fun y ↦ -(lam + 1) • inner ℝ (X y) (Y y)) x :=
    mdifferentiableAt_const.smul hinner
  have hηprod : MDiffAt (fun y ↦ S.η y (X y) * S.η y (Y y)) x := hηX.smul hηY
  have hterm2 : MDiffAt (fun y ↦ (mu - 1) • (S.η y (X y) * S.η y (Y y))) x :=
    mdifferentiableAt_const.smul hηprod
  have hfun : (fun y ↦ cov.ricciTensor y (X y) (Y y)) =
      (fun y ↦ -(lam + 1) • inner ℝ (X y) (Y y)) -
        fun y ↦ (mu - 1) • (S.η y (X y) * S.η y (Y y)) := by
    funext y
    simp only [Pi.sub_apply, smul_eq_mul, cov, kenmotsu_etaRicciSoliton_ricciTensor hK hsol y]
    ring
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    Z hXm hYm
  dsimp only at hmetric
  have hdηX : mvfderiv I (fun y ↦ S.η y (X y)) x (Z x) - S.η x (cov X x (Z x)) =
      inner ℝ (Z x) (X x) - S.η x (Z x) * S.η x (X x) := by
    rw [← S.covDerivEta_def Z X x, kenmotsu_covDerivEta hK Z hX x]
  have hdηY : mvfderiv I (fun y ↦ S.η y (Y y)) x (Z x) - S.η x (cov Y x (Z x)) =
      inner ℝ (Z x) (Y x) - S.η x (Z x) * S.η x (Y x) := by
    rw [← S.covDerivEta_def Z Y x, kenmotsu_covDerivEta hK Z hY x]
  have hmul : mvfderiv I (fun y ↦ S.η y (X y) * S.η y (Y y)) x (Z x) =
      S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (Z x) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (Z x) := by
    have hprod : (fun y ↦ S.η y (X y) * S.η y (Y y)) =
        (fun y ↦ S.η y (X y)) * (fun y ↦ S.η y (Y y)) := funext fun _ ↦ rfl
    rw [hprod, mvfderiv_mul (I := I) hηX hηY]
    simp only [add_apply, smul_apply, smul_eq_mul]
  change cov.derivRicciTensor x (X x) (Y x) (Z x) = _
  rw [cov.derivRicciTensor_apply hXm hYm (Z x), hfun, mvfderiv_sub hterm1 hterm2, sub_apply,
    TauCeti.mvfderiv_const_smul hinner (-(lam + 1)),
    TauCeti.mvfderiv_const_smul hηprod (mu - 1), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hmetric, hmul]
  change -(lam + 1) * (inner ℝ (cov X x (Z x)) (Y x) + inner ℝ (X x) (cov Y x (Z x))) -
      (mu - 1) * (S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (Z x) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (Z x)) -
      cov.ricciTensor x (cov X x (Z x)) (Y x) -
      cov.ricciTensor x (X x) (cov Y x (Z x)) = _
  rw [kenmotsu_etaRicciSoliton_ricciTensor hK hsol x (cov X x (Z x)) (Y x),
    kenmotsu_etaRicciSoliton_ricciTensor hK hsol x (X x) (cov Y x (Z x))]
  have hcommX : inner ℝ (Z x) (X x) = inner ℝ (X x) (Z x) := real_inner_comm (X x) (Z x)
  have hcommY : inner ℝ (Z x) (Y x) = inner ℝ (Y x) (Z x) := real_inner_comm (Y x) (Z x)
  linear_combination -(mu - 1) * S.η x (Y x) * hdηX - (mu - 1) * S.η x (X x) * hdηY -
    (mu - 1) * S.η x (Y x) * hcommX - (mu - 1) * S.η x (X x) * hcommY

/-- On any 3-dimensional Kenmotsu manifold, differentiating `Ric(u, ξ) = -2 η(u)` yields
`(∇_w Ric)(u, ξ) = -2 ⟪u, w⟫ - Ric(u, w)`. -/
private theorem kenmotsu_three_derivRicciTensor_ξ (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u (S.ξ x) w =
      -2 * inner ℝ u w - (leviCivitaConnection I M).ricciTensor x u w := by
  let cov := leviCivitaConnection I M
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hXm : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hξm : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hfun : (fun y ↦ cov.ricciTensor y (X y) (S.ξ y)) = fun y ↦ (-2 : ℝ) • S.η y (X y) := by
    funext y
    simpa only [smul_eq_mul] using kenmotsu_ricciTensor_ξ_three hK hdim y (X y)
  have hdηX : mvfderiv I (fun y ↦ S.η y (X y)) x (Z x) - S.η x (cov X x (Z x)) =
      inner ℝ (Z x) (X x) - S.η x (Z x) * S.η x (X x) := by
    rw [← S.covDerivEta_def Z X x, kenmotsu_covDerivEta hK Z hX x]
  change cov.derivRicciTensor x (X x) (S.ξ x) (Z x) = _
  rw [cov.derivRicciTensor_apply hXm hξm (Z x), hfun,
    TauCeti.mvfderiv_const_smul (S.mdifferentiableAt_η_apply hX x) (-2 : ℝ),
    smul_apply, smul_eq_mul,
    kenmotsu_ricciTensor_ξ_three hK hdim x (cov X x (Z x)),
    kenmotsu_covDeriv_ξ hK x (Z x), map_sub, map_smul, smul_eq_mul,
    kenmotsu_ricciTensor_ξ_three hK hdim x (X x)]
  have hcomm : inner ℝ (Z x) (X x) = inner ℝ (X x) (Z x) := real_inner_comm (X x) (Z x)
  linarith

/-- On any 3-dimensional smooth Hausdorff Kenmotsu manifold, the twice-contracted second Bianchi
identity gives `dr(ξ) = -2 (r + 6)` for the scalar curvature `r`. -/
theorem kenmotsu_three_mvfderiv_scalarCurvature_ξ (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x (S.ξ x) =
      -2 * ((leviCivitaConnection I M).scalarCurvature x + 6) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hB := (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    |>.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      (torsion_leviCivitaConnection_eq_zero I (M := M)) x b (S.ξ x)
  have hterm : ∀ i, (leviCivitaConnection I M).derivRicciTensor x (b i) (S.ξ x) (b i) =
      -2 - (leviCivitaConnection I M).ricciTensor x (b i) (b i) := fun i ↦ by
    rw [kenmotsu_three_derivRicciTensor_ξ hK hdim x (b i) (b i), b.inner_eq_one]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hB
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  rw [← (leviCivitaConnection I M).scalarCurvature_eq_sum x b, hdimT] at hB
  simp only [Nat.cast_ofNat] at hB
  linarith

/-- On any Riemannian manifold with cyclic-Ricci parallel Levi-Civita connection, the scalar
curvature has vanishing exterior derivative (`dr = 0`) by the twice-contracted second Bianchi
identity. -/
private theorem mvfderiv_scalarCurvature_eq_zero_of_isCyclicRicciParallel
    (hCyc : (leviCivitaConnection I M).IsCyclicRicciParallel) (x : M) (v : TangentSpace I x) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have htr := hmc.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b v
  have hB := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v
  have hsum : ∑ i, (2 * (leviCivitaConnection I M).derivRicciTensor x (b i) v (b i) +
      (leviCivitaConnection I M).derivRicciTensor x (b i) (b i) v) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcyc := (CovariantDerivative.isCyclicRicciParallel_iff _).mp hCyc x (b i) (b i) v
    have hsym : (leviCivitaConnection I M).derivRicciTensor x v (b i) (b i) =
        (leviCivitaConnection I M).derivRicciTensor x (b i) v (b i) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) (hmc.derivRicciTensor_comm ht x v (b i))
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB, htr] at hsum
  linarith

/-- On any 3-dimensional Riemannian manifold with `Ric = -2 g`, we have
`R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
private theorem curvatureTensor_eq_neg_of_isEinsteinWith_neg_two
    (hdim : Module.finrank ℝ E = 3)
    (hRic : (leviCivitaConnection I M).IsEinsteinWith (-2))
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      -(inner ℝ v w • u - inner ℝ u w • v) := by
  have hRic' := (CovariantDerivative.isEinsteinWith_iff _ _).mp hRic
  have hscal : (leviCivitaConnection I M).scalarCurvature x = -6 := by
    rw [scalarCurvature_eq_of_isEinsteinWith hRic x, hdim]
    norm_num
  have hQ : ∀ z : TangentSpace I x, ricciOperator I x z = (-2 : ℝ) • z := fun z ↦ by
    apply ext_inner_right ℝ
    intro y
    rw [inner_ricciOperator, hRic' x z y, real_inner_smul_left]
  rw [curvatureTensor_eq_three_dim hdim x u v w, hQ u, hQ v, hRic' x v w, hRic' x u w, hscal]
  module

end CovariantDerivativeRicci

section Section3Codazzi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- Codazzi-symmetry identity for the covariant derivative of the Ricci tensor of an
$\eta$-Ricci soliton `(g, ξ, λ, μ)` on a smooth Hausdorff Kenmotsu manifold. -/
theorem kenmotsu_etaRicciSoliton_codazzi_eq_3_5 (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCod : IsCodazziRicciTensor I M) (x : M) (u v w : TangentSpace I x) :
    (mu - 1) * (inner ℝ u w * S.η x v + inner ℝ v w * S.η x u -
        2 * S.η x u * S.η x v * S.η x w) =
      (mu - 1) * (inner ℝ w u * S.η x v + inner ℝ v u * S.η x w -
        2 * S.η x u * S.η x v * S.η x w) := by
  have h34 : (leviCivitaConnection I M).derivRicciTensor x u v w =
      (leviCivitaConnection I M).derivRicciTensor x w v u :=
    hCod.2.derivRicciTensor_swap_first_last x u v w
  rw [kenmotsu_etaRicciSoliton_derivRicciTensor hK hsol x u v w,
    kenmotsu_etaRicciSoliton_derivRicciTensor hK hsol x w v u] at h34
  linarith

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold with Codazzi-type Ricci tensor admitting
an $\eta$-Ricci soliton `(g, ξ, λ, μ)`, we have `μ = 1`. -/
theorem kenmotsu_etaRicciSoliton_mu_eq_one_of_codazzi (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCod : IsCodazziRicciTensor I M) : mu = 1 := by
  obtain ⟨x, -, -, -⟩ := hCod.1
  obtain ⟨b, hb2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have h := kenmotsu_etaRicciSoliton_codazzi_eq_3_5 hK hsol hCod x (S.ξ x) (b 0) (b 0)
  rw [S.η_ξ, hη0, b.inner_eq_one, S.inner_ξ_left, S.inner_ξ_right, hη0] at h
  linarith

/-- If a boundaryless 3-dimensional smooth Hausdorff Kenmotsu manifold with Codazzi-type Ricci
tensor admits an $\eta$-Ricci soliton `(g, ξ, λ, μ)`, then `λ = 1`, `μ = 1`, `Ric = -2 g`, the
scalar curvature is `-6`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, the sectional curvature is
identically `-1`, and `(M, g)` is locally isometric to hyperbolic 3-space `H³(-1)`. -/
theorem theorem_3_1 [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCod : IsCodazziRicciTensor I M) :
    lam = 1 ∧ mu = 1 ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  obtain ⟨x₀, -, -, -⟩ := hCod.1
  have : Nonempty M := ⟨x₀⟩
  have hmu : mu = 1 := kenmotsu_etaRicciSoliton_mu_eq_one_of_codazzi hK hdim hsol hCod
  have hlam : lam = 1 := by
    have hsum := proposition_2_1_lam_add_mu hK hdim hsol
    linarith
  have hRic : (leviCivitaConnection I M).IsEinsteinWith (-2) := by
    rw [CovariantDerivative.isEinsteinWith_iff]
    intro x u v
    rw [kenmotsu_etaRicciSoliton_ricciTensor hK hsol x u v, hlam, hmu]
    ring
  have hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6 := fun x ↦ by
    rw [scalarCurvature_eq_of_isEinsteinWith hRic x, hdim]
    norm_num
  have hcurv : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        -(inner ℝ v w • u - inner ℝ u w • v) :=
    curvatureTensor_eq_neg_of_isEinsteinWith_neg_two hdim hRic
  have hsec : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1) :=
    (leviCivitaConnection I M).hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (isMetricCompatible_leviCivitaConnection I) (-1) fun x u v w ↦ by
        rw [hcurv]; module
  have hiso : IsLocallyIsometricToHyperbolicSpace I M :=
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec
  exact ⟨hlam, hmu, hRic, hscal, hcurv, hsec, hiso⟩

/-- Strengthened geometric form (without assuming any soliton): every boundaryless 3-dimensional
smooth Hausdorff Kenmotsu manifold with Codazzi-type Ricci tensor has constant scalar curvature
`-6`, `Ric = -2 g`, constant sectional curvature `-1`, and is locally isometric to hyperbolic
3-space `H³(-1)`. -/
theorem kenmotsu_three_hyperbolic_of_codazzi [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hCod : IsCodazziRicciTensor I M) :
    (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  have hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6 := fun x ↦ by
    have h0 : mvfderiv I (leviCivitaConnection I M).scalarCurvature x (S.ξ x) = 0 := by
      simpa [mvfderiv] using congrArg (fun L ↦ L (S.ξ x))
        (mfderiv_scalarCurvature_eq_zero_of_hasHarmonicCurvature
          (hasHarmonicCurvature_iff_hasCodazziRicci.mpr hCod.2) x)
    have h1 := kenmotsu_three_mvfderiv_scalarCurvature_ξ hK hdim x
    linarith
  obtain ⟨hRic, hcurv, hsec⟩ := kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six hK hdim hscal
  have hiso : IsLocallyIsometricToHyperbolicSpace I M :=
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec
  exact ⟨hRic, hscal, hcurv, hsec, hiso⟩

/-- General-potential form: a boundaryless 3-dimensional smooth Hausdorff Kenmotsu manifold with
Codazzi-type Ricci tensor admitting a proper $\eta$-Ricci soliton `(g, V, 1, 1)` satisfies
`𝓛_V g = 2 (g - η ⊗ η)`, `Ric = -2 g`, `r = -6`, constant sectional curvature `-1`, and is locally
isometric to hyperbolic 3-space `H³(-1)`. -/
theorem theorem_3_1_general_V [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (V : Π x : M, TangentSpace I x)
    (hsol : IsProperEtaRicciSoliton S V 1 1) (hCod : IsCodazziRicciTensor I M) :
    (∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v = 2 * (inner ℝ u v - S.η x u * S.η x v)) ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  obtain ⟨hRic, hscal, hcurv, hsec, hiso⟩ := kenmotsu_three_hyperbolic_of_codazzi hK hdim hCod
  have hlie : ∀ (x : M) (u v : TangentSpace I x),
      lieDerivMetric I V x u v = 2 * (inner ℝ u v - S.η x u * S.η x v) := fun x u v ↦ by
    have hs := ((isProperEtaRicciSoliton_iff S V 1 1).mp hsol).1.soliton_eq x u v
    rw [(CovariantDerivative.isEinsteinWith_iff _ _).mp hRic x u v] at hs
    linarith
  exact ⟨hlie, hRic, hscal, hcurv, hsec, hiso⟩

end Section3Codazzi

section Section4CyclicParallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- Cyclic-parallel identity for the covariant derivative of the Ricci tensor of an $\eta$-Ricci
soliton `(g, ξ, λ, μ)` on a smooth Hausdorff Kenmotsu manifold. -/
theorem kenmotsu_etaRicciSoliton_cyclicParallel_eq_4_2 (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCyc : IsCyclicParallelRicciTensor I M) (x : M) (u v w : TangentSpace I x) :
    (mu - 1) * (2 * inner ℝ u v * S.η x w + 2 * inner ℝ u w * S.η x v +
      2 * inner ℝ v w * S.η x u - 6 * S.η x u * S.η x v * S.η x w) = 0 := by
  have h41 : (leviCivitaConnection I M).derivRicciTensor x v w u +
      (leviCivitaConnection I M).derivRicciTensor x w u v +
      (leviCivitaConnection I M).derivRicciTensor x u v w = 0 :=
    (CovariantDerivative.isCyclicRicciParallel_iff _).mp hCyc.2 x u v w
  rw [kenmotsu_etaRicciSoliton_derivRicciTensor hK hsol x v w u,
    kenmotsu_etaRicciSoliton_derivRicciTensor hK hsol x w u v,
    kenmotsu_etaRicciSoliton_derivRicciTensor hK hsol x u v w] at h41
  have huv : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  have huw : inner ℝ w u = inner ℝ u w := real_inner_comm u w
  have hvw : inner ℝ w v = inner ℝ v w := real_inner_comm v w
  rw [huv, huw, hvw] at h41
  linarith

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold with cyclic parallel Ricci tensor
admitting an $\eta$-Ricci soliton `(g, ξ, λ, μ)`, we have `μ = 1`. -/
theorem kenmotsu_etaRicciSoliton_mu_eq_one_of_cyclicParallel (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCyc : IsCyclicParallelRicciTensor I M) : mu = 1 := by
  obtain ⟨x, -, -, -⟩ := hCyc.1
  obtain ⟨b, hb2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have h := kenmotsu_etaRicciSoliton_cyclicParallel_eq_4_2 hK hsol hCyc x (S.ξ x) (b 0) (b 0)
  rw [S.η_ξ, hη0, S.inner_ξ_left, b.inner_eq_one, hη0] at h
  linarith

/-- If a boundaryless 3-dimensional smooth Hausdorff Kenmotsu manifold with cyclic parallel Ricci
tensor admits an $\eta$-Ricci soliton `(g, ξ, λ, μ)`, then `λ = 1`, `μ = 1`, `Ric = -2 g`, the
scalar curvature is `-6`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, the sectional curvature is
identically `-1`, and `(M, g)` is locally isometric to hyperbolic 3-space `H³(-1)`. -/
theorem theorem_4_1 [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hCyc : IsCyclicParallelRicciTensor I M) :
    lam = 1 ∧ mu = 1 ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  obtain ⟨x₀, -, -, -⟩ := hCyc.1
  have : Nonempty M := ⟨x₀⟩
  have hmu : mu = 1 := kenmotsu_etaRicciSoliton_mu_eq_one_of_cyclicParallel hK hdim hsol hCyc
  obtain ⟨hlam, hRic, hscal, hcurv, hsec⟩ :=
    kenmotsu_etaRicciSoliton_hyperbolic_of_mu_eq_one hK hdim hsol hmu
  have hiso : IsLocallyIsometricToHyperbolicSpace I M :=
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec
  exact ⟨hlam, hmu, hRic, hscal, hcurv, hsec, hiso⟩

/-- Strengthened geometric form (without assuming any soliton): every boundaryless 3-dimensional
smooth Hausdorff Kenmotsu manifold with cyclic parallel Ricci tensor has constant scalar curvature
`-6`, `Ric = -2 g`, constant sectional curvature `-1`, and is locally isometric to hyperbolic
3-space `H³(-1)`. -/
theorem kenmotsu_three_hyperbolic_of_cyclicParallel [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hCyc : IsCyclicParallelRicciTensor I M) :
    (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  have hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6 := fun x ↦ by
    have h0 := mvfderiv_scalarCurvature_eq_zero_of_isCyclicRicciParallel hCyc.2 x (S.ξ x)
    have h1 := kenmotsu_three_mvfderiv_scalarCurvature_ξ hK hdim x
    linarith
  obtain ⟨hRic, hcurv, hsec⟩ := kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six hK hdim hscal
  have hiso : IsLocallyIsometricToHyperbolicSpace I M :=
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec
  exact ⟨hRic, hscal, hcurv, hsec, hiso⟩

/-- General-potential form: a boundaryless 3-dimensional smooth Hausdorff Kenmotsu manifold with
cyclic parallel Ricci tensor admitting a proper $\eta$-Ricci soliton `(g, V, 1, 1)` satisfies
`𝓛_V g = 2 (g - η ⊗ η)`, `Ric = -2 g`, `r = -6`, constant sectional curvature `-1`, and is locally
isometric to hyperbolic 3-space `H³(-1)`. -/
theorem theorem_4_1_general_V [I.Boundaryless] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (V : Π x : M, TangentSpace I x)
    (hsol : IsProperEtaRicciSoliton S V 1 1) (hCyc : IsCyclicParallelRicciTensor I M) :
    (∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v = 2 * (inner ℝ u v - S.η x u * S.η x v)) ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  obtain ⟨hRic, hscal, hcurv, hsec, hiso⟩ :=
    kenmotsu_three_hyperbolic_of_cyclicParallel hK hdim hCyc
  have hlie : ∀ (x : M) (u v : TangentSpace I x),
      lieDerivMetric I V x u v = 2 * (inner ℝ u v - S.η x u * S.η x v) := fun x u v ↦ by
    have hs := ((isProperEtaRicciSoliton_iff S V 1 1).mp hsol).1.soliton_eq x u v
    rw [(CovariantDerivative.isEinsteinWith_iff _ _).mp hRic x u v] at hs
    linarith
  exact ⟨hlie, hRic, hscal, hcurv, hsec, hiso⟩

end Section4CyclicParallel

section NonVacuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty positive-dimensional Einstein manifold with nonzero Einstein constant `c`, the
Ricci tensor is not identically zero. -/
private theorem exists_ricciTensor_ne_zero_of_isEinsteinWith [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) {c : ℝ} (hc : c ≠ 0)
    (hE : (leviCivitaConnection I M).IsEinsteinWith c) :
    ∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hdimT : 0 < Module.finrank ℝ (TangentSpace I x) := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
    exact hdim
  have : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos hdimT
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I x)
  refine ⟨x, u, u, ?_⟩
  rw [(CovariantDerivative.isEinsteinWith_iff _ _).mp hE x u u]
  exact mul_ne_zero hc (inner_self_ne_zero.mpr hu)

/-- Non-vacuity witness: every nonempty positive-dimensional Riemannian manifold that is Einstein
with nonzero constant `c` has Codazzi-type Ricci tensor. -/
theorem isCodazziRicciTensor_of_isEinsteinWith_ne_zero [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) {c : ℝ} (hc : c ≠ 0)
    (hE : (leviCivitaConnection I M).IsEinsteinWith c) :
    IsCodazziRicciTensor I M := by
  refine ⟨exists_ricciTensor_ne_zero_of_isEinsteinWith hdim hc hE, ?_⟩
  rw [hasCodazziRicci_iff]
  intro x u v w
  have hz := hE.derivRicciTensor_eq_zero (isMetricCompatible_leviCivitaConnection I) x
  simp [hz]

/-- Non-vacuity witness: every nonempty positive-dimensional Riemannian manifold that is Einstein
with nonzero constant `c` has cyclic parallel Ricci tensor. -/
theorem isCyclicParallelRicciTensor_of_isEinsteinWith_ne_zero [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) {c : ℝ} (hc : c ≠ 0)
    (hE : (leviCivitaConnection I M).IsEinsteinWith c) :
    IsCyclicParallelRicciTensor I M :=
  ⟨exists_ricciTensor_ne_zero_of_isEinsteinWith hdim hc hE,
    hE.isCyclicRicciParallel (isMetricCompatible_leviCivitaConnection I)⟩

end NonVacuity

end Papers.arxiv_2411_14988
