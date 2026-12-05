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

public import Papers.arxiv_2411_14988.HyperbolicLocalIsometry
public import Papers.arxiv_2411_14988.Preliminaries
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# $\phi$-Ricci Symmetric $\eta$-Ricci Solitons on Kenmotsu 3-Manifolds

Formalization of Section 5 of K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds*
(`arXiv:2411.14988`). We define the covariant derivative `(∇_X Q)(Y)` of the Ricci operator
`Q`, establish its metric duality `⟪(∇_X Q) Y, w⟫ = (∇_X Ric)(Y, w)`, formalize the $\phi$-Ricci
symmetry condition `(5.1)`, prove Theorem 5.1 via the paper's soliton calculation `(5.2)`–`(5.3)`,
and also prove the soliton-free strengthening showing that every boundaryless $\phi$-Ricci
symmetric Kenmotsu 3-manifold has scalar curvature `-6`, is Einstein with `Ric = -2 g`, has
constant sectional curvature `-1`, and is locally isometric to hyperbolic 3-space `H³(-1)`.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14988.covDerivRicciOperator`,
  `Papers.arxiv_2411_14988.covDerivRicciOperator_def`,
  `Papers.arxiv_2411_14988.inner_covDerivRicciOperator`: covariant derivative of the Ricci
  operator `Q` and its metric duality with `derivRicciTensor`.
- `Papers.arxiv_2411_14988.IsPhiRicciSymmetric`,
  `Papers.arxiv_2411_14988.isPhiRicciSymmetric_def`,
  `Papers.arxiv_2411_14988.isPhiRicciSymmetric_iff`: definition `(5.1)` (`\label{e1}`) of
  $\phi$-Ricci symmetry `φ² ((∇_X Q) Y) = 0`.
- `Papers.arxiv_2411_14988.isPhiRicciSymmetric_of_isEinsteinWith`: every Einstein manifold
  (`IsEinsteinWith c`) carrying an almost contact metric structure is $\phi$-Ricci symmetric.
- `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_covDerivRicciOperator`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_phi_sq_covDerivRicciOperator`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_mu_eq_one_of_isPhiRicciSymmetric`:
  Section 5 calculation deriving `(μ - 1) η(Y) (X - η(X) ξ) = 0` and `μ = 1`.
- `Papers.arxiv_2411_14988.theorem_5_1`: Theorem 5.1 (`μ = 1`, `λ = 1`, `Ric = -2 g`,
  `r = -6`, constant sectional curvature `-1`, and local isometry to `H³(-1)`).
- `Papers.arxiv_2411_14988.kenmotsu_three_hyperbolic_of_isPhiRicciSymmetric`: soliton-free
  version of Theorem 5.1 derived directly from `(2.12)` for any boundaryless $\phi$-Ricci
  symmetric Kenmotsu 3-manifold.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Section 5, equations `(5.1)`–`(5.3)` (`\label{e1}`–`\label{e3}`) and lines 228–231:
    `IsPhiRicciSymmetric`, `kenmotsu_etaRicciSoliton_covDerivRicciOperator`,
    `kenmotsu_etaRicciSoliton_phi_sq_covDerivRicciOperator`,
    `kenmotsu_etaRicciSoliton_mu_eq_one_of_isPhiRicciSymmetric`.
  - Section 5, Theorem 5.1 (line 233): `theorem_5_1`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Riemannian.Tensor TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant derivative `(∇_X Q)(Y) = ∇_X (Q Y) - Q (∇_X Y)` of the Ricci operator `Q` under
the Levi-Civita connection `∇`. -/
def covDerivRicciOperator (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ ricciOperator I y (Y y)) x (X x) -
    ricciOperator I x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `covDerivRicciOperator`. -/
theorem covDerivRicciOperator_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivRicciOperator I M X Y x =
      leviCivitaConnection I M (fun y ↦ ricciOperator I y (Y y)) x (X x) -
        ricciOperator I x (leviCivitaConnection I M Y x (X x)) := by
  rw [covDerivRicciOperator]

variable {I M}

/-- A smooth Hausdorff almost contact metric manifold `(M, φ, ξ, η, g)` is
**$\phi$-Ricci symmetric** if `φ² ((∇_X Q) Y) = 0` for all smooth vector fields `X, Y`. -/
def IsPhiRicciSymmetric (S : AlmostContactMetricStructure I M) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.φ x (S.φ x (covDerivRicciOperator I M X Y x)) = 0

/-- Unfolding lemma for `IsPhiRicciSymmetric`. -/
theorem isPhiRicciSymmetric_def (S : AlmostContactMetricStructure I M) :
    IsPhiRicciSymmetric S ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.φ x (S.φ x (covDerivRicciOperator I M X Y x)) = 0 := Iff.rfl

/-- Characterization of `IsPhiRicciSymmetric`. -/
@[simp, grind =]
theorem isPhiRicciSymmetric_iff (S : AlmostContactMetricStructure I M) :
    IsPhiRicciSymmetric S ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.φ x (S.φ x (covDerivRicciOperator I M X Y x)) = 0 := Iff.rfl

end Definitions

section CovDerivRicciOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Ricci operator `Q` maps smooth vector fields to smooth vector fields. -/
theorem contMDiff_ricciOperator_apply {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y : M ↦ ricciOperator I y (Y y)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  have hopen : IsOpen (chartAt H x).source := (chartAt H x).open_source
  have hmem : x ∈ (chartAt H x).source := mem_chart_source H x
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ ((leviCivitaConnection I M).ricciTensor y (Y y)).toContinuousLinearMap
  have hΦ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Φ y (chartLocalFrame (I := I) x j y)) x := by
    intro j
    have hframe : CMDiffAt ∞ (T% (chartLocalFrame (I := I) x j)) x := by
      have hon : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
          (fun y : M ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x j y))
          (chartAt H x).source := by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
      exact hon.contMDiffAt (hopen.mem_nhds hmem)
    exact (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hY x) hframe
  simpa only [Φ, ricciOperator_def] using contMDiffAt_rieszDual x hmem hΦ

/-- Metric duality between the covariant derivative of the Ricci operator `Q` and the covariant
derivative of the Ricci tensor: `⟪(∇_X Q) Y, w⟫ = (∇_X Ric)(Y, w)`. -/
theorem inner_covDerivRicciOperator
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (w : TangentSpace I x) :
    inner ℝ (covDerivRicciOperator I M X Y x) w =
      (leviCivitaConnection I M).derivRicciTensor x (Y x) w (X x) := by
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)
  have hQYd : MDiffAt (T% fun y : M ↦ ricciOperator I y (Y y)) x :=
    (contMDiff_ricciOperator_apply hY).contMDiffAt.mdifferentiableAt (by simp)
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    X hQYd hWd
  dsimp only at hmetric
  have hfun : (fun y : M ↦ inner ℝ (ricciOperator I y (Y y)) (W y)) =
      fun y : M ↦ (leviCivitaConnection I M).ricciTensor y (Y y) (W y) :=
    funext fun y ↦ inner_ricciOperator I y (Y y) (W y)
  rw [hfun, inner_ricciOperator] at hmetric
  rw [covDerivRicciOperator_def, inner_sub_left, inner_ricciOperator,
    (leviCivitaConnection I M).derivRicciTensor_apply hYd hWd (X x)]
  linarith

/-- On any Riemannian manifold with constant Einstein factor `Ric = c g`, the covariant derivative
of the Ricci operator vanishes identically. -/
theorem covDerivRicciOperator_eq_zero_of_isEinsteinWith {c : ℝ}
    (he : (leviCivitaConnection I M).IsEinsteinWith c)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivRicciOperator I M X Y x = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_covDerivRicciOperator X hY x w, inner_zero_left,
    he.derivRicciTensor_eq_zero (isMetricCompatible_leviCivitaConnection (I := I) (M := M)) x]
  rfl

/-- Every almost contact metric manifold with constant Einstein factor `Ric = c g`
(`IsEinsteinWith c`) is $\phi$-Ricci symmetric. -/
theorem isPhiRicciSymmetric_of_isEinsteinWith (S : AlmostContactMetricStructure I M) {c : ℝ}
    (he : (leviCivitaConnection I M).IsEinsteinWith c) :
    IsPhiRicciSymmetric S := by
  rw [isPhiRicciSymmetric_iff]
  intro X Y _ hY x
  rw [covDerivRicciOperator_eq_zero_of_isEinsteinWith he X hY x, map_zero, map_zero]

end CovDerivRicciOperator

section PhiRicciSymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Applying `φ²` to the horizontal projection `u - η(u) ξ` negates it. -/
private theorem phi_sq_sub_eta_smul_ξ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x (u - S.η x u • S.ξ x)) = -(u - S.η x u • S.ξ x) := by
  rw [map_sub, map_sub, map_smul, map_smul, S.φ_ξ, map_zero, smul_zero, sub_zero, S.φ_apply_φ]
  module

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- If `c • (X x - η(X x) ξ x) = 0` for every smooth vector field `X` on a 3-dimensional almost
contact metric manifold, then `c = 0`. -/
private theorem eq_zero_of_smul_horizontal_eq_zero (hdim : Module.finrank ℝ E = 3) (x : M) {c : ℝ}
    (hc : ∀ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) →
      c • (X x - S.η x (X x) • S.ξ x) = 0) : c = 0 := by
  obtain ⟨b, hb2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b 0)
  have h0 := hc X hX
  rw [hXx, hη0, zero_smul, sub_zero] at h0
  rcases smul_eq_zero.mp h0 with rfl | hb0
  · rfl
  · exfalso
    have h1 := b.inner_eq_one (0 : Fin 3)
    rw [hb0, inner_zero_left] at h1
    norm_num at h1

/-- Covariant derivative of the Ricci operator for an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a
smooth Hausdorff Kenmotsu manifold:
`(∇_X Q)(Y) = -((μ - 1) (∇_X η)(Y)) ξ - ((μ - 1) η(Y)) (X - η(X) ξ)`. -/
theorem kenmotsu_etaRicciSoliton_covDerivRicciOperator (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivRicciOperator I M X Y x =
      -((mu - 1) * S.covDerivEta X Y x) • S.ξ x -
        ((mu - 1) * S.η x (Y x)) • (X x - S.η x (X x) • S.ξ x) := by
  let a : ℝ := -(lam + 1)
  let f : M → ℝ := fun y ↦ -((mu - 1) * S.η y (Y y))
  have hQ : (fun y : M ↦ ricciOperator I y (Y y)) = (a • Y) + (f • S.ξ) := by
    funext y
    rw [kenmotsu_etaRicciSoliton_ricciOperator hK hsol y (Y y)]
    change a • Y y - ((mu - 1) * S.η y (Y y)) • S.ξ y = a • Y y + f y • S.ξ y
    dsimp only [f]
    module
  have hf_eq : f = (fun _ : M ↦ -(mu - 1)) * fun y : M ↦ S.η y (Y y) := by
    funext y; dsimp only [f, Pi.mul_apply]; ring
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := by
    rw [hf_eq]; exact contMDiff_const.mul (S.contMDiff_η_apply hY)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have haYd : MDiffAt (T% (a • Y)) x :=
    ((contMDiff_const (c := a)).contMDiffAt.smul_section (hY x)).mdifferentiableAt (by simp)
  have hfξd : MDiffAt (T% (f • S.ξ)) x :=
    ((hf x).smul_section (S.contMDiff_ξ x)).mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hmvf : mvfderiv I f x (X x) = -(mu - 1) * mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) := by
    rw [hf_eq, mvfderiv_mul mdifferentiableAt_const (S.mdifferentiableAt_η_apply hY x)]
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero, add_zero]
  rw [covDerivRicciOperator_def, hQ, hcov.add haYd hfξd (Set.mem_univ x),
    hcov.smul_const a hYd (Set.mem_univ x), hcov.leibniz (S.mdifferentiableAt_ξ x) hfd
      (Set.mem_univ x),
    kenmotsu_etaRicciSoliton_ricciOperator hK hsol x (leviCivitaConnection I M Y x (X x))]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hmvf,
    kenmotsu_covDeriv_ξ hK x (X x), S.covDerivEta_def]
  dsimp only [a, f]
  module

/-- Applying `φ²` to `(∇_X Q)(Y)` for an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a smooth Hausdorff
Kenmotsu manifold yields `φ² ((∇_X Q) Y) = ((μ - 1) η(Y)) (X - η(X) ξ)`. -/
theorem kenmotsu_etaRicciSoliton_phi_sq_covDerivRicciOperator (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.φ x (S.φ x (covDerivRicciOperator I M X Y x)) =
      ((mu - 1) * S.η x (Y x)) • (X x - S.η x (X x) • S.ξ x) := by
  rw [kenmotsu_etaRicciSoliton_covDerivRicciOperator hK hsol X hY x, map_sub, map_sub,
    map_smul, map_smul, map_smul, map_smul, S.φ_ξ, map_zero, smul_zero, zero_sub,
    phi_sq_sub_eta_smul_ξ]
  module

/-- A nonempty smooth Hausdorff $\phi$-Ricci symmetric Kenmotsu 3-manifold admitting an
$\eta$-Ricci soliton `(g, ξ, λ, μ)` satisfies `μ = 1`. -/
theorem kenmotsu_etaRicciSoliton_mu_eq_one_of_isPhiRicciSymmetric [Nonempty M]
    (hK : IsKenmotsuStructure S) (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hΦ : IsPhiRicciSymmetric S) :
    mu = 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hmu : mu - 1 = 0 := eq_zero_of_smul_horizontal_eq_zero (S := S) hdim x fun X hX ↦ by
    have h0 := (isPhiRicciSymmetric_iff S).mp hΦ hX hξ x
    rwa [kenmotsu_etaRicciSoliton_phi_sq_covDerivRicciOperator hK hsol X hξ x,
      S.η_ξ, mul_one] at h0
  linarith

/-- Let `(M, φ, ξ, η, g)` be a boundaryless nonempty smooth Hausdorff Kenmotsu 3-manifold
admitting an $\eta$-Ricci soliton `(g, ξ, λ, μ)`. If `M` is $\phi$-Ricci symmetric, then `μ = 1`,
`λ = 1`, `Ric = -2 g`, scalar curvature `r = -6`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, `M` has
constant sectional curvature `-1`, and `M` is locally isometric to hyperbolic 3-space `H³(-1)`. -/
theorem theorem_5_1 [I.Boundaryless] [Nonempty M]
    (hK : IsKenmotsuStructure S) (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hΦ : IsPhiRicciSymmetric S) :
    mu = 1 ∧
      lam = 1 ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  have hmu : mu = 1 :=
    kenmotsu_etaRicciSoliton_mu_eq_one_of_isPhiRicciSymmetric hK hdim hsol hΦ
  obtain ⟨hlam, hric, hscal, hcurv, hsec⟩ :=
    kenmotsu_etaRicciSoliton_hyperbolic_of_mu_eq_one hK hdim hsol hmu
  exact ⟨hmu, hlam, hric, hscal, hcurv, hsec,
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec⟩

/-- Operator form of the 3-dimensional Kenmotsu Ricci formula on any smooth Hausdorff
3-dimensional Kenmotsu manifold: `Q u = ((r + 2) / 2) u - (((r + 6) / 2) η(u)) ξ`. -/
theorem kenmotsu_ricciOperator_three (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      (((leviCivitaConnection I M).scalarCurvature x + 2) / 2) • u -
        ((((leviCivitaConnection I M).scalarCurvature x + 6) / 2) * S.η x u) • S.ξ x := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  rw [hTS.ricciOperator_const hdim x u]
  norm_num
  have h1 : (leviCivitaConnection I M).scalarCurvature x / 2 + 1 =
      ((leviCivitaConnection I M).scalarCurvature x + 2) / 2 := by ring
  have h2 : ((leviCivitaConnection I M).scalarCurvature x / 2 + 3) * S.η x u =
      ((leviCivitaConnection I M).scalarCurvature x + 6) / 2 * S.η x u := by ring
  rw [h1, h2]

/-- On any smooth Hausdorff 3-dimensional Kenmotsu manifold, the Reeb field is an eigenvector of
the Ricci operator with eigenvalue `-2`: `Q ξ = -2 ξ`. -/
theorem kenmotsu_ricciOperator_ξ_three (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    ricciOperator I x (S.ξ x) = (-2 : ℝ) • S.ξ x := by
  rw [kenmotsu_ricciOperator_three hK hdim x (S.ξ x), S.η_ξ, mul_one, ← sub_smul]
  congr 1; ring

/-- Soliton-free evaluation of `(∇_X Q)(ξ)` on any smooth Hausdorff 3-dimensional Kenmotsu
manifold: `(∇_X Q)(ξ) = -((r + 6) / 2) (X - η(X) ξ)`. -/
theorem kenmotsu_three_covDerivRicciOperator_ξ (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivRicciOperator I M X S.ξ x =
      (-(((leviCivitaConnection I M).scalarCurvature x + 6) / 2)) •
        (X x - S.η x (X x) • S.ξ x) := by
  have hQξ : (fun y : M ↦ ricciOperator I y (S.ξ y)) = (-2 : ℝ) • S.ξ :=
    funext fun y ↦ kenmotsu_ricciOperator_ξ_three hK hdim y
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivRicciOperator_def, hQξ,
    hcov.smul_const (-2 : ℝ) (S.mdifferentiableAt_ξ x) (Set.mem_univ x), smul_apply,
    kenmotsu_ricciOperator_three hK hdim x (leviCivitaConnection I M S.ξ x (X x)),
    S.η_covDeriv_ξ x (X x), mul_zero, zero_smul, sub_zero, kenmotsu_covDeriv_ξ hK x (X x),
    ← sub_smul]
  congr 1; ring

/-- Soliton-free identity on any smooth Hausdorff 3-dimensional Kenmotsu manifold:
`φ² ((∇_X Q)(ξ)) = ((r + 6) / 2) (X - η(X) ξ)`. -/
theorem kenmotsu_three_phi_sq_covDerivRicciOperator_ξ (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (X : Π x : M, TangentSpace I x) (x : M) :
    S.φ x (S.φ x (covDerivRicciOperator I M X S.ξ x)) =
      (((leviCivitaConnection I M).scalarCurvature x + 6) / 2) •
        (X x - S.η x (X x) • S.ξ x) := by
  rw [kenmotsu_three_covDerivRicciOperator_ξ hK hdim X x, map_smul, map_smul,
    phi_sq_sub_eta_smul_ξ]
  module

/-- Every smooth Hausdorff $\phi$-Ricci symmetric Kenmotsu 3-manifold has constant scalar curvature
`r = -6`, without any soliton hypothesis. -/
theorem kenmotsu_three_scalarCurvature_eq_neg_six_of_isPhiRicciSymmetric
    (hK : IsKenmotsuStructure S) (hdim : Module.finrank ℝ E = 3)
    (hΦ : IsPhiRicciSymmetric S) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = -6 := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hr : ((leviCivitaConnection I M).scalarCurvature x + 6) / 2 = 0 :=
    eq_zero_of_smul_horizontal_eq_zero (S := S) hdim x fun X hX ↦ by
      have h0 := (isPhiRicciSymmetric_iff S).mp hΦ hX hξ x
      rwa [kenmotsu_three_phi_sq_covDerivRicciOperator_ξ hK hdim X x] at h0
  linarith

/-- Every boundaryless smooth Hausdorff $\phi$-Ricci symmetric Kenmotsu 3-manifold (without
assuming an $\eta$-Ricci soliton) has scalar curvature `r = -6`, is Einstein with `Ric = -2 g`, has
curvature tensor `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, has constant sectional curvature `-1`,
and is locally isometric to hyperbolic 3-space `H³(-1)`. -/
theorem kenmotsu_three_hyperbolic_of_isPhiRicciSymmetric [I.Boundaryless]
    (hK : IsKenmotsuStructure S) (hdim : Module.finrank ℝ E = 3)
    (hΦ : IsPhiRicciSymmetric S) :
    (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) ∧
      IsLocallyIsometricToHyperbolicSpace I M := by
  have hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6 :=
    kenmotsu_three_scalarCurvature_eq_neg_six_of_isPhiRicciSymmetric hK hdim hΦ
  obtain ⟨hric, hcurv, hsec⟩ := kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six hK hdim hscal
  exact ⟨hscal, hric, hcurv, hsec,
    isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature hdim hsec⟩

end PhiRicciSymmetric

end Papers.arxiv_2411_14988
