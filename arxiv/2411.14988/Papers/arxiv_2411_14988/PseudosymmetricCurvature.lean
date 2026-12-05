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

public import PaperLib.Geometry.Riemannian.Pseudosymmetry
public import Papers.arxiv_2411_14988.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic

/-!
# $\eta$-Ricci Solitons on Kenmotsu 3-Manifolds Satisfying $R \cdot R = Q(S, R)$

Formalization of Section 6 of K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds*
(`arXiv:2411.14988`), together with a formal comparison between the type-`(1, 3)` curvature
condition used in `(6.4)`–`(6.6)` and Deszcz's type-`(0, 4)` 3-manifold identity referenced on
line 246. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14988.SatisfiesRicciTachibana13`: the type-`(1, 3)` curvature condition
  `R(X, Y) · R = (X ∧_S Y) · R` (`(6.4)`–`(6.6)`), together with its expanded pointwise
  characterization `satisfiesRicciTachibana13_iff_apply`.
- `Papers.arxiv_2411_14988.endoDeriv04` and
  `Papers.arxiv_2411_14988.SatisfiesDeszczRicciTachibana04`: the type-`(0, 4)` derivation action
  and Deszcz's curvature identity `R(u₁, u₂) · R₀ = (u₁ ∧_S u₂) · R₀`.
- `Papers.arxiv_2411_14988.kenmotsu_ricciTachibana13_eq_6_7`,
  `Papers.arxiv_2411_14988.kenmotsu_ricciTachibana13_eq_6_8`,
  `Papers.arxiv_2411_14988.kenmotsu_ricciTensor_eq_neg_two_of_ricciTachibana13`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_eq_6_10`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_eq_6_11`: intermediate equations
  `(6.7)`–`(6.11)`.
- `Papers.arxiv_2411_14988.theorem_6_1`: Theorem 6.1 (`λ = 1`, `μ = 1`, `Ric = -2 g`, and
  Einstein).
- `Papers.arxiv_2411_14988.satisfiesRicciTachibana13_of_constantCurvature` and
  `Papers.arxiv_2411_14988.satisfiesRicciTachibana13_of_isEinsteinWith_neg_two_three`:
  sufficiency criteria showing constant-curvature and 3D Einstein manifolds satisfy `(6.4)`–`(6.6)`.
- `Papers.arxiv_2411_14988.satisfiesDeszczRicciTachibana04_of_finrank_eq_three`,
  `Papers.arxiv_2411_14988.nil_satisfiesDeszczRicciTachibana04`, and
  `Papers.arxiv_2411_14988.nil_not_satisfiesRicciTachibana13`: every 3-dimensional Riemannian
  manifold satisfies the type-`(0, 4)` identity identically, whereas `TauCeti.Nil` refutes the
  type-`(1, 3)` equation `(6.6)`.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Section 6, equations `(6.1)`–`(6.11)` (`\label{ee1}`–`\label{ee11}`) and Theorem 6.1
    (lines 235–294): `SatisfiesRicciTachibana13`, `kenmotsu_ricciTachibana13_eq_6_7` through
    `kenmotsu_etaRicciSoliton_eq_6_11`, and `theorem_6_1`.
  - Section 6, line 246 (Deszcz's 3-dimensional identity):
    `SatisfiesDeszczRicciTachibana04`, `satisfiesDeszczRicciTachibana04_of_finrank_eq_three`.

## Formalization notes

- **Note 1** (Section 6, line 246 vs. `(6.4)`–`(6.6)`): every 3-dimensional Riemannian manifold
  satisfies Deszcz's type-`(0, 4)` identity `SatisfiesDeszczRicciTachibana04`, whereas the
  type-`(1, 3)` condition `SatisfiesRicciTachibana13` fails on `TauCeti.Nil`
  (`nil_not_satisfiesRicciTachibana13`). Keeping `SatisfiesRicciTachibana13` explicit in
  `theorem_6_1` preserves soundness; see `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The type-`(1, 3)` curvature condition `R(X, Y) · R = (X ∧_S Y) · R` on a smooth Hausdorff
Riemannian manifold `(M, g)`. -/
def SatisfiesRicciTachibana13 : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    LinearMap.endoDeriv13 ((leviCivitaConnection I M).curvatureTensor x u v)
      ((leviCivitaConnection I M).curvatureTensor x) =
    BilinForm.tachibana13 ((leviCivitaConnection I M).ricciTensor x)
      ((leviCivitaConnection I M).curvatureTensor x) u v

/-- Unfolding lemma for `SatisfiesRicciTachibana13`. -/
theorem satisfiesRicciTachibana13_def :
    SatisfiesRicciTachibana13 I M ↔
      ∀ (x : M) (u v : TangentSpace I x),
        LinearMap.endoDeriv13 ((leviCivitaConnection I M).curvatureTensor x u v)
          ((leviCivitaConnection I M).curvatureTensor x) =
        BilinForm.tachibana13 ((leviCivitaConnection I M).ricciTensor x)
          ((leviCivitaConnection I M).curvatureTensor x) u v := Iff.rfl

/-- Characterization of `SatisfiesRicciTachibana13`. -/
@[simp, grind =]
theorem satisfiesRicciTachibana13_iff :
    SatisfiesRicciTachibana13 I M ↔
      ∀ (x : M) (u v : TangentSpace I x),
        LinearMap.endoDeriv13 ((leviCivitaConnection I M).curvatureTensor x u v)
          ((leviCivitaConnection I M).curvatureTensor x) =
        BilinForm.tachibana13 ((leviCivitaConnection I M).ricciTensor x)
          ((leviCivitaConnection I M).curvatureTensor x) u v := Iff.rfl

/-- Expanded pointwise characterization of `SatisfiesRicciTachibana13`. -/
theorem satisfiesRicciTachibana13_iff_apply :
    SatisfiesRicciTachibana13 I M ↔
      ∀ (x : M) (X Y U V W : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x X Y
            ((leviCivitaConnection I M).curvatureTensor x U V W) -
          (leviCivitaConnection I M).curvatureTensor x
            ((leviCivitaConnection I M).curvatureTensor x X Y U) V W -
          (leviCivitaConnection I M).curvatureTensor x U
            ((leviCivitaConnection I M).curvatureTensor x X Y V) W -
          (leviCivitaConnection I M).curvatureTensor x U V
            ((leviCivitaConnection I M).curvatureTensor x X Y W) =
        (leviCivitaConnection I M).ricciTensor x Y
            ((leviCivitaConnection I M).curvatureTensor x U V W) • X -
          (leviCivitaConnection I M).ricciTensor x X
            ((leviCivitaConnection I M).curvatureTensor x U V W) • Y -
          (leviCivitaConnection I M).ricciTensor x Y U •
            (leviCivitaConnection I M).curvatureTensor x X V W +
          (leviCivitaConnection I M).ricciTensor x X U •
            (leviCivitaConnection I M).curvatureTensor x Y V W -
          (leviCivitaConnection I M).ricciTensor x Y V •
            (leviCivitaConnection I M).curvatureTensor x U X W +
          (leviCivitaConnection I M).ricciTensor x X V •
            (leviCivitaConnection I M).curvatureTensor x U Y W -
          (leviCivitaConnection I M).ricciTensor x Y W •
            (leviCivitaConnection I M).curvatureTensor x U V X +
          (leviCivitaConnection I M).ricciTensor x X W •
            (leviCivitaConnection I M).curvatureTensor x U V Y := by
  constructor
  · intro h x X Y U V W
    have hx := congrArg
      (fun f : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
          TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ f U V W)
      (h x X Y)
    simp only [LinearMap.endoDeriv13_apply, BilinForm.tachibana13_apply] at hx
    rw [hx]; abel
  · intro h x X Y
    ext U V W
    simp only [LinearMap.endoDeriv13_apply, BilinForm.tachibana13_apply]
    rw [h x X Y U V W]; abel

/-- Derivation action of an endomorphism `A : V →ₗ[ℝ] V` on a `(0, 4)` tensor
`T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ`:
`(A · T)(u, v, w, z) = -T(A u, v, w, z) - T(u, A v, w, z) - T(u, v, A w, z) - T(u, v, w, A z)`. -/
def endoDeriv04 {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) : ℝ :=
  -T (A u) v w z - T u (A v) w z - T u v (A w) z - T u v w (A z)

/-- Unfolding identity for `endoDeriv04`. -/
theorem endoDeriv04_def {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    endoDeriv04 A T = fun u v w z ↦
      -T (A u) v w z - T u (A v) w z - T u v (A w) z - T u v w (A z) := (rfl)

/-- Evaluation formula for `endoDeriv04`. -/
@[simp, grind =]
theorem endoDeriv04_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) :
    endoDeriv04 A T u v w z =
      -T (A u) v w z - T u (A v) w z - T u v (A w) z - T u v w (A z) := (rfl)

/-- Deszcz's type-`(0, 4)` curvature condition `R(u₁, u₂) · R₀ = (u₁ ∧_S u₂) · R₀` on the covariant
Riemann curvature tensor `R₀(v₁, v₂, v₃, v₄) = ⟪R(v₁, v₂) v₃, v₄⟫`. -/
def SatisfiesDeszczRicciTachibana04 : Prop :=
  ∀ (x : M) (u₁ u₂ v₁ v₂ v₃ v₄ : TangentSpace I x),
    endoDeriv04 ((leviCivitaConnection I M).curvatureTensor x u₁ u₂)
      ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ =
    endoDeriv04 (BilinForm.wedgeEndo ((leviCivitaConnection I M).ricciTensor x) u₁ u₂)
      ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄

/-- Unfolding lemma for `SatisfiesDeszczRicciTachibana04`. -/
theorem satisfiesDeszczRicciTachibana04_def :
    SatisfiesDeszczRicciTachibana04 I M ↔
      ∀ (x : M) (u₁ u₂ v₁ v₂ v₃ v₄ : TangentSpace I x),
        endoDeriv04 ((leviCivitaConnection I M).curvatureTensor x u₁ u₂)
          ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ =
        endoDeriv04 (BilinForm.wedgeEndo ((leviCivitaConnection I M).ricciTensor x) u₁ u₂)
          ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ := Iff.rfl

/-- Characterization of `SatisfiesDeszczRicciTachibana04`. -/
@[simp, grind =]
theorem satisfiesDeszczRicciTachibana04_iff :
    SatisfiesDeszczRicciTachibana04 I M ↔
      ∀ (x : M) (u₁ u₂ v₁ v₂ v₃ v₄ : TangentSpace I x),
        endoDeriv04 ((leviCivitaConnection I M).curvatureTensor x u₁ u₂)
          ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ =
        endoDeriv04 (BilinForm.wedgeEndo ((leviCivitaConnection I M).ricciTensor x) u₁ u₂)
          ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ := Iff.rfl

end Definitions

section Section6Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- For a metric skew-adjoint endomorphism `A`, pairing the `(1, 3)` derivation `A · R` with `v₄`
agrees with the `(0, 4)` derivation `A · R₀`. In particular, `R(u₁, u₂) · R` and `R(u₁, u₂) · R₀`
always agree, whereas `(u₁ ∧_S u₂) · R` and `(u₁ ∧_S u₂) · R₀` disagree whenever `u₁ ∧_S u₂` fails
to be `g`-skew-adjoint. -/
theorem inner_endoDeriv13_eq_endoDeriv04_of_skew
    (x : M) (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ w z : TangentSpace I x, inner ℝ (A w) z + inner ℝ w (A z) = 0)
    (v₁ v₂ v₃ v₄ : TangentSpace I x) :
    inner ℝ (LinearMap.endoDeriv13 A ((leviCivitaConnection I M).curvatureTensor x) v₁ v₂ v₃) v₄ =
      endoDeriv04 A ((leviCivitaConnection I M).riemannCurvatureTensor x) v₁ v₂ v₃ v₄ := by
  have hswap : inner ℝ (A ((leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃)) v₄ =
      -inner ℝ ((leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃) (A v₄) :=
    eq_neg_of_add_eq_zero_left (hA ((leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃) v₄)
  simp only [LinearMap.endoDeriv13_apply, endoDeriv04_apply,
    (leviCivitaConnection I M).riemannCurvatureTensor_apply, inner_sub_left, hswap]
  ring

/-- Substitution of `X = U = ξ` in `R · R = Q(S, R)` on a 3-dimensional smooth Hausdorff Kenmotsu
manifold. -/
theorem kenmotsu_ricciTachibana13_eq_6_7 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hRT : SatisfiesRicciTachibana13 I M)
    (x : M) (Y V W : TangentSpace I x) :
    -inner ℝ V W • Y + inner ℝ Y W • V - (leviCivitaConnection I M).curvatureTensor x Y V W =
      (S.η x W * (leviCivitaConnection I M).ricciTensor x Y V) • S.ξ x -
        (2 * inner ℝ V W) • Y - (2 : ℝ) • (leviCivitaConnection I M).curvatureTensor x Y V W +
        (2 * inner ℝ Y W * S.η x V) • S.ξ x -
        (leviCivitaConnection I M).ricciTensor x Y W • V +
        ((leviCivitaConnection I M).ricciTensor x Y W * S.η x V) • S.ξ x +
        (2 * inner ℝ Y V * S.η x W) • S.ξ x := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hsymm : ∀ u v : TangentSpace I x, cov.ricciTensor x u v = cov.ricciTensor x v u :=
    fun u v ↦ IsMetricCompatible.ricciTensor_comm cov hmc ht x u v
  have hSξr : ∀ u : TangentSpace I x, cov.ricciTensor x u (S.ξ x) = -2 * S.η x u :=
    fun u ↦ kenmotsu_ricciTensor_ξ_three hK hdim x u
  have hSξl : ∀ u : TangentSpace I x, cov.ricciTensor x (S.ξ x) u = -2 * S.η x u :=
    fun u ↦ by rw [hsymm, hSξr]
  have h66 := (satisfiesRicciTachibana13_iff_apply I M).mp hRT x (S.ξ x) Y (S.ξ x) V W
  change cov.curvatureTensor x (S.ξ x) Y (cov.curvatureTensor x (S.ξ x) V W) -
      cov.curvatureTensor x (cov.curvatureTensor x (S.ξ x) Y (S.ξ x)) V W -
      cov.curvatureTensor x (S.ξ x) (cov.curvatureTensor x (S.ξ x) Y V) W -
      cov.curvatureTensor x (S.ξ x) V (cov.curvatureTensor x (S.ξ x) Y W) =
    cov.ricciTensor x Y (cov.curvatureTensor x (S.ξ x) V W) • S.ξ x -
      cov.ricciTensor x (S.ξ x) (cov.curvatureTensor x (S.ξ x) V W) • Y -
      cov.ricciTensor x Y (S.ξ x) • cov.curvatureTensor x (S.ξ x) V W +
      cov.ricciTensor x (S.ξ x) (S.ξ x) • cov.curvatureTensor x Y V W -
      cov.ricciTensor x Y V • cov.curvatureTensor x (S.ξ x) (S.ξ x) W +
      cov.ricciTensor x (S.ξ x) V • cov.curvatureTensor x (S.ξ x) Y W -
      cov.ricciTensor x Y W • cov.curvatureTensor x (S.ξ x) V (S.ξ x) +
      cov.ricciTensor x (S.ξ x) W • cov.curvatureTensor x (S.ξ x) V Y at h66
  have hlhs :
      cov.curvatureTensor x (S.ξ x) Y (cov.curvatureTensor x (S.ξ x) V W) -
        cov.curvatureTensor x (cov.curvatureTensor x (S.ξ x) Y (S.ξ x)) V W -
        cov.curvatureTensor x (S.ξ x) (cov.curvatureTensor x (S.ξ x) Y V) W -
        cov.curvatureTensor x (S.ξ x) V (cov.curvatureTensor x (S.ξ x) Y W) =
      -inner ℝ V W • Y + inner ℝ Y W • V - cov.curvatureTensor x Y V W := by
    rw [kenmotsu_curvatureTensor_ξ_left hK x V W, kenmotsu_curvatureTensor_ξ_ξ hK x Y,
      kenmotsu_curvatureTensor_ξ_left hK x Y V, kenmotsu_curvatureTensor_ξ_left hK x Y W]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      cov.curvatureTensor_self, smul_zero, sub_zero]
    rw [kenmotsu_curvatureTensor_ξ_left hK x Y V, kenmotsu_curvatureTensor_ξ_ξ hK x Y,
      kenmotsu_curvatureTensor_ξ_left hK x V W, kenmotsu_curvatureTensor_ξ_left hK x Y W,
      kenmotsu_curvatureTensor_ξ_left hK x V Y, kenmotsu_curvatureTensor_ξ_ξ hK x V,
      real_inner_comm V Y]
    module
  have hrhs :
      cov.ricciTensor x Y (cov.curvatureTensor x (S.ξ x) V W) • S.ξ x -
        cov.ricciTensor x (S.ξ x) (cov.curvatureTensor x (S.ξ x) V W) • Y -
        cov.ricciTensor x Y (S.ξ x) • cov.curvatureTensor x (S.ξ x) V W +
        cov.ricciTensor x (S.ξ x) (S.ξ x) • cov.curvatureTensor x Y V W -
        cov.ricciTensor x Y V • cov.curvatureTensor x (S.ξ x) (S.ξ x) W +
        cov.ricciTensor x (S.ξ x) V • cov.curvatureTensor x (S.ξ x) Y W -
        cov.ricciTensor x Y W • cov.curvatureTensor x (S.ξ x) V (S.ξ x) +
        cov.ricciTensor x (S.ξ x) W • cov.curvatureTensor x (S.ξ x) V Y =
      (S.η x W * cov.ricciTensor x Y V) • S.ξ x - (2 * inner ℝ V W) • Y -
        (2 : ℝ) • cov.curvatureTensor x Y V W + (2 * inner ℝ Y W * S.η x V) • S.ξ x -
        cov.ricciTensor x Y W • V + (cov.ricciTensor x Y W * S.η x V) • S.ξ x +
        (2 * inner ℝ Y V * S.η x W) • S.ξ x := by
    rw [kenmotsu_curvatureTensor_ξ_left hK x V W, kenmotsu_curvatureTensor_ξ_left hK x Y W,
      kenmotsu_curvatureTensor_ξ_ξ hK x V, kenmotsu_curvatureTensor_ξ_left hK x V Y,
      cov.curvatureTensor_self, LinearMap.zero_apply, smul_zero, sub_zero]
    simp only [map_sub, map_smul, smul_eq_mul, hSξr, hSξl, S.η_ξ, real_inner_comm V Y]
    module
  rw [← hlhs, ← hrhs]
  exact h66

/-- Inner product of the `X = U = ξ` Tachibana identity with `Z`. -/
theorem kenmotsu_ricciTachibana13_eq_6_8 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hRT : SatisfiesRicciTachibana13 I M)
    (x : M) (Y V W Z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x Y V W) Z +
      inner ℝ V W * inner ℝ Y Z + inner ℝ Y W * inner ℝ V Z +
      (leviCivitaConnection I M).ricciTensor x Y W * inner ℝ V Z -
      (leviCivitaConnection I M).ricciTensor x Y V * S.η x W * S.η x Z -
      (leviCivitaConnection I M).ricciTensor x Y W * S.η x V * S.η x Z -
      2 * inner ℝ Y V * S.η x W * S.η x Z -
      2 * inner ℝ Y W * S.η x V * S.η x Z = 0 := by
  have h67 := congrArg (fun u : TangentSpace I x ↦ inner ℝ u Z)
    (kenmotsu_ricciTachibana13_eq_6_7 hK hdim hRT x Y V W)
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, S.inner_ξ_left] at h67
  linarith

/-- Contracting the `X = U = ξ` Tachibana identity over an orthonormal basis of the 3-dimensional
tangent space yields `Ric(Y, Z) = -2 ⟪Y, Z⟫`, without any soliton hypothesis. -/
theorem kenmotsu_ricciTensor_eq_neg_two_of_ricciTachibana13 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hRT : SatisfiesRicciTachibana13 I M)
    (x : M) (Y Z : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x Y Z = -2 * inner ℝ Y Z := by
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  have hsum : ∑ i, (inner ℝ (cov.curvatureTensor x Y (b i) (b i)) Z +
      inner ℝ (b i) (b i) * inner ℝ Y Z + inner ℝ Y (b i) * inner ℝ (b i) Z +
      cov.ricciTensor x Y (b i) * inner ℝ (b i) Z -
      cov.ricciTensor x Y (b i) * S.η x (b i) * S.η x Z -
      cov.ricciTensor x Y (b i) * S.η x (b i) * S.η x Z -
      2 * inner ℝ Y (b i) * S.η x (b i) * S.η x Z -
      2 * inner ℝ Y (b i) * S.η x (b i) * S.η x Z) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ kenmotsu_ricciTachibana13_eq_6_8 hK hdim hRT x Y (b i) (b i) Z
  have hcurv : ∑ i, inner ℝ (cov.curvatureTensor x Y (b i) (b i)) Z = cov.ricciTensor x Y Z := by
    rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b Y Z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← cov.riemannCurvatureTensor_apply x Y (b i) (b i) Z,
      cov.riemannCurvatureTensor_antisymm_first x Y (b i) (b i) Z,
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x (b i) Y (b i) Z, neg_neg]
  have hnorm : ∑ i, inner ℝ (b i) (b i) = 3 := by
    simp only [b.inner_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hdimT, Nat.cast_ofNat]
  have hparseval : ∑ i, inner ℝ Y (b i) * inner ℝ (b i) Z = inner ℝ Y Z := by
    simpa only [real_inner_comm] using b.sum_inner_mul_inner Y Z
  have hparseval_ξ : ∑ i, inner ℝ Y (b i) * S.η x (b i) = S.η x Y := by
    have hp := b.sum_inner_mul_inner Y (S.ξ x)
    have hrew : ∀ i, inner ℝ Y (b i) * inner ℝ (b i) (S.ξ x) = inner ℝ Y (b i) * S.η x (b i) :=
      fun i ↦ by rw [S.inner_ξ_right]
    simp_rw [hrew] at hp
    rw [hp, S.inner_ξ_right]
  have hric_inner : ∑ i, cov.ricciTensor x Y (b i) * inner ℝ (b i) Z = cov.ricciTensor x Y Z := by
    calc ∑ i, cov.ricciTensor x Y (b i) * inner ℝ (b i) Z
        = ∑ i, cov.ricciTensor x Y (inner ℝ (b i) Z • b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = cov.ricciTensor x Y (∑ i, inner ℝ (b i) Z • b i) := (map_sum _ _ _).symm
      _ = cov.ricciTensor x Y Z := by
            congr 1; simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr' Z
  have hric_η : ∑ i, cov.ricciTensor x Y (b i) * S.η x (b i) = -2 * S.η x Y := by
    calc ∑ i, cov.ricciTensor x Y (b i) * S.η x (b i)
        = ∑ i, cov.ricciTensor x Y (b i) * inner ℝ (b i) (S.ξ x) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [S.inner_ξ_right]
      _ = ∑ i, cov.ricciTensor x Y (inner ℝ (b i) (S.ξ x) • b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = cov.ricciTensor x Y (∑ i, inner ℝ (b i) (S.ξ x) • b i) := (map_sum _ _ _).symm
      _ = cov.ricciTensor x Y (S.ξ x) := by
            congr 1; simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr' (S.ξ x)
      _ = -2 * S.η x Y := kenmotsu_ricciTensor_ξ_three hK hdim x Y
  have h2 : ∑ i, (2 : ℝ) * inner ℝ Y (b i) * S.η x (b i) = 2 * S.η x Y := by
    calc ∑ i, (2 : ℝ) * inner ℝ Y (b i) * S.η x (b i)
        = 2 * ∑ i, inner ℝ Y (b i) * S.η x (b i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * S.η x Y := by rw [hparseval_ξ]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  rw [hcurv, hnorm, hparseval, hric_inner, hric_η, h2] at hsum
  linarith

/-- Any 3-dimensional smooth Hausdorff Kenmotsu manifold satisfying `SatisfiesRicciTachibana13` is
Einstein with constant `-2`. -/
theorem kenmotsu_isEinsteinWith_neg_two_of_ricciTachibana13 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (hRT : SatisfiesRicciTachibana13 I M) :
    (leviCivitaConnection I M).IsEinsteinWith (-2) :=
  ((leviCivitaConnection I M).isEinsteinWith_iff (-2)).mpr
    (kenmotsu_ricciTensor_eq_neg_two_of_ricciTachibana13 hK hdim hRT)

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold with $\eta$-Ricci soliton
`(g, ξ, λ, μ)`, eliminating `μ` via `λ + μ = 2` gives
`Ric(Y, Z) = -(λ + 1) ⟪Y, Z⟫ + (λ - 1) η(Y) η(Z)`. -/
theorem kenmotsu_etaRicciSoliton_eq_6_10 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (x : M) (Y Z : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x Y Z =
      -(lam + 1) * inner ℝ Y Z + (lam - 1) * S.η x Y * S.η x Z := by
  have h12 := kenmotsu_etaRicciSoliton_lam_mu_of_scalarCurvature hK hdim hsol x
  have hsum : lam + mu = 2 := by linarith
  have h216 := kenmotsu_etaRicciSoliton_ricciTensor hK hsol x Y Z
  have hmu : mu - 1 = -(lam - 1) := by linarith
  rw [h216, hmu]; ring

/-- Comparing `Ric = -2 g` with the soliton Ricci formula gives
`(λ - 1) (⟪Y, Z⟫ - η(Y) η(Z)) = 0`. -/
theorem kenmotsu_etaRicciSoliton_eq_6_11 (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hRT : SatisfiesRicciTachibana13 I M) (x : M) (Y Z : TangentSpace I x) :
    (lam - 1) * (inner ℝ Y Z - S.η x Y * S.η x Z) = 0 := by
  have h69 := kenmotsu_ricciTensor_eq_neg_two_of_ricciTachibana13 hK hdim hRT x Y Z
  have h610 := kenmotsu_etaRicciSoliton_eq_6_10 hK hdim hsol x Y Z
  linarith

/-- Let `(M, φ, ξ, η, g)` be a nonempty 3-dimensional smooth Hausdorff Kenmotsu manifold. If
`(g, ξ, λ, μ)` is an $\eta$-Ricci soliton on `M` and the type-`(1, 3)` curvature condition
`R · R = Q(S, R)` holds, then `λ = 1`, `μ = 1`, `Ric = -2 g`, and `M` is Einstein. -/
theorem theorem_6_1 [Nonempty M] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu)
    (hRT : SatisfiesRicciTachibana13 I M) :
    lam = 1 ∧ mu = 1 ∧ (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (leviCivitaConnection I M).IsEinstein := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨b, hb2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have h611 := kenmotsu_etaRicciSoliton_eq_6_11 hK hdim hsol hRT x (b 0) (b 0)
  rw [b.inner_eq_one, hη0] at h611
  have hlam : lam = 1 := by linarith
  have hsum := proposition_2_1_lam_add_mu hK hdim hsol
  have hmu : mu = 1 := by linarith
  have heinW := kenmotsu_isEinsteinWith_neg_two_of_ricciTachibana13 hK hdim hRT
  exact ⟨hlam, hmu, heinW, heinW.isEinstein⟩

/-- Any Riemannian manifold whose curvature tensor has constant-curvature form
`R(u, v) w = κ (⟪v, w⟫ u - ⟪u, w⟫ v)` satisfies `SatisfiesRicciTachibana13` (with both sides
vanishing identically). -/
theorem satisfiesRicciTachibana13_of_constantCurvature (κ : ℝ)
    (hcurv : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ • (inner ℝ v w • u - inner ℝ u w • v)) :
    SatisfiesRicciTachibana13 I M := by
  intro x u v
  let cov := leviCivitaConnection I M
  let g : BilinForm ℝ (TangentSpace I x) := innerₗ (TangentSpace I x)
  have hg : g.IsSymm := ⟨fun a b ↦ real_inner_comm b a⟩
  have hR : cov.curvatureTensor x = κ • g.wedgeEndoBilin := by
    ext a b c
    simpa [g, BilinForm.wedgeEndoBilin_apply, BilinForm.wedgeEndo_apply] using hcurv x a b c
  have hRic : cov.ricciTensor x =
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) * κ) • g := by
    simpa [g] using cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x κ (hcurv x)
  have hRuv : cov.curvatureTensor x u v = κ • g.wedgeEndo u v := by
    rw [hR]; ext w; simp [BilinForm.wedgeEndoBilin_apply]
  have hlhs : LinearMap.endoDeriv13 (cov.curvatureTensor x u v) (cov.curvatureTensor x) = 0 := by
    rw [hRuv, hR, LinearMap.endoDeriv13_smul_left, LinearMap.endoDeriv13_smul_right,
      ← BilinForm.tachibana13_def, BilinForm.tachibana13_wedgeEndoBilin hg u v,
      smul_zero, smul_zero]
  have hrhs : BilinForm.tachibana13 (cov.ricciTensor x) (cov.curvatureTensor x) u v = 0 := by
    rw [hRic, hR, BilinForm.tachibana13_def, BilinForm.wedgeEndo_smul_form,
      LinearMap.endoDeriv13_smul_left, LinearMap.endoDeriv13_smul_right,
      ← BilinForm.tachibana13_def, BilinForm.tachibana13_wedgeEndoBilin hg u v,
      smul_zero, smul_zero]
  rw [hlhs, hrhs]

/-- Every 3-dimensional Einstein manifold with `Ric = c g` has constant curvature `κ = c / 2` and
therefore satisfies `SatisfiesRicciTachibana13`. -/
theorem satisfiesRicciTachibana13_of_isEinsteinWith_three (hdim : Module.finrank ℝ E = 3)
    {c : ℝ} (hein : (leviCivitaConnection I M).IsEinsteinWith c) :
    SatisfiesRicciTachibana13 I M := by
  apply satisfiesRicciTachibana13_of_constantCurvature (c / 2)
  intro x u v w
  have hric : ∀ a b : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x a b = c * inner ℝ a b :=
    ((leviCivitaConnection I M).isEinsteinWith_iff c).mp hein x
  have hQ : ∀ a : TangentSpace I x, ricciOperator I x a = c • a := fun a ↦ by
    apply ext_inner_right ℝ
    intro b
    rw [inner_ricciOperator, hric a b, real_inner_smul_left]
  have hscal : (leviCivitaConnection I M).scalarCurvature x = 3 * c := by
    rw [CovariantDerivative.scalarCurvature_eq_of_isEinsteinWith hein x, hdim]
    norm_num
  rw [curvatureTensor_eq_three_dim hdim x u v w, hQ u, hQ v, hric v w, hric u w, hscal]
  module

/-- Every 3-dimensional Einstein manifold with `Ric = -2 g` satisfies
`SatisfiesRicciTachibana13`. -/
theorem satisfiesRicciTachibana13_of_isEinsteinWith_neg_two_three (hdim : Module.finrank ℝ E = 3)
    (hein : (leviCivitaConnection I M).IsEinsteinWith (-2)) :
    SatisfiesRicciTachibana13 I M :=
  satisfiesRicciTachibana13_of_isEinsteinWith_three hdim hein

end Section6Proof

section Erratum1Deszcz3D

private theorem endoDeriv04_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) :
    endoDeriv04 (0 : V →ₗ[ℝ] V) T u v w z = 0 := by simp [endoDeriv04_apply]

private theorem endoDeriv04_add_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A₁ A₂ : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) :
    endoDeriv04 (A₁ + A₂) T u v w z = endoDeriv04 A₁ T u v w z + endoDeriv04 A₂ T u v w z := by
  simp only [endoDeriv04_apply, LinearMap.add_apply, map_add]; ring

private theorem endoDeriv04_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) :
    endoDeriv04 (c • A) T u v w z = c * endoDeriv04 A T u v w z := by
  simp only [endoDeriv04_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring

private theorem endoDeriv04_neg_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) :
    endoDeriv04 (-A) T u v w z = -endoDeriv04 A T u v w z := by
  simp only [endoDeriv04_apply, LinearMap.neg_apply, map_neg]; ring

private theorem endoDeriv04_swap_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ a b c d, T a b c d = -T b a c d) (u v w z : V) :
    endoDeriv04 A T v u w z = -endoDeriv04 A T u v w z := by
  simp only [endoDeriv04_apply]
  rw [hT (A v) u w z, hT v (A u) w z, hT v u (A w) z, hT v u w (A z)]; ring

private theorem endoDeriv04_swap_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ a b c d, T a b c d = -T a b d c) (u v w z : V) :
    endoDeriv04 A T u v z w = -endoDeriv04 A T u v w z := by
  simp only [endoDeriv04_apply]
  rw [hT (A u) v z w, hT u (A v) z w, hT u v (A z) w, hT u v z (A w)]; ring

private theorem endoDeriv04_self_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ a b c d, T a b c d = -T b a c d) (u w z : V) :
    endoDeriv04 A T u u w z = 0 := by
  have h := endoDeriv04_swap_first A T hT u u w z; linarith

private theorem endoDeriv04_self_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ a b c d, T a b c d = -T a b d c) (u v w : V) :
    endoDeriv04 A T u v w w = 0 := by
  have h := endoDeriv04_swap_last A T hT u v w w; linarith

private theorem linear_prop_of_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (P : V → Prop)
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℝ) x, P x → P (c • x))
    (hbasis : ∀ i, P (b i)) (v : V) : P v := by
  rw [← b.sum_repr' v]
  exact Finset.sum_induction _ P hadd hzero fun i _ ↦ hsmul _ _ (hbasis i)

private theorem endoDeriv04_eq_of_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (A B : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hbasis : ∀ j₁ j₂ j₃ j₄,
      endoDeriv04 A T (b j₁) (b j₂) (b j₃) (b j₄) =
        endoDeriv04 B T (b j₁) (b j₂) (b j₃) (b j₄))
    (v₁ v₂ v₃ v₄ : V) :
    endoDeriv04 A T v₁ v₂ v₃ v₄ = endoDeriv04 B T v₁ v₂ v₃ v₄ := by
  revert v₁ v₂ v₃ v₄
  intro v₁
  refine linear_prop_of_orthonormalBasis b
    (fun v₁ ↦ ∀ v₂ v₃ v₄, endoDeriv04 A T v₁ v₂ v₃ v₄ = endoDeriv04 B T v₁ v₂ v₃ v₄)
    (fun _ _ _ ↦ by simp [endoDeriv04_apply])
    (fun _ _ h₁ h₂ v₂ v₃ v₄ ↦ by
      have ha := h₁ v₂ v₃ v₄; have hb := h₂ v₂ v₃ v₄
      simp only [endoDeriv04_apply, map_add, LinearMap.add_apply] at ha hb ⊢
      linear_combination ha + hb)
    (fun c _ h₁ v₂ v₃ v₄ ↦ by
      have ha := h₁ v₂ v₃ v₄
      simp only [endoDeriv04_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
      linear_combination c * ha)
    (fun j₁ ↦ ?_) v₁
  intro v₂
  refine linear_prop_of_orthonormalBasis b
    (fun v₂ ↦ ∀ v₃ v₄, endoDeriv04 A T (b j₁) v₂ v₃ v₄ = endoDeriv04 B T (b j₁) v₂ v₃ v₄)
    (fun _ _ ↦ by simp [endoDeriv04_apply])
    (fun _ _ h₁ h₂ v₃ v₄ ↦ by
      have ha := h₁ v₃ v₄; have hb := h₂ v₃ v₄
      simp only [endoDeriv04_apply, map_add, LinearMap.add_apply] at ha hb ⊢
      linear_combination ha + hb)
    (fun c _ h₁ v₃ v₄ ↦ by
      have ha := h₁ v₃ v₄
      simp only [endoDeriv04_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
      linear_combination c * ha)
    (fun j₂ ↦ ?_) v₂
  intro v₃
  refine linear_prop_of_orthonormalBasis b
    (fun v₃ ↦ ∀ v₄, endoDeriv04 A T (b j₁) (b j₂) v₃ v₄ = endoDeriv04 B T (b j₁) (b j₂) v₃ v₄)
    (fun _ ↦ by simp [endoDeriv04_apply])
    (fun _ _ h₁ h₂ v₄ ↦ by
      have ha := h₁ v₄; have hb := h₂ v₄
      simp only [endoDeriv04_apply, map_add, LinearMap.add_apply] at ha hb ⊢
      linear_combination ha + hb)
    (fun c _ h₁ v₄ ↦ by
      have ha := h₁ v₄
      simp only [endoDeriv04_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
      linear_combination c * ha)
    (fun j₃ ↦ ?_) v₃
  intro v₄
  refine linear_prop_of_orthonormalBasis b
    (fun v₄ ↦ endoDeriv04 A T (b j₁) (b j₂) (b j₃) v₄ = endoDeriv04 B T (b j₁) (b j₂) (b j₃) v₄)
    (by simp [endoDeriv04_apply])
    (fun _ _ h₁ h₂ ↦ by
      simp only [endoDeriv04_apply, map_add] at h₁ h₂ ⊢
      linear_combination h₁ + h₂)
    (fun c _ h₁ ↦ by
      simp only [endoDeriv04_apply, map_smul, smul_eq_mul] at h₁ ⊢
      linear_combination c * h₁)
    (fun j₄ ↦ hbasis j₁ j₂ j₃ j₄) v₄

private theorem forall_fin3_pair_of_lt {P : Fin 3 → Fin 3 → Prop}
    (hsym : ∀ i j, P i j → P j i) (hdiag : ∀ i, P i i)
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) (i j : Fin 3) : P i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact hdiag _ | exact h01 | exact h02 | exact h12
    | exact hsym _ _ h01 | exact hsym _ _ h02 | exact hsym _ _ h12

section General3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Deszcz's 3-dimensional identity**: every 3-dimensional smooth Hausdorff Riemannian manifold
satisfies the type-`(0, 4)` equation `R(u₁, u₂) · R₀ = (u₁ ∧_S u₂) · R₀` identically. -/
theorem satisfiesDeszczRicciTachibana04_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3) :
    SatisfiesDeszczRicciTachibana04 I M := by
  intro x
  let cov := leviCivitaConnection I M
  let R := cov.curvatureTensor x
  let R0 := cov.riemannCurvatureTensor x
  let S : BilinForm ℝ (TangentSpace I x) := cov.ricciTensor x
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  have hQsymm : (ricciOperator I x).IsSymmetric := fun u v ↦ by
    rw [inner_ricciOperator, inner_ricciOperator_left]
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) := hQsymm.eigenvectorBasis hdimT
  let ρ : Fin 3 → ℝ := hQsymm.eigenvalues hdimT
  have hQ : ∀ i : Fin 3, ricciOperator I x (b i) = ρ i • b i :=
    fun i ↦ hQsymm.apply_eigenvectorBasis hdimT i
  have hinner : ∀ i j : Fin 3, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hS : ∀ i j : Fin 3, S (b i) (b j) = if i = j then ρ i else 0 := fun i j ↦ by
    change cov.ricciTensor x (b i) (b j) = _
    rw [← inner_ricciOperator, hQ i, real_inner_smul_left, hinner i j]
    split_ifs <;> ring
  have hr : cov.scalarCurvature x = ρ 0 + ρ 1 + ρ 2 := by
    rw [cov.scalarCurvature_eq_sum x b, Fin.sum_univ_three]
    change S (b 0) (b 0) + S (b 1) (b 1) + S (b 2) (b 2) = _
    simp [hS]
  let K : Fin 3 → Fin 3 → ℝ := fun i j ↦ ρ i + ρ j - (ρ 0 + ρ 1 + ρ 2) / 2
  have hR : ∀ i j k : Fin 3,
      R (b i) (b j) (b k) =
        K i j • ((if j = k then (1 : ℝ) else 0) • b i -
          (if i = k then (1 : ℝ) else 0) • b j) := fun i j k ↦ by
    change cov.curvatureTensor x (b i) (b j) (b k) = _
    rw [curvatureTensor_eq_three_dim hdim x (b i) (b j) (b k), hQ i, hQ j, hr]
    change inner ℝ (b j) (b k) • (ρ i • b i) - inner ℝ (b i) (b k) • (ρ j • b j) +
        S (b j) (b k) • b i - S (b i) (b k) • b j -
        ((ρ 0 + ρ 1 + ρ 2) / 2) • (inner ℝ (b j) (b k) • b i - inner ℝ (b i) (b k) • b j) = _
    rw [hinner j k, hinner i k, hS j k, hS i k]
    simp only [K]
    split_ifs <;> module
  have hR0 : ∀ i j k l : Fin 3,
      R0 (b i) (b j) (b k) (b l) =
        K i j * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0) -
          (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) := fun i j k l ↦ by
    change cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l) = _
    rw [cov.riemannCurvatureTensor_apply x (b i) (b j) (b k) (b l)]
    change inner ℝ (R (b i) (b j) (b k)) (b l) = _
    rw [hR i j k, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hinner i l, hinner j l]
  have hW : ∀ i j k : Fin 3,
      S.wedgeEndo (b i) (b j) (b k) =
        (if j = k then ρ j else 0) • b i - (if i = k then ρ i else 0) • b j := fun i j k ↦ by
    rw [BilinForm.wedgeEndo_apply, hS j k, hS i k]
  have hR0_skew1 : ∀ a b c d, R0 a b c d = -R0 b a c d :=
    fun a b c d ↦ cov.riemannCurvatureTensor_antisymm_first x a b c d
  have hR0_skew2 : ∀ a b c d, R0 a b c d = -R0 a b d c :=
    fun a b c d ↦ IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x a b c d
  have hbasis : ∀ i₁ i₂ j₁ j₂ j₃ j₄ : Fin 3,
      endoDeriv04 (R (b i₁) (b i₂)) R0 (b j₁) (b j₂) (b j₃) (b j₄) =
        endoDeriv04 (S.wedgeEndo (b i₁) (b i₂)) R0 (b j₁) (b j₂) (b j₃) (b j₄) := by
    intro i₁ i₂
    refine forall_fin3_pair_of_lt
      (P := fun p q ↦ ∀ j₁ j₂ j₃ j₄ : Fin 3,
        endoDeriv04 (R (b p) (b q)) R0 (b j₁) (b j₂) (b j₃) (b j₄) =
          endoDeriv04 (S.wedgeEndo (b p) (b q)) R0 (b j₁) (b j₂) (b j₃) (b j₄))
      (fun p q hpq j₁ j₂ j₃ j₄ ↦ ?_)
      (fun p j₁ j₂ j₃ j₄ ↦ ?_) ?_ ?_ ?_ i₁ i₂
    · have h1 : R (b q) (b p) = -R (b p) (b q) := cov.curvatureTensor_antisymm x (b q) (b p)
      have h2 : S.wedgeEndo (b q) (b p) = -S.wedgeEndo (b p) (b q) :=
        BilinForm.wedgeEndo_swap S (b p) (b q)
      rw [h1, h2, endoDeriv04_neg_left, endoDeriv04_neg_left, hpq j₁ j₂ j₃ j₄]
    · have h1 : R (b p) (b p) = 0 := cov.curvatureTensor_self x (b p)
      have h2 : S.wedgeEndo (b p) (b p) = 0 := BilinForm.wedgeEndo_self S (b p)
      rw [h1, h2, endoDeriv04_zero_left]
    all_goals
      intro j₁ j₂
      refine forall_fin3_pair_of_lt
        (P := fun p q ↦ ∀ j₃ j₄ : Fin 3,
          endoDeriv04 (R (b _) (b _)) R0 (b p) (b q) (b j₃) (b j₄) =
            endoDeriv04 (S.wedgeEndo (b _) (b _)) R0 (b p) (b q) (b j₃) (b j₄))
        (fun p q hpq j₃ j₄ ↦ by
          rw [endoDeriv04_swap_first (R (b _) (b _)) R0 hR0_skew1,
            endoDeriv04_swap_first (S.wedgeEndo (b _) (b _)) R0 hR0_skew1, hpq j₃ j₄])
        (fun p j₃ j₄ ↦ by
          rw [endoDeriv04_self_first (R (b _) (b _)) R0 hR0_skew1,
            endoDeriv04_self_first (S.wedgeEndo (b _) (b _)) R0 hR0_skew1])
        ?_ ?_ ?_ j₁ j₂
      all_goals
        intro j₃ j₄
        refine forall_fin3_pair_of_lt
          (P := fun p q ↦
            endoDeriv04 (R (b _) (b _)) R0 (b _) (b _) (b p) (b q) =
              endoDeriv04 (S.wedgeEndo (b _) (b _)) R0 (b _) (b _) (b p) (b q))
          (fun p q hpq ↦ by
            rw [endoDeriv04_swap_last (R (b _) (b _)) R0 hR0_skew2,
              endoDeriv04_swap_last (S.wedgeEndo (b _) (b _)) R0 hR0_skew2, hpq])
          (fun p ↦ by
            rw [endoDeriv04_self_last (R (b _) (b _)) R0 hR0_skew2,
              endoDeriv04_self_last (S.wedgeEndo (b _) (b _)) R0 hR0_skew2])
          ?_ ?_ ?_ j₃ j₄
        all_goals
          simp only [endoDeriv04_apply, hR, hW, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hR0, K, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, sub_zero, zero_sub,
            map_zero, map_neg, LinearMap.zero_apply, LinearMap.neg_apply]
          ring
  intro u₁
  refine linear_prop_of_orthonormalBasis b
    (fun u₁ ↦ ∀ u₂ v₁ v₂ v₃ v₄,
      endoDeriv04 (R u₁ u₂) R0 v₁ v₂ v₃ v₄ =
        endoDeriv04 (S.wedgeEndo u₁ u₂) R0 v₁ v₂ v₃ v₄)
    (fun u₂ v₁ v₂ v₃ v₄ ↦ by
      simp only [map_zero, LinearMap.zero_apply, BilinForm.wedgeEndo_zero_left,
        endoDeriv04_zero_left])
    (fun x₁ x₂ h₁ h₂ u₂ v₁ v₂ v₃ v₄ ↦ by
      simp only [map_add, LinearMap.add_apply, BilinForm.wedgeEndo_add_left,
        endoDeriv04_add_left, h₁, h₂])
    (fun c x₁ h₁ u₂ v₁ v₂ v₃ v₄ ↦ by
      simp only [map_smul, LinearMap.smul_apply, BilinForm.wedgeEndo_smul_left,
        endoDeriv04_smul_left, h₁])
    (fun i₁ ↦ ?_) u₁
  intro u₂
  refine linear_prop_of_orthonormalBasis b
    (fun u₂ ↦ ∀ v₁ v₂ v₃ v₄,
      endoDeriv04 (R (b i₁) u₂) R0 v₁ v₂ v₃ v₄ =
        endoDeriv04 (S.wedgeEndo (b i₁) u₂) R0 v₁ v₂ v₃ v₄)
    (fun v₁ v₂ v₃ v₄ ↦ by
      simp only [map_zero, BilinForm.wedgeEndo_zero_right, endoDeriv04_zero_left])
    (fun y₁ y₂ h₁ h₂ v₁ v₂ v₃ v₄ ↦ by
      simp only [map_add, BilinForm.wedgeEndo_add_right, endoDeriv04_add_left, h₁, h₂])
    (fun c y₁ h₁ v₁ v₂ v₃ v₄ ↦ by
      simp only [map_smul, BilinForm.wedgeEndo_smul_right, endoDeriv04_smul_left, h₁])
    (fun i₂ ↦ endoDeriv04_eq_of_orthonormalBasis b _ _ R0 (hbasis i₁ i₂)) u₂

end General3D

/-- The 3-dimensional Heisenberg manifold `TauCeti.Nil` satisfies Deszcz's type-`(0, 4)` identity
`SatisfiesDeszczRicciTachibana04`. -/
theorem nil_satisfiesDeszczRicciTachibana04 :
    SatisfiesDeszczRicciTachibana04 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil :=
  satisfiesDeszczRicciTachibana04_of_finrank_eq_three
    (by simp [Module.finrank_prod, Module.finrank_self])

/-- The 3-dimensional Riemannian manifold `TauCeti.Nil` does **not** satisfy the type-`(1, 3)`
curvature condition `SatisfiesRicciTachibana13`. Evaluating `endoDeriv13 (R X Y) R` and
`tachibana13 Ric R X Y` at `p = 1` on `X = U = e₃`, `Y = e₁`, `V = W = e₂` gives `-(1 / 4) e₁`
on the left-hand side versus `-(1 / 2) e₁` on the right-hand side. -/
theorem nil_not_satisfiesRicciTachibana13 :
    ¬ SatisfiesRicciTachibana13 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  intro h
  let p : TauCeti.Nil := 1
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (1, 0, 0)
  let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (0, 1, 0)
  let e3 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (0, 0, 1)
  have hval := congrArg
    (fun f : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p ↦
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (f e3 e2 e2)).1)
    (h p e3 e1)
  simp only [LinearMap.endoDeriv13_apply, BilinForm.tachibana13_apply,
    map_sub, map_smul, TauCeti.Nil.curvatureTensor_eq, TauCeti.Nil.ricciTensor_eq,
    e1, e2, e3, p, TauCeti.Nil.x_one, ContinuousLinearEquiv.apply_symm_apply,
    smul_eq_mul, Prod.smul_fst, Prod.fst_sub] at hval
  norm_num at hval

end Erratum1Deszcz3D

end Papers.arxiv_2411_14988
