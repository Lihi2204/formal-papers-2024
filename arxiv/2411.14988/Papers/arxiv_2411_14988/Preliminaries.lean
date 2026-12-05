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

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Preliminaries and Fundamental Identities for $\eta$-Ricci Solitons on Kenmotsu 3-Manifolds

Formalization of Sections 1 and 2 (together with the 3-dimensional curvature identity `(3.6)`) of
K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds* (`arXiv:2411.14988`). We
establish the fundamental connection, curvature, Ricci, and Lie-derivative identities for Kenmotsu
manifolds admitting an $\eta$-Ricci soliton `(g, ξ, λ, μ)`, prove Proposition 2.1 (`λ + μ = 2`),
and record the hyperbolic constant-curvature `-1` reductions used across Sections 3–6.

## Main declarations

- `Papers.arxiv_2411_14988.IsKenmotsuStructure`: Kenmotsu structure `(φ, ξ, η, g)`, i.e., a
  trans-Sasakian structure of type `(0, 1)`.
- `Papers.arxiv_2411_14988.IsProperEtaRicciSoliton`: an $\eta$-Ricci soliton `(g, V, λ, μ)` with
  `μ ≠ 0`.
- `Papers.arxiv_2411_14988.kenmotsu_covDeriv_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_covDerivEta`,
  `Papers.arxiv_2411_14988.kenmotsu_curvatureTensor_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_curvatureTensor_ξ_left`,
  `Papers.arxiv_2411_14988.kenmotsu_curvatureTensor_ξ_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_ricciTensor_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_ricciTensor_ξ_three`,
  `Papers.arxiv_2411_14988.kenmotsu_curvatureTensor_three`,
  `Papers.arxiv_2411_14988.kenmotsu_ricciTensor_three`: Kenmotsu connection and curvature
  formulas `(2.5)`–`(2.12)`.
- `Papers.arxiv_2411_14988.curvatureTensor_eq_three_dim`: equation `(3.6)` expressing the
  curvature tensor of any 3-dimensional Riemannian manifold via its Ricci operator, Ricci tensor,
  and scalar curvature.
- `Papers.arxiv_2411_14988.kenmotsu_lieDerivMetric_ξ`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_ricciTensor`,
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_ricciOperator`: Lie derivative of `g` along
  `ξ` and resulting Ricci tensor / Ricci operator identities `(2.15)`–`(2.16)` and `(5.3)`.
- `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_lam_mu_of_scalarCurvature` and
  `Papers.arxiv_2411_14988.proposition_2_1_lam_add_mu`: Proposition 2.1 (`λ + μ = 2`).
- `Papers.arxiv_2411_14988.kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six` and
  `Papers.arxiv_2411_14988.kenmotsu_etaRicciSoliton_hyperbolic_of_mu_eq_one`: reduction to
  `Ric = -2 g`, scalar curvature `-6`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, and constant
  sectional curvature `-1`.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Equations `(1.2)`–`(1.3)` (`\label{a2}`, `\label{a3}`): `IsRicciSolitonPlus`,
    `IsEtaRicciSoliton`, `IsProperEtaRicciSoliton`.
  - Equations `(2.1)`–`(2.16)` (`\label{b1}`–`\label{b16}`): `IsKenmotsuStructure` and the
    identities `kenmotsu_covDeriv_ξ` through `kenmotsu_etaRicciSoliton_ricciTensor`.
  - Proposition 2.1 (lines 141–153): `proposition_2_1_lam_add_mu`.
  - Equation `(3.6)` (`\label{c6}`): `curvatureTensor_eq_three_dim`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost contact metric structure `(φ, ξ, η, g)` is a **Kenmotsu structure** if
`(∇_X φ)(Y) = ⟪φ X, Y⟫ ξ - η(Y) φ X`, i.e., it is `1`-Kenmotsu (`IsTransSasakian 0 1`). -/
def IsKenmotsuStructure (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsBetaKenmotsu (fun _ ↦ 1)

/-- Unfolding lemma for `IsKenmotsuStructure`. -/
theorem isKenmotsuStructure_def (S : AlmostContactMetricStructure I M) :
    IsKenmotsuStructure S ↔ S.IsBetaKenmotsu (fun _ ↦ 1) := Iff.rfl

/-- Equivalent trans-Sasakian characterization of `IsKenmotsuStructure` with constant functions
`α = 0` and `β = 1`. -/
theorem isKenmotsuStructure_iff_isTransSasakian (S : AlmostContactMetricStructure I M) :
    IsKenmotsuStructure S ↔ S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) := Iff.rfl

/-- Characterization of a Kenmotsu structure in terms of the covariant derivative of `φ`. -/
@[simp, grind =]
theorem isKenmotsuStructure_iff (S : AlmostContactMetricStructure I M) :
    IsKenmotsuStructure S ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.covDerivPhi X Y x =
            inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x) := by
  rw [isKenmotsuStructure_def, S.isBetaKenmotsu_iff]
  refine ⟨fun ⟨_, h⟩ X Y hX hY x ↦ ?_, fun h ↦ ⟨contMDiff_const, fun X Y hX hY x ↦ ?_⟩⟩
  · simpa using h hX hY x
  · simpa using h hX hY x

/-- A tuple `(g, V, λ, μ)` is a **proper $\eta$-Ricci soliton** if it is an $\eta$-Ricci soliton
`𝓛_V g + 2 Ric + 2 λ g + 2 μ (η ⊗ η) = 0` with `μ ≠ 0`. -/
def IsProperEtaRicciSoliton [T2Space M] (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) : Prop :=
  IsEtaRicciSoliton I (fun x u ↦ S.η x u) V lam mu ∧ mu ≠ 0

/-- Unfolding lemma for `IsProperEtaRicciSoliton`. -/
theorem isProperEtaRicciSoliton_def [T2Space M] (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) :
    IsProperEtaRicciSoliton S V lam mu ↔
      IsEtaRicciSoliton I (fun x u ↦ S.η x u) V lam mu ∧ mu ≠ 0 := Iff.rfl

/-- Characterization of a proper $\eta$-Ricci soliton. -/
@[simp, grind =]
theorem isProperEtaRicciSoliton_iff [T2Space M] (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) :
    IsProperEtaRicciSoliton S V lam mu ↔
      IsEtaRicciSoliton I (fun x u ↦ S.η x u) V lam mu ∧ mu ≠ 0 := Iff.rfl

/-- When `μ = 0`, an $\eta$-Ricci soliton `(g, V, λ, 0)` reduces to a Ricci soliton `(g, V, λ)`. -/
theorem etaRicciSoliton_mu_zero_iff [T2Space M] (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsEtaRicciSoliton I (fun x u ↦ S.η x u) V lam 0 ↔ IsRicciSolitonPlus I V lam :=
  isEtaRicciSoliton_zero_iff

end Definitions

section KenmotsuIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- On a smooth Hausdorff Kenmotsu manifold, `∇_u ξ = u - η(u) ξ`. -/
theorem kenmotsu_covDeriv_ξ (hK : IsKenmotsuStructure S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  have h := hTS.covDeriv_ξ x u
  simpa only [neg_zero, zero_smul, one_smul, zero_add] using h

/-- On a smooth Hausdorff Kenmotsu manifold, `(∇_X η)(Y) = ⟪X, Y⟫ - η(X) η(Y)`. -/
theorem kenmotsu_covDerivEta (hK : IsKenmotsuStructure S)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  rw [hTS.covDerivEta_eq X hY x, S.inner_φ_φ']
  ring

/-- On a smooth Hausdorff Kenmotsu manifold, `R(u, v) ξ = η(u) v - η(v) u`. -/
theorem kenmotsu_curvatureTensor_ξ (hK : IsKenmotsuStructure S) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • v - S.η x v • u := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  have h0 := hTS.curvatureTensor_ξ x u v
  rw [mvfderiv_const, mvfderiv_const] at h0
  simp only [zero_apply, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, zero_sub, neg_smul, mul_zero, zero_mul, add_zero] at h0
  rw [h0]
  module

/-- On a smooth Hausdorff Kenmotsu manifold, `R(ξ, u) v = η(v) u - ⟪u, v⟫ ξ`. -/
theorem kenmotsu_curvatureTensor_ξ_left (hK : IsKenmotsuStructure S) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      S.η x v • u - inner ℝ u v • S.ξ x := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  apply ext_inner_right ℝ
  intro w
  calc inner ℝ (cov.curvatureTensor x (S.ξ x) u v) w
      = cov.riemannCurvatureTensor x (S.ξ x) u v w :=
        (cov.riemannCurvatureTensor_apply x _ _ _ _).symm
    _ = cov.riemannCurvatureTensor x v w (S.ξ x) u :=
        IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hmc ht x _ _ _ _
    _ = inner ℝ (cov.curvatureTensor x v w (S.ξ x)) u :=
        cov.riemannCurvatureTensor_apply x _ _ _ _
    _ = inner ℝ (S.η x v • w - S.η x w • v) u := by
        rw [kenmotsu_curvatureTensor_ξ hK x v w]
    _ = inner ℝ (S.η x v • u - inner ℝ u v • S.ξ x) w := by
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]
        rw [real_inner_comm w u, real_inner_comm v u]
        ring

/-- On a smooth Hausdorff Kenmotsu manifold, `R(ξ, u) ξ = u - η(u) ξ`. -/
theorem kenmotsu_curvatureTensor_ξ_ξ (hK : IsKenmotsuStructure S) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u (S.ξ x) =
      u - S.η x u • S.ξ x := by
  rw [kenmotsu_curvatureTensor_ξ_left hK x u (S.ξ x), S.η_ξ, one_smul, S.inner_ξ_right]

/-- On an `n`-dimensional smooth Hausdorff Kenmotsu manifold, `Ric(u, ξ) = -(n - 1) η(u)`. -/
theorem kenmotsu_ricciTensor_ξ (hK : IsKenmotsuStructure S) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      -((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (S.ξ x)]
  have hterm : ∀ i, inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) u (S.ξ x)) =
      S.η x (b i) * inner ℝ (b i) u - S.η x u := by
    intro i
    rw [kenmotsu_curvatureTensor_ξ hK x (b i) u, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, b.inner_eq_one, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hdimT : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
  have hξ_sum : ∑ i, S.η x (b i) * inner ℝ (b i) u = S.η x u := by
    have hparseval := b.sum_inner_mul_inner (S.ξ x) u
    have hrew : ∀ i, inner ℝ (S.ξ x) (b i) * inner ℝ (b i) u =
        S.η x (b i) * inner ℝ (b i) u := fun i ↦ by rw [S.inner_ξ_left]
    simp_rw [hrew] at hparseval
    rw [hparseval, S.inner_ξ_left]
  rw [hξ_sum, hdimT]
  ring

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold, `Ric(u, ξ) = -2 η(u)`. -/
theorem kenmotsu_ricciTensor_ξ_three (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = -2 * S.η x u := by
  rw [kenmotsu_ricciTensor_ξ hK x u, hdim]
  norm_num

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold with scalar curvature `r`,
`Ric(u, v) = (1 / 2) * ((r + 2) * ⟪u, v⟫ - (r + 6) * η(u) * η(v))`. -/
theorem kenmotsu_ricciTensor_three (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (1 / 2 : ℝ) * (((leviCivitaConnection I M).scalarCurvature x + 2) * inner ℝ u v -
        ((leviCivitaConnection I M).scalarCurvature x + 6) * S.η x u * S.η x v) := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  have h := hTS.ricciTensor_const hdim x u v
  rw [h]
  ring

/-- Curvature tensor of a 3-dimensional smooth Hausdorff Kenmotsu manifold in terms of the scalar
curvature `r`. -/
theorem kenmotsu_curvatureTensor_three (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (((leviCivitaConnection I M).scalarCurvature x + 4) / 2) •
          (inner ℝ v w • u - inner ℝ u w • v) -
        (((leviCivitaConnection I M).scalarCurvature x + 6) / 2) •
          (inner ℝ v w • (S.η x u • S.ξ x) - inner ℝ u w • (S.η x v • S.ξ x) +
            (S.η x v * S.η x w) • u - (S.η x u * S.η x w) • v) := by
  have hTS : S.IsTransSasakian (fun _ ↦ 0) (fun _ ↦ 1) :=
    (isKenmotsuStructure_iff_isTransSasakian S).mp hK
  have h := hTS.curvatureTensor_eq hdim x u v w
  rw [mvfderiv_const, mvfderiv_const, mgradient_const, mgradient_const] at h
  simp only [Pi.zero_apply, zero_apply, map_zero, sub_zero, zero_smul, zero_add, add_zero,
    zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    zero_sub, mul_neg, sub_neg_eq_add] at h
  rw [h]
  module

/-- On any 3-dimensional smooth Hausdorff Riemannian manifold, the Weyl tensor vanishes and the
curvature tensor is determined by the Ricci operator `Q`, the Ricci tensor `S`, and the scalar
curvature `r`:
`R(u, v) w = ⟪v, w⟫ Q u - ⟪u, w⟫ Q v + Ric(v, w) u - Ric(u, w) v - (r / 2) (⟪v, w⟫ u - ⟪u, w⟫ v)`.
-/
theorem curvatureTensor_eq_three_dim (hdim : Module.finrank ℝ E = 3) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      inner ℝ v w • ricciOperator I x u - inner ℝ u w • ricciOperator I x v +
        (leviCivitaConnection I M).ricciTensor x v w • u -
        (leviCivitaConnection I M).ricciTensor x u w • v -
        ((leviCivitaConnection I M).scalarCurvature x / 2) •
          (inner ℝ v w • u - inner ℝ u w • v) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  apply ext_inner_right ℝ
  intro z
  have hrm := IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
    cov hmc x hdimT u v w z
  rw [← cov.riemannCurvatureTensor_apply x u v w z, hrm, BilinForm.kulkarniNomizu_apply]
  simp only [cov.schoutenTensor_apply, hdimT, innerₗ_apply_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, inner_ricciOperator]
  norm_num
  ring

/-- On a smooth Hausdorff Kenmotsu manifold, `(𝓛_ξ g)(u, v) = 2 * (⟪u, v⟫ - η(u) * η(v))`. -/
theorem kenmotsu_lieDerivMetric_ξ (hK : IsKenmotsuStructure S) (x : M)
    (u v : TangentSpace I x) :
    lieDerivMetric I S.ξ x u v = 2 * (inner ℝ u v - S.η x u * S.η x v) := by
  rw [lieDerivMetric_apply, kenmotsu_covDeriv_ξ hK x u, kenmotsu_covDeriv_ξ hK x v,
    inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
    RCLike.conj_to_real, S.inner_ξ_left, S.inner_ξ_right]
  ring

/-- For an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a smooth Hausdorff Kenmotsu manifold,
`Ric(u, v) = -(λ + 1) * ⟪u, v⟫ - (μ - 1) * η(u) * η(v)`. -/
theorem kenmotsu_etaRicciSoliton_ricciTensor (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      -(lam + 1) * inner ℝ u v - (mu - 1) * S.η x u * S.η x v := by
  have h := hsol.soliton_eq x u v
  rw [kenmotsu_lieDerivMetric_ξ hK x u v] at h
  linarith

/-- For an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a smooth Hausdorff Kenmotsu manifold, the Ricci
operator satisfies `Q u = -(λ + 1) u - (μ - 1) η(u) ξ`. -/
theorem kenmotsu_etaRicciSoliton_ricciOperator (hK : IsKenmotsuStructure S)
    {lam mu : ℝ} (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) (x : M)
    (u : TangentSpace I x) :
    ricciOperator I x u = -(lam + 1) • u - ((mu - 1) * S.η x u) • S.ξ x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_ricciOperator, kenmotsu_etaRicciSoliton_ricciTensor hK hsol x u v]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]

/-- Pointwise relation between the soliton parameters and scalar curvature on a 3-dimensional smooth
Hausdorff Kenmotsu manifold admitting an $\eta$-Ricci soliton `(g, ξ, λ, μ)`:
`λ + 1 = -(r(x) + 2) / 2` and `μ - 1 = (r(x) + 6) / 2`. -/
theorem kenmotsu_etaRicciSoliton_lam_mu_of_scalarCurvature (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) (x : M) :
    lam + 1 = -((leviCivitaConnection I M).scalarCurvature x + 2) / 2 ∧
      mu - 1 = ((leviCivitaConnection I M).scalarCurvature x + 6) / 2 := by
  obtain ⟨b, hb2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have h0 := kenmotsu_etaRicciSoliton_ricciTensor hK hsol x (b 0) (b 0)
  rw [kenmotsu_ricciTensor_three hK hdim x (b 0) (b 0), hη0, b.inner_eq_one] at h0
  have hξ := kenmotsu_etaRicciSoliton_ricciTensor hK hsol x (S.ξ x) (S.ξ x)
  rw [kenmotsu_ricciTensor_three hK hdim x (S.ξ x) (S.ξ x), S.η_ξ, S.inner_ξ_ξ] at hξ
  constructor <;> linarith

/-- For an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on a nonempty smooth Hausdorff 3-dimensional
Kenmotsu manifold, `λ + μ = 2`. -/
theorem proposition_2_1_lam_add_mu [Nonempty M] (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) :
    lam + mu = 2 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨h1, h2⟩ := kenmotsu_etaRicciSoliton_lam_mu_of_scalarCurvature hK hdim hsol x
  linarith

/-- On a 3-dimensional smooth Hausdorff Kenmotsu manifold, scalar curvature `r = -6` everywhere
implies `Ric = -2 g`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, and constant sectional curvature `-1`.
-/
theorem kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six (hK : IsKenmotsuStructure S)
    (hdim : Module.finrank ℝ E = 3)
    (hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) :
    (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) := by
  have hric : (leviCivitaConnection I M).IsEinsteinWith (-2) := by
    rw [CovariantDerivative.isEinsteinWith_iff]
    intro x u v
    rw [kenmotsu_ricciTensor_three hK hdim x u v, hscal x]
    ring
  have hcurv : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        -(inner ℝ v w • u - inner ℝ u w • v) := by
    intro x u v w
    rw [kenmotsu_curvatureTensor_three hK hdim x u v w, hscal x]
    norm_num
  have hsec : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1) :=
    (leviCivitaConnection I M).hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (isMetricCompatible_leviCivitaConnection I) (-1) fun x u v w ↦ by
        rw [hcurv]; module
  exact ⟨hric, hcurv, hsec⟩

/-- On a nonempty 3-dimensional smooth Hausdorff Kenmotsu manifold admitting an $\eta$-Ricci
soliton `(g, ξ, λ, μ)`, `μ = 1` implies `λ = 1`, `Ric = -2 g` (`IsEinsteinWith (-2)`), scalar
curvature `r = -6`, `R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`, and constant sectional curvature `-1`.
-/
theorem kenmotsu_etaRicciSoliton_hyperbolic_of_mu_eq_one [Nonempty M]
    (hK : IsKenmotsuStructure S) (hdim : Module.finrank ℝ E = 3) {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I (fun x u ↦ S.η x u) S.ξ lam mu) (hmu : mu = 1) :
    lam = 1 ∧
      (leviCivitaConnection I M).IsEinsteinWith (-2) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) := by
  have hsum := proposition_2_1_lam_add_mu hK hdim hsol
  have hlam : lam = 1 := by linarith
  have hscal : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -6 := fun x ↦ by
    have h := (kenmotsu_etaRicciSoliton_lam_mu_of_scalarCurvature hK hdim hsol x).2
    linarith
  obtain ⟨hric, hcurv, hsec⟩ := kenmotsu_hyperbolic_of_scalarCurvature_eq_neg_six hK hdim hscal
  exact ⟨hlam, hric, hscal, hcurv, hsec⟩

end KenmotsuIdentities

end Papers.arxiv_2411_14988
