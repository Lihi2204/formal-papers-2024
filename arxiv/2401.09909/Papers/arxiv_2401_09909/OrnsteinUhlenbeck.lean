module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09909.FractionalBrownianSheet
public import Papers.arxiv_2401_09909.GeneralizedAR1
public import Papers.arxiv_2401_09909.LogarithmicMoment

/-!
# Multivariate Stationary Fractional Ornstein–Uhlenbeck Fields

This module formalizes discrete multivariate stationary fractional Ornstein–Uhlenbeck (fOU)
fields of the first and second kind constructed via the inverse Lamperti transformation
$\mathcal{L}_\Theta^{-1}$ and inverse increment transformation $\mathcal{M}_\Theta^{-1}$ applied
to linearly mixed independent fractional Brownian sheets $G_t = A B_t$ and $Y_{e^t} = A B_{e^t}$,
their generalized AR(1) representations, general Gaussian stationary-increment / self-similar
fOU constructions, and a non-degenerate intended-domain joint realization in dimension
$N = 2, n = 2$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_09909.fOUFirstKind`, `Papers.arxiv_2401_09909.fOUSecondKind`:
  discrete multivariate fractional Ornstein–Uhlenbeck fields of the first kind
  $(\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(A B)$ and of the second kind
  $\mathcal{L}_{\Theta_{\mathrm{diag}}}^{-1}(A B_{e^\bullet})$.
* `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet.memClassG_discreteMixedSheet`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet`
  `  .memClassGZero_discreteMixedSheet`:
  membership of linearly mixed fractional Brownian sheets $G_t = A B_t$ in $\mathcal{G}_\Theta$
  and $\mathcal{G}_{\Theta, 0}$ for every $\Theta \in (S_+^n)^N_c$.
* `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet.isStationaryField_fOUFirstKind`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet.fOUFirstKind_ar1_ae`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet`
  `  .fOUFirstKind_unique_stationary_ar1_ae`:
  strict stationarity, generalized AR(1) equation, and uniqueness of fractional Ornstein–Uhlenbeck
  fields of the first kind.
* `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet.isStationaryField_fOUSecondKind`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet`
  `  .isStationaryField_fOUSecondKind_of_isDiag`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet`
  `  .isStationaryField_fOUSecondKind_of_eq_const`,
  `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet.fOUSecondKind_ar1`:
  strict stationarity (under matrix commutation, diagonal $A$, or common Hurst multi-index) and
  generalized AR(1) equation of fractional Ornstein–Uhlenbeck fields of the second kind.
* `Papers.arxiv_2401_09909.exists_nondegenerate_fou_system`:
  non-degenerate joint realization for $N = 2, n = 2$ with anisotropic Hurst indices, non-diagonal
  $A$, and non-diagonal $\Theta \in (S_+^2)^2_c$.

## Source correspondence

* Subsection 2.3 (`\label{sec:ou}`, lines 463–476): `fOUFirstKind`, `fOUSecondKind`,
  `IsMultivariateFractionalBrownianSheet.memClassG_discreteMixedSheet`,
  `IsMultivariateFractionalBrownianSheet.memClassGZero_discreteMixedSheet`,
  `IsMultivariateFractionalBrownianSheet.isStationaryField_fOUFirstKind`,
  `IsMultivariateFractionalBrownianSheet.fOUFirstKind_ar1_ae`,
  `IsMultivariateFractionalBrownianSheet.isStationaryField_fOUSecondKind`,
  `IsMultivariateFractionalBrownianSheet.isStationaryField_fOUSecondKind_of_isDiag`,
  `IsMultivariateFractionalBrownianSheet.isStationaryField_fOUSecondKind_of_eq_const`, and the
  general Gaussian fOU constructions (`HasStationaryIncrements.isStationaryField_fOU_firstKind`,
  `IsThetaSelfSimilar.isStationaryField_fOU_secondKind`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Papers.arxiv_2401_09909

section Definitions

variable {N n : ℕ} {Ω : Type*}

/-- Discrete multivariate fractional Ornstein–Uhlenbeck field of the first kind:
$X = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$ where $G_t = A B_t$. -/
noncomputable def fOUFirstKind [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  lampertiInv Θ (incrementTransformInv P Θ (discreteMixedSheet A B)) t ω

theorem fOUFirstKind_def [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) :
    fOUFirstKind P Θ A B =
      lampertiInv Θ (incrementTransformInv P Θ (discreteMixedSheet A B)) := by rfl

@[simp, grind =] theorem fOUFirstKind_apply [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    fOUFirstKind P Θ A B t ω =
      lampertiInv Θ (incrementTransformInv P Θ (discreteMixedSheet A B)) t ω := by rfl

/-- Discrete multivariate fractional Ornstein–Uhlenbeck field of the second kind:
$X = \mathcal{L}_{\Theta_{\mathrm{diag}}}^{-1} Y$ where $\Theta_{\mathrm{diag}, j} =
\mathrm{diag}(H^{(1)}_j, \dots, H^{(n)}_j)$ and $Y_{e^t} = A B_{e^t}$. -/
noncomputable def fOUSecondKind (H : Fin n → Fin N → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  lampertiInv (hurstDiagTuple H) (fun u ω' ↦ A.toEuclideanLin (expClockField B u ω')) t ω

theorem fOUSecondKind_def (H : Fin n → Fin N → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) :
    fOUSecondKind H A B =
      lampertiInv (hurstDiagTuple H) (fun u ω' ↦ A.toEuclideanLin (expClockField B u ω')) := by
  rfl

@[simp, grind =] theorem fOUSecondKind_apply (H : Fin n → Fin N → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    fOUSecondKind H A B t ω =
      lampertiInv (hurstDiagTuple H) (fun u ω' ↦ A.toEuclideanLin (expClockField B u ω')) t ω := by
  rfl

/-- Applying $\mathcal{L}_{\Theta_{\mathrm{diag}}}$ to `fOUSecondKind H A B` recovers
$Y_{e^t} = A B_{e^t}$. -/
theorem lamperti_fOUSecondKind (H : Fin n → Fin N → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) :
    lamperti (hurstDiagTuple H) (fOUSecondKind H A B) =
      fun t ω ↦ A.toEuclideanLin (expClockField B t ω) := by
  rw [fOUSecondKind_def, lamperti_lampertiInv]

end Definitions

section GeneralGaussianFOU

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}

/-- General first-kind stationary field construction: for any stationary-increment field $Z$
with finite first increment moment $\mathbb{E}\|\Delta_{\mathbf{1}} Z\| < \infty$ (including
non-fBs Gaussian stationary-increment fields) and any $\Theta \in (S_+^n)^N_c$,
$X = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(Z)$ is strictly stationary. -/
theorem HasStationaryIncrements.isStationaryField_fOU_firstKind (hΘ : IsCommPosDefTuple Θ)
    {Z : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hZ : HasStationaryIncrements Z P)
    (hint : Integrable (fun ω ↦ ‖unitCubeIncrement Z 1 ω‖) P) :
    IsStationaryField (lampertiInv Θ (incrementTransformInv P Θ Z)) P :=
  (memClassG_of_integrable_norm_unitCubeIncrement hΘ hZ hint)
    |>.isStationaryField_lampertiInv_incrementTransformInv

/-- General second-kind stationary field construction: for any $\Theta$-self-similar field $Y$
with $\Theta \in (S_+^n)^N_c$ (including non-fBs Gaussian self-similar fields),
$X = \mathcal{L}_\Theta^{-1} Y$ is strictly stationary and solves the generalized AR(1) equation
driven by $\mathcal{M}_\Theta Y \in \mathcal{G}_{\Theta, 0}$. -/
theorem IsThetaSelfSimilar.isStationaryField_fOU_secondKind (hΘ : IsCommPosDefTuple Θ)
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P) :
    IsStationaryField (Papers.arxiv_2401_09909.lampertiInv Θ Y) P ∧
      MemClassGZero P Θ (incrementTransform Θ Y) ∧
      ∀ (t : Fin N → ℤ) (ω : Ω),
        Papers.arxiv_2401_09909.lampertiInv Θ Y t ω =
          ar1Predictor Θ (Papers.arxiv_2401_09909.lampertiInv Θ Y) t ω +
            unitCubeIncrement (incrementTransform Θ Y) t ω := by
  refine ⟨hY.lampertiInv hΘ, hY.memClassGZero_incrementTransform hΘ, fun t ω ↦ ?_⟩
  have h := ar1_identity_incrementTransform_lamperti hΘ
    (Papers.arxiv_2401_09909.lampertiInv Θ Y) t ω
  rwa [lamperti_lampertiInv] at h

end GeneralGaussianFOU

namespace IsMultivariateFractionalBrownianSheet

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {H : Fin n → Fin N → ℝ} {B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}

/-- The discrete linearly mixed fractional Brownian sheet $G_t = A B_t$ vanishes $P$-almost
everywhere on every coordinate hyperplane $t_l = 0$. -/
theorem vanishesOnCoordHyperplanesAE_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ) :
    VanishesOnCoordHyperplanesAE P (discreteMixedSheet A B) :=
  vanishesOnCoordHyperplanesAE_iff.mpr fun _ ht ↦
    hB.ae_eq_zero_discreteMixedSheet_of_coord_zero A ht

/-- For any $n \times n$ matrix $A$ and any $\Theta \in (S_+^n)^N_c$, the linearly mixed
fractional Brownian sheet $G_t = A B_t$ belongs to $\mathcal{G}_\Theta$. -/
theorem memClassG_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    MemClassG P Θ (discreteMixedSheet A B) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  exact memClassG_of_integrable_norm_unitCubeIncrement hΘ
    (hB.hasStationaryIncrements_discreteMixedSheet A)
    (hB.integrable_norm_unitCubeIncrement_discreteMixedSheet_one A)

/-- For any $n \times n$ matrix $A$ and any $\Theta \in (S_+^n)^N_c$, the linearly mixed
fractional Brownian sheet $G_t = A B_t$ belongs to $\mathcal{G}_{\Theta, 0}$. -/
theorem memClassGZero_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    MemClassGZero P Θ (discreteMixedSheet A B) :=
  memClassGZero_iff.mpr
    ⟨hB.memClassG_discreteMixedSheet hΘ A, hB.vanishesOnCoordHyperplanesAE_discreteMixedSheet A⟩

/-- Strict stationarity of fractional Ornstein–Uhlenbeck fields of the first kind: for every
$\Theta \in (S_+^n)^N_c$ and every $n \times n$ matrix $A$,
$X = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(A B)$ is strictly stationary. -/
theorem isStationaryField_fOUFirstKind
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStationaryField (fOUFirstKind P Θ A B) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  exact (hB.memClassG_discreteMixedSheet hΘ A).isStationaryField_lampertiInv_incrementTransformInv

/-- Generalized AR(1) equation for fractional Ornstein–Uhlenbeck fields of the first kind:
$X_t = \hat{\Theta} \star \hat{X}_t + A \Delta_t B$ $P$-almost surely for every
$t \in \mathbb{Z}^N$. -/
theorem fOUFirstKind_ar1_ae
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : Fin N → ℤ) :
    fOUFirstKind P Θ A B t =ᵐ[P]
      fun ω ↦ ar1Predictor Θ (fOUFirstKind P Θ A B) t ω +
        A.toEuclideanLin (unitCubeIncrement (fun s ω' ↦ B (fun j ↦ (s j : ℝ)) ω') t ω) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h0 := (hB.memClassG_discreteMixedSheet hΘ A).ar1_lampertiInv_incrementTransformInv_ae_eq t
  filter_upwards [h0] with ω hω
  simpa only [fOUFirstKind_def, unitCubeIncrement_discreteMixedSheet] using hω

/-- Uniqueness and noise recovery for fractional Ornstein–Uhlenbeck fields of the first kind:
`fOUFirstKind P Θ A B` is the unique strictly stationary solution (up to $P$-a.e. equality) to
$X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t (A B)$ and satisfies
$(\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X) = A B$ $P$-almost surely. -/
theorem fOUFirstKind_unique_stationary_ar1_ae
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
      IsStationaryField X P →
      (∀ t : Fin N → ℤ,
        X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement (discreteMixedSheet A B) t ω) →
      ∀ t : Fin N → ℤ, X t =ᵐ[P] fOUFirstKind P Θ A B t) ∧
    (∀ t : Fin N → ℤ,
      incrementTransform Θ (lamperti Θ (fOUFirstKind P Θ A B)) t =ᵐ[P]
        discreteMixedSheet A B t) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hG0 := hB.memClassGZero_discreteMixedSheet hΘ A
  refine ⟨fun X hX har1 t ↦ stationary_ar1_unique_ae hΘ hG0.memClassG hX har1 t, fun t ↦ ?_⟩
  exact hG0.incrementTransform_lamperti_comp_ae_eq t

/-- Strict stationarity of fractional Ornstein–Uhlenbeck fields of the second kind under matrix
commutation: if $A$ commutes with $\exp(s \ast \Theta_{\mathrm{diag}})$ for every
$s \in \mathbb{Z}^N$, then $X = \mathcal{L}_{\Theta_{\mathrm{diag}}}^{-1}(A B_{e^\bullet})$ is
strictly stationary. -/
theorem isStationaryField_fOUSecondKind
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ s : Fin N → ℤ,
      Commute A (NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple H)))) :
    IsStationaryField (fOUSecondKind H A B) P :=
  (hB.isThetaSelfSimilar_toEuclideanLin_expClockField A hcomm).lampertiInv
    hB.isCommPosDefTuple_hurstDiagTuple

/-- Strict stationarity of fractional Ornstein–Uhlenbeck fields of the second kind when $A$ is
diagonal. -/
theorem isStationaryField_fOUSecondKind_of_isDiag
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsDiag) :
    IsStationaryField (fOUSecondKind H A B) P :=
  (hB.isThetaSelfSimilar_of_isDiag hA).lampertiInv hB.isCommPosDefTuple_hurstDiagTuple

/-- Strict stationarity of fractional Ornstein–Uhlenbeck fields of the second kind when all $n$
sheets share a common Hurst multi-index $H_0$, for an arbitrary $n \times n$ matrix $A$. -/
theorem isStationaryField_fOUSecondKind_of_eq_const
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ) (hH : ∃ H₀ : Fin N → ℝ, ∀ k, H k = H₀) :
    IsStationaryField (fOUSecondKind H A B) P :=
  (hB.isThetaSelfSimilar_of_eq_const A hH).lampertiInv hB.isCommPosDefTuple_hurstDiagTuple

/-- Generalized AR(1) equation for fractional Ornstein–Uhlenbeck fields of the second kind: when
$A$ commutes with $\exp(s \ast \Theta_{\mathrm{diag}})$ for every $s \in \mathbb{Z}^N$,
$X = \mathrm{fOUSecondKind}\ H\ A\ B$ solves
$X_t = \hat{\Theta}_{\mathrm{diag}} \star \hat{X}_t + \Delta_t \tilde{G}$ pointwise with
driving noise $\tilde{G} = \mathcal{M}_{\Theta_{\mathrm{diag}}}(A B_{e^\bullet}) \in
\mathcal{G}_{\Theta_{\mathrm{diag}}, 0}$. -/
theorem fOUSecondKind_ar1
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ s : Fin N → ℤ,
      Commute A (NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple H)))) :
    MemClassGZero P (hurstDiagTuple H)
        (incrementTransform (hurstDiagTuple H)
          (fun t ω ↦ A.toEuclideanLin (expClockField B t ω))) ∧
      ∀ (t : Fin N → ℤ) (ω : Ω),
        fOUSecondKind H A B t ω =
          ar1Predictor (hurstDiagTuple H) (fOUSecondKind H A B) t ω +
            unitCubeIncrement (incrementTransform (hurstDiagTuple H)
              (fun s ω' ↦ A.toEuclideanLin (expClockField B s ω'))) t ω := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hY := hB.isThetaSelfSimilar_toEuclideanLin_expClockField A hcomm
  have hres := Papers.arxiv_2401_09909.IsThetaSelfSimilar.isStationaryField_fOU_secondKind
    hB.isCommPosDefTuple_hurstDiagTuple hY
  exact ⟨hres.2.1, hres.2.2⟩

end IsMultivariateFractionalBrownianSheet

/-! ### Non-degenerate intended-domain joint realization ($N = 2, n = 2$) -/

/-- Non-degenerate intended-domain joint realization in dimension $N = 2, n = 2$: there exist a
probability space $(\Omega, P)$, an anisotropic bivariate fractional Brownian sheet
$B = (B^{(1)}, B^{(2)})$ with $H^{(1)} = (1/2, 3/4) \ne H^{(2)} = (3/4, 1/2)$, a non-diagonal
mixing matrix $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, a diagonal mixing matrix
$A_0 = \mathrm{diag}(1/2, 3/4)$, and a non-diagonal commuting positive-definite tuple
$\Theta \in (S_+^2)^2_c$ such that $G = A B$ has non-degenerate stationary increments in
$\mathcal{G}_{\Theta, 0}$, `fOUFirstKind P Θ A B` is strictly stationary and solves the
generalized AR(1) equation driven by $G$, and `fOUSecondKind H A_0 B` is strictly stationary. -/
theorem exists_nondegenerate_fou_system :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Fin 2 → Fin 2 → ℝ) (B : (Fin 2 → ℝ) → Ω → EuclideanSpace ℝ (Fin 2))
      (Θ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (A A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsCommPosDefTuple Θ ∧
      ¬ (Θ 0).IsDiag ∧
      H 0 ≠ H 1 ∧
      IsMultivariateFractionalBrownianSheet H B P ∧
      HasStationaryIncrements (discreteMixedSheet A B) P ∧
      MemClassGZero P Θ (discreteMixedSheet A B) ∧
      0 < ∫ ω, ‖unitCubeIncrement (discreteMixedSheet A B) 1 ω‖ ^ 2 ∂P ∧
      IsStationaryField (fOUFirstKind P Θ A B) P ∧
      (∀ t : Fin 2 → ℤ,
        fOUFirstKind P Θ A B t =ᵐ[P]
          fun ω ↦ ar1Predictor Θ (fOUFirstKind P Θ A B) t ω +
            unitCubeIncrement (discreteMixedSheet A B) t ω) ∧
      (∀ t : Fin 2 → ℤ,
        incrementTransform Θ (lamperti Θ (fOUFirstKind P Θ A B)) t =ᵐ[P]
          discreteMixedSheet A B t) ∧
      IsStationaryField (fOUSecondKind H A₀ B) P ∧
      lamperti (hurstDiagTuple H) (fOUSecondKind H A₀ B) =
        fun t ω ↦ A₀.toEuclideanLin (expClockField B t ω) := by
  let H : Fin 2 → Fin 2 → ℝ := fun k j ↦ if k = j then 1 / 2 else 3 / 4
  have hH_bounds : ∀ k j : Fin 2, 0 < H k j ∧ H k j ≤ 1 := by
    intro k j; fin_cases k <;> fin_cases j <;> dsimp [H] <;> norm_num
  have hH_ne : H 0 ≠ H 1 := by
    intro heq
    have h00 := congrFun heq 0
    dsimp [H] at h00
    norm_num at h00
  obtain ⟨Ω, instMS, P, instProb, B, _, hB⟩ :=
    exists_isMultivariateFractionalBrownianSheet hH_bounds
  let Θ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := nonDiagCommPosDefTuple
  let A : Matrix (Fin 2) (Fin 2) ℝ := nonDiagCommPosDefTuple 0
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := hurstDiagTuple H 0
  have hΘ : IsCommPosDefTuple Θ := isCommPosDefTuple_nonDiagCommPosDefTuple
  have hA_ne : A ≠ 0 := by
    intro hA0
    have h00 : A 0 0 = 0 := by simp [hA0]
    simp [A, nonDiagCommPosDefTuple_zero] at h00
  have hA₀_diag : A₀.IsDiag := by
    dsimp [A₀]; rw [hurstDiagTuple_apply]; exact Matrix.isDiag_diagonal _
  obtain ⟨_, hG_rec⟩ := hB.fOUFirstKind_unique_stationary_ar1_ae hΘ A
  refine ⟨Ω, instMS, P, instProb, H, B, Θ, A, A₀,
    hΘ, not_isDiag_nonDiagCommPosDefTuple_zero, hH_ne, hB,
    hB.hasStationaryIncrements_discreteMixedSheet A,
    hB.memClassGZero_discreteMixedSheet hΘ A,
    hB.integral_norm_sq_unitCubeIncrement_discreteMixedSheet_one_pos hA_ne,
    hB.isStationaryField_fOUFirstKind hΘ A,
    fun t ↦ ?_,
    hG_rec,
    hB.isStationaryField_fOUSecondKind_of_isDiag hA₀_diag,
    lamperti_fOUSecondKind H A₀ B⟩
  simpa only [unitCubeIncrement_discreteMixedSheet] using hB.fOUFirstKind_ar1_ae hΘ A t

end Papers.arxiv_2401_09909
