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

public import Papers.arxiv_2411_03353.FunctionalPointwise

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Integrated Evolution of Power Functionals Under Extended Ricci Flow

Building on `FunctionalPointwise.lean`, this module proves the main integral evolution theorems of
Section 5, Theorems 2 and 3 (together with the general exponent $n = k + 1 \ge 1$ and the $F_3$
representative case from Section 2) of `arXiv:2411.03353` on compact boundaryless Riemannian
manifolds $(M, g(t))$ evolving under Bernard List's extended Ricci flow:

1. **General-`u` integral evolution** (`integral_functionalF_pow_mul_deriv_general`):
   explicit integral formula for $\int_M F^{k+1} (\partial_t F) \, d\mu$ for any smooth positive
   $u(t, x)$ prior to imposing $\partial_t u = -F$.
2. **Backward-heat integral evolution** (`integral_functionalF_pow_mul_deriv`):
   under $\partial_t g = -2S$, $\partial_t \Phi = \Delta\Phi$, and $\partial_t u = -F$ with
   $u > 0$,
   $$\int_M F^{k+1} (\partial_t F) \, d\mu = -(k + 1)\int_M F^k \|\nabla F\|^2 \, d\mu
     + 2(k + 1)\int_M F^k S(\nabla F, \nabla u) \, d\mu
     + \int_M F^{k+1} \langle\nabla S, \nabla u\rangle \, d\mu$$
   $$- a\int_M F^{k+2}(\log u + 1) \, d\mu - B\int_M F^{k+2} S \, d\mu
     + B\int_M F^{k+1}(\partial_t S) u \, d\mu.$$
3. **Section 5, Theorems 2 and 3, $F_3$, dissipation sign, and full volume-coupled derivative**:
   - `integral_functionalF_pow_five_mul_deriv` and
     `integral_functionalF_pow_five_mul_deriv_with_derivS` (**Theorem 2**, $n = 5$),
   - `integral_functionalF_pow_seven_mul_deriv` and
     `integral_functionalF_pow_seven_mul_deriv_with_derivS` (**Theorem 3**, $n = 7$),
   - `integral_functionalF_pow_three_mul_deriv` ($F_3$ case, $n = 3$),
   - `integral_pow_mul_laplaceBeltrami_nonpos` (even-power gradient-dissipation sign bound),
   - `hasDerivAt_integral_functionalF_pow` and `hasDerivAt_integral_metricFunctionalF_pow`
     (full time derivative
     $\frac{d}{dt}\bigl(\frac{1}{k+2}\int_M F_{g(t)}^{k+2}\,d\mu_{g(t)}\bigr)$).

## Main declarations

- `Papers.arxiv_2411_03353.integral_functionalF_pow_mul_deriv_general`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_mul_deriv`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_five_mul_deriv`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_five_mul_deriv_with_derivS`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_seven_mul_deriv`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_seven_mul_deriv_with_derivS`,
  `Papers.arxiv_2411_03353.integral_functionalF_pow_three_mul_deriv`,
  `Papers.arxiv_2411_03353.integral_pow_mul_laplaceBeltrami_nonpos`,
  `Papers.arxiv_2411_03353.neg_odd_mul_integral_even_pow_mul_gradNormSq_nonpos`,
  `Papers.arxiv_2411_03353.hasDerivAt_integral_functionalF_pow`,
  `Papers.arxiv_2411_03353.hasDerivAt_integral_metricFunctionalF_pow`

## Source correspondence

- `main.tex` (`arXiv:2411.03353`):
  - Section 2 (`F_3, F_5, F_7` functionals): `integral_functionalF_pow_three_mul_deriv`.
  - Section 5, Theorem 2 (`I''(t) = ∫_M F^5 (∂_t F) dμ`, lines 352–507):
    `integral_functionalF_pow_five_mul_deriv` and
    `integral_functionalF_pow_five_mul_deriv_with_derivS`.
  - Section 5, Theorem 3 (`I'''(t) = ∫_M F^7 (∂_t F) dμ` and line 665 non-positivity,
    lines 508–689): `integral_functionalF_pow_seven_mul_deriv`,
    `integral_functionalF_pow_seven_mul_deriv_with_derivS`, and
    `integral_pow_mul_laplaceBeltrami_nonpos`.

## Formalization notes

- Section 5, Theorems 2 and 3 (`main.tex` lines 501–505 and 683–687): the non-tensorial residual
  $-\int_M F^n g^{ij} \Gamma_{ij}^k \nabla_k F \, d\mu$ from double-counting the Christoffel term
  in $\partial_t(\nabla_i \nabla_j u)$ is absent on any manifold, and the intrinsic connection
  variation $g^{ij}(\partial_t \Gamma_{ij}^k)\nabla_k u = 2(\Delta\Phi)\langle\nabla\Phi,
  \nabla u\rangle$ combines with $2(\mathrm{div}\,S)(\nabla u)$ via List's Bianchi identity to
  produce $+\int_M F^n \langle\nabla S, \nabla u\rangle \, d\mu$. See
  `README.md#formalization-notes`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

section FunctionalIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- **General power-functional integral identity for arbitrary smooth positive `u(t, x)`**
(Section 5, lines 378–411 and 532–565, prior to specializing `∂_t u = -F`):
under `∂_t g = -2S` and `∂_t Φ = ΔΦ`, for any smooth `u > 0` with `∂_t u = u_t`,
`∫_M F^{k+1} (∂_t F) dμ =
  -∫_M F^{k+1} (Δ u_t) dμ + 2(k + 1) ∫_M F^k S(∇F, ∇u) dμ + ∫_M F^{k+1} ⟪∇S, ∇u⟫ dμ
  + a ∫_M F^{k+1} u_t (log u + 1) dμ + B ∫_M F^{k+1} S u_t dμ + B ∫_M F^{k+1} (∂_t S) u dμ`. -/
theorem integral_functionalF_pow_mul_deriv_general (k : ℕ)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    {u_t : M → ℝ} (hut_smooth : ContMDiff I 𝓘(ℝ) ∞ u_t)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (u_t y) t)
    (a B : ℝ) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) * laplaceBeltrami I u_t x
        ∂riemannianVolume I M +
      2 * (k + 1 : ℝ) *
        ∫ x, functionalF I a B (Φ t) (u t) x ^ k *
          extendedRicciTensor I (Φ t) x
            (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
          ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        (u_t x * (Real.log (u t x) + 1)) ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        (extendedScalarCurvature I (Φ t) x * u_t x) ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) ∂riemannianVolume I M := by
  let F := functionalF I a B (Φ t) (u t)
  let S_ten := extendedRicciTensor I (Φ t)
  let S_scal := extendedScalarCurvature I (Φ t)
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hFt : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_functionalF I hΦt hut hu_pos
  have hFt_eq (x : M) :
      F x ^ (k + 1) * deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t =
        (-1 : ℝ) * (F x ^ (k + 1) * laplaceBeltrami I u_t x) +
        (-2 * (F x ^ (k + 1) * bilinHessianInner I S_ten (u t) x) +
          2 * (F x ^ (k + 1) *
            (laplaceBeltrami I (Φ t) x * inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x)))) +
        (a * (F x ^ (k + 1) * (u_t x * (Real.log (u t x) + 1))) +
          B * (F x ^ (k + 1) * (S_scal x * u_t x)) +
          B * (F x ^ (k + 1) *
            (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x))) := by
    rw [(hasDerivAt_functionalF I hU hg ht hgt hu hderiv_u a B x (hu_pos x)).deriv]
    dsimp only [F, S_ten, S_scal]
    ring
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hlapU_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u_t) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hut_smooth.of_le (by simp))
  have hlapΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I (Φ t)) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hΦt.of_le (by simp))
  have hS_smooth : ContMDiff I 𝓘(ℝ) ∞ S_scal := contMDiff_extendedScalarCurvature I hΦt
  have hdS_cont : Continuous (extendedScalarCurvatureFlowRHS (I := I) (Φ t)) :=
    continuous_extendedScalarCurvatureFlowRHS I hΦt
  have hint1 : Integrable (fun x ↦ (-1 : ℝ) * (F x ^ (k + 1) * laplaceBeltrami I u_t x))
      (riemannianVolume I M) :=
    (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      hlapU_smooth.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ -2 * (F x ^ (k + 1) * bilinHessianInner I S_ten (u t) x))
      (riemannianVolume I M) :=
    (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      (continuous_bilinHessianInner I (contMDiff_extendedRicciTensor I hΦt)
        hut))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun x ↦ 2 * (F x ^ (k + 1) *
      (laplaceBeltrami I (Φ t) x * inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x))))
      (riemannianVolume I M) := by
    refine (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      (hlapΦ_smooth.continuous.mul ?_))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (contMDiff_inner_mgradient (n := ∞)
      (by simpa using hΦt) (by simpa using hut)).continuous
  have hint4 : Integrable (fun x ↦ a * (F x ^ (k + 1) * (u_t x * (Real.log (u t x) + 1))))
      (riemannianVolume I M) := by
    have hlog : Continuous (fun x ↦ Real.log (u t x)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        ((Real.contDiffAt_log (n := 1)).mpr (hu_pos x).ne').continuousAt.comp
          hut.continuous.continuousAt
    exact (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      (hut_smooth.continuous.mul (hlog.add continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint5 : Integrable (fun x ↦ B * (F x ^ (k + 1) * (S_scal x * u_t x)))
      (riemannianVolume I M) :=
    (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      (hS_smooth.continuous.mul hut_smooth.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint6 : Integrable
      (fun x ↦ B * (F x ^ (k + 1) *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x)))
      (riemannianVolume I M) :=
    (continuous_const.mul ((hFt.continuous.pow (k + 1)).mul
      (hdS_cont.mul hut.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Eventually.of_forall hFt_eq)]
  have hi_all := integral_add (hint1.add (hint2.add hint3)) ((hint4.add hint5).add hint6)
  have hi_123 := integral_add hint1 (hint2.add hint3)
  have hi_23 := integral_add hint2 hint3
  have hi_456 := integral_add (hint4.add hint5) hint6
  have hi_45 := integral_add hint4 hint5
  have hc1 := integral_const_mul (-1 : ℝ) (fun x ↦ F x ^ (k + 1) * laplaceBeltrami I u_t x)
    (μ := riemannianVolume I M)
  have hc2 := integral_const_mul (-2 : ℝ)
    (fun x ↦ F x ^ (k + 1) * bilinHessianInner I S_ten (u t) x) (μ := riemannianVolume I M)
  have hc3 := integral_const_mul (2 : ℝ) (fun x ↦ F x ^ (k + 1) *
    (laplaceBeltrami I (Φ t) x * inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x)))
    (μ := riemannianVolume I M)
  have hc4 := integral_const_mul a (fun x ↦ F x ^ (k + 1) * (u_t x * (Real.log (u t x) + 1)))
    (μ := riemannianVolume I M)
  have hc5 := integral_const_mul B (fun x ↦ F x ^ (k + 1) * (S_scal x * u_t x))
    (μ := riemannianVolume I M)
  have hc6 := integral_const_mul B
    (fun x ↦ F x ^ (k + 1) * (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x))
    (μ := riemannianVolume I M)
  have hhess_part := integral_pow_mul_bilinHessianInner_extendedRicci I k hΦt hFt hut
  dsimp only [Pi.add_apply] at hi_all hi_123 hi_23 hi_456 hi_45
  dsimp only [F, S_ten, S_scal] at *
  linarith

/-- **General power-functional evolution formula under Bernard List's extended Ricci flow**
for every exponent `n = k + 1 ≥ 1` (unifying Section 5, Theorem 2 (`k = 4`, `n = 5`),
Theorem 3 (`k = 6`, `n = 7`), and the `F_3` functional (`k = 2`, `n = 3`) from Section 2):
under `∂_t g = -2S`, `∂_t Φ = ΔΦ`, and `∂_t u = -F` with `u > 0`,
`∫_M F^{k+1} (∂_t F) dμ =
  -(k + 1) ∫_M F^k ‖∇F‖² dμ + 2(k + 1) ∫_M F^k S(∇F, ∇u) dμ + ∫_M F^{k+1} ⟪∇S, ∇u⟫ dμ
  - a ∫_M F^{k+2} (log u + 1) dμ - B ∫_M F^{k+2} S dμ + B ∫_M F^{k+1} (∂_t S) u dμ`. -/
theorem integral_functionalF_pow_mul_deriv (k : ℕ)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -(k + 1 : ℝ) * ∫ x, functionalF I a B (Φ t) (u t) x ^ k *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      2 * (k + 1 : ℝ) *
        ∫ x, functionalF I a B (Φ t) (u t) x ^ k *
          extendedRicciTensor I (Φ t) x
            (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
          ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 2) * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 2) * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) ∂riemannianVolume I M := by
  let F := functionalF I a B (Φ t) (u t)
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hFt : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_functionalF I hΦt hut hu_pos
  have hgen := integral_functionalF_pow_mul_deriv_general I k hU hg ht hgt hu hu_pos
    hFt.neg hderiv_u a B
  have hlap_eq :
      -∫ x, F x ^ (k + 1) * laplaceBeltrami I (-F) x ∂riemannianVolume I M =
        -(k + 1 : ℝ) * ∫ x, F x ^ k * ‖mgradient I F x‖ ^ 2 ∂riemannianVolume I M := by
    have hpt : (fun x ↦ F x ^ (k + 1) * laplaceBeltrami I (-F) x) =
        fun x ↦ -(F x ^ (k + 1) * laplaceBeltrami I F x) := by
      funext x
      rw [laplaceBeltrami_neg I (hFt.of_le (by simp)) x]
      ring
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hpt x), integral_neg, neg_neg]
    exact integral_pow_mul_laplaceBeltrami I k hFt
  have hlog_eq :
      ∫ x, F x ^ (k + 1) * (-F x * (Real.log (u t x) + 1)) ∂riemannianVolume I M =
        -∫ x, F x ^ (k + 2) * (Real.log (u t x) + 1) ∂riemannianVolume I M := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hS_eq :
      ∫ x, F x ^ (k + 1) * (extendedScalarCurvature I (Φ t) x * -F x) ∂riemannianVolume I M =
        -∫ x, F x ^ (k + 2) * extendedScalarCurvature I (Φ t) x ∂riemannianVolume I M := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  dsimp only [F] at hlap_eq hlog_eq hS_eq hgen ⊢
  have hneg_fn : (fun y ↦ -functionalF I a B (Φ t) (u t) y) = -functionalF I a B (Φ t) (u t) := rfl
  rw [hneg_fn] at hgen
  rw [hgen, hlap_eq, hlog_eq, hS_eq]
  ring

/-- **Section 5, Theorem 2 (`n = 5`)**: explicit integral formula for
`I''(t) = ∫_M F^5 (∂_t F) dμ` under Bernard List's extended Ricci flow and `∂_t u = -F`, with
`∂_t S` expanded into curvature and scalar-field quantities. -/
theorem integral_functionalF_pow_five_mul_deriv
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -5 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      10 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 *
        extendedRicciTensor I (Φ t) x
          (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) ∂riemannianVolume I M := by
  have h := integral_functionalF_pow_mul_deriv I 4 hU hg ht hgt hu hu_pos a B hderiv_u
  norm_num at h ⊢
  exact h

/-- **Section 5, Theorem 2 (`n = 5`, `(∂_t S) u` form)**: Theorem 2 written directly in terms of
the time derivative `deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t` as in
`main.tex` lines 501–505. -/
theorem integral_functionalF_pow_five_mul_deriv_with_derivS
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -5 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      10 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 *
        extendedRicciTensor I (Φ t) x
          (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 5 *
        (deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t * u t x)
        ∂riemannianVolume I M := by
  have h5 := integral_functionalF_pow_five_mul_deriv I hU hg ht hgt hu hu_pos a B hderiv_u
  rw [h5]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hfnS : (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) =
      fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        extendedScalarCurvature I (Φ r) x :=
    funext fun r ↦ metricExtendedScalarCurvature_def I (g r) (Φ r) x
  have hdS : deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t =
      extendedScalarCurvatureFlowRHS (I := I) (Φ t) x := by
    rw [hfnS]
    exact (hg.hasDerivAt_extendedScalarCurvature_eq_rhs hU ht hgt x).deriv
  change functionalF I a B (Φ t) (u t) x ^ 5 *
      (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) =
    functionalF I a B (Φ t) (u t) x ^ 5 *
      (deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t * u t x)
  rw [hdS]

/-- **Section 5, Theorem 3 (`n = 7`)**: explicit integral formula for
`I'''(t) = ∫_M F^7 (∂_t F) dμ` under Bernard List's extended Ricci flow and `∂_t u = -F`, with
`∂_t S` expanded into curvature and scalar-field quantities. -/
theorem integral_functionalF_pow_seven_mul_deriv
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -7 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      14 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 *
        extendedRicciTensor I (Φ t) x
          (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ 8 * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 8 * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) ∂riemannianVolume I M := by
  have h := integral_functionalF_pow_mul_deriv I 6 hU hg ht hgt hu hu_pos a B hderiv_u
  norm_num at h ⊢
  exact h

/-- **Section 5, Theorem 3 (`n = 7`, `(∂_t S) u` form)**: Theorem 3 written directly in terms of
the time derivative `deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t` as in
`main.tex` lines 683–687. -/
theorem integral_functionalF_pow_seven_mul_deriv_with_derivS
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -7 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      14 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 6 *
        extendedRicciTensor I (Φ t) x
          (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ 8 * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 8 * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 7 *
        (deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t * u t x)
        ∂riemannianVolume I M := by
  have h7 := integral_functionalF_pow_seven_mul_deriv I hU hg ht hgt hu hu_pos a B hderiv_u
  rw [h7]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hfnS : (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) =
      fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        extendedScalarCurvature I (Φ r) x :=
    funext fun r ↦ metricExtendedScalarCurvature_def I (g r) (Φ r) x
  have hdS : deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t =
      extendedScalarCurvatureFlowRHS (I := I) (Φ t) x := by
    rw [hfnS]
    exact (hg.hasDerivAt_extendedScalarCurvature_eq_rhs hU ht hgt x).deriv
  change functionalF I a B (Φ t) (u t) x ^ 7 *
      (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) =
    functionalF I a B (Φ t) (u t) x ^ 7 *
      (deriv (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x) t * u t x)
  rw [hdS]

/-- **Representative case `n = 3` (`F_3` functional from Section 2)**: explicit integral formula
for `∫_M F^3 (∂_t F) dμ` under Bernard List's extended Ricci flow and `∂_t u = -F`. -/
theorem integral_functionalF_pow_three_mul_deriv
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    ∫ x, functionalF I a B (Φ t) (u t) x ^ 3 *
        deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) t ∂riemannianVolume I M =
      -3 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 2 *
        ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
      6 * ∫ x, functionalF I a B (Φ t) (u t) x ^ 2 *
        extendedRicciTensor I (Φ t) x
          (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M +
      ∫ x, functionalF I a B (Φ t) (u t) x ^ 3 *
        inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
        ∂riemannianVolume I M -
      a * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 * (Real.log (u t x) + 1)
        ∂riemannianVolume I M -
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 4 * extendedScalarCurvature I (Φ t) x
        ∂riemannianVolume I M +
      B * ∫ x, functionalF I a B (Φ t) (u t) x ^ 3 *
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x) ∂riemannianVolume I M := by
  have h := integral_functionalF_pow_mul_deriv I 2 hU hg ht hgt hu hu_pos a B hderiv_u
  norm_num at h ⊢
  exact h

/-- **Dissipation sign bound for even-power integrands** (Section 5, Theorem 3, line 665):
for every `m : ℕ` (in particular `m = 3` giving `-7 ∫_M F^6 ‖∇F‖² dμ ≤ 0` in Theorem 3, and
`m = 2` giving `-5 ∫_M F^4 ‖∇F‖² dμ ≤ 0` in Theorem 2),
`-(2m + 1) ∫_M F^{2m} ‖∇F‖² dμ ≤ 0`. -/
theorem integral_pow_mul_laplaceBeltrami_nonpos (m : ℕ) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) :
    ∫ x, F x ^ (2 * m + 1) * laplaceBeltrami I F x ∂riemannianVolume I M ≤ 0 := by
  rw [integral_pow_mul_laplaceBeltrami I (2 * m) hF]
  have hint_nonneg :
      0 ≤ ∫ x, F x ^ (2 * m) * ‖mgradient I F x‖ ^ 2 ∂riemannianVolume I M := by
    refine integral_nonneg fun x ↦ mul_nonneg ?_ (sq_nonneg _)
    exact Even.pow_nonneg (even_two_mul m) _
  have hcoeff : (0 : ℝ) ≤ (2 * m : ℕ) + 1 := by positivity
  nlinarith

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
/-- **Gradient-dissipation sign bound** (Section 5, Theorem 3, lines 661–665):
for every `m : ℕ` (in particular `m = 3` giving `-7 ∫_M F^6 ‖∇F‖² dμ ≤ 0` in Theorem 3, and
`m = 2` giving `-5 ∫_M F^4 ‖∇F‖² dμ ≤ 0` in Theorem 2),
`-(2m + 1) ∫_M F^{2m} ‖∇F‖² dμ ≤ 0`. -/
theorem neg_odd_mul_integral_even_pow_mul_gradNormSq_nonpos (m : ℕ) (F : M → ℝ) :
    -(2 * m + 1 : ℝ) * ∫ x, F x ^ (2 * m) * ‖mgradient I F x‖ ^ 2 ∂riemannianVolume I M ≤ 0 := by
  have hint_nonneg :
      0 ≤ ∫ x, F x ^ (2 * m) * ‖mgradient I F x‖ ^ 2 ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ mul_nonneg (Even.pow_nonneg (even_two_mul m) _) (sq_nonneg _)
  have hcoeff : (0 : ℝ) ≤ (2 * m : ℕ) + 1 := by positivity
  nlinarith

omit [I.Boundaryless] in
/-- **Full time derivative of `(1 / (n + 1)) ∫_M F^{n+1} dμ_{g(t)}` for any jointly smooth scalar
family `F`** under Bernard List's extended Ricci flow (`∂_t dμ_{g(t)} = -S dμ_{g(t)}`):
`d/dt ((1 / (n + 1)) ∫_M F^{n+1} dμ_{g(t)}) =
  ∫_M F^n (∂_t F) dμ_{g(t)} - (1 / (n + 1)) ∫_M F^{n+1} S dμ_{g(t)}`. -/
theorem hasDerivAt_integral_functionalF_pow (n : ℕ)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ))
    {F_t : M → ℝ} (hderiv_F : ∀ y : M, HasDerivAt (fun r ↦ F r y) (F_t y) t) :
    HasDerivAt
      (fun r ↦ ((n + 1 : ℝ)⁻¹) * ∫ x, F r x ^ (n + 1) ∂metricRiemannianVolume I M (g r))
      (∫ x, F t x ^ n * F_t x ∂riemannianVolume I M -
        ((n + 1 : ℝ)⁻¹) *
          ∫ x, F t x ^ (n + 1) * extendedScalarCurvature I (Φ t) x ∂riemannianVolume I M) t := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  have hderiv_g : ∀ y (a c : TangentSpace I y),
      HasDerivAt (fun r ↦ (g r).inner y a c) (h y a c) t := fun y a c ↦ by
    have hd := hg.deriv_g t ht y a c
    have heq : (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
                      let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
                      extendedRicciTensor I (Φ t) y a c)) = h y a c := by
      rw [let_bundle_congr_fn I (g t) hgt (fun [RiemannianBundle _]
        [IsContMDiffRiemannianBundle I ∞ E _] ↦ extendedRicciTensor I (Φ t) y a c)]
      simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    rwa [heq] at hd
  have hFp : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun r x ↦ F r x ^ (n + 1)) (U ×ˢ Set.univ) :=
    hF.pow (n + 1)
  have hderiv_Fp : ∀ y : M,
      HasDerivAt (fun r ↦ F r y ^ (n + 1)) ((n + 1 : ℝ) * F t y ^ n * F_t y) t := fun y ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) ((n + 1 : ℝ) * F t y ^ n) (F t y) := by
      simpa using hasDerivAt_pow (n + 1) (F t y)
    exact hp.comp t (hderiv_F y)
  have hvol := (hasDerivAt_volume_variation hU hg.smooth_g ht hgt hderiv_g
    hFp hderiv_Fp).const_mul ((n + 1 : ℝ)⁻¹)
  have hmeas : metricRiemannianVolume I M (g t) = riemannianVolume I M :=
    metricRiemannianVolume_eq_riemannianVolume (g t) hgt
  have htr (x : M) :
      TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h x)) =
        -2 * extendedScalarCurvature I (Φ t) x := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [TauCeti.bilinFormTrace_eq_sum _ b, extendedScalarCurvature_eq_sum I (Φ t) x b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((-2 : ℝ) • extendedRicciTensor I (Φ t)) x (b i) (b i) = _
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  refine hvol.congr_deriv ?_
  rw [hmeas]
  have hcongr (x : M) :
      (n + 1 : ℝ) * F t x ^ n * F_t x +
        (1 / 2 : ℝ) * F t x ^ (n + 1) *
          TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h x)) =
      (n + 1 : ℝ) * (F t x ^ n * F_t x) -
        F t x ^ (n + 1) * extendedScalarCurvature I (Φ t) x := by
    rw [htr x]
    ring
  rw [integral_congr_ae (Eventually.of_forall hcongr)]
  have hFt_slice : ContMDiff I 𝓘(ℝ) ∞ (F t) :=
    hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hFt_cont : Continuous F_t := by
    have hcmd : ContMDiff I 𝓘(ℝ) ∞ F_t := fun y ↦ by
      have hd := contMDiffAt_deriv_of_contMDiffAt_uncurry (m := ∞)
        (hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)) (by simp)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ((hderiv_F z).deriv).symm)
    exact hcmd.continuous
  have hintA : Integrable (fun x ↦ (n + 1 : ℝ) * (F t x ^ n * F_t x)) (riemannianVolume I M) :=
    (continuous_const.mul
      ((hFt_slice.continuous.pow n).mul hFt_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintB : Integrable (fun x ↦ F t x ^ (n + 1) * extendedScalarCurvature I (Φ t) x)
      (riemannianVolume I M) :=
    ((hFt_slice.continuous.pow (n + 1)).mul
      (contMDiff_extendedScalarCurvature I
        (hg.contMDiff_phi ht)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_int := integral_sub hintA hintB
  have hcmul_A := integral_const_mul (n + 1 : ℝ) (fun x ↦ F t x ^ n * F_t x)
    (μ := riemannianVolume I M)
  rw [hsub_int, hcmul_A]
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- **Full time derivative of `(1 / (k + 2)) ∫_M (F_{g(t)})^{k+2} dμ_{g(t)}` for `metricFunctionalF`
under Bernard List's extended Ricci flow and `∂_t u = -F`**: combines the integrated PDE evolution
of `∫_M F^{k+1} (∂_t F) dμ` with the Riemannian volume variation `∂_t dμ_{g(t)} = -S dμ_{g(t)}`
without any auxiliary differentiability hypotheses on `F`. -/
theorem hasDerivAt_integral_metricFunctionalF_pow (k : ℕ)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ r ∈ U, ∀ y : M, 0 < u r y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t) :
    HasDerivAt
      (fun r ↦ ((k + 2 : ℝ)⁻¹) *
        ∫ x, metricFunctionalF I (g r) a B (Φ r) (u r) x ^ (k + 2)
          ∂metricRiemannianVolume I M (g r))
      (-(k + 1 : ℝ) * ∫ x, functionalF I a B (Φ t) (u t) x ^ k *
          ‖mgradient I (functionalF I a B (Φ t) (u t)) x‖ ^ 2 ∂riemannianVolume I M +
        2 * (k + 1 : ℝ) *
          ∫ x, functionalF I a B (Φ t) (u t) x ^ k *
            extendedRicciTensor I (Φ t) x
              (mgradient I (functionalF I a B (Φ t) (u t)) x) (mgradient I (u t) x)
            ∂riemannianVolume I M +
        ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
          inner ℝ (mgradient I (extendedScalarCurvature I (Φ t)) x) (mgradient I (u t) x)
          ∂riemannianVolume I M -
        a * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 2) * (Real.log (u t x) + 1)
          ∂riemannianVolume I M -
        (B + (k + 2 : ℝ)⁻¹) * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 2) *
          extendedScalarCurvature I (Φ t) x ∂riemannianVolume I M +
        B * ∫ x, functionalF I a B (Φ t) (u t) x ^ (k + 1) *
          (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x)
          ∂riemannianVolume I M) t := by
  have hF_fam : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun r x ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) (U ×ˢ Set.univ) :=
    contMDiffOn_metricFunctionalF_family I hU hg.smooth_g hg.smooth_phi hu hu_pos a B
  have hderiv_F : ∀ y : M,
      HasDerivAt (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) y)
        (deriv (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) y) t) t := fun y ↦ by
    have hd := hasDerivAt_functionalF_conjugate I hU hg ht hgt hu (hu_pos t ht) a B hderiv_u y
    rwa [hd.deriv]
  have hraw := hasDerivAt_integral_functionalF_pow I (k + 1) hU hg ht hgt hF_fam hderiv_F
  have hFt_eq (x : M) :
      metricFunctionalF I (g t) a B (Φ t) (u t) x = functionalF I a B (Φ t) (u t) x :=
    metricFunctionalF_eq_functionalF I (g t) hgt a B (Φ t) (u t) x
  have hmain := integral_functionalF_pow_mul_deriv I k hU hg ht hgt hu (hu_pos t ht) a B hderiv_u
  have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
  refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
    rw [hcast])).congr_deriv ?_
  rw [hcast]
  simp_rw [hFt_eq]
  rw [hmain]
  ring

end FunctionalIntegrals

end Papers.arxiv_2411_03353
