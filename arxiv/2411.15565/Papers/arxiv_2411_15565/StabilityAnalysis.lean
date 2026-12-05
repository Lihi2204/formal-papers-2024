module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Maciej
   Paszyński, Eirik Valseth, "Stabilization of isogeometric finite element method with optimal
   test functions computed from $L_2$ norm residual minimization", arXiv:2411.15565 (v1),
   https://arxiv.org/abs/2411.15565. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15565.OptimalTesting
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stability, Continuity, Coercivity, and Well-Posedness of the Stabilized Formulation

Formalizes Section 3 of `arXiv:2411.15565v1` (`arxiv.tex`
L836–1163) on $\Omega_L = (0, L)^2$:
1. Weighted graph inner product `weightedGraphInner` and norm `weightedGraphNorm`, with symmetry,
   bilinearity, and Cauchy–Schwarz `abs_weightedGraphInner_le`.
2. Skew-symmetry of convection on $H^1_0(\Omega_L)$ (`boxL2Inner_convectionDeriv_skew`,
   `boxL2Inner_convectionDeriv_self_eq_zero`).
3. Two-dimensional box Poincaré inequality `boxL2NormSq_le_poincare` with constant $(L / \pi)^2$.
4. Continuity of `stabilizedForm` (`boxL2NormSq_eps_laplacian_le` for
   `\label{eq:laplacian-inequality}` and `stabilizedForm_continuity` for `\label{lem:continuity}`,
   Lemma 2) with constant $M = 3 + K \|\beta\| / \varepsilon$, $K = L / \pi$.
5. Coercivity `stabilizedForm_bounded_below` (`\label{thm:bounded-below}`, Theorem 1) with
   constant $1 / 2$ under $\varepsilon \le \frac{1}{2} h / C^2$.
6. Discrete trial space `DiscreteTrialSpace`, Babuška / Lax–Milgram well-posedness
   (`isCoercive_stabilizedBilinearOp`, `stabilizedBilinearOp_satisfiesInfSupWith`,
   `stabilizedBilinearOp_isAdjointNondegenerate`, `existsUnique_stabilizedForm_eq_boxL2Inner`), and
   non-vacuous instantiation `bubbleTrialSpace` on $(0, 1)^2$.

## Main declarations

- `Papers.arxiv_2411_15565.weightedGraphInner`, `Papers.arxiv_2411_15565.weightedGraphNormSq`,
  `Papers.arxiv_2411_15565.weightedGraphNorm`,
  `Papers.arxiv_2411_15565.weightedGraphNormSq_nonneg`,
  `Papers.arxiv_2411_15565.weightedGraphInner_comm`,
  `Papers.arxiv_2411_15565.abs_weightedGraphInner_le`
- `Papers.arxiv_2411_15565.boxL2Inner_convectionDeriv_skew`,
  `Papers.arxiv_2411_15565.boxL2Inner_convectionDeriv_self_eq_zero`,
  `Papers.arxiv_2411_15565.boxL2NormSq_le_poincare`
- `Papers.arxiv_2411_15565.boxL2NormSq_eps_laplacian_le`,
  `Papers.arxiv_2411_15565.stabilizedForm_continuity`,
  `Papers.arxiv_2411_15565.stabilizedForm_bounded_below`
- `Papers.arxiv_2411_15565.DiscreteTrialSpace`, `Papers.arxiv_2411_15565.TrialElem`,
  `Papers.arxiv_2411_15565.stabilizedBilinearOp`,
  `Papers.arxiv_2411_15565.isCoercive_stabilizedBilinearOp`,
  `Papers.arxiv_2411_15565.stabilizedBilinearOp_satisfiesInfSupWith`,
  `Papers.arxiv_2411_15565.stabilizedBilinearOp_isAdjointNondegenerate`,
  `Papers.arxiv_2411_15565.existsUnique_stabilizedForm_eq_boxL2Inner`,
  `Papers.arxiv_2411_15565.bubbleFunc`, `Papers.arxiv_2411_15565.bubbleTrialSpace`,
  `Papers.arxiv_2411_15565.bubbleTrialSpace_wellPosed_witness`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2411.15565v1`), Section 3:
- `\label{eq:scalara}`: `weightedGraphInner`, `weightedGraphNormSq`, `weightedGraphNorm`,
  `weightedGraphNormSq_nonneg`, `weightedGraphInner_comm`, `abs_weightedGraphInner_le`.
- `arxiv.tex` L911–931 & L1083–1094: `boxL2Inner_convectionDeriv_skew`,
  `boxL2Inner_convectionDeriv_self_eq_zero`.
- `arxiv.tex` L1025–1032: `boxL2NormSq_le_poincare`.
- `\label{eq:laplacian-inequality}` & `\label{lem:continuity}` (Lemma 2):
  `boxL2NormSq_eps_laplacian_le`, `stabilizedForm_continuity`.
- `\label{thm:bounded-below}` (Theorem 1): `stabilizedForm_bounded_below`.
- `arxiv.tex` L1161 (`\cite{babuska-inf-sup}`): `DiscreteTrialSpace`, `TrialElem`,
  `stabilizedBilinearOp`, `isCoercive_stabilizedBilinearOp`,
  `stabilizedBilinearOp_satisfiesInfSupWith`, `stabilizedBilinearOp_isAdjointNondegenerate`,
  `existsUnique_stabilizedForm_eq_boxL2Inner`, `bubbleTrialSpace_wellPosed_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_15565

open InnerProductSpace Laplacian MeasureTheory Module PaperLib.Analysis Set
open scoped ContDiff Real

/-! ### 1. Weighted Graph Inner Product and Norm -/

section WeightedGraphNorm

/-- Mesh-dependent weighted graph inner product (`\label{eq:scalara}`, `arxiv.tex` L841–846):
$\langle u, v \rangle_{U_h} = \frac{\varepsilon}{h}(\nabla u, \nabla v)_{\Omega_L} +
(\beta \cdot \nabla u, \beta \cdot \nabla v)_{\Omega_L}$. -/
def weightedGraphInner (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (ε / h) * boxGradInner L u v + boxL2Inner L (convectionDeriv β u) (convectionDeriv β v)

/-- Definitional expansion of `weightedGraphInner`. -/
theorem weightedGraphInner_def (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedGraphInner ε L h β u v =
      (ε / h) * boxGradInner L u v +
        boxL2Inner L (convectionDeriv β u) (convectionDeriv β v) := rfl

/-- Squared weighted graph norm $\|u\|_{U_h}^2 = \langle u, u \rangle_{U_h}$. -/
def weightedGraphNormSq (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  weightedGraphInner ε L h β u u

/-- Definitional expansion of `weightedGraphNormSq`. -/
theorem weightedGraphNormSq_def (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedGraphNormSq ε L h β u = weightedGraphInner ε L h β u u := rfl

/-- Weighted graph norm $\|u\|_{U_h} = \sqrt{\langle u, u \rangle_{U_h}}$. -/
def weightedGraphNorm (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (weightedGraphNormSq ε L h β u)

/-- Definitional expansion of `weightedGraphNorm`. -/
theorem weightedGraphNorm_def (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedGraphNorm ε L h β u = Real.sqrt (weightedGraphNormSq ε L h β u) := rfl

theorem weightedGraphNorm_nonneg (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ weightedGraphNorm ε L h β u := Real.sqrt_nonneg _

theorem weightedGraphNormSq_nonneg {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) (L : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ weightedGraphNormSq ε L h β u :=
  add_nonneg (mul_nonneg (div_nonneg hε hh) (boxGradNormSq_nonneg L u)) (boxL2NormSq_nonneg L _)

theorem weightedGraphNorm_sq {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) (L : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedGraphNorm ε L h β u ^ 2 = weightedGraphNormSq ε L h β u :=
  Real.sq_sqrt (weightedGraphNormSq_nonneg hε hh L β u)

theorem weightedGraphInner_comm (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedGraphInner ε L h β u v = weightedGraphInner ε L h β v u := by
  simp only [weightedGraphInner_def, boxGradInner_def, real_inner_comm, boxL2Inner_comm]

theorem eps_div_h_boxGradNormSq_le (ε h L : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (ε / h) * boxGradNormSq L u ≤ weightedGraphNormSq ε L h β u :=
  le_add_of_nonneg_right (boxL2NormSq_nonneg L _)

theorem boxL2NormSq_convectionDeriv_le {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) (L : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxL2NormSq L (convectionDeriv β u) ≤ weightedGraphNormSq ε L h β u :=
  le_add_of_nonneg_left (mul_nonneg (div_nonneg hε hh) (boxGradNormSq_nonneg L u))

private lemma boxMeas (L : ℝ) : MeasurableSet (box2DClosed L) :=
  (PDE.isClosed_euclideanBox 0 _).measurableSet

private lemma integrableOn_box {L : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) : IntegrableOn f (box2DClosed L) volume :=
  hf.continuousOn.integrableOn_compact (PDE.isCompact_euclideanBox 0 _)

private lemma integral_box_add {L : ℝ} (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x in box2DClosed L, (f x + g x) =
      (∫ x in box2DClosed L, f x) + ∫ x in box2DClosed L, g x :=
  integral_add (integrableOn_box hf) (integrableOn_box hg)

private lemma continuous_spatialGrad {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (PDE.spatialGrad u) := by
  have hEq : PDE.spatialGrad u =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
        fderiv ℝ u := funext fun y ↦ PDE.spatialGrad_eq_gradient u y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.continuous).comp
      (hu.continuous_fderiv one_ne_zero)

private lemma continuous_convectionDeriv {β : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (convectionDeriv β u) :=
  (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
    (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const))

private lemma spatialGrad_add_apply {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.spatialGrad (u + v) x =
      PDE.spatialGrad u x + PDE.spatialGrad v x := by
  ext i; simp only [PDE.spatialGrad_apply, PiLp.add_apply]
  exact PDE.partialDeriv_add i (hu.differentiable one_ne_zero x)
    (hv.differentiable one_ne_zero x)

private lemma spatialGrad_smul_apply (r : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.spatialGrad (r • u) x = r • PDE.spatialGrad u x := by
  ext i; simp only [PDE.spatialGrad_apply, PiLp.smul_apply, smul_eq_mul]
  exact PDE.partialDeriv_const_smul i r (hu.differentiable one_ne_zero x)

private lemma convectionDeriv_add_apply (β : EuclideanSpace ℝ (Fin 2))
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin 2)) :
    convectionDeriv β (u + v) x = convectionDeriv β u x + convectionDeriv β v x := by
  change β 0 * PDE.partialDeriv 0 (fun y ↦ u y + v y) x +
      β 1 * PDE.partialDeriv 1 (fun y ↦ u y + v y) x =
    (β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x) +
      (β 0 * PDE.partialDeriv 0 v x + β 1 * PDE.partialDeriv 1 v x)
  rw [PDE.partialDeriv_add 0 (hu.differentiable one_ne_zero x)
      (hv.differentiable one_ne_zero x),
    PDE.partialDeriv_add 1 (hu.differentiable one_ne_zero x)
      (hv.differentiable one_ne_zero x)]
  ring

private lemma convectionDeriv_smul_apply (β : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) (x : EuclideanSpace ℝ (Fin 2)) :
    convectionDeriv β (r • u) x = r * convectionDeriv β u x := by
  change β 0 * PDE.partialDeriv 0 (fun y ↦ r • u y) x +
      β 1 * PDE.partialDeriv 1 (fun y ↦ r • u y) x =
    r * (β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x)
  rw [PDE.partialDeriv_const_smul 0 r (hu.differentiable one_ne_zero x),
    PDE.partialDeriv_const_smul 1 r (hu.differentiable one_ne_zero x)]
  ring

theorem weightedGraphInner_add_left {ε h : ℝ} (L : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    weightedGraphInner ε L h β (u + v) w =
      weightedGraphInner ε L h β u w + weightedGraphInner ε L h β v w := by
  simp only [weightedGraphInner_def, boxGradInner_def, boxL2Inner_def]
  simp_rw [spatialGrad_add_apply hu hv, inner_add_left, convectionDeriv_add_apply β hu hv, add_mul]
  rw [integral_box_add (fun x ↦ inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad w x))
        (fun x ↦ inner ℝ (PDE.spatialGrad v x) (PDE.spatialGrad w x))
        ((continuous_spatialGrad hu).inner (continuous_spatialGrad hw))
        ((continuous_spatialGrad hv).inner (continuous_spatialGrad hw)),
    integral_box_add (fun x ↦ convectionDeriv β u x * convectionDeriv β w x)
        (fun x ↦ convectionDeriv β v x * convectionDeriv β w x)
        ((continuous_convectionDeriv hu).mul (continuous_convectionDeriv hw))
        ((continuous_convectionDeriv hv).mul (continuous_convectionDeriv hw))]
  ring

theorem weightedGraphInner_add_right {ε h : ℝ} (L : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    weightedGraphInner ε L h β u (v + w) =
      weightedGraphInner ε L h β u v + weightedGraphInner ε L h β u w := by
  rw [weightedGraphInner_comm, weightedGraphInner_add_left L β hv hw hu,
    weightedGraphInner_comm ε L h β v u, weightedGraphInner_comm ε L h β w u]

theorem weightedGraphInner_smul_left {ε h : ℝ} (L : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) :
    weightedGraphInner ε L h β (r • u) v = r * weightedGraphInner ε L h β u v := by
  simp only [weightedGraphInner_def, boxGradInner_def, boxL2Inner_def]
  simp_rw [spatialGrad_smul_apply r hu, real_inner_smul_left, convectionDeriv_smul_apply β r hu,
    mul_assoc, integral_const_mul]; ring

theorem weightedGraphInner_smul_right {ε h : ℝ} (L : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 1 v) :
    weightedGraphInner ε L h β u (r • v) = r * weightedGraphInner ε L h β u v := by
  rw [weightedGraphInner_comm, weightedGraphInner_smul_left L β r hv,
    weightedGraphInner_comm ε L h β v u]

private lemma quad_disc_nonpos {a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · subst hc0
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hq (-(a + 1) / (2 * b))
      have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hb0]
  · have h1 := hq (-b / c)
    have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc0]; ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · exact absurd (le_antisymm hden hc) hc0

/-- Cauchy–Schwarz inequality for `weightedGraphInner` on `C¹` functions (`0 ≤ ε`, `0 ≤ h`):
$|\langle u, v \rangle_{U_h}| \le \|u\|_{U_h} \|v\|_{U_h}$. -/
theorem abs_weightedGraphInner_le {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) (L : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    |weightedGraphInner ε L h β u v| ≤
      weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
  have hcs : weightedGraphInner ε L h β u v ^ 2 ≤
      weightedGraphNormSq ε L h β u * weightedGraphNormSq ε L h β v := by
    refine quad_disc_nonpos (weightedGraphNormSq_nonneg hε hh L β v) fun t ↦ ?_
    have htv : ContDiff ℝ 1 (t • v) := ContDiff.const_smul t hv
    have huv : ContDiff ℝ 1 (u + t • v) := hu.add htv
    have hnn := weightedGraphNormSq_nonneg hε hh L β (u + t • v)
    rw [weightedGraphNormSq_def,
      weightedGraphInner_add_left (ε := ε) (h := h) L β hu htv huv,
      weightedGraphInner_add_right (ε := ε) (h := h) L β hu hu htv,
      weightedGraphInner_add_right (ε := ε) (h := h) L β htv hu htv,
      weightedGraphInner_smul_left (ε := ε) (h := h) L β t hv,
      weightedGraphInner_smul_right (ε := ε) (h := h) L β t hv,
      weightedGraphInner_smul_left (ε := ε) (h := h) L β t hv,
      weightedGraphInner_smul_right (ε := ε) (h := h) L β t hv,
      weightedGraphInner_comm ε L h β v u] at hnn
    rw [weightedGraphNormSq_def, weightedGraphNormSq_def]
    linarith
  rw [← Real.sqrt_sq_eq_abs, weightedGraphNorm_def, weightedGraphNorm_def,
    ← Real.sqrt_mul (weightedGraphNormSq_nonneg hε hh L β u)]
  exact Real.sqrt_le_sqrt hcs

end WeightedGraphNorm

/-! ### 2. Convection Skew-Symmetry and 2D Box Poincaré Inequality -/

section SkewSymmetryAndPoincare

/-- **Skew-symmetry of convection on $\Omega_L = (0, L)^2$** (`arxiv.tex` L911–931): if `0 ≤ L`,
`u` and `v` are `C¹`, and `u x = 0 ∨ v x = 0` at every point of `frontier (box2DClosed L)`, then
$(\beta \cdot \nabla u, v)_{\Omega_L} = -(u, \beta \cdot \nabla v)_{\Omega_L}$. -/
theorem boxL2Inner_convectionDeriv_skew {L : ℝ} (hL : 0 ≤ L) (β : EuclideanSpace ℝ (Fin 2))
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hbdy : ∀ x ∈ frontier (box2DClosed L), u x = 0 ∨ v x = 0) :
    boxL2Inner L (convectionDeriv β u) v = -boxL2Inner L u (convectionDeriv β v) := by
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (u y * v y) • β
  have hφ_cd : ContDiff ℝ 1 φ := (hu.mul hv).smul (contDiff_const (c := β))
  have hdiv_cd : ContDiff ℝ 0 (PDE.spatialDiv φ) := ContDiff.sum fun i _ ↦
    PDE.ContDiff.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ_cd)
      (m := 0) (by norm_num) i
  have hGG : ∫ x in box2DClosed L, PDE.spatialDiv φ x = 0 :=
    PDE.integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier (fun _ ↦ hL)
      hφ_cd.continuous.continuousOn (hφ_cd.differentiable one_ne_zero).differentiableOn
      (integrableOn_box hdiv_cd.continuous)
      fun x hx ↦ by rcases hbdy x hx with h | h <;> simp [φ, h]
  have hpt : ∀ x, PDE.spatialDiv φ x =
      convectionDeriv β u x * v x + u x * convectionDeriv β v x := by
    intro x
    have hu1 := hu.differentiable one_ne_zero x
    have hv1 := hv.differentiable one_ne_zero x
    change PDE.spatialDiv (fun y ↦ (u * v) y • β) x = _
    rw [PDE.spatialDiv_smul (hu1.mul hv1) (differentiableAt_const β)]
    have hgrad_mul : PDE.spatialGrad (u * v) x =
        v x • PDE.spatialGrad u x + u x • PDE.spatialGrad v x := by
      ext i; simp only [PDE.spatialGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [PDE.partialDeriv_apply, fderiv_mul hu1 hv1]
      simp only [add_apply, smul_apply, smul_eq_mul, PDE.partialDeriv_apply]; ring
    have hconst_div : PDE.spatialDiv (fun _ ↦ β) x = 0 := by
      simp [PDE.spatialDiv_apply, PDE.partialDeriv_apply]
    have h1u : ⟪PDE.spatialGrad u x, β⟫_ℝ = convectionDeriv β u x := by
      rw [real_inner_comm, inner_spatialGrad_eq_convectionDeriv]
    have h1v : ⟪PDE.spatialGrad v x, β⟫_ℝ = convectionDeriv β v x := by
      rw [real_inner_comm, inner_spatialGrad_eq_convectionDeriv]
    rw [hgrad_mul, hconst_div, mul_zero, add_zero, inner_add_left,
      inner_smul_left, inner_smul_left, h1u, h1v]
    simp; ring
  simp_rw [hpt] at hGG
  rw [integral_box_add (fun x ↦ convectionDeriv β u x * v x)
      (fun x ↦ u x * convectionDeriv β v x)
      ((continuous_convectionDeriv hu).mul hv.continuous)
      (hu.continuous.mul (continuous_convectionDeriv hv))] at hGG
  simp only [boxL2Inner_def]; linarith

/-- Self-annihilation $(\beta \cdot \nabla v, v)_{\Omega_L} = 0$ when `v` vanishes on
`frontier (box2DClosed L)` (`arxiv.tex` L928–931, L1087–1094). -/
theorem boxL2Inner_convectionDeriv_self_eq_zero {L : ℝ} (hL : 0 ≤ L)
    (β : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ContDiff ℝ 1 v) (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0) :
    boxL2Inner L (convectionDeriv β v) v = 0 := by
  linarith [boxL2Inner_convectionDeriv_skew hL β hv hv fun x hx ↦ Or.inl (hv_bdy x hx),
    boxL2Inner_comm L v (convectionDeriv β v)]

private lemma continuous_toLp_finTwo :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
  refine ((continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const) :
      Continuous fun p : ℝ × ℝ ↦
        p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).congr fun p ↦ ?_
  ext i; fin_cases i <;> simp

private lemma setIntegral_box2DClosed_eq_iterated {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (box2DClosed L)) :
    ∫ x in box2DClosed L, f x =
      ∫ x₀ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L, f (WithLp.toLp 2 ![x₀, x₁]) := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let S2 : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ L)
  let SP : Set (ℝ × ℝ) := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L
  have hpre1 : eL ⁻¹' S2 = box2DClosed L := by
    ext x; simp only [S2, mem_box2DClosed_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two, eL]; tauto
  have hpre2 : e2 ⁻¹' SP = S2 := by
    ext y; simp only [S2, SP, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two, e2, MeasurableEquiv.finTwoArrow_apply]; tauto
  have hsymm_eq : ∀ p : ℝ × ℝ, eL.symm (e2.symm p) = WithLp.toLp 2 ![p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  have hf_rew : f = fun x ↦ f (eL.symm (eL x)) := funext fun x ↦ by simp [eL]
  have h1 := (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb
    eL.toHomeomorph.measurableEmbedding (fun y ↦ f (eL.symm y)) S2
  change ∫ x in ⇑eL ⁻¹' S2, f (eL.symm (eL x)) = ∫ y in S2, f (eL.symm y) at h1
  have h2 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    e2.measurableEmbedding (fun p : ℝ × ℝ ↦ f (eL.symm (e2.symm p))) SP
  have h2' : ∫ y in ⇑e2 ⁻¹' SP, f (eL.symm y) = ∫ p in SP, f (eL.symm (e2.symm p)) := by
    convert h2 using 2
    funext y; exact congrArg (f ∘ eL.symm) (e2.symm_apply_apply y).symm
  conv_lhs => rw [hf_rew, ← hpre1]
  rw [h1, ← hpre2, h2']
  simp_rw [hsymm_eq]
  have hcont_p : ContinuousOn (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 ![p.1, p.2])) SP :=
    hf.comp continuous_toLp_finTwo.continuousOn fun p hp ↦ mem_box2DClosed_iff.mpr ⟨hp.1, hp.2⟩
  dsimp only [SP]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _
      (by rw [← MeasureTheory.Measure.volume_eq_prod]
          exact hcont_p.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x₀ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]

/-- **Two-dimensional box Poincaré inequality** (`arxiv.tex` L1025–1032) on $\Omega_L = (0, L)^2$:
for `0 < L`, `v ∈ C¹`, and `v = 0` on `frontier (box2DClosed L)`,
$\|v\|_{L^2(\Omega_L)}^2 \le (L / \pi)^2 \|\nabla v\|_{L^2(\Omega_L)}^2$. -/
theorem boxL2NormSq_le_poincare {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 1 v)
    (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0) :
    boxL2NormSq L v ≤ (L / Real.pi) ^ 2 * boxGradNormSq L v := by
  have hslice : ∀ x₀ ∈ Icc (0 : ℝ) L,
      ∫ x₁ in (0 : ℝ)..L, v (WithLp.toLp 2 ![x₀, x₁]) ^ 2 ≤
        (L / Real.pi) ^ 2 *
          ∫ x₁ in (0 : ℝ)..L, PDE.partialDeriv 1 v (WithLp.toLp 2 ![x₀, x₁]) ^ 2 := by
    intro x₀ hx₀
    let line : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x₁ ↦ WithLp.toLp 2 ![x₀, 0] + x₁ • EuclideanSpace.single 1 1
    have hline_eq : ∀ x₁, line x₁ = WithLp.toLp 2 ![x₀, x₁] := fun x₁ ↦ by
      ext i; fin_cases i <;> simp [line]
    have hg0 : (v ∘ line) 0 = 0 := by
      rw [Function.comp_apply, hline_eq]; exact hv_bdy _ (mem_frontier_box2DClosed_iff.mpr
        ⟨mem_box2DClosed_iff.mpr ⟨hx₀, ⟨le_rfl, hL.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
    have hgL : (v ∘ line) L = 0 := by
      rw [Function.comp_apply, hline_eq]; exact hv_bdy _ (mem_frontier_box2DClosed_iff.mpr
        ⟨mem_box2DClosed_iff.mpr ⟨hx₀, ⟨hL.le, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩)
    have hderiv_g : ∀ x₁,
        deriv (v ∘ line) x₁ = PDE.partialDeriv 1 v (WithLp.toLp 2 ![x₀, x₁]) := by
      intro x₁
      have hld : HasDerivAt line (EuclideanSpace.single 1 1) x₁ := by
        simpa [line, one_smul] using
          ((hasDerivAt_id x₁).smul_const (EuclideanSpace.single 1 1)).const_add
            (WithLp.toLp 2 ![x₀, 0])
      rw [((hv.differentiable one_ne_zero (line x₁)).hasFDerivAt.comp_hasDerivAt x₁ hld).deriv,
        PDE.partialDeriv_apply, hline_eq]
    have hwirt := TauCeti.integral_sq_le_wirtinger_of_contDiffOn hL
      (hv.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn hg0 hgL
    have hline_fn : (fun x : ℝ ↦ WithLp.toLp 2 ![x₀, 0] +
        ((id : ℝ → ℝ) • fun _ : ℝ ↦ EuclideanSpace.single 1 1) x) = line := by
      funext x; dsimp [line]
    rw [hline_fn] at hwirt
    have hwirt1 : ∫ x₁ in (0 : ℝ)..L, v (WithLp.toLp 2 ![x₀, x₁]) ^ 2 =
        ∫ x₁ in (0 : ℝ)..L, (v ∘ line) x₁ ^ 2 :=
      intervalIntegral.integral_congr fun x₁ _ ↦ by simp [hline_eq]
    have hwirt2 : ∫ x₁ in (0 : ℝ)..L, deriv (v ∘ line) x₁ ^ 2 =
        ∫ x₁ in (0 : ℝ)..L, PDE.partialDeriv 1 v (WithLp.toLp 2 ![x₀, x₁]) ^ 2 :=
      intervalIntegral.integral_congr fun x₁ _ ↦ by rw [hderiv_g]
    rw [hwirt1, ← hwirt2]
    exact hwirt.trans_eq (by ring)
  have hpd1_cont : Continuous (PDE.partialDeriv 1 v) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv_sq_cont : Continuous (fun x ↦ v x ^ 2) := hv.continuous.pow 2
  have hpd1_sq_cont : Continuous (fun x ↦ PDE.partialDeriv 1 v x ^ 2) := hpd1_cont.pow 2
  have h2d : boxL2NormSq L v ≤
      (L / Real.pi) ^ 2 * ∫ x in box2DClosed L, PDE.partialDeriv 1 v x ^ 2 := by
    rw [boxL2NormSq_def, boxL2Inner_def]; simp_rw [← sq]
    rw [setIntegral_box2DClosed_eq_iterated hL.le hv_sq_cont.continuousOn,
      setIntegral_box2DClosed_eq_iterated hL.le hpd1_sq_cont.continuousOn,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hv.continuous.comp continuous_toLp_finTwo).pow 2) 0 L).intervalIntegrable 0 L)
      ((continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((hpd1_cont.comp continuous_toLp_finTwo).pow 2) 0 L)).intervalIntegrable 0 L) hslice
  have hgrad_le : ∫ x in box2DClosed L, PDE.partialDeriv 1 v x ^ 2 ≤ boxGradNormSq L v := by
    rw [boxGradNormSq_def, boxGradInner_def]
    refine setIntegral_mono_on (integrableOn_box (hpd1_cont.pow 2))
      (integrableOn_box ((continuous_spatialGrad hv).inner (continuous_spatialGrad hv)))
      (boxMeas L) fun x _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PDE.spatialGrad_apply]
    nlinarith [sq_nonneg (PDE.partialDeriv 0 v x)]
  exact h2d.trans (mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg _))

end SkewSymmetryAndPoincare

/-! ### 3. Continuity and Coercivity -/

section ContinuityAndCoercivity

private lemma continuous_laplacian_two {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Δ u) := by
  have hEq : Δ u = fun y ↦ PDE.partialDeriv 0 (PDE.partialDeriv 0 u) y +
      PDE.partialDeriv 1 (PDE.partialDeriv 1 u) y := funext fun y ↦ by
    rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt, Fin.sum_univ_two]
  rw [hEq]
  exact (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 0)
    (m := 0) (by norm_num) 0 |>.continuous).add
    (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 1)
    (m := 0) (by norm_num) 1 |>.continuous)

private lemma continuous_advectionDiffusionOp {ε : ℝ} {β : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (advectionDiffusionOp ε β u) :=
  (continuous_convectionDeriv (hu.of_le one_le_two)).sub
    (continuous_const.mul (continuous_laplacian_two hu))

/-- **Diffusion inverse-estimate bound (`\label{eq:laplacian-inequality}`, `arxiv.tex` L982–985)**:
if `0 < ε`, `0 < h`, `0 < C`, $\varepsilon \le \frac{1}{2} h / C^2$, and
$\|\Delta u\|_{L^2(\Omega_L)}^2 \le (C / h)^2 \|\nabla u\|_{L^2(\Omega_L)}^2$, then
$\|\varepsilon \Delta u\|_{L^2(\Omega_L)}^2 \le \frac{1}{2} \frac{\varepsilon}{h}
\|\nabla u\|_{L^2(\Omega_L)}^2$. -/
theorem boxL2NormSq_eps_laplacian_le {ε h L C : ℝ} (hε_pos : 0 < ε) (hh : 0 < h) (hC : 0 < C)
    (hε : ε ≤ (1 / 2) * h / C ^ 2) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hinv : boxL2NormSq L (Δ u) ≤ (C / h) ^ 2 * boxGradNormSq L u) :
    boxL2NormSq L (fun x ↦ ε * Δ u x) ≤ (1 / 2) * ((ε / h) * boxGradNormSq L u) := by
  have heq : boxL2NormSq L (fun x ↦ ε * Δ u x) = ε ^ 2 * boxL2NormSq L (Δ u) := by
    simp only [boxL2NormSq_def, boxL2Inner_def, ← integral_const_mul]; congr 1; ext x; ring
  have heps_C : ε * C ^ 2 / h ≤ 1 / 2 := by
    rw [div_le_iff₀ hh]; linarith [(le_div_iff₀ (sq_pos_of_pos hC)).mp hε]
  calc boxL2NormSq L (fun x ↦ ε * Δ u x)
      = ε ^ 2 * boxL2NormSq L (Δ u) := heq
    _ ≤ ε ^ 2 * ((C / h) ^ 2 * boxGradNormSq L u) := mul_le_mul_of_nonneg_left hinv (sq_nonneg ε)
    _ = (ε * C ^ 2 / h) * ((ε / h) * boxGradNormSq L u) := by field_simp [hh.ne']
    _ ≤ (1 / 2) * ((ε / h) * boxGradNormSq L u) :=
        mul_le_mul_of_nonneg_right heps_C
          (mul_nonneg (div_nonneg hε_pos.le hh.le) (boxGradNormSq_nonneg L u))

private lemma boxL2NormSq_advectionDiffusionOp_le {ε h L C : ℝ}
    (hε_pos : 0 < ε) (hh : 0 < h) (hC : 0 < C) (hε : ε ≤ (1 / 2) * h / C ^ 2)
    (β : EuclideanSpace ℝ (Fin 2)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hinv : boxL2NormSq L (Δ u) ≤ (C / h) ^ 2 * boxGradNormSq L u) :
    boxL2NormSq L (advectionDiffusionOp ε β u) ≤ 2 * weightedGraphNormSq ε L h β u := by
  have hlap_c : Continuous (fun x ↦ ε * Δ u x) := continuous_const.mul (continuous_laplacian_two hu)
  have hconv_c : Continuous (fun x ↦ convectionDeriv β u x) :=
    continuous_convectionDeriv (β := β) (hu.of_le one_le_two)
  have hhalf : (1 / 2 : ℝ) * boxL2NormSq L (advectionDiffusionOp ε β u) ≤
      boxL2NormSq L (fun x ↦ ε * Δ u x) + boxL2NormSq L (convectionDeriv β u) := by
    rw [boxL2NormSq_def, boxL2Inner_def, ← integral_const_mul,
      boxL2NormSq_def, boxL2Inner_def, boxL2NormSq_def, boxL2Inner_def,
      ← integral_box_add (fun x ↦ (ε * Δ u x) * (ε * Δ u x))
          (fun x ↦ convectionDeriv β u x * convectionDeriv β u x)
          (hlap_c.mul hlap_c) (hconv_c.mul hconv_c)]
    refine setIntegral_mono_on
      (integrableOn_box (continuous_const.mul
        ((continuous_advectionDiffusionOp (ε := ε) (β := β) hu).mul
          (continuous_advectionDiffusionOp hu))))
      ((integrableOn_box (hlap_c.mul hlap_c)).add (integrableOn_box (hconv_c.mul hconv_c)))
      (boxMeas L) fun x _ ↦ ?_
    rw [advectionDiffusionOp_eq_convectionDeriv_sub]
    nlinarith [sq_nonneg (convectionDeriv β u x + ε * Δ u x)]
  have hlap_le := boxL2NormSq_eps_laplacian_le hε_pos hh hC hε hinv
  have hwg : weightedGraphNormSq ε L h β u =
      (ε / h) * boxGradNormSq L u + boxL2NormSq L (convectionDeriv β u) := rfl
  have hgrad_nn : 0 ≤ (ε / h) * boxGradNormSq L u :=
    mul_nonneg (div_nonneg hε_pos.le hh.le) (boxGradNormSq_nonneg L u)
  linarith

/-- **Lemma 2: Continuity of the stabilized bilinear form (`\label{lem:continuity}`,
`arxiv.tex` L939–1055)**: with $K = L / \pi$ and $M = 3 + K \|\beta\| / \varepsilon$, we have
$0 < M$ and $|b(u, v)| \le M \|u\|_{U_h} \|v\|_{U_h}$. -/
theorem stabilizedForm_continuity {ε h L C : ℝ}
    (hε_pos : 0 < ε) (hh : 0 < h) (hL : 0 < L) (hC : 0 < C) (hε : ε ≤ (1 / 2) * h / C ^ 2)
    (β : EuclideanSpace ℝ (Fin 2)) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0)
    (hinv_u : boxL2NormSq L (Δ u) ≤ (C / h) ^ 2 * boxGradNormSq L u)
    (hinv_v : boxL2NormSq L (Δ v) ≤ (C / h) ^ 2 * boxGradNormSq L v) :
    let K := L / Real.pi
    let M := 3 + K * ‖β‖ / ε
    0 < M ∧
      |stabilizedForm ε β L h u v| ≤
        M * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
  intro K M
  have hK_nn : 0 ≤ K := div_nonneg hL.le Real.pi_pos.le
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨hM_pos, ?_⟩
  have hu1 := hu.of_le one_le_two
  have hv1 := hv.of_le one_le_two
  have heh_nn : 0 ≤ ε / h := div_nonneg hε_pos.le hh.le
  have hgrad_prod : Real.sqrt ((ε / h) * boxGradNormSq L u) *
      Real.sqrt ((ε / h) * boxGradNormSq L v) ≤
      weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v :=
    mul_le_mul (Real.sqrt_le_sqrt (eps_div_h_boxGradNormSq_le ε h L β u))
      (Real.sqrt_le_sqrt (eps_div_h_boxGradNormSq_le ε h L β v))
      (Real.sqrt_nonneg _) (weightedGraphNorm_nonneg ε L h β u)
  have hterm1 : |(ε / h) * boxGradInner L u v| ≤
      weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
    have habs_g : |boxGradInner L u v| ≤
        Real.sqrt (boxGradNormSq L u) * Real.sqrt (boxGradNormSq L v) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (boxGradNormSq_nonneg L u)]
      exact Real.sqrt_le_sqrt (boxGradInner_sq_le (L := L) (continuous_spatialGrad hu1).continuousOn
        (continuous_spatialGrad hv1).continuousOn)
    calc |(ε / h) * boxGradInner L u v|
        = (ε / h) * |boxGradInner L u v| := by rw [abs_mul, abs_of_nonneg heh_nn]
      _ ≤ (Real.sqrt (ε / h) * Real.sqrt (ε / h)) *
            (Real.sqrt (boxGradNormSq L u) * Real.sqrt (boxGradNormSq L v)) := by
          rw [Real.mul_self_sqrt heh_nn]; exact mul_le_mul_of_nonneg_left habs_g heh_nn
      _ = Real.sqrt ((ε / h) * boxGradNormSq L u) * Real.sqrt ((ε / h) * boxGradNormSq L v) := by
          rw [Real.sqrt_mul heh_nn, Real.sqrt_mul heh_nn]; ring
      _ ≤ weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := hgrad_prod
  have hterm2 : |boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)| ≤
      2 * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
    have hcs := boxL2Inner_sq_le (L := L)
      (continuous_advectionDiffusionOp (ε := ε) (β := β) hu).continuousOn
      (continuous_advectionDiffusionOp (ε := ε) (β := β) hv).continuousOn
    calc |boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)|
        ≤ Real.sqrt (boxL2NormSq L (advectionDiffusionOp ε β u)) *
            Real.sqrt (boxL2NormSq L (advectionDiffusionOp ε β v)) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (boxL2NormSq_nonneg L _)]
          exact Real.sqrt_le_sqrt hcs
      _ ≤ Real.sqrt (2 * weightedGraphNormSq ε L h β u) *
            Real.sqrt (2 * weightedGraphNormSq ε L h β v) :=
          mul_le_mul
            (Real.sqrt_le_sqrt (boxL2NormSq_advectionDiffusionOp_le hε_pos hh hC hε β hu hinv_u))
            (Real.sqrt_le_sqrt (boxL2NormSq_advectionDiffusionOp_le hε_pos hh hC hε β hv hinv_v))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
          calc Real.sqrt 2 * weightedGraphNorm ε L h β u *
                (Real.sqrt 2 * weightedGraphNorm ε L h β v)
              = (Real.sqrt 2 * Real.sqrt 2) *
                  (weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v) := by ring
            _ = 2 * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
                rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hterm3 : |(1 / h) * boxL2Inner L (convectionDeriv β u) v| ≤
      (K * ‖β‖ / ε) * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
    have hconv_le : boxL2NormSq L (convectionDeriv β u) ≤ ‖β‖ ^ 2 * boxGradNormSq L u := by
      rw [boxL2NormSq_def, boxL2Inner_def, boxGradNormSq_def, boxGradInner_def,
        ← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_box ((continuous_convectionDeriv hu1).mul (continuous_convectionDeriv hu1)))
        (integrableOn_box (continuous_const.mul
          ((continuous_spatialGrad hu1).inner (continuous_spatialGrad hu1))))
        (boxMeas L) fun x _ ↦ ?_
      have hsq_c : convectionDeriv β u x ^ 2 ≤ (‖β‖ * ‖PDE.spatialGrad u x‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_convectionDeriv_le β u x) 2
      rw [real_inner_self_eq_norm_sq]; nlinarith
    have hconv_sqrt : Real.sqrt (boxL2NormSq L (convectionDeriv β u)) ≤
        ‖β‖ * Real.sqrt (boxGradNormSq L u) :=
      (Real.sqrt_le_sqrt hconv_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg β)])
    have hpoin_sqrt : Real.sqrt (boxL2NormSq L v) ≤ K * Real.sqrt (boxGradNormSq L v) :=
      (Real.sqrt_le_sqrt (boxL2NormSq_le_poincare hL hv1 hv_bdy)).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK_nn])
    have habs_cv : |boxL2Inner L (convectionDeriv β u) v| ≤
        (‖β‖ * Real.sqrt (boxGradNormSq L u)) * (K * Real.sqrt (boxGradNormSq L v)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (boxL2Inner_sq_le (L := L)
        (continuous_convectionDeriv hu1).continuousOn hv1.continuous.continuousOn)).trans
        ((Real.sqrt_mul (boxL2NormSq_nonneg L _) _).le.trans
          (mul_le_mul hconv_sqrt hpoin_sqrt (Real.sqrt_nonneg _)
            (mul_nonneg (norm_nonneg β) (Real.sqrt_nonneg _))))
    have h1h_nn : 0 ≤ 1 / h := div_nonneg zero_le_one hh.le
    calc |(1 / h) * boxL2Inner L (convectionDeriv β u) v|
        = (1 / h) * |boxL2Inner L (convectionDeriv β u) v| := by rw [abs_mul, abs_of_nonneg h1h_nn]
      _ ≤ ((1 / ε) * (Real.sqrt (ε / h) * Real.sqrt (ε / h))) *
            ((‖β‖ * Real.sqrt (boxGradNormSq L u)) * (K * Real.sqrt (boxGradNormSq L v))) := by
          rw [Real.mul_self_sqrt heh_nn]
          have h1h : (1 / ε) * (ε / h) = 1 / h := by field_simp [hε_pos.ne', hh.ne']
          rw [h1h]; exact mul_le_mul_of_nonneg_left habs_cv h1h_nn
      _ = (K * ‖β‖ / ε) * (Real.sqrt ((ε / h) * boxGradNormSq L u) *
            Real.sqrt ((ε / h) * boxGradNormSq L v)) := by
          rw [Real.sqrt_mul heh_nn, Real.sqrt_mul heh_nn]; ring
      _ ≤ (K * ‖β‖ / ε) * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgrad_prod (by positivity)
  have hsplit : stabilizedForm ε β L h u v =
      (ε / h) * boxGradInner L u v +
        boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v) +
        (1 / h) * boxL2Inner L (convectionDeriv β u) v := by rw [stabilizedForm_def]; ring
  calc |stabilizedForm ε β L h u v|
      ≤ |(ε / h) * boxGradInner L u v +
          boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)| +
          |(1 / h) * boxL2Inner L (convectionDeriv β u) v| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ |(ε / h) * boxGradInner L u v| +
          |boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)| +
          |(1 / h) * boxL2Inner L (convectionDeriv β u) v| := by gcongr; exact abs_add_le _ _
    _ ≤ M * weightedGraphNorm ε L h β u * weightedGraphNorm ε L h β v := by dsimp [M]; linarith

/-- **Theorem 1: Coercivity / bounded-below property (`\label{thm:bounded-below}`,
`arxiv.tex` L1058–1157)**: if `0 < ε`, `0 < h`, `0 ≤ L`, `0 < C`,
$\varepsilon \le \frac{1}{2} h / C^2$, $v \in C^2$ vanishes on $\partial \Omega_L$, and
$\|\Delta v\|_{L^2(\Omega_L)}^2 \le (C / h)^2 \|\nabla v\|_{L^2(\Omega_L)}^2$, then
$\frac{1}{2} \|v\|_{U_h}^2 \le b(v, v)$. -/
theorem stabilizedForm_bounded_below {ε h L C : ℝ}
    (hε_pos : 0 < ε) (hh : 0 < h) (hL : 0 ≤ L) (hC : 0 < C) (hε : ε ≤ (1 / 2) * h / C ^ 2)
    (β : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ContDiff ℝ 2 v) (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0)
    (hinv : boxL2NormSq L (Δ v) ≤ (C / h) ^ 2 * boxGradNormSq L v) :
    (1 / 2) * weightedGraphNormSq ε L h β v ≤ stabilizedForm ε β L h v v := by
  have hlap_c : Continuous (fun x ↦ ε * Δ v x) := continuous_const.mul (continuous_laplacian_two hv)
  have hconv_c : Continuous (fun x ↦ convectionDeriv β v x) :=
    continuous_convectionDeriv (β := β) (hv.of_le one_le_two)
  have h1_cont : Continuous (fun x ↦ (ε * Δ v x) * (ε * Δ v x) +
      convectionDeriv β v x * convectionDeriv β v x) :=
    (hlap_c.mul hlap_c).add (hconv_c.mul hconv_c)
  have h2_cont : Continuous (fun x ↦ 2 * ((ε * Δ v x) * convectionDeriv β v x)) :=
    continuous_const.mul (hlap_c.mul hconv_c)
  have hexp : stabilizedForm ε β L h v v =
      (ε / h) * boxGradNormSq L v +
        boxL2NormSq L (fun x ↦ ε * Δ v x) + boxL2NormSq L (convectionDeriv β v) -
        2 * boxL2Inner L (fun x ↦ ε * Δ v x) (convectionDeriv β v) := by
    rw [stabilizedForm_def,
      boxL2Inner_convectionDeriv_self_eq_zero hL β (hv.of_le one_le_two) hv_bdy,
      add_zero, boxGradNormSq_def]
    have hpt : ∀ x, advectionDiffusionOp ε β v x * advectionDiffusionOp ε β v x =
        ((ε * Δ v x) * (ε * Δ v x) + convectionDeriv β v x * convectionDeriv β v x) -
          2 * ((ε * Δ v x) * convectionDeriv β v x) := fun x ↦ by
      rw [advectionDiffusionOp_eq_convectionDeriv_sub]; ring
    simp only [boxL2NormSq_def, boxL2Inner_def]; simp_rw [hpt]
    rw [integral_sub (integrableOn_box h1_cont) (integrableOn_box h2_cont),
      integral_box_add (fun x ↦ (ε * Δ v x) * (ε * Δ v x))
        (fun x ↦ convectionDeriv β v x * convectionDeriv β v x)
        (hlap_c.mul hlap_c) (hconv_c.mul hconv_c), integral_const_mul]; ring
  have hcs := boxL2Inner_sq_le (L := L) hlap_c.continuousOn hconv_c.continuousOn
  have hyoung : 2 * boxL2Inner L (fun x ↦ ε * Δ v x) (convectionDeriv β v) ≤
      2 * boxL2NormSq L (fun x ↦ ε * Δ v x) + (1 / 2) * boxL2NormSq L (convectionDeriv β v) := by
    set a := boxL2Inner L (fun x ↦ ε * Δ v x) (convectionDeriv β v)
    set b := boxL2NormSq L (fun x ↦ ε * Δ v x)
    set c := boxL2NormSq L (convectionDeriv β v)
    have hb : 0 ≤ b := boxL2NormSq_nonneg L _
    have hc : 0 ≤ c := boxL2NormSq_nonneg L _
    have hsq : (2 * a) ^ 2 ≤ (2 * b + (1 / 2) * c) ^ 2 := by
      nlinarith [sq_nonneg (2 * b - (1 / 2) * c)]
    nlinarith
  have hlap_le := boxL2NormSq_eps_laplacian_le hε_pos hh hC hε hinv
  simp only [weightedGraphNormSq_def, weightedGraphInner_def, boxGradNormSq_def,
    boxL2NormSq_def] at *
  linarith [show (1 / 2 : ℝ) * (ε / h * boxGradInner L v v +
      boxL2Inner L (convectionDeriv β v) (convectionDeriv β v)) =
      1 / 2 * (ε / h * boxGradInner L v v) +
        1 / 2 * boxL2Inner L (convectionDeriv β v) (convectionDeriv β v) by ring]

end ContinuityAndCoercivity

/-! ### 4. Discrete Trial Space, Babuška / Lax–Milgram Well-Posedness, and Bubble Witness -/

section WellPosednessAndNonVacuity

/-- Finite-dimensional discrete trial space
$U_h \subset C^2(\overline{\Omega_L}) \cap H^1_0(\Omega_L)$ satisfying the inverse estimate
$\|\Delta v_h\|_{L^2(\Omega_L)} \le C h^{-1} \|\nabla v_h\|_{L^2(\Omega_L)}$ for $0 < h \le L$. -/
structure DiscreteTrialSpace (L : ℝ) where
  /-- Underlying finite-dimensional subspace
  $U_h \subset C^2(\overline{\Omega_L}) \cap H^1_0(\Omega_L)$. -/
  carrier : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ)
  finiteDimensional : FiniteDimensional ℝ carrier
  contDiff_two : ∀ u ∈ carrier, ContDiff ℝ 2 u
  zero_on_frontier : ∀ u ∈ carrier, ∀ x ∈ frontier (box2DClosed L), u x = 0
  eq_zero_of_eq_zero_on_box : ∀ u ∈ carrier, (∀ x ∈ box2DClosed L, u x = 0) → u = 0
  /-- Mesh-independent inverse-estimate constant $C > 0$. -/
  invConst : ℝ
  invConst_pos : 0 < invConst
  inverse_ineq : ∀ {h : ℝ}, 0 < h → h ≤ L → ∀ u ∈ carrier,
    boxL2NormSq L (Δ u) ≤ (invConst / h) ^ 2 * boxGradNormSq L u

/-- Element of a discrete trial space `V : DiscreteTrialSpace L` equipped with the weighted
graph inner product `weightedGraphInner ε L h β`. -/
@[ext]
structure TrialElem {L : ℝ} (V : DiscreteTrialSpace L) (ε h : ℝ)
    (β : EuclideanSpace ℝ (Fin 2)) where
  /-- Underlying scalar function on $\mathbb{R}^2$. -/
  val : EuclideanSpace ℝ (Fin 2) → ℝ
  mem : val ∈ V.carrier

section TrialSpaceHilbert

variable {L ε h : ℝ} (V : DiscreteTrialSpace L) (β : EuclideanSpace ℝ (Fin 2))

instance : Add (TrialElem V ε h β) := ⟨fun u v ↦ ⟨u.val + v.val, V.carrier.add_mem u.mem v.mem⟩⟩
instance : Zero (TrialElem V ε h β) := ⟨⟨0, V.carrier.zero_mem⟩⟩
instance : Neg (TrialElem V ε h β) := ⟨fun u ↦ ⟨-u.val, V.carrier.neg_mem u.mem⟩⟩
instance : Sub (TrialElem V ε h β) := ⟨fun u v ↦ ⟨u.val - v.val, V.carrier.sub_mem u.mem v.mem⟩⟩
instance : SMul ℕ (TrialElem V ε h β) := ⟨fun n u ↦ ⟨n • u.val, V.carrier.nsmul_mem u.mem n⟩⟩
instance : SMul ℤ (TrialElem V ε h β) :=
  ⟨fun n u ↦ ⟨n • u.val, Int.cast_smul_eq_zsmul ℝ n u.val ▸ V.carrier.smul_mem (n : ℝ) u.mem⟩⟩
instance : SMul ℝ (TrialElem V ε h β) := ⟨fun r u ↦ ⟨r • u.val, V.carrier.smul_mem r u.mem⟩⟩

instance : AddCommGroup (TrialElem V ε h β) :=
  Function.Injective.addCommGroup TrialElem.val (fun _ _ h ↦ TrialElem.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (TrialElem V ε h β) :=
  Function.Injective.module ℝ ⟨⟨TrialElem.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TrialElem.ext h) (fun _ _ ↦ rfl)

@[simp] theorem TrialElem.val_zero : (0 : TrialElem V ε h β).val = 0 := rfl

/-- Linear equivalence between `TrialElem V ε h β` and `V.carrier`. -/
def TrialElem.toSubmodule : TrialElem V ε h β ≃ₗ[ℝ] V.carrier where
  toFun u := ⟨u.val, u.mem⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (TrialElem V ε h β) :=
  let _ : FiniteDimensional ℝ V.carrier := V.finiteDimensional
  (TrialElem.toSubmodule (ε := ε) (h := h) V β).symm.finiteDimensional

private lemma eq_zero_on_box2DClosed_of_boxL2NormSq_eq_zero {L : ℝ} (hL : 0 < L)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContinuousOn u (box2DClosed L))
    (h0 : boxL2NormSq L u = 0) :
    ∀ x ∈ box2DClosed L, u x = 0 := by
  have hu2_cont : ContinuousOn (fun x ↦ u x ^ 2) (box2DClosed L) := hu.pow 2
  have hint_zero : ∫ x in box2DClosed L, u x ^ 2 = 0 := by
    simpa [boxL2NormSq_def, boxL2Inner_def, sq] using h0
  have hae_zero : ∀ᵐ x ∂(volume.restrict (box2DClosed L)), u x ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hu2_cont.integrableOn_compact (PDE.isCompact_euclideanBox 0 _))).mp hint_zero
  have hopen_zero : ∀ x ∈ box2DOpen L, u x = 0 := by
    intro x hx; by_contra hne
    have hnhds : box2DClosed L ∈ nhds x :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      ((hu2_cont.continuousAt hnhds).preimage_mem_nhds (Ioi_mem_nhds (sq_pos_of_ne_zero hne)))
      (isOpen_interior.mem_nhds hx)
    have hnull : volume.restrict (box2DClosed L) {y | u y ^ 2 ≠ 0} = 0 := ae_iff.mp hae_zero
    have hnull' : volume ({y | u y ^ 2 ≠ 0} ∩ box2DClosed L) = 0 := by
      rw [← Measure.restrict_apply' (boxMeas L)]; exact hnull
    have hsub : Metric.ball x r ⊆ {y | u y ^ 2 ≠ 0} ∩ box2DClosed L :=
      fun y hy ↦ ⟨(show 0 < u y ^ 2 from (hball hy).1).ne', interior_subset (hball hy).2⟩
    exact (Metric.measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')
  have hcl : closure (interior (box2DClosed L)) = box2DClosed L := by
    rw [box2DClosed_def, PDE.closure_interior_euclideanBox fun _ : Fin 2 ↦ hL]
  intro x hx
  have : Filter.NeBot (nhdsWithin x (interior (box2DClosed L))) :=
    mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hx)
  exact tendsto_nhds_unique ((hu x hx).mono interior_subset)
    (continuousWithinAt_const.congr'
      (Set.EqOn.eventuallyEq_nhdsWithin fun y hy ↦ (hopen_zero y hy).symm))

/-- Pre-inner-product core induced by `weightedGraphInner ε L h β` on `TrialElem V ε h β`. -/
@[instance_reducible]
def trialElemCore (hε : 0 < ε) (hh : 0 < h) (hL : 0 < L) :
    InnerProductSpace.Core ℝ (TrialElem V ε h β) where
  inner u v := weightedGraphInner ε L h β u.val v.val
  conj_inner_symm u v := by simpa using weightedGraphInner_comm ε L h β v.val u.val
  re_inner_nonneg u := weightedGraphNormSq_nonneg hε.le hh.le L β u.val
  add_left u v w :=
    weightedGraphInner_add_left L β ((V.contDiff_two u.val u.mem).of_le one_le_two)
      ((V.contDiff_two v.val v.mem).of_le one_le_two)
      ((V.contDiff_two w.val w.mem).of_le one_le_two)
  smul_left u v r := by
    change weightedGraphInner ε L h β (r • u.val) v.val =
      r * weightedGraphInner ε L h β u.val v.val
    exact weightedGraphInner_smul_left L β r
      ((V.contDiff_two u.val u.mem).of_le one_le_two)
  definite u hu := by
    have hgrad_le := eps_div_h_boxGradNormSq_le ε h L β u.val
    have hgrad0 : boxGradNormSq L u.val = 0 := by
      have h1 : (ε / h) * boxGradNormSq L u.val ≤ 0 := by
        have hu' : weightedGraphNormSq ε L h β u.val = 0 := hu; linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (div_pos hε hh))
        (boxGradNormSq_nonneg L u.val)
    have hpoin := boxL2NormSq_le_poincare hL
      ((V.contDiff_two u.val u.mem).of_le one_le_two) (V.zero_on_frontier u.val u.mem)
    have hl2_0 : boxL2NormSq L u.val = 0 := by
      rw [hgrad0, mul_zero] at hpoin; exact le_antisymm hpoin (boxL2NormSq_nonneg L u.val)
    exact TrialElem.ext (V.eq_zero_of_eq_zero_on_box u.val u.mem
      (eq_zero_on_box2DClosed_of_boxL2NormSq_eq_zero hL
        ((V.contDiff_two u.val u.mem).continuous.continuousOn) hl2_0))

noncomputable instance instNormedAddCommGroupTrialElem
    [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)] :
    NormedAddCommGroup (TrialElem V ε h β) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TrialElem V ε h β) _ _ _
    (trialElemCore V β Fact.out Fact.out Fact.out)

noncomputable instance instInnerProductSpaceTrialElem
    [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)] :
    InnerProductSpace ℝ (TrialElem V ε h β) :=
  @InnerProductSpace.ofCore ℝ (TrialElem V ε h β) _ _ _
    (trialElemCore V β Fact.out Fact.out Fact.out).toCore

private lemma laplacian_add_apply {u w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (u + w) x = Δ u x + Δ w x := by
  change Δ (fun y ↦ u y + w y) x = Δ u x + Δ w x
  rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (hu.add hw).contDiffAt,
    PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt,
    PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hw.contDiffAt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : PDE.partialDeriv i (fun y ↦ u y + w y) =
      fun y ↦ PDE.partialDeriv i u y + PDE.partialDeriv i w y :=
    funext fun y ↦ PDE.partialDeriv_add i (hu.differentiable (by norm_num) y)
      (hw.differentiable (by norm_num) y)
  rw [hp]
  exact PDE.partialDeriv_add i
    ((PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) i).differentiable one_ne_zero x)
    ((PDE.ContDiff.partialDeriv hw (m := 1) (by norm_num) i).differentiable one_ne_zero x)

private lemma laplacian_smul_apply (r : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (r • u) x = r * Δ u x := by
  change Δ (fun y ↦ r • u y) x = r * Δ u x
  rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (hu.const_smul r).contDiffAt,
    PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : PDE.partialDeriv i (fun y ↦ r • u y) =
      fun y ↦ r * PDE.partialDeriv i u y :=
    funext fun y ↦ by
      simpa [smul_eq_mul] using PDE.partialDeriv_const_smul i r
        (hu.differentiable (by norm_num) y)
  rw [hp]
  simpa [smul_eq_mul] using PDE.partialDeriv_const_smul i r
    ((PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) i).differentiable one_ne_zero x)

theorem stabilizedForm_add_right (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    stabilizedForm ε β L h u (v + w) =
      stabilizedForm ε β L h u v + stabilizedForm ε β L h u w := by
  have hLu := continuous_advectionDiffusionOp (ε := ε) (β := β) hu
  have hcu := continuous_convectionDeriv (β := β) (hu.of_le one_le_two)
  have hgu := continuous_spatialGrad (hu.of_le one_le_two)
  simp only [stabilizedForm_def, boxGradInner_def, boxL2Inner_def,
    advectionDiffusionOp_eq_convectionDeriv_sub]
  simp_rw [spatialGrad_add_apply (hv.of_le one_le_two) (hw.of_le one_le_two), inner_add_right,
    Pi.add_apply, mul_add, convectionDeriv_add_apply β (hv.of_le one_le_two) (hw.of_le one_le_two),
    laplacian_add_apply hv hw]
  have hpt : ∀ x, (convectionDeriv β u x - ε * Δ u x) *
      (convectionDeriv β v x + convectionDeriv β w x - ε * (Δ v x + Δ w x)) =
      (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x) +
        (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β w x - ε * Δ w x) :=
    fun _ ↦ by ring
  simp_rw [hpt]
  rw [integral_box_add
        (fun x ↦ inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x))
        (fun x ↦ inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad w x))
        (hgu.inner (continuous_spatialGrad (hv.of_le one_le_two)))
        (hgu.inner (continuous_spatialGrad (hw.of_le one_le_two))),
    integral_box_add (fun x ↦ convectionDeriv β u x * v x) (fun x ↦ convectionDeriv β u x * w x)
        (hcu.mul hv.continuous) (hcu.mul hw.continuous),
    integral_box_add
        (fun x ↦ (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x))
        (fun x ↦ (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β w x - ε * Δ w x))
        (hLu.mul (continuous_advectionDiffusionOp hv))
        (hLu.mul (continuous_advectionDiffusionOp hw))]
  ring

theorem stabilizedForm_smul_right (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 2 v) :
    stabilizedForm ε β L h u (r • v) = r * stabilizedForm ε β L h u v := by
  simp only [stabilizedForm_def, boxGradInner_def, boxL2Inner_def,
    advectionDiffusionOp_eq_convectionDeriv_sub]
  simp_rw [spatialGrad_smul_apply r (hv.of_le one_le_two), inner_smul_right, Pi.smul_apply,
    smul_eq_mul, convectionDeriv_smul_apply β r (hv.of_le one_le_two),
    laplacian_smul_apply r hv]
  have hpt : ∀ x, (convectionDeriv β u x - ε * Δ u x) *
      (r * convectionDeriv β v x - ε * (r * Δ v x)) =
      r * ((convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x)) :=
    fun _ ↦ by ring
  simp_rw [hpt, ← mul_assoc, mul_comm _ r, mul_assoc, integral_const_mul]; ring

theorem stabilizedForm_add_left (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    {u w v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v) :
    stabilizedForm ε β L h (u + w) v =
      stabilizedForm ε β L h u v + stabilizedForm ε β L h w v := by
  have hLv := continuous_advectionDiffusionOp (ε := ε) (β := β) hv
  have hgv := continuous_spatialGrad (hv.of_le one_le_two)
  simp only [stabilizedForm_def, boxGradInner_def, boxL2Inner_def,
    advectionDiffusionOp_eq_convectionDeriv_sub]
  simp_rw [spatialGrad_add_apply (hu.of_le one_le_two) (hw.of_le one_le_two), inner_add_left,
    convectionDeriv_add_apply β (hu.of_le one_le_two) (hw.of_le one_le_two), add_mul,
    laplacian_add_apply hu hw]
  have hpt : ∀ x, (convectionDeriv β u x + convectionDeriv β w x - ε * (Δ u x + Δ w x)) *
      (convectionDeriv β v x - ε * Δ v x) =
      (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x) +
        (convectionDeriv β w x - ε * Δ w x) * (convectionDeriv β v x - ε * Δ v x) :=
    fun _ ↦ by ring
  simp_rw [hpt]
  rw [integral_box_add
        (fun x ↦ inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x))
        (fun x ↦ inner ℝ (PDE.spatialGrad w x) (PDE.spatialGrad v x))
        ((continuous_spatialGrad (hu.of_le one_le_two)).inner hgv)
        ((continuous_spatialGrad (hw.of_le one_le_two)).inner hgv),
    integral_box_add (fun x ↦ convectionDeriv β u x * v x) (fun x ↦ convectionDeriv β w x * v x)
        ((continuous_convectionDeriv (hu.of_le one_le_two)).mul hv.continuous)
        ((continuous_convectionDeriv (hw.of_le one_le_two)).mul hv.continuous),
    integral_box_add
        (fun x ↦ (convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x))
        (fun x ↦ (convectionDeriv β w x - ε * Δ w x) * (convectionDeriv β v x - ε * Δ v x))
        ((continuous_advectionDiffusionOp hu).mul hLv)
        ((continuous_advectionDiffusionOp hw).mul hLv)]
  ring

theorem stabilizedForm_smul_left (ε L h : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    stabilizedForm ε β L h (r • u) v = r * stabilizedForm ε β L h u v := by
  simp only [stabilizedForm_def, boxGradInner_def, boxL2Inner_def,
    advectionDiffusionOp_eq_convectionDeriv_sub]
  simp_rw [spatialGrad_smul_apply r (hu.of_le one_le_two), real_inner_smul_left,
    convectionDeriv_smul_apply β r (hu.of_le one_le_two), laplacian_smul_apply r hu]
  have hpt : ∀ x, (r * convectionDeriv β u x - ε * (r * Δ u x)) *
      (convectionDeriv β v x - ε * Δ v x) =
      r * ((convectionDeriv β u x - ε * Δ u x) * (convectionDeriv β v x - ε * Δ v x)) :=
    fun _ ↦ by ring
  simp_rw [hpt, mul_assoc, integral_const_mul]; ring

/-- Continuous stabilized bilinear operator
$B_h : U_h \to_{\mathbb{R}} U_h \to_{\mathbb{R}} \mathbb{R}$ (`arxiv.tex` L830 & L1160–1161). -/
def stabilizedBilinearOp [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)] :
    TrialElem V ε h β →L[ℝ] TrialElem V ε h β →L[ℝ] ℝ :=
  let bLin : TrialElem V ε h β →ₗ[ℝ] TrialElem V ε h β →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ stabilizedForm ε β L h u.val v.val
          map_add' := fun v w ↦ stabilizedForm_add_right ε L h β
            (V.contDiff_two u.val u.mem) (V.contDiff_two v.val v.mem) (V.contDiff_two w.val w.mem)
          map_smul' := fun r v ↦ stabilizedForm_smul_right ε L h β r
            (V.contDiff_two v.val v.mem) }
      map_add' := fun u w ↦ by
        ext v; exact stabilizedForm_add_left ε L h β
          (V.contDiff_two u.val u.mem) (V.contDiff_two w.val w.mem) (V.contDiff_two v.val v.mem)
      map_smul' := fun r u ↦ by
        ext v; exact stabilizedForm_smul_left ε L h β r
          (V.contDiff_two u.val u.mem) }
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)).toLinearMap.comp bLin).toContinuousLinearMap

private lemma half_norm_sq_le_stabilizedBilinearOp [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)]
    (hhL : h ≤ L) (hsmall : ε ≤ (1 / 2) * h / V.invConst ^ 2) (u : TrialElem V ε h β) :
    (1 / 2) * ‖u‖ * ‖u‖ ≤ stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u u := by
  have hnorm_sq : ‖u‖ ^ 2 = weightedGraphNormSq ε L h β u.val := by
    rw [← real_inner_self_eq_norm_sq u]; rfl
  rw [mul_assoc, ← sq, hnorm_sq]
  exact stabilizedForm_bounded_below Fact.out Fact.out (le_of_lt Fact.out) V.invConst_pos hsmall β
    (V.contDiff_two u.val u.mem) (V.zero_on_frontier u.val u.mem)
    (V.inverse_ineq Fact.out hhL u.val u.mem)

/-- **Lax–Milgram coercivity of `stabilizedBilinearOp`** with constant $1 / 2$ under
$\varepsilon \le \frac{1}{2} h / V.\mathrm{invConst}^2$. -/
theorem isCoercive_stabilizedBilinearOp [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)]
    (hhL : h ≤ L) (hsmall : ε ≤ (1 / 2) * h / V.invConst ^ 2) :
    IsCoercive (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β) :=
  ⟨1 / 2, by norm_num, half_norm_sq_le_stabilizedBilinearOp V β hhL hsmall⟩

/-- **Babuška inf–sup stability (`\cite{babuska-inf-sup}`, `arxiv.tex` L1161)**:
`stabilizedBilinearOp` satisfies `SatisfiesInfSupWith (1 / 2)`. -/
theorem stabilizedBilinearOp_satisfiesInfSupWith [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)]
    (hhL : h ≤ L) (hsmall : ε ≤ (1 / 2) * h / V.invConst ^ 2) :
    (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β).SatisfiesInfSupWith (1 / 2) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h1 : (1 / 2) * ‖u‖ * ‖u‖ ≤
        ‖stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u‖ * ‖u‖ := by
      calc (1 / 2) * ‖u‖ * ‖u‖ ≤ stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u u :=
            half_norm_sq_le_stabilizedBilinearOp V β hhL hsmall u
        _ ≤ |stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u u| := le_abs_self _
        _ = ‖stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u‖ * ‖u‖ :=
            (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β u).le_opNorm u
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hu)

/-- **Adjoint nondegeneracy of `stabilizedBilinearOp`** on `TrialElem V ε h β`. -/
theorem stabilizedBilinearOp_isAdjointNondegenerate [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)]
    (hhL : h ≤ L) (hsmall : ε ≤ (1 / 2) * h / V.invConst ^ 2) :
    (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β).IsAdjointNondegenerate :=
  (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β).isAdjointNondegenerate_of_finrank_eq
    (stabilizedBilinearOp_satisfiesInfSupWith V β hhL hsmall) rfl

/-- **Discrete well-posedness (`arxiv.tex` L1161)**: for any integrable forcing `f` on
`box2DClosed L`, there exists a unique discrete trial solution $u_h \in U_h$ satisfying
$b(u_h, v_h) = (f, v_h)_{\Omega_L}$ for all $v_h \in U_h$. -/
theorem existsUnique_stabilizedForm_eq_boxL2Inner [Fact (0 < ε)] [Fact (0 < h)] [Fact (0 < L)]
    (hhL : h ≤ L) (hsmall : ε ≤ (1 / 2) * h / V.invConst ^ 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f (box2DClosed L) volume) :
    ∃! u : TrialElem V ε h β, ∀ v : TrialElem V ε h β,
      stabilizedForm ε β L h u.val v.val = boxL2Inner L f v.val := by
  have hcomp := PDE.isCompact_euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L)
  have hint_fv : ∀ v : TrialElem V ε h β,
      IntegrableOn (fun x ↦ f x * v.val x) (box2DClosed L) volume := by
    intro v
    obtain ⟨C_v, hC_v⟩ := hcomp.exists_bound_of_continuousOn
      ((V.contDiff_two v.val v.mem).continuous.continuousOn)
    simpa only [IntegrableOn, mul_comm] using
      hf.bdd_mul ((V.contDiff_two v.val v.mem).continuous.aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem (boxMeas L)] with x hx; exact hC_v x hx)
  let ℓ : StrongDual ℝ (TrialElem V ε h β) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ boxL2Inner L f v.val
        map_add' := fun v w ↦ by
          simp only [boxL2Inner_def]
          simp_rw [show ∀ x, (v + w).val x = v.val x + w.val x from fun _ ↦ rfl, mul_add]
          exact integral_add (hint_fv v) (hint_fv w)
        map_smul' := fun r v ↦ by
          simp only [boxL2Inner_def, RingHom.id_apply, smul_eq_mul]
          simp_rw [show ∀ x, (r • v).val x = r * v.val x from fun _ ↦ rfl,
            ← mul_assoc, mul_comm _ r, mul_assoc, integral_const_mul] }
  exact (stabilizedBilinearOp (ε := ε) (h := h) (L := L) V β).existsUnique_of_satisfiesInfSupWith
    (stabilizedBilinearOp_satisfiesInfSupWith V β hhL hsmall)
    (stabilizedBilinearOp_isAdjointNondegenerate V β hhL hsmall) ℓ

end TrialSpaceHilbert

/-- Degree-2 B-spline bubble $\varphi(x_0, x_1) = x_0(1 - x_0) x_1(1 - x_1)$ on $[0, 1]^2$. -/
def bubbleFunc (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * (1 - x 0) * x 1 * (1 - x 1)

/-- Definitional expansion of `bubbleFunc`. -/
theorem bubbleFunc_def (x : EuclideanSpace ℝ (Fin 2)) :
    bubbleFunc x = x 0 * (1 - x 0) * x 1 * (1 - x 1) := rfl

private lemma bubbleFunc_contDiff : ContDiff ℝ 2 bubbleFunc := by
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((h0.mul (contDiff_const.sub h0)).mul h1).mul (contDiff_const.sub h1)

private lemma bubbleFunc_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (box2DClosed 1)) : bubbleFunc x = 0 := by
  rw [mem_frontier_box2DClosed_iff] at hx
  rcases hx with ⟨_, h | h | h | h⟩ <;> simp [bubbleFunc_def, h]

private lemma bubbleFunc_grad_laplacian :
    boxGradNormSq 1 bubbleFunc = 1 / 45 ∧ boxL2NormSq 1 (Δ bubbleFunc) = 22 / 45 := by
  let p : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hp_cd : ContDiff ℝ 2 p := contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hp1 : ∀ t, deriv p t = 1 - 2 * t := fun t ↦
    ((hasDerivAt_id' t).fun_mul
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))).congr_deriv (by ring) |>.deriv
  have hp2 : ∀ t, deriv (deriv p) t = -2 := fun t ↦ by
    rw [show deriv p = fun s ↦ 1 - 2 * s from funext hp1]
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv (by norm_num) |>.deriv
  have hb_sep : bubbleFunc = fun y : EuclideanSpace ℝ (Fin 2) ↦ p (y 0) * p (y 1) := by
    ext y; simp [bubbleFunc_def, p]; ring
  have hint_p2 : ∫ t in (0 : ℝ)..1, p t ^ 2 = 1 / 30 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((hasDerivAt_pow 3 t).div_const 3).fun_sub
        ((hasDerivAt_pow 4 t).div_const 2)).fun_add
        ((hasDerivAt_pow 5 t).div_const 5) |>.congr_deriv (by dsimp [p]; ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hint_dp2 : ∫ t in (0 : ℝ)..1, (1 - 2 * t) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul 2)).fun_add
        (((hasDerivAt_pow 3 t).const_mul 4).div_const 3) |>.congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hint_p_ddp : ∫ t in (0 : ℝ)..1, p t * (-2) = -1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hasDerivAt_pow 2 t).neg).fun_add
        (((hasDerivAt_pow 3 t).const_mul 2).div_const 3) |>.congr_deriv (by dsimp [p]; ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hint_one : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
    rw [intervalIntegral.integral_const]; norm_num
  have hsep_int : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
      ∫ x in box2DClosed 1, f (x 0) * g (x 1) =
        (∫ x₀ in (0 : ℝ)..1, f x₀) * (∫ x₁ in (0 : ℝ)..1, g x₁) := by
    intro f g hf hg
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0) * g (x 1)) :=
      (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).mul
        (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
    rw [setIntegral_box2DClosed_eq_iterated zero_le_one hc.continuousOn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hpd0 : ∀ x, PDE.partialDeriv 0 bubbleFunc x = (1 - 2 * x 0) * p (x 1) := fun x ↦ by
    rw [hb_sep, (partialDeriv_prod_separable (hp_cd.differentiable (by norm_num))
      (hp_cd.differentiable (by norm_num)) x).1, hp1]
  have hpd1 : ∀ x, PDE.partialDeriv 1 bubbleFunc x = p (x 0) * (1 - 2 * x 1) := fun x ↦ by
    rw [hb_sep, (partialDeriv_prod_separable (hp_cd.differentiable (by norm_num))
      (hp_cd.differentiable (by norm_num)) x).2, hp1]
  have hlap : ∀ x, Δ bubbleFunc x = (-2) * p (x 1) + p (x 0) * (-2) := fun x ↦ by
    rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt bubbleFunc_contDiff.contDiffAt,
      Fin.sum_univ_two,
      show PDE.partialDeriv 0 bubbleFunc = fun y ↦ deriv p (y 0) * p (y 1) from
        funext fun y ↦ by rw [hpd0, hp1],
      show PDE.partialDeriv 1 bubbleFunc = fun y ↦ p (y 0) * deriv p (y 1) from
        funext fun y ↦ by rw [hpd1, hp1],
      (partialDeriv_prod_separable hp_cd.differentiable_deriv_two
        (hp_cd.differentiable (by norm_num)) x).1,
      (partialDeriv_prod_separable (hp_cd.differentiable (by norm_num))
        hp_cd.differentiable_deriv_two x).2, hp2, hp2]
  refine ⟨?_, ?_⟩
  · rw [boxGradNormSq_def, boxGradInner_def]
    have hpt : ∀ x, inner ℝ (PDE.spatialGrad bubbleFunc x)
        (PDE.spatialGrad bubbleFunc x) =
        (1 - 2 * x 0) ^ 2 * p (x 1) ^ 2 + p (x 0) ^ 2 * (1 - 2 * x 1) ^ 2 := by
      intro x; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, PDE.spatialGrad_apply, hpd0, hpd1]; ring
    simp_rw [hpt]
    rw [integral_box_add
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - 2 * x 0) ^ 2 * p (x 1) ^ 2)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ p (x 0) ^ 2 * (1 - 2 * x 1) ^ 2)
        (by fun_prop) (by fun_prop),
      hsep_int (fun t ↦ (1 - 2 * t) ^ 2) (fun s ↦ p s ^ 2) (by fun_prop) (by fun_prop),
      hsep_int (fun t ↦ p t ^ 2) (fun s ↦ (1 - 2 * s) ^ 2) (by fun_prop) (by fun_prop),
      hint_dp2, hint_p2]; norm_num
  · rw [boxL2NormSq_def, boxL2Inner_def]
    have h1_int : ∫ x in box2DClosed 1, p (x 1) ^ 2 =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) * ∫ x₁ in (0 : ℝ)..1, p x₁ ^ 2 := by
      simpa using hsep_int (fun _ ↦ (1 : ℝ)) (fun s ↦ p s ^ 2) (by fun_prop) (by fun_prop)
    have h0_int : ∫ x in box2DClosed 1, p (x 0) ^ 2 =
        (∫ x₀ in (0 : ℝ)..1, p x₀ ^ 2) * ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      simpa using hsep_int (fun t ↦ p t ^ 2) (fun _ ↦ (1 : ℝ)) (by fun_prop) (by fun_prop)
    have hpt : ∀ x, Δ bubbleFunc x * Δ bubbleFunc x =
        ((-2 : ℝ) ^ 2 * p (x 1) ^ 2 + 2 * ((p (x 0) * (-2)) * (p (x 1) * (-2)))) +
          p (x 0) ^ 2 * (-2 : ℝ) ^ 2 := fun x ↦ by rw [hlap]; ring
    simp_rw [hpt]
    rw [integral_box_add
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (-2 : ℝ) ^ 2 * p (x 1) ^ 2 + 2 * ((p (x 0) * (-2)) * (p (x 1) * (-2))))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ p (x 0) ^ 2 * (-2 : ℝ) ^ 2)
        (by fun_prop) (by fun_prop),
      integral_box_add
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) ^ 2 * p (x 1) ^ 2)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * ((p (x 0) * (-2)) * (p (x 1) * (-2))))
        (by fun_prop) (by fun_prop),
      integral_const_mul, integral_const_mul, integral_mul_const,
      h1_int, hsep_int (fun t ↦ p t * (-2)) (fun s ↦ p s * (-2)) (by fun_prop) (by fun_prop),
      h0_int, hint_one, hint_p2, hint_p_ddp]; norm_num

/-- Non-trivial one-dimensional discrete trial space `Submodule.span ℝ {bubbleFunc}` on `[0, 1]^2`
with inverse inequality constant `C = 5` (`C ^ 2 = 25 > 22 = ‖Δ φ‖_{L²}^2 / ‖∇ φ‖_{L²}^2`). -/
def bubbleTrialSpace : DiscreteTrialSpace 1 where
  carrier := Submodule.span ℝ ({bubbleFunc} : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
  finiteDimensional := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton bubbleFunc)
  contDiff_two u hu := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    exact bubbleFunc_contDiff.const_smul c
  zero_on_frontier u hu x hx := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    simp [bubbleFunc_zero_on_frontier hx]
  eq_zero_of_eq_zero_on_box u hu hbox := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    let xMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hval := hbox xMid (by rw [mem_box2DClosed_iff]; norm_num [xMid])
    have hbMid : bubbleFunc xMid = 1 / 16 := by simp [bubbleFunc_def, xMid]; norm_num
    simp only [Pi.smul_apply, smul_eq_mul, hbMid] at hval
    have hc0 : c = 0 := by linarith
    simp [hc0]
  invConst := 5
  invConst_pos := by norm_num
  inverse_ineq {h} hh hh1 u hu := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    obtain ⟨hgrad, hlap⟩ := bubbleFunc_grad_laplacian
    have hlap_smul : boxL2NormSq 1 (Δ (c • bubbleFunc)) = c ^ 2 * boxL2NormSq 1 (Δ bubbleFunc) := by
      simp only [boxL2NormSq_def, boxL2Inner_def, laplacian_smul_apply c bubbleFunc_contDiff,
        ← integral_const_mul]; congr 1; ext x; ring
    have hgrad_smul : boxGradNormSq 1 (c • bubbleFunc) = c ^ 2 * boxGradNormSq 1 bubbleFunc := by
      simp only [boxGradNormSq_def, boxGradInner_def, ← integral_const_mul]
      congr 1; ext x
      rw [spatialGrad_smul_apply c (bubbleFunc_contDiff.of_le one_le_two), real_inner_smul_left,
        real_inner_smul_right]; ring
    have h1_le : (1 : ℝ) ≤ (1 / h) ^ 2 := by
      have h1h : 1 ≤ 1 / h := (le_div_iff₀ hh).mpr (by linarith); nlinarith
    rw [hlap_smul, hgrad_smul, hlap, hgrad, show (5 / h) ^ 2 = 25 * (1 / h) ^ 2 by ring]
    nlinarith [sq_nonneg c]

/-- **Joint consistency and non-vacuity witness** on `bubbleTrialSpace` (`L = 1`, `C = 5`,
$\varepsilon = 1 / 1000$, $h = 1 / 10$, $\beta = (1, 0)$): all stability hypotheses hold
simultaneously on a nontrivial trial space and yield a unique discrete solution for $f \equiv 1$. -/
theorem bubbleTrialSpace_wellPosed_witness :
    let ε : ℝ := 1 / 1000
    let h : ℝ := 1 / 10
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let φ : TrialElem bubbleTrialSpace ε h β :=
      ⟨bubbleFunc, Submodule.subset_span (Set.mem_singleton bubbleFunc)⟩
    φ ≠ 0 ∧
      ε ≤ (1 / 2) * h / bubbleTrialSpace.invConst ^ 2 ∧
      ∃! u : TrialElem bubbleTrialSpace ε h β, ∀ v : TrialElem bubbleTrialSpace ε h β,
        stabilizedForm ε β 1 h u.val v.val = boxL2Inner 1 (fun _ ↦ 1) v.val := by
  intro ε h β φ
  have : Fact (0 < ε) := ⟨by norm_num⟩
  have : Fact (0 < h) := ⟨by norm_num⟩
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun (congrArg TrialElem.val h0) (WithLp.toLp 2 ![1 / 2, 1 / 2])
    simp [φ, bubbleFunc_def] at hval; norm_num at hval
  · dsimp [ε, h, bubbleTrialSpace]; norm_num
  · exact existsUnique_stabilizedForm_eq_boxL2Inner bubbleTrialSpace β
      (by norm_num) (by dsimp [ε, h, bubbleTrialSpace]; norm_num)
      (integrableOn_box continuous_const)

end WellPosednessAndNonVacuity

end Papers.arxiv_2411_15565

end
