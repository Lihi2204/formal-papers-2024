/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Franco Vivaldi, "Bezier
   curves and the Takagi function", arXiv:2401.16178, https://arxiv.org/abs/2401.16178, DOI:
   https://doi.org/10.1016/j.bulsci.2024.103543. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Connectedness
public import Papers.arxiv_2401_16178.BezierAttractor
public import Papers.arxiv_2401_16178.DeCasteljau
public import Papers.arxiv_2401_16178.TakagiFunction

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff Convergence of Scaled Complex Bézier Attractors to the Takagi Curve

This module formalizes the attractor geometry, anisotropic scaling limit, finite orbit
approximants, and higher-degree first-component generalization for the complex de Casteljau
iterated function system at parameter $t = \frac{1}{2} + i\beta$, in Lean with standard axioms:
1. **Two-point complex Bézier IFS attractor $\mathcal{A}(\beta)$**: hyperbolicity, compactness,
   and connectedness for $|\beta| < \sqrt{3}/2$ via branch fixed points $0$ and $1$ and Hata's
   overlap criterion.
2. **Anisotropic scaling $\mathrm{g}(z, \beta)$ and $\mathcal{A}^*(\beta)$**: vertical dilation
   by $(2\beta)^{-1}$ preserving compactness and connectedness.
3. **Attractor coding decomposition**: $\mathcal{A}(\beta) = \bigcup_{d \in \Omega} Z^{(d)}(\beta)
   = \bigcup_{\alpha \in [0, 1]} Z^{(\pi^{-1}(\alpha))}(\beta)$ for $|\beta| < 1/2$.
4. **Hausdorff convergence to the Takagi curve**: explicit uniform bound
   $d_{\mathrm{H}}(\mathcal{A}^*(\beta), \mathcal{T}) \le 16\beta^2 / (1 - 4\beta^2)$ (and
   $\le 4|\beta| / (1 - 4\beta^2)$ for $|\beta| \le 1/4$) yielding
   $\lim_{\beta \to 0} d_{\mathrm{H}}(\mathcal{A}^*(\beta), \mathcal{T}) = 0$.
5. **Finite approximants and reverse orbits**: nested inclusions
   $\overleftarrow{\Gamma}_n^{(d)}(\beta) \subseteq \Gamma_n(\beta) \subseteq \mathcal{A}(\beta)$,
   density $\overline{\bigcup_n \Gamma_n(\beta)} = \mathcal{A}(\beta)$, and $O(\beta^2)$
   dyadic Takagi approximation.
6. **Higher-degree first-component generalization ($m \ge 1$)**: lower-triangular Pascal-conjugate
   orbit vectors, conjugacy $Z_{n,1}^{(d)}(\beta) = m Z_n^{(d)}(\beta)$, tangent vector field
   $\mathbf{v}_m(x) = 2 m i\,\mathrm{T}(x / m)$, the first-component IFS attractor
   $\mathcal{A}_m(\beta)$ (bridged both to $\{m z : z \in \mathcal{A}(\beta)\}$ and to the
   first-coordinate projection of the $m$-dimensional attractor $\mathcal{\bar{A}}(\beta)$), and
   scaled Hausdorff convergence to $\mathcal{T}$.

## Main declarations
* `Papers.arxiv_2401_16178.twoPointBezierIFS`,
  `Papers.arxiv_2401_16178.bezierContractionRatio`,
  `Papers.arxiv_2401_16178.isHyperbolicIFS_twoPointBezierIFS`,
  `Papers.arxiv_2401_16178.twoPointBezierAttractor`,
  `Papers.arxiv_2401_16178.isConnected_twoPointBezierAttractor`.
* `Papers.arxiv_2401_16178.anisotropicScale`,
  `Papers.arxiv_2401_16178.scaledBezierAttractor`,
  `Papers.arxiv_2401_16178.twoPointBezierAttractor_eq_range_limitOrbit`,
  `Papers.arxiv_2401_16178.twoPointBezierAttractor_eq_image_limitOrbit_binDigits`.
* `Papers.arxiv_2401_16178.dist_anisotropicScale_limitOrbit_takagiCurve_le`,
  `Papers.arxiv_2401_16178.hausdorffDist_scaledBezierAttractor_takagiCurve_le`,
  `Papers.arxiv_2401_16178.tendsto_hausdorffDist_scaledBezierAttractor_takagiCurve`.
* `Papers.arxiv_2401_16178.revOrbitPolyBeta`, `Papers.arxiv_2401_16178.orbitApproxSet`,
  `Papers.arxiv_2401_16178.revOrbitPrefixSet`,
  `Papers.arxiv_2401_16178.revOrbitPrefixSet_subset_orbitApproxSet`,
  `Papers.arxiv_2401_16178.closure_iUnion_orbitApproxSet_eq`,
  `Papers.arxiv_2401_16178.norm_anisotropicScale_orbitPolyBeta_sub_le`.
* `Papers.arxiv_2401_16178.degMBezierHomogMat`,
  `Papers.arxiv_2401_16178.degMIteratedHomogMat`,
  `Papers.arxiv_2401_16178.degMOrbitVector`, `Papers.arxiv_2401_16178.degMFirstMap`,
  `Papers.arxiv_2401_16178.degMOrbitVector_one_eq_mul_orbitPolyBeta`,
  `Papers.arxiv_2401_16178.degMBezierVectorField`,
  `Papers.arxiv_2401_16178.degMBezierVectorField_eq`,
  `Papers.arxiv_2401_16178.genAnisotropicScale`,
  `Papers.arxiv_2401_16178.isHyperbolicIFS_degMFirstMap`,
  `Papers.arxiv_2401_16178.degMFirstAttractor`,
  `Papers.arxiv_2401_16178.degMFirstAttractor_eq_mul_image`,
  `Papers.arxiv_2401_16178.degMFirstAttractor_eq_fst_proj_bezierTypeIVPiAttractor`,
  `Papers.arxiv_2401_16178.image_genAnisotropicScale_degMFirstAttractor_eq`,
  `Papers.arxiv_2401_16178.tendsto_hausdorffDist_degMFirstAttractor_takagiCurve`.

## Source correspondence
Section 4 (Theorem 4.1 to end of paper) of Lenka Ptáčková and Franco Vivaldi,
*Bézier curves and the Takagi function* (`arXiv:2401.16178v2`):
* Two-point attractor & scaling:
  `Papers.arxiv_2401_16178.twoPointBezierIFS`,
  `Papers.arxiv_2401_16178.twoPointBezierAttractor`,
  `Papers.arxiv_2401_16178.isConnected_twoPointBezierAttractor`,
  `Papers.arxiv_2401_16178.anisotropicScale`,
  `Papers.arxiv_2401_16178.scaledBezierAttractor`.
* Attractor decomposition & Theorem 4.1 Proof 1:
  `Papers.arxiv_2401_16178.twoPointBezierAttractor_eq_range_limitOrbit`,
  `Papers.arxiv_2401_16178.twoPointBezierAttractor_eq_image_limitOrbit_binDigits`,
  `Papers.arxiv_2401_16178.dist_anisotropicScale_limitOrbit_takagiCurve_le`,
  `Papers.arxiv_2401_16178.hausdorffDist_scaledBezierAttractor_takagiCurve_le`,
  `Papers.arxiv_2401_16178.tendsto_hausdorffDist_scaledBezierAttractor_takagiCurve`.
* Theorem 4.1 Proof 2:
  `Papers.arxiv_2401_16178.revOrbitPolyBeta`, `Papers.arxiv_2401_16178.orbitApproxSet`,
  `Papers.arxiv_2401_16178.revOrbitPrefixSet`,
  `Papers.arxiv_2401_16178.revOrbitPrefixSet_subset_orbitApproxSet`,
  `Papers.arxiv_2401_16178.orbitApproxSet_subset_twoPointBezierAttractor`,
  `Papers.arxiv_2401_16178.closure_iUnion_orbitApproxSet_eq`,
  `Papers.arxiv_2401_16178.norm_anisotropicScale_orbitPolyBeta_sub_le`.
* Degree-$m$ generalization:
  `Papers.arxiv_2401_16178.degMOrbitVector`,
  `Papers.arxiv_2401_16178.degMOrbitVector_zero`,
  `Papers.arxiv_2401_16178.degMOrbitVector_one_eq_iteratedDegMMap`,
  `Papers.arxiv_2401_16178.degMOrbitVector_one_eq_mul_orbitPolyBeta`,
  `Papers.arxiv_2401_16178.degMBezierVectorField_eq`,
  `Papers.arxiv_2401_16178.genAnisotropicScale`,
  `Papers.arxiv_2401_16178.isHyperbolicIFS_degMFirstMap`,
  `Papers.arxiv_2401_16178.degMFirstAttractor`,
  `Papers.arxiv_2401_16178.degMFirstAttractor_eq_mul_image`,
  `Papers.arxiv_2401_16178.degMFirstAttractor_eq_fst_proj_bezierTypeIVPiAttractor`,
  `Papers.arxiv_2401_16178.image_genAnisotropicScale_degMFirstAttractor_eq`,
  `Papers.arxiv_2401_16178.tendsto_hausdorffDist_degMFirstAttractor_takagiCurve`.
-/

public section

namespace Papers.arxiv_2401_16178

open Filter Metric Set TopologicalSpace
open scoped BigOperators Matrix NNReal Topology

private lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 :=
  (show (b : ℕ) = 0 ∨ (b : ℕ) = 1 by have := b.isLt; omega).imp Fin.ext Fin.ext

/-- Implication $|\beta| < 1 / 2 \implies |\beta| < \sqrt{3} / 2$. -/
theorem abs_lt_sqrt_three_div_two_of_abs_lt_half {β : ℝ} (hβ : |β| < 1 / 2) :
    |β| < Real.sqrt 3 / 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-! ### Two-Point Complex Bézier IFS Attractor $\mathcal{A}(\beta)$ -/

/-- Two-point complex de Casteljau IFS $\{f^{(0)}, f^{(1)}\}$ at $t = \frac{1}{2} + i\beta$. -/
noncomputable def twoPointBezierIFS (β : ℝ) : Fin 2 → ℂ → ℂ :=
  linearBezierMap (halfPlusIBeta β)
theorem twoPointBezierIFS_def (β : ℝ) :
    twoPointBezierIFS β = linearBezierMap (halfPlusIBeta β) := by unfold twoPointBezierIFS; rfl
@[simp] theorem twoPointBezierIFS_apply (β : ℝ) (i : Fin 2) (z : ℂ) :
    twoPointBezierIFS β i z = linearBezierMap (halfPlusIBeta β) i z := by
  unfold twoPointBezierIFS; rfl
/-- Branch $0$ of `twoPointBezierIFS` is $z \mapsto (\frac{1}{2} + i\beta) z$. -/
theorem twoPointBezierIFS_zero (β : ℝ) (z : ℂ) :
    twoPointBezierIFS β 0 z = halfPlusIBeta β * z := by unfold twoPointBezierIFS; simp
/-- Branch $1$ of `twoPointBezierIFS` is
$z \mapsto (1 - (\frac{1}{2} + i\beta)) z + (\frac{1}{2} + i\beta)$. -/
theorem twoPointBezierIFS_one (β : ℝ) (z : ℂ) :
    twoPointBezierIFS β 1 z = (1 - halfPlusIBeta β) * z + halfPlusIBeta β := by
  unfold twoPointBezierIFS; simp
/-- Common similarity contraction ratio $\sqrt{1/4 + \beta^2}$ of `twoPointBezierIFS β`. -/
noncomputable def bezierContractionRatio (β : ℝ) : ℝ := Real.sqrt (1 / 4 + β ^ 2)
theorem bezierContractionRatio_def (β : ℝ) :
    bezierContractionRatio β = Real.sqrt (1 / 4 + β ^ 2) := by unfold bezierContractionRatio; rfl
/-- Positivity of `bezierContractionRatio β` for every $\beta \in \mathbb{R}$. -/
theorem bezierContractionRatio_pos (β : ℝ) : 0 < bezierContractionRatio β := by
  rw [bezierContractionRatio_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg β))
/-- For $|\beta| < \sqrt{3}/2$, the similarity contraction ratio is strictly less than $1$. -/
theorem bezierContractionRatio_lt_one {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    bezierContractionRatio β < 1 := by
  rw [bezierContractionRatio_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hlt := sq_lt_sq.mpr (by simpa [abs_of_pos hpos] using hβ : |β| < |Real.sqrt 3 / 2|)
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hlt; linarith
/-- Norm identity $\|1/2 + i\beta\| = \sqrt{1/4 + \beta^2}$. -/
theorem norm_halfPlusIBeta (β : ℝ) : ‖halfPlusIBeta β‖ = bezierContractionRatio β := by
  have hsq : ‖halfPlusIBeta β‖ ^ 2 = 1 / 4 + β ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, halfPlusIBeta_def,
      show ((1 / 2 : ℂ) + Complex.I * (β : ℂ)) = ((1 / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I by
        push_cast; ring, Complex.normSq_add_mul_I]; ring
  rw [bezierContractionRatio_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- Norm identity $\|1 - (1/2 + i\beta)\| = \sqrt{1/4 + \beta^2}$. -/
theorem norm_one_sub_halfPlusIBeta (β : ℝ) :
    ‖1 - halfPlusIBeta β‖ = bezierContractionRatio β := by
  have hsq : ‖1 - halfPlusIBeta β‖ ^ 2 = 1 / 4 + β ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, halfPlusIBeta_def,
      show (1 - ((1 / 2 : ℂ) + Complex.I * (β : ℂ))) =
        ((1 / 2 : ℝ) : ℂ) + ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]; ring
  rw [bezierContractionRatio_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- Both branches of `twoPointBezierIFS β` are contracting similarities on $\mathbb{C}$ with ratio
$\sqrt{1/4 + \beta^2}$ whenever $|\beta| < \sqrt{3}/2$. -/
theorem isContractingSimilarity_twoPointBezierIFS {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    (i : Fin 2) :
    Dynamics.IsContractingSimilarity (bezierContractionRatio β) (twoPointBezierIFS β i) := by
  refine ⟨bezierContractionRatio_pos β, bezierContractionRatio_lt_one hβ, fun x y ↦ ?_⟩
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp only [twoPointBezierIFS_zero, dist_eq_norm, ← mul_sub, norm_mul, norm_halfPlusIBeta]
  · simp only [twoPointBezierIFS_one, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub,
      norm_mul, norm_one_sub_halfPlusIBeta]
/-- For $|\beta| < \sqrt{3}/2$, `twoPointBezierIFS β` is a hyperbolic IFS on $\mathbb{C}$. -/
theorem isHyperbolicIFS_twoPointBezierIFS {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    Dynamics.IsHyperbolicIFS (twoPointBezierIFS β) :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity
    (isContractingSimilarity_twoPointBezierIFS hβ)
/-- Unique nonempty compact attractor $\mathcal{A}(\beta) \subseteq \mathbb{C}$ of the two-point
complex de Casteljau IFS at $t = \frac{1}{2} + i\beta$ for $|\beta| < \sqrt{3}/2$. -/
noncomputable def twoPointBezierAttractor (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) : Set ℂ :=
  ((isHyperbolicIFS_twoPointBezierIFS hβ).attractor : Set ℂ)
theorem twoPointBezierAttractor_def (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) :
    twoPointBezierAttractor β hβ =
      ((isHyperbolicIFS_twoPointBezierIFS hβ).attractor : Set ℂ) := by
  unfold twoPointBezierAttractor; rfl
/-- Compactness of $\mathcal{A}(\beta)$ in $\mathbb{C}$. -/
theorem isCompact_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsCompact (twoPointBezierAttractor β hβ) :=
  ((isHyperbolicIFS_twoPointBezierIFS hβ).attractor).isCompact
/-- Closedness of $\mathcal{A}(\beta)$ in $\mathbb{C}$. -/
theorem isClosed_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsClosed (twoPointBezierAttractor β hβ) := (isCompact_twoPointBezierAttractor hβ).isClosed
/-- Nonemptiness of $\mathcal{A}(\beta)$. -/
theorem twoPointBezierAttractor_nonempty {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    (twoPointBezierAttractor β hβ).Nonempty :=
  ((isHyperbolicIFS_twoPointBezierIFS hβ).attractor).nonempty
/-- Self-similarity $\mathcal{A}(\beta) = f^{(0)}(\mathcal{A}(\beta)) \cup
f^{(1)}(\mathcal{A}(\beta))$. -/
theorem iUnion_image_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    (⋃ i : Fin 2, twoPointBezierIFS β i '' twoPointBezierAttractor β hβ) =
      twoPointBezierAttractor β hβ :=
  Dynamics.iUnion_image_attractor (isHyperbolicIFS_twoPointBezierIFS hβ)
/-- Forward branch invariance $f^{(i)}(\mathcal{A}(\beta)) \subseteq \mathcal{A}(\beta)$. -/
theorem image_twoPointBezierAttractor_subset {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) (i : Fin 2) :
    twoPointBezierIFS β i '' twoPointBezierAttractor β hβ ⊆ twoPointBezierAttractor β hβ :=
  Dynamics.image_attractor_subset (isHyperbolicIFS_twoPointBezierIFS hβ) i
/-- The control point $0$ belongs to $\mathcal{A}(\beta)$ as the fixed point of $f^{(0)}$. -/
theorem zero_mem_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    (0 : ℂ) ∈ twoPointBezierAttractor β hβ :=
  (isHyperbolicIFS_twoPointBezierIFS hβ).fixedPoint_mem_attractor (i := 0)
    (by rw [twoPointBezierIFS_zero, mul_zero])
/-- The control point $1$ belongs to $\mathcal{A}(\beta)$ as the fixed point of $f^{(1)}$. -/
theorem one_mem_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    (1 : ℂ) ∈ twoPointBezierAttractor β hβ :=
  (isHyperbolicIFS_twoPointBezierIFS hβ).fixedPoint_mem_attractor (i := 1)
    (by rw [twoPointBezierIFS_one]; ring)
/-- Connectedness of $\mathcal{A}(\beta)$ for $|\beta| < \sqrt{3}/2$, since $f^{(0)}(0) = 0$,
$f^{(1)}(1) = 1$, and $f^{(0)}(1) = t = f^{(1)}(0)$. -/
theorem isConnected_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsConnected (twoPointBezierAttractor β hβ) :=
  (isHyperbolicIFS_twoPointBezierIFS hβ).isConnected_attractor_fin_two_of_fixedPoints
    (z₀ := 0) (z₁ := 1) (by rw [twoPointBezierIFS_zero, mul_zero])
    (by rw [twoPointBezierIFS_one]; ring)
    (by rw [twoPointBezierIFS_zero, twoPointBezierIFS_one]; ring)

/-! ### Anisotropic Scaling $\mathrm{g}(z, \beta)$ and Scaled Attractor $\mathcal{A}^*(\beta)$ -/

/-- Anisotropic vertical scaling map $\mathrm{g}(z, \beta) = \mathrm{Re}(z) +
\beta i\,\mathrm{Im}(z)$. -/
def anisotropicScale (z : ℂ) (β : ℝ) : ℂ :=
  (z.re : ℂ) + (β : ℂ) * Complex.I * (z.im : ℂ)
theorem anisotropicScale_def (z : ℂ) (β : ℝ) :
    anisotropicScale z β = (z.re : ℂ) + (β : ℂ) * Complex.I * (z.im : ℂ) := by
  unfold anisotropicScale; rfl
@[simp] theorem anisotropicScale_re (z : ℂ) (β : ℝ) : (anisotropicScale z β).re = z.re := by
  simp [anisotropicScale_def]
@[simp] theorem anisotropicScale_im (z : ℂ) (β : ℝ) : (anisotropicScale z β).im = β * z.im := by
  simp [anisotropicScale_def]
/-- Explicit form $\mathrm{g}(z, (2\beta)^{-1}) = \mathrm{Re}(z) + i\,\mathrm{Im}(z)/(2\beta)$. -/
theorem anisotropicScale_inv_two_mul (z : ℂ) (β : ℝ) :
    anisotropicScale z ((2 * β)⁻¹) = (z.re : ℂ) + Complex.I * ((z.im / (2 * β) : ℝ) : ℂ) := by
  rw [anisotropicScale_def, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]; ring
/-- Continuity of $z \mapsto \mathrm{g}(z, \beta)$ on $\mathbb{C}$. -/
theorem continuous_anisotropicScale (β : ℝ) :
    Continuous (fun z : ℂ ↦ anisotropicScale z β) := by
  rw [funext fun z ↦ anisotropicScale_def z β]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im))
/-- Scaled attractor $\mathcal{A}^*(\beta) = \mathrm{g}(\mathcal{A}(\beta), (2\beta)^{-1})$. -/
noncomputable def scaledBezierAttractor (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) : Set ℂ :=
  (fun z ↦ anisotropicScale z ((2 * β)⁻¹)) '' twoPointBezierAttractor β hβ
theorem scaledBezierAttractor_def (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) :
    scaledBezierAttractor β hβ =
      (fun z ↦ anisotropicScale z ((2 * β)⁻¹)) '' twoPointBezierAttractor β hβ := by
  unfold scaledBezierAttractor; rfl
@[simp] theorem mem_scaledBezierAttractor_iff {β : ℝ} {hβ : |β| < Real.sqrt 3 / 2} {w : ℂ} :
    w ∈ scaledBezierAttractor β hβ ↔
      ∃ z ∈ twoPointBezierAttractor β hβ, anisotropicScale z ((2 * β)⁻¹) = w := by
  rw [scaledBezierAttractor_def]; rfl
/-- Compactness of $\mathcal{A}^*(\beta)$ in $\mathbb{C}$. -/
theorem isCompact_scaledBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsCompact (scaledBezierAttractor β hβ) :=
  (isCompact_twoPointBezierAttractor hβ).image (continuous_anisotropicScale _)
/-- Connectedness of $\mathcal{A}^*(\beta)$ in $\mathbb{C}$. -/
theorem isConnected_scaledBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsConnected (scaledBezierAttractor β hβ) :=
  (isConnected_twoPointBezierAttractor hβ).image _ (continuous_anisotropicScale _).continuousOn

/-! ### Attractor Coding Decomposition -/

/-- Invariance of $\mathcal{A}(\beta)$ under $n$-fold compositions $f_n^{(d)}$. -/
theorem iteratedBezierMap_mem_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    (d : BinSeq) (n : ℕ) {z : ℂ} (hz : z ∈ twoPointBezierAttractor β hβ) :
    iteratedBezierMap (halfPlusIBeta β) d n z ∈ twoPointBezierAttractor β hβ := by
  induction n generalizing z with
  | zero => simpa using hz
  | succ n ih =>
    rw [iteratedBezierMap_succ]
    exact ih (image_twoPointBezierAttractor_subset hβ (d n) (mem_image_of_mem _ hz))
/-- Every finite orbit point $Z_n^{(d)}(\beta) = f_n^{(d)}(0)$ belongs to $\mathcal{A}(\beta)$. -/
theorem orbitPolyBeta_mem_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    (d : BinSeq) (n : ℕ) :
    orbitPolyBeta d n β ∈ twoPointBezierAttractor β hβ := by
  rw [orbitPolyBeta_def, bezierOrbitAt_def]
  exact iteratedBezierMap_mem_twoPointBezierAttractor hβ d n (zero_mem_twoPointBezierAttractor hβ)
/-- Every limiting orbit point $Z^{(d)}(\beta)$ belongs to $\mathcal{A}(\beta)$ when
$|\beta| < 1 / 2$. -/
theorem limitOrbit_mem_twoPointBezierAttractor {β : ℝ} (hβ : |β| < 1 / 2) (d : BinSeq) :
    limitOrbit d β ∈
      twoPointBezierAttractor β (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ) :=
  (isClosed_twoPointBezierAttractor _).mem_of_tendsto (tendsto_orbitPolyBeta hβ d)
    (Eventually.of_forall fun n ↦ orbitPolyBeta_mem_twoPointBezierAttractor _ d n)

private lemma exists_binSeq_tendsto_orbitPolyBeta {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    {z : ℂ} (hz : z ∈ twoPointBezierAttractor β hβ) :
    ∃ d : BinSeq, Tendsto (fun n ↦ orbitPolyBeta d n β) atTop (nhds z) := by
  let A : Set ℂ := twoPointBezierAttractor β hβ
  have hstep_ex : ∀ x : A, ∃ p : A × Fin 2, twoPointBezierIFS β p.2 p.1.1 = x.1 := fun x ↦ by
    have hx' : x.1 ∈ ⋃ i : Fin 2, twoPointBezierIFS β i '' A := by
      rw [iUnion_image_twoPointBezierAttractor hβ]; exact x.2
    rcases mem_iUnion.mp hx' with ⟨i, y, hyA, hyx⟩; exact ⟨⟨⟨y, hyA⟩, i⟩, hyx⟩
  choose step hstep using hstep_ex
  let state : ℕ → A := Nat.rec ⟨z, hz⟩ fun _ s ↦ (step s).1
  let d : BinSeq := fun n ↦ (step (state n)).2
  have hiter : ∀ n : ℕ, z = iteratedBezierMap (halfPlusIBeta β) d n (state n).1 := fun n ↦ by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      have hrel : twoPointBezierIFS β (d n) (state (n + 1)).1 = (state n).1 := hstep (state n)
      rw [iteratedBezierMap_succ, ← twoPointBezierIFS_apply, hrel, ih]
  obtain ⟨R, hR⟩ := (isCompact_twoPointBezierAttractor hβ).isBounded.exists_norm_le
  have hslope : ∀ n : ℕ, ‖bezierSlopeFactor (halfPlusIBeta β) d n‖ =
      (bezierContractionRatio β) ^ n := fun n ↦ by
    have hu : binOnesCount d n ≤ n := binOnesCount_le d n
    rw [bezierSlopeFactor_def, norm_mul, norm_pow, norm_pow, norm_one_sub_halfPlusIBeta,
      norm_halfPlusIBeta, ← pow_add, Nat.add_sub_of_le hu]
  have hdist : ∀ n : ℕ, dist (orbitPolyBeta d n β) z ≤ (bezierContractionRatio β) ^ n * R := by
    intro n; have heq := iteratedBezierMap_eq (halfPlusIBeta β) d n (state n).1
    rw [← hiter n, ← orbitPolyBeta_def] at heq
    rw [dist_comm, dist_eq_norm, heq, add_sub_cancel_right, norm_mul, hslope]
    exact mul_le_mul_of_nonneg_left (hR (state n).1 (state n).2)
      (pow_nonneg (bezierContractionRatio_pos β).le n)
  refine ⟨d, tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ ↦ dist_nonneg) hdist)⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (bezierContractionRatio_pos β).le
    (bezierContractionRatio_lt_one hβ)).mul_const R

/-- Symbolic representation $\mathcal{A}(\beta) = \bigcup_{d \in \Omega} Z^{(d)}(\beta)$ for
$|\beta| < 1 / 2$. -/
theorem twoPointBezierAttractor_eq_range_limitOrbit {β : ℝ} (hβ : |β| < 1 / 2) :
    twoPointBezierAttractor β (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ) =
      Set.range (fun d : BinSeq ↦ limitOrbit d β) := by
  ext z; refine ⟨fun hz ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ limitOrbit_mem_twoPointBezierAttractor hβ d⟩
  obtain ⟨d, hd⟩ := exists_binSeq_tendsto_orbitPolyBeta _ hz
  exact ⟨d, tendsto_nhds_unique (tendsto_orbitPolyBeta hβ d) hd⟩
/-- Unit-interval parametrization $\mathcal{A}(\beta) =
\{Z^{(\pi^{-1}(\alpha))}(\beta) : \alpha \in [0, 1]\}$ for $|\beta| < 1 / 2$. -/
theorem twoPointBezierAttractor_eq_image_limitOrbit_binDigits {β : ℝ} (hβ : |β| < 1 / 2) :
    twoPointBezierAttractor β (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ) =
      (fun α : ℝ ↦ limitOrbit (binDigits α) β) '' Icc (0 : ℝ) 1 := by
  rw [twoPointBezierAttractor_eq_range_limitOrbit hβ]; ext z
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨binVal d, binVal_mem_Icc d, hd ▸ limitOrbit_binDigits_binVal hβ d⟩,
    fun ⟨α, _, hα⟩ ↦ ⟨binDigits α, hα⟩⟩
/-- Unit-interval parametrization of the scaled attractor $\mathcal{A}^*(\beta)$ for
$|\beta| < 1 / 2$. -/
theorem scaledBezierAttractor_eq_image {β : ℝ} (hβ : |β| < 1 / 2) :
    scaledBezierAttractor β (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ) =
      (fun α : ℝ ↦ anisotropicScale (limitOrbit (binDigits α) β) ((2 * β)⁻¹)) '' Icc (0 : ℝ) 1 := by
  rw [scaledBezierAttractor_def, twoPointBezierAttractor_eq_image_limitOrbit_binDigits hβ,
    image_image]

/-! ### Theorem 4.1 — Proof 1: Uniform Power-Series Remainder Bound -/

private lemma norm_I_mul_ofReal_pow (β : ℝ) (k : ℕ) : ‖(Complex.I * (β : ℂ)) ^ k‖ = |β| ^ k := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma re_I_mul_ofReal_pow_odd (β : ℝ) (j : ℕ) :
    ((Complex.I * (β : ℂ)) ^ (2 * j + 1)).re = 0 := by
  have h : (Complex.I * (β : ℂ)) ^ (2 * j + 1) =
      (((-1 : ℝ) ^ j * β ^ (2 * j + 1) : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma im_I_mul_ofReal_pow_even (β : ℝ) (j : ℕ) :
    ((Complex.I * (β : ℂ)) ^ (2 * j)).im = 0 := by
  have h : (Complex.I * (β : ℂ)) ^ (2 * j) = (((-1 : ℝ) ^ j * β ^ (2 * j) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul, Complex.I_sq]; norm_cast
  rw [h, Complex.ofReal_im]

private lemma norm_anisotropicScale_tsum_sub_le {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, |c k| ≤ (2 : ℝ) ^ (k + 1)) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < 1 / 2) :
    ‖anisotropicScale (∑' k : ℕ, (c k : ℂ) * (Complex.I * (β : ℂ)) ^ k) ((2 * β)⁻¹) -
      ((c 0 : ℂ) + Complex.I * ((c 1 / 2 : ℝ) : ℂ))‖ ≤ 16 * β ^ 2 / (1 - 4 * β ^ 2) := by
  have h4β : 4 * β ^ 2 < 1 := by
    have hlt := sq_lt_sq.mpr (by simpa using hβ : |β| < |1 / 2|); linarith
  have hs0 : Summable fun k : ℕ ↦ (c k : ℂ) * (Complex.I * (β : ℂ)) ^ k := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg (by norm_num) (abs_nonneg _))
        (by linarith : 2 * |β| < 1)).mul_left 2)
      fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
    exact (mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (abs_nonneg _) _)).trans_eq
      (by rw [pow_succ', mul_pow]; ring)
  have hs1 := (summable_nat_add_iff 1).mpr hs0
  have hs2 := (summable_nat_add_iff 1).mpr hs1
  let tail : ℂ := ∑' m : ℕ, (c (m + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (m + 2)
  have hsplit : (∑' k : ℕ, (c k : ℂ) * (Complex.I * (β : ℂ)) ^ k) =
      (c 0 : ℂ) + Complex.I * (c 1 : ℂ) * (β : ℂ) + tail := by
    rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]; simp [tail, pow_one]; ring
  have hre : (anisotropicScale (∑' k : ℕ, (c k : ℂ) * (Complex.I * (β : ℂ)) ^ k) ((2 * β)⁻¹) -
      ((c 0 : ℂ) + Complex.I * ((c 1 / 2 : ℝ) : ℂ))).re = tail.re := by simp [hsplit]
  have him : (anisotropicScale (∑' k : ℕ, (c k : ℂ) * (Complex.I * (β : ℂ)) ^ k) ((2 * β)⁻¹) -
      ((c 0 : ℂ) + Complex.I * ((c 1 / 2 : ℝ) : ℂ))).im = (2 * β)⁻¹ * tail.im := by
    simp only [Complex.sub_im, anisotropicScale_im, hsplit, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_im, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re,
      mul_inv_rev]
    rw [show β⁻¹ * 2⁻¹ * (1 * c 1 * β + tail.im) - 1 * (c 1 / 2) =
      (β * β⁻¹) * (c 1 / 2) + β⁻¹ * 2⁻¹ * tail.im - (c 1 / 2) by ring,
      mul_inv_cancel₀ hβ0]; ring
  have hsum_eo : ∀ (f : ℕ → ℝ), Summable f →
      (∑' m : ℕ, f m) = (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) := fun f hf ↦
    (tsum_even_add_odd (hf.comp_injective fun _ _ h ↦ by omega)
      (hf.comp_injective fun _ _ h ↦ by omega)).symm
  have hre_bound : |tail.re| ≤ 8 * β ^ 2 / (1 - 4 * β ^ 2) := by
    have hsre : Summable fun m : ℕ ↦ ((c (m + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (m + 2)).re :=
      Complex.reCLM.summable hs2
    dsimp only [tail]; rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs2]
    simp only [Complex.reCLM_apply]; rw [hsum_eo _ hsre]
    have hodd0 : (∑' j : ℕ, ((c (2 * j + 1 + 2) : ℂ) *
        (Complex.I * (β : ℂ)) ^ (2 * j + 1 + 2)).re) = 0 := by
      simp only [show ∀ j, 2 * j + 1 + 2 = 2 * (j + 1) + 1 by intro; omega, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, re_I_mul_ofReal_pow_odd, mul_zero, tsum_zero]
    rw [hodd0, add_zero]
    have h4β_nonneg : 0 ≤ 4 * β ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hmaj : Summable fun j : ℕ ↦ (8 * β ^ 2) * (4 * β ^ 2) ^ j :=
      (summable_geometric_of_lt_one h4β_nonneg h4β).mul_left _
    have hse : Summable fun j : ℕ ↦
        ‖((c (2 * j + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (2 * j + 2)).re‖ :=
      (hsre.comp_injective fun _ _ h ↦ by omega).norm
    refine ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hse)).trans
      ((hse.tsum_le_tsum (fun j ↦ ?_) hmaj).trans_eq ?_)
    · rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
      refine (mul_le_mul_of_nonneg_right (hc (2 * j + 2))
        (pow_nonneg (abs_nonneg _) _)).trans_eq ?_
      rw [show 2 * j + 2 + 1 = 2 * j + 3 by omega, pow_add, pow_mul, pow_add, pow_mul, sq_abs]
      norm_num; ring
    · rw [tsum_mul_left, tsum_geometric_of_lt_one h4β_nonneg h4β, div_eq_mul_inv]
  have him_bound : |(2 * β)⁻¹ * tail.im| ≤ 8 * β ^ 2 / (1 - 4 * β ^ 2) := by
    have hsim : Summable fun m : ℕ ↦ ((c (m + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (m + 2)).im :=
      Complex.imCLM.summable hs2
    dsimp only [tail]; rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hs2]
    simp only [Complex.imCLM_apply]; rw [hsum_eo _ hsim]
    have heven0 : (∑' j : ℕ, ((c (2 * j + 2) : ℂ) *
        (Complex.I * (β : ℂ)) ^ (2 * j + 2)).im) = 0 := by
      simp only [show ∀ j, 2 * j + 2 = 2 * (j + 1) by intro; omega, Complex.mul_im,
        Complex.ofReal_im, zero_mul, add_zero, im_I_mul_ofReal_pow_even, mul_zero, tsum_zero]
    rw [heven0, zero_add]
    have h4β_nonneg : 0 ≤ 4 * β ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hmaj : Summable fun j : ℕ ↦ (16 * |β| ^ 3) * (4 * β ^ 2) ^ j :=
      (summable_geometric_of_lt_one h4β_nonneg h4β).mul_left _
    have hso : Summable fun j : ℕ ↦
        ‖((c (2 * j + 1 + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (2 * j + 1 + 2)).im‖ :=
      (hsim.comp_injective fun _ _ h ↦ by omega).norm
    have htsum_im : |∑' j : ℕ, ((c (2 * j + 1 + 2) : ℂ) *
        (Complex.I * (β : ℂ)) ^ (2 * j + 1 + 2)).im| ≤ 16 * |β| ^ 3 / (1 - 4 * β ^ 2) := by
      refine ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hso)).trans
        ((hso.tsum_le_tsum (fun j ↦ ?_) hmaj).trans_eq ?_)
      · rw [Real.norm_eq_abs]; refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
        refine (mul_le_mul_of_nonneg_right (hc (2 * j + 1 + 2))
          (pow_nonneg (abs_nonneg _) _)).trans_eq ?_
        rw [show 2 * j + 1 + 2 + 1 = 2 * j + 4 by omega, show 2 * j + 1 + 2 = 2 * j + 3 by omega,
          pow_add, pow_mul, pow_add, pow_mul, sq_abs]; norm_num; ring
      · rw [tsum_mul_left, tsum_geometric_of_lt_one h4β_nonneg h4β, div_eq_mul_inv]
    rw [abs_mul, abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (2 * |β|)⁻¹ * |∑' j : ℕ, ((c (2 * j + 1 + 2) : ℂ) *
            (Complex.I * (β : ℂ)) ^ (2 * j + 1 + 2)).im|
        ≤ (2 * |β|)⁻¹ * (16 * |β| ^ 3 / (1 - 4 * β ^ 2)) :=
          mul_le_mul_of_nonneg_left htsum_im
            (inv_nonneg.mpr (mul_nonneg (by norm_num) (abs_nonneg _)))
      _ = 8 * β ^ 2 / (1 - 4 * β ^ 2) := by
          field_simp; rw [sq_abs]; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him]; exact (add_le_add hre_bound him_bound).trans_eq (by ring)

/-- Uniform quadratic remainder bound
$\|\mathrm{g}(Z^{(\pi^{-1}(\alpha))}(\beta), (2\beta)^{-1}) - (\alpha + i\,\mathrm{T}(\alpha))\|
\le 16\beta^2 / (1 - 4\beta^2)$ for $0 < |\beta| < 1/2$ and $\alpha \in [0, 1]$. -/
theorem dist_anisotropicScale_limitOrbit_takagiCurve_le_sq {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < 1 / 2) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ‖anisotropicScale (limitOrbit (binDigits α) β) ((2 * β)⁻¹) -
      ((α : ℂ) + Complex.I * (takagi α : ℂ))‖ ≤ 16 * β ^ 2 / (1 - 4 * β ^ 2) := by
  have h := norm_anisotropicScale_tsum_sub_le
    (fun k ↦ (abs_orbitCoeff_lt (binDigits α) k).le) hβ0 hβ
  rw [← limitOrbit_def, orbitCoeff_zero, orbitCoeff_one, binVal_binDigits hα,
    mul_div_cancel_left₀ _ two_ne_zero] at h; exact h
/-- Uniform linear-in-$|\beta|$ remainder bound
$\|\mathrm{g}(Z^{(\pi^{-1}(\alpha))}(\beta), (2\beta)^{-1}) - (\alpha + i\,\mathrm{T}(\alpha))\|
\le 4|\beta| / (1 - 4\beta^2)$ for $0 < |\beta| \le 1/4$ and $\alpha \in [0, 1]$. -/
theorem dist_anisotropicScale_limitOrbit_takagiCurve_le {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| ≤ 1 / 4) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ‖anisotropicScale (limitOrbit (binDigits α) β) ((2 * β)⁻¹) -
      ((α : ℂ) + Complex.I * (takagi α : ℂ))‖ ≤ 4 * |β| / (1 - 4 * β ^ 2) := by
  have hβhalf : |β| < 1 / 2 := by linarith
  have h4β : 0 < 1 - 4 * β ^ 2 := by
    have hlt := sq_lt_sq.mpr (by simpa using hβhalf : |β| < |1 / 2|); linarith
  refine (dist_anisotropicScale_limitOrbit_takagiCurve_le_sq hβ0 hβhalf hα).trans ?_
  rw [div_le_div_iff_of_pos_right h4β]
  have hsq : β ^ 2 = |β| * |β| := by rw [← sq, sq_abs]
  nlinarith [abs_nonneg β]
/-- Explicit Hausdorff distance bound
$d_{\mathrm{H}}(\mathcal{A}^*(\beta), \mathcal{T}) \le 16\beta^2 / (1 - 4\beta^2)$ for
$0 < |\beta| < 1/2$. -/
theorem hausdorffDist_scaledBezierAttractor_takagiCurve_le_sq {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < 1 / 2) :
    Metric.hausdorffDist (scaledBezierAttractor β (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ))
      takagiCurve ≤ 16 * β ^ 2 / (1 - 4 * β ^ 2) := by
  have h4β : 0 < 1 - 4 * β ^ 2 := by
    have hlt := sq_lt_sq.mpr (by simpa using hβ : |β| < |1 / 2|); linarith
  refine Metric.hausdorffDist_le_of_mem_dist
    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h4β.le) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · rw [scaledBezierAttractor_eq_image hβ] at hw; rcases hw with ⟨α, hα, rfl⟩
    refine ⟨(α : ℂ) + Complex.I * (takagi α : ℂ), mem_takagiCurve_iff.mpr ⟨α, hα, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact dist_anisotropicScale_limitOrbit_takagiCurve_le_sq hβ0 hβ hα
  · rw [mem_takagiCurve_iff] at hz; rcases hz with ⟨α, hα, rfl⟩
    refine ⟨anisotropicScale (limitOrbit (binDigits α) β) ((2 * β)⁻¹),
      (scaledBezierAttractor_eq_image hβ).symm ▸ ⟨α, hα, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]; exact dist_anisotropicScale_limitOrbit_takagiCurve_le_sq hβ0 hβ hα
/-- Explicit Hausdorff distance bound
$d_{\mathrm{H}}(\mathcal{A}^*(\beta), \mathcal{T}) \le 4|\beta| / (1 - 4\beta^2)$ for
$0 < |\beta| \le 1/4$. -/
theorem hausdorffDist_scaledBezierAttractor_takagiCurve_le {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| ≤ 1 / 4) :
    Metric.hausdorffDist (scaledBezierAttractor β
      (abs_lt_sqrt_three_div_two_of_abs_lt_half (by linarith))) takagiCurve ≤
      4 * |β| / (1 - 4 * β ^ 2) := by
  have hβhalf : |β| < 1 / 2 := by linarith
  have h4β : 0 < 1 - 4 * β ^ 2 := by
    have hlt := sq_lt_sq.mpr (by simpa using hβhalf : |β| < |1 / 2|); linarith
  refine (hausdorffDist_scaledBezierAttractor_takagiCurve_le_sq hβ0 hβhalf).trans ?_
  rw [div_le_div_iff_of_pos_right h4β]
  have hsq : β ^ 2 = |β| * |β| := by rw [← sq, sq_abs]
  nlinarith [abs_nonneg β]
/-- Theorem 4.1: the scaled Bézier attractor
$\mathcal{A}^*(\beta) = \mathrm{g}(\mathcal{A}(\beta), (2\beta)^{-1})$ converges to the Takagi
curve $\mathcal{T}$ in Hausdorff distance as $\beta \to 0$. -/
theorem tendsto_hausdorffDist_scaledBezierAttractor_takagiCurve :
    Tendsto (fun β : ℝ ↦ if hβ : |β| < Real.sqrt 3 / 2 then
      Metric.hausdorffDist (scaledBezierAttractor β hβ) takagiCurve else 0)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hcont : ContinuousAt (fun β : ℝ ↦ 16 * β ^ 2 / (1 - 4 * β ^ 2)) 0 :=
    (continuous_const.mul (continuous_pow 2)).continuousAt.div
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt (by norm_num)
  have hlim0 : Tendsto (fun β : ℝ ↦ 16 * β ^ 2 / (1 - 4 * β ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_ <;>
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ hβ0
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hβ; split_ifs with h
    · first | exact Metric.hausdorffDist_nonneg
            | exact hausdorffDist_scaledBezierAttractor_takagiCurve_le_sq hβ0 hβ
    · exact absurd (abs_lt_sqrt_three_div_two_of_abs_lt_half hβ) h

/-! ### Theorem 4.1 — Proof 2: Finite Approximants, Reverse Orbits, and Closure -/

/-- Reverse-ordered orbit sequence $\overleftarrow{Z}_0^{(d)}(\beta) = 0$,
$\overleftarrow{Z}_{n+1}^{(d)}(\beta) = f^{(d_n)}(\overleftarrow{Z}_n^{(d)}(\beta))$. -/
noncomputable def revOrbitPolyBeta (d : BinSeq) : ℕ → ℝ → ℂ
  | 0, _ => 0
  | n + 1, β => linearBezierMap (halfPlusIBeta β) (d n) (revOrbitPolyBeta d n β)
@[simp] theorem revOrbitPolyBeta_zero (d : BinSeq) (β : ℝ) : revOrbitPolyBeta d 0 β = 0 := by
  unfold revOrbitPolyBeta; rfl
theorem revOrbitPolyBeta_succ (d : BinSeq) (n : ℕ) (β : ℝ) :
    revOrbitPolyBeta d (n + 1) β =
      linearBezierMap (halfPlusIBeta β) (d n) (revOrbitPolyBeta d n β) := by
  conv_lhs => unfold revOrbitPolyBeta
/-- Finite level-$n$ orbit approximant $\Gamma_n(\beta) = \{Z_n^{(d)}(\beta) : d \in \Omega\}$. -/
noncomputable def orbitApproxSet (n : ℕ) (β : ℝ) : Set ℂ :=
  Set.range (fun d : BinSeq ↦ orbitPolyBeta d n β)
theorem orbitApproxSet_def (n : ℕ) (β : ℝ) :
    orbitApproxSet n β = Set.range (fun d : BinSeq ↦ orbitPolyBeta d n β) := by
  unfold orbitApproxSet; rfl
@[simp] theorem mem_orbitApproxSet_iff {n : ℕ} {β : ℝ} {z : ℂ} :
    z ∈ orbitApproxSet n β ↔ ∃ d : BinSeq, orbitPolyBeta d n β = z := by
  rw [orbitApproxSet_def]; rfl
/-- Reverse-orbit prefix set $\overleftarrow{\Gamma}_n^{(d)}(\beta) =
\{\overleftarrow{Z}_k^{(d)}(\beta) : k \le n\}$. -/
noncomputable def revOrbitPrefixSet (d : BinSeq) (n : ℕ) (β : ℝ) : Set ℂ :=
  (fun k : ℕ ↦ revOrbitPolyBeta d k β) '' Iic n
theorem revOrbitPrefixSet_def (d : BinSeq) (n : ℕ) (β : ℝ) :
    revOrbitPrefixSet d n β = (fun k : ℕ ↦ revOrbitPolyBeta d k β) '' Iic n := by
  unfold revOrbitPrefixSet; rfl
@[simp] theorem mem_revOrbitPrefixSet_iff {d : BinSeq} {n : ℕ} {β : ℝ} {z : ℂ} :
    z ∈ revOrbitPrefixSet d n β ↔ ∃ k ≤ n, revOrbitPolyBeta d k β = z := by
  rw [revOrbitPrefixSet_def]; rfl

private lemma iteratedBezierMap_succ_left (t : ℂ) (e : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedBezierMap t e (n + 1) z =
      linearBezierMap t (e 0) (iteratedBezierMap t (fun k ↦ e (k + 1)) n z) := by
  induction n generalizing z with
  | zero => simp [iteratedBezierMap_succ]
  | succ n ih => rw [iteratedBezierMap_succ, ih, iteratedBezierMap_succ]

private lemma iteratedBezierMap_congr_prefix (t : ℂ) {d₁ d₂ : BinSeq} {n : ℕ}
    (h : ∀ k < n, d₁ k = d₂ k) (z : ℂ) :
    iteratedBezierMap t d₁ n z = iteratedBezierMap t d₂ n z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedBezierMap_succ, iteratedBezierMap_succ, h n (Nat.lt_succ_self n)]
    exact ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) _

/-- Identification $\overleftarrow{Z}_n^{(d)}(\beta) = Z_n^{(\overleftarrow{d}(n))}(\beta)$
relating reverse orbits to prefix-reversed forward orbits. -/
theorem revOrbitPolyBeta_eq_orbitPolyBeta_revPrefix (d : BinSeq) (n : ℕ) (β : ℝ) :
    revOrbitPolyBeta d n β = orbitPolyBeta (revPrefix d n) n β := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [revOrbitPolyBeta_succ, ih, orbitPolyBeta_def, bezierOrbitAt_def]
    conv_rhs => rw [orbitPolyBeta_def, bezierOrbitAt_def, iteratedBezierMap_succ_left]
    rw [show revPrefix d (n + 1) 0 = d n by simp [revPrefix_apply]]; congr 1
    refine iteratedBezierMap_congr_prefix _ (fun k hk ↦ ?_) 0
    simp only [revPrefix_apply, show k + 1 < n + 1 by omega, show k < n by omega, ↓reduceIte]
    congr 1; omega
/-- First inclusion in Eq. (47):
$\overleftarrow{\Gamma}_n^{(d)}(\beta) \subseteq \Gamma_n(\beta)$. -/
theorem revOrbitPrefixSet_subset_orbitApproxSet (d : BinSeq) (n : ℕ) (β : ℝ) :
    revOrbitPrefixSet d n β ⊆ orbitApproxSet n β := by
  rw [revOrbitPrefixSet_def, orbitApproxSet_def]; rintro _ ⟨k, hk, rfl⟩
  have hk' : k ≤ n := hk
  have hpad : ∀ m : ℕ, orbitPolyBeta (revPrefix d k) (k + m) β =
      orbitPolyBeta (revPrefix d k) k β := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.add_succ, orbitPolyBeta_succ]; split_ifs with h
      · exact ih
      · simp [revPrefix_apply] at h
  refine ⟨revPrefix d k, ?_⟩; dsimp only
  rw [← Nat.add_sub_of_le hk', hpad, revOrbitPolyBeta_eq_orbitPolyBeta_revPrefix]
/-- Second inclusion in Eq. (47):
$\Gamma_n(\beta) \subseteq \mathcal{A}(\beta)$ for $|\beta| < \sqrt{3}/2$. -/
theorem orbitApproxSet_subset_twoPointBezierAttractor {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    (n : ℕ) :
    orbitApproxSet n β ⊆ twoPointBezierAttractor β hβ := by
  rw [orbitApproxSet_def]; rintro _ ⟨d, rfl⟩; exact orbitPolyBeta_mem_twoPointBezierAttractor hβ d n
/-- Density Eq. (48): $\overline{\bigcup_{n \in \mathbb{N}} \Gamma_n(\beta)} =
\mathcal{A}(\beta)$ for all $|\beta| < \sqrt{3}/2$. -/
theorem closure_iUnion_orbitApproxSet_eq {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    closure (⋃ n : ℕ, orbitApproxSet n β) = twoPointBezierAttractor β hβ := by
  apply Subset.antisymm
  · exact (isClosed_twoPointBezierAttractor hβ).closure_subset_iff.mpr
      (iUnion_subset fun n ↦ orbitApproxSet_subset_twoPointBezierAttractor hβ n)
  · intro z hz; obtain ⟨d, hd⟩ := exists_binSeq_tendsto_orbitPolyBeta hβ hz
    exact mem_closure_of_tendsto hd (Eventually.of_forall fun n ↦
      mem_iUnion.mpr ⟨n, (orbitApproxSet_def n β).symm ▸ ⟨d, rfl⟩⟩)
/-- Explicit $O(\beta^2)$ dyadic Takagi approximation Eq. (49):
$\|\mathrm{g}(Z_n^{(d)}(\beta), (2\beta)^{-1}) - (r_n^{(d)} + i\,\mathrm{T}(r_n^{(d)}))\|
\le 16\beta^2 / (1 - 4\beta^2)$ for $0 < |\beta| < 1/2$. -/
theorem norm_anisotropicScale_orbitPolyBeta_sub_le (d : BinSeq) (n : ℕ) {β : ℝ}
    (hβ0 : β ≠ 0) (hβ : |β| < 1 / 2) :
    ‖anisotropicScale (orbitPolyBeta d n β) ((2 * β)⁻¹) -
      ((binPrefixVal d n : ℂ) + Complex.I * (takagi (binPrefixVal d n) : ℂ))‖ ≤
      16 * β ^ 2 / (1 - 4 * β ^ 2) := by
  have h := norm_anisotropicScale_tsum_sub_le
    (fun k ↦ (abs_orbitCoeffSeq_lt d k n).le) hβ0 hβ
  rw [← orbitPolyBeta_eq_tsum, orbitCoeffSeq_zero, orbitCoeffSeq_one,
    mul_div_cancel_left₀ _ two_ne_zero] at h; exact h

/-! ### Degree-$m$ Generalization ($m \ge 1$) -/

/-- Lower-triangular homogeneous $(m+1) \times (m+1)$ de Casteljau matrix
$\mathbf{M}^{(i)} = (\mathbf{S}^{-1} \mathbf{M}_{\mathrm{sub}}^{(i)} \mathbf{S})^{\top}$
of type IV in Eq. (8). -/
noncomputable def degMBezierHomogMat (m : ℕ) (t : ℂ) (i : Fin 2) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  if i = 0 then (pascalInvMat (R := ℂ) m * leftSubdivMat m t * pascalMat (R := ℂ) m)ᵀ
  else (pascalInvMat (R := ℂ) m * rightSubdivMat m t * pascalMat (R := ℂ) m)ᵀ
theorem degMBezierHomogMat_def (m : ℕ) (t : ℂ) (i : Fin 2) :
    degMBezierHomogMat m t i =
      if i = 0 then (pascalInvMat (R := ℂ) m * leftSubdivMat m t * pascalMat (R := ℂ) m)ᵀ
      else (pascalInvMat (R := ℂ) m * rightSubdivMat m t * pascalMat (R := ℂ) m)ᵀ := by
  unfold degMBezierHomogMat; rfl
@[simp] theorem degMBezierHomogMat_zero (m : ℕ) (t : ℂ) :
    degMBezierHomogMat m t 0 =
      (pascalInvMat (R := ℂ) m * leftSubdivMat m t * pascalMat (R := ℂ) m)ᵀ := by
  rw [degMBezierHomogMat_def]; rfl
@[simp] theorem degMBezierHomogMat_one (m : ℕ) (t : ℂ) :
    degMBezierHomogMat m t 1 =
      (pascalInvMat (R := ℂ) m * rightSubdivMat m t * pascalMat (R := ℂ) m)ᵀ := by
  rw [degMBezierHomogMat_def]; simp
/-- Ordered $n$-fold matrix product $\mathbf{M}_n(d) = \mathbf{M}^{(d_0)} \cdots
\mathbf{M}^{(d_{n-1})}$ in degree $m$. -/
noncomputable def degMIteratedHomogMat (m : ℕ) (t : ℂ) (d : BinSeq) :
    ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
  | 0 => 1
  | n + 1 => degMIteratedHomogMat m t d n * degMBezierHomogMat m t (d n)
@[simp] theorem degMIteratedHomogMat_zero (m : ℕ) (t : ℂ) (d : BinSeq) :
    degMIteratedHomogMat m t d 0 = 1 := by unfold degMIteratedHomogMat; rfl
theorem degMIteratedHomogMat_succ (m : ℕ) (t : ℂ) (d : BinSeq) (n : ℕ) :
    degMIteratedHomogMat m t d (n + 1) =
      degMIteratedHomogMat m t d n * degMBezierHomogMat m t (d n) := by
  conv_lhs => unfold degMIteratedHomogMat
/-- Initial homogeneous vector $(1, 0, \dots, 0)^{\top} \in \mathbb{C}^{m+1}$. -/
def degMInitialVec (m : ℕ) : Fin (m + 1) → ℂ := fun i ↦ if i = 0 then 1 else 0
theorem degMInitialVec_def (m : ℕ) :
    degMInitialVec m = fun i ↦ if i = 0 then 1 else 0 := by unfold degMInitialVec; rfl
@[simp] theorem degMInitialVec_apply (m : ℕ) (i : Fin (m + 1)) :
    degMInitialVec m i = if i = 0 then 1 else 0 := by unfold degMInitialVec; rfl
/-- Homogeneous orbit vector Eq. (50):
$\mathbf{M}_n(d)(1, 0, \dots, 0)^{\top} \in \mathbb{C}^{m+1}$ at $t = \frac{1}{2} + i\beta$. -/
noncomputable def degMOrbitVector (m : ℕ) (d : BinSeq) (n : ℕ) (β : ℝ) : Fin (m + 1) → ℂ :=
  degMIteratedHomogMat m (halfPlusIBeta β) d n *ᵥ degMInitialVec m
theorem degMOrbitVector_def (m : ℕ) (d : BinSeq) (n : ℕ) (β : ℝ) :
    degMOrbitVector m d n β =
      degMIteratedHomogMat m (halfPlusIBeta β) d n *ᵥ degMInitialVec m := by
  unfold degMOrbitVector; rfl
/-- Affine first-component maps $f^{(0,m)}(x) = t x$ and $f^{(1,m)}(x) = (1 - t) x + m t$. -/
def degMFirstMap (m : ℕ) (t : ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  if i = 0 then t * z else (1 - t) * z + (m : ℂ) * t
theorem degMFirstMap_def (m : ℕ) (t : ℂ) (i : Fin 2) (z : ℂ) :
    degMFirstMap m t i z = if i = 0 then t * z else (1 - t) * z + (m : ℂ) * t := by
  unfold degMFirstMap; rfl
@[simp] theorem degMFirstMap_zero (m : ℕ) (t z : ℂ) : degMFirstMap m t 0 z = t * z := by
  unfold degMFirstMap; rfl
@[simp] theorem degMFirstMap_one (m : ℕ) (t z : ℂ) :
    degMFirstMap m t 1 z = (1 - t) * z + (m : ℂ) * t := by unfold degMFirstMap; rfl
/-- Ordered $n$-fold affine composition of the first-component maps $f^{(i,m)}$. -/
def iteratedDegMMap (m : ℕ) (t : ℂ) (d : BinSeq) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => fun z ↦ iteratedDegMMap m t d n (degMFirstMap m t (d n) z)
@[simp] theorem iteratedDegMMap_zero (m : ℕ) (t : ℂ) (d : BinSeq) (z : ℂ) :
    iteratedDegMMap m t d 0 z = z := by unfold iteratedDegMMap; rfl
theorem iteratedDegMMap_succ (m : ℕ) (t : ℂ) (d : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedDegMMap m t d (n + 1) z = iteratedDegMMap m t d n (degMFirstMap m t (d n) z) := by
  conv_lhs => unfold iteratedDegMMap

private lemma degMBezierHomogMat_mulVec_zero (m : ℕ) (t : ℂ) (i : Fin 2) (v : Fin (m + 1) → ℂ) :
    (degMBezierHomogMat m t i *ᵥ v) 0 = v 0 := by
  simp only [degMBezierHomogMat_def, Matrix.mulVec, dotProduct]
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp [pascalInvMat_mul_leftSubdivMat_mul_pascalMat, Matrix.diagonal_apply]
  · simp only [one_ne_zero, ↓reduceIte, Matrix.transpose_apply,
      pascalInvMat_mul_rightSubdivMat_mul_pascalMat]
    rw [Finset.sum_eq_single 0]
    · simp [bezierUpperTriangEntry_def]
    · intro x _ hx
      rw [bezierUpperTriangEntry_def, Fin.val_zero,
        ite_eq_right_iff.mpr
          (fun hle ↦ False.elim (hx (Fin.ext (Nat.eq_zero_of_le_zero hle.1)))),
        zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ 0))

private lemma degMBezierHomogMat_mulVec_one {m : ℕ} (hm : 1 ≤ m) (t : ℂ) (i : Fin 2)
    (v : Fin (m + 1) → ℂ) (hv0 : v 0 = 1) :
    (degMBezierHomogMat m t i *ᵥ v) ⟨1, Nat.succ_lt_succ hm⟩ =
      degMFirstMap m t i (v ⟨1, Nat.succ_lt_succ hm⟩) := by
  let idx1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  simp only [degMBezierHomogMat_def, Matrix.mulVec, dotProduct]
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp [pascalInvMat_mul_leftSubdivMat_mul_pascalMat, Matrix.diagonal_apply]
  · simp only [one_ne_zero, ↓reduceIte, Matrix.transpose_apply,
      pascalInvMat_mul_rightSubdivMat_mul_pascalMat, bezierUpperTriangEntry_def, hm, and_true,
      degMFirstMap_one]
    have hsplit : (∑ x : Fin (m + 1),
        (if x.1 ≤ 1 then ((m - x.1).choose (m - 1) : ℂ) * t ^ (1 - x.1) * (1 - t) ^ x.1
          else 0) * v x) =
        ((m - 0).choose (m - 1) : ℂ) * t ^ (1 - 0) * (1 - t) ^ 0 * v 0 +
          ((m - 1).choose (m - 1) : ℂ) * t ^ (1 - 1) * (1 - t) ^ 1 * v idx1 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, idx1} : Finset (Fin (m + 1))))]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [idx1] at this)]
        simp [idx1]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, idx1] at hx
        push Not at hx; rw [ite_eq_right_iff.mpr (by omega), zero_mul]
    rw [hsplit, hv0]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.cast_one,
      pow_zero, pow_one, mul_one, one_mul, idx1]
    rw [Nat.choose_symm hm, Nat.choose_one_right]; ring

/-- The $0$-th homogeneous entry of $\mathbf{M}_n(d)(1, 0, \dots, 0)^{\top}$ is identically $1$. -/
theorem degMOrbitVector_zero (m : ℕ) (d : BinSeq) (n : ℕ) (β : ℝ) :
    degMOrbitVector m d n β 0 = 1 := by
  have hgen : ∀ (k : ℕ) (v : Fin (m + 1) → ℂ), v 0 = 1 →
      (degMIteratedHomogMat m (halfPlusIBeta β) d k *ᵥ v) 0 = 1 := fun k ↦ by
    induction k with
    | zero => intro v hv; simp [hv]
    | succ k ih =>
      intro v hv; rw [degMIteratedHomogMat_succ, ← Matrix.mulVec_mulVec]
      exact ih _ (degMBezierHomogMat_mulVec_zero m _ (d k) v ▸ hv)
  rw [degMOrbitVector_def]; exact hgen n (degMInitialVec m) (by simp)
/-- Evolution of the $1$-st affine component $Z_{n,1}^{(d)}(\beta)$ under $f^{(0,m)}$ and
$f^{(1,m)}$. -/
theorem degMOrbitVector_one_eq_iteratedDegMMap {m : ℕ} (hm : 1 ≤ m) (d : BinSeq) (n : ℕ) (β : ℝ) :
    degMOrbitVector m d n β ⟨1, Nat.succ_lt_succ hm⟩ =
      iteratedDegMMap m (halfPlusIBeta β) d n 0 := by
  have hgen : ∀ (k : ℕ) (v : Fin (m + 1) → ℂ), v 0 = 1 →
      (degMIteratedHomogMat m (halfPlusIBeta β) d k *ᵥ v) ⟨1, Nat.succ_lt_succ hm⟩ =
        iteratedDegMMap m (halfPlusIBeta β) d k (v ⟨1, Nat.succ_lt_succ hm⟩) := fun k ↦ by
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v hv
      rw [degMIteratedHomogMat_succ, ← Matrix.mulVec_mulVec, ih _
        (degMBezierHomogMat_mulVec_zero m _ (d k) v ▸ hv),
        degMBezierHomogMat_mulVec_one hm _ (d k) v hv, iteratedDegMMap_succ]
  rw [degMOrbitVector_def]; simpa using hgen n (degMInitialVec m) (by simp)
/-- Conjugacy $f^{(i,m)}(m z) = m\,f^{(i)}(z)$ between the degree-$m$ first-component maps and
the degree-$1$ maps. -/
theorem degMFirstMap_mul (m : ℕ) (t : ℂ) (i : Fin 2) (z : ℂ) :
    degMFirstMap m t i ((m : ℂ) * z) = (m : ℂ) * linearBezierMap t i z := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp only [degMFirstMap_zero, linearBezierMap_zero]; ring
  · simp only [degMFirstMap_one, linearBezierMap_one]; ring
/-- Iterated conjugacy $f_n^{(d,m)}(m z) = m\,f_n^{(d)}(z)$. -/
theorem iteratedDegMMap_mul (m : ℕ) (t : ℂ) (d : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedDegMMap m t d n ((m : ℂ) * z) = (m : ℂ) * iteratedBezierMap t d n z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [iteratedDegMMap_succ, degMFirstMap_mul, ih, iteratedBezierMap_succ]
/-- Degree-$m$ first affine component identity $Z_{n,1}^{(d)}(\beta) = m\,Z_n^{(d)}(\beta)$ for
$m \ge 1$. -/
theorem degMOrbitVector_one_eq_mul_orbitPolyBeta {m : ℕ} (hm : 1 ≤ m) (d : BinSeq) (n : ℕ)
    (β : ℝ) :
    degMOrbitVector m d n β ⟨1, Nat.succ_lt_succ hm⟩ = (m : ℂ) * orbitPolyBeta d n β := by
  rw [degMOrbitVector_one_eq_iteratedDegMMap hm, show (0 : ℂ) = (m : ℂ) * 0 by ring,
    iteratedDegMMap_mul, orbitPolyBeta_def, bezierOrbitAt_def]
/-- Limiting first affine component $Z_{\infty, 1}^{(d)}(\beta) = m\,Z^{(d)}(\beta)$ in degree
$m$. -/
noncomputable def degMLimitFirstCoord (m : ℕ) (d : BinSeq) (β : ℝ) : ℂ :=
  (m : ℂ) * limitOrbit d β
theorem degMLimitFirstCoord_def (m : ℕ) (d : BinSeq) (β : ℝ) :
    degMLimitFirstCoord m d β = (m : ℂ) * limitOrbit d β := by unfold degMLimitFirstCoord; rfl
/-- Convergence $Z_{n,1}^{(d)}(\beta) \to Z_{\infty,1}^{(d)}(\beta)$ as $n \to \infty$ for
$|\beta| < 1/2$ and $m \ge 1$. -/
theorem tendsto_degMOrbitVector_one {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : |β| < 1 / 2)
    (d : BinSeq) :
    Tendsto (fun n ↦ degMOrbitVector m d n β ⟨1, Nat.succ_lt_succ hm⟩) atTop
      (nhds (degMLimitFirstCoord m d β)) := by
  rw [funext fun n ↦ degMOrbitVector_one_eq_mul_orbitPolyBeta hm d n β, degMLimitFirstCoord_def]
  exact (tendsto_orbitPolyBeta hβ d).const_mul (m : ℂ)
/-- Scaled symbolic coding map $\pi_m(d) = m\,\pi(d) \in [0, m]$. -/
noncomputable def degMBinVal (m : ℕ) (d : BinSeq) : ℝ := (m : ℝ) * binVal d
theorem degMBinVal_def (m : ℕ) (d : BinSeq) : degMBinVal m d = (m : ℝ) * binVal d := by
  unfold degMBinVal; rfl
/-- Inverse coding map $\pi_m^{-1}(x) = \pi^{-1}(x / m)$ on $[0, m]$. -/
noncomputable def degMBinDigits (m : ℕ) (x : ℝ) : BinSeq := binDigits (x / (m : ℝ))
theorem degMBinDigits_def (m : ℕ) (x : ℝ) : degMBinDigits m x = binDigits (x / (m : ℝ)) := by
  unfold degMBinDigits; rfl
/-- Right-inverse identity $\pi_m(\pi_m^{-1}(x)) = x$ for $m \ge 1$ and $x \in [0, m]$. -/
theorem degMBinVal_degMBinDigits {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (m : ℝ)) :
    degMBinVal m (degMBinDigits m x) = x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx01 : x / (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hm_pos.le, (div_le_one hm_pos).mpr hx.2⟩
  rw [degMBinVal_def, degMBinDigits_def, binVal_binDigits hx01, mul_div_cancel₀ _ hm_pos.ne']
/-- First-component tangent vector field $\mathbf{v}_m(x) = \left.\frac{\mathrm{d}}{\mathrm{d}\beta}
Z_{\infty,1}^{(\pi_m^{-1}(x))}(\beta)\right|_{\beta=0}$ along $[0, m]$. -/
noncomputable def degMBezierVectorField (m : ℕ) (x : ℝ) : ℂ :=
  deriv (fun β : ℝ ↦ degMLimitFirstCoord m (degMBinDigits m x) β) 0
theorem degMBezierVectorField_def (m : ℕ) (x : ℝ) :
    degMBezierVectorField m x =
      deriv (fun β : ℝ ↦ degMLimitFirstCoord m (degMBinDigits m x) β) 0 := by
  unfold degMBezierVectorField; rfl
/-- Derivative formula $\mathbf{v}_m(x) = 2 m i\,\mathrm{T}(x / m)$ for $m \ge 1$ and
$x \in [0, m]$. -/
theorem degMBezierVectorField_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (m : ℝ)) :
    degMBezierVectorField m x = 2 * (m : ℂ) * Complex.I * (takagi (x / (m : ℝ)) : ℂ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx01 : x / (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hm_pos.le, (div_le_one hm_pos).mpr hx.2⟩
  let d : BinSeq := binDigits (x / (m : ℝ))
  have hfun : (fun β : ℝ ↦ degMLimitFirstCoord m (degMBinDigits m x) β) =
      fun β : ℝ ↦ (m : ℂ) * limitOrbit d β :=
    funext fun β ↦ by rw [degMLimitFirstCoord_def, degMBinDigits_def]
  have hd : HasDerivAt (fun β : ℝ ↦ degMLimitFirstCoord m (degMBinDigits m x) β)
      ((m : ℂ) * (2 * Complex.I * (takagi (x / (m : ℝ)) : ℂ))) 0 := by
    rw [hfun, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp
      (hasDerivAt_limitOrbit_zero hx01)).bound (div_pos hε hm_pos)
    filter_upwards [ho] with β hβ
    rw [show (m : ℂ) * limitOrbit d (0 + β) - (m : ℂ) * limitOrbit d 0 -
        β • ((m : ℂ) * (2 * Complex.I * (takagi (x / (m : ℝ)) : ℂ))) =
        (m : ℂ) * (limitOrbit d (0 + β) - limitOrbit d 0 -
          β • (2 * Complex.I * (takagi (x / (m : ℝ)) : ℂ))) by
        simp only [Complex.real_smul]; ring,
      norm_mul, Complex.norm_natCast]
    calc (m : ℝ) * ‖limitOrbit d (0 + β) - limitOrbit d 0 -
          β • (2 * Complex.I * (takagi (x / (m : ℝ)) : ℂ))‖
        ≤ (m : ℝ) * (ε / (m : ℝ) * ‖β‖) := mul_le_mul_of_nonneg_left hβ hm_pos.le
      _ = ε * ‖β‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  rw [degMBezierVectorField_def, hd.deriv]; ring
/-- Two-parameter anisotropic scaling map
$\mathrm{g}(z, \alpha, \beta) = \alpha\,\mathrm{Re}(z) + \beta i\,\mathrm{Im}(z)$. -/
def genAnisotropicScale (z : ℂ) (α β : ℝ) : ℂ :=
  (α : ℂ) * (z.re : ℂ) + (β : ℂ) * Complex.I * (z.im : ℂ)
theorem genAnisotropicScale_def (z : ℂ) (α β : ℝ) :
    genAnisotropicScale z α β = (α : ℂ) * (z.re : ℂ) + (β : ℂ) * Complex.I * (z.im : ℂ) := by
  unfold genAnisotropicScale; rfl
@[simp] theorem genAnisotropicScale_re (z : ℂ) (α β : ℝ) :
    (genAnisotropicScale z α β).re = α * z.re := by simp [genAnisotropicScale_def]
@[simp] theorem genAnisotropicScale_im (z : ℂ) (α β : ℝ) :
    (genAnisotropicScale z α β).im = β * z.im := by simp [genAnisotropicScale_def]
/-- Both branches of `degMFirstMap m (halfPlusIBeta β)` are contracting similarities on
$\mathbb{C}$ with ratio $\sqrt{1/4 + \beta^2}$ whenever $|\beta| < \sqrt{3}/2$. -/
theorem isContractingSimilarity_degMFirstMap (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2)
    (i : Fin 2) :
    Dynamics.IsContractingSimilarity (bezierContractionRatio β)
      (degMFirstMap m (halfPlusIBeta β) i) := by
  refine ⟨bezierContractionRatio_pos β, bezierContractionRatio_lt_one hβ, fun x y ↦ ?_⟩
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp only [degMFirstMap_zero, dist_eq_norm, ← mul_sub, norm_mul, norm_halfPlusIBeta]
  · simp only [degMFirstMap_one, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub,
      norm_mul, norm_one_sub_halfPlusIBeta]
/-- For $|\beta| < \sqrt{3}/2$, the degree-$m$ first-component map family
`degMFirstMap m (halfPlusIBeta β)` is a hyperbolic IFS on $\mathbb{C}$. -/
theorem isHyperbolicIFS_degMFirstMap (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    Dynamics.IsHyperbolicIFS (degMFirstMap m (halfPlusIBeta β)) :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity
    (isContractingSimilarity_degMFirstMap m hβ)
/-- Unique nonempty compact attractor $\mathcal{A}_m(\beta) \subseteq \mathbb{C}$ of the
degree-$m$ first-component IFS $\{f^{(0,m)}, f^{(1,m)}\}$ at $t = \frac{1}{2} + i\beta$
for $|\beta| < \sqrt{3}/2$. -/
noncomputable def degMFirstAttractor (m : ℕ) (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) : Set ℂ :=
  ((isHyperbolicIFS_degMFirstMap m hβ).attractor : Set ℂ)
theorem degMFirstAttractor_def (m : ℕ) (β : ℝ) (hβ : |β| < Real.sqrt 3 / 2) :
    degMFirstAttractor m β hβ = ((isHyperbolicIFS_degMFirstMap m hβ).attractor : Set ℂ) := by
  unfold degMFirstAttractor; rfl
/-- Compactness of $\mathcal{A}_m(\beta)$ in $\mathbb{C}$. -/
theorem isCompact_degMFirstAttractor (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsCompact (degMFirstAttractor m β hβ) :=
  ((isHyperbolicIFS_degMFirstMap m hβ).attractor).isCompact
/-- Self-similarity $\mathcal{A}_m(\beta) = f^{(0,m)}(\mathcal{A}_m(\beta)) \cup
f^{(1,m)}(\mathcal{A}_m(\beta))$. -/
theorem iUnion_image_degMFirstAttractor (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    (⋃ i : Fin 2, degMFirstMap m (halfPlusIBeta β) i '' degMFirstAttractor m β hβ) =
      degMFirstAttractor m β hβ :=
  Dynamics.iUnion_image_attractor (isHyperbolicIFS_degMFirstMap m hβ)
/-- Connectedness of $\mathcal{A}_m(\beta)$ for $|\beta| < \sqrt{3}/2$, since
$f^{(0,m)}(0) = 0$, $f^{(1,m)}(m) = m$, and $f^{(0,m)}(m) = m t = f^{(1,m)}(0)$. -/
theorem isConnected_degMFirstAttractor (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsConnected (degMFirstAttractor m β hβ) :=
  (isHyperbolicIFS_degMFirstMap m hβ).isConnected_attractor_fin_two_of_fixedPoints
    (z₀ := 0) (z₁ := (m : ℂ)) (by rw [degMFirstMap_zero, mul_zero])
    (by rw [degMFirstMap_one]; ring)
    (by rw [degMFirstMap_zero, degMFirstMap_one]; ring)
/-- Conjugacy identification $\mathcal{A}_m(\beta) = \{m z : z \in \mathcal{A}(\beta)\}$
between the attractor of `degMFirstMap m (halfPlusIBeta β)` and the scaled two-point attractor. -/
theorem degMFirstAttractor_eq_mul_image (m : ℕ) {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    degMFirstAttractor m β hβ = (fun z : ℂ ↦ (m : ℂ) * z) '' twoPointBezierAttractor β hβ := by
  let K : NonemptyCompacts ℂ := ((isHyperbolicIFS_twoPointBezierIFS hβ).attractor).map
    (fun z : ℂ ↦ (m : ℂ) * z) (continuous_const.mul continuous_id)
  have hK : (⋃ i : Fin 2, degMFirstMap m (halfPlusIBeta β) i '' (K : Set ℂ)) = (K : Set ℂ) := by
    simp only [K, NonemptyCompacts.coe_map]
    ext w
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      rw [← twoPointBezierAttractor_def β hβ] at hz
      rw [degMFirstMap_mul]
      refine ⟨twoPointBezierIFS β i z, ?_, rfl⟩
      rw [← twoPointBezierAttractor_def β hβ, ← iUnion_image_twoPointBezierAttractor hβ]
      exact mem_iUnion.mpr ⟨i, z, hz, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← twoPointBezierAttractor_def β hβ, ← iUnion_image_twoPointBezierAttractor hβ,
        mem_iUnion] at hu
      obtain ⟨i, z, hz, rfl⟩ := hu
      rw [twoPointBezierAttractor_def β hβ] at hz
      exact ⟨i, z, hz, degMFirstMap_mul m (halfPlusIBeta β) i z⟩
  have hEq : K = (isHyperbolicIFS_degMFirstMap m hβ).attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_degMFirstMap m hβ) hK
  exact (congrArg (fun S : NonemptyCompacts ℂ ↦ (S : Set ℂ)) hEq).symm
@[simp] theorem mem_degMFirstAttractor_iff {m : ℕ} {β : ℝ} {hβ : |β| < Real.sqrt 3 / 2} {w : ℂ} :
    w ∈ degMFirstAttractor m β hβ ↔
      ∃ z ∈ twoPointBezierAttractor β hβ, (m : ℂ) * z = w := by
  rw [degMFirstAttractor_eq_mul_image]; rfl
/-- First-coordinate projection identity: the `0`-th coordinate of the degree-$m$ Type-IV IFS
map `bezierTypeIVMap m t i v` evolves according to `degMFirstMap m t i`. -/
theorem bezierTypeIVMap_apply_zero {m : ℕ} (hm : 1 ≤ m) (t : ℂ) (i : Fin 2) (v : Fin m → ℂ) :
    bezierTypeIVMap m t i v ⟨0, hm⟩ = degMFirstMap m t i (v ⟨0, hm⟩) := by
  let idx0 : Fin m := ⟨0, hm⟩
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp only [bezierTypeIVMap_zero, Pi.add_apply, bezierTypeIVTrans0_apply, add_zero,
      Matrix.mulVec, dotProduct, bezierTypeIVLinMat0_apply, degMFirstMap_zero]
    rw [Finset.sum_eq_single idx0]
    · simp [idx0]
    · intro j _ hj; simp [show (⟨0, hm⟩ : Fin m) ≠ j from hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ idx0))
  · simp only [bezierTypeIVMap_one, Pi.add_apply, Matrix.mulVec, dotProduct,
      bezierTypeIVLinMat1_apply, bezierTypeIVTrans1_apply, degMFirstMap_one]
    have hsum : (∑ j : Fin m, bezierUpperTriangEntry m t (j.1 + 1) 1 * v j) =
        (1 - t) * v idx0 := by
      rw [Finset.sum_eq_single idx0]
      · simp [idx0, bezierUpperTriangEntry_def, hm]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [bezierUpperTriangEntry_def, show ¬ (j.1 + 1 ≤ 1) by omega]
      · intro h; exact False.elim (h (Finset.mem_univ idx0))
    rw [hsum]; simp [idx0, Nat.choose_one_right]
/-- First-coordinate projection bridge: for $m \ge 1$ and $|\beta| < \sqrt{3}/2$,
$\mathcal{A}_m(\beta)$ coincides with the first-coordinate projection of the $m$-dimensional
Type-IV Bézier IFS attractor `bezierTypeIVPiAttractor`. -/
theorem degMFirstAttractor_eq_fst_proj_bezierTypeIVPiAttractor {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : |β| < Real.sqrt 3 / 2) :
    degMFirstAttractor m β hβ =
      (fun v : Fin m → ℂ ↦ v ⟨0, hm⟩) ''
        (bezierTypeIVPiAttractor hm (norm_halfPlusIBeta_lt_one_of_abs_lt hβ) :
          Set (Fin m → ℂ)) := by
  let ht := norm_halfPlusIBeta_lt_one_of_abs_lt hβ
  let proj : (Fin m → ℂ) → ℂ := fun v ↦ v ⟨0, hm⟩
  let K : NonemptyCompacts ℂ :=
    (bezierTypeIVPiAttractor hm ht).map proj (continuous_apply (⟨0, hm⟩ : Fin m))
  have hK : (⋃ i : Fin 2, degMFirstMap m (halfPlusIBeta β) i '' (K : Set ℂ)) = (K : Set ℂ) := by
    simp only [K, NonemptyCompacts.coe_map]
    ext w
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, v, hv, rfl⟩
      rw [← bezierTypeIVMap_apply_zero hm (halfPlusIBeta β) i v]
      refine ⟨bezierTypeIVMap m (halfPlusIBeta β) i v, ?_, rfl⟩
      rw [← iUnion_image_bezierTypeIVPiAttractor hm ht]
      exact mem_iUnion.mpr ⟨i, v, hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← iUnion_image_bezierTypeIVPiAttractor hm ht, mem_iUnion] at hu
      obtain ⟨i, v, hv, rfl⟩ := hu
      exact ⟨i, v, hv, (bezierTypeIVMap_apply_zero hm (halfPlusIBeta β) i v).symm⟩
  have hEq : K = (isHyperbolicIFS_degMFirstMap m hβ).attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_degMFirstMap m hβ) hK
  exact (congrArg (fun S : NonemptyCompacts ℂ ↦ (S : Set ℂ)) hEq).symm
/-- Scaling identity $\mathrm{g}(\mathcal{A}_m(\beta), 1/m, (2m\beta)^{-1}) =
\mathcal{A}^*(\beta)$ for $m \ge 1$. -/
theorem image_genAnisotropicScale_degMFirstAttractor_eq {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : |β| < Real.sqrt 3 / 2) :
    (fun w ↦ genAnisotropicScale w ((m : ℝ)⁻¹) ((2 * (m : ℝ) * β)⁻¹)) ''
      degMFirstAttractor m β hβ = scaledBezierAttractor β hβ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [degMFirstAttractor_eq_mul_image, image_image, scaledBezierAttractor_def]
  refine image_congr fun z _ ↦ ?_; apply Complex.ext
  · simp [mul_comm, mul_assoc]; field_simp [hm_ne]
  · simp only [genAnisotropicScale_im, anisotropicScale_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    rw [show (2 * (m : ℝ) * β)⁻¹ * ((m : ℝ) * z.im) =
        ((m : ℝ)⁻¹ * (m : ℝ)) * ((2 * β)⁻¹ * z.im) by ring, inv_mul_cancel₀ hm_ne, one_mul]
/-- Higher-degree Hausdorff convergence limit
$\lim_{\beta \to 0} d_{\mathrm{H}}(\mathrm{g}(\mathcal{A}_m(\beta), 1/m, (2m\beta)^{-1}),
\mathcal{T}) = 0$ for every $m \ge 1$. -/
theorem tendsto_hausdorffDist_degMFirstAttractor_takagiCurve {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun β : ℝ ↦ if hβ : |β| < Real.sqrt 3 / 2 then
      Metric.hausdorffDist
        ((fun w ↦ genAnisotropicScale w ((m : ℝ)⁻¹) ((2 * (m : ℝ) * β)⁻¹)) ''
          degMFirstAttractor m β hβ) takagiCurve else 0)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hfun : (fun β : ℝ ↦ if hβ : |β| < Real.sqrt 3 / 2 then
      Metric.hausdorffDist
        ((fun w ↦ genAnisotropicScale w ((m : ℝ)⁻¹) ((2 * (m : ℝ) * β)⁻¹)) ''
          degMFirstAttractor m β hβ) takagiCurve else 0) =
      (fun β : ℝ ↦ if hβ : |β| < Real.sqrt 3 / 2 then
        Metric.hausdorffDist (scaledBezierAttractor β hβ) takagiCurve else 0) := by
    funext β; split_ifs with hβ
    · rw [image_genAnisotropicScale_degMFirstAttractor_eq hm hβ]
    · rfl
  rw [hfun]; exact tendsto_hausdorffDist_scaledBezierAttractor_takagiCurve

end Papers.arxiv_2401_16178
