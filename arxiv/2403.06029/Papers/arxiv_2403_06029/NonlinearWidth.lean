module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v2),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06029.AffineWidth
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Kolmogorov $n$-Width Estimates for Nonlinear Operators

This module formalizes Section 3 (`sec_nonlinear`, lines 173–310) of Alexander Zuyev, Lihong Feng,
and Peter Benner, *Estimates of the Kolmogorov n-width for nonlinear transformations with
application to distributed-parameter control systems* (`arXiv:2403.06029v2`).

We study nonlinear operators $\pi : X \to Y$ between normed spaces over a general nontrivially
normed field $\mathbb{k}$ (covering both $\mathbb{R}$ and $\mathbb{C}$) decomposed in the form
$\pi(x) = \ell_0 + \pi_0(x) + F(x)$ with $\ell_0 \in Y$, $\pi_0 \in \mathcal{L}(X, Y)$, and
$F : X \to Y$. We establish the affine image construction $W_y = \ell_0 + \pi_0(W) \in
\mathrm{Aff}_n(Y)$ and the thickening inclusion $\pi(B_{r_1}(W) \cap X_0) \subset B_{r_2}(W_y)$,
prove the bounded-perturbation affine $n$-width bound $d_n(\pi(K))_Y \le \|\pi_0\| d_n(K)_X +
\sup_{x \in K} \|F(x)\|_Y$ along with its Lipschitz specialization, prove the additive rank-split
bound $d_{n+m}(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + D_m(F(K))_Y$ in both $\mathbb{R}_{\ge 0}^\infty$
and $\mathbb{R}$, and deduce the complex-to-real width comparison $d_{2n}(K)_{\mathbb{R}} \le
d_n(K)_{\mathbb{C}}$.

## Main declarations

* `Papers.«arxiv-2403.06029».affineOperatorImage`,
  `Papers.«arxiv-2403.06029».coe_affineOperatorImage`,
  `Papers.«arxiv-2403.06029».mem_affineOperatorImage_iff`,
  `Papers.«arxiv-2403.06029».affineOperatorImage_direction`,
  `Papers.«arxiv-2403.06029».isAffineSubspaceOfRankLe_affineOperatorImage`,
  `Papers.«arxiv-2403.06029».exists_shift_submodule_affineOperatorImage`: affine image
  $W_y = \ell_0 + \pi_0(W)$ of an affine subspace under an affine-linear map.
* `Papers.«arxiv-2403.06029».dist_image_apply_le`,
  `Papers.«arxiv-2403.06029».infDist_image_le_of_mem_thickening`,
  `Papers.«arxiv-2403.06029».image_thickening_inter_subset_thickening`: pointwise distance bound
  and open thickening inclusion $\pi(B_{r_1}(W) \cap X_0) \subset B_{r_2}(W_y)$.
* `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_le_of_bounded`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_le_of_lipschitzOn`: bounded and Lipschitz
  affine Kolmogorov $n$-width estimates for $\pi(K)$.
* `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_image_add_le`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_add_le`: rank-splitting estimate
  $d_{n+m}(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + D_m(F(K))_Y$ in `ℝ≥0∞` and `ℝ`.
* `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_real_le_complex`,
  `Papers.«arxiv-2403.06029».affineKolmogorovWidth_real_le_complex`,
  `Papers.«arxiv-2403.06029».eKolmogorovWidth_real_le_complex`,
  `Papers.«arxiv-2403.06029».kolmogorovWidth_real_le_complex`: complex-to-real width
  comparisons $d_{2n}(K)_{\mathbb{R}} \le d_n(K)_{\mathbb{C}}$ and
  $D_{2n}(K)_{\mathbb{R}} \le D_n(K)_{\mathbb{C}}$.

## Source correspondence

* `Kolmogorov-width-preprint_1_.tex` (`sec_nonlinear`, lines 173–310,
  `arXiv:2403.06029v2`):
  - Operator decomposition `pi_general` (lines 174–183):
    `Papers.«arxiv-2403.06029».affineOperatorImage`.
  - Lemma `lem4`, equations `pi_inclusion`, `Wy`, `r2_ineq` (lines 196–227):
    `Papers.«arxiv-2403.06029».isAffineSubspaceOfRankLe_affineOperatorImage`,
    `Papers.«arxiv-2403.06029».infDist_image_le_of_mem_thickening`,
    `Papers.«arxiv-2403.06029».image_thickening_inter_subset_thickening`.
  - Theorem `thm1`, equation `dn_est` (lines 233–257):
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_le_of_bounded`.
  - Lipschitz Remark (lines 259–268):
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_le_of_lipschitzOn`.
  - Theorem `thm2`, equation `d_D_estimate` (lines 270–306):
    `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_image_add_le`,
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_image_add_le`.
  - Complex-space Remark (lines 308–310):
    `Papers.«arxiv-2403.06029».eAffineKolmogorovWidth_real_le_complex`,
    `Papers.«arxiv-2403.06029».affineKolmogorovWidth_real_le_complex`,
    `Papers.«arxiv-2403.06029».eKolmogorovWidth_real_le_complex`,
    `Papers.«arxiv-2403.06029».kolmogorovWidth_real_le_complex`.
-/

public section

open scoped NNReal ENNReal Pointwise

namespace Papers.arxiv_2403_06029

/-! ### Affine Operator Image and Thickening Inclusion (Lemma 4) -/

section AffineOperatorImage

/-- The image affine subspace $W_y = \ell_0 + \pi_0(W)$ of an affine subspace `W` under the
affine map `x ↦ ℓ₀ + π₀ x`. -/
def affineOperatorImage {𝕜 X Y : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (W : AffineSubspace 𝕜 X) : AffineSubspace 𝕜 Y :=
  ℓ₀ +ᵥ (W.map π₀.toLinearMap.toAffineMap)

/-- Underlying set of `affineOperatorImage ℓ₀ π₀ W`. -/
theorem coe_affineOperatorImage {𝕜 X Y : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (W : AffineSubspace 𝕜 X) :
    (affineOperatorImage ℓ₀ π₀ W : Set Y) = (fun x ↦ ℓ₀ + π₀ x) '' (W : Set X) := by
  rw [affineOperatorImage, AffineSubspace.coe_pointwise_vadd, AffineSubspace.coe_map]
  ext y
  simp [Set.mem_vadd_set, vadd_eq_add, eq_comm]

/-- Membership characterization for `affineOperatorImage ℓ₀ π₀ W`. -/
@[simp]
theorem mem_affineOperatorImage_iff {𝕜 X Y : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    {ℓ₀ : Y} {π₀ : X →L[𝕜] Y} {W : AffineSubspace 𝕜 X} {y : Y} :
    y ∈ affineOperatorImage ℓ₀ π₀ W ↔ ∃ ξ ∈ W, y = ℓ₀ + π₀ ξ := by
  rw [← SetLike.mem_coe, coe_affineOperatorImage]
  simp [eq_comm]

/-- Direction submodule of `affineOperatorImage ℓ₀ π₀ W`. -/
theorem affineOperatorImage_direction {𝕜 X Y : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (W : AffineSubspace 𝕜 X) :
    (affineOperatorImage ℓ₀ π₀ W).direction = W.direction.map π₀.toLinearMap := by
  rw [affineOperatorImage, AffineSubspace.pointwise_vadd_direction, AffineSubspace.map_direction]
  rfl

/-- If $W \in \mathrm{Aff}_n(X)$, then $W_y = \ell_0 + \pi_0(W) \in \mathrm{Aff}_n(Y)$. -/
theorem isAffineSubspaceOfRankLe_affineOperatorImage {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) {n : ℕ} {W : AffineSubspace 𝕜 X}
    (hW : IsAffineSubspaceOfRankLe 𝕜 X n W) :
    IsAffineSubspaceOfRankLe 𝕜 Y n (affineOperatorImage ℓ₀ π₀ W) := by
  refine ⟨?_, ?_⟩
  · rw [coe_affineOperatorImage]
    exact hW.1.image _
  · rw [affineOperatorImage_direction]
    have h := (lift_rank_map_le π₀.toLinearMap W.direction).trans (Cardinal.lift_le.mpr hW.2)
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using h

/-- Shift decomposition $W_y = c + W_y^0$ with $W_y^0 \in \mathcal{L}_n(Y)$ for the affine
operator image of $W \in \mathrm{Aff}_n(X)$. -/
theorem exists_shift_submodule_affineOperatorImage {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) {n : ℕ} {W : AffineSubspace 𝕜 X}
    (hW : IsAffineSubspaceOfRankLe 𝕜 X n W) :
    ∃ (c : Y) (W₀ : Submodule 𝕜 Y), IsLinearSubspaceOfRankLe 𝕜 Y n W₀ ∧
      (affineOperatorImage ℓ₀ π₀ W : Set Y) = c +ᵥ (W₀ : Set Y) := by
  obtain ⟨c, W₀, hW₀, hcoe⟩ :=
    exists_shift_submodule_eq.mp (isAffineSubspaceOfRankLe_affineOperatorImage ℓ₀ π₀ hW)
  refine ⟨c, W₀, hW₀, ?_⟩
  rw [hcoe]
  ext y
  simp [Set.mem_vadd_set, vadd_eq_add, eq_comm]

end AffineOperatorImage

section ThickeningInclusion

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pointwise distance estimate between $\pi(x) = \ell_0 + \pi_0(x) + F(x)$ and
$\eta = \ell_0 + \pi_0(\xi) \in W_y$. -/
theorem dist_image_apply_le (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) (x ξ : X) :
    dist (ℓ₀ + π₀ x + F x) (ℓ₀ + π₀ ξ) ≤ ‖π₀‖ * dist x ξ + ‖F x‖ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (ℓ₀ + π₀ x + F x) - (ℓ₀ + π₀ ξ) = π₀ (x - ξ) + F x := by
    rw [map_sub]
    abel
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add (π₀.le_opNorm _) le_rfl)

/-- Unconditional point-to-subspace distance bound for $\pi(x)$ relative to
$W_y = \ell_0 + \pi_0(W)$, valid for all $x \in B_{r_1}(W) \cap X_0$ even when $\pi_0 = 0$. -/
theorem infDist_image_le_of_mem_thickening
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) {W : AffineSubspace 𝕜 X} {X₀ : Set X}
    (hF : BddAbove ((fun z ↦ ‖F z‖) '' X₀)) {r₁ : ℝ} {x : X}
    (hx : x ∈ Metric.thickening r₁ (W : Set X) ∩ X₀) :
    Metric.infDist (ℓ₀ + π₀ x + F x) (affineOperatorImage ℓ₀ π₀ W : Set Y) ≤
      r₁ * ‖π₀‖ + sSup ((fun z ↦ ‖F z‖) '' X₀) := by
  obtain ⟨hxW, hxX₀⟩ := hx
  obtain ⟨ξ, hξW, hxξ⟩ := Metric.mem_thickening_iff.mp hxW
  have hη : ℓ₀ + π₀ ξ ∈ (affineOperatorImage ℓ₀ π₀ W : Set Y) :=
    mem_affineOperatorImage_iff.mpr ⟨ξ, hξW, rfl⟩
  calc
    Metric.infDist (ℓ₀ + π₀ x + F x) (affineOperatorImage ℓ₀ π₀ W : Set Y)
        ≤ dist (ℓ₀ + π₀ x + F x) (ℓ₀ + π₀ ξ) := Metric.infDist_le_dist_of_mem hη
    _ ≤ ‖π₀‖ * dist x ξ + ‖F x‖ := dist_image_apply_le ℓ₀ π₀ F x ξ
    _ ≤ ‖π₀‖ * r₁ + sSup ((fun z ↦ ‖F z‖) '' X₀) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hxξ.le (norm_nonneg π₀))
            (le_csSup hF ⟨x, hxX₀, rfl⟩)
    _ = r₁ * ‖π₀‖ + sSup ((fun z ↦ ‖F z‖) '' X₀) := by ring

/-- Open thickening inclusion $\pi(B_{r_1}(W) \cap X_0) \subset B_{r_2}(W_y)$ for nonzero $\pi_0$,
where $W_y = \ell_0 + \pi_0(W)$ and $r_2 = r_1 \|\pi_0\| + \sup_{x \in X_0} \|F(x)\|_Y$. -/
theorem image_thickening_inter_subset_thickening
    (ℓ₀ : Y) {π₀ : X →L[𝕜] Y} (hπ₀ : π₀ ≠ 0) (F : X → Y)
    {W : AffineSubspace 𝕜 X} {X₀ : Set X}
    (hF : BddAbove ((fun z ↦ ‖F z‖) '' X₀)) {r₁ : ℝ} :
    (fun x ↦ ℓ₀ + π₀ x + F x) '' (Metric.thickening r₁ (W : Set X) ∩ X₀) ⊆
      Metric.thickening (r₁ * ‖π₀‖ + sSup ((fun z ↦ ‖F z‖) '' X₀))
        (affineOperatorImage ℓ₀ π₀ W : Set Y) := by
  rintro _ ⟨x, ⟨hxW, hxX₀⟩, rfl⟩
  obtain ⟨ξ, hξW, hxξ⟩ := Metric.mem_thickening_iff.mp hxW
  refine Metric.mem_thickening_iff.mpr
    ⟨ℓ₀ + π₀ ξ, mem_affineOperatorImage_iff.mpr ⟨ξ, hξW, rfl⟩, ?_⟩
  have hπ₀_pos : 0 < ‖π₀‖ := norm_pos_iff.mpr hπ₀
  calc
    dist (ℓ₀ + π₀ x + F x) (ℓ₀ + π₀ ξ)
        ≤ ‖π₀‖ * dist x ξ + ‖F x‖ := dist_image_apply_le ℓ₀ π₀ F x ξ
    _ < ‖π₀‖ * r₁ + sSup ((fun z ↦ ‖F z‖) '' X₀) :=
          add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hxξ hπ₀_pos)
            (le_csSup hF ⟨x, hxX₀, rfl⟩)
    _ = r₁ * ‖π₀‖ + sSup ((fun z ↦ ‖F z‖) '' X₀) := by ring

end ThickeningInclusion

/-! ### Bounded and Lipschitz Affine $n$-Width Estimates (Theorem 1 and Remark) -/

section BoundedAndLipschitzWidth

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Upper bound on the affine Kolmogorov $n$-width of $\pi(K)$ when $F$ is bounded on a
nonempty bounded set $K$:
$d_n(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + \sup_{x \in K} \|F(x)\|_Y$. -/
theorem affineKolmogorovWidth_image_le_of_bounded
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) {K : Set X}
    (_hKne : K.Nonempty) (hK : Bornology.IsBounded K)
    (hF : BddAbove ((fun x ↦ ‖F x‖) '' K)) (n : ℕ) :
    affineKolmogorovWidth 𝕜 ((fun x ↦ ℓ₀ + π₀ x + F x) '' K) n ≤
      ‖π₀‖ * affineKolmogorovWidth 𝕜 K n + sSup ((fun x ↦ ‖F x‖) '' K) := by
  set M_F : ℝ := sSup ((fun x ↦ ‖F x‖) '' K)
  have hMF_nonneg : 0 ≤ M_F := Real.sSup_nonneg <| by
    rintro _ ⟨x, -, rfl⟩
    exact norm_nonneg (F x)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hπ₀ : ‖π₀‖ = 0
  · obtain ⟨W, hW, hKW⟩ := exists_affineSubspace_subset_thickening (𝕜 := 𝕜) hK n zero_lt_one
    have hWy := isAffineSubspaceOfRankLe_affineOperatorImage ℓ₀ π₀ hW
    have hr : 0 ≤ (affineKolmogorovWidth 𝕜 K n + 1) * ‖π₀‖ + M_F :=
      add_nonneg (mul_nonneg (by positivity [affineKolmogorovWidth_nonneg 𝕜 K n])
        (norm_nonneg π₀)) hMF_nonneg
    refine (affineKolmogorovWidth_le_of_forall_infDist_le hWy hr ?_).trans ?_
    · rintro _ ⟨x, hxK, rfl⟩
      exact infDist_image_le_of_mem_thickening ℓ₀ π₀ F hF ⟨hKW hxK, hxK⟩
    · simp [hπ₀, hδ.le]
  · have hπ₀_pos : 0 < ‖π₀‖ := lt_of_le_of_ne (norm_nonneg π₀) (Ne.symm hπ₀)
    have hε : 0 < δ / ‖π₀‖ := div_pos hδ hπ₀_pos
    obtain ⟨W, hW, hKW⟩ := exists_affineSubspace_subset_thickening (𝕜 := 𝕜) hK n hε
    have hWy := isAffineSubspaceOfRankLe_affineOperatorImage ℓ₀ π₀ hW
    have hr : 0 ≤ (affineKolmogorovWidth 𝕜 K n + δ / ‖π₀‖) * ‖π₀‖ + M_F :=
      add_nonneg (mul_nonneg (by positivity [affineKolmogorovWidth_nonneg 𝕜 K n])
        (norm_nonneg π₀)) hMF_nonneg
    refine (affineKolmogorovWidth_le_of_forall_infDist_le hWy hr ?_).trans ?_
    · rintro _ ⟨x, hxK, rfl⟩
      exact infDist_image_le_of_mem_thickening ℓ₀ π₀ F hF ⟨hKW hxK, hxK⟩
    · have hmul : δ / ‖π₀‖ * ‖π₀‖ = δ := div_mul_cancel₀ δ hπ₀
      linarith

/-- Lipschitz specialization of `affineKolmogorovWidth_image_le_of_bounded`: if $0 \in K$,
$F(0) = 0$, and $F$ is $\mu$-Lipschitz on $K$, then
$d_n(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + \mu \sup_{x \in K} \|x\|_X$. -/
theorem affineKolmogorovWidth_image_le_of_lipschitzOn
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) {K : Set X}
    (hKne : K.Nonempty) (hK : Bornology.IsBounded K)
    (h0K : (0 : X) ∈ K) (hF0 : F 0 = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hLip : ∀ x' ∈ K, ∀ x'' ∈ K, ‖F x' - F x''‖ ≤ μ * ‖x' - x''‖) (n : ℕ) :
    affineKolmogorovWidth 𝕜 ((fun x ↦ ℓ₀ + π₀ x + F x) '' K) n ≤
      ‖π₀‖ * affineKolmogorovWidth 𝕜 K n + μ * sSup ((fun x ↦ ‖x‖) '' K) := by
  have hNormBdd : BddAbove ((fun x ↦ ‖x‖) '' K) := by
    obtain ⟨C, hC⟩ := hK.subset_closedBall (0 : X)
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    simpa [dist_zero_right] using Metric.mem_closedBall.mp (hC hxK)
  have hF_le : ∀ x ∈ K, ‖F x‖ ≤ μ * sSup ((fun z ↦ ‖z‖) '' K) := by
    intro x hxK
    have hx0 : ‖F x‖ ≤ μ * ‖x‖ := by
      simpa [hF0] using hLip x hxK 0 h0K
    exact hx0.trans (mul_le_mul_of_nonneg_left (le_csSup hNormBdd ⟨x, hxK, rfl⟩) hμ)
  have hFBdd : BddAbove ((fun x ↦ ‖F x‖) '' K) :=
    ⟨μ * sSup ((fun z ↦ ‖z‖) '' K), by rintro _ ⟨x, hxK, rfl⟩; exact hF_le x hxK⟩
  have hsSupF : sSup ((fun x ↦ ‖F x‖) '' K) ≤ μ * sSup ((fun z ↦ ‖z‖) '' K) :=
    csSup_le (hKne.image _) (by rintro _ ⟨x, hxK, rfl⟩; exact hF_le x hxK)
  exact (affineKolmogorovWidth_image_le_of_bounded ℓ₀ π₀ F hKne hK hFBdd n).trans
    (add_le_add le_rfl hsSupF)

end BoundedAndLipschitzWidth

/-! ### Rank-Splitting Width Estimate (Theorem 2) and Complex-Space Comparison -/

section RankSplittingAndComplex

/-- Extended additive rank-splitting width estimate in `ℝ≥0∞`: for arbitrary `K : Set X` and
`n m : ℕ`,
$d_{n+m}(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + D_m(F(K))_Y$. -/
theorem eAffineKolmogorovWidth_image_add_le
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) (K : Set X) (n m : ℕ) :
    eAffineKolmogorovWidth 𝕜 ((fun x ↦ ℓ₀ + π₀ x + F x) '' K) (n + m) ≤
      ‖π₀‖₊ * eAffineKolmogorovWidth 𝕜 K n + eKolmogorovWidth 𝕜 (F '' K) m := by
  by_cases hFnt : eKolmogorovWidth 𝕜 (F '' K) m = ⊤
  · simp [hFnt]
  by_cases hπ₀ : ‖π₀‖₊ = 0
  · have hπ₀_zero : π₀ = 0 := nnNorm_eq_zero.mp hπ₀
    have himg : (fun x ↦ ℓ₀ + π₀ x + F x) '' K = ℓ₀ +ᵥ (F '' K) := by
      ext y
      simp [hπ₀_zero, Set.mem_vadd_set, vadd_eq_add, eq_comm]
    calc
      eAffineKolmogorovWidth 𝕜 ((fun x ↦ ℓ₀ + π₀ x + F x) '' K) (n + m)
          = eAffineKolmogorovWidth 𝕜 (F '' K) (n + m) := by
              rw [himg, eAffineKolmogorovWidth_vadd]
      _ ≤ eAffineKolmogorovWidth 𝕜 (F '' K) m :=
            eAffineKolmogorovWidth_antitone 𝕜 (F '' K) (Nat.le_add_left m n)
      _ ≤ eKolmogorovWidth 𝕜 (F '' K) m :=
            eAffineKolmogorovWidth_le_eKolmogorovWidth 𝕜 (F '' K) m
      _ = (‖π₀‖₊ : ℝ≥0∞) * eAffineKolmogorovWidth 𝕜 K n + eKolmogorovWidth 𝕜 (F '' K) m := by
            simp [hπ₀]
  by_cases hKnt : eAffineKolmogorovWidth 𝕜 K n = ⊤
  · rw [hKnt, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hπ₀), top_add]
    exact le_top
  set d₁ : ℝ := (eAffineKolmogorovWidth 𝕜 K n).toReal
  set d₂ : ℝ := (eKolmogorovWidth 𝕜 (F '' K) m).toReal
  have hd₁_nonneg : 0 ≤ d₁ := ENNReal.toReal_nonneg
  have hd₂_nonneg : 0 ≤ d₂ := ENNReal.toReal_nonneg
  have hπ₀_pos : 0 < ‖π₀‖ := by
    rw [← coe_nnNorm]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hπ₀)
  have hdbar : 0 ≤ ‖π₀‖ * d₁ + d₂ :=
    add_nonneg (mul_nonneg (norm_nonneg π₀) hd₁_nonneg) hd₂_nonneg
  have hKeq : eAffineKolmogorovWidth 𝕜 K n = ENNReal.ofReal d₁ :=
    (ENNReal.ofReal_toReal hKnt).symm
  have hFeq : eKolmogorovWidth 𝕜 (F '' K) m = ENNReal.ofReal d₂ :=
    (ENNReal.ofReal_toReal hFnt).symm
  have hrhs : (‖π₀‖₊ : ℝ≥0∞) * eAffineKolmogorovWidth 𝕜 K n + eKolmogorovWidth 𝕜 (F '' K) m =
      ENNReal.ofReal (‖π₀‖ * d₁ + d₂) := by
    rw [hKeq, hFeq, ← coe_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg ‖π₀‖₊),
      ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg ‖π₀‖₊) hd₁_nonneg) hd₂_nonneg]
  rw [hrhs]
  refine eAffineKolmogorovWidth_le_of_forall_subset_thickening hdbar fun r hr ↦ ?_
  have hdenom : 0 < 1 + ‖π₀‖ := by linarith
  set ε : ℝ := (r - (‖π₀‖ * d₁ + d₂)) / (1 + ‖π₀‖)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) hdenom
  obtain ⟨Wπ, hWπ, hKWπ⟩ := exists_affineSubspace_subset_thickening_of_ne_top hKnt hε
  obtain ⟨WF, hWF, hFKWF⟩ := exists_submodule_subset_thickening_of_ne_top hFnt hε
  obtain ⟨c, Wy0, hWy0, hWy_coe⟩ := exists_shift_submodule_affineOperatorImage ℓ₀ π₀ hWπ
  let Wtilde : Submodule 𝕜 Y := Wy0 ⊔ WF
  have hWtilde_rank : IsLinearSubspaceOfRankLe 𝕜 Y (n + m) Wtilde := by
    calc
      Module.rank 𝕜 Wtilde ≤ Module.rank 𝕜 Wy0 + Module.rank 𝕜 WF :=
        Submodule.rank_add_le_rank_add_rank Wy0 WF
      _ ≤ (n : Cardinal) + m := add_le_add hWy0 hWF
      _ = ((n + m : ℕ) : Cardinal) := by push_cast; rfl
  let W_res : AffineSubspace 𝕜 Y := c +ᵥ Wtilde.toAffineSubspace
  have hW_res_rank : IsAffineSubspaceOfRankLe 𝕜 Y (n + m) W_res := by
    rw [isAffineSubspaceOfRankLe_def, AffineSubspace.pointwise_vadd_direction,
      Submodule.toAffineSubspace_direction]
    exact ⟨⟨c +ᵥ (0 : Y), Set.vadd_mem_vadd_set Wtilde.zero_mem⟩, hWtilde_rank⟩
  refine ⟨W_res, hW_res_rank, ?_⟩
  have hW_res_coe : (W_res : Set Y) = c +ᵥ (Wtilde : Set Y) := by
    rw [AffineSubspace.coe_pointwise_vadd, Submodule.coe_toAffineSubspace]
  rw [hW_res_coe]
  have hsum_r : (d₁ + ε) * ‖π₀‖ + (d₂ + ε) = r := by
    have hε_mul : ε * (1 + ‖π₀‖) = r - (‖π₀‖ * d₁ + d₂) := div_mul_cancel₀ _ hdenom.ne'
    linarith
  rw [← hsum_r]
  rintro _ ⟨x, hxK, rfl⟩
  have hx_lin : ℓ₀ + π₀ x ∈ Metric.thickening ((d₁ + ε) * ‖π₀‖) (c +ᵥ (Wtilde : Set Y)) := by
    obtain ⟨ξ, hξWπ, hxξ⟩ := Metric.mem_thickening_iff.mp (hKWπ hxK)
    rw [dist_eq_norm] at hxξ
    have hη_mem : ℓ₀ + π₀ ξ ∈ (affineOperatorImage ℓ₀ π₀ Wπ : Set Y) :=
      mem_affineOperatorImage_iff.mpr ⟨ξ, hξWπ, rfl⟩
    rw [hWy_coe] at hη_mem
    obtain ⟨w₀, hw₀, hη_eq⟩ := Set.mem_vadd_set.mp hη_mem
    refine Metric.mem_thickening_iff.mpr
      ⟨c +ᵥ w₀, Set.vadd_mem_vadd_set (Submodule.mem_sup_left hw₀), ?_⟩
    rw [hη_eq, dist_eq_norm]
    have hdiff : (ℓ₀ + π₀ x) - (ℓ₀ + π₀ ξ) = π₀ (x - ξ) := by
      rw [map_sub]
      abel
    rw [hdiff]
    calc
      ‖π₀ (x - ξ)‖ ≤ ‖π₀‖ * ‖x - ξ‖ := π₀.le_opNorm _
      _ < ‖π₀‖ * (d₁ + ε) := mul_lt_mul_of_pos_left hxξ hπ₀_pos
      _ = (d₁ + ε) * ‖π₀‖ := mul_comm _ _
  have hx_nonlin : F x ∈ Metric.thickening (d₂ + ε) (Wtilde : Set Y) := by
    obtain ⟨w, hw, hxw⟩ := Metric.mem_thickening_iff.mp (hFKWF ⟨x, hxK, rfl⟩)
    exact Metric.mem_thickening_iff.mpr ⟨w, Submodule.mem_sup_right hw, hxw⟩
  simpa [add_assoc] using add_mem_thickening_vadd_submodule hx_lin hx_nonlin

/-- Additive rank-splitting width estimate for bounded sets $K$ and $F(K)$:
$d_{n+m}(\pi(K))_Y \le \|\pi_0\| d_n(K)_X + D_m(F(K))_Y$. -/
theorem affineKolmogorovWidth_image_add_le
    {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ℓ₀ : Y) (π₀ : X →L[𝕜] Y) (F : X → Y) {K : Set X}
    (hK : Bornology.IsBounded K) (hFK : Bornology.IsBounded (F '' K)) (n m : ℕ) :
    affineKolmogorovWidth 𝕜 ((fun x ↦ ℓ₀ + π₀ x + F x) '' K) (n + m) ≤
      ‖π₀‖ * affineKolmogorovWidth 𝕜 K n + Metric.kolmogorovWidth 𝕜 (F '' K) m := by
  have hKnt : eAffineKolmogorovWidth 𝕜 K n ≠ ⊤ :=
    eAffineKolmogorovWidth_ne_top_of_isBounded 𝕜 hK n
  have hFKnt : eKolmogorovWidth 𝕜 (F '' K) m ≠ ⊤ :=
    eKolmogorovWidth_ne_top_of_isBounded 𝕜 hFK m
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  have hmul : ((‖π₀‖₊ : ℝ≥0∞) * eAffineKolmogorovWidth 𝕜 K n +
      eKolmogorovWidth 𝕜 (F '' K) m).toReal =
      ‖π₀‖ * (eAffineKolmogorovWidth 𝕜 K n).toReal +
        (eKolmogorovWidth 𝕜 (F '' K) m).toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hKnt) hFKnt,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]
  rw [← hmul]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hKnt, hFKnt⟩)
    (eAffineKolmogorovWidth_image_add_le ℓ₀ π₀ F K n m)

private lemma rank_restrictScalars_real_le_two_mul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (V : Submodule ℂ E) {n : ℕ} (hV : Module.rank ℂ V ≤ n) :
    Module.rank ℝ (V.restrictScalars ℝ) ≤ ((2 * n : ℕ) : Cardinal) := by
  have hfinC : Module.Finite ℂ V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have hfinR : Module.Finite ℝ V := Module.Finite.trans ℂ V
  have hmul : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  have hfinrankC : Module.finrank ℂ V ≤ n :=
    Nat.cast_le.mp ((Module.finrank_eq_rank ℂ V).trans_le hV)
  change Module.rank ℝ V ≤ ((2 * n : ℕ) : Cardinal)
  rw [← Module.finrank_eq_rank ℝ V, hmul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hfinrankC)

/-- Complex-to-real comparison for extended affine Kolmogorov widths in `ℝ≥0∞`:
$d_{2n}(K)_{\mathbb{R}} \le d_n(K)_{\mathbb{C}}$. -/
theorem eAffineKolmogorovWidth_real_le_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth ℝ K (2 * n) ≤ eAffineKolmogorovWidth ℂ K n := by
  refine le_eAffineKolmogorovWidth_iff.mpr fun W ⟨⟨c, hc⟩, hrank⟩ ↦ ?_
  let W_ℝ : AffineSubspace ℝ E := AffineSubspace.mk' c (W.direction.restrictScalars ℝ)
  have hW_ℝ_coe : (W_ℝ : Set E) = (W : Set E) := by
    ext x
    simp only [SetLike.mem_coe, W_ℝ, AffineSubspace.mem_mk', vsub_eq_sub]
    change x - c ∈ W.direction ↔ x ∈ W
    exact ⟨fun hsub ↦ by simpa [sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hsub hc,
      fun hx ↦ AffineSubspace.vsub_mem_direction hx hc⟩
  have hW_ℝ : IsAffineSubspaceOfRankLe ℝ E (2 * n) W_ℝ := by
    refine ⟨⟨c, by rw [hW_ℝ_coe]; exact hc⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact rank_restrictScalars_real_le_two_mul W.direction hrank
  exact (eAffineKolmogorovWidth_le_eWorstSetApproxError hW_ℝ).trans_eq (by rw [hW_ℝ_coe])

/-- Complex-to-real comparison for affine Kolmogorov widths on bounded sets:
$d_{2n}(K)_{\mathbb{R}} \le d_n(K)_{\mathbb{C}}$. -/
theorem affineKolmogorovWidth_real_le_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    affineKolmogorovWidth ℝ K (2 * n) ≤ affineKolmogorovWidth ℂ K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  exact ENNReal.toReal_mono (eAffineKolmogorovWidth_ne_top_of_isBounded ℂ hK n)
    (eAffineKolmogorovWidth_real_le_complex K n)

/-- Complex-to-real comparison for extended linear Kolmogorov widths in `ℝ≥0∞`:
$D_{2n}(K)_{\mathbb{R}} \le D_n(K)_{\mathbb{C}}$. -/
theorem eKolmogorovWidth_real_le_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Set E) (n : ℕ) :
    eKolmogorovWidth ℝ K (2 * n) ≤ eKolmogorovWidth ℂ K n := by
  refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_
  have hV_ℝ : IsLinearSubspaceOfRankLe ℝ E (2 * n) (V.restrictScalars ℝ) :=
    rank_restrictScalars_real_le_two_mul V hV
  exact (eKolmogorovWidth_le_eWorstSetApproxError hV_ℝ).trans_eq rfl

/-- Complex-to-real comparison for linear Kolmogorov widths on bounded sets:
$D_{2n}(K)_{\mathbb{R}} \le D_n(K)_{\mathbb{C}}$. -/
theorem kolmogorovWidth_real_le_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    Metric.kolmogorovWidth ℝ K (2 * n) ≤ Metric.kolmogorovWidth ℂ K n := by
  rw [kolmogorovWidth_eq_toReal_eKolmogorovWidth,
    kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  exact ENNReal.toReal_mono (eKolmogorovWidth_ne_top_of_isBounded ℂ hK n)
    (eKolmogorovWidth_real_le_complex K n)

private lemma exists_complexSubmodule_superset_of_rank_le {E : Type*} [AddCommGroup E]
    [Module ℂ E] (V : Submodule ℝ E) {n : ℕ} (hV : Module.rank ℝ V ≤ n) :
    ∃ W : Submodule ℂ E, (V : Set E) ⊆ (W : Set E) ∧ Module.rank ℂ W ≤ n := by
  have hfinR : Module.Finite ℝ V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  let b := Module.finBasis ℝ V
  let W : Submodule ℂ E := Submodule.span ℂ (Set.range fun i ↦ (b i : E))
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have hmem : (⟨x, hx⟩ : V) ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]; trivial
    have hmem_map : x ∈ (Submodule.span ℝ (Set.range b)).map V.subtype :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [Submodule.map_span] at hmem_map
    have hrange : (⇑V.subtype '' Set.range b) = Set.range fun i ↦ (b i : E) := by
      ext y; simp
    rw [hrange] at hmem_map
    have hsub : Submodule.span ℝ (Set.range fun i ↦ (b i : E)) ≤ W.restrictScalars ℝ := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    exact hsub hmem_map
  · classical
    have hrange_fin : (Set.range fun i ↦ (b i : E)) =
        ↑(Finset.univ.image fun i ↦ (b i : E)) := by
      ext y; simp
    have hrank_le : Module.rank ℂ W ≤ ((Module.finrank ℝ V : ℕ) : Cardinal) := by
      calc
        Module.rank ℂ W ≤ Cardinal.mk (Set.range fun i ↦ (b i : E)) := rank_span_le _
        _ = ((Finset.univ.image fun i ↦ (b i : E)).card : Cardinal) := by
          rw [hrange_fin, Finset.coe_sort_coe, Cardinal.mk_coe_finset]
        _ ≤ ((Finset.univ : Finset (Fin (Module.finrank ℝ V))).card : Cardinal) := by
          exact_mod_cast Finset.card_image_le
        _ = (Module.finrank ℝ V : Cardinal) := by simp
    have hfinrankR : Module.finrank ℝ V ≤ n :=
      Nat.cast_le.mp ((Module.finrank_eq_rank ℝ V).trans_le hV)
    exact hrank_le.trans (Nat.cast_le.mpr hfinrankR)

/-- Complex-to-real upper comparison for extended affine Kolmogorov widths in `ℝ≥0∞`:
$d_n(K)_{\mathbb{C}} \le d_n(K)_{\mathbb{R}}$. -/
theorem eAffineKolmogorovWidth_complex_le_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Set E) (n : ℕ) :
    eAffineKolmogorovWidth ℂ K n ≤ eAffineKolmogorovWidth ℝ K n := by
  refine le_eAffineKolmogorovWidth_iff.mpr fun W ⟨⟨c, hc⟩, hrank⟩ ↦ ?_
  obtain ⟨V, hsub, hVrank⟩ := exists_complexSubmodule_superset_of_rank_le W.direction hrank
  let W_ℂ : AffineSubspace ℂ E := AffineSubspace.mk' c V
  have hW_sub : (W : Set E) ⊆ (W_ℂ : Set E) := by
    intro x hx
    change x -ᵥ c ∈ V
    rw [vsub_eq_sub]
    have hdir : x - c ∈ W.direction := AffineSubspace.vsub_mem_direction hx hc
    exact hsub hdir
  have hW_ℂ : IsAffineSubspaceOfRankLe ℂ E n W_ℂ := by
    refine ⟨⟨c, AffineSubspace.self_mem_mk' c V⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact hVrank
  exact (eAffineKolmogorovWidth_le_eWorstSetApproxError hW_ℂ).trans
    (eWorstSetApproxError_anti_set hW_sub)

/-- Complex-to-real upper comparison for affine Kolmogorov widths on bounded sets:
$d_n(K)_{\mathbb{C}} \le d_n(K)_{\mathbb{R}}$. -/
theorem affineKolmogorovWidth_complex_le_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    affineKolmogorovWidth ℂ K n ≤ affineKolmogorovWidth ℝ K n := by
  rw [affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth,
    affineKolmogorovWidth_eq_toReal_eAffineKolmogorovWidth]
  exact ENNReal.toReal_mono (eAffineKolmogorovWidth_ne_top_of_isBounded ℝ hK n)
    (eAffineKolmogorovWidth_complex_le_real K n)

/-- Complex-to-real upper comparison for extended linear Kolmogorov widths in `ℝ≥0∞`:
$D_n(K)_{\mathbb{C}} \le D_n(K)_{\mathbb{R}}$. -/
theorem eKolmogorovWidth_complex_le_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Set E) (n : ℕ) :
    eKolmogorovWidth ℂ K n ≤ eKolmogorovWidth ℝ K n := by
  refine le_eKolmogorovWidth_iff.mpr fun V hV ↦ ?_
  obtain ⟨W, hsub, hWrank⟩ := exists_complexSubmodule_superset_of_rank_le V hV
  exact (eKolmogorovWidth_le_eWorstSetApproxError hWrank).trans (eWorstSetApproxError_anti_set hsub)

/-- Complex-to-real upper comparison for linear Kolmogorov widths on bounded sets:
$D_n(K)_{\mathbb{C}} \le D_n(K)_{\mathbb{R}}$. -/
theorem kolmogorovWidth_complex_le_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E} (hK : Bornology.IsBounded K) (n : ℕ) :
    Metric.kolmogorovWidth ℂ K n ≤ Metric.kolmogorovWidth ℝ K n := by
  rw [kolmogorovWidth_eq_toReal_eKolmogorovWidth,
    kolmogorovWidth_eq_toReal_eKolmogorovWidth]
  exact ENNReal.toReal_mono (eKolmogorovWidth_ne_top_of_isBounded ℝ hK n)
    (eKolmogorovWidth_complex_le_real K n)

end RankSplittingAndComplex

end Papers.arxiv_2403_06029
