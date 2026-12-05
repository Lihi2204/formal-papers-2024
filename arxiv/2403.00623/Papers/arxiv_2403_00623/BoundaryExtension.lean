module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Fan, Xiaoliang Li, Shuoguo Zhang,
   Xiangyu Hu, Nikolaus A. Adams, "Analysis of the particle relaxation method for generating
   uniform particle distributions in smoothed particle hydrodynamics", arXiv:2403.00623,
   https://arxiv.org/abs/2403.00623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Basic
public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Wendland
public import Papers.arxiv_2403_00623.OptimizationFramework
public import Papers.arxiv_2403_00623.PlanarBravais

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Extension, Surface Bounding Comparison, and Nested Regions

This module formalizes Section 4 (Sections 4.1–4.2) and Appendix C of Fan, Li, Zhang, Hu, and
Adams (`arXiv:2403.00623v1`) under standard Lean axioms:

1. **Boundary compensating force and FTC quadrature identity (Section 4.1, Eqs. (24)–(27))**:
   truncated half-space mirror force `halfSpaceMirrorForce` and cutoff independence
   `halfSpaceMirrorForce_eq_of_cutoff`; FTC quadrature identity
   `integral_deriv_oneDimCompanion_Icc`; continuous compensating force
   `boundaryCompensatingForce` and its continuity, nonnegativity, interior/exterior branch
   values, and deep-interior vanishing; bounded-domain negative gradient `boundedDomainNegGradient`
   and exact coordinate gradient identification (`hasGradientAt_boundaryErrorTerm_coord`,
   `hasGradientAt_discreteTotalError_coord`, `neg_gradient_discreteTotalError_coord_eq`).
2. **Surface bounding comparison and hexagonal boundary-layer counterexample (Section 4.2,
   Eq. (28), Figs. 2–3)**: projection operator `surfaceBoundingProject`, invariance on
   $\{\phi \le -\Delta x / 2\}$, half-space boundary alignment
   `surfaceBoundingProject_halfSpace_signedDist`, and hexagonal boundary-layer wall distances
   `hexagonalFirstLayerWallDist` and `hexagonalLayerWallDist` showing
   $\sqrt{3}\Delta x / 4 < \Delta x / 2$ (`hexagonalFirstLayerWallDist_lt_half`,
   `hexagonalFirstLayerWallDist_ne_half`) and $(\sqrt{3}/4) a_{\mathrm{hex}} \ne 1/2$
   (`unitAreaHexFirstLayerDist_ne_half`).
3. **Nested multi-region decomposition (Appendix C, Fig. 15)**:
   signed distance functions `diskSignedDist` and `annulusSignedDist`, sublevel characterizations
   (`diskSignedDist_nonpos_iff`, `annulusSignedDist_nonpos_iff`), open interior disjointness
   (`nestedCircle_interior_disjoint`), and closed decomposition (`nestedCircle_union_eq_outerDisk`).

## Source correspondence

`ex_article.tex` (`arXiv:2403.00623v1`, Section 4 & Appendix C):
* Section 4.1 (Eqs. (24)–(27)):
  `halfSpaceMirrorForce`, `halfSpaceMirrorForce_eq_of_cutoff`,
  `integral_deriv_oneDimCompanion_Icc`, `boundaryCompensatingForce`,
  `continuous_boundaryCompensatingForce`, `boundaryCompensatingForce_nonneg`,
  `boundaryCompensatingForce_of_nonpos`, `boundaryCompensatingForce_of_nonneg`,
  `boundaryCompensatingForce_eq_zero_of_interior`, `boundedDomainNegGradient`,
  `hasGradientAt_boundaryErrorTerm_coord`, `hasGradientAt_discreteTotalError_coord`,
  `neg_gradient_discreteTotalError_coord_eq`.
* Section 4.2 (Eq. (28), Figs. 2–3):
  `surfaceBoundingProject`, `surfaceBoundingProject_eq_self_of_le`,
  `surfaceBoundingProject_halfSpace_signedDist`, `hexagonalFirstLayerWallDist`,
  `hexagonalLayerWallDist`, `hexagonalFirstLayerWallDist_lt_half`,
  `hexagonalFirstLayerWallDist_ne_half`, `unitAreaHexFirstLayerDist_ne_half`.
* Appendix C (Fig. 15):
  `diskSignedDist`, `annulusSignedDist`, `diskSignedDist_nonpos_iff`,
  `annulusSignedDist_nonpos_iff`, `nestedCircle_interior_disjoint`,
  `nestedCircle_union_eq_outerDisk`.
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open PaperLib
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2403_00623

/-! ### 1. Boundary compensating force and FTC quadrature identity -/

/-- Truncated half-space mirror boundary force
$-2 \sum_{k=l}^K W_1'(k\,\Delta x)\,v_0\,\tilde{v}$ on the $l$-th boundary particle layer
(finite truncation of Eq. (24) in `arXiv:2403.00623v1`). -/
noncomputable def halfSpaceMirrorForce (h : ℝ) (W : ℝ → ℝ) (dx v₀ vtilde : ℝ)
    (l : ℕ) (K : ℕ) : ℝ :=
  -2 * (∑ k ∈ Finset.Icc l K,
    deriv (RadialBasis.oneDimCompanion h W) ((k : ℝ) * dx) * v₀ * vtilde)

/-- Definitional unfolding of `halfSpaceMirrorForce`. -/
theorem halfSpaceMirrorForce_def (h : ℝ) (W : ℝ → ℝ) (dx v₀ vtilde : ℝ) (l K : ℕ) :
    halfSpaceMirrorForce h W dx v₀ vtilde l K =
      -2 * (∑ k ∈ Finset.Icc l K,
        deriv (RadialBasis.oneDimCompanion h W) ((k : ℝ) * dx) * v₀ * vtilde) :=
  rfl

private lemma sum_mirrorForce_eq_of_le_cutoff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {dx : ℝ} (hdx : 0 < dx) (v₀ vtilde : ℝ) (l K M : ℕ)
    (hKM : K ≤ M) (hK : h ≤ ((K : ℝ) + 1) * dx) :
    (∑ k ∈ Finset.Icc l K,
      deriv (RadialBasis.oneDimCompanion h W) ((k : ℝ) * dx) * v₀ * vtilde) =
    (∑ k ∈ Finset.Icc l M,
      deriv (RadialBasis.oneDimCompanion h W) ((k : ℝ) * dx) * v₀ * vtilde) := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hKM)]
  intro k hkM hkK
  simp only [Finset.mem_Icc, not_and_or, not_le] at hkM hkK
  have hgt : K < k := by
    rcases hkK with hlt | hgt
    · exact absurd hkM.1 (not_le.mpr hlt)
    · exact hgt
  have hk_ge : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
  have hr_ge : h ≤ (k : ℝ) * dx := hK.trans (mul_le_mul_of_nonneg_right hk_ge hdx.le)
  rw [RadialBasis.deriv_oneDimCompanion_eq_zero_of_le (d := d) (h := h) (W := W) hr_ge,
    zero_mul, zero_mul]

/-- Cutoff independence of `halfSpaceMirrorForce`: once $h \le (K + 1)\,\Delta x$ for
$\Delta x > 0$, the finite sum no longer depends on the upper truncation index $K$. -/
theorem halfSpaceMirrorForce_eq_of_cutoff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {dx : ℝ} (hdx : 0 < dx) (v₀ vtilde : ℝ) (l K₁ K₂ : ℕ)
    (hK₁ : h ≤ ((K₁ : ℝ) + 1) * dx) (hK₂ : h ≤ ((K₂ : ℝ) + 1) * dx) :
    halfSpaceMirrorForce h W dx v₀ vtilde l K₁ =
      halfSpaceMirrorForce h W dx v₀ vtilde l K₂ := by
  let M := max K₁ K₂
  rw [halfSpaceMirrorForce, halfSpaceMirrorForce,
    sum_mirrorForce_eq_of_le_cutoff (d := d) hdx v₀ vtilde l K₁ M (le_max_left K₁ K₂) hK₁,
    sum_mirrorForce_eq_of_le_cutoff (d := d) hdx v₀ vtilde l K₂ M (le_max_right K₁ K₂) hK₂]

/-- Fundamental-theorem quadrature identity from Section 4.1, Eq. (25):
$-2\tilde{v}\int_s^h W_1'(r)\,dr = 2 W_1(s)\tilde{v}$ for $0 \le s \le h$. -/
theorem integral_deriv_oneDimCompanion_Icc {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (vtilde : ℝ)
    {s : ℝ} (_hs0 : 0 ≤ s) (_hsh : s ≤ h) :
    -2 * vtilde * ∫ r in s..h, deriv (RadialBasis.oneDimCompanion h W) r =
      2 * RadialBasis.oneDimCompanion h W s * vtilde := by
  have hc1 : ContDiff ℝ 1 (RadialBasis.oneDimCompanion h W) :=
    RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)
  have hderiv : ∀ r ∈ Set.uIcc s h,
      HasDerivAt (RadialBasis.oneDimCompanion h W)
        (deriv (RadialBasis.oneDimCompanion h W) r) r := fun r _ ↦
    (hc1.differentiable one_ne_zero r).hasDerivAt
  have hcont_deriv : Continuous (deriv (RadialBasis.oneDimCompanion h W)) := by
    have heq : deriv (RadialBasis.oneDimCompanion h W) =
        fun r : ℝ ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          (fderiv ℝ (RadialBasis.oneDimCompanion h W) r) :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (hc1.continuous_fderiv one_ne_zero)
  have hint : IntervalIntegrable (deriv (RadialBasis.oneDimCompanion h W)) volume s h :=
    hcont_deriv.intervalIntegrable s h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    RadialBasis.oneDimCompanion_eq_zero_of_le (d := d) (h := h) (W := W) (le_refl h)]
  ring

/-- Boundary compensating force $f(-\phi(\mathbf{x})) =
2 W_1(\max\{-\phi(\mathbf{x}), 0\})\tilde{v}$ from Section 4.1, Eq. (26). -/
noncomputable def boundaryCompensatingForce {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (vtilde : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * RadialBasis.oneDimCompanion h W (max (-φ x) 0) * vtilde

/-- Definitional unfolding of `boundaryCompensatingForce`. -/
theorem boundaryCompensatingForce_def {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (vtilde : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryCompensatingForce h W φ vtilde x =
      2 * RadialBasis.oneDimCompanion h W (max (-φ x) 0) * vtilde :=
  rfl

/-- Global continuity of `boundaryCompensatingForce` across the boundary $\{\phi = 0\}$
whenever $\phi$ is continuous. -/
theorem continuous_boundaryCompensatingForce {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (vtilde : ℝ) :
    Continuous (boundaryCompensatingForce h W φ vtilde) := by
  have hw : Continuous (RadialBasis.oneDimCompanion h W) :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous
  unfold boundaryCompensatingForce
  exact (continuous_const.mul (hw.comp (hφ.neg.max continuous_const))).mul continuous_const

/-- Nonnegativity of `boundaryCompensatingForce` whenever $\tilde{v} \ge 0$. -/
theorem boundaryCompensatingForce_nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {vtilde : ℝ} (hv : 0 ≤ vtilde)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ boundaryCompensatingForce h W φ vtilde x :=
  mul_nonneg
    (mul_nonneg (by norm_num) (RadialBasis.oneDimCompanion_nonneg (d := d) (h := h) (W := W) _))
    hv

/-- Inside the domain $\mathscr{D} = \{\phi \le 0\}$, the compensating force evaluates to
$2 W_1(-\phi(\mathbf{x}))\tilde{v}$. -/
theorem boundaryCompensatingForce_of_nonpos {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (vtilde : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : φ x ≤ 0) :
    boundaryCompensatingForce h W φ vtilde x =
      2 * RadialBasis.oneDimCompanion h W (-φ x) * vtilde := by
  rw [boundaryCompensatingForce, max_eq_left (neg_nonneg.mpr hφ)]

/-- Outside the domain ($\phi(\mathbf{x}) \ge 0$), the compensating force saturates at the
constant clamping value $2 W_1(0)\tilde{v}$. -/
theorem boundaryCompensatingForce_of_nonneg {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (vtilde : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : 0 ≤ φ x) :
    boundaryCompensatingForce h W φ vtilde x =
      2 * RadialBasis.oneDimCompanion h W 0 * vtilde := by
  rw [boundaryCompensatingForce, max_eq_right (neg_nonpos.mpr hφ)]

/-- In the deep interior $\phi(\mathbf{x}) \le -h$, the compensating force vanishes identically. -/
theorem boundaryCompensatingForce_eq_zero_of_interior {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (vtilde : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : φ x ≤ -h) :
    boundaryCompensatingForce h W φ vtilde x = 0 := by
  have hh : 0 < h := RadialBasis.IsRadialMollifier.cutoff_pos (d := d) (h := h) (W := W)
  have hle : h ≤ -φ x := by linarith
  rw [boundaryCompensatingForce, max_eq_left (le_trans hh.le hle),
    RadialBasis.oneDimCompanion_eq_zero_of_le (d := d) (h := h) (W := W) hle,
    mul_zero, zero_mul]

/-- Bounded-domain negative gradient of total error from Section 4.1, Eq. (27):
$2\sum_{j \ne i} W'(\|\mathbf{x}_i - \mathbf{x}_j\|)\mathbf{e}_{ij} v_0 \tilde{v} -
f(-\phi(\mathbf{x}_i))\mathbf{n}(\mathbf{x}_i)$. -/
noncomputable def boundedDomainNegGradient {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde : ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
    (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) -
    boundaryCompensatingForce h W φ vtilde (x i) • n (x i)

/-- Definitional unfolding of `boundedDomainNegGradient`. -/
theorem boundedDomainNegGradient_def {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde : ℝ)
    (i : Fin N) :
    boundedDomainNegGradient h W φ n x v₀ vtilde i =
      ((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) -
        boundaryCompensatingForce h W φ vtilde (x i) • n (x i) :=
  rfl

private lemma hasGradientAt_add_grad {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v x : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun z ↦ f z + g z) (u + v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.add hg

private lemma hasGradientAt_neg_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f u x) :
    HasGradientAt (fun z ↦ -f z) (-u) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hf.neg

private lemma hasGradientAt_mul_const_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f u x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z * c) (c • u) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact HasFDerivAt.mul_const hf c

private lemma hasGradientAt_const_mul_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : HasGradientAt f u x) :
    HasGradientAt (fun z ↦ c * f z) (c • u) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact HasFDerivAt.const_mul hf c

private lemma hasGradientAt_sub_const_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f u x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z - c) u x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact hf.sub_const c

private lemma hasGradientAt_sum_finset {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ∀ k ∈ s, HasGradientAt (f k) (g k) x) :
    HasGradientAt (fun z ↦ ∑ k ∈ s, f k z) (∑ k ∈ s, g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasGradientAt_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact hasGradientAt_add_grad (hf a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasGradientAt_boundaryTerm_single {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (vtilde : ℝ)
    (hgrad : HasGradientAt φ n x₀) (hφ : φ x₀ < 0) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        (2 * ∫ r in max (-φ z) 0..h, RadialBasis.oneDimCompanion h W r) * vtilde)
      (boundaryCompensatingForce h W φ vtilde x₀ • n) x₀ := by
  let W₁ := RadialBasis.oneDimCompanion h W
  have hW₁_cont : Continuous W₁ :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous
  have hint_right : HasDerivAt (fun u : ℝ ↦ ∫ r in h..u, W₁ r) (W₁ (-φ x₀)) (-φ x₀) :=
    intervalIntegral.integral_hasDerivAt_right (hW₁_cont.intervalIntegrable h (-φ x₀))
      (hW₁_cont.stronglyMeasurableAtFilter _ _) hW₁_cont.continuousAt
  have hint_left : HasDerivAt (fun u : ℝ ↦ ∫ r in u..h, W₁ r) (-W₁ (-φ x₀)) (-φ x₀) := by
    have hfun : (fun u : ℝ ↦ ∫ r in u..h, W₁ r) = fun u ↦ -(∫ r in h..u, W₁ r) :=
      funext fun u ↦ intervalIntegral.integral_symm h u
    rw [hfun]; exact hint_right.neg
  have hchain : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ r in (-φ z)..h, W₁ r)
      (W₁ (-φ x₀) • n) x₀ := by
    have hf := hint_left.comp_hasFDerivAt x₀
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg_grad hgrad))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    rw [map_smul, map_neg, smul_neg, neg_smul, neg_neg]
  have hev : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ r in max (-φ z) 0..h, W₁ r) =ᶠ[𝓝 x₀]
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ r in (-φ z)..h, W₁ r) := by
    have hcont : ContinuousAt φ x₀ := (hasGradientAt_iff_hasFDerivAt.mp hgrad).continuousAt
    filter_upwards [hcont.eventually_lt continuousAt_const hφ] with z hz
    have hz' : φ z < 0 := hz
    rw [max_eq_left (neg_pos.mpr hz').le]
  have hscaled := hasGradientAt_mul_const_grad
    (hasGradientAt_const_mul_grad 2 (hchain.congr_of_eventuallyEq hev)) vtilde
  have hvec : vtilde • (2 : ℝ) • (W₁ (-φ x₀) • n) =
      boundaryCompensatingForce h W φ vtilde x₀ • n := by
    rw [boundaryCompensatingForce_of_nonpos h W vtilde hφ.le, smul_smul, smul_smul]
    congr 1; ring
  rwa [hvec] at hscaled

/-- Coordinate gradient of `boundaryErrorTerm` with respect to the $i$-th particle position on the
open interior $\{\phi(\mathbf{x}_i) < 0\}$:
$\nabla_{\mathbf{x}_i} E_{\mathrm{bdry}} = f(-\phi(\mathbf{x}_i))\,\mathbf{n}$. -/
theorem hasGradientAt_boundaryErrorTerm_coord {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (vtilde : ℝ)
    (hgrad : HasGradientAt φ n (x i)) (hφ : φ (x i) < 0) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        boundaryErrorTerm h W φ (Function.update x i z) vtilde)
      (boundaryCompensatingForce h W φ vtilde (x i) • n) (x i) := by
  have hsum : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∑ p : Fin N,
          (2 * ∫ r in max (-φ (Function.update x i z p)) 0..h,
            RadialBasis.oneDimCompanion h W r) * vtilde)
      (∑ p : Fin N,
        if p = i then boundaryCompensatingForce h W φ vtilde (x i) • n else 0) (x i) := by
    refine hasGradientAt_sum_finset Finset.univ _ _ (x i) fun p _ ↦ ?_
    by_cases hp : p = i
    · subst hp; simp only [Function.update_self, ↓reduceIte]
      exact hasGradientAt_boundaryTerm_single (d := d) (h := h) (W := W) vtilde hgrad hφ
    · simp only [hp, ↓reduceIte]
      have hconst : (fun z : EuclideanSpace ℝ (Fin d) ↦
          (2 * ∫ r in max (-φ (Function.update x i z p)) 0..h,
            RadialBasis.oneDimCompanion h W r) * vtilde) =
          fun _ ↦ (2 * ∫ r in max (-φ (x p)) 0..h,
            RadialBasis.oneDimCompanion h W r) * vtilde := by
        ext z; rw [Function.update_of_ne hp]
      rw [hconst]; exact hasGradientAt_const _ _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

private lemma hasGradientAt_pairInteraction_coord {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (v₀ vtilde : ℝ) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∑ p : Fin N, ∑ q : Fin N,
          W ‖Function.update x i z p - Function.update x i z q‖ * v₀ * vtilde)
      (-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j))) (x i) := by
  have houter : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∑ p : Fin N, ∑ q : Fin N,
          W ‖Function.update x i z p - Function.update x i z q‖ * v₀ * vtilde)
      (∑ p : Fin N, ∑ q : Fin N,
        if p = i then
          if q = i then 0
          else -(deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q)
        else if q = i then
          -(deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p)
        else 0) (x i) := by
    refine hasGradientAt_sum_finset Finset.univ _ _ (x i) fun p _ ↦
      hasGradientAt_sum_finset Finset.univ _ _ (x i) fun q _ ↦ ?_
    by_cases hp : p = i
    · subst hp
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self, sub_self, ↓reduceIte]
        exact hasGradientAt_const _ _
      · simp only [Function.update_self, Function.update_of_ne hq, hq, ↓reduceIte]
        have hg := hasGradientAt_mul_const_grad
          (hasGradientAt_mul_const_grad
            (RadialBasis.hasGradientAt_norm_sub (h := h) (W := W) (x q) (x p)) v₀) vtilde
        have hvec : vtilde • v₀ • (-deriv W ‖x p - x q‖ • RadialBasis.unitPairDir (x p) (x q)) =
            -(deriv W ‖x p - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x p) (x q) := by
          rw [smul_smul, smul_smul]; congr 1; ring
        rwa [hvec] at hg
    · by_cases hq : q = i
      · subst hq; simp only [Function.update_self, Function.update_of_ne hp, hp, ↓reduceIte]
        have hg := hasGradientAt_mul_const_grad
          (hasGradientAt_mul_const_grad
            (RadialBasis.hasGradientAt_sub_norm (h := h) (W := W) (x p) (x q)) v₀) vtilde
        have hvec : vtilde • v₀ • (deriv W ‖x p - x q‖ • RadialBasis.unitPairDir (x p) (x q)) =
            -(deriv W ‖x q - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x q) (x p) := by
          rw [norm_sub_rev (x p) (x q), RadialBasis.unitPairDir_symm (x p) (x q),
            neg_smul_neg, smul_smul, smul_smul]; congr 1; ring
        rwa [hvec] at hg
      · simp only [Function.update_of_ne hp, Function.update_of_ne hq, hp, hq, ↓reduceIte]
        exact hasGradientAt_const _ _
  have hsum_eq : (∑ p : Fin N, ∑ q : Fin N,
      if p = i then
        if q = i then (0 : EuclideanSpace ℝ (Fin d))
        else -(deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q)
      else if q = i then
        -(deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p)
      else 0) =
      -((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have h1 : (∑ j ∈ Finset.univ.erase i,
        if j = i then (0 : EuclideanSpace ℝ (Fin d))
        else -(deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) =
        ∑ j ∈ Finset.univ.erase i,
          -(deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    have h2 : (∑ j ∈ Finset.univ.erase i, ∑ q : Fin N,
        if j = i then
          if q = i then (0 : EuclideanSpace ℝ (Fin d))
          else -(deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q)
        else if q = i then
          -(deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)
        else 0) =
        ∑ j ∈ Finset.univ.erase i,
          -(deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [h1, h2, ← two_smul ℝ]
    simp_rw [neg_smul]
    rw [Finset.sum_neg_distrib, smul_neg]
  rwa [hsum_eq] at houter

/-- Exact coordinate gradient of `discreteTotalError` on $\{\phi(\mathbf{x}_i) < 0\}$:
$\nabla_{\mathbf{x}_i} E_{\mathrm{disc}} = -\text{boundedDomainNegGradient}$, matching
Section 4.1, Eq. (27) identically. -/
theorem hasGradientAt_discreteTotalError_coord {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (v₀ vtilde V : ℝ)
    (hgrad : HasGradientAt φ (n (x i)) (x i)) (hφ : φ (x i) < 0) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        discreteTotalError h W φ (Function.update x i z) v₀ vtilde V)
      (-boundedDomainNegGradient h W φ n x v₀ vtilde i) (x i) := by
  have hpair := hasGradientAt_pairInteraction_coord (d := d) (h := h) (W := W) x i v₀ vtilde
  have hbdry := hasGradientAt_boundaryErrorTerm_coord (d := d) (h := h) (W := W) x i vtilde hgrad hφ
  have htot := hasGradientAt_add_grad (hasGradientAt_sub_const_grad hpair V) hbdry
  have hvec : (-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) +
      boundaryCompensatingForce h W φ vtilde (x i) • n (x i)) =
      -boundedDomainNegGradient h W φ n x v₀ vtilde i := by
    rw [boundedDomainNegGradient]; abel
  rwa [hvec] at htot

/-- Negative Euclidean coordinate gradient $-\nabla_{\mathbf{x}_i} E_{\mathrm{disc}}$ equals
`boundedDomainNegGradient` on $\{\phi(\mathbf{x}_i) < 0\}$. -/
theorem neg_gradient_discreteTotalError_coord_eq {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (v₀ vtilde V : ℝ)
    (hgrad : HasGradientAt φ (n (x i)) (x i)) (hφ : φ (x i) < 0) :
    -gradient
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        discreteTotalError h W φ (Function.update x i z) v₀ vtilde V) (x i) =
      boundedDomainNegGradient h W φ n x v₀ vtilde i := by
  rw [(hasGradientAt_discreteTotalError_coord (h := h) x i v₀ vtilde V hgrad hφ).gradient,
    neg_neg]

/-! ### 2. Surface bounding projection and hexagonal boundary-layer counterexample -/

/-- Surface bounding projection operator from Section 4.2, Eq. (28) of `arXiv:2403.00623v1`:
projects particles with $\phi(\mathbf{r}) > -\Delta x / 2$ along the outward normal
$\mathbf{n}(\mathbf{r})$ onto $\phi = -\Delta x / 2$, leaving deeper interior particles
unchanged. -/
noncomputable def surfaceBoundingProject {d : ℕ} (dx : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if -(1 / 2 : ℝ) * dx < φ r then r - (φ r + (1 / 2 : ℝ) * dx) • n r else r

/-- Definitional unfolding of `surfaceBoundingProject`. -/
theorem surfaceBoundingProject_def {d : ℕ} (dx : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    surfaceBoundingProject dx φ n r =
      if -(1 / 2 : ℝ) * dx < φ r then r - (φ r + (1 / 2 : ℝ) * dx) • n r else r :=
  rfl

/-- Particles with $\phi(\mathbf{r}) \le -\Delta x / 2$ are fixed by `surfaceBoundingProject`. -/
theorem surfaceBoundingProject_eq_self_of_le {d : ℕ} {dx : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : EuclideanSpace ℝ (Fin d)} (hφ : φ r ≤ -(1 / 2 : ℝ) * dx) :
    surfaceBoundingProject dx φ n r = r := by
  rw [surfaceBoundingProject]
  exact ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt.mpr hφ)

/-- On a half-space $\phi(\mathbf{r}) = \langle \mathbf{r}, \mathbf{u} \rangle - c$ with unit
outward normal $\mathbf{n}(\mathbf{r}) = \mathbf{u}$ ($\|\mathbf{u}\| = 1$), any particle with
$\phi(\mathbf{r}) > -\Delta x / 2$ is mapped onto the surface-bounding layer
$\phi = -\Delta x / 2$. -/
theorem surfaceBoundingProject_halfSpace_signedDist {d : ℕ} {dx c : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_eq : ∀ r, φ r = ⟪r, u⟫ - c)
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ r, n r = u)
    {r : EuclideanSpace ℝ (Fin d)} (hgt : -(1 / 2 : ℝ) * dx < φ r) :
    φ (surfaceBoundingProject dx φ n r) = -(1 / 2 : ℝ) * dx := by
  rw [surfaceBoundingProject, ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
    hn r, hφ_eq, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
  have hru : ⟪r, u⟫ = φ r + c := by linarith [hφ_eq r]
  rw [hru]; ring

/-- Exact distance $\sqrt{3}\,\Delta x / 4$ from the first layer of a regular hexagonal lattice
to a straight wall aligned with a close-packed row (Section 4.2, Fig. 3). -/
noncomputable def hexagonalFirstLayerWallDist (dx : ℝ) : ℝ := Real.sqrt 3 * dx / 4

/-- Definitional unfolding of `hexagonalFirstLayerWallDist`. -/
theorem hexagonalFirstLayerWallDist_def (dx : ℝ) :
    hexagonalFirstLayerWallDist dx = Real.sqrt 3 * dx / 4 := rfl

/-- Exact distance $(2l - 1)(\sqrt{3}\,\Delta x / 4)$ from the $l$-th layer of a regular hexagonal
lattice to a straight wall (Section 4.2, Fig. 3). -/
noncomputable def hexagonalLayerWallDist (dx : ℝ) (l : ℕ) : ℝ :=
  (2 * (l : ℝ) - 1) * (Real.sqrt 3 * dx / 4)

/-- Definitional unfolding of `hexagonalLayerWallDist`. -/
theorem hexagonalLayerWallDist_def (dx : ℝ) (l : ℕ) :
    hexagonalLayerWallDist dx l = (2 * (l : ℝ) - 1) * (Real.sqrt 3 * dx / 4) := rfl

/-- For $l = 1$, `hexagonalLayerWallDist` reduces to `hexagonalFirstLayerWallDist`. -/
theorem hexagonalLayerWallDist_one (dx : ℝ) :
    hexagonalLayerWallDist dx 1 = hexagonalFirstLayerWallDist dx := by
  rw [hexagonalLayerWallDist, hexagonalFirstLayerWallDist]; norm_num

/-- Strict inequality $\sqrt{3}\,\Delta x / 4 < \Delta x / 2$ for every $\Delta x > 0$, proving
that the first hexagonal boundary layer lies strictly closer to the wall than the surface-bounding
target distance $\Delta x / 2$. -/
theorem hexagonalFirstLayerWallDist_lt_half {dx : ℝ} (hdx : 0 < dx) :
    hexagonalFirstLayerWallDist dx < dx / 2 := by
  rw [hexagonalFirstLayerWallDist]
  have hs3 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-- Non-equality $\sqrt{3}\,\Delta x / 4 \ne \Delta x / 2$ for every $\Delta x > 0$
(hexagonal boundary-layer counterexample to surface bounding, Section 4.2, Fig. 2). -/
theorem hexagonalFirstLayerWallDist_ne_half {dx : ℝ} (hdx : 0 < dx) :
    hexagonalFirstLayerWallDist dx ≠ dx / 2 :=
  (hexagonalFirstLayerWallDist_lt_half hdx).ne

/-- For the unit-area hexagonal lattice spacing $a_{\mathrm{hex}} = \sqrt{2/\sqrt{3}}$, the
first-layer wall distance $(\sqrt{3}/4)\,a_{\mathrm{hex}}$ is strictly distinct from $1 / 2$. -/
theorem unitAreaHexFirstLayerDist_ne_half :
    (Real.sqrt 3 / 4) * hexLatticeSpacing ≠ 1 / 2 := by
  intro heq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : ((Real.sqrt 3 / 4) * hexLatticeSpacing) ^ 2 = (3 / 8 : ℝ) / Real.sqrt 3 := by
    have h1 : ((Real.sqrt 3 / 4) * hexLatticeSpacing) ^ 2 =
        (Real.sqrt 3 ^ 2 / 16) * hexLatticeSpacing ^ 2 := by ring
    rw [h1, hs3, hexLatticeSpacing_sq]; field_simp [hs3_ne]; ring
  have h1 : ((Real.sqrt 3 / 4) * hexLatticeSpacing) ^ 2 = 1 / 4 := by rw [heq]; norm_num
  have h2 : ((3 / 8 : ℝ) / Real.sqrt 3) ^ 2 = 3 / 64 := by
    have h3 : ((3 / 8 : ℝ) / Real.sqrt 3) ^ 2 = (9 / 64) / (Real.sqrt 3 ^ 2) := by ring
    rw [h3, hs3]; norm_num
  have h4 : ((3 / 8 : ℝ) / Real.sqrt 3) ^ 2 = 1 / 16 := by rw [← hsq, h1]; norm_num
  linarith

/-! ### 3. Nested multi-region decomposition -/

/-- Signed distance function $\phi_{\mathrm{disk}}(\mathbf{x}) = \|\mathbf{x}\| - R$ of a
centered ball of radius $R$ in $\mathbb{R}^d$. -/
noncomputable def diskSignedDist {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ - R

/-- Definitional unfolding of `diskSignedDist`. -/
theorem diskSignedDist_def {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diskSignedDist R x = ‖x‖ - R := rfl

/-- Signed distance function $\phi_{\mathrm{ann}}(\mathbf{x}) =
\max\{R_s - \|\mathbf{x}\|,\, \|\mathbf{x}\| - R_l\}$ of a concentric annulus
$R_s \le \|\mathbf{x}\| \le R_l$ in $\mathbb{R}^d$ (Appendix C). -/
noncomputable def annulusSignedDist {d : ℕ} (Rs Rl : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (Rs - ‖x‖) (‖x‖ - Rl)

/-- Definitional unfolding of `annulusSignedDist`. -/
theorem annulusSignedDist_def {d : ℕ} (Rs Rl : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annulusSignedDist Rs Rl x = max (Rs - ‖x‖) (‖x‖ - Rl) := rfl

/-- Closed disk membership characterization: $\phi_{\mathrm{disk}}(\mathbf{x}) \le 0 \iff
\|\mathbf{x}\| \le R$. -/
theorem diskSignedDist_nonpos_iff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diskSignedDist R x ≤ 0 ↔ ‖x‖ ≤ R := by rw [diskSignedDist, sub_nonpos]

/-- Closed annulus membership characterization: $\phi_{\mathrm{ann}}(\mathbf{x}) \le 0 \iff
R_s \le \|\mathbf{x}\| \le R_l$. -/
theorem annulusSignedDist_nonpos_iff {d : ℕ} (Rs Rl : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annulusSignedDist Rs Rl x ≤ 0 ↔ Rs ≤ ‖x‖ ∧ ‖x‖ ≤ Rl := by
  rw [annulusSignedDist, max_le_iff, sub_nonpos, sub_nonpos]

/-- Open interior disjointness of the inner disk $\{\phi_{R_s} < 0\}$ and concentric annulus
$\{\phi_{R_s, R_l} < 0\}$ for $0 < R_s < R_l$ (Appendix C, Fig. 15). -/
theorem nestedCircle_interior_disjoint {d : ℕ} {Rs Rl : ℝ}
    (_hRs : 0 < Rs) (_hRsRl : Rs < Rl) :
    {x : EuclideanSpace ℝ (Fin d) | diskSignedDist Rs x < 0} ∩
      {x : EuclideanSpace ℝ (Fin d) | annulusSignedDist Rs Rl x < 0} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  rw [diskSignedDist, sub_lt_zero] at h1
  rw [annulusSignedDist, max_lt_iff, sub_lt_zero, sub_lt_zero] at h2
  linarith

/-- Closed region decomposition of the outer disk $\{\|\mathbf{x}\| \le R_l\}$ into the inner
disk $\{\|\mathbf{x}\| \le R_s\}$ and concentric annulus $\{R_s \le \|\mathbf{x}\| \le R_l\}$
for $0 < R_s < R_l$ (Appendix C). -/
theorem nestedCircle_union_eq_outerDisk {d : ℕ} {Rs Rl : ℝ}
    (_hRs : 0 < Rs) (hRsRl : Rs < Rl) :
    {x : EuclideanSpace ℝ (Fin d) | diskSignedDist Rs x ≤ 0} ∪
      {x : EuclideanSpace ℝ (Fin d) | annulusSignedDist Rs Rl x ≤ 0} =
      {x : EuclideanSpace ℝ (Fin d) | diskSignedDist Rl x ≤ 0} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, diskSignedDist_nonpos_iff,
    annulusSignedDist_nonpos_iff]
  refine ⟨?_, fun hR ↦ (le_or_gt ‖x‖ Rs).elim Or.inl fun hgt ↦ Or.inr ⟨hgt.le, hR⟩⟩
  rintro (h1 | ⟨_, h2⟩)
  · linarith
  · exact h2

end Papers.arxiv_2403_00623

end
