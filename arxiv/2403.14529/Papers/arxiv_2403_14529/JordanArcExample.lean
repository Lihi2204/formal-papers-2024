module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2403_14529.JordanArcBase
public import Papers.arxiv_2403_14529.PointsHull
public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Section 4: A Rectifiable Jordan Arc Smooth Away from `0` Not Finitely Polynomially Convex

Formalization of the final example of Marko Slapar, *"Polynomial convexity with degree bounds"*
(`arXiv:2403.14529v1`, `main.tex:594–682`, Figure `\label{F3}`): an explicit rectifiable simple
Jordan arc `K ⊂ ℂ` that is smooth away from `0` — both parametrically (`C^∞` with nonzero
derivative on `[0, 1] \ {1 / 2}`, up to and including the endpoints `0` and `1`), as a
boundaryless `1`-dimensional `C^∞` embedded submanifold on the interior `K \ {0, γ(0), γ(1)}`,
and via half-space boundary slice charts at `γ(0)` and `γ(1)` — yet fails to be finitely
polynomially convex because `(1 / (n : ℂ)) ∈ polyHullDeg₁ ((2 * n + 1 : ℕ) : ℕ∞) K \ K` for
every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2403_14529.arcCurve`, `Papers.arxiv_2403_14529.arcSet`: continuous,
  injective, bounded-variation parameterization $\gamma : [0, 1] \to \mathbb{C}$ and compact
  Jordan arc $K = \gamma([0, 1])$.
* `Papers.arxiv_2403_14529.contDiffWithinAt_arcCurve_and_derivWithin_ne_zero`: $\gamma$ is
  $C^\infty$ within $[0, 1]$ with nonzero derivative at every $t \in [0, 1] \setminus \{1/2\}$,
  including the endpoints $0$ and $1$.
* `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_arcSet`: $K \setminus \{0, \gamma(0),
  \gamma(1)\}$ is a $1$-dimensional $C^\infty$ embedded submanifold of $\mathbb{C}$.
* `Papers.arxiv_2403_14529.isBoundarySliceChart_arcSet_endpoints`: half-space boundary slice
  charts around $\gamma(0)$ and $\gamma(1)$ showing $K$ is smooth away from `0` up to and
  including its endpoints.
* `Papers.arxiv_2403_14529.one_div_mem_polyHullDeg₁_sdiff_arcSet`,
  `Papers.arxiv_2403_14529.not_isFinitelyPolynomiallyConvex₁_arcSet`: every $(1/n, 0)$ lies
  in $\mathcal{P}_{2n+1}(K) \setminus K$, so $K$ is not finitely polynomially convex.

## Source correspondence

In `main.tex` (Section 4, `arXiv:2403.14529v1`, lines 594–682):
* Definition of $K_n$ and $K$ (`main.tex:603–604`):
  `Papers.arxiv_2403_14529.arcRadius`, `Papers.arxiv_2403_14529.arcGapAngle`,
  `Papers.arxiv_2403_14529.arcSet`, `Papers.arxiv_2403_14529.arcSet_eq_iUnion`.
* Smoothness away from `0` and rectifiability (`main.tex:601–604, 681`):
  `Papers.arxiv_2403_14529.continuousOn_arcCurve`,
  `Papers.arxiv_2403_14529.injOn_arcCurve`,
  `Papers.arxiv_2403_14529.boundedVariationOn_arcCurve`,
  `Papers.arxiv_2403_14529.contDiffWithinAt_arcCurve_and_derivWithin_ne_zero`,
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_arcSet`,
  `Papers.arxiv_2403_14529.isBoundarySliceChart_arcSet_endpoints`.
* Main conclusion (`main.tex:681`):
  `Papers.arxiv_2403_14529.one_div_mem_polyHullDeg₁_sdiff_arcSet`,
  `Papers.arxiv_2403_14529.not_isFinitelyPolynomiallyConvex₁_arcSet`.

## Formalization Notes

None (note that `main.tex:603` defines the radius of $K_n$ as $r_n = \frac{1}{2n^2}$, which we
formalize here, whereas the TikZ code in Figure `\label{F3}` (`main.tex:609–654`) plots radii
$\frac{1}{2(n+1)^2}$ and writes `cosd(200.5)` at $n = 3$; both choices yield disjoint nested arcs
converging to $0$ and the same non-finite polynomial convexity conclusion).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff ENNReal Manifold Real

attribute [local instance] Complex.finrank_real_complex_fact

private noncomputable def upperArcPath (x : ℝ) : ℂ :=
  (x : ℂ) + (upperGraph x : ℂ) * I

/-- Continuous injective bounded-variation parameterization $\gamma : [0, 1] \to \mathbb{C}$
of Slapar's Jordan arc (`main.tex:603–604, 681`), mapping $[0, 1/2)$ onto the upper half,
$1/2$ to $0$, and $(1/2, 1]$ onto the conjugate lower half. -/
noncomputable def arcCurve (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then upperArcPath (arcRightX 1 * (1 - 2 * t))
  else starRingEnd ℂ (upperArcPath (arcRightX 1 * (2 * t - 1)))

/-- Compact rectifiable Jordan arc $K = \gamma([0, 1]) \subseteq \mathbb{C}$ (`main.tex:603`). -/
@[expose] noncomputable def arcSet : Set ℂ :=
  arcCurve '' Set.Icc 0 1

theorem arcSet_def : arcSet = arcCurve '' Set.Icc 0 1 := rfl

private lemma arcCurve_eq_upper {t : ℝ} (ht : t ≤ 1 / 2) :
    arcCurve t = upperArcPath (arcRightX 1 * (1 - 2 * t)) := by
  rw [arcCurve, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma arcCurve_eq_lower {t : ℝ} (ht : 1 / 2 ≤ t) :
    arcCurve t = starRingEnd ℂ (upperArcPath (arcRightX 1 * (2 * t - 1))) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [arcCurve, upperArcPath, upperGraph_zero]
  · rw [arcCurve, ite_eq_right_iff.mpr fun h ↦ by linarith]

theorem arcCurve_half : arcCurve (1 / 2) = 0 := by
  rw [arcCurve_eq_upper (by norm_num), upperArcPath]; norm_num [upperGraph_zero]

private lemma arcCurve_one_sub {t : ℝ} (ht : 1 / 2 ≤ t) :
    arcCurve t = starRingEnd ℂ (arcCurve (1 - t)) := by
  rw [arcCurve_eq_lower ht, arcCurve_eq_upper (by linarith)]; congr 2; ring

/-- Continuity of the Jordan arc parameterization $\gamma$ on $[0, 1]$. -/
theorem continuousOn_arcCurve : ContinuousOn arcCurve (Set.Icc 0 1) := by
  have hU : ContinuousOn upperArcPath (Set.Icc 0 (arcRightX 1)) :=
    Complex.continuous_ofReal.continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_upperGraph).mul
        continuousOn_const)
  have hr := (arcRightX_pos le_rfl).le
  have hL : ContinuousOn arcCurve (Set.Icc 0 (1 / 2)) :=
    (hU.comp (by fun_prop) fun t ht ↦
      ⟨mul_nonneg hr (by linarith [ht.2]), mul_le_of_le_one_right hr (by linarith [ht.1])⟩).congr
      fun t ht ↦ arcCurve_eq_upper ht.2
  have hR : ContinuousOn arcCurve (Set.Icc (1 / 2) 1) :=
    (Complex.continuous_conj.comp_continuousOn (hU.comp (by fun_prop) fun t ht ↦
      ⟨mul_nonneg hr (by linarith [ht.1]), mul_le_of_le_one_right hr (by linarith [ht.2])⟩)).congr
      fun t ht ↦ arcCurve_eq_lower ht.1
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc

private lemma arcCurve_im_pos {t : ℝ} (ht : t ∈ Set.Ico 0 (1 / 2)) : 0 < (arcCurve t).im := by
  rw [arcCurve_eq_upper ht.2.le, upperArcPath]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hr := arcRightX_pos le_rfl
  exact upperGraph_pos ⟨mul_pos hr (by linarith [ht.2]),
    mul_le_of_le_one_right hr.le (by linarith [ht.1])⟩

private lemma arcCurve_im_neg {t : ℝ} (ht : t ∈ Set.Ioc (1 / 2) 1) : (arcCurve t).im < 0 := by
  rw [arcCurve_one_sub ht.1.le, Complex.conj_im, neg_lt_zero]
  exact arcCurve_im_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma arcCurve_im_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) : 0 ≤ (arcCurve t).im := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [arcCurve_half, Complex.zero_im]
  · exact (arcCurve_im_pos ⟨ht.1, hlt⟩).le

private lemma arcCurve_im_nonpos {t : ℝ} (ht : t ∈ Set.Icc (1 / 2) 1) : (arcCurve t).im ≤ 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [arcCurve_half, Complex.zero_im]
  · exact (arcCurve_im_neg ⟨hgt, ht.2⟩).le

/-- Injectivity of $\gamma$ on $[0, 1]$: $K$ is a simple Jordan arc. -/
theorem injOn_arcCurve : Set.InjOn arcCurve (Set.Icc 0 1) := by
  have hr_ne : arcRightX 1 ≠ 0 := (arcRightX_pos le_rfl).ne'
  have hinj : Set.InjOn arcCurve (Set.Ico 0 (1 / 2)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hre := congrArg Complex.re heq
    rw [arcCurve_eq_upper ht₁.2.le, arcCurve_eq_upper ht₂.2.le] at hre
    simp only [upperArcPath, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    linarith [mul_left_cancel₀ hr_ne hre]
  suffices h : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      arcCurve a = arcCurve b → a = b by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases le_total t₁ t₂ with hle | hle
    · exact h t₁ t₂ ht₁ ht₂ hle heq
    · exact (h t₂ t₁ ht₂ ht₁ hle heq.symm).symm
  intro a b ha hb hab heq
  rcases lt_trichotomy a (1 / 2) with h1 | rfl | h1
  · rcases lt_or_ge b (1 / 2) with h2 | h2
    · exact hinj ⟨ha.1, h1⟩ ⟨hb.1, h2⟩ heq
    · linarith [arcCurve_im_pos ⟨ha.1, h1⟩, arcCurve_im_nonpos ⟨h2, hb.2⟩,
        congrArg Complex.im heq]
  · rcases eq_or_lt_of_le hab with rfl | h2
    · rfl
    · have him : (arcCurve (1 / 2)).im = (arcCurve b).im := congrArg Complex.im heq
      rw [arcCurve_half, Complex.zero_im] at him; linarith [arcCurve_im_neg ⟨h2, hb.2⟩]
  · rw [arcCurve_one_sub h1.le, arcCurve_one_sub (h1.le.trans hab)] at heq
    linarith [hinj ⟨by linarith [ha.2], by linarith⟩ ⟨by linarith [hb.2], by linarith⟩
      ((starRingEnd ℂ).injective heq)]

/-- Compactness of the Jordan arc $K = \gamma([0, 1]) \subseteq \mathbb{C}$. -/
theorem isCompact_arcSet : IsCompact arcSet :=
  isCompact_Icc.image_of_continuousOn continuousOn_arcCurve

private lemma eVariationOn_upperArcPath_le :
    eVariationOn upperArcPath (Set.Icc 0 (arcRightX 1)) ≤ ENNReal.ofReal (arcRightX 1 + 8) := by
  have heq : upperArcPath = (fun x : ℝ ↦ (x : ℂ)) + (fun x : ℝ ↦ (upperGraph x : ℂ) * I) := rfl
  have h1 : eVariationOn (fun x : ℝ ↦ (x : ℂ)) (Set.Icc 0 (arcRightX 1)) =
      ENNReal.ofReal (arcRightX 1) := by
    change eVariationOn ((fun x : ℝ ↦ (x : ℂ)) ∘ id) (Set.Icc 0 (arcRightX 1)) =
      ENNReal.ofReal (arcRightX 1)
    rw [eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by
      simp only [id_eq, edist_dist, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs], eVariationOn_id_Icc, sub_zero]
  have h2 : eVariationOn (fun x : ℝ ↦ (upperGraph x : ℂ) * I) (Set.Icc 0 (arcRightX 1)) =
      eVariationOn upperGraph (Set.Icc 0 (arcRightX 1)) :=
    eVariationOn.comp_eq_of_edist_eq (g := fun y : ℝ ↦ (y : ℂ) * I) fun x _ y _ ↦ by
      simp only [edist_dist, Complex.dist_eq, Real.dist_eq, ← sub_mul, norm_mul, Complex.norm_I,
        mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq, ENNReal.ofReal_add (arcRightX_pos le_rfl).le (by norm_num)]
  refine eVariationOn.add_le.trans ?_
  rw [h1, h2]; exact add_le_add le_rfl eVariationOn_upperGraph_le

/-- Rectifiability of $\gamma$ on $[0, 1]$ (`main.tex:601`):
`BoundedVariationOn arcCurve (Icc 0 1)`. -/
theorem boundedVariationOn_arcCurve : BoundedVariationOn arcCurve (Set.Icc 0 1) := by
  have hvar_split : eVariationOn arcCurve (Set.Icc 0 1) =
      eVariationOn arcCurve (Set.Icc 0 (1 / 2)) + eVariationOn arcCurve (Set.Icc (1 / 2) 1) := by
    simpa [Set.univ_inter] using (eVariationOn.Icc_add_Icc arcCurve (s := Set.univ)
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (Set.mem_univ _)).symm
  have hr := arcRightX_pos le_rfl
  let φ : ℝ → ℝ := fun t ↦ arcRightX 1 * (1 - 2 * t)
  have hleft : eVariationOn arcCurve (Set.Icc 0 (1 / 2)) =
      eVariationOn upperArcPath (Set.Icc 0 (arcRightX 1)) := by
    have him : φ '' Set.Icc 0 (1 / 2) = Set.Icc 0 (arcRightX 1) := Set.Subset.antisymm
      (by rintro _ ⟨t, ht, rfl⟩
          exact ⟨mul_nonneg hr.le (by linarith [ht.2]),
            mul_le_of_le_one_right hr.le (by linarith [ht.1])⟩)
      fun x hx ↦ ⟨(1 - x / arcRightX 1) / 2,
        ⟨by linarith [(div_le_one hr).mpr hx.2], by linarith [div_nonneg hx.1 hr.le]⟩,
        by dsimp [φ]; field_simp [hr.ne']; ring⟩
    rw [eVariationOn.congr (f := arcCurve) (g := upperArcPath ∘ φ) (s := Set.Icc 0 (1 / 2))
        (fun t ht ↦ arcCurve_eq_upper ht.2),
      eVariationOn.comp_eq_of_antitoneOn upperArcPath φ
        (fun t₁ _ t₂ _ h12 ↦ by dsimp [φ]; nlinarith), him]
  let ψ : ℝ → ℝ := fun t ↦ arcRightX 1 * (2 * t - 1)
  have hright : eVariationOn arcCurve (Set.Icc (1 / 2) 1) =
      eVariationOn upperArcPath (Set.Icc 0 (arcRightX 1)) := by
    have hed : eVariationOn (starRingEnd ℂ ∘ (upperArcPath ∘ ψ)) (Set.Icc (1 / 2) 1) =
        eVariationOn (upperArcPath ∘ ψ) (Set.Icc (1 / 2) 1) :=
      eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by
        simp [edist_dist, Complex.dist_eq, ← map_sub]
    have him : ψ '' Set.Icc (1 / 2) 1 = Set.Icc 0 (arcRightX 1) := Set.Subset.antisymm
      (by rintro _ ⟨t, ht, rfl⟩
          exact ⟨mul_nonneg hr.le (by linarith [ht.1]),
            mul_le_of_le_one_right hr.le (by linarith [ht.2])⟩)
      fun x hx ↦ ⟨(1 + x / arcRightX 1) / 2,
        ⟨by linarith [div_nonneg hx.1 hr.le], by linarith [(div_le_one hr).mpr hx.2]⟩,
        by dsimp [ψ]; field_simp [hr.ne']; ring⟩
    rw [eVariationOn.congr (f := arcCurve) (g := starRingEnd ℂ ∘ (upperArcPath ∘ ψ))
        (s := Set.Icc (1 / 2) 1) (fun t ht ↦ arcCurve_eq_lower ht.1), hed,
      eVariationOn.comp_eq_of_monotoneOn upperArcPath ψ
        (fun t₁ _ t₂ _ h12 ↦ by dsimp [ψ]; nlinarith), him]
  have hlt : eVariationOn arcCurve (Set.Icc 0 1) < (⊤ : ℝ≥0∞) := by
    rw [hvar_split, hleft, hright]
    exact (add_le_add eVariationOn_upperArcPath_le eVariationOn_upperArcPath_le).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  exact hlt.ne

/-- The $n$-th symmetric pair of circular arcs $K_n \subseteq \mathbb{C}$ (`main.tex:603`). -/
@[expose] noncomputable def circleArc (n : ℕ) : Set ℂ :=
  {z | ∃ θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n) ∪
      Set.Icc (π + arcGapAngle n) (2 * π - arcGapAngle n),
    z = (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I)}

theorem circleArc_def (n : ℕ) :
    circleArc n = {z | ∃ θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n) ∪
      Set.Icc (π + arcGapAngle n) (2 * π - arcGapAngle n),
    z = (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I)} := rfl

/-- The $n$-th upper smooth connecting arc $\gamma_n^+$ joining $K_n$ and $K_{n+1}$
(`main.tex:603–604`). -/
noncomputable def upperBridgeArc (n : ℕ) : Set ℂ :=
  upperArcPath '' Set.Icc (arcRightX (n + 1)) (arcLeftX n)

/-- The $n$-th lower smooth connecting arc $\gamma_n^-$ joining $K_n$ and $K_{n+1}$
(`main.tex:603–604`). -/
noncomputable def lowerBridgeArc (n : ℕ) : Set ℂ :=
  starRingEnd ℂ '' upperBridgeArc n

private lemma mem_arcSet_of_upperArcPath {x : ℝ} (hx : x ∈ Set.Icc 0 (arcRightX 1)) :
    upperArcPath x ∈ arcSet := by
  have hr := arcRightX_pos le_rfl
  refine ⟨(1 - x / arcRightX 1) / 2,
    ⟨by linarith [(div_le_one hr).mpr hx.2], by linarith [div_nonneg hx.1 hr.le]⟩, ?_⟩
  rw [arcCurve_eq_upper (by linarith [div_nonneg hx.1 hr.le])]
  congr 1; field_simp [hr.ne']; ring

private lemma conj_upperArcPath_mem_arcSet {x : ℝ} (hx : x ∈ Set.Icc 0 (arcRightX 1)) :
    starRingEnd ℂ (upperArcPath x) ∈ arcSet := by
  have hr := arcRightX_pos le_rfl
  refine ⟨(1 + x / arcRightX 1) / 2,
    ⟨by linarith [div_nonneg hx.1 hr.le], by linarith [(div_le_one hr).mpr hx.2]⟩, ?_⟩
  rw [arcCurve_eq_lower (by linarith [div_nonneg hx.1 hr.le])]
  congr 2; field_simp [hr.ne']; ring

private lemma circle_arc_x_mem {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n)) :
    1 / (n : ℝ) + arcRadius n * Real.cos θ ∈ Set.Icc (arcLeftX n) (arcRightX n) := by
  have h0 : 0 ≤ arcGapAngle n := (arcGapAngle_pos n).le
  have hpi : π - arcGapAngle n ≤ π := by linarith [arcGapAngle_pos n]
  have h0pi : θ ∈ Set.Icc 0 π := ⟨h0.trans hθ.1, hθ.2.trans hpi⟩
  have h1 : Real.cos (π - arcGapAngle n) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn h0pi
      ⟨by linarith [arcGapAngle_le_pi_div_four hn, Real.pi_pos], hpi⟩ hθ.2
  have h2 : Real.cos θ ≤ Real.cos (arcGapAngle n) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨h0, (arcGapAngle_le_pi_div_four hn).trans (by linarith [Real.pi_pos])⟩ h0pi hθ.1
  rw [Real.cos_pi_sub] at h1; rw [arcLeftX_def, arcRightX_def]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 (arcRadius_pos hn).le],
    by linarith [mul_le_mul_of_nonneg_left h2 (arcRadius_pos hn).le]⟩

private lemma circle_point_eq_upperArcPath {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n)) :
    (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I) =
      upperArcPath (1 / (n : ℝ) + arcRadius n * Real.cos θ) := by
  have hmem := circle_arc_x_mem hn hθ
  have hsin := upperCircle_eq_sin hn
    ⟨(arcGapAngle_pos n).le.trans hθ.1, hθ.2.trans (by linarith [arcGapAngle_pos n])⟩
  rw [upperArcPath, upperGraph_eq_upperCircle_Icc hn hmem, hsin, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma upperCircle_point_eq_exp {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (arcLeftX n) (arcRightX n)) :
    ∃ θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n),
      upperArcPath x = (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  have hr := arcRadius_pos hn
  have hle : |x - 1 / (n : ℝ)| ≤ arcRadius n * Real.cos (arcGapAngle n) := by
    rw [arcLeftX_def, arcRightX_def] at hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_mem : (x - 1 / (n : ℝ)) / arcRadius n ∈
      Set.Icc (-Real.cos (arcGapAngle n)) (Real.cos (arcGapAngle n)) :=
    ⟨(le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hle).1]),
      (div_le_iff₀ hr).mpr (by linarith [(abs_le.mp hle).2])⟩
  have hcos_neg11 : (x - 1 / (n : ℝ)) / arcRadius n ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hcos_mem.1, Real.cos_le_one (arcGapAngle n)],
      by linarith [hcos_mem.2, Real.cos_le_one (arcGapAngle n)]⟩
  let θ := Real.arccos ((x - 1 / (n : ℝ)) / arcRadius n)
  have hα_mem : arcGapAngle n ∈ Set.Icc 0 π :=
    ⟨(arcGapAngle_pos n).le, (arcGapAngle_le_pi_div_four hn).trans (by linarith [Real.pi_pos])⟩
  have hθ_ge : arcGapAngle n ≤ θ := by
    rw [← Real.arccos_cos hα_mem.1 hα_mem.2]; exact Real.arccos_le_arccos hcos_mem.2
  have hθ_le : θ ≤ π - arcGapAngle n := by
    rw [← Real.arccos_cos (x := π - arcGapAngle n)
        (by linarith [hα_mem.2]) (by linarith [hα_mem.1]), Real.cos_pi_sub]
    exact Real.arccos_le_arccos hcos_mem.1
  refine ⟨θ, ⟨hθ_ge, hθ_le⟩, ?_⟩
  rw [show x = 1 / (n : ℝ) + arcRadius n * Real.cos θ by
    rw [Real.cos_arccos hcos_neg11.1 hcos_neg11.2, mul_div_cancel₀ _ hr.ne']; ring]
  exact (circle_point_eq_upperArcPath hn ⟨hθ_ge, hθ_le⟩).symm

private lemma conj_circle_point {n : ℕ} (θ : ℝ) :
    starRingEnd ℂ ((1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp (((2 * π - θ : ℝ) : ℂ) * I) := by
  have hexp : starRingEnd ℂ (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp (((2 * π - θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [show ((2 * (π : ℂ) - (θ : ℂ)) * I) = 2 * π * I + ((θ : ℂ) * -I) by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  simp only [map_add, map_div₀, map_one, conj_natCast, map_mul, Complex.conj_ofReal, hexp]

private lemma conj_mem_circleArc {n : ℕ} {z : ℂ} (hz : z ∈ circleArc n) :
    starRingEnd ℂ z ∈ circleArc n := by
  obtain ⟨θ, hθ | hθ, rfl⟩ := hz
  · exact ⟨2 * π - θ, Or.inr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, conj_circle_point θ⟩
  · exact ⟨2 * π - θ, Or.inl ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, conj_circle_point θ⟩

private lemma upperArcPath_mem_iUnion {x : ℝ} (hx : x ∈ Set.Ioc 0 (arcRightX 1)) :
    upperArcPath x ∈ (⋃ n ∈ Set.Ici 1, circleArc n) ∪
      (⋃ n ∈ Set.Ici 1, upperBridgeArc n) := by
  obtain ⟨n, hn, hmem⟩ := exists_upperSlot_mem_Ioc hx
  rcases le_or_gt (arcLeftX n) x with hleft | hleft
  · obtain ⟨θ, hθ, heq⟩ := upperCircle_point_eq_exp hn ⟨hleft, hmem.2⟩
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn, θ, Or.inl hθ, heq⟩)
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, x, ⟨hmem.1.le, hleft.le⟩, rfl⟩)

/-- Exact set-theoretic decomposition `main.tex:603` of $K = \gamma([0, 1])$:
$K = \bigcup_{n \ge 1} K_n \cup \bigcup_{n \ge 1} (\gamma_n^- \cup \gamma_n^+) \cup \{0\}$. -/
theorem arcSet_eq_iUnion :
    arcSet = (⋃ n ∈ Set.Ici 1, circleArc n) ∪
      (⋃ n ∈ Set.Ici 1, upperBridgeArc n ∪ lowerBridgeArc n) ∪ {0} := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    have hr := arcRightX_pos le_rfl
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hx : arcRightX 1 * (1 - 2 * t) ∈ Set.Ioc 0 (arcRightX 1) :=
        ⟨mul_pos hr (by linarith), mul_le_of_le_one_right hr.le (by linarith [ht.1])⟩
      rw [arcCurve_eq_upper hlt.le]
      rcases upperArcPath_mem_iUnion hx with h | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨n, hn, hx'⟩ := Set.mem_iUnion₂.mp h
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Or.inl hx'⟩))
    · right; exact Set.mem_singleton_iff.mpr arcCurve_half
    · have hx : arcRightX 1 * (2 * t - 1) ∈ Set.Ioc 0 (arcRightX 1) :=
        ⟨mul_pos hr (by linarith), mul_le_of_le_one_right hr.le (by linarith [ht.2])⟩
      rw [arcCurve_eq_lower hgt.le]
      rcases upperArcPath_mem_iUnion hx with h | h
      · obtain ⟨n, hn, hz⟩ := Set.mem_iUnion₂.mp h
        exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn, conj_mem_circleArc hz⟩))
      · obtain ⟨n, hn, hx'⟩ := Set.mem_iUnion₂.mp h
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨_, hx', rfl⟩⟩))
  · rintro ((hz | hz) | hz)
    · obtain ⟨n, hn, θ, hθ | hθ, rfl⟩ := Set.mem_iUnion₂.mp hz
      · rw [circle_point_eq_upperArcPath hn hθ]
        have hmem := circle_arc_x_mem hn hθ
        exact mem_arcSet_of_upperArcPath ⟨(arcLeftX_pos hn).le.trans hmem.1,
          hmem.2.trans (arcRightX_anti le_rfl hn)⟩
      · have hφ : 2 * π - θ ∈ Set.Icc (arcGapAngle n) (π - arcGapAngle n) :=
          ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
        have hmem := circle_arc_x_mem hn hφ
        rw [show (1 / (n : ℂ)) + (arcRadius n : ℂ) * Complex.exp ((θ : ℂ) * I) =
            starRingEnd ℂ (upperArcPath (1 / (n : ℝ) + arcRadius n * Real.cos (2 * π - θ))) by
          rw [← circle_point_eq_upperArcPath hn hφ, conj_circle_point]
          congr 4; push_cast; ring]
        exact conj_upperArcPath_mem_arcSet ⟨(arcLeftX_pos hn).le.trans hmem.1,
          hmem.2.trans (arcRightX_anti le_rfl hn)⟩
    · obtain ⟨n, hn, hz | hz⟩ := Set.mem_iUnion₂.mp hz
      · obtain ⟨x, hx, rfl⟩ := hz
        exact mem_arcSet_of_upperArcPath ⟨(arcRightX_pos (by omega)).le.trans hx.1,
          hx.2.trans ((arcLeftX_lt_arcRightX hn).le.trans (arcRightX_anti le_rfl hn))⟩
      · obtain ⟨u, ⟨x, hx, rfl⟩, rfl⟩ := hz
        exact conj_upperArcPath_mem_arcSet ⟨(arcRightX_pos (by omega)).le.trans hx.1,
          hx.2.trans ((arcLeftX_lt_arcRightX hn).le.trans (arcRightX_anti le_rfl hn))⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, arcCurve_half⟩

/-! ### Section 4.4: `C^∞` Smoothness Away from `0` (Parametric, Interior, and Endpoints) -/

private lemma contDiffAt_upperArcPath {x : ℝ} (hx : x ∈ Set.Ioo 0 (arcRightX 1)) :
    ContDiffAt ℝ ∞ upperArcPath x := by
  obtain ⟨W, hW_open, hxW, -, g, hg_cd, heq⟩ := upperGraph_local_contDiffOn hx
  have hup : ContDiffAt ℝ ∞ upperGraph x :=
    (hg_cd.contDiffAt (hW_open.mem_nhds hxW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds hxW) heq)
  exact Complex.ofRealCLM.contDiff.contDiffAt.add
    (((Complex.ofRealCLM.contDiff.contDiffAt).comp x hup).mul contDiffAt_const)

/-- Parametric $C^\infty$ smoothness of $\gamma$ on the open interior $(0, 1) \setminus \{1/2\}$
(`main.tex:681`). -/
theorem contDiffAt_arcCurve {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1 \ {1 / 2}) :
    ContDiffAt ℝ ∞ arcCurve t := by
  have hr := arcRightX_pos le_rfl
  rcases lt_or_gt_of_ne ht.2 with hlt | hgt
  · have hx : arcRightX 1 * (1 - 2 * t) ∈ Set.Ioo 0 (arcRightX 1) :=
      ⟨mul_pos hr (by linarith), mul_lt_of_lt_one_right hr (by linarith [ht.1.1])⟩
    have hφ : ContDiffAt ℝ ∞ (fun s : ℝ ↦ arcRightX 1 * (1 - 2 * s)) t :=
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (upperArcPath ∘ fun s ↦ arcRightX 1 * (1 - 2 * s)) t :=
      (contDiffAt_upperArcPath hx).comp t hφ
    exact hcomp.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact arcCurve_eq_upper (le_of_lt hs))
  · have hx : arcRightX 1 * (2 * t - 1) ∈ Set.Ioo 0 (arcRightX 1) :=
      ⟨mul_pos hr (by linarith), mul_lt_of_lt_one_right hr (by linarith [ht.1.2])⟩
    have hψ : ContDiffAt ℝ ∞ (fun s : ℝ ↦ arcRightX 1 * (2 * s - 1)) t :=
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
    have hcomp : ContDiffAt ℝ ∞
        (starRingEnd ℂ ∘ (upperArcPath ∘ fun s ↦ arcRightX 1 * (2 * s - 1))) t :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp t
        ((contDiffAt_upperArcPath hx).comp t hψ)
    exact hcomp.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact arcCurve_eq_lower (le_of_lt hs))

/-- Parametric $C^\infty$ smoothness and nonvanishing derivative of $\gamma$ on
$[0, 1] \setminus \{1/2\}$, up to and including both endpoints `0` and `1` (`main.tex:681`). -/
theorem contDiffWithinAt_arcCurve_and_derivWithin_ne_zero :
    ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {1 / 2},
      ContDiffWithinAt ℝ ∞ arcCurve (Set.Icc 0 1) t ∧
        derivWithin arcCurve (Set.Icc 0 1) t ≠ 0 := by
  intro t ht
  have hr := arcRightX_pos le_rfl
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 1) t :=
    uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht.1
  rcases lt_or_gt_of_ne ht.2 with hlt | hgt
  · let φ : ℝ → ℝ := fun s ↦ arcRightX 1 * (1 - 2 * s)
    let S : Set ℝ := Set.Icc 0 1 ∩ Set.Iio (1 / 2)
    have hφ_mem : φ t ∈ Set.Ioc 0 (arcRightX 1) :=
      ⟨mul_pos hr (by linarith), mul_le_of_le_one_right hr.le (by linarith [ht.1.1])⟩
    have hmaps : Set.MapsTo φ S (Set.Icc 0 (arcRightX 1)) := fun s hs ↦
      ⟨mul_nonneg hr.le (by linarith [Set.mem_Iio.mp hs.2]),
        mul_le_of_le_one_right hr.le (by linarith [hs.1.1])⟩
    have hup_cd : ContDiffWithinAt ℝ ∞ (fun x ↦ (upperGraph x : ℂ)) (Set.Icc 0 (arcRightX 1))
        (φ t) :=
      Complex.ofRealCLM.contDiff.contDiffWithinAt.comp (φ t)
        (contDiffWithinAt_upperGraph hφ_mem) (Set.mapsTo_univ _ _)
    have hcomp : ContDiffWithinAt ℝ ∞ (upperArcPath ∘ φ) S t :=
      (Complex.ofRealCLM.contDiff.contDiffWithinAt.comp t
        ((by fun_prop : ContDiff ℝ ∞ φ).contDiffWithinAt) (Set.mapsTo_univ _ _)).add
        ((hup_cd.comp t ((by fun_prop : ContDiff ℝ ∞ φ).contDiffWithinAt) hmaps).mul
          contDiffWithinAt_const)
    have hcd_S : ContDiffWithinAt ℝ ∞ arcCurve S t :=
      hcomp.congr (fun s hs ↦ arcCurve_eq_upper hs.2.le) (arcCurve_eq_upper hlt.le)
    have hcd : ContDiffWithinAt ℝ ∞ arcCurve (Set.Icc 0 1) t :=
      (contDiffWithinAt_inter (isOpen_Iio.mem_nhds hlt)).mp hcd_S
    have hhas_re : HasDerivWithinAt (fun s ↦ (arcCurve s).re)
        (derivWithin arcCurve (Set.Icc 0 1) t).re (Set.Icc 0 1) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hcd.differentiableWithinAt (by simp)).hasDerivWithinAt
    have hφ_has : HasDerivAt φ (-2 * arcRightX 1) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
        (arcRightX 1)
      simpa [φ, mul_comm, mul_left_comm, mul_assoc] using h1.congr_deriv (by ring)
    have hev_re : (fun s ↦ (arcCurve s).re) =ᶠ[𝓝[Set.Icc 0 1] t] φ := by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))]
        with s hs
      rw [arcCurve_eq_upper hs.2.le, upperArcPath]
      simp [φ]
    have hderiv_re : (derivWithin arcCurve (Set.Icc 0 1) t).re = -2 * arcRightX 1 :=
      (hhas_re.derivWithin huniq).symm.trans
        ((hφ_has.hasDerivWithinAt.congr_of_eventuallyEq hev_re
          (by rw [arcCurve_eq_upper hlt.le, upperArcPath]; simp [φ])).derivWithin huniq)
    refine ⟨hcd, fun h0 ↦ ?_⟩
    have hre0 := congrArg Complex.re h0
    rw [hderiv_re, Complex.zero_re] at hre0; linarith
  · let ψ : ℝ → ℝ := fun s ↦ arcRightX 1 * (2 * s - 1)
    let S : Set ℝ := Set.Icc 0 1 ∩ Set.Ioi (1 / 2)
    have hψ_mem : ψ t ∈ Set.Ioc 0 (arcRightX 1) :=
      ⟨mul_pos hr (by linarith), mul_le_of_le_one_right hr.le (by linarith [ht.1.2])⟩
    have hmaps : Set.MapsTo ψ S (Set.Icc 0 (arcRightX 1)) := fun s hs ↦
      ⟨mul_nonneg hr.le (by linarith [Set.mem_Ioi.mp hs.2]),
        mul_le_of_le_one_right hr.le (by linarith [hs.1.2])⟩
    have hup_cd : ContDiffWithinAt ℝ ∞ (fun x ↦ (upperGraph x : ℂ)) (Set.Icc 0 (arcRightX 1))
        (ψ t) :=
      Complex.ofRealCLM.contDiff.contDiffWithinAt.comp (ψ t)
        (contDiffWithinAt_upperGraph hψ_mem) (Set.mapsTo_univ _ _)
    have hpath : ContDiffWithinAt ℝ ∞ (upperArcPath ∘ ψ) S t :=
      (Complex.ofRealCLM.contDiff.contDiffWithinAt.comp t
        ((by fun_prop : ContDiff ℝ ∞ ψ).contDiffWithinAt) (Set.mapsTo_univ _ _)).add
        ((hup_cd.comp t ((by fun_prop : ContDiff ℝ ∞ ψ).contDiffWithinAt) hmaps).mul
          contDiffWithinAt_const)
    have hcomp : ContDiffWithinAt ℝ ∞ (starRingEnd ℂ ∘ (upperArcPath ∘ ψ)) S t :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffWithinAt.comp t hpath
        (Set.mapsTo_univ _ _)
    have hcd_S : ContDiffWithinAt ℝ ∞ arcCurve S t :=
      hcomp.congr (fun s hs ↦ arcCurve_eq_lower hs.2.le) (arcCurve_eq_lower hgt.le)
    have hcd : ContDiffWithinAt ℝ ∞ arcCurve (Set.Icc 0 1) t :=
      (contDiffWithinAt_inter (isOpen_Ioi.mem_nhds hgt)).mp hcd_S
    have hhas_re : HasDerivWithinAt (fun s ↦ (arcCurve s).re)
        (derivWithin arcCurve (Set.Icc 0 1) t).re (Set.Icc 0 1) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hcd.differentiableWithinAt (by simp)).hasDerivWithinAt
    have hψ_has : HasDerivAt ψ (2 * arcRightX 1) t := by
      have h1 := (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (1 : ℝ))).const_mul
        (arcRightX 1)
      simpa [ψ, mul_comm, mul_left_comm, mul_assoc] using h1.congr_deriv (by ring)
    have hev_re : (fun s ↦ (arcCurve s).re) =ᶠ[𝓝[Set.Icc 0 1] t] ψ := by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))]
        with s hs
      rw [arcCurve_eq_lower hs.2.le, Complex.conj_re, upperArcPath]
      simp [ψ]
    have hderiv_re : (derivWithin arcCurve (Set.Icc 0 1) t).re = 2 * arcRightX 1 :=
      (hhas_re.derivWithin huniq).symm.trans
        ((hψ_has.hasDerivWithinAt.congr_of_eventuallyEq hev_re
          (by rw [arcCurve_eq_lower hgt.le, Complex.conj_re, upperArcPath]; simp [ψ])).derivWithin
            huniq)
    refine ⟨hcd, fun h0 ↦ ?_⟩
    have hre0 := congrArg Complex.re h0
    rw [hderiv_re, Complex.zero_re] at hre0; linarith

private lemma local_submersion_of_upperGraph (y : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (arcRightX 1))
    (up : Bool) (hy : y = if up then upperArcPath x else starRingEnd ℂ (upperArcPath x)) :
    ∃ (U : Set ℂ) (G : ℂ → (Fin (Module.finrank ℝ ℂ - 1) → ℝ)),
      IsOpen U ∧ y ∈ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (Module.finrank ℝ ℂ - 1) → ℝ) ∞ G U ∧
      (arcSet \ {0, arcCurve 0, arcCurve 1}) ∩ U = {w ∈ U | G w = 0} ∧
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (Module.finrank ℝ ℂ - 1) → ℝ) G y) := by
  let m := Module.finrank ℝ ℂ - 1
  have hm_eq : m = 1 := by simp [m, Complex.finrank_real_complex]
  let i₀ : Fin m := ⟨0, by omega⟩; have hi₀ : ∀ i : Fin m, i = i₀ := fun i ↦ Fin.ext (by omega)
  let sgn : ℝ := if up then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by cases up <;> norm_num [sgn]
  obtain ⟨W, hW_open, hxW, hW_sub, g, hg_cd, heq⟩ := upperGraph_local_contDiffOn hx
  let U : Set ℂ := {w : ℂ | w.re ∈ W ∧ 0 < sgn * w.im}
  let G : ℂ → (Fin m → ℝ) := fun w _ ↦ w.im - sgn * g w.re
  have hU_open : IsOpen U := (hW_open.preimage Complex.continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hy_re : y.re = x := by cases up <;> simp [hy, upperArcPath]
  have hy_im : y.im = sgn * upperGraph x := by cases up <;> simp [hy, sgn, upperArcPath]
  have hyU : y ∈ U := ⟨hy_re ▸ hxW,
    by rw [hy_im, ← mul_assoc, hsgn_sq, one_mul]; exact upperGraph_pos ⟨hx.1, hx.2.le⟩⟩
  have hG_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℝ) ∞ G U := by
    rw [contMDiffOn_iff_contDiffOn, contDiffOn_pi]; intro _
    exact Complex.imCLM.contDiff.contDiffOn.sub (contDiff_const.contDiffOn.mul
      (hg_cd.comp Complex.reCLM.contDiff.contDiffOn fun _ hw ↦ hw.1))
  have hZU : (arcSet \ {0, arcCurve 0, arcCurve 1}) ∩ U = {w ∈ U | G w = 0} := by
    ext w; constructor
    · rintro ⟨⟨⟨s, hs, hsw⟩, _⟩, hwU⟩
      refine ⟨hwU, funext fun _ ↦ ?_⟩
      cases up
      · have hs_gt : 1 / 2 < s := by
          by_contra! hle
          have := arcCurve_im_nonneg ⟨hs.1, hle⟩
          rw [hsw] at this; dsimp [U, sgn] at hwU; linarith [hwU.2]
        have hre : w.re = arcRightX 1 * (2 * s - 1) := by
          rw [← hsw, arcCurve_eq_lower hs_gt.le]; simp [upperArcPath]
        rw [← hsw, arcCurve_eq_lower hs_gt.le, ← hre]
        dsimp [sgn, G]; simp [upperArcPath, heq hwU.1]
      · have hs_lt : s < 1 / 2 := by
          by_contra! hge
          have := arcCurve_im_nonpos ⟨hge, hs.2⟩
          rw [hsw] at this; dsimp [U, sgn] at hwU; linarith [hwU.2]
        have hre : w.re = arcRightX 1 * (1 - 2 * s) := by
          rw [← hsw, arcCurve_eq_upper hs_lt.le]; simp [upperArcPath]
        rw [← hsw, arcCurve_eq_upper hs_lt.le, ← hre]
        dsimp [sgn, G]; simp [upperArcPath, heq hwU.1]
    · rintro ⟨hwU, hGw⟩
      have hwW : w.re ∈ Set.Ioo 0 (arcRightX 1) := hW_sub hwU.1
      have hgw : w.im = sgn * upperGraph w.re := by
        have h0 := congrFun hGw i₀; dsimp [G] at h0; rw [sub_eq_zero.mp h0, heq hwU.1]
      have hw_mem : w ∈ arcSet := by
        cases up
        · have : w = starRingEnd ℂ (upperArcPath w.re) :=
            Complex.ext (by simp [upperArcPath]) (by simp [upperArcPath, hgw, sgn])
          rw [this]; exact conj_upperArcPath_mem_arcSet ⟨hwW.1.le, hwW.2.le⟩
        · have : w = upperArcPath w.re :=
            Complex.ext (by simp [upperArcPath]) (by simp [upperArcPath, hgw, sgn])
          rw [this]; exact mem_arcSet_of_upperArcPath ⟨hwW.1.le, hwW.2.le⟩
      refine ⟨⟨hw_mem, ?_⟩, hwU⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      have hre0 : (arcCurve 0).re = arcRightX 1 := by
        rw [arcCurve_eq_upper (by norm_num)]; simp [upperArcPath]
      have hre1 : (arcCurve 1).re = arcRightX 1 := by
        rw [arcCurve_one_sub (by norm_num), sub_self, arcCurve_eq_upper (by norm_num)]
        simp [upperArcPath]
      exact ⟨fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hwW.1],
        fun h0 ↦ by linarith [hwW.2, hre0, congrArg Complex.re h0],
        fun h1 ↦ by linarith [hwW.2, hre1, congrArg Complex.re h1]⟩
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℝ) G y) := by
    have hg_diff : DifferentiableAt ℝ g y.re :=
      (hg_cd.contDiffAt (hW_open.mem_nhds (hy_re ▸ hxW))).differentiableAt (by simp)
    let D : ℂ →L[ℝ] ℝ := Complex.imCLM - (sgn * deriv g y.re) • Complex.reCLM
    have hhas : HasFDerivAt G (ContinuousLinearMap.pi fun _ ↦ D) y := by
      rw [hasFDerivAt_pi]; intro _
      exact Complex.imCLM.hasFDerivAt.sub (by
        simpa [smul_smul] using (hg_diff.hasDerivAt.comp_hasFDerivAt y
          Complex.reCLM.hasFDerivAt).const_mul sgn)
    intro v; refine ⟨(v i₀) • Complex.I, ?_⟩
    rw [hhas.hasMFDerivAt.mfderiv]
    change (ContinuousLinearMap.pi fun _ ↦ D) ((v i₀) • Complex.I) = v
    funext i; rw [hi₀ i]; simp [D, Complex.reCLM_apply, Complex.imCLM_apply]
  exact ⟨U, G, hU_open, hyU, hG_cd, hZU, hsurj⟩

/-- The interior $K \setminus \{0, \gamma(0), \gamma(1)\}$ is a boundaryless $1$-dimensional
$C^\infty$ embedded submanifold of $\mathbb{C}$ (`main.tex:681`); together with
`contDiffWithinAt_arcCurve_and_derivWithin_ne_zero` and `isBoundarySliceChart_arcSet_endpoints`,
$K$ is smooth everywhere away from `0`. -/
theorem isEmbeddedSubmanifold_arcSet :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℂ) ∞ 1 (arcSet \ {0, arcCurve 0, arcCurve 1}) := by
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := 𝓘(ℝ, ℂ)) (r := ∞)
    (d := 1) (WithTop.coe_le_coe.mpr le_top)
    (by rw [Complex.finrank_real_complex]; norm_num) fun y hy ↦ ?_
  obtain ⟨⟨t, ht, rfl⟩, hy_ne⟩ := hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_ne
  have ht0 : t ≠ 0 := fun h ↦ hy_ne.2.1 (by rw [h])
  have ht1 : t ≠ 1 := fun h ↦ hy_ne.2.2 (by rw [h])
  have hthalf : t ≠ 1 / 2 := fun h ↦ hy_ne.1 (by rw [h, arcCurve_half])
  have hr := arcRightX_pos le_rfl
  rcases lt_or_gt_of_ne hthalf with ht_lt | ht_gt
  · have ht_ioo : t ∈ Set.Ioo 0 (1 / 2) := ⟨lt_of_le_of_ne ht.1 ht0.symm, ht_lt⟩
    exact local_submersion_of_upperGraph (arcCurve t) (x := arcRightX 1 * (1 - 2 * t))
      ⟨mul_pos hr (by linarith [ht_ioo.2]), mul_lt_of_lt_one_right hr (by linarith [ht_ioo.1])⟩
      true (by simp [arcCurve_eq_upper ht_lt.le])
  · have ht_ioo : t ∈ Set.Ioo (1 / 2) 1 := ⟨ht_gt, lt_of_le_of_ne ht.2 ht1⟩
    exact local_submersion_of_upperGraph (arcCurve t) (x := arcRightX 1 * (2 * t - 1))
      ⟨mul_pos hr (by linarith [ht_ioo.1]), mul_lt_of_lt_one_right hr (by linarith [ht_ioo.2])⟩
      false (by simp [arcCurve_eq_lower ht_gt.le])

private lemma exists_boundarySliceChart_endpoint (up : Bool) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      (if up then arcCurve 0 else arcCurve 1) ∈ e.source ∧
        ContDiffOn ℝ ⊤ e e.source ∧
        ContDiffOn ℝ ⊤ e.symm e.target ∧
        (∀ z ∈ e.source, z ∈ arcSet ↔ (e z).1 ≤ 0 ∧ (e z).2 = 0) := by
  let sgn : ℝ := if up then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by cases up <;> norm_num [sgn]
  let I : Set ℝ := Set.Ioo (arcLeftX 1 - bridgeMargin 1) (1 + arcRadius 1)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_sub : I ⊆ Set.Ioo (1 / ((1 : ℕ) : ℝ) - arcRadius 1) (1 / ((1 : ℕ) : ℝ) + arcRadius 1) :=
    fun x hx ↦ by
      have h1 := sub_arcRadius_lt_arcLeftX_sub_bridgeMargin le_rfl
      norm_num at h1 ⊢
      exact ⟨h1.trans hx.1, hx.2⟩
  let src : Set ℂ := {w : ℂ | 0 < sgn * w.im ∧ w.re ∈ I}
  let tgt : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 + arcRightX 1 ∈ I ∧ -upperCircle 1 (q.1 + arcRightX 1) < q.2}
  let toFun : ℂ → ℝ × ℝ := fun w ↦ (w.re - arcRightX 1, sgn * w.im - upperCircle 1 w.re)
  let invFun : ℝ × ℝ → ℂ := fun q ↦
    ((q.1 + arcRightX 1 : ℝ) : ℂ) +
      ((sgn * (q.2 + upperCircle 1 (q.1 + arcRightX 1)) : ℝ) : ℂ) * Complex.I
  have huc_cont : Continuous (upperCircle 1) := by
    change Continuous fun x : ℝ ↦ Real.sqrt (arcRadius 1 ^ 2 - (x - 1 / ((1 : ℕ) : ℝ)) ^ 2)
    fun_prop
  have hsrc_open : IsOpen src :=
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
      (hI_open.preimage Complex.continuous_re)
  have htgt_open : IsOpen tgt :=
    (hI_open.preimage (continuous_fst.add continuous_const)).inter
      (isOpen_lt (huc_cont.comp (continuous_fst.add continuous_const)).neg continuous_snd)
  let e : OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
    { toFun := toFun
      invFun := invFun
      source := src
      target := tgt
      map_source' := fun w hw ↦ ⟨by simpa [toFun] using hw.2, by
        dsimp [toFun]; simp only [sub_add_cancel]; linarith [hw.1]⟩
      map_target' := fun q hq ↦ by
        refine ⟨?_, by simpa [invFun] using hq.1⟩
        dsimp [invFun]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [← mul_assoc, hsgn_sq, one_mul]
        linarith [hq.2]
      left_inv' := fun w _ ↦ by
        apply Complex.ext <;> dsimp [toFun, invFun]
        · simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, sub_add_cancel]
        · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sub_add_cancel]
          rw [← mul_assoc, hsgn_sq, one_mul]
      right_inv' := fun q _ ↦ by
        apply Prod.ext <;> dsimp [toFun, invFun]
        · simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, add_sub_cancel_right]
        · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            Complex.mul_re, sub_zero]
          rw [← mul_assoc, hsgn_sq, one_mul]; ring
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := by
        refine Continuous.continuousOn ?_
        exact (Complex.continuous_re.sub continuous_const).prodMk
          ((continuous_const.mul Complex.continuous_im).sub (huc_cont.comp Complex.continuous_re))
      continuousOn_invFun := by
        refine Continuous.continuousOn ?_
        exact (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_snd.add
            (huc_cont.comp (continuous_fst.add continuous_const))))).mul continuous_const) }
  have hp_mem : (if up then arcCurve 0 else arcCurve 1) ∈ e.source := by
    have hreI : arcRightX 1 ∈ I :=
      ⟨(sub_lt_self (arcLeftX 1) (bridgeMargin_pos le_rfl)).trans (arcLeftX_lt_arcRightX le_rfl),
        by simpa using arcRightX_lt_add_radius le_rfl⟩
    have him_pos : 0 < upperGraph (arcRightX 1) := upperGraph_pos ⟨arcRightX_pos le_rfl, le_rfl⟩
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [arcCurve_one_sub (by norm_num), sub_self, arcCurve_eq_upper (by norm_num)]
        simpa [sgn, upperArcPath] using him_pos
      · rw [arcCurve_one_sub (by norm_num), sub_self, arcCurve_eq_upper (by norm_num)]
        simpa [upperArcPath] using hreI
    · simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [arcCurve_eq_upper (by norm_num)]
        simpa [sgn, upperArcPath] using him_pos
      · rw [arcCurve_eq_upper (by norm_num)]
        simpa [upperArcPath] using hreI
  have he_cd : ContDiffOn ℝ ⊤ e e.source := by
    have h1 : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ w.re - arcRightX 1) src :=
      (Complex.reCLM.contDiff.sub contDiff_const).contDiffOn
    have h2 : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ sgn * w.im - upperCircle 1 w.re) src :=
      (contDiff_const.mul Complex.imCLM.contDiff).contDiffOn.sub
        ((contDiffOn_upperCircle_omega 1).comp Complex.reCLM.contDiff.contDiffOn
          fun _ hw ↦ hI_sub hw.2)
    exact h1.prodMk h2
  have he_symm_cd : ContDiffOn ℝ ⊤ e.symm e.target := by
    have hre_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 + arcRightX 1) tgt :=
      (contDiff_fst.add contDiff_const).contDiffOn
    have huc_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ upperCircle 1 (q.1 + arcRightX 1)) tgt :=
      (contDiffOn_upperCircle_omega 1).comp hre_cd fun _ hq ↦ hI_sub hq.1
    have him_cd : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ sgn * (q.2 + upperCircle 1 (q.1 + arcRightX 1))) tgt :=
      contDiff_const.contDiffOn.mul (contDiff_snd.contDiffOn.add huc_cd)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre_cd).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn him_cd).mul contDiffOn_const)
  have hslice : ∀ z ∈ e.source, z ∈ arcSet ↔ (e z).1 ≤ 0 ∧ (e z).2 = 0 := by
    intro z hz
    change z ∈ src at hz
    change z ∈ arcSet ↔ z.re - arcRightX 1 ≤ 0 ∧ sgn * z.im - upperCircle 1 z.re = 0
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hre_lt : arcLeftX 1 - bridgeMargin 1 < (arcCurve s).re := hz.2.1
      cases up
      · have hs_gt : 1 / 2 < s := by
          by_contra! hle
          have := arcCurve_im_nonneg ⟨hs.1, hle⟩
          have hzm := hz.1; dsimp [sgn] at hzm; linarith
        have hre : (arcCurve s).re = arcRightX 1 * (2 * s - 1) := by
          rw [arcCurve_eq_lower hs_gt.le]; simp [upperArcPath]
        have hre_le : (arcCurve s).re ≤ arcRightX 1 := by
          rw [hre]; exact mul_le_of_le_one_right (arcRightX_pos le_rfl).le (by linarith [hs.2])
        have him : (arcCurve s).im = -upperGraph (arcCurve s).re := by
          rw [arcCurve_eq_lower hs_gt.le, ← hre]; simp [upperArcPath]
        refine ⟨sub_nonpos.mpr hre_le, ?_⟩
        rw [sub_eq_zero, him, upperGraph_eq_upperCircle_Ioc_one ⟨hre_lt, hre_le⟩]
        dsimp [sgn]; ring
      · have hs_lt : s < 1 / 2 := by
          by_contra! hge
          have := arcCurve_im_nonpos ⟨hge, hs.2⟩
          have hzm := hz.1; dsimp [sgn] at hzm; linarith
        have hre : (arcCurve s).re = arcRightX 1 * (1 - 2 * s) := by
          rw [arcCurve_eq_upper hs_lt.le]; simp [upperArcPath]
        have hre_le : (arcCurve s).re ≤ arcRightX 1 := by
          rw [hre]; exact mul_le_of_le_one_right (arcRightX_pos le_rfl).le (by linarith [hs.1])
        have him : (arcCurve s).im = upperGraph (arcCurve s).re := by
          rw [arcCurve_eq_upper hs_lt.le, ← hre]; simp [upperArcPath]
        refine ⟨sub_nonpos.mpr hre_le, ?_⟩
        rw [sub_eq_zero, him, upperGraph_eq_upperCircle_Ioc_one ⟨hre_lt, hre_le⟩]
        dsimp [sgn]; ring
    · rintro ⟨h1, h2⟩
      have hre_le : z.re ≤ arcRightX 1 := sub_nonpos.mp h1
      have hre_pos : 0 < z.re := (zero_lt_arcLeftX_sub_bridgeMargin le_rfl).trans hz.2.1
      have hre_mem : z.re ∈ Set.Icc 0 (arcRightX 1) := ⟨hre_pos.le, hre_le⟩
      have huc : sgn * z.im = upperGraph z.re :=
        (sub_eq_zero.mp h2).trans (upperGraph_eq_upperCircle_Ioc_one ⟨hz.2.1, hre_le⟩).symm
      have him : z.im = sgn * upperGraph z.re := by
        rw [← huc, ← mul_assoc, hsgn_sq, one_mul]
      cases up
      · have hz_eq : z = starRingEnd ℂ (upperArcPath z.re) :=
          Complex.ext (by simp [upperArcPath]) (by simp [upperArcPath, him, sgn])
        rw [hz_eq]; exact conj_upperArcPath_mem_arcSet hre_mem
      · have hz_eq : z = upperArcPath z.re :=
          Complex.ext (by simp [upperArcPath]) (by simp [upperArcPath, him, sgn])
        rw [hz_eq]; exact mem_arcSet_of_upperArcPath hre_mem
  exact ⟨e, hp_mem, he_cd, he_symm_cd, hslice⟩

/-- Half-space boundary slice charts at the two endpoints $\gamma(0)$ and $\gamma(1)$: near each
endpoint, $K$ is smoothly (even real-analytically) diffeomorphic to $(-\infty, 0] \times \{0\}$
(`main.tex:681`). -/
theorem isBoundarySliceChart_arcSet_endpoints :
    ∀ p ∈ ({arcCurve 0, arcCurve 1} : Set ℂ),
      ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
        p ∈ e.source ∧
          ContDiffOn ℝ ⊤ e e.source ∧
          ContDiffOn ℝ ⊤ e.symm e.target ∧
          (∀ z ∈ e.source, z ∈ arcSet ↔ (e z).1 ≤ 0 ∧ (e z).2 = 0) := by
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp1
  · simpa using exists_boundarySliceChart_endpoint true
  · rw [Set.mem_singleton_iff.mp hp1]
    simpa using exists_boundarySliceChart_endpoint false

/-! ### Section 4.5: Regular `(2n + 2)`-gon Hull Obstruction -/

private noncomputable def circleRoots (n : ℕ) (k : Fin (2 * n + 2)) : ℂ :=
  Complex.exp ((((2 * (k : ℝ) + 1) * π / (2 * (n : ℝ) + 2) : ℝ) : ℂ) * I)

private lemma circleRoots_injective (n : ℕ) : Function.Injective (circleRoots n) := by
  intro i j hij
  rw [circleRoots, circleRoots, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  rw [show (m : ℂ) * (2 * (π : ℂ) * I) = (((m : ℝ) * (2 * π) : ℝ) : ℂ) * I by
    push_cast; ring, ← add_mul, ← Complex.ofReal_add] at hm
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have heq : (2 * (i : ℝ) + 1) - (2 * (j : ℝ) + 1) = (m : ℝ) * (2 * (2 * (n : ℝ) + 2)) := by
    have hmul := congrArg (fun u ↦ u * (2 * (n : ℝ) + 2) / π) him
    field_simp [Real.pi_ne_zero, (by positivity : (2 * (n : ℝ) + 2) ≠ 0)] at hmul
    linarith
  have hm0 : m = 0 := by
    have hi_lt : (i : ℝ) < 2 * (n : ℝ) + 2 := by exact_mod_cast i.isLt
    have hj_lt : (j : ℝ) < 2 * (n : ℝ) + 2 := by exact_mod_cast j.isLt
    have h2pos : (0 : ℝ) < 2 * (2 * (n : ℝ) + 2) := by positivity
    have h1 : |(m : ℝ)| * (2 * (2 * (n : ℝ) + 2)) < 2 * (2 * (n : ℝ) + 2) := by
      calc |(m : ℝ)| * (2 * (2 * (n : ℝ) + 2))
          = |(2 * (i : ℝ) + 1) - (2 * (j : ℝ) + 1)| := by
              rw [← abs_of_pos h2pos, ← abs_mul, heq]
        _ < 2 * (2 * (n : ℝ) + 2) := abs_lt.mpr
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
                by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast (by nlinarith : |(m : ℝ)| < 1))
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at heq
  exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ)))

private lemma circleRoots_pow (n : ℕ) (k : Fin (2 * n + 2)) :
    circleRoots n k ^ (2 * n + 2) = -1 := by
  rw [circleRoots, ← Complex.exp_nat_mul]
  have hexp : ((2 * n + 2 : ℕ) : ℂ) *
      ((((2 * (k : ℝ) + 1) * π / (2 * (n : ℝ) + 2) : ℝ) : ℂ) * I) =
      ((2 * k + 1 : ℕ) : ℂ) * (π * I) := by
    push_cast
    field_simp [(by exact_mod_cast (by positivity : (2 * (n : ℝ) + 2) ≠ 0) :
      (2 * (n : ℂ) + 2) ≠ 0)]
  rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; exact Odd.neg_one_pow ⟨k, rfl⟩

private lemma X_pow_add_one_eq_prod_circleRoots (n : ℕ) :
    (X : ℂ[X]) ^ (2 * n + 2) + 1 = ∏ j : Fin (2 * n + 2), (X - C (circleRoots n j)) := by
  have hmf : ((X : ℂ[X]) ^ (2 * n + 2) + 1).Monic := by
    rw [← C_1]; exact Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega)
  have hmg : (∏ j : Fin (2 * n + 2), (X - C (circleRoots n j))).Monic :=
    Polynomial.monic_prod_X_sub_C _ _
  have hdf : ((X : ℂ[X]) ^ (2 * n + 2) + 1).degree = ((2 * n + 2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmf.ne_zero, ← C_1, Polynomial.natDegree_X_pow_add_C]
  have hdg : (∏ j : Fin (2 * n + 2), (X - C (circleRoots n j))).degree =
      ((2 * n + 2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmg.ne_zero,
      Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (circleRoots_injective n).injOn (by rw [hdf, Finset.card_fin]) (hdf.trans hdg.symm)
    (hmf.leadingCoeff.trans hmg.leadingCoeff.symm) fun j _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
  rw [circleRoots_pow, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]; ring

private lemma zero_mem_polyHullDeg₁_circleRoots (n : ℕ) :
    (0 : ℂ) ∈ polyHullDeg₁ ((2 * n + 1 : ℕ) : ℕ∞) (Set.range (circleRoots n)) := by
  rw [mem_polyHullDeg₁_range_iff_sameRay (circleRoots_injective n)
    (by rintro ⟨k, hk⟩; exact Complex.exp_ne_zero _ hk)]
  have hnodal : ∀ k : Fin (2 * n + 2),
      nodalProd (circleRoots n) 0 k = -((2 * n + 2 : ℕ) : ℂ) := fun k ↦ by
    have hpoly := congrArg Polynomial.derivative (X_pow_add_one_eq_prod_circleRoots n)
    have hev := congrArg (Polynomial.eval (circleRoots n k)) hpoly
    rw [Polynomial.derivative_add, Polynomial.derivative_one, add_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_prod_finset] at hev
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one] at hev
    have hsum : (∑ a : Fin (2 * n + 2), ∏ b ∈ Finset.univ.erase a,
        (circleRoots n k - circleRoots n b)) =
        ∏ b ∈ Finset.univ.erase k, (circleRoots n k - circleRoots n b) :=
      Finset.sum_eq_single k (fun a _ hak ↦ Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩) (sub_self _))
        fun hk ↦ (hk (Finset.mem_univ k)).elim
    rw [hsum] at hev; rw [nodalProd_apply, sub_zero, ← hev]
    rw [mul_left_comm, ← pow_succ', show 2 * n + 2 - 1 + 1 = 2 * n + 2 by omega,
      circleRoots_pow]; ring
  intro i j; rw [hnodal i, hnodal j]

/-- For every $n \ge 1$, the center $(1/n, 0)$ lies in $\mathcal{P}_{2n+1}(K) \setminus K$
(`main.tex:681`). -/
theorem one_div_mem_polyHullDeg₁_sdiff_arcSet {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℂ)) ∈ polyHullDeg₁ ((2 * n + 1 : ℕ) : ℕ∞) arcSet \ arcSet := by
  let z : Fin (2 * n + 2) → ℂ := fun k ↦ (1 / (n : ℂ)) + (arcRadius n : ℂ) * circleRoots n k
  have hrange : Set.range z =
      (fun w ↦ (arcRadius n : ℂ) * w + (1 / (n : ℂ))) '' Set.range (circleRoots n) := by
    ext u; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, z]
    constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨k, by ring⟩
  have hcenter_range : (1 / (n : ℂ)) ∈ polyHullDeg₁ ((2 * n + 1 : ℕ) : ℕ∞) (Set.range z) := by
    have ha : (arcRadius n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (arcRadius_pos hn).ne'
    simpa [hrange] using (mem_polyHullDeg₁_image_affine (d := ((2 * n + 1 : ℕ) : ℕ∞))
      (a := (arcRadius n : ℂ)) (b := (1 / (n : ℂ))) ha).mpr
      (zero_mem_polyHullDeg₁_circleRoots n)
  have hz_mem : Set.range z ⊆ arcSet := by
    rintro _ ⟨k, rfl⟩; rw [arcSet_eq_iUnion]
    refine Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn, ?_⟩))
    let θ : ℝ := (2 * (k : ℝ) + 1) * π / (2 * (n : ℝ) + 2)
    have hα : 0 < arcGapAngle n := arcGapAngle_pos n
    have hπ : π = (2 * (n : ℝ) + 2) * arcGapAngle n := by rw [arcGapAngle_def]; field_simp
    have hθ : θ = (2 * (k : ℝ) + 1) * arcGapAngle n := by rw [arcGapAngle_def]; dsimp [θ]; ring
    rcases le_or_gt (k : ℕ) n with hkn | hkn
    · have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact ⟨θ, Or.inl ⟨by nlinarith, by nlinarith⟩, rfl⟩
    · have hk1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hkn
      have hk2 : (k : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : (k : ℕ) ≤ 2 * n + 1)
      exact ⟨θ, Or.inr ⟨by nlinarith, by nlinarith⟩, rfl⟩
  refine ⟨polyHullDeg₁_mono ((2 * n + 1 : ℕ) : ℕ∞) hz_mem hcenter_range, ?_⟩
  rintro ⟨t, ht, hteq⟩
  have him : (1 / (n : ℂ)).im = 0 := by simp
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hpos := arcCurve_im_pos ⟨ht.1, hlt⟩; rw [hteq, him] at hpos; exact lt_irrefl 0 hpos
  · rw [arcCurve_half] at hteq
    have h0 := congrArg Complex.re hteq
    rw [Complex.zero_re, show (1 / (n : ℂ)).re = 1 / (n : ℝ) by simp] at h0
    linarith [one_div_pos.mpr (Nat.cast_pos (α := ℝ).mpr hn)]
  · have hneg := arcCurve_im_neg ⟨hgt, ht.2⟩; rw [hteq, him] at hneg; exact lt_irrefl 0 hneg

/-- The rectifiable Jordan arc $K$ is not finitely polynomially convex (`main.tex:681`). -/
theorem not_isFinitelyPolynomiallyConvex₁_arcSet : ¬ IsFinitelyPolynomiallyConvex₁ arcSet := by
  rintro ⟨d, hd⟩
  let n : ℕ := max d 1
  have hmem := one_div_mem_polyHullDeg₁_sdiff_arcSet (le_max_right d 1)
  exact hmem.2 (hd (polyHullDeg₁_anti (Nat.cast_le.mpr (by omega : d ≤ 2 * n + 1)) arcSet hmem.1))

end Papers.arxiv_2403_14529
