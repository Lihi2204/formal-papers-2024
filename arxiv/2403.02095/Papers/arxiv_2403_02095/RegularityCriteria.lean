module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.Defs
public import Mathlib.Geometry.Manifold.Instances.Real

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Piecewise
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Regularity Criteria for Smooth Description Homotopies

Formalization of Section 2.1 Remark 3 (`main.tex`,
`arXiv:2403.02095`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `disjointBallsFamily`, `disjointBallsDesc`, `isCompact_disjointBallsFamily`,
  `convex_disjointBallsFamily`, `nonempty_interior_disjointBallsFamily`,
  `isSmoothDescriptionHomotopy_disjointBalls`, `not_isRegularHomotopy_disjointBalls`:
  disjoint-balls smooth description homotopy that fails to be regular.
- `hestenesExtend`, `contDiffAt_hestenesExtend`, `coordHyperplane`, `coordProjPerp`,
  `coordSplitCLE`, `ift_zero_locus_local_graph`: one-step Hestenes $C^1$ boundary extension across
  `[0, 1]` and implicit-function local graph representation of the zero locus `{p = 0}`.
- `isRegularHomotopy_of_continuous_curve_of_boundary_relOpen`,
  `isRegularHomotopy_of_boundary_relOpen`, `isOpen_frontier_in_zeroLocus_of_isManifold_boundary`,
  `continuous_curve_mem_frontier_of_isManifold_boundary`,
  `isRegularHomotopy_of_isManifold_boundary`, `isRegularHomotopy_of_zero_dim`:
  topological and $n$-manifold-with-boundary regularity criteria via Brouwer invariance of domain.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
* Sec. 2.1 Remark 3 (L228–L235): `disjointBallsFamily`, `disjointBallsDesc`,
  `isSmoothDescriptionHomotopy_disjointBalls`, `not_isRegularHomotopy_disjointBalls`,
  `hestenesExtend`, `ift_zero_locus_local_graph`,
  `isRegularHomotopy_of_continuous_curve_of_boundary_relOpen`,
  `isRegularHomotopy_of_boundary_relOpen`, `isRegularHomotopy_of_isManifold_boundary`,
  `continuous_curve_mem_frontier_of_isManifold_boundary`, `isRegularHomotopy_of_zero_dim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold

/-! ### 1. Disjoint-Balls Non-Regular Smooth-Description Homotopy Counterexample -/

/-- Family of closed unit balls jumping from center `0` (`t ≤ 1 / 2`) to center `4 • e₀`
(`1 / 2 < t`). -/
noncomputable def disjointBallsFamily {n : ℕ} [NeZero n] (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if t ≤ 1 / 2 then Metric.closedBall 0 1
  else Metric.closedBall ((4 : ℝ) • EuclideanSpace.single 0 1) 1

/-- Definitional expansion of `disjointBallsFamily`. -/
theorem disjointBallsFamily_def {n : ℕ} [NeZero n] :
    disjointBallsFamily (n := n) = fun t ↦
      if t ≤ 1 / 2 then Metric.closedBall 0 1
      else Metric.closedBall ((4 : ℝ) • EuclideanSpace.single 0 1) 1 := by rfl

/-- Pointwise evaluation of `disjointBallsFamily`. -/
@[simp, grind =]
theorem disjointBallsFamily_apply {n : ℕ} [NeZero n] (t : ℝ) :
    disjointBallsFamily (n := n) t =
      if t ≤ 1 / 2 then Metric.closedBall 0 1
      else Metric.closedBall ((4 : ℝ) • EuclideanSpace.single 0 1) 1 := by rfl

/-- Time-independent smooth description `(1 - ‖x‖²) (1 - ‖x - 4 • e₀‖²)` for
`disjointBallsFamily`. -/
noncomputable def disjointBallsDesc {n : ℕ} [NeZero n] (_ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) * (1 - ‖x - (4 : ℝ) • EuclideanSpace.single 0 1‖ ^ 2)

/-- Definitional expansion of `disjointBallsDesc`. -/
theorem disjointBallsDesc_def {n : ℕ} [NeZero n] :
    disjointBallsDesc (n := n) = fun _ x ↦
      (1 - ‖x‖ ^ 2) * (1 - ‖x - (4 : ℝ) • EuclideanSpace.single 0 1‖ ^ 2) := by rfl

/-- Pointwise evaluation of `disjointBallsDesc`. -/
@[simp, grind =]
theorem disjointBallsDesc_apply {n : ℕ} [NeZero n] (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    disjointBallsDesc t x =
      (1 - ‖x‖ ^ 2) * (1 - ‖x - (4 : ℝ) • EuclideanSpace.single 0 1‖ ^ 2) := by rfl

/-- Every set `disjointBallsFamily t` is compact. -/
theorem isCompact_disjointBallsFamily {n : ℕ} [NeZero n] (t : ℝ) :
    IsCompact (disjointBallsFamily (n := n) t) := by
  rw [disjointBallsFamily_apply]; split_ifs <;> exact isCompact_closedBall _ _

/-- Every set `disjointBallsFamily t` is convex. -/
theorem convex_disjointBallsFamily {n : ℕ} [NeZero n] (t : ℝ) :
    Convex ℝ (disjointBallsFamily (n := n) t) := by
  rw [disjointBallsFamily_apply]; split_ifs <;> exact convex_closedBall _ _

/-- Every set `disjointBallsFamily t` has nonempty interior. -/
theorem nonempty_interior_disjointBallsFamily {n : ℕ} [NeZero n] (t : ℝ) :
    (interior (disjointBallsFamily (n := n) t)).Nonempty := by
  rw [disjointBallsFamily_apply]
  split_ifs
  · exact ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩
  · exact ⟨(4 : ℝ) • EuclideanSpace.single 0 1,
      by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩

private lemma hasFDerivAt_one_sub_norm_sq_sub {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y - a‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ (x - a)) x := by
  have hsq := ((hasFDerivAt_id x).sub_const a).norm_sq
  rw [ContinuousLinearMap.comp_id] at hsq
  simp only [id_eq] at hsq
  have hder : (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) - (2 : ℕ) • innerSL ℝ (x - a) =
      (-2 : ℝ) • innerSL ℝ (x - a) := by
    ext v; simp [nsmul_eq_mul]
  exact hder ▸ (hasFDerivAt_const (1 : ℝ) x).sub hsq

/-- `disjointBallsDesc` is a smooth description homotopy for `disjointBallsFamily`. -/
theorem isSmoothDescriptionHomotopy_disjointBalls {n : ℕ} [NeZero n] :
    IsSmoothDescriptionHomotopy (disjointBallsFamily (n := n)) disjointBallsDesc := by
  let c : EuclideanSpace ℝ (Fin n) := (4 : ℝ) • EuclideanSpace.single 0 1
  have hc4 : ‖c‖ = 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), PiLp.norm_single,
      Real.norm_eq_abs, abs_one, mul_one]
  have hunc : ContDiff ℝ 1 (Function.uncurry (disjointBallsDesc (n := n))) := by
    rw [show Function.uncurry (disjointBallsDesc (n := n)) =
        fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - ‖q.2‖ ^ 2) * (1 - ‖q.2 - c‖ ^ 2) by
      ext q; rfl]
    exact (contDiff_const.sub (contDiff_snd.norm_sq ℝ)).mul
      (contDiff_const.sub ((contDiff_snd.sub contDiff_const).norm_sq ℝ))
  rw [isSmoothDescriptionHomotopy_iff]
  refine ⟨hunc.contDiffOn, fun t _ ↦ ?_⟩
  rw [isSmoothDescription_iff]
  have ht_cd : ContDiff ℝ 1 (disjointBallsDesc (n := n) t) := by
    rw [show disjointBallsDesc (n := n) t =
        fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) * (1 - ‖y - c‖ ^ 2) by
      ext y; rfl]
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).mul
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  refine ⟨ht_cd, fun x hx ↦ ?_⟩
  have hd1 := hasFDerivAt_one_sub_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
  simp only [sub_zero] at hd1
  have hd : HasFDerivAt (disjointBallsDesc (n := n) t)
      ((1 - ‖x‖ ^ 2) • ((-2 : ℝ) • innerSL ℝ (x - c)) +
        (1 - ‖x - c‖ ^ 2) • ((-2 : ℝ) • innerSL ℝ x)) x :=
    (hd1.mul (hasFDerivAt_one_sub_norm_sq_sub c x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hgrad : ∇ (disjointBallsDesc (n := n) t) x =
      (1 - ‖x - c‖ ^ 2) • ((-2 : ℝ) • x) + (1 - ‖x‖ ^ 2) • ((-2 : ℝ) • (x - c)) := by
    apply ext_inner_right ℝ; intro v
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (disjointBallsDesc (n := n) t) x) = fderiv ℝ (disjointBallsDesc (n := n) t) x := by
      simp [gradient]
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (disjointBallsDesc (n := n) t) x) v = _
    rw [hdual, hd.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm v x, real_inner_comm v (x - c)]; ring
  rw [disjointBallsFamily_apply] at hx
  split_ifs at hx
  · rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    have hxc : 3 ≤ ‖x - c‖ := by have := norm_sub_norm_le c x; rw [norm_sub_rev] at this; linarith
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    refine ⟨by simp [hx], ?_⟩
    rw [hgrad, hx, one_pow, sub_self, zero_smul, add_zero]
    exact smul_ne_zero (by nlinarith) (smul_ne_zero (by norm_num) hx0)
  · rw [frontier_closedBall _ one_ne_zero, mem_sphere_iff_norm] at hx
    have hx3 : 3 ≤ ‖x‖ := by have := norm_sub_norm_le c x; rw [norm_sub_rev] at this; linarith
    have hxc0 : x - c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    refine ⟨by simp [hx], ?_⟩
    rw [hgrad, show 1 - ‖x - c‖ ^ 2 = 0 by rw [hx]; ring, zero_smul, zero_add]
    exact smul_ne_zero (by nlinarith) (smul_ne_zero (by norm_num) hxc0)

/-- `disjointBallsDesc` is not a regular homotopy for `disjointBallsFamily`. -/
theorem not_isRegularHomotopy_disjointBalls {n : ℕ} [NeZero n] :
    ¬IsRegularHomotopy (disjointBallsFamily (n := n)) disjointBallsDesc := by
  intro hreg; rw [isRegularHomotopy_iff] at hreg
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hfr := hreg.2 (1 / 2) (by norm_num) (1 / 4) (by norm_num) (fun _ ↦ e₀)
    contDiffOn_const ?_ ?_ (3 / 4) (by constructor <;> constructor <;> norm_num)
  · rw [disjointBallsFamily_apply, ite_eq_right (by norm_num),
      frontier_closedBall _ one_ne_zero, mem_sphere_iff_norm] at hfr
    have hdiff : e₀ - (4 : ℝ) • e₀ = (-3 : ℝ) • e₀ := by
      rw [show e₀ - (4 : ℝ) • e₀ = (1 : ℝ) • e₀ - (4 : ℝ) • e₀ by rw [one_smul], ← sub_smul]
      norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, he₀] at hfr; norm_num at hfr
  · rw [disjointBallsFamily_apply, ite_eq_left le_rfl, frontier_closedBall _ one_ne_zero,
      mem_sphere_zero_iff_norm, he₀]
  · intro t _; rw [disjointBallsDesc_apply, he₀]; norm_num

/-! ### 2. Hestenes 1-Step $C^1$ Boundary Extension and IFT Zero-Locus Local Graph -/

/-- One-step Hestenes $C^1$ reflection extension of `g : ℝ × E → F` across `{0, 1} × E`. -/
noncomputable def hestenesExtend {E F : Type*} [AddCommGroup F] [Module ℝ F] (g : ℝ × E → F)
    (q : ℝ × E) : F :=
  if q.1 < 0 then (3 : ℝ) • g (-q.1, q.2) - (2 : ℝ) • g (-2 * q.1, q.2)
  else if q.1 ≤ 1 then g q
  else (3 : ℝ) • g (2 - q.1, q.2) - (2 : ℝ) • g (3 - 2 * q.1, q.2)

/-- Definitional expansion of `hestenesExtend`. -/
theorem hestenesExtend_def {E F : Type*} [AddCommGroup F] [Module ℝ F] (g : ℝ × E → F) :
    hestenesExtend g = fun q ↦
      if q.1 < 0 then (3 : ℝ) • g (-q.1, q.2) - (2 : ℝ) • g (-2 * q.1, q.2)
      else if q.1 ≤ 1 then g q
      else (3 : ℝ) • g (2 - q.1, q.2) - (2 : ℝ) • g (3 - 2 * q.1, q.2) := by rfl

/-- Pointwise evaluation of `hestenesExtend`. -/
@[simp, grind =]
theorem hestenesExtend_apply {E F : Type*} [AddCommGroup F] [Module ℝ F] (g : ℝ × E → F)
    (q : ℝ × E) :
    hestenesExtend g q =
      if q.1 < 0 then (3 : ℝ) • g (-q.1, q.2) - (2 : ℝ) • g (-2 * q.1, q.2)
      else if q.1 ≤ 1 then g q
      else (3 : ℝ) • g (2 - q.1, q.2) - (2 : ℝ) • g (3 - 2 * q.1, q.2) := by rfl

/-- On `[0, 1] × univ`, `hestenesExtend g` agrees with `g`. -/
theorem hestenesExtend_eq_on_Icc {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (g : ℝ × E → F) {q : ℝ × E} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    hestenesExtend g q = g q := by
  rw [hestenesExtend_apply, ite_eq_right (not_lt.mpr hq.1), ite_eq_left hq.2]

private lemma hestenesExtend_reverse {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (g : ℝ × E → F) (q : ℝ × E) :
    hestenesExtend g q = hestenesExtend (fun r : ℝ × E ↦ g (1 - r.1, r.2)) (1 - q.1, q.2) := by
  simp only [hestenesExtend_apply]
  split_ifs <;> try linarith
  · rw [show 1 - (2 - (1 - q.1)) = -q.1 by ring, show 1 - (3 - 2 * (1 - q.1)) = -2 * q.1 by ring]
  · rw [show (1 - (1 - q.1), q.2) = q from Prod.ext (by ring) rfl]
  · rw [show 1 - -(1 - q.1) = 2 - q.1 by ring, show 1 - -2 * (1 - q.1) = 3 - 2 * q.1 by ring]

private lemma contDiffAt_hestenesExtend_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × E → F} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1 ×ˢ univ)) (x₀ : E) :
    ContDiffAt ℝ 1 (hestenesExtend g) (0, x₀) := by
  let S : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ univ
  let Hneg : Set (ℝ × E) := Icc (-1 / 2 : ℝ) 0 ×ˢ univ
  let Hpos : Set (ℝ × E) := Icc (0 : ℝ) (1 / 2) ×ˢ univ
  let U : Set (ℝ × E) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ univ
  let g' : ℝ × E → (ℝ × E) →L[ℝ] F := fderivWithin ℝ g S
  have hg'_cont : ContinuousOn g' S := hg.continuousOn_fderivWithin
    (UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ) le_rfl
  have hg_fd : ∀ q ∈ S, HasFDerivWithinAt g (g' q) S q := fun q hq ↦
    ((hg q hq).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  let T₁ : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  let T₂ : (ℝ × E) →L[ℝ] (ℝ × E) :=
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  let gNeg' : ℝ × E → (ℝ × E) →L[ℝ] F := fun q ↦
    (3 : ℝ) • (g' (-q.1, q.2)).comp T₁ - (2 : ℝ) • (g' (-2 * q.1, q.2)).comp T₂
  have hT_id : (3 : ℝ) • T₁ - (2 : ℝ) • T₂ = ContinuousLinearMap.id ℝ (ℝ × E) := by
    refine ContinuousLinearMap.ext fun ⟨t, x⟩ ↦ Prod.ext ?_ ?_
    · simp [T₁, T₂]; ring
    · simp [T₁, T₂]; module
  have hgNeg'_zero : ∀ x : E, gNeg' (0, x) = g' (0, x) := fun x ↦ by
    dsimp [gNeg']; simp only [neg_zero, mul_zero]
    rw [← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_sub, hT_id, ContinuousLinearMap.comp_id]
  let G' : ℝ × E → (ℝ × E) →L[ℝ] F := fun q ↦ if q.1 ≤ 0 then gNeg' q else g' q
  have hmaps₁ : MapsTo (fun q : ℝ × E ↦ (-q.1, q.2)) Hneg S := fun q hq ↦
    ⟨⟨by linarith [hq.1.1, hq.1.2], by linarith [hq.1.1, hq.1.2]⟩, mem_univ _⟩
  have hmaps₂ : MapsTo (fun q : ℝ × E ↦ (-2 * q.1, q.2)) Hneg S := fun q hq ↦
    ⟨⟨by linarith [hq.1.1, hq.1.2], by linarith [hq.1.1, hq.1.2]⟩, mem_univ _⟩
  have hNeg_val : ∀ r ∈ Hneg, hestenesExtend g r =
      (3 : ℝ) • g (-r.1, r.2) - (2 : ℝ) • g (-2 * r.1, r.2) := fun r hr ↦ by
    rw [hestenesExtend_apply]; split_ifs with hr0 hr1
    · rfl
    · rw [show r = (0, r.2) by ext <;> simp [le_antisymm hr.1.2 (not_lt.mp hr0)]]
      simp only [neg_zero, mul_zero, ← sub_smul]; norm_num
    · exact absurd (le_trans hr.1.2 zero_le_one) hr1
  have hNeg_fd : ∀ q ∈ Hneg, HasFDerivWithinAt (hestenesExtend g) (gNeg' q) Hneg q := fun q hq ↦
    (((hg_fd _ (hmaps₁ hq)).comp q T₁.hasFDerivAt.hasFDerivWithinAt hmaps₁).const_smul (3 : ℝ)
      |>.sub (((hg_fd _ (hmaps₂ hq)).comp q T₂.hasFDerivAt.hasFDerivWithinAt
        hmaps₂).const_smul (2 : ℝ))).congr hNeg_val (hNeg_val q hq)
  have hPos_sub : Hpos ⊆ S := fun q hq ↦ ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, mem_univ _⟩
  have hPos_fd : ∀ q ∈ Hpos, HasFDerivWithinAt (hestenesExtend g) (g' q) Hpos q := fun q hq ↦
    ((hg_fd q (hPos_sub hq)).mono hPos_sub).congr
      (fun r hr ↦ hestenesExtend_eq_on_Icc g (hPos_sub hr).1)
      (hestenesExtend_eq_on_Icc g (hPos_sub hq).1)
  rw [contDiffAt_one_iff]
  refine ⟨G', U, (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩,
    ?_, fun q hq ↦ ?_⟩
  · have hcfst : Continuous (fun q : ℝ × E ↦ q.1) := continuous_fst
    have hczero : Continuous (fun _ : ℝ × E ↦ (0 : ℝ)) := continuous_const
    have hG_neg_cont : ContinuousOn gNeg' (U ∩ closure {q : ℝ × E | q.1 ≤ 0}) := by
      have hc1 : ContinuousOn (fun q : ℝ × E ↦ (g' (-q.1, q.2)).comp T₁) Hneg :=
        ((ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) F).flip T₁).continuous.comp_continuousOn
          (hg'_cont.comp T₁.continuous.continuousOn hmaps₁)
      have hc2 : ContinuousOn (fun q : ℝ × E ↦ (g' (-2 * q.1, q.2)).comp T₂) Hneg :=
        ((ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) F).flip T₂).continuous.comp_continuousOn
          (hg'_cont.comp T₂.continuous.continuousOn hmaps₂)
      refine ((hc1.const_smul (3 : ℝ)).sub (hc2.const_smul (2 : ℝ))).mono fun q ⟨hqU, hqcl⟩ ↦
        ⟨⟨hqU.1.1.le, (isClosed_le hcfst hczero).closure_subset_iff.mpr Subset.rfl hqcl⟩,
          mem_univ _⟩
    have hG_pos_cont : ContinuousOn g' (U ∩ closure {q : ℝ × E | ¬q.1 ≤ 0}) :=
      hg'_cont.mono fun q ⟨hqU, hqcl⟩ ↦
        ⟨⟨(isClosed_le hczero hcfst).closure_subset_iff.mpr (fun _ hr ↦ le_of_not_ge hr) hqcl,
          by linarith [hqU.1.2]⟩, mem_univ _⟩
    refine ContinuousOn.if (fun q hq ↦ ?_) hG_neg_cont hG_pos_cont
    have hle : q.1 ≤ 0 := (isClosed_le hcfst hczero).closure_subset_iff.mpr Subset.rfl hq.2.1
    have hge : 0 ≤ q.1 := by_contra fun hlt ↦ hq.2.2
      (interior_maximal (fun _ hr ↦ le_of_lt hr) (isOpen_lt hcfst hczero) (not_le.mp hlt))
    rw [show q = (0, q.2) by ext <;> simp [le_antisymm hle hge]]; exact hgNeg'_zero q.2
  · rcases lt_trichotomy q.1 0 with hlt | heq | hgt
    · rw [show G' q = gNeg' q by simp [G', hlt.le]]
      exact (hNeg_fd q ⟨⟨hq.1.1.le, hlt.le⟩, mem_univ _⟩).hasFDerivAt <| Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hq.1.1, hlt⟩, mem_univ _⟩)
        (fun r hr ↦ ⟨⟨hr.1.1.le, hr.1.2.le⟩, mem_univ _⟩)
    · rw [show q = (0, q.2) by ext <;> simp [heq],
        show G' (0, q.2) = g' (0, q.2) by simp [G', hgNeg'_zero]]
      have h1 := hNeg_fd (0, q.2) ⟨⟨by norm_num, le_rfl⟩, mem_univ _⟩
      have h2 := hPos_fd (0, q.2) ⟨⟨le_rfl, by norm_num⟩, mem_univ _⟩
      rw [hgNeg'_zero] at h1
      have hunion : Hneg ∪ Hpos ∈ 𝓝 (0, q.2) := by
        refine Filter.mem_of_superset
          (((isOpen_Ioo (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).prod isOpen_univ).mem_nhds
            (x := ((0 : ℝ), q.2)) ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩) fun r hr ↦ ?_
        by_cases hr0 : r.1 ≤ 0
        · exact Or.inl ⟨⟨hr.1.1.le, hr0⟩, mem_univ _⟩
        · exact Or.inr ⟨⟨(not_le.mp hr0).le, hr.1.2.le⟩, mem_univ _⟩
      exact (h1.union h2).hasFDerivAt hunion
    · rw [show G' q = g' q by simp [G', not_le.mpr hgt]]
      exact (hPos_fd q ⟨⟨hgt.le, hq.1.2.le⟩, mem_univ _⟩).hasFDerivAt <| Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hgt, hq.1.2⟩, mem_univ _⟩)
        (fun r hr ↦ ⟨⟨hr.1.1.le, hr.1.2.le⟩, mem_univ _⟩)

/-- If `g : ℝ × E → F` is $C^1$ on `[0, 1] × univ`, then `hestenesExtend g` is $C^1$ at every
point `(tStar, xStar)` with `tStar ∈ [0, 1]`. -/
theorem contDiffAt_hestenesExtend {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × E → F} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1 ×ˢ univ))
    {q : ℝ × E} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (hestenesExtend g) q := by
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc hq with h0 | h1 | hIoo
  · rw [show q = (0, q.2) by ext <;> simp [h0]]; exact contDiffAt_hestenesExtend_left hg q.2
  · let flip : (ℝ × E) → (ℝ × E) := fun r ↦ (1 - r.1, r.2)
    have hflip_cd : ContDiff ℝ 1 flip := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hg_rev : ContDiffOn ℝ 1 (g ∘ flip) (Icc (0 : ℝ) 1 ×ˢ univ) := hg.comp hflip_cd.contDiffOn
      fun r hr ↦ ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, mem_univ _⟩
    have hleft : ContDiffAt ℝ 1 (hestenesExtend (g ∘ flip)) (flip q) := by
      rw [show flip q = (0, q.2) by ext <;> simp [flip, h1]]
      exact contDiffAt_hestenesExtend_left hg_rev q.2
    exact (hleft.comp q hflip_cd.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ hestenesExtend_reverse g r)
  · have hnh : Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 q := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hIoo, mem_univ _⟩)
      (fun r hr ↦ ⟨Ioo_subset_Icc_self hr.1, mem_univ _⟩)
    exact (hg.contDiffAt hnh).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnh fun r hr ↦ hestenesExtend_eq_on_Icc g hr.1)

/-- The coordinate hyperplane `{v : EuclideanSpace ℝ (Fin n) | v.ofLp k = 0}` as a submodule. -/
def coordHyperplane {n : ℕ} (k : Fin n) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | v.ofLp k = 0}
  zero_mem' := by simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; linarith
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; simp [ha]

/-- Membership characterization for `coordHyperplane`. -/
@[simp, grind =]
theorem mem_coordHyperplane_iff {n : ℕ} {k : Fin n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ coordHyperplane k ↔ v.ofLp k = 0 := by rfl

/-- Orthogonal projection `x ↦ x - x_k e_k` onto `coordHyperplane k`. -/
noncomputable def coordProjPerp {n : ℕ} (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ↥(coordHyperplane k) :=
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ↥(coordHyperplane k) :=
    { toFun := fun x ↦ ⟨x - x.ofLp k • EuclideanSpace.single k 1, by simp [mem_coordHyperplane_iff]⟩
      map_add' := fun x y ↦ by ext i; simp [add_smul]; ring
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, SetLike.val_smul, PiLp.sub_apply,
          PiLp.single_apply, RingHom.id_apply]; ring }
  f.toContinuousLinearMap

/-- Coercion value of `coordProjPerp`. -/
@[simp, grind =]
theorem coordProjPerp_coe {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (coordProjPerp k x : EuclideanSpace ℝ (Fin n)) =
      x - x.ofLp k • EuclideanSpace.single k 1 := by rfl

/-- Continuous linear equivalence `(ℝ × ↥(coordHyperplane k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`
inserting the scalar coordinate in slot `k`. -/
noncomputable def spatialCoordCLE {n : ℕ} (k : Fin n) :
    (ℝ × ↥(coordHyperplane k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e : (ℝ × ↥(coordHyperplane k)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ p.2.1 + p.1 • EuclideanSpace.single k 1
      invFun := fun x ↦ (x.ofLp k, coordProjPerp k x)
      left_inv := fun ⟨s, v⟩ ↦ by
        have hvk : (v.1 + s • EuclideanSpace.single k (1 : ℝ)).ofLp k = s := by
          have hv0 : v.1.ofLp k = 0 := v.2; simp [hv0]
        exact Prod.ext hvk (Subtype.ext (by rw [coordProjPerp_coe, hvk, add_sub_cancel_right]))
      right_inv := fun x ↦ by simp [coordProjPerp_coe]
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul] }
  e.toContinuousLinearEquiv

/-- Forward evaluation of `spatialCoordCLE`. -/
@[simp, grind =]
theorem spatialCoordCLE_apply {n : ℕ} (k : Fin n) (p : ℝ × ↥(coordHyperplane k)) :
    spatialCoordCLE k p = p.2.1 + p.1 • EuclideanSpace.single k 1 := by rfl

/-- Inverse evaluation of `spatialCoordCLE`. -/
@[simp, grind =]
theorem spatialCoordCLE_symm_apply {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (spatialCoordCLE k).symm x = (x.ofLp k, coordProjPerp k x) := by rfl

/-- Continuous linear equivalence
`((ℝ × ↥(coordHyperplane k)) × ℝ) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))`
splitting time, hyperplane coordinates, and the `k`-th spatial coordinate. -/
noncomputable def coordSplitCLE {n : ℕ} (k : Fin n) :
    ((ℝ × ↥(coordHyperplane k)) × ℝ) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
  let e : ((ℝ × ↥(coordHyperplane k)) × ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun q ↦ (q.1.1, spatialCoordCLE k (q.2, q.1.2))
      invFun := fun q ↦ ((q.1, coordProjPerp k q.2), q.2.ofLp k)
      left_inv := fun ⟨⟨t, v⟩, s⟩ ↦ by
        have h := (spatialCoordCLE k).symm_apply_apply (s, v)
        simp only [spatialCoordCLE_symm_apply] at h
        dsimp only; rw [Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨⟨rfl, congr_arg Prod.snd h⟩, congr_arg Prod.fst h⟩
      right_inv := fun ⟨_, x⟩ ↦ Prod.ext rfl ((spatialCoordCLE k).right_inv x)
      map_add' := fun a b ↦ by simp [add_smul]; abel
      map_smul' := fun c a ↦ by simp [smul_add, smul_smul] }
  e.toContinuousLinearEquiv

/-- Forward evaluation of `coordSplitCLE`. -/
@[simp, grind =]
theorem coordSplitCLE_apply {n : ℕ} (k : Fin n) (q : (ℝ × ↥(coordHyperplane k)) × ℝ) :
    coordSplitCLE k q = (q.1.1, q.1.2.1 + q.2 • EuclideanSpace.single k 1) := by rfl

/-- Inverse evaluation of `coordSplitCLE`. -/
@[simp, grind =]
theorem coordSplitCLE_symm_apply {n : ℕ} (k : Fin n) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (coordSplitCLE k).symm q = ((q.1, coordProjPerp k q.2), q.2.ofLp k) := by rfl

/-- Implicit Function Theorem local graph representation of the zero locus `{p = 0}` on
`[0, 1] × ℝ^n` around any `(tStar, xStar)` where `p tStar xStar = 0` and
`(∇ (p tStar) xStar).ofLp k ≠ 0`. -/
theorem ift_zero_locus_local_graph {n : ℕ} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    {tStar : ℝ} (htStar : tStar ∈ Icc (0 : ℝ) 1) {xStar : EuclideanSpace ℝ (Fin n)}
    (hp0 : p tStar xStar = 0) {k : Fin n} (hgrad : (∇ (p tStar) xStar).ofLp k ≠ 0) :
    ∃ W : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsOpen W ∧ (tStar, xStar) ∈ W ∧
      ∃ φ : ℝ × ↥(coordHyperplane k) → ℝ,
        (∀ q ∈ W, ContDiffAt ℝ 1 φ (q.1, coordProjPerp k q.2)) ∧
        ∀ q ∈ W, q.1 ∈ Icc (0 : ℝ) 1 →
          (p q.1 q.2 = 0 ↔ q.2.ofLp k = φ (q.1, coordProjPerp k q.2)) := by
  let pExt : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := hestenesExtend (Function.uncurry p)
  have hpExt_cd : ContDiffAt ℝ 1 pExt (tStar, xStar) := contDiffAt_hestenesExtend hp htStar
  let L := coordSplitCLE k
  let f : (ℝ × ↥(coordHyperplane k)) × ℝ → ℝ := pExt ∘ L
  let u₀ : (ℝ × ↥(coordHyperplane k)) × ℝ := L.symm (tStar, xStar)
  have hf_cd : ContDiffAt ℝ 1 f u₀ :=
    (L.apply_symm_apply (tStar, xStar) ▸ hpExt_cd).comp u₀ L.contDiff.contDiffAt
  have hf_u₀ : f u₀ = 0 := by
    have hval : pExt (tStar, xStar) = p tStar xStar :=
      hestenesExtend_eq_on_Icc (Function.uncurry p) (q := (tStar, xStar)) htStar
    simp [f, u₀, L.apply_symm_apply, hval, hp0]
  have hpExt_diff : DifferentiableAt ℝ pExt (tStar, xStar) := hpExt_cd.differentiableAt one_ne_zero
  have hinr_p : HasFDerivAt (p tStar)
      ((fderiv ℝ pExt (tStar, xStar)).comp (ContinuousLinearMap.inr ℝ ℝ _)) xStar := by
    have hcomp := hpExt_diff.hasFDerivAt.comp xStar
      ((hasFDerivAt_const tStar xStar).prodMk (hasFDerivAt_id xStar))
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      (hestenesExtend_eq_on_Icc (Function.uncurry p)
        (q := (tStar, y)) htStar).symm)).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.inr_apply]
  let c : ℝ := (∇ (p tStar) xStar).ofLp k
  have hderiv_1 :
      (fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ↥(coordHyperplane k)) ℝ) 1 = c := by
    have hfd : HasFDerivAt pExt (fderiv ℝ pExt (tStar, xStar)) (L u₀) := by
      rw [L.apply_symm_apply]; exact hpExt_diff.hasFDerivAt
    have hcomp := hfd.comp u₀ L.toContinuousLinearMap.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    have hL0 : L.toContinuousLinearMap (0, (1 : ℝ)) = (0, EuclideanSpace.single k (1 : ℝ)) := by
      change L (0, 1) = (0, EuclideanSpace.single k 1); simp [L, coordSplitCLE_apply]
    rw [hL0]
    change (fderiv ℝ pExt (tStar, xStar))
      ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single k 1)) = c
    rw [← ContinuousLinearMap.comp_apply, ← hinr_p.fderiv, ← inner_gradient_left,
      EuclideanSpace.inner_single_right, one_mul]; simp [c]
  have hif₂ :
      (fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ↥(coordHyperplane k)) ℝ).IsInvertible := by
    have hc : c ≠ 0 := hgrad
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun s ↦ by simp [inv_mul_cancel_left₀ hc s])
      (fun s ↦ by simp [mul_inv_cancel_left₀ hc s])
    refine ⟨e, ?_⟩
    ext1; simp only [ContinuousLinearEquiv.coe_coe, hderiv_1]; simp [e]
  let φ := hf_cd.implicitFunction one_ne_zero hif₂
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    (hf_cd.contDiffAt_implicitFunction one_ne_zero hif₂).contDiffOn le_rfl (by simp)
  obtain ⟨W₀, hW₀_iff, hW₀_open, hu₀_W₀⟩ :=
    _root_.eventually_nhds_iff.mp (hf_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hif₂)
  let proj : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × ↥(coordHyperplane k) :=
    fun q ↦ (q.1, coordProjPerp k q.2)
  have hproj_cont : Continuous proj :=
    continuous_fst.prodMk ((coordProjPerp k).continuous.comp continuous_snd)
  refine ⟨(L.symm ⁻¹' W₀) ∩ (proj ⁻¹' interior U),
    (hW₀_open.preimage L.symm.continuous).inter (isOpen_interior.preimage hproj_cont),
    ⟨hu₀_W₀, by simpa [proj, u₀, L] using mem_interior_iff_mem_nhds.mpr hU_nhds⟩,
    φ, fun q hq ↦ (hU_cd (proj q) (interior_subset hq.2)).contDiffAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hq.2) interior_subset),
    fun q hq hqt ↦ ?_⟩
  have hqW₀ := hW₀_iff (L.symm q) hq.1
  have hfq : f (L.symm q) = p q.1 q.2 := by
    have hval : pExt q = p q.1 q.2 := hestenesExtend_eq_on_Icc (Function.uncurry p) hqt
    simp [f, L.apply_symm_apply, hval]
  rw [hfq, hf_u₀] at hqW₀
  simpa [L, proj, eq_comm] using hqW₀

/-! ### 3. Topological and $n$-Manifold-with-Boundary Regularity Criteria -/

/-- Any continuous zero curve `a` starting on `frontier (C tStar)` stays on `frontier (C t)`
whenever `B := {(t, x) | t ∈ [0, 1] ∧ x ∈ frontier (C t)}` is closed in `[0, 1] × ℝ^n` and open
in the zero locus `{(t, x) | t ∈ [0, 1] ∧ p t x = 0}`. -/
theorem isRegularHomotopy_of_continuous_curve_of_boundary_relOpen {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hB_closed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)})
    (hB_open : IsOpen ((Subtype.val : {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ p q.1 q.2 = 0} → _) ⁻¹'
      {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}))
    {tStar : ℝ} (htStar : tStar ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha_cont : ContinuousOn a (Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1))
    (ha_fr : a tStar ∈ frontier (C tStar))
    (ha_zero : ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, p t (a t) = 0) :
    ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, a t ∈ frontier (C t) := by
  let J : Set ℝ := Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1
  let Z := {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ p q.1 q.2 = 0}
  let B : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}
  have hJ_pre : PreconnectedSpace J := by
    rw [← isPreconnected_iff_preconnectedSpace]
    exact ((convex_Icc (tStar - ε) (tStar + ε)).inter (convex_Icc 0 1)).isPreconnected
  let γ : J → Z := fun t ↦ ⟨(t.1, a t.1), ⟨t.2.2, ha_zero t.1 t.2⟩⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp ha_cont)) _
  let I : Set J := γ ⁻¹' ((Subtype.val : Z → _) ⁻¹' B)
  have hI_univ : I = univ := IsClopen.eq_univ
    ⟨(hB_closed.preimage continuous_subtype_val).preimage hγ_cont, hB_open.preimage hγ_cont⟩
    ⟨⟨tStar, ⟨⟨by linarith, by linarith⟩, htStar⟩⟩, ⟨htStar, ha_fr⟩⟩
  intro t ht; exact (hI_univ ▸ mem_univ (⟨t, ht⟩ : J)).2

/-- A smooth description homotopy is regular whenever
`B := {(t, x) | t ∈ [0, 1] ∧ x ∈ frontier (C t)}` is closed in `[0, 1] × ℝ^n` and open in the
zero locus `{(t, x) | t ∈ [0, 1] ∧ p t x = 0}`. -/
theorem isRegularHomotopy_of_boundary_relOpen {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsSmoothDescriptionHomotopy C p)
    (hB_closed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)})
    (hB_open : IsOpen ((Subtype.val : {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ p q.1 q.2 = 0} → _) ⁻¹'
      {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)})) :
    IsRegularHomotopy C p := by
  rw [isRegularHomotopy_iff]
  exact ⟨hp, fun _ htStar _ hε _ ha_c1 ha_fr ha_zero ↦
    isRegularHomotopy_of_continuous_curve_of_boundary_relOpen hB_closed hB_open
      htStar hε ha_c1.continuousOn ha_fr ha_zero⟩

private lemma chart_pos_transfer {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    (e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {q : M}
    (hq₁ : q ∈ e₁.source) (hq₂ : q ∈ e₂.source) (hpos : 0 < (e₁ q).1.ofLp 0) :
    0 < (e₂ q).1.ofLp 0 := by
  let V : Set (EuclideanHalfSpace n) := e₁.target ∩ e₁.symm ⁻¹' e₂.source
  obtain ⟨Vamb, hVamb_open, hVamb_eq⟩ := isOpen_induced_iff.mp
    (e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source)
  let W : Set (EuclideanSpace ℝ (Fin n)) := Vamb ∩ {w : EuclideanSpace ℝ (Fin n) | 0 < w.ofLp 0}
  have hW_open : IsOpen W :=
    hVamb_open.inter (isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0))
  have hq_W : (e₁ q).1 ∈ W :=
    ⟨by change e₁ q ∈ Subtype.val ⁻¹' Vamb; rw [hVamb_eq]
        exact ⟨e₁.map_source hq₁, by rw [mem_preimage, e₁.left_inv hq₁]; exact hq₂⟩, hpos⟩
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (𝓡∂ n) ∘ e₂ ∘ e₁.symm ∘ (𝓡∂ n).symm
  have hmaps : MapsTo (𝓡∂ n).symm W V := fun w hw ↦ by
    dsimp only [V]; rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hw.2.le, ← hVamb_eq]
    exact hw.1
  have hcont : ContinuousOn h W := (𝓡∂ n).continuous.continuousOn.comp
    (e₂.continuousOn.comp (e₁.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn
      (hmaps.mono_right inter_subset_left)) fun _ hw ↦ (hmaps hw).2) (mapsTo_univ _ _)
  have hinj : InjOn h W := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h2 := e₂.injOn (hmaps hw₁).2 (hmaps hw₂).2
      (Subtype.ext (show (e₂ _).1 = (e₂ _).1 from heq))
    have h4 := congr_arg Subtype.val (e₁.symm.injOn (e₁.symm_source ▸ (hmaps hw₁).1)
      (e₁.symm_source ▸ (hmaps hw₂).1) h2)
    rwa [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hw₁.2.le,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hw₂.2.le] at h4
  have himg_open : IsOpen (h '' W) := hW_open.image_of_continuousOn_of_injOn
    (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
    (M := EuclideanSpace ℝ (Fin n)) (N := EuclideanSpace ℝ (Fin n)) hcont hinj rfl
  have hmem_img : (e₂ q).1 ∈ h '' W := ⟨(e₁ q).1, hq_W, by
    simp only [h, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hpos.le,
      Subtype.coe_eta, e₁.left_inv hq₁, modelWithCornersEuclideanHalfSpace_apply]⟩
  have heq_int : (e₂ q).1 ∈ interior {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y.ofLp 0} :=
    interior_maximal (by rintro _ ⟨w, _, rfl⟩; exact (e₂ (e₁.symm ((𝓡∂ n).symm w))).2)
      himg_open hmem_img
  rwa [interior_halfSpace] at heq_int

private lemma isInteriorPoint_iff_openPartialHomeomorph_pos {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {q : M} (hq : q ∈ e.source) :
    (𝓡∂ n).IsInteriorPoint q ↔ 0 < (e q).1.ofLp 0 := by
  let ψ := chartAt (EuclideanHalfSpace n) q
  have hqψ : q ∈ ψ.source := mem_chart_source (EuclideanHalfSpace n) q
  refine ⟨fun hInt ↦ chart_pos_transfer ψ e hqψ hq ?_, fun he_pos ↦ ?_⟩
  · have hmem : extChartAt (𝓡∂ n) q q ∈ interior (range (𝓡∂ n)) := hInt
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at hmem
  · change extChartAt (𝓡∂ n) q q ∈ interior (range (𝓡∂ n))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact chart_pos_transfer e ψ hq hqψ he_pos

private lemma reflect_dist_eq {n : ℕ} [NeZero n] {y y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : y₀.ofLp 0 = 0) :
    dist (y + (|y.ofLp 0| - y.ofLp 0) • EuclideanSpace.single 0 1) y₀ = dist y y₀ := by
  let absY := y + (|y.ofLp 0| - y.ofLp 0) • EuclideanSpace.single 0 1
  change dist absY y₀ = dist y y₀
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [absY, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ite_true, mul_one, hy₀, sub_zero, add_sub_cancel]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, sq_abs]
  · simp [absY, hi]

/-- If `B := {(t, x) | t ∈ [0, 1] ∧ x ∈ frontier (C t)}` is a topological `n`-manifold with boundary
`∂B = B ∩ ({0, 1} × ℝ^n)`, then `B` is relatively open in the zero locus
`{(t, x) | t ∈ [0, 1] ∧ p t x = 0}`. -/
theorem isOpen_frontier_in_zeroLocus_of_isManifold_boundary {n : ℕ} [NeZero n]
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsSmoothDescriptionHomotopy C p)
    [ChartedSpace (EuclideanHalfSpace n)
      ↥{q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}]
    (hbdry : ∀ q : ↥{q : ℝ × EuclideanSpace ℝ (Fin n) |
        q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)},
      ((q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 0 ∨ (q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 1) ↔
        (𝓡∂ n).IsBoundaryPoint q) :
    IsOpen ((Subtype.val : {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ p q.1 q.2 = 0} → _) ⁻¹'
      {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}) := by
  let B : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}
  let Z : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ p q.1 q.2 = 0}
  have hp_sm := (isSmoothDescriptionHomotopy_iff C p).mp hp
  have hBZ : B ⊆ Z := fun q hq ↦ ⟨hq.1, (hp_sm.2 q.1 hq.1).apply_eq_zero hq.2⟩
  rw [isOpen_induced_iff]
  suffices h : ∀ qStar ∈ B, ∃ W : Set (ℝ × EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ qStar ∈ W ∧ W ∩ Z ⊆ B by
    choose W hW_open hqW hWZ using h
    refine ⟨⋃ q : ↥B, W q.1 q.2, isOpen_iUnion fun q ↦ hW_open q.1 q.2, ?_⟩
    ext ⟨q, hqZ⟩; simp only [mem_preimage, mem_iUnion]
    exact ⟨fun ⟨q₀, hq₀⟩ ↦ hWZ q₀.1 q₀.2 ⟨hq₀, hqZ⟩, fun hqB ↦ ⟨⟨q, hqB⟩, hqW q hqB⟩⟩
  rintro ⟨tStar, xStar⟩ ⟨htStar, hxStar⟩
  have hgrad_ne : ∇ (p tStar) xStar ≠ 0 := (hp_sm.2 tStar htStar).gradient_ne_zero hxStar
  obtain ⟨k, hk⟩ : ∃ k : Fin n, (∇ (p tStar) xStar).ofLp k ≠ 0 := by
    by_contra hall; push Not at hall; exact hgrad_ne (by ext i; exact hall i)
  obtain ⟨W₀, hW₀_open, hqW₀, ψ, _, hgraph⟩ := ift_zero_locus_local_graph hp_sm.1 htStar
    ((hp_sm.2 tStar htStar).apply_eq_zero hxStar) hk
  let π : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × ↥(coordHyperplane k) :=
    fun q ↦ (q.1, coordProjPerp k q.2)
  have hπ_cont : Continuous π :=
    continuous_fst.prodMk ((coordProjPerp k).continuous.comp continuous_snd)
  have hπ_inj : ∀ q₁ ∈ W₀ ∩ Z, ∀ q₂ ∈ W₀ ∩ Z, π q₁ = π q₂ → q₁ = q₂ := by
    intro q₁ ⟨hq₁W, hq₁Z⟩ q₂ ⟨hq₂W, hq₂Z⟩ heq
    have hk₁ : q₁.2.ofLp k = ψ (π q₁) := (hgraph q₁ hq₁W hq₁Z.1).mp hq₁Z.2
    have hk₂ : q₂.2.ofLp k = ψ (π q₂) := (hgraph q₂ hq₂W hq₂Z.1).mp hq₂Z.2
    have hfst := congr_arg Prod.fst heq
    have hv_coe := congr_arg (Subtype.val : ↥(coordHyperplane k) → _) (congr_arg Prod.snd heq)
    dsimp only [π] at hv_coe hfst; simp only [coordProjPerp_coe] at hv_coe
    rw [show q₁.2.ofLp k = q₂.2.ofLp k by rw [hk₁, hk₂, heq]] at hv_coe
    exact Prod.ext hfst (sub_left_inj.mp hv_coe)
  let L : (ℝ × ↥(coordHyperplane k)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := spatialCoordCLE k
  let qStar : ↥B := ⟨(tStar, xStar), ⟨htStar, hxStar⟩⟩
  let φ := chartAt (EuclideanHalfSpace n) qStar
  have hqStar_src : qStar ∈ φ.source := mem_chart_source (EuclideanHalfSpace n) qStar
  have hbd_case : ∀ (isRight : Bool) (t₀ : ℝ), t₀ = (if isRight then 1 else 0) → tStar = t₀ →
      ∃ W : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsOpen W ∧ (tStar, xStar) ∈ W ∧ W ∩ Z ⊆ B := by
    intro isRight t₀ ht₀_def ht_eq
    let U₀ : Set ↥B := φ.source ∩ (Subtype.val ⁻¹' W₀) ∩ {q : ↥B | q.1.1 ≠ 1 - t₀}
    have hU₀_open : IsOpen U₀ :=
      (φ.open_source.inter (hW₀_open.preimage continuous_subtype_val)).inter
        (isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val))
    have hqStar_U₀ : qStar ∈ U₀ :=
      ⟨⟨hqStar_src, hqW₀⟩, by cases isRight <;> simp [qStar, ht_eq, ht₀_def]⟩
    have hU₀_sub : U₀ ⊆ φ.source := inter_subset_left.trans inter_subset_left
    obtain ⟨Vamb, hVamb_open, hVamb_eq⟩ :=
      isOpen_induced_iff.mp (φ.isOpen_image_of_subset_source hU₀_open hU₀_sub)
    let y₀ : EuclideanSpace ℝ (Fin n) := (φ qStar).1
    have hy₀_zero : y₀.ofLp 0 = 0 := by
      have hfr : (extChartAt (𝓡∂ n) qStar qStar) ∈ frontier (range (𝓡∂ n)) :=
        (hbdry qStar).mp (by cases isRight <;> simp [qStar, ht_eq, ht₀_def])
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hfr; exact hfr.symm
    have hy₀_Vamb : y₀ ∈ Vamb := by
      change φ qStar ∈ Subtype.val ⁻¹' Vamb; rw [hVamb_eq]; exact ⟨qStar, hqStar_U₀, rfl⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hVamb_open y₀ hy₀_Vamb
    let absY : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ y + (|y.ofLp 0| - y.ofLp 0) • EuclideanSpace.single 0 1
    have habsY_cont : Continuous absY := by fun_prop
    have habsY_nonneg : ∀ y, 0 ≤ (absY y).ofLp 0 := fun y ↦ by simp [absY]
    have habsY_pos : ∀ {y}, y.ofLp 0 < 0 → 0 < (absY y).ofLp 0 := fun {y} hy ↦ by
      simp only [absY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
        mul_one, abs_of_neg hy]; linarith
    have habsY_zero : ∀ {y}, y.ofLp 0 = 0 → absY y = y := fun {y} hy ↦ by simp [absY, hy]
    have hqOf_mem : ∀ y ∈ ball y₀ r, (𝓡∂ n).symm (absY y) ∈ φ '' U₀ := fun y hy ↦ by
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le (habsY_nonneg y), ← hVamb_eq]
      exact hr_ball (by rwa [mem_ball, reflect_dist_eq hy₀_zero])
    let qOf : EuclideanSpace ℝ (Fin n) → ↥B := fun y ↦ φ.symm ((𝓡∂ n).symm (absY y))
    have hqOf_U₀ : ∀ y ∈ ball y₀ r, qOf y ∈ U₀ := fun y hy ↦ by
      obtain ⟨q', hq'U, hq'eq⟩ := hqOf_mem y hy
      simpa [qOf, ← hq'eq, φ.left_inv (hU₀_sub hq'U)] using hq'U
    have hqOf_cont : ContinuousOn qOf (ball y₀ r) := φ.continuousOn_symm.comp
      ((𝓡∂ n).continuous_symm.continuousOn.comp habsY_cont.continuousOn (mapsTo_univ _ _))
      (fun y hy ↦ φ.image_source_eq_target ▸ (image_mono hU₀_sub (hqOf_mem y hy)))
    have hqOf_bdry_iff : ∀ y ∈ ball y₀ r,
        (qOf y).1.1 = t₀ ↔ (absY y).ofLp 0 = 0 := fun y hy ↦ by
      have hq_eq : (φ (qOf y)).1 = absY y := by
        have := φ.right_inv (φ.image_source_eq_target ▸ (image_mono hU₀_sub (hqOf_mem y hy)))
        simpa [qOf, modelWithCornersEuclideanHalfSpace_symm_apply_of_le (habsY_nonneg y)]
          using congr_arg Subtype.val this
      have hiff := isInteriorPoint_iff_openPartialHomeomorph_pos φ (hU₀_sub (hqOf_U₀ y hy))
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, ← hbdry (qOf y), hq_eq] at hiff
      have hne : (qOf y).1.1 ≠ 1 - t₀ := (hqOf_U₀ y hy).2
      have hdisj : ((qOf y).1.1 = 0 ∨ (qOf y).1.1 = 1) ↔ (qOf y).1.1 = t₀ := by
        cases isRight <;> simp only [ht₀_def, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        · simp only [sub_zero] at hne; exact ⟨fun h ↦ h.elim id (absurd · hne), Or.inl⟩
        · simp only [sub_self] at hne; exact ⟨fun h ↦ h.elim (absurd · hne) id, Or.inr⟩
      rw [hdisj] at hiff
      refine ⟨fun ht ↦ by_contradiction fun hne0 ↦ hiff.mpr
        (lt_of_le_of_ne (habsY_nonneg y) (Ne.symm hne0)) ht,
        fun h0 ↦ by_contradiction fun hne_t ↦ (hiff.mp hne_t).ne' h0⟩
    have hqOf_neg_Ioo : ∀ {y}, y ∈ ball y₀ r → y.ofLp 0 < 0 →
        (qOf y).1.1 ∈ Ioo (0 : ℝ) 1 := fun {y} hy hy_neg ↦ by
      have hne_t : (qOf y).1.1 ≠ t₀ := by
        rw [ne_eq, hqOf_bdry_iff y hy]; exact (habsY_pos hy_neg).ne'
      have hne_other : (qOf y).1.1 ≠ 1 - t₀ := (hqOf_U₀ y hy).2
      have hIcc : (qOf y).1.1 ∈ Icc (0 : ℝ) 1 := (qOf y).2.1
      cases isRight <;> simp only [ht₀_def, Bool.false_eq_true, ↓reduceIte] at hne_t hne_other
      · rw [sub_zero] at hne_other
        exact ⟨lt_of_le_of_ne hIcc.1 hne_t.symm, lt_of_le_of_ne hIcc.2 hne_other⟩
      · rw [sub_self] at hne_other
        exact ⟨lt_of_le_of_ne hIcc.1 hne_other.symm, lt_of_le_of_ne hIcc.2 hne_t⟩
    let reflT : ℝ → ℝ := fun s ↦ if isRight then 2 - s else -s
    have hreflT_outside : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → reflT s ∉ Icc (0 : ℝ) 1 := fun hs hmem ↦ by
      cases isRight <;> simp only [reflT, Bool.false_eq_true, ↓reduceIte] at hmem <;>
        linarith [hs.1, hs.2, hmem.1, hmem.2]
    have hreflT_eq : reflT t₀ = t₀ := by cases isRight <;> simp [reflT, ht₀_def]; ring
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      L (if 0 ≤ y.ofLp 0 then (qOf y).1.1 else reflT (qOf y).1.1, coordProjPerp k (qOf y).1.2)
    have hG_cont : ContinuousOn G (ball y₀ r) := by
      refine L.continuous.continuousOn.comp (ContinuousOn.prodMk ?_ ?_) (mapsTo_univ _ _)
      · have hc1 : ContinuousOn (fun y ↦ (qOf y).1.1)
            (ball y₀ r ∩ closure {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y.ofLp 0}) :=
          (continuous_fst.comp continuous_subtype_val).continuousOn.comp
            (hqOf_cont.mono inter_subset_left) (mapsTo_univ _ _)
        have hc2 : ContinuousOn (fun y ↦ reflT (qOf y).1.1)
            (ball y₀ r ∩ closure {y : EuclideanSpace ℝ (Fin n) | ¬0 ≤ y.ofLp 0}) := by
          have hrc : Continuous reflT := by dsimp only [reflT]; split_ifs <;> fun_prop
          exact hrc.continuousOn.comp
            ((continuous_fst.comp continuous_subtype_val).continuousOn.comp
              (hqOf_cont.mono inter_subset_left) (mapsTo_univ _ _)) (mapsTo_univ _ _)
        refine ContinuousOn.if (fun y hy ↦ ?_) hc1 hc2
        have hy0 : y.ofLp 0 = 0 := by
          have hfr : frontier {z : EuclideanSpace ℝ (Fin n) | 0 ≤ z.ofLp 0} =
              {z : EuclideanSpace ℝ (Fin n) | 0 = z.ofLp 0} := frontier_halfSpace 2 0 0
          rw [hfr] at hy; exact hy.2.symm
        rw [(hqOf_bdry_iff y hy.1).mpr (by rw [habsY_zero hy0, hy0]), hreflT_eq]
      · exact (coordProjPerp k).continuous.continuousOn.comp
          ((continuous_snd.comp continuous_subtype_val).continuousOn.comp hqOf_cont
            (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hG_inj : InjOn G (ball y₀ r) := by
      have hsymm_eq : ∀ {y₁ y₂}, y₁ ∈ ball y₀ r → y₂ ∈ ball y₀ r →
          (qOf y₁).1.1 = (qOf y₂).1.1 →
          coordProjPerp k (qOf y₁).1.2 = coordProjPerp k (qOf y₂).1.2 →
          absY y₁ = absY y₂ := fun {y₁ y₂} hy₁ hy₂ ht hv ↦ by
        have hq := hπ_inj _ ⟨(hqOf_U₀ y₁ hy₁).1.2, hBZ (qOf y₁).2⟩ _
          ⟨(hqOf_U₀ y₂ hy₂).1.2, hBZ (qOf y₂).2⟩ (Prod.ext ht hv)
        have h_coe := congr_arg Subtype.val (φ.symm.injOn
          (φ.symm_source ▸ φ.image_source_eq_target ▸ (image_mono hU₀_sub (hqOf_mem y₁ hy₁)))
          (φ.symm_source ▸ φ.image_source_eq_target ▸ (image_mono hU₀_sub (hqOf_mem y₂ hy₂)))
          (Subtype.ext hq))
        rwa [modelWithCornersEuclideanHalfSpace_symm_apply_of_le (habsY_nonneg y₁),
          modelWithCornersEuclideanHalfSpace_symm_apply_of_le (habsY_nonneg y₂)] at h_coe
      intro y₁ hy₁ y₂ hy₂ heq
      have heq' := L.injective heq
      have ht_eq := congr_arg Prod.fst heq'; have hv_eq := congr_arg Prod.snd heq'
      dsimp only at ht_eq hv_eq
      by_cases h1 : 0 ≤ y₁.ofLp 0 <;> by_cases h2 : 0 ≤ y₂.ofLp 0
      · simp only [h1, h2, ite_true] at ht_eq
        simpa [absY, abs_of_nonneg h1, abs_of_nonneg h2] using hsymm_eq hy₁ hy₂ ht_eq hv_eq
      · exfalso; simp only [h1, h2, ite_true, ite_false] at ht_eq
        exact hreflT_outside (hqOf_neg_Ioo hy₂ (not_le.mp h2)) (ht_eq ▸ (qOf y₁).2.1)
      · exfalso; simp only [h1, h2, ite_true, ite_false] at ht_eq
        exact hreflT_outside (hqOf_neg_Ioo hy₁ (not_le.mp h1)) (ht_eq.symm ▸ (qOf y₂).2.1)
      · simp only [h1, h2, ite_false] at ht_eq
        have ht_q : (qOf y₁).1.1 = (qOf y₂).1.1 := by
          cases isRight <;>
            simp only [reflT, Bool.false_eq_true, ↓reduceIte] at ht_eq <;> linarith
        have h_coe := hsymm_eq hy₁ hy₂ ht_q hv_eq
        ext i; have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) h_coe
        by_cases hi0 : i = 0
        · subst hi0
          simp only [absY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            ite_true, mul_one, abs_of_neg (not_le.mp h1), abs_of_neg (not_le.mp h2)] at hi
          linarith
        · simpa [absY, hi0] using hi
    have himg_open : IsOpen (G '' ball y₀ r) := isOpen_ball.image_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
      (M := EuclideanSpace ℝ (Fin n)) (N := EuclideanSpace ℝ (Fin n)) hG_cont hG_inj rfl
    refine ⟨W₀ ∩ (π ⁻¹' (L.symm '' (G '' ball y₀ r))),
      hW₀_open.inter ((L.symm.toHomeomorph.isOpenMap _ himg_open).preimage hπ_cont),
      ⟨hqW₀, ?_⟩, ?_⟩
    · refine ⟨G y₀, ⟨y₀, mem_ball_self hr_pos, rfl⟩, ?_⟩
      rw [L.symm_apply_apply]
      have hqOf_y₀ : qOf y₀ = qStar := by
        simp only [qOf, habsY_zero hy₀_zero, y₀,
          modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy₀_zero.ge,
          Subtype.coe_eta, φ.left_inv hqStar_src]
      simp [hy₀_zero, hqOf_y₀, π, qStar]
    · rintro q ⟨⟨hqW₀, hqU⟩, hqZ⟩
      obtain ⟨_, ⟨y, hy_ball, rfl⟩, hGy_eq⟩ := hqU
      rw [L.symm_apply_apply] at hGy_eq
      have hy_nonneg : 0 ≤ y.ofLp 0 := by
        by_contra hy_neg
        have hmem : (if 0 ≤ y.ofLp 0 then (qOf y).1.1 else reflT (qOf y).1.1) ∈ Icc 0 1 := by
          have hfst := congr_arg Prod.fst hGy_eq; dsimp only at hfst; rw [hfst]; exact hqZ.1
        simp only [hy_neg, ite_false] at hmem
        exact hreflT_outside (hqOf_neg_Ioo hy_ball (not_le.mp hy_neg)) hmem
      have hπ_eq : π (qOf y).1 = π q := by simpa [hy_nonneg, π] using hGy_eq
      rw [← hπ_inj _ ⟨(hqOf_U₀ y hy_ball).1.2, hBZ (qOf y).2⟩ q ⟨hqW₀, hqZ⟩ hπ_eq]
      exact (qOf y).2
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc htStar with ht0 | ht1 | htIoo
  · exact hbd_case false 0 rfl ht0
  · exact hbd_case true 1 rfl ht1
  · let U₀ : Set ↥B := φ.source ∩ (Subtype.val ⁻¹' W₀)
    have hU₀_sub : U₀ ⊆ φ.source := inter_subset_left
    obtain ⟨Vamb, hVamb_open, hVamb_eq⟩ := isOpen_induced_iff.mp
      (φ.isOpen_image_of_subset_source (φ.open_source.inter (hW₀_open.preimage
        continuous_subtype_val)) hU₀_sub)
    let W_euc : Set (EuclideanSpace ℝ (Fin n)) :=
      Vamb ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y.ofLp 0}
    have hW_euc_open : IsOpen W_euc :=
      hVamb_open.inter (isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0))
    have hφ_pos : 0 < (φ qStar).1.ofLp 0 := by
      refine (isInteriorPoint_iff_openPartialHomeomorph_pos φ hqStar_src).mp ?_
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, ← hbdry qStar]
      rintro (h0 | h1)
      · simp only [qStar] at h0; linarith [htIoo.1]
      · simp only [qStar] at h1; linarith [htIoo.2]
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ L (π (φ.symm ((𝓡∂ n).symm y)).1)
    have hmaps : MapsTo ((𝓡∂ n).symm) W_euc (φ '' U₀) := fun y hy ↦ by
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy.2.le, ← hVamb_eq]; exact hy.1
    have hG_cont : ContinuousOn G W_euc := L.continuous.continuousOn.comp
      (hπ_cont.continuousOn.comp (continuous_subtype_val.continuousOn.comp (φ.continuousOn_symm.comp
        ((𝓡∂ n).continuous_symm.continuousOn.comp continuousOn_id (mapsTo_univ _ _))
        (hmaps.mono_right (φ.image_source_eq_target ▸ image_mono hU₀_sub))) (mapsTo_univ _ _))
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hG_inj : InjOn G W_euc := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      obtain ⟨q₁, hq₁U, hq₁eq⟩ := hmaps hy₁; obtain ⟨q₂, hq₂U, hq₂eq⟩ := hmaps hy₂
      have hq₁_symm : φ.symm ((𝓡∂ n).symm y₁) = q₁ := hq₁eq ▸ φ.left_inv (hU₀_sub hq₁U)
      have hq₂_symm : φ.symm ((𝓡∂ n).symm y₂) = q₂ := hq₂eq ▸ φ.left_inv (hU₀_sub hq₂U)
      have hπ_e := L.injective heq
      rw [hq₁_symm, hq₂_symm] at hπ_e
      have h12 : (𝓡∂ n).symm y₁ = (𝓡∂ n).symm y₂ := by
        rw [← hq₁eq, ← hq₂eq, Subtype.ext (hπ_inj q₁.1 ⟨hq₁U.2, hBZ q₁.2⟩ q₂.1
          ⟨hq₂U.2, hBZ q₂.2⟩ hπ_e)]
      have hcoe := congr_arg Subtype.val h12
      rwa [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy₁.2.le,
        modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy₂.2.le] at hcoe
    have himg_open : IsOpen (G '' W_euc) := hW_euc_open.image_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
      (M := EuclideanSpace ℝ (Fin n)) (N := EuclideanSpace ℝ (Fin n)) hG_cont hG_inj rfl
    refine ⟨W₀ ∩ (π ⁻¹' (L.symm '' (G '' W_euc))),
      hW₀_open.inter ((L.symm.toHomeomorph.isOpenMap _ himg_open).preimage hπ_cont),
      ⟨hqW₀, ?_⟩, ?_⟩
    · refine ⟨G (φ qStar).1, ⟨(φ qStar).1, ⟨?_, hφ_pos⟩, rfl⟩, ?_⟩
      · change φ qStar ∈ Subtype.val ⁻¹' Vamb; rw [hVamb_eq]
        exact ⟨qStar, ⟨hqStar_src, hqW₀⟩, rfl⟩
      · simp [G, L.symm_apply_apply, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hφ_pos.le,
          φ.left_inv hqStar_src, π, qStar]
    · rintro q ⟨⟨hqW₀, hqU⟩, hqZ⟩
      obtain ⟨_, ⟨y, hy_W, rfl⟩, hGy_eq⟩ := hqU
      dsimp only [G] at hGy_eq; rw [L.symm_apply_apply] at hGy_eq
      obtain ⟨q', hq'U, hq'eq⟩ := hmaps hy_W
      have hq'_symm : φ.symm ((𝓡∂ n).symm y) = q' := hq'eq ▸ φ.left_inv (hU₀_sub hq'U)
      rw [hq'_symm] at hGy_eq
      rw [← hπ_inj q'.1 ⟨hq'U.2, hBZ q'.2⟩ q ⟨hqW₀, hqZ⟩ hGy_eq]
      exact q'.2

/-- Continuous zero curves stay on `frontier (C t)` whenever
`B := {(t, x) | t ∈ [0, 1] ∧ x ∈ frontier (C t)}` is closed and is a topological
`n`-manifold with boundary `∂B = B ∩ ({0, 1} × ℝ^n)`. -/
theorem continuous_curve_mem_frontier_of_isManifold_boundary {n : ℕ} [NeZero n]
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsSmoothDescriptionHomotopy C p)
    (hB_closed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)})
    [ChartedSpace (EuclideanHalfSpace n)
      ↥{q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}]
    (hbdry : ∀ q : ↥{q : ℝ × EuclideanSpace ℝ (Fin n) |
        q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)},
      ((q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 0 ∨ (q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 1) ↔
        (𝓡∂ n).IsBoundaryPoint q)
    {tStar : ℝ} (htStar : tStar ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha_cont : ContinuousOn a (Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1))
    (ha_fr : a tStar ∈ frontier (C tStar))
    (ha_zero : ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, p t (a t) = 0) :
    ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, a t ∈ frontier (C t) :=
  isRegularHomotopy_of_continuous_curve_of_boundary_relOpen hB_closed
    (isOpen_frontier_in_zeroLocus_of_isManifold_boundary hp hbdry) htStar hε ha_cont ha_fr ha_zero

/-- A smooth description homotopy is regular whenever
`B := {(t, x) | t ∈ [0, 1] ∧ x ∈ frontier (C t)}` is closed and is a topological
`n`-manifold with boundary `∂B = B ∩ ({0, 1} × ℝ^n)`. -/
theorem isRegularHomotopy_of_isManifold_boundary {n : ℕ} [NeZero n]
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsSmoothDescriptionHomotopy C p)
    (hB_closed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)})
    [ChartedSpace (EuclideanHalfSpace n)
      ↥{q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)}]
    (hbdry : ∀ q : ↥{q : ℝ × EuclideanSpace ℝ (Fin n) |
        q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ frontier (C q.1)},
      ((q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 0 ∨ (q : ℝ × EuclideanSpace ℝ (Fin n)).1 = 1) ↔
        (𝓡∂ n).IsBoundaryPoint q) :
    IsRegularHomotopy C p :=
  isRegularHomotopy_of_boundary_relOpen hp hB_closed
    (isOpen_frontier_in_zeroLocus_of_isManifold_boundary hp hbdry)

/-- In dimension `n = 0`, every smooth description homotopy is vacuously regular because
`frontier (C t)` is empty in `EuclideanSpace ℝ (Fin 0)`. -/
theorem isRegularHomotopy_of_zero_dim {C : ℝ → Set (EuclideanSpace ℝ (Fin 0))}
    {p : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ} (hp : IsSmoothDescriptionHomotopy C p) :
    IsRegularHomotopy C p := by
  rw [isRegularHomotopy_iff]
  refine ⟨hp, fun tStar _ _ _ a _ ha_fr _ _ _ ↦ ?_⟩
  have hfr : frontier (C tStar) = ∅ := by
    rw [frontier, (isClosed_discrete _).closure_eq, (isOpen_discrete _).interior_eq, sdiff_self]
  exact absurd (hfr ▸ ha_fr) (notMem_empty _)

end Papers.arxiv_2403_02095
