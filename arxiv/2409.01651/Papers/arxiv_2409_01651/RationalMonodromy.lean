module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalSlitCover

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Slit-Crossing Permutations and Finite/Real Local Monodromy

This module establishes the convex slit-wedge lifting sections (`liftSlitWedge`), the
slit-crossing sheet permutations (`slitGluePerm`), the local power-chart monodromy package
(`PowerChartFamily`, `LoopIdx`, `liftCircle`, `monodromy_package`), the cycle count of
`slitGluePerm` over each upper branch value (`orbitCount_slitGluePerm`), and the local monodromy
correspondence around each finite real critical value (`realMonodromy`, `realMonodromy_spec`) for
a `RealHolomorphicCover`, under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Polynomial Set Topology TauCeti
open TauCeti.RiemannSurface
open scoped Manifold

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Slit Wedges and Slit-Crossing Permutations -/

/-- Half-minimum inverse-slope gap separating `upperVal i` from all other upper branch rays. -/
def slitSlopeGap (i : Fin Φ.numSlits) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    ((Finset.univ.erase i).image fun j : Fin Φ.numSlits ↦
      |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)|).min' (h.image _) / 2
  else 1

theorem slitSlopeGap_def (i : Fin Φ.numSlits) :
    Φ.slitSlopeGap i =
      if h : (Finset.univ.erase i).Nonempty then
        ((Finset.univ.erase i).image fun j : Fin Φ.numSlits ↦
          |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)|).min' (h.image _) / 2
      else 1 := by rfl

theorem slitSlopeGap_pos (i : Fin Φ.numSlits) : 0 < Φ.slitSlopeGap i := by
  rw [Φ.slitSlopeGap_def]; split_ifs with h
  · let img := (Finset.univ.erase i).image fun j : Fin Φ.numSlits ↦
      |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)|
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img (h.image _))
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hpos : 0 < |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Φ.strictMono_raySlope_upperVal.injective.ne hne))
    linarith [show img.min' (h.image _) = _ from hj_eq.symm]
  · norm_num

theorem slitSlopeGap_lt_abs_sub {i j : Fin Φ.numSlits} (hne : j ≠ i) :
    Φ.slitSlopeGap i < |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)| := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
  have hne' : (Finset.univ.erase i).Nonempty := ⟨j, hmem⟩
  have hle := Finset.min'_le ((Finset.univ.erase i).image fun k : Fin Φ.numSlits ↦
    |Φ.raySlope (Φ.upperVal k) - Φ.raySlope (Φ.upperVal i)|) _ (Finset.mem_image_of_mem _ hmem)
  have hpos : 0 < |Φ.raySlope (Φ.upperVal j) - Φ.raySlope (Φ.upperVal i)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Φ.strictMono_raySlope_upperVal.injective.ne hne))
  have hdef : Φ.slitSlopeGap i = ((Finset.univ.erase i).image fun k : Fin Φ.numSlits ↦
      |Φ.raySlope (Φ.upperVal k) - Φ.raySlope (Φ.upperVal i)|).min' (hne'.image _) / 2 := by
    rw [Φ.slitSlopeGap_def, dite_eq_left hne']
  linarith

/-- Open convex wedge around the open slit ray above `upperVal i`, defined by three strict linear
inequalities in `(w.re, w.im)`. -/
def slitWedge (i : Fin Φ.numSlits) : Set ℂ :=
  {w : ℂ | (Φ.upperVal i).im < w.im ∧
    -Φ.slitSlopeGap i * (w.im - Φ.baseIm) <
      (w.re - Φ.baseRe) - Φ.raySlope (Φ.upperVal i) * (w.im - Φ.baseIm) ∧
    (w.re - Φ.baseRe) - Φ.raySlope (Φ.upperVal i) * (w.im - Φ.baseIm) <
      Φ.slitSlopeGap i * (w.im - Φ.baseIm)}

theorem slitWedge_def (i : Fin Φ.numSlits) :
    Φ.slitWedge i =
      {w : ℂ | (Φ.upperVal i).im < w.im ∧
        -Φ.slitSlopeGap i * (w.im - Φ.baseIm) <
          (w.re - Φ.baseRe) - Φ.raySlope (Φ.upperVal i) * (w.im - Φ.baseIm) ∧
        (w.re - Φ.baseRe) - Φ.raySlope (Φ.upperVal i) * (w.im - Φ.baseIm) <
          Φ.slitSlopeGap i * (w.im - Φ.baseIm)} := by rfl

theorem isOpen_slitWedge (i : Fin Φ.numSlits) : IsOpen (Φ.slitWedge i) := by
  have hc1 : Continuous fun w : ℂ ↦ -Φ.slitSlopeGap i * (w.im - Φ.baseIm) :=
    continuous_const.mul (Complex.continuous_im.sub continuous_const)
  have hc2 : Continuous fun w : ℂ ↦
      (w.re - Φ.baseRe) - Φ.raySlope (Φ.upperVal i) * (w.im - Φ.baseIm) :=
    (Complex.continuous_re.sub continuous_const).sub
      (continuous_const.mul (Complex.continuous_im.sub continuous_const))
  have hc3 : Continuous fun w : ℂ ↦ Φ.slitSlopeGap i * (w.im - Φ.baseIm) :=
    continuous_const.mul (Complex.continuous_im.sub continuous_const)
  rw [Φ.slitWedge_def]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt hc1 hc2).inter (isOpen_lt hc2 hc3))

theorem convex_slitWedge (i : Fin Φ.numSlits) : Convex ℝ (Φ.slitWedge i) := by
  let L₁ : ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap - (Φ.raySlope (Φ.upperVal i) - Φ.slitSlopeGap i) •
      Complex.imCLM.toLinearMap
  let L₂ : ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap - (Φ.raySlope (Φ.upperVal i) + Φ.slitSlopeGap i) •
      Complex.imCLM.toLinearMap
  have h1 := convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear (Φ.upperVal i).im
  have h2 := convex_halfSpace_gt L₁.isLinear
    (Φ.baseRe - (Φ.raySlope (Φ.upperVal i) - Φ.slitSlopeGap i) * Φ.baseIm)
  have h3 := convex_halfSpace_lt L₂.isLinear
    (Φ.baseRe - (Φ.raySlope (Φ.upperVal i) + Φ.slitSlopeGap i) * Φ.baseIm)
  convert h1.inter (h2.inter h3) using 1
  ext w
  simp only [slitWedge_def, L₁, L₂, Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.sub_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩

theorem mem_slitWedge_iff (i : Fin Φ.numSlits) (w : ℂ) :
    w ∈ Φ.slitWedge i ↔ (Φ.upperVal i).im < w.im ∧
      |Φ.raySlope w - Φ.raySlope (Φ.upperVal i)| < Φ.slitSlopeGap i := by
  let σ := Φ.raySlope (Φ.upperVal i)
  rw [Φ.slitWedge_def]
  constructor
  · rintro ⟨him, hl, hr⟩
    have hpos : 0 < w.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans him)
    refine ⟨him, abs_lt.mpr ⟨?_, ?_⟩⟩
    · change -Φ.slitSlopeGap i < (w.re - Φ.baseRe) / (w.im - Φ.baseIm) - σ
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; linarith
    · change (w.re - Φ.baseRe) / (w.im - Φ.baseIm) - σ < Φ.slitSlopeGap i
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; linarith
  · rintro ⟨him, habs⟩
    have hpos : 0 < w.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans him)
    rcases abs_lt.mp habs with ⟨hl, hr⟩
    change -Φ.slitSlopeGap i < (w.re - Φ.baseRe) / (w.im - Φ.baseIm) - σ at hl
    change (w.re - Φ.baseRe) / (w.im - Φ.baseIm) - σ < Φ.slitSlopeGap i at hr
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos] at hl
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos] at hr
    exact ⟨him, by linarith, by linarith⟩

theorem slitWedge_side_mem_slitUpperSet {i : Fin Φ.numSlits} {w : ℂ}
    (hw : w ∈ Φ.slitWedge i) (hne : Φ.raySlope w ≠ Φ.raySlope (Φ.upperVal i)) :
    w ∈ Φ.slitUpperSet := by
  rcases (Φ.mem_slitWedge_iff i w).mp hw with ⟨him, habs⟩
  have hw_pos : 0 < w.im := (Φ.baseIm_pos.trans (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))).trans him
  refine ⟨hw_pos, fun h ↦ ?_⟩
  rcases Set.mem_iUnion.mp h with ⟨j, hj⟩
  have hslope := (Φ.raySlope_of_mem_slitRay hj).2
  by_cases hji : j = i
  · subst hji; exact hne hslope
  · exact not_lt_of_ge (by rw [← hslope]; exact habs.le) (Φ.slitSlopeGap_lt_abs_sub hji)

theorem slitWedge_notMem_allCritSet {i : Fin Φ.numSlits} {w : ℂ}
    (hw : w ∈ Φ.slitWedge i) : (w : OnePoint ℂ) ∉ Φ.allCritSet := by
  rcases (Φ.mem_slitWedge_iff i w).mp hw with ⟨him, habs⟩
  have hw_pos : 0 < w.im := (Φ.baseIm_pos.trans (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))).trans him
  rintro (((hinf | ⟨y, _, hy⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩)
  · exact OnePoint.coe_ne_infty w hinf
  · have := congrArg Complex.im (OnePoint.coe_injective hy); simp at this; linarith
  · obtain rfl := OnePoint.coe_injective hb_eq
    have hbu : b ∈ Finset.univ.image Φ.upperVal := by rwa [Φ.image_upperVal_eq]
    rcases Finset.mem_image.mp hbu with ⟨j, _, rfl⟩
    by_cases hji : j = i
    · subst hji; exact (lt_irrefl _) him
    · exact (not_lt_of_ge habs.le) (Φ.slitSlopeGap_lt_abs_sub hji)
  · have := congrArg Complex.im (OnePoint.coe_injective hb_eq); simp at this
    linarith [(Φ.mem_upperBranchFinset_iff b).mp hb |>.1]

theorem slitWedge_notMem_branchValues {i : Fin Φ.numSlits} {w : ℂ}
    (hw : w ∈ Φ.slitWedge i) : (w : OnePoint ℂ) ∉ Φ.map.branchValues :=
  fun h ↦ Φ.slitWedge_notMem_allCritSet hw (Φ.branchValues_subset_allCritSet h)

private def slitAnchor (i : Fin Φ.numSlits) (sgn : ℝ) : ℂ :=
  let y := (Φ.upperVal i).im + 1
  ⟨Φ.baseRe + (Φ.raySlope (Φ.upperVal i) + sgn * (Φ.slitSlopeGap i / 2)) * (y - Φ.baseIm), y⟩

private theorem raySlope_slitAnchor (i : Fin Φ.numSlits) (sgn : ℝ) :
    Φ.raySlope (Φ.slitAnchor i sgn) = Φ.raySlope (Φ.upperVal i) + sgn * (Φ.slitSlopeGap i / 2) := by
  have hy : 0 < (Φ.upperVal i).im + 1 - Φ.baseIm := by
    linarith [Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)]
  change (Φ.baseRe + (Φ.raySlope (Φ.upperVal i) + sgn * (Φ.slitSlopeGap i / 2)) *
    ((Φ.upperVal i).im + 1 - Φ.baseIm) - Φ.baseRe) / ((Φ.upperVal i).im + 1 - Φ.baseIm) = _
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hy.ne']

private theorem slitAnchor_mem_slitWedge (i : Fin Φ.numSlits) {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    Φ.slitAnchor i sgn ∈ Φ.slitWedge i := by
  rw [Φ.mem_slitWedge_iff]
  refine ⟨by simp [slitAnchor], ?_⟩
  rw [Φ.raySlope_slitAnchor, add_sub_cancel_left, abs_mul,
    abs_of_pos (half_pos (Φ.slitSlopeGap_pos i))]
  nlinarith [Φ.slitSlopeGap_pos i]

private theorem slitAnchor_right_mem_slitUpperSet (i : Fin Φ.numSlits) :
    Φ.slitAnchor i 1 ∈ Φ.slitUpperSet :=
  Φ.slitWedge_side_mem_slitUpperSet (Φ.slitAnchor_mem_slitWedge i (by norm_num)) (by
    rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])

private theorem slitAnchor_left_mem_slitUpperSet (i : Fin Φ.numSlits) :
    Φ.slitAnchor i (-1) ∈ Φ.slitUpperSet :=
  Φ.slitWedge_side_mem_slitUpperSet (Φ.slitAnchor_mem_slitWedge i (by norm_num)) (by
    rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])

/-- Section over `slitWedge i` extending `secUpper s` from the right side (`raySlope > σ_i`)
across the open slit ray above `upperVal i`. -/
def liftSlitWedge (i : Fin Φ.numSlits) (s : Φ.Sheet) : C(Φ.slitWedge i, OnePoint ℂ) :=
  Φ.liftSectionOfStarConvex (Φ.isOpen_slitWedge i) (Φ.slitAnchor_mem_slitWedge i (by norm_num))
    ((Φ.convex_slitWedge i).starConvex (Φ.slitAnchor_mem_slitWedge i (by norm_num)))
    (fun _ hw ↦ Φ.slitWedge_notMem_branchValues hw)
    (Φ.upperEquiv ⟨Φ.slitAnchor i 1, Φ.slitAnchor_right_mem_slitUpperSet i⟩ s)

@[simp] theorem map_liftSlitWedge (i : Fin Φ.numSlits) (s : Φ.Sheet) (w : Φ.slitWedge i) :
    Φ.map (Φ.liftSlitWedge i s w) = (w.1 : OnePoint ℂ) :=
  Φ.map_liftSectionOfStarConvex _ _ _ _ _ w

private theorem liftSlitWedge_anchor (i : Fin Φ.numSlits) (s : Φ.Sheet) :
    Φ.liftSlitWedge i s ⟨Φ.slitAnchor i 1, Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩ =
      Φ.secUpper s ⟨Φ.slitAnchor i 1, Φ.slitAnchor_right_mem_slitUpperSet i⟩ :=
  (Φ.liftSectionOfStarConvex_base _ _ _ _ _).trans (Φ.upperEquiv_apply_val _ s)

/-- Fiber equivalence from `Φ.Sheet` to the fiber over `w ∈ slitWedge i`. -/
def slitWedgeEquiv (i : Fin Φ.numSlits) (w : Φ.slitWedge i) :
    Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = (w.1 : OnePoint ℂ)} :=
  (Φ.upperEquiv ⟨Φ.slitAnchor i 1, Φ.slitAnchor_right_mem_slitUpperSet i⟩).trans
    (Φ.fiberEquivOfStarConvex (Φ.isOpen_slitWedge i) (Φ.slitAnchor_mem_slitWedge i (by norm_num))
      ((Φ.convex_slitWedge i).starConvex (Φ.slitAnchor_mem_slitWedge i (by norm_num)))
      (fun _ hw ↦ Φ.slitWedge_notMem_branchValues hw) w)

@[simp] theorem slitWedgeEquiv_apply_val (i : Fin Φ.numSlits) (w : Φ.slitWedge i)
    (s : Φ.Sheet) : (Φ.slitWedgeEquiv i w s).1 = Φ.liftSlitWedge i s w := by
  simp [slitWedgeEquiv, liftSlitWedge]

/-- Slit-crossing sheet permutation across the `i`-th upper slit ray (from right to left, i.e.
counterclockwise around `upperVal i`). -/
def slitGluePerm (i : Fin Φ.numSlits) : Perm Φ.Sheet :=
  (Φ.slitWedgeEquiv i ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩).trans
    (Φ.upperEquiv ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_left_mem_slitUpperSet i⟩).symm

theorem liftSlitWedge_right_eq_secUpper (i : Fin Φ.numSlits) (s : Φ.Sheet) {w : ℂ}
    (hw : w ∈ Φ.slitWedge i) (hgt : Φ.raySlope (Φ.upperVal i) < Φ.raySlope w) :
    Φ.liftSlitWedge i s ⟨w, hw⟩ =
      Φ.secUpper s ⟨w, Φ.slitWedge_side_mem_slitUpperSet hw hgt.ne'⟩ := by
  let L₀ : ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap - Φ.raySlope (Φ.upperVal i) • Complex.imCLM.toLinearMap
  let U := Φ.slitWedge i ∩ {z : ℂ | Φ.baseRe - Φ.raySlope (Φ.upperVal i) * Φ.baseIm < L₀ z}
  have hConv : Convex ℝ U :=
    (Φ.convex_slitWedge i).inter (convex_halfSpace_gt L₀.isLinear _)
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConv.isPreconnected
  have hmemU {z : ℂ} (hz : z ∈ Φ.slitWedge i) (h : Φ.raySlope (Φ.upperVal i) < Φ.raySlope z) :
      z ∈ U := by
    have hzim := (Φ.mem_slitWedge_iff i z).mp hz |>.1
    have hp : 0 < z.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans hzim)
    have h' : Φ.raySlope (Φ.upperVal i) < (z.re - Φ.baseRe) / (z.im - Φ.baseIm) := h
    rw [lt_div_iff₀ hp] at h'
    exact ⟨hz, by simp only [Set.mem_ofPred_eq, L₀, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; linarith⟩
  have hneU (z : U) : Φ.raySlope z.1 ≠ Φ.raySlope (Φ.upperVal i) := by
    have hzim := (Φ.mem_slitWedge_iff i z.1).mp z.2.1 |>.1
    have hp : 0 < z.1.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans hzim)
    intro heq
    have heq' : (z.1.re - Φ.baseRe) / (z.1.im - Φ.baseIm) = Φ.raySlope (Φ.upperVal i) := heq
    rw [div_eq_iff hp.ne'] at heq'
    have hz2 := z.2.2
    simp only [Set.mem_ofPred_eq, L₀, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at hz2
    linarith
  have haU : Φ.slitAnchor i 1 ∈ U := hmemU (Φ.slitAnchor_mem_slitWedge i (by norm_num))
    (by rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])
  exact Φ.eq_of_continuous_lifts (A := U)
    (γ := fun z ↦ (z.1 : OnePoint ℂ)) (fun z ↦ Φ.slitWedge_notMem_branchValues z.2.1)
    ((Φ.liftSlitWedge i s).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    ((Φ.secUpper s).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun z ↦ Φ.map_liftSlitWedge i s ⟨z.1, z.2.1⟩)
    (fun z ↦ Φ.map_secUpper s ⟨z.1, Φ.slitWedge_side_mem_slitUpperSet z.2.1 (hneU z)⟩)
    (a₀ := ⟨Φ.slitAnchor i 1, haU⟩)
    (Φ.liftSlitWedge_anchor i s) ⟨w, hmemU hw hgt⟩

theorem liftSlitWedge_left_eq_secUpper (i : Fin Φ.numSlits) (s : Φ.Sheet) {w : ℂ}
    (hw : w ∈ Φ.slitWedge i) (hlt : Φ.raySlope w < Φ.raySlope (Φ.upperVal i)) :
    Φ.liftSlitWedge i s ⟨w, hw⟩ =
      Φ.secUpper (Φ.slitGluePerm i s) ⟨w, Φ.slitWedge_side_mem_slitUpperSet hw hlt.ne⟩ := by
  let L₀ : ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap - Φ.raySlope (Φ.upperVal i) • Complex.imCLM.toLinearMap
  let U := Φ.slitWedge i ∩ {z : ℂ | L₀ z < Φ.baseRe - Φ.raySlope (Φ.upperVal i) * Φ.baseIm}
  have hConv : Convex ℝ U :=
    (Φ.convex_slitWedge i).inter (convex_halfSpace_lt L₀.isLinear _)
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConv.isPreconnected
  have hmemU {z : ℂ} (hz : z ∈ Φ.slitWedge i) (h : Φ.raySlope z < Φ.raySlope (Φ.upperVal i)) :
      z ∈ U := by
    have hzim := (Φ.mem_slitWedge_iff i z).mp hz |>.1
    have hp : 0 < z.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans hzim)
    have h' : (z.re - Φ.baseRe) / (z.im - Φ.baseIm) < Φ.raySlope (Φ.upperVal i) := h
    rw [div_lt_iff₀ hp] at h'
    exact ⟨hz, by simp only [Set.mem_ofPred_eq, L₀, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; linarith⟩
  have hneU (z : U) : Φ.raySlope z.1 ≠ Φ.raySlope (Φ.upperVal i) := by
    have hzim := (Φ.mem_slitWedge_iff i z.1).mp z.2.1 |>.1
    have hp : 0 < z.1.im - Φ.baseIm :=
      sub_pos.mpr ((Φ.baseIm_lt_of_mem (Φ.upperVal_mem i)).trans hzim)
    intro heq
    have heq' : (z.1.re - Φ.baseRe) / (z.1.im - Φ.baseIm) = Φ.raySlope (Φ.upperVal i) := heq
    rw [div_eq_iff hp.ne'] at heq'
    have hz2 := z.2.2
    simp only [Set.mem_ofPred_eq, L₀, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at hz2
    linarith
  have haU : Φ.slitAnchor i (-1) ∈ U := hmemU (Φ.slitAnchor_mem_slitWedge i (by norm_num))
    (by rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])
  refine Φ.eq_of_continuous_lifts (A := U)
    (γ := fun z ↦ (z.1 : OnePoint ℂ)) (fun z ↦ Φ.slitWedge_notMem_branchValues z.2.1)
    ((Φ.liftSlitWedge i s).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    ((Φ.secUpper (Φ.slitGluePerm i s)).continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
    (fun z ↦ Φ.map_liftSlitWedge i s ⟨z.1, z.2.1⟩)
    (fun z ↦ Φ.map_secUpper _ ⟨z.1, Φ.slitWedge_side_mem_slitUpperSet z.2.1 (hneU z)⟩)
    (a₀ := ⟨Φ.slitAnchor i (-1), haU⟩) ?_ ⟨w, hmemU hw hlt⟩
  have happ := congrArg Subtype.val ((Φ.upperEquiv
    ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_left_mem_slitUpperSet i⟩).apply_symm_apply
    (Φ.slitWedgeEquiv i ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩ s))
  change Φ.liftSlitWedge i s _ = Φ.secUpper (Φ.slitGluePerm i s) _
  rw [← Φ.slitWedgeEquiv_apply_val, ← Φ.upperEquiv_apply_val]
  exact happ.symm

theorem inUpperSheet_slitGluePerm (i : Fin Φ.numSlits) (s : Φ.Sheet) :
    Φ.inUpperSheet (Φ.slitGluePerm i s) = Φ.inUpperSheet s := by
  let _ : PreconnectedSpace (Φ.slitWedge i) :=
    isPreconnected_iff_preconnectedSpace.mp (Φ.convex_slitWedge i).isPreconnected
  have hnot (w : Φ.slitWedge i) : Φ.liftSlitWedge i s w ∉ RealDessin.realProjLine := fun hr ↦ by
    have hm := Φ.map_mem_realProjLine hr
    rw [Φ.map_liftSlitWedge, RealDessin.coe_mem_realProjLine_iff] at hm
    have hw_im := (Φ.mem_slitWedge_iff i w.1).mp w.2 |>.1
    have hp := (Φ.baseIm_pos.trans (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))).trans hw_im
    exact hp.ne' hm
  have hiff := hemisphere_iff_of_notMem_realProjLine (Φ.liftSlitWedge i s).continuous hnot
    ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩
    ⟨Φ.slitAnchor i 1, Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩
  have hr : Φ.liftSlitWedge i s ⟨Φ.slitAnchor i 1, Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩ =
      Φ.secUpper s ⟨Φ.slitAnchor i 1, Φ.slitAnchor_right_mem_slitUpperSet i⟩ :=
    Φ.liftSlitWedge_right_eq_secUpper i s _ (by
      rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])
  have hl : Φ.liftSlitWedge i s ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_mem_slitWedge i (by norm_num)⟩ =
      Φ.secUpper (Φ.slitGluePerm i s)
        ⟨Φ.slitAnchor i (-1), Φ.slitAnchor_left_mem_slitUpperSet i⟩ :=
    Φ.liftSlitWedge_left_eq_secUpper i s _ (by
      rw [Φ.raySlope_slitAnchor]; linarith [Φ.slitSlopeGap_pos i])
  rw [hl, hr, Φ.secUpper_mem_upperHalfProj_iff, Φ.secUpper_mem_upperHalfProj_iff] at hiff
  exact Bool.eq_iff_iff.mpr hiff

/-! ### 2. Local Power-Chart Family and Monodromy Package -/

theorem localMult_pos (p : OnePoint ℂ) : 0 < localMultiplicity Φ.map p :=
  (localMultiplicity_pos_iff (.of_forall Φ.map.holomorphic)).mpr (Φ.map.not_eventuallyConst p)

/-- Disjoint local power-chart data over a target point `y` in chart `e'`. -/
structure PowerChartFamily (y : OnePoint ℂ)
    (e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ) where
  /-- Common radius `δ > 0` in the target chart `e'`. -/
  δ : ℝ
  hδ : 0 < δ
  target_sub : closedBall (e' y) δ ⊆ e'.target
  /-- Disjoint source charts around every preimage point `x ∈ Φ.map ⁻¹' {y}`. -/
  chart : (Φ.map ⁻¹' {y}) → OpenPartialHomeomorph (OnePoint ℂ) ℂ
  /-- Local power-chart radius `δ ^ (1 / mult x)` at each preimage `x`. -/
  rad : (Φ.map ⁻¹' {y}) → ℝ
  chart_spec : ∀ x, (x : OnePoint ℂ) ∈ (chart x).source ∧ chart x x = 0 ∧
    0 < rad x ∧ rad x ^ localMultiplicity Φ.map x.1 = δ ∧
    closedBall 0 (rad x) ⊆ (chart x).target ∧
    ∀ z ∈ (chart x).source, Φ.map z ∈ e'.source ∧
      e' (Φ.map z) - e' y = chart x z ^ localMultiplicity Φ.map x.1
  pairwise_disj : Pairwise (fun x x' ↦ Disjoint (chart x).source (chart x').source)

theorem nonempty_powerChartFamily (y : OnePoint ℂ)
    {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    (hy : y ∈ e'.source) : Nonempty (Φ.PowerChartFamily y e') := by
  obtain ⟨δ, e, r, hδ, hsub, hspec, hdisj, -, -⟩ :=
    exists_disjoint_power_charts Φ.map.holomorphic Φ.map.not_eventuallyConst he' hy
      (fun _ ↦ Set.univ) (fun _ ↦ Filter.univ_mem)
  exact ⟨⟨δ, hδ, hsub, e, r, fun x ↦ ⟨(hspec x).2.1, (hspec x).2.2.1,
    (hspec x).2.2.2.2.1, (hspec x).2.2.2.2.2.1, (hspec x).2.2.2.2.2.2.1,
    (hspec x).2.2.2.2.2.2.2⟩, hdisj⟩⟩

/-- Branch index around all points in the fiber `Φ.map ⁻¹' {y}`. -/
abbrev LoopIdx (y : OnePoint ℂ) : Type :=
  Σ x : {p : OnePoint ℂ // Φ.map p = y}, Fin (localMultiplicity Φ.map x.1)

private theorem card_loopIdx (y : OnePoint ℂ) (fLoop : Fintype (Φ.LoopIdx y)) :
    @Fintype.card (Φ.LoopIdx y) fLoop = TauCeti.RiemannSurface.degree Φ.map := by
  classical
  let fY : Fintype {p : OnePoint ℂ // Φ.map p = y} := Φ.fintypeFiber y
  have hsub : fLoop =
      @Sigma.instFintype _ _ (fun x ↦ Fin.fintype (localMultiplicity Φ.map x.1)) fY :=
    Subsingleton.elim _ _
  rw [hsub, @Fintype.card_sigma _ _ fY (fun x ↦ Fin.fintype (localMultiplicity Φ.map x.1))]
  simp only [Fintype.card_fin]
  rw [degree_eq_fiber_sum Φ.map y]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ (Φ.map.finite_fiber y).mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Φ.map.finite_fiber y).mem_toFinset.mp hp⟩, @Finset.mem_univ _ fY _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Cyclic branch-index shift around each preimage of `y`. -/
def nextLoopIdx (y : OnePoint ℂ) : Perm (Φ.LoopIdx y) :=
  Equiv.sigmaCongrRight fun x ↦ finRotate (localMultiplicity Φ.map x.1)

private theorem finRotate_val_eq {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    (finRotate m ⟨k, hk⟩).1 = (k + 1) % m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [coe_finRotate]; split_ifs with h
  · have hv := Fin.val_eq_of_eq h
    simp only [Fin.val_last] at hv
    rw [hv, Nat.mod_self]
  · have hne : k ≠ m' := fun heq ↦ h (Fin.ext (by simp [heq]))
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem nextLoopIdx_snd_val (y : OnePoint ℂ) (u : Φ.LoopIdx y) :
    (Φ.nextLoopIdx y u).2.1 = (u.2.1 + 1) % localMultiplicity Φ.map u.1.1 :=
  finRotate_val_eq (Φ.localMult_pos u.1.1) u.2.2

private theorem pow_nextLoopIdx_apply (y : OnePoint ℂ) (n : ℕ) (u : Φ.LoopIdx y) :
    ((Φ.nextLoopIdx y ^ n) u) =
      ⟨u.1, ⟨(u.2.1 + n) % localMultiplicity Φ.map u.1.1,
        Nat.mod_lt _ (Φ.localMult_pos u.1.1)⟩⟩ := by
  induction n with
  | zero =>
    rcases u with ⟨x, ⟨k, hk⟩⟩
    rw [pow_zero, Perm.one_apply]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; rw [add_zero, Nat.mod_eq_of_lt hk])))
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      rw [Φ.nextLoopIdx_snd_val]; dsimp only; rw [Nat.mod_add_mod, add_assoc])))

private theorem sameCycle_nextLoopIdx_iff (y : OnePoint ℂ) (u v : Φ.LoopIdx y) :
    (Φ.nextLoopIdx y).SameCycle u v ↔ u.1 = v.1 := by
  refine ⟨fun h ↦ (eq_of_sameCycle (f := Sigma.fst) (fun _ ↦ rfl) h), fun h ↦ ?_⟩
  rcases u with ⟨x, ⟨k₁, hk₁⟩⟩; rcases v with ⟨x₂, ⟨k₂, hk₂⟩⟩
  dsimp only at h; subst h
  refine ⟨(((k₂ + localMultiplicity Φ.map x.1 - k₁) % localMultiplicity Φ.map x.1 : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, Φ.pow_nextLoopIdx_apply]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
    dsimp only
    rw [Nat.add_mod_mod, show k₁ + (k₂ + localMultiplicity Φ.map x.1 - k₁) =
      k₂ + localMultiplicity Φ.map x.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk₂])))

private theorem minimalPeriod_nextLoopIdx (y : OnePoint ℂ) (u : Φ.LoopIdx y) :
    Function.minimalPeriod (Φ.nextLoopIdx y) u = localMultiplicity Φ.map u.1.1 := by
  rcases u with ⟨x, ⟨k, hk⟩⟩
  let m := localMultiplicity Φ.map x.1
  have hm_pos : 0 < m := Φ.localMult_pos x.1
  have hper : Function.IsPeriodicPt (Φ.nextLoopIdx y) m ⟨x, ⟨k, hk⟩⟩ := by
    change (Φ.nextLoopIdx y ^ m) ⟨x, ⟨k, hk⟩⟩ = ⟨x, ⟨k, hk⟩⟩
    rw [Φ.pow_nextLoopIdx_apply]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk])))
  let p := Function.minimalPeriod (Φ.nextLoopIdx y) ⟨x, ⟨k, hk⟩⟩
  have hp_pos : 0 < p := hper.minimalPeriod_pos hm_pos
  refine Nat.le_antisymm (Nat.le_of_dvd hm_pos hper.minimalPeriod_dvd) ?_
  by_contra hlt
  have hp_lt : p < m := not_le.mp hlt
  have heq : (Φ.nextLoopIdx y ^ p) ⟨x, ⟨k, hk⟩⟩ = ⟨x, ⟨k, hk⟩⟩ :=
    Function.isPeriodicPt_minimalPeriod (Φ.nextLoopIdx y) ⟨x, ⟨k, hk⟩⟩
  rw [Φ.pow_nextLoopIdx_apply] at heq
  have hk_eq : (k + p) % m = k := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  by_cases hsum : k + p < m
  · rw [Nat.mod_eq_of_lt hsum] at hk_eq; omega
  · have hmod : (k + p) % m = k + p - m := by
      conv_lhs => rw [show k + p = (k + p - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hk_eq; omega

private theorem orbitCount_nextLoopIdx (y : OnePoint ℂ) :
    orbitCount (Φ.nextLoopIdx y) = (Φ.map ⁻¹' {y}).ncard := by
  rw [TauCeti.orbitCount_def, Set.ncard_def]
  exact Nat.card_congr ⟨Quotient.lift (fun u : Φ.LoopIdx y ↦ u.1)
      (fun u v huv ↦ (Φ.sameCycle_nextLoopIdx_iff y u v).mp huv),
    fun x ↦ Quotient.mk (SameCycle.setoid (Φ.nextLoopIdx y)) ⟨x, ⟨0, Φ.localMult_pos x.1⟩⟩,
    fun q ↦ Quotient.inductionOn q fun u ↦
      Quotient.sound ((Φ.sameCycle_nextLoopIdx_iff y _ u).mpr rfl),
    fun _ ↦ rfl⟩

private theorem rpow_inv_mem_target {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') (x : Φ.map ⁻¹' {y}) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < F.δ)
    (θ : ℝ) :
    let m : ℝ := localMultiplicity Φ.map x.1
    (((r ^ (m⁻¹) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ (F.chart x).target ∧
      (r ^ ((localMultiplicity Φ.map x.1 : ℝ)⁻¹)) ^ localMultiplicity Φ.map x.1 = r := by
  let m := localMultiplicity Φ.map x.1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Φ.localMult_pos x.1).ne'
  obtain ⟨_, _, hr_pos, hr_pow, hr_sub, _⟩ := F.chart_spec x
  have hpow_eq : (r ^ ((m : ℝ)⁻¹)) ^ m = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  refine ⟨hr_sub ?_, hpow_eq⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0 _),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  by_contra hgt
  have hle : F.δ ≤ r := by
    rw [← hr_pow, ← hpow_eq]
    exact pow_le_pow_left₀ hr_pos.le (not_le.mp hgt).le m
  linarith

/-- Circle of radius `ρ` around `y` in target chart `e'`. -/
def targetCircle {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (_ : Φ.PowerChartFamily y e') (ρ θ₀ t : ℝ) : OnePoint ℂ :=
  e'.symm (e' y + (ρ : ℂ) * Complex.exp ((((θ₀ + t) : ℝ) : ℂ) * Complex.I))

theorem targetCircle_def {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') (ρ θ₀ t : ℝ) :
    Φ.targetCircle F ρ θ₀ t =
      e'.symm (e' y + (ρ : ℂ) * Complex.exp ((((θ₀ + t) : ℝ) : ℂ) * Complex.I)) := by rfl

/-- Local power-chart lift of `targetCircle F ρ θ₀` starting at branch sheet `u`. -/
def liftCircle {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') (ρ θ₀ : ℝ) (u : Φ.LoopIdx y) (t : ℝ) : OnePoint ℂ :=
  let m : ℝ := localMultiplicity Φ.map u.1.1
  (F.chart u.1).symm (((ρ ^ (m⁻¹) : ℝ) : ℂ) *
    Complex.exp ((((θ₀ + t + 2 * Real.pi * u.2.1) / m : ℝ) : ℂ) * Complex.I))

private theorem exp_mul_div_two_pi {m k : ℕ} (hm_ne : (m : ℝ) ≠ 0) (α : ℝ) :
    Complex.exp ((m : ℂ) * ((((α + 2 * Real.pi * k) / (m : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((α : ℂ) * Complex.I) := by
  have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm_ne
  have hexp_eq : (m : ℂ) * ((((α + 2 * Real.pi * k) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (α : ℂ) * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hm_c]
  rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem liftCircle_spec {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (u : Φ.LoopIdx y) :
    Continuous (Φ.liftCircle F ρ θ₀ u) ∧
      (∀ t : ℝ, Φ.map (Φ.liftCircle F ρ θ₀ u t) = Φ.targetCircle F ρ θ₀ t) ∧
      Φ.liftCircle F ρ θ₀ u (2 * Real.pi) = Φ.liftCircle F ρ θ₀ (Φ.nextLoopIdx y u) 0 := by
  let m := localMultiplicity Φ.map u.1.1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Φ.localMult_pos u.1.1).ne'
  obtain ⟨_, _, _, _, _, hpow⟩ := F.chart_spec u.1
  let curve (t : ℝ) : ℂ := ((ρ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) *
    Complex.exp ((((θ₀ + t + 2 * Real.pi * u.2.1) / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hcurve_cont : Continuous curve :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (((continuous_const.add continuous_id).add continuous_const).div_const _)).mul
        continuous_const))
  have hcurve_mem (t : ℝ) : curve t ∈ (F.chart u.1).target :=
    (Φ.rpow_inv_mem_target F u.1 hρ0.le hρ _).1
  have hr_pow : (ρ ^ ((m : ℝ)⁻¹)) ^ m = ρ := (Φ.rpow_inv_mem_target F u.1 hρ0.le hρ 0).2
  refine ⟨(F.chart u.1).continuousOn_symm.comp_continuous hcurve_cont hcurve_mem, fun t ↦ ?_, ?_⟩
  · have hz_eq : Φ.liftCircle F ρ θ₀ u t = (F.chart u.1).symm (curve t) := rfl
    obtain ⟨hf_src, hf_eq⟩ := hpow _ (hz_eq ▸ (F.chart u.1).map_target (hcurve_mem t))
    have htar_mem : e' y + (ρ : ℂ) * Complex.exp ((((θ₀ + t) : ℝ) : ℂ) * Complex.I) ∈
        e'.target := by
      apply F.target_sub; rw [mem_closedBall, dist_self_add_left, norm_mul,
        Complex.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ.le
    refine e'.injOn hf_src (e'.map_target htar_mem) ?_
    rw [sub_eq_iff_eq_add'] at hf_eq
    change e' (Φ.map (Φ.liftCircle F ρ θ₀ u t)) =
      e' (e'.symm (e' y + (ρ : ℂ) * Complex.exp ((((θ₀ + t) : ℝ) : ℂ) * Complex.I)))
    rw [hf_eq, e'.right_inv htar_mem, hz_eq, (F.chart u.1).right_inv (hcurve_mem t)]
    dsimp only [curve]
    rw [mul_pow, ← Complex.ofReal_pow, hr_pow, ← Complex.exp_nat_mul]
    exact congrArg (e' y + (ρ : ℂ) * ·) (exp_mul_div_two_pi hm_ne (θ₀ + t))
  · have hmod := Φ.nextLoopIdx_snd_val y u
    rcases u with ⟨x, ⟨k, hk⟩⟩
    have hm_def : m = localMultiplicity Φ.map x.1 := rfl
    dsimp only at hmod
    change (F.chart x).symm (curve (2 * Real.pi)) =
      (F.chart x).symm (((ρ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) *
        Complex.exp ((((θ₀ + 0 + 2 * Real.pi * (Φ.nextLoopIdx y ⟨x, ⟨k, hk⟩⟩).2.1) /
          (m : ℝ) : ℝ) : ℂ) * Complex.I))
    rw [hmod, ← hm_def]; congr 1; dsimp only [curve]; congr 1
    by_cases h1 : k + 1 < m
    · rw [Nat.mod_eq_of_lt h1]; congr 1; push_cast; ring
    · have heq : k + 1 = m := by omega
      rw [heq, Nat.mod_self, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      have hk_real : (k : ℝ) + 1 = m := by exact_mod_cast heq
      have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm_ne
      have hk_c : (k : ℂ) = (m : ℂ) - 1 := by
        exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) - 1)
      push_cast; rw [hk_c]; field_simp [hm_c]; ring

/-- Equivalence identifying `LoopIdx y` with the fiber at the starting point of `targetCircle`. -/
def loopStartEquiv {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (hReg : Φ.targetCircle F ρ θ₀ 0 ∉ Φ.map.branchValues) :
    Φ.LoopIdx y ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ θ₀ 0} := by
  let fFib := Φ.fintypeFiber (Φ.targetCircle F ρ θ₀ 0)
  let fY := Φ.fintypeFiber y
  let fLoop : Fintype (Φ.LoopIdx y) := @Sigma.instFintype _ _ (fun _ ↦ Fin.fintype _) fY
  let G : Φ.LoopIdx y → {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ θ₀ 0} :=
    fun u ↦ ⟨Φ.liftCircle F ρ θ₀ u 0, (Φ.liftCircle_spec F hρ0 hρ θ₀ u).2.1 0⟩
  have hinj : Function.Injective G := by
    rintro ⟨x₁, ⟨k₁, hk₁⟩⟩ ⟨x₂, ⟨k₂, hk₂⟩⟩ heq
    have hval : Φ.liftCircle F ρ θ₀ ⟨x₁, ⟨k₁, hk₁⟩⟩ 0 = Φ.liftCircle F ρ θ₀ ⟨x₂, ⟨k₂, hk₂⟩⟩ 0 :=
      congrArg Subtype.val heq
    have hsrc (u : Φ.LoopIdx y) : Φ.liftCircle F ρ θ₀ u 0 ∈ (F.chart u.1).source :=
      (F.chart u.1).map_target (Φ.rpow_inv_mem_target F u.1 hρ0.le hρ _).1
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      exact (F.pairwise_disj hne).le_bot ⟨hsrc ⟨x₁, ⟨k₁, hk₁⟩⟩, hval ▸ hsrc ⟨x₂, ⟨k₂, hk₂⟩⟩⟩
    subst hx_eq
    let m := localMultiplicity Φ.map x₁.1
    have hm_pos : 0 < m := Φ.localMult_pos x₁.1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hchart := congrArg (F.chart x₁) hval
    change (F.chart x₁) ((F.chart x₁).symm _) = (F.chart x₁) ((F.chart x₁).symm _) at hchart
    rw [(F.chart x₁).right_inv (Φ.rpow_inv_mem_target F x₁ hρ0.le hρ _).1,
      (F.chart x₁).right_inv (Φ.rpow_inv_mem_target F x₁ hρ0.le hρ _).1] at hchart
    have hr_ne : ((ρ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ0 _).ne'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hr_ne hchart)
    have him := congrArg Complex.im hn
    have hpi : 0 < 2 * Real.pi := by positivity
    have hrel : (k₁ : ℝ) - k₂ = (n : ℝ) * m := by
      have him' : (θ₀ + 2 * Real.pi * k₁) / (m : ℝ) =
          (θ₀ + 2 * Real.pi * k₂) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im] using him
      have h1 := congrArg (· * (m : ℝ)) him'
      rw [div_mul_cancel₀ _ hm_ne, add_mul, div_mul_cancel₀ _ hm_ne] at h1
      nlinarith
    have hn0 : n = 0 := by
      have hk_lt : (k₁ : ℝ) - k₂ < m := by
        linarith [(by exact_mod_cast hk₁ : (k₁ : ℝ) < m), (Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)]
      have hk_gt : -(m : ℝ) < (k₁ : ℝ) - k₂ := by
        linarith [(by exact_mod_cast hk₂ : (k₂ : ℝ) < m), (Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)]
      rw [hrel] at hk_lt hk_gt
      have hlt1 : (n : ℝ) < 1 := by nlinarith [(by exact_mod_cast hm_pos : (0 : ℝ) < m)]
      have hgt1 : (-1 : ℝ) < n := by nlinarith [(by exact_mod_cast hm_pos : (0 : ℝ) < m)]
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast hgt1, by exact_mod_cast hlt1⟩
      omega
    subst hn0; simp only [Int.cast_zero, zero_mul, sub_eq_zero, Nat.cast_inj] at hrel
    subst hrel; rfl
  have hcard : @Fintype.card _ fLoop = @Fintype.card _ fFib := by
    rw [Φ.card_loopIdx y fLoop, Φ.card_fintypeFiber_of_notMem_branchValues hReg]
  exact Equiv.ofBijective G ((@Fintype.bijective_iff_injective_and_card _ _ fLoop fFib G).mpr
    ⟨hinj, hcard⟩)

@[simp] theorem loopStartEquiv_apply_val {y : OnePoint ℂ}
    {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (F : Φ.PowerChartFamily y e') {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (hReg : Φ.targetCircle F ρ θ₀ 0 ∉ Φ.map.branchValues) (u : Φ.LoopIdx y) :
    (Φ.loopStartEquiv F hρ0 hρ θ₀ hReg u).1 = Φ.liftCircle F ρ θ₀ u 0 := by rfl

theorem tendsto_radial_of_liftCircle {y : OnePoint ℂ}
    {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (F : Φ.PowerChartFamily y e') {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ t_ang : ℝ) (u : Φ.LoopIdx y)
    {g : ℝ → OnePoint ℂ} (hg_cont : ContinuousOn g (Set.Ioc 0 ρ))
    (hReg : ∀ r ∈ Set.Ioc 0 ρ,
      e'.symm (e' y + (r : ℂ) * Complex.exp ((((θ₀ + t_ang) : ℝ) : ℂ) * Complex.I)) ∉
        Φ.map.branchValues)
    (hg_map : ∀ r ∈ Set.Ioc 0 ρ,
      Φ.map (g r) =
        e'.symm (e' y + (r : ℂ) * Complex.exp ((((θ₀ + t_ang) : ℝ) : ℂ) * Complex.I)))
    (hg_end : g ρ = Φ.liftCircle F ρ θ₀ u t_ang) :
    Tendsto g (𝓝[>] 0) (𝓝 u.1.1) := by
  let m := localMultiplicity Φ.map u.1.1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Φ.localMult_pos u.1.1).ne'
  obtain ⟨hx_src, hx_zero, _, _, _, hpow⟩ := F.chart_spec u.1
  let rad (r : ℝ) : OnePoint ℂ := (F.chart u.1).symm (((r ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) *
    Complex.exp ((((θ₀ + t_ang + 2 * Real.pi * u.2.1) / (m : ℝ) : ℝ) : ℂ) * Complex.I))
  have hrad_mem {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ ρ) :=
    Φ.rpow_inv_mem_target F u.1 hr0 (hr_le.trans_lt hρ)
      ((θ₀ + t_ang + 2 * Real.pi * u.2.1) / (m : ℝ))
  have hrad_cont : ContinuousOn rad (Set.Icc 0 ρ) :=
    (F.chart u.1).continuousOn_symm.comp
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))).mul continuousOn_const)
      fun _ hr ↦ (hrad_mem hr.1 hr.2).1
  have hrad_zero : rad 0 = u.1.1 := by
    dsimp only [rad]
    rw [Real.zero_rpow (inv_ne_zero hm_ne), Complex.ofReal_zero, zero_mul, ← hx_zero,
      (F.chart u.1).left_inv hx_src]
  have hrad_map {r : ℝ} (hr : r ∈ Set.Ioc 0 ρ) :
      Φ.map (rad r) =
        e'.symm (e' y + (r : ℂ) * Complex.exp ((((θ₀ + t_ang) : ℝ) : ℂ) * Complex.I)) := by
    obtain ⟨hf_src, hf_eq⟩ := hpow _ ((F.chart u.1).map_target (hrad_mem hr.1.le hr.2).1)
    have htar : e' y + (r : ℂ) * Complex.exp ((((θ₀ + t_ang) : ℝ) : ℂ) * Complex.I) ∈
        e'.target := by
      apply F.target_sub; rw [mem_closedBall, dist_self_add_left, norm_mul,
        Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2.trans hρ.le
    refine e'.injOn hf_src (e'.map_target htar) ?_
    rw [sub_eq_iff_eq_add'] at hf_eq; rw [hf_eq, e'.right_inv htar]
    change e' y + ((F.chart u.1) ((F.chart u.1).symm _)) ^ m = _
    rw [(F.chart u.1).right_inv (hrad_mem hr.1.le hr.2).1, mul_pow, ← Complex.ofReal_pow,
      (hrad_mem hr.1.le hr.2).2, ← Complex.exp_nat_mul, exp_mul_div_two_pi hm_ne (θ₀ + t_ang)]
  let _ : PreconnectedSpace (Set.Ioc 0 ρ) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioc 0 ρ).isPreconnected
  have heq_on : ∀ r : Set.Ioc 0 ρ, g r.1 = rad r.1 :=
    Φ.eq_of_continuous_lifts (A := Set.Ioc 0 ρ)
      (fun r ↦ hReg r.1 r.2) hg_cont.domRestrict
      (hrad_cont.mono Set.Ioc_subset_Icc_self).domRestrict
      (fun r ↦ hg_map r.1 r.2) (fun r ↦ hrad_map r.2)
      (a₀ := ⟨ρ, hρ0, le_rfl⟩) hg_end
  have htend : Tendsto rad (𝓝[>] 0) (𝓝 u.1.1) := by
    rw [← hrad_zero]
    exact (hrad_cont 0 ⟨le_rfl, hρ0.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioc_mem_nhdsGT hρ0)
        Set.Ioc_subset_Icc_self))
  refine htend.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hρ0] with r hr
  exact (heq_on ⟨r, hr⟩).symm

theorem monodromy_package {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (hReg : Φ.targetCircle F ρ θ₀ 0 ∉ Φ.map.branchValues)
    (E₀ : Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ θ₀ 0})
    (μ : Perm Φ.Sheet)
    (hloop : ∀ s : Φ.Sheet,
      Φ.liftCircle F ρ θ₀ ((Φ.loopStartEquiv F hρ0 hρ θ₀ hReg).symm (E₀ s)) (2 * Real.pi) =
        (E₀ (μ s)).1) :
    let Ψ := E₀.trans (Φ.loopStartEquiv F hρ0 hρ θ₀ hReg).symm
    (∀ s : Φ.Sheet, Ψ (μ s) = Φ.nextLoopIdx y (Ψ s)) ∧
      orbitCount μ = (Φ.map ⁻¹' {y}).ncard ∧
      Function.Surjective (fun s ↦ (Ψ s).1) ∧
      (∀ s₁ s₂ : Φ.Sheet, μ.SameCycle s₁ s₂ ↔ (Ψ s₁).1 = (Ψ s₂).1) ∧
      (∀ s : Φ.Sheet, Function.minimalPeriod μ s = localMultiplicity Φ.map (Ψ s).1.1) := by
  intro Ψ
  have hconj (s : Φ.Sheet) : Ψ (μ s) = Φ.nextLoopIdx y (Ψ s) := by
    apply (Φ.loopStartEquiv F hρ0 hρ θ₀ hReg).injective; apply Subtype.ext
    dsimp only [Ψ, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, Φ.loopStartEquiv_apply_val, ← (Φ.liftCircle_spec F hρ0 hρ θ₀ _).2.2,
      hloop s]
  have hperm : Ψ.symm.permCongr (Φ.nextLoopIdx y) = μ :=
    Equiv.ext fun s ↦ Ψ.injective <| by
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Ψ.apply_symm_apply, hconj]
  refine ⟨hconj, ?_, fun x ↦ ⟨Ψ.symm ⟨x, ⟨0, Φ.localMult_pos x.1⟩⟩, by simp⟩,
    fun s₁ s₂ ↦ ?_, fun s ↦ ?_⟩
  · rw [← hperm, Equiv.orbitCount_permCongr, Φ.orbitCount_nextLoopIdx]
  · rw [← Φ.sameCycle_nextLoopIdx_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hm, semiconj_zpow hconj]⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
    apply Ψ.injective; rw [semiconj_zpow hconj, hm]
  · rw [← Φ.minimalPeriod_nextLoopIdx y (Ψ s)]
    have hper_iff (n : ℕ) :
        Function.IsPeriodicPt μ n s ↔ Function.IsPeriodicPt (Φ.nextLoopIdx y) n (Ψ s) := by
      change (μ ^ n) s = s ↔ (Φ.nextLoopIdx y ^ n) (Ψ s) = Ψ s
      have hz := semiconj_zpow hconj n s
      simp only [zpow_natCast] at hz
      rw [← hz, Ψ.injective.eq_iff]
    have h1 := (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod μ s)
    have h2 := (hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod (Φ.nextLoopIdx y) (Ψ s))
    exact Nat.dvd_antisymm h2.minimalPeriod_dvd h1.minimalPeriod_dvd

theorem liftCircle_step_chart {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (F : Φ.PowerChartFamily y e') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (u : Φ.LoopIdx y) {a b : ℝ} (hab : a ≤ b) {U : Set ℂ}
    (hReg : ∀ z ∈ U, (z : OnePoint ℂ) ∉ Φ.map.branchValues)
    (sec : C(U, OnePoint ℂ)) (hsec : ∀ z : U, Φ.map (sec z) = (z.1 : OnePoint ℂ))
    {w : ℝ → ℂ} (hw_cont : Continuous w)
    (hw_tc : ∀ t : ℝ, Φ.targetCircle F ρ θ₀ t = (w t : OnePoint ℂ))
    (hw_mem : ∀ t ∈ Set.Icc a b, w t ∈ U)
    (ha : Φ.liftCircle F ρ θ₀ u a = sec ⟨w a, hw_mem a ⟨le_rfl, hab⟩⟩) :
    Φ.liftCircle F ρ θ₀ u b = sec ⟨w b, hw_mem b ⟨hab, le_rfl⟩⟩ := by
  let _ : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc a b).isPreconnected
  let g₂ : Set.Icc a b → OnePoint ℂ := fun t ↦ sec ⟨w t.1, hw_mem t.1 t.2⟩
  have hg₂ : Continuous g₂ :=
    sec.continuous.comp (Continuous.subtype_mk (hw_cont.comp continuous_subtype_val) _)
  exact Φ.eq_of_continuous_lifts (A := Set.Icc a b) (g₂ := g₂)
    (γ := fun t ↦ Φ.targetCircle F ρ θ₀ t.1)
    (fun t ↦ by rw [hw_tc t.1]; exact hReg _ (hw_mem t.1 t.2))
    ((Φ.liftCircle_spec F hρ0 hρ θ₀ u).1.comp continuous_subtype_val) hg₂
    (fun t ↦ (Φ.liftCircle_spec F hρ0 hρ θ₀ u).2.1 t.1)
    (fun t ↦ by dsimp only [g₂]; rw [hw_tc t.1]; exact hsec _)
    (a₀ := ⟨a, le_rfl, hab⟩) ha ⟨b, hab, le_rfl⟩

theorem liftCircle_two_pi_of_conj_pi {y : OnePoint ℂ}
    {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (F : Φ.PowerChartFamily y e') {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < F.δ) (θ₀ : ℝ)
    (hReg_up : ∀ t ∈ Set.Icc 0 Real.pi, Φ.targetCircle F ρ θ₀ t ∉ Φ.map.branchValues)
    (hconj_tc : ∀ t : ℝ,
      RealDessin.conjProj (Φ.targetCircle F ρ θ₀ (2 * Real.pi - t)) = Φ.targetCircle F ρ θ₀ t)
    (u u₁ : Φ.LoopIdx y)
    (hpi : RealDessin.conjProj (Φ.liftCircle F ρ θ₀ u₁ Real.pi) =
      Φ.liftCircle F ρ θ₀ u Real.pi) :
    Φ.liftCircle F ρ θ₀ u (2 * Real.pi) =
      RealDessin.conjProj (Φ.liftCircle F ρ θ₀ u₁ 0) := by
  let I := Set.Icc Real.pi (2 * Real.pi)
  let _ : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp
      (convex_Icc Real.pi (2 * Real.pi)).isPreconnected
  let g₂ : I → OnePoint ℂ := fun t ↦
    RealDessin.conjProjHomeomorph (Φ.liftCircle F ρ θ₀ u₁ (2 * Real.pi - t.1))
  have hg₂ : Continuous g₂ := RealDessin.conjProjHomeomorph.continuous.comp
    ((Φ.liftCircle_spec F hρ0 hρ θ₀ u₁).1.comp (continuous_const.sub continuous_subtype_val))
  have hmem_up (t : I) : 2 * Real.pi - t.1 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have heq := Φ.eq_of_continuous_lifts (A := I) (g₂ := g₂)
    (γ := fun t ↦ Φ.targetCircle F ρ θ₀ t.1)
    (fun t ↦ by
      rw [← hconj_tc t.1, Φ.conjProj_mem_branchValues_iff]
      exact hReg_up _ (hmem_up t))
    ((Φ.liftCircle_spec F hρ0 hρ θ₀ u).1.comp continuous_subtype_val) hg₂
    (fun t ↦ (Φ.liftCircle_spec F hρ0 hρ θ₀ u).2.1 t.1)
    (fun t ↦ by
      dsimp only [g₂]; rw [RealDessin.conjProjHomeomorph_apply, Φ.map_conjProj,
        (Φ.liftCircle_spec F hρ0 hρ θ₀ u₁).2.1, hconj_tc])
    (a₀ := ⟨Real.pi, le_rfl, by linarith [Real.pi_pos]⟩)
    (by
      dsimp only [g₂]; rw [RealDessin.conjProjHomeomorph_apply]
      exact hpi.symm.trans
        (congrArg (fun x ↦ RealDessin.conjProj (Φ.liftCircle F ρ θ₀ u₁ x)) (by ring)))
    ⟨2 * Real.pi, by linarith [Real.pi_pos], le_rfl⟩
  dsimp only [g₂] at heq
  rwa [RealDessin.conjProjHomeomorph_apply, sub_self] at heq

/-! ### 3. Orbit Counts of Slit-Gluing and Finite Real Monodromy -/

/-- The cycle count of `slitGluePerm i` equals the fiber cardinality over `upperVal i`. -/
theorem orbitCount_slitGluePerm (i : Fin Φ.numSlits) :
    orbitCount (Φ.slitGluePerm i) = (Φ.map ⁻¹' {(Φ.upperVal i : OnePoint ℂ)}).ncard := by
  let b := Φ.upperVal i
  have hb_mem : b ∈ Φ.upperBranchFinset := Φ.upperVal_mem i
  have hv_im : 0 < b.im - Φ.baseIm := sub_pos.mpr (Φ.baseIm_lt_of_mem hb_mem)
  let v : ℂ := b - Φ.basePoint
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_im.ne' (by simpa [v] using congrArg Complex.im h0)
  let L : ℝ := ‖v‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hv_ne
  let α : ℝ := Complex.arg v
  have hv_exp : (L : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = v :=
    Complex.norm_mul_exp_arg_mul_I v
  obtain ⟨F⟩ := Φ.nonempty_powerChartFamily (b : OnePoint ℂ)
    (IsManifold.subset_maximalAtlas (Or.inl rfl)) (by simp)
  have hclosed_other : IsClosed (⋃ j ∈ Finset.univ.erase i, Φ.slitRay j) :=
    (Finset.univ.erase i).finite_toSet.isClosed_biUnion fun j _ ↦ Φ.isClosed_slitRay j
  have hb_not_other : b ∉ ⋃ j ∈ Finset.univ.erase i, Φ.slitRay j := by
    intro hm; rcases Set.mem_iUnion₂.mp hm with ⟨j, hj, hbj⟩
    exact (Φ.disjoint_slitRay (Finset.mem_erase.mp hj).1).le_bot
      ⟨hbj, Φ.upperVal_mem_slitRay i⟩
  obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ :=
    Metric.isOpen_iff.mp hclosed_other.isOpen_compl b hb_not_other
  let ρ : ℝ := min (F.δ / 2) (min (r_sep / 2) ((b.im - Φ.baseIm) / 2))
  have hρ0 : 0 < ρ := lt_min (half_pos F.hδ) (lt_min (half_pos hr_sep_pos) (half_pos hv_im))
  have hρ : ρ < F.δ := (min_le_left _ _).trans_lt (half_lt_self F.hδ)
  have hρ_sep : ρ < r_sep :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_sep_pos)
  have hρ_im : ρ < b.im - Φ.baseIm :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hv_im)
  let w_ang (φ : ℝ) : ℂ := b + (ρ : ℂ) * Complex.exp ((((α + φ) : ℝ) : ℂ) * Complex.I)
  have hw_zero : w_ang 0 ∈ Φ.slitWedge i := by
    have heq : w_ang 0 = Φ.basePoint + (1 + ρ / L) • (b - Φ.basePoint) := by
      dsimp only [w_ang]; rw [add_zero]
      have hdiv : Complex.exp ((α : ℂ) * Complex.I) = v / (L : ℂ) := by
        rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hL_pos.ne'), mul_comm]; exact hv_exp
      rw [hdiv, Complex.real_smul]; push_cast
      have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
      dsimp only [v]; field_simp [hL_c]; ring
    have hray : w_ang 0 ∈ Φ.slitRay i :=
      (Φ.mem_slitRay_iff i _).mpr ⟨1 + ρ / L, by linarith [div_pos hρ0 hL_pos], heq⟩
    have hgap : |Φ.raySlope (w_ang 0) - Φ.raySlope (Φ.upperVal i)| < Φ.slitSlopeGap i := by
      rw [(Φ.raySlope_of_mem_slitRay hray).2, sub_self, abs_zero]
      exact Φ.slitSlopeGap_pos i
    rw [Φ.mem_slitWedge_iff]
    refine ⟨?_, hgap⟩
    change b.im < (w_ang 0).im
    rw [heq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.sub_re, zero_mul, add_zero, basePoint_im]
    have : 0 < ρ / L * (b.im - Φ.baseIm) := by positivity
    linarith
  have hw_cont : Continuous w_ang :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)))
  obtain ⟨ε_w, hε_w_pos, hε_w_sub⟩ :=
    Metric.isOpen_iff.mp ((Φ.isOpen_slitWedge i).preimage hw_cont) 0 hw_zero
  let ε : ℝ := min (ε_w / 2) (Real.pi / 4)
  have hε0 : 0 < ε := lt_min (half_pos hε_w_pos) (by positivity)
  have hε_pi : ε < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hw_wedge {φ : ℝ} (hφ : |φ| ≤ ε) : w_ang φ ∈ Φ.slitWedge i := by
    apply hε_w_sub; rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hφ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε_w_pos))
  have hcross (φ : ℝ) :
      ((w_ang φ).re - Φ.baseRe) * (b.im - Φ.baseIm) -
        ((w_ang φ).im - Φ.baseIm) * (b.re - Φ.baseRe) = -L * ρ * Real.sin φ := by
    have hmul : Complex.exp ((((α + φ) : ℝ) : ℂ) * Complex.I) =
        (v / (L : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add,
        show Complex.exp ((α : ℂ) * Complex.I) = v / (L : ℂ) by
          rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hL_pos.ne'), mul_comm]; exact hv_exp]
    have hsub_w : w_ang φ - Φ.basePoint =
        v + (ρ / L : ℝ) • (v * Complex.exp ((φ : ℂ) * Complex.I)) := by
      dsimp only [w_ang]; rw [hmul, Complex.real_smul]; push_cast
      have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
      dsimp only [v]; field_simp [hL_c]; ring
    have hre := congrArg Complex.re hsub_w
    have him := congrArg Complex.im hsub_w
    simp only [Complex.sub_re, Complex.sub_im, basePoint_re, basePoint_im, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, add_zero] at hre him
    have hnorm_sq : v.re ^ 2 + v.im ^ 2 = L ^ 2 := by
      dsimp only [L]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hvb_re : v.re = b.re - Φ.baseRe := rfl
    have hvb_im : v.im = b.im - Φ.baseIm := rfl
    rw [← hvb_re, ← hvb_im, hre, him]
    calc (v.re + ρ / L * (v.re * Real.cos φ - v.im * Real.sin φ)) * v.im -
        (v.im + ρ / L * (v.re * Real.sin φ + v.im * Real.cos φ)) * v.re
      _ = -(ρ / L) * (v.re ^ 2 + v.im ^ 2) * Real.sin φ := by ring
      _ = -(ρ / L) * L ^ 2 * Real.sin φ := by rw [hnorm_sq]
      _ = -L * ρ * Real.sin φ := by field_simp [hL_pos.ne']
  have hw_upper {φ : ℝ} (hφ1 : ε ≤ φ) (hφ2 : φ ≤ 2 * Real.pi - ε) :
      w_ang φ ∈ Φ.slitUpperSet := by
    have him_ge : b.im - ρ ≤ (w_ang φ).im := by
      have habs : |(w_ang φ).im - b.im| ≤ ρ := by
        refine (Complex.abs_im_le_norm (w_ang φ - b)).trans ?_
        dsimp only [w_ang]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith [(abs_le.mp habs).1]
    have him_pos : 0 < (w_ang φ).im := by
      have hb_gt : Φ.baseIm + ρ < b.im := by linarith
      linarith [Φ.baseIm_pos]
    refine ⟨him_pos, fun hm ↦ ?_⟩
    rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rcases hj with ⟨heq_ray, _⟩
      have hcr := hcross φ
      rw [heq_ray, sub_self] at hcr
      have hsin0 : Real.sin φ = 0 := by
        have := mul_eq_zero.mp hcr.symm
        rcases this with hLρ | hs
        · exfalso; nlinarith
        · exact hs
      rcases eq_or_ne φ Real.pi with rfl | hne_pi
      · have hpi_im : (w_ang Real.pi).im = b.im - ρ / L * (b.im - Φ.baseIm) := by
          have hmul : Complex.exp ((((α + Real.pi) : ℝ) : ℂ) * Complex.I) = -(v / (L : ℂ)) := by
            rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
              neg_inj, eq_div_iff (Complex.ofReal_ne_zero.mpr hL_pos.ne'), mul_comm]
            exact hv_exp
          dsimp only [w_ang]; rw [hmul]
          have hdiv_im : ((ρ : ℂ) * -(v / (L : ℂ))).im = -(ρ / L * v.im) := by
            rw [mul_neg, Complex.neg_im, ← mul_div_assoc, Complex.div_ofReal_im,
              Complex.im_ofReal_mul]; ring
          rw [Complex.add_im, hdiv_im]; rfl
        have : 0 < ρ / L * (b.im - Φ.baseIm) := by positivity
        linarith
      · rcases lt_or_gt_of_ne hne_pi with hlt | hgt
        · exact (Real.sin_pos_of_pos_of_lt_pi (hε0.trans_le hφ1) hlt).ne' hsin0
        · have hsub_pos : 0 < 2 * Real.pi - φ := by linarith [hε0, hφ2]
          have hsub_lt : 2 * Real.pi - φ < Real.pi := by linarith
          have hs_neg : Real.sin φ = -Real.sin (2 * Real.pi - φ) := by
            rw [Real.sin_two_pi_sub, neg_neg]
          linarith [Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt]
    · have hball : w_ang φ ∈ ball b r_sep := by
        rw [mem_ball, dist_eq_norm]; dsimp only [w_ang]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ_sep
      exact hr_sep_sub hball (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        hj⟩)
  let θ₀ := α - ε
  have htc_eq (t : ℝ) : Φ.targetCircle F ρ θ₀ t = ((w_ang (-ε + t) : ℂ) : OnePoint ℂ) := by
    dsimp only [targetCircle, w_ang, θ₀]
    have h1 : α - ε + t = α + (-ε + t) := by ring
    rw [h1]
    simp only [OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply]
  have hw0_slope : Φ.raySlope b < Φ.raySlope (w_ang (-ε)) := by
    have hcr := hcross (-ε)
    have hsin_neg : Real.sin (-ε) < 0 := by
      rw [Real.sin_neg]; linarith [Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])]
    have hpos_cr : 0 < ((w_ang (-ε)).re - Φ.baseRe) * (b.im - Φ.baseIm) -
        ((w_ang (-ε)).im - Φ.baseIm) * (b.re - Φ.baseRe) := by
      rw [hcr, show -L * ρ * Real.sin (-ε) = L * ρ * (-Real.sin (-ε)) by ring]
      exact mul_pos (mul_pos hL_pos hρ0) (neg_pos.mpr hsin_neg)
    have hb_gt : Φ.baseIm < b.im := Φ.baseIm_lt_of_mem hb_mem
    have hw_im : 0 < (w_ang (-ε)).im - Φ.baseIm :=
      sub_pos.mpr (hb_gt.trans ((Φ.mem_slitWedge_iff i _).mp
        (hw_wedge (by rw [abs_neg, abs_of_pos hε0]))).1)
    change (b.re - Φ.baseRe) / (b.im - Φ.baseIm) <
      ((w_ang (-ε)).re - Φ.baseRe) / ((w_ang (-ε)).im - Φ.baseIm)
    rw [div_lt_div_iff₀ hv_im hw_im]; linarith
  have hw2_slope : Φ.raySlope (w_ang ε) < Φ.raySlope b := by
    have hcr := hcross ε
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hneg_cr : ((w_ang ε).re - Φ.baseRe) * (b.im - Φ.baseIm) -
        ((w_ang ε).im - Φ.baseIm) * (b.re - Φ.baseRe) < 0 := by
      rw [hcr, show -L * ρ * Real.sin ε = -(L * ρ * Real.sin ε) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hL_pos hρ0) hsin_pos)
    have hb_gt : Φ.baseIm < b.im := Φ.baseIm_lt_of_mem hb_mem
    have hw_im : 0 < (w_ang ε).im - Φ.baseIm :=
      sub_pos.mpr (hb_gt.trans ((Φ.mem_slitWedge_iff i _).mp
        (hw_wedge (by rw [abs_of_pos hε0]))).1)
    change ((w_ang ε).re - Φ.baseRe) / ((w_ang ε).im - Φ.baseIm) <
      (b.re - Φ.baseRe) / (b.im - Φ.baseIm)
    rw [div_lt_div_iff₀ hw_im hv_im]; linarith
  have hw0_up : w_ang (-ε) ∈ Φ.slitUpperSet :=
    Φ.slitWedge_side_mem_slitUpperSet (hw_wedge (by rw [abs_neg, abs_of_pos hε0])) hw0_slope.ne'
  have hReg0 : Φ.targetCircle F ρ θ₀ 0 ∉ Φ.map.branchValues := by
    rw [htc_eq 0, add_zero]; exact Φ.slitUpperSet_notMem_branchValues hw0_up
  let E₀ : Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ θ₀ 0} :=
    (Φ.upperEquiv ⟨w_ang (-ε), hw0_up⟩).trans (Equiv.subtypeEquivRight fun p ↦ by
      rw [htc_eq 0, add_zero])
  refine (Φ.monodromy_package F hρ0 hρ θ₀ hReg0 E₀ (Φ.slitGluePerm i) fun s ↦ ?_).2.1
  let u := (Φ.loopStartEquiv F hρ0 hρ θ₀ hReg0).symm (E₀ s)
  have hu0 : Φ.liftCircle F ρ θ₀ u 0 = Φ.secUpper s ⟨w_ang (-ε), hw0_up⟩ := by
    have hv := congrArg Subtype.val ((Φ.loopStartEquiv F hρ0 hρ θ₀ hReg0).apply_symm_apply (E₀ s))
    rw [Φ.loopStartEquiv_apply_val] at hv
    exact hv.trans (Φ.upperEquiv_apply_val _ s)
  have hw_cont' : Continuous fun t : ℝ ↦ w_ang (-ε + t) :=
    hw_cont.comp (continuous_const.add continuous_id)
  have hstep1 : Φ.liftCircle F ρ θ₀ u (2 * ε) =
      Φ.liftSlitWedge i s ⟨w_ang ε, hw_wedge (by rw [abs_of_pos hε0])⟩ := by
    have h1 := Φ.liftCircle_step_chart F hρ0 hρ θ₀ u (a := 0) (b := 2 * ε) (by positivity)
      (fun _ hz ↦ Φ.slitWedge_notMem_branchValues hz) (Φ.liftSlitWedge i s)
      (Φ.map_liftSlitWedge i s) hw_cont' htc_eq
      (fun t ht ↦ hw_wedge (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (by
        rw [hu0]
        convert (Φ.liftSlitWedge_right_eq_secUpper i s
          (hw_wedge (by rw [abs_neg, abs_of_pos hε0])) hw0_slope).symm using 2
        apply Subtype.ext; simp)
    convert h1 using 2; apply Subtype.ext; exact congrArg w_ang (by ring)
  have hstep2 := Φ.liftCircle_step_chart F hρ0 hρ θ₀ u (a := 2 * ε) (b := 2 * Real.pi)
    (by linarith [hε_pi, Real.pi_pos])
    (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz)
    (Φ.secUpper (Φ.slitGluePerm i s)) (Φ.map_secUpper _) hw_cont' htc_eq
    (fun t ht ↦ hw_upper (by linarith [ht.1]) (by linarith [ht.2]))
    (by
      rw [hstep1]
      convert Φ.liftSlitWedge_left_eq_secUpper i s
        (hw_wedge (by rw [abs_of_pos hε0])) hw2_slope using 2
      apply Subtype.ext; exact congrArg w_ang (by ring))
  have hw_per : w_ang (-ε + 2 * Real.pi) = w_ang (-ε) := by
    dsimp only [w_ang]; congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨1, ?_⟩; push_cast; ring
  exact hstep2.trans
    ((congrArg (Φ.secUpper (Φ.slitGluePerm i s)) (Subtype.ext hw_per)).trans
      (Φ.upperEquiv_apply_val ⟨w_ang (-ε), hw0_up⟩ (Φ.slitGluePerm i s)).symm)

/-- Local monodromy permutation on `Φ.Sheet` counterclockwise around the `m`-th finite real value
`realVal m` (starting in `realIntervalSet (m + 1)`). -/
def realMonodromy (m : Fin Φ.numRealVals) : Perm Φ.Sheet :=
  Φ.realGluePerm ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ *
    Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩

theorem realMonodromy_spec (m : Fin Φ.numRealVals) :
    let ym : ℝ := (Φ.realVal m).1
    let jL : Fin (Φ.numRealVals + 1) := ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let jR : Fin (Φ.numRealVals + 1) := ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩
    ∃ orig : Φ.Sheet → {p : OnePoint ℂ // Φ.map p = ((ym : ℂ) : OnePoint ℂ)},
      orbitCount (Φ.realMonodromy m) = (Φ.map ⁻¹' {((ym : ℂ) : OnePoint ℂ)}).ncard ∧
      Function.Surjective orig ∧
      (∀ s₁ s₂ : Φ.Sheet, (Φ.realMonodromy m).SameCycle s₁ s₂ ↔ orig s₁ = orig s₂) ∧
      (∀ s : Φ.Sheet,
        Function.minimalPeriod (Φ.realMonodromy m) s = localMultiplicity Φ.map (orig s).1) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : ym + r ∈ Φ.realIntervalSet jR,
          g r = Φ.liftRealStrip jR s ⟨((ym + r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig s).1)) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : ym - r ∈ Φ.realIntervalSet jL,
          g r = Φ.liftRealStrip jL s ⟨((ym - r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig s).1)) := by
  intro ym jL jR
  obtain ⟨F⟩ := Φ.nonempty_powerChartFamily ((ym : ℂ) : OnePoint ℂ)
    (IsManifold.subset_maximalAtlas (Or.inl rfl)) (by simp)
  let gapL : ℝ := if hm0 : 0 < m.1 then ym - (Φ.realVal ⟨m.1 - 1, by omega⟩).1 else 1
  have hgapL : 0 < gapL := by
    dsimp only [gapL]; split_ifs with hm0
    · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    · norm_num
  let gapR : ℝ :=
    if hmk : m.1 + 1 < Φ.numRealVals then (Φ.realVal ⟨m.1 + 1, hmk⟩).1 - ym else 1
  have hgapR : 0 < gapR := by
    dsimp only [gapR]; split_ifs with hmk
    · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    · norm_num
  let ρ : ℝ := min (F.δ / 2) (min (Φ.baseIm / 2) (min (gapL / 2) (gapR / 2)))
  have hρ0 : 0 < ρ := lt_min (half_pos F.hδ)
    (lt_min (half_pos Φ.baseIm_pos) (lt_min (half_pos hgapL) (half_pos hgapR)))
  have hρ : ρ < F.δ := (min_le_left _ _).trans_lt (half_lt_self F.hδ)
  have hρ_im : ρ < Φ.baseIm :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self Φ.baseIm_pos)
  have hρ_L : ρ < gapL :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hgapL)
  have hρ_R : ρ < gapR :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self hgapR)
  have hmemR {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ρ) : ym + r ∈ Φ.realIntervalSet jR := by
    have hr_gap : r < gapR := hr.trans_lt hρ_R
    rw [Φ.realIntervalSet_def]; dsimp only [jR]
    rw [dite_eq_right (fun h : m.1 + 1 = 0 ↦ Nat.succ_ne_zero m.1 h)]
    by_cases hK : m.1 + 1 < Φ.numRealVals
    · rw [dite_eq_left hK]
      have hgap_eq : gapR = (Φ.realVal ⟨m.1 + 1, hK⟩).1 - ym := by
        dsimp only [gapR]; exact dite_eq_left hK
      rw [hgap_eq] at hr_gap
      exact ⟨by simp only [Nat.add_sub_cancel]; linarith, by linarith⟩
    · rw [dite_eq_right hK]
      have hm_val : m.1 = Φ.numRealVals - 1 := by have := m.2; omega
      have hm_eq : (⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩ :
          Fin Φ.numRealVals) = m := Fin.ext (by simp [hm_val])
      rw [Set.mem_Ioi, hm_eq]; linarith
  have hmemL {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ρ) : ym - r ∈ Φ.realIntervalSet jL := by
    have hr_gap : r < gapL := hr.trans_lt hρ_L
    rw [Φ.realIntervalSet_def]; dsimp only [jL]
    by_cases h0 : m.1 = 0
    · rw [dite_eq_left h0]
      have hm0 : m = ⟨0, by have := Φ.two_le_numRealVals; omega⟩ := Fin.ext h0
      rw [Set.mem_Iio, ← hm0]; linarith
    · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero h0
      rw [dite_eq_right h0, dite_eq_left m.2]
      have hgap_eq : gapL = ym - (Φ.realVal ⟨m.1 - 1, by omega⟩).1 := by
        dsimp only [gapL]; exact dite_eq_left hm_pos
      rw [hgap_eq] at hr_gap
      exact ⟨by linarith, by simp only [Fin.eta]; linarith⟩
  let w (t : ℝ) : ℂ := (ym : ℂ) + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hw_cont : Continuous w :=
    continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have htc (t : ℝ) : Φ.targetCircle F ρ 0 t = (w t : OnePoint ℂ) := by
    simp only [targetCircle, w, OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply, zero_add]
  have hw_re (t : ℝ) : (w t).re = ym + ρ * Real.cos t := by
    simp [w, Complex.exp_ofReal_mul_I_re]
  have hw_im (t : ℝ) : (w t).im = ρ * Real.sin t := by
    simp [w, Complex.exp_ofReal_mul_I_im]
  have hw_im_abs (t : ℝ) : |(w t).im| < Φ.baseIm := by
    rw [hw_im, abs_mul, abs_of_pos hρ0]
    exact (mul_le_of_le_one_right hρ0.le (Real.abs_sin_le_one t)).trans_lt hρ_im
  have hw_stripR {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 4)) : w t ∈ Φ.realStrip jR := by
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    exact ⟨hw_re t ▸ hmemR (mul_pos hρ0 hcos) (mul_le_of_le_one_right hρ0.le (Real.cos_le_one t)),
      hw_im_abs t⟩
  have hw_upper {t : ℝ} (ht : t ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
      w t ∈ Φ.slitUpperSet := by
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
    refine ⟨by change 0 < (w t).im; rw [hw_im]; exact mul_pos hρ0 hsin, fun hm ↦ ?_⟩
    rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
    linarith [(Φ.raySlope_of_mem_slitRay hi).1, (abs_lt.mp (hw_im_abs t)).2]
  have hw_stripL {t : ℝ} (ht : t ∈ Set.Icc (3 * Real.pi / 4) Real.pi) :
      w t ∈ Φ.realStrip jL := by
    have hcos_pos : 0 < Real.cos (Real.pi - t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
    have hre_eq : (w t).re = ym - ρ * Real.cos (Real.pi - t) := by
      rw [hw_re, Real.cos_pi_sub]; ring
    exact ⟨hre_eq ▸ hmemL (mul_pos hρ0 hcos_pos)
      (mul_le_of_le_one_right hρ0.le (Real.cos_le_one (Real.pi - t))), hw_im_abs t⟩
  have hReg_up (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) :
      Φ.targetCircle F ρ 0 t ∉ Φ.map.branchValues := by
    rw [htc]
    by_cases h1 : t ≤ Real.pi / 4
    · exact Φ.realStrip_notMem_branchValues (hw_stripR ⟨ht.1, h1⟩)
    · by_cases h2 : t ≤ 3 * Real.pi / 4
      · exact Φ.slitUpperSet_notMem_branchValues (hw_upper ⟨(not_le.mp h1).le, h2⟩)
      · exact Φ.realStrip_notMem_branchValues (hw_stripL ⟨(not_le.mp h2).le, ht.2⟩)
  have hw0_eq : w 0 = ((ym + ρ : ℝ) : ℂ) := by simp [w]
  have hwpi_eq : w Real.pi = ((ym - ρ : ℝ) : ℂ) := by
    dsimp only [w]; rw [Complex.exp_pi_mul_I]; push_cast; ring
  have hw0_mem : w 0 ∈ Φ.realStrip jR := hw_stripR ⟨le_rfl, by positivity⟩
  have hReg0 : Φ.targetCircle F ρ 0 0 ∉ Φ.map.branchValues := hReg_up 0 ⟨le_rfl, Real.pi_pos.le⟩
  let E₀ : Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ 0 0} :=
    (Φ.realStripEquiv jR ⟨w 0, hw0_mem⟩).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [htc 0])
  let u_of (s : Φ.Sheet) : Φ.LoopIdx ((ym : ℂ) : OnePoint ℂ) :=
    (Φ.loopStartEquiv F hρ0 hρ 0 hReg0).symm (E₀ s)
  have hu0 (s : Φ.Sheet) :
      Φ.liftCircle F ρ 0 (u_of s) 0 = Φ.liftRealStrip jR s ⟨w 0, hw0_mem⟩ := by
    have hv := congrArg Subtype.val ((Φ.loopStartEquiv F hρ0 hρ 0 hReg0).apply_symm_apply (E₀ s))
    rw [Φ.loopStartEquiv_apply_val] at hv
    exact hv.trans (Φ.realStripEquiv_apply_val jR ⟨w 0, hw0_mem⟩ s)
  have hpi_val (s : Φ.Sheet) :
      Φ.liftCircle F ρ 0 (u_of s) Real.pi =
        Φ.liftRealStrip jL s
          ⟨((ym - ρ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemL hρ0 le_rfl)⟩ := by
    have hs1 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s) (a := 0) (b := Real.pi / 4)
      (by positivity) (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz)
      (Φ.liftRealStrip jR s) (Φ.map_liftRealStrip jR s) hw_cont htc (fun _ ht ↦ hw_stripR ht)
      (hu0 s)
    have him1 : 0 < (w (Real.pi / 4)).im := by
      rw [hw_im]
      exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    have hs2 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s)
      (a := Real.pi / 4) (b := 3 * Real.pi / 4) (by linarith [Real.pi_pos])
      (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz) (Φ.secUpper s) (Φ.map_secUpper s)
      hw_cont htc (fun _ ht ↦ hw_upper ht) (hs1.trans (Φ.liftRealStrip_eq_secUpper jR s _ him1))
    have him2 : 0 < (w (3 * Real.pi / 4)).im := by
      rw [hw_im]
      exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    have hs3 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s)
      (a := 3 * Real.pi / 4) (b := Real.pi) (by linarith [Real.pi_pos])
      (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz) (Φ.liftRealStrip jL s)
      (Φ.map_liftRealStrip jL s) hw_cont htc (fun _ ht ↦ hw_stripL ht)
      (hs2.trans (Φ.liftRealStrip_eq_secUpper jL s _ him2).symm)
    exact hs3.trans (congrArg (Φ.liftRealStrip jL s) (Subtype.ext hwpi_eq))
  have hconj_tc (t : ℝ) :
      RealDessin.conjProj (Φ.targetCircle F ρ 0 (2 * Real.pi - t)) = Φ.targetCircle F ρ 0 t := by
    rw [htc, htc, RealDessin.conjProj_coe]; congr 1; dsimp only [w]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
    congr 2; rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨-1, ?_⟩; push_cast; ring
  have hloop (s : Φ.Sheet) :
      Φ.liftCircle F ρ 0 (u_of s) (2 * Real.pi) = (E₀ (Φ.realMonodromy m s)).1 := by
    have h2pi := Φ.liftCircle_two_pi_of_conj_pi F hρ0 hρ 0 hReg_up hconj_tc
      (u_of s) (u_of (Φ.realGluePerm jL s))
      (by
        rw [hpi_val, hpi_val]
        simpa using Φ.conjProj_liftRealStrip jL s
          ⟨((ym - ρ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemL hρ0 le_rfl)⟩)
    rw [h2pi, hu0]
    have hc0 :=
      Φ.conjProj_liftRealStrip jR (Φ.realGluePerm jR (Φ.realGluePerm jL s)) ⟨w 0, hw0_mem⟩
    rw [Φ.realGluePerm_apply_apply] at hc0
    have hw0_conj : (⟨starRingEnd ℂ (w 0), Φ.conj_mem_realStrip hw0_mem⟩ : Φ.realStrip jR) =
        ⟨w 0, hw0_mem⟩ := Subtype.ext (by simp [hw0_eq])
    rw [hw0_conj] at hc0
    exact hc0.symm ▸ (Φ.realStripEquiv_apply_val jR ⟨w 0, hw0_mem⟩ _).symm
  obtain ⟨_, horb, hsurj, hsc, hmp⟩ :=
    Φ.monodromy_package F hρ0 hρ 0 hReg0 E₀ (Φ.realMonodromy m) hloop
  have hrad_gen (t_ang : ℝ) (u : Φ.LoopIdx ((ym : ℂ) : OnePoint ℂ))
      (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) (x_rad : ℝ → ℝ)
      (hx_cont : Continuous x_rad)
      (hx_mem : ∀ r ∈ Set.Ioc 0 ρ, x_rad r ∈ Φ.realIntervalSet j)
      (hmap_rad : ∀ r : ℝ,
        ((ym : ℂ) + (r : ℂ) * Complex.exp ((((0 + t_ang) : ℝ) : ℂ) * Complex.I)) = (x_rad r : ℂ))
      (hend : Φ.liftRealStrip j s ⟨(x_rad ρ : ℂ), Φ.coe_mem_realStrip_of_mem
        (hx_mem ρ ⟨hρ0, le_rfl⟩)⟩ = Φ.liftCircle F ρ 0 u t_ang)
      {g : ℝ → OnePoint ℂ}
      (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : x_rad r ∈ Φ.realIntervalSet j,
        g r = Φ.liftRealStrip j s ⟨(x_rad r : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) :
      Tendsto g (𝓝[>] 0) (𝓝 u.1.1) := by
    let g₀ (r : ℝ) : OnePoint ℂ :=
      if hr : r ∈ Set.Ioc 0 ρ then
        Φ.liftRealStrip j s ⟨(x_rad r : ℂ), Φ.coe_mem_realStrip_of_mem (hx_mem r hr)⟩
      else ∞
    have hg₀_cont : ContinuousOn g₀ (Set.Ioc 0 ρ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((Φ.liftRealStrip j s).continuous.comp
        (Continuous.subtype_mk (Complex.continuous_ofReal.comp
          (hx_cont.comp continuous_subtype_val)) _)).congr
        (fun r ↦ by
          dsimp only [Function.comp_apply, Set.domRestrict_apply, g₀]
          rw [dite_eq_left r.2])
    have htend₀ := Φ.tendsto_radial_of_liftCircle F hρ0 hρ 0 t_ang u hg₀_cont
      (fun r hr ↦ by
        rw [OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply, hmap_rad r]
        exact Φ.realStrip_notMem_branchValues (Φ.coe_mem_realStrip_of_mem (hx_mem r hr)))
      (fun r hr ↦ by
        simp only [g₀, hr, ↓reduceDIte, Φ.map_liftRealStrip]
        rw [OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply, hmap_rad r])
      (by simp only [g₀, Set.mem_Ioc, hρ0, le_rfl, and_self, ↓reduceDIte, hend])
    refine htend₀.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hρ0, hg] with r hr ⟨_, hgr⟩
    simp only [g₀, hr, ↓reduceDIte, hgr]
  refine ⟨fun s ↦ (u_of s).1, horb, hsurj, hsc, hmp, fun s g hg ↦ ?_, fun s g hg ↦ ?_⟩
  · exact hrad_gen 0 (u_of s) jR s (fun r ↦ ym + r) (continuous_const.add continuous_id)
      (fun r hr ↦ hmemR hr.1 hr.2) (fun r ↦ by simp)
      ((congrArg (Φ.liftRealStrip jR s) (Subtype.ext hw0_eq.symm)).trans (hu0 s).symm) hg
  · exact hrad_gen Real.pi (u_of s) jL s (fun r ↦ ym - r) (continuous_const.sub continuous_id)
      (fun r hr ↦ hmemL hr.1 hr.2)
      (fun r ↦ by rw [zero_add, Complex.exp_pi_mul_I]; push_cast; ring)
      (hpi_val s).symm hg

end RealHolomorphicCover

end Papers.arxiv_2409_01651
