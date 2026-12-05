module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14145.Defs
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.Compartmental

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Mass-Simplex and Unit-Square Invariance for the Tri-State IAR Model (Proposition 1)

Formalization of mass-simplex invariance for the 3-state interaction ODE system (`\label{1}`) and
Proposition 1 (`Manuscript.tex` Section 2.5 and Appendix `\label{proof1}`) for the planar tri-state
IAR model (`\label{4}` / `\label{16}`).

## Main declarations

* `Papers.«arxiv-2401.14145».stateInteractionField_inward`,
  `Papers.«arxiv-2401.14145».mem_massSimplex_of_stateInteractionField`: inward-pointing boundary
  condition and forward invariance of `ODE.massSimplex (Fin 3) N` for `stateInteractionField`.
* `Papers.«arxiv-2401.14145».locallyLipschitzOn_iarVectorField`,
  `Papers.«arxiv-2401.14145».iarVectorField_fst_zero_nonneg`,
  `Papers.«arxiv-2401.14145».iarVectorField_fst_one_nonpos`,
  `Papers.«arxiv-2401.14145».iarVectorField_snd_zero`,
  `Papers.«arxiv-2401.14145».iarVectorField_snd_one_nonpos_iff`,
  `Papers.«arxiv-2401.14145».mem_unitSquare_of_isLocalForwardODESol`,
  `Papers.«arxiv-2401.14145».existsUnique_globalForwardODESol_of_mem_unitSquare`,
  `Papers.«arxiv-2401.14145».isPositivelyInvariant_unitSquare_iff`,
  `Papers.«arxiv-2401.14145».mem_unitSquareStar_of_mem_unitSquareStar`: local Lipschitz regularity,
  boundary inward-pointing analysis, Proposition 1 characterizing positive invariance of
  `𝒮 = [0, 1]^2` by `1 - exp (-δ) ≤ r₂`, global existence and uniqueness on `𝒮`, and positive
  invariance of `𝒮* = [0, 1] × (0, 1]`.

## Source correspondence

- `Manuscript.tex` Section 2.3 (`\label{1}`): nonnegativity and population conservation on the
  mass simplex `I + A + R = N`.
- `Manuscript.tex` Section 2.5 (`Proposition 1`, line 304) & Appendix (`\label{proof1}`,
  lines 570–581): boundary inward-pointing analysis of `f(x₁, x₂)` on `𝒮 = [0, 1]^2` and
  equivalence with `r₂ ≥ 1 - exp (-δ)`, together with invariance of `𝒮* = [0, 1] × (0, 1]`.

## Formalization notes

Proposition 1 (`isPositivelyInvariant_unitSquare_iff`) and the accompanying invariance theorems
explicitly state `0 ≤ r₃`, `0 ≤ γ`, and `0 ≤ δ`, reflecting the source paper's parameter
nonnegativity conventions (see `Papers/arxiv_2401_14145/README.md`).
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2401_14145

/-! ### Private Auxiliary Lemmas -/

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by simpa using (hasDerivAt_pow 2 r).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _))
          (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_sq_max_sub_one (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (s - 1) 0) ^ 2) (2 * max (r - 1) 0) r := by
  have heq : (fun s : ℝ ↦ (max (s - 1) 0) ^ 2) = (fun s : ℝ ↦ (min (1 - s) 0) ^ 2) := by
    ext s
    rcases le_total s 1 with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_right (sub_nonneg.mpr hle)]
    · rw [max_eq_left (sub_nonneg.mpr hge), min_eq_left (sub_nonpos.mpr hge)]
      ring
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) r := by
    simpa only [zero_sub] using (hasDerivAt_id' r).const_sub (1 : ℝ)
  have hcomp := (hasDerivAt_sq_min_zero (1 - r)).comp r hd_sub
  rw [heq]
  refine hcomp.congr_deriv ?_
  rcases le_total r 1 with hle | hge
  · rw [min_eq_right (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
    ring
  · rw [min_eq_left (sub_nonpos.mpr hge), max_eq_left (sub_nonneg.mpr hge)]
    ring

private lemma one_sub_exp_neg_le_self (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-u) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

private lemma one_sub_exp_neg_le_one (u : ℝ) : 1 - Real.exp (-u) ≤ 1 := by
  linarith [Real.exp_pos (-u)]

private lemma isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_def]
  exact isCompact_Icc.prod isCompact_Icc

/-! ### 1. Mass-Simplex Invariance of the State Interaction ODE System -/

section StateInteractionInvariance

/-- The 3-state interaction vector field `\label{1}` points inward along every coordinate face
`y i = 0` of the nonnegative orthant when `r₁, r₂, r₃, r₄ ≥ 0` (for arbitrary `r₅ : ℝ`). -/
theorem stateInteractionField_inward {r₁ r₂ r₃ r₄ r₅ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.nonnegOrthant (Fin 3))
    {i : Fin 3} (hyi : y i = 0) :
    0 ≤ stateInteractionField r₁ r₂ r₃ r₄ r₅ y i := by
  rw [ODE.mem_nonnegOrthant_iff] at hy
  fin_cases i
  · change 0 ≤ stateInteractionField r₁ r₂ r₃ r₄ r₅ y 0
    change y 0 = 0 at hyi
    rw [stateInteractionField_apply_zero, hyi]
    nlinarith [hy 2]
  · change 0 ≤ stateInteractionField r₁ r₂ r₃ r₄ r₅ y 1
    change y 1 = 0 at hyi
    rw [stateInteractionField_apply_one, hyi]
    nlinarith [hy 0]
  · change 0 ≤ stateInteractionField r₁ r₂ r₃ r₄ r₅ y 2
    change y 2 = 0 at hyi
    rw [stateInteractionField_apply_two, hyi]
    nlinarith [hy 0, hy 1, mul_nonneg (hy 1) (hy 0)]

/-- Any continuous solution of the 3-state interaction ODE `\label{1}` on `[a, b]` starting in the
mass simplex `ODE.massSimplex (Fin 3) N` (`r₁, r₂, r₃, r₄ ≥ 0`, arbitrary `r₅ : ℝ`) remains in
`ODE.massSimplex (Fin 3) N` for all `t ∈ [a, b]`. -/
theorem mem_massSimplex_of_stateInteractionField {r₁ r₂ r₃ r₄ r₅ a b N : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (WithLp.toLp 2 (stateInteractionField r₁ r₂ r₃ r₄ r₅ (x t))) t)
    (hxa : x a ∈ ODE.massSimplex (Fin 3) N) :
    ∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin 3) N := by
  rcases lt_or_ge b a with hba | hab
  · intro t ht
    linarith [ht.1, ht.2]
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hnegR : -R ≤ R := by linarith
  have hx_box : ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 3) (-R) R := by
    intro t ht i
    have hnorm : ‖x t‖ ≤ R := (hR₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hcoord : |x t i| ≤ ‖x t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) i
    exact abs_le.mp (hcoord.trans hnorm)
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ WithLp.toLp 2 (stateInteractionField r₁ r₂ r₃ r₄ r₅ y)
  have hf_cont : ContDiff ℝ (⊤ : ℕ∞) f := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have h_of : ContDiff ℝ (⊤ : ℕ∞) (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) := by
      simpa [e, PiLp.coe_continuousLinearEquiv] using e.contDiff
    have hp (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) :=
      contDiff_pi.mp h_of j
    refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
        stateInteractionField r₁ r₂ r₃ r₄ r₅ y 0)
      simp only [stateInteractionField_apply_zero]
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
        stateInteractionField r₁ r₂ r₃ r₄ r₅ y 1)
      simp only [stateInteractionField_apply_one]
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
        stateInteractionField r₁ r₂ r₃ r₄ r₅ y 2)
      simp only [stateInteractionField_apply_two]
      fun_prop
  have hf_llip : LocallyLipschitzOn univ f := fun _ _ ↦
    let ⟨L, U, hU, hL⟩ := (hf_cont.of_le (by simp)).contDiffAt.exists_lipschitzOnWith
    ⟨L, U, nhdsWithin_le_nhds hU, hL⟩
  have hbox_comp : IsCompact (ODE.boxCube (Fin 3) (-R) R) := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 3) (-R) R) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨3 * R, fun y hy ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hsq : ∑ i : Fin 3, y i ^ 2 ≤ ∑ _ : Fin 3, R ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hy i)) 2
    have hsum : ∑ _ : Fin 3, R ^ 2 = 3 * R ^ 2 := by simp
    nlinarith [sq_nonneg R]
  obtain ⟨L, hL⟩ := (hf_llip.mono (subset_univ _)).exists_lipschitzOnWith_of_compact hbox_comp
  let vClamp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ f (ODE.clampCube hnegR y)
  have hvClamp_lip : LipschitzWith L vClamp :=
    LipschitzWith.of_dist_le_mul fun y z ↦
      (hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hnegR y) _
        (ODE.clampCube_mem_boxCube hnegR z)).trans <| mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (ODE.lipschitzWith_one_clampCube hnegR).dist_le_mul y z) L.2
  refine ODE.mem_massSimplex_of_inward_conservative (v := fun _ ↦ vClamp) (L := L)
    hx_cont (fun t ht ↦ ?_) hxa
    (fun _ _ y z ↦ hvClamp_lip.norm_sub_le y z)
    (fun _ _ y ↦ stateInteractionField_sum_eq_zero r₁ r₂ r₃ r₄ r₅ _)
    (fun _ _ y hy i hyi ↦ ?_)
  · have hcl : vClamp (x t) = f (x t) := by
      dsimp [vClamp]
      rw [ODE.clampCube_eq_self hnegR (hx_box t (Ioo_subset_Icc_self ht))]
    rw [hcl]
    exact hx_deriv t ht
  · have hy_nn : ODE.clampCube hnegR y ∈ ODE.nonnegOrthant (Fin 3) := fun j ↦ by
      rw [ODE.clampCube_apply, Set.coe_projIcc]
      exact le_max_of_le_right (le_min hR (hy j))
    have hyi_cl : ODE.clampCube hnegR y i = 0 := by
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hnegR ⟨by linarith, hR⟩]
    exact stateInteractionField_inward hr₁ hr₂ hr₃ hr₄ hy_nn hyi_cl

end StateInteractionInvariance

/-! ### 2. Proposition 1: Positive Invariance of the Unit Square `𝒮` and `𝒮*` -/

section UnitSquareInvariance

/-- The planar tri-state IAR vector field `iarVectorField r₂ r₃ γ δ` is locally Lipschitz on
`ℝ × ℝ`. -/
theorem locallyLipschitzOn_iarVectorField (r₂ r₃ γ δ : ℝ) :
    LocallyLipschitzOn univ (iarVectorField r₂ r₃ γ δ) := fun _ _ ↦
  let ⟨L, U, hU, hL⟩ :=
    ((contDiff_iarVectorField r₂ r₃ γ δ).of_le (by simp)).contDiffAt.exists_lipschitzOnWith
  ⟨L, U, nhdsWithin_le_nhds hU, hL⟩

/-- Along the left edge `x₁ = 0` (`0 ≤ x₂ ≤ 1`), the horizontal component of `iarVectorField`
satisfies `f₁(0, x₂) = r₃(1 - x₂) ≥ 0` (`Manuscript.tex` line 575). -/
theorem iarVectorField_fst_zero_nonneg {r₃ : ℝ} (hr₃ : 0 ≤ r₃) (r₂ γ δ : ℝ)
    {x₂ : ℝ} (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (iarVectorField r₂ r₃ γ δ (0, x₂)).1 := by
  rw [iarVectorField_fst]
  simp only [neg_zero, zero_mul, sub_zero, zero_add]
  exact mul_nonneg hr₃ (sub_nonneg.mpr hx₂.2)

/-- Along the right edge `x₁ = 1` (`0 ≤ x₂ ≤ 1`), the horizontal component of `iarVectorField`
satisfies `f₁(1, x₂) ≤ 0` (`Manuscript.tex` line 577). -/
theorem iarVectorField_fst_one_nonpos {r₃ γ δ : ℝ} (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (r₂ : ℝ) {x₂ : ℝ} (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) :
    (iarVectorField r₂ r₃ γ δ (1, x₂)).1 ≤ 0 := by
  rw [iarVectorField_fst]
  have h1 : 0 ≤ 1 - Real.exp (-γ * x₂) := by
    rw [neg_mul]
    exact one_sub_exp_neg_nonneg (mul_nonneg hγ hx₂.1)
  have h2 : 0 ≤ 1 - Real.exp (-δ * x₂) := by
    rw [neg_mul]
    exact one_sub_exp_neg_nonneg (mul_nonneg hδ hx₂.1)
  nlinarith [hx₂.1]

/-- Along the bottom edge `x₂ = 0`, the vertical component of `iarVectorField` vanishes identically:
`f₂(x₁, 0) = 0` (`Manuscript.tex` line 579). -/
theorem iarVectorField_snd_zero (r₂ r₃ γ δ x₁ : ℝ) :
    (iarVectorField r₂ r₃ γ δ (x₁, 0)).2 = 0 := by
  simp [iarVectorField_snd]

/-- Along the top edge `x₂ = 1` (`0 ≤ x₁ ≤ 1`, `0 ≤ δ`), `f₂(x₁, 1) ≤ 0` holds for all
`x₁ ∈ [0, 1]` if and only if `1 - exp (-δ) ≤ r₂` (`Manuscript.tex` line 580). -/
theorem iarVectorField_snd_one_nonpos_iff {δ : ℝ} (hδ : 0 ≤ δ) (r₂ r₃ γ : ℝ) :
    (∀ x₁ ∈ Icc (0 : ℝ) 1, (iarVectorField r₂ r₃ γ δ (x₁, 1)).2 ≤ 0) ↔
      1 - Real.exp (-δ) ≤ r₂ := by
  simp only [iarVectorField_snd, mul_one]
  refine ⟨fun h ↦ by linarith [h 1 ⟨zero_le_one, le_rfl⟩], fun hr₂ x₁ hx₁ ↦ ?_⟩
  have hpos := one_sub_exp_neg_nonneg hδ
  nlinarith [hx₁.2]

/-- Any local forward ODE solution of `iarVectorField` on `[0, T]` starting in `unitSquare`
(`0 ≤ r₃`, `0 ≤ γ`, `0 ≤ δ`, `1 - exp (-δ) ≤ r₂`) remains in `unitSquare` on `[0, T]`. -/
theorem mem_unitSquare_of_isLocalForwardODESol {r₂ r₃ γ δ T : ℝ}
    (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hr₂ : 1 - Real.exp (-δ) ≤ r₂)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ T x)
    (hx₀ : x₀ ∈ unitSquare) :
    ∀ t ∈ Icc 0 T, x t ∈ unitSquare := by
  let f := iarVectorField r₂ r₃ γ δ
  let E : ℝ → ℝ := fun t ↦
    (min (x t).1 0) ^ 2 + (max ((x t).1 - 1) 0) ^ 2 +
      (min (x t).2 0) ^ 2 + (max ((x t).2 - 1) 0) ^ 2
  have hx_cont := hx.continuousOn
  have hx1_cont : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx_cont
  have hx2_cont : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx_cont
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    dsimp [E]
    fun_prop
  let K : Set (ℝ × ℝ) := (x '' Icc 0 T) ∪ unitSquare
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hx_cont).union isCompact_unitSquare
  obtain ⟨L, hL⟩ :=
    ((locallyLipschitzOn_iarVectorField r₂ r₃ γ δ).mono
      (subset_univ _)).exists_lipschitzOnWith_of_compact hK_comp
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (2 * (min (x t).1 0 * (f (x t)).1 + max ((x t).1 - 1) 0 * (f (x t)).1 +
        min (x t).2 0 * (f (x t)).2 + max ((x t).2 - 1) 0 * (f (x t)).2)) t := by
    intro t ht
    have hx1_d : HasDerivAt (fun s ↦ (x s).1) (f (x t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
    have hx2_d : HasDerivAt (fun s ↦ (x s).2) (f (x t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
    have hd1 := (hasDerivAt_sq_min_zero (x t).1).comp t hx1_d
    have hd2 := (hasDerivAt_sq_max_sub_one (x t).1).comp t hx1_d
    have hd3 := (hasDerivAt_sq_min_zero (x t).2).comp t hx2_d
    have hd4 := (hasDerivAt_sq_max_sub_one (x t).2).comp t hx2_d
    exact (((hd1.add hd2).add hd3).add hd4).congr_deriv (by ring)
  have hE0 : E 0 = 0 := by
    have h0 : x 0 ∈ unitSquare := hx.apply_zero.symm ▸ hx₀
    rw [mem_unitSquare_iff] at h0
    dsimp [E]
    rw [min_eq_right h0.1.1, max_eq_right (sub_nonpos.mpr h0.1.2),
      min_eq_right h0.2.1, max_eq_right (sub_nonpos.mpr h0.2.2)]
    ring
  have hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ ↦ by
    dsimp [E]
    positivity
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ (4 * (L : ℝ)) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let y : ℝ × ℝ := (max 0 (min 1 (x t).1), max 0 (min 1 (x t).2))
    have hy_sq : y ∈ unitSquare := by
      rw [mem_unitSquare_iff]
      refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hxt_K : x t ∈ K := Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hy_K : y ∈ K := Or.inr hy_sq
    have hdiff1 : min (x t).1 0 + max ((x t).1 - 1) 0 = (x t).1 - y.1 := by
      dsimp [y]
      rcases lt_or_ge (x t).1 0 with hlt | hge
      · rw [min_eq_left hlt.le, max_eq_right (by linarith : (x t).1 - 1 ≤ 0),
          min_eq_right (by linarith : (x t).1 ≤ 1), max_eq_left hlt.le]
        ring
      · rcases le_or_gt (x t).1 1 with hle1 | hgt1
        · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hle1),
            min_eq_right hle1, max_eq_right hge]
          ring
        · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hgt1.le),
            min_eq_left hgt1.le, max_eq_right zero_le_one]
          ring
    have hdiff2 : min (x t).2 0 + max ((x t).2 - 1) 0 = (x t).2 - y.2 := by
      dsimp [y]
      rcases lt_or_ge (x t).2 0 with hlt | hge
      · rw [min_eq_left hlt.le, max_eq_right (by linarith : (x t).2 - 1 ≤ 0),
          min_eq_right (by linarith : (x t).2 ≤ 1), max_eq_left hlt.le]
        ring
      · rcases le_or_gt (x t).2 1 with hle1 | hgt1
        · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hle1),
            min_eq_right hle1, max_eq_right hge]
          ring
        · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hgt1.le),
            min_eq_left hgt1.le, max_eq_right zero_le_one]
          ring
    have hnorm_sq : ‖x t - y‖ ^ 2 ≤ E t := by
      have h1 : |(x t - y).1| ≤ Real.sqrt (E t) := by
        rw [Prod.fst_sub, ← hdiff1]
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [sq_abs, Real.sq_sqrt (hE_nonneg t (Ioo_subset_Icc_self ht))]
        have hzero : min (x t).1 0 * max ((x t).1 - 1) 0 = 0 := by
          rcases le_total (x t).1 0 with h0 | h0
          · rw [max_eq_right (by linarith), mul_zero]
          · rw [min_eq_right h0, zero_mul]
        dsimp [E]
        nlinarith [sq_nonneg (min (x t).2 0), sq_nonneg (max ((x t).2 - 1) 0)]
      have h2 : |(x t - y).2| ≤ Real.sqrt (E t) := by
        rw [Prod.snd_sub, ← hdiff2]
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [sq_abs, Real.sq_sqrt (hE_nonneg t (Ioo_subset_Icc_self ht))]
        have hzero : min (x t).2 0 * max ((x t).2 - 1) 0 = 0 := by
          rcases le_total (x t).2 0 with h0 | h0
          · rw [max_eq_right (by linarith), mul_zero]
          · rw [min_eq_right h0, zero_mul]
        dsimp [E]
        nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (max ((x t).1 - 1) 0)]
      have hnorm_le : ‖x t - y‖ ≤ Real.sqrt (E t) :=
        max_le (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)
      calc ‖x t - y‖ ^ 2 ≤ (Real.sqrt (E t)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = E t := Real.sq_sqrt (hE_nonneg t (Ioo_subset_Icc_self ht))
    have hlip_bd : ‖f (x t) - f y‖ ≤ (L : ℝ) * ‖x t - y‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul (x t) hxt_K y hy_K
    have hf1_le : |(f (x t) - f y).1| ≤ (L : ℝ) * ‖x t - y‖ :=
      (le_max_left _ _).trans hlip_bd
    have hf2_le : |(f (x t) - f y).2| ≤ (L : ℝ) * ‖x t - y‖ :=
      (le_max_right _ _).trans hlip_bd
    have hx1_le : |(x t - y).1| ≤ ‖x t - y‖ := le_max_left _ _
    have hx2_le : |(x t - y).2| ≤ ‖x t - y‖ := le_max_right _ _
    have hlip_term :
        (min (x t).1 0 + max ((x t).1 - 1) 0) * ((f (x t)).1 - (f y).1) +
        (min (x t).2 0 + max ((x t).2 - 1) 0) * ((f (x t)).2 - (f y).2) ≤
        2 * (L : ℝ) * E t := by
      rw [hdiff1, hdiff2]
      have ha1 : |((x t).1 - y.1) * ((f (x t)).1 - (f y).1)| ≤ (L : ℝ) * ‖x t - y‖ ^ 2 := by
        rw [← Prod.fst_sub, ← Prod.fst_sub, abs_mul]
        nlinarith [abs_nonneg (x t - y).1, abs_nonneg (f (x t) - f y).1, norm_nonneg (x t - y)]
      have ha2 : |((x t).2 - y.2) * ((f (x t)).2 - (f y).2)| ≤ (L : ℝ) * ‖x t - y‖ ^ 2 := by
        rw [← Prod.snd_sub, ← Prod.snd_sub, abs_mul]
        nlinarith [abs_nonneg (x t - y).2, abs_nonneg (f (x t) - f y).2, norm_nonneg (x t - y)]
      have hbd1 : (L : ℝ) * ‖x t - y‖ ^ 2 ≤ (L : ℝ) * E t :=
        mul_le_mul_of_nonneg_left hnorm_sq L.coe_nonneg
      linarith [(abs_le.mp ha1).2, (abs_le.mp ha2).2, hbd1]
    have hb1 : min (x t).1 0 * (f y).1 ≤ 0 := by
      rcases lt_or_ge (x t).1 0 with hlt | hge
      · have hy1 : y.1 = 0 := by
          dsimp [y]
          rw [min_eq_right (by linarith : (x t).1 ≤ 1), max_eq_left hlt.le]
        have hy_eq : y = (0, y.2) := Prod.ext hy1 rfl
        rw [hy_eq]
        exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
          (iarVectorField_fst_zero_nonneg hr₃ r₂ γ δ (mem_unitSquare_iff.mp hy_sq).2)
      · rw [min_eq_right hge, zero_mul]
    have hb2 : max ((x t).1 - 1) 0 * (f y).1 ≤ 0 := by
      rcases le_or_gt (x t).1 1 with hle | hgt
      · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
      · have hy1 : y.1 = 1 := by
          dsimp [y]
          rw [min_eq_left hgt.le, max_eq_right zero_le_one]
        have hy_eq : y = (1, y.2) := Prod.ext hy1 rfl
        rw [hy_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          (iarVectorField_fst_one_nonpos hr₃ hγ hδ r₂ (mem_unitSquare_iff.mp hy_sq).2)
    have hb3 : min (x t).2 0 * (f y).2 ≤ 0 := by
      rcases lt_or_ge (x t).2 0 with hlt | hge
      · have hy2 : y.2 = 0 := by
          dsimp [y]
          rw [min_eq_right (by linarith : (x t).2 ≤ 1), max_eq_left hlt.le]
        have hy_eq : y = (y.1, 0) := Prod.ext rfl hy2
        rw [hy_eq, iarVectorField_snd_zero, mul_zero]
      · rw [min_eq_right hge, zero_mul]
    have hb4 : max ((x t).2 - 1) 0 * (f y).2 ≤ 0 := by
      rcases le_or_gt (x t).2 1 with hle | hgt
      · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
      · have hy2 : y.2 = 1 := by
          dsimp [y]
          rw [min_eq_left hgt.le, max_eq_right zero_le_one]
        have hy_eq : y = (y.1, 1) := Prod.ext rfl hy2
        rw [hy_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          ((iarVectorField_snd_one_nonpos_iff hδ r₂ r₃ γ).mpr hr₂ y.1
            (mem_unitSquare_iff.mp hy_sq).1)
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE0 hE_nonneg hE_ineq
  intro t ht
  have hEt : E t = 0 := hE_zero ht
  dsimp [E] at hEt
  rw [mem_unitSquare_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : (min (x t).1 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (max ((x t).1 - 1) 0),
        sq_nonneg (min (x t).2 0), sq_nonneg (max ((x t).2 - 1) 0)]
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp h1)
  · have h2 : (max ((x t).1 - 1) 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (max ((x t).1 - 1) 0),
        sq_nonneg (min (x t).2 0), sq_nonneg (max ((x t).2 - 1) 0)]
    linarith [max_eq_right_iff.mp (sq_eq_zero_iff.mp h2)]
  · have h3 : (min (x t).2 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (max ((x t).1 - 1) 0),
        sq_nonneg (min (x t).2 0), sq_nonneg (max ((x t).2 - 1) 0)]
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp h3)
  · have h4 : (max ((x t).2 - 1) 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (max ((x t).1 - 1) 0),
        sq_nonneg (min (x t).2 0), sq_nonneg (max ((x t).2 - 1) 0)]
    linarith [max_eq_right_iff.mp (sq_eq_zero_iff.mp h4)]

/-- When `0 ≤ r₃`, `0 ≤ γ`, `0 ≤ δ`, and `1 - exp (-δ) ≤ r₂`, every initial state
`x₀ ∈ unitSquare` admits a unique global forward ODE solution on `[0, ∞)` remaining in
`unitSquare` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_of_mem_unitSquare {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hr₂ : 1 - Real.exp (-δ) ≤ r₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ unitSquare) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ unitSquare) ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_iarVectorField r₂ r₃ γ δ) isCompact_unitSquare (subset_univ _) hx₀
    (fun _ _ _ hx t ht ↦ mem_unitSquare_of_isLocalForwardODESol hr₃ hγ hδ hr₂ hx hx₀ t ht)

private lemma exists_globalForwardODESol_one_one {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ (1, 1) x := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitzOn_iarVectorField r₂ r₃ γ δ) (mem_univ ((1 : ℝ), (1 : ℝ))) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · exact ⟨x, hx⟩
  · exfalso
    have hx2_nonneg : ∀ t ∈ Ico 0 T_max, 0 ≤ (x t).2 := by
      intro t ht
      have hT_lt : t < T_max := ht.2
      have hsub : Icc 0 t ⊆ Ico 0 T_max := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT_lt⟩
      have hx_cont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono hsub
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
      let M₀ : ℝ := max M 0
      let C : ℝ := 2 * (|r₂| + M₀ * (Real.exp (δ * M₀) * δ))
      let E : ℝ → ℝ := fun s ↦ (min (x s).2 0) ^ 2
      have hE_cont : ContinuousOn E (Icc 0 t) := by
        have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
          continuous_snd.comp_continuousOn hx_cont
        dsimp [E]
        fun_prop
      have hE_d : ∀ s ∈ Ioo 0 t,
          HasDerivAt E (2 * min (x s).2 0 * (iarVectorField r₂ r₃ γ δ (x s)).2) s := by
        intro s hs
        have hd2 : HasDerivAt (fun u ↦ (x u).2) (iarVectorField r₂ r₃ γ δ (x s)).2 s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hx.hasDerivAt ⟨hs.1, hs.2.trans hT_lt⟩)
        exact (hasDerivAt_sq_min_zero (x s).2).comp s hd2
      have hE0 : E 0 = 0 := by
        dsimp [E]
        rw [hx.apply_zero]
        norm_num
      have hE_nn : ∀ s ∈ Icc 0 t, 0 ≤ E s := fun _ _ ↦ sq_nonneg _
      have hE_le : ∀ s ∈ Ioo 0 t, deriv E s ≤ C * E s := by
        intro s hs
        rw [(hE_d s hs).deriv, iarVectorField_snd]
        rcases le_total 0 (x s).2 with hs2 | hs2
        · rw [min_eq_right hs2]
          dsimp [E]
          rw [min_eq_right hs2]
          ring_nf
          exact le_rfl
        · rw [min_eq_left hs2]
          dsimp [E]
          rw [min_eq_left hs2]
          have hnorm_bd : ‖x s‖ ≤ M₀ :=
            (hM ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)
          have hx1_bd : |(x s).1| ≤ M₀ :=
            show |(x s).1| ≤ M₀ from (le_max_left _ _).trans hnorm_bd
          have hx2_bd : |(x s).2| ≤ M₀ :=
            show |(x s).2| ≤ M₀ from (le_max_right _ _).trans hnorm_bd
          have hpos : 0 ≤ -δ * (x s).2 := by nlinarith
          have hexp_le : -(1 - Real.exp (-δ * (x s).2)) ≤
              Real.exp (δ * M₀) * (δ * -(x s).2) := by
            let u : ℝ := -δ * (x s).2
            have hu_eq : Real.exp u * (1 - Real.exp (-u)) = -(1 - Real.exp u) := by
              rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
              ring
            have hu_le : 1 - Real.exp (-u) ≤ u := one_sub_exp_neg_le_self u
            have h1 : Real.exp u * (1 - Real.exp (-u)) ≤ Real.exp u * u :=
              mul_le_mul_of_nonneg_left hu_le (Real.exp_pos u).le
            have hu_bd : u ≤ δ * M₀ := by
              have hneg2 : -(x s).2 ≤ M₀ := (neg_le_abs _).trans hx2_bd
              have hmul_bd : δ * -(x s).2 ≤ δ * M₀ := mul_le_mul_of_nonneg_left hneg2 hδ
              dsimp [u]; linarith
            have hexp_bd : Real.exp u ≤ Real.exp (δ * M₀) := Real.exp_le_exp.mpr hu_bd
            have h2 : Real.exp u * u ≤ Real.exp (δ * M₀) * u :=
              mul_le_mul_of_nonneg_right hexp_bd hpos
            have hu_rhs : u = δ * -(x s).2 := by dsimp [u]; ring
            linarith
          have hexp_nn : 0 ≤ -(1 - Real.exp (-δ * (x s).2)) := by
            linarith [Real.one_le_exp hpos]
          have h1 : (x s).2 * ((x s).1 * (1 - Real.exp (-δ * (x s).2))) ≤
              M₀ * (Real.exp (δ * M₀) * δ) * (x s).2 ^ 2 := by
            have hmul : (x s).1 * (-(1 - Real.exp (-δ * (x s).2))) ≤
                M₀ * (Real.exp (δ * M₀) * (δ * -(x s).2)) :=
              mul_le_mul (le_trans (le_abs_self _) hx1_bd) hexp_le hexp_nn
                (le_trans (abs_nonneg _) hx1_bd)
            have hneg2 : 0 ≤ -(x s).2 := by linarith
            nlinarith
          have h2 : -r₂ * (x s).2 ^ 2 ≤ |r₂| * (x s).2 ^ 2 := by
            nlinarith [neg_le_abs r₂, sq_nonneg (x s).2]
          dsimp [C]
          nlinarith
      have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
        (fun s hs ↦ (hE_d s hs).differentiableAt) hE0 hE_nn hE_le
      have hEt : E t = 0 := hE_zero ⟨ht.1, le_rfl⟩
      dsimp [E] at hEt
      exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hEt)
    let W : ℝ → ℝ := fun t ↦ (x t).1 ^ 2 + (x t).2 ^ 2 + 1
    let Cw : ℝ := 2 * r₃ + 2 * |r₂| + 2
    have hCw : 0 < Cw := by dsimp [Cw]; positivity
    have hW_cont : ContinuousOn W (Ico 0 T_max) := by
      have hx1 : ContinuousOn (fun t ↦ (x t).1) (Ico 0 T_max) :=
        continuous_fst.comp_continuousOn hx.continuousOn
      have hx2 : ContinuousOn (fun t ↦ (x t).2) (Ico 0 T_max) :=
        continuous_snd.comp_continuousOn hx.continuousOn
      dsimp [W]; fun_prop
    have hW_d : ∀ t ∈ Ico 0 T_max, HasDerivWithinAt W
        (2 * (x t).1 * (iarVectorField r₂ r₃ γ δ (x t)).1 +
          2 * (x t).2 * (iarVectorField r₂ r₃ γ δ (x t)).2) (Ici t) t := by
      intro t ht
      have hd1 : HasDerivWithinAt (fun s ↦ (x s).1)
          (iarVectorField r₂ r₃ γ δ (x t)).1 (Ici t) t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt_Ici ht)
      have hd2 : HasDerivWithinAt (fun s ↦ (x s).2)
          (iarVectorField r₂ r₃ γ δ (x t)).2 (Ici t) t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt_Ici ht)
      exact (((by simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring) :
          HasDerivWithinAt (fun s ↦ (x s).1 ^ 2) _ _ _).add
        (by simpa only [sq] using (hd2.fun_mul hd2).congr_deriv (by ring) :
          HasDerivWithinAt (fun s ↦ (x s).2 ^ 2) _ _ _)).add_const 1)
    have hW_le : ∀ t ∈ Ico 0 T_max,
        2 * (x t).1 * (iarVectorField r₂ r₃ γ δ (x t)).1 +
          2 * (x t).2 * (iarVectorField r₂ r₃ γ δ (x t)).2 ≤ -(-Cw) * W t := by
      intro t ht
      have hs2 : 0 ≤ (x t).2 := hx2_nonneg t ht
      have hg0 : 0 ≤ 1 - Real.exp (-γ * (x t).2) := by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hγ hs2)
      have hd0 : 0 ≤ 1 - Real.exp (-δ * (x t).2) := by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hδ hs2)
      have hd1 : 1 - Real.exp (-δ * (x t).2) ≤ 1 := by
        rw [neg_mul]; exact one_sub_exp_neg_le_one (δ * (x t).2)
      rw [iarVectorField_fst, iarVectorField_snd, neg_neg]
      have hterm1 : 2 * (x t).1 * (-((x t).1) * (x t).2 * (1 - Real.exp (-γ * (x t).2)) +
          r₃ * (1 - (x t).1 - (x t).2) - (x t).1 * (1 - Real.exp (-δ * (x t).2))) ≤
          r₃ * (2 * (x t).1 ^ 2 + (x t).2 ^ 2 + 1) := by
        have hdrop : -((x t).1 ^ 2 * ((x t).2 * (1 - Real.exp (-γ * (x t).2)) +
            (1 - Real.exp (-δ * (x t).2)))) ≤ 0 := by
          nlinarith [sq_nonneg (x t).1, mul_nonneg hs2 hg0]
        have hlin : 2 * (x t).1 * (1 - (x t).2) ≤ 2 * (x t).1 ^ 2 + (x t).2 ^ 2 + 1 := by
          nlinarith [sq_nonneg ((x t).1 - 1), sq_nonneg ((x t).1 + (x t).2)]
        have hr3_mul := mul_le_mul_of_nonneg_left hlin hr₃
        have hid : 2 * (x t).1 * (-((x t).1) * (x t).2 * (1 - Real.exp (-γ * (x t).2)) +
            r₃ * (1 - (x t).1 - (x t).2) - (x t).1 * (1 - Real.exp (-δ * (x t).2))) =
            2 * (-((x t).1 ^ 2 * ((x t).2 * (1 - Real.exp (-γ * (x t).2)) +
              (1 - Real.exp (-δ * (x t).2))))) +
            r₃ * (2 * (x t).1 * (1 - (x t).2)) - 2 * r₃ * (x t).1 ^ 2 := by ring
        nlinarith [sq_nonneg (x t).1]
      have hterm2 : 2 * (x t).2 * (-r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2))) ≤
          (2 * |r₂| + 1) * (x t).2 ^ 2 + (x t).1 ^ 2 := by
        have h1 : -r₂ * (x t).2 ^ 2 ≤ |r₂| * (x t).2 ^ 2 := by
          nlinarith [neg_le_abs r₂, sq_nonneg (x t).2]
        have hsqd : (1 - Real.exp (-δ * (x t).2)) ^ 2 ≤ 1 := by nlinarith
        have h2 : 2 * (x t).2 * ((x t).1 * (1 - Real.exp (-δ * (x t).2))) ≤
            (x t).2 ^ 2 + (x t).1 ^ 2 := by
          have ham : 2 * (x t).2 * ((x t).1 * (1 - Real.exp (-δ * (x t).2))) ≤
              (x t).1 ^ 2 + ((x t).2 * (1 - Real.exp (-δ * (x t).2))) ^ 2 := by
            nlinarith [sq_nonneg ((x t).1 - (x t).2 * (1 - Real.exp (-δ * (x t).2)))]
          have hmul_sq : ((x t).2 * (1 - Real.exp (-δ * (x t).2))) ^ 2 ≤ (x t).2 ^ 2 := by
            nlinarith [sq_nonneg (x t).2]
          linarith
        have hid : 2 * (x t).2 * (-r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2))) =
            2 * (-r₂ * (x t).2 ^ 2) +
            2 * (x t).2 * ((x t).1 * (1 - Real.exp (-δ * (x t).2))) := by ring
        linarith
      have hdom : r₃ * (2 * (x t).1 ^ 2 + (x t).2 ^ 2 + 1) +
          ((2 * |r₂| + 1) * (x t).2 ^ 2 + (x t).1 ^ 2) ≤ Cw * W t := by
        dsimp [W, Cw]
        nlinarith [sq_nonneg (x t).1, sq_nonneg (x t).2, hr₃, abs_nonneg r₂]
      linarith
    have hW_bd : ∀ t ∈ Ico 0 T_max, W t ≤ W 0 * Real.exp (Cw * T_max) := by
      intro t ht
      have hsub : Icc 0 t ⊆ Ico 0 T_max := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -Cw)
        (hW_cont.mono hsub) (fun s hs ↦ hW_d s (hsub (Ico_subset_Icc_self hs)))
        (fun s hs ↦ hW_le s (hsub (Ico_subset_Icc_self hs))) ⟨ht.1, le_rfl⟩
      rw [neg_mul, neg_neg, sub_zero] at hgron
      exact hgron.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hCw.le)) (by dsimp [W]; positivity))
    let B : ℝ := Real.sqrt (W 0 * Real.exp (Cw * T_max))
    obtain ⟨t₀, ht₀, hout⟩ := hexit (closedBall 0 B) (isCompact_closedBall 0 B) (subset_univ _)
    have hmem : x t₀ ∈ closedBall 0 B := by
      rw [mem_closedBall_zero_iff]
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by dsimp [W]; positivity)]
      have hnsq : ‖x t₀‖ ^ 2 ≤ W t₀ := by
        change (max |(x t₀).1| |(x t₀).2|) ^ 2 ≤ (x t₀).1 ^ 2 + (x t₀).2 ^ 2 + 1
        rcases max_cases |(x t₀).1| |(x t₀).2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
          nlinarith [sq_nonneg (x t₀).1, sq_nonneg (x t₀).2]
      exact hnsq.trans (hW_bd t₀ ht₀)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ hmem

/-- **Proposition 1 (`Manuscript.tex` line 304, `\label{proof1}`)**: for `0 ≤ r₃`, `0 ≤ γ`, and
`0 ≤ δ`, the unit square `𝒮 = [0, 1]^2` is positively invariant for `iarVectorField r₂ r₃ γ δ`
if and only if `1 - exp (-δ) ≤ r₂`. -/
theorem isPositivelyInvariant_unitSquare_iff {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ODE.IsPositivelyInvariant (iarVectorField r₂ r₃ γ δ) unitSquare ↔
      1 - Real.exp (-δ) ≤ r₂ := by
  refine ⟨fun hinv ↦ ?_, fun hr₂ x hx hx0 t ht ↦
    mem_unitSquare_of_isLocalForwardODESol hr₃ hγ hδ hr₂ (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := exists_globalForwardODESol_one_one (r₂ := r₂) (γ := γ) hr₃ hγ hδ
  have hx0 : x 0 ∈ unitSquare := by
    rw [hx.apply_zero, mem_unitSquare_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hstay : ∀ t ≥ 0, (x t).2 ≤ 1 := fun t ht ↦
    (mem_unitSquare_iff.mp (hinv x (hx.apply_zero ▸ hx) hx0 t ht)).2.2
  have hd : HasDerivWithinAt (fun t ↦ (x t).2) ((1 - Real.exp (-δ)) - r₂) (Ici 0) 0 := by
    have hd0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
      (hx.hasDerivWithinAt le_rfl)
    refine hd0.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd']
    rw [hx.apply_zero, iarVectorField_snd]
    simp only [mul_one]
    ring
  have hslope : Tendsto (slope (fun t ↦ (x t).2) 0) (𝓝[>] 0)
      (𝓝 ((1 - Real.exp (-δ)) - r₂)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (fun _ (hs : 0 < _) ↦ ⟨hs.le, hs.ne'⟩))
  obtain ⟨t, ht_pos, ht_gt⟩ :=
    ((hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hnot))).and self_mem_nhdsWithin).exists
  have ht_pos' : 0 < t := ht_gt
  have hs0 : 0 < ((x t).2 - (x 0).2) / (t - 0) := by
    simpa [slope_def_field] using ht_pos
  have hx02 : (x 0).2 = 1 := congrArg Prod.snd hx.apply_zero
  have hxt2 : 1 < (x t).2 := by
    have hnum : 0 < (x t).2 - (x 0).2 := (div_pos_iff_of_pos_right (by linarith)).mp hs0
    linarith
  linarith [hstay t ht_pos'.le]

/-- Positive invariance of the punctured unit square `𝒮* = [0, 1] × (0, 1]` (`Manuscript.tex`
Section 2.5): under `0 ≤ r₃`, `0 ≤ γ`, `0 ≤ δ`, and `1 - exp (-δ) ≤ r₂`, any global forward
solution of `iarVectorField r₂ r₃ γ δ` starting in `unitSquareStar` remains in
`unitSquareStar` for all `t ≥ 0`. -/
theorem mem_unitSquareStar_of_mem_unitSquareStar {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 ≤ r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hr₂ : 1 - Real.exp (-δ) ≤ r₂)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ x)
    (hx₀ : x₀ ∈ unitSquareStar) :
    ∀ t ≥ 0, x t ∈ unitSquareStar := by
  have hx_sq : ∀ t ≥ 0, x t ∈ unitSquare := fun t ht ↦
    mem_unitSquare_of_isLocalForwardODESol hr₃ hγ hδ hr₂ (hx.restrict_Icc ht)
      (unitSquareStar_subset_unitSquare hx₀) t ⟨ht, le_rfl⟩
  let V : ℝ → ℝ := fun t ↦ -(x t).2
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).neg
  have hV_d : ∀ t ∈ Ici 0,
      HasDerivWithinAt V (-(iarVectorField r₂ r₃ γ δ (x t)).2) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).neg
  have hV_le : ∀ t ∈ Ici 0, -(iarVectorField r₂ r₃ γ δ (x t)).2 ≤ -r₂ * V t := by
    intro t ht
    have hsq := mem_unitSquare_iff.mp (hx_sq t ht)
    rw [iarVectorField_snd]
    dsimp [V]
    have hexp : 0 ≤ 1 - Real.exp (-δ * (x t).2) := by
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hδ hsq.2.1)
    nlinarith [mul_nonneg hsq.1.1 hexp]
  intro t ht
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_d hV_le ht
  dsimp [V] at hgron
  rw [sub_zero, hx.apply_zero] at hgron
  have hpos : 0 < (x t).2 := by
    nlinarith [(mem_unitSquareStar_iff.mp hx₀).2.1, Real.exp_pos (-r₂ * t)]
  exact mem_unitSquareStar_iff.mpr ⟨(mem_unitSquare_iff.mp (hx_sq t ht)).1,
    ⟨hpos, (mem_unitSquare_iff.mp (hx_sq t ht)).2.2⟩⟩

end UnitSquareInvariance

end Papers.arxiv_2401_14145
