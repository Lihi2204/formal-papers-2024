

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01862.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Derivative-Norm Identity, Higher Regularity, and Difference-Quotient Analysis on `[0, 1]`

Completes Section 2 of the paper by formalizing the derivative-supremum identity for the Lipschitz
seminorm on `[0, 1]`, the `C^m[0, 1]` regularity theorem for solutions of `u = T u + f` under
`(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`, the boundary-shifted regularity corollary, and an explicit
counterexample refuting the intermediate bound on `‖D_h u‖` at `collocation_clean2.tex`, line 207.

## Main declarations

* `Papers.arxiv_2411_01862.H1Icc.ofContDiffOn`, `Papers.arxiv_2411_01862.H01Icc.ofContDiffOn`:
  canonical embeddings of `C^1[0, 1]` into `H^1[0, 1]` and `H_0^1[0, 1]`.
* `Papers.arxiv_2411_01862.lipNorm_le_of_contDiffOn`,
  `Papers.arxiv_2411_01862.abs_derivWithin_le_lipNorm`,
  `Papers.arxiv_2411_01862.lipNorm_eq_sSup_derivWithin`,
  `Papers.arxiv_2411_01862.H01Icc.norm_eq_sSup_derivWithin`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_pt0_eq_sSup_derivWithin_of_pt0`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_pt1_eq_sSup_derivWithin_of_pt1`: `lipNorm v = ‖v'‖_∞`.
* `Papers.arxiv_2411_01862.contDiffOn_one_of_uniform_limit`,
  `Papers.arxiv_2411_01862.contDiffOn_one_exactSol`,
  `Papers.arxiv_2411_01862.contDiffOn_one_of_linear_fixedPoint`: uniform-limit and Picard `C^1`
  regularity.
* `Papers.arxiv_2411_01862.iteratedDerivWithin_comp_leading`,
  `Papers.arxiv_2411_01862.iteratedDerivWithin_mul_leading`,
  `Papers.arxiv_2411_01862.contDiffOn_exactSol_of_contDiffOn`,
  `Papers.arxiv_2411_01862.contDiffOn_exactSol`, `Papers.arxiv_2411_01862.contDiffOn_boundarySol`:
  `C^m` regularity under `C^m` coefficients and general Dirichlet boundary data.
* `Papers.arxiv_2411_01862.regProofCounterPhi1Fun`, `Papers.arxiv_2411_01862.regProofCounterCoeffs`,
  `Papers.arxiv_2411_01862.diffQuot`,
  `Papers.arxiv_2411_01862.not_lipschitz_derivWithin_regProofCounterCoeffs`,
  `Papers.arxiv_2411_01862.not_bdd_diffQuot_lipNorm_regProofCounterCoeffs`: counterexample refuting
  the uniform difference-quotient Lipschitz bound at `collocation_clean2.tex`, lines 206–208.

## Source correspondence

`collocation_clean2.tex`, Section 2:
* Eq. (5) (lines 146–149): `Papers.arxiv_2411_01862.lipNorm_eq_sSup_derivWithin`.
* Proposition 1 (lines 152–217): `Papers.arxiv_2411_01862.contDiffOn_exactSol` (generalized by
  `Papers.arxiv_2411_01862.contDiffOn_exactSol_of_contDiffOn` and
  `Papers.arxiv_2411_01862.contDiffOn_boundarySol`).
-/

@[expose] public section

open scoped NNReal Topology ContDiff

namespace Papers.arxiv_2411_01862

/-! ### `C^1[0, 1]` constructors and Eq. (5) -/

private lemma hasDerivWithinAt_of_contDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt f (derivWithin f (Set.Icc (0 : ℝ) 1) x) (Set.Icc (0 : ℝ) 1) x :=
  (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt

/-- Construct an `H^1[0, 1]` function from `f : ℝ → ℝ` satisfying `ContDiffOn ℝ 1 f (Set.Icc 0 1)`
via the mean-value inequality on `[0, 1]`. -/
noncomputable def H1Icc.ofContDiffOn (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) : H1Icc :=
  let hcont' : ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let C : ℝ := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hcont')
  have hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖derivWithin f (Set.Icc 0 1) x‖ ≤ C :=
    Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hcont')
  let L : ℝ := max C 0
  have hL : 0 ≤ L := le_max_right C 0
  have hLip : LipschitzWith L.toNNReal (fun x : Icc01 ↦ f x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hf.differentiableOn one_ne_zero z hz).hasDerivWithinAt)
        (fun z hz ↦ (hC z hz).trans (le_max_left C 0)) x.2 y.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (f y) (f x),
        abs_sub_comm (y : ℝ) x] at hmvt
      simpa only [Real.dist_eq, Subtype.dist_eq, Real.coe_toNNReal L hL] using hmvt
  { toContinuousMap := ⟨fun x : Icc01 ↦ f x, hf.continuousOn.domRestrict⟩
    lipschitz := ⟨L.toNNReal, hLip⟩ }

@[simp] theorem H1Icc.ofContDiffOn_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (x : Icc01) : H1Icc.ofContDiffOn f hf x = f x := rfl

/-- On `[0, 1]`, `extendIcc (H1Icc.ofContDiffOn f hf)` agrees pointwise with `f`. -/
theorem H1Icc.extendIcc_ofContDiffOn_eqOn (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Set.EqOn (extendIcc (H1Icc.ofContDiffOn f hf)) f (Set.Icc 0 1) := fun _ hx ↦
  extendIcc_of_mem _ hx

/-- Construct an `H_0^1[0, 1]` function from `f : ℝ → ℝ` with `ContDiffOn ℝ 1 f (Set.Icc 0 1)`
and vanishing boundary values `f 0 = 0` and `f 1 = 0`. -/
noncomputable def H01Icc.ofContDiffOn (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) : H01Icc where
  toH1 := H1Icc.ofContDiffOn f hf
  map_pt0 := hf0
  map_pt1 := hf1

@[simp] theorem H01Icc.ofContDiffOn_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (x : Icc01) :
    H01Icc.ofContDiffOn f hf hf0 hf1 x = f x := rfl

/-- On `[0, 1]`, `extendIcc (H01Icc.ofContDiffOn f hf hf0 hf1)` agrees pointwise with `f`. -/
theorem H01Icc.extendIcc_ofContDiffOn_eqOn (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    Set.EqOn (extendIcc (H01Icc.ofContDiffOn f hf hf0 hf1)) f (Set.Icc 0 1) := fun _ hx ↦
  extendIcc_of_mem _ hx

/-- Upper bound `lipNorm v ≤ M` for `v ∈ H^1[0, 1]` with `ContDiffOn ℝ 1 (extendIcc v) [0, 1]`
and `|v'| ≤ M` on `[0, 1]`. -/
theorem lipNorm_le_of_contDiffOn (v : H1Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin (extendIcc v) (Set.Icc 0 1) x| ≤ M) :
    lipNorm v ≤ M := by
  refine lipNorm_le_of_abs_sub_le
    ((abs_nonneg _).trans (hM 0 (Set.left_mem_Icc.mpr zero_le_one))) fun x y ↦ ?_
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ hasDerivWithinAt_of_contDiffOn_one hv hz)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hM z hz) x.2 y.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (extendIcc v y) (extendIcc v x),
    abs_sub_comm (y : ℝ) x, extendIcc_coe, extendIcc_coe] at hmvt
  simpa only [Subtype.dist_eq, Real.dist_eq] using hmvt

/-- For `v ∈ H^1[0, 1]` with `ContDiffOn ℝ 1 (extendIcc v) [0, 1]`, the derivative within `[0, 1]`
is bounded everywhere on `[0, 1]` by `lipNorm v`. -/
theorem abs_derivWithin_le_lipNorm (v : H1Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (extendIcc v) (Set.Icc 0 1) x| ≤ lipNorm v := by
  have hne : (𝓝[Set.Icc (0 : ℝ) 1 \ {x}] x).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc zero_lt_one x hx).accPt
  refine le_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_of_contDiffOn_one hv hx)).abs) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field, abs_div, extendIcc_of_mem _ hy.1, extendIcc_of_mem _ hx,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy.2))]
  simpa only [Subtype.dist_eq, Real.dist_eq] using
    abs_sub_le_lipNorm_mul_dist v.lip ⟨y, hy.1⟩ ⟨x, hx⟩

/-- For `v ∈ H^1[0, 1]` with `ContDiffOn ℝ 1 (extendIcc v) [0, 1]`, `lipNorm v` equals the
supremum of `|v'|` over `[0, 1]`. -/
theorem lipNorm_eq_sSup_derivWithin (v : H1Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) :
    lipNorm v =
      sSup ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) := by
  have hbdd : BddAbove ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) :=
    ⟨lipNorm v, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ abs_derivWithin_le_lipNorm v hv hx⟩
  exact le_antisymm (lipNorm_le_of_contDiffOn v hv fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩)
    (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
      fun _ ⟨x, hx, hr⟩ ↦ hr ▸ abs_derivWithin_le_lipNorm v hv hx)

/-- On `H_0^1[0, 1]`, for `v ∈ C^1[0, 1]`, `‖v‖` equals the supremum of `|v'|` over `[0, 1]`. -/
theorem H01Icc.norm_eq_sSup_derivWithin (v : H01Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) :
    ‖v‖ = sSup ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) := by
  rw [H01Icc.norm_def]; exact lipNorm_eq_sSup_derivWithin v.toH1 hv

/-- For `v ∈ H^1[0, 1] ∩ C^1[0, 1]` vanishing at `0`, `normAt pt0 v` equals `‖v'‖_∞`. -/
theorem H1Icc.normAt_pt0_eq_sSup_derivWithin_of_pt0 (v : H1Icc) (hv0 : v pt0 = 0)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) :
    H1Icc.normAt pt0 v =
      sSup ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) := by
  rw [H1Icc.normAt_def, hv0, abs_zero, zero_add]; exact lipNorm_eq_sSup_derivWithin v hv

/-- For `v ∈ H^1[0, 1] ∩ C^1[0, 1]` vanishing at `1`, `normAt pt1 v` equals `‖v'‖_∞`. -/
theorem H1Icc.normAt_pt1_eq_sSup_derivWithin_of_pt1 (v : H1Icc) (hv1 : v pt1 = 0)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) :
    H1Icc.normAt pt1 v =
      sSup ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) := by
  rw [H1Icc.normAt_def, hv1, abs_zero, zero_add]; exact lipNorm_eq_sSup_derivWithin v hv

/-! ### Uniform-limit `C^1` theorem and Proposition 1 -/

/-- If `u_n` are `C^1[0, 1]`, converge pointwise on `[0, 1]` to `u`, and their derivatives
converge uniformly on `[0, 1]` to `g`, then `u` is `C^1[0, 1]`. -/
theorem contDiffOn_one_of_uniform_limit {u_n : ℕ → ℝ → ℝ} {u g : ℝ → ℝ}
    (hu_n : ∀ k, ContDiffOn ℝ 1 (u_n k) (Set.Icc 0 1))
    (hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k ↦ u_n k x) Filter.atTop (𝓝 (u x)))
    (hunif : TendstoUniformlyOn (fun k ↦ derivWithin (u_n k) (Set.Icc 0 1))
      g Filter.atTop (Set.Icc 0 1)) : ContDiffOn ℝ 1 u (Set.Icc 0 1) := by
  have hcont_un : ∀ k, ContinuousOn (derivWithin (u_n k) (Set.Icc 0 1)) (Set.Icc 0 1) := fun k ↦
    (hu_n k).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hg := hunif.continuousOn (Filter.Eventually.of_forall hcont_un).frequently
  have hint_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x - u 0 = ∫ t in (0 : ℝ)..x, g t := fun x hx ↦ by
    have hftc : ∀ k, ∫ t in (0 : ℝ)..x, derivWithin (u_n k) (Set.Icc 0 1) t = u_n k x - u_n k 0 :=
      fun k ↦ intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
        ((hu_n k).continuousOn.mono (Set.Icc_subset_Icc_right hx.2))
        (fun t ht ↦ ((hasDerivWithinAt_of_contDiffOn_one (hu_n k)
          ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).hasDerivWithinAt)
        (((hcont_un k).mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
    exact tendsto_nhds_unique
      (((hpt x hx).sub (hpt 0 (Set.left_mem_Icc.mpr zero_le_one))).congr fun k ↦ (hftc k).symm)
      ((hunif.mono hsub).tendsto_intervalIntegral_of_continuousOn
        (Filter.Eventually.of_forall fun k ↦ (hcont_un k).mono hsub))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (g x) (Set.Icc 0 1) x := fun x hx ↦ by
    have hfact : Fact (x ∈ Set.Icc (0 : ℝ) 1) := ⟨hx⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)).const_add
      (u 0)).congr_of_mem (fun y hy ↦ by rw [← hint_eq y hy, add_sub_cancel]) hx
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  exact ⟨fun x hx ↦ (hderiv x hx).differentiableWithinAt,
    hg.congr fun x hx ↦ (hderiv x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩

private lemma contDiffOn_one_of_cauchy_deriv {u_n : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu_n : ∀ k, ContDiffOn ℝ 1 (u_n k) (Set.Icc 0 1))
    (hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k ↦ u_n k x) Filter.atTop (𝓝 (u x)))
    (hcauchy : CauchySeq (fun k ↦ (⟨fun x : Icc01 ↦ derivWithin (u_n k) (Set.Icc 0 1) x,
      ((hu_n k).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).domRestrict⟩ :
      C(Icc01, ℝ)))) : ContDiffOn ℝ 1 u (Set.Icc 0 1) := by
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hunif : TendstoUniformlyOn (fun k ↦ derivWithin (u_n k) (Set.Icc 0 1))
      (extendIcc G) Filter.atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hG) ε hε] with k hk x hx
    have hkx : dist (G ⟨x, hx⟩) (derivWithin (u_n k) (Set.Icc 0 1) x) < ε := hk ⟨x, hx⟩
    simpa only [extendIcc_of_mem _ hx] using hkx
  exact contDiffOn_one_of_uniform_limit hu_n hpt hunif

private lemma mapsTo_extendIcc_phi1 (c : AdmissibleCoeffs) :
    Set.MapsTo (extendIcc c.phi1) (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦ by
  rw [extendIcc_of_mem _ hx]; exact ⟨c.phi1_nonneg ⟨x, hx⟩, c.phi1_le_one ⟨x, hx⟩⟩

private lemma mapsTo_extendIcc_phi2 (c : AdmissibleCoeffs) :
    Set.MapsTo (extendIcc c.phi2) (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦ by
  rw [extendIcc_of_mem _ hx]; exact ⟨c.phi2_nonneg ⟨x, hx⟩, c.phi2_le_one ⟨x, hx⟩⟩

private lemma extendIcc_opT_add_eqOn (c : AdmissibleCoeffs) (u : H01Icc) :
    Set.EqOn (extendIcc (opT c u + c.f))
      (fun x ↦ extendIcc c.phi x * extendIcc u (extendIcc c.phi1 x) +
        (1 - extendIcc c.phi x) * extendIcc u (extendIcc c.phi2 x) + extendIcc c.f x)
      (Set.Icc (0 : ℝ) 1) := fun x hx ↦ by
  have h1 := extendIcc_of_mem u (c.phi1Val ⟨x, hx⟩).2
  have h2 := extendIcc_of_mem u (c.phi2Val ⟨x, hx⟩).2
  dsimp only
  rw [extendIcc_of_mem _ hx, extendIcc_of_mem _ hx, extendIcc_of_mem _ hx,
    extendIcc_of_mem _ hx, extendIcc_of_mem _ hx]
  change (opT c u + c.f) ⟨x, hx⟩ = c.phi ⟨x, hx⟩ * extendIcc u (c.phi1 ⟨x, hx⟩) +
    (1 - c.phi ⟨x, hx⟩) * extendIcc u (c.phi2 ⟨x, hx⟩) + c.f ⟨x, hx⟩
  rw [H01Icc.add_apply, opT_apply, ← h1, ← h2]; rfl

private lemma contDiffOn_opT_add (c : AdmissibleCoeffs) {m : ℕ∞ω}
    (hphi : ContDiffOn ℝ m (extendIcc c.phi) (Set.Icc 0 1))
    (hphi1 : ContDiffOn ℝ m (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ m (extendIcc c.phi2) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ m (extendIcc c.f) (Set.Icc 0 1))
    {u : H01Icc} (hu : ContDiffOn ℝ m (extendIcc u) (Set.Icc 0 1)) :
    ContDiffOn ℝ m (extendIcc (opT c u + c.f)) (Set.Icc 0 1) :=
  (((hphi.mul (hu.comp hphi1 (mapsTo_extendIcc_phi1 c))).add
    ((contDiffOn_const.sub hphi).mul (hu.comp hphi2 (mapsTo_extendIcc_phi2 c)))).add hf).congr
    (extendIcc_opT_add_eqOn c u)

/-- First-order regularity (`m = 1`): if `c` has `C^1[0, 1]` coefficients and `contractConst c < 1`,
then `exactSol c hc` satisfies `ContDiffOn ℝ 1 (extendIcc (exactSol c hc)) (Set.Icc 0 1)`. -/
theorem contDiffOn_one_exactSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (hphi : ContDiffOn ℝ 1 (extendIcc c.phi) (Set.Icc 0 1))
    (hphi1 : ContDiffOn ℝ 1 (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ 1 (extendIcc c.phi2) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ 1 (extendIcc c.f) (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (extendIcc (exactSol c hc)) (Set.Icc 0 1) := by
  let step : H01Icc → H01Icc := fun u ↦ opT c u + c.f
  let u_n : ℕ → H01Icc := fun k ↦ step^[k] 0
  have hu_n_c1 : ∀ k, ContDiffOn ℝ 1 (extendIcc (u_n k)) (Set.Icc 0 1) := fun k ↦ by
    induction k with
    | zero => exact ContDiffOn.congr (contDiffOn_const (c := (0 : ℝ))) fun x hx ↦
        (extendIcc_of_mem (0 : H01Icc) hx).symm
    | succ k ih =>
      dsimp only [u_n]; rw [Function.iterate_succ_apply']
      exact contDiffOn_opT_add c hphi hphi1 hphi2 hf ih
  let d_n : ℕ → C(Icc01, ℝ) := fun k ↦
    ⟨fun x : Icc01 ↦ derivWithin (extendIcc (u_n k)) (Set.Icc 0 1) x,
      ((hu_n_c1 k).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).domRestrict⟩
  have hlim := tendsto_picard_exactSol c hc 0
  have hcauchy_d : CauchySeq d_n := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ lt_of_le_of_lt ?_ (hN m hm k hk)⟩
    have heq_sub : Set.EqOn (extendIcc (u_n m - u_n k))
        (fun t ↦ extendIcc (u_n m) t - extendIcc (u_n k) t) (Set.Icc 0 1) := fun t ht ↦ by
      dsimp only; rw [extendIcc_of_mem _ ht, extendIcc_of_mem _ ht, extendIcc_of_mem _ ht]; rfl
    rw [dist_eq_norm, ContinuousMap.norm_le _ dist_nonneg]; intro x
    have hderiv_sub : derivWithin (extendIcc (u_n m - u_n k)) (Set.Icc 0 1) x =
        d_n m x - d_n k x := by
      rw [derivWithin_congr heq_sub (heq_sub x.2)]
      exact derivWithin_fun_sub ((hu_n_c1 m).differentiableOn one_ne_zero x x.2)
        ((hu_n_c1 k).differentiableOn one_ne_zero x x.2)
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, ← hderiv_sub]
    calc |derivWithin (extendIcc (u_n m - u_n k)) (Set.Icc 0 1) x|
        ≤ lipNorm (u_n m - u_n k) := abs_derivWithin_le_lipNorm (u_n m - u_n k).toH1
            (((hu_n_c1 m).sub (hu_n_c1 k)).congr heq_sub) x.2
      _ = dist (u_n m) (u_n k) := by rw [dist_eq_norm, H01Icc.norm_def]; rfl
  refine contDiffOn_one_of_cauchy_deriv hu_n_c1 (fun x hx ↦ ?_) hcauchy_d
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, extendIcc_of_mem _ hx, extendIcc_of_mem _ hx]
  exact (H01Icc.abs_apply_le_norm (u_n k - exactSol c hc) ⟨x, hx⟩).trans_lt
    (by simpa only [dist_eq_norm] using hN k hk)

private lemma linearFixedPoint_contraction_iter {a₁ a₂ ψ₁ ψ₂ : ℝ → ℝ}
    (hm₁ : Set.MapsTo ψ₁ (Set.Icc 0 1) (Set.Icc 0 1))
    (hm₂ : Set.MapsTo ψ₂ (Set.Icc 0 1) (Set.Icc 0 1))
    {ρ M0 : ℝ} (hρ_nonneg : 0 ≤ ρ) (hM0 : 0 ≤ M0)
    (hρ_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |a₁ x| + |a₂ x| ≤ ρ)
    (e : ℕ → ℝ → ℝ) (he0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |e 0 x| ≤ M0)
    (he_step : ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      e (k + 1) x = a₁ x * e k (ψ₁ x) + a₂ x * e k (ψ₂ x)) :
    ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |e k x| ≤ ρ ^ k * M0 := by
  intro k
  induction k with
  | zero => intro x hx; rw [pow_zero, one_mul]; exact he0 x hx
  | succ k ih =>
    intro x hx
    calc |e (k + 1) x|
        ≤ |a₁ x| * |e k (ψ₁ x)| + |a₂ x| * |e k (ψ₂ x)| := by
          rw [he_step k x hx]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |a₁ x| * (ρ ^ k * M0) + |a₂ x| * (ρ ^ k * M0) := by
          gcongr; exacts [ih (ψ₁ x) (hm₁ hx), ih (ψ₂ x) (hm₂ hx)]
      _ = (|a₁ x| + |a₂ x|) * (ρ ^ k * M0) := by ring
      _ ≤ ρ * (ρ ^ k * M0) :=
          mul_le_mul_of_nonneg_right (hρ_bd x hx) (mul_nonneg (pow_nonneg hρ_nonneg k) hM0)
      _ = ρ ^ (k + 1) * M0 := by rw [pow_succ', mul_assoc]

private noncomputable def uniformNormOn (s : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' s)

private lemma uniformNormOn_nonneg (s : Set ℝ) (f : ℝ → ℝ) : 0 ≤ uniformNormOn s f := by
  rw [uniformNormOn]
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact abs_nonneg (f x)

private lemma abs_le_uniformNormOn {s : Set ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' s)) {x : ℝ} (hx : x ∈ s) :
    |f x| ≤ uniformNormOn s f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

private lemma uniformNormOn_le_iff {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' s)) :
    uniformNormOn s f ≤ c ↔ ∀ x ∈ s, |f x| ≤ c := by
  refine ⟨fun h x hx ↦ (abs_le_uniformNormOn hbdd hx).trans h, fun h ↦ ?_⟩
  exact csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

private lemma linearFixedPoint_deriv_step {a₁ a₂ ψ₁ ψ₂ : ℝ → ℝ}
    (ha₁ : ContDiffOn ℝ 1 a₁ (Set.Icc 0 1)) (ha₂ : ContDiffOn ℝ 1 a₂ (Set.Icc 0 1))
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Set.Icc 0 1)) (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Set.Icc 0 1))
    (hm₁ : Set.MapsTo ψ₁ (Set.Icc 0 1) (Set.Icc 0 1))
    (hm₂ : Set.MapsTo ψ₂ (Set.Icc 0 1) (Set.Icc 0 1))
    {dw : ℕ → ℝ → ℝ} (hdw_c1 : ∀ k, ContDiffOn ℝ 1 (dw k) (Set.Icc 0 1))
    (heq : ∀ k, Set.EqOn (dw (k + 1)) (fun y ↦ a₁ y * dw k (ψ₁ y) + a₂ y * dw k (ψ₂ y))
      (Set.Icc 0 1))
    {ρ ρ' r A E0 : ℝ} (hρ_nonneg : 0 ≤ ρ) (hr_pos : 0 < r) (hE0 : 0 ≤ E0)
    (hρ_le_r : ρ ≤ r) (hρ'_le_r : ρ' ≤ r)
    (hρ'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |a₁ x * derivWithin ψ₁ (Set.Icc 0 1) x| + |a₂ x * derivWithin ψ₂ (Set.Icc 0 1) x| ≤ ρ')
    (hA : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin a₁ (Set.Icc 0 1) x| + |derivWithin a₂ (Set.Icc 0 1) x| ≤ A)
    (hE_step : ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |dw k x| ≤ ρ ^ k * E0)
    (D : ℕ → ℝ) (hD_bdd : ∀ k, BddAbove ((fun x ↦ |derivWithin (dw k) (Set.Icc 0 1) x|) ''
      Set.Icc 0 1))
    (hD_eq : ∀ k, D k = uniformNormOn (Set.Icc 0 1) (derivWithin (dw k) (Set.Icc 0 1))) :
    ∀ k, D (k + 1) ≤ r * D k + (A * E0) * r ^ k := fun k ↦ by
  rw [hD_eq (k + 1)]
  refine (uniformNormOn_le_iff (Set.nonempty_Icc.mpr zero_le_one) (hD_bdd (k + 1))).mpr
    fun x hx ↦ ?_
  have hdw₁ := (hdw_c1 k).differentiableOn one_ne_zero (ψ₁ x) (hm₁ hx)
  have hdw₂ := (hdw_c1 k).differentiableOn one_ne_zero (ψ₂ x) (hm₂ hx)
  have hcomp₁ : DifferentiableWithinAt ℝ (fun y ↦ dw k (ψ₁ y)) (Set.Icc 0 1) x :=
    hdw₁.comp x (hψ₁.differentiableOn one_ne_zero x hx) hm₁
  have hcomp₂ : DifferentiableWithinAt ℝ (fun y ↦ dw k (ψ₂ y)) (Set.Icc 0 1) x :=
    hdw₂.comp x (hψ₂.differentiableOn one_ne_zero x hx) hm₂
  have hderiv_eq : derivWithin (dw (k + 1)) (Set.Icc 0 1) x =
      derivWithin a₁ (Set.Icc 0 1) x * dw k (ψ₁ x) +
        a₁ x * (derivWithin ψ₁ (Set.Icc 0 1) x * derivWithin (dw k) (Set.Icc 0 1) (ψ₁ x)) +
      (derivWithin a₂ (Set.Icc 0 1) x * dw k (ψ₂ x) +
        a₂ x * (derivWithin ψ₂ (Set.Icc 0 1) x * derivWithin (dw k) (Set.Icc 0 1) (ψ₂ x))) := by
    rw [derivWithin_congr (heq k) (heq k hx), derivWithin_fun_add
        (f := fun y ↦ a₁ y * dw k (ψ₁ y)) (g := fun y ↦ a₂ y * dw k (ψ₂ y))
        ((ha₁.differentiableOn one_ne_zero x hx).mul hcomp₁)
        ((ha₂.differentiableOn one_ne_zero x hx).mul hcomp₂),
      derivWithin_fun_mul (ha₁.differentiableOn one_ne_zero x hx) hcomp₁,
      derivWithin_fun_mul (ha₂.differentiableOn one_ne_zero x hx) hcomp₂,
      show (fun y ↦ dw k (ψ₁ y)) = dw k ∘ ψ₁ from rfl,
      show (fun y ↦ dw k (ψ₂ y)) = dw k ∘ ψ₂ from rfl,
      derivWithin.scomp x hdw₁ (hψ₁.differentiableOn one_ne_zero x hx) hm₁,
      derivWithin.scomp x hdw₂ (hψ₂.differentiableOn one_ne_zero x hx) hm₂]; ring
  have hdw_b : ∀ y ∈ Set.Icc (0 : ℝ) 1, |dw k y| ≤ r ^ k * E0 := fun y hy ↦
    (hE_step k y hy).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ_nonneg hρ_le_r k) hE0)
  have hdk : ∀ y ∈ Set.Icc (0 : ℝ) 1, |derivWithin (dw k) (Set.Icc 0 1) y| ≤ D k := fun y hy ↦ by
    rw [hD_eq k]; exact abs_le_uniformNormOn (hD_bdd k) hy
  have hdw1 := hdw_b _ (hm₁ hx); have hdw2 := hdw_b _ (hm₂ hx)
  have hdk1 := hdk _ (hm₁ hx); have hdk2 := hdk _ (hm₂ hx)
  have hDk_nonneg : 0 ≤ D k := by rw [hD_eq k]; exact uniformNormOn_nonneg _ _
  calc |derivWithin (dw (k + 1)) (Set.Icc 0 1) x|
      ≤ |derivWithin a₁ (Set.Icc 0 1) x| * |dw k (ψ₁ x)| +
          |a₁ x * derivWithin ψ₁ (Set.Icc 0 1) x| * |derivWithin (dw k) (Set.Icc 0 1) (ψ₁ x)| +
          (|derivWithin a₂ (Set.Icc 0 1) x| * |dw k (ψ₂ x)| + |a₂ x *
            derivWithin ψ₂ (Set.Icc 0 1) x| * |derivWithin (dw k) (Set.Icc 0 1) (ψ₂ x)|) := by
        rw [hderiv_eq]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
        simp only [abs_mul, mul_assoc]
        exact le_rfl
    _ ≤ |derivWithin a₁ (Set.Icc 0 1) x| * (r ^ k * E0) + |a₁ x * derivWithin ψ₁ (Set.Icc 0 1) x| *
          D k + (|derivWithin a₂ (Set.Icc 0 1) x| * (r ^ k * E0) +
            |a₂ x * derivWithin ψ₂ (Set.Icc 0 1) x| * D k) := by gcongr
    _ ≤ r * D k + (A * E0) * r ^ k := by
        nlinarith [mul_le_mul_of_nonneg_right (hρ'_bd x hx) hDk_nonneg,
          mul_le_mul_of_nonneg_right (hA x hx) (mul_nonneg (pow_nonneg hr_pos.le k) hE0),
          mul_le_mul_of_nonneg_right hρ'_le_r hDk_nonneg]

/-- Linear fixed-point `C^1` regularity: if `a₁, a₂, ψ₁, ψ₂, g ∈ C^1[0, 1]` with `ψ₁, ψ₂` mapping
`[0, 1]` into `[0, 1]`, `|a₁| + |a₂| ≤ ρ < 1`, and `|a₁ ψ₁'| + |a₂ ψ₂'| ≤ ρ' < 1`, then any
continuous solution `v` of `v = a₁ * (v ∘ ψ₁) + a₂ * (v ∘ ψ₂) + g` on `[0, 1]` is `C^1[0, 1]`. -/
theorem contDiffOn_one_of_linear_fixedPoint {a₁ a₂ ψ₁ ψ₂ g v : ℝ → ℝ}
    (ha₁ : ContDiffOn ℝ 1 a₁ (Set.Icc 0 1)) (ha₂ : ContDiffOn ℝ 1 a₂ (Set.Icc 0 1))
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Set.Icc 0 1)) (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Set.Icc 0 1))
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hm₁ : Set.MapsTo ψ₁ (Set.Icc 0 1) (Set.Icc 0 1))
    (hm₂ : Set.MapsTo ψ₂ (Set.Icc 0 1) (Set.Icc 0 1))
    (hρ : ∃ ρ < 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |a₁ x| + |a₂ x| ≤ ρ)
    (hρ' : ∃ ρ' < 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |a₁ x * derivWithin ψ₁ (Set.Icc 0 1) x| +
        |a₂ x * derivWithin ψ₂ (Set.Icc 0 1) x| ≤ ρ')
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = a₁ x * v (ψ₁ x) + a₂ x * v (ψ₂ x) + g x) :
    ContDiffOn ℝ 1 v (Set.Icc 0 1) := by
  obtain ⟨ρ, hρ_lt, hρ_bd⟩ := hρ; obtain ⟨ρ', hρ'_lt, hρ'_bd⟩ := hρ'
  have hρ_nonneg : 0 ≤ ρ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (hρ_bd 0 (Set.left_mem_Icc.mpr zero_le_one))
  let r := max (1 / 2) (max ρ ρ')
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (max_lt hρ_lt hρ'_lt)
  let step : (ℝ → ℝ) → (ℝ → ℝ) := fun w x ↦ a₁ x * w (ψ₁ x) + a₂ x * w (ψ₂ x) + g x
  let w : ℕ → ℝ → ℝ := fun k ↦ step^[k] (fun _ ↦ 0)
  have hw_c1 : ∀ k, ContDiffOn ℝ 1 (w k) (Set.Icc 0 1) := fun k ↦ by
    induction k with
    | zero => exact contDiffOn_const
    | succ k ih =>
      dsimp only [w]; rw [Function.iterate_succ_apply']
      exact ((ha₁.mul (ih.comp hψ₁ hm₁)).add (ha₂.mul (ih.comp hψ₂ hm₂))).add hg
  let M0 := uniformNormOn (Set.Icc 0 1) (w 0 - v)
  have hpt_err := linearFixedPoint_contraction_iter hm₁ hm₂ hρ_nonneg
    (uniformNormOn_nonneg _ _) hρ_bd (fun k x ↦ w k x - v x)
    (fun x hx ↦ abs_le_uniformNormOn
      (isCompact_Icc.image_of_continuousOn ((hw_c1 0).continuousOn.sub hv_cont).abs).bddAbove hx)
    (fun k x hx ↦ by
      dsimp only [w]; rw [Function.iterate_succ_apply', hv_eq x hx]; dsimp only [step]; ring)
  let dw : ℕ → ℝ → ℝ := fun k x ↦ w (k + 1) x - w k x
  have hdw_c1 : ∀ k, ContDiffOn ℝ 1 (dw k) (Set.Icc 0 1) := fun k ↦ (hw_c1 (k + 1)).sub (hw_c1 k)
  let E0 := uniformNormOn (Set.Icc 0 1) (dw 0)
  have hE_step := linearFixedPoint_contraction_iter hm₁ hm₂ hρ_nonneg
    (uniformNormOn_nonneg _ _) hρ_bd dw (fun x hx ↦ abs_le_uniformNormOn
      (isCompact_Icc.image_of_continuousOn (hdw_c1 0).continuousOn.abs).bddAbove hx)
    (fun k x _ ↦ by
      dsimp only [dw, w]; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [step]; ring)
  have ha'_cont : ContinuousOn (fun x ↦ |derivWithin a₁ (Set.Icc 0 1) x| +
      |derivWithin a₂ (Set.Icc 0 1) x|) (Set.Icc 0 1) :=
    (ha₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs.add
      (ha₂.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
  let A := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn ha'_cont)
  have hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin a₁ (Set.Icc 0 1) x| +
      |derivWithin a₂ (Set.Icc 0 1) x| ≤ A := fun x hx ↦ by
    have hbd := Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn ha'_cont) x hx
    rwa [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hbd
  let D : ℕ → ℝ := fun k ↦ uniformNormOn (Set.Icc 0 1) (derivWithin (dw k) (Set.Icc 0 1))
  have hD_bdd : ∀ k, BddAbove ((fun x ↦ |derivWithin (dw k) (Set.Icc 0 1) x|) '' Set.Icc 0 1) :=
    fun k ↦ (isCompact_Icc.image_of_continuousOn
      ((hdw_c1 k).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs).bddAbove
  have hD_step := linearFixedPoint_deriv_step ha₁ ha₂ hψ₁ hψ₂ hm₁ hm₂ hdw_c1
    (fun k y _ ↦ by
      dsimp only [dw, w]; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [step]; ring) hρ_nonneg hr_pos (uniformNormOn_nonneg _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hρ'_bd hA hE_step D hD_bdd (fun _ ↦ rfl)
  let C := A * E0 / r
  have hD_bound : ∀ k, D k ≤ (D 0 + k * C) * r ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc D (k + 1) ≤ r * D k + (A * E0) * r ^ k := hD_step k
        _ ≤ r * ((D 0 + k * C) * r ^ k) + (C * r) * r ^ k := by
            rw [← (div_mul_cancel₀ (A * E0) hr_pos.ne').symm]
            exact add_le_add (mul_le_mul_of_nonneg_left ih hr_pos.le) le_rfl
        _ = (D 0 + ((k + 1 : ℕ) : ℝ) * C) * r ^ (k + 1) := by push_cast; rw [pow_succ']; ring
  let d_n : ℕ → C(Icc01, ℝ) := fun k ↦
    ⟨fun x : Icc01 ↦ derivWithin (w k) (Set.Icc 0 1) x,
      ((hw_c1 k).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).domRestrict⟩
  have hd_step : ∀ k, dist (d_n k) (d_n (k + 1)) ≤ (D 0 + k * C) * r ^ k := fun k ↦ by
    rw [dist_comm, dist_eq_norm]
    refine le_trans ((ContinuousMap.norm_le _ (uniformNormOn_nonneg _ _)).mpr fun x ↦ ?_)
      (hD_bound k)
    have hsub := derivWithin_fun_sub ((hw_c1 (k + 1)).differentiableOn one_ne_zero x x.2)
      ((hw_c1 k).differentiableOn one_ne_zero x x.2)
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    change |derivWithin (w (k + 1)) (Set.Icc 0 1) x - derivWithin (w k) (Set.Icc 0 1) x| ≤ _
    rw [← hsub]; exact abs_le_uniformNormOn (hD_bdd k) x.2
  have hsum_bound : Summable (fun k : ℕ ↦ (D 0 + k * C) * r ^ k) := by
    have hr_norm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt
    have hs1 : Summable (fun k : ℕ ↦ D 0 * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (D 0)
    have hs2 : Summable (fun k : ℕ ↦ ((k : ℝ) * C) * r ^ k) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).mul_left C).congr
        fun k ↦ by simp only [pow_one]; ring
    exact (hs1.add hs2).congr fun k ↦ by ring
  refine contDiffOn_one_of_cauchy_deriv hw_c1 (fun x hx ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hpt_err k x hx)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const M0))
    (cauchySeq_of_dist_le_of_summable _ hd_step hsum_bound)

private lemma contDiffOn_iteratedDerivWithin {f : ℝ → ℝ} {n j : ℕ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Icc 0 1)) (hj : j ≤ n) :
    ContDiffOn ℝ ((n - j : ℕ) : ℕ∞ω) (iteratedDerivWithin j f (Set.Icc 0 1)) (Set.Icc 0 1) := by
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hf
  | succ j ih =>
    rw [iteratedDerivWithin_succ]
    refine (ih (Nat.le_of_succ_le hj)).derivWithin (uniqueDiffOn_Icc zero_lt_one) ?_
    exact_mod_cast (show (n - (j + 1)) + 1 ≤ n - j by omega)

/-- Leading-term expansion for the `j`-th iterated derivative of `w ∘ ψ` on `[0, 1]` when
`ψ ∈ C^{k+1}[0, 1]`, `w ∈ C^k[0, 1]`, and `j ≤ k`:
`iteratedDerivWithin j (w ∘ ψ) [0, 1] x = (ψ'(x))^j * w^[j](ψ(x)) + R(x)` with
`R ∈ C^{k + 1 - j}[0, 1]`. -/
theorem iteratedDerivWithin_comp_leading {k j : ℕ} (hj : j ≤ k) {ψ w : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) ψ (Set.Icc 0 1))
    (hm : Set.MapsTo ψ (Set.Icc 0 1) (Set.Icc 0 1))
    (hw : ContDiffOn ℝ (k : ℕ) w (Set.Icc 0 1)) :
    ∃ R : ℝ → ℝ, ContDiffOn ℝ ((k + 1 - j : ℕ) : ℕ∞ω) R (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j (w ∘ ψ) (Set.Icc 0 1) x =
          derivWithin ψ (Set.Icc 0 1) x ^ j *
            iteratedDerivWithin j w (Set.Icc 0 1) (ψ x) + R x := by
  induction j with
  | zero => refine ⟨0, contDiffOn_const, fun x _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨Rj, hRj_cd, hRj_eq⟩ := ih (Nat.le_of_succ_le hj)
    let ψ' := derivWithin ψ (Set.Icc 0 1); let wj := iteratedDerivWithin j w (Set.Icc 0 1)
    have hψ'_cd : ContDiffOn ℝ (k : ℕ) ψ' (Set.Icc 0 1) :=
      hψ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by exact_mod_cast le_rfl)
    have hwj_cd := contDiffOn_iteratedDerivWithin hw (Nat.le_of_succ_le hj)
    have hψ_sub : ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω) ψ (Set.Icc 0 1) :=
      hψ.of_le (by exact_mod_cast (show k - j ≤ k + 1 by omega))
    have hψ'_sub : ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω) ψ' (Set.Icc 0 1) :=
      hψ'_cd.of_le (by exact_mod_cast (show k - j ≤ k by omega))
    have hpow_cd : ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω) (fun y ↦ ψ' y ^ j) (Set.Icc 0 1) := by
      cases j with
      | zero => simpa only [pow_zero] using contDiffOn_const
      | succ j' => exact hψ'_sub.pow (j' + 1)
    have hpow_deriv_cd : ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω)
        (derivWithin (fun y ↦ ψ' y ^ j) (Set.Icc 0 1)) (Set.Icc 0 1) := by
      cases j with
      | zero =>
        exact (contDiffOn_const (c := (0 : ℝ))).congr fun x _ ↦ by
          simpa only [pow_zero, Pi.zero_apply] using
            congrFun (derivWithin_fun_const (s := Set.Icc 0 1) (c := (1 : ℝ))) x
      | succ j' =>
        exact ((hψ'_cd.pow (j' + 1)).derivWithin (m := ((k - 1 : ℕ) : ℕ∞ω))
          (uniqueDiffOn_Icc zero_lt_one) (by exact_mod_cast (show (k - 1) + 1 ≤ k by omega))).of_le
          (by exact_mod_cast (show k - (j' + 1) ≤ k - 1 by omega))
    let R : ℝ → ℝ := fun y ↦
      derivWithin (fun z ↦ ψ' z ^ j) (Set.Icc 0 1) y * wj (ψ y) + derivWithin Rj (Set.Icc 0 1) y
    refine ⟨R, (by rw [show k + 1 - (j + 1) = k - j by omega]; exact
      (hpow_deriv_cd.mul (hwj_cd.comp hψ_sub hm)).add (hRj_cd.derivWithin
        (uniqueDiffOn_Icc zero_lt_one)
        (by exact_mod_cast (show (k - j) + 1 ≤ k + 1 - j by omega)))), fun x hx ↦ ?_⟩
    have hkj_ne : ((k - j : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k - j ≠ 0)
    have hpow_diff := hpow_cd.differentiableOn hkj_ne x hx
    have hwj_diff := hwj_cd.differentiableOn hkj_ne (ψ x) (hm hx)
    have hψ_diff := hψ_sub.differentiableOn hkj_ne x hx
    have hcomp_d : DifferentiableWithinAt ℝ (fun y ↦ wj (ψ y)) (Set.Icc 0 1) x :=
      hwj_diff.comp x hψ_diff hm
    have heq : Set.EqOn (iteratedDerivWithin j (w ∘ ψ) (Set.Icc 0 1))
        (fun y ↦ ψ' y ^ j * wj (ψ y) + Rj y) (Set.Icc 0 1) := fun y hy ↦ hRj_eq y hy
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx), derivWithin_fun_add
        (f := fun y ↦ ψ' y ^ j * wj (ψ y)) (g := Rj) (hpow_diff.mul hcomp_d)
        (hRj_cd.differentiableOn (by exact_mod_cast (by omega : k + 1 - j ≠ 0)) x hx),
      derivWithin_fun_mul hpow_diff hcomp_d,
      show derivWithin (fun y ↦ wj (ψ y)) (Set.Icc 0 1) x =
        ψ' x * iteratedDerivWithin (j + 1) w (Set.Icc 0 1) (ψ x) by
        rw [iteratedDerivWithin_succ]; exact derivWithin.scomp x hwj_diff hψ_diff hm]
    dsimp only [R, ψ', wj]; rw [pow_succ']; ring

/-- Leading-term expansion for the `j`-th iterated derivative of `φ * (w ∘ ψ)` on `[0, 1]` when
`φ, ψ ∈ C^{k+1}[0, 1]`, `w ∈ C^k[0, 1]`, and `j ≤ k`:
`iteratedDerivWithin j (fun y ↦ φ y * w (ψ y)) [0, 1] x = φ(x) * (ψ'(x))^j * w^[j](ψ(x)) + R(x)`
with `R ∈ C^{k + 1 - j}[0, 1]`. -/
theorem iteratedDerivWithin_mul_leading {k j : ℕ} (hj : j ≤ k) {φ ψ w : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) φ (Set.Icc 0 1))
    (hψ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) ψ (Set.Icc 0 1))
    (hm : Set.MapsTo ψ (Set.Icc 0 1) (Set.Icc 0 1))
    (hw : ContDiffOn ℝ (k : ℕ) w (Set.Icc 0 1)) :
    ∃ R : ℝ → ℝ, ContDiffOn ℝ ((k + 1 - j : ℕ) : ℕ∞ω) R (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j (fun y ↦ φ y * w (ψ y)) (Set.Icc 0 1) x =
          φ x * derivWithin ψ (Set.Icc 0 1) x ^ j *
            iteratedDerivWithin j w (Set.Icc 0 1) (ψ x) + R x := by
  obtain ⟨Rcomp, hRcomp_cd, hRcomp_eq⟩ := iteratedDerivWithin_comp_leading hj hψ hm hw
  have hwψ_cd : ContDiffOn ℝ (k : ℕ) (w ∘ ψ) (Set.Icc 0 1) :=
    hw.comp (hψ.of_le (by exact_mod_cast Nat.le_succ k)) hm
  let tail : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range j,
    (j.choose (i + 1) : ℝ) * iteratedDerivWithin (i + 1) φ (Set.Icc 0 1) x *
      iteratedDerivWithin (j - (i + 1)) (w ∘ ψ) (Set.Icc 0 1) x
  have htail_cd : ContDiffOn ℝ ((k + 1 - j : ℕ) : ℕ∞ω) tail (Set.Icc 0 1) :=
    ContDiffOn.sum fun i hi ↦ have hij := Finset.mem_range.mp hi
      (contDiffOn_const.mul ((contDiffOn_iteratedDerivWithin (n := k + 1) (j := i + 1) hφ
        (by omega)).of_le (by exact_mod_cast (by omega : k + 1 - j ≤ k + 1 - (i + 1))))).mul
        ((contDiffOn_iteratedDerivWithin (n := k) (j := j - (i + 1)) hwψ_cd (by omega)).of_le
          (by exact_mod_cast (by omega : k + 1 - j ≤ k - (j - (i + 1)))))
  let R : ℝ → ℝ := fun x ↦ φ x * Rcomp x + tail x
  refine ⟨R, ((hφ.of_le (by exact_mod_cast (by omega : k + 1 - j ≤ k + 1))).mul
    hRcomp_cd).add htail_cd, fun x hx ↦ ?_⟩
  have hleib := iteratedDerivWithin_mul hx (uniqueDiffOn_Icc zero_lt_one)
    ((hφ.of_le (by exact_mod_cast hj.trans (Nat.le_succ k))) x hx)
    ((hwψ_cd.of_le (by exact_mod_cast hj)) x hx)
  change iteratedDerivWithin j (fun y ↦ φ y * w (ψ y)) (Set.Icc 0 1) x = _
  rw [show (fun y ↦ φ y * w (ψ y)) = φ * (w ∘ ψ) from rfl, hleib, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDerivWithin_zero,
    Nat.sub_zero, hRcomp_eq x hx]; dsimp only [R, tail]; ring

private lemma contDiffOn_exactSol_step (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hphi : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (extendIcc c.phi) (Set.Icc 0 1))
    (hphi1 : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (extendIcc c.phi2) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (extendIcc c.f) (Set.Icc 0 1))
    (huk : ContDiffOn ℝ (k : ℕ) (extendIcc (exactSol c hc)) (Set.Icc 0 1)) :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (extendIcc (exactSol c hc)) (Set.Icc 0 1) := by
  let u := exactSol c hc; let u_ext := extendIcc u
  let φ := extendIcc c.phi; let φ₁ := extendIcc c.phi1
  let φ₂ := extendIcc c.phi2; let f_ext := extendIcc c.f
  have hm₁ := mapsTo_extendIcc_phi1 c; have hm₂ := mapsTo_extendIcc_phi2 c
  obtain ⟨R₁, hR₁_cd, hR₁_eq⟩ := iteratedDerivWithin_mul_leading le_rfl hphi hphi1 hm₁ huk
  obtain ⟨R₂, hR₂_cd, hR₂_eq⟩ :=
    iteratedDerivWithin_mul_leading le_rfl (contDiffOn_const.sub hphi) hphi2 hm₂ huk
  let φ₁' := derivWithin φ₁ (Set.Icc 0 1); let φ₂' := derivWithin φ₂ (Set.Icc 0 1)
  let v := iteratedDerivWithin k u_ext (Set.Icc 0 1)
  let a₁ : ℝ → ℝ := fun x ↦ φ x * φ₁' x ^ k; let a₂ : ℝ → ℝ := fun x ↦ (1 - φ x) * φ₂' x ^ k
  let g : ℝ → ℝ := fun x ↦ R₁ x + R₂ x + iteratedDerivWithin k f_ext (Set.Icc 0 1) x
  have hk_1 : ((1 : ℕ) : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc 0 1) := hphi.of_le hk_1
  have hφ₁'_c1 : ContDiffOn ℝ 1 φ₁' (Set.Icc 0 1) := (hphi1.derivWithin (m := (k : ℕ))
    (uniqueDiffOn_Icc zero_lt_one) (by exact_mod_cast le_rfl)).of_le (by exact_mod_cast hk1)
  have hφ₂'_c1 : ContDiffOn ℝ 1 φ₂' (Set.Icc 0 1) := (hphi2.derivWithin (m := (k : ℕ))
    (uniqueDiffOn_Icc zero_lt_one) (by exact_mod_cast le_rfl)).of_le (by exact_mod_cast hk1)
  have hsum_half := lipNorm_phi1_add_phi2_lt_half c hc
  have hL₁_le : lipNorm c.phi1 ≤ 1 := by linarith [lipNorm_nonneg c.phi2]
  have hL₂_le : lipNorm c.phi2 ≤ 1 := by linarith [lipNorm_nonneg c.phi1]
  have hpow_bd : ∀ j : ℕ, 1 ≤ j → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |φ x * φ₁' x ^ j| + |(1 - φ x) * φ₂' x ^ j| ≤ lipNorm c.phi1 + lipNorm c.phi2 := by
    intro j hj1 x hx
    have hφ_x : |φ x| ≤ 1 := by
      dsimp only [φ]; rw [extendIcc_of_mem _ hx, abs_of_nonneg (c.phi_nonneg ⟨x, hx⟩)]
      exact c.phi_le_one ⟨x, hx⟩
    have h1φ_x : |1 - φ x| ≤ 1 := by
      dsimp only [φ]; rw [extendIcc_of_mem _ hx, abs_of_nonneg (sub_nonneg.mpr (c.phi_le_one _))]
      linarith [c.phi_nonneg ⟨x, hx⟩]
    have hp : ∀ (ψ : H1Icc), ContDiffOn ℝ 1 (extendIcc ψ) (Set.Icc 0 1) → lipNorm ψ ≤ 1 →
        |derivWithin (extendIcc ψ) (Set.Icc 0 1) x| ^ j ≤ lipNorm ψ := fun ψ hψ hψ1 ↦
      (pow_le_pow_left₀ (abs_nonneg _) (abs_derivWithin_le_lipNorm ψ hψ hx) j).trans
        ((pow_le_pow_of_le_one (lipNorm_nonneg _) hψ1 hj1).trans_eq (pow_one _))
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact (add_le_add (mul_le_mul hφ_x (hp c.phi1 (hphi1.of_le hk_1) hL₁_le)
      (pow_nonneg (abs_nonneg _) j) zero_le_one) (mul_le_mul h1φ_x (hp c.phi2 (hphi2.of_le hk_1)
      hL₂_le) (pow_nonneg (abs_nonneg _) j) zero_le_one)).trans_eq (by ring)
  have hρ_lt : lipNorm c.phi1 + lipNorm c.phi2 < 1 := by linarith
  have hρ'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |a₁ x * φ₁' x| + |a₂ x * φ₂' x| ≤ lipNorm c.phi1 + lipNorm c.phi2 := fun x hx ↦ by
    rw [show a₁ x * φ₁' x = φ x * φ₁' x ^ (k + 1) by dsimp only [a₁]; rw [pow_succ']; ring,
      show a₂ x * φ₂' x = (1 - φ x) * φ₂' x ^ (k + 1) by dsimp only [a₂]; rw [pow_succ']; ring]
    exact hpow_bd (k + 1) (by omega) x hx
  have hv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = a₁ x * v (φ₁ x) + a₂ x * v (φ₂ x) + g x := by
    intro x hx
    have hu_eq : Set.EqOn u_ext (fun y ↦ φ y * u_ext (φ₁ y) + (1 - φ y) * u_ext (φ₂ y) +
        f_ext y) (Set.Icc 0 1) := fun y hy ↦ by
      have hspec : u_ext y = extendIcc (opT c u + c.f) y := by
        dsimp only [u_ext, u]; rw [extendIcc_of_mem _ hy, extendIcc_of_mem _ hy]
        exact congrArg (fun w : H01Icc ↦ w ⟨y, hy⟩) (exactSol_spec c hc)
      exact hspec.trans (extendIcc_opT_add_eqOn c u hy)
    have h1_cd : ContDiffWithinAt ℝ k (fun y ↦ φ y * u_ext (φ₁ y)) (Set.Icc 0 1) x :=
      ((hphi.of_le (by exact_mod_cast Nat.le_succ k)).mul
        (huk.comp (hphi1.of_le (by exact_mod_cast Nat.le_succ k)) hm₁)) x hx
    have h2_cd : ContDiffWithinAt ℝ k (fun y ↦ (1 - φ y) * u_ext (φ₂ y)) (Set.Icc 0 1) x :=
      (((contDiffOn_const.sub hphi).of_le (by exact_mod_cast Nat.le_succ k)).mul
        (huk.comp (hphi2.of_le (by exact_mod_cast Nat.le_succ k)) hm₂)) x hx
    have hsplit := iteratedDerivWithin_add hx (uniqueDiffOn_Icc zero_lt_one)
      (h1_cd.add h2_cd) ((hf.of_le (by exact_mod_cast Nat.le_succ k)) x hx)
    have hsplit1 := iteratedDerivWithin_add hx (uniqueDiffOn_Icc zero_lt_one) h1_cd h2_cd
    have hud_pt := iteratedDerivWithin_congr (n := k) hu_eq hx
    dsimp only [v]; change iteratedDerivWithin k u_ext (Set.Icc 0 1) x = _ at hud_pt
    rw [hud_pt]; change iteratedDerivWithin k ((fun x ↦ φ x * u_ext (φ₁ x) +
      (1 - φ x) * u_ext (φ₂ x)) + f_ext) (Set.Icc 0 1) x = _
    rw [hsplit]; change iteratedDerivWithin k ((fun y ↦ φ y * u_ext (φ₁ y)) +
      fun y ↦ (1 - φ y) * u_ext (φ₂ y)) (Set.Icc 0 1) x +
      iteratedDerivWithin k f_ext (Set.Icc 0 1) x = _
    rw [hsplit1, hR₁_eq x hx, hR₂_eq x hx]; dsimp only [a₁, a₂, g, φ₁', φ₂']; ring
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Icc 0 1) :=
    ((show ContDiffOn ℝ 1 R₁ (Set.Icc 0 1) by
        simpa only [Nat.add_sub_cancel_left, Nat.cast_one] using hR₁_cd).add
      (show ContDiffOn ℝ 1 R₂ (Set.Icc 0 1) by
        simpa only [Nat.add_sub_cancel_left, Nat.cast_one] using hR₂_cd)).add
      (show ContDiffOn ℝ 1 (iteratedDerivWithin k f_ext (Set.Icc 0 1)) (Set.Icc 0 1) by
        simpa only [Nat.add_sub_cancel_left, Nat.cast_one] using
          contDiffOn_iteratedDerivWithin hf (Nat.le_succ k))
  exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
    (uniqueDiffOn_Icc zero_lt_one)).mpr ⟨huk, contDiffOn_one_of_linear_fixedPoint
    (hφ_c1.mul (hφ₁'_c1.pow k)) ((contDiffOn_const.sub hφ_c1).mul (hφ₂'_c1.pow k))
    (hphi1.of_le hk_1) (hphi2.of_le hk_1) hg_c1 hm₁ hm₂ ⟨_, hρ_lt, hpow_bd k hk1⟩
    ⟨_, hρ_lt, hρ'_bd⟩ (huk.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))
    hv_eq⟩

/-- Higher-order `C^m[0, 1]` regularity: if `1 ≤ m`, `contractConst c < 1`, and
`c.phi, c.phi1, c.phi2, c.f` all belong to `C^m[0, 1]`, then `exactSol c hc` belongs to
`C^m[0, 1]`. -/
theorem contDiffOn_exactSol_of_contDiffOn (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hphi : ContDiffOn ℝ m (extendIcc c.phi) (Set.Icc 0 1))
    (hphi1 : ContDiffOn ℝ m (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ m (extendIcc c.phi2) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ m (extendIcc c.f) (Set.Icc 0 1)) :
    ContDiffOn ℝ m (extendIcc (exactSol c hc)) (Set.Icc 0 1) := by
  have h1 := contDiffOn_one_exactSol c hc (hphi.of_le (by exact_mod_cast hm))
    (hphi1.of_le (by exact_mod_cast hm)) (hphi2.of_le (by exact_mod_cast hm))
    (hf.of_le (by exact_mod_cast hm))
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ContDiffOn ℝ (k : ℕ) (extendIcc (exactSol c hc)) (Set.Icc 0 1) := fun k hk1 hkm ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq | _
      · have hk0 : k = 0 := by omega
        subst hk0; exact h1
      · have hkm_succ : ((k + 1 : ℕ) : ℕ∞ω) ≤ m := by exact_mod_cast hkm
        exact contDiffOn_exactSol_step c hc (by omega) (hphi.of_le hkm_succ)
          (hphi1.of_le hkm_succ) (hphi2.of_le hkm_succ) (hf.of_le hkm_succ)
          (ih (by omega) (Nat.le_of_lt hkm))
  exact hstep m hm le_rfl

/-- Higher-order regularity with `C^{m+1}[0, 1]` weight and forcing: if `1 ≤ m`,
`contractConst c < 1`, `φ₁, φ₂ ∈ C^m[0, 1]`, and `φ, f ∈ C^{m+1}[0, 1]`, then
`exactSol c hc ∈ C^m[0, 1]`. -/
theorem contDiffOn_exactSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hphi1 : ContDiffOn ℝ m (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ m (extendIcc c.phi2) (Set.Icc 0 1))
    (hphi : ContDiffOn ℝ (m + 1) (extendIcc c.phi) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ (m + 1) (extendIcc c.f) (Set.Icc 0 1)) :
    ContDiffOn ℝ m (extendIcc (exactSol c hc)) (Set.Icc 0 1) :=
  contDiffOn_exactSol_of_contDiffOn c hc hm (hphi.of_le (by exact_mod_cast Nat.le_succ m))
    hphi1 hphi2 (hf.of_le (by exact_mod_cast Nat.le_succ m))

/-- Regularity for general Dirichlet boundary data `u(0) = u₀, u(1) = u₁`: if `1 ≤ m`,
`contractConst c < 1`, and `c.phi, c.phi1, c.phi2, c.f ∈ C^m[0, 1]`, then any solution
`u ∈ H^1[0, 1]` of `u = T u + f` with `u(0) = u₀, u(1) = u₁` satisfies
`ContDiffOn ℝ m (extendIcc u) (Set.Icc 0 1)`. -/
theorem contDiffOn_boundarySol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hphi : ContDiffOn ℝ m (extendIcc c.phi) (Set.Icc 0 1))
    (hphi1 : ContDiffOn ℝ m (extendIcc c.phi1) (Set.Icc 0 1))
    (hphi2 : ContDiffOn ℝ m (extendIcc c.phi2) (Set.Icc 0 1))
    (hf : ContDiffOn ℝ m (extendIcc c.f) (Set.Icc 0 1))
    {u0 u1 : ℝ} {u : H1Icc}
    (hu0 : u pt0 = u0) (hu1 : u pt1 = u1) (hu : ∀ x, u x = opTMap c u x + c.f x) :
    ContDiffOn ℝ m (extendIcc u) (Set.Icc 0 1) := by
  have hc' : contractConst (boundaryShiftCoeffs c u0 u1) < 1 := by
    simpa only [contractConst_boundaryShiftCoeffs] using hc
  obtain ⟨v, huv, hv⟩ := (boundaryShift_sol_iff c u0 u1 u).mp ⟨hu0, hu1, hu⟩
  let lin : ℝ → ℝ := fun x ↦ (1 - x) * u0 + x * u1
  have hlin_cd : ContDiffOn ℝ m lin (Set.Icc 0 1) := by fun_prop
  have hf'_eq : Set.EqOn (extendIcc (boundaryShiftForcing c u0 u1))
      (fun x ↦ extendIcc c.f x + (extendIcc c.phi x * lin (extendIcc c.phi1 x) +
        (1 - extendIcc c.phi x) * lin (extendIcc c.phi2 x) - lin x))
      (Set.Icc 0 1) := fun x hx ↦ by
    dsimp only; rw [extendIcc_of_mem _ hx, extendIcc_of_mem _ hx, extendIcc_of_mem _ hx,
      extendIcc_of_mem _ hx, extendIcc_of_mem _ hx]
    change boundaryShiftForcing c u0 u1 ⟨x, hx⟩ = _
    rw [boundaryShiftForcing_apply, opTMap_def]
    simp only [lin, linearBoundaryH1_apply, AdmissibleCoeffs.coe_phi1Val,
      AdmissibleCoeffs.coe_phi2Val]
  have hf'_cd := (hf.add (((hphi.mul (hlin_cd.comp hphi1 (mapsTo_extendIcc_phi1 c))).add
    ((contDiffOn_const.sub hphi).mul (hlin_cd.comp hphi2 (mapsTo_extendIcc_phi2 c)))).sub
    hlin_cd)).congr hf'_eq
  have hv_cd : ContDiffOn ℝ m (extendIcc v) (Set.Icc 0 1) := by
    rw [exactSol_unique (boundaryShiftCoeffs c u0 u1) hc' hv]
    exact contDiffOn_exactSol_of_contDiffOn (boundaryShiftCoeffs c u0 u1) hc' hm
      hphi hphi1 hphi2 hf'_cd
  refine ContDiffOn.congr (hv_cd.add hlin_cd) fun x hx ↦ ?_
  rw [extendIcc_of_mem _ hx, extendIcc_of_mem _ hx]; change u ⟨x, hx⟩ = v ⟨x, hx⟩ + lin x
  rw [huv, H1Icc.add_apply, H01Icc.toH1_apply, linearBoundaryH1_apply]

/-! ### Counterexample to the uniform difference-quotient Lipschitz bound (line 207) -/

/-- Counterexample delay function `φ₁(x) = 1 - (1 / 10)(1 - x)√(1 - x)` on `[0, 1]`. -/
noncomputable def regProofCounterPhi1Fun (x : ℝ) : ℝ :=
  1 - (1 / 10 : ℝ) * (1 - x) * Real.sqrt (1 - x)

/-- Definitional formula for `regProofCounterPhi1Fun`. -/
theorem regProofCounterPhi1Fun_def (x : ℝ) :
    regProofCounterPhi1Fun x = 1 - (1 / 10 : ℝ) * (1 - x) * Real.sqrt (1 - x) := rfl

private lemma hasDerivWithinAt_regProofCounterPhi1Fun {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt regProofCounterPhi1Fun ((3 / 20 : ℝ) * Real.sqrt (1 - x)) (Set.Icc 0 1) x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt
  · rw [sub_self, Real.sqrt_zero, mul_zero, hasDerivWithinAt_iff_tendsto_slope]
    have hc : Continuous (fun y : ℝ ↦ (1 / 10 : ℝ) * Real.sqrt (1 - y)) := by fun_prop
    refine ((by simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun y : ℝ ↦ (1 / 10 : ℝ) * Real.sqrt (1 - y))
        (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 0))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, regProofCounterPhi1Fun_def, regProofCounterPhi1Fun_def, sub_self,
      mul_zero, zero_mul, sub_zero, show 1 - (1 / 10 : ℝ) * (1 - y) * Real.sqrt (1 - y) - 1 =
      (y - 1) * ((1 / 10 : ℝ) * Real.sqrt (1 - y)) by ring,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hy.2)]
  · have hpos : 0 < 1 - x := sub_pos.mpr hxlt
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have hmul := hsub.mul (hsub.sqrt hpos.ne')
    have hder_eq : -(1 / 10 : ℝ) *
        ((-1) * Real.sqrt (1 - x) + (1 - x) * (-1 / (2 * Real.sqrt (1 - x)))) =
        (3 / 20 : ℝ) * Real.sqrt (1 - x) := by
      have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; rw [hsq]; ring
    rw [← hder_eq]
    rw [show regProofCounterPhi1Fun = fun t ↦ 1 - (1 / 10 : ℝ) * ((1 - t) * Real.sqrt (1 - t)) by
      ext t; rw [regProofCounterPhi1Fun_def]; ring]
    exact (by simpa using (hmul.const_mul (1 / 10 : ℝ)).const_sub 1 :
      HasDerivAt _ _ x).hasDerivWithinAt

/-- `regProofCounterPhi1Fun` is `C^1[0, 1]`. -/
theorem contDiffOn_regProofCounterPhi1Fun :
    ContDiffOn ℝ 1 regProofCounterPhi1Fun (Set.Icc 0 1) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_regProofCounterPhi1Fun hx).differentiableWithinAt,
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦
      (hasDerivWithinAt_regProofCounterPhi1Fun hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩

/-- Range inclusion `regProofCounterPhi1Fun x ∈ [0, 1]` for `x ∈ [0, 1]`. -/
theorem regProofCounterPhi1Fun_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    regProofCounterPhi1Fun x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [regProofCounterPhi1Fun_def]
  have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h1x1 : 1 - x ≤ 1 := by linarith [hx.1]
  have hsq0 : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (1 - x) ≤ 1 := (Real.sqrt_le_sqrt h1x1).trans_eq Real.sqrt_one
  have hprod1 : (1 - x) * Real.sqrt (1 - x) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul h1x1 hsq1 hsq0 zero_le_one
  exact ⟨by nlinarith, by nlinarith [mul_nonneg h1x0 hsq0]⟩

/-- Explicit admissible coefficient quadruple with `C^2` weight and forcing and `C^1` delays
whose exact solution has unbounded difference-quotient Lipschitz seminorm:
`φ(x) = x`, `φ₁(x) = 1 - (1 / 10)(1 - x)√(1 - x)`, `φ₂(x) = 0`, and `f(x) = x(1 - x)`. -/
noncomputable def regProofCounterCoeffs : AdmissibleCoeffs where
  phi := H1Icc.ofContDiffOn id contDiffOn_id
  phi1 := H1Icc.ofContDiffOn regProofCounterPhi1Fun contDiffOn_regProofCounterPhi1Fun
  phi2 := 0
  f := H01Icc.ofContDiffOn (fun x ↦ x * (1 - x)) (by fun_prop) (by norm_num) (by norm_num)
  phi_zero := rfl
  phi_one := rfl
  phi_nonneg := fun x ↦ x.2.1
  phi_le_one := fun x ↦ x.2.2
  phi1_one := by simp [regProofCounterPhi1Fun_def]
  phi1_nonneg := fun x ↦ (regProofCounterPhi1Fun_mem_Icc x.2).1
  phi1_le_one := fun x ↦ (regProofCounterPhi1Fun_mem_Icc x.2).2
  phi2_zero := rfl
  phi2_nonneg := fun _ ↦ le_rfl
  phi2_le_one := fun _ ↦ zero_le_one

/-- Smoothness `φ ∈ C^2[0, 1]` for `regProofCounterCoeffs`. -/
theorem contDiffOn_regProofCounterCoeffs_phi :
    ContDiffOn ℝ 2 (extendIcc regProofCounterCoeffs.phi) (Set.Icc 0 1) :=
  contDiffOn_id.congr (H1Icc.extendIcc_ofContDiffOn_eqOn id contDiffOn_id)

/-- Smoothness `φ₁ ∈ C^1[0, 1]` for `regProofCounterCoeffs`. -/
theorem contDiffOn_regProofCounterCoeffs_phi1 :
    ContDiffOn ℝ 1 (extendIcc regProofCounterCoeffs.phi1) (Set.Icc 0 1) :=
  contDiffOn_regProofCounterPhi1Fun.congr
    (H1Icc.extendIcc_ofContDiffOn_eqOn regProofCounterPhi1Fun contDiffOn_regProofCounterPhi1Fun)

/-- Smoothness `φ₂ ∈ C^1[0, 1]` for `regProofCounterCoeffs`. -/
theorem contDiffOn_regProofCounterCoeffs_phi2 :
    ContDiffOn ℝ 1 (extendIcc regProofCounterCoeffs.phi2) (Set.Icc 0 1) :=
  contDiffOn_const.congr fun _ hx ↦ extendIcc_of_mem _ hx

/-- Smoothness `f ∈ C^2[0, 1]` for `regProofCounterCoeffs`. -/
theorem contDiffOn_regProofCounterCoeffs_f :
    ContDiffOn ℝ 2 (extendIcc regProofCounterCoeffs.f) (Set.Icc 0 1) :=
  (by fun_prop : ContDiffOn ℝ 2 (fun x : ℝ ↦ x * (1 - x)) (Set.Icc 0 1)).congr
    (H01Icc.extendIcc_ofContDiffOn_eqOn (fun x ↦ x * (1 - x)) (by fun_prop)
      (by norm_num) (by norm_num))

/-- Contraction bound `contractConst regProofCounterCoeffs ≤ 3 / 10`. -/
theorem regProofCounterCoeffs_contractConst_le :
    contractConst regProofCounterCoeffs ≤ 3 / 10 := by
  have hphi_lip : lipNorm regProofCounterCoeffs.phi ≤ 1 := by
    refine lipNorm_le_of_contDiffOn _
      (contDiffOn_regProofCounterCoeffs_phi.of_le (by norm_num)) fun x hx ↦ ?_
    have heq := H1Icc.extendIcc_ofContDiffOn_eqOn id contDiffOn_id
    change Set.EqOn (extendIcc regProofCounterCoeffs.phi) id (Set.Icc 0 1) at heq
    rw [derivWithin_congr heq (heq hx),
      derivWithin_id x (Set.Icc 0 1) (uniqueDiffOn_Icc zero_lt_one x hx), abs_one]
  have hphi1_lip : lipNorm regProofCounterCoeffs.phi1 ≤ 3 / 20 := by
    refine lipNorm_le_of_contDiffOn _ contDiffOn_regProofCounterCoeffs_phi1 fun x hx ↦ ?_
    have heq : Set.EqOn (extendIcc regProofCounterCoeffs.phi1) regProofCounterPhi1Fun
        (Set.Icc 0 1) :=
      H1Icc.extendIcc_ofContDiffOn_eqOn regProofCounterPhi1Fun contDiffOn_regProofCounterPhi1Fun
    rw [derivWithin_congr heq (heq hx),
      (hasDerivWithinAt_regProofCounterPhi1Fun hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
      abs_of_nonneg (by positivity)]
    have hsq1 : Real.sqrt (1 - x) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [hx.1])).trans_eq Real.sqrt_one
    nlinarith
  rw [contractConst_def, show lipNorm regProofCounterCoeffs.phi2 = 0 from lipNorm_zero, add_zero]
  nlinarith [lipNorm_nonneg regProofCounterCoeffs.phi, lipNorm_nonneg regProofCounterCoeffs.phi1]

/-- Strict contraction `contractConst regProofCounterCoeffs < 1`. -/
theorem regProofCounterCoeffs_contractConst_lt_one :
    contractConst regProofCounterCoeffs < 1 :=
  regProofCounterCoeffs_contractConst_le.trans_lt (by norm_num)

private lemma contDiffOn_one_regProofCounterSol :
    ContDiffOn ℝ 1 (extendIcc (exactSol regProofCounterCoeffs
      regProofCounterCoeffs_contractConst_lt_one)) (Set.Icc 0 1) :=
  contDiffOn_one_exactSol regProofCounterCoeffs regProofCounterCoeffs_contractConst_lt_one
    (contDiffOn_regProofCounterCoeffs_phi.of_le (by norm_num))
    contDiffOn_regProofCounterCoeffs_phi1 contDiffOn_regProofCounterCoeffs_phi2
    (contDiffOn_regProofCounterCoeffs_f.of_le (by norm_num))

/-- Forward difference quotient `D_h u(x) := (u(x + h) - u(x)) / h`. -/
noncomputable def diffQuot (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := (u (x + h) - u x) / h

/-- Definitional formula for `diffQuot`. -/
theorem diffQuot_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    diffQuot h u x = (u (x + h) - u x) / h := rfl

private lemma derivWithin_regProofCounterSol :
    let u_ext := extendIcc (exactSol regProofCounterCoeffs
      regProofCounterCoeffs_contractConst_lt_one)
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin u_ext (Set.Icc 0 1) x =
        u_ext (regProofCounterPhi1Fun x) +
          x * ((3 / 20 : ℝ) * Real.sqrt (1 - x)) *
            derivWithin u_ext (Set.Icc 0 1) (regProofCounterPhi1Fun x) + (1 - 2 * x) := by
  intro u_ext x hx
  let c := regProofCounterCoeffs; let hc := regProofCounterCoeffs_contractConst_lt_one
  let u := exactSol c hc
  have heq_u : Set.EqOn u_ext
      (fun y ↦ y * u_ext (regProofCounterPhi1Fun y) + y * (1 - y)) (Set.Icc 0 1) := fun y hy ↦ by
    have hspec := congrArg (fun w : H01Icc ↦ w ⟨y, hy⟩) (exactSol_spec c hc)
    rw [H01Icc.add_apply, opT_apply, show u (c.phi2Val ⟨y, hy⟩) = 0 by
      rw [show c.phi2Val ⟨y, hy⟩ = pt0 from by ext; rfl, u.apply_pt0],
      show c.phi ⟨y, hy⟩ = y from rfl, show c.f ⟨y, hy⟩ = y * (1 - y) from rfl,
      show c.phi1Val ⟨y, hy⟩ =
        ⟨regProofCounterPhi1Fun y, regProofCounterPhi1Fun_mem_Icc hy⟩ from rfl,
      mul_zero, add_zero] at hspec
    dsimp only [u_ext]
    rw [extendIcc_of_mem _ hy, extendIcc_of_mem _ (regProofCounterPhi1Fun_mem_Icc hy)]
    exact hspec
  have hud := uniqueDiffOn_Icc zero_lt_one x hx
  have hφ₁_d := contDiffOn_regProofCounterPhi1Fun.differentiableOn one_ne_zero x hx
  have hu_d := contDiffOn_one_regProofCounterSol.differentiableOn one_ne_zero
    (regProofCounterPhi1Fun x) (regProofCounterPhi1Fun_mem_Icc hx)
  have hcomp_d : DifferentiableWithinAt ℝ (fun y ↦ u_ext (regProofCounterPhi1Fun y))
      (Set.Icc 0 1) x := hu_d.comp x hφ₁_d (fun _ hy ↦ regProofCounterPhi1Fun_mem_Icc hy)
  have hid_d : DifferentiableWithinAt ℝ (fun y : ℝ ↦ y) (Set.Icc 0 1) x := differentiableWithinAt_id
  have h1sub_d : DifferentiableWithinAt ℝ (fun y : ℝ ↦ 1 - y) (Set.Icc 0 1) x := by fun_prop
  have hquad_d : DifferentiableWithinAt ℝ (fun y : ℝ ↦ y * (1 - y)) (Set.Icc 0 1) x :=
    hid_d.mul h1sub_d
  have hprod_d : DifferentiableWithinAt ℝ (fun y ↦ y * u_ext (regProofCounterPhi1Fun y))
      (Set.Icc 0 1) x := hid_d.mul hcomp_d
  have hid_deriv : derivWithin (fun y : ℝ ↦ y) (Set.Icc 0 1) x = 1 :=
    (hasDerivWithinAt_id x (Set.Icc 0 1)).derivWithin hud
  change derivWithin u_ext (Set.Icc 0 1) x = _
  rw [derivWithin_congr heq_u (heq_u hx), derivWithin_fun_add hprod_d hquad_d,
    derivWithin_fun_mul hid_d hcomp_d, derivWithin_fun_mul hid_d h1sub_d, hid_deriv,
    derivWithin_fun_sub (differentiableWithinAt_const (1 : ℝ)) hid_d,
    congrFun (derivWithin_fun_const (s := Set.Icc 0 1) (c := (1 : ℝ))) x,
    Pi.zero_apply, hid_deriv, one_mul,
    show derivWithin (fun y ↦ u_ext (regProofCounterPhi1Fun y)) (Set.Icc 0 1) x =
      ((3 / 20 : ℝ) * Real.sqrt (1 - x)) * derivWithin u_ext (Set.Icc 0 1)
        (regProofCounterPhi1Fun x) by
      rw [← (hasDerivWithinAt_regProofCounterPhi1Fun hx).derivWithin hud]
      exact derivWithin.scomp x hu_d hφ₁_d (fun _ hy ↦ regProofCounterPhi1Fun_mem_Icc hy)]; ring

/-- The derivative `u'` of the exact solution for `regProofCounterCoeffs` is not Lipschitz
continuous on `[0, 1]`. -/
theorem not_lipschitz_derivWithin_regProofCounterCoeffs :
    ¬ ∃ K : ℝ≥0,
      LipschitzOnWith K
        (derivWithin (extendIcc (exactSol regProofCounterCoeffs
          regProofCounterCoeffs_contractConst_lt_one)) (Set.Icc 0 1))
        (Set.Icc 0 1) := by
  let u := exactSol regProofCounterCoeffs regProofCounterCoeffs_contractConst_lt_one
  let u_ext := extendIcc u; let u' := derivWithin u_ext (Set.Icc 0 1)
  have hu'_one : u' 1 = -1 := by
    have h := derivWithin_regProofCounterSol 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hu_one : u_ext 1 = 0 := by
      dsimp only [u_ext]; rw [extendIcc_of_mem _ (Set.right_mem_Icc.mpr zero_le_one)]
      exact u.apply_pt1
    change u' 1 = u_ext (regProofCounterPhi1Fun 1) + 1 * ((3 / 20 : ℝ) * Real.sqrt (1 - 1)) *
      u' (regProofCounterPhi1Fun 1) + (1 - 2 * 1) at h
    rw [show regProofCounterPhi1Fun 1 = 1 by simp [regProofCounterPhi1Fun_def], hu_one, sub_self,
      Real.sqrt_zero] at h; linarith
  have hu'_cont : ContinuousWithinAt u' (Set.Icc 0 1) 1 :=
    (contDiffOn_one_regProofCounterSol.continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl) 1 (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨η, hη_pos, hη⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hu'_cont.eventually (by rw [hu'_one]; exact Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)))
  rintro ⟨K, hK⟩
  let L := ‖u‖; have hL : 0 ≤ L := norm_nonneg u
  let s := min (1 / 4) (min (η / 2) (min (1 / (80 * (L / 10 + 2) + 1)) (1 / (40 * (K : ℝ) + 1))))
  have hs_pos : 0 < s := by
    have h1 : 0 < 80 * (L / 10 + 2) + 1 := by linarith
    have h2 : 0 < 40 * (K : ℝ) + 1 := by positivity
    positivity
  have hs_le_quarter : s ≤ 1 / 4 := min_le_left _ _
  let x := 1 - s ^ 2
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hsqrt : Real.sqrt (1 - x) = s := by
    rw [show 1 - x = s ^ 2 by ring, Real.sqrt_sq hs_pos.le]
  have hφ₁_x : regProofCounterPhi1Fun x = 1 - (1 / 10 : ℝ) * s ^ 3 := by
    rw [regProofCounterPhi1Fun_def, hsqrt]; simp only [x]; ring
  have hu'_φ₁ : u' (regProofCounterPhi1Fun x) ≤ -1 / 2 := by
    refine (hη ⟨?_, regProofCounterPhi1Fun_mem_Icc hx_mem⟩).le
    rw [Metric.mem_ball, Real.dist_eq, hφ₁_x, abs_of_nonpos (by nlinarith [pow_pos hs_pos 3])]
    have hs_lt_eta : s < η := by
      linarith [(show s ≤ η / 2 from (min_le_right _ _).trans (min_le_left _ _))]
    have hs_pow : s ^ 3 ≤ s := by
      have hsq1 : s ^ 2 ≤ 1 := by nlinarith
      exact ((mul_le_mul_of_nonneg_left hsq1 hs_pos.le).trans_eq (mul_one s)).trans_eq' (by ring)
    nlinarith
  have hux_bd : u_ext (regProofCounterPhi1Fun x) ≤ (L / 10) * s ^ 2 := by
    have h0 : extendIcc u 1 = 0 := by
      rw [extendIcc_of_mem _ (Set.right_mem_Icc.mpr zero_le_one)]; exact u.apply_pt1
    have hle := abs_sub_le_lipNorm_mul_dist u.lip
      ⟨regProofCounterPhi1Fun x, regProofCounterPhi1Fun_mem_Icc hx_mem⟩ pt1
    rw [← extendIcc_coe u, ← extendIcc_coe u, coe_pt1, h0, sub_zero, Subtype.dist_eq,
      Real.dist_eq, coe_pt1, ← H01Icc.norm_def] at hle
    dsimp only at hle
    rw [show |regProofCounterPhi1Fun x - 1| = 1 / 10 * s ^ 3 by
      rw [hφ₁_x, show (1 - (1 / 10 : ℝ) * s ^ 3) - 1 = -(1 / 10 * s ^ 3) by ring, abs_neg,
        abs_of_nonneg (by positivity)]] at hle
    dsimp only [u_ext, L]
    exact ((le_abs_self _).trans hle).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by nlinarith : s ^ 3 ≤ s ^ 2) (by norm_num))
      (norm_nonneg u)).trans_eq (by ring)
  have hdiff_eq : u' x - u' 1 = u_ext (regProofCounterPhi1Fun x) +
      x * ((3 / 20 : ℝ) * s) * u' (regProofCounterPhi1Fun x) + 2 * s ^ 2 := by
    rw [show u' x = _ from derivWithin_regProofCounterSol x hx_mem, hsqrt, hu'_one]
    simp only [x]; ring
  have hmid_bd : x * ((3 / 20 : ℝ) * s) * u' (regProofCounterPhi1Fun x) ≤ -(3 / 80) * s := by
    nlinarith [show x * ((3 / 20 : ℝ) * s) ≥ (1 / 2) * ((3 / 20 : ℝ) * s) by nlinarith]
  have hquad_bd : (L / 10 + 2) * s ≤ 1 / 80 := by
    have hmul : (80 * (L / 10 + 2) + 1) * s ≤ 1 := (le_div_iff₀' (by linarith)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith
  have hux_sub_lt : u' x - u' 1 ≤ -(1 / 40) * s := by
    calc u' x - u' 1 ≤ (L / 10) * s ^ 2 + (-(3 / 80) * s) + 2 * s ^ 2 := by linarith
      _ = s * ((L / 10 + 2) * s - 3 / 80) := by ring
      _ ≤ s * (1 / 80 - 3 / 80) := by gcongr
      _ = -(1 / 40) * s := by ring
  have hK_lt : (K : ℝ) * s < 1 / 40 := by
    have hmul : (40 * (K : ℝ) + 1) * s ≤ 1 := (le_div_iff₀' (by positivity)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  have hlip := hK.dist_le_mul x hx_mem 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [Real.dist_eq, Real.dist_eq, show x - 1 = -s ^ 2 by simp only [x]; ring,
    abs_neg, abs_of_pos (sq_pos_of_pos hs_pos)] at hlip
  have habs_ge : (1 / 40) * s ≤ |u' x - u' 1| := by rw [abs_of_nonpos (by linarith)]; linarith
  nlinarith [show (K : ℝ) * s ^ 2 < (1 / 40) * s by nlinarith]

/-- The forward difference quotients `D_h u` of the exact solution for `regProofCounterCoeffs` do
not have uniformly bounded Lipschitz seminorm as `h → 0⁺`. -/
theorem not_bdd_diffQuot_lipNorm_regProofCounterCoeffs :
    ∀ C : ℝ,
      ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∃ x ∈ Set.Icc (0 : ℝ) (1 - h),
        ∃ y ∈ Set.Icc (0 : ℝ) (1 - h),
          x ≠ y ∧
            |diffQuot h (extendIcc (exactSol regProofCounterCoeffs
              regProofCounterCoeffs_contractConst_lt_one)) x -
              diffQuot h (extendIcc (exactSol regProofCounterCoeffs
              regProofCounterCoeffs_contractConst_lt_one)) y| / |x - y| > C := by
  by_contra! hbound
  obtain ⟨C, hC⟩ := hbound
  let u_ext := extendIcc (exactSol regProofCounterCoeffs regProofCounterCoeffs_contractConst_lt_one)
  let u' := derivWithin u_ext (Set.Icc 0 1)
  have htend_dq : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun h ↦ diffQuot h u_ext z) (𝓝[>] 0) (𝓝 (u' z)) := fun z hz ↦ by
    have hmap : Filter.Tendsto (fun h : ℝ ↦ z + h) (𝓝[>] 0) (𝓝[Set.Icc (0 : ℝ) 1 \ {z}] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(by
        have hc : Continuous (fun h : ℝ ↦ z + h) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.2)] with h hh
      refine ⟨⟨by linarith [hz.1, hh.1], by linarith [hh.2]⟩, ?_⟩
      intro heq; rw [Set.mem_singleton_iff] at heq; linarith [hh.1]
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_of_contDiffOn_one contDiffOn_one_regProofCounterSol
        (Set.Ico_subset_Icc_self hz))).comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _; dsimp only [u_ext]
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, diffQuot_def]
  let C' := max C 0
  have hIco_lip : LipschitzOnWith C'.toNNReal u' (Set.Ico 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C' (le_max_right C 0)]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · let δ : ℝ := min (1 / 2) (min (1 - x) (1 - y))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (sub_pos.mpr hx.2) (sub_pos.mpr hy.2))
      have hle_C : |u' x - u' y| / |x - y| ≤ C := by
        refine le_of_tendsto ((((htend_dq x hx).sub (htend_dq y hy)).abs).div_const |x - y|) ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        have hδ2 : δ ≤ 1 - x := (min_le_right _ _).trans (min_le_left _ _)
        have hδ3 : δ ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
        exact hC h ⟨hh.1, hh.2.trans_le hδ1⟩ x ⟨hx.1, by linarith [hh.2, hδ2]⟩
          y ⟨hy.1, by linarith [hh.2, hδ3]⟩ hxy
      rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))] at hle_C
      exact hle_C.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
  have hIcc_lip : LipschitzOnWith C'.toNNReal u' (Set.Icc 0 1) := by
    have hu'_cont : ContinuousOn u' (closure (Set.Ico (0 : ℝ) 1)) := by
      rw [closure_Ico zero_ne_one]
      exact contDiffOn_one_regProofCounterSol.continuousOn_derivWithin
        (uniqueDiffOn_Icc zero_lt_one) le_rfl
    simpa only [closure_Ico zero_ne_one] using hIco_lip.closure hu'_cont
  exact not_lipschitz_derivWithin_regProofCounterCoeffs ⟨C'.toNNReal, hIcc_lip⟩

end Papers.arxiv_2411_01862
