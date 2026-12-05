module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Papers.arxiv_2411_19499.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Surfaces of Revolution in Lorentz–Minkowski 3-Space

Formalization of the surfaces of revolution results (Section 1) of Seher Kaya and Rafael López,
*On intrinsic rotational surfaces in the Lorentz-Minkowski space* (`arXiv:2411.19499v1`).

## Main declarations

- `revTimelikeAxis`, `isNonDegenerateAt_revTimelikeAxis_iff`,
  `revTimelikeAxis_intrinsicRotational` (timelike `x₃`-axis).
- `revSpacelikeAxisCosh`, `isNonDegenerateAt_revSpacelikeAxisCosh_iff`,
  `revSpacelikeAxisCosh_intrinsicRotational` (spacelike `x₁`-axis, hyperbolic subcase 1).
- `revSpacelikeAxisSinh`, `isNonDegenerateAt_revSpacelikeAxisSinh_iff`,
  `revSpacelikeAxisSinh_intrinsicRotational` (spacelike `x₁`-axis, hyperbolic subcase 2).
- `revLightlikeAxis`, `isNonDegenerateAt_revLightlikeAxis_iff`,
  `revLightlikeAxis_intrinsicRotational` (lightlike `(1, 0, 1)`-axis).

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 1 (surfaces of revolution).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 3. Surfaces of Revolution (Proposition 1.2) -/

section SurfacesOfRevolution

private lemma constant_nonzero_sign_on_openInterval {I : Set ℝ} (hI : IsOpenInterval I)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I) (hg_ne : ∀ r ∈ I, g r ≠ 0) :
    ∃ δ : ℝ, δ ^ 2 = 1 ∧ ∀ r ∈ I, 0 < δ * g r := by
  obtain ⟨r₀, hr₀⟩ := hI.nonempty
  rcases lt_or_gt_of_ne (hg_ne r₀ hr₀) with hneg | hpos
  · refine ⟨-1, by norm_num, fun r hr ↦ ?_⟩
    have hlt : g r < 0 := by
      by_contra hge
      push Not at hge
      have hr_pos : 0 < g r := lt_of_le_of_ne hge (hg_ne r hr).symm
      have hsub : Set.uIcc r₀ r ⊆ I := hI.ordConnected.uIcc_subset hr₀ hr
      have hmem : (0 : ℝ) ∈ Set.uIcc (g r₀) (g r) :=
        Set.mem_uIcc.mpr (Or.inl ⟨hneg.le, hr_pos.le⟩)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hg_cont.mono hsub) hmem
      exact hg_ne c (hsub hc) hc0
    linarith
  · refine ⟨1, by norm_num, fun r hr ↦ ?_⟩
    have hgt : 0 < g r := by
      by_contra hle
      push Not at hle
      have hr_neg : g r < 0 := lt_of_le_of_ne hle (hg_ne r hr)
      have hsub : Set.uIcc r₀ r ⊆ I := hI.ordConnected.uIcc_subset hr₀ hr
      have hmem : (0 : ℝ) ∈ Set.uIcc (g r₀) (g r) :=
        Set.mem_uIcc.mpr (Or.inr ⟨hr_neg.le, hpos.le⟩)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hg_cont.mono hsub) hmem
      exact hg_ne c (hsub hc) hc0
    linarith

private lemma deriv_contDiffOn_two_of_contDiffOn_three {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I) : ContDiffOn ℝ 2 (deriv f) I :=
  hf.deriv_of_isOpen hI le_rfl

private lemma exists_reparam_of_pos_contDiffOn {I : Set ℝ} (hI : IsOpenInterval I)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ 2 q I) (hq_pos : ∀ t ∈ I, 0 < q t) :
    ∃ (U : Set ℝ) (r : ℝ → ℝ), IsOpenInterval U ∧ Set.BijOn r U I ∧
      StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
      ∀ u ∈ U, HasDerivAt r (1 / q (r u)) u := by
  obtain ⟨r₀, hr₀⟩ := hI.nonempty
  let uOfR : ℝ → ℝ := fun s ↦ ∫ t in r₀..s, q t
  have hderiv_u : ∀ s ∈ I, HasDerivAt uOfR (q s) s := fun s hs ↦ by
    have hint : IntervalIntegrable q MeasureTheory.volume r₀ s :=
      (hq.continuousOn.mono (hI.ordConnected.uIcc_subset hr₀ hs)).intervalIntegrable
    have hcont : ContinuousAt q s := hq.continuousOn.continuousAt (hI.isOpen.mem_nhds hs)
    have hmeas : StronglyMeasurableAtFilter q (𝓝 s) MeasureTheory.volume := by
      rw [← hI.isOpen.nhdsWithin_eq hs]
      exact hq.continuousOn.stronglyMeasurableAtFilter_nhdsWithin hI.isOpen.measurableSet s
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hcont_u : ContinuousOn uOfR I := fun s hs ↦ (hderiv_u s hs).continuousAt.continuousWithinAt
  have hmono_u : StrictMonoOn uOfR I := by
    refine strictMonoOn_of_deriv_pos hI.convex hcont_u fun s hs ↦ ?_
    rw [hI.isOpen.interior_eq] at hs; rw [(hderiv_u s hs).deriv]; exact hq_pos s hs
  let U : Set ℝ := uOfR '' I
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; rintro y ⟨x, hx, rfl⟩
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hI.isOpen x hx
    have haI : x - δ / 2 ∈ I := hδsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hbI : x + δ / 2 ∈ I := hδsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have huax : uOfR (x - δ / 2) < uOfR x := hmono_u haI hx (by linarith)
    have huxb : uOfR x < uOfR (x + δ / 2) := hmono_u hx hbI (by linarith)
    let η : ℝ := min (uOfR x - uOfR (x - δ / 2)) (uOfR (x + δ / 2) - uOfR x)
    refine ⟨η, lt_min (sub_pos.mpr huax) (sub_pos.mpr huxb), fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hza : uOfR (x - δ / 2) ≤ z := by
      linarith [min_le_left (uOfR x - uOfR (x - δ / 2)) (uOfR (x + δ / 2) - uOfR x)]
    have hzb : z ≤ uOfR (x + δ / 2) := by
      linarith [min_le_right (uOfR x - uOfR (x - δ / 2)) (uOfR (x + δ / 2) - uOfR x)]
    have hcc : Set.Icc (x - δ / 2) (x + δ / 2) ⊆ I := hI.ordConnected.out haI hbI
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc (by linarith) (hcont_u.mono hcc) ⟨hza, hzb⟩
    exact ⟨c, hcc hc, hcz⟩
  have hU_int : IsOpenInterval U :=
    ⟨hU_open, ⟨uOfR r₀, r₀, hr₀, rfl⟩, hI.isPreconnected.image uOfR hcont_u⟩
  let r : ℝ → ℝ := Function.invFunOn uOfR I
  have hrinI : ∀ u ∈ U, r u ∈ I := fun _ hu ↦ Function.invFunOn_mem hu
  have hur : ∀ u ∈ U, uOfR (r u) = u := fun _ hu ↦ Function.invFunOn_eq hu
  have hru : ∀ x ∈ I, r (uOfR x) = x := fun _ hx ↦ hmono_u.injOn.leftInvOn_invFunOn hx
  have hbij : Set.BijOn r U I :=
    ⟨hrinI, fun u₁ hu₁ u₂ hu₂ heq ↦ by rw [← hur u₁ hu₁, ← hur u₂ hu₂, heq],
      fun x hx ↦ ⟨uOfR x, ⟨x, hx, rfl⟩, hru x hx⟩⟩
  have hmono_r : StrictMonoOn r U := by
    intro u₁ hu₁ u₂ hu₂ hlt; by_contra hge; push Not at hge
    have hle := hmono_u.monotoneOn (hrinI u₂ hu₂) (hrinI u₁ hu₁) hge
    rw [hur u₁ hu₁, hur u₂ hu₂] at hle; linarith
  have hcont_r : ∀ u ∈ U, ContinuousAt r u := fun u hu ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.mp hI.isOpen (r u) (hrinI u hu)
    let δ : ℝ := min δ₁ ε
    have hδ : 0 < δ := lt_min hδ₁ hε
    have haI : r u - δ / 2 ∈ I := hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₁ := min_le_left δ₁ ε; constructor <;> linarith)
    have hbI : r u + δ / 2 ∈ I := hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₁ := min_le_left δ₁ ε; constructor <;> linarith)
    have hua : uOfR (r u - δ / 2) < u := by
      simpa [hur u hu] using hmono_u haI (hrinI u hu) (by linarith)
    have hub : u < uOfR (r u + δ / 2) := by
      simpa [hur u hu] using hmono_u (hrinI u hu) hbI (by linarith)
    let η : ℝ := min (u - uOfR (r u - δ / 2)) (uOfR (r u + δ / 2) - u)
    refine ⟨η, lt_min (sub_pos.mpr hua) (sub_pos.mpr hub), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    have hya : uOfR (r u - δ / 2) < y := by
      linarith [min_le_left (u - uOfR (r u - δ / 2)) (uOfR (r u + δ / 2) - u)]
    have hyb : y < uOfR (r u + δ / 2) := by
      linarith [min_le_right (u - uOfR (r u - δ / 2)) (uOfR (r u + δ / 2) - u)]
    have hcc : Set.Icc (r u - δ / 2) (r u + δ / 2) ⊆ I := hI.ordConnected.out haI hbI
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc (by linarith) (hcont_u.mono hcc)
      ⟨hya.le, hyb.le⟩
    have hyU : y ∈ U := ⟨c, hcc hc, hcy⟩
    have hra : r u - δ / 2 < r y := by
      simpa [hru (r u - δ / 2) haI] using hmono_r ⟨_, haI, rfl⟩ hyU hya
    have hrb : r y < r u + δ / 2 := by
      simpa [hru (r u + δ / 2) hbI] using hmono_r hyU ⟨_, hbI, rfl⟩ hyb
    rw [Real.dist_eq, abs_lt]
    have hδε : δ ≤ ε := min_le_right δ₁ ε
    constructor <;> linarith
  have hderiv_r : ∀ u ∈ U, HasDerivAt r (1 / q (r u)) u := fun u hu ↦ by
    have h1 := hderiv_u (r u) (hrinI u hu)
    have hqne := (hq_pos (r u) (hrinI u hu)).ne'
    have hinv_eq : ∀ᶠ y in nhds u, uOfR (r y) = y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hu) fun y hy ↦ hur y hy
    simpa [one_div] using h1.of_local_left_inverse (hcont_r u hu) hqne hinv_eq
  have hdiff_r : DifferentiableOn ℝ r U := fun u hu ↦
    (hderiv_r u hu).differentiableAt.differentiableWithinAt
  have hstep : ∀ k : ℕ, k ≤ 2 → ContDiffOn ℝ k r U → ContDiffOn ℝ (k + 1) r U := fun k hk hrk ↦ by
    have hderiv_fn : ContDiffOn ℝ k (fun u ↦ 1 / q (r u)) U :=
      contDiffOn_const.div ((hq.of_le (by exact_mod_cast hk)).comp hrk hrinI)
        fun u hu ↦ (hq_pos (r u) (hrinI u hu)).ne'
    have hdw_cd : ContDiffOn ℝ k (deriv r) U :=
      hderiv_fn.congr fun u hu ↦ (hderiv_r u hu).deriv
    exact (contDiffOn_succ_iff_deriv_of_isOpen hU_open).mpr
      ⟨hdiff_r, fun h ↦ by simp at h, hdw_cd⟩
  have hr0 : ContDiffOn ℝ 0 r U := contDiffOn_zero.mpr fun u hu ↦ (hcont_r u hu).continuousWithinAt
  have hr3 : ContDiffOn ℝ 3 r U :=
    hstep 2 (by decide) (hstep 1 (by decide) (hstep 0 (by decide) hr0))
  exact ⟨U, r, hU_int, hbij, hmono_r, hr3, hderiv_r⟩

private lemma reparam_intrinsicRotational_of_diag {I : Set ℝ} (hI : IsOpenInterval I)
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} (hX3 : ContDiffOn ℝ 3 X (rectDomain I Set.univ))
    {g₁ g₂ q ρ₀ : ℝ → ℝ} (δ ε : ℝ)
    (hdiag : ∀ r ∈ I, ∀ v : ℝ,
      PseudoEuclidean.firstFundForm minkowski3Sign X (uvVec r v) = Matrix.diagonal ![g₁ r, g₂ r])
    (hq2 : ContDiffOn ℝ 2 q I) (hq_pos : ∀ t ∈ I, 0 < q t)
    (hρ2 : ContDiffOn ℝ 2 ρ₀ I) (hρ_pos : ∀ t ∈ I, 0 < ρ₀ t)
    (hδ : δ ^ 2 = 1) (hε : ε ^ 2 = 1) (hne : ¬(δ = -1 ∧ ε = -1))
    (hg1 : ∀ t ∈ I, (1 / q t) ^ 2 * g₁ t = δ * ρ₀ t ^ 2)
    (hg2 : ∀ t ∈ I, g₂ t = ε * ρ₀ t ^ 2) :
    ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (r : ℝ → ℝ),
      IsOpenInterval U ∧ Set.BijOn r U I ∧ StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
        IsIntrinsicRotationalOn (fun p ↦ X (uvVec (r (p 0)) (p 1))) U Set.univ ρ δ ε := by
  obtain ⟨U, r, hU, hbij, hmono, hr3, hderiv⟩ := exists_reparam_of_pos_contDiffOn hI hq2 hq_pos
  let Y : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ X (uvVec (r (p 0)) (p 1))
  let ρ : ℝ → ℝ := fun u ↦ ρ₀ (r u)
  have hY3 : ContDiffOn ℝ 3 Y (rectDomain U Set.univ) := by
    have hrp : ContDiffOn ℝ 3 (fun p : Fin 2 → ℝ ↦ r (p 0)) (rectDomain U Set.univ) :=
      hr3.comp (contDiff_fin2_proj 0).contDiffOn fun p hp ↦ hp.1
    have hp1 : ContDiffOn ℝ 3 (fun p : Fin 2 → ℝ ↦ p 1) (rectDomain U Set.univ) :=
      (contDiff_fin2_proj 1).contDiffOn
    have hφ : ContDiffOn ℝ 3 (fun p : Fin 2 → ℝ ↦ uvVec (r (p 0)) (p 1))
        (rectDomain U Set.univ) := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simpa [uvVec_def] using hrp
      · simpa [uvVec_def] using hp1
    exact hX3.comp hφ fun p hp ↦ by simp [hbij.mapsTo hp.1]
  have hρU : ContDiffOn ℝ 2 ρ U := hρ2.comp (hr3.of_le (by decide)) hbij.mapsTo
  refine ⟨U, ρ, r, hU, hbij, hmono, hr3, hU, isOpenInterval_univ, hY3, hρU,
    fun u hu ↦ hρ_pos (r u) (hbij.mapsTo hu), hδ, hε, hne, fun p hp ↦ ?_⟩
  have huU : p 0 ∈ U := hp.1
  have htI : r (p 0) ∈ I := hbij.mapsTo huU
  have hopenI : IsOpen (rectDomain I Set.univ) := isOpen_rectDomain hI.isOpen isOpen_univ
  have hXdiff : DifferentiableAt ℝ X (uvVec (r (p 0)) (p 1)) :=
    (hX3.contDiffAt (hopenI.mem_nhds (by simp [htI]))).differentiableAt (by decide)
  have hslice_diff : DifferentiableAt ℝ (fun s ↦ X (uvVec s (p 1))) (r (p 0)) :=
    hXdiff.comp (r (p 0))
      ((contDiff_uvVec_left (n := 1) (p 1)).differentiable (by decide) (r (p 0)))
  have hX0_deriv : HasDerivAt (fun s ↦ X (uvVec s (p 1)))
      (PseudoEuclidean.coordPartial 0 X (uvVec (r (p 0)) (p 1))) (r (p 0)) := by
    have hd := hslice_diff.hasDerivAt
    rw [hasDerivAt_uvVec_zero_coordPartial hd]
    exact hd
  have hY0 : PseudoEuclidean.coordPartial 0 Y p =
      (1 / q (r (p 0))) • PseudoEuclidean.coordPartial 0 X (uvVec (r (p 0)) (p 1)) :=
    HasDerivAt.coordPartial_eq (by
      have hc := hX0_deriv.scomp (p 0) (hderiv (p 0) huU)
      have hf : ((fun s ↦ X (uvVec s (p 1))) ∘ r) = fun t ↦ Y (Function.update p 0 t) :=
        funext fun t ↦ by simp [Y, update_zero_eq_uvVec]
      rw [hf] at hc
      exact hc)
  have hY1 : PseudoEuclidean.coordPartial 1 Y p =
      PseudoEuclidean.coordPartial 1 X (uvVec (r (p 0)) (p 1)) := by
    simp only [PseudoEuclidean.coordPartial_def, Y, update_one_eq_uvVec, uvVec_zero, uvVec_one]
  have hd_entries := hdiag (r (p 0)) htI (p 1)
  have hgX00 : lorentzInner (PseudoEuclidean.coordPartial 0 X (uvVec (r (p 0)) (p 1)))
      (PseudoEuclidean.coordPartial 0 X (uvVec (r (p 0)) (p 1))) = g₁ (r (p 0)) := by
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hd_entries
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h
  have hgX01 : lorentzInner (PseudoEuclidean.coordPartial 0 X (uvVec (r (p 0)) (p 1)))
      (PseudoEuclidean.coordPartial 1 X (uvVec (r (p 0)) (p 1))) = 0 := by
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hd_entries
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h
  have hgX11 : lorentzInner (PseudoEuclidean.coordPartial 1 X (uvVec (r (p 0)) (p 1)))
      (PseudoEuclidean.coordPartial 1 X (uvVec (r (p 0)) (p 1))) = g₂ (r (p 0)) := by
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hd_entries
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h
  change PseudoEuclidean.firstFundForm minkowski3Sign Y p =
    (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext i j
  rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [hY0, lorentzInner_smul_left, lorentzInner_smul_right, hgX00]
      suffices (1 / q (r (p 0))) * ((1 / q (r (p 0))) * g₁ (r (p 0))) = ρ (p 0) ^ 2 * δ by
        simpa [h01]
      rw [show (1 / q (r (p 0))) * ((1 / q (r (p 0))) * g₁ (r (p 0))) =
        (1 / q (r (p 0))) ^ 2 * g₁ (r (p 0)) by ring, hg1 (r (p 0)) htI]; ring
    · rw [hY0, hY1, lorentzInner_smul_left, hgX01]; simp [h01]
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [hY0, hY1, lorentzInner_smul_right, lorentzInner_comm, hgX01]; simp [h10]
    · rw [hY1, hgX11]
      suffices g₂ (r (p 0)) = ρ (p 0) ^ 2 * ε by simpa [h10]
      rw [hg2 (r (p 0)) htI]; ring

/-- Surface of revolution about the timelike `x₃`-axis with profile `(r, f(r))`. -/
noncomputable def revTimelikeAxis (f : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), f (p 0)]

/-- Definitional unfolding of `revTimelikeAxis`. -/
theorem revTimelikeAxis_def (f : ℝ → ℝ) (p : Fin 2 → ℝ) :
    revTimelikeAxis f p = ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), f (p 0)] := rfl

@[simp, grind =] theorem revTimelikeAxis_apply (f : ℝ → ℝ) (u v : ℝ) :
    revTimelikeAxis f (uvVec u v) = ![u * Real.cos v, u * Real.sin v, f u] := rfl

private lemma coordPartial_zero_uvVec_eq {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {r v : ℝ}
    {w₀ w₁ w₂ : ℝ}
    (h0 : HasDerivAt (fun t ↦ X (uvVec t v) 0) w₀ r)
    (h1 : HasDerivAt (fun t ↦ X (uvVec t v) 1) w₁ r)
    (h2 : HasDerivAt (fun t ↦ X (uvVec t v) 2) w₂ r) :
    PseudoEuclidean.coordPartial 0 X (uvVec r v) = ![w₀, w₁, w₂] := by
  refine hasDerivAt_uvVec_zero_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact h0
  · exact h1
  · exact h2

private lemma coordPartial_one_uvVec_eq {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {r v : ℝ}
    {w₀ w₁ w₂ : ℝ}
    (h0 : HasDerivAt (fun t ↦ X (uvVec r t) 0) w₀ v)
    (h1 : HasDerivAt (fun t ↦ X (uvVec r t) 1) w₁ v)
    (h2 : HasDerivAt (fun t ↦ X (uvVec r t) 2) w₂ v) :
    PseudoEuclidean.coordPartial 1 X (uvVec r v) = ![w₀, w₁, w₂] := by
  refine hasDerivAt_uvVec_one_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact h0
  · exact h1
  · exact h2

private lemma firstFundForm_diag_of_coordPartial {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    {v₀ v₁ : Fin 3 → ℝ} {g₀ g₁ : ℝ}
    (hp0 : PseudoEuclidean.coordPartial 0 X p = v₀)
    (hp1 : PseudoEuclidean.coordPartial 1 X p = v₁)
    (h00 : lorentzInner v₀ v₀ = g₀)
    (h01 : lorentzInner v₀ v₁ = 0)
    (h11 : lorentzInner v₁ v₁ = g₁) :
    PseudoEuclidean.firstFundForm minkowski3Sign X p = Matrix.diagonal ![g₀, g₁] := by
  ext i j
  rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [hp0]; simpa using h00
    · rw [hp0, hp1]; simpa using h01
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [hp1, hp0, lorentzInner_comm]; simpa using h01
    · rw [hp1]; simpa using h11

private lemma inv_sqrt_div_sq_mul_eq {δ a b : ℝ} (hδsq : δ ^ 2 = 1) (ha : 0 < δ * a)
    (hb : b ≠ 0) :
    (1 / (Real.sqrt (δ * a) / Real.sqrt (b ^ 2))) ^ 2 * a = δ * Real.sqrt (b ^ 2) ^ 2 := by
  have hδne : δ ≠ 0 := fun h0 ↦ by rw [h0] at hδsq; norm_num at hδsq
  have hane : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ha; exact lt_irrefl 0 ha
  rw [one_div_div, div_pow, Real.sq_sqrt (sq_nonneg b), Real.sq_sqrt ha.le]
  field_simp [ha.ne', hδne, hane, hb]
  linear_combination -hδsq

private lemma contDiffOn_proj_rectDomain {I : Set ℝ} (i : Fin 2) :
    ContDiffOn ℝ 3 (fun p : Fin 2 → ℝ ↦ p i) (rectDomain I Set.univ) :=
  (contDiff_fin2_proj i).contDiffOn

private lemma contDiffOn_rev_comp {I : Set ℝ} {f : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {g₀ g₁ g₂ : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ p, f p = ![g₀ p, g₁ p, g₂ p])
    (h₀ : ContDiffOn ℝ 3 g₀ (rectDomain I Set.univ))
    (h₁ : ContDiffOn ℝ 3 g₁ (rectDomain I Set.univ))
    (h₂ : ContDiffOn ℝ 3 g₂ (rectDomain I Set.univ)) :
    ContDiffOn ℝ 3 f (rectDomain I Set.univ) := by
  rw [show f = fun p ↦ ![g₀ p, g₁ p, g₂ p] from funext hf]
  refine contDiffOn_pi.mpr fun i ↦ ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · dsimp; exact h₀
  · dsimp; exact h₁
  · dsimp; exact h₂

private lemma firstFundForm_revTimelikeAxis {f : ℝ → ℝ} {r v : ℝ}
    (hf : DifferentiableAt ℝ f r) :
    PseudoEuclidean.firstFundForm minkowski3Sign (revTimelikeAxis f) (uvVec r v) =
      Matrix.diagonal ![1 - deriv f r ^ 2, r ^ 2] := by
  have hp0 : PseudoEuclidean.coordPartial 0 (revTimelikeAxis f) (uvVec r v) =
      ![Real.cos v, Real.sin v, deriv f r] :=
    coordPartial_zero_uvVec_eq
      (by simpa [revTimelikeAxis] using (hasDerivAt_id' r).mul_const (Real.cos v))
      (by simpa [revTimelikeAxis] using (hasDerivAt_id' r).mul_const (Real.sin v))
      (by simpa [revTimelikeAxis] using hf.hasDerivAt)
  have hp1 : PseudoEuclidean.coordPartial 1 (revTimelikeAxis f) (uvVec r v) =
      ![-r * Real.sin v, r * Real.cos v, 0] :=
    coordPartial_one_uvVec_eq
      (by simpa [revTimelikeAxis, mul_neg] using (Real.hasDerivAt_cos v).const_mul r)
      (by simpa [revTimelikeAxis] using (Real.hasDerivAt_sin v).const_mul r)
      (by simpa [revTimelikeAxis] using hasDerivAt_const v (f r))
  refine firstFundForm_diag_of_coordPartial hp0 hp1 ?_ ?_ ?_
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination Real.cos_sq_add_sin_sq v
  · simp [lorentzInner_apply]; ring
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq v

/-- Non-degeneracy characterization for `revTimelikeAxis f` on `I × ℝ`. -/
theorem isNonDegenerateAt_revTimelikeAxis_iff {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) {r : ℝ} (hr : r ∈ I) (v : ℝ) :
    PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revTimelikeAxis f) (uvVec r v) ↔
      r ≠ 0 ∧ 1 - deriv f r ^ 2 ≠ 0 := by
  have hdf : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hI.mem_nhds hr)).differentiableAt (by decide)
  rw [PseudoEuclidean.isNonDegenerateAt_iff, firstFundForm_revTimelikeAxis hdf,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_ne_zero_iff,
    pow_ne_zero_iff (by norm_num : 2 ≠ 0)]
  exact and_comm

/-- Case 1 of Proposition 1.2: every non-degenerate surface of revolution about the timelike
`x₃`-axis is intrinsic rotational after reparametrizing `r = r(u)`. -/
theorem revTimelikeAxis_intrinsicRotational {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I)
    (hnd : ∀ p ∈ rectDomain I Set.univ,
      PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revTimelikeAxis f) p) :
    ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ) (r : ℝ → ℝ),
      IsOpenInterval U ∧ Set.BijOn r U I ∧ StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
        IsIntrinsicRotationalOn (fun p ↦ revTimelikeAxis f (uvVec (r (p 0)) (p 1)))
          U Set.univ ρ δ ε := by
  have hr0 : ∀ t ∈ I, t ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revTimelikeAxis_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).1
  have h1f : ∀ t ∈ I, 1 - deriv f t ^ 2 ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revTimelikeAxis_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).2
  have hdf2 : ContDiffOn ℝ 2 (deriv f) I := deriv_contDiffOn_two_of_contDiffOn_three hI.isOpen hf
  have hg2 : ContDiffOn ℝ 2 (fun t ↦ 1 - deriv f t ^ 2) I := contDiffOn_const.sub (hdf2.pow 2)
  obtain ⟨δ, hδsq, hδpos⟩ := constant_nonzero_sign_on_openInterval hI hg2.continuousOn h1f
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (δ * (1 - deriv f t ^ 2)) / Real.sqrt (t ^ 2)
  let ρ₀ : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2)
  have hρ2 : ContDiffOn ℝ 2 ρ₀ I :=
    (contDiffOn_id.pow 2).sqrt fun t ht ↦ pow_ne_zero 2 (hr0 t ht)
  have hq2 : ContDiffOn ℝ 2 q I :=
    ((contDiffOn_const.mul hg2).sqrt fun t ht ↦ (hδpos t ht).ne').div hρ2 fun t ht ↦
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht))).ne'
  have hp0 := contDiffOn_proj_rectDomain (I := I) 0
  have hp1 := contDiffOn_proj_rectDomain (I := I) 1
  have hX3 : ContDiffOn ℝ 3 (revTimelikeAxis f) (rectDomain I Set.univ) :=
    contDiffOn_rev_comp (revTimelikeAxis_def f) (hp0.mul hp1.cos) (hp0.mul hp1.sin)
      (hf.comp hp0 fun _ hp ↦ hp.1)
  obtain ⟨U, ρ, r, hU, hbij, hmono, hr3, hrot⟩ := reparam_intrinsicRotational_of_diag hI hX3 δ 1
    (fun r hr v ↦ firstFundForm_revTimelikeAxis
      ((hf.contDiffAt (hI.isOpen.mem_nhds hr)).differentiableAt (by decide)))
    hq2 (fun t ht ↦ div_pos (Real.sqrt_pos.mpr (hδpos t ht))
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht))))
    hρ2 (fun t ht ↦ Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht)))
    hδsq (by norm_num) (by rintro ⟨_, h1⟩; norm_num at h1)
    (fun t ht ↦ inv_sqrt_div_sq_mul_eq hδsq (hδpos t ht) (hr0 t ht))
    (fun t _ ↦ by simp only [ρ₀, Real.sq_sqrt (sq_nonneg t), one_mul])
  exact ⟨U, ρ, δ, 1, r, hU, hbij, hmono, hr3, hrot⟩

/-- Surface of revolution about the spacelike `x₁`-axis, hyperbolic subcase 1:
`(r, f(r) cosh v, f(r) sinh v)`. -/
noncomputable def revSpacelikeAxisCosh (f : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0, f (p 0) * Real.cosh (p 1), f (p 0) * Real.sinh (p 1)]

/-- Definitional unfolding of `revSpacelikeAxisCosh`. -/
theorem revSpacelikeAxisCosh_def (f : ℝ → ℝ) (p : Fin 2 → ℝ) :
    revSpacelikeAxisCosh f p = ![p 0, f (p 0) * Real.cosh (p 1), f (p 0) * Real.sinh (p 1)] := rfl

@[simp, grind =] theorem revSpacelikeAxisCosh_apply (f : ℝ → ℝ) (u v : ℝ) :
    revSpacelikeAxisCosh f (uvVec u v) = ![u, f u * Real.cosh v, f u * Real.sinh v] := rfl

private lemma firstFundForm_revSpacelikeAxisCosh {f : ℝ → ℝ} {r v : ℝ}
    (hf : DifferentiableAt ℝ f r) :
    PseudoEuclidean.firstFundForm minkowski3Sign (revSpacelikeAxisCosh f) (uvVec r v) =
      Matrix.diagonal ![1 + deriv f r ^ 2, -(f r ^ 2)] := by
  have hp0 : PseudoEuclidean.coordPartial 0 (revSpacelikeAxisCosh f) (uvVec r v) =
      ![1, deriv f r * Real.cosh v, deriv f r * Real.sinh v] :=
    coordPartial_zero_uvVec_eq
      (by simpa [revSpacelikeAxisCosh] using hasDerivAt_id' r)
      (by simpa [revSpacelikeAxisCosh] using hf.hasDerivAt.mul_const (Real.cosh v))
      (by simpa [revSpacelikeAxisCosh] using hf.hasDerivAt.mul_const (Real.sinh v))
  have hp1 : PseudoEuclidean.coordPartial 1 (revSpacelikeAxisCosh f) (uvVec r v) =
      ![0, f r * Real.sinh v, f r * Real.cosh v] :=
    coordPartial_one_uvVec_eq
      (by simpa [revSpacelikeAxisCosh] using hasDerivAt_const v r)
      (by simpa [revSpacelikeAxisCosh] using (Real.hasDerivAt_cosh v).const_mul (f r))
      (by simpa [revSpacelikeAxisCosh] using (Real.hasDerivAt_sinh v).const_mul (f r))
  refine firstFundForm_diag_of_coordPartial hp0 hp1 ?_ ?_ ?_
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination deriv f r ^ 2 * Real.cosh_sq_sub_sinh_sq v
  · simp [lorentzInner_apply]; ring
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -(f r ^ 2 * Real.cosh_sq_sub_sinh_sq v)

/-- Non-degeneracy characterization for `revSpacelikeAxisCosh f` on `I × ℝ`. -/
theorem isNonDegenerateAt_revSpacelikeAxisCosh_iff {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) {r : ℝ} (hr : r ∈ I) (v : ℝ) :
    PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revSpacelikeAxisCosh f) (uvVec r v) ↔
      f r ≠ 0 := by
  have hdf : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hI.mem_nhds hr)).differentiableAt (by decide)
  rw [PseudoEuclidean.isNonDegenerateAt_iff, firstFundForm_revSpacelikeAxisCosh hdf,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_ne_zero_iff,
    neg_ne_zero, pow_ne_zero_iff (by norm_num : 2 ≠ 0)]
  have hpos : 1 + deriv f r ^ 2 ≠ 0 := by positivity
  simp [hpos]

/-- Case 2a of Proposition 1.2: every non-degenerate surface of revolution about the spacelike
`x₁`-axis of hyperbolic type 1 is intrinsic rotational (`δ = 1, ε = -1`). -/
theorem revSpacelikeAxisCosh_intrinsicRotational {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I)
    (hnd : ∀ p ∈ rectDomain I Set.univ,
      PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revSpacelikeAxisCosh f) p) :
    ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ) (r : ℝ → ℝ),
      IsOpenInterval U ∧ Set.BijOn r U I ∧ StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
        IsIntrinsicRotationalOn (fun p ↦ revSpacelikeAxisCosh f (uvVec (r (p 0)) (p 1)))
          U Set.univ ρ δ ε := by
  have hf0 : ∀ t ∈ I, f t ≠ 0 := fun t ht ↦
    (isNonDegenerateAt_revSpacelikeAxisCosh_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))
  have hdf2 : ContDiffOn ℝ 2 (deriv f) I := deriv_contDiffOn_two_of_contDiffOn_three hI.isOpen hf
  have hf2 : ContDiffOn ℝ 2 f I := hf.of_le (by decide)
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (1 + deriv f t ^ 2) / Real.sqrt (f t ^ 2)
  let ρ₀ : ℝ → ℝ := fun t ↦ Real.sqrt (f t ^ 2)
  have hρ2 : ContDiffOn ℝ 2 ρ₀ I := (hf2.pow 2).sqrt fun t ht ↦ pow_ne_zero 2 (hf0 t ht)
  have hq2 : ContDiffOn ℝ 2 q I :=
    ((contDiffOn_const.add (hdf2.pow 2)).sqrt fun t _ ↦ by positivity).div hρ2 fun t ht ↦
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht))).ne'
  have hp0 := contDiffOn_proj_rectDomain (I := I) 0
  have hp1 := contDiffOn_proj_rectDomain (I := I) 1
  have hfc := hf.comp hp0 fun _ hp ↦ hp.1
  have hX3 : ContDiffOn ℝ 3 (revSpacelikeAxisCosh f) (rectDomain I Set.univ) :=
    contDiffOn_rev_comp (revSpacelikeAxisCosh_def f) hp0 (hfc.mul hp1.cosh) (hfc.mul hp1.sinh)
  obtain ⟨U, ρ, r, hU, hbij, hmono, hr3, hrot⟩ := reparam_intrinsicRotational_of_diag hI hX3 1 (-1)
    (fun r hr v ↦ firstFundForm_revSpacelikeAxisCosh
      ((hf.contDiffAt (hI.isOpen.mem_nhds hr)).differentiableAt (by decide)))
    hq2 (fun t ht ↦ div_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht))))
    hρ2 (fun t ht ↦ Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht)))
    (by norm_num) (by norm_num) (by rintro ⟨h1, _⟩; norm_num at h1)
    (fun t _ ↦ by
      have hpos1 : 0 < 1 + deriv f t ^ 2 := by positivity
      simp only [q, ρ₀]
      rw [one_div_div, div_pow, Real.sq_sqrt (sq_nonneg (f t)), Real.sq_sqrt hpos1.le]
      field_simp [hpos1.ne'])
    (fun t _ ↦ by simp only [ρ₀, Real.sq_sqrt (sq_nonneg (f t))]; ring)
  exact ⟨U, ρ, 1, -1, r, hU, hbij, hmono, hr3, hrot⟩

/-- Surface of revolution about the spacelike `x₁`-axis, hyperbolic subcase 2:
`(r, f(r) sinh v, f(r) cosh v)`. -/
noncomputable def revSpacelikeAxisSinh (f : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0, f (p 0) * Real.sinh (p 1), f (p 0) * Real.cosh (p 1)]

/-- Definitional unfolding of `revSpacelikeAxisSinh`. -/
theorem revSpacelikeAxisSinh_def (f : ℝ → ℝ) (p : Fin 2 → ℝ) :
    revSpacelikeAxisSinh f p = ![p 0, f (p 0) * Real.sinh (p 1), f (p 0) * Real.cosh (p 1)] := rfl

@[simp, grind =] theorem revSpacelikeAxisSinh_apply (f : ℝ → ℝ) (u v : ℝ) :
    revSpacelikeAxisSinh f (uvVec u v) = ![u, f u * Real.sinh v, f u * Real.cosh v] := rfl

private lemma firstFundForm_revSpacelikeAxisSinh {f : ℝ → ℝ} {r v : ℝ}
    (hf : DifferentiableAt ℝ f r) :
    PseudoEuclidean.firstFundForm minkowski3Sign (revSpacelikeAxisSinh f) (uvVec r v) =
      Matrix.diagonal ![1 - deriv f r ^ 2, f r ^ 2] := by
  have hp0 : PseudoEuclidean.coordPartial 0 (revSpacelikeAxisSinh f) (uvVec r v) =
      ![1, deriv f r * Real.sinh v, deriv f r * Real.cosh v] :=
    coordPartial_zero_uvVec_eq
      (by simpa [revSpacelikeAxisSinh] using hasDerivAt_id' r)
      (by simpa [revSpacelikeAxisSinh] using hf.hasDerivAt.mul_const (Real.sinh v))
      (by simpa [revSpacelikeAxisSinh] using hf.hasDerivAt.mul_const (Real.cosh v))
  have hp1 : PseudoEuclidean.coordPartial 1 (revSpacelikeAxisSinh f) (uvVec r v) =
      ![0, f r * Real.cosh v, f r * Real.sinh v] :=
    coordPartial_one_uvVec_eq
      (by simpa [revSpacelikeAxisSinh] using hasDerivAt_const v r)
      (by simpa [revSpacelikeAxisSinh] using (Real.hasDerivAt_sinh v).const_mul (f r))
      (by simpa [revSpacelikeAxisSinh] using (Real.hasDerivAt_cosh v).const_mul (f r))
  refine firstFundForm_diag_of_coordPartial hp0 hp1 ?_ ?_ ?_
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -(deriv f r ^ 2 * Real.cosh_sq_sub_sinh_sq v)
  · simp [lorentzInner_apply]; ring
  · rw [lorentzInner_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination f r ^ 2 * Real.cosh_sq_sub_sinh_sq v

/-- Non-degeneracy characterization for `revSpacelikeAxisSinh f` on `I × ℝ`. -/
theorem isNonDegenerateAt_revSpacelikeAxisSinh_iff {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) {r : ℝ} (hr : r ∈ I) (v : ℝ) :
    PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revSpacelikeAxisSinh f) (uvVec r v) ↔
      f r ≠ 0 ∧ 1 - deriv f r ^ 2 ≠ 0 := by
  have hdf : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hI.mem_nhds hr)).differentiableAt (by decide)
  rw [PseudoEuclidean.isNonDegenerateAt_iff, firstFundForm_revSpacelikeAxisSinh hdf,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_ne_zero_iff,
    pow_ne_zero_iff (by norm_num : 2 ≠ 0)]
  exact and_comm

/-- Case 2b of Proposition 1.2: every non-degenerate surface of revolution about the spacelike
`x₁`-axis of hyperbolic type 2 is intrinsic rotational. -/
theorem revSpacelikeAxisSinh_intrinsicRotational {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I)
    (hnd : ∀ p ∈ rectDomain I Set.univ,
      PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revSpacelikeAxisSinh f) p) :
    ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ) (r : ℝ → ℝ),
      IsOpenInterval U ∧ Set.BijOn r U I ∧ StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
        IsIntrinsicRotationalOn (fun p ↦ revSpacelikeAxisSinh f (uvVec (r (p 0)) (p 1)))
          U Set.univ ρ δ ε := by
  have hf0 : ∀ t ∈ I, f t ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revSpacelikeAxisSinh_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).1
  have h1f : ∀ t ∈ I, 1 - deriv f t ^ 2 ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revSpacelikeAxisSinh_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).2
  have hdf2 : ContDiffOn ℝ 2 (deriv f) I := deriv_contDiffOn_two_of_contDiffOn_three hI.isOpen hf
  have hf2 : ContDiffOn ℝ 2 f I := hf.of_le (by decide)
  have hg2 : ContDiffOn ℝ 2 (fun t ↦ 1 - deriv f t ^ 2) I := contDiffOn_const.sub (hdf2.pow 2)
  obtain ⟨δ, hδsq, hδpos⟩ := constant_nonzero_sign_on_openInterval hI hg2.continuousOn h1f
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (δ * (1 - deriv f t ^ 2)) / Real.sqrt (f t ^ 2)
  let ρ₀ : ℝ → ℝ := fun t ↦ Real.sqrt (f t ^ 2)
  have hρ2 : ContDiffOn ℝ 2 ρ₀ I := (hf2.pow 2).sqrt fun t ht ↦ pow_ne_zero 2 (hf0 t ht)
  have hq2 : ContDiffOn ℝ 2 q I :=
    ((contDiffOn_const.mul hg2).sqrt fun t ht ↦ (hδpos t ht).ne').div hρ2 fun t ht ↦
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht))).ne'
  have hp0 := contDiffOn_proj_rectDomain (I := I) 0
  have hp1 := contDiffOn_proj_rectDomain (I := I) 1
  have hfc := hf.comp hp0 fun _ hp ↦ hp.1
  have hX3 : ContDiffOn ℝ 3 (revSpacelikeAxisSinh f) (rectDomain I Set.univ) :=
    contDiffOn_rev_comp (revSpacelikeAxisSinh_def f) hp0 (hfc.mul hp1.sinh) (hfc.mul hp1.cosh)
  obtain ⟨U, ρ, r, hU, hbij, hmono, hr3, hrot⟩ := reparam_intrinsicRotational_of_diag hI hX3 δ 1
    (fun r hr v ↦ firstFundForm_revSpacelikeAxisSinh
      ((hf.contDiffAt (hI.isOpen.mem_nhds hr)).differentiableAt (by decide)))
    hq2 (fun t ht ↦ div_pos (Real.sqrt_pos.mpr (hδpos t ht))
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht))))
    hρ2 (fun t ht ↦ Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hf0 t ht)))
    hδsq (by norm_num) (by rintro ⟨_, h1⟩; norm_num at h1)
    (fun t ht ↦ inv_sqrt_div_sq_mul_eq hδsq (hδpos t ht) (hf0 t ht))
    (fun t _ ↦ by simp only [ρ₀, Real.sq_sqrt (sq_nonneg (f t)), one_mul])
  exact ⟨U, ρ, δ, 1, r, hU, hbij, hmono, hr3, hrot⟩

/-- Surface of revolution about the lightlike axis spanned by `(1, 0, 1)`:
`(f(r) + r(1 - v²), -2 v r, f(r) - r(1 + v²))`. -/
noncomputable def revLightlikeAxis (f : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (p 0) + p 0 * (1 - p 1 ^ 2), -2 * p 1 * p 0, f (p 0) - p 0 * (1 + p 1 ^ 2)]

/-- Definitional unfolding of `revLightlikeAxis`. -/
theorem revLightlikeAxis_def (f : ℝ → ℝ) (p : Fin 2 → ℝ) :
    revLightlikeAxis f p =
      ![f (p 0) + p 0 * (1 - p 1 ^ 2), -2 * p 1 * p 0, f (p 0) - p 0 * (1 + p 1 ^ 2)] := rfl

@[simp, grind =] theorem revLightlikeAxis_apply (f : ℝ → ℝ) (u v : ℝ) :
    revLightlikeAxis f (uvVec u v) =
      ![f u + u * (1 - v ^ 2), -2 * v * u, f u - u * (1 + v ^ 2)] := rfl

private lemma firstFundForm_revLightlikeAxis {f : ℝ → ℝ} {r v : ℝ}
    (hf : DifferentiableAt ℝ f r) :
    PseudoEuclidean.firstFundForm minkowski3Sign (revLightlikeAxis f) (uvVec r v) =
      Matrix.diagonal ![4 * deriv f r, 4 * r ^ 2] := by
  have hp0 : PseudoEuclidean.coordPartial 0 (revLightlikeAxis f) (uvVec r v) =
      ![deriv f r + (1 - v ^ 2), -2 * v, deriv f r - (1 + v ^ 2)] := by
    refine hasDerivAt_uvVec_zero_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have hf0 : (fun t ↦ revLightlikeAxis f (uvVec t v) 0) =
          f + fun t ↦ t * (1 - v ^ 2) := funext fun _ ↦ rfl
      rw [hf0]; dsimp only [Matrix.cons_val_zero]
      exact (hf.hasDerivAt.add ((hasDerivAt_id' r).mul_const (1 - v ^ 2))).congr_deriv (by ring)
    · dsimp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      have hd := (hasDerivAt_id' r).const_mul (-2 * v)
      simpa [revLightlikeAxis, mul_comm, mul_assoc] using hd.congr_deriv (by ring)
    · have hf2 : (fun t ↦ revLightlikeAxis f (uvVec t v) 2) =
          f - fun t ↦ t * (1 + v ^ 2) := funext fun _ ↦ rfl
      rw [hf2]; dsimp
      exact (hf.hasDerivAt.sub ((hasDerivAt_id' r).mul_const (1 + v ^ 2))).congr_deriv (by ring)
  have hp1 : PseudoEuclidean.coordPartial 1 (revLightlikeAxis f) (uvVec r v) =
      ![-2 * r * v, -2 * r, -2 * r * v] := by
    refine hasDerivAt_uvVec_one_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have hf0 : (fun t ↦ revLightlikeAxis f (uvVec r t) 0) =
          (fun _ ↦ f r) + fun t ↦ r * (1 - t ^ 2) := funext fun _ ↦ rfl
      rw [hf0]; dsimp
      exact ((hasDerivAt_const v (f r)).add
        (((hasDerivAt_const v 1).sub (hasDerivAt_pow 2 v)).const_mul r)).congr_deriv (by ring)
    · dsimp
      have hd := ((hasDerivAt_id' v).const_mul (-2)).mul_const r
      simpa [revLightlikeAxis] using hd.congr_deriv (by ring)
    · have hf2 : (fun t ↦ revLightlikeAxis f (uvVec r t) 2) =
          (fun _ ↦ f r) - fun t ↦ r * (1 + t ^ 2) := funext fun _ ↦ rfl
      rw [hf2]; dsimp
      exact ((hasDerivAt_const v (f r)).sub
        (((hasDerivAt_const v 1).add (hasDerivAt_pow 2 v)).const_mul r)).congr_deriv (by ring)
  ext i j
  rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp [hp0, lorentzInner_apply]; ring
    · simp [hp0, hp1, lorentzInner_apply]; ring
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp [hp0, hp1, lorentzInner_apply]; ring
    · simp [hp1, lorentzInner_apply]; ring

/-- Non-degeneracy characterization for `revLightlikeAxis f` on `I × ℝ`. -/
theorem isNonDegenerateAt_revLightlikeAxis_iff {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) {r : ℝ} (hr : r ∈ I) (v : ℝ) :
    PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revLightlikeAxis f) (uvVec r v) ↔
      r ≠ 0 ∧ deriv f r ≠ 0 := by
  have hdf : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hI.mem_nhds hr)).differentiableAt (by decide)
  rw [PseudoEuclidean.isNonDegenerateAt_iff, firstFundForm_revLightlikeAxis hdf,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_ne_zero_iff]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  simp [h4, and_comm]

/-- Case 3 of Proposition 1.2: every non-degenerate surface of revolution about the lightlike
axis `(1, 0, 1)` is intrinsic rotational with `ρ(u) = 2 |r(u)|`. -/
theorem revLightlikeAxis_intrinsicRotational {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I)
    (hnd : ∀ p ∈ rectDomain I Set.univ,
      PseudoEuclidean.IsNonDegenerateAt minkowski3Sign (revLightlikeAxis f) p) :
    ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ) (r : ℝ → ℝ),
      IsOpenInterval U ∧ Set.BijOn r U I ∧ StrictMonoOn r U ∧ ContDiffOn ℝ 3 r U ∧
        IsIntrinsicRotationalOn (fun p ↦ revLightlikeAxis f (uvVec (r (p 0)) (p 1)))
          U Set.univ ρ δ ε := by
  have hr0 : ∀ t ∈ I, t ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revLightlikeAxis_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).1
  have hf'0 : ∀ t ∈ I, deriv f t ≠ 0 := fun t ht ↦
    ((isNonDegenerateAt_revLightlikeAxis_iff hI.isOpen hf ht 0).mp
      (hnd (uvVec t 0) (by simp [ht]))).2
  have hdf2 : ContDiffOn ℝ 2 (deriv f) I := deriv_contDiffOn_two_of_contDiffOn_three hI.isOpen hf
  obtain ⟨δ, hδsq, hδpos⟩ := constant_nonzero_sign_on_openInterval hI hdf2.continuousOn hf'0
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (δ * deriv f t) / Real.sqrt (t ^ 2)
  let ρ₀ : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (t ^ 2)
  have hsq2 : ContDiffOn ℝ 2 (fun t ↦ Real.sqrt (t ^ 2)) I :=
    (contDiffOn_id.pow 2).sqrt fun t ht ↦ pow_ne_zero 2 (hr0 t ht)
  have hρ2 : ContDiffOn ℝ 2 ρ₀ I := contDiffOn_const.mul hsq2
  have hq2 : ContDiffOn ℝ 2 q I :=
    ((contDiffOn_const.mul hdf2).sqrt fun t ht ↦ (hδpos t ht).ne').div hsq2 fun t ht ↦
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht))).ne'
  have hp0 := contDiffOn_proj_rectDomain (I := I) 0
  have hp1 := contDiffOn_proj_rectDomain (I := I) 1
  have hfc := hf.comp hp0 fun _ hp ↦ hp.1
  have hX3 : ContDiffOn ℝ 3 (revLightlikeAxis f) (rectDomain I Set.univ) :=
    contDiffOn_rev_comp (revLightlikeAxis_def f)
      (hfc.add (hp0.mul (contDiffOn_const.sub (hp1.pow 2))))
      ((contDiffOn_const (c := (-2 : ℝ)).mul hp1).mul hp0)
      (hfc.sub (hp0.mul (contDiffOn_const.add (hp1.pow 2))))
  obtain ⟨U, ρ, r, hU, hbij, hmono, hr3, hrot⟩ := reparam_intrinsicRotational_of_diag hI hX3 δ 1
    (fun r hr v ↦ firstFundForm_revLightlikeAxis
      ((hf.contDiffAt (hI.isOpen.mem_nhds hr)).differentiableAt (by decide)))
    hq2 (fun t ht ↦ div_pos (Real.sqrt_pos.mpr (hδpos t ht))
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht))))
    hρ2 (fun t ht ↦ mul_pos (by norm_num) (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hr0 t ht))))
    hδsq (by norm_num) (by rintro ⟨_, h1⟩; norm_num at h1)
    (fun t ht ↦ by
      have h := inv_sqrt_div_sq_mul_eq hδsq (hδpos t ht) (hr0 t ht)
      rw [show (1 / q t) ^ 2 * (4 * deriv f t) = 4 * ((1 / q t) ^ 2 * deriv f t) by ring, h]
      simp only [ρ₀, mul_pow]; ring)
    (fun t _ ↦ by simp only [ρ₀, mul_pow, Real.sq_sqrt (sq_nonneg t)]; ring)
  exact ⟨U, ρ, δ, 1, r, hU, hbij, hmono, hr3, hrot⟩

end SurfacesOfRevolution

end Papers.arxiv_2411_19499
