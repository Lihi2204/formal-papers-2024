module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.Defs

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Optimal Trajectory and Optimal Driving Force

Formalization of Sections 3.2, 3.4, 3.5, and 4.1 of `arXiv:2407.03435v2` (`RPGyP24-Chaos-v2.tex`),
covering:
1. Analytic properties, strict monotonicity, intermediate-value invertibility, and inverse
   derivatives of `lienardG h b` on `{x | b ≤ |x|}`.
2. Closed-form Euler–Lagrange trajectory `optimalPos`, constants `elConstC0` / `elConstC1`, first
   integral `x₁'(t) √(h(x₁(t))) = C₁` (and converse for `C²` solutions of the Liénard EL ODE),
   endpoint velocities (repaired line 345), optimal driving force `optimalELForce` (repaired line
   555), driven Liénard ODE verification, and non-conservative work `W_nc = μ C₁² t_f` (repaired
   `\eqref{eq:Wnc-min}`).

## Main declarations

* `Papers.arxiv_2407_03435.elConstC0`, `elConstC1`, `lienardGInv`: integration constants and
  partial inverse of `lienardG`.
* `Papers.arxiv_2407_03435.optimalPos`, `optimalELTraj`, `optimalELForce`: closed-form
  Euler–Lagrange optimal trajectory and driving force.
* `Papers.arxiv_2407_03435.nonConservativeWork_optimalELTraj`, `_eq`: `W_nc = μ C₁² t_f`.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435v2`):
  - Section 3.2: `\eqref{eq:first-integral-EL}`,
    `\eqref{eq:g-func-t}`, `\eqref{eq:C0-C1}`, endpoint velocities (line 345),
    `\eqref{F-opt-func-t-EL}`, `\eqref{F-opt-func-t-EL-with-deltas}` (lines 303, 347, 355–360).
  - Section 3.4: `\eqref{eq:Wnc-min}` (line 405).
  - Section 3.5: constant rest trajectory (line 461).
  - Section 4.1: `\eqref{eq:EL_lienard}`,
    `\eqref{eq:first-integ-lienard}`, `F_EL` display (line 552/555).

## Formalization Notes

* Line 345 (`sec:optimal-x-and-F`): printed `C₁ / √(1 - x₁₀²)` and `C₁ / √(1 - x₁f²)` instead of
  `C₁ / √(x₁₀² - 1)` and `C₁ / √(x₁f² - 1)`. Repaired in `optimalPos_endpoint_vel_vanDerPol`.
* Line 552/555 (`sec:lienard-eq`): printed `-μ C₁ √(h(x₁)) + x₁` instead of
  `+μ C₁ √(h(x₁)) + V'(x₁)`. Repaired in `optimalELForce` and `isDrivenLienardTraj_optimalELTraj`.
* Line 405 (`eq:Wnc-min`): printed spurious factor `4` in denominator
  `μ [g(x₁f) - g(x₁₀)]² / (4 t_f)`. Repaired in `nonConservativeWork_optimalELTraj_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Analytic Properties and Invertibility of `lienardG` -/

section LienardGAnalysis

private lemma even_eq_abs {h : ℝ → ℝ} (heven : Function.Even h) (x : ℝ) : h x = h |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, heven x]

private lemma lienardG_eq_int_of_le {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    lienardG h b x = ∫ s in b..x, Real.sqrt (h s) :=
  lienardG_of_pos (hb.trans_le hx)

theorem continuousOn_lienardG_Ici {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hh : Continuous h) :
    ContinuousOn (lienardG h b) (Ici b) :=
  (intervalIntegral.continuous_primitive
    (fun a c ↦ (Real.continuous_sqrt.comp hh).intervalIntegrable a c) b).continuousOn.congr
    fun _ hx ↦ lienardG_eq_int_of_le hb hx

theorem continuousOn_lienardG_Iic {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hh : Continuous h) :
    ContinuousOn (lienardG h b) (Iic (-b)) := by
  have hneg : (lienardG h b : ℝ → ℝ) = fun x ↦ -lienardG h b (-x) := funext fun x ↦ by
    rw [lienardG_neg, neg_neg]
  rw [hneg]
  exact ((continuousOn_lienardG_Ici hb hh).comp continuousOn_neg
    fun x hx ↦ by change x ≤ -b at hx; change b ≤ -x; linarith).neg

theorem lienardG_eq_zero_of_abs_le {h : ℝ → ℝ} {b x : ℝ}
    (hb : HasUniquePositiveRoot h b) (hx : |x| ≤ b) : lienardG h b x = 0 := by
  have hle0 : ∀ s ∈ Icc 0 b, h s ≤ 0 := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h_eq ↦ h_eq ▸ hb.root.le)
      (fun hlt ↦ ((hasUniquePositiveRoot_iff.mp hb).2.2.1 s ⟨hs.1, hlt⟩).le)
  have hpos_zero : ∀ u ∈ Icc 0 b, lienardG h b u = 0 := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact lienardG_zero h b
    · rw [lienardG_of_pos hu_pos, intervalIntegral.integral_symm, neg_eq_zero]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hu.2] at hs
      exact Real.sqrt_eq_zero_of_nonpos (hle0 s ⟨hu.1.trans hs.1.le, hs.2⟩)
  rcases le_total 0 x with hx0 | hx0
  · exact hpos_zero x ⟨hx0, by rwa [abs_of_nonneg hx0] at hx⟩
  · have hnx := hpos_zero (-x) ⟨by linarith, by rw [abs_of_nonpos hx0] at hx; linarith⟩
    rw [← neg_neg x, lienardG_neg, hnx, neg_zero]

theorem continuous_lienardG {h : ℝ → ℝ} {b : ℝ} (hh : Continuous h)
    (hb : HasUniquePositiveRoot h b) : Continuous (lienardG h b) := by
  have hIcc : ContinuousOn (lienardG h b) (Icc (-b) b) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦
      lienardG_eq_zero_of_abs_le hb (abs_le.mpr hx)
  have hge_negb : ContinuousOn (lienardG h b) (Ici (-b)) := by
    have hpiece : (Icc (-b) b ∪ Ici b) = Ici (-b) := by
      ext x; simp only [mem_union, mem_Icc, mem_Ici]
      exact ⟨fun h1 ↦ h1.elim (·.1) (fun h2 ↦ by linarith [hb.pos]),
        fun hx ↦ (le_or_gt x b).imp (⟨hx, ·⟩) le_of_lt⟩
    rw [← hpiece]
    exact hIcc.union_of_isClosed (continuousOn_lienardG_Ici hb.pos hh)
      isClosed_Icc isClosed_Ici
  have huniv : (Iic (-b) ∪ Ici (-b)) = (univ : Set ℝ) := by
    ext x; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total x (-b)
  rw [← continuousOn_univ, ← huniv]
  exact (continuousOn_lienardG_Iic hb.pos hh).union_of_isClosed hge_negb isClosed_Iic isClosed_Ici

theorem hasDerivAt_lienardG_of_gt {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hh : Continuous h)
    (hx : b < x) : HasDerivAt (lienardG h b) (Real.sqrt (h x)) x := by
  have hprim : HasDerivAt (fun u ↦ ∫ s in b..u, Real.sqrt (h s)) (Real.sqrt (h x)) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_sqrt.comp hh).intervalIntegrable b x)
      ((Real.continuous_sqrt.comp hh).stronglyMeasurableAtFilter volume (𝓝 x))
      (Real.continuous_sqrt.comp hh).continuousAt
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (hb.trans hx)] with u hu
  exact lienardG_of_pos hu

theorem hasDerivAt_lienardG_of_lt_neg {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hh : Continuous h)
    (heven : Function.Even h) (hx : x < -b) :
    HasDerivAt (lienardG h b) (Real.sqrt (h x)) x := by
  have hcomp := (hasDerivAt_lienardG_of_gt hb hh (by linarith : b < -x)).scomp x (hasDerivAt_neg x)
  have hneg : HasDerivAt (fun t ↦ -lienardG h b (-t)) (Real.sqrt (h (-x))) x := by
    simpa [Function.comp_def] using hcomp.fun_neg
  exact (hneg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only; rw [lienardG_neg, neg_neg])).congr_deriv (congrArg Real.sqrt (heven x))

theorem hasDerivAt_lienardG_of_abs_gt {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hh : Continuous h)
    (heven : Function.Even h) (hx : b < |x|) :
    HasDerivAt (lienardG h b) (Real.sqrt (h x)) x := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [abs_of_neg hx0] at hx; exact hasDerivAt_lienardG_of_lt_neg hb hh heven (by linarith)
  · rw [abs_of_nonneg hx0] at hx; exact hasDerivAt_lienardG_of_gt hb hh hx

theorem strictMonoOn_lienardG_Ici {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hh : Continuous h)
    (hh_pos : ∀ x, b < x → 0 < h x) : StrictMonoOn (lienardG h b) (Ici b) :=
  strictMonoOn_of_deriv_pos (convex_Ici b) (continuousOn_lienardG_Ici hb hh) fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [(hasDerivAt_lienardG_of_gt hb hh hx).deriv]
    exact Real.sqrt_pos.mpr (hh_pos x hx)

theorem strictMonoOn_lienardG_Iic {h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hh : Continuous h)
    (hh_pos : ∀ x, b < x → 0 < h x) : StrictMonoOn (lienardG h b) (Iic (-b)) := by
  intro x hx y hy hxy
  have hlt := strictMonoOn_lienardG_Ici hb hh hh_pos
    (show b ≤ -y by change y ≤ -b at hy; linarith)
    (show b ≤ -x by change x ≤ -b at hx; linarith) (by linarith)
  rw [show lienardG h b x = -lienardG h b (-x) by rw [lienardG_neg, neg_neg],
    show lienardG h b y = -lienardG h b (-y) by rw [lienardG_neg, neg_neg]]
  linarith

theorem nonneg_lienardG_of_le {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    0 ≤ lienardG h b x := by
  rw [lienardG_eq_int_of_le hb hx]
  exact intervalIntegral.integral_nonneg hx fun s _ ↦ Real.sqrt_nonneg _

theorem nonpos_lienardG_of_le_neg {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hx : x ≤ -b) :
    lienardG h b x ≤ 0 := by
  have h1 := nonneg_lienardG_of_le hb (h := h) (by linarith : b ≤ -x)
  rw [lienardG_neg] at h1; linarith

theorem pos_lienardG_iff_of_le {h : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) (hh : Continuous h)
    (hh_pos : ∀ s, b < s → 0 < h s) (hx : b ≤ x) :
    0 < lienardG h b x ↔ b < x := by
  refine ⟨fun hpos ↦ (eq_or_lt_of_le hx).elim
      (fun h_eq ↦ by subst h_eq; rw [lienardG_at_root hb] at hpos; exact absurd hpos (lt_irrefl 0))
      id,
    fun hlt ↦ by rw [← lienardG_at_root hb (h := h)]
                 exact strictMonoOn_lienardG_Ici hb hh hh_pos self_mem_Ici hx hlt⟩

private lemma strictMonoOn_lienardG_Icc_branch {h : ℝ → ℝ} {b u v : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b)) :
    StrictMonoOn (lienardG h b) (Icc u v) :=
  hbr.elim
    (fun ⟨hu, _⟩ ↦ (strictMonoOn_lienardG_Ici hb hh hh_pos).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu)))
    (fun ⟨_, hv⟩ ↦ (strictMonoOn_lienardG_Iic hb hh hh_pos).mono
      (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hv)))

private lemma continuousOn_lienardG_Icc_branch {h : ℝ → ℝ} {b u v : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b)) :
    ContinuousOn (lienardG h b) (Icc u v) :=
  hbr.elim
    (fun ⟨hu, _⟩ ↦ (continuousOn_lienardG_Ici hb hh).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu)))
    (fun ⟨_, hv⟩ ↦ (continuousOn_lienardG_Iic hb hh).mono
      (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hv)))

theorem exists_unique_preimage_lienardG_Icc {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Icc (lienardG h b u) (lienardG h b v)) :
    ∃! x ∈ Icc u v, lienardG h b x = y := by
  have huv : u ≤ v := hbr.elim (·.2) (·.1)
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc huv (continuousOn_lienardG_Icc_branch hb hh hbr) hy
  have hsm := strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr
  refine ⟨x, ⟨hx, hxy⟩, fun x' ⟨hx', hx'y⟩ ↦ ?_⟩
  rcases lt_trichotomy x' x with hlt | rfl | hgt
  · exact absurd (hx'y.trans hxy.symm) (hsm hx' hx hlt).ne
  · rfl
  · exact absurd (hxy.trans hx'y.symm) (hsm hx hx' hgt).ne

/-- Partial inverse of `lienardG h b` on the closed interval `[u, v]`, defined via `sSup`. -/
noncomputable def lienardGInv (h : ℝ → ℝ) (b u v y : ℝ) : ℝ :=
  sSup {x ∈ Icc u v | lienardG h b x ≤ y}

theorem lienardGInv_def (h : ℝ → ℝ) (b u v y : ℝ) :
    lienardGInv h b u v y = sSup {x ∈ Icc u v | lienardG h b x ≤ y} := by
  unfold lienardGInv; rfl

private lemma lienardGInv_spec_of_branch {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Icc (lienardG h b u) (lienardG h b v)) :
    lienardGInv h b u v y ∈ Icc u v ∧ lienardG h b (lienardGInv h b u v y) = y := by
  have hsm := strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc (hbr.elim (·.2) (·.1))
    (continuousOn_lienardG_Icc_branch hb hh hbr) hy
  have hgr : IsGreatest {z ∈ Icc u v | lienardG h b z ≤ y} x := ⟨⟨hx, hgx.le⟩, fun z hz ↦ by
    by_contra hlt; push Not at hlt; exact (hsm hx hz.1 hlt).not_ge (hgx ▸ hz.2)⟩
  rw [lienardGInv_def, hgr.csSup_eq]; exact ⟨hx, hgx⟩

theorem lienardGInv_mem_Icc {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Icc (lienardG h b u) (lienardG h b v)) :
    lienardGInv h b u v y ∈ Icc u v :=
  (lienardGInv_spec_of_branch hb hh hh_pos hbr hy).1

theorem lienardG_lienardGInv {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Icc (lienardG h b u) (lienardG h b v)) :
    lienardG h b (lienardGInv h b u v y) = y :=
  (lienardGInv_spec_of_branch hb hh hh_pos hbr hy).2

theorem lienardGInv_lienardG {h : ℝ → ℝ} {b u v x : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b)) (hx : x ∈ Icc u v) :
    lienardGInv h b u v (lienardG h b x) = x := by
  have hsm := strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr
  have huv : u ≤ v := hbr.elim (·.2) (·.1)
  have hy : lienardG h b x ∈ Icc (lienardG h b u) (lienardG h b v) :=
    ⟨hsm.monotoneOn ⟨le_rfl, huv⟩ hx hx.1, hsm.monotoneOn hx ⟨huv, le_rfl⟩ hx.2⟩
  have hspec := lienardGInv_spec_of_branch hb hh hh_pos hbr hy
  exact hsm.injOn hspec.1 hx hspec.2

theorem lienardGInv_mem_Ioo {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Ioo (lienardG h b u) (lienardG h b v)) :
    lienardGInv h b u v y ∈ Ioo u v := by
  have hspec := lienardGInv_spec_of_branch hb hh hh_pos hbr (Ioo_subset_Icc_self hy)
  refine ⟨lt_of_le_of_ne hspec.1.1 fun h_eq ↦ ?_, lt_of_le_of_ne hspec.1.2 fun h_eq ↦ ?_⟩
  · have := hspec.2; rw [← h_eq] at this; exact hy.1.ne this
  · have := hspec.2; rw [h_eq] at this; exact hy.2.ne' this

theorem lienardGInv_neg {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Icc (lienardG h b u) (lienardG h b v)) :
    lienardGInv h b (-v) (-u) (-y) = -lienardGInv h b u v y := by
  have hspec := lienardGInv_spec_of_branch hb hh hh_pos hbr hy
  have hbr_neg : (b ≤ -v ∧ -v ≤ -u) ∨ (-v ≤ -u ∧ -u ≤ -b) :=
    hbr.elim (fun _ ↦ Or.inr ⟨by linarith, by linarith⟩)
      (fun _ ↦ Or.inl ⟨by linarith, by linarith⟩)
  rw [← show lienardG h b (-lienardGInv h b u v y) = -y by rw [lienardG_neg, hspec.2]]
  exact lienardGInv_lienardG hb hh hh_pos hbr_neg ⟨neg_le_neg hspec.1.2, neg_le_neg hspec.1.1⟩

theorem strictMonoOn_lienardGInv {h : ℝ → ℝ} {b u v : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b)) :
    StrictMonoOn (lienardGInv h b u v) (Icc (lienardG h b u) (lienardG h b v)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hsm := strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr
  refine (hsm.lt_iff_lt (lienardGInv_mem_Icc hb hh hh_pos hbr hy₁)
    (lienardGInv_mem_Icc hb hh hh_pos hbr hy₂)).mp ?_
  rwa [lienardG_lienardGInv hb hh hh_pos hbr hy₁, lienardG_lienardGInv hb hh hh_pos hbr hy₂]

theorem continuousOn_lienardGInv {h : ℝ → ℝ} {b u v : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b)) :
    ContinuousOn (lienardGInv h b u v) (Icc (lienardG h b u) (lienardG h b v)) :=
  ODE.strictMono_inv_continuousOn (strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr)
    (fun _ hy ↦ lienardGInv_mem_Icc hb hh hh_pos hbr hy)
    (fun _ hy ↦ lienardG_lienardGInv hb hh hh_pos hbr hy) (convex_Icc u v)

theorem hasDerivAt_lienardGInv {h : ℝ → ℝ} {b u v y : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbr : (b ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -b))
    (hy : y ∈ Ioo (lienardG h b u) (lienardG h b v)) :
    HasDerivAt (lienardGInv h b u v) (Real.sqrt (h (lienardGInv h b u v y)))⁻¹ y := by
  have hx_ioo := lienardGInv_mem_Ioo hb hh hh_pos hbr hy
  have hx_abs : b < |lienardGInv h b u v y| := by
    rcases hbr with ⟨hu, _⟩ | ⟨_, hv⟩
    · have hgt : b < lienardGInv h b u v y := hu.trans_lt hx_ioo.1
      rwa [abs_of_pos (hb.trans hgt)]
    · have hlt : lienardGInv h b u v y < -b := hx_ioo.2.trans_le hv
      rw [abs_of_neg (by linarith)]; linarith
  have hpos : 0 < h (lienardGInv h b u v y) := by rw [even_eq_abs heven]; exact hh_pos _ hx_abs
  refine HasDerivAt.of_local_left_inverse
    ((continuousOn_lienardGInv hb hh hh_pos hbr).continuousAt (Icc_mem_nhds hy.1 hy.2))
    (hasDerivAt_lienardG_of_abs_gt hb hh heven hx_abs) (Real.sqrt_pos.mpr hpos).ne' ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact lienardG_lienardGInv hb hh hh_pos hbr (Ioo_subset_Icc_self hz)

/-- Inverse-function chain rule: any continuous curve satisfying `g(x(t)) = C₀ + C₁ t` near `t`
with `|x(t)| > b` is differentiable at `t` with derivative `C₁ / √(h(x(t)))`. -/
theorem hasDerivAt_of_lienardG_eq_affine {h x : ℝ → ℝ} {b C₀ C₁ t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hx_cont : ContinuousAt x t) (hx_abs : b < |x t|)
    (heq : ∀ᶠ s in 𝓝 t, lienardG h b (x s) = C₀ + C₁ * s) :
    HasDerivAt x (C₁ / Real.sqrt (h (x t))) t := by
  have hpos : 0 < h (x t) := by rw [even_eq_abs heven]; exact hh_pos _ hx_abs
  have hsqrt_pos : 0 < Real.sqrt (h (x t)) := Real.sqrt_pos.mpr hpos
  rcases eq_or_ne C₁ 0 with rfl | hC1
  · have h_const : ∀ᶠ s in 𝓝 t, x s = x t := by
      rcases lt_or_ge (x t) 0 with hx0 | hx0
      · have hxt : x t < -b := by rw [abs_of_neg hx0] at hx_abs; linarith
        filter_upwards [heq, hx_cont.eventually_mem (isOpen_Iio.mem_nhds hxt)] with s hs_eq hs
        exact (strictMonoOn_lienardG_Iic hb hh hh_pos).injOn hs.le hxt.le
          (by simpa [show lienardG h b (x t) = C₀ by simpa using heq.self_of_nhds] using hs_eq)
      · have hxt : b < x t := by rwa [abs_of_nonneg hx0] at hx_abs
        filter_upwards [heq, hx_cont.eventually_mem (isOpen_Ioi.mem_nhds hxt)] with s hs_eq hs
        exact (strictMonoOn_lienardG_Ici hb hh hh_pos).injOn hs.le hxt.le
          (by simpa [show lienardG h b (x t) = C₀ by simpa using heq.self_of_nhds] using hs_eq)
    simpa [zero_div] using (hasDerivAt_const t (x t)).congr_of_eventuallyEq h_const
  · have hinv : HasDerivAt x (Real.sqrt (h (x t)) / C₁)⁻¹ t := by
      refine HasDerivAt.of_local_left_inverse hx_cont
        (((hasDerivAt_lienardG_of_abs_gt hb hh heven hx_abs).sub_const C₀).div_const C₁)
        (div_ne_zero hsqrt_pos.ne' hC1) ?_
      filter_upwards [heq] with s hs
      rw [hs, add_sub_cancel_left, mul_div_cancel_left₀ _ hC1]
    rwa [inv_div] at hinv

end LienardGAnalysis

/-! ### 2. Closed-Form Optimal Trajectory and Optimal Driving Force -/

section OptimalTrajectory

/-- Constant `C₀ = g(x₁₀)` for the closed-form Euler–Lagrange trajectory (`\eqref{eq:C0-C1}`). -/
noncomputable def elConstC0 (h : ℝ → ℝ) (b x₁₀ : ℝ) : ℝ := lienardG h b x₁₀
theorem elConstC0_def (h : ℝ → ℝ) (b x₁₀ : ℝ) : elConstC0 h b x₁₀ = lienardG h b x₁₀ := by
  unfold elConstC0; rfl
@[simp, grind =] theorem elConstC0_apply (h : ℝ → ℝ) (b x₁₀ : ℝ) :
    elConstC0 h b x₁₀ = lienardG h b x₁₀ := by
  unfold elConstC0; rfl
theorem elConstC0_neg (h : ℝ → ℝ) (b x₁₀ : ℝ) : elConstC0 h b (-x₁₀) = -elConstC0 h b x₁₀ := by
  rw [elConstC0_apply, elConstC0_apply, lienardG_neg]

/-- Constant `C₁ = (g(x₁f) - g(x₁₀)) / t_f` (`\eqref{eq:C0-C1}`). -/
noncomputable def elConstC1 (h : ℝ → ℝ) (b x₁₀ x₁f tf : ℝ) : ℝ :=
  (lienardG h b x₁f - lienardG h b x₁₀) / tf
theorem elConstC1_def (h : ℝ → ℝ) (b x₁₀ x₁f tf : ℝ) :
    elConstC1 h b x₁₀ x₁f tf = (lienardG h b x₁f - lienardG h b x₁₀) / tf := by
  unfold elConstC1; rfl
@[simp, grind =] theorem elConstC1_apply (h : ℝ → ℝ) (b x₁₀ x₁f tf : ℝ) :
    elConstC1 h b x₁₀ x₁f tf = (lienardG h b x₁f - lienardG h b x₁₀) / tf := by
  unfold elConstC1; rfl
theorem elConstC1_self (h : ℝ → ℝ) (b x₁₀ tf : ℝ) : elConstC1 h b x₁₀ x₁₀ tf = 0 := by
  rw [elConstC1_apply, sub_self, zero_div]
theorem elConstC1_neg (h : ℝ → ℝ) (b x₁₀ x₁f tf : ℝ) :
    elConstC1 h b (-x₁₀) (-x₁f) tf = -elConstC1 h b x₁₀ x₁f tf := by
  rw [elConstC1_apply, elConstC1_apply, lienardG_neg, lienardG_neg]; ring

/-- Closed-form optimal position trajectory `x₁(t)` solving `g(x₁(t)) = C₀ + C₁ t` on `[0, t_f]`
for same-sign dissipative endpoints (`b ≤ x₁₀, x₁f` or `x₁₀, x₁f ≤ -b`). -/
noncomputable def optimalPos (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) : ℝ :=
  if 0 ≤ x₁₀ then
    lienardGInv h b b (max x₁₀ x₁f + 1) (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)
  else
    lienardGInv h b (min x₁₀ x₁f - 1) (-b) (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)

theorem optimalPos_def (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalPos h b x₁₀ x₁f tf t =
      (if 0 ≤ x₁₀ then
        lienardGInv h b b (max x₁₀ x₁f + 1) (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)
      else
        lienardGInv h b (min x₁₀ x₁f - 1) (-b)
          (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)) := by
  unfold optimalPos; rfl

private lemma target_mem_Icc_endpoints {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t ∈
      Icc (lienardG h b (min x₁₀ x₁f)) (lienardG h b (max x₁₀ x₁f)) := by
  have hbr_mm : (b ≤ min x₁₀ x₁f ∧ min x₁₀ x₁f ≤ max x₁₀ x₁f) ∨
      (min x₁₀ x₁f ≤ max x₁₀ x₁f ∧ max x₁₀ x₁f ≤ -b) :=
    hbranch.imp (fun ⟨h1, h2⟩ ↦ ⟨le_min h1 h2, min_le_max⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨min_le_max, max_le h1 h2⟩)
  have hsm := strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr_mm
  have h0_mem : x₁₀ ∈ Icc (min x₁₀ x₁f) (max x₁₀ x₁f) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hf_mem : x₁f ∈ Icc (min x₁₀ x₁f) (max x₁₀ x₁f) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hmin_le0 := hsm.monotoneOn ⟨le_rfl, min_le_max⟩ h0_mem (min_le_left _ _)
  have hmin_lef := hsm.monotoneOn ⟨le_rfl, min_le_max⟩ hf_mem (min_le_right _ _)
  have h0_le_max := hsm.monotoneOn h0_mem ⟨min_le_max, le_rfl⟩ (le_max_left _ _)
  have hf_le_max := hsm.monotoneOn hf_mem ⟨min_le_max, le_rfl⟩ (le_max_right _ _)
  have ht01 : 0 ≤ t / tf ∧ t / tf ≤ 1 := ⟨div_nonneg ht.1 htf.le, (div_le_one htf).mpr ht.2⟩
  have heq : elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t =
      (1 - t / tf) * lienardG h b x₁₀ + (t / tf) * lienardG h b x₁f := by
    rw [elConstC0_apply, elConstC1_apply]; field_simp [htf.ne']; ring
  rw [heq]; exact ⟨by nlinarith [ht01.1, ht01.2], by nlinarith [ht01.1, ht01.2]⟩

private lemma optimalPos_pos_sub {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (h1 : b ≤ x₁₀) (h2 : b ≤ x₁f) :
    (∀ t, optimalPos h b x₁₀ x₁f tf t = lienardGInv h b b (max x₁₀ x₁f + 1)
      (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)) ∧
    Icc (lienardG h b (min x₁₀ x₁f)) (lienardG h b (max x₁₀ x₁f)) ⊆
      Icc (lienardG h b b) (lienardG h b (max x₁₀ x₁f + 1)) := by
  have hsm := strictMonoOn_lienardG_Ici hb hh hh_pos
  refine ⟨fun t ↦ by rw [optimalPos_def, ite_eq_left_iff.mpr fun h ↦ absurd (hb.trans_le h1).le h],
    Icc_subset_Icc (hsm.monotoneOn self_mem_Ici (le_min h1 h2) (le_min h1 h2))
      (hsm.monotoneOn (le_max_iff.mpr (Or.inl h1))
        (show b ≤ max x₁₀ x₁f + 1 by linarith [le_max_left x₁₀ x₁f]) (by linarith))⟩

private lemma optimalPos_neg_sub {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (h1 : x₁₀ ≤ -b) (h2 : x₁f ≤ -b) :
    (∀ t, optimalPos h b x₁₀ x₁f tf t = lienardGInv h b (min x₁₀ x₁f - 1) (-b)
      (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t)) ∧
    Icc (lienardG h b (min x₁₀ x₁f)) (lienardG h b (max x₁₀ x₁f)) ⊆
      Icc (lienardG h b (min x₁₀ x₁f - 1)) (lienardG h b (-b)) := by
  have hsm := strictMonoOn_lienardG_Iic hb hh hh_pos
  refine ⟨fun t ↦ by rw [optimalPos_def, ite_eq_right_iff.mpr fun h ↦ by linarith],
    Icc_subset_Icc
      (hsm.monotoneOn (show min x₁₀ x₁f - 1 ≤ -b by linarith [min_le_left x₁₀ x₁f])
        (min_le_iff.mpr (Or.inl h1)) (by linarith))
      (hsm.monotoneOn (max_le h1 h2) self_mem_Iic (max_le h1 h2))⟩

/-- Linear evolution `g(x₁(t)) = C₀ + C₁ t` along `optimalPos` on `[0, t_f]`. -/
theorem lienardG_optimalPos {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    lienardG h b (optimalPos h b x₁₀ x₁f tf t) =
      elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t := by
  have hy := target_mem_Icc_endpoints hb hh hh_pos hbranch htf ht
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hop, hsub⟩ := optimalPos_pos_sub (tf := tf) hb hh hh_pos h1 h2
    rw [hop]
    exact lienardG_lienardGInv hb hh hh_pos (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁f]⟩)
      (hsub hy)
  · obtain ⟨hop, hsub⟩ := optimalPos_neg_sub (tf := tf) hb hh hh_pos h1 h2
    rw [hop]
    exact lienardG_lienardGInv hb hh hh_pos (Or.inr ⟨by linarith [min_le_left x₁₀ x₁f], le_rfl⟩)
      (hsub hy)

theorem optimalPos_mem_Icc {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    optimalPos h b x₁₀ x₁f tf t ∈ Icc (min x₁₀ x₁f) (max x₁₀ x₁f) := by
  have hy := target_mem_Icc_endpoints hb hh hh_pos hbranch htf ht
  have hg := lienardG_optimalPos hb hh hh_pos hbranch htf ht
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hop, hsub⟩ := optimalPos_pos_sub (tf := tf) hb hh hh_pos h1 h2
    have hmem := hop t ▸ lienardGInv_mem_Icc hb hh hh_pos
      (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁f]⟩) (hsub hy)
    have hsm := strictMonoOn_lienardG_Ici hb hh hh_pos
    exact ⟨(hsm.le_iff_le (le_min h1 h2) hmem.1).mp (hg ▸ hy.1),
      (hsm.le_iff_le hmem.1 (le_max_iff.mpr (Or.inl h1))).mp (hg ▸ hy.2)⟩
  · obtain ⟨hop, hsub⟩ := optimalPos_neg_sub (tf := tf) hb hh hh_pos h1 h2
    have hmem := hop t ▸ lienardGInv_mem_Icc hb hh hh_pos
      (Or.inr ⟨by linarith [min_le_left x₁₀ x₁f], le_rfl⟩) (hsub hy)
    have hsm := strictMonoOn_lienardG_Iic hb hh hh_pos
    exact ⟨(hsm.le_iff_le (min_le_iff.mpr (Or.inl h1)) hmem.2).mp (hg ▸ hy.1),
      (hsm.le_iff_le hmem.2 (max_le h1 h2)).mp (hg ▸ hy.2)⟩

theorem optimalPos_eq_of_lienardG_eq {h : ℝ → ℝ} {b x₁₀ x₁f tf t x : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) (hx : x ∈ Icc (min x₁₀ x₁f) (max x₁₀ x₁f))
    (hg : lienardG h b x = elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t) :
    optimalPos h b x₁₀ x₁f tf t = x := by
  have hbr_mm : (b ≤ min x₁₀ x₁f ∧ min x₁₀ x₁f ≤ max x₁₀ x₁f) ∨
      (min x₁₀ x₁f ≤ max x₁₀ x₁f ∧ max x₁₀ x₁f ≤ -b) :=
    hbranch.imp (fun ⟨h1, h2⟩ ↦ ⟨le_min h1 h2, min_le_max⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨min_le_max, max_le h1 h2⟩)
  exact (strictMonoOn_lienardG_Icc_branch hb hh hh_pos hbr_mm).injOn
    (optimalPos_mem_Icc hb hh hh_pos hbranch htf ht) hx
    ((lienardG_optimalPos hb hh hh_pos hbranch htf ht).trans hg.symm)

/-- Initial boundary condition `optimalPos h b x₁₀ x₁f tf 0 = x₁₀`. -/
theorem optimalPos_zero {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalPos h b x₁₀ x₁f tf 0 = x₁₀ :=
  optimalPos_eq_of_lienardG_eq hb hh hh_pos hbranch htf ⟨le_rfl, htf.le⟩
    ⟨min_le_left _ _, le_max_left _ _⟩ (by rw [mul_zero, add_zero, elConstC0_apply])

/-- Terminal boundary condition `optimalPos h b x₁₀ x₁f tf tf = x₁f`. -/
theorem optimalPos_tf {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalPos h b x₁₀ x₁f tf tf = x₁f :=
  optimalPos_eq_of_lienardG_eq hb hh hh_pos hbranch htf ⟨htf.le, le_rfl⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
    (by rw [elConstC0_apply, elConstC1_apply]; field_simp [htf.ne']; ring)

/-- Constant rest trajectory `optimalPos h b x₁₀ x₁₀ tf t = x₁₀` when endpoints coincide. -/
theorem optimalPos_const_of_eq {h : ℝ → ℝ} {b x₁₀ tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hx : b ≤ x₁₀ ∨ x₁₀ ≤ -b) :
    optimalPos h b x₁₀ x₁₀ tf t = x₁₀ := by
  rw [optimalPos_def, elConstC1_self, zero_mul, add_zero, elConstC0_apply]
  rcases hx with h1 | h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hb.trans_le h1).le h]
    exact lienardGInv_lienardG hb hh hh_pos (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁₀]⟩)
      ⟨h1, by linarith [le_max_left x₁₀ x₁₀]⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
    exact lienardGInv_lienardG hb hh hh_pos (Or.inr ⟨by linarith [min_le_left x₁₀ x₁₀], le_rfl⟩)
      ⟨by linarith [min_le_left x₁₀ x₁₀], h1⟩

theorem optimalPos_neg {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    optimalPos h b (-x₁₀) (-x₁f) tf t = -optimalPos h b x₁₀ x₁f tf t := by
  have hbr_neg : (b ≤ -x₁₀ ∧ b ≤ -x₁f) ∨ (-x₁₀ ≤ -b ∧ -x₁f ≤ -b) :=
    hbranch.elim (fun _ ↦ Or.inr ⟨by linarith, by linarith⟩)
      (fun _ ↦ Or.inl ⟨by linarith, by linarith⟩)
  have hmem := optimalPos_mem_Icc hb hh hh_pos hbranch htf ht
  refine optimalPos_eq_of_lienardG_eq hb hh hh_pos hbr_neg htf ht
    (by rw [min_neg_neg, max_neg_neg]; exact ⟨neg_le_neg hmem.2, neg_le_neg hmem.1⟩) ?_
  rw [lienardG_neg, lienardG_optimalPos hb hh hh_pos hbranch htf ht, elConstC0_neg, elConstC1_neg]
  ring

theorem continuousOn_optimalPos {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    ContinuousOn (optimalPos h b x₁₀ x₁f tf) (Icc 0 tf) := by
  have haff : Continuous (fun t ↦ elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hy : ∀ (t : ℝ), t ∈ Icc 0 tf →
      elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t ∈
        Icc (lienardG h b (min x₁₀ x₁f)) (lienardG h b (max x₁₀ x₁f)) := fun t ht ↦
    target_mem_Icc_endpoints hb hh hh_pos hbranch htf ht
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hop, hsub⟩ := optimalPos_pos_sub (tf := tf) hb hh hh_pos h1 h2
    rw [funext hop]
    exact (continuousOn_lienardGInv hb hh hh_pos
      (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁f]⟩)).comp haff.continuousOn
      fun t ht ↦ hsub (hy t ht)
  · obtain ⟨hop, hsub⟩ := optimalPos_neg_sub (tf := tf) hb hh hh_pos h1 h2
    rw [funext hop]
    exact (continuousOn_lienardGInv hb hh hh_pos
      (Or.inr ⟨by linarith [min_le_left x₁₀ x₁f], le_rfl⟩)).comp haff.continuousOn
      fun t ht ↦ hsub (hy t ht)

theorem optimalPos_abs_gt_of_strict {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    b < |optimalPos h b x₁₀ x₁f tf t| := by
  have hmem := optimalPos_mem_Icc hb hh hh_pos
    (hbranch.imp (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩) (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩)) htf ht
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpos : b < optimalPos h b x₁₀ x₁f tf t := (lt_min h1 h2).trans_le hmem.1
    rwa [abs_of_pos (hb.trans hpos)]
  · have hneg : optimalPos h b x₁₀ x₁f tf t < -b := hmem.2.trans_lt (max_lt h1 h2)
    rw [abs_of_neg (by linarith)]; linarith

private lemma hasDerivAt_affine_const_mul (C₀ C₁ t : ℝ) :
    HasDerivAt (fun s ↦ C₀ + C₁ * s) C₁ t :=
  (((hasDerivAt_id' t).const_mul C₁).const_add C₀).congr_deriv (by simp)

private lemma optimalPos_target_mem_Ioo_ambient {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    (b ≤ x₁₀ ∧ b ≤ x₁f ∧ (optimalPos h b x₁₀ x₁f tf = fun s ↦
      lienardGInv h b b (max x₁₀ x₁f + 1) (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * s)) ∧
      elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t ∈
        Ioo (lienardG h b b) (lienardG h b (max x₁₀ x₁f + 1))) ∨
    (x₁₀ ≤ -b ∧ x₁f ≤ -b ∧ (optimalPos h b x₁₀ x₁f tf = fun s ↦
      lienardGInv h b (min x₁₀ x₁f - 1) (-b)
        (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * s)) ∧
      elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * t ∈
        Ioo (lienardG h b (min x₁₀ x₁f - 1)) (lienardG h b (-b))) := by
  have hy := target_mem_Icc_endpoints hb hh hh_pos
    (hbranch.imp (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩) (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩)) htf ht
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hop, _⟩ := optimalPos_pos_sub (tf := tf) hb hh hh_pos h1.le h2.le
    have hsm := strictMonoOn_lienardG_Ici hb hh hh_pos
    refine Or.inl ⟨h1.le, h2.le, funext hop,
      (hsm self_mem_Ici (le_min h1.le h2.le) (lt_min h1 h2)).trans_le hy.1,
      hy.2.trans_lt (hsm (le_max_iff.mpr (Or.inl h1.le))
        (show b ≤ max x₁₀ x₁f + 1 by linarith [le_max_left x₁₀ x₁f]) (by linarith))⟩
  · obtain ⟨hop, _⟩ := optimalPos_neg_sub (tf := tf) hb hh hh_pos h1.le h2.le
    have hsm := strictMonoOn_lienardG_Iic hb hh hh_pos
    refine Or.inr ⟨h1.le, h2.le, funext hop,
      (hsm (show min x₁₀ x₁f - 1 ≤ -b by linarith [min_le_left x₁₀ x₁f])
        (min_le_iff.mpr (Or.inl h1.le)) (by linarith)).trans_le hy.1,
      hy.2.trans_lt (hsm (max_le h1.le h2.le) self_mem_Iic (max_lt h1 h2))⟩

/-- Time derivative `x₁'(t) = C₁ / √(h(x₁(t)))` of `optimalPos` on `[0, t_f]`. -/
theorem hasDerivAt_optimalPos {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    HasDerivAt (optimalPos h b x₁₀ x₁f tf)
      (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t))) t := by
  have haff := hasDerivAt_affine_const_mul (elConstC0 h b x₁₀) (elConstC1 h b x₁₀ x₁f tf) t
  rcases optimalPos_target_mem_Ioo_ambient hb hh hh_pos hbranch htf ht with
    ⟨_, _, heq, hy_ioo⟩ | ⟨_, _, heq, hy_ioo⟩
  · have hd := (hasDerivAt_lienardGInv hb hh heven hh_pos
      (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁f]⟩) hy_ioo).comp t haff
    change HasDerivAt (fun s ↦ lienardGInv h b b (max x₁₀ x₁f + 1)
      (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * s)) _ t at hd
    rw [inv_mul_eq_div, ← heq] at hd; exact hd.congr_deriv (by rw [heq])
  · have hd := (hasDerivAt_lienardGInv hb hh heven hh_pos
      (Or.inr ⟨by linarith [min_le_left x₁₀ x₁f], le_rfl⟩) hy_ioo).comp t haff
    change HasDerivAt (fun s ↦ lienardGInv h b (min x₁₀ x₁f - 1) (-b)
      (elConstC0 h b x₁₀ + elConstC1 h b x₁₀ x₁f tf * s)) _ t at hd
    rw [inv_mul_eq_div, ← heq] at hd; exact hd.congr_deriv (by rw [heq])

/-- First integral `x₁'(t) √(h(x₁(t))) = C₁` along `optimalPos` on `[0, t_f]`. -/
theorem optimalPos_first_integral {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    deriv (optimalPos h b x₁₀ x₁f tf) t * Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) =
      elConstC1 h b x₁₀ x₁f tf := by
  have hpos : 0 < h (optimalPos h b x₁₀ x₁f tf t) := by
    rw [even_eq_abs heven]; exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh hh_pos hbranch htf ht)
  rw [(hasDerivAt_optimalPos hb hh heven hh_pos hbranch htf ht).deriv,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']

/-- General Liénard endpoint velocities `C₁ / √(h(x₁₀))` and `C₁ / √(h(x₁f))` along `optimalPos`. -/
theorem optimalPos_endpoint_vel {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    deriv (optimalPos h b x₁₀ x₁f tf) 0 = elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁₀) ∧
      deriv (optimalPos h b x₁₀ x₁f tf) tf = elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁f) := by
  have hbr_le : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b) :=
    hbranch.imp (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩) (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩)
  exact ⟨by rw [(hasDerivAt_optimalPos hb hh heven hh_pos hbranch htf ⟨le_rfl, htf.le⟩).deriv,
      optimalPos_zero hb hh hh_pos hbr_le htf],
    by rw [(hasDerivAt_optimalPos hb hh heven hh_pos hbranch htf ⟨htf.le, le_rfl⟩).deriv,
      optimalPos_tf hb hh hh_pos hbr_le htf]⟩

private lemma contDiff_vanDerPolDamping : ContDiff ℝ 1 ODE.vanDerPolDamping := by
  rw [show ODE.vanDerPolDamping = fun x : ℝ ↦ x ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
  exact (contDiff_id.pow 2).sub contDiff_const

/-- Repaired van der Pol endpoint velocities (source line 345): `C₁ / √(x₁₀² - 1)` and
`C₁ / √(x₁f² - 1)`. -/
theorem optimalPos_endpoint_vel_vanDerPol {x₁₀ x₁f tf : ℝ}
    (hbranch : (1 < x₁₀ ∧ 1 < x₁f) ∨ (x₁₀ < -1 ∧ x₁f < -1)) (htf : 0 < tf) :
    deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf) 0 =
        elConstC1 ODE.vanDerPolDamping 1 x₁₀ x₁f tf / Real.sqrt (x₁₀ ^ 2 - 1) ∧
      deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf) tf =
        elConstC1 ODE.vanDerPolDamping 1 x₁₀ x₁f tf / Real.sqrt (x₁f ^ 2 - 1) := by
  have h := optimalPos_endpoint_vel zero_lt_one contDiff_vanDerPolDamping.continuous
    (fun x ↦ by simp [ODE.vanDerPolDamping_apply])
    (fun s hs ↦ by rw [ODE.vanDerPolDamping_apply]; nlinarith) hbranch htf
  simpa only [ODE.vanDerPolDamping_apply] using h

theorem strictMono_or_strictAnti_optimalPos {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    (x₁₀ < x₁f → StrictMonoOn (optimalPos h b x₁₀ x₁f tf) (Icc 0 tf)) ∧
      (x₁f < x₁₀ → StrictAntiOn (optimalPos h b x₁₀ x₁f tf) (Icc 0 tf)) := by
  have hbr_le : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b) :=
    hbranch.imp (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩) (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩)
  have hcont := continuousOn_optimalPos hb hh hh_pos hbr_le htf
  have hsm_g : ∀ u v : ℝ, u < v → ((b ≤ u ∧ b ≤ v) ∨ (u ≤ -b ∧ v ≤ -b)) →
      lienardG h b u < lienardG h b v := fun u v huv hbnd ↦ hbnd.elim
    (fun ⟨hu, _⟩ ↦ strictMonoOn_lienardG_Ici hb hh hh_pos hu (hu.trans huv.le) huv)
    (fun ⟨_, hv⟩ ↦ strictMonoOn_lienardG_Iic hb hh hh_pos (huv.le.trans hv) hv huv)
  have hsq : ∀ t ∈ Icc 0 tf, 0 < Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) := fun t ht ↦
    Real.sqrt_pos.mpr (by rw [even_eq_abs heven]
                          exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh hh_pos hbranch htf ht))
  refine ⟨fun hlt ↦ strictMonoOn_of_deriv_pos (convex_Icc 0 tf) hcont fun t ht ↦ ?_,
      fun hlt ↦ strictAntiOn_of_deriv_neg (convex_Icc 0 tf) hcont fun t ht ↦ ?_⟩
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_optimalPos hb hh heven hh_pos hbranch htf (Ioo_subset_Icc_self ht)).deriv]
    exact div_pos (div_pos (sub_pos.mpr (hsm_g x₁₀ x₁f hlt hbr_le)) htf)
      (hsq t (Ioo_subset_Icc_self ht))
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_optimalPos hb hh heven hh_pos hbranch htf (Ioo_subset_Icc_self ht)).deriv]
    exact div_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (sub_neg.mpr (hsm_g x₁f x₁₀ hlt (hbr_le.imp And.symm And.symm))) htf)
      (hsq t (Ioo_subset_Icc_self ht))

theorem optimalPos_second_deriv {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    HasDerivAt (deriv (optimalPos h b x₁₀ x₁f tf))
      (-(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
        (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)) t := by
  let x₁ := optimalPos h b x₁₀ x₁f tf
  let C₁ := elConstC1 h b x₁₀ x₁f tf
  have hx1_d := hasDerivAt_optimalPos hb hh.continuous heven hh_pos hbranch htf ht
  have hh_x1_pos : 0 < h (x₁ t) := by
    rw [even_eq_abs heven]
    exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh.continuous hh_pos hbranch htf ht)
  have hsq_pos : 0 < Real.sqrt (h (x₁ t)) := Real.sqrt_pos.mpr hh_x1_pos
  have hcomp_sq := (((hh.differentiable one_ne_zero (x₁ t)).hasDerivAt.comp t hx1_d).sqrt
    hh_x1_pos.ne').inv hsq_pos.ne'
  have hvel_d : HasDerivAt (fun s ↦ C₁ / Real.sqrt (h (x₁ s)))
      (-C₁ ^ 2 * deriv h (x₁ t) / (2 * h (x₁ t) ^ 2)) t := by
    rw [show (fun s ↦ C₁ / Real.sqrt (h (x₁ s))) = fun s ↦ C₁ * (Real.sqrt (h (x₁ s)))⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    refine (hcomp_sq.const_mul C₁).congr_deriv ?_
    have hsq2 : Real.sqrt (h (x₁ t)) ^ 2 = h (x₁ t) := Real.sq_sqrt hh_x1_pos.le
    change C₁ * (-(deriv h (x₁ t) * (C₁ / Real.sqrt (h (x₁ t))) / (2 * Real.sqrt (h (x₁ t)))) /
      Real.sqrt (h (x₁ t)) ^ 2) = -C₁ ^ 2 * deriv h (x₁ t) / (2 * h (x₁ t) ^ 2)
    field_simp [hsq_pos.ne', hh_x1_pos.ne']
    rw [show h (x₁ t) ^ 2 = (Real.sqrt (h (x₁ t)) ^ 2) ^ 2 by rw [hsq2]]; ring
  refine hvel_d.congr_of_eventuallyEq ?_
  have haff_cont : Continuous (fun s ↦ elConstC0 h b x₁₀ + C₁ * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rcases optimalPos_target_mem_Ioo_ambient hb hh.continuous hh_pos hbranch htf ht with
    ⟨_, _, heq, hy_ioo⟩ | ⟨_, _, heq, hy_ioo⟩
  · filter_upwards [haff_cont.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hy_ioo)] with s hs
    have hd := (hasDerivAt_lienardGInv hb hh.continuous heven hh_pos
      (Or.inl ⟨le_rfl, by linarith [le_max_left x₁₀ x₁f]⟩) hs).comp s
      (hasDerivAt_affine_const_mul (elConstC0 h b x₁₀) C₁ s)
    change HasDerivAt (fun r ↦ lienardGInv h b b (max x₁₀ x₁f + 1)
      (elConstC0 h b x₁₀ + C₁ * r)) _ s at hd
    have hval := hd.deriv
    have hdeq : deriv (optimalPos h b x₁₀ x₁f tf) s =
      deriv (fun r ↦ lienardGInv h b b (max x₁₀ x₁f + 1)
        (elConstC0 h b x₁₀ + C₁ * r)) s := congrArg (fun f ↦ deriv f s) heq
    rw [inv_mul_eq_div] at hval
    change deriv (optimalPos h b x₁₀ x₁f tf) s =
      C₁ / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf s))
    rw [hdeq, hval, ← congrFun heq s]
  · filter_upwards [haff_cont.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hy_ioo)] with s hs
    have hd := (hasDerivAt_lienardGInv hb hh.continuous heven hh_pos
      (Or.inr ⟨by linarith [min_le_left x₁₀ x₁f], le_rfl⟩) hs).comp s
      (hasDerivAt_affine_const_mul (elConstC0 h b x₁₀) C₁ s)
    change HasDerivAt (fun r ↦ lienardGInv h b (min x₁₀ x₁f - 1) (-b)
      (elConstC0 h b x₁₀ + C₁ * r)) _ s at hd
    have hval := hd.deriv
    have hdeq : deriv (optimalPos h b x₁₀ x₁f tf) s =
      deriv (fun r ↦ lienardGInv h b (min x₁₀ x₁f - 1) (-b)
        (elConstC0 h b x₁₀ + C₁ * r)) s := congrArg (fun f ↦ deriv f s) heq
    rw [inv_mul_eq_div] at hval
    change deriv (optimalPos h b x₁₀ x₁f tf) s =
      C₁ / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf s))
    rw [hdeq, hval, ← congrFun heq s]

/-- `optimalPos` solves the Liénard reduced Euler–Lagrange equation
`2 h(x₁) x₁'' + h'(x₁) (x₁')² = 0` on `[0, t_f]`. -/
theorem optimalPos_satisfies_EL {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    2 * h (optimalPos h b x₁₀ x₁f tf t) * deriv (deriv (optimalPos h b x₁₀ x₁f tf)) t +
      deriv h (optimalPos h b x₁₀ x₁f tf t) * deriv (optimalPos h b x₁₀ x₁f tf) t ^ 2 = 0 := by
  have hd1 := (hasDerivAt_optimalPos hb hh.continuous heven hh_pos hbranch htf ht).deriv
  have hd2 := (optimalPos_second_deriv hb hh heven hh_pos hbranch htf ht).deriv
  have hh_pos_t : 0 < h (optimalPos h b x₁₀ x₁f tf t) := by
    rw [even_eq_abs heven]
    exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh.continuous hh_pos hbranch htf ht)
  rw [hd1, hd2]; field_simp [hh_pos_t.ne']; rw [Real.sq_sqrt hh_pos_t.le]; ring

/-- Specialization of `optimalPos_satisfies_EL` to the van der Pol oscillator. -/
theorem optimalPos_satisfies_EL_vanDerPol {x₁₀ x₁f tf t : ℝ}
    (hbranch : (1 < x₁₀ ∧ 1 < x₁f) ∨ (x₁₀ < -1 ∧ x₁f < -1))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    ((optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf t) ^ 2 - 1) *
        deriv (deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf)) t +
      optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf t *
        deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf) t ^ 2 = 0 := by
  have hel := optimalPos_satisfies_EL zero_lt_one contDiff_vanDerPolDamping
    (fun x ↦ by simp [ODE.vanDerPolDamping_apply])
    (fun s hs ↦ by rw [ODE.vanDerPolDamping_apply]; nlinarith) hbranch htf ht
  have hdh : ∀ x, deriv ODE.vanDerPolDamping x = 2 * x := fun x ↦ by
    rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
    exact (((hasDerivAt_pow 2 x).sub_const 1).congr_deriv (by ring)).deriv
  rw [ODE.vanDerPolDamping_apply, hdh] at hel; linarith

/-- Converse of the first integral (`\eqref{eq:first-integ-lienard}`): any `C²` solution to
`2 h(x₁) x₁'' + h'(x₁) (x₁')² = 0` with `h(x₁(t)) > 0` on `(0, t_f)` has constant
`x₁'(t) √(h(x₁(t)))` on `(0, t_f)`. -/
theorem first_integral_const_of_EL {h x₁ x₁' x₁'' : ℝ → ℝ} {tf : ℝ}
    (hh : ContDiff ℝ 1 h)
    (hx1 : ∀ t ∈ Ioo 0 tf, HasDerivAt x₁ (x₁' t) t)
    (hx1' : ∀ t ∈ Ioo 0 tf, HasDerivAt x₁' (x₁'' t) t)
    (hh_pos : ∀ t ∈ Ioo 0 tf, 0 < h (x₁ t))
    (hel : ∀ t ∈ Ioo 0 tf, 2 * h (x₁ t) * x₁'' t + deriv h (x₁ t) * x₁' t ^ 2 = 0) :
    ∀ s ∈ Ioo 0 tf, ∀ t ∈ Ioo 0 tf,
      x₁' s * Real.sqrt (h (x₁ s)) = x₁' t * Real.sqrt (h (x₁ t)) := by
  let φ : ℝ → ℝ := fun t ↦ x₁' t * Real.sqrt (h (x₁ t))
  have hdiff : DifferentiableOn ℝ φ (Ioo 0 tf) := fun t ht ↦
    ((hx1' t ht).mul (((hh.differentiable one_ne_zero (x₁ t)).hasDerivAt.comp t
      (hx1 t ht)).sqrt (hh_pos t ht).ne')).differentiableAt.differentiableWithinAt
  have hderiv0 : (Ioo 0 tf).EqOn (deriv φ) 0 := fun t ht ↦ by
    have hprod := (hx1' t ht).mul (((hh.differentiable one_ne_zero (x₁ t)).hasDerivAt.comp t
      (hx1 t ht)).sqrt (hh_pos t ht).ne')
    have hsq_pos : 0 < Real.sqrt (h (x₁ t)) := Real.sqrt_pos.mpr (hh_pos t ht)
    have hzero : x₁'' t * Real.sqrt (h (x₁ t)) +
        x₁' t * (deriv h (x₁ t) * x₁' t / (2 * Real.sqrt (h (x₁ t)))) = 0 := by
      field_simp [hsq_pos.ne']
      calc x₁'' t * Real.sqrt (h (x₁ t)) ^ 2 * 2 + x₁' t ^ 2 * deriv h (x₁ t)
          = 2 * h (x₁ t) * x₁'' t + deriv h (x₁ t) * x₁' t ^ 2 := by
            rw [Real.sq_sqrt (hh_pos t ht).le]; ring
        _ = 0 := hel t ht
        _ = Real.sqrt (h (x₁ t)) * 2 * 0 := by ring
    have hφ : φ = (x₁' * fun y ↦ Real.sqrt ((h ∘ x₁) y)) := rfl
    change deriv φ t = 0
    rw [hφ, hprod.deriv]
    simpa [Function.comp_def] using hzero
  exact fun s hs t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0 hs ht

/-- Optimal driving force `F_EL` along the Euler–Lagrange trajectory (repaired line 555:
`-C₁² h'(x₁)/(2 h(x₁)²) + μ C₁ √(h(x₁)) + V'(x₁)`). -/
noncomputable def optimalELForce (μ : ℝ) (h V : ℝ → ℝ) (C₁ x₁ : ℝ) : ℝ :=
  -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) + μ * C₁ * Real.sqrt (h x₁) + deriv V x₁
theorem optimalELForce_def (μ : ℝ) (h V : ℝ → ℝ) (C₁ x₁ : ℝ) :
    optimalELForce μ h V C₁ x₁ =
      -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) + μ * C₁ * Real.sqrt (h x₁) + deriv V x₁ := by
  unfold optimalELForce; rfl
@[simp, grind =] theorem optimalELForce_apply (μ : ℝ) (h V : ℝ → ℝ) (C₁ x₁ : ℝ) :
    optimalELForce μ h V C₁ x₁ =
      -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) + μ * C₁ * Real.sqrt (h x₁) + deriv V x₁ := by
  unfold optimalELForce; rfl
theorem optimalELForce_const (μ : ℝ) (h V : ℝ → ℝ) (x₁ : ℝ) :
    optimalELForce μ h V 0 x₁ = deriv V x₁ := by rw [optimalELForce_apply]; ring
theorem optimalELForce_vanDerPol (μ C₁ x₁ : ℝ) :
    optimalELForce μ ODE.vanDerPolDamping ODE.vanDerPolPotential C₁ x₁ =
      -C₁ ^ 2 * x₁ / (x₁ ^ 2 - 1) ^ 2 + μ * C₁ * Real.sqrt (x₁ ^ 2 - 1) + x₁ := by
  rw [optimalELForce_apply, ODE.vanDerPolDamping_apply, ODE.deriv_vanDerPolPotential]
  have hdh : deriv ODE.vanDerPolDamping x₁ = 2 * x₁ := by
    rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
    exact (((hasDerivAt_pow 2 x₁).sub_const 1).congr_deriv (by ring)).deriv
  rw [hdh, show -C₁ ^ 2 * (2 * x₁) / (2 * (x₁ ^ 2 - 1) ^ 2) = -C₁ ^ 2 * x₁ / (x₁ ^ 2 - 1) ^ 2 from
    by rw [show -C₁ ^ 2 * (2 * x₁) = 2 * (-C₁ ^ 2 * x₁) by ring, mul_div_mul_left _ _ two_ne_zero]]

/-- Closed-form phase-plane trajectory `(x₁(t), C₁ / √(h(x₁(t))))` along the EL path. -/
noncomputable def optimalELTraj (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ODE.vec2 (optimalPos h b x₁₀ x₁f tf t)
    (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)))
theorem optimalELTraj_def (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalELTraj h b x₁₀ x₁f tf t =
      ODE.vec2 (optimalPos h b x₁₀ x₁f tf t)
        (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t))) := by
  unfold optimalELTraj; rfl
@[simp, grind =] theorem optimalELTraj_apply (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalELTraj h b x₁₀ x₁f tf t =
      ODE.vec2 (optimalPos h b x₁₀ x₁f tf t)
        (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t))) := by
  unfold optimalELTraj; rfl

theorem optimalELTraj_zero {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalELTraj h b x₁₀ x₁f tf 0 =
      ODE.vec2 x₁₀ (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁₀)) := by
  rw [optimalELTraj_apply, optimalPos_zero hb hh hh_pos hbranch htf]

theorem optimalELTraj_tf {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalELTraj h b x₁₀ x₁f tf tf =
      ODE.vec2 x₁f (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁f)) := by
  rw [optimalELTraj_apply, optimalPos_tf hb hh hh_pos hbranch htf]

/-- `optimalELTraj` driven by `optimalELForce` is an admissible `IsDrivenLienardTraj` on
`[0, t_f]` for strictly dissipative same-branch endpoints. -/
theorem isDrivenLienardTraj_optimalELTraj {μ : ℝ} {h V : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V) (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b))
    (htf : 0 < tf) :
    IsDrivenLienardTraj μ h V
      (fun t ↦ optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))
      tf (optimalELTraj h b x₁₀ x₁f tf) := by
  have hbr_le : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b) :=
    hbranch.imp (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩) (fun h12 ↦ ⟨h12.1.le, h12.2.le⟩)
  have hx1_cont := continuousOn_optimalPos hb hh.continuous hh_pos hbr_le htf
  have hh_pos_t : ∀ t ∈ Icc 0 tf, 0 < h (optimalPos h b x₁₀ x₁f tf t) := fun t ht ↦ by
    rw [even_eq_abs heven]
    exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh.continuous hh_pos hbranch htf ht)
  have hx_cont : ContinuousOn (optimalELTraj h b x₁₀ x₁f tf) (Icc 0 tf) := by
    rw [ODE.continuousOn_iff_coord]
    exact ⟨hx1_cont, continuousOn_const.div
      (Real.continuous_sqrt.comp hh.continuous |>.comp_continuousOn hx1_cont)
      fun t ht ↦ (Real.sqrt_pos.mpr (hh_pos_t t ht)).ne'⟩
  have hF_cont : ContinuousOn
      (fun t ↦ optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))
      (Icc 0 tf) :=
    (((continuousOn_const.mul (hh.continuous_deriv_one.comp_continuousOn hx1_cont)).div
      (continuousOn_const.mul ((hh.continuous.comp_continuousOn hx1_cont).pow 2))
      fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh_pos_t t ht).ne')).add
      (continuousOn_const.mul
        (Real.continuous_sqrt.comp hh.continuous |>.comp_continuousOn hx1_cont))).add
      (hV.continuous_deriv_one.comp_continuousOn hx1_cont)
  refine IsDrivenLienardTraj.of_continuousOn htf.le hh.continuous hx_cont hF_cont fun t ht ↦ ?_
  have ht_icc := Ioo_subset_Icc_self ht
  rw [← ODE.vec2_eta (ODE.drivenLienardField μ h V _), ODE.hasDerivAt_iff_coord]
  refine ⟨by
      simpa only [optimalELTraj_apply, ODE.vec2_zero, ODE.drivenLienardField_zero_coord,
        ODE.vec2_one] using hasDerivAt_optimalPos hb hh.continuous heven hh_pos hbranch htf ht_icc,
    ?_⟩
  have heq_d :
      (fun s ↦ elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf s))) =ᶠ[𝓝 t]
      deriv (optimalPos h b x₁₀ x₁f tf) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hasDerivAt_optimalPos hb hh.continuous heven hh_pos hbranch htf
      (Ioo_subset_Icc_self hs)).deriv.symm
  refine ((optimalPos_second_deriv hb hh heven hh_pos hbranch htf
    ht_icc).congr_of_eventuallyEq heq_d).congr_deriv ?_
  simp only [ODE.drivenLienardField_one_coord, optimalELTraj_apply, ODE.vec2_zero, ODE.vec2_one,
    optimalELForce_apply]
  have hsq_pos : 0 < Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) :=
    Real.sqrt_pos.mpr (hh_pos_t t ht_icc)
  have hsq2 := Real.sq_sqrt (hh_pos_t t ht_icc).le
  field_simp [hsq_pos.ne', (hh_pos_t t ht_icc).ne']
  let C := elConstC1 h b x₁₀ x₁f tf; let H := h (optimalPos h b x₁₀ x₁f tf t)
  let S := Real.sqrt H; let dH := deriv h (optimalPos h b x₁₀ x₁f tf t)
  let dV := deriv V (optimalPos h b x₁₀ x₁f tf t)
  change -(C ^ 2 * dH * S) = 2 * H ^ 2 * (-(C * H * μ) - S * dV) +
    S * (C * (-(C * dH) + 2 * H ^ 2 * μ * S) + 2 * H ^ 2 * dV)
  have hS2 : S ^ 2 = H := hsq2
  calc -(C ^ 2 * dH * S)
      = 2 * H ^ 2 * (-(C * H * μ) - S * dV) +
          S * (C * (-(C * dH) + 2 * H ^ 2 * μ * S) + 2 * H ^ 2 * dV) -
        2 * μ * C * H ^ 2 * (S ^ 2 - H) := by ring
    _ = _ := by rw [hS2]; ring

/-- Constant Euler–Lagrange rest path `optimalELTraj h b x₁₀ x₁₀ tf` driven by `F(t) = V'(x₁₀)`
is an admissible `IsDrivenLienardTraj` on `[0, t_f]` (including at `x₁₀ = ±b`). -/
theorem isDrivenLienardTraj_optimalELTraj_const {μ : ℝ} {h V : ℝ → ℝ} {b x₁₀ tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hx : b ≤ x₁₀ ∨ x₁₀ ≤ -b) (htf : 0 < tf) :
    IsDrivenLienardTraj μ h V (fun _ ↦ deriv V x₁₀) tf (optimalELTraj h b x₁₀ x₁₀ tf) := by
  have htraj : optimalELTraj h b x₁₀ x₁₀ tf = fun _ ↦ ODE.vec2 x₁₀ 0 := funext fun t ↦ by
    rw [optimalELTraj_apply, optimalPos_const_of_eq hb hh hh_pos hx, elConstC1_self, zero_div]
  rw [htraj]
  refine IsDrivenLienardTraj.of_continuousOn htf.le hh continuousOn_const continuousOn_const
    fun t _ ↦ (hasDerivAt_const t (ODE.vec2 x₁₀ 0)).congr_deriv ?_
  rw [ODE.vec2_ext_iff]; simp

/-- Non-conservative work `W_nc = μ C₁² t_f` along `optimalELTraj`. -/
theorem nonConservativeWork_optimalELTraj {μ : ℝ} {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    nonConservativeWork μ h tf (optimalELTraj h b x₁₀ x₁f tf) =
      μ * elConstC1 h b x₁₀ x₁f tf ^ 2 * tf := by
  rw [nonConservativeWork_apply]
  have hint_eq : EqOn
      (fun t ↦ h (optimalELTraj h b x₁₀ x₁f tf t 0) * optimalELTraj h b x₁₀ x₁f tf t 1 ^ 2)
      (fun _ ↦ elConstC1 h b x₁₀ x₁f tf ^ 2) (uIcc 0 tf) := fun t ht ↦ by
    rw [uIcc_of_le htf.le] at ht
    have hpos : 0 < h (optimalPos h b x₁₀ x₁f tf t) := by
      rw [even_eq_abs heven]
      exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh hh_pos hbranch htf ht)
    simp only [optimalELTraj_apply, ODE.vec2_zero, ODE.vec2_one]
    rw [div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
  rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]; ring

/-- Repaired `\eqref{eq:Wnc-min}` (line 405 without spurious factor `4`):
`W_nc = μ [g(x₁f) - g(x₁₀)]² / t_f`. -/
theorem nonConservativeWork_optimalELTraj_eq {μ : ℝ} {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    nonConservativeWork μ h tf (optimalELTraj h b x₁₀ x₁f tf) =
      μ * (lienardG h b x₁f - lienardG h b x₁₀) ^ 2 / tf := by
  rw [nonConservativeWork_optimalELTraj hb hh heven hh_pos hbranch htf, elConstC1_apply]
  field_simp [htf.ne']

end OptimalTrajectory

end Papers.arxiv_2407_03435
