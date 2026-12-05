module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.GuardPocketLemmas

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Guard-Sliding Deformation (`Γ* → Γ`)

This module formalizes the continuous sliding deformation of Section 6 (`main.tex:574-605`),
without any general-position assumption:

* `guarding_replace_guard_isOptimal`: replacing a single guard `Γ.guards i` by a guard `g'` that
  covers all points not covered by the remaining guards preserves `IsOptimal`.
* `slide_guard_to_touch`: slides a maximal guard `g = Γ.guards i` along a canonical edge/extension
  direction `w` (`cross u w < 0`, `cross v w < 0`) until its maximal covered arc starts at
  `b_cut ∈ Ioo g.startParam g.endParam`, preserving optimality, maximality, `OnEdgeOrExtLine`,
  strict sign invariants `cross u' w < 0 ∧ cross v' w < 0`, `Real.pi < coveringAngle < 2 * Real.pi`,
  boundary-in-arc inclusion, and therefore `GuardInvariants`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Replacing one guard in an optimal guarding -/

/-- Replacing `Γ.guards i` by `g'` yields an optimal guarding whenever every point of
`(Γ.guards i).arc` is covered either by `g'` or by some other guard `j ≠ i`. -/
theorem guarding_replace_guard_isOptimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal) (i : Fin m)
    (g' : ContiguousGuard poly)
    (hcov : ∀ x ∈ (Γ.guards i).arc, x ∈ g'.arc ∨ ∃ j : Fin m, j ≠ i ∧ x ∈ (Γ.guards j).arc) :
    ∃ Γ' : ContiguousGuarding poly m,
      Γ'.IsOptimal ∧ Γ'.guards i = g' ∧ ∀ j : Fin m, j ≠ i → Γ'.guards j = Γ.guards j := by
  classical
  let Γ' : ContiguousGuarding poly m :=
    { guards := Function.update Γ.guards i g'
      covers_boundary := fun x hx => by
        obtain ⟨k, hk⟩ := Γ.covers_boundary x hx
        by_cases hki : k = i
        · subst hki
          rcases hcov x hk with hg' | ⟨j, hji, hj⟩
          · exact ⟨k, by simp [hg']⟩
          · exact ⟨j, by simp [Function.update_of_ne hji, hj]⟩
        · exact ⟨k, by simp [Function.update_of_ne hki, hk]⟩ }
  refine ⟨Γ', ?_, by simp [Γ'], fun j hji => by simp [Γ', Function.update_of_ne hji]⟩
  rw [ContiguousGuarding.isOptimal_iff] at hopt ⊢
  exact hopt

/-- Removing guard `j` from an optimal guarding is impossible, so `(Γ.guards j).arc` cannot be
covered by the remaining guards. -/
theorem not_arc_subset_other_guards_of_isOptimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal) (j : Fin m)
    (hcov : ∀ x ∈ (Γ.guards j).arc, ∃ k : Fin m, k ≠ j ∧ x ∈ (Γ.guards k).arc) :
    False := by
  have hmin := isMinimal_of_isOptimal hopt
  obtain ⟨x, hxbd, hxnot⟩ := (ContiguousGuarding.isMinimal_iff.mp hmin) j
  obtain ⟨k, hk⟩ := Γ.covers_boundary x hxbd
  have hkj : k = j := by_contra fun hne => hxnot k hne hk
  obtain ⟨k', hk'ne, hk'⟩ := hcov x (hkj ▸ hk)
  exact hxnot k' hk'ne hk'

/-! ### Helper: `cross u v < 0 ↔ Real.pi < ccwAngle0 u v ∧ ccwAngle0 u v < 2 * Real.pi` -/

theorem cross_neg_iff_pi_lt_ccwAngle0 {u v : ℂ} (hu : u ≠ 0) :
    cross u v < 0 ↔ Real.pi < ccwAngle0 u v ∧ ccwAngle0 u v < 2 * Real.pi := by
  have him_div : (v / u).im = cross u v / Complex.normSq u := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [cross_eq_re_im]; ring
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  constructor
  · intro hcr
    have him : (v / u).im < 0 := by rw [him_div]; exact div_neg_of_neg_of_pos hcr hns
    have harg : (v / u).arg < 0 := Complex.arg_neg_iff.mpr him
    rw [ccwAngle0_eq]; split_ifs with h
    · linarith
    · exact ⟨by linarith [Complex.neg_pi_lt_arg (v / u)], by linarith⟩
  · rintro ⟨hpi, _⟩
    rw [ccwAngle0_eq] at hpi
    have harg : (v / u).arg < 0 := by
      split_ifs at hpi with h
      · linarith [Complex.arg_le_pi (v / u)]
      · linarith
    have him : (v / u).im < 0 := Complex.arg_neg_iff.mp harg
    rw [him_div] at him
    exact (div_neg_iff.mp him).elim
      (fun h => absurd hns (not_lt.mpr h.2.le)) (fun h => h.1)

/-! ### Continuous Guard-Sliding Deformation (`slide_guard_to_touch`) -/

/-- **Continuous guard-sliding lemma**: slides a maximal guard `g = Γ.guards i` along a canonical
edge/extension direction `w` (satisfying `cross u w < 0` and `cross v w < 0`) until its maximal
covered arc starts at `b_cut ∈ Ioo g.startParam g.endParam`, preserving optimality, maximality,
`OnEdgeOrExtLine`, the strict cross-product signs, `Real.pi < coveringAngle < 2 * Real.pi`,
boundary-in-arc inclusion, and `GuardInvariants`. -/
theorem slide_guard_to_touch {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m)
    {b_cut : ℝ} (hb_gt : (Γ.guards i).startParam < b_cut)
    (hb_lt : b_cut < (Γ.guards i).endParam)
    (hcov_prefix : ∀ x ∈ boundaryArc poly (Γ.guards i).startParam b_cut,
      ∃ j : Fin m, j ≠ i ∧ x ∈ (Γ.guards j).arc)
    {w : ℂ} (hw : w ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos w)
    (huw : cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) w < 0)
    (hvw : cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) w < 0)
    (hpi : Real.pi < (Γ.guards i).coveringAngle)
    (hbd_arc : (Γ.guards i).pos ∈ poly.boundary ℝ → (Γ.guards i).pos ∈ (Γ.guards i).arc)
    (hmax_i : (Γ.guards i).IsMaximal) :
    ∃ (g' : ContiguousGuard poly) (Γ' : ContiguousGuarding poly m),
      Γ'.IsOptimal ∧
      Γ'.guards i = g' ∧
      (∀ j : Fin m, j ≠ i → Γ'.guards j = Γ.guards j) ∧
      g'.IsMaximal ∧
      g'.startParam = b_cut ∧
      (Γ.guards i).endParam ≤ g'.endParam ∧
      g'.endParam - g'.startParam < (n : ℝ) ∧
      OnEdgeOrExtLine poly g'.pos w ∧
      cross (g'.firstEndpoint - g'.pos) w < 0 ∧
      cross (g'.lastEndpoint - g'.pos) w < 0 ∧
      Real.pi < g'.coveringAngle ∧
      g'.coveringAngle < 2 * Real.pi ∧
      (g'.pos ∈ poly.boundary ℝ → g'.pos ∈ g'.arc) ∧
      GuardInvariants poly g' := by
  set g := Γ.guards i
  set a₀ := g.startParam
  set b₀ := g.endParam
  let p : ℝ → ℂ := fun s => g.pos + s • w
  -- Closed set of slide parameters `τ ≥ 0` such that `p '' [0, τ]` covers `[b_cut, b₀]`.
  let S_slide : Set ℝ :=
    {τ : ℝ | 0 ≤ τ ∧ ∀ s ∈ Icc (0 : ℝ) τ, p s ∈ coveringRegion poly (boundaryArc poly b_cut b₀)}
  have h0_mem : (0 : ℝ) ∈ S_slide := by
    refine ⟨le_rfl, fun s hsI => ?_⟩
    have hs0 : s = 0 := le_antisymm hsI.2 hsI.1
    rw [hs0]; dsimp only [p]; rw [zero_smul, add_zero, mem_coveringRegion_iff]
    refine ⟨g.pos_mem, fun x hx => ?_⟩
    rw [mem_boundaryArc_iff] at hx; obtain ⟨t, ht, rfl⟩ := hx
    exact g.covers t ⟨le_trans hb_gt.le ht.1, ht.2⟩
  have hS_ne : S_slide.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S_slide := by
    obtain ⟨R, hR⟩ := (isCompact_polyRegion hs).isBounded.subset_closedBall g.pos
    refine ⟨R / ‖w‖, fun τ hτ => ?_⟩
    have hmem : p τ ∈ polyRegion poly :=
      (mem_coveringRegion_iff.mp (hτ.2 τ ⟨hτ.1, le_rfl⟩)).1
    have hdist : ‖τ • w‖ ≤ R := by
      have := Metric.mem_closedBall.mp (hR hmem)
      rwa [dist_eq_norm, show p τ - g.pos = τ • w by dsimp only [p]; abel] at this
    rw [norm_smul, Real.norm_of_nonneg hτ.1] at hdist
    exact (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr hdist
  set T : ℝ := sSup S_slide
  have hT_nn : 0 ≤ T := le_csSup hS_bdd h0_mem
  -- Helper: closedness of `coveringRegion` implies `T ∈ S_slide`.
  have hcov_closed : IsClosed (coveringRegion poly (boundaryArc poly b_cut b₀)) :=
    isClosed_coveringRegion hs (boundaryArc poly b_cut b₀)
  have hT_mem : T ∈ S_slide := by
    refine ⟨hT_nn, fun s hsI => ?_⟩
    rcases eq_or_lt_of_le hsI.2 with rfl | hlt
    · -- `s = T`: limit of a sequence in `S_slide`.
      have hT_cl : T ∈ closure S_slide := csSup_mem_closure hS_ne hS_bdd
      have hcont : Continuous p := by dsimp only [p]; fun_prop
      have hpT : p T ∈ closure (p '' S_slide) :=
        image_closure_subset_closure_image hcont ⟨T, hT_cl, rfl⟩
      exact hcov_closed.closure_subset_iff.mpr
        (by rintro _ ⟨τ, hτ, rfl⟩; exact hτ.2 τ ⟨hτ.1, le_rfl⟩) hpT
    · obtain ⟨τ, hτ, hsτ⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact hτ.2 s ⟨hsI.1, hsτ.le⟩
  -- For every `s ∈ Icc 0 T`, define maximal CW/CCW endpoints `a s` and `b s` around `[b_cut, b₀]`.
  let aSet : ℝ → Set ℝ := fun s =>
    {t : ℝ | t ∈ Icc (b_cut - (n : ℝ)) b_cut ∧
      ∀ τ ∈ Icc t b₀, Sees poly (p s) (poly.boundaryParam τ)}
  let a : ℝ → ℝ := fun s => sInf (aSet s)
  let bSet : ℝ → Set ℝ := fun s =>
    {t : ℝ | t ∈ Icc b₀ (a s + (n : ℝ)) ∧ ∀ τ ∈ Icc b_cut t, Sees poly (p s) (poly.boundaryParam τ)}
  let b : ℝ → ℝ := fun s => sSup (bSet s)
  have hp_cov_base : ∀ s ∈ Icc (0 : ℝ) T, ∀ τ ∈ Icc b_cut b₀,
    Sees poly (p s) (poly.boundaryParam τ) :=
    fun s hsI τ hτ => (mem_coveringRegion_iff.mp (hT_mem.2 s hsI)).2 _
      (mem_boundaryArc_iff.mpr ⟨τ, hτ, rfl⟩)
  have hp_mem : ∀ s ∈ Icc (0 : ℝ) T, p s ∈ polyRegion poly :=
    fun s hsI => (mem_coveringRegion_iff.mp (hT_mem.2 s hsI)).1
  have hnot_full : ∀ q ∈ polyRegion poly, ∀ c : ℝ,
      ¬ ∀ τ ∈ Icc c (c + (n : ℝ)), Sees poly q (poly.boundaryParam τ) := by
    intro q hq c hcov
    apply hnotStar
    rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨q, hq, fun x hx => ?_⟩
    rw [← boundaryArc_full_eq_boundary poly c, mem_boundaryArc_iff] at hx
    obtain ⟨τ, hτ, rfl⟩ := hx; exact hcov τ hτ
  -- Basic properties of `a s` and `b s` on `[0, T]`.
  have ha_props : ∀ s ∈ Icc (0 : ℝ) T,
      b_cut - (n : ℝ) < a s ∧ a s ≤ b_cut ∧
      (∀ τ ∈ Icc (a s) b₀, Sees poly (p s) (poly.boundaryParam τ)) ∧
      (∀ t < a s, b₀ - t ≤ (n : ℝ) → ¬ ∀ τ ∈ Icc t b₀, Sees poly (p s) (poly.boundaryParam τ)) := by
    intro s hsI
    have hb_cut_mem : b_cut ∈ aSet s :=
      ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩, hp_cov_base s hsI⟩
    have hne : (aSet s).Nonempty := ⟨b_cut, hb_cut_mem⟩
    have hbdd : BddBelow (aSet s) := ⟨b_cut - (n : ℝ), fun t ht => ht.1.1⟩
    have ha_le : a s ≤ b_cut := csInf_le hbdd hb_cut_mem
    have ha_ge : b_cut - (n : ℝ) ≤ a s := le_csInf hne fun t ht => ht.1.1
    have ha_cov : ∀ τ ∈ Icc (a s) b₀, Sees poly (p s) (poly.boundaryParam τ) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt
      · -- `τ = a s`: limit of points in `aSet s` approaching `a s`.
        have hcl : a s ∈ closure (aSet s) := csInf_mem_closure hne hbdd
        have hclosed_vis : IsClosed {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} := by
          have : {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} =
              (poly.boundaryParam) ⁻¹' visibilityRegion poly (p s) := by
            ext t; simp [mem_visibilityRegion_iff]
          rw [this]
          exact (isClosed_visibilityRegion hs (p s)).preimage poly.continuous_boundaryParam
        exact hclosed_vis.closure_subset_iff.mpr
          (show aSet s ⊆ {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} from
            fun t ht => ht.2 t ⟨le_rfl, le_trans ht.1.2 hb_lt.le⟩) hcl
      · obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hne hgt
        exact ht.2 τ ⟨hta.le, hτ.2⟩
    have ha_gt : b_cut - (n : ℝ) < a s := lt_of_le_of_ne ha_ge fun h0 => by
      apply hnot_full (p s) (hp_mem s hsI) (b_cut - (n : ℝ))
      intro τ hτ
      exact ha_cov τ ⟨by linarith [hτ.1], by linarith [hτ.2, hb_lt]⟩
    have ha_min : ∀ t < a s, b₀ - t ≤ (n : ℝ) →
        ¬ ∀ τ ∈ Icc t b₀, Sees poly (p s) (poly.boundaryParam τ) := by
      intro t ht hsp hcov
      have ht_mem : t ∈ aSet s := ⟨⟨by linarith [hb_lt], by linarith⟩, hcov⟩
      linarith [csInf_le hbdd ht_mem]
    exact ⟨ha_gt, ha_le, ha_cov, ha_min⟩
  have hb_props : ∀ s ∈ Icc (0 : ℝ) T,
      b₀ ≤ b s ∧ b s < a s + (n : ℝ) ∧
      (∀ τ ∈ Icc (a s) (b s), Sees poly (p s) (poly.boundaryParam τ)) ∧
      (∀ t > b s, t - a s ≤ (n : ℝ) →
        ¬ ∀ τ ∈ Icc (a s) t, Sees poly (p s) (poly.boundaryParam τ)) := by
    intro s hsI
    obtain ⟨ha_gt, ha_le, ha_cov, _⟩ := ha_props s hsI
    have hb0_lt : b₀ < a s + (n : ℝ) := by
      by_contra hge; push Not at hge
      exact hnot_full (p s) (hp_mem s hsI) (a s) (fun τ hτ => ha_cov τ ⟨hτ.1, by linarith [hτ.2]⟩)
    have hb₀_mem : b₀ ∈ bSet s := ⟨⟨le_rfl, hb0_lt.le⟩, hp_cov_base s hsI⟩
    have hne : (bSet s).Nonempty := ⟨b₀, hb₀_mem⟩
    have hbdd : BddAbove (bSet s) := ⟨a s + (n : ℝ), fun t ht => ht.1.2⟩
    have hb_ge : b₀ ≤ b s := le_csSup hbdd hb₀_mem
    have hb_le : b s ≤ a s + (n : ℝ) := csSup_le hne fun t ht => ht.1.2
    have hb_cov_right : ∀ τ ∈ Icc b_cut (b s), Sees poly (p s) (poly.boundaryParam τ) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · have hcl : b s ∈ closure (bSet s) := csSup_mem_closure hne hbdd
        have hclosed_vis : IsClosed {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} := by
          have : {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} =
              (poly.boundaryParam) ⁻¹' visibilityRegion poly (p s) := by
            ext t; simp [mem_visibilityRegion_iff]
          rw [this]
          exact (isClosed_visibilityRegion hs (p s)).preimage poly.continuous_boundaryParam
        exact hclosed_vis.closure_subset_iff.mpr
          (show bSet s ⊆ {t : ℝ | Sees poly (p s) (poly.boundaryParam t)} from
            fun t ht => ht.2 t ⟨le_trans hb_lt.le ht.1.1, le_rfl⟩) hcl
      · obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup hne hlt
        exact ht.2 τ ⟨hτ.1, hbt.le⟩
    have hb_cov : ∀ τ ∈ Icc (a s) (b s), Sees poly (p s) (poly.boundaryParam τ) := fun τ hτ => by
      rcases le_or_gt τ b_cut with hle | hgt
      · exact ha_cov τ ⟨hτ.1, le_trans hle hb_lt.le⟩
      · exact hb_cov_right τ ⟨hgt.le, hτ.2⟩
    have hb_lt_full : b s < a s + (n : ℝ) := lt_of_le_of_ne hb_le fun h0 =>
      hnot_full (p s) (hp_mem s hsI) (a s) (fun τ hτ => hb_cov τ ⟨hτ.1, h0 ▸ hτ.2⟩)
    have hb_max : ∀ t > b s, t - a s ≤ (n : ℝ) →
        ¬ ∀ τ ∈ Icc (a s) t, Sees poly (p s) (poly.boundaryParam τ) := by
      intro t ht hsp hcov
      have ht_mem : t ∈ bSet s :=
        ⟨⟨by linarith, by linarith⟩, fun τ hτ => hcov τ ⟨le_trans ha_le hτ.1, hτ.2⟩⟩
      linarith [le_csSup hbdd ht_mem]
    exact ⟨hb_ge, hb_lt_full, hb_cov, hb_max⟩
  -- Construct the maximal guard `gAt s` and optimal guarding `ΓAt s` for every `s ∈ Icc 0 T`.
  let gAt : ∀ s ∈ Icc (0 : ℝ) T, ContiguousGuard poly := fun s hsI =>
    { pos := p s
      pos_mem := hp_mem s hsI
      startParam := a s
      endParam := b s
      param_le := by linarith [(ha_props s hsI).2.1, (hb_props s hsI).1]
      span_le := by linarith [(hb_props s hsI).2.1]
      covers := (hb_props s hsI).2.2.1 }
  have hgAt_opt : ∀ s (hsI : s ∈ Icc (0 : ℝ) T),
      ∃ Γs : ContiguousGuarding poly m,
        Γs.IsOptimal ∧ Γs.guards i = gAt s hsI ∧ ∀ j : Fin m, j ≠ i → Γs.guards j = Γ.guards j := by
    intro s hsI
    apply guarding_replace_guard_isOptimal hopt i (gAt s hsI)
    intro x hx
    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
    obtain ⟨t, htI, rfl⟩ := hx
    rcases le_or_gt t b_cut with hle | hgt
    · exact Or.inr (hcov_prefix _ (mem_boundaryArc_iff.mpr ⟨t, ⟨htI.1, hle⟩, rfl⟩))
    · left
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
      exact ⟨t, ⟨le_trans (ha_props s hsI).2.1 hgt.le, le_trans htI.2 (hb_props s hsI).1⟩, rfl⟩
  have hgAt_max : ∀ s (hsI : s ∈ Icc (0 : ℝ) T), (gAt s hsI).IsMaximal := by
    intro s hsI
    obtain ⟨_, _, _, ha_min⟩ := ha_props s hsI
    obtain ⟨hb_ge, _, _, hb_max⟩ := hb_props s hsI
    rw [ContiguousGuard.isMaximal_iff]
    refine ⟨fun a' ha' hsp hcov => ?_, fun b' hb' hsp hcov => ?_⟩
    · exact ha_min a' ha' (by linarith) (fun τ hτ => hcov τ ⟨hτ.1, le_trans hτ.2 hb_ge⟩)
    · exact hb_max b' hb' hsp hcov
  have hp_notQ : ∀ s ∈ Icc (0 : ℝ) T, p s ∉ candidateSetQ poly := fun s hsI => by
    obtain ⟨Γs, hΓs_opt, hΓs_i, _⟩ := hgAt_opt s hsI
    have := hnoQ m Γs hΓs_opt i
    rwa [hΓs_i] at this
  have hp_nv : ∀ s ∈ Icc (0 : ℝ) T, ∀ v : Fin n, p s ≠ poly v := fun s hsI v hv =>
    hp_notQ s hsI (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
  have hp_line : ∀ s ∈ Icc (0 : ℝ) T, OnEdgeOrExtLine poly (p s) w := fun s hsI =>
    onEdgeOrExtLine_of_slide hs hw hsI.1 hline
      (fun τ hτ => hp_mem τ ⟨hτ.1, le_trans hτ.2 hsI.2⟩)
      (fun τ hτ => hp_notQ τ ⟨hτ.1, le_trans hτ.2 hsI.2⟩)
  -- At `s = 0`, `a 0 = a₀` and `b 0 = b₀` (by maximality of `g`).
  have ha0_eq : a 0 = a₀ := by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT_nn⟩
    obtain ⟨_, ha_le, ha_cov, _⟩ := ha_props 0 h0I
    have hp0 : p 0 = g.pos := by dsimp only [p]; simp
    have ha_le0 : a 0 ≤ a₀ := by
      have ha₀_mem : a₀ ∈ aSet 0 := by
        refine ⟨⟨?_, hb_gt.le⟩, fun τ hτ => ?_⟩
        · have : b₀ - a₀ ≤ (n : ℝ) := g.span_le; linarith
        · rw [hp0]; exact g.covers τ hτ
      exact csInf_le ⟨b_cut - (n : ℝ), fun t ht => ht.1.1⟩ ha₀_mem
    refine le_antisymm ha_le0 ?_
    by_contra hlt; push Not at hlt
    have hsp : b₀ - a 0 ≤ (n : ℝ) := by
      have := (hb_props 0 h0I).2.1; have := (hb_props 0 h0I).1; linarith
    exact (ContiguousGuard.isMaximal_iff.mp hmax_i).1 (a 0) hlt hsp
      (fun τ hτ => by rw [← hp0]; exact ha_cov τ hτ)
  have hb0_eq : b 0 = b₀ := by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT_nn⟩
    obtain ⟨hb_ge, hb_lt_full, hb_cov, _⟩ := hb_props 0 h0I
    have hp0 : p 0 = g.pos := by dsimp only [p]; simp
    refine le_antisymm ?_ hb_ge
    by_contra hgt; push Not at hgt
    exact (ContiguousGuard.isMaximal_iff.mp hmax_i).2 (b 0) hgt
      (by dsimp only [a₀] at ha0_eq; linarith [hb_lt_full])
      (fun τ hτ => by rw [← hp0]; exact hb_cov τ ⟨ha0_eq.symm ▸ hτ.1, hτ.2⟩)
  -- Step 1: `a T = b_cut`.
  have haT_eq : a T = b_cut := by
    have hTI : T ∈ Icc (0 : ℝ) T := ⟨hT_nn, le_rfl⟩
    obtain ⟨_, haT_le, _, _⟩ := ha_props T hTI
    refine le_antisymm haT_le ?_
    by_contra hlt; push Not at hlt
    obtain ⟨τ₀, hτ₀, hray⟩ := eventually_mem_polyRegion_of_onEdgeOrExtLine hs hw
      (hp_mem T hTI) (hp_notQ T hTI) (hp_line T hTI)
    -- `p T + τ • w` cannot stay in `coveringRegion poly (boundaryArc poly b_cut b₀)` on `[0, ε]`.
    have hex_blk : ∃ t ∈ arcParamCheckpoints b_cut b₀,
        ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (p T + τ • w) (poly.boundaryParam t) := by
      by_contra hnot; push Not at hnot
      choose εfun hεpos hεsees using hnot
      set ε := if hne : (arcParamCheckpoints b_cut b₀).Nonempty then
        min τ₀ ((arcParamCheckpoints b_cut b₀).inf' hne
          (fun t => if h : t ∈ arcParamCheckpoints b_cut b₀ then εfun t h else 1))
        else τ₀
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hne
        · refine lt_min hτ₀ ?_
          rw [Finset.lt_inf'_iff]; intro t ht; simp only [ht, ↓reduceDIte]; exact hεpos t ht
        · exact hτ₀
      have hε_le_τ₀ : ε ≤ τ₀ := by
        dsimp only [ε]; split_ifs with hne
        · exact min_le_left _ _
        · exact le_rfl
      have hmem_new : T + ε / 2 ∈ S_slide := by
        refine ⟨by linarith, fun s hsI => ?_⟩
        rcases le_or_gt s T with hle | hgt
        · exact hT_mem.2 s ⟨hsI.1, hle⟩
        · set τ := s - T
          have hrew : p s = p T + τ • w := by dsimp only [p, τ]; module
          rw [hrew, mem_coveringRegion_iff]
          have hcov_chk : ∀ t ∈ arcParamCheckpoints b_cut b₀,
              Sees poly (p T + τ • w) (poly.boundaryParam t) := fun t ht => by
            have hne : (arcParamCheckpoints b_cut b₀).Nonempty := ⟨t, ht⟩
            have hε_eq : ε = min τ₀ ((arcParamCheckpoints b_cut b₀).inf' hne
                (fun t => if h : t ∈ arcParamCheckpoints b_cut b₀ then εfun t h else 1)) := by
              dsimp only [ε]; split_ifs; rfl
            have hle_inf := Finset.inf'_le (f := fun t =>
              if h : t ∈ arcParamCheckpoints b_cut b₀ then εfun t h else 1) ht
            simp only [ht, ↓reduceDIte] at hle_inf
            have hτ_lt_ε : τ < ε := by dsimp only [τ]; linarith [hsI.2, hε_pos]
            exact hεsees t ht τ ⟨by linarith,
              lt_of_lt_of_le hτ_lt_ε (by rw [hε_eq]; exact le_trans (min_le_right _ _) hle_inf)⟩
          let hsub_guard : ContiguousGuard poly :=
            { pos := p T + τ • w
              pos_mem := hray τ ⟨by linarith, le_trans (by linarith [hsI.2]) hε_le_τ₀⟩
              startParam := b_cut
              endParam := b₀
              param_le := hb_lt.le
              span_le := by linarith [g.span_le]
              covers := fun t ht => by
                have hreg := (mem_coveringRegion_arc_iff_arcParamCheckpoints
                  ({ pos := p T
                     pos_mem := hp_mem T hTI
                     startParam := b_cut
                     endParam := b₀
                     param_le := hb_lt.le
                     span_le := by linarith [g.span_le]
                     covers := hp_cov_base T hTI } : ContiguousGuard poly)).mpr
                  ⟨hray τ ⟨by linarith, le_trans (by linarith [hsI.2]) hε_le_τ₀⟩,
                    hcov_chk⟩
                exact (mem_coveringRegion_iff.mp hreg).2 _
                  (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht, rfl⟩) }
          exact ⟨hsub_guard.pos_mem, fun x hx => by
            rw [mem_boundaryArc_iff] at hx; obtain ⟨t, ht, rfl⟩ := hx; exact hsub_guard.covers t ht⟩
      linarith [le_csSup hS_bdd hmem_new]
    obtain ⟨t_b, htb_mem, htb_blk⟩ := hex_blk
    have htb_Icc := arcParamCheckpoints_subset_Icc hb_lt.le t_b htb_mem
    have hpT_sees : Sees poly (p T) (poly.boundaryParam t_b) := hp_cov_base T hTI t_b htb_Icc
    have hpx_ne : p T ≠ poly.boundaryParam t_b := fun heq => by
      obtain ⟨τ, hτ, hns⟩ := htb_blk τ₀ hτ₀
      apply hns; rw [← heq]
      refine sees_iff.mpr fun z hz => ?_
      rw [segment_symm, segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz; dsimp only
      have : p T + s • (p T + τ • w - p T) = p T + (s * τ) • w := by module
      rw [this]; exact hray (s * τ) ⟨mul_nonneg hsI.1 hτ.1.le,
        le_trans (mul_le_of_le_one_left hτ.1.le hsI.2) hτ.2.le⟩
    obtain ⟨hcr_ne, r, href, hr_open, hside⟩ :=
      exists_blocking_reflex_on_openSegment_of_not_sees_ray hs hccw hpT_sees hpx_ne hw
        (hp_nv T hTI) hτ₀ hray htb_blk
    -- If `t_b < b T`, then `t_b ∈ Ioo (a T) (b T)` is an interior arc point → `p T ∈ Q`!
    rcases lt_or_eq_of_le (le_trans htb_Icc.2 (hb_props T hTI).1) with hlt_bT | heq_bT
    · set δ := min (t_b - a T) (b T - t_b)
      have hδ : 0 < δ := lt_min (by linarith [htb_Icc.1]) (by linarith)
      have hcov_int : ∀ τ ∈ Ioo (t_b - δ) (t_b + δ), Sees poly (p T) (poly.boundaryParam τ) :=
        fun τ hτ => (hb_props T hTI).2.2.1 τ
          ⟨by linarith [hτ.1, min_le_left (t_b - a T) (b T - t_b)],
           by linarith [hτ.2, min_le_right (t_b - a T) (b T - t_b)]⟩
      have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw (hp_nv T hTI) hδ
        hcov_int hpx_ne href hr_open
      exact hp_notQ T hTI (mem_candidateSetQ_of_transverse_lines hs hline2 (hp_line T hTI) hcr_ne)
    · -- `t_b = b T = b₀`: endpoint side requires `0 < cross (bp b₀ - p T) w`, contra `hvw`!
      have htb_b0 : t_b = b₀ := le_antisymm htb_Icc.2 (by linarith [(hb_props T hTI).1])
      have hside_last := endpoint_reflex_side_last hs hccw (hp_nv T hTI)
        (by linarith [(hb_props T hTI).1]) (hb_props T hTI).2.2.1 (heq_bT ▸ hpx_ne) href
        (heq_bT ▸ hr_open)
      rcases hside_last with hline2 | ⟨h1, h2⟩
      · exact hp_notQ T hTI (mem_candidateSetQ_of_transverse_lines hs
          (heq_bT.symm ▸ hline2) (hp_line T hTI) hcr_ne)
      · rw [← heq_bT] at h1 h2
        have hpos : 0 < cross (poly.boundaryParam t_b - p T) w := by
          rcases hside with hp1 | hp2 <;> nlinarith
        have hcr_inv : cross (poly.boundaryParam t_b - p T) w =
          cross (g.lastEndpoint - g.pos) w := by
          rw [htb_b0, ← ContiguousGuard.lastEndpoint_eq]
          have : g.lastEndpoint - p T = (g.lastEndpoint - g.pos) - T • w := by dsimp only [p]; abel
          rw [this, cross_sub_left, cross_smul_left, cross_self, mul_zero, sub_zero]
        linarith
  -- Step 2: Continuity of `a` and `b` on `Icc 0 T`.
  have hcont_a : ContinuousOn a (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    -- Lower semicontinuity: `∃ δ₁ > 0, ∀ s ∈ [0, T], |s - s₀| < δ₁ → a s₀ - ε < a s`.
    have hlsc : ∃ δ₁ > 0, ∀ s ∈ Icc (0 : ℝ) T, dist s s₀ < δ₁ → a s₀ - ε < a s := by
      by_contra hnot; push Not at hnot
      have hseq : ∀ k : ℕ, ∃ s ∈ Icc (0 : ℝ) T, dist s s₀ < 1 / ((k : ℝ) + 1) ∧ a s ≤ a s₀ - ε :=
        fun k => hnot (1 / ((k : ℝ) + 1)) (by positivity)
      choose sf hsf_I hsf_d hsf_a using hseq
      have htend : Tendsto sf atTop (𝓝 s₀) := by
        rw [Metric.tendsto_atTop]
        intro r hr; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        exact ⟨N, fun k hk => lt_of_lt_of_le (hsf_d k) (by
          have : ((N : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
          exact le_trans (one_div_le_one_div_of_le (by positivity) this) hN.le)⟩
      set t_lim := max (b_cut - (n : ℝ)) (a s₀ - ε)
      have ht_lim_lt : t_lim < a s₀ := max_lt (ha_props s₀ hs₀).1 (by linarith)
      have ht_lim_mem : t_lim ∈ aSet s₀ := by
        refine ⟨⟨le_max_left _ _, le_trans ht_lim_lt.le (ha_props s₀ hs₀).2.1⟩, fun τ hτ => ?_⟩
        have hsees_k : ∀ k : ℕ, Sees poly (p (sf k)) (poly.boundaryParam τ) := fun k =>
          (ha_props (sf k) (hsf_I k)).2.2.1 τ
            ⟨le_trans (hsf_a k) (le_trans (le_max_right _ _) hτ.1), hτ.2⟩
        have hp_tend : Tendsto (fun k => p (sf k)) atTop (𝓝 (p s₀)) :=
          ((show Continuous p by dsimp only [p]; fun_prop).tendsto s₀).comp htend
        have hmem_vis : ∀ k : ℕ, p (sf k) ∈ visibilityRegion poly (poly.boundaryParam τ) :=
          fun k => by rw [mem_visibilityRegion_iff]; exact (hsees_k k).symm
        have hlim := (isClosed_visibilityRegion hs (poly.boundaryParam τ)).mem_of_tendsto hp_tend
          (Filter.Eventually.of_forall hmem_vis)
        rw [mem_visibilityRegion_iff] at hlim; exact hlim.symm
      have hbdd_a : BddBelow (aSet s₀) := ⟨b_cut - (n : ℝ), fun t ht => ht.1.1⟩
      linarith [csInf_le hbdd_a ht_lim_mem]
    -- Upper semicontinuity: `∃ δ₂ > 0, ∀ s ∈ [0, T], |s - s₀| < δ₂ → a s < a s₀ + ε`.
    have husc : ∃ δ₂ > 0, ∀ s ∈ Icc (0 : ℝ) T, dist s s₀ < δ₂ → a s < a s₀ + ε := by
      by_cases hbig : b_cut < a s₀ + ε
      · exact ⟨1, one_pos, fun s hsI _ => lt_of_le_of_lt (ha_props s hsI).2.1 hbig⟩
      · push Not at hbig
        set t₁ := a s₀ + ε / 2
        have ht₁_gt : a s₀ < t₁ := by dsimp only [t₁]; linarith
        have ht₁_lt : t₁ < b_cut := by dsimp only [t₁]; linarith
        have hF_sees : ∀ x ∈ (arcParamCheckpoints t₁ b_cut).image poly.boundaryParam,
            Sees poly (p s₀) x := by
          intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have htI := arcParamCheckpoints_subset_Icc ht₁_lt.le t ht
          exact (ha_props s₀ hs₀).2.2.1 t ⟨by linarith [htI.1], le_trans htI.2 hb_lt.le⟩
        have hno_blk : ∀ (d : ℂ), OnEdgeOrExtLine poly (p s₀) d →
            ∀ x ∈ (arcParamCheckpoints t₁ b_cut).image poly.boundaryParam,
              p s₀ ≠ x → cross (x - p s₀) d ≠ 0 →
              ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ (p s₀) x →
                cross (x - p s₀) d * cross (x - p s₀) (poly (prevVertex r) - poly r) ≤ 0 ∧
                cross (x - p s₀) d * cross (x - p s₀) (poly (nextVertex r) - poly r) ≤ 0 := by
          intro d hd_line x hx hpx hcr_ne r href hr_open
          exfalso
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have htI := arcParamCheckpoints_subset_Icc ht₁_lt.le t ht
          set δ' := min (t - a s₀) (b s₀ - t)
          have hδ' : 0 < δ' :=
            lt_min (by linarith [htI.1]) (by linarith [htI.2, (hb_props s₀ hs₀).1])
          have hcov_int : ∀ τ ∈ Ioo (t - δ') (t + δ'), Sees poly (p s₀) (poly.boundaryParam τ) :=
            fun τ hτ => (hb_props s₀ hs₀).2.2.1 τ
              ⟨by linarith [hτ.1, min_le_left (t - a s₀) (b s₀ - t)],
               by linarith [hτ.2, min_le_right (t - a s₀) (b s₀ - t)]⟩
          have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw (hp_nv s₀ hs₀) hδ'
            hcov_int hpx href hr_open
          exact hp_notQ s₀ hs₀ (mem_candidateSetQ_of_transverse_lines hs hline2 hd_line hcr_ne)
        have hneg_line : OnEdgeOrExtLine poly (p s₀) (-w) :=
          (hp_line s₀ hs₀).elim
            (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
            (fun ⟨S, hS, hgS, hlS⟩ =>
              Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)
        obtain ⟨τp, hτp, hrayp⟩ := eventually_mem_polyRegion_of_onEdgeOrExtLine hs hw
          (hp_mem s₀ hs₀) (hp_notQ s₀ hs₀) (hp_line s₀ hs₀)
        obtain ⟨τm, hτm, hraym⟩ := eventually_mem_polyRegion_of_onEdgeOrExtLine hs
          (neg_ne_zero.mpr hw) (hp_mem s₀ hs₀) (hp_notQ s₀ hs₀) hneg_line
        obtain ⟨δp, hδp_pos, _, hδp_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw (hp_nv s₀ hs₀) hτp hrayp
            ((arcParamCheckpoints t₁ b_cut).image poly.boundaryParam) hF_sees
            (hno_blk w (hp_line s₀ hs₀))
        obtain ⟨δm, hδm_pos, _, hδm_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw (hp_nv s₀ hs₀) hτm hraym
            ((arcParamCheckpoints t₁ b_cut).image poly.boundaryParam) hF_sees
            (hno_blk (-w) hneg_line)
        refine ⟨min δp δm, lt_min hδp_pos hδm_pos, fun s hsI hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hsees_chk : ∀ t ∈ arcParamCheckpoints t₁ b_cut,
            Sees poly (p s) (poly.boundaryParam t) := fun t ht => by
          rcases le_or_gt s₀ s with hle | hgt
          · have hrew : p s = p s₀ + (s - s₀) • w := by dsimp only [p]; module
            rw [hrew]
            exact hδp_sees (s -
              s₀) ⟨by linarith, le_trans (by linarith [hdist.2]) (min_le_left _ _)⟩
              (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)
          · have hrew : p s = p s₀ + (s₀ - s) • (-w) := by dsimp only [p]; module
            rw [hrew]
            exact hδm_sees (s₀ -
              s) ⟨by linarith, le_trans (by linarith [hdist.1]) (min_le_right _ _)⟩
              (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)
        have hcov_t1 : ∀ τ ∈ Icc t₁ b_cut, Sees poly (p s) (poly.boundaryParam τ) := by
          let hsub_g : ContiguousGuard poly :=
            { pos := p s₀
              pos_mem := hp_mem s₀ hs₀
              startParam := t₁
              endParam := b_cut
              param_le := ht₁_lt.le
              span_le := by linarith [(ha_props s₀ hs₀).1]
              covers := fun τ hτ => (ha_props s₀ hs₀).2.2.1 τ
                ⟨by linarith [hτ.1], le_trans hτ.2 hb_lt.le⟩ }
          have hreg := (mem_coveringRegion_arc_iff_arcParamCheckpoints hsub_g).mpr
            ⟨hp_mem s hsI, hsees_chk⟩
          intro τ hτ
          exact (mem_coveringRegion_iff.mp hreg).2 _
            (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨τ, hτ, rfl⟩)
        have ht₁_mem : t₁ ∈ aSet s :=
          ⟨⟨by linarith [(ha_props s₀ hs₀).1], ht₁_lt.le⟩, fun τ hτ => by
            rcases le_or_gt τ b_cut with hle | hgt
            · exact hcov_t1 τ ⟨hτ.1, hle⟩
            · exact hp_cov_base s hsI τ ⟨hgt.le, hτ.2⟩⟩
        have ha_le_t1 : a s ≤ t₁ := csInf_le ⟨b_cut - (n : ℝ), fun t ht => ht.1.1⟩ ht₁_mem
        dsimp only [t₁] at ha_le_t1; linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hlsc
    obtain ⟨δ₂, hδ₂, h2⟩ := husc
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hsI hdist => ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h1 s hsI (lt_of_lt_of_le hdist (min_le_left _ _))],
           by linarith [h2 s hsI (lt_of_lt_of_le hdist (min_le_right _ _))]⟩
  have hcont_b : ContinuousOn b (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    -- Upper semicontinuity of `b`: `∃ δ₁ > 0, ∀ s ∈ [0, T], |s - s₀| < δ₁ → b s < b s₀ + ε`.
    have husc : ∃ δ₁ > 0, ∀ s ∈ Icc (0 : ℝ) T, dist s s₀ < δ₁ → b s < b s₀ + ε := by
      by_contra hnot; push Not at hnot
      have hseq : ∀ k : ℕ, ∃ s ∈ Icc (0 : ℝ) T, dist s s₀ < 1 / ((k : ℝ) + 1) ∧ b s₀ + ε ≤ b s :=
        fun k => hnot (1 / ((k : ℝ) + 1)) (by positivity)
      choose sf hsf_I hsf_d hsf_b using hseq
      have htend : Tendsto sf atTop (𝓝 s₀) := by
        rw [Metric.tendsto_atTop]
        intro r hr; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        exact ⟨N, fun k hk => lt_of_lt_of_le (hsf_d k) (by
          have : ((N : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
          exact le_trans (one_div_le_one_div_of_le (by positivity) this) hN.le)⟩
      set t_lim := min (a s₀ + (n : ℝ)) (b s₀ + ε)
      have ht_lim_gt : b s₀ < t_lim := lt_min (hb_props s₀ hs₀).2.1 (by linarith)
      have ht_lim_mem : t_lim ∈ bSet s₀ := by
        refine ⟨⟨le_trans (hb_props s₀ hs₀).1 ht_lim_gt.le, min_le_left _ _⟩, fun τ hτ => ?_⟩
        have hsees_k : ∀ k : ℕ, Sees poly (p (sf k)) (poly.boundaryParam τ) := fun k =>
          (hb_props (sf k) (hsf_I k)).2.2.1 τ
            ⟨le_trans (ha_props (sf k) (hsf_I k)).2.1 hτ.1,
             le_trans hτ.2 (le_trans (min_le_right _ _) (hsf_b k))⟩
        have hp_tend : Tendsto (fun k => p (sf k)) atTop (𝓝 (p s₀)) :=
          ((show Continuous p by dsimp only [p]; fun_prop).tendsto s₀).comp htend
        have hmem_vis : ∀ k : ℕ, p (sf k) ∈ visibilityRegion poly (poly.boundaryParam τ) :=
          fun k => by rw [mem_visibilityRegion_iff]; exact (hsees_k k).symm
        have hlim := (isClosed_visibilityRegion hs (poly.boundaryParam τ)).mem_of_tendsto hp_tend
          (Filter.Eventually.of_forall hmem_vis)
        rw [mem_visibilityRegion_iff] at hlim; exact hlim.symm
      have hbdd_b : BddAbove (bSet s₀) := ⟨a s₀ + (n : ℝ), fun t ht => ht.1.2⟩
      linarith [le_csSup hbdd_b ht_lim_mem]
    -- Lower semicontinuity of `b`: `∃ δ₂ > 0, ∀ s ∈ [0, T], |s - s₀| < δ₂ → b s₀ - ε < b s`.
    have hlsc : ∃ δ₂ > 0, ∀ s ∈ Icc (0 : ℝ) T, dist s s₀ < δ₂ → b s₀ - ε < b s := by
      by_cases hsmall : b s₀ - ε < b₀
      · exact ⟨1, one_pos, fun s hsI _ => lt_of_lt_of_le hsmall (hb_props s hsI).1⟩
      · push Not at hsmall
        set t₂ := b s₀ - ε / 2
        have ht₂_lt : t₂ < b s₀ := by dsimp only [t₂]; linarith
        have ht₂_gt : b₀ < t₂ := by dsimp only [t₂]; linarith
        have hF_sees : ∀ x ∈ (arcParamCheckpoints b₀ t₂).image poly.boundaryParam,
            Sees poly (p s₀) x := by
          intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have htI := arcParamCheckpoints_subset_Icc ht₂_gt.le t ht
          exact (hb_props s₀ hs₀).2.2.1 t
            ⟨le_trans (ha_props s₀ hs₀).2.1 (le_trans hb_lt.le htI.1), by linarith [htI.2]⟩
        have hno_blk : ∀ (d : ℂ), OnEdgeOrExtLine poly (p s₀) d →
            ∀ x ∈ (arcParamCheckpoints b₀ t₂).image poly.boundaryParam,
              p s₀ ≠ x → cross (x - p s₀) d ≠ 0 →
              ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ (p s₀) x →
                cross (x - p s₀) d * cross (x - p s₀) (poly (prevVertex r) - poly r) ≤ 0 ∧
                cross (x - p s₀) d * cross (x - p s₀) (poly (nextVertex r) - poly r) ≤ 0 := by
          intro d hd_line x hx hpx hcr_ne r href hr_open
          exfalso
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have htI := arcParamCheckpoints_subset_Icc ht₂_gt.le t ht
          set δ' := min (t - a s₀) (b s₀ - t)
          have hδ' : 0 < δ' :=
            lt_min (by linarith [htI.1, (ha_props s₀ hs₀).2.1]) (by linarith [htI.2])
          have hcov_int : ∀ τ ∈ Ioo (t - δ') (t + δ'), Sees poly (p s₀) (poly.boundaryParam τ) :=
            fun τ hτ => (hb_props s₀ hs₀).2.2.1 τ
              ⟨by linarith [hτ.1, min_le_left (t - a s₀) (b s₀ - t)],
               by linarith [hτ.2, min_le_right (t - a s₀) (b s₀ - t)]⟩
          have hline2 := on_extension_or_edge_of_interior_arc_reflex hs hccw (hp_nv s₀ hs₀) hδ'
            hcov_int hpx href hr_open
          exact hp_notQ s₀ hs₀ (mem_candidateSetQ_of_transverse_lines hs hline2 hd_line hcr_ne)
        have hneg_line : OnEdgeOrExtLine poly (p s₀) (-w) :=
          (hp_line s₀ hs₀).elim
            (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
            (fun ⟨S, hS, hgS, hlS⟩ =>
              Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)
        obtain ⟨τp, hτp, hrayp⟩ := eventually_mem_polyRegion_of_onEdgeOrExtLine hs hw
          (hp_mem s₀ hs₀) (hp_notQ s₀ hs₀) (hp_line s₀ hs₀)
        obtain ⟨τm, hτm, hraym⟩ := eventually_mem_polyRegion_of_onEdgeOrExtLine hs
          (neg_ne_zero.mpr hw) (hp_mem s₀ hs₀) (hp_notQ s₀ hs₀) hneg_line
        obtain ⟨δp, hδp_pos, _, hδp_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw (hp_nv s₀ hs₀) hτp hrayp
            ((arcParamCheckpoints b₀ t₂).image poly.boundaryParam) hF_sees
            (hno_blk w (hp_line s₀ hs₀))
        obtain ⟨δm, hδm_pos, _, hδm_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw (hp_nv s₀ hs₀) hτm hraym
            ((arcParamCheckpoints b₀ t₂).image poly.boundaryParam) hF_sees
            (hno_blk (-w) hneg_line)
        -- Also shrink `δ` so `t₂ ≤ a s + n` (since `t₂ < b s₀ < a s₀ + n` and `a` is continuous!).
        have hgap : 0 < a s₀ + (n : ℝ) - t₂ := by linarith [(hb_props s₀ hs₀).2.1]
        obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousOn_iff.mp hcont_a s₀ hs₀ _ hgap
        refine ⟨min δa (min δp δm), lt_min hδa_pos (lt_min hδp_pos hδm_pos), fun s hsI hdist => ?_⟩
        have hdist_a := hδa s hsI (lt_of_lt_of_le hdist (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at hdist_a
        have ht₂_le_an : t₂ ≤ a s + (n : ℝ) := by linarith [hdist_a.1]
        have hdist' := lt_of_lt_of_le hdist (min_le_right _ _)
        rw [Real.dist_eq, abs_lt] at hdist'
        have hsees_chk : ∀ t ∈ arcParamCheckpoints b₀ t₂,
            Sees poly (p s) (poly.boundaryParam t) := fun t ht => by
          rcases le_or_gt s₀ s with hle | hgt
          · have hrew : p s = p s₀ + (s - s₀) • w := by dsimp only [p]; module
            rw [hrew]
            exact hδp_sees (s -
              s₀) ⟨by linarith, le_trans (by linarith [hdist'.2]) (min_le_left _ _)⟩
              (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)
          · have hrew : p s = p s₀ + (s₀ - s) • (-w) := by dsimp only [p]; module
            rw [hrew]
            exact hδm_sees (s₀ -
              s) ⟨by linarith, le_trans (by linarith [hdist'.1]) (min_le_right _ _)⟩
              (poly.boundaryParam t) (Finset.mem_image_of_mem _ ht)
        have hcov_t2 : ∀ τ ∈ Icc b₀ t₂, Sees poly (p s) (poly.boundaryParam τ) := by
          let hsub_g : ContiguousGuard poly :=
            { pos := p s₀
              pos_mem := hp_mem s₀ hs₀
              startParam := b₀
              endParam := t₂
              param_le := ht₂_gt.le
              span_le := by linarith [(hb_props s₀ hs₀).2.1, (ha_props s₀ hs₀).2.1]
              covers := fun τ hτ => (hb_props s₀ hs₀).2.2.1 τ
                ⟨le_trans (ha_props s₀ hs₀).2.1 (le_trans hb_lt.le hτ.1), by linarith [hτ.2]⟩ }
          have hreg := (mem_coveringRegion_arc_iff_arcParamCheckpoints hsub_g).mpr
            ⟨hp_mem s hsI, hsees_chk⟩
          intro τ hτ
          exact (mem_coveringRegion_iff.mp hreg).2 _
            (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨τ, hτ, rfl⟩)
        have ht₂_mem : t₂ ∈ bSet s :=
          ⟨⟨ht₂_gt.le, ht₂_le_an⟩, fun τ hτ => by
            rcases le_or_gt τ b₀ with hle | hgt
            · exact hp_cov_base s hsI τ ⟨hτ.1, hle⟩
            · exact hcov_t2 τ ⟨hgt.le, hτ.2⟩⟩
        have ht₂_le_b : t₂ ≤ b s := le_csSup ⟨a s + (n : ℝ), fun t ht => ht.1.2⟩ ht₂_mem
        dsimp only [t₂] at ht₂_le_b; linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := husc
    obtain ⟨δ₂, hδ₂, h2⟩ := hlsc
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hsI hdist => ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h2 s hsI (lt_of_lt_of_le hdist (min_le_right _ _))],
           by linarith [h1 s hsI (lt_of_lt_of_le hdist (min_le_left _ _))]⟩
  -- Step 3: Strict cross-product signs `cross (u s) w < 0` and `cross (v s) w < 0` for all `s ∈ [0,
  -- T]`.
  let u : ℝ → ℂ := fun s => poly.boundaryParam (a s) - p s
  let v : ℝ → ℂ := fun s => poly.boundaryParam (b s) - p s
  have hcont_u : ContinuousOn u (Icc (0 : ℝ) T) :=
    (poly.continuous_boundaryParam.comp_continuousOn hcont_a).sub
      (show Continuous p by dsimp only [p]; fun_prop).continuousOn
  have hcont_v : ContinuousOn v (Icc (0 : ℝ) T) :=
    (poly.continuous_boundaryParam.comp_continuousOn hcont_b).sub
      (show Continuous p by dsimp only [p]; fun_prop).continuousOn
  have hcont_uw : ContinuousOn (fun s => cross (u s) w) (Icc (0 : ℝ) T) :=
    (show Continuous (fun z : ℂ => cross z w) by
      simp only [cross_eq_re_im]; fun_prop).comp_continuousOn hcont_u
  have hcont_vw : ContinuousOn (fun s => cross (v s) w) (Icc (0 : ℝ) T) :=
    (show Continuous (fun z : ℂ => cross z w) by
      simp only [cross_eq_re_im]; fun_prop).comp_continuousOn hcont_v
  have huw0 : cross (u 0) w < 0 := by
    have : u 0 = g.firstEndpoint - g.pos := by
      dsimp only [u, p]; rw [ha0_eq, zero_smul, add_zero, ContiguousGuard.firstEndpoint_eq]
    rwa [this]
  have hvw0 : cross (v 0) w < 0 := by
    have : v 0 = g.lastEndpoint - g.pos := by
      dsimp only [v, p]; rw [hb0_eq, zero_smul, add_zero, ContiguousGuard.lastEndpoint_eq]
    rwa [this]
  have huv_neg : ∀ s ∈ Icc (0 : ℝ) T, cross (u s) w < 0 ∧ cross (v s) w < 0 := by
    by_contra hbad; push Not at hbad
    let Bad : Set ℝ := {s ∈ Icc (0 : ℝ) T | 0 ≤ cross (u s) w ∨ 0 ≤ cross (v s) w}
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨s, hsI, hsbad⟩ := hbad
      by_cases hu0 : cross (u s) w < 0
      · exact ⟨s, hsI, Or.inr (hsbad hu0)⟩
      · exact ⟨s, hsI, Or.inl (not_lt.mp hu0)⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
    set s₁ := sInf Bad
    have hs₁_I : s₁ ∈ Icc (0 : ℝ) T :=
      ⟨le_csInf hBad_ne fun s hs => hs.1.1,
       le_trans (csInf_le hBad_bdd hBad_ne.some_mem) hBad_ne.some_mem.1.2⟩
    have hBad_cl : IsClosed Bad := by
      have h1 : IsClosed {s ∈ Icc (0 : ℝ) T | 0 ≤ cross (u s) w} :=
        hcont_uw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have h2 : IsClosed {s ∈ Icc (0 : ℝ) T | 0 ≤ cross (v s) w} :=
        hcont_vw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have heq : Bad = {s ∈ Icc (0 : ℝ) T | 0 ≤ cross (u s) w} ∪
          {s ∈ Icc (0 : ℝ) T | 0 ≤ cross (v s) w} := by ext s; simp [Bad]
      rw [heq]; exact h1.union h2
    have hs₁_mem : s₁ ∈ Bad := hBad_cl.csInf_mem hBad_ne hBad_bdd
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_I.1 fun h0 => by
      rw [← h0] at hs₁_mem; rcases hs₁_mem.2 with h1 | h2 <;> linarith
    -- For every `s ∈ Ico 0 s₁`, `cross (u s) w < 0 ∧ cross (v s) w < 0`, so by continuity
    -- `cross (u s₁) w ≤ 0 ∧ cross (v s₁) w ≤ 0`!
    have hs₁_u_le : cross (u s₁) w ≤ 0 := by
      have hcl : s₁ ∈ closure (Ico (0 : ℝ) s₁) := by
        rw [closure_Ico hs₁_pos.ne]; exact ⟨hs₁_pos.le, le_rfl⟩
      have hsub : Ico (0 : ℝ) s₁ ⊆ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, le_trans hs.2.le hs₁_I.2⟩
      have htend : Tendsto (fun s => cross (u s) w) (𝓝[Ico (0 : ℝ) s₁] s₁) (𝓝 (cross (u s₁) w)) :=
        (hcont_uw s₁ hs₁_I).mono_left (nhdsWithin_mono s₁ hsub)
      have hnebot : (𝓝[Ico (0 : ℝ) s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact isClosed_Iic.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => by
        rw [mem_Iic]; by_contra hgt; push Not at hgt
        linarith [csInf_le hBad_bdd ⟨hsub hs, Or.inl hgt.le⟩, hs.2])
    have hs₁_v_le : cross (v s₁) w ≤ 0 := by
      have hcl : s₁ ∈ closure (Ico (0 : ℝ) s₁) := by
        rw [closure_Ico hs₁_pos.ne]; exact ⟨hs₁_pos.le, le_rfl⟩
      have hsub : Ico (0 : ℝ) s₁ ⊆ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, le_trans hs.2.le hs₁_I.2⟩
      have htend : Tendsto (fun s => cross (v s) w) (𝓝[Ico (0 : ℝ) s₁] s₁) (𝓝 (cross (v s₁) w)) :=
        (hcont_vw s₁ hs₁_I).mono_left (nhdsWithin_mono s₁ hsub)
      have hnebot : (𝓝[Ico (0 : ℝ) s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact isClosed_Iic.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => by
        rw [mem_Iic]; by_contra hgt; push Not at hgt
        linarith [csInf_le hBad_bdd ⟨hsub hs, Or.inr hgt.le⟩, hs.2])
    -- Now apply `slide_contradiction_of_unblocked_endpoints` to `ΓAt s₁`!
    obtain ⟨Γ₁, hΓ₁_opt, hΓ₁_i, _⟩ := hgAt_opt s₁ hs₁_I
    have hlt₁ : (Γ₁.guards i).startParam < (Γ₁.guards i).endParam := by
      rw [hΓ₁_i]; change a s₁ < b s₁
      linarith [(ha_props s₁ hs₁_I).2.1, (hb_props s₁ hs₁_I).1]
    have hfe₁ : (Γ₁.guards i).firstEndpoint - (Γ₁.guards i).pos = u s₁ := by
      rw [hΓ₁_i, ContiguousGuard.firstEndpoint_eq]
    have hle₁ : (Γ₁.guards i).lastEndpoint - (Γ₁.guards i).pos = v s₁ := by
      rw [hΓ₁_i, ContiguousGuard.lastEndpoint_eq]
    rcases hs₁_mem.2 with hu_ge | hv_ge
    · exact slide_contradiction_of_unblocked_endpoints hs hccw hΓ₁_opt hnoQ i hlt₁ hw
        (by rw [hΓ₁_i]; exact hp_line s₁ hs₁_I)
        (Or.inl (hfe₁ ▸ hu_ge)) (Or.inl (hle₁ ▸ hs₁_v_le))
    · have hneg_line₁ : OnEdgeOrExtLine poly (Γ₁.guards i).pos (-w) := by
        rw [hΓ₁_i]
        exact (hp_line s₁ hs₁_I).elim
          (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
          (fun ⟨S, hS, hgS, hlS⟩ =>
            Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)
      exact slide_contradiction_of_unblocked_endpoints hs hccw hΓ₁_opt hnoQ i hlt₁
        (neg_ne_zero.mpr hw) hneg_line₁
        (Or.inl (by rw [hfe₁, cross_neg_right]; linarith))
        (Or.inl (by rw [hle₁, cross_neg_right]; linarith))
  -- Step 4: `cross (u s) (v s) < 0` for all `s ∈ [0, T]`, hence `Real.pi < (gAt s).coveringAngle <
  -- 2π`.
  have hcont_uv : ContinuousOn (fun s => cross (u s) (v s)) (Icc (0 : ℝ) T) :=
    (show Continuous (fun pair : ℂ × ℂ => cross pair.1 pair.2) by
      simp only [cross_eq_re_im]; fun_prop).comp_continuousOn
      (hcont_u.prodMk hcont_v)
  have huv_ne_zero : ∀ s ∈ Icc (0 : ℝ) T, cross (u s) (v s) ≠ 0 := by
    intro s hsI h0
    obtain ⟨⟨hu_ne, r₁, hr₁, _, hr₁_seg, _⟩, ⟨hv_ne, r₂, hr₂, _, hr₂_seg, _⟩⟩ :=
      on_ray_lemma hs hccw hnotStar (gAt s hsI) (hgAt_max s hsI)
    rw [ContiguousGuard.firstEndpoint_eq] at hu_ne hr₁_seg
    rw [ContiguousGuard.lastEndpoint_eq] at hv_ne hr₂_seg
    have hu_ne' : u s ≠ 0 := sub_ne_zero.mpr hu_ne
    have hv_ne' : v s ≠ 0 := sub_ne_zero.mpr hv_ne
    obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hu_ne' h0
    have hlam_pos : 0 < lam := by
      obtain ⟨huw_s, hvw_s⟩ := huv_neg s hsI
      rw [hlam, cross_smul_left] at hvw_s; nlinarith
    have hnot_u : ¬ OnEdgeOrExtLine poly (p s) (u s) := fun hlin =>
      hp_notQ s hsI
        (mem_candidateSetQ_of_transverse_lines hs hlin (hp_line s hsI) (huv_neg s hsI).1.ne)
    have hnot_v : ¬ OnEdgeOrExtLine poly (p s) (v s) := fun hlin =>
      hp_notQ s hsI
        (mem_candidateSetQ_of_transverse_lines hs hlin (hp_line s hsI) (huv_neg s hsI).2.ne)
    obtain ⟨Γs, hΓs_opt, hΓs_i, _⟩ := hgAt_opt s hsI
    have hlt_s : (Γs.guards i).startParam < (Γs.guards i).endParam := by
      rw [hΓs_i]; change a s < b s; linarith [(ha_props s hsI).2.1, (hb_props s hsI).1]
    have hr₁_open : poly r₁ ∈ openSegment ℝ (p s) (poly.boundaryParam (a s)) := by
      have hne_fe : poly.boundaryParam (a s) ≠ poly r₁ := fun heq =>
        slide_contradiction_of_unblocked_endpoints hs hccw hΓs_opt hnoQ i hlt_s hw
          (by rw [hΓs_i]; exact hp_line s hsI)
          (Or.inr ⟨r₁, hr₁, by rw [hΓs_i, ContiguousGuard.firstEndpoint_eq]; exact heq⟩)
          (Or.inl (by rw [hΓs_i, ContiguousGuard.lastEndpoint_eq]; exact (huv_neg s hsI).2.le))
      obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ := hr₁_seg
      refine ⟨c₁, c₂, lt_of_le_of_ne hc₁ fun h0' => ?_, lt_of_le_of_ne hc₂ fun h0' => ?_, hc12,
        hcomb⟩
      · have hc₂1 : c₂ = 1 := by linarith
        rw [← h0', hc₂1, zero_smul, one_smul, zero_add] at hcomb
        exact hne_fe hcomb
      · have hc₁1 : c₁ = 1 := by linarith
        rw [← h0', hc₁1, zero_smul, one_smul, add_zero] at hcomb
        exact hp_nv s hsI r₁ hcomb
    have hr₂_open : poly r₂ ∈ openSegment ℝ (p s) (poly.boundaryParam (b s)) := by
      have hneg_line_s : OnEdgeOrExtLine poly (Γs.guards i).pos (-w) := by
        rw [hΓs_i]
        exact (hp_line s hsI).elim
          (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
          (fun ⟨S, hS, hgS, hlS⟩ =>
            Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)
      have hne_le : poly.boundaryParam (b s) ≠ poly r₂ := fun heq =>
        slide_contradiction_of_unblocked_endpoints hs hccw hΓs_opt hnoQ i hlt_s
          (neg_ne_zero.mpr hw) hneg_line_s
          (Or.inl (by
            rw [hΓs_i, ContiguousGuard.firstEndpoint_eq, cross_neg_right]
            linarith [(huv_neg s hsI).1]))
          (Or.inr ⟨r₂, hr₂, by rw [hΓs_i, ContiguousGuard.lastEndpoint_eq]; exact heq⟩)
      obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ := hr₂_seg
      refine ⟨c₁, c₂, lt_of_le_of_ne hc₁ fun h0' => ?_, lt_of_le_of_ne hc₂ fun h0' => ?_, hc12,
        hcomb⟩
      · have hc₂1 : c₂ = 1 := by linarith
        rw [← h0', hc₂1, zero_smul, one_smul, zero_add] at hcomb
        exact hne_le hcomb
      · have hc₁1 : c₁ = 1 := by linarith
        rw [← h0', hc₁1, zero_smul, one_smul, add_zero] at hcomb
        exact hp_nv s hsI r₂ hcomb
    by_cases hrr : r₁ = r₂
    · subst hrr
      have h1 := (endpoint_reflex_side_first hs hccw (hp_nv s hsI)
        (by linarith [(ha_props s hsI).2.1, (hb_props s hsI).1])
        (hb_props s hsI).2.2.1 hu_ne.symm hr₁ hr₁_open).resolve_left hnot_u
      have h2 := (endpoint_reflex_side_last hs hccw (hp_nv s hsI)
        (by linarith [(ha_props s hsI).2.1, (hb_props s hsI).1])
        (hb_props s hsI).2.2.1 hv_ne.symm hr₁ hr₂_open).resolve_left hnot_v
      have hcr_zero : cross (u s) (poly (prevVertex r₁) - poly r₁) = 0 := by
        have h2a := h2.1
        change 0 ≤ cross (v s) (poly (prevVertex r₁) - poly r₁) at h2a
        rw [hlam, cross_smul_left] at h2a
        have h1a : cross (u s) (poly (prevVertex r₁) - poly r₁) ≤ 0 := h1.1
        nlinarith
      have hsees_r1 : Sees poly (p s) (poly r₁) := by
        have hsees_fe := (hb_props s hsI).2.2.1 (a s) ⟨le_rfl, (gAt s hsI).param_le⟩
        exact sees_iff.mpr (((convex_segment (p s) (poly.boundaryParam (a s))).segment_subset
          (left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ hr₁_open)).trans
          (sees_iff.mp hsees_fe))
      have hray_r1 : ∃ α : ℝ, 0 < α ∧ poly r₁ - p s = α • u s := by
        obtain ⟨c₁, c₂, _, hc₂, hc12, hcomb⟩ := hr₁_open
        exact ⟨c₂, hc₂, by rw [← hcomb, show c₁ = 1 - c₂ by linarith]; dsimp only [u]; module⟩
      have hne_prev := two_pi_not_collinear_reflex_adj hs hccw (hp_nv s hsI) hnot_u hr₁
        hsees_r1 hray_r1 true
      simp only [↓reduceIte] at hne_prev; exact hne_prev hcr_zero
    · -- `r₁ ≠ r₂`: both lie on the SAME positive ray from `p s` → vertex-extension!
      obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb1⟩ := hr₁_open
      obtain ⟨d₁, d₂, hd₁, hd₂, hd12, hcomb2⟩ := hr₂_open
      have hr1_vec : poly r₁ - p s = c₂ • u s := by
        rw [← hcomb1, show c₁ = 1 - c₂ by linarith]; dsimp only [u]; module
      have hr2_vec : poly r₂ - p s = (d₂ * lam) • u s := by
        have : poly r₂ - p s = d₂ • v s := by
          rw [← hcomb2, show d₁ = 1 - d₂ by linarith]; dsimp only [v]; module
        rw [this, hlam, smul_smul]
      rcases le_or_gt lam 1 with hlam_le | hlam_gt
      · -- `poly.boundaryParam (b s) ∈ segment (p s) (poly.boundaryParam (a s))`, so `r₂ ∈ segment`.
        have hr₂_on_fe : poly r₂ ∈ segment ℝ (p s) (poly.boundaryParam (a s)) := by
          refine ⟨1 - d₂ * lam, d₂ * lam, by nlinarith, mul_nonneg hd₂.le hlam_pos.le, by ring, ?_⟩
          have hr2' : poly r₂ = p s + (d₂ * lam) • u s := by rw [← hr2_vec]; abel
          have hfe' : poly.boundaryParam (a s) = p s + u s := by dsimp only [u]; abel
          rw [hr2', hfe']; module
        have hsees_fe := (hb_props s hsI).2.2.1 (a s) ⟨le_rfl, (gAt s hsI).param_le⟩
        exact hnot_u (onEdgeOrExtLine_of_two_reflex_on_ray hs (hp_nv s hsI) hsees_fe hrr hr₁ hr₂
          ⟨c₁, c₂, hc₁.le, hc₂.le, hc12, hcomb1⟩ hr₂_on_fe)
      · have hr₁_on_le : poly r₁ ∈ segment ℝ (p s) (poly.boundaryParam (b s)) := by
          refine ⟨1 - c₂ / lam, c₂ / lam, by
              rw [sub_nonneg, div_le_one hlam_pos]; linarith,
            div_nonneg hc₂.le hlam_pos.le, by ring, ?_⟩
          have hr1' : poly r₁ = p s + (c₂ / lam) • v s := by
            rw [← sub_add_cancel (poly r₁) (p s), hr1_vec, hlam, smul_smul,
              div_mul_cancel₀ c₂ hlam_pos.ne']; abel
          have hle' : poly.boundaryParam (b s) = p s + v s := by dsimp only [v]; abel
          rw [hr1', hle']; module
        have hsees_le := (hb_props s hsI).2.2.1 (b s) ⟨(gAt s hsI).param_le, le_rfl⟩
        exact hnot_v (onEdgeOrExtLine_of_two_reflex_on_ray hs (hp_nv s hsI) hsees_le hrr hr₁ hr₂
          hr₁_on_le ⟨d₁, d₂, hd₁.le, hd₂.le, hd12, hcomb2⟩)
  have huv_neg0 : cross (u 0) (v 0) < 0 := by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT_nn⟩
    have hu0_ne : u 0 ≠ 0 := by
      have h := (on_ray_lemma hs hccw hnotStar (gAt 0 h0I) (hgAt_max 0 h0I)).1.1
      rw [ContiguousGuard.firstEndpoint_eq] at h; exact sub_ne_zero.mpr h
    have hcov0 : ccwAngle0 (u 0) (v 0) = g.coveringAngle := by
      rw [ContiguousGuard.coveringAngle_eq]; congr 1
      · dsimp only [u, p]; rw [ha0_eq, zero_smul, add_zero, ContiguousGuard.firstEndpoint_eq]
      · dsimp only [v, p]; rw [hb0_eq, zero_smul, add_zero, ContiguousGuard.lastEndpoint_eq]
    have hlt2 : ccwAngle0 (u 0) (v 0) < 2 * Real.pi := by
      rw [ccwAngle0_eq]; split_ifs with h
      · linarith [Complex.arg_le_pi (v 0 / u 0), Real.pi_pos]
      · linarith
    exact (cross_neg_iff_pi_lt_ccwAngle0 hu0_ne).mpr ⟨hcov0.symm ▸ hpi, hlt2⟩
  have huv_all_neg : ∀ s ∈ Icc (0 : ℝ) T, cross (u s) (v s) < 0 := by
    intro s hsI
    by_contra hge; push Not at hge
    have hpos : 0 < cross (u s) (v s) := lt_of_le_of_ne hge (huv_ne_zero s hsI).symm
    obtain ⟨s', hs', h0⟩ := intermediate_value_Icc hsI.1
      (hcont_uv.mono (Icc_subset_Icc_right hsI.2)) ⟨huv_neg0.le, hpos.le⟩
    exact huv_ne_zero s' ⟨hs'.1, le_trans hs'.2 hsI.2⟩ h0
  -- Step 5: `p T ∈ poly.boundary ℝ → p T ∈ (gAt T).arc`.
  have hTI : T ∈ Icc (0 : ℝ) T := ⟨hT_nn, le_rfl⟩
  have hbd_arc_T : p T ∈ poly.boundary ℝ → p T ∈ (gAt T hTI).arc := by
    intro hpT_bd
    by_cases hg_bd : g.pos ∈ poly.boundary ℝ
    · -- `g.pos` lies on some edge `e` parallel to `w`; `p s` stays in the open interior of `e`,
      -- tracking a continuous boundary parameter `t s ∈ Ioo (a s) (b s)` for all `s ∈ [0, T]`.
      have hg_arc := hbd_arc hg_bd
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hg_arc
      obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ := hg_arc
      have ht₀_Ioo : t₀ ∈ Ioo (a 0) (b 0) := by
        rw [ha0_eq, hb0_eq]
        have hray0 := on_ray_lemma hs hccw hnotStar g hmax_i
        exact ⟨lt_of_le_of_ne ht₀_Icc.1 fun h => hray0.1.1 (by
            dsimp only [a₀] at h; rw [ContiguousGuard.firstEndpoint_eq, h, ht₀_eq]),
          lt_of_le_of_ne ht₀_Icc.2 fun h => hray0.2.1 (by
            dsimp only [b₀] at h; rw [ContiguousGuard.lastEndpoint_eq, ← h, ht₀_eq])⟩
      set kf : ℤ := ⌊t₀⌋
      set sg : ℝ := t₀ - (kf : ℝ)
      set e : Fin n := (ZMod.finEquiv n).symm (kf : ZMod n)
      set de := poly (nextVertex e) - poly e
      have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
      have hsg_Ico : sg ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le t₀), by linarith [Int.lt_floor_add_one t₀]⟩
      have hsg_eq : poly.edgePath ℝ e sg = g.pos := by
        rw [← ht₀_eq, poly.boundaryParam_eq_edgePath kf
          ⟨Int.floor_le t₀, (Int.lt_floor_add_one t₀).le⟩]
      have hsg_pos : 0 < sg := lt_of_le_of_ne hsg_Ico.1 fun h0 =>
        hp_nv 0 ⟨le_rfl, hT_nn⟩ e (by
          dsimp only [p]; rw [zero_smul, add_zero, ← hsg_eq, ← h0]; simp [Polygon.edgePath])
      have hg_e : g.pos ∈ poly.edgeSet ℝ e := by
        rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨sg, ⟨hsg_Ico.1, hsg_Ico.2.le⟩, hsg_eq⟩
      have hcr_dw : cross de w = 0 := by
        by_contra hne
        have hp0 : p 0 = g.pos := by dsimp only [p]; simp
        exact hp_notQ 0 ⟨le_rfl, hT_nn⟩ (mem_candidateSetQ_of_transverse_lines hs
          (Or.inl ⟨e, hp0.symm ▸ hg_e, cross_self de⟩) (hp_line 0 ⟨le_rfl, hT_nn⟩) hne)
      obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hde_ne hcr_dw
      have hsg_stay : ∀ s ∈ Icc (0 : ℝ) T, sg + s * lam ∈ Ioo (0 : ℝ) 1 := by
        have hne_01 : ∀ s ∈ Icc (0 : ℝ) T, sg + s * lam ≠ 0 ∧ sg + s * lam ≠ 1 := fun s hsI => by
          have hp_eq : p s = poly e + (sg + s * lam) • de := by
            have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) sg
            change poly.edgePath ℝ e sg = _ at hl
            dsimp only [p]; rw [← hsg_eq, hl, hlam]; dsimp only [de]; module
          refine ⟨fun h0 => hp_nv s hsI e (by rw [hp_eq, h0, zero_smul, add_zero]),
            fun h1 => hp_nv s hsI (nextVertex e) (by
              rw [hp_eq, h1, one_smul]; dsimp only [de]; abel)⟩
        intro s hsI
        have hcont_f : Continuous (fun r : ℝ => sg + r * lam) := by fun_prop
        constructor
        · by_contra hle; push Not at hle
          obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hsI.1 hcont_f.continuousOn
            (show (0 : ℝ) ∈ Icc (sg + s * lam) (sg + 0 * lam) from
              ⟨hle, by simpa using hsg_pos.le⟩)
          exact (hne_01 r ⟨hr.1, le_trans hr.2 hsI.2⟩).1 hr0
        · by_contra hge; push Not at hge
          obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc hsI.1 hcont_f.continuousOn
            (show (1 : ℝ) ∈ Icc (sg + 0 * lam) (sg + s * lam) from
              ⟨by simpa using hsg_Ico.2.le, hge⟩)
          exact (hne_01 r ⟨hr.1, le_trans hr.2 hsI.2⟩).2 hr1
      let tf : ℝ → ℝ := fun s => t₀ + s * lam
      have htf_bp : ∀ s ∈ Icc (0 : ℝ) T, poly.boundaryParam (tf s) = p s := fun s hsI => by
        have hI := hsg_stay s hsI
        have h1 : tf s - (kf : ℝ) = sg + s * lam := by dsimp only [tf, sg]; ring
        rw [poly.boundaryParam_eq_edgePath kf ⟨by linarith [hI.1], by linarith [hI.2]⟩, h1]
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (sg + s * lam)
        have hl0 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) sg
        change poly.edgePath ℝ e (sg + s * lam) = _ at hl
        change poly.edgePath ℝ e sg = _ at hl0
        dsimp only [p]; rw [hl, ← hsg_eq, hl0, hlam]; dsimp only [de]; module
      have htf_ne_ab : ∀ s ∈ Icc (0 : ℝ) T, tf s ≠ a s ∧ tf s ≠ b s := fun s hsI => by
        have hray_s := on_ray_lemma hs hccw hnotStar (gAt s hsI) (hgAt_max s hsI)
        refine ⟨fun h => hray_s.1.1 (by
            rw [ContiguousGuard.firstEndpoint_eq]; change poly.boundaryParam (a s) = p s
            rw [← h, htf_bp s hsI]),
          fun h => hray_s.2.1 (by
            rw [ContiguousGuard.lastEndpoint_eq]; change poly.boundaryParam (b s) = p s
            rw [← h, htf_bp s hsI])⟩
      have ha_lt_t : a T < tf T := by
        by_contra hge; push Not at hge
        have hcont_d : ContinuousOn (fun s => tf s - a s) (Icc (0 : ℝ) T) :=
          (show Continuous tf by dsimp only [tf]; fun_prop).continuousOn.sub hcont_a
        obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc' hT_nn hcont_d
          (show (0 : ℝ) ∈ Icc (tf T - a T) (tf 0 - a 0) from
            ⟨by linarith, by dsimp only [tf]; linarith [ht₀_Ioo.1]⟩)
        dsimp only at hs0
        exact (htf_ne_ab s hsI).1 (by linarith)
      have ht_lt_b : tf T < b T := by
        by_contra hge; push Not at hge
        have hcont_d : ContinuousOn (fun s => b s - tf s) (Icc (0 : ℝ) T) :=
          hcont_b.sub (show Continuous tf by dsimp only [tf]; fun_prop).continuousOn
        obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc' hT_nn hcont_d
          (show (0 : ℝ) ∈ Icc (b T - tf T) (b 0 - tf 0) from
            ⟨by linarith, by dsimp only [tf]; linarith [ht₀_Ioo.2]⟩)
        dsimp only at hs0
        exact (htf_ne_ab s hsI).2 (by linarith)
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
      exact ⟨tf T, ⟨ha_lt_t.le, ht_lt_b.le⟩, htf_bp T hTI⟩
    · -- `g.pos ∈ polyInterior poly`: `p s` never hits `poly.boundary ℝ` on `[0, T]` off `Q`!
      exfalso
      let Bd : Set ℝ := {s ∈ Icc (0 : ℝ) T | p s ∈ poly.boundary ℝ}
      have hBd_ne : Bd.Nonempty := ⟨T, hTI, hpT_bd⟩
      have hBd_bdd : BddBelow Bd := ⟨0, fun s hs => hs.1.1⟩
      have hBd_cl : IsClosed Bd :=
        (show Continuous p by dsimp only [p]; fun_prop).continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc hs.isJordanCurve_boundary.isClosed
      set s_b := sInf Bd
      have hsb_mem : s_b ∈ Bd := hBd_cl.csInf_mem hBd_ne hBd_bdd
      have hsb_pos : 0 < s_b := lt_of_le_of_ne hsb_mem.1.1 fun h0 => by
        apply hg_bd; have := hsb_mem.2; rw [← h0] at this; simpa [p] using this
      have hsb_bd := hsb_mem.2
      rw [Polygon.boundary, mem_iUnion] at hsb_bd
      obtain ⟨k, hpk⟩ := hsb_bd
      set dk := poly (nextVertex k) - poly k
      have hdk_ne : dk ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges k).symm
      by_cases hcr : cross dk w = 0
      · -- Edge `k` is parallel to `w` and `p s_b` is in the open interior of edge `k` (`∉ Q`),
        -- so `p (s_b - ε) ∈ edge k` for small `ε > 0`, contradicting minimality of `s_b`!
        rw [Polygon.edgeSet_eq_image_edgePath] at hpk
        obtain ⟨sk, hsk_I, hsk_eq⟩ := hpk
        have hsk_pos : 0 < sk := lt_of_le_of_ne hsk_I.1 fun h0 =>
          hp_nv s_b hsb_mem.1 k (by rw [← hsk_eq, ← h0]; simp [Polygon.edgePath])
        have hsk_lt1 : sk < 1 := lt_of_le_of_ne hsk_I.2 fun h1 =>
          hp_nv s_b hsb_mem.1 (nextVertex k) (by
            have hl := AffineMap.lineMap_apply_module (poly k) (poly (nextVertex k)) (1 : ℝ)
            change poly.edgePath ℝ k 1 = _ at hl
            rw [← hsk_eq, h1, hl]; simp)
        obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hdk_ne hcr
        have hlam_ne : lam ≠ 0 := fun hl => hw (by rw [hlam, hl, zero_smul])
        set ε := min (s_b / 2) (min (sk / (2 * |lam|)) ((1 - sk) / (2 * |lam|)))
        have hε_pos : 0 < ε := lt_min (by linarith) (lt_min
          (div_pos hsk_pos (mul_pos two_pos (abs_pos.mpr hlam_ne)))
          (div_pos (by linarith) (mul_pos two_pos (abs_pos.mpr hlam_ne))))
        have hε_lam : |ε * lam| ≤ min (sk / 2) ((1 - sk) / 2) := by
          rw [abs_mul, abs_of_pos hε_pos]
          refine le_min ?_ ?_
          · have hle : ε ≤ sk / (2 * |lam|) := le_trans (min_le_right _ _) (min_le_left _ _)
            have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
            have hEq : sk / (2 * |lam|) * |lam| = sk / 2 := by
              field_simp [(abs_pos.mpr hlam_ne).ne']
            linarith
          · have hle : ε ≤ (1 - sk) / (2 * |lam|) := le_trans (min_le_right _ _) (min_le_right _ _)
            have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
            have hEq : (1 - sk) / (2 * |lam|) * |lam| = (1 - sk) / 2 := by
              field_simp [(abs_pos.mpr hlam_ne).ne']
            linarith
        have hsk'_I : sk - ε * lam ∈ Icc (0 : ℝ) 1 := by
          have habs := abs_le.mp hε_lam
          exact ⟨by linarith [min_le_left (sk / 2) ((1 - sk) / 2)],
                 by linarith [min_le_right (sk / 2) ((1 - sk) / 2)]⟩
        have hp_back : p (s_b - ε) ∈ poly.boundary ℝ := by
          rw [Polygon.boundary, mem_iUnion]
          refine ⟨k, ?_⟩
          rw [Polygon.edgeSet_eq_image_edgePath]
          refine ⟨sk - ε * lam, hsk'_I, ?_⟩
          have hl1 := AffineMap.lineMap_apply_module (poly k) (poly (nextVertex k)) (sk - ε * lam)
          have hl0 := AffineMap.lineMap_apply_module (poly k) (poly (nextVertex k)) sk
          change poly.edgePath ℝ k (sk - ε * lam) = _ at hl1
          change poly.edgePath ℝ k sk = _ at hl0
          have hsub : p (s_b - ε) = p s_b - ε • w := by dsimp only [p]; module
          rw [hsub, ← hsk_eq, hl1, hl0, hlam]; dsimp only [dk]; module
        have hmem_back : s_b - ε ∈ Bd :=
          ⟨⟨by linarith [min_le_left (s_b / 2) (min (sk / (2 * |lam|)) ((1 - sk) / (2 * |lam|)))],
            by linarith [hsb_mem.1.2]⟩, hp_back⟩
        linarith [csInf_le hBd_bdd hmem_back]
      · exact hp_notQ s_b hsb_mem.1 (mem_candidateSetQ_of_transverse_lines hs
          (Or.inl ⟨k, hpk, cross_self dk⟩) (hp_line s_b hsb_mem.1) hcr)
  -- Package all final conclusions for `g' := gAt T hTI` and `Γ'`.
  obtain ⟨Γ', hΓ'_opt, hΓ'_i, hΓ'_other⟩ := hgAt_opt T hTI
  have huT_ne : u T ≠ 0 := by
    have h := (on_ray_lemma hs hccw hnotStar (gAt T hTI) (hgAt_max T hTI)).1.1
    rw [ContiguousGuard.firstEndpoint_eq] at h; exact sub_ne_zero.mpr h
  obtain ⟨hpi_T, hlt2pi_T⟩ := (cross_neg_iff_pi_lt_ccwAngle0 huT_ne).mp (huv_all_neg T hTI)
  have hcov_T : (gAt T hTI).coveringAngle = ccwAngle0 (u T) (v T) := by
    rw [ContiguousGuard.coveringAngle_eq, ContiguousGuard.firstEndpoint_eq,
      ContiguousGuard.lastEndpoint_eq]
  have hinv_T : GuardInvariants poly (gAt T hTI) := by
    have hinv_Γ := guardInvariants_of_optimal_maximal_line hs hccw hnotStar hΓ'_opt hnoQ i
      (hΓ'_i.symm ▸ hgAt_max T hTI)
      (by rw [hΓ'_i]; change a T < b T; linarith [(hb_props T hTI).1])
      (by rw [hΓ'_i]; change b T - a T < (n : ℝ); linarith [(hb_props T hTI).2.1])
      hw (hΓ'_i.symm ▸ hp_line T hTI)
      (by rw [hΓ'_i, ContiguousGuard.firstEndpoint_eq]; exact (huv_neg T hTI).1)
      (by rw [hΓ'_i, ContiguousGuard.lastEndpoint_eq]; exact (huv_neg T hTI).2)
      (by rw [hΓ'_i, hcov_T]; exact hpi_T)
      (by rw [hΓ'_i, hcov_T]; exact hlt2pi_T)
      (by rw [hΓ'_i]; exact hbd_arc_T)
    rwa [hΓ'_i] at hinv_Γ
  exact ⟨gAt T hTI, Γ', hΓ'_opt, hΓ'_i, hΓ'_other, hgAt_max T hTI, haT_eq,
    (hb_props T hTI).1, by change b T - a T < (n : ℝ); linarith [(hb_props T hTI).2.1],
    hp_line T hTI,
    by rw [ContiguousGuard.firstEndpoint_eq]; exact (huv_neg T hTI).1,
    by rw [ContiguousGuard.lastEndpoint_eq]; exact (huv_neg T hTI).2,
    hcov_T.symm ▸ hpi_T, hcov_T.symm ▸ hlt2pi_T, hbd_arc_T, hinv_T⟩

end Papers.arxiv_2412_15053
