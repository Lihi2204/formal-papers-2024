module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.LineArrangement

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Cuts and Vertex Sector Conservation in Straight-Line Arrangements

This module proves the local radial-sector decomposition around every arrangement vertex
`v ∈ segArrVerts L`, and deduces two dual consequences unconditionally under standard Lean axioms:

1. **Dual min-cut enclosure (`encloses_of_faceCut`, `cut_of_subfamily_encloses`)**: any cut
   `S_cut` of arrangement faces avoiding `outerFace` encloses every point in `S_cut` via its
   boundary elementary segments `E_cut`, and conversely every enclosing subfamily `L' ⊆ L` induces
   a face cut whose cut edges all lie inside `L'`.
2. **Vertex flow conservation (`sum_edgeCoeff_div_eq_zero`)**: for every face indicator
   `χ : ConnectedComponents ↥Kᶜ → ℤ`, the signed boundary edge weights
   `χ (leftFace L e) - χ (rightFace L e)` telescope to zero net divergence at every vertex
   `v ∈ segArrVerts L`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set

/-! ### Local radial-sector decomposition at an arrangement vertex -/

section VertexSectors

private noncomputable def expI (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  simp [expI]

private theorem continuous_expI : Continuous expI := by
  unfold expI; fun_prop

private theorem expI_add_two_pi (θ : ℝ) : expI (θ + 2 * Real.pi) = expI θ := by
  simp only [expI, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
    Complex.exp_add]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I, mul_one]

private theorem cross2_smul_expI (r₁ r₂ θ φ : ℝ) :
    cross2 (r₁ • expI θ) (r₂ • expI φ) = r₁ * r₂ * Real.sin (φ - θ) := by
  rw [cross2_apply, Real.sin_sub]
  simp only [expI, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, add_zero]
  ring

private theorem sort_le_getElem {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (S.sort (· ≤ ·))[i]'hi ≤ (S.sort (· ≤ ·))[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hlt

private theorem sort_lt_getElem {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj := by
  have hle := sort_le_getElem hi hj hij.le
  have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := fun heq ↦
    hij.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp heq)
  exact lt_of_le_of_ne hle hne

/-- Elementary subsegments of `L` incident to a point `v`. -/
noncomputable def incidentElems (L : Finset ClosedSegment) (v : ℂ) : Finset ClosedSegment := by
  classical
  exact (elemSegments L).filter fun e ↦ e.p = v ∨ e.q = v

private noncomputable def otherEnd (v : ℂ) (e : ClosedSegment) : ℂ := by
  classical
  exact if e.p = v then e.q else e.p

private theorem otherEnd_ne {L : Finset ClosedSegment} {v : ℂ} {e : ClosedSegment}
    (he : e ∈ incidentElems L v) : otherEnd v e ≠ v := by
  classical
  have h := (Finset.mem_filter.mp he).2
  unfold otherEnd
  split_ifs with hp
  · exact hp ▸ e.ne.symm
  · exact (h.resolve_left hp) ▸ e.ne

private theorem openSegment_v_otherEnd {L : Finset ClosedSegment} {v : ℂ} {e : ClosedSegment}
    (he : e ∈ incidentElems L v) :
    openSegment ℝ v (otherEnd v e) = openSegment ℝ e.p e.q := by
  classical
  have h := (Finset.mem_filter.mp he).2
  unfold otherEnd
  split_ifs with hp
  · rw [hp]
  · have hq : e.q = v := h.resolve_left hp
    rw [← hq, openSegment_symm]

private theorem segment_v_otherEnd {L : Finset ClosedSegment} {v : ℂ} {e : ClosedSegment}
    (he : e ∈ incidentElems L v) :
    segment ℝ v (otherEnd v e) = e.toSet := by
  classical
  have h := (Finset.mem_filter.mp he).2
  rw [e.toSet_eq]
  unfold otherEnd
  split_ifs with hp
  · rw [hp]
  · have hq : e.q = v := h.resolve_left hp
    rw [← hq, segment_symm]

private noncomputable def outArg (v : ℂ) (e : ClosedSegment) : ℝ :=
  Complex.arg (otherEnd v e - v)

private theorem outArg_injOn (L : Finset ClosedSegment) (v : ℂ) :
    Set.InjOn (outArg v) (incidentElems L v : Set ClosedSegment) := by
  classical
  intro e₁ h1 e₂ h2 heq
  by_contra hne
  have hm1 : e₁ ∈ elemSegments L := (Finset.mem_filter.mp h1).1
  have hm2 : e₂ ∈ elemSegments L := (Finset.mem_filter.mp h2).1
  have hne1 : otherEnd v e₁ - v ≠ 0 := sub_ne_zero.mpr (otherEnd_ne h1)
  have hne2 : otherEnd v e₂ - v ≠ 0 := sub_ne_zero.mpr (otherEnd_ne h2)
  have hn1 : 0 < ‖otherEnd v e₁ - v‖ := norm_pos_iff.mpr hne1
  have hn2 : 0 < ‖otherEnd v e₂ - v‖ := norm_pos_iff.mpr hne2
  set r : ℝ := min ‖otherEnd v e₁ - v‖ ‖otherEnd v e₂ - v‖ / 2
  have hr : 0 < r := by positivity
  have hr1 : r < ‖otherEnd v e₁ - v‖ :=
    (half_lt_self (lt_min hn1 hn2)).trans_le (min_le_left _ _)
  have hr2 : r < ‖otherEnd v e₂ - v‖ :=
    (half_lt_self (lt_min hn1 hn2)).trans_le (min_le_right _ _)
  set z : ℂ := v + r • expI (outArg v e₁)
  have h1_open : z ∈ openSegment ℝ e₁.p e₁.q := by
    rw [← openSegment_v_otherEnd h1]
    set t : ℝ := r / ‖otherEnd v e₁ - v‖
    have ht0 : 0 < t := div_pos hr hn1
    have ht1 : t < 1 := (div_lt_one hn1).mpr hr1
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    have hnorm := Complex.norm_mul_exp_arg_mul_I (otherEnd v e₁ - v)
    change (‖otherEnd v e₁ - v‖ : ℂ) * expI (outArg v e₁) = otherEnd v e₁ - v at hnorm
    simp only [z, t, Complex.real_smul]
    push_cast
    have hn1c : (‖otherEnd v e₁ - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1.ne'
    field_simp [hn1c]
    linear_combination -(r : ℂ) * hnorm
  have h2_mem : z ∈ e₂.toSet := by
    rw [← segment_v_otherEnd h2]
    set t : ℝ := r / ‖otherEnd v e₂ - v‖
    have ht0 : 0 < t := div_pos hr hn2
    have ht1 : t < 1 := (div_lt_one hn2).mpr hr2
    apply openSegment_subset_segment
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    have hnorm := Complex.norm_mul_exp_arg_mul_I (otherEnd v e₂ - v)
    change (‖otherEnd v e₂ - v‖ : ℂ) * expI (outArg v e₂) = otherEnd v e₂ - v at hnorm
    simp only [z, heq, t, Complex.real_smul]
    push_cast
    have hn2c : (‖otherEnd v e₂ - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn2.ne'
    field_simp [hn2c]
    linear_combination -(r : ℂ) * hnorm
  exact Set.disjoint_left.mp (elemSegment_open_disjoint_other hm1 hm2 hne) h1_open h2_mem

/-- **Local cyclic sector decomposition at a vertex `v ∈ segArrVerts L`**: if `incidentElems L v`
is nonempty of cardinality `d ≥ 1`, then there is a bijection `edgeOf : Fin d ≃ incidentElems L v`,
a radius `r > 0`, and a map `sectorFace : Fin d → ConnectedComponents ↥Kᶜ` such that:
1. Every point `w ∈ Metric.ball v r ∩ Kᶜ` lies in `faceSet (sectorFace j)` for some `j : Fin d`.
2. For each `j : Fin d` with `e = (edgeOf j).1`, the sector `j` immediately CCW of `e` is
   `if e.p = v then leftFace L e else rightFace L e`, and the sector `⟨(j.1 + d - 1) % d, _⟩`
   immediately CW of `e` is `if e.p = v then rightFace L e else leftFace L e`. -/
theorem exists_vertex_sectors {L : Finset ClosedSegment} {v : ℂ} (hv : v ∈ segArrVerts L)
    (hinc : (incidentElems L v).Nonempty) :
    let K := unionObjects ClosedSegment.toSet L
    let d := (incidentElems L v).card
    ∃ (edgeOf : Fin d ≃ {e // e ∈ incidentElems L v})
      (r : ℝ) (_hr : 0 < r)
      (sectorFace : Fin d → ConnectedComponents ↥Kᶜ),
      (∀ w ∈ Metric.ball v r, w ∈ Kᶜ → ∃ j : Fin d, w ∈ faceSet (sectorFace j)) ∧
      (∀ j : Fin d,
        let e := (edgeOf j).1
        sectorFace j = (if e.p = v then leftFace L e else rightFace L e) ∧
        sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hinc.card_pos⟩ =
          (if e.p = v then rightFace L e else leftFace L e)) := by
  classical
  let K := unionObjects ClosedSegment.toSet L
  let inc := incidentElems L v
  let d := inc.card
  have hd_pos : 0 < d := hinc.card_pos
  let angSet : Finset ℝ := inc.image (outArg v)
  have hang_card : angSet.card = d := Finset.card_image_of_injOn (outArg_injOn L v)
  let angles : List ℝ := angSet.sort (· ≤ ·)
  have hang_len : angles.length = d := by rw [Finset.length_sort, hang_card]
  have hang_sort : (angSet.sort (· ≤ ·)).length = d := hang_len
  -- Bijection `edgeOf : Fin d ≃ {e // e ∈ inc}` matching sorted `angles`.
  have hex_edge : ∀ j : Fin d, ∃! e : {e // e ∈ inc}, outArg v e.1 = angles[j.1]'(by omega) := by
    intro j
    have hmem : angles[j.1]'(by omega) ∈ angSet :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
    refine ⟨⟨e, he⟩, heq, fun ⟨e', he'⟩ heq' ↦ Subtype.ext ?_⟩
    exact outArg_injOn L v he' he (heq'.trans heq.symm)
  let edgeFun : Fin d → {e // e ∈ inc} := fun j ↦ (hex_edge j).choose
  have hedgeFun_arg : ∀ j : Fin d, outArg v (edgeFun j).1 = angles[j.1]'(by omega) := fun j ↦
    (hex_edge j).choose_spec.1
  have hedgeFun_inj : Function.Injective edgeFun := by
    intro j₁ j₂ heq
    have h1 : angles[j₁.1]'(by omega) = angles[j₂.1]'(by omega) := by
      rw [← hedgeFun_arg j₁, ← hedgeFun_arg j₂, heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup angSet (· ≤ ·))).mp h1)
  have hedgeFun_bij : Function.Bijective edgeFun :=
    (Fintype.bijective_iff_injective_and_card edgeFun).mpr
      ⟨hedgeFun_inj, by simp [Fintype.card_coe, d, inc]⟩
  let edgeOf : Fin d ≃ {e // e ∈ inc} := Equiv.ofBijective edgeFun hedgeFun_bij
  -- Clearance radius `r > 0` avoiding all non-incident elementary segments and all far endpoints.
  let Knoninc : Set ℂ := ⋃ e ∈ (elemSegments L) \ inc, e.toSet
  have hKnoninc_closed : IsClosed Knoninc :=
    (Finset.isCompact_biUnion _ fun e _ ↦ e.isCompact_toSet).isClosed
  have hv_not_noninc : v ∉ Knoninc := by
    intro hmem
    simp only [Knoninc, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨e, he, hve⟩ := hmem
    obtain ⟨he_elem, he_not_inc⟩ := Finset.mem_sdiff.mp he
    by_cases hend : e.p = v ∨ e.q = v
    · exact he_not_inc (Finset.mem_filter.mpr ⟨he_elem, hend⟩)
    · push Not at hend
      rw [e.toSet_eq, segment_eq_image'] at hve
      obtain ⟨t, ht, hvt⟩ := hve
      dsimp only at hvt
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hend.1 (by subst h; simpa using hvt))
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h ↦ hend.2 (by subst h; simpa using hvt))
      have hv_open : v ∈ openSegment ℝ e.p e.q :=
        ⟨1 - t, t, by linarith, ht0, by ring, by rw [← hvt, sub_smul, one_smul, smul_sub]; abel⟩
      exact elemSegment_open_disjoint_verts he_elem hv_open hv
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hKnoninc_closed.isOpen_compl v hv_not_noninc
  let dists : Finset ℝ := inc.image fun e ↦ ‖otherEnd v e - v‖
  have hdists_ne : dists.Nonempty := hinc.image _
  let r₂ : ℝ := dists.min' hdists_ne
  have hr₂ : 0 < r₂ := by
    have hmem := Finset.min'_mem dists hdists_ne
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
    change 0 < dists.min' hdists_ne
    rw [← heq]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (otherEnd_ne he))
  have hr₂_le : ∀ e ∈ inc, r₂ ≤ ‖otherEnd v e - v‖ := fun e he ↦
    Finset.min'_le dists _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  have hr_lt_r1 : r < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hr_lt_r2 : r < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  -- Characterize `Metric.ball v r ∩ K` by radial rays at `angSet`!
  have hball_mem_K_iff : ∀ w ∈ Metric.ball v r, w ≠ v →
      (w ∈ K ↔ Complex.arg (w - v) ∈ angSet) := by
    intro w hw hne
    constructor
    · intro hwK
      dsimp only [K] at hwK
      rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hwK
      obtain ⟨e, he_elem, hwe⟩ := hwK
      have he_inc : e ∈ inc := by
        by_contra hnot
        have hw1 : w ∈ Metric.ball v r₁ := Metric.ball_subset_ball hr_lt_r1.le hw
        exact hball₁ hw1 (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨he_elem, hnot⟩) hwe)
      rw [← segment_v_otherEnd he_inc, segment_eq_image'] at hwe
      obtain ⟨t, ht, hwt⟩ := hwe
      dsimp only at hwt
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hne (by subst h; simpa using hwt.symm))
      have hsub : w - v = t • (otherEnd v e - v) := by rw [← hwt]; abel
      have harg : Complex.arg (w - v) = outArg v e := by
        rw [hsub, Complex.real_smul, Complex.arg_real_mul _ ht_pos]; rfl
      rw [harg]
      exact Finset.mem_image.mpr ⟨e, he_inc, rfl⟩
    · intro harg
      obtain ⟨e, he_inc, he_arg⟩ := Finset.mem_image.mp harg
      have hne_e : otherEnd v e - v ≠ 0 := sub_ne_zero.mpr (otherEnd_ne he_inc)
      have hne_pos : 0 < ‖otherEnd v e - v‖ := norm_pos_iff.mpr hne_e
      have hnw_pos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnw_lt : ‖w - v‖ < ‖otherEnd v e - v‖ := by
        have h1 : ‖w - v‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
        linarith [hr₂_le e he_inc]
      dsimp only [K]
      rw [← unionObjects_elemSegments L]
      refine mem_unionObjects_iff.mpr ⟨e, (Finset.mem_filter.mp he_inc).1, ?_⟩
      rw [← segment_v_otherEnd he_inc, segment_eq_image']
      refine ⟨‖w - v‖ / ‖otherEnd v e - v‖,
        ⟨div_nonneg hnw_pos.le hne_pos.le, (div_le_one hne_pos).mpr hnw_lt.le⟩, ?_⟩
      dsimp only
      have h1 := Complex.norm_mul_exp_arg_mul_I (w - v)
      have h2 := Complex.norm_mul_exp_arg_mul_I (otherEnd v e - v)
      have hexp_eq : Complex.exp ((Complex.arg (w - v) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (otherEnd v e - v) : ℂ) * Complex.I) := by
        rw [← he_arg]; rfl
      rw [hexp_eq] at h1
      simp only [Complex.real_smul]; push_cast
      have hne_c : (‖otherEnd v e - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne_pos.ne'
      field_simp [hne_c]
      linear_combination -(‖w - v‖ : ℂ) * h2 + (‖otherEnd v e - v‖ : ℂ) * h1
  -- Define angular intervals `(lo j, hi j)` for the `d` sectors around `v`.
  let lo : Fin d → ℝ := fun j ↦ angles[j.1]'(by omega)
  let hi : Fin d → ℝ := fun j ↦
    if h : j.1 + 1 < d then angles[j.1 + 1]'(by omega) else angles[0]'(by omega) + 2 * Real.pi
  have hang_bounds : ∀ k (hk : k < d), -Real.pi < angles[k]'(by omega) ∧
      angles[k]'(by omega) ≤ Real.pi := by
    intro k hk
    have hmem : angles[k]'(by omega) ∈ angSet :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨e, -, heq⟩ := Finset.mem_image.mp hmem
    rw [← heq]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hlo_lt_hi : ∀ j : Fin d, lo j < hi j := by
    intro j
    dsimp only [lo, hi]
    split_ifs with hj
    · exact sort_lt_getElem (by omega) (by omega) (by omega)
    · linarith [(hang_bounds 0 hd_pos).1, (hang_bounds j.1 j.2).2]
  have harc_compl : ∀ (j : Fin d) (θ : ℝ), θ ∈ Set.Ioo (lo j) (hi j) →
      v + (r / 2) • expI θ ∈ Kᶜ := by
    intro j θ hθ hwK
    have hw_ball : v + (r / 2) • expI θ ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), norm_expI, mul_one]
      linarith
    have hw_ne : v + (r / 2) • expI θ ≠ v := by
      intro h0
      have hsub : (r / 2) • expI θ = 0 := by linear_combination h0
      have hn := congrArg norm hsub
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), norm_expI, mul_one,
        norm_zero] at hn
      linarith
    have harg_mem := (hball_mem_K_iff _ hw_ball hw_ne).mp hwK
    have harg_l : Complex.arg (v + (r / 2) • expI θ - v) ∈ angles :=
      (Finset.mem_sort (· ≤ ·)).mpr harg_mem
    obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem harg_l
    have hexp : expI θ = expI (angles[k]'hk) := by
      rw [hk_eq]
      have h1 := Complex.norm_mul_exp_arg_mul_I ((r / 2) • expI θ)
      rw [add_sub_cancel_left]
      have hnorm_eq : ‖(r / 2) • expI θ‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), norm_expI, mul_one]
      rw [hnorm_eq] at h1
      change ((r / 2 : ℝ) : ℂ) * expI (Complex.arg ((r / 2) • expI θ)) =
        ((r / 2 : ℝ) : ℂ) * expI θ at h1
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : r / 2 ≠ 0)) h1).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : θ = angles[k]'hk + (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at h
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hkb := hang_bounds k (by omega)
    rcases hθ with ⟨hθ1, hθ2⟩
    dsimp only [lo, hi] at hθ1 hθ2
    split_ifs at hθ2 with hj
    · have hjb := hang_bounds j.1 j.2
      have hj1b := hang_bounds (j.1 + 1) hj
      have hn0 : n = 0 := by
        have hlt1 : (n : ℝ) < 1 := by nlinarith
        have hgt1 : (-1 : ℝ) < (n : ℝ) := by nlinarith
        have hi1 : n < 1 := by exact_mod_cast hlt1
        have hi2 : (-1 : ℤ) < n := by exact_mod_cast hgt1
        omega
      subst hn0
      have hθk : θ = angles[k]'hk := by
        simp only [Int.cast_zero, zero_mul, add_zero] at him; exact him
      rcases lt_or_ge k (j.1 + 1) with hlt | hge
      · have hle : angles[k]'hk ≤ angles[j.1]'(by omega) :=
          sort_le_getElem (by omega) (by omega) (Nat.le_of_lt_succ hlt)
        linarith
      · have hge' : angles[j.1 + 1]'(by omega) ≤ angles[k]'hk :=
          sort_le_getElem (by omega) (by omega) hge
        linarith
    · have hj_last : j.1 = d - 1 := by omega
      have h0b := hang_bounds 0 hd_pos
      have hkd_le : angles[k]'hk ≤ angles[j.1]'(by omega) :=
        sort_le_getElem (by omega) (by omega) (by omega)
      have h0k_le : angles[0]'(by omega) ≤ angles[k]'hk :=
        sort_le_getElem (by omega) (by omega) (Nat.zero_le k)
      have hn_lt2 : n < 2 := by
        have : (n : ℝ) < 2 := by nlinarith
        exact_mod_cast this
      have hn_gt0 : 0 < n := by
        have : (0 : ℝ) < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [Int.cast_one, one_mul] at him
      linarith
  -- Define `sectorFace j` from the midpoint of `(lo j, hi j)`.
  let sectorFace : Fin d → ConnectedComponents ↥Kᶜ := fun j ↦
    let θm := (lo j + hi j) / 2
    have hθm : θm ∈ Set.Ioo (lo j) (hi j) :=
      ⟨by dsimp only [θm]; linarith [hlo_lt_hi j], by dsimp only [θm]; linarith [hlo_lt_hi j]⟩
    ConnectedComponents.mk ⟨v + (r / 2) • expI θm, harc_compl j θm hθm⟩
  have harc_mem_sector : ∀ (j : Fin d) (θ : ℝ), θ ∈ Set.Ioo (lo j) (hi j) →
      v + (r / 2) • expI θ ∈ faceSet (sectorFace j) := by
    intro j θ hθ
    let γ : ℝ → ℂ := fun t ↦ v + (r / 2) • expI t
    have hγ_cont : Continuous γ := by unfold γ expI; fun_prop
    have hγ_conn : IsPreconnected (γ '' Set.Ioo (lo j) (hi j)) :=
      isPreconnected_Ioo.image γ hγ_cont.continuousOn
    have hγ_sub : γ '' Set.Ioo (lo j) (hi j) ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩; exact harc_compl j t ht
    set θm := (lo j + hi j) / 2
    have hθm : θm ∈ Set.Ioo (lo j) (hi j) :=
      ⟨by dsimp only [θm]; linarith [hlo_lt_hi j], by dsimp only [θm]; linarith [hlo_lt_hi j]⟩
    dsimp only [sectorFace]
    rw [faceSet_mk_eq_connectedComponentIn]
    exact hγ_conn.subset_connectedComponentIn ⟨θm, hθm, rfl⟩ hγ_sub ⟨θ, hθ, rfl⟩
  -- Prove Property 1: every `w ∈ Metric.ball v r ∩ Kᶜ` lies in some `faceSet (sectorFace j)`.
  have hcover : ∀ w ∈ Metric.ball v r, w ∈ Kᶜ → ∃ j : Fin d, w ∈ faceSet (sectorFace j) := by
    intro w hw hwK
    have hvK : v ∈ K := by
      obtain ⟨e₀, he₀⟩ := hinc
      dsimp only [K]
      rw [← unionObjects_elemSegments L]
      refine mem_unionObjects_iff.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, ?_⟩
      rw [← segment_v_otherEnd he₀]; exact left_mem_segment ℝ _ _
    have hne : w ≠ v := fun h ↦ hwK (h ▸ hvK)
    have harg_not : Complex.arg (w - v) ∉ angSet := fun h ↦
      hwK ((hball_mem_K_iff w hw hne).mpr h)
    set φ : ℝ := Complex.arg (w - v)
    have hφ_b : -Real.pi < φ ∧ φ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    -- Find `j : Fin d` and `θ ∈ Set.Ioo (lo j) (hi j)` with `expI θ = expI φ`.
    have hex_j : ∃ (j : Fin d) (θ : ℝ), θ ∈ Set.Ioo (lo j) (hi j) ∧ expI θ = expI φ := by
      by_cases hlt0 : φ < angles[0]'(by omega)
      · refine ⟨⟨d - 1, by omega⟩, φ + 2 * Real.pi, ?_, expI_add_two_pi φ⟩
        have hnot : ¬ ((d - 1) + 1 < d) := by omega
        dsimp only [lo, hi]
        simp only [hnot, ↓reduceDIte]
        exact ⟨by linarith [(hang_bounds (d - 1) (by omega)).2], by linarith⟩
      · push Not at hlt0
        have hne0 : φ ≠ angles[0]'(by omega) := fun h ↦
          harg_not ((Finset.mem_sort (· ≤ ·)).mp (h ▸ List.getElem_mem (l := angles) (n := 0)
            (by omega)))
        have hgt0 : angles[0]'(by omega) < φ := lt_of_le_of_ne hlt0 hne0.symm
        by_cases hgt_last : angles[d - 1]'(by omega) < φ
        · refine ⟨⟨d - 1, by omega⟩, φ, ?_, rfl⟩
          have hnot : ¬ ((d - 1) + 1 < d) := by omega
          dsimp only [lo, hi]
          simp only [hnot, ↓reduceDIte]
          exact ⟨hgt_last, by linarith [(hang_bounds 0 hd_pos).1]⟩
        · push Not at hgt_last
          -- Find the largest `j < d - 1` with `angles[j] < φ < angles[j + 1]`.
          have hrec : ∀ k (hk : k < d), φ ≤ angles[k]'(by omega) →
              ∃ (j : Fin d) (_hj : j.1 + 1 < d),
                angles[j.1]'(by omega) < φ ∧ φ < angles[j.1 + 1]'(by omega) := by
            intro k
            induction k with
            | zero => intro _ hle; linarith
            | succ m ih =>
              intro hk hle
              have hne_k : φ ≠ angles[m + 1]'(by omega) := fun h ↦
                harg_not ((Finset.mem_sort (· ≤ ·)).mp (h ▸ List.getElem_mem (l := angles)
                  (n := m + 1) (by omega)))
              have hlt_k : φ < angles[m + 1]'(by omega) := lt_of_le_of_ne hle hne_k
              by_cases hlt_m : angles[m]'(by omega) < φ
              · exact ⟨⟨m, by omega⟩, hk, hlt_m, hlt_k⟩
              · exact ih (by omega) (le_of_not_gt hlt_m)
          obtain ⟨j, hj, h1, h2⟩ := hrec (d - 1) (by omega) hgt_last
          refine ⟨j, φ, ?_, rfl⟩
          dsimp only [lo, hi]
          simp only [hj, ↓reduceDIte]
          exact ⟨h1, h2⟩
    obtain ⟨j, θ, hθ, hexp⟩ := hex_j
    refine ⟨j, ?_⟩
    -- Radial segment connecting `v + (r / 2) • expI θ` to `w` stays in `Metric.ball v r \ {v}` at
    -- constant angle `φ ∉ angSet`, hence inside `Kᶜ`.
    have hw_rad : v + ‖w - v‖ • expI θ = w := by
      rw [hexp]
      have h1 := Complex.norm_mul_exp_arg_mul_I (w - v)
      change (‖w - v‖ : ℂ) * expI φ = w - v at h1
      simp only [Complex.real_smul]; linear_combination h1
    have hnw_pos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnw_lt : ‖w - v‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    let ρ : ℝ → ℂ := fun t ↦ v + ((1 - t) * (r / 2) + t * ‖w - v‖) • expI θ
    have hρ_cont : Continuous ρ := by unfold ρ; fun_prop
    have hρ_sub : ρ '' Set.Icc (0 : ℝ) 1 ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      set s_rad := (1 - t) * (r / 2) + t * ‖w - v‖
      have hs_pos : 0 < s_rad := by
        dsimp only [s_rad]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith [ht.2]
      have hs_lt : s_rad < r := by
        dsimp only [s_rad]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith [ht.2]
      have hball_s : ρ t ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ρ t - v = s_rad • expI θ := by simp [ρ, s_rad]
        rw [hsub, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_expI, mul_one]
        exact hs_lt
      have hne_s : ρ t ≠ v := by
        intro h0
        have : s_rad • expI θ = 0 := by linear_combination h0
        have hn := congrArg norm this
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_expI, mul_one, norm_zero] at hn
        linarith
      have harg_s : Complex.arg (ρ t - v) = φ := by
        have h1 : ρ t - v = s_rad • expI φ := by simp [ρ, s_rad, hexp]
        rw [h1, Complex.real_smul, Complex.arg_real_mul _ hs_pos]
        have h2 : expI φ = ((‖w - v‖⁻¹ : ℝ) : ℂ) * (w - v) := by
          have hnorm := Complex.norm_mul_exp_arg_mul_I (w - v)
          change (‖w - v‖ : ℂ) * expI φ = w - v at hnorm
          have hnc : (‖w - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw_pos.ne'
          rw [Complex.ofReal_inv]
          field_simp [hnc]
          rw [mul_comm]
          exact hnorm
        rw [h2, Complex.arg_real_mul _ (inv_pos.mpr hnw_pos)]
      exact harg_not (harg_s ▸ (hball_mem_K_iff _ hball_s hne_s).mp hmem)
    have h0_mem : v + (r / 2) • expI θ ∈ faceSet (sectorFace j) := harc_mem_sector j θ hθ
    have hρ0 : ρ 0 = v + (r / 2) • expI θ := by simp [ρ]
    have hρ1 : ρ 1 = w := by simpa [ρ] using hw_rad
    obtain ⟨h0K, h0mk⟩ := mem_faceSet_iff.mp h0_mem
    rw [← h0mk, faceSet_mk_eq_connectedComponentIn h0K, ← hρ1]
    have hρ_conn : IsPreconnected (ρ '' Set.Icc (0 : ℝ) 1) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected.image ρ hρ_cont.continuousOn
    exact hρ_conn.subset_connectedComponentIn ⟨0, by norm_num, hρ0⟩ hρ_sub ⟨1, by norm_num, rfl⟩
  -- Prove Property 2: side-face identification at every incident edge `e = (edgeOf j).1`.
  have hside : ∀ j : Fin d,
      let e := (edgeOf j).1
      sectorFace j = (if e.p = v then leftFace L e else rightFace L e) ∧
      sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩ =
        (if e.p = v then rightFace L e else leftFace L e) := by
    intro j
    set e := (edgeOf j).1
    have he_inc : e ∈ inc := (edgeOf j).2
    have he_elem : e ∈ elemSegments L := (Finset.mem_filter.mp he_inc).1
    have he_arg : outArg v e = angles[j.1]'(by omega) := hedgeFun_arg j
    have hne_e : otherEnd v e - v ≠ 0 := sub_ne_zero.mpr (otherEnd_ne he_inc)
    have hne_pos : 0 < ‖otherEnd v e - v‖ := norm_pos_iff.mpr hne_e
    have hr2_lt : r / 2 < ‖otherEnd v e - v‖ := by linarith [hr₂_le e he_inc]
    set p_e : ℂ := v + (r / 2) • expI (lo j)
    have hpe_open : p_e ∈ openSegment ℝ e.p e.q := by
      rw [← openSegment_v_otherEnd he_inc]
      set t : ℝ := (r / 2) / ‖otherEnd v e - v‖
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := (div_lt_one hne_pos).mpr hr2_lt
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have hnorm := Complex.norm_mul_exp_arg_mul_I (otherEnd v e - v)
      change (‖otherEnd v e - v‖ : ℂ) * expI (outArg v e) = otherEnd v e - v at hnorm
      rw [he_arg] at hnorm
      have hnorm' : otherEnd v e - v = ‖otherEnd v e - v‖ • expI (lo j) := by
        simpa only [Complex.real_smul] using hnorm.symm
      have hsmul : t • (otherEnd v e - v) = (r / 2) • expI (lo j) := by
        rw [hnorm', smul_smul, show t * ‖otherEnd v e - v‖ = r / 2 from
          div_mul_cancel₀ (r / 2) hne_pos.ne']
      calc (1 - t) • v + t • otherEnd v e
          = v + t • (otherEnd v e - v) := by rw [sub_smul, one_smul, smul_sub]; abel
        _ = p_e := by rw [hsmul]
    obtain ⟨ε, hε, hinter, hdet⟩ := exists_elemSegment_local_ball he_elem hpe_open
    obtain ⟨hleft_b, hright_b⟩ := local_halfBall_subset_sideFaces he_elem hpe_open hε hinter hdet
    -- Helper computing `segDet e (v + (r / 2) • expI φ)` via `Real.sin (φ - lo j)`.
    have hsegDet_val : ∀ φ : ℝ,
        segDet e (v + (r / 2) • expI φ) =
          (if e.p = v then 1 else -1) * ‖otherEnd v e - v‖ * (r / 2) * Real.sin (φ - lo j) := by
      intro φ
      have hnorm := Complex.norm_mul_exp_arg_mul_I (otherEnd v e - v)
      change (‖otherEnd v e - v‖ : ℂ) * expI (outArg v e) = otherEnd v e - v at hnorm
      rw [he_arg] at hnorm
      have hnorm' : otherEnd v e - v = ‖otherEnd v e - v‖ • expI (lo j) := by
        simpa only [Complex.real_smul] using hnorm.symm
      by_cases hp : e.p = v
      · simp only [hp, ↓reduceIte, one_mul]
        have hoth : otherEnd v e = e.q := by simp [otherEnd, hp]
        rw [hoth] at hnorm' ⊢
        rw [segDet_apply, hp, add_sub_cancel_left]
        nth_rw 1 [hnorm']
        rw [cross2_smul_expI]
      · simp only [hp, ↓reduceIte]
        have hq : e.q = v := ((Finset.mem_filter.mp he_inc).2).resolve_left hp
        have hoth : otherEnd v e = e.p := by simp [otherEnd, hp]
        rw [hoth] at hnorm'
        have hvec : e.q - e.p = (-‖e.p - v‖) • expI (lo j) := by
          rw [hq, neg_smul, ← hnorm']; abel
        have hshift : v + (r / 2) • expI φ - e.p = (e.q - e.p) + (r / 2) • expI φ := by
          rw [hq]; abel
        have hdet_eq : segDet e (v + (r / 2) • expI φ) =
            cross2 (e.q - e.p) ((r / 2) • expI φ) := by
          rw [segDet_apply, hshift]
          simp only [cross2_apply, Complex.add_re, Complex.add_im]
          ring
        rw [hdet_eq, hvec, cross2_smul_expI, hoth]; ring
    -- Choose `η > 0` small enough that `v + (r / 2) • expI (lo j ± η) ∈ Metric.ball p_e ε`.
    have hcont_arc : Continuous fun t : ℝ ↦ v + (r / 2) • expI t := by unfold expI; fun_prop
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hcont_arc (lo j) ε hε
    let jPrev : Fin d := ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩
    have hjPrev_hi : hi jPrev = if j.1 = 0 then lo j + 2 * Real.pi else lo j := by
      dsimp only [jPrev, lo, hi]
      by_cases hj0 : j.1 = 0
      · have hmod : (j.1 + d - 1) % d = d - 1 := by
          rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hnot' : ¬ (d - 1 + 1 < d) := by omega
        simp [hj0, hnot']
      · have hmod : (j.1 + d - 1) % d = j.1 - 1 := by
          have : j.1 + d - 1 = (j.1 - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt : (j.1 + d - 1) % d + 1 < d := by rw [hmod]; omega
        simp only [hlt, ↓reduceDIte, hj0, ↓reduceIte]
        congr 1; omega
    set η₁ : ℝ := min (min δ Real.pi) (hi j - lo j) / 2
    have hη₁_pos : 0 < η₁ := by
      have : 0 < hi j - lo j := sub_pos.mpr (hlo_lt_hi j)
      positivity
    have hη₁_lt_min : η₁ < min (min δ Real.pi) (hi j - lo j) :=
      half_lt_self (lt_min (lt_min hδ Real.pi_pos) (sub_pos.mpr (hlo_lt_hi j)))
    have hη₁_lt_δ : η₁ < δ :=
      hη₁_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hη₁_lt_pi : η₁ < Real.pi :=
      hη₁_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hη₁_lt_gap : η₁ < hi j - lo j :=
      hη₁_lt_min.trans_le (min_le_right _ _)
    have hpos_ball : v + (r / 2) • expI (lo j + η₁) ∈ Metric.ball p_e ε := by
      apply hcont
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη₁_pos]
      exact hη₁_lt_δ
    have hpos_sec : v + (r / 2) • expI (lo j + η₁) ∈ faceSet (sectorFace j) :=
      harc_mem_sector j (lo j + η₁) ⟨by linarith, by linarith⟩
    have hsin₁ : 0 < Real.sin η₁ := Real.sin_pos_of_pos_of_lt_pi hη₁_pos hη₁_lt_pi
    have hface_ccw : sectorFace j = if e.p = v then leftFace L e else rightFace L e := by
      have hdet1 := hsegDet_val (lo j + η₁)
      rw [add_sub_cancel_left] at hdet1
      by_cases hp : e.p = v
      · simp only [hp, ↓reduceIte, one_mul] at hdet1 ⊢
        have hw_left : v + (r / 2) • expI (lo j + η₁) ∈ faceSet (leftFace L e) :=
          hleft_b _ hpos_ball (by rw [hdet1]; positivity)
        exact ((mem_faceSet_iff.mp hpos_sec).2).symm.trans (mem_faceSet_iff.mp hw_left).2
      · simp only [hp, ↓reduceIte] at hdet1 ⊢
        have hw_right : v + (r / 2) • expI (lo j + η₁) ∈ faceSet (rightFace L e) :=
          hright_b _ hpos_ball (by
            rw [hdet1]; nlinarith [mul_pos hne_pos (by positivity : 0 < r / 2)])
        exact ((mem_faceSet_iff.mp hpos_sec).2).symm.trans (mem_faceSet_iff.mp hw_right).2
    -- Now the CW side (`jPrev`)!
    set η₂ : ℝ := min (min δ Real.pi) (hi jPrev - lo jPrev) / 2
    have hη₂_pos : 0 < η₂ := by
      have : 0 < hi jPrev - lo jPrev := sub_pos.mpr (hlo_lt_hi jPrev)
      positivity
    have hη₂_lt_min : η₂ < min (min δ Real.pi) (hi jPrev - lo jPrev) :=
      half_lt_self (lt_min (lt_min hδ Real.pi_pos) (sub_pos.mpr (hlo_lt_hi jPrev)))
    have hη₂_lt_δ : η₂ < δ :=
      hη₂_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hη₂_lt_pi : η₂ < Real.pi :=
      hη₂_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hη₂_lt_gap : η₂ < hi jPrev - lo jPrev :=
      hη₂_lt_min.trans_le (min_le_right _ _)
    have hneg_ball : v + (r / 2) • expI (lo j - η₂) ∈ Metric.ball p_e ε := by
      apply hcont
      rw [Real.dist_eq, show lo j - η₂ - lo j = -η₂ by ring, abs_neg, abs_of_pos hη₂_pos]
      exact hη₂_lt_δ
    have hneg_sec : v + (r / 2) • expI (lo j - η₂) ∈ faceSet (sectorFace jPrev) := by
      have hmem := harc_mem_sector jPrev (hi jPrev - η₂) ⟨by linarith, by linarith⟩
      have hexp_eq : expI (hi jPrev - η₂) = expI (lo j - η₂) := by
        rw [hjPrev_hi]
        split_ifs
        · rw [show lo j + 2 * Real.pi - η₂ = (lo j - η₂) + 2 * Real.pi by ring, expI_add_two_pi]
        · rfl
      rwa [hexp_eq] at hmem
    have hsin₂ : 0 < Real.sin η₂ := Real.sin_pos_of_pos_of_lt_pi hη₂_pos hη₂_lt_pi
    have hface_cw : sectorFace jPrev = if e.p = v then rightFace L e else leftFace L e := by
      have hdet2 := hsegDet_val (lo j - η₂)
      rw [show lo j - η₂ - lo j = -η₂ by ring, Real.sin_neg] at hdet2
      by_cases hp : e.p = v
      · simp only [hp, ↓reduceIte, one_mul] at hdet2 ⊢
        have hw_right : v + (r / 2) • expI (lo j - η₂) ∈ faceSet (rightFace L e) :=
          hright_b _ hneg_ball (by
            rw [hdet2]; nlinarith [mul_pos hne_pos (by positivity : 0 < r / 2)])
        exact ((mem_faceSet_iff.mp hneg_sec).2).symm.trans (mem_faceSet_iff.mp hw_right).2
      · simp only [hp, ↓reduceIte] at hdet2 ⊢
        have hw_left : v + (r / 2) • expI (lo j - η₂) ∈ faceSet (leftFace L e) :=
          hleft_b _ hneg_ball (by
            rw [hdet2]; nlinarith [mul_pos hne_pos (by positivity : 0 < r / 2)])
        exact ((mem_faceSet_iff.mp hneg_sec).2).symm.trans (mem_faceSet_iff.mp hw_left).2
    exact ⟨hface_ccw, hface_cw⟩
  exact ⟨edgeOf, r, hr, sectorFace, hcover, hside⟩

end VertexSectors

/-! ### Dual face-cut enclosure and subfamily cut duality -/

section DualCuts

private theorem isEnclosed_of_open_bounded_frontier {Ω K : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bd : Bornology.IsBounded Ω) (hfr : frontier Ω ⊆ K) {x : ℂ} (hxΩ : x ∈ Ω) (hxK : x ∉ K) :
    IsEnclosed K x := by
  rw [isEnclosed_iff_isBounded_connectedComponentIn]
  refine ⟨?_, hxK⟩
  -- `connectedComponentIn Kᶜ x ⊆ Ω` because `Ω` is clopen in `Kᶜ`!
  have hsub : connectedComponentIn Kᶜ x ⊆ Ω := by
    let C := connectedComponentIn Kᶜ x
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_sub : C ⊆ Kᶜ := connectedComponentIn_subset Kᶜ x
    have hU : IsOpen Ω := hΩ_open
    have hV : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
    have hcov : C ⊆ Ω ∪ (closure Ω)ᶜ := by
      intro w hw
      by_cases hwΩ : w ∈ Ω
      · exact Or.inl hwΩ
      · right
        intro hwcl
        have hwfr : w ∈ frontier Ω := ⟨hwcl, by rwa [hΩ_open.interior_eq]⟩
        exact hC_sub hw (hfr hwfr)
    have hdisj : (C ∩ (Ω ∩ (closure Ω)ᶜ)).Nonempty → False := by
      rintro ⟨w, -, hw1, hw2⟩
      exact hw2 (subset_closure hw1)
    have hne1 : (C ∩ Ω).Nonempty := ⟨x, mem_connectedComponentIn hxK, hxΩ⟩
    by_contra hnot_sub
    obtain ⟨y, hyC, hy_notΩ⟩ := Set.not_subset.mp hnot_sub
    have hy_out : y ∈ (closure Ω)ᶜ := (hcov hyC).resolve_left hy_notΩ
    have hne2 : (C ∩ (closure Ω)ᶜ).Nonempty := ⟨y, hyC, hy_out⟩
    exact hdisj (hC_conn Ω (closure Ω)ᶜ hU hV hcov hne1 hne2)
  exact hΩ_bd.subset hsub

/-- **Dual min-cut enclosure**: for any subset `S_cut` of arrangement faces of `L` that omits
`outerFace`, the elementary subsegments separating `S_cut` from its complement enclose every point
lying in a face of `S_cut`. -/
theorem encloses_of_faceCut {L : Finset ClosedSegment}
    (S_cut : Finset (ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ))
    (hout : outerFace (unionObjects ClosedSegment.toSet L)
      (isCompact_unionObjects fun s _ ↦ s.isCompact_toSet) ∉ S_cut) :
    let K := unionObjects ClosedSegment.toSet L
    let E_cut : Finset ClosedSegment := by
      classical
      exact (elemSegments L).filter fun e ↦ (leftFace L e ∈ S_cut) ≠ (rightFace L e ∈ S_cut)
    ∀ (x : ℂ) (hx : x ∈ Kᶜ),
      ConnectedComponents.mk (⟨x, hx⟩ : ↥Kᶜ) ∈ S_cut →
      IsEnclosed (unionObjects ClosedSegment.toSet E_cut) x := by
  classical
  intro K E_cut x hx hx_in
  have hK_comp : IsCompact K := isCompact_unionObjects fun s _ ↦ s.isCompact_toSet
  have hK_closed : IsClosed K := hK_comp.isClosed
  let Ω_out : Set ℂ := ⋃ f : ConnectedComponents ↥Kᶜ, if f ∈ S_cut then ∅ else faceSet f
  let Ω_in : Set ℂ := (closure Ω_out)ᶜ
  have hΩ_in_open : IsOpen Ω_in := isClosed_closure.isOpen_compl
  have hface_sub_out : ∀ f, f ∉ S_cut → faceSet f ⊆ Ω_out := by
    intro f hf w hw
    exact Set.mem_iUnion.mpr ⟨f, by simpa [hf] using hw⟩
  have hface_sub_in : ∀ f, f ∈ S_cut → faceSet f ⊆ Ω_in := by
    intro f hf w hw hw_cl
    have hopen := isOpen_faceSet hK_closed f
    obtain ⟨u, hu_f, hu_out⟩ := (_root_.mem_closure_iff.mp hw_cl) (faceSet f) hopen hw
    obtain ⟨f', hf'⟩ := Set.mem_iUnion.mp hu_out
    by_cases hf'in : f' ∈ S_cut
    · simp [hf'in] at hf'
    · simp only [hf'in, ↓reduceIte] at hf'
      have hne : f ≠ f' := fun h ↦ hf'in (h ▸ hf)
      exact Set.disjoint_left.mp (faceSet_disjoint hne) hu_f hf'
  have hΩ_in_bd : Bornology.IsBounded Ω_in := by
    have hsub : Ω_in ⊆ TauCeti.filledHull K := by
      intro w hw
      by_contra hnot
      have hw_outer : w ∈ faceSet (outerFace K hK_comp) := by
        rw [faceSet_outerFace K hK_comp]; exact hnot
      exact hw (subset_closure (hface_sub_out _ hout hw_outer))
    exact (TauCeti.isBounded_filledHull.mpr hK_comp.isBounded).subset hsub
  have hx_in_Ω : x ∈ Ω_in := hface_sub_in _ hx_in (mem_faceSet_iff.mpr ⟨hx, rfl⟩)
  have hx_not_Kcut : x ∉ unionObjects ClosedSegment.toSet E_cut := by
    intro hmem
    have hsub : E_cut ⊆ elemSegments L := Finset.filter_subset _ _
    have hxK : x ∈ K := by
      dsimp only [K]; rw [← unionObjects_elemSegments L]
      exact unionObjects_mono hsub hmem
    exact hx hxK
  -- Key step: `frontier Ω_in ⊆ unionObjects ClosedSegment.toSet E_cut`.
  have hfr_sub : frontier Ω_in ⊆ unionObjects ClosedSegment.toSet E_cut := by
    intro z hz
    have hz_cl_in : z ∈ closure Ω_in := hz.1
    have hz_not_in : z ∉ Ω_in := by
      have hz2 := hz.2
      rwa [hΩ_in_open.interior_eq] at hz2
    have hz_cl_out : z ∈ closure Ω_out := not_not.mp hz_not_in
    -- First show `z ∈ K`.
    have hzK : z ∈ K := by
      by_contra hz_compl
      set fz := ConnectedComponents.mk (⟨z, hz_compl⟩ : ↥Kᶜ)
      by_cases hfz : fz ∈ S_cut
      · exact hz_not_in (hface_sub_in fz hfz (mem_faceSet_iff.mpr ⟨hz_compl, rfl⟩))
      · have hopen := isOpen_faceSet hK_closed fz
        have hdisj : Disjoint (faceSet fz) Ω_in := Set.disjoint_left.mpr fun u hu huin ↦
          huin (subset_closure (hface_sub_out fz hfz hu))
        obtain ⟨u, hu_f, hu_in⟩ := (_root_.mem_closure_iff.mp hz_cl_in) (faceSet fz) hopen
          (mem_faceSet_iff.mpr ⟨hz_compl, rfl⟩)
        exact Set.disjoint_left.mp hdisj hu_f hu_in
    -- Split by whether `z ∈ segArrVerts L` or `z` is in the open interior of an elementary edge.
    by_cases hzV : z ∈ segArrVerts L
    · -- Vertex case: use `exists_vertex_sectors`!
      have hinc_ne : (incidentElems L z).Nonempty := by
        dsimp only [K] at hzK
        rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hzK
        obtain ⟨e, he_elem, hze⟩ := hzK
        by_cases hend : e.p = z ∨ e.q = z
        · exact ⟨e, Finset.mem_filter.mpr ⟨he_elem, hend⟩⟩
        · exfalso
          push Not at hend
          rw [e.toSet_eq, segment_eq_image'] at hze
          obtain ⟨t, ht, hzt⟩ := hze; dsimp only at hzt
          have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hend.1 (by subst h; simpa using hzt))
          have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h ↦ hend.2 (by subst h; simpa using hzt))
          exact elemSegment_open_disjoint_verts he_elem
            ⟨1 - t, t, by linarith, ht0, by ring, by rw [← hzt, sub_smul, one_smul, smul_sub]; abel⟩
            hzV
      let d := (incidentElems L z).card
      have hd_pos : 0 < d := hinc_ne.card_pos
      obtain ⟨edgeOf, r, hr, sectorFace, hcov_sec, hside_sec⟩ := exists_vertex_sectors hzV hinc_ne
      -- Find a sector `j_out` with `sectorFace j_out ∉ S_cut`.
      obtain ⟨w_out, hw_out_ball, hw_out_mem⟩ :=
        (_root_.mem_closure_iff.mp hz_cl_out) (Metric.ball z r) Metric.isOpen_ball
          (Metric.mem_ball_self hr)
      have hw_out_compl : w_out ∈ Kᶜ := by
        obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hw_out_mem
        split_ifs at hf
        · exact False.elim hf
        · exact faceSet_subset_compl f hf
      obtain ⟨j_out, hj_out⟩ := hcov_sec w_out hw_out_ball hw_out_compl
      have hj_out_not : sectorFace j_out ∉ S_cut := by
        obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hw_out_mem
        by_cases hfin : f ∈ S_cut
        · simp [hfin] at hf
        · simp only [hfin, ↓reduceIte] at hf
          have heq : sectorFace j_out = f :=
            ((mem_faceSet_iff.mp hj_out).2).symm.trans (mem_faceSet_iff.mp hf).2
          rwa [heq]
      -- Find a sector `j_in` with `sectorFace j_in ∈ S_cut` (since `Metric.ball z r ∩ Ω_in` is open
      -- and nonempty, it meets `Kᶜ`, because `K` has empty interior? Even simpler: if every sector
      -- were `∉ S_cut`, then `Metric.ball z r ∩ Kᶜ ⊆ Ω_out`, and `Kᶜ` is dense in `Metric.ball z r`
      -- so `Metric.ball z r ⊆ closure Ω_out`, contradicting `z ∈ closure Ω_in`!).
      have hex_in : ∃ j_in : Fin d, sectorFace j_in ∈ S_cut := by
        by_contra hall_out
        push Not at hall_out
        have hball_sub_cl : Metric.ball z r ⊆ closure Ω_out := by
          intro u hu
          rw [Metric.mem_closure_iff]
          intro ε hε
          -- Pick a point of `Metric.ball u (min ε (r - dist u z)) ∩ Kᶜ` (e.g. from `lineCompl` via
          -- `Metric.ball` — even simpler: a small ball around `u` cannot be contained in `K` since
          -- `Metric.ball u δ` contains a point avoiding all lines, or use `Kᶜ` dense!).
          -- Actually wait: `Metric.ball z r ∩ Ω_in` is nonempty and OPEN, so it has a point `u₀`
          -- with `Metric.ball u₀ δ ⊆ Metric.ball z r ∩ Ω_in`; we just need ANY point of `Kᶜ` in
          -- `Metric.ball u₀ δ`!
          have hsub_ball : Metric.ball u (min ε (r - dist u z)) ⊆ Metric.ball z r := fun y hy ↦ by
            rw [Metric.mem_ball] at hy ⊢
            have hlt1 : dist y u < r - dist u z :=
              lt_of_lt_of_le hy (min_le_right _ _)
            linarith [dist_triangle y u z]
          have hδ_pos : 0 < min ε (r - dist u z) :=
            lt_min hε (sub_pos.mpr (Metric.mem_ball.mp hu))
          -- Find `y ∈ Metric.ball u (min ε (r - dist u z)) ∩ Kᶜ`: pick a direction not parallel to
          -- any `s ∈ L`, or simply note `u + t • 1` / `u + t • I`? Pick `n : ℕ` with `1 + n * I`
          -- not parallel to any `s ∈ L`, just like in `LineArrangementFaces`!
          have hex_compl : ∃ y ∈ Metric.ball u (min ε (r - dist u z)), y ∈ Kᶜ := by
            let δ := min ε (r - dist u z)
            have hbad_fin : Set.Finite {n : ℕ | ∃ s ∈ L,
                cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) = 0} := by
              have hsub' : {n : ℕ | ∃ s ∈ L, cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) = 0} ⊆
                  ⋃ s ∈ L, {n : ℕ | cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) = 0} :=
                fun n ⟨s, hs, h0⟩ ↦ Set.mem_biUnion hs h0
              refine (L.finite_toSet.biUnion fun s _ ↦ ?_).subset hsub'
              refine Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ ↦ ?_
              change cross2 (s.q - s.p) (1 + (n₁ : ℂ) * Complex.I) = 0 at hn₁
              change cross2 (s.q - s.p) (1 + (n₂ : ℂ) * Complex.I) = 0 at hn₂
              simp only [cross2_apply, Complex.add_re, Complex.add_im, Complex.one_re,
                Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
                Complex.natCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
                zero_add, add_zero] at hn₁ hn₂
              by_contra hne
              have hre0 : (s.q - s.p).re = 0 :=
                (mul_eq_zero.mp (by linarith :
                  (s.q - s.p).re * ((n₁ : ℝ) - (n₂ : ℝ)) = 0)).resolve_right
                  (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
              have him0 : (s.q - s.p).im = 0 := by
                rw [hre0, zero_mul, zero_sub, neg_eq_zero] at hn₁; exact hn₁
              exact sub_ne_zero.mpr s.ne.symm (Complex.ext hre0 him0)
            obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
            set dir : ℂ := 1 + (n : ℂ) * Complex.I
            have hdir_ne : dir ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [dir] at this
            have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
            set udir : ℂ := ((‖dir‖⁻¹ : ℝ) : ℂ) * dir
            have hudir_norm : ‖udir‖ = 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hdir_pos.le),
                inv_mul_cancel₀ hdir_pos.ne']
            have hnonpar : ∀ s ∈ L, cross2 (s.q - s.p) udir ≠ 0 := by
              intro s hs h0
              apply hn.2 ⟨s, hs, ?_⟩
              have hsc : cross2 (s.q - s.p) udir = ‖dir‖⁻¹ * cross2 (s.q - s.p) dir := by
                simp only [udir, cross2_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
              rw [hsc] at h0
              exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hdir_pos.ne')
            have hbadT_fin : (⋃ s ∈ L, {t : ℝ | segDet s (u + t • udir) = 0}).Finite := by
              refine L.finite_toSet.biUnion fun s hs ↦ Set.Subsingleton.finite fun t₁ h1 t₂ h2 ↦ ?_
              change segDet s (u + t₁ • udir) = 0 at h1
              change segDet s (u + t₂ • udir) = 0 at h2
              rw [segDet_add_smul] at h1 h2
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
                (t₁ - t₂) * cross2 (s.q - s.p) udir = 0)).resolve_right (hnonpar s hs))
            obtain ⟨t, ht_Ioo, ht_good⟩ := ((Set.Ioo_infinite hδ_pos).sdiff hbadT_fin).nonempty
            refine ⟨u + t • udir, ?_, fun hmem ↦ ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg ht_Ioo.1.le, hudir_norm, mul_one]
              exact ht_Ioo.2
            · obtain ⟨s, hs, hzs⟩ := mem_unionObjects_iff.mp hmem
              rw [← s.image_toCurve_Icc] at hzs
              obtain ⟨τ, -, hτ⟩ := hzs
              exact ht_good (Set.mem_biUnion hs
                (by change segDet s _ = 0; rw [← hτ]; exact segDet_toCurve s τ))
          obtain ⟨y, hy_ball, hy_compl⟩ := hex_compl
          obtain ⟨j, hj⟩ := hcov_sec y (hsub_ball hy_ball) hy_compl
          refine ⟨y, hface_sub_out (sectorFace j) (hall_out j) hj, ?_⟩
          rw [dist_comm]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) (min_le_left _ _)
        obtain ⟨u, hu_ball, hu_in⟩ :=
          (_root_.mem_closure_iff.mp hz_cl_in) (Metric.ball z r) Metric.isOpen_ball
            (Metric.mem_ball_self hr)
        exact hu_in (hball_sub_cl hu_ball)
      obtain ⟨j_in, hj_in⟩ := hex_in
      -- Discrete intermediate value around the cycle `Fin d`: find `j` where `sectorFace j ∈ S_cut`
      -- differs from `sectorFace (j - 1) ∈ S_cut`!
      have hex_jump : ∃ j : Fin d,
          (sectorFace j ∈ S_cut) ≠
          (sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩ ∈ S_cut) := by
        by_contra hall_same
        push Not at hall_same
        have hstep : ∀ k : ℕ, (sectorFace ⟨(j_in.1 + k) % d, Nat.mod_lt _ hd_pos⟩ ∈ S_cut) ↔
            (sectorFace j_in ∈ S_cut) := by
          intro k
          induction k with
          | zero => simp [Nat.mod_eq_of_lt j_in.2]
          | succ m ih =>
            let j1 : Fin d := ⟨(j_in.1 + (m + 1)) % d, Nat.mod_lt _ hd_pos⟩
            have hprev : (⟨(j1.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
                ⟨(j_in.1 + m) % d, Nat.mod_lt _ hd_pos⟩ := by
              apply Fin.ext
              dsimp only [j1]
              have h1 : (j_in.1 + (m + 1)) % d + d - 1 = (j_in.1 + (m + 1)) % d + (d - 1) := by
                omega
              rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h2 : j_in.1 + (m + 1) + (d - 1) = (j_in.1 + m) + d := by omega
              rw [h2, Nat.add_mod_right]
            have hsame := hall_same j1
            rw [hprev] at hsame
            exact (eq_iff_iff.mp hsame).trans ih
        have hdiff_k : (j_in.1 + (j_out.1 + d - j_in.1)) % d = j_out.1 := by
          have : j_in.1 + (j_out.1 + d - j_in.1) = j_out.1 + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j_out.2]
        have hmem_out := (hstep (j_out.1 + d - j_in.1)).mpr hj_in
        have heq_j : (⟨(j_in.1 + (j_out.1 + d - j_in.1)) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
            j_out := Fin.ext hdiff_k
        rw [heq_j] at hmem_out
        exact hj_out_not hmem_out
      obtain ⟨j, hj_jump⟩ := hex_jump
      set e := (edgeOf j).1
      have he_inc : e ∈ incidentElems L z := (edgeOf j).2
      have he_elem : e ∈ elemSegments L := (Finset.mem_filter.mp he_inc).1
      obtain ⟨h1, h2⟩ := hside_sec j
      have he_cut : e ∈ E_cut := by
        refine Finset.mem_filter.mpr ⟨he_elem, ?_⟩
        by_cases hp : e.p = z
        · have hp' : (edgeOf j).1.p = z := hp
          simp only [hp', ↓reduceIte] at h1 h2
          change sectorFace j = leftFace L e at h1
          change sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩ = rightFace L e at h2
          rwa [← h1, ← h2]
        · have hp' : (edgeOf j).1.p ≠ z := hp
          simp only [hp', ↓reduceIte] at h1 h2
          change sectorFace j = rightFace L e at h1
          change sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩ = leftFace L e at h2
          intro heq
          exact hj_jump (by rw [h1, h2, heq])
      have hze : z ∈ e.toSet := by
        rcases (Finset.mem_filter.mp he_inc).2 with hp | hq
        · rw [← hp, e.toSet_eq]; exact left_mem_segment ℝ _ _
        · rw [← hq, e.toSet_eq]; exact right_mem_segment ℝ _ _
      exact mem_unionObjects_iff.mpr ⟨e, he_cut, hze⟩
    · -- Interior edge point case: `z ∈ openSegment ℝ e.p e.q` for a unique `e ∈ elemSegments L`.
      dsimp only [K] at hzK
      rw [← unionObjects_elemSegments L, mem_unionObjects_iff] at hzK
      obtain ⟨e, he_elem, hze⟩ := hzK
      have he_verts := elemSegment_endpoints_mem_verts he_elem
      have hz_nep : z ≠ e.p := fun h ↦ hzV (h ▸ he_verts.1)
      have hz_neq : z ≠ e.q := fun h ↦ hzV (h ▸ he_verts.2)
      have hz_open : z ∈ openSegment ℝ e.p e.q := by
        rw [e.toSet_eq, segment_eq_image'] at hze
        obtain ⟨t, ht, hzt⟩ := hze; dsimp only at hzt
        have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hz_nep (by subst h; simpa using hzt.symm))
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h ↦ hz_neq (by subst h; simpa using hzt.symm))
        exact ⟨1 - t, t, by linarith, ht0, by ring,
          by rw [← hzt, sub_smul, one_smul, smul_sub]; abel⟩
      obtain ⟨ε, hε, hinter, hdet⟩ := exists_elemSegment_local_ball he_elem hz_open
      obtain ⟨hleft_b, hright_b⟩ := local_halfBall_subset_sideFaces he_elem hz_open hε hinter hdet
      -- If both `leftFace L e` and `rightFace L e` lie in `S_cut`, then `ball z ε ∩ Ω_out = ∅`
      -- (contradicting `z ∈ closure Ω_out`); if neither does, then `ball z ε ⊆ closure Ω_out`
      -- (contradicting `z ∈ closure Ω_in`).
      have he_cut : e ∈ E_cut := by
        refine Finset.mem_filter.mpr ⟨he_elem, ?_⟩
        intro hsame
        by_cases hL_in : leftFace L e ∈ S_cut
        · have hR_in : rightFace L e ∈ S_cut := hsame ▸ hL_in
          obtain ⟨w, hw_ball, hw_out⟩ :=
            (_root_.mem_closure_iff.mp hz_cl_out) (Metric.ball z ε) Metric.isOpen_ball
              (Metric.mem_ball_self hε)
          obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hw_out
          by_cases hfin : f ∈ S_cut
          · simp [hfin] at hf
          · simp only [hfin, ↓reduceIte] at hf
            have hw_compl : w ∈ Kᶜ := faceSet_subset_compl f hf
            have hdet_ne : segDet e w ≠ 0 := by
              intro h0
              have hwe := (hdet w hw_ball).mpr h0
              exact hw_compl (by
                dsimp only [K]; rw [← unionObjects_elemSegments L]
                exact mem_unionObjects_iff.mpr ⟨e, he_elem, hwe⟩)
            rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
            · have hwf := hright_b w hw_ball hneg
              have heq : f = rightFace L e :=
                ((mem_faceSet_iff.mp hf).2).symm.trans (mem_faceSet_iff.mp hwf).2
              exact hfin (heq ▸ hR_in)
            · have hwf := hleft_b w hw_ball hpos
              have heq : f = leftFace L e :=
                ((mem_faceSet_iff.mp hf).2).symm.trans (mem_faceSet_iff.mp hwf).2
              exact hfin (heq ▸ hL_in)
        · have hR_not : rightFace L e ∉ S_cut := fun h ↦ hL_in (hsame.symm ▸ h)
          have hball_cl : Metric.ball z ε ⊆ closure Ω_out := by
            intro u hu
            by_cases h0 : segDet e u = 0
            · rw [Metric.mem_closure_iff]
              intro η hη
              set δ := min (η / 2) ((ε - dist u z) / 2)
              have hδ : 0 < δ := lt_min (by positivity)
                (by linarith [Metric.mem_ball.mp hu])
              set y := u + δ • leftNormal e
              have hy_ball : y ∈ Metric.ball z ε := by
                rw [Metric.mem_ball]
                have hdyu : dist y u = δ := by
                  rw [dist_eq_norm]; simp only [y, add_sub_cancel_left, norm_smul,
                    Real.norm_of_nonneg hδ.le, norm_leftNormal, mul_one]
                have hδ2 : δ ≤ (ε - dist u z) / 2 := min_le_right _ _
                linarith [dist_triangle y u z, Metric.mem_ball.mp hu]
              have hy_pos : 0 < segDet e y := by
                rw [segDet_add_leftNormal e h0]
                exact mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm))
              refine ⟨y, hface_sub_out _ hL_in (hleft_b y hy_ball hy_pos), ?_⟩
              rw [dist_comm, dist_eq_norm]
              simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
                norm_leftNormal, mul_one]
              linarith [min_le_left (η / 2) ((ε - dist u z) / 2)]
            · rcases lt_or_gt_of_ne h0 with hneg | hpos
              · exact subset_closure (hface_sub_out _ hR_not (hright_b u hu hneg))
              · exact subset_closure (hface_sub_out _ hL_in (hleft_b u hu hpos))
          obtain ⟨u, hu_ball, hu_in⟩ :=
            (_root_.mem_closure_iff.mp hz_cl_in) (Metric.ball z ε) Metric.isOpen_ball
              (Metric.mem_ball_self hε)
          exact hu_in (hball_cl hu_ball)
      exact mem_unionObjects_iff.mpr ⟨e, he_cut, hze⟩
  exact isEnclosed_of_open_bounded_frontier hΩ_in_open hΩ_in_bd hfr_sub hx_in_Ω hx_not_Kcut

/-- **Subfamily-to-cut duality**: any subfamily `L' ⊆ L` induces a face cut `S_cut'` avoiding
`outerFace`, containing the face of every `x ∈ Kᶜ` enclosed by `L'`, and having every boundary
elementary edge contained in some segment of `L'`. -/
theorem cut_of_subfamily_encloses {L L' : Finset ClosedSegment} (hsub : L' ⊆ L) :
    let K := unionObjects ClosedSegment.toSet L
    let K' := unionObjects ClosedSegment.toSet L'
    have hK_comp : IsCompact K := isCompact_unionObjects fun s _ ↦ s.isCompact_toSet
    ∃ S_cut : Finset (ConnectedComponents ↥Kᶜ),
      outerFace K hK_comp ∉ S_cut ∧
      (∀ (x : ℂ) (hx : x ∈ Kᶜ), IsEnclosed K' x →
        ConnectedComponents.mk (⟨x, hx⟩ : ↥Kᶜ) ∈ S_cut) ∧
      (∀ e ∈ elemSegments L,
        (leftFace L e ∈ S_cut) ≠ (rightFace L e ∈ S_cut) →
        ∃ s ∈ L', e.toSet ⊆ s.toSet) := by
  classical
  intro K K' hK_comp
  have : Finite (ConnectedComponents ↥Kᶜ) := finite_connectedComponents_compl_unionSegments L
  have : Fintype (ConnectedComponents ↥Kᶜ) :=
    Fintype.ofFinite (ConnectedComponents ↥Kᶜ)
  have hK'_comp : IsCompact K' := isCompact_unionObjects fun s _ ↦ s.isCompact_toSet
  have hK'_closed : IsClosed K' := hK'_comp.isClosed
  have hK'sub : K' ⊆ K := unionObjects_mono hsub
  let S_cut : Finset (ConnectedComponents ↥Kᶜ) :=
    Finset.univ.filter fun f ↦ faceSet f ⊆ TauCeti.filledHull K'
  refine ⟨S_cut, ?_, ?_, ?_⟩
  · intro hout
    have hsub_hull : faceSet (outerFace K hK_comp) ⊆ TauCeti.filledHull K' :=
      (Finset.mem_filter.mp hout).2
    have hsub_hullK : TauCeti.filledHull K' ⊆ TauCeti.filledHull K :=
      TauCeti.filledHull_mono hK'sub
    rw [faceSet_outerFace K hK_comp] at hsub_hull
    obtain ⟨w, hw⟩ := faceSet_nonempty (outerFace K hK_comp)
    rw [faceSet_outerFace K hK_comp] at hw
    exact hw (hsub_hullK (hsub_hull hw))
  · intro x hx hencl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [faceSet_mk_eq_connectedComponentIn hx]
    have hx_compl' : x ∈ K'ᶜ := fun h ↦ hx (hK'sub h)
    have hcc_sub : connectedComponentIn Kᶜ x ⊆ connectedComponentIn K'ᶜ x :=
      connectedComponentIn_mono x (Set.compl_subset_compl.mpr hK'sub)
    intro w hw
    have hw_cc' : w ∈ connectedComponentIn K'ᶜ x := hcc_sub hw
    have hbd_x : Bornology.IsBounded (connectedComponentIn K'ᶜ x) :=
      (isEnclosed_iff_isBounded_connectedComponentIn K' x).mp hencl |>.1
    rw [TauCeti.mem_filledHull_iff, ← connectedComponentIn_eq hw_cc']
    exact hbd_x
  · intro e he_elem hdiff
    set mid := e.toCurve (1 / 2)
    have hmid_open : mid ∈ openSegment ℝ e.p e.q := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [mid, ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
    have hmid_K' : mid ∈ K' := by
      by_contra hnot
      obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hK'_closed.isOpen_compl mid hnot
      obtain ⟨ε₂, hε₂, hinter, hdet⟩ := exists_elemSegment_local_ball he_elem hmid_open
      obtain ⟨hleft_b, hright_b⟩ :=
        local_halfBall_subset_sideFaces he_elem hmid_open hε₂ hinter hdet
      set δ := min ε₁ ε₂ / 2
      have hδ : 0 < δ := by positivity
      have hδ1 : δ < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
      have hδ2 : δ < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
      set wL := mid + δ • leftNormal e
      set wR := mid + (-δ) • leftNormal e
      have hwL_b1 : wL ∈ Metric.ball mid ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [wL, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, norm_leftNormal, mul_one]; exact hδ1
      have hwR_b1 : wR ∈ Metric.ball mid ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [wR, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg hδ.le, norm_leftNormal, mul_one]; exact hδ1
      have hwL_b2 : wL ∈ Metric.ball mid ε₂ := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [wL, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, norm_leftNormal, mul_one]; exact hδ2
      have hwR_b2 : wR ∈ Metric.ball mid ε₂ := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [wR, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg hδ.le, norm_leftNormal, mul_one]; exact hδ2
      have hnorm_pos : 0 < ‖e.q - e.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e.ne.symm)
      have hwL_f : wL ∈ faceSet (leftFace L e) :=
        hleft_b wL hwL_b2 (by rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))]; positivity)
      have hwR_f : wR ∈ faceSet (rightFace L e) :=
        hright_b wR hwR_b2 (by rw [segDet_add_leftNormal e (segDet_toCurve e (1 / 2))]; nlinarith)
      -- `Metric.ball mid ε₁` is convex (hence connected) and contained in `K'ᶜ`, so `wL` and `wR`
      -- lie in the SAME connected component of `K'ᶜ`!
      have hsame_cc : connectedComponentIn K'ᶜ wL = connectedComponentIn K'ᶜ wR :=
        connectedComponentIn_eq
          ((convex_ball mid ε₁).isPreconnected.subset_connectedComponentIn hwL_b1 hball₁ hwR_b1)
      -- Show `faceSet f ⊆ TauCeti.filledHull K' ↔ w ∈ TauCeti.filledHull K'` for `w ∈ faceSet f`.
      have hface_iff : ∀ (f : ConnectedComponents ↥Kᶜ) {w : ℂ}, w ∈ faceSet f →
          (f ∈ S_cut ↔ Bornology.IsBounded (connectedComponentIn K'ᶜ w)) := by
        intro f w hw
        constructor
        · intro hf
          have hwf : w ∈ TauCeti.filledHull K' := (Finset.mem_filter.mp hf).2 hw
          exact TauCeti.mem_filledHull_iff.mp hwf
        · intro hbd
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ ?_⟩
          have hwK : w ∈ Kᶜ := faceSet_subset_compl f hw
          have hf_eq : faceSet f = connectedComponentIn Kᶜ w := by
            rw [← (mem_faceSet_iff.mp hw).2, faceSet_mk_eq_connectedComponentIn hwK]
          rw [hf_eq] at hu
          have hu_cc' : u ∈ connectedComponentIn K'ᶜ w :=
            connectedComponentIn_mono w (Set.compl_subset_compl.mpr hK'sub) hu
          rw [TauCeti.mem_filledHull_iff, ← connectedComponentIn_eq hu_cc']
          exact hbd
      have hiff : leftFace L e ∈ S_cut ↔ rightFace L e ∈ S_cut := by
        rw [hface_iff _ hwL_f, hface_iff _ hwR_f, hsame_cc]
      exact hdiff (propext hiff)
    -- Since `mid ∈ K'`, `mid ∈ s.toSet` for some `s ∈ L' ⊆ L`; then `e.toSet ⊆ s.toSet`.
    obtain ⟨s, hsL', hmid_s⟩ := mem_unionObjects_iff.mp hmid_K'
    refine ⟨s, hsL', ?_⟩
    have hsL : s ∈ L := hsub hsL'
    obtain ⟨s₀, hs₀L, hsub₀⟩ := exists_parent_of_mem_elemSegments he_elem
    -- `s` and `s₀` must be parallel (otherwise `mid ∈ s₀.toSet ∩ s.toSet` is in `segArrVerts L`,
    -- contradicting `elemSegment_open_disjoint_verts`!).
    have hpar : cross2 (s.q - s.p) (s₀.q - s₀.p) = 0 := by
      by_contra hnp
      have hmid_V := inter_mem_segArrVerts hs₀L hsL hnp
        (hsub₀ (e.toSet_eq ▸ openSegment_subset_segment ℝ _ _ hmid_open)) hmid_s
      exact elemSegment_open_disjoint_verts he_elem hmid_open hmid_V
    -- So `e` lies on the line of `s`, and neither `s.p` nor `s.q` lies in `openSegment ℝ e.p e.q`!
    have hcol_e : ∀ w ∈ e.toSet, segDet s w = 0 := by
      have hp := hsub₀ (e.toSet_eq ▸ left_mem_segment ℝ e.p e.q)
      have hq := hsub₀ (e.toSet_eq ▸ right_mem_segment ℝ e.p e.q)
      rw [← s₀.image_toCurve_Icc] at hp hq
      obtain ⟨u, -, hu⟩ := hp
      obtain ⟨v, -, hv⟩ := hq
      have he_vec : e.q - e.p = (v - u) • (s₀.q - s₀.p) := by
        rw [← hu, ← hv]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      have hpar_e : cross2 (s.q - s.p) (e.q - e.p) = 0 := by
        rw [he_vec]
        simp only [cross2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hpar ⊢
        linear_combination (v - u) * hpar
      have hmid_det : segDet s mid = 0 := by
        rw [← s.image_toCurve_Icc] at hmid_s
        obtain ⟨τ, -, hτ⟩ := hmid_s
        rw [← hτ]
        exact segDet_toCurve s τ
      intro w hw
      rw [← e.image_toCurve_Icc] at hw
      obtain ⟨tw, -, rfl⟩ := hw
      have hw_shift : e.toCurve tw = mid + (tw - 1 / 2) • (e.q - e.p) := by
        simp only [mid, ClosedSegment.toCurve_apply, Complex.real_smul]; push_cast; ring
      rw [hw_shift, segDet_add_smul, hmid_det, hpar_e, mul_zero, add_zero]
    obtain ⟨tp, htp⟩ := (segDet_eq_zero_iff s e.p).mp
      (hcol_e e.p (e.toSet_eq ▸ left_mem_segment ℝ _ _))
    obtain ⟨tq, htq⟩ := (segDet_eq_zero_iff s e.q).mp
      (hcol_e e.q (e.toSet_eq ▸ right_mem_segment ℝ _ _))
    have hmid_t : mid = s.toCurve ((tp + tq) / 2) := by
      simp only [mid, ClosedSegment.toCurve_apply, htp, htq, Complex.real_smul]; push_cast; ring
    rw [← s.image_toCurve_Icc] at hmid_s
    obtain ⟨tm, htm, htmeq⟩ := hmid_s
    have htm_eq : (tp + tq) / 2 = tm := s.injective_toCurve (hmid_t.symm.trans htmeq.symm)
    have hsp_not : s.p ∉ openSegment ℝ e.p e.q := fun hm ↦
      elemSegment_open_disjoint_verts he_elem hm (endpoints_mem_segArrVerts hsL).1
    have hsq_not : s.q ∉ openSegment ℝ e.p e.q := fun hm ↦
      elemSegment_open_disjoint_verts he_elem hm (endpoints_mem_segArrVerts hsL).2
    have hbetween : ∀ u : ℝ, (tp < u ∧ u < tq) ∨ (tq < u ∧ u < tp) →
        s.toCurve u ∈ openSegment ℝ e.p e.q := by
      intro u hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(tq - u) / (tq - tp), (u - tp) / (tq - tp), div_pos (by linarith) (by linarith),
          div_pos (by linarith) (by linarith),
          by field_simp [show tq - tp ≠ 0 by linarith]; ring, ?_⟩
        rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
        have hne' : ((tq : ℂ) - (tp : ℂ)) ≠ 0 := by exact_mod_cast (show tq - tp ≠ 0 by linarith)
        push_cast; field_simp [hne']; ring
      · refine ⟨(u - tq) / (tp - tq), (tp - u) / (tp - tq), div_pos (by linarith) (by linarith),
          div_pos (by linarith) (by linarith),
          by field_simp [show tp - tq ≠ 0 by linarith]; ring, ?_⟩
        rw [htp, htq]; simp only [ClosedSegment.toCurve_apply, Complex.real_smul]
        have hne' : ((tp : ℂ) - (tq : ℂ)) ≠ 0 := by exact_mod_cast (show tp - tq ≠ 0 by linarith)
        push_cast; field_simp [hne']; ring
    have h0_out : ¬ ((tp < 0 ∧ 0 < tq) ∨ (tq < 0 ∧ 0 < tp)) := fun h ↦ by
      have hm := hbetween 0 h
      have h0s : s.toCurve 0 = s.p := by simp [ClosedSegment.toCurve_apply]
      exact hsp_not (h0s ▸ hm)
    have h1_out : ¬ ((tp < 1 ∧ 1 < tq) ∨ (tq < 1 ∧ 1 < tp)) := fun h ↦ by
      have hm := hbetween 1 h
      have h1s : s.toCurve 1 = s.q := by simp [ClosedSegment.toCurve_apply]
      exact hsq_not (h1s ▸ hm)
    have htp_ne_tq : tp ≠ tq := fun h ↦ e.ne (by rw [htp, htq, h])
    have htp_Icc : tp ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have htq_le0 : tq ≤ 0 := by
          by_contra hgt; push Not at hgt; exact h0_out (Or.inl ⟨hlt, hgt⟩)
        linarith [htm.1]
      · by_contra hgt; push Not at hgt
        have htq_ge1 : 1 ≤ tq := by
          by_contra hlt; push Not at hlt; exact h1_out (Or.inr ⟨hlt, hgt⟩)
        linarith [htm.2]
    have htq_Icc : tq ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have htp_le0 : tp ≤ 0 := by
          by_contra hgt; push Not at hgt; exact h0_out (Or.inr ⟨hlt, hgt⟩)
        linarith [htm.1]
      · by_contra hgt; push Not at hgt
        have htp_ge1 : 1 ≤ tp := by
          by_contra hlt; push Not at hlt; exact h1_out (Or.inl ⟨hlt, hgt⟩)
        linarith [htm.2]
    have hp_in : e.p ∈ s.toSet := s.image_toCurve_Icc ▸ ⟨tp, htp_Icc, htp.symm⟩
    have hq_in : e.q ∈ s.toSet := s.image_toCurve_Icc ▸ ⟨tq, htq_Icc, htq.symm⟩
    rw [e.toSet_eq]
    exact s.convex_toSet.segment_subset hp_in hq_in

end DualCuts

/-! ### Telescoping vertex flow conservation -/

section VertexFlowConservation

/-- Signed boundary edge coefficient `χ (leftFace L e) - χ (rightFace L e)` induced by an
arbitrary integer face weight `χ`. -/
@[expose] noncomputable def faceEdgeCoeff (L : Finset ClosedSegment)
    (χ : ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ → ℤ)
    (e : ClosedSegment) : ℤ :=
  χ (leftFace L e) - χ (rightFace L e)

/-- Characterization of `faceEdgeCoeff` as the left-minus-right face-weight difference. -/
theorem faceEdgeCoeff_eq (L : Finset ClosedSegment)
    (χ : ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ → ℤ)
    (e : ClosedSegment) :
    faceEdgeCoeff L χ e = χ (leftFace L e) - χ (rightFace L e) := rfl

/-- **Telescoping vertex flow conservation**: for every integer face weight `χ` and every
arrangement vertex `v ∈ segArrVerts L`, the net outward flow of `faceEdgeCoeff L χ` at `v` equals
`0`. -/
theorem sum_faceEdgeCoeff_div_eq_zero (L : Finset ClosedSegment)
    (χ : ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ → ℤ)
    {v : ℂ} (hv : v ∈ segArrVerts L) :
    ∑ e ∈ elemSegments L,
      ((@ite _ (e.p = v) (Classical.propDecidable _) (faceEdgeCoeff L χ e) 0) -
       (@ite _ (e.q = v) (Classical.propDecidable _) (faceEdgeCoeff L χ e) 0)) = 0 := by
  classical
  -- Restrict sum to `incidentElems L v`.
  have hsum_inc : ∑ e ∈ elemSegments L,
      ((if e.p = v then faceEdgeCoeff L χ e else 0) -
       (if e.q = v then faceEdgeCoeff L χ e else 0)) =
      ∑ e ∈ incidentElems L v,
        (if e.p = v then faceEdgeCoeff L χ e else -faceEdgeCoeff L χ e) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun e : ClosedSegment ↦ e.p = v ∨ e.q = v)
        (elemSegments L))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hor := (Finset.mem_filter.mp he).2
      by_cases hp : e.p = v
      · have hq : e.q ≠ v := fun h ↦ e.ne (hp.trans h.symm)
        simp [hp, hq]
      · have hq : e.q = v := hor.resolve_left hp
        simp [hp, hq]
    · intro e he hnot
      have hneither : ¬ (e.p = v ∨ e.q = v) := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨he, h⟩)
      push Not at hneither
      simp [hneither.1, hneither.2]
  rw [hsum_inc]
  by_cases hinc : (incidentElems L v).Nonempty
  · let d := (incidentElems L v).card
    have hd_pos : 0 < d := hinc.card_pos
    obtain ⟨edgeOf, _, _, sectorFace, _, hside⟩ := exists_vertex_sectors hv hinc
    -- Reindex the sum over `Fin d` via `edgeOf`.
    have hreindex : ∑ e ∈ incidentElems L v,
        (if e.p = v then faceEdgeCoeff L χ e else -faceEdgeCoeff L χ e) =
        ∑ j : Fin d,
          (χ (sectorFace j) - χ (sectorFace ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩)) := by
      rw [← Finset.sum_coe_sort (incidentElems L v)]
      rw [← Equiv.sum_comp edgeOf]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨h1, h2⟩ := hside j
      dsimp only [faceEdgeCoeff] at h1 h2 ⊢
      by_cases hp : (edgeOf j).1.p = v
      · simp only [hp, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2]
      · simp only [hp, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2]; ring
    rw [hreindex, Finset.sum_sub_distrib]
    -- The map `j ↦ ⟨(j.1 + d - 1) % d, _⟩` is a bijection on `Fin d`!
    let prev : Fin d ≃ Fin d :=
      { toFun := fun j ↦ ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩
        invFun := fun j ↦ ⟨(j.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
        left_inv := fun j ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.1 + d - 1 + 1 = j.1 + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun j ↦ by
          apply Fin.ext; dsimp only
          have h1 : (j.1 + 1) % d + d - 1 = (j.1 + 1) % d + (d - 1) := by omega
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : j.1 + 1 + (d - 1) = j.1 + d := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
    have hshift : ∑ j : Fin d, χ (sectorFace (prev j)) = ∑ j : Fin d, χ (sectorFace j) :=
      Equiv.sum_comp prev (fun j ↦ χ (sectorFace j))
    change (∑ j : Fin d, χ (sectorFace j)) - (∑ j : Fin d, χ (sectorFace (prev j))) = 0
    rw [hshift, sub_self]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hinc, Finset.sum_empty]

end VertexFlowConservation

end Papers.arxiv_2402_17322
