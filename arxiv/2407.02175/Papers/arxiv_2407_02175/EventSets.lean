module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "Interaction spaces:
   towards a universal mathematical theory of complex systems", arXiv:2407.02175 (v1),
   https://arxiv.org/abs/2407.02175. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02175.Defs

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological Structure and Constructors for Event Sets

This module establishes the topological structure of discrete/continuous sets of time events
(Definition 3.5 and Remark 3.6):

1. Every discrete/continuous set of time events `T` is closed in `ℝ`.
2. Each discrete point `{t_j}` (`j ∈ N`) and each continuous interval `[t_k^1, t_k^2]` (`k ∈ M`)
   is an exact connected component of `T` (proved via a shared Baire-category endpoint obstruction).
3. Neither `harmonicAccumulationSet` (Remark 3.6(b)) nor an unbounded ray `[a, +∞)` admits an
   event decomposition under Definition 3.5.
4. Reusable `IsDiscrContEventSet` constructors for finite sets, closed intervals `[a, b]`,
   bounded `[t_st, b]`, and shifted lattices `{t_st + n | n ∈ ℕ}`.

## Main declarations

- `Papers.arxiv_2407_02175.IsEventDecomposition.isClosed`,
  `Papers.arxiv_2407_02175.IsDiscrContEventSet.isClosed`
- `Papers.arxiv_2407_02175.IsEventDecomposition.connectedComponentIn_pts`,
  `Papers.arxiv_2407_02175.IsEventDecomposition.connectedComponentIn_ivl`
- `Papers.arxiv_2407_02175.not_isDiscrContEventSet_Ici`,
  `Papers.arxiv_2407_02175.harmonicAccumulationSet`,
  `Papers.arxiv_2407_02175.not_isDiscrContEventSet_harmonicAccumulationSet`
- `Papers.arxiv_2407_02175.isDiscrContEventSet_of_finite`,
  `Papers.arxiv_2407_02175.isDiscrContEventSet_Icc`,
  `Papers.arxiv_2407_02175.isDiscrContEventSet_timeInterval_coe`,
  `Papers.arxiv_2407_02175.isDiscrContEventSet_natShift`

## Source correspondence

- `IS.tex`, Def. `\label{def:setOftimeEvents}` and Rem. 3.6(b) (lines 1162-1210)
- `IS.tex`, Subsec. 4.1 `T^{\mathrm{o}} := [t_{\mathrm{st}}, t_{\mathrm{end}}]` check (line 1702)
-/

public section

namespace Papers.arxiv_2407_02175

/-! ### Basic membership and closedness -/

section EventSetTopology

theorem IsEventDecomposition.pts_subset {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {j : ℕ} (hj : j ∈ N) :
    pts j ∈ T := by
  rw [h.eq_union]
  exact Or.inl (Set.mem_biUnion hj rfl)

theorem IsEventDecomposition.ivl_subset {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {k : ℕ} (hk : k ∈ M) :
    Set.Icc (ivlL k) (ivlR k) ⊆ T := by
  intro t ht
  rw [h.eq_union]
  exact Or.inr (Set.mem_biUnion hk ht)

theorem IsDiscrContEventSet.subset_timeInterval {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (h : IsDiscrContEventSet tst tend T) : T ⊆ timeInterval tst tend := by
  rw [isDiscrContEventSet_iff] at h
  rcases h with ⟨_, _, _, _, _, hd⟩
  exact hd.subset_timeInterval

/-- Every set admitting an event decomposition is closed in `ℝ`. -/
theorem IsEventDecomposition.isClosed {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) : IsClosed T := by
  rw [isClosed_iff_accPt]
  intro t ht
  rcases h.accPt_mem_ivl t ht with ⟨k, hk, hmem⟩
  exact h.ivl_subset hk hmem

/-- Every discrete/continuous set of time events is closed in `ℝ`. -/
theorem IsDiscrContEventSet.isClosed {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (h : IsDiscrContEventSet tst tend T) : IsClosed T := by
  rw [isDiscrContEventSet_iff] at h
  rcases h with ⟨_, _, _, _, _, hd⟩
  exact hd.isClosed

private theorem accPt_uIcc_of_ne {a b : ℝ} (hab : a ≠ b) :
    AccPt b (Filter.principal (Set.uIcc a b)) := by
  rw [accPt_principal_real_iff]
  intro δ hδ
  rcases lt_trichotomy a b with hlt | heq | hgt
  · set s := max a (b - δ / 2)
    have hs_ge_a : a ≤ s := le_max_left _ _
    have hs_lt_b : s < b := max_lt hlt (sub_lt_self b (half_pos hδ))
    have hs_uIcc : s ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hlt.le]
      exact ⟨hs_ge_a, hs_lt_b.le⟩
    have hs_Ioo : s ∈ Set.Ioo (b - δ) (b + δ) :=
      ⟨lt_of_lt_of_le (sub_lt_sub_left (half_lt_self hδ) b) (le_max_right _ _),
        hs_lt_b.trans (lt_add_of_pos_right b hδ)⟩
    exact ⟨s, ⟨hs_uIcc, hs_Ioo⟩, hs_lt_b.ne⟩
  · exact (hab heq).elim
  · set s := min a (b + δ / 2)
    have hs_le_a : s ≤ a := min_le_left _ _
    have hb_lt_s : b < s := lt_min hgt (lt_add_of_pos_right b (half_pos hδ))
    have hs_uIcc : s ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_ge hgt.le]
      exact ⟨hb_lt_s.le, hs_le_a⟩
    have hs_Ioo : s ∈ Set.Ioo (b - δ) (b + δ) :=
      ⟨(sub_lt_self b hδ).trans hb_lt_s,
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    exact ⟨s, ⟨hs_uIcc, hs_Ioo⟩, hb_lt_s.ne'⟩

private theorem accPt_of_Icc_subset {T : Set ℝ} {a b z : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ T) (hz : z ∈ Set.Icc a b) :
    AccPt z (Filter.principal T) := by
  let w : ℝ := if z = a then b else a
  have hne : w ≠ z := by
    dsimp only [w]
    split_ifs with hza
    · subst hza; exact hab.ne'
    · exact fun h ↦ hza h.symm
  have hu : Set.uIcc w z ⊆ Set.Icc a b := by
    dsimp only [w]
    split_ifs with hza
    · subst hza
      rw [Set.uIcc_of_ge hab.le]
    · rw [Set.uIcc_of_le hz.1]
      exact fun u hu ↦ ⟨hu.1, hu.2.trans hz.2⟩
  exact (accPt_uIcc_of_ne hne).mono (Filter.principal_mono.mpr (hu.trans hsub))

private theorem IsEventDecomposition.mem_Icc_not_mem_Ioo_of_disjoint
    {tst : ℝ} {tend : EReal} {N M : Set ℕ} {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T)
    {z : ℝ} (hz : ∃ k ∈ M, z = ivlL k ∨ z = ivlR k) :
    ∀ m ∈ M, ¬ (ivlL m < z ∧ z < ivlR m) := by
  intro m hm ⟨hml, hmr⟩
  rcases hz with ⟨k, hk, rfl | rfl⟩
  · have hmk : m ≠ k := fun heq ↦ by subst heq; exact lt_irrefl _ hml
    exact Set.disjoint_left.mp (h.ivl_disjoint hm hk hmk)
      ⟨hml.le, hmr.le⟩ ⟨le_rfl, (h.ivl_lt k hk).le⟩
  · have hmk : m ≠ k := fun heq ↦ by subst heq; exact lt_irrefl _ hmr
    exact Set.disjoint_left.mp (h.ivl_disjoint hm hk hmk)
      ⟨hml.le, hmr.le⟩ ⟨(h.ivl_lt k hk).le, le_rfl⟩

private theorem IsEventDecomposition.not_Icc_subset_of_endpoints
    {tst : ℝ} {tend : EReal} {N M : Set ℕ} {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T)
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc a b ⊆ T)
    (ha : ∀ m ∈ M, ¬ (ivlL m < a ∧ a < ivlR m))
    (hb : ∀ m ∈ M, ¬ (ivlL m < b ∧ b < ivlR m))
    (hno_full : ¬ ∃ m ∈ M, a = ivlL m ∧ b = ivlR m) : False := by
  let U : Set ℝ := ⋃ m ∈ M, Set.Ioo (ivlL m) (ivlR m)
  let K0 : Set ℝ := Set.Icc a b \ U
  have hU_open : IsOpen U := isOpen_biUnion fun m _ ↦ isOpen_Ioo
  have hK0_closed : IsClosed K0 := isClosed_Icc.sdiff hU_open
  have hK0_sub : K0 ⊆ (ivlL '' M) ∪ (ivlR '' M) := by
    intro z hz
    have hz_acc := accPt_of_Icc_subset hab hsub hz.1
    rcases h.accPt_mem_ivl z hz_acc with ⟨m, hm, hmL, hmR⟩
    have hz_not_Ioo : ¬ (ivlL m < z ∧ z < ivlR m) := fun hIoo ↦
      hz.2 (Set.mem_biUnion hm hIoo)
    rcases lt_or_eq_of_le hmL with hmL_lt | hmL_eq
    · have hmR_eq : z = ivlR m :=
        le_antisymm hmR (le_of_not_gt fun hlt ↦ hz_not_Ioo ⟨hmL_lt, hlt⟩)
      exact Or.inr ⟨m, hm, hmR_eq.symm⟩
    · exact Or.inl ⟨m, hm, hmL_eq⟩
  have hK0_cnt : K0.Countable :=
    ((Set.countable_univ.image ivlL).union (Set.countable_univ.image ivlR)).mono <| by
      intro z hz
      rcases hK0_sub hz with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
      · exact Or.inl (Set.mem_image_of_mem _ (Set.mem_univ m))
      · exact Or.inr (Set.mem_image_of_mem _ (Set.mem_univ m))
  let K1 : Set ℝ := closure (K0 \ {a, b})
  have hK1_closed : IsClosed K1 := isClosed_closure
  have hK1_sub_K0 : K1 ⊆ K0 := closure_minimal Set.sdiff_subset hK0_closed
  have hK0_diff_ne : (K0 \ {a, b}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hIoo_sub : Set.Ioo a b ⊆ U := by
      intro w hw
      by_contra hwU
      have hwK0 : w ∈ K0 := ⟨⟨hw.1.le, hw.2.le⟩, hwU⟩
      have hw_not_ab : w ∉ ({a, b} : Set ℝ) := by
        rintro (rfl | rfl) <;> linarith [hw.1, hw.2]
      have hmem : w ∈ K0 \ {a, b} := ⟨hwK0, hw_not_ab⟩
      rw [hemp] at hmem
      exact hmem
    let mid : ℝ := (a + b) / 2
    have hmid_Ioo : mid ∈ Set.Ioo a b := by dsimp only [mid]; exact ⟨by linarith, by linarith⟩
    rcases Set.mem_iUnion₂.mp (hIoo_sub hmid_Ioo) with ⟨m, hm, hmidL, hmidR⟩
    have hconn : Set.Ioo a b ⊆ Set.Ioo (ivlL m) (ivlR m) := by
      let V : Set ℝ := ⋃ m' ∈ {m' ∈ M | m' ≠ m}, Set.Ioo (ivlL m') (ivlR m')
      have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
      have hdisj_UV : Disjoint (Set.Ioo (ivlL m) (ivlR m)) V := by
        rw [Set.disjoint_left]
        intro x hx hxV
        rcases Set.mem_iUnion₂.mp hxV with ⟨m', ⟨hm', hne⟩, hx'⟩
        exact Set.disjoint_left.mp (h.ivl_disjoint hm' hm hne)
          ⟨hx'.1.le, hx'.2.le⟩ ⟨hx.1.le, hx.2.le⟩
      have hcov : Set.Ioo a b ⊆ Set.Ioo (ivlL m) (ivlR m) ∪ V := by
        intro x hx
        rcases Set.mem_iUnion₂.mp (hIoo_sub hx) with ⟨m', hm', hx'⟩
        by_cases hmm' : m' = m
        · subst hmm'; exact Or.inl hx'
        · exact Or.inr (Set.mem_biUnion ⟨hm', hmm'⟩ hx')
      have hsub_or := isPreconnected_Ioo.subset_or_subset isOpen_Ioo hV_open
        hdisj_UV hcov
      rcases hsub_or with h1 | h2
      · exact h1
      · exfalso
        exact Set.disjoint_left.mp hdisj_UV ⟨hmidL, hmidR⟩ (h2 hmid_Ioo)
    have hle_a : ivlL m ≤ a := by
      by_contra hgt
      push Not at hgt
      let w := (a + min b (ivlL m)) / 2
      have h1 : a < min b (ivlL m) := lt_min hab hgt
      have hw_Ioo : w ∈ Set.Ioo a b := by
        dsimp only [w]
        exact ⟨by linarith, by linarith [min_le_left b (ivlL m)]⟩
      have hw_lt : w < ivlL m := by
        dsimp only [w]
        linarith [min_le_right b (ivlL m)]
      exact hw_lt.not_ge (hconn hw_Ioo).1.le
    have hge_b : b ≤ ivlR m := by
      by_contra hlt
      push Not at hlt
      let w := (max a (ivlR m) + b) / 2
      have h1 : max a (ivlR m) < b := max_lt hab hlt
      have hw_Ioo : w ∈ Set.Ioo a b := by
        dsimp only [w]
        exact ⟨by linarith [le_max_left a (ivlR m)], by linarith⟩
      have hw_gt : ivlR m < w := by
        dsimp only [w]
        linarith [le_max_right a (ivlR m)]
      exact hw_gt.not_ge (hconn hw_Ioo).2.le
    have ha_eq : a = ivlL m := le_antisymm
      (le_of_not_gt fun hlt ↦ ha m hm ⟨hlt, hab.trans_le hge_b⟩) hle_a
    have hb_eq : b = ivlR m := le_antisymm hge_b
      (le_of_not_gt fun hlt ↦ hb m hm ⟨hle_a.trans_lt hab, hlt⟩)
    exact hno_full ⟨m, hm, ha_eq, hb_eq⟩
  have hK1_ne : K1.Nonempty := hK0_diff_ne.mono subset_closure
  have : Nonempty ↥K1 := hK1_ne.to_subtype
  have : Countable ↥K1 := (hK0_cnt.mono hK1_sub_K0).to_subtype
  have : CompleteSpace ↥K1 := hK1_closed.completeSpace_coe
  have : BaireSpace ↥K1 := inferInstance
  have hUnion : (⋃ y : ↥K1, ({y} : Set ↥K1)) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ⟨y, rfl⟩
  rcases nonempty_interior_of_iUnion_of_closed
      (fun y : ↥K1 ↦ (isClosed_singleton : IsClosed ({y} : Set ↥K1))) hUnion with
    ⟨y, ⟨z, hz⟩⟩
  have hzy : z = y := interior_subset hz
  rw [hzy] at hz
  have hy_open : IsOpen ({y} : Set ↥K1) :=
    isOpen_iff_mem_nhds.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]
      exact mem_interior_iff_mem_nhds.mp hz
  rw [isOpen_induced_iff] at hy_open
  rcases hy_open with ⟨V, hV_open, hV_eq⟩
  rcases Metric.isOpen_iff.mp hV_open (y : ℝ) (by
    have hy0 : y ∈ ({y} : Set ↥K1) := rfl
    rwa [← hV_eq] at hy0) with ⟨δ, hδ_pos, hδ_ball⟩
  have hV_sing : ∀ w ∈ K1, w ∈ V → w = (y : ℝ) := by
    intro w hwK hwV
    have hmem : (⟨w, hwK⟩ : ↥K1) ∈ ((Subtype.val : ↥K1 → ℝ) ⁻¹' V) := hwV
    rw [hV_eq] at hmem
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have hy_not_ab : (y : ℝ) ∉ ({a, b} : Set ℝ) := by
    intro hyab
    have h_nhds : V ∈ nhds (y : ℝ) := hV_open.mem_nhds (by
      have hy0 : y ∈ ({y} : Set ↥K1) := rfl
      rwa [← hV_eq] at hy0)
    rcases mem_closure_iff_nhds.mp y.2 V h_nhds with ⟨w, hwV, hwK0diff⟩
    have hwy := hV_sing w (subset_closure hwK0diff) hwV
    exact hwK0diff.2 (hwy ▸ hyab)
  have hy_mem_K0 : (y : ℝ) ∈ K0 := hK1_sub_K0 y.2
  have ha_lt_y : a < (y : ℝ) :=
    lt_of_le_of_ne hy_mem_K0.1.1 fun heq ↦ hy_not_ab (Or.inl heq.symm)
  have hy_lt_b : (y : ℝ) < b :=
    lt_of_le_of_ne hy_mem_K0.1.2 fun heq ↦ hy_not_ab (Or.inr heq)
  let δL := min δ ((y : ℝ) - a)
  have hδL_pos : 0 < δL := lt_min hδ_pos (sub_pos.mpr ha_lt_y)
  let wL := (y : ℝ) - δL / 2
  have hwL_lt_y : wL < (y : ℝ) := sub_lt_self _ (half_pos hδL_pos)
  have ha_lt_wL : a < wL := by
    have h1 : δL / 2 < (y : ℝ) - a :=
      lt_of_lt_of_le (half_lt_self hδL_pos) (min_le_right _ _)
    dsimp only [wL]
    linarith
  have hwL_in_U : wL ∈ U := by
    by_contra hnot
    have hwL_K0 : wL ∈ K0 := ⟨⟨ha_lt_wL.le, hwL_lt_y.le.trans hy_mem_K0.1.2⟩, hnot⟩
    have hwL_not_ab : wL ∉ ({a, b} : Set ℝ) := by
      intro hmem
      rcases hmem with hwa | hwb
      · exact ha_lt_wL.ne' hwa
      · exact (hwL_lt_y.trans hy_lt_b).ne hwb
    have hwL_K1 : wL ∈ K1 := subset_closure ⟨hwL_K0, hwL_not_ab⟩
    have hwL_ball : wL ∈ Metric.ball (y : ℝ) δ := by
      rw [Real.ball_eq_Ioo]
      have h1 : δL / 2 < δ := lt_of_lt_of_le (half_lt_self hδL_pos) (min_le_left _ _)
      dsimp only [wL]
      exact ⟨by linarith, by linarith⟩
    exact hwL_lt_y.ne (hV_sing wL hwL_K1 (hδ_ball hwL_ball))
  rcases Set.mem_iUnion₂.mp hwL_in_U with ⟨m₁, hm₁, hm₁L, hm₁R⟩
  have hy_le_m₁R : (y : ℝ) ≤ ivlR m₁ := by
    by_contra hlt
    push Not at hlt
    have hm₁R_K0 : ivlR m₁ ∈ K0 :=
      ⟨⟨(ha_lt_wL.trans hm₁R).le, hlt.le.trans hy_mem_K0.1.2⟩, fun hU ↦ by
        rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hmL, hmR⟩
        exact h.mem_Icc_not_mem_Ioo_of_disjoint ⟨m₁, hm₁, Or.inr rfl⟩ m hm ⟨hmL, hmR⟩⟩
    have hm₁R_not_ab : ivlR m₁ ∉ ({a, b} : Set ℝ) := by
      intro hmem
      rcases hmem with h1 | h2
      · exact (ha_lt_wL.trans hm₁R).ne' h1
      · exact (hlt.trans hy_lt_b).ne h2
    have hm₁R_K1 : ivlR m₁ ∈ K1 := subset_closure ⟨hm₁R_K0, hm₁R_not_ab⟩
    have hm₁R_ball : ivlR m₁ ∈ Metric.ball (y : ℝ) δ := by
      rw [Real.ball_eq_Ioo]
      have h1 : δL / 2 < δ := lt_of_lt_of_le (half_lt_self hδL_pos) (min_le_left _ _)
      have h2 : wL < ivlR m₁ := hm₁R
      dsimp only [wL] at h2
      exact ⟨by linarith, by linarith⟩
    exact hlt.ne (hV_sing (ivlR m₁) hm₁R_K1 (hδ_ball hm₁R_ball))
  have hy_eq_m₁R : (y : ℝ) = ivlR m₁ := by
    have hy_not_Ioo : ¬ (ivlL m₁ < (y : ℝ) ∧ (y : ℝ) < ivlR m₁) := fun hIoo ↦
      hy_mem_K0.2 (Set.mem_biUnion hm₁ hIoo)
    exact le_antisymm hy_le_m₁R (le_of_not_gt fun hlt ↦ hy_not_Ioo ⟨hm₁L.trans hwL_lt_y, hlt⟩)
  let δR := min δ (b - (y : ℝ))
  have hδR_pos : 0 < δR := lt_min hδ_pos (sub_pos.mpr hy_lt_b)
  let wR := (y : ℝ) + δR / 2
  have hy_lt_wR : (y : ℝ) < wR := lt_add_of_pos_right _ (half_pos hδR_pos)
  have hwR_lt_b : wR < b := by
    have h1 : δR / 2 < b - (y : ℝ) :=
      lt_of_lt_of_le (half_lt_self hδR_pos) (min_le_right _ _)
    dsimp only [wR]
    linarith
  have hwR_in_U : wR ∈ U := by
    by_contra hnot
    have hwR_K0 : wR ∈ K0 := ⟨⟨(ha_lt_y.trans hy_lt_wR).le, hwR_lt_b.le⟩, hnot⟩
    have hwR_not_ab : wR ∉ ({a, b} : Set ℝ) := by
      intro hmem
      rcases hmem with h1 | h2
      · exact (ha_lt_y.trans hy_lt_wR).ne' h1
      · exact hwR_lt_b.ne h2
    have hwR_K1 : wR ∈ K1 := subset_closure ⟨hwR_K0, hwR_not_ab⟩
    have hwR_ball : wR ∈ Metric.ball (y : ℝ) δ := by
      rw [Real.ball_eq_Ioo]
      have h1 : δR / 2 < δ := lt_of_lt_of_le (half_lt_self hδR_pos) (min_le_left _ _)
      dsimp only [wR]
      exact ⟨by linarith, by linarith⟩
    exact hy_lt_wR.ne' (hV_sing wR hwR_K1 (hδ_ball hwR_ball))
  rcases Set.mem_iUnion₂.mp hwR_in_U with ⟨m₂, hm₂, hm₂L, hm₂R⟩
  have hm₂L_le_y : ivlL m₂ ≤ (y : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hm₂L_K0 : ivlL m₂ ∈ K0 :=
      ⟨⟨(ha_lt_y.trans hlt).le, (hm₂L.trans hwR_lt_b).le⟩, fun hU ↦ by
        rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hmL, hmR⟩
        exact h.mem_Icc_not_mem_Ioo_of_disjoint ⟨m₂, hm₂, Or.inl rfl⟩ m hm ⟨hmL, hmR⟩⟩
    have hm₂L_not_ab : ivlL m₂ ∉ ({a, b} : Set ℝ) := by
      intro hmem
      rcases hmem with h1 | h2
      · exact (ha_lt_y.trans hlt).ne' h1
      · exact (hm₂L.trans hwR_lt_b).ne h2
    have hm₂L_K1 : ivlL m₂ ∈ K1 := subset_closure ⟨hm₂L_K0, hm₂L_not_ab⟩
    have hm₂L_ball : ivlL m₂ ∈ Metric.ball (y : ℝ) δ := by
      rw [Real.ball_eq_Ioo]
      have h1 : δR / 2 < δ := lt_of_lt_of_le (half_lt_self hδR_pos) (min_le_left _ _)
      have h2 : ivlL m₂ < wR := hm₂L
      dsimp only [wR] at h2
      exact ⟨by linarith, by linarith⟩
    exact hlt.ne' (hV_sing (ivlL m₂) hm₂L_K1 (hδ_ball hm₂L_ball))
  have hy_eq_m₂L : (y : ℝ) = ivlL m₂ := by
    have hy_not_Ioo : ¬ (ivlL m₂ < (y : ℝ) ∧ (y : ℝ) < ivlR m₂) := fun hIoo ↦
      hy_mem_K0.2 (Set.mem_biUnion hm₂ hIoo)
    exact le_antisymm (le_of_not_gt fun hlt ↦ hy_not_Ioo ⟨hlt, hy_lt_wR.trans hm₂R⟩) hm₂L_le_y
  have hm₁_ne_m₂ : m₁ ≠ m₂ := fun heq ↦ by
    subst heq
    have := h.ivl_lt m₁ hm₁
    linarith
  have h_eq : ivlR m₁ = ivlL m₂ := hy_eq_m₁R.symm.trans hy_eq_m₂L
  exact Set.disjoint_left.mp (h.ivl_disjoint hm₁ hm₂ hm₁_ne_m₂)
    ⟨(h.ivl_lt m₁ hm₁).le, le_rfl⟩
    ⟨h_eq.symm.le, h_eq.le.trans (h.ivl_lt m₂ hm₂).le⟩

/-- In a discrete/continuous event set, each discrete instant `{t_j}` (`j ∈ N`) is its own
connected component. -/
theorem IsEventDecomposition.connectedComponentIn_pts {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {j : ℕ} (hj : j ∈ N) :
    connectedComponentIn T (pts j) = {pts j} := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hne
    have hsub : Set.uIcc x (pts j) ⊆ T :=
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hx
        (mem_connectedComponentIn (h.pts_subset hj))).trans (connectedComponentIn_subset T (pts j))
    have hacc : AccPt (pts j) (Filter.principal T) :=
      (accPt_uIcc_of_ne hne).mono (Filter.principal_mono.mpr hsub)
    rcases h.accPt_mem_ivl (pts j) hacc with ⟨k, hk, hmem⟩
    exact h.pts_notMem_ivl j hj k hk hmem
  · exact Set.singleton_subset_iff.mpr (mem_connectedComponentIn (h.pts_subset hj))

private theorem IsEventDecomposition.no_left_extend {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {k : ℕ} (hk : k ∈ M)
    {x : ℝ} (hx : x < ivlL k) (hsub : Set.Icc x (ivlL k) ⊆ T) : False := by
  have hx_acc : AccPt x (Filter.principal T) := accPt_of_Icc_subset hx hsub ⟨le_rfl, hx.le⟩
  rcases h.accPt_mem_ivl x hx_acc with ⟨m, hm, hmL, hmR⟩
  have hmk : m ≠ k := fun heq ↦ by subst heq; exact hx.not_ge hmL
  have hmR_le : ivlR m ≤ ivlL k := by
    by_contra hgt
    push Not at hgt
    exact Set.disjoint_left.mp (h.ivl_disjoint hm hk hmk)
      ⟨hmL.trans hx.le, hgt.le⟩ ⟨le_rfl, (h.ivl_lt k hk).le⟩
  have hmR_lt : ivlR m < ivlL k := lt_of_le_of_ne hmR_le fun heq ↦
    Set.disjoint_left.mp (h.ivl_disjoint hm hk hmk)
      ⟨(h.ivl_lt m hm).le, le_rfl⟩ ⟨heq.symm.le, heq.le.trans (h.ivl_lt k hk).le⟩
  refine h.not_Icc_subset_of_endpoints hmR_lt
    (fun w hw ↦ hsub ⟨hmR.trans hw.1, hw.2⟩)
    (h.mem_Icc_not_mem_Ioo_of_disjoint ⟨m, hm, Or.inr rfl⟩)
    (h.mem_Icc_not_mem_Ioo_of_disjoint ⟨k, hk, Or.inl rfl⟩) ?_
  rintro ⟨m', hm', hm'L, hm'R⟩
  have hmm' : m ≠ m' := fun heq ↦ by subst heq; linarith [h.ivl_lt m hm]
  exact Set.disjoint_left.mp (h.ivl_disjoint hm hm' hmm')
    ⟨(h.ivl_lt m hm).le, le_rfl⟩ ⟨hm'L.symm.le, (hm'R ▸ hmR_lt.le)⟩

private theorem IsEventDecomposition.no_right_extend {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {k : ℕ} (hk : k ∈ M)
    {x : ℝ} (hx : ivlR k < x) (hsub : Set.Icc (ivlR k) x ⊆ T) : False := by
  have hx_acc : AccPt x (Filter.principal T) := accPt_of_Icc_subset hx hsub ⟨hx.le, le_rfl⟩
  rcases h.accPt_mem_ivl x hx_acc with ⟨m, hm, hmL, hmR⟩
  have hmk : m ≠ k := fun heq ↦ by subst heq; exact hx.not_ge hmR
  have hk_le_mL : ivlR k ≤ ivlL m := by
    by_contra hlt
    push Not at hlt
    exact Set.disjoint_left.mp (h.ivl_disjoint hk hm hmk.symm)
      ⟨(h.ivl_lt k hk).le, le_rfl⟩ ⟨hlt.le, hx.le.trans hmR⟩
  have hk_lt_mL : ivlR k < ivlL m := lt_of_le_of_ne hk_le_mL fun heq ↦
    Set.disjoint_left.mp (h.ivl_disjoint hk hm hmk.symm)
      ⟨(h.ivl_lt k hk).le, le_rfl⟩ ⟨heq.symm.le, heq.le.trans (h.ivl_lt m hm).le⟩
  refine h.not_Icc_subset_of_endpoints hk_lt_mL
    (fun w hw ↦ hsub ⟨hw.1, hw.2.trans hmL⟩)
    (h.mem_Icc_not_mem_Ioo_of_disjoint ⟨k, hk, Or.inr rfl⟩)
    (h.mem_Icc_not_mem_Ioo_of_disjoint ⟨m, hm, Or.inl rfl⟩) ?_
  rintro ⟨m', hm', hm'L, hm'R⟩
  have hkm' : k ≠ m' := fun heq ↦ by subst heq; linarith [h.ivl_lt k hk]
  exact Set.disjoint_left.mp (h.ivl_disjoint hk hm' hkm')
    ⟨(h.ivl_lt k hk).le, le_rfl⟩ ⟨hm'L.symm.le, (hm'R ▸ hk_lt_mL.le)⟩

/-- In a discrete/continuous event set, each continuous event interval `[t_k^1, t_k^2]` (`k ∈ M`)
is the connected component of every point inside it. -/
theorem IsEventDecomposition.connectedComponentIn_ivl {tst : ℝ} {tend : EReal} {N M : Set ℕ}
    {pts ivlL ivlR : ℕ → ℝ} {T : Set ℝ}
    (h : IsEventDecomposition tst tend N M pts ivlL ivlR T) {k : ℕ} (hk : k ∈ M)
    {u : ℝ} (hu : u ∈ Set.Icc (ivlL k) (ivlR k)) :
    connectedComponentIn T u = Set.Icc (ivlL k) (ivlR k) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx_sub : Set.uIcc x u ⊆ T :=
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hx
        (mem_connectedComponentIn (h.ivl_subset hk hu))).trans (connectedComponentIn_subset T u)
    by_contra hx_not
    rcases not_and_or.mp hx_not with hxL | hxR
    · have hlt : x < ivlL k := lt_of_not_ge hxL
      have hIcc : Set.Icc x (ivlL k) ⊆ T := fun w hw ↦
        hx_sub (Set.mem_uIcc.mpr (Or.inl ⟨hw.1, hw.2.trans hu.1⟩))
      exact h.no_left_extend hk hlt hIcc
    · have hlt : ivlR k < x := lt_of_not_ge hxR
      have hIcc : Set.Icc (ivlR k) x ⊆ T := fun w hw ↦
        hx_sub (Set.mem_uIcc.mpr (Or.inr ⟨hu.2.trans hw.1, hw.2⟩))
      exact h.no_right_extend hk hlt hIcc
  · exact isPreconnected_Icc.subset_connectedComponentIn hu (h.ivl_subset hk)

/-- An unbounded closed ray `[a, +∞)` is NOT a discrete/continuous event set under Definition 3.5
(relevant to Section 4.1 when `t_end = +∞` and `T^o = [t_st, +∞)`). -/
theorem not_isDiscrContEventSet_Ici (tst : ℝ) (tend : EReal) (a : ℝ) :
    ¬ IsDiscrContEventSet tst tend (Set.Ici a) := by
  intro h
  rw [isDiscrContEventSet_iff] at h
  rcases h with ⟨N, M, pts, ivlL, ivlR, hd⟩
  have ha_acc : AccPt a (Filter.principal (Set.Ici a)) :=
    accPt_of_Icc_subset (lt_add_one a)
      (fun w hw ↦ hw.1) ⟨le_rfl, (lt_add_one a).le⟩
  rcases hd.accPt_mem_ivl a ha_acc with ⟨k, hk, _, hkR⟩
  have hsub : Set.Icc (ivlR k) (ivlR k + 1) ⊆ Set.Ici a := fun w hw ↦
    hkR.trans hw.1
  exact hd.no_right_extend hk (lt_add_one (ivlR k)) hsub

end EventSetTopology

/-! ### Remark 3.6(b) non-example -/

section NonExample

/-- Remark 3.6(b) non-example: `{1 ± 1 / (n + 2) | n ∈ ℕ} ∪ {1} ⊆ [0, 2]`, whose isolated points
accumulate at `1`. -/
def harmonicAccumulationSet : Set ℝ :=
  {t : ℝ | ∃ n : ℕ, t = 1 + 1 / ((n : ℝ) + 2) ∨ t = 1 - 1 / ((n : ℝ) + 2)} ∪ {1}

theorem harmonicAccumulationSet_def :
    harmonicAccumulationSet =
      {t : ℝ | ∃ n : ℕ, t = 1 + 1 / ((n : ℝ) + 2) ∨ t = 1 - 1 / ((n : ℝ) + 2)} ∪ {1} := by
  rfl

@[simp]
theorem mem_harmonicAccumulationSet_iff {t : ℝ} :
    t ∈ harmonicAccumulationSet ↔
      (∃ n : ℕ, t = 1 + 1 / ((n : ℝ) + 2) ∨ t = 1 - 1 / ((n : ℝ) + 2)) ∨ t = 1 := by
  rfl

theorem harmonicAccumulationSet_subset_timeInterval :
    harmonicAccumulationSet ⊆ timeInterval 0 (2 : EReal) := by
  intro t ht
  rw [mem_timeInterval_iff]
  rcases ht with ⟨n, rfl | rfl⟩ | rfl
  · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [one_div_pos.mpr hn], EReal.coe_le_coe_iff.mpr (by linarith)⟩
  · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, EReal.coe_le_coe_iff.mpr (by linarith [one_div_pos.mpr hn])⟩
  · exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩

private theorem not_mem_harmonic_interval {b : ℝ} (hb : 1 < b)
    (hsub : Set.Icc (1 : ℝ) b ⊆ harmonicAccumulationSet) : False := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  set mid : ℝ := 1 + (1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 3)) / 2
  have h_upper : 1 / ((k : ℝ) + 2) < b - 1 := by
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hle.trans_lt hk
  have hpos_half : (0 : ℝ) < (1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 3)) / 2 := by positivity
  have hlt_step : 1 / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h_lower : 1 < mid := by dsimp only [mid]; linarith
  have h_le_top : mid ≤ b := by dsimp only [mid]; linarith
  have h_mid_mem : mid ∈ harmonicAccumulationSet := hsub ⟨h_lower.le, h_le_top⟩
  rcases h_mid_mem with ⟨m, hm | hm⟩ | hm
  · have heq : 1 / ((m : ℝ) + 2) = (1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 3)) / 2 := by
      dsimp only [mid] at hm; linarith
    have hlt1 : 1 / ((k : ℝ) + 3) < 1 / ((m : ℝ) + 2) := by linarith
    have hlt2 : 1 / ((m : ℝ) + 2) < 1 / ((k : ℝ) + 2) := by linarith
    have hm_lt : (k : ℝ) + 2 < (m : ℝ) + 2 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hlt2
    have hm_gt : (m : ℝ) + 2 < (k : ℝ) + 3 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hlt1
    have hkm1 : k < m := by exact_mod_cast (by linarith : (k : ℝ) < m)
    have hkm2 : m < k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < k + 1)
    omega
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp only [mid] at hm
    linarith
  · rw [Set.mem_singleton_iff] at hm
    linarith

/-- Remark 3.6(b): `harmonicAccumulationSet` is NOT a discrete/continuous set of time events on
`[0, 2]` because `1` is an accumulation point yet no non-degenerate interval around `1` is contained
in `harmonicAccumulationSet`. -/
theorem not_isDiscrContEventSet_harmonicAccumulationSet :
    ¬ IsDiscrContEventSet 0 (2 : EReal) harmonicAccumulationSet := by
  intro h
  rw [isDiscrContEventSet_iff] at h
  rcases h with ⟨N, M, pts, ivlL, ivlR, hd⟩
  have hacc : AccPt (1 : ℝ) (Filter.principal harmonicAccumulationSet) := by
    rw [accPt_principal_real_iff]
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hmem : 1 + 1 / ((n : ℝ) + 2) ∈ harmonicAccumulationSet :=
      Or.inl ⟨n, Or.inl rfl⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt_δ : 1 / ((n : ℝ) + 2) < δ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
    refine ⟨1 + 1 / ((n : ℝ) + 2), ⟨hmem, ⟨by linarith, by linarith⟩⟩, by linarith⟩
  rcases hd.accPt_mem_ivl 1 hacc with ⟨k, hk, hkL, hkR⟩
  have hivl_lt : ivlL k < ivlR k := hd.ivl_lt k hk
  have hivl_sub := hd.ivl_subset hk
  rcases lt_or_eq_of_le hkR with hgt | heq
  · exact not_mem_harmonic_interval hgt fun w hw ↦
      hivl_sub ⟨hkL.trans hw.1, hw.2⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (heq ▸ hivl_lt : ivlL k < 1))
    set mid : ℝ := 1 - (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 3)) / 2
    have h_upper : 1 / ((n : ℝ) + 2) < 1 - ivlL k :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
    have hpos_half : (0 : ℝ) < (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 3)) / 2 := by positivity
    have hlt_step : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h_lt_one : mid < 1 := by dsimp only [mid]; linarith
    have h_ge_bot : ivlL k ≤ mid := by dsimp only [mid]; linarith
    have h_mid_mem : mid ∈ harmonicAccumulationSet :=
      hivl_sub ⟨h_ge_bot, h_lt_one.le.trans hkR⟩
    rcases h_mid_mem with ⟨m, hm | hm⟩ | hm
    · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      dsimp only [mid] at hm
      linarith
    · have heq2 : 1 / ((m : ℝ) + 2) = (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 3)) / 2 := by
        dsimp only [mid] at hm; linarith
      have hlt1 : 1 / ((n : ℝ) + 3) < 1 / ((m : ℝ) + 2) := by linarith
      have hlt2 : 1 / ((m : ℝ) + 2) < 1 / ((n : ℝ) + 2) := by linarith
      have hm_lt : (n : ℝ) + 2 < (m : ℝ) + 2 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp hlt2
      have hm_gt : (m : ℝ) + 2 < (n : ℝ) + 3 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp hlt1
      have hmn1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
      have hmn2 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
      omega
    · rw [Set.mem_singleton_iff] at hm
      linarith

end NonExample

/-! ### Reusable event-set constructors -/

section Constructors

/-- Any discrete finite subset `T ⊆ [t_st, t_end]` is a discrete/continuous event set. -/
theorem isDiscrContEventSet_of_finite {tst : ℝ} {tend : EReal} {T : Set ℝ}
    (hfin : T.Finite) (hsub : T ⊆ timeInterval tst tend) :
    IsDiscrContEventSet tst tend T := by
  classical
  rw [isDiscrContEventSet_iff]
  let s : Finset ℝ := hfin.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  let pts : ℕ → ℝ := fun n ↦ if h : n < s.card then (e ⟨n, h⟩).1 else 0
  refine ⟨{n : ℕ | n < s.card}, ∅, pts, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  refine ⟨hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hk; simp at hk
  · intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    have hEq : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext <| by
      simpa [pts, ha, hb] using hab
    have hfinEq := e.injective hEq
    exact congrArg Fin.val hfinEq
  · intro _ hk; simp at hk
  · intro _ _ _ hk; simp at hk
  · ext t
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      Set.mem_ofPred_eq]
    constructor
    · intro ht
      left
      have hmem : t ∈ s := hfin.mem_toFinset.mpr ht
      let idx : Fin s.card := e.symm ⟨t, hmem⟩
      refine ⟨idx.1, idx.2, ?_⟩
      simp [pts, idx]
    · rintro (⟨n, hn, rfl⟩ | ⟨k, hk, _⟩)
      · simpa [pts, hn] using hfin.mem_toFinset.mp (e ⟨n, hn⟩).2
      · exact False.elim hk
  · intro t ht
    exfalso
    have hcl : IsClosed (T \ {t}) := (hfin.subset Set.sdiff_subset).isClosed
    have hclust : ClusterPt t (Filter.principal (T \ {t})) := by
      have h0 := accPt_iff_clusterPt.mp ht
      rwa [Filter.inf_principal, Set.inter_comm, ← Set.sdiff_eq] at h0
    have ht_cl : t ∈ closure (T \ {t}) := mem_closure_iff_clusterPt.mpr hclust
    rw [hcl.closure_eq] at ht_cl
    exact ht_cl.2 rfl

/-- The empty event set `∅` is a discrete/continuous event set. -/
theorem isDiscrContEventSet_empty (tst : ℝ) (tend : EReal) :
    IsDiscrContEventSet tst tend ∅ :=
  isDiscrContEventSet_of_finite Set.finite_empty (Set.empty_subset _)

/-- Any singleton `{a} ⊆ [t_st, t_end]` is a discrete/continuous event set. -/
theorem isDiscrContEventSet_singleton {tst : ℝ} {tend : EReal} {a : ℝ}
    (ha : a ∈ timeInterval tst tend) :
    IsDiscrContEventSet tst tend {a} :=
  isDiscrContEventSet_of_finite (Set.finite_singleton a) (Set.singleton_subset_iff.mpr ha)

/-- Any two-point set `{a, b} ⊆ [t_st, t_end]` is a discrete/continuous event set. -/
theorem isDiscrContEventSet_pair {tst : ℝ} {tend : EReal} {a b : ℝ}
    (ha : a ∈ timeInterval tst tend) (hb : b ∈ timeInterval tst tend) :
    IsDiscrContEventSet tst tend {a, b} :=
  isDiscrContEventSet_of_finite ((Set.finite_singleton b).insert a) (by
    intro t ht
    rcases ht with rfl | rfl <;> assumption)

/-- Any closed interval `[a, b] ⊆ [t_st, t_end]` with `a < b` is a discrete/continuous event
set. -/
theorem isDiscrContEventSet_Icc {tst : ℝ} {tend : EReal} {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ timeInterval tst tend) :
    IsDiscrContEventSet tst tend (Set.Icc a b) := by
  rw [isDiscrContEventSet_iff]
  refine ⟨∅, {0}, fun _ ↦ 0, fun _ ↦ a, fun _ ↦ b, ?_⟩
  refine ⟨hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact hab
  · intro _ hx; simp at hx
  · intro x hx y hy hxy
    exact (hxy (by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy])).elim
  · intro _ hx; simp at hx
  · ext t; simp
  · intro t ht
    refine ⟨0, rfl, ?_⟩
    exact isClosed_Icc.closure_subset
      (mem_closure_iff_clusterPt.mpr ((accPt_iff_clusterPt.mp ht).mono inf_le_right))

/-- When `t_end = b` (`tst < b`), the entire domain `[t_st, b]` is a discrete/continuous event
set. -/
theorem isDiscrContEventSet_timeInterval_coe {tst b : ℝ} (hlt : tst < b) :
    IsDiscrContEventSet tst (b : EReal) (timeInterval tst (b : EReal)) := by
  rw [timeInterval_coe_eq_Icc]
  exact isDiscrContEventSet_Icc hlt fun _ ht ↦
    mem_timeInterval_iff.mpr ⟨ht.1, EReal.coe_le_coe_iff.mpr ht.2⟩

/-- When `t_end = +∞`, the shifted natural lattice `{t_st + n | n ∈ ℕ}` is a discrete/continuous
event set. -/
theorem isDiscrContEventSet_natShift (tst : ℝ) :
    IsDiscrContEventSet tst ⊤ (Set.range (fun n : ℕ ↦ tst + (n : ℝ))) := by
  rw [isDiscrContEventSet_iff]
  refine ⟨Set.univ, ∅, fun n ↦ tst + (n : ℝ), fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht with ⟨n, rfl⟩
    rw [mem_timeInterval_iff]
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg n), le_top⟩
  · intro _ hk; simp at hk
  · intro a _ b _ hab
    exact Nat.cast_injective (add_left_cancel hab)
  · intro _ hk; simp at hk
  · intro _ _ _ hk; simp at hk
  · ext t; simp
  · intro t ht
    rw [accPt_principal_real_iff] at ht
    exfalso
    rcases ht (1 / 2) (by norm_num) with ⟨s, ⟨⟨m, rfl⟩, hsL, hsR⟩, hne⟩
    rcases ht (min (1 / 2) |t - (tst + (m : ℝ))|)
      (lt_min (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne.symm))) with
      ⟨s', ⟨⟨m', rfl⟩, hs'L, hs'R⟩, _⟩
    have hmm' : (m : ℝ) ≠ m' := by
      intro heq
      have h1 : |t - (tst + (m' : ℝ))| < min (1 / 2) |t - (tst + (m : ℝ))| :=
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      rw [heq] at h1
      exact (lt_irrefl _ (h1.trans_le (min_le_right _ _))).elim
    have hdist : |(m : ℝ) - (m' : ℝ)| < 1 := by
      have h1 : |(tst + (m : ℝ)) - t| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : |(tst + (m' : ℝ)) - t| < 1 / 2 := by
        have : min (1 / 2) |t - (tst + (m : ℝ))| ≤ 1 / 2 := min_le_left _ _
        exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc |(m : ℝ) - (m' : ℝ)|
          = |((tst + (m : ℝ)) - t) - ((tst + (m' : ℝ)) - t)| := by ring_nf
        _ ≤ |(tst + (m : ℝ)) - t| + |(tst + (m' : ℝ)) - t| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hnat_diff : ((Int.natAbs ((m : ℤ) - m') : ℝ)) < 1 := by
      simpa [Int.cast_sub] using hdist
    have hnat_zero : Int.natAbs ((m : ℤ) - m') = 0 := by
      have : (Int.natAbs ((m : ℤ) - m') : ℕ) < 1 := by exact_mod_cast hnat_diff
      omega
    have heq_int : (m : ℤ) = m' := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hnat_zero)
    exact hmm' (by exact_mod_cast heq_int)

end Constructors

end Papers.arxiv_2407_02175
