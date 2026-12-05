module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.DualColTraceability

/-!
# Reverse Traceability of Column Insertion `F^{col}`

Formalization of the reverse traceability of column (Burge) insertion
(`colGrowthRules_isReverseTraceable`, `L1083`), together with re-export of
`dualRowGrowthRules_isDualReverseTraceable` (`DualRowTraceability`) and
`dualColGrowthRules_isDualTraceable` (`DualColTraceability`), for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.3). All declarations in this
module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### 1. Closed-Form Count Formula for `colBumpList` -/

private theorem colBumpList_count_eq_min {d : ℕ} (B : Multiset (Fin (d + 1)))
    (xs : List (WithTop (Fin (d + 1)))) (hlen : xs.length ≤ B.count 0)
    (hpos : ∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) (s : Fin (d + 1)) :
    ((colBumpList B xs).1.filter (s < ·)).card ≤ (xs.filter (WithTop.some s < ·)).length ∧
    (colBumpList B xs).1.count s =
      min ((xs.filter (WithTop.some s < ·)).length -
            ((colBumpList B xs).1.filter (s < ·)).card) (B.count s) := by
  induction xs generalizing B with
  | nil => simp
  | cons x xs' ih =>
    simp only [List.length_cons] at hlen
    have h0B : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hx0 : WithTop.some (0 : Fin (d + 1)) < x := hpos x List.mem_cons_self
    obtain ⟨hyB, hy_lt, hy_max⟩ := colStepPick_spec h0B hx0
    generalize hy_eq : colStepPick B x = y at hyB hy_lt hy_max
    have hcnt' : xs'.length ≤ (B.erase y).count 0 := by
      by_cases hy0 : y = 0
      · rw [hy0, Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne (Ne.symm hy0)]; omega
    have hpos' : ∀ z ∈ xs', WithTop.some (0 : Fin (d + 1)) < z :=
      fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    obtain ⟨ih_le, ih_eq⟩ := ih (B.erase y) hcnt' hpos'
    simp only [colBumpList_cons, hy_eq, Multiset.count_cons, List.filter_cons,
      Multiset.filter_cons]
    rcases lt_trichotomy s y with hsy | rfl | hys
    · have hxs : WithTop.some s < x := lt_trans (WithTop.coe_lt_coe.mpr hsy) hy_lt
      have hne : s ≠ y := hsy.ne
      rw [Multiset.count_erase_of_ne hne] at ih_eq
      simp only [hsy, hxs, hne, decide_true, ite_true, ite_false, Multiset.card_add,
        Multiset.card_singleton, List.length_cons, add_zero]
      exact ⟨by omega, by omega⟩
    · have hxs : WithTop.some s < x := hy_lt
      have hBpos : 0 < B.count s := Multiset.count_pos.mpr hyB
      rw [Multiset.count_erase_self] at ih_eq
      simp only [lt_irrefl, hxs, decide_true, ite_true, ite_false, zero_add, List.length_cons]
      exact ⟨by omega, by omega⟩
    · have hne : s ≠ y := hys.ne'
      have hnot : ¬ s < y := not_lt.mpr (le_of_lt hys)
      rw [Multiset.count_erase_of_ne hne] at ih_eq
      by_cases hxs : WithTop.some s < x
      · have hs_not : s ∉ B := fun hsB ↦ not_le.mpr hys (hy_max s hsB hxs)
        have hBs0 : B.count s = 0 := Multiset.count_eq_zero.mpr hs_not
        simp only [hnot, hxs, hne, decide_true, ite_true, ite_false, zero_add, List.length_cons,
          add_zero, hBs0] at ih_eq ⊢
        exact ⟨by omega, by omega⟩
      · simp only [hnot, hxs, hne, decide_false, ite_false, zero_add, add_zero]
        exact ⟨ih_le, ih_eq⟩

/-! ### 2. Column-Carry Characterization of `colGrowthRules` -/

private def colCarry (μ rho lam : YoungDiagram) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | c + 1 =>
    if lam.colLen c = μ.colLen c ∧ rho.colLen c = μ.colLen c then colCarry μ rho lam a c - 1
    else if lam.colLen c = μ.colLen c + 1 ∧ rho.colLen c = μ.colLen c + 1 then
      colCarry μ rho lam a c + 1
    else colCarry μ rho lam a c

private theorem colCarry_zero_zero_interval {μ rho lam : YoungDiagram} {a c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂)
    (h : ∀ c, c₁ ≤ c → c < c₂ → lam.colLen c = μ.colLen c ∧ rho.colLen c = μ.colLen c) :
    colCarry μ rho lam a c₂ = colCarry μ rho lam a c₁ - (c₂ - c₁) ∧
      ∀ c, c₁ ≤ c → c < c₂ → colCarry μ rho lam a c = colCarry μ rho lam a c₁ - (c - c₁) := by
  induction c₂ with
  | zero =>
    have hc1 : c₁ = 0 := by omega
    subst hc1; exact ⟨by simp, fun c h1 h2 ↦ by omega⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨by simp, fun c h1 h2 ↦ by omega⟩
    · obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt_succ hlt) fun c h1 h2 ↦ h c h1 (Nat.lt_succ_of_lt h2)
      have hk := h k (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k)
      have hstep : colCarry μ rho lam a (k + 1) = colCarry μ rho lam a k - 1 := by
        rw [colCarry, ite_eq_left_iff.mpr fun hn ↦ (hn hk).elim]
      refine ⟨by rw [hstep, ih1]; omega, fun c h1 h2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl | hck
      · exact ih1
      · exact ih2 c h1 hck

private theorem colCarry_one_one_interval {μ rho lam : YoungDiagram} {a c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂)
    (h : ∀ c, c₁ ≤ c → c < c₂ → lam.colLen c = μ.colLen c + 1 ∧ rho.colLen c = μ.colLen c + 1) :
    colCarry μ rho lam a c₂ = colCarry μ rho lam a c₁ + (c₂ - c₁) := by
  induction c₂ with
  | zero =>
    have hc1 : c₁ = 0 := by omega
    subst hc1; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have ih' := ih (Nat.le_of_lt_succ hlt) fun c h1 h2 ↦ h c h1 (Nat.lt_succ_of_lt h2)
      have hk := h k (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k)
      rw [colCarry, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hn ↦ (hn hk).elim, ih']
      omega

private theorem colCarry_const_interval {μ rho lam : YoungDiagram} {a c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂) (h : ∀ c, c₁ ≤ c → c < c₂ → lam.colLen c ≠ rho.colLen c) :
    colCarry μ rho lam a c₂ = colCarry μ rho lam a c₁ := by
  induction c₂ with
  | zero =>
    have hc1 : c₁ = 0 := by omega
    subst hc1; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have ih' := ih (Nat.le_of_lt_succ hlt) fun c h1 h2 ↦ h c h1 (Nat.lt_succ_of_lt h2)
      have hk := h k (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k)
      rw [colCarry, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ih']

private theorem colLen_step_of_interlaced {lam μ : YoungDiagram} (h : lam.InterlacedBy μ) (c : ℕ) :
    μ.colLen c ≤ lam.colLen c ∧ lam.colLen c ≤ μ.colLen c + 1 := by
  have hv : lam.transpose.IsVerticalStrip μ.transpose :=
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr
      (by simpa only [YoungDiagram.transpose_transpose] using h)
  simpa only [YoungDiagram.rowLen_transpose] using YoungDiagram.isVerticalStrip_iff.mp hv c

private theorem colLen_inf_yd (lam rho : YoungDiagram) (c : ℕ) :
    (lam ⊓ rho).colLen c = min (lam.colLen c) (rho.colLen c) := by
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.rowLen_transpose,
    ← YoungDiagram.rowLen_transpose]
  have htr : (lam ⊓ rho).transpose = lam.transpose ⊓ rho.transpose := by
    ext ⟨i, j⟩; simp [YoungDiagram.mem_transpose]
  rw [htr, rowLen_inf]

private theorem colLen_sup_yd (lam rho : YoungDiagram) (c : ℕ) :
    (lam ⊔ rho).colLen c = max (lam.colLen c) (rho.colLen c) := by
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.rowLen_transpose,
    ← YoungDiagram.rowLen_transpose]
  have htr : (lam ⊔ rho).transpose = lam.transpose ⊔ rho.transpose := by
    ext ⟨i, j⟩; simp [YoungDiagram.mem_transpose]
  rw [htr, rowLen_sup]

private theorem card_filter_lt_succ_c (S : Finset ℕ) (m : ℕ) :
    (S.filter (· < m + 1)).card = (S.filter (· < m)).card + if m ∈ S then 1 else 0 := by
  by_cases hm : m ∈ S
  · have hsub : S.filter (· < m + 1) = insert m (S.filter (· < m)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim Or.inl
          fun hlt ↦ Or.inr ⟨h1, hlt⟩,
        fun h ↦ h.elim (fun hr ↦ by subst hr; exact ⟨hm, Nat.lt_succ_self _⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub, Finset.card_insert_of_notMem (by simp), ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
  · have hsub : S.filter (· < m + 1) = S.filter (· < m) := by
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim
          (fun hr ↦ (hm (hr ▸ h1)).elim) id⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, add_zero]

private theorem colLen_colGrowthRules_carry {lam rho μ : YoungDiagram} {a : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho ((lam ⊓ rho).card - μ.card + a)) :
    let ν := (colGrowthRules.rule lam rho ((lam ⊓ rho).card - μ.card + a) ⟨μ, hμ⟩).1
    ∀ c : ℕ,
      ν.colLen c =
        if lam.colLen c = μ.colLen c ∧ rho.colLen c = μ.colLen c then
          μ.colLen c + if 0 < colCarry μ rho lam a c then 1 else 0
        else max (lam.colLen c) (rho.colLen c) := by
  intro ν
  set k := (lam ⊓ rho).card - μ.card + a
  have hcompat : PrimalCompatible lam rho := downSetUpTo_nonempty_iff.mp ⟨μ, hμ⟩
  obtain ⟨hlamμ, hrhoμ, _⟩ := mem_downSetUpTo_iff_card.mp hμ
  have hν_mem := mem_upSet.mp (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  change ν.InterlacedBy lam ∧ ν.InterlacedBy rho ∧ ν.card = (lam ⊔ rho).card + k at hν_mem
  set d := (removableRows lam rho).card
  set cap := remRowCap lam rho
  set R := remMultiset lam rho μ
  set B₀ := colBumpingPool cap k - R
  set xs := (R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·)
  set A := colInsertMultiset cap k R
  have hRcard : R.card = (lam ⊓ rho).card - μ.card := by
    have hb := both_interlacedBy_iff.mp ⟨hlamμ, hrhoμ⟩
    have hcol := YoungDiagram.colLen_le_of_le (le_inf hlamμ.le hrhoμ.le) 0
    have hsum_rem : ∑ r ∈ removableRows lam rho, ((lam ⊓ rho).rowLen r - μ.rowLen r) =
        ∑ t : Fin d, ((lam ⊓ rho).rowLen (remRowAt lam rho t) - μ.rowLen (remRowAt lam rho t)) :=
      (Finset.sum_bij (fun t _ ↦ remRowAt lam rho t)
        (fun t _ ↦ by
          rw [remRowAt_def]; exact Finset.orderEmbOfFin_mem (removableRows lam rho) rfl t)
        (fun _ _ _ _ h ↦ (remRowAt lam rho).injective h)
        (fun r hr ↦ let ⟨t, ht⟩ := exists_remRowAt_of_mem hr; ⟨t, Finset.mem_univ t, ht⟩)
        (fun _ _ ↦ rfl)).symm
    rw [show R = remMultiset lam rho μ from rfl, remMultiset_def, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    rw [← hsum_rem, YoungDiagram.card_eq_sum_range_rowLen (lam ⊓ rho) le_rfl,
      YoungDiagram.card_eq_sum_range_rowLen μ hcol, ← sum_sub_of_le _ fun r _ ↦ (hb r).2,
      removableRows_def]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    rw [Finset.mem_filter] at hnot; have := not_and.mp hnot hr; have := hb r; omega
  have hk_sub : k - R.card = a := by omega
  have hxs_len : xs.length = k := by
    rw [Multiset.length_sort, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
  have hB₀_zero : B₀.count 0 = k := by
    rw [Multiset.count_sub, count_colBumpingPool_zero, count_remMultiset_zero, Nat.sub_zero]
  have hxs_pos : ∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x := by
    intro x hx; rw [Multiset.mem_sort, Multiset.mem_add] at hx
    rcases hx with hxR | hxT
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hxR
      exact WithTop.coe_lt_coe.mpr
        (Fin.pos_of_ne_zero fun hr0 ↦ zero_notMem_remMultiset _ _ _ (hr0 ▸ hr))
    · rw [Multiset.eq_of_mem_replicate hxT]; exact WithTop.coe_lt_top 0
  have hA_eq : A = (colBumpList B₀ xs).1 := colInsertMultiset_def cap k R
  have hA_card : A.card = k := by rw [hA_eq, card_colBumpList_fst, hxs_len]
  have hB₀_succ : ∀ t : Fin d, B₀.count t.succ =
      μ.rowLen (remRowAt lam rho t) - (lam ⊔ rho).rowLen (remRowAt lam rho t + 1) := fun t ↦ by
    dsimp only [B₀, cap, R]
    rw [Multiset.count_sub, count_colBumpingPool_succ, remRowCap_apply, count_remMultiset_succ,
      rowLen_sup]
    have hb := both_interlacedBy_iff.mp ⟨hlamμ, hrhoμ⟩ (remRowAt lam rho t)
    rw [rowLen_sup, rowLen_inf] at hb; omega
  have hcount_xs_gt : ∀ (m : ℕ) (p : WithTop (Fin (d + 1)) → Prop) [DecidablePred p],
      (p ⊤ ∧ ∀ y : Fin (d + 1), p (WithTop.some y) ↔ m < y.1) →
      (xs.filter fun x ↦ decide (p x)).length = a + (R.filter fun y ↦ m < y.1).card := by
    intro m p _ ⟨hpT, hpCoe⟩
    have hcoe : (xs : Multiset (WithTop (Fin (d + 1)))) =
        R.map WithTop.some + Multiset.replicate (k - R.card) ⊤ := Multiset.sort_eq _ _
    have hlen_eq : (xs.filter fun x ↦ decide (p x)).length =
        ((xs : Multiset (WithTop (Fin (d + 1)))).filter p).card := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    have hfilt_rep : (Multiset.replicate (k - R.card) (⊤ : WithTop (Fin (d + 1)))).filter p =
        Multiset.replicate (k - R.card) ⊤ :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hpT
    rw [hlen_eq, hcoe, Multiset.filter_add, Multiset.card_add, Multiset.filter_map,
      Multiset.card_map, hfilt_rep, Multiset.card_replicate, hk_sub, add_comm]
    congr 1; congr 1; exact Multiset.filter_congr fun y _ ↦ hpCoe y
  let idx (h : ℕ) : ℕ := ((removableRows lam rho).filter (· < h)).card
  let xsAbove (h : ℕ) : ℕ := a + (R.filter fun y : Fin (d + 1) ↦ idx h < y.1).card
  let AAbove (h : ℕ) : ℕ := (A.filter fun y : Fin (d + 1) ↦ idx h < y.1).card
  have hidx_le : ∀ h, idx h ≤ d := fun h ↦ Finset.card_le_card (Finset.filter_subset _ _)
  let H := max (lam.colLen 0) (rho.colLen 0)
  have hrem_lt_H : ∀ r ∈ removableRows lam rho, r < H := fun r hr ↦ by
    have hlt_row : 0 < (lam ⊓ rho).rowLen r := by
      have := mem_removableRows.mp hr; rw [← rowLen_inf] at this; omega
    have hlt_col : r < (lam ⊓ rho).colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt_row)
    have hle := YoungDiagram.colLen_le_of_le (inf_le_left (a := lam) (b := rho)) 0
    omega
  have hstep_down : ∀ m : ℕ, m ≤ H →
      AAbove (H - m) ≤ xsAbove (H - m) ∧
      colCarry μ rho lam a ((lam ⊔ rho).rowLen (H - m)) = xsAbove (H - m) - AAbove (H - m) ∧
      ∀ h : ℕ, H - m ≤ h →
        ν.rowLen (h + 1) = (lam ⊔ rho).rowLen (h + 1) +
          min (colCarry μ rho lam a ((lam ⊔ rho).rowLen (h + 1)))
            (μ.rowLen h - (lam ⊔ rho).rowLen (h + 1)) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hidxH : idx H = d := by
        have hsub : (removableRows lam rho).filter (· < H) = removableRows lam rho := by
          ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hrem_lt_H r
        exact congrArg Finset.card hsub
      have hR0 : (R.filter fun y : Fin (d + 1) ↦ idx H < y.1) = 0 :=
        Multiset.filter_eq_nil.mpr fun y _ ↦ by have := y.isLt; omega
      have hA0 : (A.filter fun y : Fin (d + 1) ↦ idx H < y.1) = 0 :=
        Multiset.filter_eq_nil.mpr fun y _ ↦ by have := y.isLt; omega
      have hcLH : (lam ⊔ rho).rowLen H = 0 := by
        rw [rowLen_sup, YoungDiagram.rowLen_eq_zero_of_colLen_le (le_max_left _ _),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (le_max_right _ _)]; rfl
      refine ⟨by dsimp only [AAbove, xsAbove]; rw [hA0, hR0]; simp,
        by dsimp only [AAbove, xsAbove]; rw [hcLH, colCarry, hA0, hR0]; simp, fun h hh ↦ ?_⟩
      have hnot : h ∉ removableRows lam rho := fun hr ↦ not_le.mpr (hrem_lt_H h hr) hh
      have hμ0 : μ.rowLen h = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le
        (le_trans (YoungDiagram.colLen_le_of_le hlamμ.le 0) (by omega))
      rw [rowLen_colGrowthRules_succ hμ h, rowPosDelta_of_notMem _ hnot, ← rowLen_sup, hμ0]
      simp
    | succ m ih =>
      intro hm
      obtain ⟨ih_le, ih_carry, ih_row⟩ := ih (by omega)
      set h := H - (m + 1)
      have hsucc : H - m = h + 1 := by omega
      rw [hsucc] at ih_le ih_carry ih_row
      have hb_h := both_interlacedBy_iff.mp ⟨hlamμ, hrhoμ⟩ h
      have hcR_le_cL : (lam ⊓ rho).rowLen h ≤ (lam ⊔ rho).rowLen h :=
        YoungDiagram.rowLen_le_of_le inf_le_sup h
      have hconst_tail : ∀ c, (lam ⊓ rho).rowLen h ≤ c → c < (lam ⊔ rho).rowLen h →
          lam.colLen c ≠ rho.colLen c := fun c h1 h2 heq ↦ by
        have hlt_sup : h < (lam ⊔ rho).colLen c := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
        have hge_inf : (lam ⊓ rho).colLen c ≤ h := by
          by_contra hlt; exact not_lt.mpr h1 (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)))
        rw [colLen_sup_yd] at hlt_sup; rw [colLen_inf_yd] at hge_inf; omega
      have hcarry_tail : colCarry μ rho lam a ((lam ⊔ rho).rowLen h) =
          colCarry μ rho lam a ((lam ⊓ rho).rowLen h) :=
        colCarry_const_interval hcR_le_cL hconst_tail
      have h00_seg : ∀ c, (lam ⊔ rho).rowLen (h + 1) ≤ c → c < μ.rowLen h →
          lam.colLen c = μ.colLen c ∧ rho.colLen c = μ.colLen c := fun c h1 h2 ↦ by
        have hμ_ge : h + 1 ≤ μ.colLen c :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
        have hsup_le : (lam ⊔ rho).colLen c ≤ h + 1 := by
          by_contra hgt; exact not_lt.mpr h1 (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt)))
        have hL := colLen_step_of_interlaced hlamμ c
        have hR := colLen_step_of_interlaced hrhoμ c
        rw [colLen_sup_yd] at hsup_le; omega
      have h11_seg : ∀ c, μ.rowLen h ≤ c → c < (lam ⊓ rho).rowLen h →
          lam.colLen c = μ.colLen c + 1 ∧ rho.colLen c = μ.colLen c + 1 := fun c h1 h2 ↦ by
        have hinf_ge : h + 1 ≤ (lam ⊓ rho).colLen c :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
        have hμ_le : μ.colLen c ≤ h := by
          by_contra hgt; exact not_lt.mpr h1 (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt)))
        have hL := colLen_step_of_interlaced hlamμ c
        have hR := colLen_step_of_interlaced hrhoμ c
        rw [colLen_inf_yd] at hinf_ge; omega
      have hcarry_00 := (colCarry_zero_zero_interval (a := a) hb_h.1 h00_seg).1
      have hcarry_11 := colCarry_one_one_interval (a := a) hb_h.2 h11_seg
      by_cases hhR : h ∈ removableRows lam rho
      · have hidx_step : idx (h + 1) = idx h + 1 := by
          dsimp only [idx]; rw [card_filter_lt_succ_c, ite_eq_left_iff.mpr fun hn ↦ (hn hhR).elim]
        have hlt_d : idx h < d := Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ by have := Finset.mem_filter.mp (heq ▸ hhR); omega⟩
        let t : Fin d := ⟨idx h, hlt_d⟩
        have ht_eq : remRowAt lam rho t = h := by
          rw [remRowAt_def]; exact orderEmbOfFin_eq_of_card_filter_lt hhR rfl hlt_d
        have hfilt_xs : (xs.filter (WithTop.some t.succ < ·)).length = xsAbove (h + 1) :=
          hcount_xs_gt (idx (h + 1)) (WithTop.some t.succ < ·)
            ⟨WithTop.coe_lt_top _, fun y ↦ by
              simp only [WithTop.coe_lt_coe, Fin.lt_def, Fin.val_succ, t, hidx_step]⟩
        have hfilt_A : (A.filter (t.succ < ·)).card = AAbove (h + 1) := by
          dsimp only [AAbove]; congr 1
          exact Multiset.filter_congr fun y _ ↦ by
            simp only [Fin.lt_def, Fin.val_succ, t, hidx_step]
        have hmin := (colBumpList_count_eq_min B₀ xs (by rw [hxs_len, hB₀_zero]) hxs_pos t.succ).2
        rw [← hA_eq, hfilt_xs, hfilt_A, hB₀_succ t, ht_eq, ← ih_carry] at hmin
        have hsplit_filter : ∀ (M : Multiset (Fin (d + 1))),
            (M.filter fun y : Fin (d + 1) ↦ idx h < y.1).card =
              (M.filter fun y : Fin (d + 1) ↦ idx (h + 1) < y.1).card + M.count t.succ := fun M ↦ by
          have h1 : (M.filter fun y : Fin (d + 1) ↦ idx h < y.1) =
              (M.filter fun y : Fin (d + 1) ↦ idx (h + 1) < y.1) +
                Multiset.replicate (M.count t.succ) t.succ := by
            ext y
            rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
              Multiset.count_replicate]
            by_cases hy : y = t.succ
            · subst hy
              have hlt1 : idx h < t.succ.1 := by simp [t]
              have hnot2 : ¬ idx (h + 1) < t.succ.1 := by simp [t, hidx_step]
              simp only [hlt1, hnot2, ite_true, ite_false, zero_add]
            · have hne : y.1 ≠ idx h + 1 := fun hval ↦ hy (Fin.ext (by simp [t, hval]))
              rw [hidx_step]
              by_cases hgt : idx h < y.1
              · have hgt2 : idx h + 1 < y.1 := by omega
                simp [hgt, hgt2, Ne.symm hy]
              · have hnot2 : ¬ idx h + 1 < y.1 := by omega
                simp [hgt, hnot2, Ne.symm hy]
          rw [h1, Multiset.card_add, Multiset.card_replicate]
        have hxs_step : xsAbove h = xsAbove (h + 1) + R.count t.succ := by
          dsimp only [xsAbove]; rw [hsplit_filter R]; omega
        have hA_step : AAbove h = AAbove (h + 1) + A.count t.succ := hsplit_filter A
        have hR_cnt : R.count t.succ = (lam ⊓ rho).rowLen h - μ.rowLen h := by
          rw [count_remMultiset_succ, ht_eq, ← rowLen_inf]
        have hrow_h : ν.rowLen (h + 1) = (lam ⊔ rho).rowLen (h + 1) +
            min (colCarry μ rho lam a ((lam ⊔ rho).rowLen (h + 1)))
              (μ.rowLen h - (lam ⊔ rho).rowLen (h + 1)) := by
          rw [rowLen_colGrowthRules_succ hμ h, ← rowLen_sup, ← ht_eq, rowPosDelta_remRowAt,
            ht_eq, ← hmin]
        refine ⟨by rw [hA_step, hxs_step]; omega,
          by rw [hcarry_tail, hcarry_11, hcarry_00, hxs_step, hA_step, hR_cnt, hmin, ih_carry]
             omega,
          fun h' hh' ↦ ?_⟩
        rcases eq_or_lt_of_le hh' with rfl | hgt
        · exact hrow_h
        · exact ih_row h' hgt
      · have hidx_eq : idx (h + 1) = idx h := by
          dsimp only [idx]; rw [card_filter_lt_succ_c, ite_eq_right_iff.mpr fun hm ↦ (hhR hm).elim,
            add_zero]
        have hxs_eq : xsAbove h = xsAbove (h + 1) := by dsimp only [xsAbove]; rw [hidx_eq]
        have hA_eq' : AAbove h = AAbove (h + 1) := by dsimp only [AAbove]; rw [hidx_eq]
        have hnot_lt : (lam ⊓ rho).rowLen h ≤ (lam ⊔ rho).rowLen (h + 1) := by
          rw [mem_removableRows, not_lt, ← rowLen_inf, ← rowLen_sup] at hhR; exact hhR
        have heq_len : (lam ⊔ rho).rowLen (h + 1) = μ.rowLen h ∧
          μ.rowLen h = (lam ⊓ rho).rowLen h :=
          ⟨by omega, by omega⟩
        have hrow_h : ν.rowLen (h + 1) = (lam ⊔ rho).rowLen (h + 1) +
            min (colCarry μ rho lam a ((lam ⊔ rho).rowLen (h + 1)))
              (μ.rowLen h - (lam ⊔ rho).rowLen (h + 1)) := by
          rw [rowLen_colGrowthRules_succ hμ h, rowPosDelta_of_notMem _ hhR, ← rowLen_sup,
            heq_len.1, Nat.sub_self, min_zero]
        refine ⟨by rw [hA_eq', hxs_eq]; exact ih_le,
          by rw [hcarry_tail, hcarry_11, hcarry_00, hxs_eq, hA_eq', ih_carry, heq_len.1,
            heq_len.2]; simp only [Nat.sub_self, Nat.sub_zero, add_zero],
          fun h' hh' ↦ ?_⟩
        rcases eq_or_lt_of_le hh' with rfl | hgt
        · exact hrow_h
        · exact ih_row h' hgt
  obtain ⟨_, hcarry0, hrow_succ⟩ := hstep_down H le_rfl
  rw [Nat.sub_self] at hcarry0 hrow_succ
  have hrow0 : ν.rowLen 0 = (lam ⊔ rho).rowLen 0 + colCarry μ rho lam a ((lam ⊔ rho).rowLen 0) := by
    have hidx0 : idx 0 = 0 := by
      have : (removableRows lam rho).filter (· < 0) = ∅ := by ext r; simp
      exact (congrArg Finset.card this).trans Finset.card_empty
    have hxs0 : xsAbove 0 = k := by
      dsimp only [xsAbove]; rw [hidx0]
      have hRall : R.filter (fun y : Fin (d + 1) ↦ 0 < y.1) = R :=
        Multiset.filter_eq_self.mpr fun y hy ↦ Fin.pos_of_ne_zero fun h0 ↦
          zero_notMem_remMultiset lam rho μ (h0 ▸ hy)
      rw [hRall]; omega
    have hA0 : AAbove 0 + A.count 0 = k := by
      dsimp only [AAbove]; rw [hidx0, ← hA_card]
      have hpart : A.filter (fun y : Fin (d + 1) ↦ 0 < y.1) + Multiset.replicate (A.count 0) 0 =
        A := by
        ext y
        rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have hpos : 0 < y.1 := Fin.pos_of_ne_zero hy0
          simp [hpos, Ne.symm hy0]
      have hc := congrArg Multiset.card hpart
      rwa [Multiset.card_add, Multiset.card_replicate] at hc
    rw [rowLen_colGrowthRules_zero hμ, ← rowLen_sup, hcarry0, hxs0]
    change (lam ⊔ rho).rowLen 0 + A.count 0 = (lam ⊔ rho).rowLen 0 + (k - AAbove 0)
    omega
  -- Deduce colLen c for every column c : ℕ
  intro c
  have hL := colLen_step_of_interlaced hlamμ c
  have hR := colLen_step_of_interlaced hrhoμ c
  have hνL := colLen_step_of_interlaced hν_mem.1 c
  have hνR := colLen_step_of_interlaced hν_mem.2.1 c
  by_cases h00 : lam.colLen c = μ.colLen c ∧ rho.colLen c = μ.colLen c
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h00).elim]
    cases hcμ : μ.colLen c with
    | zero =>
      have hge0 : (lam ⊔ rho).rowLen 0 ≤ c := by
        by_contra hlt; have := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt))
        rw [colLen_sup_yd] at this; omega
      have h00_tail : ∀ c', (lam ⊔ rho).rowLen 0 ≤ c' → c' < c + 1 →
          lam.colLen c' = μ.colLen c' ∧ rho.colLen c' = μ.colLen c' := fun c' h1 _ ↦ by
        have hsup0 : (lam ⊔ rho).colLen c' = 0 := by
          by_contra hne; exact not_lt.mpr h1 (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)))
        rw [colLen_sup_yd] at hsup0
        have := colLen_step_of_interlaced hlamμ c'; omega
      have hc_eq := (colCarry_zero_zero_interval (a := a)
        (by omega : (lam ⊔ rho).rowLen 0 ≤ c + 1) h00_tail).2 c hge0 (Nat.lt_succ_self c)
      have hlt_iff : 0 < ν.colLen c ↔ c < ν.rowLen 0 := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      rw [hrow0] at hlt_iff
      by_cases hpos : 0 < colCarry μ rho lam a c
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hpos).elim]; rw [hc_eq] at hpos
        have := hlt_iff.mpr (by omega); omega
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hpos hp).elim]; rw [hc_eq] at hpos
        have : ¬ 0 < ν.colLen c := fun h1 ↦ by have := hlt_iff.mp h1; omega
        omega
    | succ r =>
      have hge_L : (lam ⊔ rho).rowLen (r + 1) ≤ c := by
        by_contra hlt; have := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt))
        rw [colLen_sup_yd] at this; omega
      have hlt_μ : c < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r < μ.colLen c))
      have h00_seg : ∀ c', (lam ⊔ rho).rowLen (r + 1) ≤ c' → c' < μ.rowLen r →
          lam.colLen c' = μ.colLen c' ∧ rho.colLen c' = μ.colLen c' := fun c' h1 h2 ↦ by
        have hμ_ge : r + 1 ≤ μ.colLen c' :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
        have hsup_le : (lam ⊔ rho).colLen c' ≤ r + 1 := by
          by_contra hgt; exact not_lt.mpr h1 (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt)))
        have := colLen_step_of_interlaced hlamμ c'; have := colLen_step_of_interlaced hrhoμ c'
        rw [colLen_sup_yd] at hsup_le; omega
      have hc_eq := (colCarry_zero_zero_interval (a := a)
        (le_trans hge_L (le_of_lt hlt_μ)) h00_seg).2 c hge_L hlt_μ
      have hlt_iff : r + 1 < ν.colLen c ↔ c < ν.rowLen (r + 1) := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      rw [hrow_succ r (Nat.zero_le r)] at hlt_iff
      by_cases hpos : 0 < colCarry μ rho lam a c
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hpos).elim]; rw [hc_eq] at hpos
        have := hlt_iff.mpr (by omega); omega
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hpos hp).elim]; rw [hc_eq] at hpos
        have : ¬ r + 1 < ν.colLen c := fun h1 ↦ by have := hlt_iff.mp h1; omega
        omega
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h00 hm).elim]
    by_cases hneq : lam.colLen c ≠ rho.colLen c
    · omega
    · have h11 : lam.colLen c = μ.colLen c + 1 ∧ rho.colLen c = μ.colLen c + 1 := by omega
      set r := μ.colLen c
      have hge_μ : μ.rowLen r ≤ c := by
        by_contra hlt; have := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt)); omega
      have hrow_r := hrow_succ r (Nat.zero_le r)
      have hnot_gt : ¬ r + 1 < ν.colLen c := fun hgt ↦ by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
        have hb := (both_interlacedBy_iff.mp ⟨hlamμ, hrhoμ⟩ r).1
        rw [hrow_r] at hlt; omega
      omega

/-! ### 3. 1-Dimensional Column Automaton and Reverse Traceability of `F^{col}` -/

private def colOpS {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.induction 0 (fun i prev ↦
    if t i.succ = t i.castSucc ∧ prev = t i.castSucc then
      t i.castSucc + if 0 < c i then 1 else 0
    else max (t i.succ) prev)

private def colOpB {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  if t i.succ = t i.castSucc ∧ colOpS t c i.castSucc = t i.castSucc then c i - 1
  else if t i.succ = t i.castSucc + 1 ∧ colOpS t c i.castSucc = t i.castSucc + 1 then c i + 1
  else c i

@[simp] private theorem colOpS_succ {n : ℕ} (t : Fin (n + 1) → ℕ) (c : Fin n → ℕ) (i : Fin n) :
    colOpS t c i.succ =
      if t i.succ = t i.castSucc ∧ colOpS t c i.castSucc = t i.castSucc then
        t i.castSucc + if 0 < c i then 1 else 0
      else max (t i.succ) (colOpS t c i.castSucc) := by
  simp only [colOpS, Fin.induction_succ]; rfl

private theorem colOpS_bounds {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1) (c : Fin n → ℕ) :
    ∀ i, t i ≤ colOpS t c i ∧ colOpS t c i ≤ t i + 1 := fun i ↦ by
  induction i using Fin.induction with
  | zero => simp [colOpS, ht0]
  | succ i ih => rw [colOpS_succ]; have := ht i; split_ifs <;> omega

private theorem colOpS_step {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1) (c : Fin n → ℕ)
    (i : Fin n) :
    colOpS t c i.castSucc ≤ colOpS t c i.succ ∧ colOpS t c i.succ ≤ colOpS t c i.castSucc + 1 := by
  rw [colOpS_succ]; have := colOpS_bounds ht0 ht c i.castSucc; have := ht i
  split_ifs <;> omega

private theorem colOp_zero_input {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1) :
    (∀ i, colOpS t (fun _ ↦ 0) i = t i) ∧ (∀ i, colOpB t (fun _ ↦ 0) i = 0) := by
  have hS : ∀ i, colOpS t (fun _ ↦ 0) i = t i := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih => rw [colOpS_succ, ih]; have := ht i; split_ifs <;> omega
  exact ⟨hS, fun i ↦ by rw [colOpB, hS]; have := ht i; split_ifs <;> omega⟩

private theorem colOp_split_single {n : ℕ} {t : Fin (n + 1) → ℕ} (ht0 : t 0 = 0)
    (ht : ∀ i : Fin n, t i.castSucc ≤ t i.succ ∧ t i.succ ≤ t i.castSucc + 1)
    (a : Fin n) (c' : Fin n → ℕ) (hc' : ∀ i : Fin n, a < i → c' i = 0) :
    let e : Fin n → ℕ := fun i ↦ if i = a then 1 else 0
    let s1 := colOpS t e
    let b1 := colOpB t e
    let s2 := colOpS s1 c'
    let b2 := colOpB s1 c'
    (∀ i, s2 i = colOpS t (fun j ↦ e j + c' j) i) ∧
    (∀ i, b1 i + b2 i = colOpB t (fun j ↦ e j + c' j) i) ∧
    ((∀ i, b1 i = 0) ∨ ∃ a' : Fin n, a ≤ a' ∧
      (∀ i, b1 i = if i = a' then 1 else 0) ∧ (∀ i, a' < i → b2 i = 0)) := by
  intro e s1 b1 s2 b2
  have hs1_0 : s1 0 = 0 := rfl
  have hs1_step := colOpS_step ht0 ht e
  set sD := colOpS t (fun j ↦ e j + c' j)
  set bD := colOpB t (fun j ↦ e j + c' j)
  have hs1_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s1 i = t i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => exact ht0.symm
    | succ i ih =>
      have hne : i ≠ a := fun h ↦ by subst i; simp only [Fin.val_succ] at hi; omega
      rw [show s1 i.succ = if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then
            t i.castSucc + if 0 < e i then 1 else 0 else max (t i.succ) (s1 i.castSucc)
            from colOpS_succ t e i, ih (by simp only [Fin.val_succ] at hi; simp; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      have := ht i; split_ifs <;> omega
  have hs2_eq_sD_le : ∀ i : Fin (n + 1), i.1 ≤ a.1 → s2 i = sD i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hne : i ≠ a := fun h ↦ by subst i; simp only [Fin.val_succ] at hi; omega
      rw [show s2 i.succ = if s1 i.succ = s1 i.castSucc ∧ s2 i.castSucc = s1 i.castSucc then
            s1 i.castSucc + if 0 < c' i then 1 else 0 else max (s1 i.succ) (s2 i.castSucc)
            from colOpS_succ s1 c' i,
        show sD i.succ = if t i.succ = t i.castSucc ∧ sD i.castSucc = t i.castSucc then
            t i.castSucc + if 0 < e i + c' i then 1 else 0 else max (t i.succ) (sD i.castSucc)
            from colOpS_succ t _ i,
        ih (by simp only [Fin.val_succ] at hi; simp; omega),
        hs1_le i.castSucc (by simp only [Fin.val_succ] at hi; simp; omega),
        hs1_le i.succ (by simp only [Fin.val_succ] at hi ⊢; omega),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add]
  have hs1_succ_a : s1 a.succ = t a.castSucc + 1 := by
    rw [show s1 a.succ = if t a.succ = t a.castSucc ∧ s1 a.castSucc = t a.castSucc then
          t a.castSucc + if 0 < e a then 1 else 0 else max (t a.succ) (s1 a.castSucc)
          from colOpS_succ t e a, hs1_le a.castSucc le_rfl,
      show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have := ht a; split_ifs <;> omega
  have hs2_succ_a : s2 a.succ = s1 a.succ := by
    rw [show s2 a.succ = if s1 a.succ = s1 a.castSucc ∧ s2 a.castSucc = s1 a.castSucc then
          s1 a.castSucc + if 0 < c' a then 1 else 0 else max (s1 a.succ) (s2 a.castSucc)
          from colOpS_succ s1 c' a, hs1_le a.castSucc le_rfl, hs1_succ_a]
    have hb2 : s1 a.castSucc ≤ s2 a.castSucc ∧ s2 a.castSucc ≤ s1 a.castSucc + 1 :=
      colOpS_bounds hs1_0 hs1_step c' a.castSucc
    rw [hs1_le a.castSucc le_rfl] at hb2; split_ifs <;> omega
  have hsD_succ_a : sD a.succ = s1 a.succ := by
    rw [show sD a.succ = if t a.succ = t a.castSucc ∧ sD a.castSucc = t a.castSucc then
          t a.castSucc + if 0 < e a + c' a then 1 else 0 else max (t a.succ) (sD a.castSucc)
          from colOpS_succ t _ a, hs1_succ_a,
      show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hbD : t a.castSucc ≤ sD a.castSucc ∧ sD a.castSucc ≤ t a.castSucc + 1 :=
      colOpS_bounds ht0 ht (fun j ↦ e j + c' j) a.castSucc
    have := ht a; split_ifs <;> omega
  have hs2_eq_s1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s2 i = s1 i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => simp at hi
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hgt
      · have hia : i = a := Fin.ext heq.symm; subst i; exact hs2_succ_a
      · rw [show s2 i.succ = if s1 i.succ = s1 i.castSucc ∧ s2 i.castSucc = s1 i.castSucc then
              s1 i.castSucc + if 0 < c' i then 1 else 0 else max (s1 i.succ) (s2 i.castSucc)
              from colOpS_succ s1 c' i, ih hgt, hc' i hgt]
        have h1s : s1 i.castSucc ≤ s1 i.succ ∧ s1 i.succ ≤ s1 i.castSucc + 1 := hs1_step i
        split_ifs <;> omega
  have hsD_eq_s1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → sD i = s1 i := fun i hi ↦ by
    induction i using Fin.induction with
    | zero => simp at hi
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hgt
      · have hia : i = a := Fin.ext heq.symm; subst i; exact hsD_succ_a
      · rw [show sD i.succ = if t i.succ = t i.castSucc ∧ sD i.castSucc = t i.castSucc then
              t i.castSucc + if 0 < e i + c' i then 1 else 0 else max (t i.succ) (sD i.castSucc)
              from colOpS_succ t _ i,
          show s1 i.succ = if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then
              t i.castSucc + if 0 < e i then 1 else 0 else max (t i.succ) (s1 i.castSucc)
              from colOpS_succ t e i, ih hgt, hc' i hgt, add_zero]
  have hb1_lt_a : ∀ i : Fin n, i < a → b1 i = 0 := fun i hi ↦ by
    change (if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then e i - 1
      else if t i.succ = t i.castSucc + 1 ∧ s1 i.castSucc = t i.castSucc + 1 then e i + 1
      else e i) = 0
    rw [hs1_le i.castSucc (le_of_lt hi),
      show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim]
    split_ifs <;> omega
  have hb2_gt_a : ∀ i : Fin n, a < i → b2 i = 0 := fun i hi ↦ by
    change (if s1 i.succ = s1 i.castSucc ∧ s2 i.castSucc = s1 i.castSucc then c' i - 1
      else if s1 i.succ = s1 i.castSucc + 1 ∧ s2 i.castSucc = s1 i.castSucc + 1 then c' i + 1
      else c' i) = 0
    rw [hs2_eq_s1_gt i.castSucc hi, hc' i hi]
    split_ifs <;> omega
  have hb_add : ∀ i, b1 i + b2 i = bD i := fun i ↦ by
    by_cases h1 : i < a
    · rw [hb1_lt_a i h1, zero_add]
      change (if s1 i.succ = s1 i.castSucc ∧ s2 i.castSucc = s1 i.castSucc then c' i - 1
        else if s1 i.succ = s1 i.castSucc + 1 ∧ s2 i.castSucc = s1 i.castSucc + 1 then c' i + 1
        else c' i) =
        if t i.succ = t i.castSucc ∧ sD i.castSucc = t i.castSucc then e i + c' i - 1
        else if t i.succ = t i.castSucc + 1 ∧ sD i.castSucc = t i.castSucc + 1 then e i + c' i + 1
        else e i + c' i
      rw [hs2_eq_sD_le i.castSucc (le_of_lt h1), hs1_le i.castSucc (le_of_lt h1),
        hs1_le i.succ (by simp only [Fin.val_succ]; exact h1),
        show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (h1.ne h).elim, zero_add]
    · by_cases h2 : i = a
      · subst i
        change (if t a.succ = t a.castSucc ∧ s1 a.castSucc = t a.castSucc then e a - 1
          else if t a.succ = t a.castSucc + 1 ∧ s1 a.castSucc = t a.castSucc + 1 then e a + 1
          else e a) +
          (if s1 a.succ = s1 a.castSucc ∧ s2 a.castSucc = s1 a.castSucc then c' a - 1
          else if s1 a.succ = s1 a.castSucc + 1 ∧ s2 a.castSucc = s1 a.castSucc + 1 then c' a + 1
          else c' a) =
          if t a.succ = t a.castSucc ∧ sD a.castSucc = t a.castSucc then e a + c' a - 1
          else if t a.succ = t a.castSucc + 1 ∧ sD a.castSucc = t a.castSucc + 1 then e a + c' a + 1
          else e a + c' a
        rw [hs2_eq_sD_le a.castSucc le_rfl, hs1_le a.castSucc le_rfl, hs1_succ_a,
          show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        have hbD : t a.castSucc ≤ sD a.castSucc ∧ sD a.castSucc ≤ t a.castSucc + 1 :=
          colOpS_bounds ht0 ht (fun j ↦ e j + c' j) a.castSucc
        have := ht a; split_ifs <;> omega
      · have hgt : a < i := Fin.lt_def.mpr (by
          have : i.1 ≠ a.1 := fun h ↦ h2 (Fin.ext h); have := not_lt.mp h1; omega)
        rw [hb2_gt_a i hgt, add_zero]
        change (if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then e i - 1
          else if t i.succ = t i.castSucc + 1 ∧ s1 i.castSucc = t i.castSucc + 1 then e i + 1
          else e i) =
          if t i.succ = t i.castSucc ∧ sD i.castSucc = t i.castSucc then e i + c' i - 1
          else if t i.succ = t i.castSucc + 1 ∧ sD i.castSucc = t i.castSucc + 1 then e i + c' i + 1
          else e i + c' i
        rw [hsD_eq_s1_gt i.castSucc hgt, hc' i hgt, add_zero]
  refine ⟨fun i ↦ by
    by_cases hi : i.1 ≤ a.1
    · exact hs2_eq_sD_le i hi
    · rw [hs2_eq_s1_gt i (by omega), hsD_eq_s1_gt i (by omega)], hb_add, ?_⟩
  by_cases hex : ∃ i : Fin n, a ≤ i ∧ t i.castSucc < t i.succ
  · classical
    let P := Finset.univ.filter fun i : Fin n ↦ a ≤ i ∧ t i.castSucc < t i.succ
    have hPne : P.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let a' := P.min' hPne
    have ha'_mem := Finset.mem_filter.mp (Finset.min'_mem P hPne)
    have ha_le : a ≤ a' := ha'_mem.2.1; have ht_lt : t a'.castSucc < t a'.succ := ha'_mem.2.2
    have ht_flat : ∀ i : Fin n, a ≤ i → i < a' → t i.succ = t i.castSucc := fun i h1 h2 ↦ by
      have := (ht i).1; by_contra hne
      exact not_lt.mpr (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
        by omega⟩)) h2
    have hs1_mid : ∀ i : Fin (n + 1), a.1 < i.1 → i.1 ≤ a'.1 → s1 i = t i + 1 := fun i h1 h2 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i
          have hlt' : a < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at h2; omega)
          rw [hs1_succ_a, ht_flat a le_rfl hlt']
        · have hia' : i < a' := Fin.lt_def.mpr (by simp only [Fin.val_succ] at h2; omega)
          rw [show s1 i.succ = if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then
                t i.castSucc + if 0 < e i then 1 else 0 else max (t i.succ) (s1 i.castSucc)
                from colOpS_succ t e i, ih hgt (by simp; omega), ht_flat i (le_of_lt hgt) hia']
          split_ifs <;> omega
    have hs1_hi : ∀ i : Fin (n + 1), a'.1 < i.1 → s1 i = t i := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia' : i = a' := Fin.ext heq.symm; subst i
          rcases eq_or_lt_of_le ha_le with haa | hlt
          · rw [← haa, hs1_succ_a]; have := ht a; rw [← haa] at ht_lt; omega
          · rw [show s1 a'.succ = if t a'.succ = t a'.castSucc ∧ s1 a'.castSucc = t a'.castSucc
                  then t a'.castSucc +
                    if 0 < e a' then 1 else 0 else max (t a'.succ) (s1 a'.castSucc)
                  from colOpS_succ t e a', hs1_mid a'.castSucc hlt le_rfl]
            have := ht a'; split_ifs <;> omega
        · have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le hgt
          rw [show s1 i.succ = if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then
                t i.castSucc + if 0 < e i then 1 else 0 else max (t i.succ) (s1 i.castSucc)
                from colOpS_succ t e i, ih hgt,
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          have := ht i; split_ifs <;> omega
    right; refine ⟨a', ha_le, fun i ↦ ?_, fun i hi ↦ hb2_gt_a i (lt_of_le_of_lt ha_le hi)⟩
    by_cases h1 : i < a
    · rw [hb1_lt_a i h1,
        ite_eq_right_iff.mpr fun h ↦ False.elim (by subst h; exact not_le.mpr h1 ha_le)]
    · by_cases h2 : i < a'
      · have hge : a ≤ i := not_lt.mp h1
        change (if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then e i - 1
          else if t i.succ = t i.castSucc + 1 ∧ s1 i.castSucc = t i.castSucc + 1 then e i + 1
          else e i) = _
        rw [ht_flat i hge h2, ite_eq_right_iff.mpr fun h ↦ (h2.ne h).elim]
        rcases eq_or_lt_of_le hge with haa | hgt
        · rw [← haa, hs1_le a.castSucc le_rfl,
            show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simp
        · rw [hs1_mid i.castSucc hgt (le_of_lt h2),
            show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim]
          split_ifs <;> omega
      · by_cases heq : i = a'
        · subst i
          change (if t a'.succ = t a'.castSucc ∧ s1 a'.castSucc = t a'.castSucc then e a' - 1
            else if t a'.succ = t a'.castSucc + 1 ∧ s1 a'.castSucc = t a'.castSucc + 1 then e a' + 1
            else e a') = _
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          have := ht a'
          rcases eq_or_lt_of_le ha_le with haa | hlt
          · rw [hs1_le a'.castSucc (by simp only [Fin.val_castSucc, haa, le_refl]),
              show e a' = 1 from ite_eq_left_iff.mpr fun h ↦ (h haa.symm).elim]
            split_ifs <;> omega
          · rw [hs1_mid a'.castSucc hlt le_rfl,
              show e a' = 0 from ite_eq_right_iff.mpr fun h ↦ (hlt.ne' h).elim]
            split_ifs <;> omega
        · have hgt : a'.1 < i.1 := by have : i.1 ≠ a'.1 := fun h ↦ heq (Fin.ext h); omega
          have hne : i ≠ a := fun h ↦ by subst i; exact not_lt.mpr ha_le (Fin.lt_def.mpr hgt)
          change (if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then e i - 1
            else if t i.succ = t i.castSucc + 1 ∧ s1 i.castSucc = t i.castSucc + 1 then e i + 1
            else e i) = _
          rw [hs1_hi i.castSucc hgt, show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            ite_eq_right_iff.mpr fun h ↦ (heq h).elim]
          split_ifs <;> omega
  · have ht_flat : ∀ i : Fin n, a ≤ i → t i.succ = t i.castSucc := fun i h1 ↦ by
      have := (ht i).1; by_contra hne; exact hex ⟨i, h1, by omega⟩
    have hs1_gt : ∀ i : Fin (n + 1), a.1 < i.1 → s1 i = t i + 1 := fun i h1 ↦ by
      induction i using Fin.induction with
      | zero => simp at h1
      | succ i ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with heq | hgt
        · have hia : i = a := Fin.ext heq.symm; subst i; rw [hs1_succ_a, ht_flat a le_rfl]
        · rw [show s1 i.succ = if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then
                t i.castSucc + if 0 < e i then 1 else 0 else max (t i.succ) (s1 i.castSucc)
                from colOpS_succ t e i, ih hgt, ht_flat i (le_of_lt hgt)]
          split_ifs <;> omega
    left; intro i; by_cases h1 : i < a
    · exact hb1_lt_a i h1
    · have hge : a ≤ i := not_lt.mp h1
      change (if t i.succ = t i.castSucc ∧ s1 i.castSucc = t i.castSucc then e i - 1
        else if t i.succ = t i.castSucc + 1 ∧ s1 i.castSucc = t i.castSucc + 1 then e i + 1
        else e i) = 0
      rw [ht_flat i hge]
      rcases eq_or_lt_of_le hge with haa | hgt
      · rw [← haa, hs1_le a.castSucc le_rfl,
          show e a = 1 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simp
      · rw [hs1_gt i.castSucc hgt, show e i = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt.ne' h).elim]
        split_ifs <;> omega

private def colInput {n : ℕ} (T : Fin (n + 1) → YoungDiagram) (c : Fin n → ℕ) :
    ℕ → (Fin n → ℕ)
  | 0 => c
  | k + 1 => colOpB (fun i ↦ (T i).colLen k) (colInput T c k)

private theorem colLen_insertMultisetGrid_colGrowthRules {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (I : Multiset (Fin n)) (c : ℕ) :
    (∀ i : Fin (n + 1),
      (insertMultisetGrid colGrowthRules T I i (Fin.last 1)).colLen c =
        colOpS (fun k ↦ ((ssytToChain T).1 k).colLen c)
          (colInput (ssytToChain T).1 (fun j ↦ I.count j) c) i) ∧
    (∀ i : Fin n,
      colCarry ((ssytToChain T).1 i.castSucc)
        (insertMultisetGrid colGrowthRules T I i.castSucc (Fin.last 1))
        ((ssytToChain T).1 i.succ) (I.count i) c =
        colInput (ssytToChain T).1 (fun j ↦ I.count j) c i) := by
  have hsp := insertMultisetGrid_spec colGrowthRules T I
  have hG := (isGrowthDiagram_def _ _ _).mp hsp.1
  induction c with
  | zero =>
    refine ⟨fun i ↦ ?_, fun _ ↦ rfl⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [colOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hmem, hν⟩ := hsq
      have hcl := colLen_colGrowthRules_carry hmem 0
      rw [← hν] at hcl; rw [hcl, colOpS_succ, ← ih]; rfl
  | succ c ihc =>
    have hcarry : ∀ i : Fin n,
        colCarry ((ssytToChain T).1 i.castSucc)
          (insertMultisetGrid colGrowthRules T I i.castSucc (Fin.last 1))
          ((ssytToChain T).1 i.succ) (I.count i) (c + 1) =
          colInput (ssytToChain T).1 (fun j ↦ I.count j) (c + 1) i := fun i ↦ by
      dsimp only [colCarry, colInput, colOpB]; rw [ihc.1 i.castSucc, ihc.2 i]
    refine ⟨fun i ↦ ?_, hcarry⟩
    induction i using Fin.induction with
    | zero => rw [hsp.2.2 (Fin.last 1)]; simp [colOpS]
    | succ i ih =>
      have hsq := hG.2 i 0
      rw [isLocalGrowthSquare_def, show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hsp.2.1 i.castSucc, hsp.2.1 i.succ] at hsq
      obtain ⟨hmem, hν⟩ := hsq
      have hcl := colLen_colGrowthRules_carry hmem (c + 1)
      rw [← hν] at hcl; rw [hcl, colOpS_succ, ← ih, hcarry i]

private theorem insertMultiset_colGrowthRules_snoc {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (a : Fin n) (I : Multiset (Fin n))
    (hI : ∀ b ∈ I, b ≤ a) :
    let step1 := insertSingle colGrowthRules T a
    let step2 := insertMultiset colGrowthRules step1.2 I
    let direct := insertMultiset colGrowthRules T (a ::ₘ I)
    step2.1.1 = direct.1.1 ∧ HEq step2.2 direct.2 := by
  intro step1 step2 direct
  let cT := (ssytToChain T).1; let c1 := (ssytToChain step1.2).1
  let c2 := (ssytToChain step2.2).1; let cD := (ssytToChain direct.2).1
  have hc1_eq : ∀ i, c1 i = insertMultisetGrid colGrowthRules T {a} i (Fin.last 1) :=
    ssytToChain_insertSingle colGrowthRules T a
  have hc2_eq : ∀ i, c2 i = insertMultisetGrid colGrowthRules step1.2 I i (Fin.last 1) :=
    ssytToChain_insertMultiset colGrowthRules step1.2 I
  have hcD_eq : ∀ i, cD i = insertMultisetGrid colGrowthRules T (a ::ₘ I) i (Fin.last 1) :=
    ssytToChain_insertMultiset colGrowthRules T (a ::ₘ I)
  let e0 : Fin n → ℕ := fun j ↦ ({a} : Multiset (Fin n)).count j
  let c0 : Fin n → ℕ := fun j ↦ I.count j
  have hsum_cnt : (fun j ↦ (a ::ₘ I).count j) = fun j ↦ e0 j + c0 j := funext fun j ↦ by
    simp only [e0, c0, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  have hmain : ∀ c : ℕ,
      ((∀ i, colInput cT e0 c i = 0) ∧
        (∀ i, colInput c1 c0 c i = colInput cT (fun j ↦ e0 j + c0 j) c i)) ∨
      (∃ ac : Fin n,
        (∀ i, colInput cT e0 c i = if i = ac then 1 else 0) ∧
        (∀ i, ac < i → colInput c1 c0 c i = 0) ∧
        (∀ i, colInput cT e0 c i + colInput c1 c0 c i =
          colInput cT (fun j ↦ e0 j + c0 j) c i)) := by
    intro c; induction c with
    | zero =>
      right; refine ⟨a, fun i ↦ by
          simp only [colInput, e0, Multiset.count_singleton, eq_comm],
        fun i hi ↦ Multiset.count_eq_zero.mpr fun hm ↦ not_le.mpr hi (hI i hm), fun _ ↦ rfl⟩
    | succ c ih =>
      have ht0 : (cT 0).colLen c = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
      have ht_step : ∀ i : Fin n, (cT i.castSucc).colLen c ≤ (cT i.succ).colLen c ∧
          (cT i.succ).colLen c ≤ (cT i.castSucc).colLen c + 1 := ssytToChain_colLen_step T c
      have hc1_c : ∀ k, (c1 k).colLen c =
          colOpS (fun j ↦ (cT j).colLen c) (colInput cT e0 c) k := fun k ↦ by
        rw [hc1_eq, (colLen_insertMultisetGrid_colGrowthRules T {a} c).1]
      rcases ih with ⟨hz, heq⟩ | ⟨ac, ha, hgt, hadd⟩
      · left
        have h0 := colOp_zero_input (t := fun j ↦ (cT j).colLen c) ht0 ht_step
        have he0 : colInput cT e0 c = fun _ ↦ 0 := funext hz
        have hc1_cT : (fun k ↦ (c1 k).colLen c) = fun k ↦ (cT k).colLen c := funext fun k ↦ by
          rw [hc1_c, he0, h0.1]
        exact ⟨fun i ↦ by dsimp only [colInput]; rw [he0]; exact h0.2 i,
          fun i ↦ by dsimp only [colInput]; rw [hc1_cT, funext heq]⟩
      · have hsp := colOp_split_single (t := fun j ↦ (cT j).colLen c) ht0 ht_step ac
          (colInput c1 c0 c) hgt
        have he_eq : colInput cT e0 c = fun i ↦ if i = ac then 1 else 0 := funext ha
        have hsum_eq : (fun j ↦ (if j = ac then 1 else 0) + colInput c1 c0 c j) =
            colInput cT (fun j ↦ e0 j + c0 j) c := funext fun j ↦ by rw [← ha j, hadd j]
        have hc1_eq' : (fun k ↦ (c1 k).colLen c) =
            colOpS (fun j ↦ (cT j).colLen c) (fun i ↦ if i = ac then 1 else 0) :=
          funext fun k ↦ by rw [hc1_c, he_eq]
        rcases hsp.2.2 with hzero | ⟨a', _, hb1, hb2⟩
        · left
          refine ⟨fun i ↦ by dsimp only [colInput]; rw [he_eq]; exact hzero i, fun i ↦ ?_⟩
          have h1 := hsp.2.1 i; rw [hzero i, zero_add, hsum_eq] at h1
          dsimp only [colInput]; rw [hc1_eq']; exact h1
        · right
          refine ⟨a', fun i ↦ by dsimp only [colInput]; rw [he_eq]; exact hb1 i,
            fun i hi ↦ by dsimp only [colInput]; rw [hc1_eq']; exact hb2 i hi,
            fun i ↦ by dsimp only [colInput]; rw [he_eq, hc1_eq', ← hsum_eq]; exact hsp.2.1 i⟩
  have hchain_eq : ∀ i, c2 i = cD i := fun i ↦ youngDiagram_colLen_injective fun c ↦ by
    have ht0 : (cT 0).colLen c = 0 := by dsimp only [cT]; rw [(ssytToChain T).2.1]; simp
    have ht_step : ∀ j : Fin n, (cT j.castSucc).colLen c ≤ (cT j.succ).colLen c ∧
        (cT j.succ).colLen c ≤ (cT j.castSucc).colLen c + 1 := ssytToChain_colLen_step T c
    have hc1_c : ∀ k, (c1 k).colLen c =
        colOpS (fun j ↦ (cT j).colLen c) (colInput cT e0 c) k := fun k ↦ by
      rw [hc1_eq, (colLen_insertMultisetGrid_colGrowthRules T {a} c).1]
    rw [hc2_eq, hcD_eq, (colLen_insertMultisetGrid_colGrowthRules step1.2 I c).1,
      (colLen_insertMultisetGrid_colGrowthRules T (a ::ₘ I) c).1, hsum_cnt]
    change colOpS (fun k ↦ (c1 k).colLen c) (colInput c1 c0 c) i = _
    rcases hmain c with ⟨hz, heq⟩ | ⟨ac, ha, hgt, hadd⟩
    · have h0 := colOp_zero_input (t := fun j ↦ (cT j).colLen c) ht0 ht_step
      have he0 : colInput cT e0 c = fun _ ↦ 0 := funext hz
      rw [show (fun k ↦ (c1 k).colLen c) = fun k ↦ (cT k).colLen c from
        funext fun k ↦ by rw [hc1_c, he0, h0.1], funext heq]
    · have hsp := colOp_split_single (t := fun j ↦ (cT j).colLen c) ht0 ht_step ac
        (colInput c1 c0 c) hgt
      have he_eq : colInput cT e0 c = fun j ↦ if j = ac then 1 else 0 := funext ha
      have hsum_eq : (fun j ↦ (if j = ac then 1 else 0) + colInput c1 c0 c j) =
          colInput cT (fun j ↦ e0 j + c0 j) c := funext fun j ↦ by rw [← ha j, hadd j]
      rw [show (fun k ↦ (c1 k).colLen c) =
          colOpS (fun j ↦ (cT j).colLen c) (fun j ↦ if j = ac then 1 else 0) from
        funext fun k ↦ by rw [hc1_c, he_eq], ← hsum_eq]
      exact hsp.1 i
  have hsh : step2.1.1 = direct.1.1 := by
    have := hchain_eq (Fin.last n); dsimp only [c2, cD] at this
    rwa [(ssytToChain step2.2).2.2.1, (ssytToChain direct.2).2.2.1] at this
  exact ⟨hsh, boundedSSYT_heq_of_chain hsh step2.2 direct.2 hchain_eq⟩

private theorem insertMultiset_colGrowthRules_zero {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) :
    (⟨(insertMultiset colGrowthRules T 0).1.1, (insertMultiset colGrowthRules T 0).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν) = ⟨μ, T⟩ := by
  have hzero_in : ∀ c i, colInput (ssytToChain T).1 (fun j ↦ (0 : Multiset (Fin n)).count j) c i =
      0 := by
    intro c; induction c with
    | zero => intro i; simp [colInput]
    | succ c ih =>
      intro i
      have ht0 : ((ssytToChain T).1 0).colLen c = 0 := by rw [(ssytToChain T).2.1]; simp
      dsimp only [colInput]; rw [show colInput _ _ c = fun _ ↦ 0 from funext ih]
      exact (colOp_zero_input (t := fun k ↦ ((ssytToChain T).1 k).colLen c) ht0
        (ssytToChain_colLen_step T c)).2 i
  have hchain : ∀ i,
      (ssytToChain (insertMultiset colGrowthRules T 0).2).1 i = (ssytToChain T).1 i := by
    intro i; apply youngDiagram_colLen_injective; intro c
    rw [ssytToChain_insertMultiset, (colLen_insertMultisetGrid_colGrowthRules T 0 c).1]
    have ht0 : ((ssytToChain T).1 0).colLen c = 0 := by rw [(ssytToChain T).2.1]; simp
    rw [show colInput _ _ c = fun _ ↦ 0 from funext (hzero_in c)]
    exact (colOp_zero_input (t := fun k ↦ ((ssytToChain T).1 k).colLen c) ht0
      (ssytToChain_colLen_step T c)).1 i
  have hsh : (insertMultiset colGrowthRules T 0).1.1 = μ := by
    have := hchain (Fin.last n)
    rwa [(ssytToChain (insertMultiset colGrowthRules T 0).2).2.2.1, (ssytToChain T).2.2.1] at this
  exact Sigma.ext hsh (boundedSSYT_heq_of_chain hsh _ T hchain)

/-- Column (Burge) insertion `F^{col}` (`colGrowthRules`) is reverse traceable (`L1083`):
inserting a weakly increasing multiset `l` equals sequential single-element column insertion in
nonincreasing order `l.reverse`. -/
theorem colGrowthRules_isReverseTraceable : IsReverseTraceable colGrowthRules := by
  intro n μ T l hpw
  induction l using List.reverseRecOn generalizing μ T with
  | nil =>
    rw [Multiset.coe_nil, List.reverse_nil, insertListSeq_nil]
    exact insertMultiset_colGrowthRules_zero T
  | append_singleton l' a ih =>
    have hpw' := List.pairwise_append.mp hpw
    have hle : ∀ b ∈ (↑l' : Multiset (Fin n)), b ≤ a := fun b hb ↦
      hpw'.2.2 b (Multiset.mem_coe.mp hb) a List.mem_cons_self
    have hmset : (↑(l' ++ [a]) : Multiset (Fin n)) = a ::ₘ (↑l' : Multiset (Fin n)) := by
      rw [← Multiset.coe_add, add_comm]; rfl
    rw [hmset, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hsplit := insertMultiset_colGrowthRules_snoc T a (↑l') hle
    exact (Sigma.ext hsplit.1 hsplit.2).symm.trans
      (ih (insertSingle colGrowthRules T a).2 hpw'.1)

end Papers.arxiv_2404_04014
