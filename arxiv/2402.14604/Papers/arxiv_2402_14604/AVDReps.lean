module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.AVDCandidates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-Down Representative Lists for the Approximate Voronoi Diagram (`arXiv:2402.14604`, Section 8)

This module implements and verifies the single-pass Z-order top-down DFS (`computeRepsAuxM` and
`computeRepsTreeM`, `main.tex:1165-1210`) over each refined compressed quadtree $\mathcal{T}'$.
For every node $\nu' \in \mathcal{T}'$, `computeRepsTreeM_spec` guarantees:
- the emitted representative list `reps(ν') ⊆ P` has length at most $3^{D-1} + 2$ and is nonempty
  whenever $P$ is nonempty,
- for every $q \in V_{\mathcal{T}'}(\nu')$ and every $p \in P$, some $r \in \mathrm{reps}(\nu')$
  satisfies $d_2(q, r) \le d_2(q, p)$,
- total time is $O(|\mathcal{T}'| \cdot 3^{D-1} (|\text{baseTables}| + \log N))$.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-- Single-pass Z-order top-down DFS computing the representative list `reps(ν')` (of size
`≤ 3^{D-1} + 2`) for every strict descendant `ν'` of `u` in `rem` (which zips `ZOrderKey D` with
precomputed `hStrict_P(ν')`). -/
noncomputable def computeRepsAuxM {D : ℕ} (baseTables : List (BaseTable D)) :
    ℕ → DiscPoint D → Option (DiscPoint D) → List (DiscPoint D) →
    List (ZOrderKey D × Option (DiscPoint D)) →
    TimeM ℕ (List (List (DiscPoint D)) × List (ZOrderKey D × Option (DiscPoint D)))
  | 0, _, _, _, rem => pure ([], rem)
  | _ + 1, _, _, _, [] => pure ([], [])
  | fuel + 1, u, parentNExt, parentCompCands, (x, hStrictX) :: xs => do
    TimeM.tick 1
    if DiscPoint.IsAncestor u x.pt then
      let inP ← isInBasePM (baseTables.map Prod.fst) x.pt
      let nbrs := x.pt.horizNeighborFinset.toList
      let cCands ← compCandsForListM baseTables (x.pt :: nbrs)
      let hCands ← horizLowerCandsM baseTables nbrs
      let rawExt := (if inP then [x.pt] else []) ++
        (parentNExt.toList ++ parentCompCands ++ hCands).filter
          (fun c => !decide (DiscPoint.IsAncestor x.pt c))
      let nExtX ← pickMinD2M x.pt rawExt
      let repsX := nExtX.toList ++ hStrictX.toList ++ cCands
      let (subOut, afterX) ← computeRepsAuxM baseTables fuel x.pt nExtX cCands xs
      let (sibOut, rest) ← computeRepsAuxM baseTables fuel u parentNExt parentCompCands afterX
      pure (repsX :: (subOut ++ sibOut), rest)
    else
      pure ([], (x, hStrictX) :: xs)

/-- Builds the array of representative lists aligned 1-to-1 with `T'.sortedNodes`. -/
noncomputable def computeRepsTreeM {D : ℕ} (baseTables : List (BaseTable D))
    (T' : CompressedQuadtree D)
    (refHArr : Array (Option (DiscPoint D) × Option (DiscPoint D))) :
    TimeM ℕ (Array (List (DiscPoint D))) :=
  match T'.sortedNodes.toList.zip (refHArr.toList.map Prod.snd) with
  | [] => pure #[]
  | (r, hStrictR) :: rest => do
    let rootExtCands ← rootExtCandsM baseTables r.pt
    let nExtR ← pickMinD2M r.pt rootExtCands
    let cCandsR ← compCandsForListM baseTables (r.pt :: r.pt.horizNeighborFinset.toList)
    let repsR := nExtR.toList ++ hStrictR.toList ++ cCandsR
    let (subOut, _) ← computeRepsAuxM baseTables rest.length r.pt nExtR cCandsR rest
    pure ((repsR :: subOut).toArray)

private theorem computeRepsAuxM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} {T' : CompressedQuadtree D}
    (hb : BaseTablesSpec P M N baseTables) (href : RefinedTreeSpec P M baseTables T')
    (fuel : ℕ) :
    ∀ (u : DiscPoint D) (parentNExt : Option (DiscPoint D)) (parentCompCands : List (DiscPoint D))
      (rem : List (ZOrderKey D × Option (DiscPoint D))),
      rem.length ≤ fuel →
      u ∈ T'.nodes →
      IsExtNearest P u parentNExt →
      parentCompCands.length ≤ 3 ^ (D - 1) →
      (∀ c ∈ parentCompCands, c ∈ P) →
      (∀ w ∈ insert u u.horizNeighborFinset, ∀ e ∈ baseTables, ∀ ν,
        w ∈ e.1.discRegion ν → e.1.IsCompressed ν →
        ∃ h ∈ parentCompCands, h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
          ∀ x ∈ P, DiscPoint.IsAncestor ν x → x.level ≤ h.level) →
      List.Pairwise (· < ·) (rem.map Prod.fst) →
      (∀ z ∈ rem, (⟨u⟩ : ZOrderKey D) < z.1) →
      (∀ z ∈ rem, z.1.pt ∈ T'.nodes) →
      (∀ z ∈ rem, IsHighestIn P (fun p => DiscPoint.IsAncestor z.1.pt p) z.2) →
      (∀ z ∈ rem, DiscPoint.IsAncestor u z.1.pt →
        ∀ μ ∈ T'.nodes, DiscPoint.IsAncestor u μ → DiscPoint.IsAncestor μ z.1.pt →
        ⟨μ⟩ ∈ rem.map Prod.fst) →
      let res := (computeRepsAuxM baseTables fuel u parentNExt parentCompCands rem).ret
      let out := res.1
      let rest := res.2
      ∃ pref : List (ZOrderKey D × Option (DiscPoint D)),
        rem = pref ++ rest ∧
        out.length = pref.length ∧
        (computeRepsAuxM baseTables fuel u parentNExt parentCompCands rem).time ≤
          (2 * pref.length + 1) *
            (2 * 3 ^ (D - 1) * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 2) +
              baseTables.length + Nat.clog 2 (N + 1) + 4) ∧
        (∀ z ∈ pref, DiscPoint.IsAncestor u z.1.pt) ∧
        (∀ z ∈ rest, ¬ DiscPoint.IsAncestor u z.1.pt) ∧
        (∀ i (hi : i < pref.length) (hi' : i < out.length),
          let reps := out[i]'hi'
          let ν' := (pref[i]'hi).1.pt
          reps.length ≤ 3 ^ (D - 1) + 2 ∧
          (∀ r ∈ reps, r ∈ P) ∧
          (P.Nonempty → reps ≠ []) ∧
          (∀ q ∈ T'.discRegion ν', ∀ p ∈ P, ∃ r ∈ reps, d2 q r ≤ d2 q p)) := by
  set K := 3 ^ (D - 1)
  set B := baseTables.length
  set L := Nat.clog 2 (N + 1)
  set S := 2 * K * (B + 3 * L + 2) + B + L + 4
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hS4 : 4 ≤ S := by omega
  induction fuel with
  | zero =>
    intro u pExt pComp rem hle _ _ _ _ _ _ _ _ _ _
    cases rem with
    | nil =>
      refine ⟨[], rfl, rfl, by simp [computeRepsAuxM], by simp, by simp [computeRepsAuxM],
        fun i hi _ => by simp at hi⟩
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro u pExt pComp rem hle hu_nodes hpExt hpComp_len hpComp_P hpComp_cov
      hsort hgt hrem_nodes hrem_hi hno_bet
    cases rem with
    | nil =>
      refine ⟨[], rfl, rfl, by simp [computeRepsAuxM], by simp, by simp [computeRepsAuxM],
        fun i hi _ => by simp at hi⟩
    | cons xh xs =>
      rcases xh with ⟨x, hStrictX⟩
      simp only [computeRepsAuxM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hsort' : (∀ a' ∈ xs.map Prod.fst, x < a') ∧ List.Pairwise (· < ·) (xs.map Prod.fst) :=
        List.pairwise_cons.mp hsort
      have hx_nodes : x.pt ∈ T'.nodes := hrem_nodes (x, hStrictX) (List.mem_cons_self ..)
      have hx_hi : IsHighestIn P (fun p => DiscPoint.IsAncestor x.pt p) hStrictX :=
        hrem_hi (x, hStrictX) (List.mem_cons_self ..)
      split_ifs with hanc_ux
      · have hno_mid :
            ∀ μ ∈ T'.nodes, DiscPoint.IsAncestor u μ → ¬ DiscPoint.IsAncestor μ x.pt := by
          intro μ hμ huμ hμx
          have hmem := hno_bet (x, hStrictX) (List.mem_cons_self ..) hanc_ux μ hμ huμ hμx
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hm
          · exact hμx.ne (congrArg ZOrderKey.pt heq)
          · exact not_lt_of_gt (zOrder_lt_of_isAncestor hμx) (hsort'.1 ⟨μ⟩ hm)
        have hxpar_reg : x.pt.parent ∈ T'.discRegion u := by
          have hu_xp : DiscPoint.IsAncestorOrEq u x.pt.parent :=
            isAncestorOrEq_of_common_desc (DiscPoint.isAncestorOrEq_of_parent x.pt)
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux))
              (by have := hanc_ux.level_lt; simp; omega)
          rw [T'.mem_discRegion_iff_deepest]
          refine ⟨hu_nodes, hu_xp, fun μ hμ hμ_xp => ?_⟩
          have hμ_x : DiscPoint.IsAncestor μ x.pt :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              (hμ_xp.trans (DiscPoint.isAncestorOrEq_of_parent x.pt))).resolve_left (fun h => by
                have := (DiscPoint.isAncestorOrEq_iff.mp hμ_xp).1
                rw [h] at this; simp at this)
          rcases le_or_gt u.level μ.level with hleμ | hltμ
          · exact isAncestorOrEq_of_common_desc
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux))
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hμ_x)) hleμ
          · exact False.elim (hno_mid μ hμ
              (isAncestor_of_common_desc
                (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hμ_x))
                (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux)) hltμ) hμ_x)
        let nbrs := x.pt.horizNeighborFinset.toList
        have hnbrs_len : nbrs.length = K - 1 := by
          dsimp only [nbrs, K]; rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]
        have hcSpec := compCandsForListM_spec hb (x.pt :: nbrs)
        have hhSpec := horizLowerCandsM_spec hb nbrs
        set inP := (isInBasePM (baseTables.map Prod.fst) x.pt).ret
        set cCands := (compCandsForListM baseTables (x.pt :: nbrs)).ret
        set hCands := (horizLowerCandsM baseTables nbrs).ret
        let rawExt := (if inP then [x.pt] else []) ++
          (pExt.toList ++ pComp ++ hCands).filter
            (fun c => !decide (DiscPoint.IsAncestor x.pt c))
        set nExtX := (pickMinD2M x.pt rawExt).ret
        let repsX := nExtX.toList ++ hStrictX.toList ++ cCands
        have hcCands_len : cCands.length ≤ K := by
          have := hcSpec.1; simp only [List.length_cons] at this; omega
        have hhCands_len : hCands.length ≤ K := by
          have := hhSpec.1; omega
        have hrawExt_len : rawExt.length ≤ 2 * K + 2 := by
          have h1 : (if inP = true then [x.pt] else []).length ≤ 1 := by split_ifs <;> simp
          have h2 : pExt.toList.length ≤ 1 := by cases pExt <;> simp
          have h3 : ((pExt.toList ++ pComp ++ hCands).filter
              (fun c => !decide (DiscPoint.IsAncestor x.pt c))).length ≤
              (pExt.toList ++ pComp ++ hCands).length := List.length_filter_le _ _
          simp only [rawExt, List.length_append] at h3 ⊢
          omega
        have hcCands_cov : ∀ w ∈ insert x.pt x.pt.horizNeighborFinset,
            ∀ e ∈ baseTables, ∀ ν, w ∈ e.1.discRegion ν → e.1.IsCompressed ν →
            ∃ h ∈ cCands, h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
              ∀ y ∈ P, DiscPoint.IsAncestor ν y → y.level ≤ h.level := by
          intro w hw e he ν hw_reg hco
          have hw_mem : w ∈ x.pt :: nbrs := by
            rcases Finset.mem_insert.mp hw with rfl | hnbr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr hnbr)
          exact hcSpec.2.2.2 w hw_mem e he ν hw_reg hco
        have hrawExt_sub : ∀ c ∈ rawExt, c ∈ P ∧ ¬ DiscPoint.IsAncestor x.pt c := by
          intro c hc
          simp only [rawExt, List.mem_append, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not] at hc
          rcases hc with h1 | ⟨h2, hnot⟩
          · split_ifs at h1 with hin
            · simp only [List.mem_singleton] at h1; subst h1
              exact ⟨(isInBasePM_of_baseTables hb x.pt).mp hin, fun h => h.ne rfl⟩
            · simp at h1
          · refine ⟨?_, hnot⟩
            rcases h2 with (h2a | h2b) | h2c
            · cases hpE : pExt with
              | none => rw [hpE] at h2a; simp at h2a
              | some r =>
                rw [hpE] at h2a hpExt
                simp only [Option.toList_some, List.mem_singleton] at h2a
                subst h2a
                exact (isExtNearest_some_iff.mp hpExt).1
            · exact hpComp_P c h2b
            · exact (hhSpec.2.2.1 c h2c).1
        have hrawExt_cov : ∀ p ∈ P, ¬ DiscPoint.IsAncestor x.pt p →
            ∃ c ∈ rawExt, d2 x.pt c ≤ d2 x.pt p := by
          intro p hp hnot_xp
          have hT'_lev : T'.root.level = M := (refinedTreeSpec_iff.mp href).1
          have hx_le_M : x.pt.level ≤ M := hT'_lev ▸ (DiscPoint.isAncestorOrEq_iff.mp
            (T'.nodes_sub hx_nodes)).1
          by_cases hpx : p = x.pt
          · subst hpx
            have hin := (isInBasePM_of_baseTables hb x.pt).mpr hp
            exact ⟨x.pt, by simp [rawExt, inP, hin], le_refl _⟩
          · by_cases hup : DiscPoint.IsAncestor u p
            · have hp_T' : p ∈ T'.nodes := (refinedTreeSpec_iff.mp href).2.1 p hp
                ((T'.nodes_sub hu_nodes).trans
                  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hup)))
              rcases T'.node_trichotomy hu_nodes with ⟨hord, _, _⟩ | ⟨_, hco, _⟩ | ⟨_, _, hleaf⟩
              · have hxpar_eq : x.pt.parent = u := eq_of_mem_discRegion_of_isOrdinary hord hxpar_reg
                have hx_lev : x.pt.level = u.level - 1 := by rw [← hxpar_eq]; simp
                have hp_le_x : p.level ≤ x.pt.level := by have := hup.level_lt; omega
                let w := p.ancestor (x.pt.level - p.level).toNat
                have hw_lev : w.level = x.pt.level := by simp [w]; omega
                have hwp : DiscPoint.IsAncestorOrEq w p := DiscPoint.isAncestorOrEq_of_ancestor p _
                have hw_par : w.parent = u := by
                  have hsum : (x.pt.level - p.level).toNat + 1 = (u.level - p.level).toNat := by
                    omega
                  have := (DiscPoint.isAncestor_iff_level_lt.mp hup).2
                  rw [← hsum, DiscPoint.ancestor_succ] at this; exact this
                have hw_ne_x : w ≠ x.pt := fun heq => by
                  rw [heq] at hwp
                  exact hnot_xp ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hwp).resolve_left
                    (fun h => hpx h.symm))
                have hnbr_xw : DiscPoint.IsHorizNeighbor x.pt w := by
                  rw [DiscPoint.isHorizNeighbor_iff_horizDist_eq_one]
                  refine ⟨hw_lev.symm, le_antisymm ?_ ?_⟩
                  · rw [DiscPoint.horizDist_le_iff]; intro r
                    have hc := congrArg (fun q => q.coord r) (hxpar_eq.trans hw_par.symm)
                    simp only [DiscPoint.parent_coord] at hc; omega
                  · exact Nat.pos_of_ne_zero fun h0 =>
                      hw_ne_x ((DiscPoint.horizDist_eq_zero_iff hw_lev.symm).mp h0).symm
                obtain ⟨h, hh_mem, -, hwh, hple⟩ := hhSpec.2.2.2 w
                  (Finset.mem_toList.mpr (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr_xw))
                  (by omega) p hp hwp
                have hnot_xh : ¬ DiscPoint.IsAncestor x.pt h := fun h1 => by
                  have h2 := isAncestorOrEq_of_common_desc
                    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1)) hwh hw_lev.ge
                  have h3 := isAncestorOrEq_of_common_desc hwh
                    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1)) hw_lev.le
                  exact hw_ne_x (DiscPoint.IsAncestorOrEq.antisymm h2 h3)
                refine ⟨h, ?_, d2_le_of_horizNeighbor_highest hnbr_xw hwp hwh hple⟩
                simp only [rawExt, List.mem_append, List.mem_filter, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                exact Or.inr ⟨Or.inr hh_mem, hnot_xh⟩
              · have hcc_x := (T'.compChild_spec hco).2.2 x.pt hx_nodes hanc_ux
                have hcc_p := (T'.compChild_spec hco).2.2 p hp_T' hup
                have hx_eq_cc : x.pt = T'.compChild u := by
                  rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hcc_x with heq | hst
                  · exact heq.symm
                  · exact False.elim (hno_mid (T'.compChild u)
                      (T'.skeleton_subset_nodes (T'.compChild_spec hco).1)
                      (T'.compChild_spec hco).2.1 hst)
                rw [← hx_eq_cc] at hcc_p
                exact False.elim (hnot_xp
                  ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hcc_p).resolve_left
                    (fun h => hpx h.symm)))
              · exact False.elim ((T'.isLeaf_iff_no_descendant_nodes hu_nodes).mp hleaf
                  ⟨x.pt, hx_nodes, hanc_ux⟩)
            · by_cases hxp_incomp :
                  ¬ DiscPoint.IsAncestorOrEq p x.pt ∧ ¬ DiscPoint.IsAncestorOrEq x.pt p
              · rcases eq_or_lt_of_le (le_bridgeLevel_left x.pt p) with hbl_eq | hbl_gt
                · set w := bridgeRight x.pt p
                  have hnbr_base := bridgeLeft_isHorizNeighbor_bridgeRight hxp_incomp.1 hxp_incomp.2
                  have hbl_l : bridgeLeft x.pt p = x.pt := by
                    rw [bridgeLeft_eq, ← hbl_eq]; simp
                  rw [hbl_l] at hnbr_base
                  have hwp : DiscPoint.IsAncestorOrEq w p := bridgeRight_isAncestorOrEq x.pt p
                  have hw_lev : w.level = x.pt.level := hnbr_base.1.symm
                  obtain ⟨h, hh_mem, -, hwh, hple⟩ := hhSpec.2.2.2 w
                    (Finset.mem_toList.mpr (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr_base))
                    (by omega) p hp hwp
                  have hnot_xh : ¬ DiscPoint.IsAncestor x.pt h := fun h1 => by
                    have h2 := isAncestorOrEq_of_common_desc
                      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1)) hwh hw_lev.ge
                    have h3 := isAncestorOrEq_of_common_desc hwh
                      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1)) hw_lev.le
                    exact hnbr_base.2.1 (DiscPoint.IsAncestorOrEq.antisymm h3 h2)
                  refine ⟨h, ?_, d2_le_of_horizNeighbor_highest hnbr_base hwp hwh hple⟩
                  simp only [rawExt, List.mem_append, List.mem_filter, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  exact Or.inr ⟨Or.inr hh_mem, hnot_xh⟩
                · -- Case `x.pt.level < bridgeLevel x.pt p`: apply `d2_le_of_not_strictDesc`.
                  have hnot_pxp : ¬ DiscPoint.IsAncestorOrEq p x.pt.parent := fun h =>
                    hxp_incomp.1 (h.trans (DiscPoint.isAncestorOrEq_of_parent x.pt))
                  have hnot_xpp : ¬ DiscPoint.IsAncestorOrEq x.pt.parent p := fun h => by
                    have h5 : x.pt.parent.level ≤ bridgeLevel x.pt p := by simp; omega
                    have h4 := bridgeLeft_isHorizNeighbor_bridgeRight hxp_incomp.1 hxp_incomp.2
                    have h6 := isAncestorOrEq_of_common_desc h (bridgeRight_isAncestorOrEq x.pt p)
                      (by rw [bridgeRight_level]; exact h5)
                    have h7 := isAncestorOrEq_of_common_desc
                      (DiscPoint.isAncestorOrEq_of_parent x.pt) (bridgeLeft_isAncestorOrEq x.pt p)
                      (by rw [bridgeLeft_level]; exact h5)
                    have h8 := isAncestorOrEq_of_common_desc h6 h7
                      (by rw [bridgeLeft_level, bridgeRight_level])
                    have h9 := isAncestorOrEq_of_common_desc h7 h6
                      (by rw [bridgeLeft_level, bridgeRight_level])
                    exact h4.2.1 (DiscPoint.IsAncestorOrEq.antisymm h8 h9)
                  have hbl_eq : bridgeLevel x.pt p = bridgeLevel x.pt.parent p := by
                    have hle1 : bridgeLevel x.pt.parent p ≤ bridgeLevel x.pt p := by
                      have hqL : x.pt.parent.level ≤ bridgeLevel x.pt p := by simp; omega
                      apply bridgeLevel_le_of_horizDist_le_one hqL (le_bridgeLevel_right x.pt p)
                      have hsum : 1 + (bridgeLevel x.pt p - x.pt.parent.level).toNat =
                          (bridgeLevel x.pt p - x.pt.level).toNat := by simp; omega
                      have hL1 : x.pt.parent.ancestor
                            (bridgeLevel x.pt p - x.pt.parent.level).toNat = bridgeLeft x.pt p := by
                        calc x.pt.parent.ancestor (bridgeLevel x.pt p - x.pt.parent.level).toNat
                            = (x.pt.ancestor 1).ancestor
                                (bridgeLevel x.pt p - x.pt.parent.level).toNat := by
                              rw [DiscPoint.ancestor_one]
                          _ = x.pt.ancestor (1 + (bridgeLevel x.pt p - x.pt.parent.level).toNat) :=
                              (DiscPoint.ancestor_add x.pt 1 _).symm
                          _ = bridgeLeft x.pt p := by rw [hsum, ← bridgeLeft_eq x.pt p]
                      rw [hL1, ← bridgeRight_eq x.pt p]
                      exact bridgeLeft_horizDist_bridgeRight_le_one x.pt p
                    have hle2 : bridgeLevel x.pt p ≤ bridgeLevel x.pt.parent p := by
                      have hxL : x.pt.level ≤ bridgeLevel x.pt.parent p := by
                        have := le_bridgeLevel_left x.pt.parent p; simp at this; omega
                      apply bridgeLevel_le_of_horizDist_le_one hxL
                        (le_bridgeLevel_right x.pt.parent p)
                      have hsum : 1 + (bridgeLevel x.pt.parent p - x.pt.parent.level).toNat =
                          (bridgeLevel x.pt.parent p - x.pt.level).toNat := by
                        have := le_bridgeLevel_left x.pt.parent p; simp at this ⊢; omega
                      rw [← hsum, DiscPoint.ancestor_add, DiscPoint.ancestor_one,
                        ← bridgeLeft_eq x.pt.parent p, ← bridgeRight_eq x.pt.parent p]
                      exact bridgeLeft_horizDist_bridgeRight_le_one x.pt.parent p
                    omega
                  obtain ⟨r, hr_mem, hr_le, hnot_xpr⟩ :=
                    d2_le_of_not_strictDesc hb href hxpar_reg hp hup hpExt hpComp_cov
                  have hnot_xr : ¬ DiscPoint.IsAncestor x.pt r := fun h =>
                    hnot_xpr ((DiscPoint.isAncestor_of_parent x.pt).trans h)
                  have hd2_p : d2 x.pt p = d2 x.pt.parent p + 1 := by
                    rw [d2_eq_of_incomparable hxp_incomp.1 hxp_incomp.2,
                      d2_eq_of_incomparable hnot_pxp hnot_xpp, hbl_eq]
                    have := le_bridgeLevel_left x.pt.parent p
                    have := le_bridgeLevel_right x.pt.parent p
                    simp at this ⊢; omega
                  refine ⟨r, ?_, ?_⟩
                  · simp only [rawExt, List.mem_append, List.mem_filter, Bool.not_eq_true',
                      decide_eq_false_iff_not]
                    exact Or.inr ⟨Or.inl (List.mem_append.mp hr_mem), hnot_xr⟩
                  · have hstep := d2_le_d1_add_d2_of_not_strictDesc
                      (DiscPoint.isAncestorOrEq_of_parent x.pt) hnot_xpr
                    have h1 : (x.pt.parent.level - x.pt.level).toNat = 1 := by simp
                    rw [h1] at hstep; omega
              · have hpx_anc : DiscPoint.IsAncestorOrEq p x.pt := by
                  by_contra h1
                  have h2 : DiscPoint.IsAncestorOrEq x.pt p := by tauto
                  exact hnot_xp
                    ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h2).resolve_left
                      (fun h => hpx h.symm))
                have hpu : DiscPoint.IsAncestorOrEq p u := by
                  rcases le_total u.level p.level with hle | hle
                  · exact isAncestorOrEq_of_common_desc
                      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux))
                      hpx_anc hle
                  · rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
                        (isAncestorOrEq_of_common_desc hpx_anc
                          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux))
                          hle) with rfl | hs
                    · exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
                    · exact absurd hs hup
                cases hpE : pExt with
                | none =>
                  rw [hpE] at hpExt
                  exact absurd ((isExtNearest_none_iff.mp hpExt) p hp) hup
                | some rE =>
                  rw [hpE] at hpExt
                  obtain ⟨-, hrE_not, hrE_min⟩ := isExtNearest_some_iff.mp hpExt
                  have hnot_xE : ¬ DiscPoint.IsAncestor x.pt rE := fun h =>
                    hrE_not (hanc_ux.trans h)
                  refine ⟨rE, ?_, ?_⟩
                  · simp only [rawExt, List.mem_append, List.mem_filter, Bool.not_eq_true',
                      decide_eq_false_iff_not, hpE]
                    exact Or.inr ⟨Or.inl (Or.inl (by simp)), hnot_xE⟩
                  · have h1 := d2_le_d1_add_d2_of_not_strictDesc
                      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_ux)) hrE_not
                    have h2 := hrE_min p hp hup
                    rw [d2_of_isAncestorOrEq hpu] at h2
                    rw [d2_of_isAncestorOrEq hpx_anc]
                    have := hanc_ux.level_lt
                    have := (DiscPoint.isAncestorOrEq_iff.mp hpu).1
                    omega
        have hnExtX : IsExtNearest P x.pt nExtX :=
          isExtNearest_of_pickMinD2M hrawExt_sub hrawExt_cov
        have hno_bet1 : ∀ z ∈ xs, DiscPoint.IsAncestor x.pt z.1.pt →
            ∀ μ ∈ T'.nodes, DiscPoint.IsAncestor x.pt μ → DiscPoint.IsAncestor μ z.1.pt →
            ⟨μ⟩ ∈ xs.map Prod.fst := by
          intro z hz hxz μ hμ hxμ hμz
          have hmem := hno_bet z (List.mem_cons_of_mem _ hz) (hanc_ux.trans hxz) μ hμ
            (hanc_ux.trans hxμ) hμz
          simp only [List.map_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (fun h => hxμ.ne (congrArg ZOrderKey.pt h).symm)
        have ih1 := ih x.pt nExtX cCands xs (by simp at hle; omega) hx_nodes hnExtX hcCands_len
          hcSpec.2.2.1 hcCands_cov hsort'.2
          (fun z hz => hsort'.1 z.1 (List.mem_map_of_mem hz))
          (fun z hz => hrem_nodes z (List.mem_cons_of_mem _ hz))
          (fun z hz => hrem_hi z (List.mem_cons_of_mem _ hz))
          hno_bet1
        dsimp only at ih1
        obtain ⟨pref1, hxs_eq, hout1_len, htm1, hp1_anc, hrest1_not, hout1⟩ := ih1
        set subOut := (computeRepsAuxM baseTables fuel x.pt nExtX cCands xs).ret.1
        set afterX := (computeRepsAuxM baseTables fuel x.pt nExtX cCands xs).ret.2
        have hafter_sub : ∀ z ∈ afterX, z ∈ xs := fun z hz => by
          rw [hxs_eq]; exact List.mem_append_right _ hz
        have hafter_len : afterX.length ≤ fuel := by
          have := congrArg List.length hxs_eq
          simp only [List.length_append] at this
          simp only [List.length_cons] at hle; omega
        have hafter_sort : List.Pairwise (· < ·) (afterX.map Prod.fst) := by
          have h1 : xs.map Prod.fst = pref1.map Prod.fst ++ afterX.map Prod.fst := by
            rw [hxs_eq, List.map_append]
          rw [h1] at hsort'
          exact (List.pairwise_append.mp hsort'.2).2.1
        have hno_bet2 : ∀ z ∈ afterX, DiscPoint.IsAncestor u z.1.pt →
            ∀ μ ∈ T'.nodes, DiscPoint.IsAncestor u μ → DiscPoint.IsAncestor μ z.1.pt →
            ⟨μ⟩ ∈ afterX.map Prod.fst := by
          intro z hz huz μ hμ huμ hμz
          have hmem := hno_bet z (List.mem_cons_of_mem _ (hafter_sub z hz)) huz μ hμ huμ hμz
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hm
          · exact False.elim (hrest1_not z hz (congrArg ZOrderKey.pt heq ▸ hμz))
          · rw [hxs_eq, List.map_append, List.mem_append] at hm
            rcases hm with hm1 | hm2
            · rw [List.mem_map] at hm1; obtain ⟨w, hw1, hweq⟩ := hm1
              exact False.elim (hrest1_not z hz
                ((hp1_anc w hw1).trans (congrArg ZOrderKey.pt hweq ▸ hμz)))
            · exact hm2
        have ih2 := ih u pExt pComp afterX hafter_len hu_nodes hpExt hpComp_len hpComp_P hpComp_cov
          hafter_sort
          (fun z hz => hgt z (List.mem_cons_of_mem _ (hafter_sub z hz)))
          (fun z hz => hrem_nodes z (List.mem_cons_of_mem _ (hafter_sub z hz)))
          (fun z hz => hrem_hi z (List.mem_cons_of_mem _ (hafter_sub z hz)))
          hno_bet2
        dsimp only at ih2
        obtain ⟨pref2, hafter_eq, hout2_len, htm2, hp2_anc, hrest2_not, hout2⟩ := ih2
        set sibOut := (computeRepsAuxM baseTables fuel u pExt pComp afterX).ret.1
        have htm_inP : (isInBasePM (baseTables.map Prod.fst) x.pt).time ≤ B + L :=
          isInBasePM_time_of_baseTables hb x.pt
        have htm_c : (compCandsForListM baseTables (x.pt :: nbrs)).time ≤ K * (B + 3 * L + 1) := by
          have h1 := hcSpec.2.1; simp only [List.length_cons] at h1
          have h2 : nbrs.length + 1 = K := by omega
          rwa [h2] at h1
        have htm_h : (horizLowerCandsM baseTables nbrs).time ≤ K * (B + 2 * L) :=
          hhSpec.2.1.trans (Nat.mul_le_mul_right _ (by omega))
        have htm_pick : (pickMinD2M x.pt rawExt).time ≤ 2 * K + 2 := by
          rw [pickMinD2M_time]; exact hrawExt_len
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
        refine ⟨((x, hStrictX) :: pref1) ++ pref2, ?_, ?_, ?_, ?_, hrest2_not, ?_⟩
        · rw [List.cons_append, List.cons_append, List.append_assoc]
          congr 1; conv_lhs => rw [hxs_eq, hafter_eq]
        · simp only [List.length_cons, List.length_append]
          change (subOut.length + sibOut.length) + 1 = _; omega
        · simp only [List.length_cons, List.length_append]
          change 1 + ((isInBasePM (baseTables.map Prod.fst) x.pt).time +
            ((compCandsForListM baseTables (x.pt :: nbrs)).time +
            ((horizLowerCandsM baseTables nbrs).time +
            ((pickMinD2M x.pt rawExt).time +
            ((computeRepsAuxM baseTables fuel x.pt nExtX cCands xs).time +
            ((computeRepsAuxM baseTables fuel u pExt pComp afterX).time + 0)))))) ≤ _
          have hloc : 1 + (B + L) + K * (B + 3 * L + 1) + K * (B + 2 * L) + (2 * K + 2) ≤ S := by
            dsimp only [S]
            have hKL : K * L ≤ K * L := le_refl _
            nlinarith
          have hmul : (2 * (pref1.length + 1 + pref2.length) + 1) * S =
              (2 * pref1.length + 1) * S + S + (2 * pref2.length + 1) * S := by ring
          omega
        · intro z hz
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with (rfl | hz1) | hz2
          · exact hanc_ux
          · exact hanc_ux.trans (hp1_anc z hz1)
          · exact hp2_anc z hz2
        · intro i hi hi'
          cases i with
          | zero =>
            simp only [List.cons_append, List.getElem_cons_zero]
            change repsX.length ≤ 3 ^ (D - 1) + 2 ∧
              (∀ r ∈ repsX, r ∈ P) ∧
              (P.Nonempty → repsX ≠ []) ∧
              (∀ q ∈ T'.discRegion x.pt, ∀ p ∈ P, ∃ r ∈ repsX, d2 q r ≤ d2 q p)
            have hn_len : nExtX.toList.length ≤ 1 := by cases nExtX <;> simp
            have hs_len : hStrictX.toList.length ≤ 1 := by cases hStrictX <;> simp
            refine ⟨by simp only [repsX, List.length_append]; omega, ?_, ?_, ?_⟩
            · intro r hr
              simp only [repsX, List.mem_append] at hr
              rcases hr with (h1 | h2) | h3
              · cases hn : nExtX with
                | none => rw [hn] at h1; simp at h1
                | some y =>
                  rw [hn] at h1 hnExtX
                  simp only [Option.toList_some, List.mem_singleton] at h1
                  subst h1
                  exact (isExtNearest_some_iff.mp hnExtX).1
              · cases hs : hStrictX with
                | none => rw [hs] at h2; simp at h2
                | some y =>
                  rw [hs] at h2 hx_hi
                  simp only [Option.toList_some, List.mem_singleton] at h2
                  subst h2
                  exact (isHighestIn_some_iff.mp hx_hi).1
              · exact hcSpec.2.2.1 r h3
            · rintro ⟨p₀, hp₀⟩ hemp
              by_cases hanc : DiscPoint.IsAncestor x.pt p₀
              · cases hs : hStrictX with
                | none =>
                  rw [hs] at hx_hi
                  exact absurd hanc ((isHighestIn_none_iff.mp hx_hi) p₀ hp₀)
                | some y => simp [repsX, hs] at hemp
              · cases hn : nExtX with
                | none =>
                  rw [hn] at hnExtX; exact absurd ((isExtNearest_none_iff.mp hnExtX) p₀ hp₀) hanc
                | some y => simp [repsX, hn] at hemp
            · intro q hq_reg p hp
              by_cases hxp : DiscPoint.IsAncestor x.pt p
              · cases hs : hStrictX with
                | none =>
                  rw [hs] at hx_hi
                  exact absurd hxp ((isHighestIn_none_iff.mp hx_hi) p hp)
                | some h =>
                  rw [hs] at hx_hi
                  obtain ⟨hhP, hxh, hmax⟩ := isHighestIn_some_iff.mp hx_hi
                  exact ⟨h, by simp [repsX, hs],
                    d2_le_of_strictDesc_highest hb href hq_reg hp hxp hhP hxh (hmax p hp hxp)⟩
              · obtain ⟨r, hr_mem, hr_le, -⟩ :=
                  d2_le_of_not_strictDesc hb href hq_reg hp hxp hnExtX hcCands_cov
                refine ⟨r, ?_, hr_le⟩
                simp only [repsX, List.mem_append] at hr_mem ⊢
                rcases hr_mem with h1 | h2
                · exact Or.inl (Or.inl h1)
                · exact Or.inr h2
          | succ j =>
            simp only [List.cons_append, List.getElem_cons_succ]
            have hj_p : j < (pref1 ++ pref2).length := by
              simp only [List.cons_append, List.length_cons, List.length_append] at hi ⊢; omega
            have hj_o : j < (subOut ++ sibOut).length := by
              simp only [List.length_cons, List.length_append] at hi' ⊢
              change j + 1 < (subOut.length + sibOut.length) + 1 at hi'
              omega
            by_cases hj : j < pref1.length
            · have hget_p : (pref1 ++ pref2)[j]'hj_p = pref1[j] :=
                List.getElem_append_left hj
              have hget_o : (subOut ++ sibOut)[j]'hj_o =
                  subOut[j]'(by omega) := List.getElem_append_left (by omega)
              rw [hget_p, hget_o]
              exact hout1 j hj (by omega)
            · push Not at hj
              have hj2 : j - pref1.length < pref2.length := by
                simp only [List.length_cons, List.length_append] at hi; omega
              have hget_p : (pref1 ++ pref2)[j]'hj_p = pref2[j - pref1.length] :=
                List.getElem_append_right hj
              have hget_o : (subOut ++ sibOut)[j]'hj_o =
                  sibOut[j - subOut.length]'(by omega) := List.getElem_append_right (by omega)
              rw [hget_p, hget_o]
              have hidx_eq : j - subOut.length = j - pref1.length := by omega
              simp only [hidx_eq]
              exact hout2 (j - pref1.length) hj2 (by omega)
      · simp only [TimeM.ret_pure, TimeM.time_pure]
        refine ⟨[], rfl, rfl,
          by simp only [List.length_nil, mul_zero, zero_add, one_mul]; omega,
          by simp, fun z hz => ?_, fun i hi _ => by simp at hi⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hanc_ux
        · intro hanc_uz
          have h1 : (⟨u⟩ : ZOrderKey D) ≤ x := (hgt (x, hStrictX) (List.mem_cons_self ..)).le
          have h2 : x ≤ z.1 := (hsort'.1 z.1 (List.mem_map_of_mem hz')).le
          have hux : DiscPoint.IsAncestorOrEq u x.pt :=
            isAncestorOrEq_of_zOrder_between
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_uz)) h1 h2
          rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hux with heq | hstrict
          · have hlt := hgt (x, hStrictX) (List.mem_cons_self ..)
            have hx_eq : x = ⟨u⟩ := by cases x; simp only [ZOrderKey.mk.injEq]; exact heq.symm
            rw [hx_eq] at hlt; exact lt_irrefl _ hlt
          · exact hanc_ux hstrict

/-- Exact specification of `computeRepsTreeM`: builds an array aligned 1-to-1 with `T'.sortedNodes`
whose `i`-th entry is a representative list `reps ⊆ P` of length `≤ 3^(D-1) + 2` achieving exact
`d_2` optimality across `T'.discRegion (T'.sortedNodes[i].pt)`, in
`O(|T'.nodes| * 3^(D-1) * (|baseTables| + log N))` ticks. -/
theorem computeRepsTreeM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} {T' : CompressedQuadtree D}
    {refHArr : Array (Option (DiscPoint D) × Option (DiscPoint D))}
    (hb : BaseTablesSpec P M N baseTables) (href : RefinedTreeSpec P M baseTables T')
    (hsz : refHArr.size = T'.sortedNodes.size)
    (hhi : ∀ i (hi : i < T'.sortedNodes.size) (hi' : i < refHArr.size),
      IsHighestIn P (fun p => DiscPoint.IsAncestor (T'.sortedNodes[i]'hi).pt p)
        (refHArr[i]'hi').2) :
    let arr := (computeRepsTreeM baseTables T' refHArr).ret
    arr.size = T'.sortedNodes.size ∧
    (computeRepsTreeM baseTables T' refHArr).time ≤
      (2 * T'.nodes.card + 2) *
        (2 * 3 ^ (D - 1) * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 2) +
          baseTables.length + Nat.clog 2 (N + 1) + 4) ∧
    ∀ i (hi : i < T'.sortedNodes.size) (hi' : i < arr.size),
      let reps := arr[i]'hi'
      reps.length ≤ 3 ^ (D - 1) + 2 ∧
      (∀ r ∈ reps, r ∈ P) ∧
      (P.Nonempty → reps ≠ []) ∧
      (∀ q ∈ T'.discRegion (T'.sortedNodes[i]'hi).pt, ∀ p ∈ P, ∃ r ∈ reps, d2 q r ≤ d2 q p) := by
  unfold computeRepsTreeM
  set K := 3 ^ (D - 1)
  set B := baseTables.length
  set L := Nat.clog 2 (N + 1)
  set S := 2 * K * (B + 3 * L + 2) + B + L + 4
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hroot_mem : (⟨T'.root⟩ : ZOrderKey D) ∈ T'.sortedNodes.toList :=
    (T'.sortedNodes_mem ⟨T'.root⟩).mpr T'.root_mem_nodes
  have hlen_zip : (T'.sortedNodes.toList.zip (refHArr.toList.map Prod.snd)).length =
      T'.sortedNodes.size := by
    rw [List.length_zip, List.length_map, Array.length_toList, Array.length_toList, hsz, min_self]
  have hmap_fst : (T'.sortedNodes.toList.zip (refHArr.toList.map Prod.snd)).map Prod.fst =
      T'.sortedNodes.toList := by
    apply List.map_fst_zip
    rw [List.length_map, Array.length_toList, Array.length_toList, hsz]
  have hzip_hi : ∀ z ∈ T'.sortedNodes.toList.zip (refHArr.toList.map Prod.snd),
      IsHighestIn P (fun p => DiscPoint.IsAncestor z.1.pt p) z.2 := by
    intro z hz
    rw [List.mem_iff_getElem] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    have hi1 : i < T'.sortedNodes.size := by omega
    have hi2 : i < refHArr.size := by omega
    simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList]
    exact hhi i hi1 hi2
  cases hzip : T'.sortedNodes.toList.zip (refHArr.toList.map Prod.snd) with
  | nil =>
    rw [hzip] at hmap_fst
    simp only [List.map_nil] at hmap_fst
    rw [← hmap_fst] at hroot_mem; simp at hroot_mem
  | cons rh rest =>
    rcases rh with ⟨r, hStrictR⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    rw [hzip] at hmap_fst hlen_zip hzip_hi
    have hlist : T'.sortedNodes.toList = r :: rest.map Prod.fst := hmap_fst.symm
    have hsort := T'.sortedNodes_strict
    rw [hlist] at hsort
    have hsort' := List.pairwise_cons.mp hsort
    have hr_eq : r = ⟨T'.root⟩ := by
      have hroot_le_r : (⟨T'.root⟩ : ZOrderKey D) ≤ r :=
        zOrder_le_of_isAncestorOrEq (T'.nodes_sub ((T'.sortedNodes_mem r).mp
          (by rw [hlist]; exact List.mem_cons_self ..)))
      rw [hlist] at hroot_mem
      rcases List.mem_cons.mp hroot_mem with heq | hmem
      · exact heq.symm
      · exact absurd (hsort'.1 ⟨T'.root⟩ hmem) (not_lt_of_ge hroot_le_r)
    have hr_pt : r.pt = T'.root := congrArg ZOrderKey.pt hr_eq
    have hr_lev : r.pt.level = M := hr_pt ▸ (refinedTreeSpec_iff.mp href).1
    have hrootSpec := rootExtCandsM_spec hb hr_lev
    set rootExtCands := (rootExtCandsM baseTables r.pt).ret
    set nExtR := (pickMinD2M r.pt rootExtCands).ret
    have hnExtR : IsExtNearest P r.pt nExtR :=
      isExtNearest_of_pickMinD2M hrootSpec.2.2.1 hrootSpec.2.2.2
    let nbrsR := r.pt.horizNeighborFinset.toList
    have hnbrsR_len : nbrsR.length = K - 1 := by
      dsimp only [nbrsR, K]; rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]
    have hcSpecR := compCandsForListM_spec hb (r.pt :: nbrsR)
    set cCandsR := (compCandsForListM baseTables (r.pt :: nbrsR)).ret
    have hcCandsR_len : cCandsR.length ≤ K := by
      have := hcSpecR.1; simp only [List.length_cons] at this; omega
    have hcCandsR_cov : ∀ w ∈ insert r.pt r.pt.horizNeighborFinset,
        ∀ e ∈ baseTables, ∀ ν, w ∈ e.1.discRegion ν → e.1.IsCompressed ν →
        ∃ h ∈ cCandsR, h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
          ∀ y ∈ P, DiscPoint.IsAncestor ν y → y.level ≤ h.level := by
      intro w hw e he ν hw_reg hco
      have hw_mem : w ∈ r.pt :: nbrsR := by
        rcases Finset.mem_insert.mp hw with rfl | hnbr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr hnbr)
      exact hcSpecR.2.2.2 w hw_mem e he ν hw_reg hco
    have hrest_nodes : ∀ z ∈ rest, z.1.pt ∈ T'.nodes := fun z hz =>
      (T'.sortedNodes_mem z.1).mp
        (by rw [hlist]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hz))
    have hrest_anc : ∀ z ∈ rest, DiscPoint.IsAncestor r.pt z.1.pt := by
      intro z hz
      have hanc := T'.nodes_sub (hrest_nodes z hz)
      rw [hr_pt]
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc with heq | hst
      · exfalso
        have hz_eq : z.1 = r := by
          cases hz1 : z.1; cases hr1 : r; simp only [ZOrderKey.mk.injEq]
          rw [hz1] at heq; rw [hr1] at hr_pt
          exact heq.symm.trans hr_pt.symm
        have hlt := hsort'.1 z.1 (List.mem_map_of_mem hz)
        rw [hz_eq] at hlt; exact lt_irrefl _ hlt
      · exact hst
    have hno_betR : ∀ z ∈ rest, DiscPoint.IsAncestor r.pt z.1.pt →
        ∀ μ ∈ T'.nodes, DiscPoint.IsAncestor r.pt μ → DiscPoint.IsAncestor μ z.1.pt →
        ⟨μ⟩ ∈ rest.map Prod.fst := by
      intro _ _ _ μ hμ hrμ _
      have hm := (T'.sortedNodes_mem ⟨μ⟩).mpr hμ
      rw [hlist] at hm
      exact (List.mem_cons.mp hm).resolve_left (fun h => hrμ.ne (congrArg ZOrderKey.pt h).symm)
    have haux := computeRepsAuxM_spec hb href rest.length r.pt nExtR cCandsR rest
      (le_refl _) (hr_pt ▸ T'.root_mem_nodes) hnExtR hcCandsR_len hcSpecR.2.2.1 hcCandsR_cov
      hsort'.2 (fun z hz => hsort'.1 z.1 (List.mem_map_of_mem hz)) hrest_nodes
      (fun z hz => hzip_hi z (List.mem_cons_of_mem _ hz)) hno_betR
    dsimp only at haux
    obtain ⟨pref, hrest_eq, hout_len, htm_aux, _, hrem_not, hout⟩ := haux
    set subOut := (computeRepsAuxM baseTables rest.length r.pt nExtR cCandsR rest).ret.1
    set rem := (computeRepsAuxM baseTables rest.length r.pt nExtR cCandsR rest).ret.2
    have hrem_nil : rem = [] := by
      cases hrm : rem with
      | nil => rfl
      | cons z zs =>
        exfalso
        have hz_mem : z ∈ rest := by rw [hrest_eq, hrm]; exact List.mem_append_right _ (by simp)
        exact hrem_not z (by rw [hrm]; exact List.mem_cons_self ..) (hrest_anc z hz_mem)
    have hpref_eq : pref = rest := by
      rw [hrem_nil, List.append_nil] at hrest_eq; exact hrest_eq.symm
    have hsz_eq : T'.sortedNodes.size = rest.length + 1 := by
      simp only [List.length_cons] at hlen_zip; omega
    have hcard_eq : T'.nodes.card = rest.length + 1 := by rw [← T'.sortedNodes_size, hsz_eq]
    have harr_size : ((nExtR.toList ++ hStrictR.toList ++ cCandsR) :: subOut).toArray.size =
        T'.sortedNodes.size := by
      simp only [List.size_toArray, List.length_cons, hsz_eq, hout_len, hpref_eq]
    have htm_root : (rootExtCandsM baseTables r.pt).time +
        ((pickMinD2M r.pt rootExtCands).time +
        ((compCandsForListM baseTables (r.pt :: nbrsR)).time +
        ((computeRepsAuxM baseTables rest.length r.pt nExtR cCandsR rest).time + 0))) ≤
        (2 * T'.nodes.card + 2) * S := by
      have h1 := hrootSpec.2.1
      have h2 : (pickMinD2M r.pt rootExtCands).time ≤ B + 1 := by
        rw [pickMinD2M_time]; exact hrootSpec.1
      have h3 : (compCandsForListM baseTables (r.pt :: nbrsR)).time ≤ K * (B + 3 * L + 1) := by
        have h3a := hcSpecR.2.1; simp only [List.length_cons] at h3a
        have h3b : nbrsR.length + 1 = K := by omega
        rwa [h3b] at h3a
      have h4 : (2 * B + L) + (B + 1) + K * (B + 3 * L + 1) ≤ 3 * S := by
        dsimp only [S]
        have hKB : B ≤ K * B := Nat.le_mul_of_pos_left B (by omega)
        linarith
      change (computeRepsAuxM baseTables rest.length r.pt nExtR cCandsR rest).time ≤
        (2 * pref.length + 1) * S at htm_aux
      rw [hpref_eq] at htm_aux
      rw [hcard_eq]
      have hmul : (2 * (rest.length + 1) + 2) * S = (2 * rest.length + 1) * S + 3 * S := by ring
      omega
    refine ⟨harr_size, htm_root, ?_⟩
    intro i hi hi'
    have hget_sn : T'.sortedNodes[i]'hi =
        (r :: rest.map Prod.fst)[i]'(by rw [← hlist]; exact hi) := by
      simp [← hlist]
    rw [hget_sn]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_toArray]
      change (nExtR.toList ++ hStrictR.toList ++ cCandsR).length ≤ 3 ^ (D - 1) + 2 ∧
        (∀ y ∈ nExtR.toList ++ hStrictR.toList ++ cCandsR, y ∈ P) ∧
        (P.Nonempty → nExtR.toList ++ hStrictR.toList ++ cCandsR ≠ []) ∧
        (∀ q ∈ T'.discRegion r.pt, ∀ p ∈ P,
          ∃ y ∈ nExtR.toList ++ hStrictR.toList ++ cCandsR, d2 q y ≤ d2 q p)
      have hStrictR_hi := hzip_hi (r, hStrictR) (List.mem_cons_self ..)
      have hn_len : nExtR.toList.length ≤ 1 := by cases nExtR <;> simp
      have hs_len : hStrictR.toList.length ≤ 1 := by cases hStrictR <;> simp
      refine ⟨by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
      · intro y hy
        simp only [List.mem_append] at hy
        rcases hy with (h1 | h2) | h3
        · cases hn : nExtR with
          | none => rw [hn] at h1; simp at h1
          | some z =>
            rw [hn] at h1 hnExtR
            simp only [Option.toList_some, List.mem_singleton] at h1
            subst h1
            exact (isExtNearest_some_iff.mp hnExtR).1
        · cases hs : hStrictR with
          | none => rw [hs] at h2; simp at h2
          | some z =>
            rw [hs] at h2 hStrictR_hi
            simp only [Option.toList_some, List.mem_singleton] at h2
            subst h2
            exact (isHighestIn_some_iff.mp hStrictR_hi).1
        · exact hcSpecR.2.2.1 y h3
      · rintro ⟨p₀, hp₀⟩ hemp
        by_cases hanc : DiscPoint.IsAncestor r.pt p₀
        · cases hs : hStrictR with
          | none =>
            rw [hs] at hStrictR_hi
            exact absurd hanc ((isHighestIn_none_iff.mp hStrictR_hi) p₀ hp₀)
          | some y => simp [hs] at hemp
        · cases hn : nExtR with
          | none =>
            rw [hn] at hnExtR; exact absurd ((isExtNearest_none_iff.mp hnExtR) p₀ hp₀) hanc
          | some y => simp [hn] at hemp
      · intro q hq_reg p hp
        by_cases hrp : DiscPoint.IsAncestor r.pt p
        · cases hs : hStrictR with
          | none =>
            rw [hs] at hStrictR_hi
            exact absurd hrp ((isHighestIn_none_iff.mp hStrictR_hi) p hp)
          | some h =>
            rw [hs] at hStrictR_hi
            obtain ⟨hhP, hrh, hmax⟩ := isHighestIn_some_iff.mp hStrictR_hi
            exact ⟨h, by simp,
              d2_le_of_strictDesc_highest hb href hq_reg hp hrp hhP hrh (hmax p hp hrp)⟩
        · obtain ⟨y, hy_mem, hy_le, -⟩ :=
            d2_le_of_not_strictDesc hb href hq_reg hp hrp hnExtR hcCandsR_cov
          refine ⟨y, ?_, hy_le⟩
          simp only [List.mem_append] at hy_mem ⊢
          rcases hy_mem with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h2
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_toArray, List.getElem_map]
      have hj_r : j < rest.length := by rw [hsz_eq] at hi; omega
      have hj : j < pref.length := by rw [hpref_eq]; exact hj_r
      have h1 := hout j hj (by omega)
      have hpref_j : pref[j]'hj = rest[j]'hj_r := by subst hpref_eq; rfl
      simpa [hpref_j] using h1

end Papers.arxiv_2402_14604
