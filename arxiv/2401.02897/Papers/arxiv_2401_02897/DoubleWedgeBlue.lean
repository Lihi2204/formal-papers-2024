module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeBlueGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bowtie Double-Wedge Classification with Blue Outliers (Section 7.2, Theorem 7.3)

This module proves **Theorem 7.3 (`thm_bowtie_blue_outliers`, `main.tex:982-984`)** of *Robust
Bichromatic Classification using Two Lines* (`arXiv:2401.02897`): given two point sets `B, R ⊂ ℝ²`
of size at most `n` in general position, `bowtieBlueOutliersM B R` constructs a bowtie double wedge
containing no red points (`kR = 0`) and minimizing the number of blue outliers `kB` in
`O(n² log n)` time.

## Main definitions

- `solveFaceBlueM`: per-face `O((|P| + |B*_P|) log |B*_P|)` maximum-ply solver.
- `bowtieOfDualPairSafeBlue`, `loopFacesBlueM`, `bowtieBlueOutliersM`: full `O(n² log n)` bowtie
  blue-outlier algorithm across all faces of `A(R*)`.

## Main results

- `thm_bowtie_blue_outliers`: **Theorem 7.3 (`main.tex:982-984`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-- Solves a single face `f` of `arrR` in `O((|P| + |B*_P|) log |B*_P|)` time, returning
`((p₁, p₂), ply)` with `p₁.1 ≠ p₂.1`, `p₁, p₂ ∈ closedBox ∩ InClosedCell`, and at least `ply`
distinct blue lines strictly crossed by `p₁ -- p₂`. -/
noncomputable def solveFaceBlueM (arrR arrRB : Arrangement) (rLen : ℕ)
    (BstarArr : Array (ℝ × ℝ)) (f : ℕ) :
    TimeM ℕ (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) := do
  let es := (arrR.faces.getD f ⟨[]⟩).edges
  let raw ← collectFaceCrossingsM arrR arrRB rLen 0 es []
  let sorted ← sortByKeyM (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw
  let paired ← pairSortedCrossingsM sorted
  match paired with
  | [] =>
    let pair ← findNonVertEdgeM arrR es
    pure (pair, 0)
  | _ :: _ =>
    let regions ← buildBlueRegionsM (es.length : ℝ) paired
    let sw ← orthoPly2DSweepM regions
    let esArr ← listToArrayBlueM es
    let p₁ := facePointArr arrR esArr sw.maxPoint.1
    let p₂ := facePointArr arrR esArr sw.maxPoint.2
    if decProp (p₁.1 ≠ p₂.1) then
      pure ((p₁, p₂), sw.maxPly)
    else
      let v ← findDiffXVertexM arrR p₁.1 es
      let eps ← computeNudgeEpsM BstarArr p₁ v paired (1 / 2)
      pure ((segLerp p₁ v eps, p₂), sw.maxPly)

private lemma orthoPly_eq_filter_length (regions : List OrthoRegion) (p : ℝ × ℝ) :
    orthoPly regions p = (regions.filter (fun O ↦ decProp (O.mem p))).length := by
  induction regions with
  | nil => simp [orthoPly_nil]
  | cons O rest ih =>
    rw [orthoPly_cons, List.filter_cons, ih]
    cases decProp (O.mem p) <;> simp [Nat.add_comm]

/-- Helper: exact specification of `solveFaceBlueM` on a single face `f < arrR.faces.size`. -/
private lemma solveFaceBlueM_spec {Rstar Bstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrR arrRB : Arrangement} {σR : ℕ → (Fin Rstar.length → Bool)}
    (hinvR : ArrInvWith Rstar box arrR σR) (hbox : box.Valid (Rstar ++ Bstar))
    (hm : MultiRefines Rstar Bstar arrR arrRB) {f : ℕ} (hf : f < arrR.faces.size)
    (C4 : ℕ) (hC4 : ∀ (m : ℕ) (regs : List OrthoRegion), regs.length ≤ m →
      (∀ O ∈ regs, O.rects.length ≤ 4) →
      (orthoPly2DSweepM regs).time ≤ C4 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 1)) :
    let es := arrR.faces[f].edges
    let tw := (es.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum
    let res := solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray f
    let p₁ := res.ret.1.1
    let p₂ := res.ret.1.2
    let ply := res.ret.2
    p₁.1 ≠ p₂.1 ∧
    closedBox box p₁ ∧ InClosedCell Rstar (σR f) p₁ ∧
    closedBox box p₂ ∧ InClosedCell Rstar (σR f) p₂ ∧
    ply ≤ ((List.range Bstar.length).filter (fun i ↦
      decProp (lineSign (Bstar.getD i (0, 0)) p₁ *
        lineSign (Bstar.getD i (0, 0)) p₂ < 0))).length ∧
    (∀ x y : ℝ, (0 : ℝ) < x → x < (es.length : ℝ) → (0 : ℝ) < y → y < (es.length : ℝ) →
      ((List.range Bstar.length).filter (fun i ↦
        decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es x) *
          lineSign (Bstar.getD i (0, 0)) (facePoint arrR es y) < 0))).length ≤ ply) ∧
    res.time ≤ (C4 + 35) * (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) := by
  dsimp only
  have hboxR : box.Valid Rstar := BoundingBox.Valid.of_append_left hbox
  set es := arrR.faces[f].edges
  have hgetF : (arrR.faces.getD f ⟨[]⟩).edges = es := by
    unfold Array.getD; simp [hf, es]
  have hne_es : es ≠ [] := hinvR.face_edges_ne f hf
  have hcyc : CyclicEdges arrR es := hinvR.face_cyc f hf
  have hgeom : ∀ e ∈ es, EdgeGeom Rstar box (σR f) (getEdge arrR e) := fun e he ↦ by
    have hlt := hinvR.face_edges_lt f hf e he
    have hown := hinvR.face_edges_owner f hf e he
    rw [getEdge_eq arrR hlt] at hown ⊢; rw [← hown]; exact hinvR.edge_geom e hlt
  have hex_nv := exists_nonVert_edge_of_face hinvR hboxR hf
  -- Walk crossings spec on every edge of `es`.
  have hedge_walk : ∀ (k : ℕ) (hk : k < es.length),
      let e := es[k]
      let cs := (walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret
      (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time = cs.length + 1 ∧
      (∀ (idx : ℕ) (hidx : idx < cs.length),
        ∃ j : Fin Bstar.length, cs[idx].1 = Rstar.length + j.1 ∧
          lineSign Bstar[j] cs[idx].2 = 0) ∧
      (∃ ts : List ℝ, ∃ hlen : ts.length = cs.length + 2, ts[0]'(by omega) = 0 ∧
        ts[cs.length + 1]'(by omega) = 1 ∧ ts.Pairwise (· < ·) ∧
        ∀ (idx : ℕ) (hidx : idx < cs.length),
          cs[idx].2 = segLerp (getEdge arrR e).pStart (getEdge arrR e).pEnd
            (ts[idx + 1]'(by omega))) ∧
      (cs.map Prod.fst).Nodup ∧
      (∀ j : Fin Bstar.length,
        lineSign Bstar[j] (getEdge arrR e).pStart ≠ 0 ∧
        lineSign Bstar[j] (getEdge arrR e).pEnd ≠ 0 ∧
        ((∃ q, (Rstar.length + j.1, q) ∈ cs) ↔
          ((0 : ℝ) < lineSign Bstar[j] (getEdge arrR e).pStart ∧
            lineSign Bstar[j] (getEdge arrR e).pEnd < 0) ∨
          (lineSign Bstar[j] (getEdge arrR e).pStart < 0 ∧
            (0 : ℝ) < lineSign Bstar[j] (getEdge arrR e).pEnd))) := fun k hk ↦
    walkSubChainM_spec hm (hinvR.face_edges_lt f hf _ (List.getElem_mem hk))
  -- Exact per-edge crossing characterizations for every `bIdx < Bstar.length`.
  set raw := (collectFaceCrossingsM arrR arrRB Rstar.length 0 es []).ret
  obtain ⟨hcol_t, hcol_p⟩ := collectFaceCrossingsM_spec arrR arrRB Rstar.length 0 es []
  simp only [List.append_nil] at hcol_p
  set sorted := (sortByKeyM (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw).ret
  have hsort_p : sorted.Perm raw := sortByKeyM_perm _ raw
  have hsort_pw : sorted.Pairwise (fun x y ↦ x.1 ≤ y.1) := by
    have hpw := sortByKeyM_sorted (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw
    exact hpw.imp (fun {x y} h ↦ by exact_mod_cast h)
  -- Helper: each edge `k` contributes either 0 or 1 entry `(bIdx, k + u)` to `raw`.
  have hedge_flt : ∀ (k : ℕ) (hk : k < es.length) (b : ℕ),
      let e := es[k]
      let he := getEdge arrR e
      let mapped := (walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.map
        (fun x ↦ (x.1 - Rstar.length, (k : ℝ) + segParam he.pStart he.pEnd x.2))
      (b ≥ Bstar.length → mapped.filter (fun z ↦ z.1 == b) = []) ∧
      (∀ (hb : b < Bstar.length),
        (lineSign Bstar[b] he.pStart * lineSign Bstar[b] he.pEnd < 0 →
          ∃ u : ℝ, (0 : ℝ) < u ∧ u < 1 ∧
            lineSign Bstar[b] (segLerp he.pStart he.pEnd u) = 0 ∧
            mapped.filter (fun z ↦ z.1 == b) = [(b, (k : ℝ) + u)]) ∧
        (¬ lineSign Bstar[b] he.pStart * lineSign Bstar[b] he.pEnd < 0 →
          mapped.filter (fun z ↦ z.1 == b) = [])) := by
    intro k hk b
    set e := es[k]
    set he := getEdge arrR e
    set cs := (walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret
    obtain ⟨_, hw_idx, ⟨ts, hts_len, hts0, hts1, hts_pw, hts_pt⟩, hw_nd, hw_cross⟩ :=
      hedge_walk k hk
    change ts.length = cs.length + 2 at hts_len
    have hne_end : he.pStart ≠ he.pEnd := edgeGeom_endpoints_ne (hgeom e (List.getElem_mem hk))
    have hts_lt : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i] < ts[j] :=
      fun i j hi hj hij ↦ (List.pairwise_iff_getElem.mp hts_pw) i j hi hj hij
    refine ⟨fun hge ↦ ?_, fun hb ↦ ⟨fun hcr ↦ ?_, fun hnc ↦ ?_⟩⟩
    · rw [List.filter_eq_nil_iff]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, _⟩ := hw_idx idx hidx
      rw [hget] at hj; simp; omega
    · obtain ⟨q, hq_mem⟩ := (hw_cross ⟨b, hb⟩).2.2.mpr (mul_neg_iff.mp hcr)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq_mem
      change idx < cs.length at hidx
      have hts_u := hts_pt idx hidx
      rw [hget] at hts_u
      set u := ts[idx + 1]'(by omega)
      have hts_u' : q = segLerp he.pStart he.pEnd u := hts_u
      have hu0 : (0 : ℝ) < u := by
        rw [← hts0]; exact hts_lt 0 (idx + 1) (by omega) (by omega) (by omega)
      have hu1 : u < 1 := by
        rw [← hts1]; exact hts_lt (idx + 1) (cs.length + 1) (by omega) (by omega) (by omega)
      have hroot : lineSign Bstar[b] (segLerp he.pStart he.pEnd u) = 0 := by
        obtain ⟨j', hj', hls⟩ := hw_idx idx hidx
        rw [hget] at hj' hls
        have hjb : j' = ⟨b, hb⟩ := Fin.ext (show j'.1 = b by dsimp only at hj'; omega)
        subst hjb; rw [← hts_u']; exact hls
      refine ⟨u, hu0, hu1, hroot, ?_⟩
      have hsp : segParam he.pStart he.pEnd q = u := by
        rw [hts_u']; exact segParam_segLerp hne_end u
      have hnd_cs : (cs.filter (fun x ↦ (x.1 - Rstar.length) == b)).Nodup :=
        (List.Nodup.of_map Prod.fst hw_nd).filter _
      have huniq : cs.filter (fun x ↦ (x.1 - Rstar.length) == b) = [(Rstar.length + b, q)] := by
        have hperm : (cs.filter (fun x ↦ (x.1 - Rstar.length) == b)).Perm [(Rstar.length +
          b, q)] := by
          rw [List.perm_ext_iff_of_nodup hnd_cs (List.nodup_singleton _)]
          intro x; simp only [List.mem_filter, List.mem_singleton, beq_iff_eq]
          constructor
          · rintro ⟨hx_m, hsub⟩
            obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hx_m
            obtain ⟨j1, hj1, _⟩ := hw_idx i1 hi1
            have hsame : (cs.map Prod.fst)[i1]'(by rw [List.length_map]; exact hi1) =
                (cs.map Prod.fst)[idx]'(by rw [List.length_map]; exact hidx) := by
              simp only [List.getElem_map, hget1]
              have hidx1 : cs[idx].1 = Rstar.length + b := congrArg Prod.fst hget
              rw [hget1] at hj1; omega
            have hi_eq := (List.Nodup.getElem_inj_iff hw_nd).mp hsame
            subst hi_eq; rw [← hget1, hget]
          · rintro rfl; exact ⟨hq_mem, by omega⟩
        exact List.perm_singleton.mp hperm
      rw [List.filter_map]
      have hf_eq : (cs.filter ((fun z : ℕ × ℝ ↦ z.1 == b) ∘
          fun x ↦ (x.1 - Rstar.length, (k : ℝ) + segParam he.pStart he.pEnd x.2))) =
          [(Rstar.length + b, q)] := huniq
      rw [hf_eq, List.map_cons, List.map_nil, hsp]; simp only [Nat.add_sub_cancel_left]
    · rw [List.filter_eq_nil_iff]
      intro z hz hmatch
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, _⟩ := hw_idx idx hidx
      have hsub : x.1 - Rstar.length = b := by simpa using hmatch
      rw [hget] at hj
      have hjb : j = ⟨b, hb⟩ := Fin.ext (show j.1 = b by omega)
      subst hjb
      rcases (hw_cross ⟨b, hb⟩).2.2.mp ⟨x.2, by rwa [← hj]⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnc (mul_neg_of_pos_of_neg h1 h2)
      · exact hnc (mul_neg_of_neg_of_pos h1 h2)
  -- Characterize `sorted.filter (fun z ↦ z.1 == b)` for every `b : ℕ`.
  have hsorted_flt : ∀ b : ℕ,
      (b ≥ Bstar.length → (sorted.filter (fun z ↦ z.1 == b)).length = 0) ∧
      (∀ (hb : b < Bstar.length),
        (sorted.filter (fun z ↦ z.1 == b)).length = 0 ∧
        (∀ e ∈ es, (0 : ℝ) < lineSign Bstar[b] (getEdge arrR e).pStart *
          lineSign Bstar[b] (getEdge arrR e).pEnd) ∨
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ < es.length) (hk₂ : k₂ < es.length), k₁ < k₂ ∧
          ∃ (u₁ u₂ : ℝ), (0 : ℝ) < u₁ ∧ u₁ < 1 ∧ (0 : ℝ) < u₂ ∧ u₂ < 1 ∧
            lineSign Bstar[b] (segLerp (getEdge arrR es[k₁]).pStart (getEdge arrR es[k₁]).pEnd u₁) =
              0 ∧
            lineSign Bstar[b] (segLerp (getEdge arrR es[k₂]).pStart (getEdge arrR es[k₂]).pEnd u₂) =
              0 ∧
            lineSign Bstar[b] (getEdge arrR es[k₁]).pStart * lineSign Bstar[b]
              (getEdge arrR es[k₁]).pEnd < 0 ∧
            lineSign Bstar[b] (getEdge arrR es[k₂]).pStart * lineSign Bstar[b]
              (getEdge arrR es[k₂]).pEnd < 0 ∧
            (∀ (k : ℕ) (hk : k < es.length), k ≠ k₁ → k ≠ k₂ →
              (0 : ℝ) < lineSign Bstar[b] (getEdge arrR es[k]).pStart *
                lineSign Bstar[b] (getEdge arrR es[k]).pEnd) ∧
            (sorted.filter (fun z ↦ z.1 == b)).Perm
              [(b, (k₁ : ℝ) + u₁), (b, (k₂ : ℝ) + u₂)]) := by
    intro b
    have hperm_b : (sorted.filter (fun z ↦ z.1 == b)).Perm
        (((List.range es.length).flatMap (fun i ↦
          let e := es.getD i 0
          let he := getEdge arrR e
          ((walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.map
            (fun x ↦ (x.1 - Rstar.length, ((0 + i : ℕ) : ℝ) +
              segParam he.pStart he.pEnd x.2))).filter
            (fun z ↦ z.1 == b)))) := by
      rw [← List.filter_flatMap]
      exact (hsort_p.trans hcol_p).filter _
    refine ⟨fun hge ↦ ?_, fun hb ↦ ?_⟩
    · rw [hperm_b.length_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
      intro i hi
      have hik : i < es.length := List.mem_range.mp hi
      simp only [list_getD_eq es i 0 hik, Nat.zero_add]
      exact (hedge_flt i hik b).1 hge
    · have hav : ∀ e ∈ es, lineSign Bstar[b] (getEdge arrR e).pStart ≠ 0 ∧
          lineSign Bstar[b] (getEdge arrR e).pEnd ≠ 0 := fun e he ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hw := (hedge_walk i hi).2.2.2.2 ⟨b, hb⟩
        exact ⟨hw.1, hw.2.1⟩
      have h02 := face_crossings_zero_or_two hinvR hboxR hf Bstar[b] hav
      dsimp only at h02
      set crossK := (List.range es.length).filter (fun i ↦
        decProp (lineSign Bstar[b] (getEdge arrR (es.getD i 0)).pStart *
          lineSign Bstar[b] (getEdge arrR (es.getD i 0)).pEnd < 0))
      have hcross_len : crossK.length = (es.filter (fun e ↦
          decProp (lineSign Bstar[b] (getEdge arrR e).pStart *
            lineSign Bstar[b] (getEdge arrR e).pEnd < 0))).length := by
        have hes_eq : es = (List.range es.length).map (fun i ↦ es.getD i 0) :=
          List.ext_getElem (by simp) (fun i hi _ ↦ by
            simp only [List.getElem_map, List.getElem_range]; exact (list_getD_eq es i 0 hi).symm)
        conv_rhs => rw [hes_eq, List.filter_map, List.length_map]
        rfl
      rw [← hcross_len] at h02
      rcases h02 with hc0 | hc2
      · left
        have hno_cr : ∀ (i : ℕ) (hi : i < es.length),
            ¬ lineSign Bstar[b] (getEdge arrR es[i]).pStart *
              lineSign Bstar[b] (getEdge arrR es[i]).pEnd < 0 := fun i hi hcr ↦ by
          have hm : i ∈ crossK := by
            rw [List.mem_filter, List.mem_range, list_getD_eq es i 0 hi, decProp_eq_true]
            exact ⟨hi, hcr⟩
          have := List.length_pos_of_mem hm; omega
        refine ⟨?_, fun e he ↦ ?_⟩
        · rw [hperm_b.length_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
          intro i hi
          have hik : i < es.length := List.mem_range.mp hi
          simp only [list_getD_eq es i 0 hik, Nat.zero_add]
          exact ((hedge_flt i hik b).2 hb).2 (hno_cr i hik)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have hnz := mul_ne_zero (hav _ he).1 (hav _ he).2
          exact lt_of_le_of_ne (not_lt.mp (hno_cr i hi)) hnz.symm
      · right
        have hcross_pw : crossK.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        cases hck_eq : crossK with
        | nil => rw [hck_eq] at hc2; simp at hc2
        | cons k₁ rest1 =>
          cases rest1 with
          | nil => rw [hck_eq] at hc2; simp at hc2
          | cons k₂ rest2 =>
            cases rest2 with
            | cons _ _ => rw [hck_eq] at hc2; simp at hc2
            | nil =>
              rw [hck_eq] at hcross_pw
              have hkk : k₁ < k₂ := by simpa using hcross_pw
              have hk1_mem : k₁ ∈ crossK := by rw [hck_eq]; simp
              have hk2_mem : k₂ ∈ crossK := by rw [hck_eq]; simp
              rw [List.mem_filter, List.mem_range] at hk1_mem hk2_mem
              have hk₁ : k₁ < es.length := hk1_mem.1
              have hk₂ : k₂ < es.length := hk2_mem.1
              have hcr₁ : lineSign Bstar[b] (getEdge arrR es[k₁]).pStart *
                  lineSign Bstar[b] (getEdge arrR es[k₁]).pEnd < 0 := by
                have := hk1_mem.2; rw [list_getD_eq es k₁ 0 hk₁,
                  decProp_eq_true] at this; exact this
              have hcr₂ : lineSign Bstar[b] (getEdge arrR es[k₂]).pStart *
                  lineSign Bstar[b] (getEdge arrR es[k₂]).pEnd < 0 := by
                have := hk2_mem.2; rw [list_getD_eq es k₂ 0 hk₂,
                  decProp_eq_true] at this; exact this
              have hoth : ∀ (k : ℕ) (hk : k < es.length), k ≠ k₁ → k ≠ k₂ →
                  (0 : ℝ) < lineSign Bstar[b] (getEdge arrR es[k]).pStart *
                    lineSign Bstar[b] (getEdge arrR es[k]).pEnd := fun k hk h1 h2 ↦ by
                have hnot : k ∉ crossK := by rw [hck_eq]; simp [h1, h2]
                have hnc : ¬ lineSign Bstar[b] (getEdge arrR es[k]).pStart *
                    lineSign Bstar[b] (getEdge arrR es[k]).pEnd < 0 := fun hcr ↦ hnot (by
                  rw [List.mem_filter, List.mem_range, list_getD_eq es k 0 hk, decProp_eq_true]
                  exact ⟨hk, hcr⟩)
                have hnz := mul_ne_zero (hav _ (List.getElem_mem hk)).1
                  (hav _ (List.getElem_mem hk)).2
                exact lt_of_le_of_ne (not_lt.mp hnc) hnz.symm
              obtain ⟨u₁, hu₁0, hu₁1, hr₁, hflt₁⟩ := ((hedge_flt k₁ hk₁ b).2 hb).1 hcr₁
              obtain ⟨u₂, hu₂0, hu₂1, hr₂, hflt₂⟩ := ((hedge_flt k₂ hk₂ b).2 hb).1 hcr₂
              refine ⟨k₁, k₂, hk₁, hk₂, hkk, u₁, u₂, hu₁0, hu₁1, hu₂0, hu₂1, hr₁, hr₂, hcr₁, hcr₂,
                hoth, ?_⟩
              -- Compute the flatMap over `List.range es.length`: only `k₁` and `k₂` are nonempty.
              set g : ℕ → List (ℕ × ℝ) := fun i ↦
                let e := es.getD i 0
                let he := getEdge arrR e
                ((walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.map
                  (fun x ↦ (x.1 - Rstar.length, ((0 + i : ℕ) : ℝ) +
                    segParam he.pStart he.pEnd x.2))).filter (fun z ↦ z.1 == b)
              have hg_eq : ∀ i ∈ List.range es.length,
                  g i = if i = k₁ then [(b, (k₁ : ℝ) + u₁)]
                        else if i = k₂ then [(b, (k₂ : ℝ) + u₂)] else [] := fun i hi ↦ by
                have hik : i < es.length := List.mem_range.mp hi
                dsimp only [g]; simp only [list_getD_eq es i 0 hik, Nat.zero_add]
                split_ifs with h1 h2
                · subst h1; exact hflt₁
                · subst h2; exact hflt₂
                · exact ((hedge_flt i hik b).2 hb).2 (by linarith [hoth i hik h1 h2])
              have hfm_perm : ((List.range es.length).flatMap g).Perm
                  [(b, (k₁ : ℝ) + u₁), (b, (k₂ : ℝ) + u₂)] := by
                have hfm_eq : (List.range es.length).flatMap g =
                    (List.range es.length).flatMap (fun i ↦
                      if i = k₁ then [(b, (k₁ : ℝ) + u₁)]
                      else if i = k₂ then [(b, (k₂ : ℝ) + u₂)] else []) :=
                  List.flatMap_congr hg_eq
                rw [hfm_eq]
                have hsplit_r : (List.range es.length).Perm
                    (k₁ :: k₂ :: ((List.range es.length).filter (fun i ↦ i != k₁ && i != k₂))) := by
                  have hnd_r : (k₁ :: k₂ :: ((List.range es.length).filter
                      (fun i ↦ i != k₁ && i != k₂))).Nodup := by
                    simp only [List.nodup_cons, List.mem_cons, List.mem_filter, List.mem_range,
                      Bool.and_eq_true, bne_iff_ne, not_or]
                    refine ⟨⟨by omega, fun h ↦ h.2.1 rfl⟩, fun h ↦ h.2.2 rfl,
                      List.nodup_range.filter _⟩
                  rw [List.perm_ext_iff_of_nodup List.nodup_range hnd_r]
                  intro i
                  simp only [List.mem_range, List.mem_cons, List.mem_filter, Bool.and_eq_true,
                    bne_iff_ne]
                  constructor
                  · intro hi
                    by_cases h1 : i = k₁
                    · exact Or.inl h1
                    · by_cases h2 : i = k₂
                      · exact Or.inr (Or.inl h2)
                      · exact Or.inr (Or.inr ⟨hi, h1, h2⟩)
                  · rintro (rfl | rfl | ⟨hi, _, _⟩) <;> omega
                have hp := hsplit_r.flatMap (fun i _ ↦ List.Perm.refl
                  (if i = k₁ then [(b, (k₁ : ℝ) + u₁)]
                  else if i = k₂ then [(b, (k₂ : ℝ) + u₂)] else []))
                have hnil_rest : (((List.range es.length).filter
                    (fun i ↦ i != k₁ && i != k₂)).flatMap (fun i ↦
                      if i = k₁ then [(b, (k₁ : ℝ) + u₁)]
                      else if i = k₂ then [(b, (k₂ : ℝ) + u₂)] else [])) = [] := by
                  rw [List.flatMap_eq_nil_iff]
                  intro i hi; rw [List.mem_filter] at hi
                  have hne1 : i ≠ k₁ := by simpa using (Bool.and_eq_true_iff.mp hi.2).1
                  have hne2 : i ≠ k₂ := by simpa using (Bool.and_eq_true_iff.mp hi.2).2
                  simp [hne1, hne2]
                simpa [List.flatMap_cons, show k₂ ≠ k₁ by omega, hnil_rest] using hp
              exact hperm_b.trans hfm_perm
  have hpair_cond : ∀ b : ℕ, (sorted.filter (fun x ↦ x.1 == b)).length = 0 ∨
      ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (sorted.filter (fun x ↦ x.1 == b)).Perm [(b, t₁), (b, t₂)] := by
    intro b
    by_cases hb : b < Bstar.length
    · rcases (hsorted_flt b).2 hb with ⟨h0, _⟩ |
          ⟨k₁, k₂, _, _, hkk, u₁, u₂, hu₁0, hu₁1, hu₂0, hu₂1, _, _, _, _, _, hp⟩
      · exact Or.inl h0
      · right
        have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hkk
        exact ⟨(k₁ : ℝ) + u₁, (k₂ : ℝ) + u₂, by linarith, hp⟩
    · exact Or.inl ((hsorted_flt b).1 (by omega))
  set paired := (pairSortedCrossingsM sorted).ret
  obtain ⟨hpr_t, hpr_len, hpr_nd, hpr_b⟩ := pairSortedCrossingsM_spec sorted hsort_pw hpair_cond
  -- Exact time helpers: `raw.length ≤ tw`, `es.length ≤ tw`, `paired.length ≤ tw`.
  set tw := (es.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum
  have hwalk_time_sum :
      (es.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time +
        ((walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.length + 1))).sum = 2 * tw := by
    have h1 : ∀ l : List ℕ, (∀ e ∈ l, e ∈ es) →
        (l.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time +
          ((walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.length + 1))).sum =
        2 * (l.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e rest ih =>
        intro hsub
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hsub e (by simp))
        have ht := (hedge_walk k hk).1
        simp only [List.map_cons, List.sum_cons,
          ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))]
        omega
    exact h1 es (fun _ h ↦ h)
  have hraw_len_le : raw.length ≤ tw := by
    rw [hcol_p.length_eq]
    have hfm : ∀ l : List ℕ, (∀ e ∈ l, e ∈ es) →
        ((List.range l.length).flatMap (fun i ↦
          let e := l.getD i 0
          let he := getEdge arrR e
          (walkSubChainM arrRB Rstar.length arrRB.edges.size e).ret.map
            (fun x ↦ (x.1 - Rstar.length, ((0 + i : ℕ) : ℝ) +
              segParam he.pStart he.pEnd x.2)))).length ≤
        (l.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum := by
      intro l hsub
      rw [List.length_flatMap]
      have hlen_l : l = (List.range l.length).map (fun i ↦ l.getD i 0) :=
        List.ext_getElem (by simp) (fun i hi _ ↦ by
          simp only [List.getElem_map, List.getElem_range]; exact (list_getD_eq l i 0 hi).symm)
      conv_rhs => rw [hlen_l, List.map_map]
      have hle_sum : ∀ (xs : List ℕ) (f1 f2 : ℕ → ℕ), (∀ x ∈ xs, f1 x ≤ f2 x) →
          (xs.map f1).sum ≤ (xs.map f2).sum := by
        intro xs f1 f2 h; induction xs with
        | nil => simp
        | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := h a (by simp)
          have h2 := iht (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
          omega
      refine hle_sum (List.range l.length) _ _ fun i hi ↦ ?_
      have hil : i < l.length := List.mem_range.mp hi
      simp only [List.length_map, Function.comp_apply, list_getD_eq l i 0 hil]
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hsub l[i] (List.getElem_mem hil))
      rw [← hget, (hedge_walk k hk).1]; omega
    exact hfm es (fun _ h ↦ h)
  have hes_le_tw : es.length ≤ tw := by
    have h1 : ∀ l : List ℕ, (∀ e ∈ l, e ∈ es) →
        l.length ≤
          (l.map (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e rest ih =>
        intro hsub
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hsub e (by simp))
        have ht := (hedge_walk k hk).1
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)); omega
    exact h1 es (fun _ h ↦ h)
  have hsorted_len : sorted.length = raw.length := hsort_p.length_eq
  have hpr_len' : paired.length * 2 = sorted.length := hpr_len
  have hpaired_le_tw : paired.length ≤ tw := by omega
  have hsort_t := sortByKeyM_time_le (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw
  have hclog_raw : Nat.clog 2 raw.length ≤ Nat.clog 2 (2 * tw + 1) :=
    Nat.clog_mono_right 2 (by omega)
  -- Unfold `solveFaceBlueM` and split on `paired = []` vs `paired = _ :: _`.
  unfold solveFaceBlueM
  simp only [hgetF, TimeM.ret_bind, TimeM.time_bind]
  cases hp_eq : paired with
  | nil =>
    rw [show (pairSortedCrossingsM sorted).ret = [] from hp_eq]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    obtain ⟨hnv_t, e, he_mem, hnv_ret, hnv_ne⟩ := findNonVertEdgeM_spec arrR es hex_nv
    rw [hnv_ret]
    have hg_e := hgeom e he_mem
    refine ⟨hnv_ne, hg_e.start_box, hg_e.start_cell, hg_e.end_box, hg_e.end_cell, Nat.zero_le _,
      fun x y hx0 hxL hy0 hyL ↦ ?_, ?_⟩
    · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i hi hcr
      have hi_lt : i < Bstar.length := List.mem_range.mp hi
      rw [list_getD_eq Bstar i (0, 0) hi_lt, decProp_eq_true] at hcr
      rcases (hsorted_flt i).2 hi_lt with ⟨_, hall⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, hp_i⟩
      · -- Every edge has same sign for `Bstar[i]`, so `facePoint` has same sign everywhere on `∂F`!
        have hp_same : ∀ t : ℝ, (0 : ℝ) < t → t < (es.length : ℝ) →
            (0 : ℝ) < lineSign Bstar[i]
              (getEdge arrR (es[0]'(List.length_pos_of_ne_nil hne_es))).pStart *
              lineSign Bstar[i] (facePoint arrR es t) := by
          intro t ht0 htL
          set k := ⌊t⌋₊
          have hk : k < es.length := floor_lt_of_lt_nat (le_of_lt ht0) htL
          have hk_le : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
          have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
          have hfp : facePoint arrR es t =
              segLerp (getEdge arrR es[k]).pStart (getEdge arrR es[k]).pEnd (t - (k : ℝ)) := by
            have ht_eq : t = (k : ℝ) + (t - (k : ℝ)) := by ring
            conv_lhs => rw [ht_eq]
            exact facePoint_eq_segLerp arrR hk (by linarith) (by linarith)
          rw [hfp]
          have hv : ∀ (m : ℕ) (hm : m < es.length),
              (0 : ℝ) < lineSign Bstar[i]
                (getEdge arrR (es[0]'(List.length_pos_of_ne_nil hne_es))).pStart *
                lineSign Bstar[i] (getEdge arrR es[m]).pStart := by
            intro m
            induction m with
            | zero =>
              intro _
              exact mul_self_pos.mpr
                ((hedge_walk 0 (List.length_pos_of_ne_nil hne_es)).2.2.2.2 ⟨i, hi_lt⟩).1
            | succ m' ihm =>
              intro hm
              have hconn : (getEdge arrR es[m']).pEnd = (getEdge arrR es[m' + 1]).pStart := by
                have hc := hcyc m' (by omega); simpa [Nat.mod_eq_of_lt hm] using hc
              rw [← hconn]
              exact sign_mul_trans_b (ihm (by omega)) (hall _ (List.getElem_mem (by omega)))
          have ha_nz := ((hedge_walk k hk).2.2.2.2 ⟨i, hi_lt⟩).1
          exact sign_mul_trans_b (hv k hk)
            (lineSign_same_on_noncross_edge (by linarith) (by linarith)
            ha_nz (hall _ (List.getElem_mem hk)))
        have hpx := hp_same x hx0 hxL
        have hpy := hp_same y hy0 hyL
        have hpos := sign_mul_trans_b (by rw [mul_comm]; exact hpx) hpy
        linarith
      · have hne0 : (sorted.filter (fun z ↦ z.1 == i)).length ≠ 0 := by
          rw [hp_i.length_eq]; simp
        obtain ⟨s₁, s₂, hm⟩ := (hpr_b i).2.mpr hne0
        rw [show (pairSortedCrossingsM sorted).ret = [] from hp_eq] at hm; cases hm
    · have h1 : 1 ≤ Nat.clog 2 (2 * tw + 1) + 1 := Nat.succ_pos _
      have hmul : raw.length * Nat.clog 2 raw.length ≤
          (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hlin : tw + 1 ≤ (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) :=
        Nat.le_mul_of_pos_right _ h1
      have h10 : 10 * ((tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1)) ≤
          (C4 + 35) * (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) := by
        have hre : (C4 + 35) * (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) =
            (C4 + 35) * ((tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1)) := by ring
        rw [hre]; exact Nat.mul_le_mul_right _ (by omega)
      change (collectFaceCrossingsM arrR arrRB Rstar.length 0 es []).time +
        ((sortByKeyM (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw).time +
          ((pairSortedCrossingsM sorted).time + (findNonVertEdgeM arrR es).time)) ≤ _
      rw [hcol_t, hwalk_time_sum]; omega
  | cons p0 pRest =>
    rw [show (pairSortedCrossingsM sorted).ret = p0 :: pRest from hp_eq]
    set regions := (buildBlueRegionsM (es.length : ℝ) (p0 :: pRest)).ret
    obtain ⟨hreg_ret, hreg_t⟩ := buildBlueRegionsM_spec (es.length : ℝ) (p0 :: pRest)
    have hreg_len : regions.length = paired.length := by
      dsimp only [regions]; rw [hreg_ret, hp_eq, List.length_map]
    have hreg_K : ∀ O ∈ regions, O.rects.length ≤ 4 := by
      intro O hO; dsimp only [regions] at hO; rw [hreg_ret] at hO
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hO
      exact blueLineRegion_rects_le _ _ _
    set sw := (orthoPly2DSweepM regions).ret
    have hsw_spec := orthoPly2DSweepM_spec regions
    have hsw_t := hC4 tw regions (by omega) hreg_K
    -- Establish `blueLineRegion_mem_iff` for every `(b, t₁, t₂) ∈ paired`.
    have hpair_geom : ∀ b t₁ t₂, (b, t₁, t₂) ∈ paired →
        b < Bstar.length ∧ (0 : ℝ) < t₁ ∧ t₁ < t₂ ∧ t₂ < (es.length : ℝ) ∧
        (∀ p : ℝ × ℝ, (blueLineRegion (es.length : ℝ) t₁ t₂).mem p →
          (0 : ℝ) < p.1 ∧ p.1 < (es.length : ℝ) ∧ (0 : ℝ) < p.2 ∧ p.2 < (es.length : ℝ) ∧
          lineSign (Bstar.getD b (0, 0)) (facePoint arrR es p.1) *
            lineSign (Bstar.getD b (0, 0)) (facePoint arrR es p.2) < 0) ∧
        (∀ x y : ℝ, (0 : ℝ) < x → x < (es.length : ℝ) → (0 : ℝ) < y → y < (es.length : ℝ) →
          lineSign (Bstar.getD b (0, 0)) (facePoint arrR es x) *
            lineSign (Bstar.getD b (0, 0)) (facePoint arrR es y) < 0 →
          (blueLineRegion (es.length : ℝ) t₁ t₂).mem (x, y)) := by
      intro b t₁ t₂ hm
      obtain ⟨ht12, hperm_bt⟩ := (hpr_b b).1 t₁ t₂ hm
      have hb_lt : b < Bstar.length := by
        by_contra hge; push Not at hge
        have h0 := (hsorted_flt b).1 hge
        have := hperm_bt.length_eq; simp at this; omega
      rcases (hsorted_flt b).2 hb_lt with ⟨h0, _⟩ |
          ⟨k₁, k₂, hk₁, hk₂, hkk, u₁, u₂, hu₁0, hu₁1, hu₂0, hu₂1, hr₁, hr₂, hc₁, hc₂, hoth, hperm_k⟩
      · have := hperm_bt.length_eq; simp at this; omega
      · have hts_eq : t₁ = (k₁ : ℝ) + u₁ ∧ t₂ = (k₂ : ℝ) + u₂ := by
          have hp2 : ([(b, t₁), (b, t₂)] : List (ℕ × ℝ)).Perm
              [(b, (k₁ : ℝ) + u₁), (b, (k₂ : ℝ) + u₂)] := hperm_bt.symm.trans hperm_k
          have h1 := hp2.mem_iff.mp (by simp : (b, t₁) ∈ _)
          have h2 := hp2.mem_iff.mp (by simp : (b, t₂) ∈ _)
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and] at h1 h2
          have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hkk
          rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;> constructor <;> linarith
        rw [hts_eq.1, hts_eq.2, list_getD_eq Bstar b (0, 0) hb_lt]
        have hav : ∀ e ∈ es, lineSign Bstar[b] (getEdge arrR e).pStart ≠ 0 ∧
            lineSign Bstar[b] (getEdge arrR e).pEnd ≠ 0 := fun e he ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have hw := (hedge_walk i hi).2.2.2.2 ⟨b, hb_lt⟩
          exact ⟨hw.1, hw.2.1⟩
        have hiff := blueLineRegion_mem_iff hcyc hav hk₁ hk₂ hkk hu₁0 hu₁1 hu₂0 hu₂1
          hr₁ hr₂ hc₁ hc₂ hoth
        have hk2_le : (k₂ : ℝ) + 1 ≤ (es.length : ℝ) := by exact_mod_cast hk₂
        have hk1_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hkk
        exact ⟨hb_lt, by positivity, by linarith, by linarith, hiff.1, hiff.2⟩
    -- Prove `1 ≤ sw.maxPly` so `sw.maxPoint ∈ (0, |es|)²`!
    have hply_pos : 1 ≤ sw.maxPly := by
      rcases p0 with ⟨b0, t10, t20⟩
      obtain ⟨_, ht1_pos, ht12, ht2_lt, _, _⟩ := hpair_geom b0 t10 t20 (by rw [hp_eq]; simp)
      let testPt : ℝ × ℝ := ((t10 + t20) / 2, t10 / 2)
      have hmem0 : (blueLineRegion (es.length : ℝ) t10 t20).mem testPt := by
        rw [blueLineRegion_mem_iff_of_lt ht12]; dsimp only [testPt]
        exact Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
      have hge1 : 1 ≤ orthoPly regions testPt := by
        dsimp only [regions]
        rw [hreg_ret]; simp only [List.map_cons, orthoPly_cons, (decProp_eq_true _).mpr hmem0,
          ↓reduceIte]; omega
      have hle_max := hsw_spec.2.2.2 testPt
      rw [hsw_spec.2.1]; omega
    -- Extract bounds on `sw.maxPoint` from `1 ≤ orthoPly regions sw.maxPoint`.
    have hsw_bounds : (0 : ℝ) < sw.maxPoint.1 ∧ sw.maxPoint.1 < (es.length : ℝ) ∧
        (0 : ℝ) < sw.maxPoint.2 ∧ sw.maxPoint.2 < (es.length : ℝ) := by
      have hpos_f : 0 < (regions.filter (fun O ↦ decProp (O.mem sw.maxPoint))).length := by
        rw [← orthoPly_eq_filter_length, ← hsw_spec.2.1]; exact hply_pos
      obtain ⟨O, hO_m⟩ := List.exists_mem_of_length_pos hpos_f
      rw [List.mem_filter, decProp_eq_true] at hO_m
      dsimp only [regions] at hO_m
      rw [hreg_ret] at hO_m
      obtain ⟨⟨b, t₁, t₂⟩, hm_p, rfl⟩ := List.mem_map.mp hO_m.1
      have hpg := hpair_geom b t₁ t₂ (by rw [hp_eq]; exact hm_p)
      have hb := hpg.2.2.2.2.1 sw.maxPoint hO_m.2
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    set p₁ := facePoint arrR es sw.maxPoint.1
    set p₂ := facePoint arrR es sw.maxPoint.2
    have hp1_cell := facePoint_in_cell hinvR hf (le_of_lt hsw_bounds.1) hsw_bounds.2.1
    have hp2_cell := facePoint_in_cell hinvR hf (le_of_lt hsw_bounds.2.2.1) hsw_bounds.2.2.2
    -- Relate `sw.maxPly` to the filtered `paired` entries containing `sw.maxPoint`.
    set hitPairs :=
      (p0 :: pRest).filter (fun x ↦
        decProp ((blueLineRegion (es.length : ℝ) x.2.1 x.2.2).mem sw.maxPoint))
    have hhit_len : hitPairs.length = sw.maxPly := by
      rw [hsw_spec.2.1, orthoPly_eq_filter_length]
      dsimp only [regions]; rw [hreg_ret, List.filter_map, List.length_map]
      simp only [hitPairs, sw, regions, hreg_ret, Function.comp_def]
    have hhit_cross : ∀ x ∈ hitPairs, x.1 < Bstar.length ∧
        lineSign (Bstar.getD x.1 (0, 0)) p₁ * lineSign (Bstar.getD x.1 (0, 0)) p₂ < 0 := by
      intro x hx
      rw [List.mem_filter, decProp_eq_true] at hx
      have hpg := hpair_geom x.1 x.2.1 x.2.2 (by rw [hp_eq]; exact hx.1)
      exact ⟨hpg.1, (hpg.2.2.2.2.1 sw.maxPoint hx.2).2.2.2.2⟩
    have hhit_nd : (hitPairs.map Prod.fst).Nodup := by
      have : (paired.map Prod.fst).Nodup := hpr_nd
      rw [hp_eq] at this
      exact List.Nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) this
    -- Universal competitor upper bound on `facePoint arrR es x`, `facePoint arrR es y`:
    have hcomp_bound : ∀ x y : ℝ, (0 : ℝ) < x → x < (es.length : ℝ) →
        (0 : ℝ) < y → y < (es.length : ℝ) →
        ((List.range Bstar.length).filter (fun i ↦
          decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es x) *
            lineSign (Bstar.getD i (0, 0)) (facePoint arrR es y) < 0))).length ≤ sw.maxPly := by
      intro x y hx0 hxL hy0 hyL
      have hle_ply := hsw_spec.2.2.2 (x, y)
      rw [← hsw_spec.2.1] at hle_ply
      refine le_trans ?_ hle_ply
      rw [orthoPly_eq_filter_length]; dsimp only [regions]
      rw [hreg_ret, List.filter_map, List.length_map]
      set S1 := (List.range Bstar.length).filter (fun i ↦
        decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es x) *
          lineSign (Bstar.getD i (0, 0)) (facePoint arrR es y) < 0))
      set S2 := ((p0 :: pRest).filter (fun z ↦
        decProp ((blueLineRegion (es.length : ℝ) z.2.1 z.2.2).mem (x, y)))).map Prod.fst
      have hsub : S1.toFinset ⊆ S2.toFinset := by
        intro i hi
        rw [List.mem_toFinset] at hi ⊢
        rw [List.mem_filter, List.mem_range] at hi
        have hi_lt := hi.1
        have hcr_i : lineSign Bstar[i] (facePoint arrR es x) *
            lineSign Bstar[i] (facePoint arrR es y) < 0 := by
          have := hi.2; rw [list_getD_eq Bstar i (0, 0) hi_lt, decProp_eq_true] at this; exact this
        -- `Bstar[i]` must cross face `f`, hence appears in `paired = p0 :: pRest`!
        have hne0 : (sorted.filter (fun z ↦ z.1 == i)).length ≠ 0 := by
          rcases (hsorted_flt i).2 hi_lt with ⟨_, hall⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp_i⟩
          · exfalso
            have hp_same : ∀ t : ℝ, (0 : ℝ) < t → t < (es.length : ℝ) →
                (0 : ℝ) < lineSign Bstar[i]
                  (getEdge arrR (es[0]'(List.length_pos_of_ne_nil hne_es))).pStart *
                  lineSign Bstar[i] (facePoint arrR es t) := by
              intro t ht0 htL
              set k := ⌊t⌋₊
              have hk : k < es.length := floor_lt_of_lt_nat (le_of_lt ht0) htL
              have hk_le : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
              have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
              have hfp : facePoint arrR es t =
                  segLerp (getEdge arrR es[k]).pStart (getEdge arrR es[k]).pEnd (t - (k : ℝ)) := by
                have ht_eq : t = (k : ℝ) + (t - (k : ℝ)) := by ring
                conv_lhs => rw [ht_eq]
                exact facePoint_eq_segLerp arrR hk (by linarith) (by linarith)
              rw [hfp]
              have hv : ∀ (m : ℕ) (hm : m < es.length),
                  (0 : ℝ) < lineSign Bstar[i]
                    (getEdge arrR (es[0]'(List.length_pos_of_ne_nil hne_es))).pStart *
                    lineSign Bstar[i] (getEdge arrR es[m]).pStart := by
                intro m; induction m with
                | zero =>
                  intro _; exact mul_self_pos.mpr
                    ((hedge_walk 0 (List.length_pos_of_ne_nil hne_es)).2.2.2.2 ⟨i, hi_lt⟩).1
                | succ m' ihm =>
                  intro hm
                  have hconn : (getEdge arrR es[m']).pEnd = (getEdge arrR es[m' + 1]).pStart := by
                    have hc := hcyc m' (by omega); simpa [Nat.mod_eq_of_lt hm] using hc
                  rw [← hconn]
                  exact sign_mul_trans_b (ihm (by omega)) (hall _ (List.getElem_mem (by omega)))
              exact sign_mul_trans_b (hv k hk) (lineSign_same_on_noncross_edge (by linarith)
                (by linarith) ((hedge_walk k hk).2.2.2.2 ⟨i, hi_lt⟩).1
                (hall _ (List.getElem_mem hk)))
            have := sign_mul_trans_b (by rw [mul_comm]; exact hp_same x hx0 hxL)
              (hp_same y hy0 hyL)
            linarith
          · rw [hp_i.length_eq]; simp
        obtain ⟨t₁, t₂, hm_p⟩ := (hpr_b i).2.mpr hne0
        have hpg := hpair_geom i t₁ t₂ hm_p
        have hmem_reg := hpg.2.2.2.2.2 x y hx0 hxL hy0 hyL
          (by rwa [list_getD_eq Bstar i (0, 0) hi_lt])
        rw [show (pairSortedCrossingsM sorted).ret = p0 :: pRest from hp_eq] at hm_p
        exact List.mem_map.mpr ⟨(i, t₁, t₂),
          List.mem_filter.mpr ⟨hm_p, (decProp_eq_true _).mpr hmem_reg⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
      have hle_s2 := List.toFinset_card_le S2
      have hs2_len : S2.length = ((p0 :: pRest).filter (fun z ↦
          decProp ((blueLineRegion (es.length : ℝ) z.2.1 z.2.2).mem (x, y)))).length :=
        List.length_map _
      have hcomp_eq : ((p0 :: pRest).filter ((fun O ↦ decProp (O.mem (x, y))) ∘
          fun z ↦ blueLineRegion (es.length : ℝ) z.2.1 z.2.2)).length =
          ((p0 :: pRest).filter (fun z ↦
            decProp ((blueLineRegion (es.length : ℝ) z.2.1 z.2.2).mem (x, y)))).length := rfl
      have hs1_len : S1.length = ((List.range Bstar.length).filter (fun i ↦
          decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es x) *
            lineSign (Bstar.getD i (0, 0)) (facePoint arrR es y) < 0))).length := rfl
      omega
    -- Helper: converting `hitPairs` (`Nodup` indices strictly crossed by `(q₁, q₂)`) to `sw.maxPly
    -- ≤ crossCount`.
    have hcount_of_hit : ∀ q₁ q₂ : ℝ × ℝ,
        (∀ x ∈ hitPairs, lineSign (Bstar.getD x.1 (0, 0)) q₁ *
          lineSign (Bstar.getD x.1 (0, 0)) q₂ < 0) →
        sw.maxPly ≤ ((List.range Bstar.length).filter (fun i ↦
          decProp (lineSign (Bstar.getD i (0, 0)) q₁ *
            lineSign (Bstar.getD i (0, 0)) q₂ < 0))).length := by
      intro q₁ q₂ hq
      have hsub : (hitPairs.map Prod.fst).toFinset ⊆
          ((List.range Bstar.length).filter (fun i ↦
            decProp (lineSign (Bstar.getD i (0, 0)) q₁ *
              lineSign (Bstar.getD i (0, 0)) q₂ < 0))).toFinset := by
        intro i hi
        rw [List.mem_toFinset] at hi ⊢
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        have hx_lt := (hhit_cross x hx).1
        rw [List.mem_filter, List.mem_range, decProp_eq_true]
        exact ⟨hx_lt, hq x hx⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hhit_nd,
        List.toFinset_card_of_nodup (List.nodup_range.filter _), List.length_map, hhit_len] at hcard
      exact hcard
    have hlta := listToArrayBlueM_spec es
    simp only [TimeM.ret_bind, TimeM.time_bind, hlta.1, hlta.2, facePointArr_toArray]
    have hmul_raw : raw.length * Nat.clog 2 raw.length ≤
        (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1_log : 1 ≤ Nat.clog 2 (2 * tw + 1) + 1 := Nat.succ_pos _
    have hlin_tw : tw + 1 ≤ (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) :=
      Nat.le_mul_of_pos_right _ h1_log
    have h35_tw : (C4 + 35) * (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) =
        C4 * (tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1) +
        35 * ((tw + 1) * (Nat.clog 2 (2 * tw + 1) + 1)) := by ring
    have hlen_p : (p0 :: pRest).length = paired.length := congrArg List.length hp_eq.symm
    by_cases hne12 : p₁.1 ≠ p₂.1
    · split_ifs with hdec
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
        refine ⟨hne12, hp1_cell.1, hp1_cell.2, hp2_cell.1, hp2_cell.2,
          hcount_of_hit p₁ p₂ (fun x hx ↦ (hhit_cross x hx).2), hcomp_bound, ?_⟩
        change (collectFaceCrossingsM arrR arrRB Rstar.length 0 es []).time +
          ((sortByKeyM (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw).time +
            ((pairSortedCrossingsM sorted).time +
              ((buildBlueRegionsM (es.length : ℝ) (p0 :: pRest)).time +
                ((orthoPly2DSweepM regions).time + (es.length + 1))))) ≤ _
        rw [hcol_t, hwalk_time_sum]; omega
      · exact absurd ((decProp_eq_true _).mpr hne12) hdec
    · split_ifs with hdec
      · exact absurd ((decProp_eq_true _).mp hdec) hne12
      · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
        push Not at hne12
        obtain ⟨hv_t, hv_ne, eV, heV_mem, heV_end⟩ := findDiffXVertexM_spec arrR p₁.1 es hex_nv
        set v := (findDiffXVertexM arrR p₁.1 es).ret
        have hv_cell : closedBox box v ∧ InClosedCell Rstar (σR f) v := by
          have hgV := hgeom eV heV_mem
          rcases heV_end with h | h <;> rw [h]
          · exact ⟨hgV.start_box, hgV.start_cell⟩
          · exact ⟨hgV.end_box, hgV.end_cell⟩
        obtain ⟨heps_t, heps_pos, heps_le, heps_ok⟩ :=
          computeNudgeEpsM_spec Bstar.toArray p₁ v (p0 :: pRest) (1 / 2) (by norm_num) le_rfl
        set eps := (computeNudgeEpsM Bstar.toArray p₁ v (p0 :: pRest) (1 / 2)).ret
        have hp1'_ne : (segLerp p₁ v eps).1 ≠ p₂.1 := by
          rw [← hne12]; simp only [segLerp_eq_mk]
          intro heq; have hmul : eps * (v.1 - p₁.1) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · linarith
          · exact hv_ne (by linarith)
        have hon : onOpenSeg p₁ v (segLerp p₁ v eps) := ⟨eps, heps_pos, by linarith, rfl⟩
        have hp1'_box := closedBox_of_onOpenSeg hp1_cell.1 hv_cell.1 hon
        have hp1'_cell := inClosedCell_of_onOpenSeg hp1_cell.2 hv_cell.2 hon
        refine ⟨hp1'_ne, hp1'_box, hp1'_cell, hp2_cell.1, hp2_cell.2, ?_, hcomp_bound, ?_⟩
        · refine hcount_of_hit (segLerp p₁ v eps) p₂ fun x hx ↦ ?_
          have hx_m : x ∈ p0 :: pRest := (List.mem_filter.mp hx).1
          have hx_cr := (hhit_cross x hx).2
          have hnz1 : lineSign (Bstar.getD x.1 (0, 0)) p₁ ≠ 0 :=
            fun h ↦ by rw [h, zero_mul] at hx_cr; exact lt_irrefl _ hx_cr
          have hsame := heps_ok x hx_m
          rw [array_getD_toArray_b] at hsame
          exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hsame hnz1) hx_cr
        · change (collectFaceCrossingsM arrR arrRB Rstar.length 0 es []).time +
            ((sortByKeyM (fun x : ℕ × ℝ ↦ (x.1 : ℝ)) raw).time +
              ((pairSortedCrossingsM sorted).time +
                ((buildBlueRegionsM (es.length : ℝ) (p0 :: pRest)).time +
                  ((orthoPly2DSweepM regions).time +
                    ((es.length + 1) + ((findDiffXVertexM arrR p₁.1 es).time +
                      (computeNudgeEpsM Bstar.toArray p₁ v (p0 :: pRest) (1 / 2)).time)))))) ≤ _
          rw [hcol_t, hwalk_time_sum]; omega

/-! ### Section 4: Global Face Loop and Theorem 7.3 (`O(n² log n)`) -/

/-- Safely builds a bowtie from `(p, q)` using `bowtieOfDualPair` when `p.1 ≠ q.1`. -/
noncomputable def bowtieOfDualPairSafeBlue (p q : ℝ × ℝ) : DoubleWedge :=
  if h : p.1 ≠ q.1 then bowtieOfDualPair p q h
  else bowtieOfDualPair (0, 0) (1, 0) (by norm_num)

/-- Loops over faces `f, f + 1, ..., f + rem - 1` of `arrR`, retaining the pair maximizing the
captured blue-line ply. -/
noncomputable def loopFacesBlueM (arrR arrRB : Arrangement) (rLen : ℕ)
    (BstarArr : Array (ℝ × ℝ)) :
    ℕ → ℕ → (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) → TimeM ℕ (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ)
  | 0, _, best => pure best
  | rem + 1, f, best => do
    tick1
    let cand ← solveFaceBlueM arrR arrRB rLen BstarArr f
    let best' := if best.2 < cand.2 then cand else best
    loopFacesBlueM arrR arrRB rLen BstarArr rem (f + 1) best'

private lemma loopFacesBlueM_spec (arrR arrRB : Arrangement) (rLen : ℕ)
    (BstarArr : Array (ℝ × ℝ)) (rem f0 : ℕ) (best0 : ((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) :
    let res := loopFacesBlueM arrR arrRB rLen BstarArr rem f0 best0
    res.time = rem + ((List.range rem).map (fun k ↦
      (solveFaceBlueM arrR arrRB rLen BstarArr (f0 + k)).time)).sum ∧
    (res.ret = best0 ∨
      ∃ k < rem, res.ret = (solveFaceBlueM arrR arrRB rLen BstarArr (f0 + k)).ret) ∧
    best0.2 ≤ res.ret.2 ∧
    (∀ k < rem, (solveFaceBlueM arrR arrRB rLen BstarArr (f0 + k)).ret.2 ≤ res.ret.2) := by
  induction rem generalizing f0 best0 with
  | zero => simp [loopFacesBlueM]
  | succ rem ih =>
    dsimp only; unfold loopFacesBlueM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1]
    set cand := (solveFaceBlueM arrR arrRB rLen BstarArr f0).ret
    set best' := if best0.2 < cand.2 then cand else best0
    obtain ⟨ht, hsrc, hge_b, hge_k⟩ := ih (f0 + 1) best'
    have hrange : List.range (rem + 1) = 0 :: (List.range rem).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi _; cases i <;> simp
    have hsum_eq : ((List.range (rem + 1)).map (fun k ↦
        (solveFaceBlueM arrR arrRB rLen BstarArr (f0 + k)).time)).sum =
        (solveFaceBlueM arrR arrRB rLen BstarArr f0).time +
        ((List.range rem).map (fun k ↦
          (solveFaceBlueM arrR arrRB rLen BstarArr (f0 + 1 + k)).time)).sum := by
      rw [hrange, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def]
      congr 2; apply List.map_congr_left; intro k _
      have : f0 + (k + 1) = f0 + 1 + k := by omega
      rw [this]
    have hb_ge0 : best0.2 ≤ best'.2 := by dsimp only [best']; split_ifs <;> omega
    have hb_gec : cand.2 ≤ best'.2 := by dsimp only [best']; split_ifs <;> omega
    refine ⟨by omega, ?_, by omega, fun k hk ↦ ?_⟩
    · rcases hsrc with hEq | ⟨k, hk, hEq⟩
      · rw [hEq]
        dsimp only [best']; split_ifs
        · exact Or.inr ⟨0, by omega, by simp [cand]⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨k + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hEq⟩
    · cases k with
      | zero => simp only [Nat.add_zero]; exact le_trans hb_gec hge_b
      | succ k' =>
        have hk' := hge_k k' (by omega)
        have : f0 + (k' + 1) = f0 + 1 + k' := by omega
        rwa [this]

/-- **Section 7.2 Algorithm (`bowtieBlueOutliersM`)**: computes an optimal bowtie double wedge
containing no red points (`kR = 0`) and minimizing blue outliers `kB` in `O(n² log n)` time. -/
noncomputable def bowtieBlueOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ DoubleWedge := do
  let Rstar ← dualizePointsBlueM R
  let Bstar ← dualizePointsBlueM B
  let (_, arrR, arrRB) ← buildTwoLayerArrangementM Rstar Bstar
  let BstarArr ← listToArrayBlueM Bstar
  let init ← solveFaceBlueM arrR arrRB Rstar.length BstarArr 0
  let best ← loopFacesBlueM arrR arrRB Rstar.length BstarArr (arrR.faces.size - 1) 1 init
  pure (bowtieOfDualPairSafeBlue best.1.1 best.1.2)

/-- Pure arithmetic time bound for `bowtieBlueOutliersM`, factored out for fast elaboration. -/
private lemma bowtieBlue_time_bound {n C4 : ℕ} (Rlen Blen rFaces rbEdges twoT : ℕ)
    (faceW faceT : ℕ → ℕ)
    (hRlen : Rlen ≤ n) (hBlen : Blen ≤ n) (hf_pos : 0 < rFaces)
    (hRB_edges : rbEdges ≤ 4 * (Rlen + Blen) * (Rlen + Blen) + 4 * (Rlen + Blen) + 4)
    (htwo_t : twoT ≤ 35 * (Rlen + Blen) * (Rlen + Blen) + 55 * (Rlen + Blen))
    (hsum_all : ((List.range rFaces).map faceW).sum ≤ rbEdges)
    (htw_pos : ∀ f < rFaces, 1 ≤ faceW f)
    (hface_t : ∀ f < rFaces,
      faceT f ≤ (C4 + 35) * (faceW f + 1) * (Nat.clog 2 (2 * faceW f + 1) + 1)) :
    (Rlen + 1) + ((Blen + 1) + (twoT + ((Blen + 1) + (faceT 0 +
      ((rFaces - 1) + ((List.range (rFaces - 1)).map (fun k ↦ faceT (1 + k))).sum))))) ≤
    (400 * (C4 + 35) + 900) * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  have hN2 : Rlen + Blen ≤ 2 * n := by omega
  have hNsq : (Rlen + Blen) * (Rlen + Blen) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hN2 hN2
  have hRB_le : rbEdges ≤ 20 * (n + 1) ^ 2 := by
    have h4 : 4 * (Rlen + Blen) * (Rlen + Blen) = 4 * ((Rlen + Blen) * (Rlen + Blen)) := by ring
    have h4le := Nat.mul_le_mul_left 4 hNsq
    have hexp : 4 * ((2 * n) * (2 * n)) + 4 * (2 * n) + 4 ≤ 20 * (n + 1) ^ 2 := by
      have : 4 * ((2 * n) * (2 * n)) = 16 * n ^ 2 := by ring
      have : 20 * (n + 1) ^ 2 = 20 * n ^ 2 + 40 * n + 20 := by ring
      omega
    omega
  set L_log := Nat.clog 2 (2 * n + 1)
  have hle_s : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ), (∀ x ∈ l, f1 x ≤ f2 x) →
      (l.map f1).sum ≤ (l.map f2).sum := by
    intro l f1 f2 h; induction l with
    | nil => simp
    | cons a tl iht =>
      simp only [List.map_cons, List.sum_cons]
      have := h a (by simp)
      have := iht (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)); omega
  have hmul_s : ∀ (c : ℕ) (l : List ℕ) (f : ℕ → ℕ),
      (l.map (fun x ↦ c * f x)).sum = c * (l.map f).sum := by
    intro c l f; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  have hlog_bound : ∀ f < rFaces, Nat.clog 2 (2 * faceW f + 1) + 1 ≤ 2 * L_log + 8 := by
    intro f hf
    have hfw : faceW f ≤ rbEdges :=
      le_trans (List.le_sum_of_mem (List.mem_map.mpr ⟨f, List.mem_range.mpr hf, rfl⟩)) hsum_all
    have hc := Nat.clog_mono_right 2 (show 2 * faceW f + 1 ≤ 80 * (n + 1) ^ 2 + 1 by omega)
    have hcq := clog_quad_le n
    omega
  have hfaces_sum : faceT 0 + ((List.range (rFaces - 1)).map (fun k ↦ faceT (1 + k))).sum =
      ((List.range rFaces).map faceT).sum := by
    have hrange : List.range rFaces = 0 :: (List.range (rFaces - 1)).map (· + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi _; cases i <;> simp
    rw [hrange, List.map_cons, List.sum_cons, List.map_map]
    congr 2; apply List.map_congr_left; intro k _
    simp [Nat.add_comm 1 k]
  have hfaces_le_RB : rFaces ≤ rbEdges := by
    have h1 : rFaces = ((List.range rFaces).map (fun _ ↦ (1 : ℕ))).sum := by simp
    calc rFaces = ((List.range rFaces).map (fun _ ↦ (1 : ℕ))).sum := h1
      _ ≤ ((List.range rFaces).map faceW).sum :=
        hle_s _ _ _ (fun f hf ↦ htw_pos f (List.mem_range.mp hf))
      _ ≤ rbEdges := hsum_all
  have hsum_faces_time :
      ((List.range rFaces).map faceT).sum ≤ (C4 + 35) * (2 * L_log + 8) * (2 * rbEdges) := by
    calc ((List.range rFaces).map faceT).sum
        ≤ ((List.range rFaces).map (fun f ↦
            ((C4 + 35) * (2 * L_log + 8)) * (2 * faceW f))).sum := by
          refine hle_s _ _ _ fun f hf ↦ ?_
          have hfl := List.mem_range.mp hf
          have hft := hface_t f hfl
          have hlb := hlog_bound f hfl
          have htp := htw_pos f hfl
          calc faceT f ≤ (C4 + 35) * (faceW f + 1) * (Nat.clog 2 (2 * faceW f + 1) + 1) := hft
            _ ≤ (C4 + 35) * (2 * faceW f) * (2 * L_log + 8) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hlb
            _ = ((C4 + 35) * (2 * L_log + 8)) * (2 * faceW f) := by ring
      _ = ((C4 + 35) * (2 * L_log + 8)) * (2 * ((List.range rFaces).map faceW).sum) := by
          rw [hmul_s, hmul_s]
      _ ≤ (C4 + 35) * (2 * L_log + 8) * (2 * rbEdges) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hsum_all)
  have hlog_pos : 1 ≤ L_log + 1 := Nat.succ_pos L_log
  have hfaces_final :
      ((List.range rFaces).map faceT).sum ≤ 320 * (C4 + 35) * (n + 1) ^ 2 * (L_log + 1) := by
    have h1 : (C4 + 35) * (2 * L_log + 8) * (2 * rbEdges) ≤
        (C4 + 35) * (8 * (L_log + 1)) * (40 * (n + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have h2 : (C4 + 35) * (8 * (L_log + 1)) * (40 * (n + 1) ^ 2) =
        320 * (C4 + 35) * (n + 1) ^ 2 * (L_log + 1) := by ring
    omega
  have htwo_sq : twoT ≤ 140 * (2 * n) ^ 2 + 110 * (2 * n) := by
    have h35 := Nat.mul_le_mul_left 35 hNsq
    have h4 : 35 * (Rlen + Blen) * (Rlen + Blen) = 35 * ((Rlen + Blen) * (Rlen + Blen)) := by ring
    have h5 : (2 * n) ^ 2 = (2 * n) * (2 * n) := by ring
    omega
  have hbase : (Rlen + 1) + (Blen + 1) + twoT + (Blen + 1) + (rFaces - 1) ≤ 900 * (n + 1) ^ 2 := by
    have hexp1 : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
    have hexp2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hrest_le : (Rlen + 1) + (Blen + 1) + twoT + (Blen + 1) + (rFaces - 1) ≤
      900 * (n + 1) ^ 2 * (L_log + 1) :=
    le_trans (by omega : _ ≤ 900 * (n + 1) ^ 2 * 1) (Nat.mul_le_mul_left _ hlog_pos)
  have hexp3 : (400 * (C4 + 35) + 900) * (n + 1) ^ 2 * (L_log + 1) =
      400 * (C4 + 35) * (n + 1) ^ 2 * (L_log + 1) + 900 * (n + 1) ^ 2 * (L_log + 1) := by ring
  have h320_le : 320 * (C4 + 35) * (n + 1) ^ 2 * (L_log + 1) ≤
      400 * (C4 + 35) * (n + 1) ^ 2 * (L_log + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  omega

/-- **Theorem 7.3 (`main.tex:982-984`)**: Given two point sets `B, R ⊂ ℝ²` of size at most `n` in
general position, `bowtieBlueOutliersM B R` constructs a bowtie double wedge containing no red
points (`kR = 0`) and minimizing the number of blue outliers `kB` in `O(n² log n)` time. -/
theorem thm_bowtie_blue_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := bowtieBlueOutliersM B R
      res.ret.kind = .bowtie ∧
      kR R.toFinset res.ret.region = 0 ∧
      (∀ W : DoubleWedge, W.kind = .bowtie →
        kR R.toFinset W.region = 0 →
        kB B.toFinset res.ret.region ≤ kB B.toFinset W.region) ∧
      res.time ≤ C * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨C4, hC4_full⟩ := lem_maximum_ply 4
  have hC4 : ∀ (m : ℕ) (regs : List OrthoRegion), regs.length ≤ m →
      (∀ O ∈ regs, O.rects.length ≤ 4) →
      (orthoPly2DSweepM regs).time ≤ C4 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    fun m regs hl hK ↦ (hC4_full m regs hl hK).2.2
  refine ⟨400 * (C4 + 35) + 900, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  classical
  dsimp only
  unfold bowtieBlueOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  obtain ⟨hRstar_eq, hRstar_t⟩ := dualizePointsBlueM_spec R
  obtain ⟨hBstar_eq, hBstar_t⟩ := dualizePointsBlueM_spec B
  set Rstar := (dualizePointsBlueM R).ret
  set Bstar := (dualizePointsBlueM B).ret
  have hRlen : Rstar.length = R.length := by rw [hRstar_eq, List.length_map]
  have hBlen : Bstar.length = B.length := by rw [hBstar_eq, List.length_map]
  have hRB_nd : (R ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨hRnd, hBnd, fun r hr b hb heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr hr)
  have hgp_lines : LinesGP (Rstar ++ Bstar) := by
    have hmap : Rstar ++ Bstar = (R ++ B).map (fun p ↦ (p.1, -p.2)) := by
      rw [hRstar_eq, hBstar_eq, List.map_append]
    rw [hmap]
    refine dualLines_linesGP hgp hRB_nd (fun p hp ↦ ?_)
    rcases List.mem_append.mp hp with hr | hb
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hr)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hb)
  have htwo := buildTwoLayerArrangementM_spec hgp_lines
  dsimp only at htwo
  obtain ⟨hbox, hinvR_ex, hinvRB_ex, hm_ref, _, _, _, hRB_edges, htwo_t⟩ := htwo
  obtain ⟨σR, hinvR⟩ := hinvR_ex
  set box := (buildTwoLayerArrangementM Rstar Bstar).ret.1
  set arrR := (buildTwoLayerArrangementM Rstar Bstar).ret.2.1
  set arrRB := (buildTwoLayerArrangementM Rstar Bstar).ret.2.2
  have hf_pos : 0 < arrR.faces.size := by
    have he_mem : arrR.leftWall[0]'(List.length_pos_of_ne_nil hinvR.leftWall_ok.ne_nil) ∈
        arrR.leftWall := List.getElem_mem _
    obtain ⟨he_lt, _⟩ := hinvR.leftWall_ok.mem_ok _ he_mem
    have := hinvR.edge_face_lt _ he_lt
    omega
  have hltaB := listToArrayBlueM_spec Bstar
  simp only [hltaB.1, hltaB.2]
  have hface : ∀ (f : ℕ) (hf : f < arrR.faces.size), _ := fun f hf ↦
    solveFaceBlueM_spec hinvR hbox hm_ref hf C4 hC4
  set init := (solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray 0).ret
  set best := (loopFacesBlueM arrR arrRB Rstar.length Bstar.toArray (arrR.faces.size -
    1) 1 init).ret
  obtain ⟨hloop_t, hloop_src, hloop_ge0, hloop_ge⟩ :=
    loopFacesBlueM_spec arrR arrRB Rstar.length Bstar.toArray (arrR.faces.size - 1) 1 init
  -- Identify winning face `fStar < arrR.faces.size` with `best = solveFaceBlueM ... fStar`.
  have hfStar_ex : ∃ fStar < arrR.faces.size,
      best = (solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray fStar).ret := by
    rcases hloop_src with hEq | ⟨k, hk, hEq⟩
    · exact ⟨0, hf_pos, hEq⟩
    · exact ⟨1 + k, by omega, hEq⟩
  obtain ⟨fStar, hfStar_lt, hbest_eq⟩ := hfStar_ex
  have hwin := hface fStar hfStar_lt
  dsimp only at hwin
  have hne_star : best.1.1.1 ≠ best.1.2.1 := by rw [hbest_eq]; exact hwin.1
  have hsafe : bowtieOfDualPairSafeBlue best.1.1 best.1.2 =
      bowtieOfDualPair best.1.1 best.1.2 hne_star := by
    unfold bowtieOfDualPairSafeBlue; split_ifs; rfl
  rw [hsafe]
  refine ⟨bowtieOfDualPair_kind _ _ _, ?_, ?_, ?_⟩
  · -- 1. `kR R.toFinset W*.region = 0` (both endpoints lie in closed cell `σR fStar`).
    rw [kR_eq_zero_iff]
    intro r hr
    rw [mem_interior_bowtieOfDualPair_iff hne_star r, not_lt]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hr)
    have hi' : i < Rstar.length := by omega
    have hRi : Rstar[i]'hi' = (R[i].1, -R[i].2) := by simp only [hRstar_eq, List.getElem_map]
    rw [← hRi]
    have hp1_c := hwin.2.2.1 ⟨i, hi'⟩
    have hp2_c := hwin.2.2.2.2.1 ⟨i, hi'⟩
    rw [← hbest_eq] at hp1_c hp2_c
    cases hσ : σR fStar ⟨i, hi'⟩ <;>
      simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hp1_c hp2_c
    · simp only [lineSign_eq_sub]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp only [lineSign_eq_sub]; exact mul_nonneg (by linarith) (by linarith)
  · -- 2. Optimality: for any bowtie `W` with `kR R.toFinset W.region = 0`, `kB W* ≤ kB W`.
    intro W hWkind hWkR
    -- Relate `kB` of our output `W*` to `B.length - best.2`.
    have hres_kB_add : kB B.toFinset (bowtieOfDualPair best.1.1 best.1.2 hne_star).region + best.2 ≤
        B.length := by
      have hcap_le : best.2 ≤
          (B.toFinset.filter
            (fun b ↦ decProp (b ∈ (bowtieOfDualPair best.1.1 best.1.2 hne_star).region))).card := by
        have hply_le := hwin.2.2.2.2.2.1
        rw [← hbest_eq] at hply_le
        refine le_trans hply_le ?_
        set idxList := (List.range Bstar.length).filter (fun i ↦
          decProp (lineSign (Bstar.getD i (0, 0)) best.1.1 *
            lineSign (Bstar.getD i (0, 0)) best.1.2 < 0))
        have hinj : idxList.toFinset.card ≤
            (B.toFinset.filter
              (fun b ↦ decProp (b ∈ (bowtieOfDualPair best.1.1 best.1.2 hne_star).region))).card
                := by
          refine Finset.card_le_card_of_injOn (fun i ↦ B.getD i (0, 0)) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hi
            have hi_lt : i < B.length := by omega
            have hcr : lineSign (Bstar[i]'(by omega)) best.1.1 *
                lineSign (Bstar[i]'(by omega)) best.1.2 < 0 := by
              have := hi.2; rw [list_getD_eq Bstar i (0, 0) hi.1,
                decProp_eq_true] at this; exact this
            dsimp only
            rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, list_getD_eq B i (0, 0) hi_lt,
              decProp_eq_true]
            refine ⟨List.getElem_mem hi_lt, ?_⟩
            rw [mem_bowtieOfDualPair_iff hne_star]
            have hBi : Bstar[i]'(by omega) = (B[i].1, -B[i].2) := by
              simp only [hBstar_eq, List.getElem_map]
            rw [← hBi]; exact le_of_lt hcr
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hi₁ hi₂
            have h1 : i₁ < B.length := by omega
            have h2 : i₂ < B.length := by omega
            dsimp only at heq
            rw [list_getD_eq B i₁ (0, 0) h1, list_getD_eq B i₂ (0, 0) h2] at heq
            exact (List.Nodup.getElem_inj_iff hBnd).mp heq
        rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hinj
      have hpart := kB_add_mem_eq_card_of_isClosed (B := B.toFinset)
        (bowtieOfDualPair best.1.1 best.1.2 hne_star).isClosed_region
      rw [List.toFinset_card_of_nodup hBnd] at hpart
      omega
    -- Reduce competitor `W` to a non-vertical bowtie `W'` with identical outliers.
    obtain ⟨W', hW'k, hnv1, hnv2, hW'kR, hW'kB⟩ :=
      exists_nonVert_doubleWedge_same_outliers hgp W
    rw [← hW'kB]
    have hW'kind : W'.kind = .bowtie := by rw [hW'k, hWkind]
    have hW'kR0 : kR R.toFinset W'.region = 0 := by rw [hW'kR, hWkR]
    cases hW'l1 : W'.line1 with
    | vert _ => simp [hW'l1] at hnv1
    | nonVert ha₁ hb₁ =>
    cases hW'l2 : W'.line2 with
    | vert _ => simp [hW'l2] at hnv2
    | nonVert ha₂ hb₂ =>
    set q₁ : ℝ × ℝ := (ha₁, -hb₁)
    set q₂ : ℝ × ℝ := (ha₂, -hb₂)
    have hq_lt : q₁.1 < q₂.1 := by
      have hlt := W'.slope_lt; rw [hW'l1, hW'l2] at hlt
      simpa [] using hlt
    have hq_ne : q₁.1 ≠ q₂.1 := ne_of_lt hq_lt
    have hW'_reg : W'.region = (bowtieOfDualPair q₁ q₂ hq_ne).region := by
      ext p
      rw [mem_bowtieOfDualPair_iff hq_ne p]
      have hmem := mem_bowtie_iff_dual_crosses (q₁ := q₁) (q₂ := q₂) hq_lt p
      have hWeq : W' = ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hq_lt, .bowtie⟩ := by
        ext <;> simp [hW'l1, hW'l2, hW'kind, primalLine_eq_nonVert, q₁, q₂]
      rw [hWeq]
      simpa [lineSign_eq_sub, affEval_eq_mul_add, dualEval_eq_mul_sub, sub_eq_add_neg] using hmem
    have hR_nonneg : ∀ i : Fin Rstar.length, (0 : ℝ) ≤
      lineSign Rstar[i] q₁ * lineSign Rstar[i] q₂ := by
      intro i
      have hi : i.1 < R.length := by omega
      have hr_mem : R[i.1]'hi ∈ R.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
      have hnot_int : R[i.1]'hi ∉ interior W'.region := (kR_eq_zero_iff.mp hW'kR0) _ hr_mem
      rw [hW'_reg, mem_interior_bowtieOfDualPair_iff hq_ne, not_lt] at hnot_int
      have hRi : Rstar[i] = (R[i.1].1, -R[i.1].2) := by
        simp only [Fin.getElem_fin, hRstar_eq, List.getElem_map]
      rwa [hRi]
    obtain ⟨q₁', q₂', hq1b, hq2b, hqR_pos, hqB_strict⟩ :=
      perturb_pair_for_blue_outliers hgp_lines hbox hR_nonneg
    have hW'_part := kB_add_mem_eq_card_of_isClosed (B := B.toFinset) W'.isClosed_region
    rw [List.toFinset_card_of_nodup hBnd] at hW'_part
    by_cases hqeq : q₁' = q₂'
    · -- No blue line is strictly crossed by `(q₁', q₂')`, hence `W'` captures 0 blue points!
      have hcap0 : (B.toFinset.filter (fun b ↦ decProp (b ∈ W'.region))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb hmem
        rw [decProp_eq_true] at hmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hb)
        rw [hW'_reg, mem_bowtieOfDualPair_iff hq_ne] at hmem
        have hj' : j < Bstar.length := by omega
        have hBj : Bstar[j]'hj' = (B[j].1, -B[j].2) := by simp only [hBstar_eq, List.getElem_map]
        have hlt := (hqB_strict ⟨j, hj'⟩).2.2 (by simpa [Fin.getElem_fin, hBj] using hmem)
        rw [hqeq] at hlt; nlinarith only [hlt, sq_nonneg (lineSign (Bstar[j]'hj') q₂')]
      omega
    · -- Shoot rays from `q₁'` and `q₂'` onto the boundary of the face `f` containing both!
      let τ : Fin Rstar.length → Bool := fun i ↦ decProp ((0 : ℝ) < lineSign Rstar[i] q₁')
      have hq1_cell : InCell Rstar τ q₁' := fun i ↦ by
        have hpos := hqR_pos i
        have hnz : lineSign Rstar[i] q₁' ≠ 0 :=
          fun h ↦ by rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
        dsimp only [τ]
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · simp only [(decProp_eq_false _).mpr (not_lt.mpr (le_of_lt hlt)), Bool.false_eq_true,
            ↓reduceIte]; simp only [lineSign_eq_sub] at hlt; linarith
        · simp only [(decProp_eq_true _).mpr hgt,
          ↓reduceIte]; simp only [lineSign_eq_sub] at hgt; linarith
      have hq2_cell : InCell Rstar τ q₂' := fun i ↦ by
        have h1 := hq1_cell i; have hpos := hqR_pos i
        simp only [lineSign_eq_sub] at hpos
        cases hτ : τ i <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
          nlinarith only [h1, hpos]
      obtain ⟨f, hf, hσf⟩ := hinvR.face_sign_cov τ ⟨q₁', hq1b, hq1_cell⟩
      rw [← hσf] at hq1_cell hq2_cell
      have hd1_ne : (q₁'.1 - q₂'.1, q₁'.2 - q₂'.2) ≠ (0, 0) := by
        intro h; apply hqeq; ext
        · linarith [congrArg Prod.fst h]
        · linarith [congrArg Prod.snd h]
      have hd2_ne : (q₂'.1 - q₁'.1, q₂'.2 - q₁'.2) ≠ (0, 0) := by
        intro h; apply hqeq; ext
        · linarith [congrArg Prod.fst h]
        · linarith [congrArg Prod.snd h]
      have hboxR := BoundingBox.Valid.of_append_left hbox
      obtain ⟨t₁, ht₁_pos, e₁, he₁_mem, s₁, hs₁0, hs₁1, hp1_eq, _, _⟩ :=
        ray_hit_face_boundary hinvR hboxR hf hq1b hq1_cell hd1_ne
      obtain ⟨t₂, ht₂_pos, e₂, he₂_mem, s₂, hs₂0, hs₂1, hp2_eq, _, _⟩ :=
        ray_hit_face_boundary hinvR hboxR hf hq2b hq2_cell hd2_ne
      set p₁ := (q₁'.1 + t₁ * (q₁'.1 - q₂'.1), q₁'.2 + t₁ * (q₁'.2 - q₂'.2))
      set p₂ := (q₂'.1 + t₂ * (q₂'.1 - q₁'.1), q₂'.2 + t₂ * (q₂'.2 - q₁'.2))
      set D : ℝ := 1 + t₁ + t₂
      have hD_pos : (0 : ℝ) < D := by dsimp only [D]; linarith
      have hq1_lerp : q₁' = segLerp p₁ p₂ (t₁ / D) := by
        ext <;> simp only [segLerp_eq_mk, p₁, p₂, D] <;> field_simp [ne_of_gt hD_pos] <;> ring
      have hq2_lerp : q₂' = segLerp p₁ p₂ ((1 + t₁) / D) := by
        ext <;> simp only [segLerp_eq_mk, p₁, p₂, D] <;> field_simp [ne_of_gt hD_pos] <;> ring
      have ht1D_pos : (0 : ℝ) < t₁ / D := div_pos ht₁_pos hD_pos
      have ht2D_lt : (1 + t₁) / D < 1 := (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
      have ht12D : t₁ / D < (1 + t₁) / D := (div_lt_div_iff_of_pos_right hD_pos).mpr (by linarith)
      -- Nudge `s₁, s₂` into `(0, 1)` on edges `e₁, e₂`.
      obtain ⟨s₁', hs₁'0, hs₁'1, hn₁⟩ :=
        nudge_on_edge_open (Bstar := Bstar) (a := (getEdge arrR e₁).pStart)
          (b := (getEdge arrR e₁).pEnd) hs₁0 hs₁1
      obtain ⟨s₂', hs₂'0, hs₂'1, hn₂⟩ :=
        nudge_on_edge_open (Bstar := Bstar) (a := (getEdge arrR e₂).pStart)
          (b := (getEdge arrR e₂).pEnd) hs₂0 hs₂1
      obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem he₁_mem
      obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem he₂_mem
      set es := arrR.faces[f].edges
      set tx : ℝ := (k₁ : ℝ) + s₁'
      set ty : ℝ := (k₂ : ℝ) + s₂'
      have htx_pos : (0 : ℝ) < tx := by positivity
      have hty_pos : (0 : ℝ) < ty := by positivity
      have htx_lt : tx < (es.length : ℝ) := by
        have : (k₁ : ℝ) + 1 ≤ (es.length : ℝ) := by exact_mod_cast hk₁
        dsimp only [tx]; linarith
      have hty_lt : ty < (es.length : ℝ) := by
        have : (k₂ : ℝ) + 1 ≤ (es.length : ℝ) := by exact_mod_cast hk₂
        dsimp only [ty]; linarith
      have hfp_x : facePoint arrR es tx =
          segLerp (getEdge arrR es[k₁]).pStart (getEdge arrR es[k₁]).pEnd s₁' :=
        facePoint_eq_segLerp arrR hk₁ (le_of_lt hs₁'0) hs₁'1
      have hfp_y : facePoint arrR es ty =
          segLerp (getEdge arrR es[k₂]).pStart (getEdge arrR es[k₂]).pEnd s₂' :=
        facePoint_eq_segLerp arrR hk₂ (le_of_lt hs₂'0) hs₂'1
      -- Every `b ∈ B` captured by `W'` strictly separates `facePoint arrR es tx` and `facePoint
      -- arrR es ty`.
      have hcap_le_face : (B.toFinset.filter (fun b ↦ decProp (b ∈ W'.region))).card ≤
          ((List.range Bstar.length).filter (fun i ↦
            decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es tx) *
              lineSign (Bstar.getD i (0, 0)) (facePoint arrR es ty) < 0))).length := by
        set fltR := (List.range Bstar.length).filter (fun i ↦
          decProp (lineSign (Bstar.getD i (0, 0)) (facePoint arrR es tx) *
            lineSign (Bstar.getD i (0, 0)) (facePoint arrR es ty) < 0))
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_le_card_of_injOn (fun b ↦ B.idxOf b) ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, decProp_eq_true] at hb
          have hj_lt : B.idxOf b < B.length := List.idxOf_lt_length_of_mem hb.1
          have hget_b : B[B.idxOf b]'hj_lt = b := List.getElem_idxOf hj_lt
          have hj' : B.idxOf b < Bstar.length := by omega
          have hBj : Bstar[B.idxOf b]'hj' = (b.1, -b.2) := by
            simp only [hBstar_eq, List.getElem_map, hget_b]
          rw [hW'_reg, mem_bowtieOfDualPair_iff hq_ne] at hb
          have hcr_q : lineSign (Bstar[B.idxOf b]'hj') q₁' *
              lineSign (Bstar[B.idxOf b]'hj') q₂' < 0 := by
            have := (hqB_strict ⟨B.idxOf b, hj'⟩).2.2 (by simpa [Fin.getElem_fin, hBj] using hb.2)
            simpa only [Fin.getElem_fin] using this
          have hcr_p : lineSign (Bstar[B.idxOf b]'hj') p₁ *
              lineSign (Bstar[B.idxOf b]'hj') p₂ < 0 := by
            rw [hq1_lerp, hq2_lerp] at hcr_q
            exact lineSign_strict_of_subseg (le_of_lt ht1D_pos) (by linarith) (by linarith)
              (le_of_lt ht2D_lt) hcr_q
          have hnz1 : lineSign (Bstar[B.idxOf b]'hj') p₁ ≠ 0 :=
            fun h ↦ by rw [h, zero_mul] at hcr_p; exact lt_irrefl _ hcr_p
          have hnz2 : lineSign (Bstar[B.idxOf b]'hj') p₂ ≠ 0 :=
            fun h ↦ by rw [h, mul_zero] at hcr_p; exact lt_irrefl _ hcr_p
          have hs1_same := hn₁ (Bstar[B.idxOf b]'hj') (List.getElem_mem hj') (by rwa [← hp1_eq])
          have hs2_same := hn₂ (Bstar[B.idxOf b]'hj') (List.getElem_mem hj') (by rwa [← hp2_eq])
          rw [← hp1_eq] at hs1_same; rw [← hp2_eq] at hs2_same
          have hcr_xy : lineSign (Bstar[B.idxOf b]'hj') (facePoint arrR es tx) *
              lineSign (Bstar[B.idxOf b]'hj') (facePoint arrR es ty) < 0 := by
            rw [hfp_x, hfp_y]
            have hmid : lineSign (Bstar[B.idxOf b]'hj')
                (segLerp (getEdge arrR es[k₁]).pStart (getEdge arrR es[k₁]).pEnd s₁') *
                lineSign (Bstar[B.idxOf b]'hj') p₂ < 0 :=
              sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hs1_same) hcr_p
            rw [mul_comm]
            exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hs2_same)
              (by rw [mul_comm]; exact hmid)
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
            list_getD_eq Bstar (B.idxOf b) (0, 0) hj', decProp_eq_true]
          exact ⟨hj', hcr_xy⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hb₁ hb₂
          have h1 := List.idxOf_lt_length_of_mem hb₁.1
          have h2 := List.idxOf_lt_length_of_mem hb₂.1
          rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
          congr 1
      have hface_le_ply := (hface f hf).2.2.2.2.2.2.1 tx ty htx_pos htx_lt hty_pos hty_lt
      have hply_le_best : (solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray f).ret.2 ≤
        best.2 := by
        cases f with
        | zero => exact hloop_ge0
        | succ f' =>
          have h := hloop_ge f' (by omega)
          rwa [Nat.add_comm 1 f'] at h
      dsimp only [es] at hcap_le_face
      omega
  · -- 3. Running time bound: `O(n² log n)`.
    rw [hRstar_t, hBstar_t, hloop_t]
    have hsum_all := sum_allFaces_walkSubChainM_time_le ⟨σR, hinvR⟩ hm_ref
    have hgetF : ∀ f (hf : f < arrR.faces.size),
        (arrR.faces.getD f ⟨[]⟩).edges = arrR.faces[f].edges := fun f hf ↦ by
      unfold Array.getD; simp [hf]
    have htw_pos : ∀ f < arrR.faces.size,
        1 ≤ ((arrR.faces.getD f ⟨[]⟩).edges.map
          (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum := by
      intro f hf
      rw [hgetF f hf]
      cases hes : arrR.faces[f].edges with
      | nil => exact absurd hes (hinvR.face_edges_ne f hf)
      | cons e rest =>
        simp only [List.map_cons, List.sum_cons]
        have he_lt := hinvR.face_edges_lt f hf e (by rw [hes]; simp)
        have ht := (walkSubChainM_spec hm_ref he_lt).1
        omega
    have hface_t : ∀ f < arrR.faces.size,
        (solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray f).time ≤
        (C4 + 35) * (((arrR.faces.getD f ⟨[]⟩).edges.map
          (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum + 1) *
        (Nat.clog 2 (2 * ((arrR.faces.getD f ⟨[]⟩).edges.map
          (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum + 1) + 1) := by
      intro f hf
      rw [hgetF f hf]
      exact (hface f hf).2.2.2.2.2.2.2
    rw [← hRlen, ← hBlen]
    have hRB_edges' : arrRB.edges.size ≤
        4 * (Rstar.length + Bstar.length) * (Rstar.length + Bstar.length) +
        4 * (Rstar.length + Bstar.length) + 4 := by
      have hre : 4 * ((Rstar.length + Bstar.length) * (Rstar.length + Bstar.length) +
          (Rstar.length + Bstar.length)) + 4 =
          4 * (Rstar.length + Bstar.length) * (Rstar.length + Bstar.length) +
          4 * (Rstar.length + Bstar.length) + 4 := by ring
      omega
    exact bowtieBlue_time_bound Rstar.length Bstar.length arrR.faces.size arrRB.edges.size
      (buildTwoLayerArrangementM Rstar Bstar).time
      (fun f ↦ ((arrR.faces.getD f ⟨[]⟩).edges.map
        (fun e ↦ (walkSubChainM arrRB Rstar.length arrRB.edges.size e).time)).sum)
      (fun f ↦ (solveFaceBlueM arrR arrRB Rstar.length Bstar.toArray f).time)
      (by omega) (by omega) hf_pos hRB_edges' htwo_t hsum_all htw_pos hface_t

end Papers.arxiv_2401_02897

