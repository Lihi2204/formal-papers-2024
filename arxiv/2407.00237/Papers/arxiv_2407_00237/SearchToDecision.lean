module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card

/-!
# Appendix A.3: Search-to-Decision Reduction for Parity Paths and `3-DPTP`

This module formalizes Appendix A.3 (`main.tex:1729-1775`) of `arXiv:2407.00237`:

* `Papers.arxiv_2407_00237.findParityPathLiteral` and
  `Papers.arxiv_2407_00237.counterexample_findParityPath_literal_eq_odd`: Case-1 counterexample
  to line 1746 of `Algorithm parity_path_search`, which returns `some [s]` whenever `s = t` without
  checking `p = 0`.
* `Papers.arxiv_2407_00237.findParityPath`, `Papers.arxiv_2407_00237.findParityPath_correct`,
  and `Papers.arxiv_2407_00237.findParityPath_queries_le`: repaired search-to-decision reduction
  finding a simple parity-`p` path in at most `|E| + 1` oracle queries.
* `Papers.arxiv_2407_00237.findThreeDPTP` and
  `Papers.arxiv_2407_00237.findThreeDPTP_correct`: search-to-decision extension to `3-DPTP`
  (`main.tex:1769-1775`).
-/

public section

namespace Papers.arxiv_2407_00237

section ParityPathSearch

/-- Neighbor-scanning subroutine for `findParityPathWithCount`: scans a candidate list of
out-neighbors of `s` until `oracle (deleteVertex G s) v t (p + 1)` returns `true`, counting the
exact number of oracle calls. -/
private def scanNeighbors {V : Type*} (oracle : Digraph V → V → V → ZMod 2 → Bool)
    (G : Digraph V) (s t : V) (p : ZMod 2) : List V → Option V × ℕ
  | [] => (none, 0)
  | v :: vs =>
    if oracle (deleteVertex G s) v t (p + 1) then (some v, 1)
    else
      let (res, c) := scanNeighbors oracle G s t p vs
      (res, c + 1)

private lemma scan_spec {V : Type*} (oracle : Digraph V → V → V → ZMod 2 → Bool) (G : Digraph V)
    (s t : V) (p : ZMod 2) :
    ∀ l : List V,
      let res := scanNeighbors oracle G s t p l
      res.2 ≤ l.length ∧
      (∀ v, res.1 = some v → v ∈ l ∧ oracle (deleteVertex G s) v t (p + 1) = true) ∧
      (res.1 = none → ∀ v ∈ l, oracle (deleteVertex G s) v t (p + 1) = false)
  | [] => ⟨le_rfl, fun _ h ↦ by simp [scanNeighbors] at h, fun _ _ hv ↦ nomatch hv⟩
  | v :: vs => by
    dsimp only [scanNeighbors]
    by_cases h : oracle (deleteVertex G s) v t (p + 1) = true
    · simp only [h, ↓reduceIte]
      refine ⟨by simp, fun w hw ↦ ?_, fun hn ↦ by simp at hn⟩
      have hvw : v = w := Option.some.inj hw
      subst hvw
      exact ⟨by simp, h⟩
    · have hf : oracle (deleteVertex G s) v t (p + 1) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have ih := scan_spec oracle G s t p vs
      refine ⟨by simp; omega, fun w hw ↦ ?_, fun hn u hu ↦ ?_⟩
      · obtain ⟨hm, hor⟩ := ih.2.1 w hw
        exact ⟨List.mem_cons_of_mem v hm, hor⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hf
        · exact ih.2.2 hn u hu'

variable {V : Type*} [DecidableEq V]

/-- Literal `Algorithm parity_path_search` (`main.tex:1745-1760`) where the `s = t` branch omits
the `p = 0` check (lines 1748–1749 are commented out in `main.tex`). -/
@[expose] def findParityPathLiteral (oracle : Digraph V → V → V → ZMod 2 → Bool)
    (verts : List V) : ℕ → Digraph V → V → V → ZMod 2 → Option (List V)
  | 0, _, _, _, _ => none
  | fuel + 1, G, s, t, p =>
    if s = t then some [s]
    else if !oracle G s t p then none
    else
      match verts.find? (fun v ↦
        v ≠ s ∧ decide (∃ _ : True, True) ∧ oracle (deleteVertex G s) v t (p + 1)) with
      | none => none
      | some v =>
        (findParityPathLiteral oracle verts fuel (deleteVertex G s) v t (p + 1)).map (s :: ·)

/-- Case-1 counterexample to literal `Algorithm parity_path_search` (`main.tex:1746`): when `s = t`
and `p = 1`, the literal algorithm returns `some [s]` (parity `0 ≠ 1`) even though no simple odd
path from `s` to `s` exists in any digraph. -/
theorem counterexample_findParityPath_literal_eq_odd (G : Digraph V) (s : V)
    (oracle : Digraph V → V → V → ZMod 2 → Bool) (verts : List V) (fuel : ℕ) :
    findParityPathLiteral oracle verts (fuel + 1) G s s 1 = some [s] ∧
    ¬ HasParityPath G s s 1 := by
  refine ⟨by simp [findParityPathLiteral], ?_⟩
  rintro ⟨P, hP, hpar⟩
  cases P with
  | nil => exact isDipath_ne_nil hP rfl
  | cons a rest =>
    have ha : a = s := Option.some.inj hP.2.1; subst ha
    cases rest with
    | nil => simp [pathParity_eq_length] at hpar
    | cons b rest' =>
      exact (List.nodup_cons.mp hP.1).1 (List.mem_of_getLast? (by simpa using hP.2.2.1))

/-- Repaired search-to-decision procedure for simple parity-`p` directed paths
(`main.tex:1745-1760`), returning both the path (if one exists) and the exact number of oracle
queries made. -/
noncomputable def findParityPathWithCount (oracle : Digraph V → V → V → ZMod 2 → Bool)
    (verts : List V) : ℕ → Digraph V → V → V → ZMod 2 → Option (List V) × ℕ
  | 0, _, _, _, _ => (none, 0)
  | fuel + 1, G, s, t, p =>
    if s = t then
      if p = 0 then (some [s], 0) else (none, 0)
    else if !oracle G s t p then
      (none, 1)
    else
      let nbrs := verts.filter (fun v ↦ @decide (G.Adj s v) (Classical.propDecidable _))
      let (found, c_scan) := scanNeighbors oracle G s t p nbrs
      match found with
      | none => (none, 1 + c_scan)
      | some v =>
        let (sub, c_rec) :=
          findParityPathWithCount oracle verts fuel (deleteVertex G s) v t (p + 1)
        (sub.map (s :: ·), 1 + c_scan + c_rec)

/-- Repaired search-to-decision path finder (`main.tex:1745-1760`). -/
noncomputable def findParityPath (oracle : Digraph V → V → V → ZMod 2 → Bool)
    (verts : List V) (fuel : ℕ) (G : Digraph V) (s t : V) (p : ZMod 2) : Option (List V) :=
  (findParityPathWithCount oracle verts fuel G s t p).1

/-- Correctness of the repaired `findParityPath` (`main.tex:1745-1764`): given a sound-and-complete
parity-path oracle, a vertex list covering all vertices of `G`, and `fuel ≥ card (active vertices)`,
`findParityPath` returns `some P` with `G.IsDipath s t P ∧ pathParity P = p` whenever a path
exists, and `none` otherwise. -/
theorem findParityPath_correct [Finite V]
    {oracle : Digraph V → V → V → ZMod 2 → Bool}
    (horacle : ∀ (H : Digraph V) (a b : V) (q : ZMod 2),
      oracle H a b q = true ↔ HasParityPath H a b q)
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) :
    ∀ (fuel : ℕ) (G : Digraph V) (s t : V) (p : ZMod 2),
      Set.ncard {u : V | u = s ∨ ∃ w, G.Adj u w ∨ G.Adj w u} ≤ fuel →
      (HasParityPath G s t p →
        ∃ P, findParityPath oracle verts fuel G s t p = some P ∧
          G.IsDipath s t P ∧ pathParity P = p) ∧
      (¬ HasParityPath G s t p →
        findParityPath oracle verts fuel G s t p = none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro G s t p hcard
    have hpos : 0 < Set.ncard {u : V | u = s ∨ ∃ w, G.Adj u w ∨ G.Adj w u} :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s, Or.inl rfl⟩
    omega
  | succ fuel ih =>
    intro G s t p hcard
    classical
    by_cases hst : s = t
    · subst hst
      by_cases hp0 : p = 0
      · subst hp0
        have heq : findParityPath oracle verts (fuel + 1) G s s 0 = some [s] := by
          simp [findParityPath, findParityPathWithCount]
        exact ⟨fun _ ↦ ⟨[s], heq, isDipath_singleton G s, by simp [pathParity_eq_length]⟩,
          fun hno ↦ absurd ⟨[s], isDipath_singleton G s, by simp [pathParity_eq_length]⟩ hno⟩
      · have heq : findParityPath oracle verts (fuel + 1) G s s p = none := by
          simp [findParityPath, findParityPathWithCount, hp0]
        refine ⟨fun hhas ↦ ?_, fun _ ↦ heq⟩
        exfalso
        obtain ⟨P, hP, hpar⟩ := hhas
        cases P with
        | nil => exact isDipath_ne_nil hP rfl
        | cons a rest =>
          have ha : a = s := Option.some.inj hP.2.1; subst a
          cases rest with
          | nil => exact hp0 (by rw [← hpar]; simp [pathParity_eq_length])
          | cons b rest' =>
            exact (List.nodup_cons.mp hP.1).1 (List.mem_of_getLast? (by simpa using hP.2.2.1))
    · unfold findParityPath findParityPathWithCount
      simp only [hst, ↓reduceIte]
      by_cases hhas : HasParityPath G s t p
      · have hor : oracle G s t p = true := (horacle G s t p).mpr hhas
        simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ ↦ ?_, fun hno ↦ absurd hhas hno⟩
        obtain ⟨P₀, hP₀, hpar₀⟩ := hhas
        have hex_v0 : ∃ v₀ ∈ verts.filter (fun v ↦ @decide (G.Adj s v) (Classical.propDecidable _)),
            oracle (deleteVertex G s) v₀ t (p + 1) = true := by
          rcases P₀ with _ | ⟨a, rest⟩
          · exact absurd rfl (isDipath_ne_nil hP₀)
          have ha : a = s := Option.some.inj hP₀.2.1; subst a
          rcases rest with _ | ⟨v₀, rest'⟩
          · exact absurd (Option.some.inj hP₀.2.2.1) hst
          have hch := List.isChain_cons_cons.mp hP₀.2.2.2
          have hnd := List.nodup_cons.mp hP₀.1
          have hv0_nes : v₀ ≠ s := fun h ↦ hnd.1 (by simp [h])
          refine ⟨v₀, List.mem_filter.mpr ⟨hverts v₀, decide_eq_true hch.1⟩, ?_⟩
          rw [horacle]
          refine ⟨v₀ :: rest', ?_, ?_⟩
          · rw [isDipath_deleteVertex_iff hv0_nes]
            exact ⟨⟨hnd.2, rfl, by simpa using hP₀.2.2.1, hch.2⟩, hnd.1⟩
          · have hpar_step : pathParity (s :: v₀ :: rest') = pathParity (v₀ :: rest') + 1 := by
              simp only [pathParity_eq_length, List.length_cons]
              have : rest'.length + 1 + 1 - 1 = (rest'.length + 1 - 1) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
            rw [← hpar₀, hpar_step, add_assoc]
            have h2 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h2, add_zero]
        have hscan := scan_spec oracle G s t p
          (verts.filter (fun v ↦ @decide (G.Adj s v) (Classical.propDecidable _)))
        cases hres : (scanNeighbors oracle G s t p
            (verts.filter (fun v ↦ @decide (G.Adj s v) (Classical.propDecidable _)))).1 with
        | none =>
          exfalso
          obtain ⟨v₀, hv0_mem, hv0_or⟩ := hex_v0
          have := hscan.2.2 hres v₀ hv0_mem
          rw [hv0_or] at this; cases this
        | some v =>
          dsimp only
          obtain ⟨hv_mem, hv_or⟩ := hscan.2.1 v hres
          have hv_adj : G.Adj s v := of_decide_eq_true (List.mem_filter.mp hv_mem).2
          have hv_has : HasParityPath (deleteVertex G s) v t (p + 1) := (horacle _ _ _ _).mp hv_or
          have hv_nes : v ≠ s := by
            obtain ⟨Q, hQ, _⟩ := hv_has
            intro hvs; subst v
            rcases Q with _ | ⟨a, rest⟩
            · exact isDipath_ne_nil hQ rfl
            have ha : a = s := Option.some.inj hQ.2.1; subst a
            rcases rest with _ | ⟨b, _⟩
            · exact hst (Option.some.inj hQ.2.2.1)
            exact (List.isChain_cons_cons.mp hQ.2.2.2).1.1 rfl
          have hcard' :
              Set.ncard {u : V | u = v ∨
                ∃ w, (deleteVertex G s).Adj u w ∨ (deleteVertex G s).Adj w u} ≤ fuel := by
            let A : Set V := {u | u = s ∨ ∃ w, G.Adj u w ∨ G.Adj w u}
            let B : Set V :=
              {u | u = v ∨ ∃ w, (deleteVertex G s).Adj u w ∨ (deleteVertex G s).Adj w u}
            have hsub : B ⊆ A \ {s} := by
              intro u hu
              rcases hu with rfl | ⟨w, hw | hw⟩
              · exact ⟨Or.inr ⟨s, Or.inr hv_adj⟩, hv_nes⟩
              · exact ⟨Or.inr ⟨w, Or.inl hw.2.2⟩, hw.1⟩
              · exact ⟨Or.inr ⟨w, Or.inr hw.2.2⟩, hw.2.1⟩
            have hsA : s ∈ A := Or.inl rfl
            have hle1 : B.ncard ≤ (A \ {s}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hlt : (A \ {s}).ncard < A.ncard :=
              Set.ncard_sdiff_singleton_lt_of_mem hsA (Set.toFinite _)
            have hAle : A.ncard ≤ fuel + 1 := hcard
            change B.ncard ≤ fuel
            omega
          obtain ⟨Q, hQeq, hQdip, hQpar⟩ := (ih (deleteVertex G s) v t (p + 1) hcard').1 hv_has
          rw [isDipath_deleteVertex_iff hv_nes] at hQdip
          refine ⟨s :: Q, ?_, ?_, ?_⟩
          · dsimp [findParityPath] at hQeq
            rw [hQeq]; rfl
          · refine ⟨List.nodup_cons.mpr ⟨hQdip.2, hQdip.1.1⟩, rfl, ?_, ?_⟩
            · cases hQc : Q with
              | nil => exact absurd hQc (isDipath_ne_nil hQdip.1)
              | cons q qs => simpa [hQc] using hQdip.1.2.2.1
            · cases hQc : Q with
              | nil => exact absurd hQc (isDipath_ne_nil hQdip.1)
              | cons q qs =>
                have hqv : q = v := Option.some.inj (by simpa [hQc] using hQdip.1.2.1)
                subst hqv
                exact List.isChain_cons_cons.mpr ⟨hv_adj, hQc ▸ hQdip.1.2.2.2⟩
          · cases hQc : Q with
            | nil => exact absurd hQc (isDipath_ne_nil hQdip.1)
            | cons q qs =>
              have hlen_s : pathParity (s :: q :: qs) = pathParity (q :: qs) + 1 := by
                simp only [pathParity_eq_length, List.length_cons]
                have : qs.length + 1 + 1 - 1 = (qs.length + 1 - 1) + 1 := by omega
                rw [this, Nat.cast_add, Nat.cast_one]
              rw [hlen_s, ← hQc, hQpar, add_assoc]
              have h2 : (1 : ZMod 2) + 1 = 0 := by decide
              rw [h2, add_zero]
      · have hor : oracle G s t p = false :=
          Bool.eq_false_iff.mpr (mt (horacle G s t p).mp hhas)
        simp only [hor, Bool.not_false, ↓reduceIte]
        exact ⟨fun h ↦ absurd h hhas, fun _ ↦ by simp⟩

/-- **Query-complexity bound for `findParityPath` (`main.tex:1765-1767`)**: when `verts` is
duplicate-free, the total number of oracle queries made by `findParityPathWithCount` is at most
`fuel + |E|`, where `|E|` is the number of directed arcs of `G` (hence `O(|V| + |E|)` and linear
in graph size). -/
theorem findParityPath_queries_le [Finite V]
    (oracle : Digraph V → V → V → ZMod 2 → Bool)
    {verts : List V} (hnd : verts.Nodup) :
    ∀ (fuel : ℕ) (G : Digraph V) (s t : V) (p : ZMod 2),
      (findParityPathWithCount oracle verts fuel G s t p).2 ≤
        fuel + Set.ncard {e : V × V | G.Adj e.1 e.2} := by
  classical
  intro fuel
  induction fuel with
  | zero => intro G s t p; simp [findParityPathWithCount]
  | succ fuel ih =>
    intro G s t p
    dsimp only [findParityPathWithCount]
    by_cases hst : s = t
    · simp only [hst, ↓reduceIte]
      by_cases hp0 : p = 0 <;> simp [hp0]
    · simp only [hst, ↓reduceIte]
      by_cases hor : oracle G s t p = true
      · simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let nbrs := verts.filter (fun v ↦ @decide (G.Adj s v) (Classical.propDecidable _))
        have hscan := scan_spec oracle G s t p nbrs
        have hnbrs_le : nbrs.length ≤ Set.ncard {v : V | G.Adj s v} := by
          have hnd_n : nbrs.Nodup := hnd.filter _
          rw [← List.toFinset_card_of_nodup hnd_n, ← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
          simp only [nbrs, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
            decide_eq_true_eq] at hv
          exact hv.2
        have hsplit_edges :
            Set.ncard {e : V × V | (deleteVertex G s).Adj e.1 e.2} +
            Set.ncard {v : V | G.Adj s v} ≤
            Set.ncard {e : V × V | G.Adj e.1 e.2} := by
          let E_del : Set (V × V) := {e | (deleteVertex G s).Adj e.1 e.2}
          let E_out : Set (V × V) := (fun v ↦ (s, v)) '' {v : V | G.Adj s v}
          have hcard_out : E_out.ncard = Set.ncard {v : V | G.Adj s v} :=
            Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
          have hdisj : Disjoint E_del E_out := by
            rw [Set.disjoint_left]
            rintro e he1 ⟨v, _, rfl⟩
            exact he1.1 rfl
          have hsub : E_del ∪ E_out ⊆ {e : V × V | G.Adj e.1 e.2} := by
            rintro e (he1 | ⟨v, hv, rfl⟩)
            · exact he1.2.2
            · exact hv
          calc E_del.ncard + Set.ncard {v : V | G.Adj s v}
              = E_del.ncard + E_out.ncard := by rw [hcard_out]
            _ = (E_del ∪ E_out).ncard :=
                (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
            _ ≤ Set.ncard {e : V × V | G.Adj e.1 e.2} := Set.ncard_le_ncard hsub (Set.toFinite _)
        cases hres : (scanNeighbors oracle G s t p nbrs).1 with
        | none =>
          change 1 + (scanNeighbors oracle G s t p nbrs).2 ≤
            fuel + 1 + Set.ncard {e : V × V | G.Adj e.1 e.2}
          have hsc : (scanNeighbors oracle G s t p nbrs).2 ≤ nbrs.length := hscan.1
          omega
        | some v =>
          change 1 + (scanNeighbors oracle G s t p nbrs).2 +
            (findParityPathWithCount oracle verts fuel (deleteVertex G s) v t (p + 1)).2 ≤
            fuel + 1 + Set.ncard {e : V × V | G.Adj e.1 e.2}
          have hrec := ih (deleteVertex G s) v t (p + 1)
          have hsc : (scanNeighbors oracle G s t p nbrs).2 ≤ nbrs.length := hscan.1
          omega
      · have hf : oracle G s t p = false := Bool.eq_false_iff.mpr hor
        simp only [hf, Bool.not_false, ↓reduceIte]
        omega

/-! ### 2. Extension of search-to-decision to `3-DPTP` (`main.tex:1769-1775`) -/

/-- `2-DPTP` predicate: two internally disjoint dipaths `v₂ → v₃` and `v₃ → v₄` of parity `p`. -/
@[expose] def IsTwoDPTP (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2) (P₂ P₃ : List V) : Prop :=
  G.IsDipath v₂ v₃ P₂ ∧ G.IsDipath v₃ v₄ P₃ ∧
  (∀ x, x ∈ P₂ → x ∈ P₃ → x = v₃) ∧
  pathParity P₂ + pathParity P₃ = p

/-- Decision predicate for `2-DPTP`. -/
@[expose] def HasTwoDPTP (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2) : Prop :=
  ∃ P₂ P₃ : List V, IsTwoDPTP G v₂ v₃ v₄ p P₂ P₃

/-- Phase 2 (`P₂ : v₂ → v₃`) of the `3-DPTP` search-to-decision reduction, delegating Phase 3
(`P₃ : v₃ → v₄`) to `findParityPath`. -/
noncomputable def findTwoDPTP
    (oracle2 : Digraph V → V → V → V → ZMod 2 → Bool)
    (oracle1 : Digraph V → V → V → ZMod 2 → Bool)
    (verts : List V) : ℕ → Digraph V → V → V → V → ZMod 2 → Option (List V × List V)
  | 0, _, _, _, _, _ => none
  | fuel + 1, G, v₂, v₃, v₄, p =>
    if v₂ = v₃ then
      (findParityPath oracle1 verts (fuel + 1) G v₃ v₄ p).map (fun P₃ ↦ ([v₃], P₃))
    else if !oracle2 G v₂ v₃ v₄ p then none
    else
      match verts.find? (fun u ↦
        @decide (G.Adj v₂ u) (Classical.propDecidable _) &&
          oracle2 (deleteVertex G v₂) u v₃ v₄ (p + 1)) with
      | none => none
      | some u =>
        (findTwoDPTP oracle2 oracle1 verts fuel (deleteVertex G v₂) u v₃ v₄ (p + 1)).map
          (fun (P₂, P₃) ↦ (v₂ :: P₂, P₃))

/-- Full search-to-decision reduction for `3-DPTP` (`main.tex:1769-1775`), sequentially finding
`P₁ : v₁ → v₂`, then `P₂ : v₂ → v₃`, then `P₃ : v₃ → v₄`. -/
noncomputable def findThreeDPTP
    (oracle3 : Digraph V → V → V → V → V → ZMod 2 → Bool)
    (oracle2 : Digraph V → V → V → V → ZMod 2 → Bool)
    (oracle1 : Digraph V → V → V → ZMod 2 → Bool)
    (verts : List V) : ℕ → Digraph V → V → V → V → V → ZMod 2 → Option (List V × List V × List V)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, G, v₁, v₂, v₃, v₄, p =>
    if v₁ = v₂ then
      if v₂ = v₃ then none
      else
        (findTwoDPTP oracle2 oracle1 verts (fuel + 1) G v₂ v₃ v₄ p).map
          (fun (P₂, P₃) ↦ ([v₂], P₂, P₃))
    else if !oracle3 G v₁ v₂ v₃ v₄ p then none
    else
      match verts.find? (fun u ↦
        @decide (G.Adj v₁ u) (Classical.propDecidable _) &&
          oracle3 (deleteVertex G v₁) u v₂ v₃ v₄ (p + 1)) with
      | none => none
      | some u =>
        (findThreeDPTP oracle3 oracle2 oracle1 verts fuel
          (deleteVertex G v₁) u v₂ v₃ v₄ (p + 1)).map
          (fun (P₁, P₂, P₃) ↦ (v₁ :: P₁, P₂, P₃))

/-- Active-set inductive invariant for `findTwoDPTP`. -/
private lemma findTwoDPTP_correct_active [Finite V]
    {oracle2 : Digraph V → V → V → V → ZMod 2 → Bool}
    {oracle1 : Digraph V → V → V → ZMod 2 → Bool}
    (h2 : ∀ H a b c q, oracle2 H a b c q = true ↔ HasTwoDPTP H a b c q)
    (h1 : ∀ H a b q, oracle1 H a b q = true ↔ HasParityPath H a b q)
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) :
    ∀ (fuel : ℕ) (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2),
      Set.ncard {u : V | u = v₂ ∨ u = v₃ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} ≤ fuel →
      HasTwoDPTP G v₂ v₃ v₄ p →
      ∃ P₂ P₃, findTwoDPTP oracle2 oracle1 verts fuel G v₂ v₃ v₄ p = some (P₂, P₃) ∧
        IsTwoDPTP G v₂ v₃ v₄ p P₂ P₃ := by
  intro fuel
  induction fuel with
  | zero =>
    intro G v₂ v₃ v₄ p hcard _
    have hpos : 0 < Set.ncard {u : V | u = v₂ ∨ u = v₃ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v₂, Or.inl rfl⟩
    omega
  | succ fuel ih =>
    intro G v₂ v₃ v₄ p hcard hhas
    classical
    unfold findTwoDPTP
    by_cases h23 : v₂ = v₃
    · subst v₃
      simp only [↓reduceIte]
      obtain ⟨P₂, P₃, hP2, hP3, _, hpar⟩ := hhas
      have hP2_eq : P₂ = [v₂] := by
        cases P₂ with
        | nil => exact absurd rfl (isDipath_ne_nil hP2)
        | cons a rs =>
          have ha : a = v₂ := Option.some.inj hP2.2.1; subst a
          cases rs with
          | nil => rfl
          | cons b rs' =>
            exact absurd (List.mem_of_getLast? (by simpa using hP2.2.2.1))
              (List.nodup_cons.mp hP2.1).1
      have hp3 : pathParity P₃ = p := by
        rw [hP2_eq] at hpar; simpa [pathParity_eq_length] using hpar
      have hcard1 : Set.ncard {u : V | u = v₂ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} ≤ fuel + 1 :=
        (Set.ncard_le_ncard (fun u hu ↦ by
          rcases hu with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)) (Set.toFinite _)).trans hcard
      obtain ⟨Q₃, hQ3eq, hQ3dip, hQ3par⟩ :=
        (findParityPath_correct h1 hverts (fuel + 1) G v₂ v₄ p hcard1).1 ⟨P₃, hP3, hp3⟩
      refine ⟨[v₂], Q₃, by simp [hQ3eq], isDipath_singleton G v₂, hQ3dip,
        fun x hx _ ↦ List.mem_singleton.mp hx, ?_⟩
      rw [show pathParity [v₂] = 0 by simp [pathParity_eq_length], zero_add, hQ3par]
    · simp only [h23, ↓reduceIte]
      have hor : oracle2 G v₂ v₃ v₄ p = true := (h2 G v₂ v₃ v₄ p).mpr hhas
      simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨P₂, P₃, hP2, hP3, hdisj, hpar⟩ := hhas
      have hex_u0 : ∃ u₀ ∈ verts,
          (@decide (G.Adj v₂ u₀) (Classical.propDecidable _) &&
            oracle2 (deleteVertex G v₂) u₀ v₃ v₄ (p + 1)) = true := by
        rcases P₂ with _ | ⟨a, rest⟩
        · exact absurd rfl (isDipath_ne_nil hP2)
        have ha : a = v₂ := Option.some.inj hP2.2.1; subst a
        rcases rest with _ | ⟨u₀, rest'⟩
        · exact absurd (Option.some.inj hP2.2.2.1) h23
        have hch := List.isChain_cons_cons.mp hP2.2.2.2
        have hnd := List.nodup_cons.mp hP2.1
        have hu0_ne : u₀ ≠ v₂ := fun h ↦ hnd.1 (by simp [h])
        have hv2_notP3 : v₂ ∉ P₃ := fun h ↦ h23 (hdisj v₂ (by simp) h)
        refine ⟨u₀, hverts u₀, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hch.1, ?_⟩⟩
        rw [h2]
        refine ⟨u₀ :: rest', P₃, ?_, ?_,
          fun x hx2 hx3 ↦ hdisj x (List.mem_cons_of_mem _ hx2) hx3, ?_⟩
        · rw [isDipath_deleteVertex_iff hu0_ne]
          exact ⟨⟨hnd.2, rfl, by simpa using hP2.2.2.1, hch.2⟩, hnd.1⟩
        · rw [isDipath_deleteVertex_iff (Ne.symm h23)]
          exact ⟨hP3, hv2_notP3⟩
        · have hstep : pathParity (v₂ :: u₀ :: rest') = pathParity (u₀ :: rest') + 1 := by
            simp only [pathParity_eq_length, List.length_cons]
            have : rest'.length + 1 + 1 - 1 = (rest'.length + 1 - 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [← hpar, hstep]
          have h2z : (1 : ZMod 2) + 1 = 0 := by decide
          calc pathParity (u₀ :: rest') + pathParity P₃
              = pathParity (u₀ :: rest') + pathParity P₃ + 0 := (add_zero _).symm
            _ = pathParity (u₀ :: rest') + 1 + pathParity P₃ + 1 := by
                rw [← h2z]; ring
      cases hfind : verts.find? (fun u ↦
          @decide (G.Adj v₂ u) (Classical.propDecidable _) &&
            oracle2 (deleteVertex G v₂) u v₃ v₄ (p + 1)) with
      | none =>
        exfalso
        obtain ⟨u₀, hu0m, hu0t⟩ := hex_u0
        have := List.find?_eq_none.mp hfind u₀ hu0m
        rw [hu0t] at this; exact this rfl
      | some u =>
        have hu_prop := List.find?_some hfind
        rw [Bool.and_eq_true_iff, decide_eq_true_eq, h2] at hu_prop
        obtain ⟨hadj, hhas'⟩ := hu_prop
        have hu_ne : u ≠ v₂ := by
          obtain ⟨Q₂, _, hQ2, _, _, _⟩ := hhas'
          intro huv; subst u
          rcases Q₂ with _ | ⟨a, rest⟩
          · exact isDipath_ne_nil hQ2 rfl
          have ha : a = v₂ := Option.some.inj hQ2.2.1; subst a
          rcases rest with _ | ⟨b, _⟩
          · exact h23 (Option.some.inj hQ2.2.2.1)
          exact (List.isChain_cons_cons.mp hQ2.2.2.2).1.1 rfl
        have hcard' : Set.ncard {x : V |
            x = u ∨ x = v₃ ∨ ∃ w, (deleteVertex G v₂).Adj x w ∨ (deleteVertex G v₂).Adj w x} ≤
            fuel := by
          let A : Set V := {x | x = v₂ ∨ x = v₃ ∨ ∃ w, G.Adj x w ∨ G.Adj w x}
          let B : Set V := {x |
            x = u ∨ x = v₃ ∨ ∃ w, (deleteVertex G v₂).Adj x w ∨ (deleteVertex G v₂).Adj w x}
          have hsub : B ⊆ A \ {v₂} := by
            intro x hx
            rcases hx with rfl | rfl | ⟨w, hw | hw⟩
            · exact ⟨Or.inr (Or.inr ⟨v₂, Or.inr hadj⟩), hu_ne⟩
            · exact ⟨Or.inr (Or.inl rfl), Ne.symm h23⟩
            · exact ⟨Or.inr (Or.inr ⟨w, Or.inl hw.2.2⟩), hw.1⟩
            · exact ⟨Or.inr (Or.inr ⟨w, Or.inr hw.2.2⟩), hw.2.1⟩
          have hv2A : v₂ ∈ A := Or.inl rfl
          have hle1 : B.ncard ≤ (A \ {v₂}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hlt : (A \ {v₂}).ncard < A.ncard :=
            Set.ncard_sdiff_singleton_lt_of_mem hv2A (Set.toFinite _)
          have hAle : A.ncard ≤ fuel + 1 := hcard
          change B.ncard ≤ fuel
          omega
        obtain ⟨Q₂, Q₃, hQeq, hQ2, hQ3, hQdisj, hQpar⟩ :=
          ih (deleteVertex G v₂) u v₃ v₄ (p + 1) hcard' hhas'
        rw [isDipath_deleteVertex_iff hu_ne] at hQ2
        rw [isDipath_deleteVertex_iff (Ne.symm h23)] at hQ3
        refine ⟨v₂ :: Q₂, Q₃, by simp [hQeq], ?_, hQ3.1, ?_, ?_⟩
        · refine ⟨List.nodup_cons.mpr ⟨hQ2.2, hQ2.1.1⟩, rfl, ?_, ?_⟩
          · cases hQc : Q₂ with
            | nil => exact absurd hQc (isDipath_ne_nil hQ2.1)
            | cons q qs => simpa [hQc] using hQ2.1.2.2.1
          · cases hQc : Q₂ with
            | nil => exact absurd hQc (isDipath_ne_nil hQ2.1)
            | cons q qs =>
              have hqu : q = u := Option.some.inj (by simpa [hQc] using hQ2.1.2.1); subst hqu
              exact List.isChain_cons_cons.mpr ⟨hadj, hQc ▸ hQ2.1.2.2.2⟩
        · intro x hx2 hx3
          rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact absurd hx3 hQ3.2
          · exact hQdisj x hx2' hx3
        · cases hQc : Q₂ with
          | nil => exact absurd hQc (isDipath_ne_nil hQ2.1)
          | cons q qs =>
            have hstep : pathParity (v₂ :: q :: qs) = pathParity (q :: qs) + 1 := by
              simp only [pathParity_eq_length, List.length_cons]
              have : qs.length + 1 + 1 - 1 = (qs.length + 1 - 1) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
            rw [hstep, ← hQc]
            have h2z : (1 : ZMod 2) + 1 = 0 := by decide
            calc pathParity Q₂ + 1 + pathParity Q₃
                = (pathParity Q₂ + pathParity Q₃) + 1 := by ring
              _ = (p + 1) + 1 := by rw [hQpar]
              _ = p + (1 + 1) := by ring
              _ = p := by rw [h2z, add_zero]

/-- Correctness of `findTwoDPTP`. -/
theorem findTwoDPTP_correct [Fintype V]
    {oracle2 : Digraph V → V → V → V → ZMod 2 → Bool}
    {oracle1 : Digraph V → V → V → ZMod 2 → Bool}
    (h2 : ∀ H a b c q, oracle2 H a b c q = true ↔ HasTwoDPTP H a b c q)
    (h1 : ∀ H a b q, oracle1 H a b q = true ↔ HasParityPath H a b q)
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) :
    ∀ (fuel : ℕ) (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2),
      Fintype.card V ≤ fuel →
      (HasTwoDPTP G v₂ v₃ v₄ p →
        ∃ P₂ P₃, findTwoDPTP oracle2 oracle1 verts fuel G v₂ v₃ v₄ p = some (P₂, P₃) ∧
          IsTwoDPTP G v₂ v₃ v₄ p P₂ P₃) := fun fuel G v₂ v₃ v₄ p hcard hhas ↦
  findTwoDPTP_correct_active h2 h1 hverts fuel G v₂ v₃ v₄ p
    ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact hcard)) hhas

/-- Correctness of the `3-DPTP` search-to-decision reduction `findThreeDPTP`
(`main.tex:1769-1775`). -/
theorem findThreeDPTP_correct [Fintype V]
    {oracle3 : Digraph V → V → V → V → V → ZMod 2 → Bool}
    {oracle2 : Digraph V → V → V → V → ZMod 2 → Bool}
    {oracle1 : Digraph V → V → V → ZMod 2 → Bool}
    (h3 : ∀ H a b c d q, oracle3 H a b c d q = true ↔ HasThreeDPTP H a b c d q)
    (h2 : ∀ H a b c q, oracle2 H a b c q = true ↔ HasTwoDPTP H a b c q)
    (h1 : ∀ H a b q, oracle1 H a b q = true ↔ HasParityPath H a b q)
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (fuel : ℕ) (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2)
    (hcard : Fintype.card V ≤ fuel) (hhas : HasThreeDPTP G v₁ v₂ v₃ v₄ p) :
    ∃ P₁ P₂ P₃, findThreeDPTP oracle3 oracle2 oracle1 verts fuel G v₁ v₂ v₃ v₄ p =
      some (P₁, P₂, P₃) ∧ IsThreeDPTP G v₁ v₂ v₃ v₄ p P₁ P₂ P₃ := by
  suffices hstrong : ∀ (fuel : ℕ) (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2),
      Set.ncard {u : V | u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} ≤ fuel →
      HasThreeDPTP G v₁ v₂ v₃ v₄ p →
      ∃ P₁ P₂ P₃, findThreeDPTP oracle3 oracle2 oracle1 verts fuel G v₁ v₂ v₃ v₄ p =
        some (P₁, P₂, P₃) ∧ IsThreeDPTP G v₁ v₂ v₃ v₄ p P₁ P₂ P₃ by
    exact hstrong fuel G v₁ v₂ v₃ v₄ p
      ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact hcard)) hhas
  intro fuel
  induction fuel with
  | zero =>
    intro G v₁ v₂ v₃ v₄ p hcard _
    have hpos : 0 < Set.ncard {u : V | u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v₁, Or.inl rfl⟩
    omega
  | succ fuel ih =>
    intro G v₁ v₂ v₃ v₄ p hcard hhas
    classical
    unfold findThreeDPTP
    by_cases h12 : v₁ = v₂
    · subst v₂
      simp only [↓reduceIte]
      obtain ⟨P₁, P₂, P₃, hP1, hP2, hP3, _, h23d, h13d, hpar⟩ := hhas
      have h23 : v₁ ≠ v₃ := fun h ↦ h13d v₁ (isDipath_start_mem hP1) (h ▸ isDipath_start_mem hP3)
      simp only [h23, ↓reduceIte]
      have hP1_eq : P₁ = [v₁] := by
        cases P₁ with
        | nil => exact absurd rfl (isDipath_ne_nil hP1)
        | cons a rs =>
          have ha : a = v₁ := Option.some.inj hP1.2.1; subst a
          cases rs with
          | nil => rfl
          | cons b rs' =>
            exact absurd (List.mem_of_getLast? (by simpa using hP1.2.2.1))
              (List.nodup_cons.mp hP1.1).1
      have hpar23 : pathParity P₂ + pathParity P₃ = p := by
        rw [hP1_eq] at hpar; simpa [pathParity_eq_length] using hpar
      have hcard2 : Set.ncard {u : V | u = v₁ ∨ u = v₃ ∨ ∃ w, G.Adj u w ∨ G.Adj w u} ≤ fuel + 1 :=
        (Set.ncard_le_ncard (fun u hu ↦ by
          rcases hu with rfl | rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr h))) (Set.toFinite _)).trans hcard
      obtain ⟨Q₂, Q₃, hQeq, hQ2, hQ3, hQ23, hQpar⟩ :=
        findTwoDPTP_correct_active h2 h1 hverts (fuel + 1) G v₁ v₃ v₄ p hcard2
          ⟨P₂, P₃, hP2, hP3, h23d, hpar23⟩
      refine ⟨[v₁], Q₂, Q₃, by simp [hQeq], isDipath_singleton G v₁, hQ2, hQ3,
        fun x hx1 _ ↦ List.mem_singleton.mp hx1, hQ23,
        fun x hx1 hx3 ↦ h23 (List.mem_singleton.mp hx1 ▸
          hQ23 x (List.mem_singleton.mp hx1 ▸ isDipath_start_mem hQ2) hx3), ?_⟩
      rw [show pathParity [v₁] = 0 by simp [pathParity_eq_length], zero_add, hQpar]
    · simp only [h12, ↓reduceIte]
      have hor : oracle3 G v₁ v₂ v₃ v₄ p = true := (h3 G v₁ v₂ v₃ v₄ p).mpr hhas
      simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨P₁, P₂, P₃, hP1, hP2, hP3, h12d, h23d, h13d, hpar⟩ := hhas
      have hv1_notP2 : v₁ ∉ P₂ := fun h ↦ h12 (h12d v₁ (isDipath_start_mem hP1) h)
      have hv1_notP3 : v₁ ∉ P₃ := fun h ↦ h13d v₁ (isDipath_start_mem hP1) h
      have hv1_nev3 : v₁ ≠ v₃ := fun h ↦ hv1_notP3 (h ▸ isDipath_start_mem hP3)
      have hex_u0 : ∃ u₀ ∈ verts,
          (@decide (G.Adj v₁ u₀) (Classical.propDecidable _) &&
            oracle3 (deleteVertex G v₁) u₀ v₂ v₃ v₄ (p + 1)) = true := by
        rcases P₁ with _ | ⟨a, rest⟩
        · exact absurd rfl (isDipath_ne_nil hP1)
        have ha : a = v₁ := Option.some.inj hP1.2.1; subst a
        rcases rest with _ | ⟨u₀, rest'⟩
        · exact absurd (Option.some.inj hP1.2.2.1) h12
        have hch := List.isChain_cons_cons.mp hP1.2.2.2
        have hnd := List.nodup_cons.mp hP1.1
        have hu0_ne : u₀ ≠ v₁ := fun h ↦ hnd.1 (by simp [h])
        refine ⟨u₀, hverts u₀, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hch.1, ?_⟩⟩
        rw [h3]
        refine ⟨u₀ :: rest', P₂, P₃, ?_, ?_, ?_,
          fun x hx1 hx2 ↦ h12d x (List.mem_cons_of_mem _ hx1) hx2, h23d,
          fun x hx1 hx3 ↦ h13d x (List.mem_cons_of_mem _ hx1) hx3, ?_⟩
        · rw [isDipath_deleteVertex_iff hu0_ne]
          exact ⟨⟨hnd.2, rfl, by simpa using hP1.2.2.1, hch.2⟩, hnd.1⟩
        · rw [isDipath_deleteVertex_iff (Ne.symm h12)]
          exact ⟨hP2, hv1_notP2⟩
        · rw [isDipath_deleteVertex_iff (Ne.symm hv1_nev3)]
          exact ⟨hP3, hv1_notP3⟩
        · have hstep : pathParity (v₁ :: u₀ :: rest') = pathParity (u₀ :: rest') + 1 := by
            simp only [pathParity_eq_length, List.length_cons]
            have : rest'.length + 1 + 1 - 1 = (rest'.length + 1 - 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [← hpar, hstep]
          have h2z : (1 : ZMod 2) + 1 = 0 := by decide
          calc pathParity (u₀ :: rest') + pathParity P₂ + pathParity P₃
              = pathParity (u₀ :: rest') + pathParity P₂ + pathParity P₃ + 0 := (add_zero _).symm
            _ = pathParity (u₀ :: rest') + 1 + pathParity P₂ + pathParity P₃ + 1 := by
                rw [← h2z]; ring
      cases hfind : verts.find? (fun u ↦
          @decide (G.Adj v₁ u) (Classical.propDecidable _) &&
            oracle3 (deleteVertex G v₁) u v₂ v₃ v₄ (p + 1)) with
      | none =>
        exfalso
        obtain ⟨u₀, hu0m, hu0t⟩ := hex_u0
        have := List.find?_eq_none.mp hfind u₀ hu0m
        rw [hu0t] at this; exact this rfl
      | some u =>
        have hu_prop := List.find?_some hfind
        rw [Bool.and_eq_true_iff, decide_eq_true_eq, h3] at hu_prop
        obtain ⟨hadj, hhas'⟩ := hu_prop
        have hu_ne : u ≠ v₁ := by
          obtain ⟨Q₁, _, _, hQ1, _, _, _, _, _, _⟩ := hhas'
          intro huv; subst u
          rcases Q₁ with _ | ⟨a, rest⟩
          · exact isDipath_ne_nil hQ1 rfl
          have ha : a = v₁ := Option.some.inj hQ1.2.1; subst a
          rcases rest with _ | ⟨b, _⟩
          · exact h12 (Option.some.inj hQ1.2.2.1)
          exact (List.isChain_cons_cons.mp hQ1.2.2.2).1.1 rfl
        have hcard' : Set.ncard {x : V |
            x = u ∨ x = v₂ ∨ x = v₃ ∨
            ∃ w, (deleteVertex G v₁).Adj x w ∨ (deleteVertex G v₁).Adj w x} ≤ fuel := by
          let A : Set V := {x | x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ ∃ w, G.Adj x w ∨ G.Adj w x}
          let B : Set V := {x |
            x = u ∨ x = v₂ ∨ x = v₃ ∨
            ∃ w, (deleteVertex G v₁).Adj x w ∨ (deleteVertex G v₁).Adj w x}
          have hsub : B ⊆ A \ {v₁} := by
            intro x hx
            rcases hx with rfl | rfl | rfl | ⟨w, hw | hw⟩
            · exact ⟨Or.inr (Or.inr (Or.inr ⟨v₁, Or.inr hadj⟩)), hu_ne⟩
            · exact ⟨Or.inr (Or.inl rfl), Ne.symm h12⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Ne.symm hv1_nev3⟩
            · exact ⟨Or.inr (Or.inr (Or.inr ⟨w, Or.inl hw.2.2⟩)), hw.1⟩
            · exact ⟨Or.inr (Or.inr (Or.inr ⟨w, Or.inr hw.2.2⟩)), hw.2.1⟩
          have hv1A : v₁ ∈ A := Or.inl rfl
          have hle1 : B.ncard ≤ (A \ {v₁}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hlt : (A \ {v₁}).ncard < A.ncard :=
            Set.ncard_sdiff_singleton_lt_of_mem hv1A (Set.toFinite _)
          have hAle : A.ncard ≤ fuel + 1 := hcard
          change B.ncard ≤ fuel
          omega
        obtain ⟨Q₁, Q₂, Q₃, hQeq, hQ1, hQ2, hQ3, hQ12, hQ23, hQ13, hQpar⟩ :=
          ih (deleteVertex G v₁) u v₂ v₃ v₄ (p + 1) hcard' hhas'
        rw [isDipath_deleteVertex_iff hu_ne] at hQ1
        rw [isDipath_deleteVertex_iff (Ne.symm h12)] at hQ2
        rw [isDipath_deleteVertex_iff (Ne.symm hv1_nev3)] at hQ3
        refine ⟨v₁ :: Q₁, Q₂, Q₃, by simp [hQeq], ?_, hQ2.1, hQ3.1, ?_, hQ23, ?_, ?_⟩
        · refine ⟨List.nodup_cons.mpr ⟨hQ1.2, hQ1.1.1⟩, rfl, ?_, ?_⟩
          · cases hQc : Q₁ with
            | nil => exact absurd hQc (isDipath_ne_nil hQ1.1)
            | cons q qs => simpa [hQc] using hQ1.1.2.2.1
          · cases hQc : Q₁ with
            | nil => exact absurd hQc (isDipath_ne_nil hQ1.1)
            | cons q qs =>
              have hqu : q = u := Option.some.inj (by simpa [hQc] using hQ1.1.2.1); subst hqu
              exact List.isChain_cons_cons.mpr ⟨hadj, hQc ▸ hQ1.1.2.2.2⟩
        · intro x hx1 hx2
          rcases List.mem_cons.mp hx1 with rfl | hx1'
          · exact absurd hx2 hQ2.2
          · exact hQ12 x hx1' hx2
        · intro x hx1 hx3
          rcases List.mem_cons.mp hx1 with rfl | hx1'
          · exact hQ3.2 hx3
          · exact hQ13 x hx1' hx3
        · cases hQc : Q₁ with
          | nil => exact absurd hQc (isDipath_ne_nil hQ1.1)
          | cons q qs =>
            have hstep : pathParity (v₁ :: q :: qs) = pathParity (q :: qs) + 1 := by
              simp only [pathParity_eq_length, List.length_cons]
              have : qs.length + 1 + 1 - 1 = (qs.length + 1 - 1) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
            rw [hstep, ← hQc]
            have h2z : (1 : ZMod 2) + 1 = 0 := by decide
            calc pathParity Q₁ + 1 + pathParity Q₂ + pathParity Q₃
                = (pathParity Q₁ + pathParity Q₂ + pathParity Q₃) + 1 := by ring
              _ = (p + 1) + 1 := by rw [hQpar]
              _ = p + (1 + 1) := by ring
              _ = p := by rw [h2z, add_zero]

end ParityPathSearch

end Papers.arxiv_2407_00237
