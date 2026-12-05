module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.Rounding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Maximum Weight Matching on Growing Trees: Algorithm 5 & 1-Bit Decomposition

Formalization of Algorithm 5 (`alg:FracMWM`, `main.tex:925-941`) and its Section 6.1.1
1-bit-of-randomness decomposition (`main.tex:1011-1018`) from Jiang–Zhang (`arXiv:2410.21727`).
The charging analysis, competitiveness proofs (`mwm_frac_lem1`, `mwm_frac_1/2`, Theorem 4), and
Section 6.2 ordinal hardness (Theorem 5) are in `GrowingTreeMWMAnalysis.lean` and
`GrowingTreeMWMHard.lean`.

## Main definitions

* `Papers.arxiv_2410_21727.GrowingTreeMWMState`: state of Algorithm 5 (`alg:FracMWM`) together
  with the two disjoint integral matchings `m0, m1` of Section 6.1.1.
* `Papers.arxiv_2410_21727.growingTreeMWMFracAlg`: Algorithm 5 packaged as a
  `WeightedFracOnlineAlg`.
* `Papers.arxiv_2410_21727.growingTreeMWMDet0`,
  `Papers.arxiv_2410_21727.growingTreeMWMDet1`,
  `Papers.arxiv_2410_21727.growingTreeMWMOneBitAlg`: Section 6.1.1 1-bit-randomness
  `WeightedDistDetOnlineAlg`.

## Main results

* `Papers.arxiv_2410_21727.growingTreeMWMRun_inv`: full structural, matching, and tree
  invariants of Algorithm 5.
* `Papers.arxiv_2410_21727.growingTreeMWMFracAlg_isOrdinal`: Algorithm 5 is ordinal.
* `Papers.arxiv_2410_21727.growingTreeMWMOneBitAlg_isOrdinal` and
  `Papers.arxiv_2410_21727.growingTreeMWMOneBitAlg_expectedWeight`: the 1-bit randomized
  implementation is ordinal and matches Algorithm 5's fractional expected weight.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

/-! ### Section 6.1: Ordinal `1/2`-Competitive Algorithm (`alg:FracMWM`) and 1-Bit Implementation -/

section WeightedGrowingTreeAlg

variable {V : Type*}

/-- State of Algorithm 5 (`alg:FracMWM`, `main.tex:925-941`) together with the two disjoint
integral matchings `m0, m1` partitioning `halfMatched` (Section 6.1.1, `main.tex:1011-1018`). -/
structure GrowingTreeMWMState (V : Type*) where
  /-- Weighted edges arrived so far. -/
  entries : List (Sym2 V × ℝ)
  /-- Subset `M_F` of currently half-matched edges (`x(e) = 1/2`). -/
  halfMatched : Finset (Sym2 V)
  /-- Parent pointer orienting each arrived edge from parent to child. -/
  parent : V → Option V
  /-- Vertex depth in the rooted tree (`0` at the root). -/
  depth : V → ℕ
  /-- First integral matching in the 1-bit decomposition (`m0 ∪ m1 = halfMatched`). -/
  m0 : Finset (Sym2 V)
  /-- Second integral matching in the 1-bit decomposition (`m0 ∩ m1 = ∅`). -/
  m1 : Finset (Sym2 V)

/-- Initial empty state for Algorithm 5. -/
def GrowingTreeMWMState.empty (V : Type*) : GrowingTreeMWMState V where
  entries := []
  halfMatched := ∅
  parent := fun _ ↦ none
  depth := fun _ ↦ 0
  m0 := ∅
  m1 := ∅

/-- Select the minimum-weight entry in a list of weighted edges, breaking ties by earliest
position in the list (purely ordinal). -/
noncomputable def minWeightEntry (l : List (Sym2 V × ℝ)) : Option (Sym2 V × ℝ) := by
  classical
  exact l.foldl (fun acc p ↦ match acc with
    | none => some p
    | some best => if p.2 < best.2 then some p else some best) none

/-- Select the maximum-weight entry in a list of weighted edges, breaking ties by earliest
position in the list (used to define heavy child `h_u`, `main.tex:945-949`). -/
noncomputable def maxWeightEntry (l : List (Sym2 V × ℝ)) : Option (Sym2 V × ℝ) := by
  classical
  exact l.foldl (fun acc p ↦ match acc with
    | none => some p
    | some best => if best.2 < p.2 then some p else some best) none

theorem minWeightEntry_spec {l : List (Sym2 V × ℝ)} {p : Sym2 V × ℝ}
    (h : minWeightEntry l = some p) :
    p ∈ l ∧ ∀ q ∈ l, p.2 ≤ q.2 := by
  classical
  have hfold : ∀ (init : Option (Sym2 V × ℝ)) (l : List (Sym2 V × ℝ)) (res : Sym2 V × ℝ),
      l.foldl (fun acc q ↦ match acc with
        | none => some q
        | some best => if q.2 < best.2 then some q else some best) init = some res →
      (res ∈ l ∨ init = some res) ∧
      (∀ q ∈ l, res.2 ≤ q.2) ∧
      (∀ b, init = some b → res.2 ≤ b.2) := by
    intro init l
    induction l generalizing init with
    | nil =>
      intro res hres; simp only [List.foldl_nil] at hres; subst hres
      exact ⟨Or.inr rfl, fun _ hq ↦ by simp at hq, fun _ hb ↦ by injection hb with heq; rw [heq]⟩
    | cons a rest ih =>
      intro res hres
      rw [List.foldl_cons] at hres
      cases init with
      | none =>
        obtain ⟨hmem, hle, hle_b⟩ := ih (some a) res hres
        refine ⟨?_, ?_, fun _ hb ↦ by simp at hb⟩
        · rcases hmem with hr | heq
          · exact Or.inl (List.mem_cons_of_mem _ hr)
          · injection heq with hEq; exact Or.inl (by simp [hEq])
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
          · exact hle_b q rfl
          · exact hle q hqr
      | some b =>
        dsimp only at hres
        by_cases hab : a.2 < b.2
        · rw [ite_eq_left hab] at hres
          obtain ⟨hmem, hle, hle_b⟩ := ih (some a) res hres
          have hra : res.2 ≤ a.2 := hle_b a rfl
          refine ⟨?_, ?_, fun b' hb' ↦ by injection hb' with heq; subst heq; linarith⟩
          · rcases hmem with hr | heq
            · exact Or.inl (List.mem_cons_of_mem _ hr)
            · injection heq with hEq; exact Or.inl (by simp [hEq])
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
            · exact hra
            · exact hle q hqr
        · rw [ite_eq_right hab] at hres
          obtain ⟨hmem, hle, hle_b⟩ := ih (some b) res hres
          have hrb : res.2 ≤ b.2 := hle_b b rfl
          refine ⟨?_, ?_, fun b' hb' ↦ by injection hb' with heq; subst heq; exact hrb⟩
          · rcases hmem with hr | heq
            · exact Or.inl (List.mem_cons_of_mem _ hr)
            · exact Or.inr heq
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
            · linarith
            · exact hle q hqr
  obtain ⟨hmem, hle, _⟩ := hfold none l p h
  exact ⟨hmem.resolve_right (by simp), hle⟩

theorem minWeightEntry_some_of_ne_nil {l : List (Sym2 V × ℝ)} (hne : l ≠ []) :
    ∃ p, minWeightEntry l = some p := by
  classical
  have hfold : ∀ (init : Sym2 V × ℝ) (r : List (Sym2 V × ℝ)),
      ∃ p, r.foldl (fun acc q ↦ match acc with
        | none => some q
        | some best => if q.2 < best.2 then some q else some best) (some init) = some p := by
    intro init r
    induction r generalizing init with
    | nil => exact ⟨init, rfl⟩
    | cons a rest ih =>
      rw [List.foldl_cons]; dsimp only; split_ifs
      · exact ih a
      · exact ih init
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold minWeightEntry; rw [List.foldl_cons]; exact hfold a rest

theorem maxWeightEntry_spec {l : List (Sym2 V × ℝ)} {p : Sym2 V × ℝ}
    (h : maxWeightEntry l = some p) :
    ∃ i : ℕ, ∃ hi : i < l.length, l[i] = p ∧
      (∀ j (hj : j < l.length), l[j].2 ≤ p.2) ∧
      (∀ j (hj : j < i), l[j].2 < p.2) := by
  classical
  have hfold : ∀ (prefixL rest : List (Sym2 V × ℝ)) (init : Option (ℕ × Sym2 V × ℝ))
      (res : Sym2 V × ℝ),
      (∀ k p0, init = some (k, p0) → ∃ hk : k < prefixL.length, prefixL[k] = p0 ∧
        (∀ j (hj : j < prefixL.length), prefixL[j].2 ≤ p0.2) ∧
        (∀ j (hj : j < k), prefixL[j].2 < p0.2)) →
      (init = none → prefixL = []) →
      rest.foldl (fun acc q ↦ match acc with
        | none => some q
        | some best => if best.2 < q.2 then some q else some best)
        (init.map Prod.snd) = some res →
      ∃ i, ∃ hi : i < (prefixL ++ rest).length, (prefixL ++ rest)[i] = res ∧
        (∀ j (hj : j < (prefixL ++ rest).length), (prefixL ++ rest)[j].2 ≤ res.2) ∧
        (∀ j (hj : j < i), (prefixL ++ rest)[j].2 < res.2) := by
    intro prefixL rest
    induction rest generalizing prefixL with
    | nil =>
      intro init res hinit hnone hres
      simp only [List.foldl_nil, List.append_nil] at hres ⊢
      cases init with
      | none => simp at hres
      | some kp =>
        simp only [Option.map_some, Option.some.injEq] at hres
        obtain ⟨hk, heq, hle, hlt⟩ := hinit kp.1 kp.2 rfl
        exact ⟨kp.1, hk, heq.trans hres, fun j hj ↦ hres ▸ hle j hj, fun j hj ↦ hres ▸ hlt j hj⟩
    | cons a rest ih =>
      intro init res hinit hnone hres
      rw [List.foldl_cons] at hres
      suffices h : ∃ i, ∃ hi : i < ((prefixL ++ [a]) ++ rest).length,
          ((prefixL ++ [a]) ++ rest)[i] = res ∧
          (∀ j (hj : j < ((prefixL ++ [a]) ++ rest).length),
            ((prefixL ++ [a]) ++ rest)[j].2 ≤ res.2) ∧
          (∀ j (hj : j < i), ((prefixL ++ [a]) ++ rest)[j].2 < res.2) by
        simpa [List.append_assoc] using h
      cases init with
      | none =>
        have hnil := hnone rfl; subst hnil
        refine ih [a] (some (0, a)) res ?_ (fun h ↦ by simp at h) hres
        intro k p0 hkp; injection hkp with hEq; cases hEq
        refine ⟨by simp, rfl, fun j hj ↦ ?_, fun j hj ↦ by omega⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact le_rfl
      | some kp =>
        simp only [Option.map_some] at hres
        obtain ⟨hk, heq, hle, hlt⟩ := hinit kp.1 kp.2 rfl
        by_cases hgt : kp.2.2 < a.2
        · rw [ite_eq_left hgt] at hres
          refine ih (prefixL ++ [a]) (some (prefixL.length, a)) res ?_ (fun h ↦ by simp at h) hres
          intro k p0 hkp; injection hkp with hEq; cases hEq
          refine ⟨by simp, by simp, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · by_cases hjp : j < prefixL.length
            · rw [List.getElem_append_left hjp]; linarith [hle j hjp]
            · have hj_eq : j = prefixL.length := by simp at hj; omega
              subst hj_eq; simp
          · rw [List.getElem_append_left hj]; linarith [hle j hj]
        · rw [ite_eq_right hgt] at hres
          refine ih (prefixL ++ [a]) (some kp) res ?_ (fun h ↦ by simp at h) hres
          intro k p0 hkp; injection hkp with hEq; subst hEq
          refine ⟨by simp; omega, by rw [List.getElem_append_left hk]; exact heq,
            fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · by_cases hjp : j < prefixL.length
            · rw [List.getElem_append_left hjp]; exact hle j hjp
            · have hj_eq : j = prefixL.length := by simp at hj; omega
              subst hj_eq; simp; linarith
          · rw [List.getElem_append_left (lt_trans hj hk)]; exact hlt j hj
  simpa using hfold [] l none p (fun _ _ h ↦ by simp at h) (fun _ ↦ rfl) h

theorem maxWeightEntry_some_of_ne_nil {l : List (Sym2 V × ℝ)} (hne : l ≠ []) :
    ∃ p, maxWeightEntry l = some p := by
  classical
  have hfold : ∀ (init : Sym2 V × ℝ) (r : List (Sym2 V × ℝ)),
      ∃ p, r.foldl (fun acc q ↦ match acc with
        | none => some q
        | some best => if best.2 < q.2 then some q else some best) (some init) = some p := by
    intro init r
    induction r generalizing init with
    | nil => exact ⟨init, rfl⟩
    | cons a rest ih =>
      rw [List.foldl_cons]; dsimp only; split_ifs
      · exact ih a
      · exact ih init
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold maxWeightEntry; rw [List.foldl_cons]; exact hfold a rest

/-- One step of Algorithm 5 (`alg:FracMWM`, `main.tex:925-941`) together with the 1-bit matching
update (`main.tex:1011-1018`) when weighted edge `p = (e, w)` arrives with `e = s(u, v)`. -/
noncomputable def GrowingTreeMWMState.stepWith [DecidableEq V]
    (st : GrowingTreeMWMState V) (p : Sym2 V × ℝ) (u v : V) : GrowingTreeMWMState V := by
  classical
  exact
    let S := st.halfMatched.filter (u ∈ ·)
    let par' : V → Option V := fun x ↦ if x = v then some u else st.parent x
    let dep' : V → ℕ := fun x ↦ if x = v then st.depth u + 1 else st.depth x
    if S.card ≤ 1 then
      let m0' := if ∃ a ∈ st.m1, u ∈ a then insert p.1 st.m0 else st.m0
      let m1' := if ∃ a ∈ st.m1, u ∈ a then st.m1 else insert p.1 st.m1
      { entries := st.entries ++ [p]
        halfMatched := insert p.1 st.halfMatched
        parent := par'
        depth := dep'
        m0 := m0'
        m1 := m1' }
    else
      match minWeightEntry (st.entries.filter (fun q ↦ q.1 ∈ S)) with
      | some q =>
        if q.2 < p.2 then
          let m0' := if q.1 ∈ st.m0 then insert p.1 (st.m0.erase q.1) else st.m0
          let m1' := if q.1 ∈ st.m0 then st.m1 else insert p.1 (st.m1.erase q.1)
          { entries := st.entries ++ [p]
            halfMatched := insert p.1 (st.halfMatched.erase q.1)
            parent := par'
            depth := dep'
            m0 := m0'
            m1 := m1' }
        else
          { st with entries := st.entries ++ [p], parent := par', depth := dep' }
      | none =>
        { st with entries := st.entries ++ [p], parent := par', depth := dep' }

private theorem exists_wgrow_endpoints {L : List (Sym2 V × ℝ)} {p : Sym2 V × ℝ}
    (hLp : IsWeightedGrowingTreeArrival (L ++ [p])) :
    ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (arrivalEdges L) ∧
      (arrivalEdges L = [] ∨ u ∈ activeVerts (arrivalEdges L)) := by
  have hgt : IsGrowingTreeArrival (arrivalEdges L ++ [p.1]) := by
    simpa [arrivalEdges_append, arrivalEdges_singleton] using hLp.growingTree
  by_cases hnil : arrivalEdges L = []
  · rw [hnil, List.nil_append] at hgt
    induction hp1 : p.1 using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        have := hgt.simple.not_isDiag s(u, v) (by simp [hp1])
        simpa [Sym2.mk_isDiag_iff] using this
      exact ⟨u, v, rfl, huv, by rw [hnil]; simp, Or.inl hnil⟩
  · have hpos : 0 < (arrivalEdges L).length := List.length_pos_iff.mpr hnil
    obtain ⟨u, v, heq, hu, hv⟩ := hgt.grow (arrivalEdges L).length hpos (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at heq
    rw [List.take_left] at hu hv
    exact ⟨u, v, heq, fun h ↦ hv (h ▸ hu), hv, Or.inr hu⟩

/-- Execute Algorithm 5 (`alg:FracMWM`) online on weighted edge-arrival prefix `L`. -/
noncomputable def growingTreeMWMRun [DecidableEq V] (L : List (Sym2 V × ℝ)) :
    GrowingTreeMWMState V := by
  classical
  exact L.foldl (fun st p ↦
    if h : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (arrivalEdges st.entries) ∧
        (arrivalEdges st.entries = [] ∨ u ∈ activeVerts (arrivalEdges st.entries)) then
      st.stepWith p h.choose h.choose_spec.choose
    else
      { st with entries := st.entries ++ [p] }) (GrowingTreeMWMState.empty V)

theorem growingTreeMWMRun_nil [DecidableEq V] :
    growingTreeMWMRun ([] : List (Sym2 V × ℝ)) = GrowingTreeMWMState.empty V := by rfl

theorem growingTreeMWMRun_entries [DecidableEq V] (L : List (Sym2 V × ℝ)) :
    (growingTreeMWMRun L).entries = L := by
  classical
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L p ih =>
    have hstep : growingTreeMWMRun (L ++ [p]) =
        (if h : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧
            v ∉ activeVerts (arrivalEdges (growingTreeMWMRun L).entries) ∧
            (arrivalEdges (growingTreeMWMRun L).entries = [] ∨
              u ∈ activeVerts (arrivalEdges (growingTreeMWMRun L).entries)) then
          (growingTreeMWMRun L).stepWith p h.choose h.choose_spec.choose
        else
          { growingTreeMWMRun L with entries := (growingTreeMWMRun L).entries ++ [p] }) := by
      unfold growingTreeMWMRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    split_ifs with h
    · unfold GrowingTreeMWMState.stepWith; dsimp only
      by_cases hcard : ((growingTreeMWMRun L).halfMatched.filter (h.choose ∈ ·)).card ≤ 1
      · rw [ite_eq_left hcard]; simp [ih]
      · rw [ite_eq_right hcard]
        cases minWeightEntry _
        · simp [ih]
        · dsimp only; split_ifs <;> simp [ih]
    · simp [ih]

theorem growingTreeMWMRun_append_step [DecidableEq V]
    {L : List (Sym2 V × ℝ)} {p : Sym2 V × ℝ}
    (hLp : IsWeightedGrowingTreeArrival (L ++ [p])) :
    ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (arrivalEdges L) ∧
      (arrivalEdges L = [] ∨ u ∈ activeVerts (arrivalEdges L)) ∧
      growingTreeMWMRun (L ++ [p]) = (growingTreeMWMRun L).stepWith p u v := by
  classical
  have heq_ent : (growingTreeMWMRun L).entries = L := growingTreeMWMRun_entries L
  have hex : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧
      v ∉ activeVerts (arrivalEdges (growingTreeMWMRun L).entries) ∧
      (arrivalEdges (growingTreeMWMRun L).entries = [] ∨
        u ∈ activeVerts (arrivalEdges (growingTreeMWMRun L).entries)) := by
    rw [heq_ent]; exact exists_wgrow_endpoints hLp
  have hrun_eq : growingTreeMWMRun (L ++ [p]) =
      (growingTreeMWMRun L).stepWith p hex.choose hex.choose_spec.choose := by
    have hfold : growingTreeMWMRun (L ++ [p]) =
        (if h : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧
            v ∉ activeVerts (arrivalEdges (growingTreeMWMRun L).entries) ∧
            (arrivalEdges (growingTreeMWMRun L).entries = [] ∨
              u ∈ activeVerts (arrivalEdges (growingTreeMWMRun L).entries)) then
          (growingTreeMWMRun L).stepWith p h.choose h.choose_spec.choose
        else
          { growingTreeMWMRun L with entries := (growingTreeMWMRun L).entries ++ [p] }) := by
      unfold growingTreeMWMRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold, dite_eq_left hex]
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.1,
    hex.choose_spec.choose_spec.2.1,
    by simpa [heq_ent] using hex.choose_spec.choose_spec.2.2.1,
    by simpa [heq_ent] using hex.choose_spec.choose_spec.2.2.2, hrun_eq⟩

/-- Fractional value assigned by Algorithm 5: `1/2` on `halfMatched` (`M_F`) and `0` elsewhere. -/
noncomputable def GrowingTreeMWMState.frac [DecidableEq V] (st : GrowingTreeMWMState V)
    (e : Sym2 V) : ℝ :=
  if e ∈ st.halfMatched then 1 / 2 else 0

/-- Structural, matching, and rooted-tree invariants maintained by Algorithm 5 (`alg:FracMWM`). -/
structure GrowingTreeMWMInv [DecidableEq V] (L : List (Sym2 V × ℝ))
    (st : GrowingTreeMWMState V) : Prop where
  /-- Recorded weighted entries equal the arrival prefix `L`. -/
  entries_eq : st.entries = L
  /-- First 1-bit matching `m0` is a valid edge matching. -/
  m0_match : IsEdgeMatching (arrivalEdges L) st.m0
  /-- Second 1-bit matching `m1` is a valid edge matching. -/
  m1_match : IsEdgeMatching (arrivalEdges L) st.m1
  /-- `m0` and `m1` are disjoint. -/
  m0_m1_disj : Disjoint st.m0 st.m1
  /-- `m0 ∪ m1 = halfMatched`. -/
  m0_m1_union : st.m0 ∪ st.m1 = st.halfMatched
  /-- Every parent link corresponds to an arrived edge with distinct endpoints. -/
  parent_edge : ∀ c p, st.parent c = some p → c ≠ p ∧ s(p, c) ∈ arrivalEdges L
  /-- Parent relation is asymmetric. -/
  parent_asymm : ∀ a b, st.parent a = some b → st.parent b ≠ some a
  /-- Inactive vertices have no parent. -/
  parent_inactive : ∀ w, w ∉ activeVerts (arrivalEdges L) → st.parent w = none
  /-- Child depth equals parent depth plus one. -/
  parent_depth : ∀ c p, st.parent c = some p → st.depth c = st.depth p + 1
  /-- Every arrived edge is oriented from parent to child. -/
  edge_oriented : ∀ e ∈ arrivalEdges L, ∃ p c, e = s(p, c) ∧ st.parent c = some p

private theorem halfMatched_deg_le_two [DecidableEq V] {L : List (Sym2 V × ℝ)}
    {st : GrowingTreeMWMState V} (hinv : GrowingTreeMWMInv L st) (w : V) :
    (st.halfMatched.filter (w ∈ ·)).card ≤ 2 := by
  have hsplit : st.halfMatched.filter (w ∈ ·) =
      st.m0.filter (w ∈ ·) ∪ st.m1.filter (w ∈ ·) := by
    rw [← hinv.m0_m1_union, Finset.filter_union]
  have hm_le1 : ∀ M : Finset (Sym2 V), IsEdgeMatching (arrivalEdges L) M →
      (M.filter (w ∈ ·)).card ≤ 1 := by
    intro M hM; rw [Finset.card_le_one]
    intro e₁ h1 e₂ h2; by_contra hne
    exact hM.disjoint e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne w
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (hm_le1 _ hinv.m0_match) (hm_le1 _ hinv.m1_match))

private theorem isEdgeMatching_insert_pair [DecidableEq V] {E : List (Sym2 V)}
    {M : Finset (Sym2 V)} {u v : V} (hM : IsEdgeMatching E M) (huv : u ≠ v)
    (hu : ∀ a ∈ M, u ∉ a) (hv : ∀ a ∈ M, v ∉ a) :
    IsEdgeMatching (E ++ [s(u, v)]) (insert s(u, v) M) :=
  isEdgeMatching_insert hM huv (vertMatched_eq_false_iff.mpr hu) (vertMatched_eq_false_iff.mpr hv)

theorem stepWith_preserves_mwm_inv [DecidableEq V]
    {L : List (Sym2 V × ℝ)} {p : Sym2 V × ℝ} {u v : V}
    (heq : p.1 = s(u, v)) (huv : u ≠ v) (hv : v ∉ activeVerts (arrivalEdges L))
    {st : GrowingTreeMWMState V} (hinv : GrowingTreeMWMInv L st) :
    GrowingTreeMWMInv (L ++ [p]) (st.stepWith p u v) ∧
    (st.stepWith p u v).halfMatched ⊆ insert p.1 st.halfMatched ∧
    (st.stepWith p u v).m0 ⊆ insert p.1 st.m0 ∧
    (st.stepWith p u v).m1 ⊆ insert p.1 st.m1 := by
  classical
  have hE_eq : arrivalEdges (L ++ [p]) = arrivalEdges L ++ [p.1] := by
    simp [arrivalEdges_append, arrivalEdges_singleton]
  have he_notL : p.1 ∉ arrivalEdges L := fun hm ↦
    hv (mem_activeVerts_iff.mpr ⟨p.1, hm, by rw [heq]; simp⟩)
  have hnot_m0 : p.1 ∉ st.m0 := fun hm ↦ he_notL (hinv.m0_match.mem_edges _ hm)
  have hnot_m1 : p.1 ∉ st.m1 := fun hm ↦ he_notL (hinv.m1_match.mem_edges _ hm)
  have hv_m0 : ∀ a ∈ st.m0, v ∉ a := fun a ha hva ↦
    hv (mem_activeVerts_iff.mpr ⟨a, hinv.m0_match.mem_edges a ha, hva⟩)
  have hv_m1 : ∀ a ∈ st.m1, v ∉ a := fun a ha hva ↦
    hv (mem_activeVerts_iff.mpr ⟨a, hinv.m1_match.mem_edges a ha, hva⟩)
  let par' : V → Option V := fun x ↦ if x = v then some u else st.parent x
  let dep' : V → ℕ := fun x ↦ if x = v then st.depth u + 1 else st.depth x
  have hpar_comm :
      (∀ c par, par' c = some par → c ≠ par ∧ s(par, c) ∈ arrivalEdges (L ++ [p])) ∧
      (∀ a b, par' a = some b → par' b ≠ some a) ∧
      (∀ w, w ∉ activeVerts (arrivalEdges (L ++ [p])) → par' w = none) ∧
      (∀ c par, par' c = some par → dep' c = dep' par + 1) ∧
      (∀ e ∈ arrivalEdges (L ++ [p]), ∃ par c, e = s(par, c) ∧ par' c = some par) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c par hcp; dsimp only [par'] at hcp
      by_cases hcv : c = v
      · subst hcv; simp only [↓reduceIte, Option.some.injEq] at hcp; subst hcp
        exact ⟨huv.symm, by rw [hE_eq, heq]; simp⟩
      · simp only [hcv, ↓reduceIte] at hcp
        obtain ⟨hne, hm⟩ := hinv.parent_edge c par hcp
        exact ⟨hne, by rw [hE_eq]; exact List.mem_append_left _ hm⟩
    · intro a b hab hba; dsimp only [par'] at hab hba
      by_cases hav : a = v
      · subst hav; simp only [↓reduceIte, Option.some.injEq] at hab
        rw [← hab] at hba
        simp only [huv, ↓reduceIte] at hba
        exact hv (mem_activeVerts_iff.mpr ⟨s(a, u), (hinv.parent_edge u a hba).2, by simp⟩)
      · simp only [hav, ↓reduceIte] at hab
        by_cases hbv : b = v
        · subst hbv
          exact hv (mem_activeVerts_iff.mpr ⟨s(b, a), (hinv.parent_edge a b hab).2, by simp⟩)
        · simp only [hbv, ↓reduceIte] at hba; exact hinv.parent_asymm a b hab hba
    · intro w hw
      have hwv : w ≠ v := fun h ↦ hw (mem_activeVerts_iff.mpr
        ⟨p.1, by rw [hE_eq]; simp, by rw [heq, h]; simp⟩)
      have hwL : w ∉ activeVerts (arrivalEdges L) := fun h ↦ by
        obtain ⟨a, ha, hwa⟩ := mem_activeVerts_iff.mp h
        exact hw (mem_activeVerts_iff.mpr ⟨a, by rw [hE_eq]; exact List.mem_append_left _ ha, hwa⟩)
      dsimp only [par']; rw [ite_eq_right hwv]; exact hinv.parent_inactive w hwL
    · intro c par hcp; dsimp only [par', dep'] at hcp ⊢
      by_cases hcv : c = v
      · subst hcv; simp only [↓reduceIte, Option.some.injEq] at hcp; subst hcp
        simp [huv]
      · simp only [hcv, ↓reduceIte] at hcp
        have hpv : par ≠ v := fun h ↦ by
          subst h; exact hv (mem_activeVerts_iff.mpr
            ⟨s(par, c), (hinv.parent_edge c par hcp).2, by simp⟩)
        simp only [hcv, hpv, ↓reduceIte]; exact hinv.parent_depth c par hcp
    · intro e he; rw [hE_eq] at he
      rcases List.mem_append.mp he with heL | heS
      · obtain ⟨par, c, rfl, hcp⟩ := hinv.edge_oriented e heL
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive c hv] at hcp; simp at hcp
        exact ⟨par, c, rfl, by dsimp only [par']; rw [ite_eq_right hcv]; exact hcp⟩
      · rw [List.mem_singleton.mp heS, heq]
        exact ⟨u, v, rfl, by dsimp only [par']; rw [ite_eq_left rfl]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpar_comm
  set S := st.halfMatched.filter (u ∈ ·)
  unfold GrowingTreeMWMState.stepWith
  dsimp only
  by_cases hcard : S.card ≤ 1
  · rw [ite_eq_left hcard]
    by_cases hm1u : ∃ a ∈ st.m1, u ∈ a
    · have hm0u : ∀ a ∈ st.m0, u ∉ a := by
        intro a ha hua
        obtain ⟨b, hb1, hub⟩ := hm1u
        have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hinv.m0_m1_disj ha (h ▸ hb1)
        have haS : a ∈ S := Finset.mem_filter.mpr
          ⟨hinv.m0_m1_union ▸ Finset.mem_union_left _ ha, hua⟩
        have hbS : b ∈ S := Finset.mem_filter.mpr
          ⟨hinv.m0_m1_union ▸ Finset.mem_union_right _ hb1, hub⟩
        have h2c : 2 ≤ S.card := by
          have : ({a, b} : Finset (Sym2 V)) ⊆ S := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact haS
            · rw [Finset.mem_singleton.mp hx2]; exact hbS
          calc 2 = ({a, b} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
            _ ≤ S.card := Finset.card_le_card this
        omega
      refine ⟨⟨by simp [hinv.entries_eq], ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩,
        Finset.Subset.rfl, ?_, ?_⟩
      · dsimp only; rw [ite_eq_left hm1u, hE_eq, heq]
        exact isEdgeMatching_insert_pair hinv.m0_match huv hm0u hv_m0
      · dsimp only; rw [ite_eq_left hm1u, hE_eq]
        exact hinv.m1_match.mono fun _ ha ↦ List.mem_append_left _ ha
      · dsimp only; rw [ite_eq_left hm1u, ite_eq_left hm1u]
        exact Finset.disjoint_insert_left.mpr ⟨hnot_m1, hinv.m0_m1_disj⟩
      · dsimp only; rw [ite_eq_left hm1u, ite_eq_left hm1u, Finset.insert_union, hinv.m0_m1_union]
      · dsimp only; rw [ite_eq_left hm1u]
      · dsimp only; rw [ite_eq_left hm1u]; exact Finset.subset_insert _ _
    · push Not at hm1u
      refine ⟨⟨by simp [hinv.entries_eq], ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩,
        Finset.Subset.rfl, ?_, ?_⟩
      · dsimp only; rw [ite_eq_right (by push Not; exact hm1u), hE_eq]
        exact hinv.m0_match.mono fun _ ha ↦ List.mem_append_left _ ha
      · dsimp only; rw [ite_eq_right (by push Not; exact hm1u), hE_eq, heq]
        exact isEdgeMatching_insert_pair hinv.m1_match huv hm1u hv_m1
      · dsimp only
        rw [ite_eq_right (by push Not; exact hm1u), ite_eq_right (by push Not; exact hm1u)]
        exact Finset.disjoint_insert_right.mpr ⟨hnot_m0, hinv.m0_m1_disj⟩
      · dsimp only
        rw [ite_eq_right (by push Not; exact hm1u), ite_eq_right (by push Not; exact hm1u),
          Finset.union_insert, hinv.m0_m1_union]
      · dsimp only; rw [ite_eq_right (by push Not; exact hm1u)]; exact Finset.subset_insert _ _
      · dsimp only; rw [ite_eq_right (by push Not; exact hm1u)]
  · rw [ite_eq_right hcard]
    cases hmin : minWeightEntry (st.entries.filter (fun q ↦ q.1 ∈ S)) with
    | none =>
      exact ⟨⟨by simp [hinv.entries_eq],
        hinv.m0_match.mono fun _ ha ↦ by rw [hE_eq]; exact List.mem_append_left _ ha,
        hinv.m1_match.mono fun _ ha ↦ by rw [hE_eq]; exact List.mem_append_left _ ha,
        hinv.m0_m1_disj, hinv.m0_m1_union, h1, h2, h3, h4, h5⟩,
        Finset.subset_insert _ _, Finset.subset_insert _ _, Finset.subset_insert _ _⟩
    | some q =>
      dsimp only
      have hq_mem : q ∈ st.entries.filter (fun r ↦ r.1 ∈ S) := (minWeightEntry_spec hmin).1
      have hqS : q.1 ∈ S := by simpa using (List.mem_filter.mp hq_mem).2
      have hq_hm : q.1 ∈ st.halfMatched := (Finset.mem_filter.mp hqS).1
      have hu_q : u ∈ q.1 := (Finset.mem_filter.mp hqS).2
      by_cases hlt : q.2 < p.2
      · rw [ite_eq_left hlt]
        by_cases hq0 : q.1 ∈ st.m0
        · have hm0_u : ∀ a ∈ st.m0.erase q.1, u ∉ a := fun a ha hua ↦
            hinv.m0_match.disjoint a (Finset.mem_erase.mp ha).2 q.1 hq0
              (Finset.mem_erase.mp ha).1 u hua hu_q
          have hq1_not : q.1 ∉ st.m1 := Finset.disjoint_left.mp hinv.m0_m1_disj hq0
          refine ⟨⟨by simp [hinv.entries_eq], ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩,
            Finset.insert_subset_insert _ (Finset.erase_subset _ _), ?_, ?_⟩
          · dsimp only; rw [ite_eq_left hq0, hE_eq, heq]
            exact isEdgeMatching_insert_pair (hinv.m0_match.subset (Finset.erase_subset _ _)) huv
              hm0_u fun a ha ↦ hv_m0 a (Finset.mem_of_mem_erase ha)
          · dsimp only; rw [ite_eq_left hq0, hE_eq]
            exact hinv.m1_match.mono fun _ ha ↦ List.mem_append_left _ ha
          · dsimp only; rw [ite_eq_left hq0, ite_eq_left hq0]
            exact Finset.disjoint_insert_left.mpr
              ⟨hnot_m1, hinv.m0_m1_disj.mono_left (Finset.erase_subset _ _)⟩
          · dsimp only; rw [ite_eq_left hq0, ite_eq_left hq0, Finset.insert_union]
            congr 1; ext a; simp only [Finset.mem_union, Finset.mem_erase, ← hinv.m0_m1_union]
            constructor
            · rintro (⟨hne, h0⟩ | h1')
              · exact ⟨hne, Or.inl h0⟩
              · exact ⟨fun h ↦ hq1_not (h ▸ h1'), Or.inr h1'⟩
            · rintro ⟨hne, h0 | h1'⟩
              · exact Or.inl ⟨hne, h0⟩
              · exact Or.inr h1'
          · dsimp only; rw [ite_eq_left hq0]
            exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
          · dsimp only; rw [ite_eq_left hq0]; exact Finset.subset_insert _ _
        · have hq1 : q.1 ∈ st.m1 := by
            rw [← hinv.m0_m1_union, Finset.mem_union] at hq_hm; exact hq_hm.resolve_left hq0
          have hm1_u : ∀ a ∈ st.m1.erase q.1, u ∉ a := fun a ha hua ↦
            hinv.m1_match.disjoint a (Finset.mem_erase.mp ha).2 q.1 hq1
              (Finset.mem_erase.mp ha).1 u hua hu_q
          refine ⟨⟨by simp [hinv.entries_eq], ?_, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩,
            Finset.insert_subset_insert _ (Finset.erase_subset _ _), ?_, ?_⟩
          · dsimp only; rw [ite_eq_right hq0, hE_eq]
            exact hinv.m0_match.mono fun _ ha ↦ List.mem_append_left _ ha
          · dsimp only; rw [ite_eq_right hq0, hE_eq, heq]
            exact isEdgeMatching_insert_pair (hinv.m1_match.subset (Finset.erase_subset _ _)) huv
              hm1_u fun a ha ↦ hv_m1 a (Finset.mem_of_mem_erase ha)
          · dsimp only; rw [ite_eq_right hq0, ite_eq_right hq0]
            exact Finset.disjoint_insert_right.mpr
              ⟨hnot_m0, hinv.m0_m1_disj.mono_right (Finset.erase_subset _ _)⟩
          · dsimp only; rw [ite_eq_right hq0, ite_eq_right hq0, Finset.union_insert]
            congr 1; ext a; simp only [Finset.mem_union, Finset.mem_erase, ← hinv.m0_m1_union]
            constructor
            · rintro (h0 | ⟨hne, h1'⟩)
              · exact ⟨fun h ↦ hq0 (h ▸ h0), Or.inl h0⟩
              · exact ⟨hne, Or.inr h1'⟩
            · rintro ⟨hne, h0 | h1'⟩
              · exact Or.inl h0
              · exact Or.inr ⟨hne, h1'⟩
          · dsimp only; rw [ite_eq_right hq0]; exact Finset.subset_insert _ _
          · dsimp only; rw [ite_eq_right hq0]
            exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
      · rw [ite_eq_right hlt]
        exact ⟨⟨by simp [hinv.entries_eq],
          hinv.m0_match.mono fun _ ha ↦ by rw [hE_eq]; exact List.mem_append_left _ ha,
          hinv.m1_match.mono fun _ ha ↦ by rw [hE_eq]; exact List.mem_append_left _ ha,
          hinv.m0_m1_disj, hinv.m0_m1_union, h1, h2, h3, h4, h5⟩,
          Finset.subset_insert _ _, Finset.subset_insert _ _, Finset.subset_insert _ _⟩

theorem growingTreeMWMRun_inv [DecidableEq V] :
    ∀ L : List (Sym2 V × ℝ), IsWeightedGrowingTreeArrival L →
      GrowingTreeMWMInv L (growingTreeMWMRun L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    rw [growingTreeMWMRun_nil]
    refine ⟨rfl,
      ⟨fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
        fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
        fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h⟩,
      ⟨fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
        fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
        fun _ h ↦ by simp [GrowingTreeMWMState.empty] at h⟩,
      by simp [GrowingTreeMWMState.empty], by simp [GrowingTreeMWMState.empty],
      fun _ _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
      fun _ _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
      fun _ _ ↦ rfl,
      fun _ _ h ↦ by simp [GrowingTreeMWMState.empty] at h,
      fun _ h ↦ by simp at h⟩
  | append_singleton L p ih =>
    intro hLp
    have hinv := ih hLp.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, _, hrun_eq⟩ := growingTreeMWMRun_append_step hLp
    rw [hrun_eq]
    exact (stepWith_preserves_mwm_inv heq huv hv hinv).1

/-- Algorithm 5 (`alg:FracMWM`, `main.tex:925-941`) packaged as a `WeightedFracOnlineAlg` on
Growing Trees. -/
noncomputable def growingTreeMWMFracAlg [DecidableEq V] :
    WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival where
  frac L := (growingTreeMWMRun L).frac
  feasible L hL := by
    have hinv := growingTreeMWMRun_inv L hL
    refine ⟨fun e ↦ by unfold GrowingTreeMWMState.frac; split_ifs <;> norm_num,
      fun e he ↦ by
        unfold GrowingTreeMWMState.frac
        rw [ite_eq_right]
        intro hm
        rw [← hinv.m0_m1_union, Finset.mem_union] at hm
        rcases hm with h0 | h1
        · exact he (hinv.m0_match.mem_edges e h0)
        · exact he (hinv.m1_match.mem_edges e h1),
      fun w ↦ ?_⟩
    rw [incidentSum_eq_sum]
    have hsub : (arrivalEdges L).toFinset.filter (w ∈ ·) ∩ (growingTreeMWMRun L).halfMatched ⊆
        (growingTreeMWMRun L).halfMatched.filter (w ∈ ·) := fun a ha ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ha).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2⟩
    have hrew : ∑ e ∈ (arrivalEdges L).toFinset.filter (w ∈ ·), (growingTreeMWMRun L).frac e =
        ∑ e ∈ (arrivalEdges L).toFinset.filter (w ∈ ·) ∩ (growingTreeMWMRun L).halfMatched,
          (1 / 2 : ℝ) := by
      calc ∑ e ∈ (arrivalEdges L).toFinset.filter (w ∈ ·), (growingTreeMWMRun L).frac e
          = ∑ e ∈ (arrivalEdges L).toFinset.filter (w ∈ ·) ∩ (growingTreeMWMRun L).halfMatched,
              (growingTreeMWMRun L).frac e := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun e he hnot ↦ ?_
            have hnm : e ∉ (growingTreeMWMRun L).halfMatched := fun hm ↦
              hnot (Finset.mem_inter.mpr ⟨he, hm⟩)
            unfold GrowingTreeMWMState.frac; rw [ite_eq_right hnm]
        _ = ∑ e ∈ (arrivalEdges L).toFinset.filter (w ∈ ·) ∩ (growingTreeMWMRun L).halfMatched,
              (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            unfold GrowingTreeMWMState.frac; rw [ite_eq_left (Finset.mem_inter.mp he).2]
    rw [hrew, Finset.sum_const, nsmul_eq_mul]
    have hle2 : ((arrivalEdges L).toFinset.filter (w ∈ ·) ∩
        (growingTreeMWMRun L).halfMatched).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (halfMatched_deg_le_two hinv w)
    have hle2' : (((arrivalEdges L).toFinset.filter (w ∈ ·) ∩
        (growingTreeMWMRun L).halfMatched).card : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith
  disposal L p hLp e he := by
    have hinv := growingTreeMWMRun_inv L hLp.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, _, hrun_eq⟩ := growingTreeMWMRun_append_step hLp
    have hsub := (stepWith_preserves_mwm_inv heq huv hv hinv).2.1
    rw [hrun_eq]
    have hne : e ≠ p.1 := fun h ↦ hv (mem_activeVerts_iff.mpr ⟨e, he, by rw [h, heq]; simp⟩)
    unfold GrowingTreeMWMState.frac
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      rcases Finset.mem_insert.mp (hsub h1) with rfl | hm
      · exact hne rfl
      · exact h2 hm
    · norm_num
    · exact le_rfl

private theorem minWeightEntry_sameOrder {L₁ L₂ : List (Sym2 V × ℝ)}
    (hsame : SameWeightOrder L₁ L₂) (P : Sym2 V → Bool) :
    (minWeightEntry (L₁.filter (fun p ↦ P p.1))).map Prod.fst =
      (minWeightEntry (L₂.filter (fun p ↦ P p.1))).map Prod.fst ∧
    ∀ p₁ p₂, minWeightEntry (L₁.filter (fun p ↦ P p.1)) = some p₁ →
      minWeightEntry (L₂.filter (fun p ↦ P p.1)) = some p₂ →
      ∃ idx < L₁.length, L₁[idx]? = some p₁ ∧ L₂[idx]? = some p₂ := by
  classical
  have hlen := hsame.length_eq
  have hedges := hsame.edges_eq
  have hedge_at : ∀ i (h1 : i < L₁.length) (h2 : i < L₂.length), L₁[i].1 = L₂[i].1 := by
    intro i h1 h2
    have := congrArg (fun l ↦ l[i]?) hedges
    rw [arrivalEdges_eq_map, arrivalEdges_eq_map] at this
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at this
    exact this
  have hlt_iff : ∀ i j (hi1 : i < L₁.length) (hj1 : j < L₁.length)
      (hi2 : i < L₂.length) (hj2 : j < L₂.length),
      L₁[i].2 < L₁[j].2 ↔ L₂[i].2 < L₂[j].2 := by
    intro i j hi1 hj1 hi2 hj2
    have h1 := hsame.order_iff i j hi1 hj1 hi2 hj2
    have h2 := hsame.order_iff j i hj1 hi1 hj2 hi2
    constructor <;> intro hlt
    · exact lt_of_le_of_ne (h1.mp (le_of_lt hlt)) fun heq ↦
        not_le_of_gt hlt (h2.mpr (le_of_eq heq.symm))
    · exact lt_of_le_of_ne (h1.mpr (le_of_lt hlt)) fun heq ↦
        not_le_of_gt hlt (h2.mp (le_of_eq heq.symm))
  suffices ∀ k (hk1 : k ≤ L₁.length) (hk2 : k ≤ L₂.length),
      (minWeightEntry ((L₁.take k).filter (fun p ↦ P p.1)) = none ∧
        minWeightEntry ((L₂.take k).filter (fun p ↦ P p.1)) = none) ∨
      ∃ idx, ∃ hidx : idx < k,
        minWeightEntry ((L₁.take k).filter (fun p ↦ P p.1)) =
          some (L₁[idx]'(lt_of_lt_of_le hidx hk1)) ∧
        minWeightEntry ((L₂.take k).filter (fun p ↦ P p.1)) =
          some (L₂[idx]'(lt_of_lt_of_le hidx hk2)) by
    rcases this L₁.length le_rfl (by omega) with ⟨h1, h2⟩ | ⟨idx, hidx, h1, h2⟩
    · rw [List.take_length] at h1; simp only [hlen, List.take_length] at h2
      exact ⟨by rw [h1, h2], fun _ _ hp1 _ ↦ by rw [h1] at hp1; simp at hp1⟩
    · rw [List.take_length] at h1; simp only [hlen, List.take_length] at h2
      refine ⟨?_, fun p₁ p₂ hp1 hp2 ↦ ?_⟩
      · rw [h1, h2]; simp [hedge_at idx hidx (by omega)]
      · rw [h1] at hp1; rw [h2] at hp2
        injection hp1 with e1; injection hp2 with e2
        exact ⟨idx, hidx, by rw [List.getElem?_eq_getElem hidx, e1],
          by rw [List.getElem?_eq_getElem (by omega), e2]⟩
  intro k
  induction k with
  | zero => intro _ _; exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk1 hk2
    have htake1 : L₁.take (k + 1) = L₁.take k ++ [L₁[k]'(by omega)] :=
      List.take_succ_eq_append_getElem _
    have htake2 : L₂.take (k + 1) = L₂.take k ++ [L₂[k]'(by omega)] :=
      List.take_succ_eq_append_getElem _
    rw [htake1, htake2, List.filter_append, List.filter_append]
    have hek : L₁[k].1 = L₂[k].1 := hedge_at k (by omega) (by omega)
    rcases ih (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨idx, hidx, hs1, hs2⟩
    · by_cases hPk : P L₁[k].1 = true
      · have hPk2 : P L₂[k].1 = true := hek ▸ hPk
        right; refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
        · unfold minWeightEntry at hn1 ⊢
          rw [List.foldl_append, hn1, List.filter_cons_of_pos (by simp [hPk]), List.filter_nil,
            List.foldl_cons, List.foldl_nil]
        · unfold minWeightEntry at hn2 ⊢
          rw [List.foldl_append, hn2, List.filter_cons_of_pos (by simp [hPk2]), List.filter_nil,
            List.foldl_cons, List.foldl_nil]
      · have hPk1 : P L₁[k].1 = false := Bool.eq_false_iff.mpr hPk
        have hPk2 : P L₂[k].1 = false := hek ▸ hPk1
        left; constructor
        · unfold minWeightEntry at hn1 ⊢
          rw [List.foldl_append, hn1, List.filter_cons_of_neg (by simp [hPk1]), List.filter_nil,
            List.foldl_nil]
        · unfold minWeightEntry at hn2 ⊢
          rw [List.foldl_append, hn2, List.filter_cons_of_neg (by simp [hPk2]), List.filter_nil,
            List.foldl_nil]
    · by_cases hPk : P L₁[k].1 = true
      · have hPk2 : P L₂[k].1 = true := hek ▸ hPk
        have hlt_eq := hlt_iff k idx (by omega) (by omega) (by omega) (by omega)
        by_cases hless : L₁[k].2 < L₁[idx].2
        · right; refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
          · unfold minWeightEntry at hs1 ⊢
            rw [List.foldl_append, hs1, List.filter_cons_of_pos (by simp [hPk]), List.filter_nil,
              List.foldl_cons, List.foldl_nil]; dsimp only; rw [ite_eq_left hless]
          · unfold minWeightEntry at hs2 ⊢
            rw [List.foldl_append, hs2, List.filter_cons_of_pos (by simp [hPk2]), List.filter_nil,
              List.foldl_cons, List.foldl_nil]; dsimp only; rw [ite_eq_left (hlt_eq.mp hless)]
        · right; refine ⟨idx, Nat.lt_succ_of_lt hidx, ?_, ?_⟩
          · unfold minWeightEntry at hs1 ⊢
            rw [List.foldl_append, hs1, List.filter_cons_of_pos (by simp [hPk]), List.filter_nil,
              List.foldl_cons, List.foldl_nil]; dsimp only; rw [ite_eq_right hless]
          · unfold minWeightEntry at hs2 ⊢
            rw [List.foldl_append, hs2, List.filter_cons_of_pos (by simp [hPk2]), List.filter_nil,
              List.foldl_cons, List.foldl_nil]
            dsimp only; rw [ite_eq_right (fun h ↦ hless (hlt_eq.mpr h))]
      · have hPk1 : P L₁[k].1 = false := Bool.eq_false_iff.mpr hPk
        have hPk2 : P L₂[k].1 = false := hek ▸ hPk1
        right; refine ⟨idx, Nat.lt_succ_of_lt hidx, ?_, ?_⟩
        · unfold minWeightEntry at hs1 ⊢
          rw [List.foldl_append, hs1, List.filter_cons_of_neg (by simp [hPk1]), List.filter_nil,
            List.foldl_nil]
        · unfold minWeightEntry at hs2 ⊢
          rw [List.foldl_append, hs2, List.filter_cons_of_neg (by simp [hPk2]), List.filter_nil,
            List.foldl_nil]

theorem growingTreeMWMRun_ordinal [DecidableEq V] :
    ∀ L₁ L₂ : List (Sym2 V × ℝ),
      IsWeightedGrowingTreeArrival L₁ → IsWeightedGrowingTreeArrival L₂ →
      SameWeightOrder L₁ L₂ →
      (growingTreeMWMRun L₁).halfMatched = (growingTreeMWMRun L₂).halfMatched ∧
      (growingTreeMWMRun L₁).m0 = (growingTreeMWMRun L₂).m0 ∧
      (growingTreeMWMRun L₁).m1 = (growingTreeMWMRun L₂).m1 := by
  classical
  intro L₁
  induction L₁ using List.reverseRecOn with
  | nil =>
    intro L₂ _ _ hsame
    have hnil2 : L₂ = [] := List.length_eq_zero_iff.mp hsame.length_eq.symm
    subst hnil2; exact ⟨rfl, rfl, rfl⟩
  | append_singleton pre₁ p₁ ih =>
    intro L₂ h1 h2 hsame
    cases L₂ using List.reverseRecOn with
    | nil => have := hsame.length_eq; simp at this
    | append_singleton pre₂ p₂ =>
      have hlen_p : pre₁.length = pre₂.length := by have := hsame.length_eq; simpa using this
      have htake1 : (pre₁ ++ [p₁]).take pre₁.length = pre₁ := List.take_left
      have htake2 : (pre₂ ++ [p₂]).take pre₁.length = pre₂ := by rw [hlen_p]; exact List.take_left
      have hpre1 : IsWeightedGrowingTreeArrival pre₁ := htake1 ▸ h1.take pre₁.length
      have hpre2 : IsWeightedGrowingTreeArrival pre₂ := htake2 ▸ h2.take pre₁.length
      have hsame_pre : SameWeightOrder pre₁ pre₂ := htake1 ▸ htake2 ▸ hsame.take pre₁.length
      obtain ⟨ih_hm, ih_m0, ih_m1⟩ := ih pre₂ hpre1 hpre2 hsame_pre
      have hedges_pre : arrivalEdges pre₁ = arrivalEdges pre₂ := hsame_pre.edges_eq
      have hp_eq : p₁.1 = p₂.1 := by
        have hfull := hsame.edges_eq
        rw [arrivalEdges_append, arrivalEdges_append, hedges_pre] at hfull
        simpa [arrivalEdges_singleton] using List.append_cancel_left hfull
      have he1 : (growingTreeMWMRun pre₁).entries = pre₁ := growingTreeMWMRun_entries pre₁
      have he2 : (growingTreeMWMRun pre₂).entries = pre₂ := growingTreeMWMRun_entries pre₂
      obtain ⟨u₁, v₁, heq1, huv1, hv1, hu1, hr1⟩ := growingTreeMWMRun_append_step h1
      obtain ⟨u₂, v₂, heq2, huv2, hv2, hu2, hr2⟩ := growingTreeMWMRun_append_step h2
      rw [hr1, hr2]
      by_cases hnil : arrivalEdges pre₁ = []
      · have hnil2 : arrivalEdges pre₂ = [] := hedges_pre.symm.trans hnil
        have hpre1_nil : pre₁ = [] := List.map_eq_nil_iff.mp (arrivalEdges_eq_map pre₁ ▸ hnil)
        have hpre2_nil : pre₂ = [] := List.map_eq_nil_iff.mp (arrivalEdges_eq_map pre₂ ▸ hnil2)
        subst hpre1_nil; subst hpre2_nil
        simp [growingTreeMWMRun_nil, GrowingTreeMWMState.stepWith, GrowingTreeMWMState.empty, hp_eq]
      · have hu1A : u₁ ∈ activeVerts (arrivalEdges pre₁) := hu1.resolve_left hnil
        have hu2A : u₂ ∈ activeVerts (arrivalEdges pre₁) :=
          hedges_pre ▸ hu2.resolve_left (hedges_pre ▸ hnil)
        have hv1N : v₁ ∉ activeVerts (arrivalEdges pre₁) := hv1
        have hv2N : v₂ ∉ activeVerts (arrivalEdges pre₁) := hedges_pre ▸ hv2
        have hu_eq : u₁ = u₂ := by
          have hs : s(u₁, v₁) = s(u₂, v₂) := heq1.symm.trans (hp_eq.trans heq2)
          rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h1', h2'⟩
          · exact h
          · exact absurd (h1' ▸ hu1A) hv2N
        subst hu_eq
        unfold GrowingTreeMWMState.stepWith
        dsimp only
        rw [ih_hm, ih_m0, ih_m1, hp_eq, he1, he2]
        by_cases hcard : ((growingTreeMWMRun pre₂).halfMatched.filter (u₁ ∈ ·)).card ≤ 1
        · rw [ite_eq_left hcard, ite_eq_left hcard]
          exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right hcard, ite_eq_right hcard]
          set S := (growingTreeMWMRun pre₂).halfMatched.filter (u₁ ∈ ·)
          have hmin_ord := minWeightEntry_sameOrder hsame_pre (fun e ↦ decide (e ∈ S))
          cases hm1 : minWeightEntry (pre₁.filter (fun q ↦ q.1 ∈ S)) with
          | none =>
            have hm2 : minWeightEntry (pre₂.filter (fun q ↦ q.1 ∈ S)) = none := by
              have h1' := hmin_ord.1
              simpa [hm1] using h1'.symm
            rw [hm2]; exact ⟨rfl, rfl, rfl⟩
          | some q₁ =>
            cases hm2 : minWeightEntry (pre₂.filter (fun q ↦ q.1 ∈ S)) with
            | none =>
              have h1' := hmin_ord.1
              simp [hm1, hm2] at h1'
            | some q₂ =>
              have hq1_eq : q₁.1 = q₂.1 := by
                have h1' := hmin_ord.1
                simpa [hm1, hm2] using h1'
              obtain ⟨idx, hidx, hq1_at, hq2_at⟩ := hmin_ord.2 q₁ q₂
                (by simpa using hm1) (by simpa using hm2)
              have hlt_iff : q₁.2 < p₁.2 ↔ q₂.2 < p₂.2 := by
                have hi1 : idx < (pre₁ ++ [p₁]).length := by simp; omega
                have hj1 : pre₁.length < (pre₁ ++ [p₁]).length := by simp
                have hi2 : idx < (pre₂ ++ [p₂]).length := by simp; omega
                have hj2 : pre₁.length < (pre₂ ++ [p₂]).length := by simp; omega
                have hle1 := hsame.order_iff idx pre₁.length hi1 hj1 hi2 hj2
                have hle2 := hsame.order_iff pre₁.length idx hj1 hi1 hj2 hi2
                have hL1i : (pre₁ ++ [p₁])[idx] = q₁ := by
                  rw [List.getElem_append_left hidx]
                  have := List.getElem?_eq_getElem hidx; rw [hq1_at] at this
                  exact Option.some.inj this.symm
                have hL2i : (pre₂ ++ [p₂])[idx]'(by simp; omega) = q₂ := by
                  rw [List.getElem_append_left (by omega)]
                  have := List.getElem?_eq_getElem (by omega : idx < pre₂.length)
                  rw [hq2_at] at this; exact Option.some.inj this.symm
                have hL1j : (pre₁ ++ [p₁])[pre₁.length] = p₁ := by simp
                have hL2j : (pre₂ ++ [p₂])[pre₁.length]'(by simp; omega) = p₂ := by
                  simp [hlen_p]
                rw [hL1i, hL2i, hL1j, hL2j] at hle1 hle2
                constructor <;> intro hlt
                · exact lt_of_le_of_ne (hle1.mp (le_of_lt hlt)) fun heq ↦
                    not_le_of_gt hlt (hle2.mpr (le_of_eq heq.symm))
                · exact lt_of_le_of_ne (hle1.mpr (le_of_lt hlt)) fun heq ↦
                    not_le_of_gt hlt (hle2.mp (le_of_eq heq.symm))
              dsimp only
              by_cases hlt1 : q₁.2 < p₁.2
              · rw [ite_eq_left hlt1, ite_eq_left (hlt_iff.mp hlt1), hq1_eq]
                exact ⟨rfl, rfl, rfl⟩
              · rw [ite_eq_right hlt1, ite_eq_right (fun h ↦ hlt1 (hlt_iff.mpr h))]
                exact ⟨rfl, rfl, rfl⟩

theorem growingTreeMWMFracAlg_isOrdinal [DecidableEq V] :
    (growingTreeMWMFracAlg (V := V)).IsOrdinal := by
  rw [WeightedFracOnlineAlg.isOrdinal_iff]
  intro L₁ L₂ h1 h2 hsame
  funext e
  change (growingTreeMWMRun L₁).frac e = (growingTreeMWMRun L₂).frac e
  unfold GrowingTreeMWMState.frac
  rw [(growingTreeMWMRun_ordinal L₁ L₂ h1 h2 hsame).1]

/-! #### Section 6.1.1: 1-Bit-of-Randomness Implementation (`main.tex:1011-1018`) -/

/-- First deterministic ordinal matching algorithm (`m0`) in the Section 6.1.1 1-bit
decomposition of Algorithm 5. -/
noncomputable def growingTreeMWMDet0 [DecidableEq V] :
    WeightedDetOnlineAlg V IsWeightedGrowingTreeArrival where
  run L := (growingTreeMWMRun L).m0
  run_nil := rfl
  matching L hL := (growingTreeMWMRun_inv L hL).m0_match
  disposal L p hLp := by
    have hinv := growingTreeMWMRun_inv L hLp.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, _, hrun⟩ := growingTreeMWMRun_append_step hLp
    rw [hrun]
    exact (stepWith_preserves_mwm_inv heq huv hv hinv).2.2.1

/-- Second deterministic ordinal matching algorithm (`m1`) in the Section 6.1.1 1-bit
decomposition of Algorithm 5. -/
noncomputable def growingTreeMWMDet1 [DecidableEq V] :
    WeightedDetOnlineAlg V IsWeightedGrowingTreeArrival where
  run L := (growingTreeMWMRun L).m1
  run_nil := rfl
  matching L hL := (growingTreeMWMRun_inv L hL).m1_match
  disposal L p hLp := by
    have hinv := growingTreeMWMRun_inv L hLp.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, _, hrun⟩ := growingTreeMWMRun_append_step hLp
    rw [hrun]
    exact (stepWith_preserves_mwm_inv heq huv hv hinv).2.2.2

theorem growingTreeMWMDet0_isOrdinal [DecidableEq V] :
    (growingTreeMWMDet0 (V := V)).IsOrdinal := by
  rw [WeightedDetOnlineAlg.isOrdinal_iff]
  intro L₁ L₂ h1 h2 hsame
  exact (growingTreeMWMRun_ordinal L₁ L₂ h1 h2 hsame).2.1

theorem growingTreeMWMDet1_isOrdinal [DecidableEq V] :
    (growingTreeMWMDet1 (V := V)).IsOrdinal := by
  rw [WeightedDetOnlineAlg.isOrdinal_iff]
  intro L₁ L₂ h1 h2 hsame
  exact (growingTreeMWMRun_ordinal L₁ L₂ h1 h2 hsame).2.2

/-- Section 6.1.1 1-bit-of-randomness algorithm (`main.tex:1011-1018`): flip a single fair coin
up front and run either `growingTreeMWMDet0` (`m0`) or `growingTreeMWMDet1` (`m1`). -/
noncomputable def growingTreeMWMOneBitAlg [DecidableEq V] :
    WeightedDistDetOnlineAlg V IsWeightedGrowingTreeArrival :=
  (coinPMF (1 / 2)).map (fun b ↦ if b then growingTreeMWMDet0 else growingTreeMWMDet1)

theorem growingTreeMWMOneBitAlg_support [DecidableEq V] :
    (growingTreeMWMOneBitAlg (V := V)).support ⊆
      {growingTreeMWMDet0 (V := V), growingTreeMWMDet1 (V := V)} := by
  intro A hA
  unfold growingTreeMWMOneBitAlg at hA
  rw [PMF.mem_support_map_iff] at hA
  obtain ⟨b, _, rfl⟩ := hA
  cases b <;> simp

theorem growingTreeMWMOneBitAlg_isOrdinal [DecidableEq V] :
    (growingTreeMWMOneBitAlg (V := V)).IsOrdinal := by
  rw [WeightedDistDetOnlineAlg.isOrdinal_iff]
  intro A hA
  rcases growingTreeMWMOneBitAlg_support hA with rfl | rfl
  · exact growingTreeMWMDet0_isOrdinal
  · exact growingTreeMWMDet1_isOrdinal

theorem growingTreeMWMOneBitAlg_marginal [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) (e : Sym2 V) :
    edgeProb ((growingTreeMWMOneBitAlg (V := V)).map (·.run L)) e =
      (growingTreeMWMFracAlg (V := V)).frac L e := by
  have hinv := growingTreeMWMRun_inv L hL
  rw [edgeProb_eq_toOuterMeasure]
  unfold growingTreeMWMOneBitAlg
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    tsum_fintype, Fintype.sum_bool]
  let S : Set Bool := {b : Bool | e ∈ (if b then growingTreeMWMDet0 else
    growingTreeMWMDet1).run L}
  change (Set.indicator S (coinPMF (1 / 2)) true +
    Set.indicator S (coinPMF (1 / 2)) false).toReal =
    (growingTreeMWMRun L).frac e
  unfold GrowingTreeMWMState.frac
  by_cases hm0 : e ∈ (growingTreeMWMRun L).m0
  · have hm1 : e ∉ (growingTreeMWMRun L).m1 := Finset.disjoint_left.mp hinv.m0_m1_disj hm0
    have hhm : e ∈ (growingTreeMWMRun L).halfMatched :=
      hinv.m0_m1_union ▸ Finset.mem_union_left _ hm0
    have ht : true ∈ S := hm0
    have hf : false ∉ S := hm1
    rw [ite_eq_left hhm, Set.indicator_of_mem ht, Set.indicator_of_notMem hf, add_zero]
    exact coinPMF_true_toReal (by norm_num) (by norm_num)
  · by_cases hm1 : e ∈ (growingTreeMWMRun L).m1
    · have hhm : e ∈ (growingTreeMWMRun L).halfMatched :=
        hinv.m0_m1_union ▸ Finset.mem_union_right _ hm1
      have ht : true ∉ S := hm0
      have hf : false ∈ S := hm1
      rw [ite_eq_left hhm, Set.indicator_of_notMem ht, Set.indicator_of_mem hf, zero_add]
      rw [coinPMF_false_toReal (by norm_num) (by norm_num)]; norm_num
    · have hhm : e ∉ (growingTreeMWMRun L).halfMatched := fun h ↦ by
        rw [← hinv.m0_m1_union, Finset.mem_union] at h
        exact h.elim hm0 hm1
      have ht : true ∉ S := hm0
      have hf : false ∉ S := hm1
      rw [ite_eq_right hhm, Set.indicator_of_notMem ht, Set.indicator_of_notMem hf,
        add_zero, ENNReal.toReal_zero]

theorem growingTreeMWMOneBitAlg_expectedWeight [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) :
    expectedMatchingWeight L ((growingTreeMWMOneBitAlg (V := V)).map (·.run L)) =
      fracWeight L ((growingTreeMWMFracAlg (V := V)).frac L) := by
  have hsupp : ∀ M' ∈ ((growingTreeMWMOneBitAlg (V := V)).map (·.run L)).support,
      M' ⊆ (arrivalEdges L).toFinset := by
    intro M' hM'
    rw [PMF.mem_support_map_iff] at hM'
    obtain ⟨A, _, rfl⟩ := hM'
    intro e he
    exact List.mem_toFinset.mpr ((A.matching L hL).mem_edges e he)
  rw [expectedMatchingWeight_eq_sum_edgeProb hsupp, fracWeight_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [growingTreeMWMOneBitAlg_marginal hL e]

theorem GrowingTreeMWMState.empty_halfMatched :
    (GrowingTreeMWMState.empty V).halfMatched = ∅ := by rfl

theorem GrowingTreeMWMState.stepWith_parent [DecidableEq V] (st : GrowingTreeMWMState V)
    (p : Sym2 V × ℝ) (u v c : V) :
    (st.stepWith p u v).parent c = if c = v then some u else st.parent c := by
  unfold GrowingTreeMWMState.stepWith; dsimp only
  by_cases hcard : (st.halfMatched.filter (u ∈ ·)).card ≤ 1
  · rw [ite_eq_left hcard]
  · rw [ite_eq_right hcard]
    cases minWeightEntry _ with
    | none => rfl
    | some q =>
      dsimp only
      by_cases hlt : q.2 < p.2
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]

theorem GrowingTreeMWMState.stepWith_halfMatched_le_one [DecidableEq V]
    (st : GrowingTreeMWMState V) (p : Sym2 V × ℝ) (u v : V)
    (hcard : (st.halfMatched.filter (u ∈ ·)).card ≤ 1) :
    (st.stepWith p u v).halfMatched = insert p.1 st.halfMatched := by
  unfold GrowingTreeMWMState.stepWith; dsimp only; rw [ite_eq_left hcard]

theorem GrowingTreeMWMState.stepWith_halfMatched_of_min [DecidableEq V]
    (st : GrowingTreeMWMState V) (p : Sym2 V × ℝ) (u v : V)
    (hcard : ¬ (st.halfMatched.filter (u ∈ ·)).card ≤ 1) {q : Sym2 V × ℝ}
    (hmin : minWeightEntry (st.entries.filter
      (fun r ↦ r.1 ∈ st.halfMatched.filter (u ∈ ·))) = some q) :
    (st.stepWith p u v).halfMatched =
      if q.2 < p.2 then insert p.1 (st.halfMatched.erase q.1) else st.halfMatched := by
  unfold GrowingTreeMWMState.stepWith; dsimp only
  rw [ite_eq_right hcard, hmin]; dsimp only
  split_ifs <;> rfl

theorem GrowingTreeMWMState.stepWith_halfMatched_of_none [DecidableEq V]
    (st : GrowingTreeMWMState V) (p : Sym2 V × ℝ) (u v : V)
    (hcard : ¬ (st.halfMatched.filter (u ∈ ·)).card ≤ 1)
    (hmin : minWeightEntry (st.entries.filter
      (fun r ↦ r.1 ∈ st.halfMatched.filter (u ∈ ·))) = none) :
    (st.stepWith p u v).halfMatched = st.halfMatched := by
  unfold GrowingTreeMWMState.stepWith; dsimp only
  rw [ite_eq_right hcard, hmin]

theorem growingTreeMWMFracAlg_frac [DecidableEq V] (L : List (Sym2 V × ℝ)) (e : Sym2 V) :
    (growingTreeMWMFracAlg (V := V)).frac L e =
      if e ∈ (growingTreeMWMRun L).halfMatched then 1 / 2 else 0 := by rfl

end WeightedGrowingTreeAlg

end Papers.arxiv_2410_21727

end
