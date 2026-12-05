module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_01039.OracleHasse
public import Papers.arxiv_2405_01039.OracleCapacity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Search Arc Evaluation, Procedure 1, and Constant-Oracle Capacities

This module implements the high-level oracle subroutines of Section 3 of `arXiv:2405.01039`:
* `O(n^2)` local-search arc evaluation `computeLocalSearchArcM` (using `jStar_hasse_eq_signedPoset`
  without building all of `ℋ(x)`),
* `O(n^3)` Procedure 1 (`procedure1M`) constructing `VertexOracleData` and the ordered reverse arc
  list `A_R^x`, and
* constant-oracle (`≤ 4` queries, `O(n)` operations) capacity evaluation `computeCapacityM` via
  Lemma `capacity` and `CapacitySigned`.

## Main definitions

* `computeLocalSearchArcM`: Computes `localSearchArc f x` in `≤ 20*n^2 + 11*n` ticks.
* `procedure1M`: Procedure 1 computing `VertexOracleData` and `reverseArcList f x` in
  `≤ 4*n^3 + 19*n^2 + 4*n` ticks.
* `computeCapacityM`: Evaluates `arcCapacity f x a` in `≤ 2*n + 8` ticks (`≤ 4` oracle queries).

## Main results

* `computeLocalSearchArcM_spec`, `computeLocalSearchArcM_time_le`
* `procedure1M_spec`, `procedure1M_time_le`
* `computeCapacityM_spec`, `computeCapacityM_time_le`
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section OracleProcedure

variable {n : ℕ}

/-! ### `O(n^2)` local-search arc evaluation, `O(n^3)` Procedure 1, and `O(1)`-oracle capacity -/

/-- Find the largest `j` in `L` having an upward arc in `G(x)` (`≤ (n + 1) * L.length` ticks). -/
def findMaxUpwardCoordM (d : VertexOracleData n) : List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => pure none
  | j :: rest => do
    TimeM.tick (n + 1)
    let hasUp := (List.finRange n).any fun i =>
      (i ≤ j && hasArcPosBool d i j) || (i < j && hasArcDiffBool d j i)
    if hasUp then pure (some j)
    else findMaxUpwardCoordM d rest

/-- Find the largest `i ≤ j` in `L` with `arcPos i j ∈ ℋ(x)` (`≤ (2n + 3) * L.length` ticks). -/
def findMaxHassePosM (d : VertexOracleData n) (j : Fin n) :
    List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => pure none
  | i :: rest => do
    TimeM.tick 1
    if i ≤ j then
      let ok ← isHasseArcPosM d i j
      if ok then pure (some i) else findMaxHassePosM d j rest
    else findMaxHassePosM d j rest

/-- Find the largest `i < j` in `L` with `arcDiff j i ∈ ℋ(x)` (`≤ (2n + 3) * L.length` ticks). -/
def findMaxHasseDiffM (d : VertexOracleData n) (j : Fin n) :
    List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => pure none
  | i :: rest => do
    TimeM.tick 1
    if i < j then
      let ok ← isHasseArcDiffM d j i
      if ok then pure (some i) else findMaxHasseDiffM d j rest
    else findMaxHasseDiffM d j rest

/-- Compute the local search arc `a^* ∈ ℋ(x)` directly from `VertexOracleData` in `O(n^2)` time
(zero oracle calls beyond `computeVertexDataM`), returning `none` iff `x = x^*`. -/
def computeLocalSearchArcFromDataM (d : VertexOracleData n) : TimeM ℕ (Option (Fin n → ℤ)) := do
  let rev := (List.finRange n).reverse
  let jOpt ← findMaxUpwardCoordM d rev
  match jOpt with
  | none => pure none
  | some jStar =>
    let iPosOpt ← findMaxHassePosM d jStar rev
    match iPosOpt with
    | some iStar => pure (some (arcPos iStar jStar))
    | none =>
      let iDiffOpt ← findMaxHasseDiffM d jStar rev
      match iDiffOpt with
      | some iStar => pure (some (arcDiff jStar iStar))
      | none => pure none

/-- Compute `localSearchArc f x` for a candidate vertex `x` from oracle `f` in `O(n^2)` time &
oracle calls (without building all of `ℋ(x)`). -/
noncomputable def computeLocalSearchArcM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    TimeM ℕ (Option (Fin n → ℤ)) := do
  let d ← computeVertexDataM f x
  computeLocalSearchArcFromDataM d

theorem computeLocalSearchArcFromDataM_time_le (d : VertexOracleData n) :
    (computeLocalSearchArcFromDataM d).time ≤ 5 * n ^ 2 + 7 * n := by
  have h1 : ∀ L, (findMaxUpwardCoordM d L).time ≤ L.length * (n + 1) := by
    intro L; induction L with
    | nil => simp [findMaxUpwardCoordM, TimeM.time_pure]
    | cons j rest ih =>
      simp only [findMaxUpwardCoordM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp only [TimeM.time_pure]; nlinarith
      · nlinarith
  have h2 : ∀ j L, (findMaxHassePosM d j L).time ≤ L.length * (2 * n + 3) := by
    intro j L; induction L with
    | nil => simp [findMaxHassePosM, TimeM.time_pure]
    | cons i rest ih =>
      simp only [findMaxHassePosM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp only [TimeM.time_bind, isHasseArcPosM_time]
        split_ifs
        · simp only [TimeM.time_pure]; nlinarith
        · nlinarith
      · nlinarith
  have h3 : ∀ j L, (findMaxHasseDiffM d j L).time ≤ L.length * (2 * n + 3) := by
    intro j L; induction L with
    | nil => simp [findMaxHasseDiffM, TimeM.time_pure]
    | cons i rest ih =>
      simp only [findMaxHasseDiffM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp only [TimeM.time_bind, isHasseArcDiffM_time]
        split_ifs
        · simp only [TimeM.time_pure]; nlinarith
        · nlinarith
      · nlinarith
  simp only [computeLocalSearchArcFromDataM, TimeM.time_bind]
  have t1 := h1 (List.finRange n).reverse
  rw [List.length_reverse, List.length_finRange] at t1
  cases hj : (findMaxUpwardCoordM d (List.finRange n).reverse).ret with
  | none => simp only [TimeM.time_pure]; nlinarith
  | some jStar =>
    simp only [TimeM.time_bind]
    have t2 := h2 jStar (List.finRange n).reverse
    rw [List.length_reverse, List.length_finRange] at t2
    cases hip : (findMaxHassePosM d jStar (List.finRange n).reverse).ret with
    | some iStar => simp only [TimeM.time_pure]; nlinarith
    | none =>
      simp only [TimeM.time_bind]
      have t3 := h3 jStar (List.finRange n).reverse
      rw [List.length_reverse, List.length_finRange] at t3
      cases hid : (findMaxHasseDiffM d jStar (List.finRange n).reverse).ret with
      | some iStar => simp only [TimeM.time_pure]; nlinarith
      | none => simp only [TimeM.time_pure]; nlinarith

theorem computeLocalSearchArcM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (computeLocalSearchArcM f x).time ≤ 20 * n ^ 2 + 11 * n := by
  simp only [computeLocalSearchArcM, TimeM.time_bind]
  have h1 := computeVertexDataM_time_le f x
  have h2 := computeLocalSearchArcFromDataM_time_le (computeVertexDataM f x).ret
  omega

private lemma findMax_reverse_spec {P : Fin n → Bool} {L : List (Fin n)}
    (hdesc : L.Pairwise (fun a b => b < a))
    (fscan : List (Fin n) → Option (Fin n))
    (hscan : ∀ M, fscan M = match M with | [] => none | a :: r => if P a then some a else fscan r) :
    (fscan L = none ↔ ∀ a ∈ L, P a = false) ∧
    ∀ a, fscan L = some a → a ∈ L ∧ P a = true ∧ ∀ b ∈ L, P b = true → b ≤ a := by
  induction L with
  | nil => rw [hscan]; simp
  | cons x rest ih =>
    rw [List.pairwise_cons] at hdesc
    have ⟨hnone, hsome⟩ := ih hdesc.2
    rw [hscan]
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_forall, List.mem_cons]
      refine ⟨⟨x, Or.inl rfl, by simp [hx]⟩, fun a ha => ?_⟩
      injection ha with hxa; subst hxa
      refine ⟨Or.inl rfl, hx, fun b hb _ => ?_⟩
      rcases hb with rfl | hbr
      · exact le_rfl
      · exact le_of_lt (hdesc.1 b hbr)
    · have hxf : P x = false := Bool.eq_false_iff.2 hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, fun a ha => ?_⟩
      · rw [hnone]; simp [hxf]
      · obtain ⟨ha_in, hPa, hmax⟩ := hsome a ha
        refine ⟨List.mem_cons_of_mem _ ha_in, hPa, fun b hb hPb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hbr
        · exact absurd hPb hx
        · exact hmax b hbr hPb

theorem computeLocalSearchArcFromDataM_spec {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) :
    (computeLocalSearchArcFromDataM d).ret =
      @ite _ (x = optVertex f) (Classical.propDecidable _) none (some (localSearchArc f x)) := by
  classical
  have hrev_pw : (List.finRange n).reverse.Pairwise (fun a b => b < a) := by
    rw [List.pairwise_reverse]; exact List.pairwise_lt_finRange n
  have hup_iff : ∀ j : Fin n,
      ((List.finRange n).any fun i =>
        (i ≤ j && hasArcPosBool d i j) || (i < j && hasArcDiffBool d j i)) = true ↔
        j ∈ upwardCoords (vertexSignedPoset f x) := by
    intro j
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hasArcPosBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd,
      mem_upwardCoords_iff]
    constructor
    · rintro ⟨i, ⟨hle, hm⟩ | ⟨hlt, _, hm⟩⟩
      · exact Or.inl ⟨i, hle, hm⟩
      · exact Or.inr ⟨i, hlt, hm⟩
    · rintro (⟨i, hle, hm⟩ | ⟨i, hlt, hm⟩)
      · exact ⟨i, Or.inl ⟨hle, hm⟩⟩
      · exact ⟨i, Or.inr ⟨hlt, (ne_of_lt hlt).symm, hm⟩⟩
  have hfindJ := findMax_reverse_spec
    (P := fun j => (List.finRange n).any fun i =>
      (i ≤ j && hasArcPosBool d i j) || (i < j && hasArcDiffBool d j i))
    hrev_pw (fun M => (findMaxUpwardCoordM d M).ret) fun M => by
      cases M with
      | nil => simp [findMaxUpwardCoordM, TimeM.ret_pure]
      | cons a r => simp [findMaxUpwardCoordM, TimeM.ret_bind]; split_ifs <;> rfl
  simp only [computeLocalSearchArcFromDataM, TimeM.ret_bind]
  by_cases hopt : x = optVertex f
  · simp only [hopt, ↓reduceIte]
    have hno_G : ∀ j : Fin n, j ∉ upwardCoords (vertexSignedPoset f x) := by
      intro j hj
      have hne_H : (upwardCoords (vertexHasse f x)).Nonempty := by
        by_contra hne
        have hnot : ∀ v ∈ (vertexHasse f x).arcs, ¬ IsUpwardArc v := by
          intro v hv hup
          exact hne (upwardCoords_nonempty_iff_exists_upward.2 ⟨v, hv, hup⟩)
        -- Actually at `x = optVertex f`, every `tailPos j ∈ ℱ(x) = G(x).ideals`, ruling out `hj`!
        have htail : tailPos j ∈ (vertexSignedPoset f x).ideals := by
          rw [ideals_vertexSignedPoset_eq_tightFamily hf hx.1, hopt]
          exact tailPos_mem_tightFamily_optVertex hf j
        rcases mem_upwardCoords_iff.1 hj with ⟨i, hij, harc⟩ | ⟨i, hij, harc⟩
        · have hdot := (BidirectedGraph.mem_ideals_iff.1 htail) _ harc
          rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl)] at hdot
          rcases SignedSubset.charVec_range (tailPos j) i with h | h | h
          · omega
          · exact Finset.notMem_empty i (tailPos_neg j ▸ SignedSubset.charVec_eq_neg_one_iff.1 h)
          · omega
        · have hdot := (BidirectedGraph.mem_ideals_iff.1 htail) _ harc
          have hi0 : (tailPos j).charVec i = 0 :=
            SignedSubset.charVec_eq_zero_iff.2
              ⟨by simp [mem_tailPos_pos, not_le.2 hij], by simp [tailPos_neg]⟩
          rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos (mem_tailPos_pos.2 le_rfl), hi0]
            at hdot
          omega
      exact ((upwardCoords_hasse_nonempty_iff hf hx).1 hne_H) hopt
    have hnone : (findMaxUpwardCoordM d (List.finRange n).reverse).ret = none :=
      hfindJ.1.2 fun j _ => Bool.eq_false_iff.2 fun ht => hno_G j ((hup_iff j).1 ht)
    rw [hnone]; rfl
  · simp only [hopt, ↓reduceIte]
    have hne_H : (upwardCoords (vertexHasse f x)).Nonempty :=
      (upwardCoords_hasse_nonempty_iff hf hx).2 hopt
    have hsub_HG : upwardCoords (vertexHasse f x) ⊆ upwardCoords (vertexSignedPoset f x) := by
      intro j hj
      have hsub : (vertexHasse f x).arcs ⊆ (vertexSignedPoset f x).arcs := fun v hv => by
        rw [← transitiveClosure_vertexHasse_eq hx]
        exact (vertexHasse f x).subset_transitiveClosure hv
      rcases mem_upwardCoords_iff.1 hj with ⟨i, hij, hm⟩ | ⟨i, hij, hm⟩
      · exact mem_upwardCoords_iff.2 (Or.inl ⟨i, hij, hsub hm⟩)
      · exact mem_upwardCoords_iff.2 (Or.inr ⟨i, hij, hsub hm⟩)
    have hne_G : (upwardCoords (vertexSignedPoset f x)).Nonempty := hne_H.mono hsub_HG
    have hj_some : ∃ jStar, (findMaxUpwardCoordM d (List.finRange n).reverse).ret = some jStar := by
      cases hres : (findMaxUpwardCoordM d (List.finRange n).reverse).ret with
      | some jStar => exact ⟨jStar, rfl⟩
      | none =>
        exfalso
        obtain ⟨j0, hj0⟩ := hne_G
        have hf0 := hfindJ.1.1 hres j0 (by simp)
        have ht0 := (hup_iff j0).2 hj0
        rw [hf0] at ht0; exact Bool.false_ne_true ht0
    obtain ⟨jStar, hjStar_eq⟩ := hj_some
    rw [hjStar_eq]
    obtain ⟨_, hj_true, hj_maxG⟩ := hfindJ.2 jStar hjStar_eq
    have hjG_eq : jStar = (upwardCoords (vertexSignedPoset f x)).max' hne_G :=
      le_antisymm (Finset.le_max' _ jStar ((hup_iff jStar).1 hj_true))
        (Finset.max'_le _ _ _ fun k hk => hj_maxG k (by simp) ((hup_iff k).2 hk))
    have hjH_eq : jStar = (upwardCoords (vertexHasse f x)).max' hne_H :=
      hjG_eq.trans (jStar_hasse_eq_signedPoset hf hx hne_H hne_G).symm
    have hjH_mem : jStar ∈ upwardCoords (vertexHasse f x) := hjH_eq ▸ Finset.max'_mem _ hne_H
    have hjH_max : ∀ k ∈ upwardCoords (vertexHasse f x), k ≤ jStar := fun k hk =>
      hjH_eq ▸ Finset.le_max' _ k hk
    have hfindP := findMax_reverse_spec
      (P := fun i => decide (i ≤ jStar) && (isHasseArcPosM d i jStar).ret)
      hrev_pw (fun M => (findMaxHassePosM d jStar M).ret) fun M => by
        cases M with
        | nil => simp [findMaxHassePosM, TimeM.ret_pure]
        | cons a r =>
          simp only [findMaxHassePosM, TimeM.ret_bind]
          by_cases hle : a ≤ jStar
          · simp only [hle, decide_true, Bool.true_and, ↓reduceIte, TimeM.ret_bind]
            cases (isHasseArcPosM d a jStar).ret
            · simp
            · simp [TimeM.ret_pure]
          · simp [hle]
    simp only [TimeM.ret_bind]
    cases hp_res : (findMaxHassePosM d jStar (List.finRange n).reverse).ret with
    | some iStar =>
      simp only [TimeM.ret_pure]
      obtain ⟨_, hP_true, hP_max⟩ := hfindP.2 iStar hp_res
      simp only [Bool.and_eq_true, decide_eq_true_eq, isHasseArcPosM_iff hf hx hd] at hP_true
      congr 1
      refine (localSearchArc_eq_arcPos_of_max hjH_mem hjH_max hP_true.1 hP_true.2 fun k hk1 hk2 =>
        hP_max k (by simp) ?_).symm
      simp [hk1, (isHasseArcPosM_iff hf hx hd k jStar).2 hk2]
    | none =>
      have hno_pos : ∀ k : Fin n, k ≤ jStar → arcPos k jStar ∉ (vertexHasse f x).arcs := by
        intro k hk1 hk2
        have hfalse := hfindP.1.1 hp_res k (by simp)
        simp only [hk1, decide_true, Bool.true_and] at hfalse
        have ht := (isHasseArcPosM_iff hf hx hd k jStar).2 hk2
        rw [hfalse] at ht; exact Bool.false_ne_true ht
      have hfindD := findMax_reverse_spec
        (P := fun i => decide (i < jStar) && (isHasseArcDiffM d jStar i).ret)
        hrev_pw (fun M => (findMaxHasseDiffM d jStar M).ret) fun M => by
          cases M with
          | nil => simp [findMaxHasseDiffM, TimeM.ret_pure]
          | cons a r =>
            simp only [findMaxHasseDiffM, TimeM.ret_bind]
            by_cases hlt : a < jStar
            · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte, TimeM.ret_bind]
              cases (isHasseArcDiffM d jStar a).ret
              · simp
              · simp [TimeM.ret_pure]
            · simp [hlt]
      simp only [TimeM.ret_bind]
      cases hd_res : (findMaxHasseDiffM d jStar (List.finRange n).reverse).ret with
      | some iStar =>
        simp only [TimeM.ret_pure]
        obtain ⟨_, hD_true, hD_max⟩ := hfindD.2 iStar hd_res
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD_true
        have hD_arc : arcDiff jStar iStar ∈ (vertexHasse f x).arcs :=
          (isHasseArcDiffM_iff hf hx hd (ne_of_lt hD_true.1).symm).1 hD_true.2
        congr 1
        refine (localSearchArc_eq_arcDiff_of_max hjH_mem hjH_max hno_pos hD_true.1 hD_arc
          fun k hk1 hk2 => hD_max k (by simp) ?_).symm
        simp [hk1, (isHasseArcDiffM_iff hf hx hd (ne_of_lt hk1).symm).2 hk2]
      | none =>
        exfalso
        rcases mem_upwardCoords_iff.1 hjH_mem with ⟨i, hij, hm⟩ | ⟨i, hij, hm⟩
        · exact hno_pos i hij hm
        · have hfalse := hfindD.1.1 hd_res i (by simp)
          simp only [hij, decide_true, Bool.true_and] at hfalse
          have ht := (isHasseArcDiffM_iff hf hx hd (ne_of_lt hij).symm).2 hm
          rw [hfalse] at ht; exact Bool.false_ne_true ht

theorem computeLocalSearchArcM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (computeLocalSearchArcM f x).ret =
      @ite _ (x = optVertex f) (Classical.propDecidable _) none (some (localSearchArc f x)) ∧
    (computeLocalSearchArcM f x).time ≤ 20 * n ^ 2 + 11 * n := by
  have ⟨hvalid, _⟩ := computeVertexDataM_spec hf hx
  exact ⟨by
    simp only [computeLocalSearchArcM, TimeM.ret_bind]
    exact computeLocalSearchArcFromDataM_spec hf hx hvalid,
    computeLocalSearchArcM_time_le f x⟩

/-- Filter all `n^2` downward arcs in descending `≺_x` order using `O(n)` Hasse tests (`O(n^3)`
time, zero oracle calls). -/
def filterReverseArcsM (d : VertexOracleData n) :
    List (Fin n) → TimeM ℕ (List (Fin n → ℤ))
  | [] => pure []
  | j :: restJ => do
    let row ← filterRow j (List.finRange n).reverse
    let tail ← filterReverseArcsM d restJ
    pure (row ++ tail)
where
  filterRow (j : Fin n) : List (Fin n) → TimeM ℕ (List (Fin n → ℤ))
    | [] => pure []
    | i :: restI => do
      if i = j then
        let ok ← isHasseArcNegM d j j
        let tail ← filterRow j restI
        pure (if ok then arcNeg j j :: tail else tail)
      else if i < j then
        let okN ← isHasseArcNegM d i j
        let okD ← isHasseArcDiffM d i j
        let tail ← filterRow j restI
        let p2 := if okD then arcDiff i j :: tail else tail
        pure (if okN then arcNeg i j :: p2 else p2)
      else
        filterRow j restI

/-- **Procedure 1** (Section 3, Algorithm 2): Compute vertex data (`dep` / `sat` / `G(x)`) and
the ordered reverse arc list `A_R^x` in `O(n^3)` total time (`O(n^2)` oracle calls). -/
noncomputable def procedure1M (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    TimeM ℕ (VertexOracleData n × List (Fin n → ℤ)) := do
  let d ← computeVertexDataM f x
  let arcs ← filterReverseArcsM d (List.finRange n).reverse
  pure (d, arcs)

theorem filterReverseArcsM_time_le (d : VertexOracleData n) (L : List (Fin n)) :
    (filterReverseArcsM d L).time ≤ L.length * n * (4 * n + 4) := by
  have hrow : ∀ j M, (filterReverseArcsM.filterRow d j M).time ≤ M.length * (4 * n + 4) := by
    intro j M
    induction M with
    | nil => simp [filterReverseArcsM.filterRow, TimeM.time_pure]
    | cons i restI ih =>
      simp only [filterReverseArcsM.filterRow, List.length_cons]
      split_ifs
      · simp only [TimeM.time_bind, isHasseArcNegM_time, TimeM.time_pure]; nlinarith
      · simp only [TimeM.time_bind, isHasseArcNegM_time, isHasseArcDiffM_time, TimeM.time_pure]
        nlinarith
      · nlinarith
  induction L with
  | nil => simp [filterReverseArcsM, TimeM.time_pure]
  | cons j restJ ih =>
    simp only [filterReverseArcsM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
    have hr := hrow j (List.finRange n).reverse
    rw [List.length_reverse, List.length_finRange] at hr
    nlinarith

theorem procedure1M_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (procedure1M f x).time ≤ 4 * n ^ 3 + 19 * n ^ 2 + 4 * n := by
  simp only [procedure1M, TimeM.time_bind, TimeM.time_pure]
  have h1 := computeVertexDataM_time_le f x
  have h2 := filterReverseArcsM_time_le (computeVertexDataM f x).ret (List.finRange n).reverse
  rw [List.length_reverse, List.length_finRange] at h2
  nlinarith

theorem procedure1M_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (procedure1M f x).ret.1.IsValid f x ∧
    (procedure1M f x).ret.2 = reverseArcList f x ∧
    (procedure1M f x).time ≤ 4 * n ^ 3 + 19 * n ^ 2 + 4 * n := by
  classical
  have ⟨hvalid, _⟩ := computeVertexDataM_spec hf hx
  set d := (computeVertexDataM f x).ret
  have hrow_eq : ∀ j M,
      (filterReverseArcsM.filterRow d j M).ret =
        (M.flatMap fun i =>
          if i = j then [arcNeg j j] else if i < j then [arcNeg i j, arcDiff i j] else []).filter
            (fun a => decide (a ∈ (vertexHasse f x).arcs)) := by
    intro j M
    induction M with
    | nil => simp [filterReverseArcsM.filterRow, TimeM.ret_pure]
    | cons i restI ih =>
      simp only [filterReverseArcsM.filterRow, List.flatMap_cons, List.filter_append]
      split_ifs with heq hlt
      · subst heq
        simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons, List.filter_nil]
        have hok : (isHasseArcNegM d i i).ret = decide (arcNeg i i ∈ (vertexHasse f x).arcs) :=
          Bool.eq_iff_iff.2 (by simp [isHasseArcNegM_iff hf hx hvalid])
        rw [hok]; cases decide (arcNeg i i ∈ (vertexHasse f x).arcs) <;> rfl
      · simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons, List.filter_nil]
        have hokN : (isHasseArcNegM d i j).ret = decide (arcNeg i j ∈ (vertexHasse f x).arcs) :=
          Bool.eq_iff_iff.2 (by simp [isHasseArcNegM_iff hf hx hvalid])
        have hokD : (isHasseArcDiffM d i j).ret = decide (arcDiff i j ∈ (vertexHasse f x).arcs) :=
          Bool.eq_iff_iff.2 (by simp [isHasseArcDiffM_iff hf hx hvalid (ne_of_lt hlt)])
        rw [hokN, hokD]
        cases decide (arcNeg i j ∈ (vertexHasse f x).arcs) <;>
          cases decide (arcDiff i j ∈ (vertexHasse f x).arcs) <;> rfl
      · simp only [List.filter_nil, List.nil_append]; exact ih
  have hfilt_eq : ∀ L,
      (filterReverseArcsM d L).ret =
        (L.flatMap fun j => (List.finRange n).reverse.flatMap fun i =>
          if i = j then [arcNeg j j] else if i < j then [arcNeg i j, arcDiff i j] else []).filter
            (fun a => decide (a ∈ (vertexHasse f x).arcs)) := by
    intro L
    induction L with
    | nil => simp [filterReverseArcsM, TimeM.ret_pure]
    | cons j restJ ih =>
      simp only [filterReverseArcsM, TimeM.ret_bind, TimeM.ret_pure, ih, hrow_eq,
        List.flatMap_cons, List.filter_append]
  refine ⟨hvalid, ?_, procedure1M_time_le f x⟩
  simp only [procedure1M, TimeM.ret_bind, TimeM.ret_pure]
  rw [hfilt_eq (List.finRange n).reverse]
  exact (reverseArcList_eq_filter f x (fun a => decide (a ∈ (vertexHasse f x).arcs))
    (fun a => decide_eq_true_iff)).symm


end OracleProcedure

end Papers.arxiv_2405_01039
