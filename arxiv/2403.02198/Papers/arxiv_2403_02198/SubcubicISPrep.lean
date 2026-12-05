module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2403_02198.ThreeSatThreePrep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Subcubic Independent Set NP-Hardness

Formalizes NP-hardness of `SubcubicIndependentSet` (simple graphs on `{0, …, n - 1}` with every
vertex of degree `1 ≤ deg(v) ≤ 3`) via a polynomial-time reduction from `ThreeSatThreeReg`.
Used in the Theorem 7 (`BankruptcyMaximization`) reduction across all three IDM variants
(`AoN`, `PP`, `FP`).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Subcubic Independent Set (`SubcubicIndependentSet`) -/

/-- A simple undirected graph on `{0, …, numNodes - 1}` with canonical edges `u < v` and target
independent-set size `target`. -/
@[ext]
structure SubcubicISInstance where
  /-- Number of vertices `n`. -/
  numNodes : ℕ
  /-- Simple undirected edges stored as pairs `(u, v)` with `u < v < numNodes`. -/
  edges : List (ℕ × ℕ)
  /-- Target independent set cardinality `K`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Standard encoding of `SubcubicISInstance` (`numNodes` in unary). -/
enc_structure encSubcubicIS : SubcubicISInstance where
  numNodes : encUnary, edges : (encList (encPair encNat encNat)), target : encNat

namespace SubcubicISInstance

/-- Degree of vertex `v` in `I`. -/
@[expose] def degree (I : SubcubicISInstance) (v : ℕ) : ℕ :=
  (I.edges.filter fun e => decide (e.1 = v ∨ e.2 = v)).length

/-- Validity of a subcubic (max degree `≤ 3`, min degree `≥ 1`) simple graph instance. -/
@[expose] def IsValid (I : SubcubicISInstance) : Prop :=
  I.edges.Nodup ∧
    (∀ e ∈ I.edges, e.1 < e.2 ∧ e.2 < I.numNodes) ∧
    (∀ v < I.numNodes, 1 ≤ I.degree v ∧ I.degree v ≤ 3)

theorem degree_eq (I : SubcubicISInstance) (v : ℕ) :
    I.degree v = (I.edges.filter fun e => decide (e.1 = v ∨ e.2 = v)).length := rfl

theorem IsValid_eq (I : SubcubicISInstance) :
    I.IsValid = (I.edges.Nodup ∧
      (∀ e ∈ I.edges, e.1 < e.2 ∧ e.2 < I.numNodes) ∧
      (∀ v < I.numNodes, 1 ≤ I.degree v ∧ I.degree v ≤ 3)) := rfl

/-- Existence of an independent set of size at least `I.target`. -/
@[expose] def HasIndependentSet (I : SubcubicISInstance) : Prop :=
  ∃ S : Finset ℕ, (∀ v ∈ S, v < I.numNodes) ∧ I.target ≤ S.card ∧
    ∀ e ∈ I.edges, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

end SubcubicISInstance

/-- **Subcubic Independent Set**: simple graphs with all vertex degrees in `{1, 2, 3}` admitting
an independent set of size at least `target`. -/
@[expose] def SubcubicIndependentSet : Set SubcubicISInstance :=
  {I | I.IsValid ∧ I.HasIndependentSet}

/-- Cumulative literal offset of clause `j` in `φ` (i.e. sum of lengths of clauses before `j`). -/
@[expose] def clauseOffset (φ : CNF ℕ) (j : ℕ) : ℕ :=
  ((φ.take j).map List.length).sum

/-- Total number of literal occurrences in `φ`. -/
@[expose] def totalLiterals (φ : CNF ℕ) : ℕ :=
  (φ.map List.length).sum

/-- Polynomial-time reduction from `ThreeSatThreeReg` to `SubcubicIndependentSet` via the
sparse Garey–Johnson variable-clause graph:
- literal vertices `2 * v` (`(v, true)`) and `2 * v + 1` (`(v, false)`) for `v < numVars`,
- occurrence vertices `2 * numVars + clauseOffset j + r` for clause `j` and position `r`,
- variable edges `(2 * v, 2 * v + 1)`,
- clause clique edges `(occ(j, r₁), occ(j, r₂))` for `r₁ < r₂`,
- conflict edges `(litVertex(l.1, !l.2), occ(j, r))`,
- target `numVars + clauses.length`. -/
@[expose] def cnf3RegToSubcubicIS (Φ : CNF3Reg) : SubcubicISInstance :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let varEdges := (List.range n).map fun v => (2 * v, 2 * v + 1)
  let cliqueEdges :=
    (List.range m).flatMap fun j =>
      let off := 2 * n + clauseOffset Φ.clauses j
      let len := (Φ.clauses.getD j []).length
      (List.range len).flatMap fun r₁ =>
        ((List.range len).filter fun r₂ => decide (r₁ < r₂)).map fun r₂ =>
          (off + r₁, off + r₂)
  let conflictEdges :=
    (List.range m).flatMap fun j =>
      let off := 2 * n + clauseOffset Φ.clauses j
      let c := Φ.clauses.getD j []
      (List.range c.length).map fun r =>
        let l := c.getD r (0, true)
        (2 * l.1 + if l.2 then 1 else 0, off + r)
  ⟨2 * n + totalLiterals Φ.clauses, varEdges ++ cliqueEdges ++ conflictEdges, n + m⟩

private lemma length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private lemma clauseOffset_add_lt {φ : CNF ℕ} {j r : ℕ}
    (hj : j < φ.length) (hr : r < (φ.getD j []).length) :
    clauseOffset φ j + r < totalLiterals φ := by
  have hsplit : φ = φ.take j ++ φ[j] :: φ.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have htot : totalLiterals φ =
      clauseOffset φ j + φ[j].length + totalLiterals (φ.drop (j + 1)) := by
    unfold totalLiterals clauseOffset
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.add_assoc]
  rw [List.getD_eq_getElem _ _ hj] at hr
  omega

private lemma clauseOffset_strict_mono {φ : CNF ℕ} {j₁ j₂ r₁ : ℕ}
    (hj₁ : j₁ < j₂) (hj₂ : j₂ < φ.length) (hr₁ : r₁ < (φ.getD j₁ []).length) :
    clauseOffset φ j₁ + r₁ < clauseOffset φ j₂ := by
  have hj₁' : j₁ < φ.length := hj₁.trans hj₂
  have htake : φ.take j₂ = φ.take j₁ ++ (φ.drop j₁).take (j₂ - j₁) := by
    rw [← List.take_append_drop j₁ (φ.take j₂), List.take_take, Nat.min_eq_left hj₁.le,
      List.drop_take]
  have hdrop : (φ.drop j₁).take (j₂ - j₁) = φ[j₁] :: (φ.drop (j₁ + 1)).take (j₂ - j₁ - 1) := by
    cases h : j₂ - j₁ with
    | zero => omega
    | succ k =>
      rw [List.drop_eq_getElem_cons hj₁', List.take_succ_cons]
      simp
  unfold clauseOffset
  rw [htake, hdrop, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  rw [List.getD_eq_getElem _ _ hj₁'] at hr₁
  omega

private lemma occVertex_inj {φ : CNF ℕ} {j₁ j₂ r₁ r₂ : ℕ}
    (hj₁ : j₁ < φ.length) (hj₂ : j₂ < φ.length)
    (hr₁ : r₁ < (φ.getD j₁ []).length) (hr₂ : r₂ < (φ.getD j₂ []).length)
    (heq : clauseOffset φ j₁ + r₁ = clauseOffset φ j₂ + r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := clauseOffset_strict_mono hlt hj₂ hr₁
    omega
  · exact ⟨rfl, by omega⟩
  · have := clauseOffset_strict_mono hgt hj₁ hr₂
    omega

theorem cnf3RegToSubcubicIS_isValid {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (cnf3RegToSubcubicIS Φ).IsValid := by
  set I := cnf3RegToSubcubicIS Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  set varE := (List.range n).map fun v => (2 * v, 2 * v + 1)
  set cliqueE := (List.range m).flatMap fun j =>
    let off := 2 * n + clauseOffset Φ.clauses j
    let len := (Φ.clauses.getD j []).length
    (List.range len).flatMap fun r₁ =>
      ((List.range len).filter fun r₂ => decide (r₁ < r₂)).map fun r₂ =>
        (off + r₁, off + r₂)
  set confE := (List.range m).flatMap fun j =>
    let off := 2 * n + clauseOffset Φ.clauses j
    let c := Φ.clauses.getD j []
    (List.range c.length).map fun r =>
      let l := c.getD r (0, true)
      (2 * l.1 + if l.2 then 1 else 0, off + r)
  have hI_edges : I.edges = varE ++ cliqueE ++ confE := rfl
  have hvar_lt : ∀ e ∈ varE, e.1 < e.2 ∧ e.2 < 2 * n := by
    intro e he
    simp only [varE, List.mem_map, List.mem_range] at he
    rcases he with ⟨v, hv, rfl⟩
    omega
  have hclique_lt : ∀ e ∈ cliqueE, 2 * n ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < I.numNodes := by
    intro e he
    simp only [cliqueE, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at he
    rcases he with ⟨j, hj, r₁, hr₁, r₂, ⟨hr₂, hlt⟩, rfl⟩
    have h1 := clauseOffset_add_lt hj hr₂
    exact ⟨by omega, by omega, by dsimp only [I, cnf3RegToSubcubicIS]; omega⟩
  have hconf_lt : ∀ e ∈ confE, e.1 < 2 * n ∧ 2 * n ≤ e.2 ∧ e.2 < I.numNodes := by
    intro e he
    simp only [confE, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, hj, r, hr, rfl⟩
    have hc : Φ.clauses[j] ∈ Φ.clauses := List.getElem_mem hj
    have hget : Φ.clauses.getD j [] = Φ.clauses[j] := List.getD_eq_getElem _ _ hj
    rw [hget] at hr
    have hl : Φ.clauses[j][r] ∈ Φ.clauses[j] := List.getElem_mem hr
    have hlt_v : (Φ.clauses[j][r]).1 < n := (hΦ.2.2.1 _ hc).2.2 _ hl
    have h1 := clauseOffset_add_lt hj (by rwa [hget])
    have hlget : (Φ.clauses.getD j []).getD r (0, true) = Φ.clauses[j][r] := by
      rw [hget, List.getD_eq_getElem _ _ hr]
    rw [hlget]
    refine ⟨?_, by omega, by dsimp only [I, cnf3RegToSubcubicIS]; omega⟩
    cases (Φ.clauses[j][r]).2 <;> simp <;> omega
  have hnodup_var : varE.Nodup := by
    refine (List.nodup_range (n := n)).map fun a b h => ?_
    simp only [Prod.mk.injEq] at h; omega
  have hnodup_clique : cliqueE.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun r₁ _ => ((List.nodup_range).filter _).map fun a b h => by
          simp only [Prod.mk.injEq] at h; omega, ?_⟩
      refine (List.nodup_range).imp_of_mem fun {a b} _ _ hab e he1 he2 => ?_
      simp only [List.mem_map] at he1 he2
      rcases he1 with ⟨_, _, rfl⟩
      rcases he2 with ⟨_, _, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
    · refine (List.nodup_range).imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne e he1 he2 => ?_
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at he1 he2
      rcases he1 with ⟨r₁, hr₁, _, _, rfl⟩
      rcases he2 with ⟨r₂, hr₂, _, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      have h1 := occVertex_inj (List.mem_range.mp hj₁) (List.mem_range.mp hj₂) hr₁ hr₂ (by omega)
      exact hne h1.1
  have hnodup_conf : confE.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_range).map fun a b h => by
        simp only [Prod.mk.injEq] at h; omega, ?_⟩
    refine (List.nodup_range).imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne e he1 he2 => ?_
    simp only [List.mem_map, List.mem_range] at he1 he2
    rcases he1 with ⟨r₁, hr₁, rfl⟩
    rcases he2 with ⟨r₂, hr₂, heq⟩
    simp only [Prod.mk.injEq] at heq
    have h1 := occVertex_inj (List.mem_range.mp hj₁) (List.mem_range.mp hj₂) hr₁ hr₂ (by omega)
    exact hne h1.1
  have hnodup_all : I.edges.Nodup := by
    rw [hI_edges, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnodup_var, hnodup_clique, ?_⟩, hnodup_conf, ?_⟩
    · intro a ha b hb hab
      subst hab
      have h0 := (hvar_lt a ha).1
      have h1 := (hvar_lt a ha).2
      have h2 := (hclique_lt a hb).1
      omega
    · intro a ha b hb hab
      subst hab
      have h3 := hconf_lt a hb
      rcases List.mem_append.mp ha with h1 | h2
      · have := (hvar_lt a h1).2; omega
      · have := (hclique_lt a h2).1; omega
  have hbounds : ∀ e ∈ I.edges, e.1 < e.2 ∧ e.2 < I.numNodes := by
    intro e he
    rw [hI_edges] at he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have := hvar_lt e h1
        exact ⟨this.1, by dsimp only [I, cnf3RegToSubcubicIS]; omega⟩
      · have := hclique_lt e h2; exact ⟨this.2.1, this.2.2⟩
    · have := hconf_lt e h3; exact ⟨by omega, this.2.2⟩
  refine ⟨hnodup_all, hbounds, fun v hv => ?_⟩
  have hdeg_split : I.degree v =
      (varE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length +
      (cliqueE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length +
      (confE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length := by
    unfold SubcubicISInstance.degree
    rw [hI_edges, List.filter_append, List.filter_append, List.length_append, List.length_append]
  rw [hdeg_split]
  by_cases hlt : v < 2 * n
  · -- Literal vertex `v = 2 * x + b`: 1 edge in `varE`, 0 in `cliqueE`, 1 or 2 in `confE`.
    have hcl0 : (cliqueE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have := hclique_lt e he
      simp only [decide_eq_true_eq]; omega
    set x := v / 2
    have hx : x < n := by omega
    have hvar1 : (varE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length = 1 := by
      have hfilt : varE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) =
          ((List.range n).filter fun u => decide (2 * u = v ∨ 2 * u + 1 = v)).map
            fun u => (2 * u, 2 * u + 1) := by
        simp [varE, List.filter_map, Function.comp_def]
      rw [hfilt, List.length_map]
      have hsub : ((List.range n).filter fun u => decide (2 * u = v ∨ 2 * u + 1 = v)) = [x] := by
        have hnd : ((List.range n).filter fun u => decide (2 * u = v ∨ 2 * u + 1 = v)).Nodup :=
          (List.nodup_range).filter _
        have hmem : ∀ u, u ∈ ((List.range n).filter fun u => decide (2 * u = v ∨ 2 * u + 1 = v)) ↔
            u = x := by
          intro u
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨_, h1 | h2⟩ <;> omega
          · rintro rfl; exact ⟨hx, by omega⟩
        cases hL : ((List.range n).filter fun u => decide (2 * u = v ∨ 2 * u + 1 = v)) with
        | nil =>
          have hxm := (hmem x).mpr rfl
          rw [hL] at hxm
          exact absurd hxm List.not_mem_nil
        | cons a as =>
          have ha : a = x := (hmem a).mp (hL ▸ List.mem_cons_self)
          subst ha
          cases as with
          | nil => rfl
          | cons b bs =>
            have hb : b = x := (hmem b).mp (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hL, List.nodup_cons] at hnd
            exact absurd (hb ▸ List.mem_cons_self) hnd.1
      rw [hsub]; rfl
    have hconf_eq : (confE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length =
        if v % 2 = 0 then CNF3Reg.negCount Φ.clauses x else CNF3Reg.posCount Φ.clauses x := by
      have hflat_eq : ∀ (φ : CNF ℕ),
          ((List.range φ.length).flatMap fun j =>
            let c := φ.getD j []
            (List.range c.length).map fun r => c.getD r (0, true)) = φ.flatten := by
        intro φ
        induction φ with
        | nil => simp
        | cons c cs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
            List.flatten_cons]
          refine congrArg₂ (· ++ ·) ?_ ih
          change (List.range c.length).map (fun r => c.getD r (0, true)) = c
          apply List.ext_getElem
          · simp
          · intro i _ hi2
            simp only [List.getElem_map, List.getElem_range]
            exact List.getD_eq_getElem _ _ hi2
      have hconf_map : (confE.map Prod.fst) =
          (Φ.clauses.flatten.map fun l => 2 * l.1 + if l.2 then 1 else 0) := by
        rw [← hflat_eq Φ.clauses]
        dsimp only [confE]
        rw [List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun j _ => ?_
        simp only [List.map_map, Function.comp_def]
      have hfilt_fst : (confE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length =
          ((confE.map Prod.fst).filter fun u => decide (u = v)).length := by
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro e he
        have h2 := (hconf_lt e he).2.1
        simp only [Function.comp_def, decide_eq_decide]
        omega
      rw [hfilt_fst, hconf_map, List.filter_map, List.length_map]
      by_cases hmod : v % 2 = 0
      · simp only [hmod, ↓reduceIte, CNF3Reg.negCount_eq]
        congr 1
        apply List.filter_congr
        intro l _
        rw [Bool.eq_iff_iff]
        rcases l with ⟨v', b'⟩
        simp only [Function.comp_def, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
        cases b' <;> simp <;> omega
      · simp only [hmod, ↓reduceIte, CNF3Reg.posCount_eq]
        congr 1
        apply List.filter_congr
        intro l _
        rw [Bool.eq_iff_iff]
        rcases l with ⟨v', b'⟩
        simp only [Function.comp_def, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
        cases b' <;> simp <;> omega
    have hreg := hΦ.2.2.2 x hx
    rw [hvar1, hcl0, hconf_eq]
    split_ifs <;> omega
  · -- Occurrence vertex `v ≥ 2 * n`: 0 in `varE`, `c_j.length - 1 ∈ {1, 2}` in `cliqueE`,
    -- and 1 in `confE`.
    have hvar0 : (varE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have := hvar_lt e he
      simp only [decide_eq_true_eq]; omega
    -- Find unique `(j₀, r₀)` such that `v = 2 * n + clauseOffset Φ.clauses j₀ + r₀`.
    have hex : ∃ j₀ < m, ∃ r₀ < (Φ.clauses.getD j₀ []).length,
        v = 2 * n + clauseOffset Φ.clauses j₀ + r₀ := by
      have hv_off : v - 2 * n < totalLiterals Φ.clauses := by
        dsimp only [I, cnf3RegToSubcubicIS] at hv; omega
      suffices ∀ (φ : CNF ℕ) (k : ℕ), k < totalLiterals φ →
          ∃ j < φ.length, ∃ r < (φ.getD j []).length, k = clauseOffset φ j + r by
        obtain ⟨j₀, hj₀, r₀, hr₀, hk⟩ := this Φ.clauses (v - 2 * n) hv_off
        exact ⟨j₀, hj₀, r₀, hr₀, by omega⟩
      intro φ
      induction φ with
      | nil => intro k hk; simp [totalLiterals] at hk
      | cons c cs ih =>
        intro k hk
        simp only [totalLiterals, List.map_cons, List.sum_cons] at hk
        by_cases hkc : k < c.length
        · exact ⟨0, by simp, k, by simpa using hkc, by simp [clauseOffset]⟩
        · obtain ⟨j, hj, r, hr, hkr⟩ := ih (k - c.length) (by unfold totalLiterals; omega)
          refine ⟨j + 1, by simp [hj], r, by simpa using hr, ?_⟩
          unfold clauseOffset at hkr ⊢
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
    obtain ⟨j₀, hj₀, r₀, hr₀, hv_eq⟩ := hex
    have hconf1 : (confE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length = 1 := by
      have hmem_e : (2 * ((Φ.clauses.getD j₀ []).getD r₀ (0, true)).1 +
          (if ((Φ.clauses.getD j₀ []).getD r₀ (0, true)).2 then 1 else 0), v) ∈
          confE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) := by
        rw [List.mem_filter]
        refine ⟨?_, by simp⟩
        simp only [confE, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨j₀, hj₀, r₀, hr₀, by rw [hv_eq]⟩
      have huniq : ∀ e ∈ confE.filter (fun e => decide (e.1 = v ∨ e.2 = v)),
          e = (2 * ((Φ.clauses.getD j₀ []).getD r₀ (0, true)).1 +
            (if ((Φ.clauses.getD j₀ []).getD r₀ (0, true)).2 then 1 else 0), v) := by
        intro e he
        rw [List.mem_filter] at he
        have he1 := (hconf_lt e he.1).1
        have he2 : e.2 = v := by
          simp only [decide_eq_true_eq] at he
          rcases he.2 with h1 | h2
          · omega
          · exact h2
        simp only [confE, List.mem_flatMap, List.mem_map, List.mem_range] at he
        rcases he.1 with ⟨j, hj, r, hr, rfl⟩
        have hinj := occVertex_inj hj hj₀ hr hr₀ (by omega)
        rcases hinj with ⟨rfl, rfl⟩
        rw [hv_eq]
      have hnd := hnodup_conf.filter (fun e => decide (e.1 = v ∨ e.2 = v))
      cases hL : confE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) with
      | nil =>
        rw [hL] at hmem_e
        exact absurd hmem_e List.not_mem_nil
      | cons a as =>
        cases as with
        | nil => rfl
        | cons b bs =>
          have ha := huniq a (hL ▸ List.mem_cons_self)
          have hb := huniq b (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hL, List.nodup_cons] at hnd
          exact absurd (by rw [ha, ← hb]; exact List.mem_cons_self) hnd.1
    have hcl_len : (cliqueE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length =
        (Φ.clauses.getD j₀ []).length - 1 := by
      set L := (Φ.clauses.getD j₀ []).length
      set off := 2 * n + clauseOffset Φ.clauses j₀
      have hsub : ∀ e ∈ cliqueE, (e.1 = v ∨ e.2 = v) ↔
          ∃ r < L, r ≠ r₀ ∧ ((r < r₀ ∧ e = (off + r, off + r₀)) ∨
            (r₀ < r ∧ e = (off + r₀, off + r))) := by
        intro e he
        simp only [cliqueE, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at he
        rcases he with ⟨j, hj, r₁, hr₁, r₂, ⟨hr₂, h12⟩, rfl⟩
        constructor
        · rintro (h1 | h2)
          · have ⟨hjj, hrr⟩ := occVertex_inj hj hj₀ hr₁ hr₀ (by omega)
            subst hjj; subst hrr
            exact ⟨r₂, hr₂, by omega, Or.inr ⟨h12, rfl⟩⟩
          · have ⟨hjj, hrr⟩ := occVertex_inj hj hj₀ hr₂ hr₀ (by omega)
            subst hjj; subst hrr
            exact ⟨r₁, hr₁, by omega, Or.inl ⟨h12, rfl⟩⟩
        · rintro ⟨r, _, _, ⟨_, heq⟩ | ⟨_, heq⟩⟩
          · simp only [Prod.mk.injEq] at heq; right; omega
          · simp only [Prod.mk.injEq] at heq; left; omega
      let otherR := (List.range L).filter fun r => decide (r ≠ r₀)
      let expected :=
        otherR.map fun r => if r < r₀ then (off + r, off + r₀) else (off + r₀, off + r)
      have hexp_nd : expected.Nodup := by
        refine ((List.nodup_range).filter _).map_on fun a ha b hb hab => ?_
        simp only [otherR, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
        split_ifs at hab <;> simp only [Prod.mk.injEq] at hab <;> omega
      have hperm : (cliqueE.filter fun e => decide (e.1 = v ∨ e.2 = v)).Perm expected := by
        rw [List.perm_ext_iff_of_nodup (hnodup_clique.filter _) hexp_nd]
        intro e
        simp only [List.mem_filter, decide_eq_true_eq, expected, otherR, List.mem_map,
          List.mem_range]
        constructor
        · rintro ⟨he, hor⟩
          obtain ⟨r, hr, hne, ⟨hlt1, rfl⟩ | ⟨hlt2, rfl⟩⟩ := (hsub e he).mp hor
          · exact ⟨r, ⟨hr, hne⟩, by simp [hlt1]⟩
          · exact ⟨r, ⟨hr, hne⟩, by simp [Nat.not_lt.mpr hlt2.le]⟩
        · rintro ⟨r, ⟨hr, hne⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · simp only [cliqueE, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq]
            split_ifs with hlt1
            · exact ⟨j₀, hj₀, r, hr, r₀, ⟨hr₀, hlt1⟩, rfl⟩
            · exact ⟨j₀, hj₀, r₀, hr₀, r, ⟨hr, by omega⟩, rfl⟩
          · split_ifs <;> simp [off, hv_eq]
      rw [hperm.length_eq]
      simp only [expected, otherR, List.length_map]
      have hcard : ((List.range L).filter fun r => decide (r ≠ r₀)).length +
          ((List.range L).filter fun r => decide (r = r₀)).length = L := by
        have hlen := length_filter_add_not (List.range L) (fun r => decide (r = r₀))
        rw [List.length_range] at hlen
        have heq : ((List.range L).filter fun r => decide (r ≠ r₀)) =
            ((List.range L).filter fun r => !decide (r = r₀)) := by
          apply List.filter_congr; intro r _; simp
        rw [heq]; omega
      have heq1 : ((List.range L).filter fun r => decide (r = r₀)).length = 1 := by
        have hnd : ((List.range L).filter fun r => decide (r = r₀)).Nodup :=
          (List.nodup_range).filter _
        have hmem : r₀ ∈ ((List.range L).filter fun r => decide (r = r₀)) := by
          simp [hr₀]
        cases hF : ((List.range L).filter fun r => decide (r = r₀)) with
        | nil => simp [hF] at hmem
        | cons a as =>
          cases as with
          | nil => rfl
          | cons b bs =>
            have ha : a = r₀ := by
              have : a ∈ (List.range L).filter fun r => decide (r = r₀) := hF ▸ List.mem_cons_self
              simpa using (List.mem_filter.mp this).2
            have hb : b = r₀ := by
              have : b ∈ (List.range L).filter fun r => decide (r = r₀) :=
                hF ▸ List.mem_cons_of_mem _ List.mem_cons_self
              simpa using (List.mem_filter.mp this).2
            rw [hF, List.nodup_cons] at hnd
            exact absurd (by rw [ha, ← hb]; exact List.mem_cons_self) hnd.1
      omega
    have hclen_23 : (Φ.clauses.getD j₀ []).length = 2 ∨ (Φ.clauses.getD j₀ []).length = 3 := by
      rw [List.getD_eq_getElem _ _ hj₀]
      exact (hΦ.2.2.1 _ (List.getElem_mem hj₀)).1
    rw [hvar0, hcl_len, hconf1]
    rcases hclen_23 with h2 | h3 <;> omega

theorem cnf3RegToSubcubicIS_mem_iff {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    cnf3RegToSubcubicIS Φ ∈ SubcubicIndependentSet ↔ Φ ∈ ThreeSatThreeReg := by
  have hval := cnf3RegToSubcubicIS_isValid hΦ
  simp only [SubcubicIndependentSet, ThreeSatThreeReg_eq, Set.mem_ofPred_eq, hval, hΦ, true_and]
  set I := cnf3RegToSubcubicIS Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  constructor
  · rintro ⟨S, hS_lt, hS_card, hS_ind⟩
    -- Partition `S` into variable pairs `P_v = {2v, 2v+1}` and clause cliques `C_j`.
    let varPart (v : ℕ) : Finset ℕ := S.filter fun u => u = 2 * v ∨ u = 2 * v + 1
    let clPart (j : ℕ) : Finset ℕ :=
      S.filter fun u =>
        2 * n + clauseOffset Φ.clauses j ≤ u ∧
          u < 2 * n + clauseOffset Φ.clauses j + (Φ.clauses.getD j []).length
    have hvar_le : ∀ v < n, (varPart v).card ≤ 1 := by
      intro v hv
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [varPart, Finset.mem_filter] at ha hb
      have hedge : (2 * v, 2 * v + 1) ∈ I.edges := by
        apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩
      have hni := hS_ind (2 * v, 2 * v + 1) hedge
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact absurd ⟨ha.1, hb.1⟩ hni
      · exact absurd ⟨hb.1, ha.1⟩ hni
      · rfl
    have hcl_le : ∀ j < m, (clPart j).card ≤ 1 := by
      intro j hj
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [clPart, Finset.mem_filter] at ha hb
      by_contra hne
      set off := 2 * n + clauseOffset Φ.clauses j
      set len := (Φ.clauses.getD j []).length
      have hmk : ∀ r₁ r₂, r₁ < r₂ → r₁ < len → r₂ < len → (off + r₁, off + r₂) ∈ I.edges := by
        intro r₁ r₂ h12 hr₁ hr₂
        apply List.mem_append_left; apply List.mem_append_right
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨j, hj, r₁, hr₁, r₂, ⟨hr₂, h12⟩, rfl⟩
      rcases lt_or_gt_of_ne hne with hab | hba
      · have := hmk (a - off) (b - off) (by omega) (by omega) (by omega)
        have ha' : off + (a - off) = a := by omega
        have hb' : off + (b - off) = b := by omega
        rw [ha', hb'] at this
        exact hS_ind _ this ⟨ha.1, hb.1⟩
      · have := hmk (b - off) (a - off) (by omega) (by omega) (by omega)
        have ha' : off + (a - off) = a := by omega
        have hb' : off + (b - off) = b := by omega
        rw [ha', hb'] at this
        exact hS_ind _ this ⟨hb.1, ha.1⟩
    have hcover : S ⊆ (Finset.range n).biUnion varPart ∪ (Finset.range m).biUnion clPart := by
      intro u hu
      have hult := hS_lt u hu
      by_cases h2n : u < 2 * n
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨u / 2, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hu, by omega⟩⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        have hu_off : u - 2 * n < totalLiterals Φ.clauses := by
          dsimp only [I, cnf3RegToSubcubicIS] at hult; omega
        suffices ∀ (φ : CNF ℕ) (k : ℕ), k < totalLiterals φ →
            ∃ j < φ.length, clauseOffset φ j ≤ k ∧ k < clauseOffset φ j + (φ.getD j []).length by
          obtain ⟨j, hj, hlo, hhi⟩ := this Φ.clauses (u - 2 * n) hu_off
          exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hu, by omega, by omega⟩⟩
        intro φ
        induction φ with
        | nil => intro k hk; simp [totalLiterals] at hk
        | cons c cs ih =>
          intro k hk
          simp only [totalLiterals, List.map_cons, List.sum_cons] at hk
          by_cases hkc : k < c.length
          · exact ⟨0, by simp, by simp [clauseOffset], by simpa [clauseOffset] using hkc⟩
          · obtain ⟨j, hj, hlo, hhi⟩ := ih (k - c.length) (by unfold totalLiterals; omega)
            refine ⟨j + 1, by simp [hj], ?_, ?_⟩
            · unfold clauseOffset at hlo ⊢
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
            · unfold clauseOffset at hhi ⊢
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
                List.getD_cons_succ]; omega
    have hsum_le : S.card ≤ (∑ v ∈ Finset.range n, (varPart v).card) +
        ∑ j ∈ Finset.range m, (clPart j).card := by
      calc S.card
          ≤ ((Finset.range n).biUnion varPart ∪ (Finset.range m).biUnion clPart).card :=
            Finset.card_le_card hcover
        _ ≤ ((Finset.range n).biUnion varPart).card + ((Finset.range m).biUnion clPart).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ v ∈ Finset.range n, (varPart v).card) + ∑ j ∈ Finset.range m, (clPart j).card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    have hsum_var : ∑ v ∈ Finset.range n, (varPart v).card ≤ n := by
      calc ∑ v ∈ Finset.range n, (varPart v).card
          ≤ ∑ _v ∈ Finset.range n, 1 :=
            Finset.sum_le_sum fun v hv => hvar_le v (Finset.mem_range.mp hv)
        _ = n := by simp
    have hsum_cl : ∑ j ∈ Finset.range m, (clPart j).card ≤ m := by
      calc ∑ j ∈ Finset.range m, (clPart j).card
          ≤ ∑ _j ∈ Finset.range m, 1 :=
            Finset.sum_le_sum fun j hj => hcl_le j (Finset.mem_range.mp hj)
        _ = m := by simp
    have hsum_var_eq : ∑ v ∈ Finset.range n, (varPart v).card = n := by
      dsimp only [I, cnf3RegToSubcubicIS] at hS_card; omega
    have hsum_cl_eq : ∑ j ∈ Finset.range m, (clPart j).card = m := by
      dsimp only [I, cnf3RegToSubcubicIS] at hS_card; omega
    have hvar_eq1 : ∀ v < n, (varPart v).card = 1 := by
      intro v hv
      by_contra hne
      have h0 : (varPart v).card = 0 := by have := hvar_le v hv; omega
      have hlt' : ∑ u ∈ Finset.range n, (varPart u).card < ∑ _u ∈ Finset.range n, 1 :=
        Finset.sum_lt_sum (fun u hu => hvar_le u (Finset.mem_range.mp hu))
          ⟨v, Finset.mem_range.mpr hv, by omega⟩
      simp at hlt'; omega
    have hcl_eq1 : ∀ j < m, (clPart j).card = 1 := by
      intro j hj
      by_contra hne
      have h0 : (clPart j).card = 0 := by have := hcl_le j hj; omega
      have hlt' : ∑ k ∈ Finset.range m, (clPart k).card < ∑ _k ∈ Finset.range m, 1 :=
        Finset.sum_lt_sum (fun k hk => hcl_le k (Finset.mem_range.mp hk))
          ⟨j, Finset.mem_range.mpr hj, by omega⟩
      simp at hlt'; omega
    -- Define truth assignment `σ v = true ↔ 2 * v ∈ S`.
    refine ⟨fun v => decide (2 * v ∈ S), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hcl_eq1 j hj)
    have hu_mem : u ∈ clPart j := by rw [hu]; exact Finset.mem_singleton_self u
    simp only [clPart, Finset.mem_filter] at hu_mem
    set off := 2 * n + clauseOffset Φ.clauses j
    set r := u - off
    have hget : Φ.clauses.getD j [] = Φ.clauses[j] := List.getD_eq_getElem _ _ hj
    have hr : r < Φ.clauses[j].length := by rw [← hget]; omega
    have hu_eq : u = off + r := by omega
    set l := Φ.clauses[j][r]
    have hl_mem : l ∈ Φ.clauses[j] := List.getElem_mem hr
    have hl_lt : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl_mem
    have hconf_e : (2 * l.1 + (if l.2 then 1 else 0), u) ∈ I.edges := by
      apply List.mem_append_right
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨j, hj, r, by rwa [hget], ?_⟩
      have hlget : (Φ.clauses.getD j []).getD r (0, true) = l := by
        rw [hget, List.getD_eq_getElem _ _ hr]
      rw [hlget, ← hu_eq]
    have hnot_comp : (2 * l.1 + if l.2 then 1 else 0) ∉ S := fun h =>
      hS_ind _ hconf_e ⟨h, hu_mem.1⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hvar_eq1 l.1 hl_lt)
    have hw_mem : w ∈ varPart l.1 := by rw [hw]; exact Finset.mem_singleton_self w
    simp only [varPart, Finset.mem_filter] at hw_mem
    rw [Clause.eval_eq_true_iff]
    refine ⟨l, hl_mem, ?_⟩
    cases hl2 : l.2 with
    | true =>
      simp only [hl2, ↓reduceIte] at hnot_comp
      rcases hw_mem.2 with rfl | rfl
      · simp [hw_mem.1]
      · exact absurd hw_mem.1 hnot_comp
    | false =>
      simp only [hl2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hnot_comp
      simp [hnot_comp]
  · rintro ⟨σ, hσ⟩
    have hcl_wit : ∀ j : Fin m, ∃ r < (Φ.clauses.getD j.1 []).length,
        ((Φ.clauses.getD j.1 []).getD r (0, true)).eval σ = true := by
      intro j
      have hce := (CNF.eval_eq_true_iff σ Φ.clauses).mp hσ Φ.clauses[j.1] (List.getElem_mem j.2)
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff σ _).mp hce
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hget : Φ.clauses.getD j.1 [] = Φ.clauses[j.1] := List.getD_eq_getElem _ _ j.2
      refine ⟨r, by rwa [hget], ?_⟩
      rw [hget, List.getD_eq_getElem _ _ hr]
      simp [Literal.eval, hle]
    choose pick hpick_lt hpick_true using hcl_wit
    let Svar : Finset ℕ := (Finset.range n).image fun v => 2 * v + if σ v then 0 else 1
    let Scl : Finset ℕ := Finset.univ.image fun j : Fin m =>
      2 * n + clauseOffset Φ.clauses j.1 + pick j
    refine ⟨Svar ∪ Scl, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · simp only [Svar, Finset.mem_image, Finset.mem_range] at h1
        rcases h1 with ⟨v, hv, rfl⟩
        dsimp only [I, cnf3RegToSubcubicIS]
        cases σ v <;> simp <;> omega
      · simp only [Scl, Finset.mem_image, Finset.mem_univ, true_and] at h2
        rcases h2 with ⟨j, rfl⟩
        have := clauseOffset_add_lt j.2 (hpick_lt j)
        dsimp only [I, cnf3RegToSubcubicIS]; omega
    · have hdisj : Disjoint Svar Scl := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Svar, Finset.mem_image, Finset.mem_range] at h1
        simp only [Scl, Finset.mem_image, Finset.mem_univ, true_and] at h2
        rcases h1 with ⟨v, hv, rfl⟩
        rcases h2 with ⟨j, heq⟩
        split_ifs at heq <;> omega
      have hcardV : Svar.card = n := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a _ b _ hab
        dsimp only at hab
        split_ifs at hab <;> omega
      have hcardC : Scl.card = m := by
        rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
        intro j₁ _ j₂ _ heq
        dsimp only at heq
        have hinj := occVertex_inj j₁.2 j₂.2 (hpick_lt j₁) (hpick_lt j₂) (by omega)
        exact Fin.ext hinj.1
      rw [Finset.card_union_of_disjoint hdisj, hcardV, hcardC]
      exact le_rfl
    · intro e he ⟨h1, h2⟩
      have hSvar_lt : ∀ u ∈ Svar, u < 2 * n := by
        intro u hu
        simp only [Svar, Finset.mem_image, Finset.mem_range] at hu
        rcases hu with ⟨v, hv, rfl⟩
        cases σ v <;> simp <;> omega
      have hScl_ge : ∀ u ∈ Scl, 2 * n ≤ u := by
        intro u hu
        simp only [Scl, Finset.mem_image, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨j, rfl⟩; omega
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with hvE | hclE
        · simp only [List.mem_map, List.mem_range] at hvE
          rcases hvE with ⟨v, hv, rfl⟩
          have ha : 2 * v ∈ Svar := by
            rcases Finset.mem_union.mp h1 with h | h
            · exact h
            · have := hScl_ge _ h; omega
          have hb : 2 * v + 1 ∈ Svar := by
            rcases Finset.mem_union.mp h2 with h | h
            · exact h
            · have := hScl_ge _ h; omega
          simp only [Svar, Finset.mem_image, Finset.mem_range] at ha hb
          rcases ha with ⟨v₁, _, hv₁⟩
          rcases hb with ⟨v₂, _, hv₂⟩
          cases hσ1 : σ v₁ <;> cases hσ2 : σ v₂ <;> simp [hσ1, hσ2] at hv₁ hv₂
          · omega
          · omega
          · have hv12 : v₁ = v₂ := by omega
            subst hv12
            rw [hσ1] at hσ2
            exact Bool.noConfusion hσ2
          · omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hclE
          rcases hclE with ⟨j, hj, r₁, hr₁, r₂, ⟨hr₂, hlt⟩, rfl⟩
          have ha : 2 * n + clauseOffset Φ.clauses j + r₁ ∈ Scl := by
            rcases Finset.mem_union.mp h1 with h | h
            · have := hSvar_lt _ h; omega
            · exact h
          have hb : 2 * n + clauseOffset Φ.clauses j + r₂ ∈ Scl := by
            rcases Finset.mem_union.mp h2 with h | h
            · have := hSvar_lt _ h; omega
            · exact h
          simp only [Scl, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with ⟨j₁, hj₁⟩
          rcases hb with ⟨j₂, hj₂⟩
          have hi1 := occVertex_inj j₁.2 hj (hpick_lt j₁) hr₁ (by omega)
          have hi2 := occVertex_inj j₂.2 hj (hpick_lt j₂) hr₂ (by omega)
          have hj12 : j₁ = j₂ := Fin.ext (hi1.1.trans hi2.1.symm)
          subst hj12
          omega
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h3
        rcases h3 with ⟨j, hj, r, hr, rfl⟩
        set l := (Φ.clauses.getD j []).getD r (0, true)
        have hget : Φ.clauses.getD j [] = Φ.clauses[j] := List.getD_eq_getElem _ _ hj
        have hl_lt : l.1 < n := by
          have hl : l ∈ Φ.clauses[j] := by
            dsimp only [l]; rw [hget, List.getD_eq_getElem _ _ (by rwa [← hget])]
            exact List.getElem_mem _
          exact (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
        have ha : (2 * l.1 + if l.2 then 1 else 0) ∈ Svar := by
          rcases Finset.mem_union.mp h1 with h | h
          · exact h
          · have hge := hScl_ge _ h; split_ifs at hge <;> omega
        have hb : 2 * n + clauseOffset Φ.clauses j + r ∈ Scl := by
          rcases Finset.mem_union.mp h2 with h | h
          · have := hSvar_lt _ h; omega
          · exact h
        simp only [Scl, Finset.mem_image, Finset.mem_univ, true_and] at hb
        rcases hb with ⟨j₁, hj₁⟩
        have hinj := occVertex_inj j₁.2 hj (hpick_lt j₁) hr (by omega)
        have hj_eq : j₁ = ⟨j, hj⟩ := Fin.ext hinj.1
        subst hj_eq
        have hr_eq : r = pick ⟨j, hj⟩ := hinj.2.symm
        subst hr_eq
        have hl_true : l.eval σ = true := hpick_true ⟨j, hj⟩
        simp only [Svar, Finset.mem_image, Finset.mem_range] at ha
        rcases ha with ⟨v, _, hv⟩
        simp only [Literal.eval] at hl_true
        cases hl2 : l.2 <;> cases hσv : σ v <;> simp [hl2, hσv] at hv hl_true
        · omega
        · have hv_eq : v = l.1 := by omega
          subst hv_eq; simp [hσv] at hl_true
        · have hv_eq : v = l.1 := by omega
          subst hv_eq; simp [hσv] at hl_true
        · omega

/-- Polynomial-time total reduction from `ThreeSatThreeReg` to `SubcubicIndependentSet`
(valid `ThreeSatThreeReg` instances map via `cnf3RegToSubcubicIS`, others to a fixed valid
no-instance). -/
@[expose] def cnf3RegToSubcubicISTotal (Φ : CNF3Reg) : SubcubicISInstance :=
  if Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
     !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
       (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
     !((List.range Φ.numVars).all fun v =>
       decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
         1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
     !(Φ.clauses.all fun c =>
       (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) then
    ⟨2, [(0, 1)], 2⟩
  else
    cnf3RegToSubcubicIS Φ

private lemma list_nodup_iff_all_count_eq_one {α : Type*} [DecidableEq α] (l : List α) :
    l.Nodup ↔ ∀ x ∈ l, l.count x = 1 := by
  constructor
  · intro h x hx
    have hle := List.nodup_iff_count_le_one.mp h x
    have hpos : 0 < l.count x := List.count_pos_iff.mpr hx
    omega
  · intro h
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hx : x ∈ l
    · exact le_of_eq (h x hx)
    · rw [List.count_eq_zero_of_not_mem hx]; omega

theorem cnf3RegToSubcubicISTotal_mem_iff (Φ : CNF3Reg) :
    cnf3RegToSubcubicISTotal Φ ∈ SubcubicIndependentSet ↔ Φ ∈ ThreeSatThreeReg := by
  have hno : (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance) ∉ SubcubicIndependentSet := by
    rintro ⟨_, S, hS_lt, hS_card, hS_ind⟩
    have hsub : S ⊆ {0, 1} := by
      intro x hx
      have hlt : x < 2 := hS_lt x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have heq : S = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by simpa using hS_card)
    exact hS_ind (0, 1) List.mem_cons_self ⟨by rw [heq]; simp, by rw [heq]; simp⟩
  by_cases hval : Φ.IsValid
  · have hcond :
        (Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
          !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
            (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
          !((List.range Φ.numVars).all fun v =>
            decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
              1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
          !(Φ.clauses.all fun c =>
            (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))) = false := by
      rcases hval with ⟨hne, h1, hcl, hreg⟩
      have b1 : Φ.clauses.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      have b2 : decide (Φ.numVars = 0) = false := by simp; omega
      have b3 : (Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) = true := by
        rw [List.all_eq_true]
        intro c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map]
        exact ⟨(hcl c hc).1, fun v ⟨l, hl, hlv⟩ => hlv ▸ (hcl c hc).2.2 l hl⟩
      have b4 : ((List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) = true := by
        rw [List.all_eq_true]
        intro v hv
        simp only [decide_eq_true_eq]
        exact hreg v (List.mem_range.mp hv)
      have b5 : (Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)) = true := by
        rw [List.all_eq_true]
        intro c hc
        rw [List.all_eq_true]
        intro v hv
        exact decide_eq_true ((list_nodup_iff_all_count_eq_one _).mp (hcl c hc).2.1 v hv)
      rw [b1, b2, b3, b4, b5]; rfl
    unfold cnf3RegToSubcubicISTotal
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact cnf3RegToSubcubicIS_mem_iff hval
  · have hcond :
        (Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
          !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
            (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
          !((List.range Φ.numVars).all fun v =>
            decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
              1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
          !(Φ.clauses.all fun c =>
            (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))) = true := by
      by_contra hne
      rw [Bool.not_eq_true] at hne
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_eq_false_iff,
        decide_eq_false_iff_not, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_map, List.mem_range] at hne
      apply hval
      refine ⟨hne.1.1.1.1, by omega, ?_, ?_⟩
      · intro c hc
        obtain ⟨hlen, hvlt⟩ := hne.1.1.2 c hc
        refine ⟨hlen, (list_nodup_iff_all_count_eq_one _).mpr fun v hv => ?_,
          fun l hl => hvlt l.1 ⟨l, hl, rfl⟩⟩
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        exact hne.2 c hc l.1 ⟨l, hl, rfl⟩
      · exact fun v hv => hne.1.2 v hv
    unfold cnf3RegToSubcubicISTotal
    rw [hcond]
    simp [hno, ThreeSatThreeReg_eq, hval]

private lemma clauseOffset_eq_flatten_length (φ : CNF ℕ) (j : ℕ) :
    clauseOffset φ j = (φ.take j).flatten.length := by
  simp [clauseOffset, List.length_flatten]

private lemma totalLiterals_eq_flatten_length (φ : CNF ℕ) :
    totalLiterals φ = φ.flatten.length := by
  simp [totalLiterals, List.length_flatten]

private lemma list_count_eq_filter_length {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    l.count x = (l.filter fun y => y == x).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases h : a = x
    · subst h; simp [ih]
    · have hne : (a == x) = false := beq_false_of_ne h
      simp [hne, ih]

theorem computableInPolyTime_cnf3RegToSubcubicISTotal :
    ComputableInPolyTime cnf3RegToSubcubicISTotal encCNF3Reg encSubcubicIS := by
  have hnumVarsU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary := by
    fun_prop
  have hnumVarsB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
    unary_to_binary.comp hnumVarsU
  have hclauses : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses) encCNF3Reg encCNF := by
    fun_prop
  have hposU : ComputableInPolyTime
      (fun p : CNF3Reg × ℕ => CNF3Reg.posCount p.1.clauses p.2)
      (encPair encCNF3Reg encUnary) encUnary := by
    dsimp only [CNF3Reg.posCount_eq]
    have hf : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, true))
        (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have h2B : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hrhs : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, true))
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
          (encPair encNat encBool) := h2B.prod (const true)
      exact ComputableInPolyTime.beq (snd _ _) hrhs
    exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
  have hnegU : ComputableInPolyTime
      (fun p : CNF3Reg × ℕ => CNF3Reg.negCount p.1.clauses p.2)
      (encPair encCNF3Reg encUnary) encUnary := by
    dsimp only [CNF3Reg.negCount_eq]
    have hf : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => p.1.clauses.flatten.filter fun l => l == (p.2, false))
        (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have h2B : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)) encNat :=
        unary_to_binary.comp (by fun_prop)
      have hrhs : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => (q.1.2, false))
          (encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool))
          (encPair encNat encBool) := h2B.prod (const false)
      exact ComputableInPolyTime.beq (snd _ _) hrhs
    exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hf
  have hcond : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        Φ.clauses.isEmpty || decide (Φ.numVars = 0) ||
        !(Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars)) ||
        !((List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v)) ||
        !(Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1)))
      encCNF3Reg encBool := by
    have hb1 : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.isEmpty)
        encCNF3Reg encBool := by fun_prop
    have hb2 : ComputableInPolyTime (fun Φ : CNF3Reg => decide (Φ.numVars = 0))
        encCNF3Reg encBool := by fun_prop
    have hb3 : ComputableInPolyTime
        (fun Φ : CNF3Reg => Φ.clauses.all fun c => decide (c.length = 2 ∨ c.length = 3) &&
          (c.map Prod.fst).all fun v => decide (v < Φ.numVars))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput hclauses ?_
      have hlen : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ => decide (p.2.length = 2 ∨ p.2.length = 3))
          (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by fun_prop
      have hvars : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ => p.2.map Prod.fst)
          (encPair encCNF3Reg (encList (encPair encNat encBool))) (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (snd _ _) ?_
        fun_prop
      have hlt : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ =>
            (p.2.map Prod.fst).all fun v => decide (v < p.1.numVars))
          (encPair encCNF3Reg (encList (encPair encNat encBool))) encBool := by
        refine ComputableInPolyTime.allWithInput hvars ?_
        have hnvB : ComputableInPolyTime
            (fun q : (CNF3Reg × Clause ℕ) × ℕ => q.1.1.numVars)
            (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encNat :=
          hnumVarsB.comp (by fun_prop)
        fun_prop
      fun_prop
    have hb4 : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.numVars).all fun v =>
          decide (CNF3Reg.posCount Φ.clauses v + CNF3Reg.negCount Φ.clauses v = 3 ∧
            1 ≤ CNF3Reg.posCount Φ.clauses v ∧ 1 ≤ CNF3Reg.negCount Φ.clauses v))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      fun_prop
    have hb5 : ComputableInPolyTime
        (fun Φ : CNF3Reg => Φ.clauses.all fun c =>
          (c.map Prod.fst).all fun v => decide ((c.map Prod.fst).count v = 1))
        encCNF3Reg encBool := by
      refine ComputableInPolyTime.allWithInput hclauses ?_
      have hvars : ComputableInPolyTime
          (fun p : CNF3Reg × Clause ℕ => p.2.map Prod.fst)
          (encPair encCNF3Reg (encList (encPair encNat encBool))) (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (snd _ _) ?_
        fun_prop
      refine ComputableInPolyTime.allWithInput hvars ?_
      have hcnt : ComputableInPolyTime
          (fun q : (CNF3Reg × Clause ℕ) × ℕ => (q.1.2.map Prod.fst).count q.2)
          (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat) encUnary := by
        have hflt : ComputableInPolyTime
            (fun q : (CNF3Reg × Clause ℕ) × ℕ =>
              (q.1.2.map Prod.fst).filter fun y => y == q.2)
            (encPair (encPair encCNF3Reg (encList (encPair encNat encBool))) encNat)
            (encList encNat) := by
          refine ComputableInPolyTime.filterWithInput (hvars.comp (fst _ _)) ?_
          exact ComputableInPolyTime.beq (snd _ _) ((snd _ _).comp (fst _ _))
        rw [show (fun q : (CNF3Reg × Clause ℕ) × ℕ => (q.1.2.map Prod.fst).count q.2) =
            (fun q => ((q.1.2.map Prod.fst).filter fun y => y == q.2).length) from
          funext fun q => list_count_eq_filter_length (q.1.2.map Prod.fst) q.2]
        exact (ComputableInPolyTime.length_list encNat).comp hflt
      fun_prop
    fun_prop
  have hmain : ComputableInPolyTime cnf3RegToSubcubicIS encCNF3Reg encSubcubicIS := by
    have hoffU : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => clauseOffset p.1.clauses p.2)
        (encPair encCNF3Reg encUnary) encUnary := by
      rw [show (fun p : CNF3Reg × ℕ => clauseOffset p.1.clauses p.2) =
          (fun p => (p.1.clauses.take p.2).flatten.length) from
        funext fun p => clauseOffset_eq_flatten_length p.1.clauses p.2]
      fun_prop
    have htotU : ComputableInPolyTime
        (fun Φ : CNF3Reg => totalLiterals Φ.clauses) encCNF3Reg encUnary := by
      rw [show (fun Φ : CNF3Reg => totalLiterals Φ.clauses) =
          (fun Φ => Φ.clauses.flatten.length) from
        funext fun Φ => totalLiterals_eq_flatten_length Φ.clauses]
      fun_prop
    have hnumNodes : ComputableInPolyTime
        (fun Φ : CNF3Reg => 2 * Φ.numVars + totalLiterals Φ.clauses) encCNF3Reg encUnary := by
      fun_prop
    have htarget : ComputableInPolyTime
        (fun Φ : CNF3Reg => Φ.numVars + Φ.clauses.length) encCNF3Reg encNat := by
      have hu : ComputableInPolyTime
          (fun Φ : CNF3Reg => Φ.numVars + Φ.clauses.length) encCNF3Reg encUnary := by fun_prop
      exact unary_to_binary.comp hu
    have hvarE : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.numVars).map fun v => (2 * v, 2 * v + 1))
        encCNF3Reg (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hvB : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2)
          (encPair encCNF3Reg encUnary) encNat := unary_to_binary.comp (by fun_prop)
      fun_prop
    have hcliqueE : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          (List.range Φ.clauses.length).flatMap fun j =>
            let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
            let len := (Φ.clauses.getD j []).length
            (List.range len).flatMap fun r₁ =>
              ((List.range len).filter fun r₂ => decide (r₁ < r₂)).map fun r₂ =>
                (off + r₁, off + r₂))
        encCNF3Reg (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have hlenJ : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => (p.1.clauses.getD p.2 []).length)
          (encPair encCNF3Reg encUnary) encUnary := by fun_prop
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have hfilt : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × ℕ =>
            (List.range (q.1.1.clauses.getD q.1.2 []).length).filter fun r₂ => decide (q.2 < r₂))
          (encPair (encPair encCNF3Reg encUnary) encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
        fun_prop
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have hproj : ComputableInPolyTime
          (fun t : ((CNF3Reg × ℕ) × ℕ) × ℕ => t.1.1)
          (encPair (encPair (encPair encCNF3Reg encUnary) encUnary) encUnary)
          (encPair encCNF3Reg encUnary) := (fst _ _).comp (fst _ _)
      have hoff' := hoffU.comp hproj
      have h1U : ComputableInPolyTime
          (fun t : ((CNF3Reg × ℕ) × ℕ) × ℕ =>
            2 * t.1.1.1.numVars + clauseOffset t.1.1.1.clauses t.1.1.2 + t.1.2)
          (encPair (encPair (encPair encCNF3Reg encUnary) encUnary) encUnary) encUnary := by
        fun_prop
      have h2U : ComputableInPolyTime
          (fun t : ((CNF3Reg × ℕ) × ℕ) × ℕ =>
            2 * t.1.1.1.numVars + clauseOffset t.1.1.1.clauses t.1.1.2 + t.2)
          (encPair (encPair (encPair encCNF3Reg encUnary) encUnary) encUnary) encUnary := by
        fun_prop
      exact (unary_to_binary.comp h1U).prod (unary_to_binary.comp h2U)
    have hconfE : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          (List.range Φ.clauses.length).flatMap fun j =>
            let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
            let c := Φ.clauses.getD j []
            (List.range c.length).map fun r =>
              let l := c.getD r (0, true)
              (2 * l.1 + if l.2 then 1 else 0, off + r))
        encCNF3Reg (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have hlenJ : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => (p.1.clauses.getD p.2 []).length)
          (encPair encCNF3Reg encUnary) encUnary := by fun_prop
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hl : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × ℕ => (q.1.1.clauses.getD q.1.2 []).getD q.2 (0, true))
          (encPair (encPair encCNF3Reg encUnary) encUnary) (encPair encNat encBool) := by
        have hc : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × ℕ => q.1.1.clauses.getD q.1.2 [])
            (encPair (encPair encCNF3Reg encUnary) encUnary)
            (encList (encPair encNat encBool)) := by fun_prop
        fun_prop
      have hfst : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × ℕ =>
            let l := (q.1.1.clauses.getD q.1.2 []).getD q.2 (0, true)
            2 * l.1 + if l.2 then 1 else 0)
          (encPair (encPair encCNF3Reg encUnary) encUnary) encNat := by
        have h1 : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × ℕ =>
              2 * ((q.1.1.clauses.getD q.1.2 []).getD q.2 (0, true)).1)
            (encPair (encPair encCNF3Reg encUnary) encUnary) encNat := by fun_prop
        have h2 : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × ℕ =>
              if ((q.1.1.clauses.getD q.1.2 []).getD q.2 (0, true)).2 then 1 else 0)
            (encPair (encPair encCNF3Reg encUnary) encUnary) encNat :=
          ComputableInPolyTime.ite ((snd _ _).comp hl) (const 1) (const 0)
        fun_prop
      have hsndU : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × ℕ =>
            2 * q.1.1.numVars + clauseOffset q.1.1.clauses q.1.2 + q.2)
          (encPair (encPair encCNF3Reg encUnary) encUnary) encUnary := by
        have hoff' := hoffU.comp (fst (encPair encCNF3Reg encUnary) encUnary)
        fun_prop
      exact hfst.prod (unary_to_binary.comp hsndU)
    have hedges' : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          ((List.range Φ.numVars).map fun v => (2 * v, 2 * v + 1)) ++
          ((List.range Φ.clauses.length).flatMap fun j =>
            let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
            let len := (Φ.clauses.getD j []).length
            (List.range len).flatMap fun r₁ =>
              ((List.range len).filter fun r₂ => decide (r₁ < r₂)).map fun r₂ =>
                (off + r₁, off + r₂)) ++
          ((List.range Φ.clauses.length).flatMap fun j =>
            let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
            let c := Φ.clauses.getD j []
            (List.range c.length).map fun r =>
              let l := c.getD r (0, true)
              (2 * l.1 + if l.2 then 1 else 0, off + r)))
        encCNF3Reg (encList (encPair encNat encNat)) := by fun_prop
    change ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        { numNodes := 2 * Φ.numVars + totalLiterals Φ.clauses
          edges :=
            ((List.range Φ.numVars).map fun v => (2 * v, 2 * v + 1)) ++
            ((List.range Φ.clauses.length).flatMap fun j =>
              let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
              let len := (Φ.clauses.getD j []).length
              (List.range len).flatMap fun r₁ =>
                ((List.range len).filter fun r₂ => decide (r₁ < r₂)).map fun r₂ =>
                  (off + r₁, off + r₂)) ++
            ((List.range Φ.clauses.length).flatMap fun j =>
              let off := 2 * Φ.numVars + clauseOffset Φ.clauses j
              let c := Φ.clauses.getD j []
              (List.range c.length).map fun r =>
                let l := c.getD r (0, true)
                (2 * l.1 + if l.2 then 1 else 0, off + r))
          target := Φ.numVars + Φ.clauses.length })
      encCNF3Reg encSubcubicIS
    exact encSubcubicIS_mk_polyTime hnumNodes hedges' htarget
  unfold cnf3RegToSubcubicISTotal
  exact ComputableInPolyTime.ite hcond (const (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance)) hmain

theorem subcubicIndependentSet_npHard : NPHard encSubcubicIS SubcubicIndependentSet :=
  threeSatThreeReg_npHard.trans
    ⟨cnf3RegToSubcubicISTotal, computableInPolyTime_cnf3RegToSubcubicISTotal,
      fun Φ => (cnf3RegToSubcubicISTotal_mem_iff Φ).symm⟩

end Papers.arxiv_2403_02198

