module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVSNPHard
public import Papers.arxiv_2404_10023.HolyerGadgets
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Logics.Propositional.CNF.Compact
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Unconditional Holyer Reduction `ThreeSATThree ≤_p TriangleEdgePartition` (`arXiv:2404.10023`, §3)

This module constructs the explicit graph reduction `threeSATThreeToK3EdgePart : CNF ℕ → Graph`
and proves its exact combinatorial correctness:
`threeSATThreeToK3EdgePart φ ∈ TriangleEdgePartition ↔ φ ∈ ThreeSATThree`.

Construction overview (zero vertex-quotienting):
1. Guard `φ` for width `≤ 3` and variable occurrence count `≤ 3`, compact variables via
   `CNF.compact` into `{0, ..., N - 1}` (`N = φ.vars.length`), drop tautologies, deduplicate each
   clause, and assign globally unique slots `s ∈ {0, 1, 2}` per variable occurrence.
2. Each variable `v < N` receives a copy `T_v` of the `54`-vertex torus `T_{9,6}` on vertices
   `54 * v + 0, ..., 54 * v + 53`.
3. Each `1`-literal clause `[(v, pol, s)]` omits the `3` edges of port `(pol, s)` on `T_v`, forcing
   `T_v` into state `pol`.
4. Each `2`-literal clause `[l₀, l₁]` attaches the `6` cycle edges of `K_{2,2,2} \ (t₀ ∪ t₁)`
   directly between the ports of `l₀` and `l₁`.
5. Each `3`-literal clause `[l₀, l₁, l₂]` attaches a `K_9` gadget on `l₀`'s port (`t₀`), `l₁`'s
   port (`t₁`), and `3` fresh vertices (`6, 7, 8`), plus an auxiliary buffer torus `T_aux` of
   `54` vertices connecting `t₂ = {0, 6, 7}` (`U(0, 0)` of `T_aux`) to `l₂`'s port (`D(0, 3)` of
   `T_aux`), avoiding any quotienting of variable torus vertices and guaranteeing that every
   triangle lies wholly inside a single gadget.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Finset

/-! ### Section 1: CNF Guarding, Compaction, Simplification, and Slot Assignment -/

/-- Guard checking the syntactic preconditions of `ThreeSATThree`. -/
@[expose] def isThreeSATThreeGuard (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
  (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))

/-- Test whether a clause contains both `(v, true)` and `(v, false)` for some variable `v`. -/
@[expose] def isTautClause (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => (l.1 == l'.1) && (l.2 != l'.2)

/-- Deduplicate a clause of length `≤ 3`. -/
@[expose] def dedupClause (c : Clause ℕ) : Clause ℕ :=
  match c with
  | [] => []
  | [a] => [a]
  | [a, b] => if a == b then [a] else [a, b]
  | a :: b :: d :: _ =>
    let r1 := if a == b then [a] else [a, b]
    if r1.any (fun x => x == d) then r1 else r1 ++ [d]

/-- Compact `φ`, drop tautological clauses, and deduplicate literals within each clause. -/
@[expose] def simplifyCNF (φ : CNF ℕ) : CNF ℕ :=
  ((CNF.compact φ).filter fun c => !isTautClause c).map dedupClause

/-- Occurrence slot of variable `v` in clause index `j` of `ψ`. -/
@[expose] def litSlot (ψ : CNF ℕ) (j v : ℕ) : ℕ :=
  (((List.range j).flatMap fun i => ψ.getD i []).filter fun l => l.1 == v).length

/-- Annotate every literal `(v, pol)` in clause `j` of `ψ` with its occurrence slot `s`. -/
@[expose] def annotateCNF (ψ : CNF ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (List.range ψ.length).map fun j =>
    (ψ.getD j []).map fun l => (l.1, l.2, litSlot ψ j l.1)

/-- Well-formedness invariant on annotated clauses over `N` variables. -/
@[expose] def IsValidAnnotated (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ))) : Prop :=
  (∀ c ∈ clauses, 1 ≤ c.length ∧ c.length ≤ 3) ∧
  (∀ c ∈ clauses, ∀ l ∈ c, l.1 < N ∧ l.2.2 < 3) ∧
  (∀ c ∈ clauses, (c.map Prod.fst).Nodup) ∧
  (∀ j₁ < clauses.length, ∀ j₂ < clauses.length, j₁ ≠ j₂ →
    ∀ l₁ ∈ clauses.getD j₁ [], ∀ l₂ ∈ clauses.getD j₂ [],
      (l₁.1, l₁.2.2) ≠ (l₂.1, l₂.2.2))

private lemma eq_nil_of_cons3_length_le {α : Type*} {a b d : α} {t : List α}
    (hc : (a :: b :: d :: t).length ≤ 3) : t = [] := by
  simp only [List.length_cons] at hc
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem mem_dedupClause_iff {c : Clause ℕ} (hc : c.length ≤ 3) (l : Literal ℕ) :
    l ∈ dedupClause c ↔ l ∈ c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
  · simp [dedupClause]
  · simp [dedupClause]
  · simp only [dedupClause]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · obtain rfl := eq_nil_of_cons3_length_le hc
    simp only [dedupClause]
    by_cases hab : a = b
    · subst hab
      by_cases had : a = d
      · subst had; simp
      · simp [had]
    · by_cases hda : a = d
      · subst hda; simp [hab]; tauto
      · by_cases hdb : b = d
        · subst hdb; simp [hab]
        · simp [hab, hda, hdb]

private theorem dedupClause_length_le {c : Clause ℕ} (hc : c.length ≤ 3) :
    (dedupClause c).length ≤ 3 := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
  · simp [dedupClause]
  · simp [dedupClause]
  · simp only [dedupClause]; split_ifs <;> simp
  · simp only [dedupClause]; split_ifs <;> simp

private theorem dedupClause_vars_nodup {c : Clause ℕ} (hc : c.length ≤ 3)
    (hnt : isTautClause c = false) :
    ((dedupClause c).map Prod.fst).Nodup := by
  have hno_opp : ∀ x ∈ c, ∀ y ∈ c, x.1 = y.1 → x.2 = y.2 := by
    intro x hx y hy hv
    by_contra hpol
    have ht : isTautClause c = true := by
      simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨x, hx, y, hy, hv, hpol⟩
    rw [hnt] at ht; cases ht
  have heq_of_fst : ∀ x ∈ c, ∀ y ∈ c, x.1 = y.1 → x = y := fun x hx y hy hv =>
    Prod.ext hv (hno_opp x hx y hy hv)
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
  · simp [dedupClause]
  · simp [dedupClause]
  · simp only [dedupClause]
    by_cases hab : a = b
    · simp [hab]
    · have hne : a.1 ≠ b.1 := fun h => hab (heq_of_fst a (by simp) b (by simp) h)
      simp [hab, hne]
  · obtain rfl := eq_nil_of_cons3_length_le hc
    simp only [dedupClause]
    by_cases hab : a = b
    · subst hab
      by_cases had : a = d
      · simp [had]
      · have hne : a.1 ≠ d.1 := fun h => had (heq_of_fst a (by simp) d (by simp) h)
        simp [had, hne]
    · have hne_ab : a.1 ≠ b.1 := fun h => hab (heq_of_fst a (by simp) b (by simp) h)
      by_cases hda : a = d
      · subst hda; simp [hab, hne_ab]
      · by_cases hdb : b = d
        · subst hdb; simp [hab, hne_ab]
        · have hne_ad : a.1 ≠ d.1 := fun h => hda (heq_of_fst a (by simp) d (by simp) h)
          have hne_bd : b.1 ≠ d.1 := fun h => hdb (heq_of_fst b (by simp) d (by simp) h)
          have hcond : (List.any [a, b] fun x => x == d) = false := by
            simp [hda, hdb]
          simp [hab, hcond, hne_ab, hne_ad, hne_bd]

private theorem dedupClause_count_var_le {c : Clause ℕ} (hc : c.length ≤ 3) (v : ℕ) :
    ((dedupClause c).map Prod.fst).count v ≤ (c.map Prod.fst).count v := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
  · simp [dedupClause]
  · simp [dedupClause]
  · simp only [dedupClause]
    by_cases hab : a = b
    · subst hab; simp [List.count_cons]
    · simp [hab]
  · obtain rfl := eq_nil_of_cons3_length_le hc
    simp only [dedupClause]
    by_cases hab : a = b
    · subst hab
      by_cases had : a = d
      · subst had; simp [List.count_cons]
      · simp [had, List.count_cons]
    · by_cases hda : a = d
      · subst hda; simp [hab, List.count_cons]
      · by_cases hdb : b = d
        · subst hdb; simp [hab, List.count_cons]
        · have hcond : (List.any [a, b] fun x => x == d) = false := by simp [hda, hdb]
          simp [hab, hcond]

private theorem eval_dedupClause {c : Clause ℕ} (hc : c.length ≤ 3) (σ : ℕ → Bool) :
    (dedupClause c).eval σ = c.eval σ := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff, mem_dedupClause_iff hc]

private theorem eval_tautClause {c : Clause ℕ} (ht : isTautClause c = true) (σ : ℕ → Bool) :
    c.eval σ = true := by
  simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
  obtain ⟨l, hl, l', hl', hv, hpol⟩ := ht
  rw [Clause.eval_eq_true_iff]
  by_cases h : σ l.1 = l.2
  · exact ⟨l, hl, h⟩
  · refine ⟨l', hl', ?_⟩
    rw [← hv]
    cases h1 : σ l.1 <;> cases h2 : l.2 <;> cases h3 : l'.2 <;> simp_all

private lemma compact_clause_length_le_three {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ c ∈ CNF.compact φ, c.length ≤ 3 := by
  intro c hc
  have hmem : c.length ∈ (CNF.compact φ).map List.length := List.mem_map_of_mem hc
  rw [CNF.map_length_compact] at hmem
  obtain ⟨d, hd, hlen⟩ := List.mem_map.mp hmem
  rw [← hlen]; exact hw d hd

private theorem simplifyCNF_satisfiable_iff {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (simplifyCNF φ).Satisfiable ↔ φ.Satisfiable := by
  rw [← CNF.satisfiable_compact φ]
  have hwc := compact_clause_length_le_three hw
  constructor <;> rintro ⟨σ, hσ⟩ <;> refine ⟨σ, ?_⟩
  · rw [CNF.eval_eq_true_iff] at hσ ⊢
    intro c hc
    by_cases ht : isTautClause c = true
    · exact eval_tautClause ht σ
    · have hnt : isTautClause c = false := Bool.eq_false_iff.mpr ht
      have hmem : dedupClause c ∈ simplifyCNF φ :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simp [hnt]⟩)
      rw [← eval_dedupClause (hwc c hc) σ]
      exact hσ _ hmem
  · rw [CNF.eval_eq_true_iff] at hσ ⊢
    intro d hd
    simp only [simplifyCNF, List.mem_map, List.mem_filter] at hd
    obtain ⟨c, ⟨hc, _⟩, rfl⟩ := hd
    rw [eval_dedupClause (hwc c hc) σ]
    exact hσ c hc

private theorem count_vars_compact_le (φ : CNF ℕ) (hocc : ∀ v, φ.vars.count v ≤ 3) (w : ℕ) :
    (CNF.compact φ).vars.count w ≤ 3 := by
  have hmap : (CNF.compact φ).vars = φ.vars.map φ.vars.idxOf := by
    simp [CNF.compact, CNF.vars, CNF.relabel, Clause.relabel, List.map_flatten,
      List.map_map, Function.comp_def]
  rw [hmap]
  by_cases hw : w ∈ φ.vars.map φ.vars.idxOf
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hfilt : (φ.vars.map φ.vars.idxOf).filter (· == φ.vars.idxOf v) =
        (φ.vars.filter (· == v)).map φ.vars.idxOf := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x hx
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_def, beq_iff_eq]
      constructor
      · intro heq
        have hxlt := List.idxOf_lt_length_of_mem hx
        have hvlt := List.idxOf_lt_length_of_mem hv
        have hget1 := List.getElem_idxOf hxlt
        have hget2 := List.getElem_idxOf hvlt
        rw [← hget1, ← hget2]
        congr 1
      · intro h; rw [h]
    rw [List.count_eq_length_filter, hfilt, List.length_map, ← List.count_eq_length_filter]
    exact hocc v
  · rw [List.count_eq_zero.mpr hw]; omega

private theorem count_vars_simplifyCNF_le {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hocc : ∀ v, φ.vars.count v ≤ 3) (w : ℕ) :
    (simplifyCNF φ).vars.count w ≤ 3 := by
  have hwc := compact_clause_length_le_three hw
  have hle_sum : ∀ (L : CNF ℕ), (∀ c ∈ L, c.length ≤ 3) →
      (CNF.vars ((L.filter fun c => !isTautClause c).map dedupClause)).count w ≤
        (CNF.vars L).count w := by
    intro L
    induction L with
    | nil => intro _; simp [CNF.vars]
    | cons c cs ih =>
      intro hL
      have hc : c.length ≤ 3 := hL c List.mem_cons_self
      have hcs : ∀ d ∈ cs, d.length ≤ 3 := fun d hd => hL d (List.mem_cons_of_mem _ hd)
      have hvars_cons : ∀ (a : Clause ℕ) (as : CNF ℕ),
          (CNF.vars (a :: as)).count w = (a.map Prod.fst).count w + (CNF.vars as).count w := by
        intro a as
        simp [CNF.vars, List.count_append]
      rw [hvars_cons c cs, List.filter_cons]
      by_cases ht : (!isTautClause c) = true
      · simp only [ht, ↓reduceIte, List.map_cons, hvars_cons]
        have h1 := dedupClause_count_var_le hc w
        have h2 := ih hcs
        omega
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        have h2 := ih hcs
        omega
  exact (hle_sum (CNF.compact φ) hwc).trans (count_vars_compact_le φ hocc w)

theorem isValidAnnotated_of_guard {φ : CNF ℕ}
    (hg : isThreeSATThreeGuard φ = true)
    (hne : (simplifyCNF φ).any List.isEmpty = false) :
    IsValidAnnotated φ.vars.length (annotateCNF (simplifyCNF φ)) := by
  simp only [isThreeSATThreeGuard, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  have hw : ∀ c ∈ φ, c.length ≤ 3 := hg.1
  have hocc : ∀ v, φ.vars.count v ≤ 3 := fun v => by
    by_cases hv : v ∈ φ.vars
    · exact hg.2 v hv
    · rw [List.count_eq_zero.mpr hv]; omega
  set ψ := simplifyCNF φ
  have hwc := compact_clause_length_le_three hw
  have hψ_w : ∀ c ∈ ψ, 1 ≤ c.length ∧ c.length ≤ 3 := by
    intro c hc
    have hpos : 1 ≤ c.length := by
      cases hc_eq : c with
      | nil =>
        have : ψ.any List.isEmpty = true := List.any_eq_true.mpr ⟨[], hc_eq ▸ hc, rfl⟩
        rw [hne] at this; cases this
      | cons _ _ => simp
    simp only [ψ, simplifyCNF, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hd, _⟩, rfl⟩ := hc
    exact ⟨hpos, dedupClause_length_le (hwc d hd)⟩
  have hψ_vars_lt : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < φ.vars.length := by
    intro c hc l hl
    simp only [ψ, simplifyCNF, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hd, _⟩, rfl⟩ := hc
    have hl' : l ∈ d := (mem_dedupClause_iff (hwc d hd) l).mp hl
    apply CNF.mem_vars_compact_lt φ
    exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨d, hd, hl'⟩, rfl⟩
  have hψ_nodup : ∀ c ∈ ψ, (c.map Prod.fst).Nodup := by
    intro c hc
    simp only [ψ, simplifyCNF, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hd, hnt⟩, rfl⟩ := hc
    simp only [Bool.not_eq_true'] at hnt
    exact dedupClause_vars_nodup (hwc d hd) hnt
  have htake_eq : ∀ j ≤ ψ.length,
      ((List.range j).flatMap fun i => ψ.getD i []) = (ψ.take j).flatten := by
    intro j hj
    induction j with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hmlt : m < ψ.length := by omega
      have hget : ψ.getD m [] = ψ[m]'hmlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt]; rfl
      rw [hget, List.take_succ_eq_append_getElem hmlt, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
  have hslot_lt : ∀ j < ψ.length, ∀ l ∈ ψ.getD j [], litSlot ψ j l.1 < 3 := by
    intro j hj l hl
    have hget : ψ.getD j [] = ψ[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    have hcnt_all : ψ.vars.count l.1 ≤ 3 := count_vars_simplifyCNF_le hw hocc l.1
    have hsplit : ψ = ψ.take j ++ ψ[j] :: ψ.drop (j + 1) := by
      have h1 := (List.take_append_drop j ψ).symm
      rw [List.drop_eq_getElem_cons hj] at h1
      exact h1
    have hcnt_split : ψ.vars.count l.1 =
        ((ψ.take j).flatten.map Prod.fst).count l.1 +
        (ψ[j].map Prod.fst).count l.1 +
        ((ψ.drop (j + 1)).flatten.map Prod.fst).count l.1 := by
      conv_lhs => rw [hsplit]
      simp only [CNF.vars, List.flatten_append, List.flatten_cons, List.map_append,
        List.count_append, Nat.add_assoc]
    have hslot_eq : litSlot ψ j l.1 = ((ψ.take j).flatten.map Prod.fst).count l.1 := by
      unfold litSlot
      rw [htake_eq j (by omega), List.count_eq_length_filter, List.filter_map, List.length_map]
      rfl
    have hpos_j : 1 ≤ (ψ[j].map Prod.fst).count l.1 := by
      rw [← hget]
      exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    omega
  have hslot_lt_of_lt : ∀ j₁ j₂, j₁ < j₂ → j₂ < ψ.length → ∀ l₁ ∈ ψ.getD j₁ [],
      litSlot ψ j₁ l₁.1 < litSlot ψ j₂ l₁.1 := by
    intro j₁ j₂ hlt hj₂ l₁ hl₁
    have hj₁ : j₁ < ψ.length := by omega
    have hget1 : ψ.getD j₁ [] = ψ[j₁]'hj₁ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]; rfl
    have hs1 : litSlot ψ j₁ l₁.1 = ((ψ.take j₁).flatten.map Prod.fst).count l₁.1 := by
      unfold litSlot
      rw [htake_eq j₁ (by omega), List.count_eq_length_filter, List.filter_map, List.length_map]
      rfl
    have hs2 : litSlot ψ j₂ l₁.1 = ((ψ.take j₂).flatten.map Prod.fst).count l₁.1 := by
      unfold litSlot
      rw [htake_eq j₂ (by omega), List.count_eq_length_filter, List.filter_map, List.length_map]
      rfl
    have htake2 : ψ.take j₂ = ψ.take j₁ ++ ψ[j₁]'hj₁ :: (ψ.take j₂).drop (j₁ + 1) := by
      have h := (List.take_append_drop j₁ (ψ.take j₂)).symm
      rw [List.take_take, Nat.min_eq_left (by omega)] at h
      have hlen_t : j₁ < (ψ.take j₂).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hlen_t] at h
      simp only [List.getElem_take] at h
      exact h
    rw [hs1, hs2]
    conv_rhs => rw [htake2]
    simp only [List.flatten_append, List.flatten_cons, List.map_append, List.count_append]
    have hpos : 1 ≤ ((ψ[j₁]'hj₁).map Prod.fst).count l₁.1 := by
      rw [← hget1]
      exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨l₁, hl₁, rfl⟩)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [annotateCNF, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [List.length_map]
    have hget : ψ.getD j [] = ψ[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hget]
    exact hψ_w _ (List.getElem_mem hj)
  · intro c hc l hl
    simp only [annotateCNF, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [List.mem_map] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    have hget : ψ.getD j [] = ψ[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    exact ⟨hψ_vars_lt _ (List.getElem_mem hj) l₀ (hget ▸ hl₀), hslot_lt j hj l₀ hl₀⟩
  · intro c hc
    simp only [annotateCNF, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [List.map_map]
    have hget : ψ.getD j [] = ψ[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hget]
    exact hψ_nodup _ (List.getElem_mem hj)
  · intro j₁ hj₁ j₂ hj₂ hne l₁ hl₁ l₂ hl₂
    rw [annotateCNF, List.length_map, List.length_range] at hj₁ hj₂
    have hgetA : ∀ j < ψ.length, (annotateCNF ψ).getD j [] =
        (ψ.getD j []).map fun l => (l.1, l.2, litSlot ψ j l.1) := by
      intro j hj
      simp [annotateCNF, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj]
    rw [hgetA j₁ hj₁, List.mem_map] at hl₁
    rw [hgetA j₂ hj₂, List.mem_map] at hl₂
    obtain ⟨a₁, ha₁, rfl⟩ := hl₁
    obtain ⟨a₂, ha₂, rfl⟩ := hl₂
    intro heq
    have hv : a₁.1 = a₂.1 := (Prod.mk.inj heq).1
    have hs : litSlot ψ j₁ a₁.1 = litSlot ψ j₂ a₂.1 := (Prod.mk.inj heq).2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hslot_lt_of_lt j₁ j₂ hlt hj₂ a₁ ha₁
      rw [hv] at this hs; omega
    · have := hslot_lt_of_lt j₂ j₁ hgt hj₁ a₂ ha₂
      rw [hv] at hs; omega

theorem annotated_sat_iff {φ : CNF ℕ} (hg : isThreeSATThreeGuard φ = true) :
    (∃ σ : ℕ → Bool, ∀ c ∈ annotateCNF (simplifyCNF φ), ∃ l ∈ c, σ l.1 = l.2.1) ↔
      φ.Satisfiable := by
  simp only [isThreeSATThreeGuard, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  rw [← simplifyCNF_satisfiable_iff hg.1]
  set ψ := simplifyCNF φ
  constructor <;> rintro ⟨σ, hσ⟩ <;> refine ⟨σ, ?_⟩
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hmem : (ψ.getD j []).map (fun l => (l.1, l.2, litSlot ψ j l.1)) ∈ annotateCNF ψ :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    obtain ⟨l, hl, hval⟩ := hσ _ hmem
    rw [List.mem_map] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    have hget : ψ.getD j [] = ψ[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [Clause.eval_eq_true_iff]
    exact ⟨l₀, hget ▸ hl₀, hval⟩
  · intro c hc
    simp only [annotateCNF, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    have hget : ψ.getD j [] = ψ[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [CNF.eval_eq_true_iff] at hσ
    have hcj := hσ _ (List.getElem_mem hj)
    rw [Clause.eval_eq_true_iff] at hcj
    obtain ⟨l₀, hl₀, hval⟩ := hcj
    exact ⟨(l₀.1, l₀.2, litSlot ψ j l₀.1), List.mem_map_of_mem (hget.symm ▸ hl₀), hval⟩

/-! ### Section 2: Holyer Graph Construction -/

/-- The `162` undirected edges `(i, j)` (`i < j < 54`) of the `9 × 6` torus `T_{9,6}`. -/
@[expose] def torusEdgePairs : List (ℕ × ℕ) :=
  (List.finRange 54).flatMap fun i =>
    ((List.finRange 54).filter fun j =>
      decide (i.1 < j.1) && torusAdjBool (natToTorus i.1 i.2) (natToTorus j.1 j.2)).map
      fun j => (i.1, j.1)

/-- The `27` non-port edges `(i, j)` (`i < j < 9`) of `K_9 \ (t₀ ∪ t₁ ∪ t₂)`. -/
@[expose] def k9NonPortEdgePairs : List (ℕ × ℕ) :=
  (List.finRange 9).flatMap fun i =>
    ((List.finRange 9).filter fun j =>
      decide (i.1 < j.1 && (k9MinusPorts true true true).Adj i j)).map
      fun j => (i.1, j.1)

/-- Local vertex triple `(a, b, c) ∈ {0, ..., 53}³` of port `(pol, s)` on `T_{9,6}`. -/
@[expose] def localPortVerts (pol : Bool) (s : ℕ) : ℕ × ℕ × ℕ :=
  let r := 3 * (s % 3)
  if pol then (6 * r, 6 * ((r + 1) % 9), 6 * ((r + 1) % 9) + 1)
  else (6 * r + 3, 6 * r + 4, 6 * ((r + 1) % 9) + 4)

/-- Global vertex triple of port `(pol, s)` on variable torus `T_v`. -/
@[expose] def portVertsNat (v : ℕ) (pol : Bool) (s : ℕ) : ℕ × ℕ × ℕ :=
  let p := localPortVerts pol s
  (54 * v + p.1, 54 * v + p.2.1, 54 * v + p.2.2)

/-- Test whether a local vertex `i < 54` belongs to local port `(pol, s)`. -/
@[expose] def inLocalPort (pol : Bool) (s i : ℕ) : Bool :=
  let p := localPortVerts pol s
  (i == p.1) || (i == p.2.1) || (i == p.2.2)

/-- Test whether a local edge `(i, j)` of variable torus `T_v` is deleted by a `1`-clause. -/
@[expose] def isDeletedUnitEdge (clauses : List (List (ℕ × Bool × ℕ))) (v i j : ℕ) : Bool :=
  clauses.any fun c =>
    match c with
    | [l] => (l.1 == v) && inLocalPort l.2.1 l.2.2 i && inLocalPort l.2.1 l.2.2 j
    | _ => false

/-- Vertex map for the `54`-vertex buffer torus `T_aux` of a `3`-clause `[l₀, l₁, l₂]` at `base`.
`U(0, 0) = {0, 6, 7}` maps to `{p₀, base+54, base+55} = t₂` of `K_9`;
`D(0, 3) = {3, 4, 10}` maps to `l₂`'s port `{r₀, r₁, r₂}` on `T_{v₂}`. -/
@[expose] def auxVertMap (p0 r0 r1 r2 base i : ℕ) : ℕ :=
  if i == 0 then p0
  else if i == 6 then base + 54
  else if i == 7 then base + 55
  else if i == 3 then r0
  else if i == 4 then r1
  else if i == 10 then r2
  else base + i

/-- Vertex map for the `9`-vertex `K_9` gadget of a `3`-clause `[l₀, l₁, l₂]` at `base`. -/
@[expose] def k9VertMap (p0 p1 p2 q3 q4 q5 base i : ℕ) : ℕ :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => base + 54
  | 7 => base + 55
  | _ => base + 56

/-- Edges contributed by variable torus `T_v` (`v < N`), omitting `1`-clause ports. -/
@[expose] def varTorusEdges (clauses : List (List (ℕ × Bool × ℕ))) (v : ℕ) : List (ℕ × ℕ) :=
  (torusEdgePairs.filter fun e => !isDeletedUnitEdge clauses v e.1 e.2).map fun e =>
    (54 * v + e.1, 54 * v + e.2)

/-- Edges contributed by clause `c` at clause index `j` with fresh base `base = 54 * N + 57 * j`. -/
@[expose] def clauseGadgetEdges (base : ℕ) (c : List (ℕ × Bool × ℕ)) : List (ℕ × ℕ) :=
  match c with
  | [l₀, l₁] =>
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    [(p.1, q.1), (q.1, p.2.1), (p.2.1, q.2.1), (q.2.1, p.2.2), (p.2.2, q.2.2), (q.2.2, p.1)]
  | [l₀, l₁, l₂] =>
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
    let auxE := torusEdgePairs.map fun e =>
      (auxVertMap p.1 r.1 r.2.1 r.2.2 base e.1, auxVertMap p.1 r.1 r.2.1 r.2.2 base e.2)
    let k9E := k9NonPortEdgePairs.map fun e =>
      (k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base e.1,
       k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base e.2)
    auxE ++ k9E
  | _ => []

/-- Build the Holyer `TriangleEdgePartition` graph from `N` variables and annotated clauses. -/
@[expose] def buildHolyerGraph (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ))) : Graph :=
  { vertices := List.range (54 * N + 57 * clauses.length)
    edges :=
      ((List.range N).flatMap fun v => varTorusEdges clauses v) ++
      ((List.range clauses.length).flatMap fun j =>
        clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j [])) }

/-- Complete polynomial-time reduction `ThreeSATThree → TriangleEdgePartition`. -/
@[expose] def threeSATThreeToK3EdgePart (φ : CNF ℕ) : Graph :=
  let ψ := simplifyCNF φ
  if !isThreeSATThreeGuard φ || ψ.any List.isEmpty then
    graphK2
  else
    buildHolyerGraph φ.vars.length (annotateCNF ψ)

/-! ### Section 3: Local Indexing Helpers on `T_{9,6}` and `K_9` -/

theorem torusToNat_lt (u : TorusV) : torusToNat u < 54 := by
  simp_rw [torusToNat_def]; omega

theorem natToTorus_torusToNat (u : TorusV) :
    natToTorus (torusToNat u) (torusToNat_lt u) = u := by
  rcases u with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  ext <;> simp [natToTorus_def, torusToNat_def] <;> omega

theorem torusToNat_natToTorus (i : ℕ) (hi : i < 54) :
    torusToNat (natToTorus i hi) = i := by
  simp [torusToNat_def, natToTorus_def]; omega

theorem torusToNat_injective : Function.Injective torusToNat := by
  intro u v h
  rcases u with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases v with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  simp only [torusToNat_def] at h
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

theorem mem_torusEdgePairs_iff (i j : ℕ) :
    (i, j) ∈ torusEdgePairs ↔
      ∃ (hi : i < 54) (hj : j < 54),
        i < j ∧ torusGraph.Adj (natToTorus i hi) (natToTorus j hj) := by
  simp only [torusEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨hlt, hadj⟩, rfl, rfl⟩
    exact ⟨a.2, b.2, hlt, hadj⟩
  · rintro ⟨hi, hj, hlt, hadj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨hlt, hadj⟩, rfl, rfl⟩

theorem mem_k9NonPortEdgePairs_iff (i j : ℕ) :
    (i, j) ∈ k9NonPortEdgePairs ↔
      ∃ (hi : i < 9) (hj : j < 9), i < j ∧ (k9MinusPorts true true true).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [k9NonPortEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨hlt, hadj⟩, rfl, rfl⟩
    exact ⟨a.2, b.2, hlt, hadj⟩
  · rintro ⟨hi, hj, hlt, hadj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨hlt, hadj⟩, rfl, rfl⟩

theorem inLocalPort_iff (pol : Bool) (s : Fin 3) (u : TorusV) :
    inLocalPort pol s.1 (torusToNat u) = true ↔ u ∈ torusPortTri pol s := by
  revert pol s u; decide

theorem localPortVerts_eq_torusPortVerts (pol : Bool) (s : Fin 3) :
    let t := torusPortVerts pol s
    localPortVerts pol s.1 = (torusToNat t.1, torusToNat t.2.1, torusToNat t.2.2) := by
  revert pol s; decide

theorem localPortVerts_lt (pol : Bool) (s : ℕ) :
    let p := localPortVerts pol s
    p.1 < 54 ∧ p.2.1 < 54 ∧ p.2.2 < 54 := by
  have hs : s % 3 < 3 := Nat.mod_lt s (by omega)
  cases pol <;> simp [localPortVerts] <;> omega

theorem localPortVerts_nodup (pol : Bool) (s : ℕ) :
    let p := localPortVerts pol s
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  have hs : s % 3 < 3 := Nat.mod_lt s (by omega)
  cases pol <;> simp [localPortVerts] <;> omega

theorem portVertsNat_lt {N v s : ℕ} (hv : v < N) (pol : Bool) :
    let p := portVertsNat v pol s
    p.1 < 54 * N ∧ p.2.1 < 54 * N ∧ p.2.2 < 54 * N := by
  have h := localPortVerts_lt pol s
  simp only [portVertsNat]
  omega

theorem portVertsNat_div {v s : ℕ} (pol : Bool) :
    let p := portVertsNat v pol s
    p.1 / 54 = v ∧ p.2.1 / 54 = v ∧ p.2.2 / 54 = v := by
  have h := localPortVerts_lt pol s
  simp only [portVertsNat]
  omega

theorem auxVertMap_lt {N j M p0 r0 r1 r2 i : ℕ} (hj : j < M)
    (hp0 : p0 < 54 * N) (hr0 : r0 < 54 * N) (hr1 : r1 < 54 * N) (hr2 : r2 < 54 * N)
    (hi : i < 54) :
    auxVertMap p0 r0 r1 r2 (54 * N + 57 * j) i < 54 * N + 57 * M := by
  unfold auxVertMap
  split_ifs <;> omega

theorem k9VertMap_lt {N j M p0 p1 p2 q3 q4 q5 i : ℕ} (hj : j < M)
    (hp0 : p0 < 54 * N) (hp1 : p1 < 54 * N) (hp2 : p2 < 54 * N)
    (hq3 : q3 < 54 * N) (hq4 : q4 < 54 * N) (hq5 : q5 < 54 * N) :
    k9VertMap p0 p1 p2 q3 q4 q5 (54 * N + 57 * j) i < 54 * N + 57 * M := by
  unfold k9VertMap
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp; omega

theorem auxVertMap_inj {N j p0 r0 r1 r2 : ℕ}
    (hp0 : p0 < 54 * N) (hr0 : r0 < 54 * N) (hr1 : r1 < 54 * N) (hr2 : r2 < 54 * N)
    (hp_r0 : p0 ≠ r0) (hp_r1 : p0 ≠ r1) (hp_r2 : p0 ≠ r2)
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2) :
    ∀ {a b : ℕ}, a < 54 → b < 54 →
      auxVertMap p0 r0 r1 r2 (54 * N + 57 * j) a =
      auxVertMap p0 r0 r1 r2 (54 * N + 57 * j) b → a = b := by
  intro a b ha hb heq
  unfold auxVertMap at heq
  split_ifs at heq <;> simp_all <;> omega

theorem k9VertMap_inj {N j p0 p1 p2 q3 q4 q5 : ℕ}
    (hp0 : p0 < 54 * N) (hp1 : p1 < 54 * N) (hp2 : p2 < 54 * N)
    (hq3 : q3 < 54 * N) (hq4 : q4 < 54 * N) (hq5 : q5 < 54 * N)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (hq34 : q3 ≠ q4) (hq35 : q3 ≠ q5) (hq45 : q4 ≠ q5)
    (hpq : ∀ x ∈ ({p0, p1, p2} : Finset ℕ), ∀ y ∈ ({q3, q4, q5} : Finset ℕ), x ≠ y) :
    ∀ {a b : Fin 9},
      k9VertMap p0 p1 p2 q3 q4 q5 (54 * N + 57 * j) a.1 =
      k9VertMap p0 p1 p2 q3 q4 q5 (54 * N + 57 * j) b.1 → a = b := by
  intro a b heq
  fin_cases a <;> fin_cases b <;> simp only [k9VertMap] at heq
  all_goals first
    | rfl
    | (exfalso; omega)
    | (exfalso; apply hpq _ _ _ _ heq <;> (simp; done))
    | (exfalso; apply hpq _ _ _ _ heq.symm <;> simp)

/-! ### Section 4: Adjacency Decomposition and Soundness (`→`) -/

/-- The `2`-clause `K_{2,2,2}` vertex embedding into `ℕ`. -/
@[expose] def k222VertMap (p0 p2 p4 q1 q3 q5 : ℕ) (i : Fin 6) : ℕ :=
  match i with
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => q1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => q3
  | ⟨4, _⟩ => p4
  | ⟨5, _⟩ => q5

theorem k222VertMap_inj {p0 p2 p4 q1 q3 q5 : ℕ}
    (hp02 : p0 ≠ p2) (hp04 : p0 ≠ p4) (hp24 : p2 ≠ p4)
    (hq13 : q1 ≠ q3) (hq15 : q1 ≠ q5) (hq35 : q3 ≠ q5)
    (hpq : ∀ x ∈ ({p0, p2, p4} : Finset ℕ), ∀ y ∈ ({q1, q3, q5} : Finset ℕ), x ≠ y) :
    Function.Injective (k222VertMap p0 p2 p4 q1 q3 q5) := by
  intro a b heq
  fin_cases a <;> fin_cases b <;> simp only [k222VertMap] at heq
  all_goals first
    | rfl
    | (exfalso; exact hp02 heq)
    | (exfalso; exact hp02 heq.symm)
    | (exfalso; exact hp04 heq)
    | (exfalso; exact hp04 heq.symm)
    | (exfalso; exact hp24 heq)
    | (exfalso; exact hp24 heq.symm)
    | (exfalso; exact hq13 heq)
    | (exfalso; exact hq13 heq.symm)
    | (exfalso; exact hq15 heq)
    | (exfalso; exact hq15 heq.symm)
    | (exfalso; exact hq35 heq)
    | (exfalso; exact hq35 heq.symm)
    | (exfalso; apply hpq _ _ _ _ heq <;> (simp; done))
    | (exfalso; apply hpq _ _ _ _ heq.symm <;> simp)

/-- Key edge-source classification in `buildHolyerGraph N clauses`: every edge `(x, y)` comes
from either a variable torus `T_v` (`x, y < 54 * N`, `x / 54 = y / 54 = v`) or a clause gadget
`j < clauses.length`. -/
theorem holyer_adj_cases {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {x y : {u // u ∈ (buildHolyerGraph N clauses).vertices}}
    (hxy : (buildHolyerGraph N clauses).induced.Adj x y) :
    (∃ v < N, ∃ i j, (i, j) ∈ torusEdgePairs ∧
      isDeletedUnitEdge clauses v i j = false ∧
      ((x.1 = 54 * v + i ∧ y.1 = 54 * v + j) ∨ (x.1 = 54 * v + j ∧ y.1 = 54 * v + i))) ∨
    (∃ j < clauses.length,
      (x.1, y.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j []) ∨
      (y.1, x.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j [])) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hxy
  have he := hxy.2
  simp only [buildHolyerGraph, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with (⟨v, hv, he⟩ | ⟨j, hj, he⟩) | (⟨v, hv, he⟩ | ⟨j, hj, he⟩)
  · left
    simp only [varTorusEdges, List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
    obtain ⟨⟨i, k⟩, ⟨hik, hnd⟩, heq⟩ := he
    exact ⟨v, hv, i, k, hik, hnd, Or.inl (Prod.mk.inj heq.symm)⟩
  · exact Or.inr ⟨j, hj, Or.inl he⟩
  · left
    simp only [varTorusEdges, List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
    obtain ⟨⟨i, k⟩, ⟨hik, hnd⟩, heq⟩ := he
    exact ⟨v, hv, i, k, hik, hnd, Or.inr ⟨(Prod.mk.inj heq).2.symm, (Prod.mk.inj heq).1.symm⟩⟩
  · exact Or.inr ⟨j, hj, Or.inr he⟩

/-- In a valid annotated formula, every edge `(a, b)` of `clauseGadgetEdges` has at least one
endpoint in the clause's attached ports or fresh block `[base, base + 57)`. In particular, no
clause edge has BOTH endpoints outside its own vertex set, and no edge touches a non-port vertex
of any variable torus `T_v`. -/
theorem clauseEdge_endpoints_in_clause {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length) {a b : ℕ}
    (he : (a, b) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j [])) :
    ∀ x ∈ ({a, b} : Finset ℕ),
      (54 * N + 57 * j ≤ x ∧ x < 54 * N + 57 * (j + 1)) ∨
      (∃ l ∈ clauses.getD j [], ∃ _ : l.2.2 < 3,
        x / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (x % 54) = true) := by
  have hc_mem : clauses.getD j [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have hport_ok : ∀ l ∈ clauses.getD j [],
      let p := portVertsNat l.1 l.2.1 l.2.2
      ∀ x ∈ ({p.1, p.2.1, p.2.2} : Finset ℕ),
        ∃ hi : l.2.2 < 3, x / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (x % 54) = true := by
    intro l hl p x hx
    have hl_lt := hval.2.1 _ hc_mem l hl
    have hloc_lt := localPortVerts_lt l.2.1 l.2.2
    refine ⟨hl_lt.2, ?_, ?_⟩
    · simp only [p, portVertsNat, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · simp only [p, portVertsNat, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        simp [inLocalPort, Nat.mod_eq_of_lt hloc_lt.1,
          Nat.mod_eq_of_lt hloc_lt.2.1, Nat.mod_eq_of_lt hloc_lt.2.2]
  cases hc : clauses.getD j [] with
  | nil => rw [hc] at he; simp [clauseGadgetEdges] at he
  | cons l₀ t₁ =>
    cases t₁ with
    | nil => rw [hc] at he; simp [clauseGadgetEdges] at he
    | cons l₁ t₂ =>
      cases t₂ with
      | nil =>
        have hl0 : l₀ ∈ clauses.getD j [] := by rw [hc]; simp
        have hl1 : l₁ ∈ clauses.getD j [] := by rw [hc]; simp
        rw [hc] at he
        simp only [clauseGadgetEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at he
        intro x hx
        rw [← hc]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl,
          rfl⟩ <;>
          rcases hx with rfl | rfl
        all_goals first
          | (refine Or.inr ⟨l₀, hl0, hport_ok l₀ hl0 _ ?_⟩; simp; done)
          | (refine Or.inr ⟨l₁, hl1, hport_ok l₁ hl1 _ ?_⟩; simp)
      | cons l₂ t₃ =>
        cases t₃ with
        | nil =>
          have hl0 : l₀ ∈ clauses.getD j [] := by rw [hc]; simp
          have hl1 : l₁ ∈ clauses.getD j [] := by rw [hc]; simp
          have hl2 : l₂ ∈ clauses.getD j [] := by rw [hc]; simp
          rw [hc] at he
          simp only [clauseGadgetEdges, List.mem_append, List.mem_map, Prod.mk.injEq] at he
          intro x hx
          rw [← hc]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases he with ⟨⟨u, v⟩, huv, rfl, rfl⟩ | ⟨⟨u, v⟩, huv, rfl, rfl⟩
          · have huv_lt := (mem_torusEdgePairs_iff u v).mp huv
            have haux : ∀ i < 54,
                (54 * N + 57 * j ≤ auxVertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.2 (54 * N + 57 * j) i ∧
                 auxVertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.2 (54 * N + 57 * j) i <
                    54 * N + 57 * (j + 1)) ∨
                ∃ l ∈ clauses.getD j [], ∃ hi : l.2.2 < 3,
                  auxVertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.2 (54 * N + 57 * j) i / 54 = l.1 ∧
                  inLocalPort l.2.1 l.2.2 (auxVertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.1
                    (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.2 (54 * N + 57 * j) i % 54) = true := by
              intro i hi
              unfold auxVertMap
              split_ifs
              · exact Or.inr ⟨l₀, hl0, hport_ok l₀ hl0 _ (by simp)⟩
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr ⟨l₂, hl2, hport_ok l₂ hl2 _ (by simp)⟩
              · exact Or.inr ⟨l₂, hl2, hport_ok l₂ hl2 _ (by simp)⟩
              · exact Or.inr ⟨l₂, hl2, hport_ok l₂ hl2 _ (by simp)⟩
              · exact Or.inl (by omega)
            rcases hx with rfl | rfl
            · exact haux u huv_lt.1
            · exact haux v huv_lt.2.1
          · have huv_lt := (mem_k9NonPortEdgePairs_iff u v).mp huv
            have hk9 : ∀ i < 9,
                (54 * N + 57 * j ≤ k9VertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.1 (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.2
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 (54 * N + 57 * j) i ∧
                 k9VertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.1 (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.2
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 (54 * N + 57 * j) i <
                    54 * N + 57 * (j + 1)) ∨
                ∃ l ∈ clauses.getD j [], ∃ hi : l.2.2 < 3,
                  k9VertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.1 (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.2
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 (54 * N + 57 * j) i / 54 = l.1 ∧
                  inLocalPort l.2.1 l.2.2 (k9VertMap (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
                    (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.1 (portVertsNat l₀.1 l₀.2.1 l₀.2.2).2.2
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1 (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1
                    (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.2 (54 * N + 57 * j) i % 54) = true := by
              intro i hi
              match i with
              | 0 => exact Or.inr ⟨l₀, hl0, hport_ok l₀ hl0 _ (by simp [k9VertMap])⟩
              | 1 => exact Or.inr ⟨l₀, hl0, hport_ok l₀ hl0 _ (by simp [k9VertMap])⟩
              | 2 => exact Or.inr ⟨l₀, hl0, hport_ok l₀ hl0 _ (by simp [k9VertMap])⟩
              | 3 => exact Or.inr ⟨l₁, hl1, hport_ok l₁ hl1 _ (by simp [k9VertMap])⟩
              | 4 => exact Or.inr ⟨l₁, hl1, hport_ok l₁ hl1 _ (by simp [k9VertMap])⟩
              | 5 => exact Or.inr ⟨l₁, hl1, hport_ok l₁ hl1 _ (by simp [k9VertMap])⟩
              | 6 => exact Or.inl (by simp [k9VertMap]; omega)
              | 7 => exact Or.inl (by simp [k9VertMap]; omega)
              | 8 => exact Or.inl (by simp [k9VertMap]; omega)
              | _ + 9 => omega
            rcases hx with rfl | rfl
            · exact hk9 u huv_lt.1
            · exact hk9 v huv_lt.2.1
        | cons _ _ =>
          have hlen := (hval.1 _ hc_mem).2
          rw [hc] at hlen; simp at hlen; omega

/-- Any triangle of `buildHolyerGraph N clauses` that contains a non-port vertex of variable torus
`T_v` (or a non-port edge of `T_v`) lies wholly inside `T_v`. -/
theorem varTorus_nonport_tri_inside {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {v : ℕ} (hv : v < N)
    {x y z : {u // u ∈ (buildHolyerGraph N clauses).vertices}}
    (hxy : (buildHolyerGraph N clauses).induced.Adj x y)
    (hxz : (buildHolyerGraph N clauses).induced.Adj x z)
    (hyz : (buildHolyerGraph N clauses).induced.Adj y z)
    (hx_in : 54 * v ≤ x.1 ∧ x.1 < 54 * (v + 1))
    (hy_in : 54 * v ≤ y.1 ∧ y.1 < 54 * (v + 1))
    (hnp : isTorusPortEdge (natToTorus (x.1 - 54 * v) (by omega))
      (natToTorus (y.1 - 54 * v) (by omega)) = false) :
    54 * v ≤ z.1 ∧ z.1 < 54 * (v + 1) := by
  by_contra hz_out
  have hxz_cl : ∃ j < clauses.length,
      (x.1, z.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j []) ∨
      (z.1, x.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j []) := by
    rcases holyer_adj_cases hxz with ⟨v', hv', i, k, hik, _, hor⟩ | hcl
    · exfalso
      obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
      rcases hor with ⟨hx', hz'⟩ | ⟨hx', hz'⟩ <;> omega
    · exact hcl
  have hyz_cl : ∃ j < clauses.length,
      (y.1, z.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j []) ∨
      (z.1, y.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j []) := by
    rcases holyer_adj_cases hyz with ⟨v', hv', i, k, hik, _, hor⟩ | hcl
    · exfalso
      obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
      rcases hor with ⟨hy', hz'⟩ | ⟨hy', hz'⟩ <;> omega
    · exact hcl
  obtain ⟨j₁, hj₁, hexz⟩ := hxz_cl
  obtain ⟨j₂, hj₂, heyz⟩ := hyz_cl
  have hx_end : ∃ l ∈ clauses.getD j₁ [], ∃ hs : l.2.2 < 3,
      x.1 / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (x.1 % 54) = true := by
    rcases hexz with h | h
    · exact (clauseEdge_endpoints_in_clause hval hj₁ h x.1 (by simp)).resolve_left (by omega)
    · exact (clauseEdge_endpoints_in_clause hval hj₁ h x.1 (by simp)).resolve_left (by omega)
  have hy_end : ∃ l ∈ clauses.getD j₂ [], ∃ hs : l.2.2 < 3,
      y.1 / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (y.1 % 54) = true := by
    rcases heyz with h | h
    · exact (clauseEdge_endpoints_in_clause hval hj₂ h y.1 (by simp)).resolve_left (by omega)
    · exact (clauseEdge_endpoints_in_clause hval hj₂ h y.1 (by simp)).resolve_left (by omega)
  obtain ⟨l₁, hl₁, hs₁, hxv, hxp⟩ := hx_end
  obtain ⟨l₂, hl₂, hs₂, hyv, hyp⟩ := hy_end
  have hv1 : l₁.1 = v := by omega
  have hv2 : l₂.1 = v := by omega
  have hmodx : x.1 % 54 = x.1 - 54 * v := by omega
  have hmody : y.1 % 54 = y.1 - 54 * v := by omega
  rw [hmodx, ← torusToNat_natToTorus (x.1 - 54 * v) (by omega)] at hxp
  rw [hmody, ← torusToNat_natToTorus (y.1 - 54 * v) (by omega)] at hyp
  have hx_mem : natToTorus (x.1 - 54 * v) (by omega) ∈ torusPortTri l₁.2.1 ⟨l₁.2.2, hs₁⟩ :=
    (inLocalPort_iff l₁.2.1 ⟨l₁.2.2, hs₁⟩ _).mp hxp
  have hy_mem : natToTorus (y.1 - 54 * v) (by omega) ∈ torusPortTri l₂.2.1 ⟨l₂.2.2, hs₂⟩ :=
    (inLocalPort_iff l₂.2.1 ⟨l₂.2.2, hs₂⟩ _).mp hyp
  -- If x and y lie in the SAME port, (x, y) is a port edge, contradicting hnp;
  -- if they lie in DIFFERENT ports of T_v, they are at torus distance >= 2, contradicting hxy!
  by_cases hsame : (l₁.2.1, (⟨l₁.2.2, hs₁⟩ : Fin 3)) = (l₂.2.1, ⟨l₂.2.2, hs₂⟩)
  · have hp_eq : l₁.2.1 = l₂.2.1 := (Prod.mk.inj hsame).1
    have hs_eq : (⟨l₁.2.2, hs₁⟩ : Fin 3) = ⟨l₂.2.2, hs₂⟩ := (Prod.mk.inj hsame).2
    rw [← hp_eq, ← hs_eq] at hy_mem
    have hport : isTorusPortEdge (natToTorus (x.1 - 54 * v) (by omega))
        (natToTorus (y.1 - 54 * v) (by omega)) = true := by
      simp only [isTorusPortEdge_def, List.any_eq_true, List.mem_finRange, true_and,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨l₁.2.2, hs₁⟩, ?_⟩
      cases hpol : l₁.2.1 <;> rw [hpol] at hx_mem hy_mem
      · exact Or.inr ⟨hx_mem, hy_mem⟩
      · exact Or.inl ⟨hx_mem, hy_mem⟩
    rw [hnp] at hport; cases hport
  · -- x, y in distinct ports of T_v: neither T_v nor any clause connects distinct ports of T_v
    have hnot_torus := (torus_ports_dist_ge_two l₁.2.1 l₂.2.1 ⟨l₁.2.2, hs₁⟩ ⟨l₂.2.2, hs₂⟩ hsame
      _ hx_mem _ hy_mem).2
    rcases holyer_adj_cases hxy with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j, hj, hexy⟩
    · obtain ⟨hi_lt, hk_lt, _, hadj_ik⟩ := (mem_torusEdgePairs_iff i k).mp hik
      have hvv : v' = v := by rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      subst hvv
      rcases hor with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · have hi : x.1 - 54 * v' = i := by omega
        have hk : y.1 - 54 * v' = k := by omega
        exact hnot_torus (by simpa [hi, hk] using hadj_ik)
      · have hi : y.1 - 54 * v' = i := by omega
        have hk : x.1 - 54 * v' = k := by omega
        exact hnot_torus (by simpa [hi, hk] using hadj_ik.symm)
    · -- Could a clause edge connect two distinct ports of the SAME variable T_v?
      -- No! In any clause j, all literals have distinct variables (hval.2.2.1)!
      have hc_mem : clauses.getD j [] ∈ clauses := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
      have hx_in_j : ∃ l ∈ clauses.getD j [], ∃ hs : l.2.2 < 3,
          x.1 / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (x.1 % 54) = true := by
        rcases hexy with h | h
        · exact (clauseEdge_endpoints_in_clause hval hj h x.1 (by simp)).resolve_left (by omega)
        · exact (clauseEdge_endpoints_in_clause hval hj h x.1 (by simp)).resolve_left (by omega)
      have hy_in_j : ∃ l ∈ clauses.getD j [], ∃ hs : l.2.2 < 3,
          y.1 / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (y.1 % 54) = true := by
        rcases hexy with h | h
        · exact (clauseEdge_endpoints_in_clause hval hj h y.1 (by simp)).resolve_left (by omega)
        · exact (clauseEdge_endpoints_in_clause hval hj h y.1 (by simp)).resolve_left (by omega)
      obtain ⟨la, hla, hsa, hxa, hxpa⟩ := hx_in_j
      obtain ⟨lb, hlb, hsb, hya, hypa⟩ := hy_in_j
      have hla_v : la.1 = v := by omega
      have hlb_v : lb.1 = v := by omega
      have hlab_eq : la = lb := by
        have hnd := hval.2.2.1 _ hc_mem
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hla
        obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hlb
        have heq_idx : ia = ib := by
          by_contra hne_i
          have hgeta : ((clauses.getD j []).map Prod.fst)[ia]'(by rw [List.length_map]; exact hia) =
              ((clauses.getD j [])[ia]).1 := by simp
          have hgetb : ((clauses.getD j []).map Prod.fst)[ib]'(by rw [List.length_map]; exact hib) =
              ((clauses.getD j [])[ib]).1 := by simp
          have hneq := (List.nodup_iff_injective_getElem.mp hnd).ne
            (a₁ := ⟨ia, by rw [List.length_map]; exact hia⟩)
            (a₂ := ⟨ib, by rw [List.length_map]; exact hib⟩)
            (fun h => hne_i (congrArg Fin.val h))
          rw [hgeta, hgetb] at hneq
          omega
        subst heq_idx; rfl
      subst hlab_eq
      rw [hmodx, ← torusToNat_natToTorus (x.1 - 54 * v) (by omega)] at hxpa
      rw [hmody, ← torusToNat_natToTorus (y.1 - 54 * v) (by omega)] at hypa
      have hxa_m := (inLocalPort_iff la.2.1 ⟨la.2.2, hsa⟩ _).mp hxpa
      have hya_m := (inLocalPort_iff la.2.1 ⟨la.2.2, hsa⟩ _).mp hypa
      have hport : isTorusPortEdge (natToTorus (x.1 - 54 * v) (by omega))
          (natToTorus (y.1 - 54 * v) (by omega)) = true := by
        simp only [isTorusPortEdge_def, List.any_eq_true, List.mem_finRange, true_and,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨la.2.2, hsa⟩, ?_⟩
        cases hpol : la.2.1 <;> rw [hpol] at hxa_m hya_m
        · exact Or.inr ⟨hxa_m, hya_m⟩
        · exact Or.inl ⟨hxa_m, hya_m⟩
      rw [hnp] at hport; cases hport

/-- Helper: every torus edge of `T_v` that is not deleted by a `1`-clause is an edge of
`(buildHolyerGraph N clauses).induced`. -/
theorem varTorus_adj_in_holyer {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {v : ℕ} (hv : v < N) {u w : TorusV} (huw : torusGraph.Adj u w)
    (hnd : isDeletedUnitEdge clauses v (torusToNat u) (torusToNat w) = false ∧
           isDeletedUnitEdge clauses v (torusToNat w) (torusToNat u) = false) :
    (buildHolyerGraph N clauses).induced.Adj
      ⟨54 * v + torusToNat u, by simp [buildHolyerGraph]; have := torusToNat_lt u; omega⟩
      ⟨54 * v + torusToNat w, by simp [buildHolyerGraph]; have := torusToNat_lt w; omega⟩ := by
  have hu_lt := torusToNat_lt u
  have hw_lt := torusToNat_lt w
  have hne : torusToNat u ≠ torusToNat w := fun h => huw.ne (torusToNat_injective h)
  simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, buildHolyerGraph, List.mem_append,
    List.mem_flatMap, List.mem_range]
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left; left
    refine ⟨v, hv, ?_⟩
    simp only [varTorusEdges, List.mem_map, List.mem_filter, Bool.not_eq_true', Prod.mk.injEq]
    refine ⟨(torusToNat u, torusToNat w), ⟨?_, hnd.1⟩, rfl, rfl⟩
    exact (mem_torusEdgePairs_iff _ _).mpr ⟨hu_lt, hw_lt, hlt, by
      simpa [natToTorus_torusToNat] using huw⟩
  · right; left
    refine ⟨v, hv, ?_⟩
    simp only [varTorusEdges, List.mem_map, List.mem_filter, Bool.not_eq_true', Prod.mk.injEq]
    refine ⟨(torusToNat w, torusToNat u), ⟨?_, hnd.2⟩, rfl, rfl⟩
    exact (mem_torusEdgePairs_iff _ _).mpr ⟨hw_lt, hu_lt, hgt, by
      simpa [natToTorus_torusToNat] using huw.symm⟩

/-- Non-port edges of `T_v` are NEVER deleted by a `1`-clause. -/
theorem isDeletedUnitEdge_false_of_nonport {N : ℕ}
    {clauses : List (List (ℕ × Bool × ℕ))} (hval : IsValidAnnotated N clauses)
    {v : ℕ} {u w : TorusV} (hnp : isTorusPortEdge u w = false) :
    isDeletedUnitEdge clauses v (torusToNat u) (torusToNat w) = false := by
  by_contra hne
  have ht : isDeletedUnitEdge clauses v (torusToNat u) (torusToNat w) = true :=
    Bool.eq_true_of_not_eq_false hne
  simp only [isDeletedUnitEdge, List.any_eq_true] at ht
  obtain ⟨c, hc, hmatch⟩ := ht
  rcases c with _ | ⟨l, _ | _⟩
  · cases hmatch
  · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hs : l.2.2 < 3 := (hval.2.1 _ hc l (by simp)).2
    have hu := (inLocalPort_iff l.2.1 ⟨l.2.2, hs⟩ u).mp hmatch.1.2
    have hw := (inLocalPort_iff l.2.1 ⟨l.2.2, hs⟩ w).mp hmatch.2
    have hp : isTorusPortEdge u w = true := by
      simp only [isTorusPortEdge_def, List.any_eq_true, List.mem_finRange, true_and,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨l.2.2, hs⟩, ?_⟩
      cases hpol : l.2.1 <;> rw [hpol] at hu hw
      · exact Or.inr ⟨hu, hw⟩
      · exact Or.inl ⟨hu, hw⟩
    rw [hnp] at hp; cases hp
  · cases hmatch

/-- Helper: an edge inside `T_v` is adjacent in `buildHolyerGraph` iff it is adjacent in
`torusGraph` (and not deleted by a `1`-clause). -/
theorem holyer_adj_within_varTorus {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {v : ℕ} (hv : v < N) {u w : TorusV}
    (hadj : (buildHolyerGraph N clauses).induced.Adj
      ⟨54 * v + torusToNat u, by simp [buildHolyerGraph]; have := torusToNat_lt u; omega⟩
      ⟨54 * v + torusToNat w, by simp [buildHolyerGraph]; have := torusToNat_lt w; omega⟩) :
    torusGraph.Adj u w := by
  have hu_lt := torusToNat_lt u
  have hw_lt := torusToNat_lt w
  rcases holyer_adj_cases hadj with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j, hj, he⟩
  · obtain ⟨hi_lt, hk_lt, _, hadj_ik⟩ := (mem_torusEdgePairs_iff i k).mp hik
    dsimp only at hor
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hvv : v' = v := by omega
      subst hvv
      have hi : i = torusToNat u := by omega
      have hk : k = torusToNat w := by omega
      simpa [hi, hk, natToTorus_torusToNat] using hadj_ik
    · have hvv : v' = v := by omega
      subst hvv
      have hi : i = torusToNat w := by omega
      have hk : k = torusToNat u := by omega
      simpa [hi, hk, natToTorus_torusToNat] using hadj_ik.symm
  · -- Any clause edge between two vertices of the SAME variable torus T_v must lie in a single port
    -- of T_v (since distinct literals in a clause have distinct variables), which IS a torus edge!
    have hc_mem : clauses.getD j [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have hu_in : ∃ l ∈ clauses.getD j [], ∃ hs : l.2.2 < 3,
        (54 * v + torusToNat u) / 54 = l.1 ∧
        inLocalPort l.2.1 l.2.2 ((54 * v + torusToNat u) % 54) = true := by
      rcases he with h | h
      · exact (clauseEdge_endpoints_in_clause hval hj h _ (by simp)).resolve_left (by omega)
      · exact (clauseEdge_endpoints_in_clause hval hj h _ (by simp)).resolve_left (by omega)
    have hw_in : ∃ l ∈ clauses.getD j [], ∃ hs : l.2.2 < 3,
        (54 * v + torusToNat w) / 54 = l.1 ∧
        inLocalPort l.2.1 l.2.2 ((54 * v + torusToNat w) % 54) = true := by
      rcases he with h | h
      · exact (clauseEdge_endpoints_in_clause hval hj h _ (by simp)).resolve_left (by omega)
      · exact (clauseEdge_endpoints_in_clause hval hj h _ (by simp)).resolve_left (by omega)
    obtain ⟨la, hla, hsa, hua, hupa⟩ := hu_in
    obtain ⟨lb, hlb, hsb, hwa, hwpa⟩ := hw_in
    have hlab : la = lb := by
      have hnd := hval.2.2.1 _ hc_mem
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hla
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hlb
      have heq_i : ia = ib := by
        by_contra hne_i
        have hneq := (List.nodup_iff_injective_getElem.mp hnd).ne
          (a₁ := ⟨ia, by rw [List.length_map]; exact hia⟩)
          (a₂ := ⟨ib, by rw [List.length_map]; exact hib⟩)
          (fun h => hne_i (congrArg Fin.val h))
        simp only [List.getElem_map] at hneq
        omega
      subst heq_i; rfl
    subst hlab
    have hmodu : (54 * v + torusToNat u) % 54 = torusToNat u := by omega
    have hmodw : (54 * v + torusToNat w) % 54 = torusToNat w := by omega
    rw [hmodu] at hupa; rw [hmodw] at hwpa
    have hu_m := (inLocalPort_iff la.2.1 ⟨la.2.2, hsa⟩ u).mp hupa
    have hw_m := (inLocalPort_iff la.2.1 ⟨la.2.2, hsa⟩ w).mp hwpa
    have hne_uw : u ≠ w := fun h => hadj.ne (Subtype.ext (by simp [h]))
    cases hpol : la.2.1 <;> rw [hpol] at hu_m hw_m
    · exact (triD_isNClique _ _).1 hu_m hw_m hne_uw
    · exact (triU_isNClique _ _).1 hu_m hw_m hne_uw

/-! ### Public Definitional API Lemmas -/

theorem isThreeSATThreeGuard_def (φ : CNF ℕ) :
    isThreeSATThreeGuard φ =
      ((φ.all fun c => decide (c.length ≤ 3)) &&
       (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))) := rfl

theorem dedupClause_def (c : Clause ℕ) :
    dedupClause c =
      match c with
      | [] => []
      | [a] => [a]
      | [a, b] => if a == b then [a] else [a, b]
      | a :: b :: d :: _ =>
        let r1 := if a == b then [a] else [a, b]
        if r1.any (fun x => x == d) then r1 else r1 ++ [d] := rfl

theorem annotateCNF_def (ψ : CNF ℕ) :
    annotateCNF ψ =
      (List.range ψ.length).map (fun j =>
        (ψ.getD j []).map fun l => (l.1, l.2, litSlot ψ j l.1)) := rfl

theorem localPortVerts_def (pol : Bool) (s : ℕ) :
    localPortVerts pol s =
      let r := 3 * (s % 3)
      if pol then (6 * r, 6 * ((r + 1) % 9), 6 * ((r + 1) % 9) + 1)
      else (6 * r + 3, 6 * r + 4, 6 * ((r + 1) % 9) + 4) := rfl

theorem portVertsNat_def (v : ℕ) (pol : Bool) (s : ℕ) :
    portVertsNat v pol s =
      let p := localPortVerts pol s
      (54 * v + p.1, 54 * v + p.2.1, 54 * v + p.2.2) := rfl

theorem inLocalPort_def (pol : Bool) (s i : ℕ) :
    inLocalPort pol s i =
      let p := localPortVerts pol s
      ((i == p.1) || (i == p.2.1) || (i == p.2.2)) := rfl

theorem isDeletedUnitEdge_def (clauses : List (List (ℕ × Bool × ℕ))) (v i j : ℕ) :
    isDeletedUnitEdge clauses v i j =
      clauses.any (fun c =>
        match c with
        | [l] => (l.1 == v) && inLocalPort l.2.1 l.2.2 i && inLocalPort l.2.1 l.2.2 j
        | _ => false) := rfl

theorem auxVertMap_def (p0 r0 r1 r2 base i : ℕ) :
    auxVertMap p0 r0 r1 r2 base i =
      if i == 0 then p0
      else if i == 6 then base + 54
      else if i == 7 then base + 55
      else if i == 3 then r0
      else if i == 4 then r1
      else if i == 10 then r2
      else base + i := rfl

theorem k9VertMap_def (p0 p1 p2 q3 q4 q5 base i : ℕ) :
    k9VertMap p0 p1 p2 q3 q4 q5 base i =
      match i with
      | 0 => p0 | 1 => p1 | 2 => p2 | 3 => q3 | 4 => q4 | 5 => q5
      | 6 => base + 54 | 7 => base + 55 | _ => base + 56 := rfl

theorem k222VertMap_def (p0 p2 p4 q1 q3 q5 : ℕ) (i : Fin 6) :
    k222VertMap p0 p2 p4 q1 q3 q5 i =
      match i with
      | ⟨0, _⟩ => p0 | ⟨1, _⟩ => q1 | ⟨2, _⟩ => p2
      | ⟨3, _⟩ => q3 | ⟨4, _⟩ => p4 | ⟨5, _⟩ => q5 := rfl

theorem clauseGadgetEdges_def (base : ℕ) (c : List (ℕ × Bool × ℕ)) :
    clauseGadgetEdges base c =
      match c with
      | [l₀, l₁] =>
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        [(p.1, q.1), (q.1, p.2.1), (p.2.1, q.2.1), (q.2.1, p.2.2), (p.2.2, q.2.2), (q.2.2, p.1)]
      | [l₀, l₁, l₂] =>
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
        let auxE := torusEdgePairs.map fun e =>
          (auxVertMap p.1 r.1 r.2.1 r.2.2 base e.1, auxVertMap p.1 r.1 r.2.1 r.2.2 base e.2)
        let k9E := k9NonPortEdgePairs.map fun e =>
          (k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base e.1,
           k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base e.2)
        auxE ++ k9E
      | _ => [] := rfl

theorem buildHolyerGraph_def (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ))) :
    buildHolyerGraph N clauses =
      { vertices := List.range (54 * N + 57 * clauses.length)
        edges :=
          ((List.range N).flatMap fun v => varTorusEdges clauses v) ++
          ((List.range clauses.length).flatMap fun j =>
            clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j [])) } := rfl

theorem threeSATThreeToK3EdgePart_def (φ : CNF ℕ) :
    threeSATThreeToK3EdgePart φ =
      let ψ := simplifyCNF φ
      if !isThreeSATThreeGuard φ || ψ.any List.isEmpty then graphK2
      else buildHolyerGraph φ.vars.length (annotateCNF ψ) := rfl

end Papers.arxiv_2404_10023
