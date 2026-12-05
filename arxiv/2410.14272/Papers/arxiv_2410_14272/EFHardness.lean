module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.MCISHardness
public import Papers.arxiv_2410_14272.StructuralEF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# NP-Hardness of Envy-Free and Egalitarian-EFX Graphical Allocations

This module formalizes **Theorem 6 (`thm:EFHard`, `main.tex:250-253`)** and **Theorem 13
(`thm:egalhard`, `main.tex:478-480`)** of Neeldhara Misra and Aditi Sethia,
*"Envy-Free and Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`), together with
the shared polynomial-time validator `mcisValid8Bool` for `8`-regular MCIS instances.

## Main definitions

* `Papers.arxiv_2410_14272.mcisValid8Bool`
* `Papers.arxiv_2410_14272.efHardReduce`
* `Papers.arxiv_2410_14272.efxEgalAtLeastReduce`

## Main results

* `Papers.arxiv_2410_14272.symmetricTernaryEFGraphical_npHard`
* `Papers.arxiv_2410_14272.exists_symmetricTernaryEFGraphical_npHard`
* `Papers.arxiv_2410_14272.efxEgalAtLeast_npHard`
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Shared helpers for `Sym2 (Fin n)` and well-formed `MCISInstance` -/

/-- Lift an unordered-pair equality on `Fin.val` to `Sym2 (Fin n)`. -/
theorem sym2_fin_eq_of_map {n : ℕ} {a b c d : Fin n} (h : s(c.val, d.val) = s(a.val, b.val)) :
    s(a, b) = s(c, d) := by
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
  · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩

/-- Every vertex `< M.numVerts` of a well-formed `MCISInstance` belongs to a unique color class. -/
theorem exists_unique_class_of_wellFormed {M : MCISInstance} (hwf : M.WellFormed)
    {v : ℕ} (hv : v < M.numVerts) :
    ∃! i : Fin M.classes.length, v ∈ M.classes[i.val] := by
  obtain ⟨c, hc, hvc⟩ := hwf.classes_cover v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine ⟨⟨i, hi⟩, hvc, fun j hj => ?_⟩
  by_contra hne
  have hdisj := List.pairwise_iff_getElem.1 hwf.classes_disjoint
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hdisj j.val i j.isLt hi hlt v hj hvc
  · exact hdisj i j.val hi j.isLt hgt v hvc hj

/-! ### Executable validation of well-formed 8-regular MCIS instances -/

/-- Whether two unordered vertex pairs denote the same undirected edge. -/
def samePair (e₁ e₂ : ℕ × ℕ) : Bool :=
  (decide (e₁.1 = e₂.1) && decide (e₁.2 = e₂.2)) ||
    (decide (e₁.1 = e₂.2) && decide (e₁.2 = e₂.1))

/-- Executable check verifying `M.WellFormed ∧ M.IsRegular 8`. -/
def mcisValid8Bool (M : MCISInstance) : Bool :=
  let n := M.numVerts
  let flat := M.classes.flatMap id
  (M.edges.all fun e => decide (e.1 < n) && decide (e.2 < n) && decide (e.1 ≠ e.2)) &&
  (M.edges.all fun e => decide ((M.edges.countP fun e' => samePair e e') = 1)) &&
  (M.classes.all fun c => decide (0 < c.length)) &&
  (M.classes.all fun c => c.all fun v => decide (v < n)) &&
  ((List.range n).all fun v => decide ((flat.countP fun w => decide (w = v)) = 1)) &&
  ((List.range n).all fun v =>
    decide ((M.edges.countP fun e => decide (e.1 = v) || decide (e.2 = v)) = 8))

private theorem flatMap_id_eq_flatten {α : Type*} (L : List (List α)) :
    L.flatMap id = L.flatten := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem countP_decide_eq_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (l.countP fun y => decide (y = x)) = l.count x := by
  rw [List.count_eq_countP]
  refine List.countP_congr fun y _ => by simp [beq_iff_eq]

private theorem map_sym2_nodup_iff_countP (l : List (ℕ × ℕ)) :
    (l.map fun e => s(e.1, e.2)).Nodup ↔
      ∀ e ∈ l, (l.countP fun e' => samePair e e') = 1 := by
  rw [List.nodup_iff_count_le_one]
  have hcnt : ∀ e : ℕ × ℕ,
      (l.countP fun e' => samePair e e') = (l.map fun x => s(x.1, x.2)).count s(e.1, e.2) := by
    intro ⟨a, b⟩
    rw [List.count_eq_countP, List.countP_map]
    refine List.countP_congr fun ⟨c, d⟩ _ => ?_
    simp only [Function.comp_apply, samePair, beq_iff_eq, Sym2.eq_iff,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
      fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  constructor
  · intro hnd e he
    rw [hcnt e]
    have hle := hnd s(e.1, e.2)
    have hpos : 0 < (l.map fun x => s(x.1, x.2)).count s(e.1, e.2) :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    omega
  · intro hall p
    by_cases hp : p ∈ l.map fun x => s(x.1, x.2)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      rw [← hcnt e, hall e he]
    · rw [List.count_eq_zero.2 hp]; exact Nat.zero_le 1

private theorem degree_eq_countP_of_wellFormed {M : MCISInstance} (hwf : M.WellFormed)
    (v : Fin M.numVerts) [DecidablePred (M.toSimpleGraph.Adj v)] :
    (Finset.univ.filter (M.toSimpleGraph.Adj v)).card =
      M.edges.countP (fun e => decide (e.1 = v.val) || decide (e.2 = v.val)) := by
  let inc := M.edges.filter fun e => decide (e.1 = v.val) || decide (e.2 = v.val)
  have hnd_edges : M.edges.Nodup := List.Nodup.of_map _ hwf.edges_nodup
  have hnd_inc : inc.Nodup := hnd_edges.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd_inc]
  symm
  refine Finset.card_bij
    (fun (e : ℕ × ℕ) (he : e ∈ inc.toFinset) =>
      let hmem := (List.mem_filter.1 (List.mem_toFinset.1 he)).1
      let hv := hwf.edges_valid e hmem
      if e.1 = v.val then (⟨e.2, hv.2.1⟩ : Fin M.numVerts) else ⟨e.1, hv.1⟩) ?_ ?_ ?_
  · intro e he
    have hf := List.mem_filter.1 (List.mem_toFinset.1 he)
    have hv := hwf.edges_valid e hf.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.toSimpleGraph_adj_iff]
    split_ifs with h1
    · refine ⟨fun hEq => hv.2.2 (h1.trans (congrArg Fin.val hEq)), e, hf.1,
        Sym2.eq_iff.2 (Or.inl ⟨h1, rfl⟩)⟩
    · have h2 : e.2 = v.val := hf.2.resolve_left h1
      refine ⟨fun hEq => hv.2.2 ((congrArg Fin.val hEq).symm.trans h2.symm), e, hf.1,
        Sym2.eq_iff.2 (Or.inr ⟨rfl, h2⟩)⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have hf₁ := List.mem_filter.1 (List.mem_toFinset.1 he₁)
    have hf₂ := List.mem_filter.1 (List.mem_toFinset.1 he₂)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf₁ hf₂
    have hval := congrArg Fin.val hEq
    have hsym : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
      dsimp only at hval
      split_ifs at hval with h1 h2 h2
      · simp only at hval; rw [h1, h2, hval]
      · have h2' : e₂.2 = v.val := hf₂.2.resolve_left h2
        simp only at hval; rw [h1, h2', hval, Sym2.eq_swap]
      · have h1' : e₁.2 = v.val := hf₁.2.resolve_left h1
        simp only at hval; rw [h1', h2, hval, Sym2.eq_swap]
      · have h1' : e₁.2 = v.val := hf₁.2.resolve_left h1
        have h2' : e₂.2 = v.val := hf₂.2.resolve_left h2
        simp only at hval; rw [h1', h2', hval]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf₁.1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf₂.1
    have hnd := List.nodup_iff_injective_getElem.1 hwf.edges_nodup
    have hfin : (⟨i, by simpa using hi⟩ : Fin (M.edges.map fun e => s(e.1, e.2)).length) =
        ⟨j, by simpa using hj⟩ := hnd (by simpa using hsym)
    have hij : i = j := by simpa using congrArg Fin.val hfin
    subst hij; rfl
  · intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hne, e, he, hsym⟩ := (M.toSimpleGraph_adj_iff v u).1 hu.2
    rw [Sym2.eq_iff] at hsym
    have hinc : e ∈ inc.toFinset := by
      rw [List.mem_toFinset, List.mem_filter]
      rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨he, by simp [h1]⟩
      · exact ⟨he, by simp [h2]⟩
    refine ⟨e, hinc, ?_⟩
    apply Fin.ext; dsimp only
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1]; exact h2
    · have hvne : e.1 ≠ v.val := fun h => hne (Fin.ext (h.symm.trans h1))
      rw [ite_eq_right hvne]; exact h1

theorem mcisValid8Bool_eq_true_iff (M : MCISInstance) :
    mcisValid8Bool M = true ↔ M.WellFormed ∧ M.IsRegular 8 := by
  unfold mcisValid8Bool
  simp only [flatMap_id_eq_flatten, countP_decide_eq_count, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have hnd_flat : M.classes.flatten.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro v
      by_cases hv : v ∈ M.classes.flatten
      · obtain ⟨c, hc, hvc⟩ := List.mem_flatten.1 hv
        rw [h5 v (h4 c hc v hvc)]
      · rw [List.count_eq_zero.2 hv]; exact Nat.zero_le 1
    have hflat_parts := List.nodup_flatten.1 hnd_flat
    have hwf : M.WellFormed :=
      { edges_valid := fun e he => ⟨(h1 e he).1.1, (h1 e he).1.2, (h1 e he).2⟩
        edges_nodup := (map_sym2_nodup_iff_countP M.edges).2 h2
        classes_nonempty := fun c hc => List.ne_nil_of_length_pos (h3 c hc)
        classes_valid := h4
        classes_nodup := hflat_parts.1
        classes_disjoint := hflat_parts.2.imp fun {c₁ c₂} hd v hv₁ hv₂ => hd hv₁ hv₂
        classes_cover := fun v hv => by
          have hpos : 0 < M.classes.flatten.count v := by rw [h5 v hv]; exact Nat.one_pos
          exact List.mem_flatten.1 (List.count_pos_iff.1 hpos) }
    refine ⟨hwf, (M.isRegular_iff 8).2 fun v inst => ?_⟩
    rw [degree_eq_countP_of_wellFormed hwf v]
    exact h6 v.val v.isLt
  · rintro ⟨hwf, hreg⟩
    have hnd_flat : M.classes.flatten.Nodup :=
      List.nodup_flatten.2 ⟨hwf.classes_nodup,
        hwf.classes_disjoint.imp fun {c₁ c₂} hd v hv₁ hv₂ => hd v hv₁ hv₂⟩
    refine ⟨⟨⟨⟨⟨fun e he => ⟨⟨(hwf.edges_valid e he).1, (hwf.edges_valid e he).2.1⟩,
        (hwf.edges_valid e he).2.2⟩,
      (map_sym2_nodup_iff_countP M.edges).1 hwf.edges_nodup⟩,
      fun c hc => List.length_pos_iff.2 (hwf.classes_nonempty c hc)⟩,
      hwf.classes_valid⟩,
      fun v hv => ?_⟩,
      fun v hv => ?_⟩
    · obtain ⟨c, hc, hvc⟩ := hwf.classes_cover v hv
      have hpos : 0 < M.classes.flatten.count v :=
        List.count_pos_iff.2 (List.mem_flatten.2 ⟨c, hc, hvc⟩)
      have hle : M.classes.flatten.count v ≤ 1 := List.nodup_iff_count_le_one.1 hnd_flat v
      omega
    · classical
      rw [← degree_eq_countP_of_wellFormed hwf ⟨v, hv⟩]
      exact (M.isRegular_iff 8).1 hreg ⟨v, hv⟩

theorem computableInPolyTime_mcisValid8Bool :
    ComputableInPolyTime mcisValid8Bool encMCISInstance encBool := by
  unfold mcisValid8Bool
  have hn_u : ComputableInPolyTime (fun M : MCISInstance => M.numVerts)
      encMCISInstance encUnary := encMCISInstance_numVerts_polyTime id'
  have hn_b : ComputableInPolyTime (fun M : MCISInstance => M.numVerts)
      encMCISInstance encNat := unary_to_binary.comp' hn_u
  have hedges : ComputableInPolyTime (fun M : MCISInstance => M.edges)
      encMCISInstance (encList (encPair encNat encNat)) := encMCISInstance_edges_polyTime id'
  have hcls : ComputableInPolyTime (fun M : MCISInstance => M.classes)
      encMCISInstance (encList (encList encNat)) := encMCISInstance_classes_polyTime id'
  have hflat : ComputableInPolyTime (fun M : MCISInstance => M.classes.flatMap id)
      encMCISInstance (encList encNat) :=
    flatMapWithInput hcls (snd encMCISInstance (encList encNat))
  have hc1 : ComputableInPolyTime
      (fun M : MCISInstance =>
        M.edges.all fun e => decide (e.1 < M.numVerts) && decide (e.2 < M.numVerts) &&
          decide (e.1 ≠ e.2)) encMCISInstance encBool := by
    refine allWithInput hedges ?_
    have he1 := (fst encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat))
    have he2 := (snd encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat))
    have hn' := hn_b.comp' (fst encMCISInstance (encPair encNat encNat))
    have hne : ComputableInPolyTime
        (fun p : MCISInstance × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2))
        (encPair encMCISInstance (encPair encNat encNat)) encBool :=
      (bool_not.comp' (he1.decide_eq' he2)).of_enc_eq fun p => by
        by_cases h : p.2.1 = p.2.2 <;> simp [h]
    exact bool_and' (bool_and' (binary_lt' he1 hn') (binary_lt' he2 hn')) hne
  have hsp : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => samePair p.1 p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
    unfold samePair
    have a1 := (fst encNat encNat).comp' (fst (encPair encNat encNat) (encPair encNat encNat))
    have a2 := (snd encNat encNat).comp' (fst (encPair encNat encNat) (encPair encNat encNat))
    have b1 := (fst encNat encNat).comp' (snd (encPair encNat encNat) (encPair encNat encNat))
    have b2 := (snd encNat encNat).comp' (snd (encPair encNat encNat) (encPair encNat encNat))
    exact bool_or' (bool_and' (a1.decide_eq' b1) (a2.decide_eq' b2))
      (bool_and' (a1.decide_eq' b2) (a2.decide_eq' b1))
  have hc2 : ComputableInPolyTime
      (fun M : MCISInstance =>
        M.edges.all fun e => decide ((M.edges.countP fun e' => samePair e e') = 1))
      encMCISInstance encBool := by
    refine allWithInput hedges ?_
    have hpred : ComputableInPolyTime
        (fun p : (MCISInstance × (ℕ × ℕ)) × (ℕ × ℕ) => samePair p.1.2 p.2)
        (encPair (encPair encMCISInstance (encPair encNat encNat)) (encPair encNat encNat))
        encBool :=
      hsp.comp' (((snd encMCISInstance (encPair encNat encNat)).comp'
        (fst (encPair encMCISInstance (encPair encNat encNat)) (encPair encNat encNat))).prod
        (snd (encPair encMCISInstance (encPair encNat encNat)) (encPair encNat encNat)))
    have hcnt := countPWithInput (test := fun p e' => samePair p.2 e')
      (hedges.comp' (fst encMCISInstance (encPair encNat encNat))) hpred
    exact hcnt.decide_eq' (const 1)
  have hc3 : ComputableInPolyTime
      (fun M : MCISInstance => M.classes.all fun c => decide (0 < c.length))
      encMCISInstance encBool := by
    refine allWithInput hcls ?_
    exact unary_lt' (const 0)
      ((length_list encNat).comp' (snd encMCISInstance (encList encNat)))
  have hc4 : ComputableInPolyTime
      (fun M : MCISInstance => M.classes.all fun c => c.all fun v => decide (v < M.numVerts))
      encMCISInstance encBool := by
    refine allWithInput hcls ?_
    refine allWithInput (snd encMCISInstance (encList encNat)) ?_
    exact binary_lt' (snd (encPair encMCISInstance (encList encNat)) encNat)
      (hn_b.comp' ((fst encMCISInstance (encList encNat)).comp'
        (fst (encPair encMCISInstance (encList encNat)) encNat)))
  have hc5 : ComputableInPolyTime
      (fun M : MCISInstance =>
        (List.range M.numVerts).all fun v =>
          decide (((M.classes.flatMap id).countP fun w => decide (w = v)) = 1))
      encMCISInstance encBool := by
    refine allWithInput (unary_range' hn_u) ?_
    have hpred : ComputableInPolyTime
        (fun p : (MCISInstance × ℕ) × ℕ => decide (p.2 = p.1.2))
        (encPair (encPair encMCISInstance encUnary) encNat) encBool :=
      (snd (encPair encMCISInstance encUnary) encNat).decide_eq'
        (unary_to_binary.comp' ((snd encMCISInstance encUnary).comp'
          (fst (encPair encMCISInstance encUnary) encNat)))
    have hcnt := countPWithInput (test := fun p w => decide (w = p.2))
      (hflat.comp' (fst encMCISInstance encUnary)) hpred
    exact hcnt.decide_eq' (const 1)
  have hc6 : ComputableInPolyTime
      (fun M : MCISInstance =>
        (List.range M.numVerts).all fun v =>
          decide ((M.edges.countP fun e => decide (e.1 = v) || decide (e.2 = v)) = 8))
      encMCISInstance encBool := by
    refine allWithInput (unary_range' hn_u) ?_
    have hv := unary_to_binary.comp' ((snd encMCISInstance encUnary).comp'
      (fst (encPair encMCISInstance encUnary) (encPair encNat encNat)))
    have he1 := (fst encNat encNat).comp'
      (snd (encPair encMCISInstance encUnary) (encPair encNat encNat))
    have he2 := (snd encNat encNat).comp'
      (snd (encPair encMCISInstance encUnary) (encPair encNat encNat))
    have hpred : ComputableInPolyTime
        (fun p : (MCISInstance × ℕ) × (ℕ × ℕ) => decide (p.2.1 = p.1.2) || decide (p.2.2 = p.1.2))
        (encPair (encPair encMCISInstance encUnary) (encPair encNat encNat)) encBool :=
      bool_or' (he1.decide_eq' hv) (he2.decide_eq' hv)
    have hcnt := countPWithInput (test := fun p e => decide (e.1 = p.2) || decide (e.2 = p.2))
      (hedges.comp' (fst encMCISInstance encUnary)) hpred
    exact hcnt.decide_eq' (const 8)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hc6

/-! ### Theorem 6 (`thm:EFHard`) and Theorem 13 (`thm:egalhard`) -/

/-- Fixed NO-instance for `SymmetricTernaryEFGraphical 8` and `(efNo8, 8) ∉ EFXEgalAtLeast`:
two agents sharing a single symmetric edge of value `(1, 1)`. -/
def efNo8 : EncodedGraphicalInstance :=
  ⟨2, [⟨0, 1, 1, 1⟩]⟩

private theorem efNo8_wellFormed : efNo8.WellFormed := by
  refine ⟨?_, by simp [efNo8]⟩
  intro e he
  rw [show efNo8.edges = [⟨0, 1, 1, 1⟩] from rfl, List.mem_singleton] at he
  subst he; decide

private theorem efNo8_not_mem_ef : efNo8 ∉ SymmetricTernaryEFGraphical 8 := by
  rw [mem_SymmetricTernaryEFGraphical_iff]
  rintro ⟨_, _, _, φ, hEF⟩
  have he := efNo8.toGraphicalInstance_val_edge efNo8_wellFormed
    (e := ⟨0, 1, 1, 1⟩) (by simp [efNo8])
  let e0 : efNo8.toGraphicalInstance.graph.edgeSet := ⟨s(⟨0, by decide⟩, ⟨1, by decide⟩), he.1⟩
  have hall : ∀ e : efNo8.toGraphicalInstance.graph.edgeSet, e = e0 := by
    rintro ⟨p, hp⟩
    refine Sym2.ind (fun a b hab => ?_) p hp
    obtain ⟨_, ed, hed, hsym⟩ := (efNo8.toSimpleGraph_adj_iff a b).1 hab
    rw [show efNo8.edges = [⟨0, 1, 1, 1⟩] from rfl, List.mem_singleton] at hed
    subst hed
    exact Subtype.ext (sym2_fin_eq_of_map hsym)
  have hsub : ∀ i : Fin efNo8.numAgents, φ e0 ≠ i → efNo8.toGraphicalInstance.bundle φ i = ∅ := by
    intro i hne
    ext e
    rw [efNo8.toGraphicalInstance.mem_bundle, hall e]
    simp [hne]
  by_cases h0 : φ e0 = ⟨0, by decide⟩
  · have hutil1 : efNo8.toGraphicalInstance.agentUtil φ ⟨1, by decide⟩ = 0 := by
      have hne1 : φ e0 ≠ (⟨1, by decide⟩ : Fin efNo8.numAgents) := by
        rw [h0]; intro h; exact absurd (congrArg Fin.val h) (by decide)
      rw [efNo8.toGraphicalInstance.agentUtil_eq, hsub ⟨1, by decide⟩ hne1,
        efNo8.toGraphicalInstance.bundleUtil_empty]
    have hval1 : 1 ≤ efNo8.toGraphicalInstance.bundleUtil ⟨1, by decide⟩
        (efNo8.toGraphicalInstance.bundle φ ⟨0, by decide⟩) := by
      calc 1 = efNo8.toGraphicalInstance.val ⟨1, by decide⟩ e0.1 := he.2.2.symm
        _ ≤ _ := efNo8.toGraphicalInstance.val_le_bundleUtil
            (efNo8.toGraphicalInstance.mem_bundle.2 h0)
    have hle := (efNo8.toGraphicalInstance.isEF_iff.1 hEF) ⟨1, by decide⟩ ⟨0, by decide⟩
    omega
  · have hutil0 : efNo8.toGraphicalInstance.agentUtil φ ⟨0, by decide⟩ = 0 := by
      rw [efNo8.toGraphicalInstance.agentUtil_eq, hsub ⟨0, by decide⟩ h0,
        efNo8.toGraphicalInstance.bundleUtil_empty]
    have hval0 : 1 ≤ efNo8.toGraphicalInstance.bundleUtil ⟨0, by decide⟩
        (efNo8.toGraphicalInstance.bundle φ (φ e0)) := by
      calc 1 = efNo8.toGraphicalInstance.val ⟨0, by decide⟩ e0.1 := he.2.1.symm
        _ ≤ _ := efNo8.toGraphicalInstance.val_le_bundleUtil
            (efNo8.toGraphicalInstance.mem_bundle.2 rfl)
    have hle := (efNo8.toGraphicalInstance.isEF_iff.1 hEF) ⟨0, by decide⟩ (φ e0)
    omega

private theorem efNo8_not_mem_egal : (efNo8, 8) ∉ EFXEgalAtLeast := by
  rw [mem_EFXEgalAtLeast_iff]
  rintro ⟨_, φ, _, hegal⟩
  have hsum_le : efNo8.toGraphicalInstance.utilitarianWelfare φ ≤ 1 := by
    have he := efNo8.toGraphicalInstance_val_edge efNo8_wellFormed
      (e := ⟨0, 1, 1, 1⟩) (by simp [efNo8])
    let e0 : efNo8.toGraphicalInstance.graph.edgeSet := ⟨s(⟨0, by decide⟩, ⟨1, by decide⟩), he.1⟩
    have huniv : (Finset.univ : Finset efNo8.toGraphicalInstance.graph.edgeSet) = {e0} := by
      ext ⟨p, hp⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      refine Sym2.ind (fun a b hab => ?_) p hp
      obtain ⟨_, ed, hed, hsym⟩ := (efNo8.toSimpleGraph_adj_iff a b).1 hab
      rw [show efNo8.edges = [⟨0, 1, 1, 1⟩] from rfl, List.mem_singleton] at hed
      subst hed
      exact Subtype.ext (sym2_fin_eq_of_map hsym)
    rw [efNo8.toGraphicalInstance.utilitarianWelfare_eq_sum_edges, huniv, Finset.sum_singleton]
    have hcases : φ e0 = ⟨0, by decide⟩ ∨ φ e0 = ⟨1, by decide⟩ := by
      rcases φ e0 with ⟨v, hv⟩
      rcases (show v = 0 ∨ v = 1 by dsimp [efNo8] at hv; omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h0 | h1
    · rw [h0]; exact le_of_eq he.2.1
    · rw [h1]; exact le_of_eq he.2.2
  have h0 : 8 ≤ efNo8.toGraphicalInstance.agentUtil φ ⟨0, by decide⟩ :=
    hegal.trans (efNo8.toGraphicalInstance.egalitarianWelfare_le_agentUtil ⟨0, by decide⟩)
  have hle : efNo8.toGraphicalInstance.agentUtil φ ⟨0, by decide⟩ ≤
      efNo8.toGraphicalInstance.utilitarianWelfare φ := by
    rw [efNo8.toGraphicalInstance.utilitarianWelfare_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

/-- Reduced `{0, 1, 8}`-graphical instance for **Theorem 6 (`thm:EFHard`)** and
**Theorem 13 (`thm:egalhard`)**. -/
def efHardBuild (M : MCISInstance) : EncodedGraphicalInstance where
  numAgents := M.numVerts + M.classes.length
  edges :=
    (M.edges.map fun e => ⟨e.1, e.2, 1, 1⟩) ++
    ((List.range M.classes.length).flatMap fun i =>
      (M.classes.getD i []).map fun v => ⟨M.numVerts + i, v, 8, 8⟩)

/-- Polynomial-time reduction from `RegularMCIS 8` to `SymmetricTernaryEFGraphical 8`. -/
def efHardReduce (M : MCISInstance) : EncodedGraphicalInstance :=
  if mcisValid8Bool M then efHardBuild M else efNo8

private theorem efHardBuild_mem_edges_iff (M : MCISInstance) (e : WeightedEdge) :
    e ∈ (efHardBuild M).edges ↔
      (∃ p ∈ M.edges, e = ⟨p.1, p.2, 1, 1⟩) ∨
      (∃ (i : ℕ) (hi : i < M.classes.length), ∃ v ∈ M.classes[i],
        e = ⟨M.numVerts + i, v, 8, 8⟩) := by
  simp only [efHardBuild, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · rw [List.getD_eq_getElem _ _ hi] at hv
      exact Or.inr ⟨i, hi, v, hv, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨i, hi, v, by rwa [List.getD_eq_getElem _ _ hi], rfl⟩

private theorem efHardBuild_wellFormed {M : MCISInstance} (hwf : M.WellFormed) :
    (efHardBuild M).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases (efHardBuild_mem_edges_iff M e).1 he with ⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩
    · have hpv := hwf.edges_valid p hp
      exact ⟨by dsimp [efHardBuild]; omega, by dsimp [efHardBuild]; omega, hpv.2.2⟩
    · have hvv := hwf.classes_valid M.classes[i] (List.getElem_mem hi) v hv
      exact ⟨by dsimp [efHardBuild]; omega, by dsimp [efHardBuild]; omega, by dsimp; omega⟩
  · dsimp only [efHardBuild]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using hwf.edges_nodup
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < M.classes.length := List.mem_range.1 hi
        rw [List.getD_eq_getElem _ _ hi', List.map_map]
        refine (hwf.classes_nodup M.classes[i] (List.getElem_mem hi')).map fun v₁ v₂ h => ?_
        have h1 : s(M.numVerts + i, v₁) = s(M.numVerts + i, v₂) := h
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, hEq⟩ | ⟨hEq1, hEq2⟩
        · exact hEq
        · exact hEq2.trans hEq1
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hne p hp₁ hp₂ => ?_
        have hi' : i < M.classes.length := List.mem_range.1 hi
        have hj' : j < M.classes.length := List.mem_range.1 hj
        dsimp only at hp₁ hp₂
        rw [List.getD_eq_getElem _ _ hi', List.map_map, List.mem_map] at hp₁
        rw [List.getD_eq_getElem _ _ hj', List.map_map, List.mem_map] at hp₂
        obtain ⟨v₁, hv₁, rfl⟩ := hp₁
        obtain ⟨v₂, hv₂, hEq⟩ := hp₂
        have hv₁_lt := hwf.classes_valid _ (List.getElem_mem hi') v₁ hv₁
        have hv₂_lt := hwf.classes_valid _ (List.getElem_mem hj') v₂ hv₂
        have hsym : s(M.numVerts + j, v₂) = s(M.numVerts + i, v₁) := hEq
        rw [Sym2.eq_iff] at hsym; omega
    · intro p hp₁ q hq₂ hEq
      subst hEq
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hp₁ hq₂
      obtain ⟨e₁, ⟨p₁, hp₁', rfl⟩, rfl⟩ := hp₁
      obtain ⟨e₂, ⟨i, hi, v, hv, rfl⟩, hsym⟩ := hq₂
      rw [List.getD_eq_getElem _ _ hi] at hv
      have hpv := hwf.edges_valid p₁ hp₁'
      have hsym' : s(M.numVerts + i, v) = s(p₁.1, p₁.2) := hsym
      rw [Sym2.eq_iff] at hsym'; omega

private theorem efHardBuild_symm_ternary {M : MCISInstance} (hwf : M.WellFormed) :
    (efHardBuild M).toGraphicalInstance.IsSymmetric ∧
      (efHardBuild M).toGraphicalInstance.IsTernary 8 := by
  have hwfI := efHardBuild_wellFormed hwf
  refine ⟨?_, ?_⟩
  · rw [GraphicalInstance.isSymmetric_iff]
    intro a b hab
    obtain ⟨_, e, he, hsym⟩ := ((efHardBuild M).toSimpleGraph_adj_iff a b).1 hab
    have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI he
    have hpair : s(a, b) = s(⟨e.u, (hwfI.1 e he).1⟩, ⟨e.v, (hwfI.1 e he).2.1⟩) :=
      sym2_fin_eq_of_map hsym
    have hval_eq : e.valU = e.valV := by
      rcases (efHardBuild_mem_edges_iff M e).1 he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    rw [hpair]
    rcases (Sym2.eq_iff.1 hpair) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hve.2.1, hve.2.2, hval_eq]
    · rw [hve.2.2, hve.2.1, hval_eq]
  · rw [GraphicalInstance.isTernary_iff]
    intro a p
    by_cases hp : p ∈ (efHardBuild M).toGraphicalInstance.graph.edgeSet
    · refine Sym2.ind (fun u v huv => ?_) p hp
      obtain ⟨_, e, he, hsym⟩ := ((efHardBuild M).toSimpleGraph_adj_iff u v).1 huv
      have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI he
      have hpair : s(u, v) = s(⟨e.u, (hwfI.1 e he).1⟩, ⟨e.v, (hwfI.1 e he).2.1⟩) :=
        sym2_fin_eq_of_map hsym
      rw [hpair]
      by_cases ha : a ∈ s(⟨e.u, (hwfI.1 e he).1⟩, ⟨e.v, (hwfI.1 e he).2.1⟩)
      · rcases Sym2.mem_iff.1 ha with rfl | rfl
        · rw [hve.2.1]
          rcases (efHardBuild_mem_edges_iff M e).1 he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
        · rw [hve.2.2]
          rcases (efHardBuild_mem_edges_iff M e).1 he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
      · left; exact (efHardBuild M).toGraphicalInstance.val_eq_zero_of_notMem a _ ha
    · left; exact (efHardBuild M).toGraphicalInstance.val_eq_zero_of_not_edge a p hp

private theorem efHardBuild_forward {M : MCISInstance} (hwf : M.WellFormed)
    (hreg : M.IsRegular 8) (hmcis : M.HasMCIS) :
    let I := (efHardBuild M).toGraphicalInstance
    ∃ φ : I.Allocation, I.IsEF φ ∧ ∀ a : Fin (efHardBuild M).numAgents, 8 ≤ I.agentUtil φ a := by
  classical
  intro I
  have hwfI := efHardBuild_wellFormed hwf
  obtain ⟨pick, hpick, hind⟩ := (M.hasMCIS_iff).1 hmcis
  let n := M.numVerts
  let k := M.classes.length
  have hnum : (efHardBuild M).numAgents = n + k := rfl
  let inS : Fin (efHardBuild M).numAgents → Prop := fun a => ∃ i : Fin k, (pick i).val = a.val
  let φ : I.Allocation := fun e =>
    let ab := e.1.out
    if h1 : ab.1.val < n ∧ ab.2.val < n then
      if inS ab.1 then ab.1 else ab.2
    else if h2 : n ≤ ab.1.val then
      if inS ab.2 then ab.1 else ab.2
    else
      if inS ab.1 then ab.2 else ab.1
  have hor : I.IsOrientation φ := by
    rw [I.isOrientation_iff]
    intro e
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rw [← hout]
    dsimp only [φ]
    split_ifs <;> simp
  have hmax_le8 : ∀ a : Fin (efHardBuild M).numAgents, I.maxVal a ≤ 8 := by
    intro a
    rw [I.maxVal_le_iff]
    refine ⟨Nat.zero_le 8, fun e => ?_⟩
    rcases (I.isTernary_iff.1 (efHardBuild_symm_ternary hwf).2) a e.1 with h0 | h1 | h8 <;> omega
  have hutil8 : ∀ a : Fin (efHardBuild M).numAgents, 8 ≤ I.agentUtil φ a := by
    intro a
    by_cases ha : a.val < n
    · obtain ⟨i, hi_mem, hi_uniq⟩ := exists_unique_class_of_wellFormed hwf ha
      by_cases haS : inS a
      · obtain ⟨i₀, hi₀⟩ := haS
        have hpi_eq : i₀ = i := hi_uniq i₀ (hi₀.symm ▸ hpick i₀)
        subst hpi_eq
        let emb : Fin n → Fin (efHardBuild M).numAgents := fun u => ⟨u.val, by omega⟩
        let nbrs := Finset.univ.filter (M.toSimpleGraph.Adj ⟨a.val, ha⟩)
        have hcard : nbrs.card = 8 := (M.isRegular_iff 8).1 hreg ⟨a.val, ha⟩
        have hmap_sub : ∀ u ∈ nbrs,
            ∃ e : I.graph.edgeSet, e.1 = s(a, emb u) ∧ φ e = a ∧ I.val a e.1 = 1 := by
          intro u hu
          have hadj : M.toSimpleGraph.Adj ⟨a.val, ha⟩ u := (Finset.mem_filter.1 hu).2
          obtain ⟨hne, p, hp, hsym⟩ := (M.toSimpleGraph_adj_iff ⟨a.val, ha⟩ u).1 hadj
          have hwe : (⟨p.1, p.2, 1, 1⟩ : WeightedEdge) ∈ (efHardBuild M).edges :=
            (efHardBuild_mem_edges_iff M _).2 (Or.inl ⟨p, hp, rfl⟩)
          have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hwe
          have hpair : s(a, emb u) =
              s(⟨p.1, (hwfI.1 _ hwe).1⟩, ⟨p.2, (hwfI.1 _ hwe).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          have hedge : s(a, emb u) ∈ I.graph.edgeSet := hpair ▸ hve.1
          let e : I.graph.edgeSet := ⟨s(a, emb u), hedge⟩
          have hval1 : I.val a e.1 = 1 := by
            change I.val a s(a, emb u) = 1
            rw [hpair]
            rcases Sym2.eq_iff.1 hpair with ⟨ha1, _⟩ | ⟨ha2, _⟩
            · rw [ha1]; exact hve.2.1
            · rw [ha2]; exact hve.2.2
          have hnotS_u : ¬inS (emb u) := by
            rintro ⟨j, hj⟩
            have hj_eq : pick j = u := Fin.ext hj
            have hi_eq : pick i₀ = ⟨a.val, ha⟩ := Fin.ext hi₀
            have hij : i₀ ≠ j := fun h => hne (hi_eq.symm.trans (h ▸ hj_eq))
            exact hind i₀ j hij (hi_eq.symm ▸ hj_eq.symm ▸ hadj)
          have hφe : φ e = a := by
            dsimp only [φ]
            have hout : s(e.1.out.1, e.1.out.2) = s(a, emb u) := Quot.out_eq e.1
            rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, dite_eq_left ⟨ha, u.isLt⟩, ite_eq_left ⟨i₀, hi₀⟩]
            · rw [h1, h2, dite_eq_left ⟨u.isLt, ha⟩, ite_eq_right hnotS_u]
          exact ⟨e, rfl, hφe, hval1⟩
        choose f hf_eq hf_φ hf_val using hmap_sub
        let S : Finset I.graph.edgeSet := nbrs.attach.image fun u => f u.1 u.2
        have hS_sub : S ⊆ I.bundle φ a := by
          intro e he
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
          exact I.mem_bundle.2 (hf_φ u.1 u.2)
        have hS_card : S.card = 8 := by
          rw [← hcard, ← Finset.card_attach (s := nbrs)]
          refine Finset.card_image_of_injective _ fun u₁ u₂ hEq => ?_
          have hsym : s(a, emb u₁.1) = s(a, emb u₂.1) :=
            (hf_eq u₁.1 u₁.2).symm.trans ((congrArg Subtype.val hEq).trans (hf_eq u₂.1 u₂.2))
          have hne1 : a ≠ emb u₁.1 := fun h =>
            (Finset.mem_filter.1 u₁.2).2.ne
              (Fin.ext (congrArg (Fin.val (n := (efHardBuild M).numAgents)) h))
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Subtype.ext (Fin.ext (congrArg (Fin.val (n := (efHardBuild M).numAgents)) h2))
          · exact absurd h2.symm hne1
        have hsum_S : I.bundleUtil a S = 8 := by
          rw [I.bundleUtil_eq_sum]
          calc ∑ e ∈ S, I.val a e.1 = ∑ _ ∈ S, 1 := by
                refine Finset.sum_congr rfl fun e he => ?_
                obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
                exact hf_val u.1 u.2
            _ = S.card := by simp
            _ = 8 := hS_card
        rw [← hsum_S, I.agentUtil_eq]
        exact I.bundleUtil_mono a hS_sub
      · have hwe : (⟨n + i.val, a.val, 8, 8⟩ : WeightedEdge) ∈ (efHardBuild M).edges :=
          (efHardBuild_mem_edges_iff M _).2 (Or.inr ⟨i.val, i.isLt, a.val, hi_mem, rfl⟩)
        have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hwe
        let wi : Fin (efHardBuild M).numAgents := ⟨n + i.val, (hwfI.1 _ hwe).1⟩
        let e : I.graph.edgeSet := ⟨s(wi, a), hve.1⟩
        have hφe : φ e = a := by
          dsimp only [φ]
          have hout : s(e.1.out.1, e.1.out.2) = s(wi, a) := Quot.out_eq e.1
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, dite_eq_right (by dsimp [wi]; omega),
              dite_eq_left (by dsimp [wi]; omega), ite_eq_right haS]
          · rw [h1, h2, dite_eq_right (by dsimp [wi]; omega),
              dite_eq_right (by omega), ite_eq_right haS]
        rw [I.agentUtil_eq]
        calc 8 = I.val a e.1 := hve.2.2.symm
          _ ≤ I.bundleUtil a (I.bundle φ a) := I.val_le_bundleUtil (I.mem_bundle.2 hφe)
    · have hi_lt : a.val - n < k := by have := a.isLt; omega
      let i : Fin k := ⟨a.val - n, hi_lt⟩
      have hwi_eq : n + i.val = a.val := by dsimp [i]; omega
      have hwe : (⟨n + i.val, (pick i).val, 8, 8⟩ : WeightedEdge) ∈ (efHardBuild M).edges :=
        (efHardBuild_mem_edges_iff M _).2 (Or.inr ⟨i.val, i.isLt, (pick i).val, hpick i, rfl⟩)
      have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hwe
      let s_i : Fin (efHardBuild M).numAgents := ⟨(pick i).val, (hwfI.1 _ hwe).2.1⟩
      have ha_eq : (⟨n + i.val, (hwfI.1 _ hwe).1⟩ : Fin (efHardBuild M).numAgents) = a :=
        Fin.ext hwi_eq
      let e : I.graph.edgeSet := ⟨s(a, s_i), ha_eq ▸ hve.1⟩
      have hφe : φ e = a := by
        dsimp only [φ]
        have hout : s(e.1.out.1, e.1.out.2) = s(a, s_i) := Quot.out_eq e.1
        rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, dite_eq_right (by omega), dite_eq_left (by omega),
            ite_eq_left ⟨i, rfl⟩]
        · rw [h1, h2, dite_eq_right (by omega),
            dite_eq_right (by dsimp [s_i]; have := (pick i).isLt; omega),
            ite_eq_left ⟨i, rfl⟩]
      have hval8 : I.val a e.1 = 8 := by
        have h1 := hve.2.1; dsimp only at h1; rw [ha_eq] at h1; exact h1
      rw [I.agentUtil_eq]
      calc 8 = I.val a e.1 := hval8.symm
        _ ≤ I.bundleUtil a (I.bundle φ a) := I.val_le_bundleUtil (I.mem_bundle.2 hφe)
  refine ⟨φ, (I.isEF_iff_forall_maxVal_le_of_isOrientation hor).2 fun a =>
    (hmax_le8 a).trans (hutil8 a), hutil8⟩

private theorem efHardBuild_reverse {M : MCISInstance} (hwf : M.WellFormed)
    (hreg : M.IsRegular 8)
    (h : ∃ φ : (efHardBuild M).toGraphicalInstance.Allocation,
      ∀ a : Fin (efHardBuild M).numAgents, 8 ≤ (efHardBuild M).toGraphicalInstance.agentUtil φ a) :
    M.HasMCIS := by
  classical
  have hwfI := efHardBuild_wellFormed hwf
  let I := (efHardBuild M).toGraphicalInstance
  obtain ⟨φ, hutil8⟩ := h
  let n := M.numVerts
  let k := M.classes.length
  have hpick_ex : ∀ i : Fin k,
      ∃ v : Fin n, v.val ∈ M.classes[i.val] ∧
        ∃ e : I.graph.edgeSet, e.1 = s(⟨n + i.val, by dsimp [efHardBuild]; omega⟩,
          ⟨v.val, by dsimp [efHardBuild]; omega⟩) ∧
          φ e = ⟨n + i.val, by dsimp [efHardBuild]; omega⟩ := by
    intro i
    let wi : Fin (efHardBuild M).numAgents := ⟨n + i.val, by dsimp [efHardBuild]; omega⟩
    have hpos : 0 < I.agentUtil φ wi := lt_of_lt_of_le (by decide : 0 < 8) (hutil8 wi)
    have hex_e : ∃ e ∈ I.bundle φ wi, 0 < I.val wi e.1 := by
      by_contra hnone
      push Not at hnone
      have h0 : I.agentUtil φ wi = 0 := by
        rw [I.agentUtil_eq, I.bundleUtil_eq_sum]
        exact Finset.sum_eq_zero fun e he => Nat.le_zero.1 (hnone e he)
      omega
    obtain ⟨e, he_b, he_pos⟩ := hex_e
    have hwi_mem : wi ∈ e.1 := I.mem_of_val_pos he_pos
    rcases e with ⟨p, hp⟩
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b, I.graph.Adj a b ∧ p = s(a, b) := by
      refine Sym2.ind (fun a b hab => ⟨a, b, hab, rfl⟩) p hp
    obtain ⟨_, ed, hed, hsym⟩ := ((efHardBuild M).toSimpleGraph_adj_iff a b).1 hab
    rcases (efHardBuild_mem_edges_iff M ed).1 hed with ⟨q, hq, rfl⟩ | ⟨j, hj, v, hv, rfl⟩
    · exfalso
      have hqv := hwf.edges_valid q hq
      have hwi_in : wi.val ∈ s(a, b).map Fin.val := Sym2.mem_map.2 ⟨wi, hwi_mem, rfl⟩
      have hmap : s(a, b).map Fin.val = s(q.1, q.2) := hsym.symm
      rw [hmap, Sym2.mem_iff] at hwi_in; dsimp [wi] at hwi_in; omega
    · have hv_lt : v < n := hwf.classes_valid _ (List.getElem_mem hj) v hv
      have hwi_in : wi.val ∈ s(a, b).map Fin.val := Sym2.mem_map.2 ⟨wi, hwi_mem, rfl⟩
      have hmap : s(a, b).map Fin.val = s(n + j, v) := hsym.symm
      rw [hmap, Sym2.mem_iff] at hwi_in
      have hij : j = i.val := by dsimp [wi] at hwi_in; omega
      subst hij
      have hpair : s(a, b) = s(wi, ⟨v, by dsimp [efHardBuild]; omega⟩) :=
        sym2_fin_eq_of_map hsym
      exact ⟨⟨v, hv_lt⟩, hv, ⟨s(a, b), hp⟩, hpair, I.mem_bundle.1 he_b⟩
  choose pick hpick hsel_e hsel_eq hsel_φ using hpick_ex
  have hpick_all_G : ∀ i : Fin k, ∀ u : Fin n, M.toSimpleGraph.Adj (pick i) u →
      ∃ e : I.graph.edgeSet,
        e.1 = s(⟨(pick i).val, by dsimp [efHardBuild]; omega⟩,
          ⟨u.val, by dsimp [efHardBuild]; omega⟩) ∧
        φ e = ⟨(pick i).val, by dsimp [efHardBuild]; omega⟩ := by
    intro i u hadj
    let si : Fin (efHardBuild M).numAgents := ⟨(pick i).val, by dsimp [efHardBuild]; omega⟩
    let wi : Fin (efHardBuild M).numAgents := ⟨n + i.val, by dsimp [efHardBuild]; omega⟩
    let P := (I.bundle φ si).filter fun e => 0 < I.val si e.1
    have hP_G : ∀ e ∈ P, ∃ w : Fin n, M.toSimpleGraph.Adj (pick i) w ∧
        e.1 = s(si, ⟨w.val, by dsimp [efHardBuild]; omega⟩) ∧ I.val si e.1 = 1 := by
      intro e he
      have ⟨he_b, he_pos⟩ := Finset.mem_filter.1 he
      have hsi_mem : si ∈ e.1 := I.mem_of_val_pos he_pos
      rcases e with ⟨p, hp⟩
      obtain ⟨a, b, hab, rfl⟩ : ∃ a b, I.graph.Adj a b ∧ p = s(a, b) := by
        refine Sym2.ind (fun a b hab => ⟨a, b, hab, rfl⟩) p hp
      obtain ⟨_, ed, hed, hsym⟩ := ((efHardBuild M).toSimpleGraph_adj_iff a b).1 hab
      rcases (efHardBuild_mem_edges_iff M ed).1 hed with ⟨q, hq, rfl⟩ | ⟨j, hj, v, hv, rfl⟩
      · have hqv := hwf.edges_valid q hq
        have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hed
        have hpair : s(a, b) = s(⟨q.1, (hwfI.1 _ hed).1⟩, ⟨q.2, (hwfI.1 _ hed).2.1⟩) :=
          sym2_fin_eq_of_map hsym
        have hsi_in : si ∈ s(⟨q.1, (hwfI.1 _ hed).1⟩, ⟨q.2, (hwfI.1 _ hed).2.1⟩) :=
          hpair ▸ hsi_mem
        rcases Sym2.mem_iff.1 hsi_in with h1 | h2
        · have h1v : (pick i).val = q.1 :=
            congrArg (Fin.val (n := (efHardBuild M).numAgents)) h1
          have hadj_q : M.toSimpleGraph.Adj (pick i) ⟨q.2, hqv.2.1⟩ :=
            (M.toSimpleGraph_adj_iff _ _).2 ⟨fun h => hqv.2.2 (h1v.symm.trans (congrArg Fin.val h)),
              q, hq, by rw [h1v]⟩
          have hval1 : I.val si s(a, b) = 1 := by rw [hpair, h1]; exact hve.2.1
          exact ⟨⟨q.2, hqv.2.1⟩, hadj_q, hpair.trans (by rw [← h1]), hval1⟩
        · have h2v : (pick i).val = q.2 :=
            congrArg (Fin.val (n := (efHardBuild M).numAgents)) h2
          have hadj_q : M.toSimpleGraph.Adj (pick i) ⟨q.1, hqv.1⟩ :=
            (M.toSimpleGraph_adj_iff _ _).2 ⟨fun h => hqv.2.2 ((congrArg Fin.val h).symm.trans h2v),
              q, hq, by rw [h2v, Sym2.eq_swap]⟩
          have hval1 : I.val si s(a, b) = 1 := by rw [hpair, h2]; exact hve.2.2
          exact ⟨⟨q.1, hqv.1⟩, hadj_q, hpair.trans (by rw [← h2, Sym2.eq_swap]), hval1⟩
      · exfalso
        have hsi_in : si.val ∈ s(a, b).map Fin.val := Sym2.mem_map.2 ⟨si, hsi_mem, rfl⟩
        have hmap : s(a, b).map Fin.val = s(n + j, v) := hsym.symm
        rw [hmap, Sym2.mem_iff] at hsi_in
        have hv_eq : (pick i).val = v := by
          rcases hsi_in with h1 | h2
          · have := (pick i).isLt; dsimp [si] at h1; omega
          · exact h2
        obtain ⟨j₀, _, hj₀_uniq⟩ := exists_unique_class_of_wellFormed hwf (pick i).isLt
        have hj_eq : (⟨j, hj⟩ : Fin k) = i :=
          (hj₀_uniq ⟨j, hj⟩ (hv_eq ▸ hv)).trans (hj₀_uniq i (hpick i)).symm
        have hjv : j = i.val := congrArg Fin.val hj_eq
        subst hjv
        have hpair : s(a, b) = s(wi, si) := sym2_fin_eq_of_map (by rw [hv_eq]; exact hsym)
        have he_eq : (⟨s(a, b), hp⟩ : I.graph.edgeSet) = hsel_e i :=
          Subtype.ext (hpair.trans (hsel_eq i).symm)
        have hφ1 : φ (hsel_e i) = si := he_eq ▸ (I.mem_bundle.1 he_b)
        have hφ2 : φ (hsel_e i) = wi := hsel_φ i
        have hne_ws : si ≠ wi := fun h => by
          have h1 : si.val = wi.val := congrArg Fin.val h
          have := (pick i).isLt; dsimp only [si, wi] at h1; omega
        exact hne_ws (hφ1.symm.trans hφ2)
    choose wOf hw_adj hw_eq hw_val using hP_G
    have hsum_P : I.agentUtil φ si = P.card := by
      rw [I.agentUtil_eq, I.bundleUtil_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not (I.bundle φ si) (fun e => 0 < I.val si e.1)]
      have h0 : ∑ e ∈ (I.bundle φ si).filter (fun e => ¬0 < I.val si e.1), I.val si e.1 = 0 :=
        Finset.sum_eq_zero fun e he => Nat.le_zero.1 (not_lt.1 (Finset.mem_filter.1 he).2)
      rw [h0, add_zero]
      calc ∑ e ∈ P, I.val si e.1 = ∑ _ ∈ P, 1 :=
            Finset.sum_congr rfl fun e he => hw_val e he
        _ = P.card := by simp
    have hP_ge8 : 8 ≤ P.card := by have := hutil8 si; rw [hsum_P] at this; omega
    let nbrs := Finset.univ.filter (M.toSimpleGraph.Adj (pick i))
    have hnbrs_card : nbrs.card = 8 := (M.isRegular_iff 8).1 hreg (pick i)
    let img := P.attach.image fun e => wOf e.1 e.2
    have himg_sub : img ⊆ nbrs := by
      intro w hw
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw_adj e.1 e.2⟩
    have himg_card : img.card = P.card := by
      rw [← Finset.card_attach (s := P)]
      refine Finset.card_image_of_injective _ fun e₁ e₂ hEq => ?_
      apply Subtype.ext; apply Subtype.ext
      rw [hw_eq e₁.1 e₁.2, hw_eq e₂.1 e₂.2, hEq]
    have himg_eq : img = nbrs := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hu_img : u ∈ img := himg_eq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
    obtain ⟨⟨e, heP⟩, _, hu_eq⟩ := Finset.mem_image.1 hu_img
    exact ⟨e, by rw [hw_eq e heP, hu_eq], I.mem_bundle.1 (Finset.mem_filter.1 heP).1⟩
  rw [M.hasMCIS_iff]
  refine ⟨pick, hpick, fun i j hij hadj => ?_⟩
  obtain ⟨e₁, he₁_eq, he₁_φ⟩ := hpick_all_G i (pick j) hadj
  obtain ⟨e₂, he₂_eq, he₂_φ⟩ := hpick_all_G j (pick i) hadj.symm
  have he_eq : e₁ = e₂ := Subtype.ext (he₁_eq.trans (Sym2.eq_swap.trans he₂_eq.symm))
  have hval_eq : (pick i).val = (pick j).val :=
    congrArg (Fin.val (n := (efHardBuild M).numAgents))
      (he₁_φ.symm.trans ((congrArg φ he_eq).trans he₂_φ))
  have hdisj := List.pairwise_iff_getElem.1 hwf.classes_disjoint
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hdisj i.val j.val i.isLt j.isLt hlt (pick i).val (hpick i) (hval_eq ▸ hpick j)
  · exact hdisj j.val i.val j.isLt i.isLt hgt (pick i).val (hval_eq ▸ hpick j) (hpick i)

private theorem efHardBuild_maxVal_ge8 {M : MCISInstance} (hwf : M.WellFormed)
    (a : Fin (efHardBuild M).numAgents) : 8 ≤ (efHardBuild M).toGraphicalInstance.maxVal a := by
  have hwfI := efHardBuild_wellFormed hwf
  by_cases ha : a.val < M.numVerts
  · obtain ⟨i, hi_mem, _⟩ := exists_unique_class_of_wellFormed hwf ha
    have hwe : (⟨M.numVerts + i.val, a.val, 8, 8⟩ : WeightedEdge) ∈ (efHardBuild M).edges :=
      (efHardBuild_mem_edges_iff M _).2 (Or.inr ⟨i.val, i.isLt, a.val, hi_mem, rfl⟩)
    have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hwe
    calc 8 = (efHardBuild M).toGraphicalInstance.val a
            s(⟨M.numVerts + i.val, (hwfI.1 _ hwe).1⟩, a) := hve.2.2.symm
      _ ≤ _ := (efHardBuild M).toGraphicalInstance.val_le_maxVal a ⟨_, hve.1⟩
  · have hi_lt : a.val - M.numVerts < M.classes.length := by
      have := a.isLt; dsimp [efHardBuild] at this; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hwf.classes_nonempty _ (List.getElem_mem hi_lt))
    have hwe : (⟨M.numVerts + (a.val - M.numVerts), v, 8, 8⟩ : WeightedEdge) ∈
        (efHardBuild M).edges :=
      (efHardBuild_mem_edges_iff M _).2 (Or.inr ⟨a.val - M.numVerts, hi_lt, v, hv, rfl⟩)
    have hve := (efHardBuild M).toGraphicalInstance_val_edge hwfI hwe
    let u : Fin (efHardBuild M).numAgents := ⟨M.numVerts + (a.val - M.numVerts), (hwfI.1 _ hwe).1⟩
    let w : Fin (efHardBuild M).numAgents := ⟨v, (hwfI.1 _ hwe).2.1⟩
    have ha_eq : u = a := Fin.ext (by dsimp [u]; omega)
    have hval8 : (efHardBuild M).toGraphicalInstance.val u s(u, w) = 8 := hve.2.1
    have hle := (efHardBuild M).toGraphicalInstance.val_le_maxVal u ⟨s(u, w), hve.1⟩
    rw [hval8, ha_eq] at hle
    exact hle

theorem efHardReduce_mem_iff (M : MCISInstance) :
    M ∈ RegularMCIS 8 ↔ efHardReduce M ∈ SymmetricTernaryEFGraphical 8 := by
  unfold efHardReduce
  by_cases hv : mcisValid8Bool M = true
  · rw [ite_eq_left hv]
    obtain ⟨hwf, hreg⟩ := (mcisValid8Bool_eq_true_iff M).1 hv
    rw [mem_RegularMCIS_iff, mem_SymmetricTernaryEFGraphical_iff]
    have ⟨hsym, htern⟩ := efHardBuild_symm_ternary hwf
    simp only [hwf, hreg, efHardBuild_wellFormed hwf, hsym, htern, true_and]
    constructor
    · intro hmcis
      obtain ⟨φ, hEF, _⟩ := efHardBuild_forward hwf hreg hmcis
      exact ⟨φ, hEF⟩
    · rintro ⟨φ, hEF⟩
      exact efHardBuild_reverse hwf hreg
        ⟨φ, fun a => (efHardBuild_maxVal_ge8 hwf a).trans
          ((efHardBuild M).toGraphicalInstance.maxVal_le_agentUtil_of_isEF hEF a)⟩
  · rw [ite_eq_right hv]
    have hnot : M ∉ RegularMCIS 8 := fun h => by
      rw [mem_RegularMCIS_iff] at h
      exact hv ((mcisValid8Bool_eq_true_iff M).2 ⟨h.1, h.2.1⟩)
    exact ⟨fun h => absurd h hnot, fun h => absurd h efNo8_not_mem_ef⟩

private theorem computableInPolyTime_efHardBuild :
    ComputableInPolyTime efHardBuild encMCISInstance encGraphicalInstance := by
  unfold efHardBuild
  have hn_u : ComputableInPolyTime (fun M : MCISInstance => M.numVerts)
      encMCISInstance encUnary := encMCISInstance_numVerts_polyTime id'
  have hedges : ComputableInPolyTime (fun M : MCISInstance => M.edges)
      encMCISInstance (encList (encPair encNat encNat)) := encMCISInstance_edges_polyTime id'
  have hcls : ComputableInPolyTime (fun M : MCISInstance => M.classes)
      encMCISInstance (encList (encList encNat)) := encMCISInstance_classes_polyTime id'
  have hk_u : ComputableInPolyTime (fun M : MCISInstance => M.classes.length)
      encMCISInstance encUnary := (length_list (encList encNat)).comp' hcls
  have hnum := unary_add' hn_u hk_u
  have hG : ComputableInPolyTime
      (fun M : MCISInstance => M.edges.map fun e => (⟨e.1, e.2, 1, 1⟩ : WeightedEdge))
      encMCISInstance (encList encWeightedEdge) := by
    refine mapWithInput hedges ?_
    exact encWeightedEdge_mk_polyTime
      ((fst encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat)))
      ((snd encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat)))
      (const 1) (const 1)
  have hS : ComputableInPolyTime
      (fun M : MCISInstance =>
        (List.range M.classes.length).flatMap fun i =>
          (M.classes.getD i []).map fun v => (⟨M.numVerts + i, v, 8, 8⟩ : WeightedEdge))
      encMCISInstance (encList encWeightedEdge) := by
    refine flatMapWithInput (unary_range' hk_u) ?_
    have hget := listGetDWithInput (encA := encList encNat)
      (hcls.comp' (fst encMCISInstance encUnary)) (snd encMCISInstance encUnary) []
    refine mapWithInput hget ?_
    have hwi := unary_to_binary.comp' (unary_add'
      (hn_u.comp' ((fst encMCISInstance encUnary).comp'
        (fst (encPair encMCISInstance encUnary) encNat)))
      ((snd encMCISInstance encUnary).comp' (fst (encPair encMCISInstance encUnary) encNat)))
    exact encWeightedEdge_mk_polyTime hwi (snd (encPair encMCISInstance encUnary) encNat)
      (const 8) (const 8)
  exact encGraphicalInstance_mk_polyTime hnum (listAppend' hG hS)

theorem computableInPolyTime_efHardReduce :
    ComputableInPolyTime efHardReduce encMCISInstance encGraphicalInstance :=
  computableInPolyTime_mcisValid8Bool.ite computableInPolyTime_efHardBuild (const efNo8)

/-- **Theorem 6 (`thm:EFHard`, `main.tex:250-253`):** Deciding whether an EF allocation exists is
NP-hard even for symmetric `{0, 1, 8}`-graphical valuations. -/
theorem symmetricTernaryEFGraphical_npHard :
    NPHard encGraphicalInstance (SymmetricTernaryEFGraphical 8) :=
  regularMCIS8_npHard.trans
    ⟨efHardReduce, computableInPolyTime_efHardReduce, efHardReduce_mem_iff⟩

/-- Existential form of **Theorem 6 (`thm:EFHard`)**: there exists `d > 1` such that deciding EF
existence on symmetric `{0, 1, d}`-graphical valuations is NP-hard. -/
theorem exists_symmetricTernaryEFGraphical_npHard :
    ∃ d : ℕ, 1 < d ∧ NPHard encGraphicalInstance (SymmetricTernaryEFGraphical d) :=
  ⟨8, by decide, symmetricTernaryEFGraphical_npHard⟩

/-- Polynomial-time reduction from `RegularMCIS 8` to `EFXEgalAtLeast` (**Theorem 13**). -/
def efxEgalAtLeastReduce (M : MCISInstance) : EncodedGraphicalInstance × ℕ :=
  if mcisValid8Bool M then
    if decide (M.numVerts = 0) then (⟨1, []⟩, 0) else (efHardBuild M, 8)
  else (efNo8, 8)

theorem efxEgalAtLeastReduce_mem_iff (M : MCISInstance) :
    M ∈ RegularMCIS 8 ↔ efxEgalAtLeastReduce M ∈ EFXEgalAtLeast := by
  unfold efxEgalAtLeastReduce
  by_cases hv : mcisValid8Bool M = true
  · rw [ite_eq_left hv]
    obtain ⟨hwf, hreg⟩ := (mcisValid8Bool_eq_true_iff M).1 hv
    by_cases hn0 : M.numVerts = 0
    · simp only [hn0, decide_true, ↓reduceIte]
      have hnil : M.classes = [] := by
        cases hcls : M.classes with
        | nil => rfl
        | cons c cs =>
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c
            (hwf.classes_nonempty c (by simp [hcls]))
          have := hwf.classes_valid c (by simp [hcls]) v hv; omega
      have hM : M ∈ RegularMCIS 8 := by
        rw [mem_RegularMCIS_iff]
        refine ⟨hwf, hreg, (M.hasMCIS_iff).2 ?_⟩
        refine ⟨fun i => (by rw [hnil] at i; exact i.elim0),
          fun i => (by rw [hnil] at i; exact i.elim0),
          fun i => (by rw [hnil] at i; exact i.elim0)⟩
      have hR : ((⟨1, []⟩ : EncodedGraphicalInstance), 0) ∈ EFXEgalAtLeast := by
        rw [mem_EFXEgalAtLeast_iff]
        refine ⟨⟨by simp, by simp⟩, fun _ => ⟨0, by decide⟩, ?_, Nat.zero_le _⟩
        rw [GraphicalInstance.isEFX_iff]
        intro i j e he
        exfalso
        obtain ⟨p, hp⟩ := e
        refine Sym2.ind (fun a b hab => ?_) p hp
        obtain ⟨_, ed, hed, _⟩ :=
          ((⟨1, []⟩ : EncodedGraphicalInstance).toSimpleGraph_adj_iff a b).1 hab
        simp at hed
      exact ⟨fun _ => hR, fun _ => hM⟩
    · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (efHardBuild M).numAgents := by dsimp [efHardBuild]; omega
      have : Nonempty (Fin (efHardBuild M).numAgents) := ⟨⟨0, hpos⟩⟩
      rw [mem_RegularMCIS_iff, mem_EFXEgalAtLeast_iff]
      simp only [hwf, hreg, efHardBuild_wellFormed hwf, true_and]
      constructor
      · intro hmcis
        obtain ⟨φ, hEF, hutil8⟩ := efHardBuild_forward hwf hreg hmcis
        exact ⟨φ, hEF.isEFX,
          ((efHardBuild M).toGraphicalInstance.le_egalitarianWelfare_iff).2 hutil8⟩
      · rintro ⟨φ, _, hegal8⟩
        exact efHardBuild_reverse hwf hreg
          ⟨φ, ((efHardBuild M).toGraphicalInstance.le_egalitarianWelfare_iff).1 hegal8⟩
  · rw [ite_eq_right hv]
    have hnot : M ∉ RegularMCIS 8 := fun h => by
      rw [mem_RegularMCIS_iff] at h
      exact hv ((mcisValid8Bool_eq_true_iff M).2 ⟨h.1, h.2.1⟩)
    exact ⟨fun h => absurd h hnot, fun h => absurd h efNo8_not_mem_egal⟩

theorem computableInPolyTime_efxEgalAtLeastReduce :
    ComputableInPolyTime efxEgalAtLeastReduce encMCISInstance
      (encPair encGraphicalInstance encNat) := by
  unfold efxEgalAtLeastReduce
  have hn0 := (encMCISInstance_numVerts_polyTime id').decide_eq' (const 0)
  exact computableInPolyTime_mcisValid8Bool.ite
    (hn0.ite (const ((⟨1, []⟩ : EncodedGraphicalInstance), 0))
      (computableInPolyTime_efHardBuild.prod (const 8)))
    (const (efNo8, 8))

/-- **Theorem 13 (`thm:egalhard`, `main.tex:478-480`):** Deciding the existence of an EFX
allocation with egalitarian welfare at least `d` (`EM/EFX`) is NP-hard. -/
theorem efxEgalAtLeast_npHard :
    NPHard (encPair encGraphicalInstance encNat) EFXEgalAtLeast :=
  regularMCIS8_npHard.trans
    ⟨efxEgalAtLeastReduce, computableInPolyTime_efxEgalAtLeastReduce,
      efxEgalAtLeastReduce_mem_iff⟩

end Papers.arxiv_2410_14272
