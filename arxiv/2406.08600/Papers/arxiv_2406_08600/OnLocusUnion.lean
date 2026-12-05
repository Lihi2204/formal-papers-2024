module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08600.Operators

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import PaperLib.Computability.Complexity.UnionTheorem
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List

/-!
# Simultaneous Diagonal Union Theorem for Partial On-Locus Classes

Direct McCreight–Meyer simultaneous diagonalization showing that Theorem A
(`\label{thm:uniontheorem}`, lines 487--495) of Matthew Fox and Chaitanya Karamchedu,
*A Refinement of the McCreight-Meyer Union Theorem* (`arXiv:2406.08600`), also holds for the
partial on-locus-only classes `sigmaBlumClassOnLocus`, `piBlumClassOnLocus`, and
`witnessBlumClassOnLocus` (even for any pre-acceptable collection `F`, including `exp`), and that
for any acceptable collection `F` a single total computable non-decreasing bound `t : ℕ → ℕ`
satisfies both formulations of Theorem A simultaneously.

## Main results

- `Papers.arxiv_2406_08600.main_union_theorem_onLocus`: Theorem A for `blumLangClass`,
  `sigmaBlumClassOnLocus`, `piBlumClassOnLocus`, and `witnessBlumClassOnLocus` over any
  pre-acceptable collection `F`.
- `Papers.arxiv_2406_08600.main_union_theorem_combined`: for any acceptable collection `F` and
  finite collection of Blum measures, a single total computable non-decreasing `t : ℕ → ℕ`
  simultaneously yields the union identities for both the total/off-locus classes of
  `main_union_theorem` and the partial on-locus-only classes of `main_union_theorem_onLocus`.

## References

* Matthew Fox and Chaitanya Karamchedu, *A Refinement of the McCreight-Meyer Union Theorem*,
  Archive for Mathematical Logic (2026), `arXiv:2406.08600`,
  DOI `10.1007/s00153-026-01036-0`.
-/

public section

namespace Papers.arxiv_2406_08600

open Filter PaperLib PaperLib.Computability

section Helpers

private def listAnyBool {β : Type*} (l : List β) (p : β → Bool) : Bool :=
  l.foldr (fun b acc ↦ p b || acc) false

private lemma listAnyBool_eq_false_iff {β : Type*} {l : List β} {p : β → Bool} :
    listAnyBool l p = false ↔ ∀ b ∈ l, p b = false := by
  induction l with
  | nil => simp [listAnyBool]
  | cons a as ih =>
    simp only [listAnyBool, List.foldr_cons, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

private lemma computable_listAnyBool {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun b ↦ listAnyBool (f b) (p b) := by
  have hor : Primrec fun l : List Bool ↦ l.foldr (· || ·) false :=
    Primrec.list_foldr Primrec.id (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (hor.to_comp.comp (Computable.list_map hf hp)).of_eq fun b ↦ ?_
  dsimp only [listAnyBool]
  induction f b with
  | nil => rfl
  | cons x xs ih => simp [ih]

private noncomputable def wordsEqLen (α : Type*) [Fintype α] : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (Finset.univ : Finset α).toList.flatMap fun a ↦ (wordsEqLen α n).map (a :: ·)

private lemma mem_wordsEqLen_iff {α : Type*} [Fintype α] {n : ℕ} {w : List α} :
    w ∈ wordsEqLen α n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsEqLen, List.length_eq_zero_iff]
  | succ n ih =>
    rcases w with _ | ⟨a, ws⟩
    · simp [wordsEqLen]
    · simp [wordsEqLen, Finset.mem_univ, ih]

private lemma primrec_wordsEqLen {α : Type*} [Fintype α] [Primcodable α] :
    Primrec (wordsEqLen α) := by
  let step : List (List α) → List (List α) := fun ws ↦
    (Finset.univ : Finset α).toList.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) []
  have hmap : Primrec₂ fun (ws : List (List α)) (a : α) ↦ ws.map (a :: ·) :=
    Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec step :=
    Primrec.list_foldr (Primrec.const (Finset.univ : Finset α).toList) (Primrec.const [])
      (Primrec.list_append.comp
        (hmap.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
    (hstep.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    have hflat : ∀ (l : List α) (ws : List (List α)),
        l.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) [] = l.flatMap fun a ↦ ws.map (a :: ·) := by
      intro l ws
      induction l with
      | nil => rfl
      | cons a as iha => simp [List.flatMap_cons, iha]
    exact hflat (Finset.univ : Finset α).toList (wordsEqLen α n)

private noncomputable def wordsUpToLen (α : Type*) [Fintype α] (n : ℕ) : List (List α) :=
  (List.range (n + 1)).foldr (fun k acc ↦ wordsEqLen α k ++ acc) []

private lemma mem_foldr_wordsEqLen_iff {α : Type*} [Fintype α] {l : List ℕ} {x : List α} :
    x ∈ l.foldr (fun k acc ↦ wordsEqLen α k ++ acc) [] ↔ x.length ∈ l := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldr_cons, List.mem_append, mem_wordsEqLen_iff, ih, List.mem_cons]

private lemma mem_wordsUpToLen_iff {α : Type*} [Fintype α] {n : ℕ} {x : List α} :
    x ∈ wordsUpToLen α n ↔ x.length ≤ n := by
  rw [wordsUpToLen, mem_foldr_wordsEqLen_iff, List.mem_range, Nat.lt_succ_iff]

private lemma primrec_wordsUpToLen {α : Type*} [Fintype α] [Primcodable α] :
    Primrec (wordsUpToLen α) :=
  Primrec.list_foldr (Primrec.list_range.comp Primrec.succ) (Primrec.const [])
    (Primrec.list_append.comp
      (primrec_wordsEqLen.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private noncomputable def inputsAt {α : Type*} [Fintype α] [Primcodable α]
    (P : WordPairing α) (n : ℕ) : List (List α) :=
  (wordsUpToLen α n).filter fun x ↦ decide ((P.encodeSingle x).length = n)

private lemma mem_inputsAt_iff {α : Type*} [Fintype α] [Primcodable α]
    (P : WordPairing α) {n : ℕ} {x : List α} :
    x ∈ inputsAt P n ↔ (P.encodeSingle x).length = n := by
  simp only [inputsAt, List.mem_filter, mem_wordsUpToLen_iff, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ P.length_le_encodeSingle x, h⟩⟩

private lemma computable_inputsAt {α : Type*} [Fintype α] [Primcodable α]
    (P : WordPairing α) : Computable (inputsAt P) := by
  have hstep : Computable₂ fun (n : ℕ) (x : List α) ↦
      cond (decide ((P.encodeSingle x).length = n)) [x] [] :=
    (Computable.cond
      (Primrec.eq.decide.to_comp.comp
        (Primrec.list_length.to_comp.comp (P.computable_encodeSingle.comp Computable.snd))
        Computable.fst)
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const []))
      (Computable.const [])).to₂
  refine (Computable.list_flatMap primrec_wordsUpToLen.to_comp hstep).of_eq fun n ↦ ?_
  dsimp only [inputsAt]
  induction wordsUpToLen α n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_cons, ih]
    cases decide ((P.encodeSingle x).length = n) <;> simp

private noncomputable def allWitnessTuples (α : Type*) [Fintype α] (ls : List ℕ) :
    List (List (List α)) :=
  ls.foldr
    (fun m acc ↦ (wordsEqLen α m).foldr (fun w acc₂ ↦ acc.map (w :: ·) ++ acc₂) [])
    [[]]

private lemma mem_prependWords_iff {β : Type*} {ws : List β} {accList : List (List β)}
    {ys : List β} :
    ys ∈ ws.foldr (fun w acc₂ ↦ accList.map (w :: ·) ++ acc₂) [] ↔
      ∃ w ∈ ws, ∃ rest ∈ accList, w :: rest = ys := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldr_cons, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨rest, hrest, rfl⟩ | ⟨w, hw, rest, hrest, rfl⟩)
      · exact ⟨u, Or.inl rfl, rest, hrest, rfl⟩
      · exact ⟨w, Or.inr hw, rest, hrest, rfl⟩
    · rintro ⟨w, rfl | hw, rest, hrest, rfl⟩
      · exact Or.inl ⟨rest, hrest, rfl⟩
      · exact Or.inr ⟨w, hw, rest, hrest, rfl⟩

private lemma mem_allWitnessTuples_iff {α : Type*} [Fintype α] {ls : List ℕ}
    {ys : List (List α)} :
    ys ∈ allWitnessTuples α ls ↔ ys.map List.length = ls := by
  induction ls generalizing ys with
  | nil => simp [allWitnessTuples]
  | cons m ms ih =>
    simp only [allWitnessTuples, List.foldr_cons]
    rw [mem_prependWords_iff]
    constructor
    · rintro ⟨w, hw, rest, hrest, rfl⟩
      simp [mem_wordsEqLen_iff.mp hw, ih.mp hrest]
    · intro hmap
      rcases ys with _ | ⟨w, rest⟩
      · simp at hmap
      · simp only [List.map_cons, List.cons.injEq] at hmap
        exact ⟨w, mem_wordsEqLen_iff.mpr hmap.1, rest, ih.mpr hmap.2, rfl⟩

private lemma primrec_allWitnessTuples {α : Type*} [Fintype α] [Primcodable α] :
    Primrec (allWitnessTuples α) := by
  have hconsMap : Primrec₂ fun (acc : List (List (List α))) (w : List α) ↦ acc.map (w :: ·) :=
    Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hinner : Primrec₂ fun (m : ℕ) (acc : List (List (List α))) ↦
      (wordsEqLen α m).foldr (fun w acc₂ ↦ acc.map (w :: ·) ++ acc₂) [] :=
    (Primrec.list_foldr (primrec_wordsEqLen.comp Primrec.fst) (Primrec.const [])
      (Primrec.list_append.comp
        (hconsMap.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]])
    (hinner.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private def encodeNonemptyListOpt {α : Type*} [Primcodable α]
    (P : WordPairing α) (ys : List (List α)) : Option (List α) :=
  ys.foldr (fun w acc ↦ match acc with | none => some w | some u => some (P.pair w u)) none

private def encodeTupleList {α : Type*} [Primcodable α]
    (P : WordPairing α) (x : List α) (ys : List (List α)) : List α :=
  match encodeNonemptyListOpt P ys with
  | none => P.encodeSingle x
  | some u => P.pair x u

private lemma encodeNonemptyListOpt_ofFn {α : Type*} [Primcodable α] (P : WordPairing α) :
    ∀ {m : ℕ} (v : Fin (m + 1) → List α),
      encodeNonemptyListOpt P (List.ofFn v) = some (P.encodeNonemptyTuple v)
  | 0, v => by simp [encodeNonemptyListOpt]
  | m + 1, v => by
    rw [List.ofFn_succ]
    change (match encodeNonemptyListOpt P (List.ofFn fun i : Fin (m + 1) ↦ v i.succ) with
        | none => some (v 0)
        | some u => some (P.pair (v 0) u)) =
      some (P.encodeNonemptyTuple v)
    rw [encodeNonemptyListOpt_ofFn P (fun i : Fin (m + 1) ↦ v i.succ),
      WordPairing.encodeNonemptyTuple_succ]

private lemma encodeTupleList_ofFn {α : Type*} [Primcodable α] (P : WordPairing α) :
    ∀ {k : ℕ} (x : List α) (y : Fin k → List α),
      encodeTupleList P x (List.ofFn y) = P.encodeTuple x y
  | 0, x, y => by simp [encodeTupleList, encodeNonemptyListOpt, WordPairing.encodeTuple_zero]
  | m + 1, x, y => by
    rw [WordPairing.encodeTuple_succ, encodeTupleList, encodeNonemptyListOpt_ofFn]

private lemma computable₂_encodeTupleList {α : Type*} [Primcodable α] (P : WordPairing α) :
    Computable₂ (encodeTupleList P) := by
  have hstep : Computable₂ fun (_ : List (List α)) (p : Option (List α) × List α) ↦
      match p.1 with | none => some p.2 | some u => some (P.pair p.2 u) :=
    Computable.of_eq
      (Computable.option_casesOn (Computable.fst.comp Computable.snd)
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.option_some.comp
          (P.computable_pair.comp
            (Computable.snd.comp (Computable.snd.comp Computable.fst))
            Computable.snd)).to₂).to₂
      fun ⟨_, o, _⟩ ↦ by cases o <;> rfl
  have hopt : Computable (encodeNonemptyListOpt P) :=
    (Computable.list_foldl Primrec.list_reverse.to_comp (Computable.const none) hstep).of_eq
      fun ys ↦ by rw [← List.foldr_reverse, List.reverse_reverse]; rfl
  refine Computable.of_eq
    (Computable.option_casesOn (hopt.comp Computable.snd)
      (P.computable_encodeSingle.comp Computable.fst)
      (P.computable_pair.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂
    fun ⟨x, ys⟩ ↦ ?_
  dsimp only [encodeTupleList]
  cases encodeNonemptyListOpt P ys <;> rfl

private lemma exists_single_onLocus_union_bound {α : Type*} [Finite α] [Primcodable α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    {F : ℕ → ℕ → ℕ} (hF : IsPreAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      (∀ e : ℕ, (∀ᶠ z : List α in cofinite, ∃ m ∈ Φ.cost e z, m ≤ t z.length) →
        ∃ g : ℕ, ∀ᶠ z : List α in cofinite, ∃ m ∈ Φ.cost e z, m ≤ F g z.length) ∧
      (∀ (k : ℕ) (j : Fin k → ℕ) (e : ℕ),
        (∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
          (∀ q : Fin k, (y q).length = F (j q) x.length) →
          ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) →
        ∃ g : ℕ, ∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
          (∀ q : Fin k, (y q).length = F (j q) x.length) →
          ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ F g (P.encodeSingle x).length) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨costLe, hcostLe_comp, hcostLe_eq⟩ :=
    ComputablePred.computable_iff.mp Φ.computablePred_cost_le
  have hcostLe_iff : ∀ (e : ℕ) (z : List α) (B : ℕ),
      costLe (e, z, B) = true ↔ ∃ m ∈ Φ.cost e z, m ≤ B := fun e z B ↦
    Iff.of_eq (congrFun hcostLe_eq (e, z, B)).symm
  let viol : ℕ → ℕ → ℕ → Bool := fun r n B ↦
    if r.bodd then
      let e := r.div2.unpair.1
      let js : List ℕ := (Encodable.decode (α := List ℕ) r.div2.unpair.2).getD []
      listAnyBool (inputsAt P n) fun x ↦
        listAnyBool (allWitnessTuples α (js.map fun q ↦ F q x.length)) fun ys ↦
          !costLe (e, encodeTupleList P x ys, B)
    else
      let e := r.div2
      listAnyBool (wordsEqLen α n) fun z ↦ !costLe (e, z, B)
  have hviol_comp : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2 := by
    have hr : Computable fun p : ℕ × ℕ × ℕ ↦ p.1 := Computable.fst
    have hn : Computable fun p : ℕ × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
    have hB : Computable fun p : ℕ × ℕ × ℕ ↦ p.2.2 := Computable.snd.comp Computable.snd
    have hdiv : Computable fun p : ℕ × ℕ × ℕ ↦ p.1.div2 := Primrec.nat_div2.to_comp.comp hr
    have hup := Primrec.unpair.to_comp.comp hdiv
    have he1 := Computable.fst.comp hup
    have hjs : Computable fun p : ℕ × ℕ × ℕ ↦
        (Encodable.decode (α := List ℕ) p.1.div2.unpair.2).getD [] :=
      (Primrec.option_getD.comp (Primrec.decode.comp Primrec.id)
        (Primrec.const ([] : List ℕ))).to_comp.comp (Computable.snd.comp hup)
    have hls : Computable fun q : (ℕ × ℕ × ℕ) × List α ↦
        ((Encodable.decode (α := List ℕ) q.1.1.div2.unpair.2).getD []).map
          fun j ↦ F j q.2.length :=
      Computable.list_map (hjs.comp Computable.fst)
        (hF.computable.comp Computable.snd
          (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))).to₂
    have hinner : Computable fun q : (ℕ × ℕ × ℕ) × List α ↦
        listAnyBool
          (allWitnessTuples α (((Encodable.decode (α := List ℕ) q.1.1.div2.unpair.2).getD []).map
            fun j ↦ F j q.2.length))
          fun ys ↦ !costLe (q.1.1.div2.unpair.1, encodeTupleList P q.2 ys, q.1.2.2) :=
      computable_listAnyBool (primrec_allWitnessTuples.to_comp.comp hls)
        (Primrec.not.to_comp.comp (hcostLe_comp.comp
          (Computable.pair
            (he1.comp (Computable.fst.comp Computable.fst))
            (Computable.pair
              ((computable₂_encodeTupleList P).comp
                (Computable.snd.comp Computable.fst)
                Computable.snd)
              (hB.comp (Computable.fst.comp Computable.fst)))))).to₂
    have hodd : Computable fun p : ℕ × ℕ × ℕ ↦
        listAnyBool (inputsAt P p.2.1) fun x ↦
          listAnyBool
            (allWitnessTuples α (((Encodable.decode (α := List ℕ) p.1.div2.unpair.2).getD []).map
              fun j ↦ F j x.length))
            fun ys ↦ !costLe (p.1.div2.unpair.1, encodeTupleList P x ys, p.2.2) :=
      computable_listAnyBool ((computable_inputsAt P).comp hn) hinner.to₂
    have heven : Computable fun p : ℕ × ℕ × ℕ ↦
        listAnyBool (wordsEqLen α p.2.1) fun z ↦ !costLe (p.1.div2, z, p.2.2) :=
      computable_listAnyBool (primrec_wordsEqLen.to_comp.comp hn)
        (Primrec.not.to_comp.comp (hcostLe_comp.comp
          (Computable.pair (hdiv.comp Computable.fst)
            (Computable.pair Computable.snd (hB.comp Computable.fst))))).to₂
    refine (Computable.cond (Primrec.nat_bodd.to_comp.comp hr) hodd heven).of_eq fun ⟨r, n, B⟩ ↦ ?_
    dsimp only [viol]
    cases r.bodd <;> rfl
  have hcostLe_mono : ∀ {e B₁ B₂ : ℕ} {z : List α},
      B₁ ≤ B₂ → (!costLe (e, z, B₁)) = false → (!costLe (e, z, B₂)) = false := by
    intro e B₁ B₂ z h12 hf
    simp only [Bool.not_eq_false', hcostLe_iff] at hf ⊢
    obtain ⟨m, hm, hle⟩ := hf
    exact ⟨m, hm, hle.trans h12⟩
  have hviol_mono : ∀ {r n B₁ B₂ : ℕ},
      B₁ ≤ B₂ → viol r n B₁ = false → viol r n B₂ = false := by
    intro r n B₁ B₂ h12 hv
    dsimp only [viol] at hv ⊢
    split_ifs at hv ⊢
    · rw [listAnyBool_eq_false_iff] at hv ⊢
      intro x hx
      have hx1 := listAnyBool_eq_false_iff.mp (hv x hx)
      exact listAnyBool_eq_false_iff.mpr fun ys hys ↦ hcostLe_mono h12 (hx1 ys hys)
    · rw [listAnyBool_eq_false_iff] at hv ⊢
      exact fun z hz ↦ hcostLe_mono h12 (hv z hz)
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_diag⟩ :=
    exists_computable_monotone_diagonal_union_bound hF.computable hF.eventually_le hF.monotone
      hF.exists_unbounded hviol_comp hviol_mono
  refine ⟨t, ht_comp, ht_mono, ht_dom, ?_, ?_⟩
  · intro e hcof
    have hfin : {z : List α | ¬ ∃ m ∈ Φ.cost e z, m ≤ t z.length}.Finite := hcof
    let N := hfin.toFinset.sup List.length + 1
    have hev : ∀ᶠ n in atTop, viol (2 * e) n (t n) = false := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hbodd : (2 * e).bodd = false := by simp [Nat.bodd_mul]
      have hdiv : (2 * e).div2 = e := by rw [Nat.div2_val]; omega
      simp only [viol, hbodd, Bool.false_eq_true, ↓reduceIte, hdiv, listAnyBool_eq_false_iff,
        mem_wordsEqLen_iff, Bool.not_eq_false', hcostLe_iff]
      intro z hz
      by_contra hnot
      have hmem : z ∈ {w : List α | ¬ ∃ m ∈ Φ.cost e w, m ≤ t w.length} := by simpa [hz] using hnot
      have hsup := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hmem)
      omega
    obtain ⟨g, hg⟩ := ht_diag (2 * e) hev
    refine ⟨g, (eventually_cofinite_of_eventually_atTop_length (α := α) hg).mono fun z hz ↦ ?_⟩
    have hbodd : (2 * e).bodd = false := by simp [Nat.bodd_mul]
    have hdiv : (2 * e).div2 = e := by rw [Nat.div2_val]; omega
    simp only [viol, hbodd, Bool.false_eq_true, ↓reduceIte, hdiv, listAnyBool_eq_false_iff,
      mem_wordsEqLen_iff, Bool.not_eq_false', hcostLe_iff] at hz
    exact hz z rfl
  · intro k j e hcof
    let js : List ℕ := List.ofFn j
    let r : ℕ := 2 * Nat.pair e (Encodable.encode js) + 1
    have hrbodd : r.bodd = true := by simp [r, Nat.bodd_mul]
    have hrdiv : r.div2 = Nat.pair e (Encodable.encode js) := by
      dsimp only [r]; rw [Nat.div2_val]; omega
    have hfin : {x : List α | ¬ ∀ y : Fin k → List α,
        (∀ q : Fin k, (y q).length = F (j q) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length}.Finite := hcof
    let N := hfin.toFinset.sup (fun x ↦ (P.encodeSingle x).length) + 1
    have hev : ∀ᶠ n in atTop, viol r n (t n) = false := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      simp only [viol, hrbodd, ↓reduceIte, hrdiv, Nat.unpair_pair, Encodable.encodek,
        Option.getD_some, listAnyBool_eq_false_iff, mem_inputsAt_iff, mem_allWitnessTuples_iff,
        Bool.not_eq_false', hcostLe_iff]
      intro x hx ys hys
      have hxok : ∀ y : Fin k → List α, (∀ q : Fin k, (y q).length = F (j q) x.length) →
          ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length := by
        by_contra hnot
        have hsup := Finset.le_sup (f := fun w ↦ (P.encodeSingle w).length)
          (hfin.mem_toFinset.mpr hnot)
        omega
      have hlen : ys.length = k := by
        have := congrArg List.length hys
        simpa [js] using this
      let y : Fin k → List α := fun q ↦ ys.get (q.cast hlen.symm)
      have hofFn : List.ofFn y = ys := by
        refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
        simp [y]
      have hylen : ∀ q : Fin k, (y q).length = F (j q) x.length := fun q ↦ by
        have hq := congrArg (fun l ↦ l[q.1]?) hys
        simpa [js, ← hofFn, q.isLt] using hq
      rw [← hofFn, encodeTupleList_ofFn, ← hx]
      exact hxok y hylen
    obtain ⟨g, hg⟩ := ht_diag r hev
    obtain ⟨M, hM⟩ := eventually_atTop.mp hg
    refine ⟨g, Filter.Eventually.mono (finite_setOf_length_lt (α := α) M).compl_mem_cofinite
      fun x hx y hylen ↦ ?_⟩
    have hgx := hM (P.encodeSingle x).length
      ((Nat.le_of_not_lt hx).trans (P.length_le_encodeSingle x))
    simp only [viol, hrbodd, ↓reduceIte, hrdiv, Nat.unpair_pair, Encodable.encodek,
      Option.getD_some, listAnyBool_eq_false_iff, mem_inputsAt_iff, mem_allWitnessTuples_iff,
      Bool.not_eq_false', hcostLe_iff] at hgx
    have hmap : (List.ofFn y).map List.length = js.map (fun q ↦ F q x.length) := by
      refine List.ext_getElem (by simp [js]) fun idx h1 h2 ↦ ?_
      have hlt : idx < k := by simpa using h1
      simpa [js, hlt] using hylen ⟨idx, hlt⟩
    simpa only [encodeTupleList_ofFn] using hgx x rfl (List.ofFn y) hmap

end Helpers

/-- **Theorem A (partial on-locus-only form)** (`\label{thm:uniontheorem}`, lines 487--495): for any
pre-acceptable collection `F` (including `log`, `polylog`, `poly`, `qpoly`, and `exp`) and any
finite collection `{Φ_i ∣ i ∈ [ℓ]}` of Blum measures over a finite non-unary alphabet `α`, there
exists a total computable, non-decreasing function `t : ℕ → ℕ` dominating every `F j` almost
everywhere such that for all `i : Fin ℓ`, all `k : ℕ`, and all witness criteria `ω`:
(i) `L_{Φ_i}(t) = ⋃_j L_{Φ_i}(F j)`,
(ii) `sigmaBlumClassOnLocus (Φ_i) F k t = ⋃_j sigmaBlumClassOnLocus (Φ_i) F k (F j)` (and likewise
for `piBlumClassOnLocus`),
(iii) `witnessBlumClassOnLocus (Φ_i) F ω t = ⋃_j witnessBlumClassOnLocus (Φ_i) F ω (F j)`. -/
theorem main_union_theorem_onLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {ℓ : ℕ}
    (P : WordPairing α) {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsPreAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ (i : Fin ℓ) (k : ℕ) (ω : WitnessCriterion),
        (blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j)) ∧
        (sigmaBlumClassOnLocus P (Φs i) F k t =
          ⋃ j : ℕ, sigmaBlumClassOnLocus P (Φs i) F k (F j)) ∧
        (piBlumClassOnLocus P (Φs i) F k t =
          ⋃ j : ℕ, piBlumClassOnLocus P (Φs i) F k (F j)) ∧
        (witnessBlumClassOnLocus P (Φs i) F ω t =
          ⋃ j : ℕ, witnessBlumClassOnLocus P (Φs i) F ω (F j)) := by
  obtain ⟨tBase, hBase_comp, hBase_mono, hBase_dom, -⟩ :=
    exists_computable_monotone_diagonal_union_bound hF.computable hF.eventually_le hF.monotone
      hF.exists_unbounded (viol := fun _ _ _ ↦ false) (Computable.const false) (fun _ h ↦ h)
  have hall := fun i : Fin ℓ ↦ exists_single_onLocus_union_bound P (Φs i) hF
  choose ts hts_comp hts_mono hts_dom hts_lang hts_tuple using hall
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_le⟩ :=
    exists_computable_fin_min hBase_comp hBase_mono hBase_dom hts_comp hts_mono hts_dom
  refine ⟨t, ht_comp, ht_mono, ht_dom, fun i k ω ↦ ?_⟩
  have hle_i : t ≤ᶠ[atTop] ts i := Eventually.of_forall (ht_le i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ (Φs i).langClass_mono (ht_dom j))
    intro L hL
    obtain ⟨e, he, hcost⟩ := (Φs i).mem_langClass_iff.mp ((Φs i).langClass_mono hle_i hL)
    obtain ⟨g, hg⟩ := hts_lang i e hcost
    exact Set.mem_iUnion.mpr ⟨g, (Φs i).mem_langClass_iff.mpr ⟨e, he, hg⟩⟩
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ sigmaBlumClassOnLocus_mono (ht_dom j))
    intro L hL
    obtain ⟨j, e, hpart, hon, hspec⟩ :=
      mem_altBlumClassOnLocus_iff.mp (sigmaBlumClassOnLocus_mono hle_i hL)
    obtain ⟨g, hg⟩ := hts_tuple i k j e hon
    exact Set.mem_iUnion.mpr ⟨g, mem_altBlumClassOnLocus_iff.mpr ⟨j, e, hpart, hg, hspec⟩⟩
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ piBlumClassOnLocus_mono (ht_dom j))
    intro L hL
    obtain ⟨j, e, hpart, hon, hspec⟩ :=
      mem_altBlumClassOnLocus_iff.mp (piBlumClassOnLocus_mono hle_i hL)
    obtain ⟨g, hg⟩ := hts_tuple i k j e hon
    exact Set.mem_iUnion.mpr ⟨g, mem_altBlumClassOnLocus_iff.mpr ⟨j, e, hpart, hg, hspec⟩⟩
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ witnessBlumClassOnLocus_mono (ht_dom j))
    intro L hL
    obtain ⟨jw, e, hpart, hon, hspec⟩ :=
      mem_witnessBlumClassOnLocus_iff.mp (witnessBlumClassOnLocus_mono hle_i hL)
    have hon1 : ∀ᶠ x : List α in cofinite, ∀ y : Fin 1 → List α,
        (∀ q : Fin 1, (y q).length = F jw x.length) →
        ∃ m ∈ (Φs i).cost e (P.encodeTuple x y), m ≤ ts i (P.encodeSingle x).length :=
      hon.mono fun x hx y hy ↦ by
        rw [P.encodeTuple_one]
        exact hx (y 0) (hy 0)
    obtain ⟨g, hg⟩ := hts_tuple i 1 (fun _ ↦ jw) e hon1
    refine Set.mem_iUnion.mpr ⟨g, mem_witnessBlumClassOnLocus_iff.mpr
      ⟨jw, e, hpart, hg.mono fun x hx w hw ↦ ?_, hspec⟩⟩
    simpa only [P.encodeTuple_one] using hx (fun _ ↦ w) (fun _ ↦ hw)

/-- **Theorem A (combined simultaneous bound)** (`\label{thm:uniontheorem}`, lines 487--495): for
any acceptable collection `F` and any finite collection `{Φ_i ∣ i ∈ [ℓ]}` of Blum measures over a
finite non-unary alphabet `α`, a single total computable, non-decreasing bound `t : ℕ → ℕ`
simultaneously satisfies Theorem A for both the clarified total/off-locus classes and the partial
on-locus-only classes across all `i : Fin ℓ`, `k : ℕ`, and `ω : WitnessCriterion`. -/
theorem main_union_theorem_combined {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {ℓ : ℕ}
    (P : WordPairing α) {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ (i : Fin ℓ) (k : ℕ) (ω : WitnessCriterion),
        (blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j)) ∧
        (sigmaBlumClass P (Φs i) F k t = ⋃ j : ℕ, sigmaBlumClass P (Φs i) F k (F j)) ∧
        (piBlumClass P (Φs i) F k t = ⋃ j : ℕ, piBlumClass P (Φs i) F k (F j)) ∧
        (witnessBlumClass P (Φs i) F ω t = ⋃ j : ℕ, witnessBlumClass P (Φs i) F ω (F j)) ∧
        (sigmaBlumClassOnLocus P (Φs i) F k t =
          ⋃ j : ℕ, sigmaBlumClassOnLocus P (Φs i) F k (F j)) ∧
        (piBlumClassOnLocus P (Φs i) F k t =
          ⋃ j : ℕ, piBlumClassOnLocus P (Φs i) F k (F j)) ∧
        (witnessBlumClassOnLocus P (Φs i) F ω t =
          ⋃ j : ℕ, witnessBlumClassOnLocus P (Φs i) F ω (F j)) := by
  obtain ⟨t₁, ht₁_comp, ht₁_mono, ht₁_dom, ht₁_eq⟩ := main_union_theorem P Φs hF
  obtain ⟨t₂, ht₂_comp, ht₂_mono, ht₂_dom, ht₂_eq⟩ :=
    main_union_theorem_onLocus P Φs hF.toIsPreAcceptableCollection
  let t : ℕ → ℕ := fun n ↦ min (t₁ n) (t₂ n)
  have ht_dom : ∀ j : ℕ, F j ≤ᶠ[atTop] t := fun j ↦
    ((ht₁_dom j).and (ht₂_dom j)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
  have hle₁ : t ≤ᶠ[atTop] t₁ := Eventually.of_forall fun n ↦ min_le_left _ _
  have hle₂ : t ≤ᶠ[atTop] t₂ := Eventually.of_forall fun n ↦ min_le_right _ _
  refine ⟨t, Primrec.nat_min.to_comp.comp ht₁_comp ht₂_comp,
    fun _ _ h ↦ min_le_min (ht₁_mono h) (ht₂_mono h), ht_dom, fun i k ω ↦ ?_⟩
  obtain ⟨hl1, hs1, hp1, hw1⟩ := ht₁_eq i k ω
  obtain ⟨-, hs2, hp2, hw2⟩ := ht₂_eq i k ω
  exact ⟨Set.Subset.antisymm (hl1 ▸ (Φs i).langClass_mono hle₁)
      (Set.iUnion_subset fun j ↦ (Φs i).langClass_mono (ht_dom j)),
    Set.Subset.antisymm (hs1 ▸ sigmaBlumClass_mono hle₁)
      (Set.iUnion_subset fun j ↦ sigmaBlumClass_mono (ht_dom j)),
    Set.Subset.antisymm (hp1 ▸ piBlumClass_mono hle₁)
      (Set.iUnion_subset fun j ↦ piBlumClass_mono (ht_dom j)),
    Set.Subset.antisymm (hw1 ▸ witnessBlumClass_mono hle₁)
      (Set.iUnion_subset fun j ↦ witnessBlumClass_mono (ht_dom j)),
    Set.Subset.antisymm (hs2 ▸ sigmaBlumClassOnLocus_mono hle₂)
      (Set.iUnion_subset fun j ↦ sigmaBlumClassOnLocus_mono (ht_dom j)),
    Set.Subset.antisymm (hp2 ▸ piBlumClassOnLocus_mono hle₂)
      (Set.iUnion_subset fun j ↦ piBlumClassOnLocus_mono (ht_dom j)),
    Set.Subset.antisymm (hw2 ▸ witnessBlumClassOnLocus_mono hle₂)
      (Set.iUnion_subset fun j ↦ witnessBlumClassOnLocus_mono (ht_dom j))⟩

end Papers.arxiv_2406_08600
