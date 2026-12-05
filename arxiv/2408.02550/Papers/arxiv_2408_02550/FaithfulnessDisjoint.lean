module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2408_02550.DisjointCIPoly
public import Mathlib.Data.ENat.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.DisjointCI

/-!
# Faithfulness Addenda III: Extended `ℕ∞` Disjoint CI and No-Bounds Constant-Bounded Encoding

Formalizes:
1. **Section 6 (`thm:disjoint`, lines 1236–1251)**: `ExtBoundedCIInst` with `ℕ∞` (`ℕ ∪ {∞}`)
   bounds, `reduceExtToDisjointCI`, `extBoundedCIInst_holds_iff_reduceExtToDisjointCI`,
   `reduceExtToDisjointCI_isDisjoint`, `Set.range` preservation, and `ComputableInPolyTime`.
2. **Section 2 (line 197)**: no-bounds encoding `encodeConstBoundedCIInst` and polynomial-time
   equivalence with `encodeBoundedCIInst` on constant-bounded instances.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

/-! ### Part 4: Extended `thm:disjoint` with `ℕ∞` Bounds (`Section 6`, lines 1236–1251) -/

section ExtendedDisjointCI

/-- Extended `Bounded CI Implication` instance with cardinality bounds in `ℕ∞` (`ℕ ∪ {∞}`),
where `⊤` represents unbounded cardinality (`Section 6`, lines 1236–1251). -/
structure ExtBoundedCIInst where
  /-- Number `m` of premise CI statements (given in unary). -/
  numPremises : ℕ
  /-- Number `n` of random variables (given in unary). -/
  numVars : ℕ
  /-- The `m` premise CI triples `(A_i, B_i, C_i)`. -/
  premises : Fin numPremises → CITriple numVars
  /-- The conclusion CI triple `(A_{m+1}, B_{m+1}, C_{m+1})`. -/
  conclusion : CITriple numVars
  /-- Extended cardinality bounds `K_j ∈ ℕ ∪ {∞}` for each variable `j`. -/
  bounds : Fin numVars → ℕ∞
  deriving DecidableEq

/-- An `ExtBoundedCIInst` is disjoint if every premise and conclusion triple are pairwise
disjoint. -/
def ExtBoundedCIInst.IsDisjoint (inst : ExtBoundedCIInst) : Prop :=
  (∀ i : Fin inst.numPremises, (inst.premises i).IsDisjoint) ∧ inst.conclusion.IsDisjoint

/-- Definitional unfolding of `ExtBoundedCIInst.IsDisjoint`. -/
lemma extBoundedCIInst_isDisjoint_def (inst : ExtBoundedCIInst) :
    inst.IsDisjoint = ((∀ i : Fin inst.numPremises, (inst.premises i).IsDisjoint) ∧
      inst.conclusion.IsDisjoint) := by unfold ExtBoundedCIInst.IsDisjoint; rfl

/-- An `ExtBoundedCIInst` holds if every joint discrete tuple satisfying
`(T.supportCard j : ℕ∞) ≤ inst.bounds j` for all `j` and all premise CI statements also
satisfies the conclusion CI statement. -/
def ExtBoundedCIInst.Holds (inst : ExtBoundedCIInst) : Prop :=
  ∀ T : JointDiscreteTuple inst.numVars,
    (∀ j : Fin inst.numVars, (T.supportCard j : ℕ∞) ≤ inst.bounds j) →
    (∀ i : Fin inst.numPremises, condMutualInfoBits T.pmf (T.proj (inst.premises i).A)
      (T.proj (inst.premises i).B) (T.proj (inst.premises i).C) = 0) →
    condMutualInfoBits T.pmf (T.proj inst.conclusion.A)
      (T.proj inst.conclusion.B) (T.proj inst.conclusion.C) = 0

/-- Definitional unfolding of `ExtBoundedCIInst.Holds`. -/
lemma extBoundedCIInst_holds_def (inst : ExtBoundedCIInst) :
    inst.Holds = (∀ T : JointDiscreteTuple inst.numVars,
      (∀ j : Fin inst.numVars, (T.supportCard j : ℕ∞) ≤ inst.bounds j) →
      (∀ i : Fin inst.numPremises, condMutualInfoBits T.pmf (T.proj (inst.premises i).A)
        (T.proj (inst.premises i).B) (T.proj (inst.premises i).C) = 0) →
      condMutualInfoBits T.pmf (T.proj inst.conclusion.A)
        (T.proj inst.conclusion.B) (T.proj inst.conclusion.C) = 0) := by
  unfold ExtBoundedCIInst.Holds; rfl

/-- Helper encoding `∞` (`⊤ : ℕ∞`) as `0` and finite `k : ℕ` as `k + 1`. -/
def encodeExtBound (b : ℕ∞) : ℕ := match b with | ⊤ => 0 | (k : ℕ) => k + 1

/-- Auxiliary projection from `ExtBoundedCIInst` to `BoundedCIInst` encoding bounds in `ℕ`. -/
def toBoundedFin (inst : ExtBoundedCIInst) : BoundedCIInst where
  numPremises := inst.numPremises
  numVars := inst.numVars
  premises := inst.premises
  conclusion := inst.conclusion
  bounds := fun j ↦ encodeExtBound (inst.bounds j)

/-- Canonical binary list encoding of `ExtBoundedCIInst`, encoding `∞` (`⊤`) as `0` and finite
`k : ℕ` as `k + 1` in `encodeBinaryNatList`. -/
def encodeExtBoundedCIInst (inst : ExtBoundedCIInst) : List Bool :=
  encodeBoundedCIInst (toBoundedFin inst)

/-- Definitional unfolding of `encodeExtBoundedCIInst`. -/
lemma encodeExtBoundedCIInst_def (inst : ExtBoundedCIInst) :
    encodeExtBoundedCIInst inst = encodeBoundedCIInst (toBoundedFin inst) := by
  unfold encodeExtBoundedCIInst; rfl

/-- Disjoint CI reduction for extended `ExtBoundedCIInst` with `ℕ∞` bounds
(`Section 6`). -/
def reduceExtToDisjointCI (inst : ExtBoundedCIInst) : ExtBoundedCIInst where
  numPremises := 18 * inst.numVars + inst.numPremises
  numVars := 6 * inst.numVars
  premises := disjointPremise (toBoundedFin inst)
  conclusion := shiftTriple inst.conclusion
  bounds := fun k ↦ inst.bounds ⟨k.1 % inst.numVars, Nat.mod_lt _ (by have := k.2; omega)⟩

/-- Every premise and conclusion triple of `reduceExtToDisjointCI inst` is pairwise disjoint. -/
theorem reduceExtToDisjointCI_isDisjoint (inst : ExtBoundedCIInst) :
    (reduceExtToDisjointCI inst).IsDisjoint := by
  rw [extBoundedCIInst_isDisjoint_def]
  have h := reduceToDisjointCI_isDisjoint (toBoundedFin inst)
  rwa [boundedCIInst_isDisjoint_def] at h

/-- `reduceExtToDisjointCI` preserves the exact set of cardinality bounds
(`Set.range (reduceExtToDisjointCI inst).bounds = Set.range inst.bounds`). -/
theorem reduceExtToDisjointCI_bounds_range (inst : ExtBoundedCIInst) :
    Set.range (reduceExtToDisjointCI inst).bounds = Set.range inst.bounds := by
  ext b; simp only [Set.mem_range, reduceExtToDisjointCI]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1 % inst.numVars, Nat.mod_lt _ (by have := k.2; omega)⟩, hk⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, by simpa [Nat.mod_eq_of_lt j.2] using hj⟩⟩

private def capExtBounds (inst : ExtBoundedCIInst) (M : ℕ) : BoundedCIInst where
  numPremises := inst.numPremises
  numVars := inst.numVars
  premises := inst.premises
  conclusion := inst.conclusion
  bounds := fun j ↦ match inst.bounds j with | ⊤ => M | (b : ℕ) => b

/-- Semantic equivalence of the extended disjoint CI reduction with `ℕ∞` bounds
(`Section 6`). -/
theorem extBoundedCIInst_holds_iff_reduceExtToDisjointCI (inst : ExtBoundedCIInst) :
    inst.Holds ↔ (reduceExtToDisjointCI inst).Holds := by
  classical
  have hcard : ∀ {n : ℕ} (T : JointDiscreteTuple n) (j : Fin n), T.supportCard j ≤ T.cardΩ :=
    fun T j ↦ by
      rw [supportCard_eq_supportCardRV T j, supportCardRV_def]
      have hsub : ∀ {s : Finset (Fin T.cardΩ)},
          (@Finset.image (Fin T.cardΩ) (Fin T.valBound) (Classical.decEq _) (T.var j) s).card ≤
            s.card := fun {s} ↦ by
        convert Finset.card_image_le
      exact hsub.trans ((Finset.card_le_univ _).trans (by simp))
  have hle1 : ∀ {M x : ℕ} {j : Fin inst.numVars},
      x ≤ (capExtBounds inst M).bounds j → (x : ℕ∞) ≤ inst.bounds j := fun {M x j} hx ↦ by
    dsimp only [capExtBounds] at hx; rcases h : inst.bounds j with _ | b
    · exact le_top
    · rw [h] at hx; exact Nat.cast_le.2 hx
  have hle2 : ∀ {M x : ℕ} {j : Fin inst.numVars}, x ≤ M → (x : ℕ∞) ≤ inst.bounds j →
      x ≤ (capExtBounds inst M).bounds j := fun {M x j} hm hx ↦ by
    dsimp only [capExtBounds]; rcases h : inst.bounds j with _ | b
    · exact hm
    · rw [h] at hx; exact Nat.cast_le.1 hx
  refine ⟨fun h T' hb' hp' ↦ ?_, fun h' T hb hp ↦ ?_⟩
  · have hRed := (mem_boundedCILang_iff_reduceToDisjointCI (capExtBounds inst T'.cardΩ)).1
      ((mem_boundedCILang_iff _).2 fun T hb hp ↦ h T (fun j ↦ hle1 (hb j)) hp)
    rw [mem_boundedCILang_iff] at hRed
    exact hRed T' (fun k ↦ hle2 (hcard T' k) (hb' k)) hp'
  · have hFin := (mem_boundedCILang_iff_reduceToDisjointCI (capExtBounds inst T.cardΩ)).2
      ((mem_boundedCILang_iff _).2 fun T' hb' hp' ↦ h' T' (fun k ↦ hle1 (hb' k)) hp')
    rw [mem_boundedCILang_iff] at hFin
    exact hFin T (fun j ↦ hle2 (hcard T j) (hb j)) hp

/-- Polynomial-time computability of `reduceExtToDisjointCI` under `encodeExtBoundedCIInst`
(`Section 6`). -/
theorem computableInPolyTime_reduceExtToDisjointCI :
    ComputableInPolyTime encodeExtBoundedCIInst encodeExtBoundedCIInst reduceExtToDisjointCI := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_reduceToDisjointCI with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ ?_ }⟩
  have h1 : encodeExtBoundedCIInst x = encodeBoundedCIInst (toBoundedFin x) := rfl
  have h2 : encodeExtBoundedCIInst (reduceExtToDisjointCI x) =
      encodeBoundedCIInst (reduceToDisjointCI (toBoundedFin x)) := rfl
  rw [h1, h2]
  exact M.outputsFun (toBoundedFin x)

end ExtendedDisjointCI

/-! ### Part 5: No-Bounds Encoding for Constant-Bounded CI (`Section 2`, line 197) -/

section ConstBoundedNoBoundsEncoding

/-- Canonical binary list encoding of `Constant-bounded CI Implication` omitting the trailing
`bounds` list (`Section 2`, line 197). -/
def encodeConstBoundedCIInst (inst : BoundedCIInst) : List Bool :=
  List.replicate inst.numPremises true ++ [false] ++ List.replicate inst.numVars true ++ [false] ++
    ((List.finRange inst.numPremises).flatMap fun i ↦ encodeCITriple (inst.premises i)) ++
    encodeCITriple inst.conclusion

/-- Definitional unfolding of `encodeConstBoundedCIInst`. -/
lemma encodeConstBoundedCIInst_def (inst : BoundedCIInst) :
    encodeConstBoundedCIInst inst = List.replicate inst.numPremises true ++ [false] ++
      List.replicate inst.numVars true ++ [false] ++
      ((List.finRange inst.numPremises).flatMap fun i ↦ encodeCITriple (inst.premises i)) ++
      encodeCITriple inst.conclusion := by unfold encodeConstBoundedCIInst; rfl

private def parseUnaryRunAddenda (L : List Bool) (pos : ℕ) : ℕ :=
  ((List.range L.length).filter fun k ↦
    decide (k < L.length - pos) && (List.range (k + 1)).all fun j ↦ L.getD (pos + j) false).length

private lemma parseUnaryRunAddenda_spec (L : List Bool) (pos a : ℕ) (rest : List Bool)
    (hL : L.drop pos = List.replicate a true ++ [false] ++ rest) :
    parseUnaryRunAddenda L pos = a := by
  have hlen : a < L.length - pos := by have := congrArg List.length hL; simp at this; omega
  have hget : ∀ j ≤ a, L.getD (pos + j) false = if j < a then true else false := fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hL, List.append_assoc]
    split_ifs with hlt
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]; simp [hlt]
    · obtain rfl : j = a := by omega
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have hpred : (fun k ↦ decide (k < L.length - pos) &&
      (List.range (k + 1)).all fun j ↦ L.getD (pos + j) false) = (fun k ↦ decide (k < a)) :=
    funext fun k ↦ by
      by_cases hka : k < a
      · simp only [show k < L.length - pos by omega, decide_true, Bool.true_and, hka]
        rw [List.all_eq_true]; intro j hj
        have : j < a := by simp only [List.mem_range] at hj; omega
        rw [hget j (by omega)]; simp only [this, ↓reduceIte]
      · rw [decide_eq_false hka, Bool.eq_false_iff]; intro h
        have hga := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 a (List.mem_range.2 (by omega))
        rw [hget a le_rfl] at hga; simp only [lt_irrefl a, ↓reduceIte, Bool.false_eq_true] at hga
  simp only [parseUnaryRunAddenda, hpred]
  rw [show L.length = a + (L.length - a) by omega, List.range_add, List.filter_append,
    List.filter_eq_self.2 (fun _ hx ↦ decide_eq_true (List.mem_range.1 hx)),
    List.filter_eq_nil_iff.2 (fun _ hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨y, _, rfl⟩; simp),
    List.append_nil, List.length_range]

private lemma p_parseUnaryRunAddenda {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {fpos : α → ℕ} (hfL : ComputableInPolyTime ea id fL)
    (hfpos : ComputableInPolyTime ea unaryUnit fpos) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ parseUnaryRunAddenda (fL x) (fpos x)) := by
  have p1 := @computableInPolyTime_fst; have p2 := @computableInPolyTime_snd
  exact (hfL.comp (computableInPolyTime_length id)).count_lt
    ((((p2 ea unaryUnit).prodMk
      (((p1 ea unaryUnit).comp (hfL.comp (computableInPolyTime_length id))).prodMk
        ((p1 ea unaryUnit).comp hfpos) |>.comp computableInPolyTime_sub_unary)).comp
      computableInPolyTime_lt_unary).and
      (((p2 ea unaryUnit).prodMk (computableInPolyTime_const _ unaryUnit 1) |>.comp
        computableInPolyTime_add_unary).forall_lt
        ((((((p1 _ _).comp (p1 _ _)).comp hfL).prodMk
          ((((p1 _ _).comp (p1 _ _)).comp hfpos).prodMk (p2 _ _) |>.comp
            computableInPolyTime_add_unary))).comp computableInPolyTime_list_getD)))

private def slicePrefix (L : List Bool) (len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ L.getD i false

private lemma parse_unary_pair_addenda (m n : ℕ) (tail : List Bool) :
    let L := List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ tail
    parseUnaryRunAddenda L 0 = m ∧ parseUnaryRunAddenda L (m + 1) = n := by
  intro L
  refine ⟨parseUnaryRunAddenda_spec L 0 m (List.replicate n true ++ [false] ++ tail)
    (by simp only [L, List.drop_zero, List.append_assoc]),
    parseUnaryRunAddenda_spec L (m + 1) n tail ?_⟩
  rw [show L = (List.replicate m true ++ [false]) ++ (List.replicate n true ++ [false] ++ tail)
    by simp only [L, List.append_assoc], List.drop_append, List.drop_of_length_le (by simp),
    List.nil_append, show (List.replicate m true ++ [false]).length = m + 1 by simp, Nat.sub_self,
    List.drop_zero]

private lemma encodeConstBoundedCIInst_prefix (inst : BoundedCIInst) :
    let L := encodeBoundedCIInst inst
    let m := parseUnaryRunAddenda L 0; let n := parseUnaryRunAddenda L (m + 1)
    encodeConstBoundedCIInst inst = slicePrefix L (m + n + 2 + (m + 1) * (3 * n)) := by
  set L := encodeBoundedCIInst inst; set m := inst.numPremises; set n := inst.numVars
  let pL := (List.finRange m).flatMap fun i ↦ encodeCITriple (inst.premises i)
  let cL := encodeCITriple inst.conclusion
  let bL := encodeBinaryNatList ((List.finRange n).map fun j ↦ inst.bounds j)
  have htriLen : ∀ t : CITriple n, (encodeCITriple t).length = 3 * n := fun t ↦ by
    simp [encodeCITriple_def, encodeFinsetFin_def]; omega
  have hC : encodeConstBoundedCIInst inst =
      List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ pL ++ cL := by
    simp only [encodeConstBoundedCIInst_def, pL, cL, List.append_assoc]; rfl
  have hCLen : (encodeConstBoundedCIInst inst).length = m + n + 2 + (m + 1) * (3 * n) := by
    rw [hC]; simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, cL, show pL.length = m * (3 * n) by
        simp [pL, List.length_flatMap, htriLen], htriLen]; ring
  have hL : L = encodeConstBoundedCIInst inst ++ bL := by
    simp only [L, encodeBoundedCIInst_def, hC, bL, List.append_assoc]; rfl
  obtain ⟨hm, hn⟩ := parse_unary_pair_addenda m n (pL ++ cL ++ bL)
  rw [show List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
    (pL ++ cL ++ bL) = L by simp only [hL, hC, List.append_assoc]] at hm hn
  dsimp only; rw [hm, hn, ← hCLen]
  refine List.ext_getElem (by simp [slicePrefix]) fun i hi _ ↦ ?_
  simp only [slicePrefix, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, hL, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]; rfl

private lemma encodeConst_to_full_eq (inst : BoundedCIInst) :
    let L := encodeConstBoundedCIInst inst
    let m := parseUnaryRunAddenda L 0; let n := parseUnaryRunAddenda L (m + 1)
    encodeBoundedCIInst { inst with bounds := fun _ ↦ 2 } =
      L ++ (List.range n).flatMap fun _ ↦ encodeBinaryNatList [2] := by
  set L := encodeConstBoundedCIInst inst; set m := inst.numPremises; set n := inst.numVars
  let pL := (List.finRange m).flatMap fun i ↦ encodeCITriple (inst.premises i)
  let cL := encodeCITriple inst.conclusion
  have hL : L = List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
      pL ++ cL := by simp only [L, encodeConstBoundedCIInst_def, pL, cL, List.append_assoc]; rfl
  obtain ⟨hm, hn⟩ := parse_unary_pair_addenda m n (pL ++ cL)
  rw [show List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ (pL ++ cL) =
    L by simp only [hL, List.append_assoc]] at hm hn
  have hflat : ∀ (k : ℕ) (xs : List Bool),
      (List.range k).flatMap (fun _ ↦ xs) = (List.replicate k xs).flatten := fun k xs ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
        show List.replicate (k + 1) xs = List.replicate k xs ++ [xs] from
          List.replicate_add k 1 xs, List.flatten_append]; simp
  have hrep : encodeBinaryNatList ((List.finRange n).map fun _ ↦ 2) =
      (List.range n).flatMap fun _ ↦ encodeBinaryNatList [2] := by
    rw [show (List.finRange n).map (fun _ : Fin n ↦ 2) = List.replicate n 2 from
        List.ext_getElem (by simp) fun i hi _ ↦ by simp,
      encodeBinaryNatList_def, List.flatMap_replicate, hflat, encodeBinaryNatList_def]; simp
  dsimp only; rw [hm, hn, encodeBoundedCIInst_def, ← hrep]
  simp only [L, encodeConstBoundedCIInst_def, List.append_assoc]; rfl

/-- Embedding `encodeConstBoundedCIInst` into `encodeBoundedCIInst` by setting all variable bounds
to `2` is computable in polynomial time (`Section 2`, line 197). -/
theorem computableInPolyTime_encodeConst_to_full :
    ComputableInPolyTime encodeConstBoundedCIInst encodeBoundedCIInst
      (fun inst ↦ { inst with bounds := fun _ ↦ 2 }) := by
  let encL : List Bool → List Bool := id; have hId := computableInPolyTime_id encL
  have hm := p_parseUnaryRunAddenda hId (computableInPolyTime_const encL unaryUnit 0)
  have hn := p_parseUnaryRunAddenda hId
    ((hm.prodMk (computableInPolyTime_const encL unaryUnit 1)).comp computableInPolyTime_add_unary)
  exact ((hId.prodMk (hn.build_flatMap_bool
    (computableInPolyTime_const _ encL (encodeBinaryNatList [2])))).comp
    computableInPolyTime_list_append).reencode encodeConst_to_full_eq

/-- Projecting `encodeBoundedCIInst` to `encodeConstBoundedCIInst` by stripping the trailing
`bounds` list is computable in polynomial time (`Section 2`, line 197). -/
theorem computableInPolyTime_full_to_encodeConst :
    ComputableInPolyTime encodeBoundedCIInst encodeConstBoundedCIInst id := by
  let encL : List Bool → List Bool := id; have hId := computableInPolyTime_id encL
  have pAdd := fun {f g : List Bool → ℕ} (hf : ComputableInPolyTime encL unaryUnit f)
      (hg : ComputableInPolyTime encL unaryUnit g) ↦
    (hf.prodMk hg).comp computableInPolyTime_add_unary
  have pMul := fun {f g : List Bool → ℕ} (hf : ComputableInPolyTime encL unaryUnit f)
      (hg : ComputableInPolyTime encL unaryUnit g) ↦
    (hf.prodMk hg).comp computableInPolyTime_mul_unary
  have hm := p_parseUnaryRunAddenda hId (computableInPolyTime_const encL unaryUnit 0)
  have hn := p_parseUnaryRunAddenda hId (pAdd hm (computableInPolyTime_const encL unaryUnit 1))
  have hlen := pAdd (pAdd (pAdd hm hn) (computableInPolyTime_const encL unaryUnit 2))
    (pMul (pAdd hm (computableInPolyTime_const encL unaryUnit 1))
      (pMul (computableInPolyTime_const encL unaryUnit 3) hn))
  exact (hlen.build_bool_list (((computableInPolyTime_fst encL unaryUnit).comp hId).prodMk
    (computableInPolyTime_snd encL unaryUnit) |>.comp computableInPolyTime_list_getD)).reencode
    encodeConstBoundedCIInst_prefix

/-- Polynomial-time many-one transfer of `constantBoundedCILang` from `encodeBoundedCIInst` to
`encodeConstBoundedCIInst`. -/
theorem polyTimeManyOneReducible_constBoundedCI_to_noBounds :
    PolyTimeManyOneReducible encodeBoundedCIInst encodeConstBoundedCIInst
      constantBoundedCILang constantBoundedCILang :=
  polyTimeManyOneReducible_iff.mpr ⟨id, computableInPolyTime_full_to_encodeConst, fun _ ↦ Iff.rfl⟩

/-- Polynomial-time many-one transfer of `disjointConstantBoundedCILang` from
`encodeBoundedCIInst` to `encodeConstBoundedCIInst`. -/
theorem polyTimeManyOneReducible_disjointConstBoundedCI_to_noBounds :
    PolyTimeManyOneReducible encodeBoundedCIInst encodeConstBoundedCIInst
      disjointConstantBoundedCILang disjointConstantBoundedCILang :=
  polyTimeManyOneReducible_iff.mpr ⟨id, computableInPolyTime_full_to_encodeConst, fun _ ↦ Iff.rfl⟩

/-- Reverse polynomial-time many-one transfer from the no-bounds problem
`{inst | { inst with bounds := fun _ ↦ 2 }.Holds}` under `encodeConstBoundedCIInst` to
`constantBoundedCILang` under `encodeBoundedCIInst`. -/
theorem polyTimeManyOneReducible_noBounds_to_constBoundedCI :
    PolyTimeManyOneReducible encodeConstBoundedCIInst encodeBoundedCIInst
      {inst : BoundedCIInst | ({ inst with bounds := fun _ ↦ 2 } : BoundedCIInst).Holds}
      constantBoundedCILang := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun inst ↦ { inst with bounds := fun _ ↦ 2 }, computableInPolyTime_encodeConst_to_full,
      fun inst ↦ ?_⟩
  rw [mem_constantBoundedCILang_iff, boundedCIInst_isConstantBounded_def]
  exact ⟨fun h ↦ ⟨fun _ ↦ rfl, h⟩, fun h ↦ h.2⟩

end ConstBoundedNoBoundsEncoding

end Papers.arxiv_2408_02550
