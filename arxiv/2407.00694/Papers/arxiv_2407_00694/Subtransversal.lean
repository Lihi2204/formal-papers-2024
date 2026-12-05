module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Conformal
public import Papers.arxiv_2407_00694.Traces
public import Papers.arxiv_2407_00694.TransHypPrimitives

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sub-Transversal Checking, Trace Subhypergraph Reduction, and `$k$-Trace` Realizability

This module formalizes Section 3.1 of Arnaud Mary, *Enumeration of
minimal transversals of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`, 2026-01-30
revision):

1. Canonical finite-alphabet encoding `encodeOptBits : Option (List Bool) → List (Unit ⊕ Bool)` and
   its polynomial-time combinators.
2. **Boros–Gurvich–Hammer (1998) budgeted witness-returning sub-transversal check**
   (`isSubtransversalWitnessBudgeted`), with unconditional soundness for every budget `B`,
   completeness under `(#I.2) ^ #T ≤ B`, uniform polynomial-time computability in `((I, T_bits), B)`
   with unary `B`, and fixed-`k` polynomial-time decision procedure `isSubtransversalCheck`.
3. **Trace subhypergraph reduction** (`isMinimalTransversal_trace_iff_realizesTrace`,
   `exists_isMinimalTransversal_realizesTrace_iff`): minimal transversals of `G` realizing a trace
   `(T, S)` with `T ⊆ S` correspond bijectively to minimal transversals of `G.trace V'` containing
   `T` for `V' := univ \ (S \ T)`.
4. **Trace-realizability check** (`traceCheckWitnessBudgeted`, `traceCheck`): uniform and fixed-`k`
   polynomial-time checking of whether a `$k$-trace` `(T, S)` is realized by a minimal transversal
   of `G`.

## Main declarations

- `Papers.arxiv_2407_00694.encodeOptBits`, `Papers.arxiv_2407_00694.encodeOptBits_none`,
  `Papers.arxiv_2407_00694.encodeOptBits_some`, `Papers.arxiv_2407_00694.length_encodeOptBits`,
  `Papers.arxiv_2407_00694.encodeOptBits_injective`,
  `Papers.arxiv_2407_00694.computableInPolyTime_none_optBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_some_optBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_isSome_optBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_getD_optBits`: `Option (List Bool)` encoding and
  polynomial-time combinators.
- `Papers.arxiv_2407_00694.computableInPolyTime_tupleDigit_unary`,
  `Papers.arxiv_2407_00694.bitRank`, `Papers.arxiv_2407_00694.hyperedgeBit`,
  `Papers.arxiv_2407_00694.isValidCritIndex`, `Papers.arxiv_2407_00694.critComplementBits`,
  `Papers.arxiv_2407_00694.isValidCritTuple`,
  `Papers.arxiv_2407_00694.isSubtransversalWitnessBudgeted`,
  `Papers.arxiv_2407_00694.isSubtransversalWitnessBudgeted_eq_some_implies`,
  `Papers.arxiv_2407_00694.isSubtransversalWitnessBudgeted_isSome_iff`,
  `Papers.arxiv_2407_00694.computableInPolyTime_isSubtransversalWitnessBudgeted`,
  `Papers.arxiv_2407_00694.isSubtransversalCheck`,
  `Papers.arxiv_2407_00694.computableInPolyTime_isSubtransversalCheck`,
  `Papers.arxiv_2407_00694.isSubtransversalCheck_eq_true_iff`: Boros–Gurvich–Hammer budgeted and
  fixed-`k` sub-transversal checking.
- `Papers.arxiv_2407_00694.isMinimalTransversal_trace_iff_realizesTrace`,
  `Papers.arxiv_2407_00694.exists_isMinimalTransversal_realizesTrace_iff`: trace subhypergraph
  reduction for minimal-transversal realizability.
- `Papers.arxiv_2407_00694.traceRawBits`, `Papers.arxiv_2407_00694.traceSubhypergraph`,
  `Papers.arxiv_2407_00694.traceSubhypergraph_eq`,
  `Papers.arxiv_2407_00694.computableInPolyTime_traceSubhypergraph`,
  `Papers.arxiv_2407_00694.traceCheckWitnessBudgeted`,
  `Papers.arxiv_2407_00694.traceCheckWitnessBudgeted_eq_some_implies`,
  `Papers.arxiv_2407_00694.traceCheckWitnessBudgeted_isSome_iff`,
  `Papers.arxiv_2407_00694.computableInPolyTime_traceCheckWitnessBudgeted`,
  `Papers.arxiv_2407_00694.traceCheck`,
  `Papers.arxiv_2407_00694.computableInPolyTime_traceCheck`,
  `Papers.arxiv_2407_00694.traceCheck_eq_true_iff`,
  `Papers.arxiv_2407_00694.traceCheck_eq_true_iff_of_isKTrace`: budgeted and fixed-`k` trace
  realizability check.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 3.1 (`\label{subsec:subtrans}`, lines 349–351):
  `isSubtransversalWitnessBudgeted`, `isSubtransversalWitnessBudgeted_eq_some_implies`,
  `isSubtransversalWitnessBudgeted_isSome_iff`,
  `computableInPolyTime_isSubtransversalWitnessBudgeted`, `isSubtransversalCheck`,
  `computableInPolyTime_isSubtransversalCheck`, `isSubtransversalCheck_eq_true_iff`.
- Section 3.1 (`\label{subsec:subtrans}`, lines 355–363):
  `isMinimalTransversal_trace_iff_realizesTrace`,
  `exists_isMinimalTransversal_realizesTrace_iff`.
- Section 3.1 (`\label{cor:traceCheck}`, lines 367–369):
  `traceSubhypergraph`, `traceSubhypergraph_eq`, `traceCheckWitnessBudgeted`,
  `traceCheckWitnessBudgeted_eq_some_implies`, `traceCheckWitnessBudgeted_isSome_iff`,
  `computableInPolyTime_traceCheckWitnessBudgeted`, `traceCheck`,
  `computableInPolyTime_traceCheck`, `traceCheck_eq_true_iff`,
  `traceCheck_eq_true_iff_of_isKTrace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma of_encode_eq {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f)
    (heq : ∀ x, ec (g x) = eb (f x)) : ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa only [heq a] using M.outputsFun a }⟩

private lemma of_input_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → β}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) eb g)
    (heq : ∀ x, g (ea x) = f x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa only [id_eq, heq a] using M.outputsFun (ea a) }⟩

/-! ### Optional Bit-List Encoding and Polynomial-Time Combinators -/

/-- Canonical finite-alphabet encoding of `Option (List Bool)` into `List (Unit ⊕ Bool)`,
mapping `none` to `[]` and `some bs` to `Sum.inl () :: bs.map Sum.inr`. -/
def encodeOptBits : Option (List Bool) → List (Unit ⊕ Bool)
  | none => []
  | some bs => Sum.inl () :: bs.map Sum.inr

lemma encodeOptBits_def (o : Option (List Bool)) :
    encodeOptBits o =
      match o with
      | none => []
      | some bs => Sum.inl () :: bs.map Sum.inr := by
  cases o <;> rfl

@[simp, grind =] lemma encodeOptBits_none : encodeOptBits none = [] := rfl

@[simp, grind =] lemma encodeOptBits_some (bs : List Bool) :
    encodeOptBits (some bs) = Sum.inl () :: bs.map Sum.inr := rfl

/-- The length of `encodeOptBits o` is `0` for `none` and `bs.length + 1` for `some bs`. -/
@[simp, grind =] theorem length_encodeOptBits (o : Option (List Bool)) :
    (encodeOptBits o).length = o.elim 0 (fun bs ↦ bs.length + 1) := by
  cases o <;> simp

/-- `encodeOptBits` is injective on `Option (List Bool)`. -/
theorem encodeOptBits_injective : Function.Injective encodeOptBits := by
  rintro (_ | bs₁) (_ | bs₂) h
  · rfl
  · simp at h
  · simp at h
  · simp only [encodeOptBits_some, List.cons.injEq, true_and] at h
    exact congrArg some (List.map_injective_iff.mpr Sum.inr_injective h)

/-- Constant `none : Option (List Bool)` is computable in polynomial time under `encodeOptBits`. -/
theorem computableInPolyTime_none_optBits {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea encodeOptBits (fun _ ↦ none) :=
  computableInPolyTime_const ea encodeOptBits none

/-- Wrapping a bit-list in `some` is computable in polynomial time under `encodeOptBits`. -/
theorem computableInPolyTime_some_optBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeOptBits some := by
  let eUnit : Unit → List Unit := fun _ ↦ [()]
  have hprod := (computableInPolyTime_const (id : List Bool → List Bool) eUnit ()).prodMk
    (computableInPolyTime_id (id : List Bool → List Bool))
  exact of_encode_eq hprod fun bs ↦ by
    simp [encodeOptBits_some, encodeProdList_apply, eUnit]

/-- Testing `Option.isSome` under `encodeOptBits` is computable in polynomial time. -/
theorem computableInPolyTime_isSome_optBits :
    ComputableInPolyTime encodeOptBits encodeBool Option.isSome := by
  have hflt : ComputableInPolyTime (id : List (Unit ⊕ Bool) → List (Unit ⊕ Bool))
      (id : List Bool → List Bool)
      (List.filterMap fun | (.inl _ : Unit ⊕ Bool) => some true | .inr _ => none) :=
    computableInPolyTime_filterMap _
  refine of_input_eq (hflt.comp computableInPolyTime_list_headD) fun o ↦ ?_
  rcases o with _ | bs
  · simp [encodeOptBits_none]
  · simp [encodeOptBits_some]

/-- Extracting `Option.getD o []` under `encodeOptBits` is computable in polynomial time. -/
theorem computableInPolyTime_getD_optBits :
    ComputableInPolyTime encodeOptBits (id : List Bool → List Bool) (fun o ↦ o.getD []) := by
  refine of_input_eq (computableInPolyTime_filterMap (Sum.getRight? : Unit ⊕ Bool → Option Bool))
    fun o ↦ ?_
  rcases o with _ | bs
  · simp [encodeOptBits_none]
  · rw [encodeOptBits_some, List.filterMap_cons_none rfl, List.filterMap_map]
    simp [Function.comp_def]

/-! ### Runtime Tuple Digit, Bit-Rank, and Budgeted Sub-Transversal Search (Lemma 6) -/

private lemma div_powCap_eq_div_pow (base idx r : ℕ) :
    idx / powCap base r idx = idx / base ^ r := by
  rw [powCap_eq_min_pow]
  rcases le_or_gt (base ^ r) (idx + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- Computing `tupleDigit base idx r` in polynomial time with runtime unary `(base, idx, r)`. -/
theorem computableInPolyTime_tupleDigit_unary :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
      unaryUnit (fun p : (ℕ × ℕ) × ℕ ↦ tupleDigit p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hbase : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) := pfst.comp pfst
  have hidx : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
  have hr : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × ℕ) × ℕ ↦ p.2) := psnd
  have hcap : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × ℕ) × ℕ ↦ powCap p.1.1 p.2 p.1.2) :=
    ((hbase.prodMk hidx).prodMk hr).comp computableInPolyTime_powCap
  exact (pmod (pdiv hidx hcap) hbase).of_eq fun ⟨⟨base, idx⟩, r⟩ ↦ by
    rw [tupleDigit_def, div_powCap_eq_div_pow]

/-- Number of `true` entries in `T_bits` strictly before position `x`. -/
def bitRank (T_bits : List Bool) (x : ℕ) : ℕ :=
  ((List.range x).filter fun j ↦ T_bits.getD j false).length

lemma bitRank_def (T_bits : List Bool) (x : ℕ) :
    bitRank T_bits x = ((List.range x).filter fun j ↦ T_bits.getD j false).length := rfl

private lemma bitRank_eq_card_filter (T_bits : List Bool) (x : ℕ) :
    bitRank T_bits x = #((Finset.range x).filter fun j ↦ T_bits.getD j false = true) := by
  rw [bitRank_def, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext j; simp

private lemma bitRank_lt_of_lt_of_true {T_bits : List Bool} {x₁ x₂ : ℕ}
    (h12 : x₁ < x₂) (hx₁ : T_bits.getD x₁ false = true) :
    bitRank T_bits x₁ < bitRank T_bits x₂ := by
  rw [bitRank_eq_card_filter, bitRank_eq_card_filter]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.trans h12, hj.2⟩
  · intro heq
    have hxmem : x₁ ∈ (Finset.range x₂).filter fun j ↦ T_bits.getD j false = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h12, hx₁⟩
    rw [← heq, Finset.mem_filter, Finset.mem_range] at hxmem
    exact Nat.lt_irrefl x₁ hxmem.1

private lemma bitRank_lt_card_decodeFinsetBits {n : ℕ} {T_bits : List Bool} {x : Fin n}
    (hx : x ∈ decodeFinsetBits n T_bits) :
    bitRank T_bits x.1 < #(decodeFinsetBits n T_bits) := by
  rw [card_decodeFinsetBits, ← bitRank_def]
  exact bitRank_lt_of_lt_of_true x.2 (mem_decodeFinsetBits_iff.mp hx)

private lemma bitRank_injOn_decodeFinsetBits {n : ℕ} {T_bits : List Bool} {x₁ x₂ : Fin n}
    (hx₁ : x₁ ∈ decodeFinsetBits n T_bits) (hx₂ : x₂ ∈ decodeFinsetBits n T_bits)
    (heq : bitRank T_bits x₁.1 = bitRank T_bits x₂.1) : x₁ = x₂ := by
  rcases lt_trichotomy x₁.1 x₂.1 with hlt | heqv | hgt
  · exact absurd heq (Nat.ne_of_lt (bitRank_lt_of_lt_of_true hlt (mem_decodeFinsetBits_iff.mp hx₁)))
  · exact Fin.ext heqv
  · exact absurd heq.symm
      (Nat.ne_of_lt (bitRank_lt_of_lt_of_true hgt (mem_decodeFinsetBits_iff.mp hx₂)))

/-- Computing `bitRank T_bits x` in unary is in polynomial time. -/
theorem computableInPolyTime_bitRank :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ bitRank p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) psnd)

/-- Entry `(j, y)` of the flattened canonical bit-matrix of `I : FinHypergraph`. -/
def hyperedgeBit (I : FinHypergraph) (j y : ℕ) : Bool :=
  ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD (j * I.1 + y) false

lemma hyperedgeBit_def (I : FinHypergraph) (j y : ℕ) :
    hyperedgeBit I j y =
      ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD (j * I.1 + y) false := rfl

private lemma hyperedgeBit_eq_decide {I : FinHypergraph} {j : ℕ} (hj : j < #I.2) (y : Fin I.1) :
    hyperedgeBit I j y.1 =
      decide (y ∈ (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)) := by
  rw [hyperedgeBit_def, getD_hyperedgeBits I hj y]

private lemma sortedHyperedges_getElem_congr {n : ℕ} {H : Finset (Finset (Fin n))}
    {j₁ j₂ : ℕ} (h1 : j₁ < #H) (h2 : j₂ < #H) (heq : j₁ = j₂) :
    (sortedHyperedges H)[j₁]'(by rw [length_sortedHyperedges]; exact h1) =
      (sortedHyperedges H)[j₂]'(by rw [length_sortedHyperedges]; exact h2) := by
  subst heq; rfl

private lemma computableInPolyTime_hyperedgeBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit) encodeBool
      (fun p : (FinHypergraph × ℕ) × ℕ ↦ hyperedgeBit p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc encodeFinHypergraph
      (fun p : (FinHypergraph × ℕ) × ℕ ↦ p.1.1) := pfst.comp pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun p : (FinHypergraph × ℕ) × ℕ ↦ p.1.2) :=
    pfst.comp psnd
  exact pgetD (hI.comp computableInPolyTime_edgeBits_finHypergraph)
    (padd (pmul hj (hI.comp computableInPolyTime_numVertices_finHypergraph)) psnd)

/-- Checks whether tuple index `idx` selects, for every `x ∈ decodeFinsetBits I.1 T_bits`, a
hyperedge `E_x ∈ I.2` satisfying `E_x ∩ T = {x}`. -/
def isValidCritIndex (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) : Bool :=
  (List.range I.1).all fun x ↦
    !(T_bits.getD x false) ||
      (let j := tupleDigit (#I.2) idx (bitRank T_bits x)
       decide (j < #I.2) &&
         (List.range I.1).all fun y ↦
           (hyperedgeBit I j y && T_bits.getD y false) == decide (y = x))

lemma isValidCritIndex_def (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) :
    isValidCritIndex I T_bits idx =
      (List.range I.1).all fun x ↦
        !(T_bits.getD x false) ||
          (let j := tupleDigit (#I.2) idx (bitRank T_bits x)
           decide (j < #I.2) &&
             (List.range I.1).all fun y ↦
               (hyperedgeBit I j y && T_bits.getD y false) == decide (y = x)) := rfl

/-- Bit-vector of `Finset.univ \ T.biUnion (fun x ↦ E_x \ {x})` for tuple index `idx`. -/
def critComplementBits (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) : List Bool :=
  (List.range I.1).map fun y ↦
    !((List.range I.1).any fun x ↦
      (T_bits.getD x false && !decide (y = x)) &&
        hyperedgeBit I (tupleDigit (#I.2) idx (bitRank T_bits x)) y)

lemma critComplementBits_def (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) :
    critComplementBits I T_bits idx =
      (List.range I.1).map fun y ↦
        !((List.range I.1).any fun x ↦
          (T_bits.getD x false && !decide (y = x)) &&
            hyperedgeBit I (tupleDigit (#I.2) idx (bitRank T_bits x)) y) := rfl

/-- Checks whether tuple index `idx` yields both a valid critical-hyperedge selection for
`T := decodeFinsetBits I.1 T_bits` and a transversal complement `critComplementBits`. -/
def isValidCritTuple (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) : Bool :=
  isValidCritIndex I T_bits idx && isTransversalBits I (critComplementBits I T_bits idx)

lemma isValidCritTuple_def (I : FinHypergraph) (T_bits : List Bool) (idx : ℕ) :
    isValidCritTuple I T_bits idx =
      (isValidCritIndex I T_bits idx &&
        isTransversalBits I (critComplementBits I T_bits idx)) := rfl

/-- Budgeted Boros–Gurvich–Hammer sub-transversal witness search: searches indices
`idx < powCap (#I.2) #T B` for a critical hyperedge family `x ↦ E_x` whose complement
`univ \ ⋃ x ∈ T, (E_x \ {x})` is a transversal of `I.2`, and shrinks the first found transversal
to an inclusion-minimal transversal containing `T`. -/
def isSubtransversalWitnessBudgeted (I : FinHypergraph) (T_bits : List Bool) (B : ℕ) :
    Option (List Bool) :=
  ((List.range (powCap (#I.2) #(decodeFinsetBits I.1 T_bits) B)).find?
    (isValidCritTuple I T_bits)).map fun idx ↦
      shrinkTransversalBits I (critComplementBits I T_bits idx)

lemma isSubtransversalWitnessBudgeted_def (I : FinHypergraph) (T_bits : List Bool) (B : ℕ) :
    isSubtransversalWitnessBudgeted I T_bits B =
      ((List.range (powCap (#I.2) #(decodeFinsetBits I.1 T_bits) B)).find?
        (isValidCritTuple I T_bits)).map fun idx ↦
          shrinkTransversalBits I (critComplementBits I T_bits idx) := rfl

private lemma isValidCritIndex_eq_true_iff {I : FinHypergraph} {T_bits : List Bool} {idx : ℕ} :
    isValidCritIndex I T_bits idx = true ↔
      ∀ x ∈ decodeFinsetBits I.1 T_bits,
        ∃ (hx : tupleDigit (#I.2) idx (bitRank T_bits x.1) < #I.2),
          (sortedHyperedges I.2)[tupleDigit (#I.2) idx (bitRank T_bits x.1)]'(by
              rw [length_sortedHyperedges]; exact hx) ∩
            decodeFinsetBits I.1 T_bits = {x} := by
  rw [isValidCritIndex_def]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h x hx
    have hxbit : T_bits.getD x.1 false = true := mem_decodeFinsetBits_iff.mp hx
    rcases h x.1 x.2 with hfalse | ⟨hj, hy⟩
    · rw [hxbit] at hfalse; cases hfalse
    · refine ⟨hj, Finset.ext fun y ↦ ?_⟩
      simp only [Finset.mem_inter, mem_decodeFinsetBits_iff, Finset.mem_singleton]
      have hy0 : (decide (y ∈ (sortedHyperedges I.2)[tupleDigit (#I.2) idx (bitRank T_bits x.1)]'(by
          rw [length_sortedHyperedges]; exact hj)) && T_bits.getD y.1 false = true) ↔
          decide (y.1 = x.1) = true := by
        rw [← hyperedgeBit_eq_decide hj y, Bool.decide_eq_true, hy y.1 y.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy0
      exact ⟨fun hmem ↦ Fin.ext (hy0.mp hmem), fun hyx ↦ hy0.mpr (congrArg Fin.val hyx)⟩
  · intro h x hx
    by_cases hxbit : T_bits.getD x false = true
    · right
      obtain ⟨hj, hEq⟩ := h ⟨x, hx⟩ (mem_decodeFinsetBits_iff.mpr hxbit)
      refine ⟨hj, fun y hy ↦ ?_⟩
      rw [hyperedgeBit_eq_decide hj ⟨y, hy⟩]
      have hmem : (⟨y, hy⟩ ∈
          (sortedHyperedges I.2)[tupleDigit (#I.2) idx (bitRank T_bits x)]'(by
            rw [length_sortedHyperedges]; exact hj) ∩
          decodeFinsetBits I.1 T_bits) ↔ (⟨y, hy⟩ : Fin I.1) = ⟨x, hx⟩ := by
        rw [hEq, Finset.mem_singleton]
      rw [Finset.mem_inter, mem_decodeFinsetBits_iff, Fin.ext_iff] at hmem
      apply Bool.eq_iff_iff.mpr
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hmem
    · exact Or.inl (Bool.eq_false_iff.mpr hxbit)

private lemma decodeFinsetBits_critComplementBits {I : FinHypergraph} {T_bits : List Bool}
    {idx : ℕ} (hidx : isValidCritIndex I T_bits idx = true) :
    decodeFinsetBits I.1 (critComplementBits I T_bits idx) =
      Finset.univ \ (decodeFinsetBits I.1 T_bits).attach.biUnion fun x ↦
        (let j := tupleDigit (#I.2) idx (bitRank T_bits x.1.1)
         if hj : j < #I.2 then
           (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)
         else ∅) \ {x.1} := by
  have hcrit := isValidCritIndex_eq_true_iff.mp hidx
  ext y
  rw [mem_decodeFinsetBits_iff, critComplementBits_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [y.2])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some, Bool.not_eq_true',
    Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Subtype.exists, not_exists]
  rw [← Bool.not_eq_true, List.any_eq_true]
  push Not
  constructor
  · intro h x hx hyE
    obtain ⟨hj, _⟩ := hcrit x hx
    simp only [hj, ↓reduceDIte] at hyE
    rw [Finset.mem_singleton]
    by_contra hyx
    apply h x.1 (List.mem_range.mpr x.2)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      hyperedgeBit_eq_decide hj y, decide_eq_true_eq]
    exact ⟨⟨mem_decodeFinsetBits_iff.mp hx, fun heq ↦ hyx (Fin.ext heq)⟩, hyE⟩
  · intro h x hx hcond
    have hxlt : x < I.1 := List.mem_range.mp hx
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
    have hxmem : ⟨x, hxlt⟩ ∈ decodeFinsetBits I.1 T_bits :=
      mem_decodeFinsetBits_iff.mpr hcond.1.1
    obtain ⟨hj, _⟩ := hcrit ⟨x, hxlt⟩ hxmem
    have hyx := h ⟨x, hxlt⟩ hxmem (by
      simp only [hj, ↓reduceDIte]
      rw [hyperedgeBit_eq_decide hj y, decide_eq_true_eq] at hcond
      exact hcond.2)
    rw [Finset.mem_singleton] at hyx
    exact hcond.1.2 (congrArg Fin.val hyx)

/-- Unconditional soundness of `isSubtransversalWitnessBudgeted` for every budget `B : ℕ`:
whenever it returns `some E_bits`, `E_bits` decodes to an inclusion-minimal transversal of `I.2`
containing `decodeFinsetBits I.1 T_bits`, proving
`I.2.IsSubtransversal (decodeFinsetBits I.1 T_bits)`. -/
theorem isSubtransversalWitnessBudgeted_eq_some_implies
    {I : FinHypergraph} {T_bits : List Bool} {B : ℕ} {E_bits : List Bool}
    (h : isSubtransversalWitnessBudgeted I T_bits B = some E_bits) :
    I.2.IsMinimalTransversal (decodeFinsetBits I.1 E_bits) ∧
      decodeFinsetBits I.1 T_bits ⊆ decodeFinsetBits I.1 E_bits ∧
      I.2.IsSubtransversal (decodeFinsetBits I.1 T_bits) := by
  rw [isSubtransversalWitnessBudgeted_def, Option.map_eq_some_iff] at h
  obtain ⟨idx, hfind, rfl⟩ := h
  have hvalid : isValidCritTuple I T_bits idx = true := List.find?_some hfind
  rw [isValidCritTuple_def, Bool.and_eq_true, isTransversalBits_eq_true_iff] at hvalid
  obtain ⟨hcrit, hWtr⟩ := hvalid
  have hEmin : I.2.IsMinimalTransversal
      (decodeFinsetBits I.1 (shrinkTransversalBits I (critComplementBits I T_bits idx))) :=
    isMinimalTransversal_decodeFinsetBits_shrinkTransversalBits hWtr
  have hEsub : decodeFinsetBits I.1 (shrinkTransversalBits I (critComplementBits I T_bits idx)) ⊆
      decodeFinsetBits I.1 (critComplementBits I T_bits idx) :=
    decodeFinsetBits_shrinkTransversalBits_subset I _
  rw [decodeFinsetBits_critComplementBits hcrit] at hEsub
  let f : (decodeFinsetBits I.1 T_bits) → Finset (Fin I.1) := fun x ↦
    let j := tupleDigit (#I.2) idx (bitRank T_bits x.1.1)
    if hj : j < #I.2 then
      (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)
    else ∅
  have hf : ∀ x : decodeFinsetBits I.1 T_bits,
      f x ∈ I.2 ∧ f x ∩ decodeFinsetBits I.1 T_bits = {x.1} := fun x ↦ by
    obtain ⟨hj, hEq⟩ := isValidCritIndex_eq_true_iff.mp hcrit x.1 x.2
    dsimp only [f]; simp only [hj, ↓reduceDIte]
    exact ⟨mem_sortedHyperedges_iff.mp (List.getElem_mem _), hEq⟩
  have hWsub : decodeFinsetBits I.1
      (shrinkTransversalBits I (critComplementBits I T_bits idx)) ⊆
      Finset.univ \ (decodeFinsetBits I.1 T_bits).attach.biUnion fun x ↦ f x \ {x.1} := by
    simpa [f] using hEsub
  have hTE : decodeFinsetBits I.1 T_bits ⊆
      decodeFinsetBits I.1 (shrinkTransversalBits I (critComplementBits I T_bits idx)) :=
    Finset.subset_of_isTransversal_subset_compl_critUnion hf hEmin.isTransversal hWsub
  exact ⟨hEmin, hTE, _, Finset.mem_transversalDual_iff.mpr hEmin, hTE⟩

/-- Completeness and soundness of `isSubtransversalWitnessBudgeted` under the budget condition
`(#I.2) ^ #(decodeFinsetBits I.1 T_bits) ≤ B`. -/
theorem isSubtransversalWitnessBudgeted_isSome_iff
    {I : FinHypergraph} {T_bits : List Bool} {B : ℕ}
    (hB : (#I.2) ^ #(decodeFinsetBits I.1 T_bits) ≤ B) :
    (isSubtransversalWitnessBudgeted I T_bits B).isSome = true ↔
      I.2.IsSubtransversal (decodeFinsetBits I.1 T_bits) := by
  constructor
  · intro hs
    obtain ⟨E_bits, hE⟩ := Option.isSome_iff_exists.mp hs
    exact (isSubtransversalWitnessBudgeted_eq_some_implies hE).2.2
  · intro hsub
    let T := decodeFinsetBits I.1 T_bits
    rw [isSubtransversalWitnessBudgeted_def, Option.isSome_map, List.find?_isSome]
    simp only [List.mem_range]
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have h0lt : 0 < powCap (#I.2) #T B := by
        rw [hTe, Finset.card_empty, powCap_eq_min_pow, pow_zero]
        exact lt_min Nat.zero_lt_one (Nat.succ_pos B)
      refine ⟨0, h0lt, ?_⟩
      rw [isValidCritTuple_def, Bool.and_eq_true, isValidCritIndex_eq_true_iff,
        isTransversalBits_eq_true_iff]
      have hcrit0 : ∀ x ∈ T, ∃ (hx : tupleDigit (#I.2) 0 (bitRank T_bits x.1) < #I.2),
          (sortedHyperedges I.2)[tupleDigit (#I.2) 0 (bitRank T_bits x.1)]'(by
            rw [length_sortedHyperedges]; exact hx) ∩ T = {x} := fun x hx ↦ by
        rw [hTe] at hx; exact False.elim (Finset.notMem_empty x hx)
      refine ⟨hcrit0, ?_⟩
      rw [decodeFinsetBits_critComplementBits (isValidCritIndex_eq_true_iff.mpr hcrit0)]
      have hbi : (T.attach.biUnion fun x ↦
          (let j := tupleDigit (#I.2) 0 (bitRank T_bits x.1.1)
           if hj : j < #I.2 then
             (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)
           else ∅) \ {x.1}) = (∅ : Finset (Fin I.1)) := by
        ext y; simp [hTe]
      rw [hbi, Finset.sdiff_empty, Finset.isTransversal_iff]
      intro E hE
      rw [Finset.univ_inter, Finset.nonempty_iff_ne_empty]
      intro hEe
      exact Finset.not_isSubtransversal_of_empty_mem (hEe ▸ hE) T hsub
    · obtain ⟨f, hf, hWtr⟩ := Finset.isSubtransversal_iff_exists_critMap.mp hsub
      obtain ⟨x₀, hx₀⟩ := hTne
      have hHpos : 0 < #I.2 := Finset.card_pos.mpr ⟨f ⟨x₀, hx₀⟩, (hf ⟨x₀, hx₀⟩).1⟩
      have hcap : powCap (#I.2) #T B = (#I.2) ^ #T := powCap_eq_pow_of_le hHpos le_rfl hB
      have hexIdx : ∀ x : T, ∃ j : Fin (#I.2),
          (sortedHyperedges I.2)[j.1]'(by rw [length_sortedHyperedges]; exact j.2) = f x := by
        intro x
        obtain ⟨j, _, hEq⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr (hf x).1)
        exact ⟨⟨j, by rwa [← length_sortedHyperedges]⟩, hEq⟩
      let g : Fin (#T) → Fin (#I.2) := fun r ↦
        if h : ∃ x : T, bitRank T_bits x.1.1 = r.1 then (hexIdx h.choose).choose
        else ⟨0, hHpos⟩
      obtain ⟨idx, hidx, hdig⟩ := exists_lt_pow_tupleDigit_eq hHpos g
      have hsel : ∀ x : T,
          ∃ hj : tupleDigit (#I.2) idx (bitRank T_bits x.1.1) < #I.2,
            (sortedHyperedges I.2)[tupleDigit (#I.2) idx (bitRank T_bits x.1.1)]'(by
              rw [length_sortedHyperedges]; exact hj) = f x := fun x ↦ by
        have hdg := hdig ⟨bitRank T_bits x.1.1, bitRank_lt_card_decodeFinsetBits x.2⟩
        have hex : ∃ y : T, bitRank T_bits y.1.1 = bitRank T_bits x.1.1 := ⟨x, rfl⟩
        have hchose : hex.choose = x := Subtype.ext
          (bitRank_injOn_decodeFinsetBits hex.choose.2 x.2 hex.choose_spec)
        have hEq : tupleDigit (#I.2) idx (bitRank T_bits x.1.1) = (hexIdx x).choose.1 := by
          simpa only [g, hex, ↓reduceDIte, hchose] using hdg
        have hj : tupleDigit (#I.2) idx (bitRank T_bits x.1.1) < #I.2 :=
          hEq ▸ (hexIdx x).choose.2
        exact ⟨hj, by rw [sortedHyperedges_getElem_congr hj (hexIdx x).choose.2 hEq,
          (hexIdx x).choose_spec]⟩
      refine ⟨idx, hcap ▸ hidx, ?_⟩
      have hcritIdx : isValidCritIndex I T_bits idx = true := by
        rw [isValidCritIndex_eq_true_iff]
        intro x hx
        obtain ⟨hj, hEq⟩ := hsel ⟨x, hx⟩
        exact ⟨hj, hEq ▸ (hf ⟨x, hx⟩).2⟩
      rw [isValidCritTuple_def, Bool.and_eq_true, isTransversalBits_eq_true_iff]
      refine ⟨hcritIdx, ?_⟩
      rw [decodeFinsetBits_critComplementBits hcritIdx]
      have hbi : (T.attach.biUnion fun x ↦
          (let j := tupleDigit (#I.2) idx (bitRank T_bits x.1.1)
           if hj : j < #I.2 then
             (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)
           else ∅) \ {x.1}) = T.attach.biUnion fun x ↦ f x \ {x.1} := by
        refine Finset.biUnion_congr rfl fun x _ ↦ ?_
        obtain ⟨hj, hEq⟩ := hsel x
        simp only [hj, ↓reduceDIte, hEq]
      rw [hbi]
      exact hWtr

private lemma computableInPolyTime_isValidCritIndex :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun p : (FinHypergraph × List Bool) × ℕ ↦ isValidCritIndex p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit
  let encX := encodeProdList enc unaryUnit
  let encXY := encodeProdList encX unaryUnit
  have hIX : ComputableInPolyTime encX encodeFinHypergraph
      (fun u : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦ u.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hTX : ComputableInPolyTime encX id
      (fun u : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦ u.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hmX := hIX.comp computableInPolyTime_numEdges_finHypergraph
  have hjX : ComputableInPolyTime encX unaryUnit
      (fun u : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦
        tupleDigit (#u.1.1.1.2) u.1.2 (bitRank u.1.1.2 u.2)) :=
    ((hmX.prodMk (pfst.comp psnd)).prodMk
      ((hTX.prodMk psnd).comp computableInPolyTime_bitRank)).comp
        computableInPolyTime_tupleDigit_unary
  have hIY : ComputableInPolyTime encXY encodeFinHypergraph
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ v.1.1.1.1) :=
    pfst.comp hIX
  have hjY : ComputableInPolyTime encXY unaryUnit
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        tupleDigit (#v.1.1.1.1.2) v.1.1.2 (bitRank v.1.1.1.2 v.1.2)) :=
    pfst.comp hjX
  have hTY : ComputableInPolyTime encXY id
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ v.1.1.1.2) :=
    pfst.comp hTX
  have hyCond := (((hIY.prodMk hjY).prodMk psnd).comp computableInPolyTime_hyperedgeBit).and
    (pgetD hTY psnd) |>.beq_bool (peq psnd (pfst.comp psnd))
  have hxCond := (pgetD hTX psnd).not.or
    ((plt hjX hmX).and ((hIX.comp computableInPolyTime_numVertices_finHypergraph).forall_lt hyCond))
  exact ((pfst.comp pfst).comp computableInPolyTime_numVertices_finHypergraph).forall_lt hxCond

private lemma computableInPolyTime_critComplementBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool)
      (fun p : (FinHypergraph × List Bool) × ℕ ↦ critComplementBits p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit
  let encY := encodeProdList enc unaryUnit
  let encYX := encodeProdList encY unaryUnit
  have hIY : ComputableInPolyTime encY encodeFinHypergraph
      (fun u : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦ u.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hIX : ComputableInPolyTime encYX encodeFinHypergraph
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ v.1.1.1.1) :=
    pfst.comp hIY
  have hTX : ComputableInPolyTime encYX id
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ v.1.1.1.2) :=
    pfst.comp ((pfst.comp pfst).comp psnd)
  have hjX : ComputableInPolyTime encYX unaryUnit
      (fun v : (((FinHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        tupleDigit (#v.1.1.1.1.2) v.1.1.2 (bitRank v.1.1.1.2 v.2)) :=
    (((hIX.comp computableInPolyTime_numEdges_finHypergraph).prodMk
      (pfst.comp (pfst.comp psnd))).prodMk
        ((hTX.prodMk psnd).comp computableInPolyTime_bitRank)).comp
      computableInPolyTime_tupleDigit_unary
  have hxCond := ((pgetD hTX psnd).and (peq (pfst.comp psnd) psnd).not).and
    (((hIX.prodMk hjX).prodMk (pfst.comp psnd)).comp computableInPolyTime_hyperedgeBit)
  exact ((pfst.comp pfst).comp computableInPolyTime_numVertices_finHypergraph).build_bool_list
    ((hIY.comp computableInPolyTime_numVertices_finHypergraph).exists_lt hxCond).not

private lemma iterUnary_find_eq {α : Type} (P : α → ℕ → Bool) (W : α → ℕ → List Bool) :
    ∀ (x : α) (k : ℕ),
      iterUnary
        (fun q : (α × ℕ) × List Bool ↦
          if q.2.headD false then q.2 else if P q.1.1 q.1.2 then true :: W q.1.1 q.1.2 else [])
        (fun _ ↦ []) x k =
      match (List.range k).find? (P x) with
      | none => []
      | some idx => true :: W x idx := by
  intro x k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterUnary_succ, ih, List.range_succ, List.find?_append]
    rcases (List.range k).find? (P x) with _ | idx
    · simp only [Option.none_or]
      cases hP : P x k <;> simp [hP]
    · simp

/-- Uniform polynomial-time computability of `isSubtransversalWitnessBudgeted` in
`((I, T_bits), B)` with unary budget `B`. -/
theorem computableInPolyTime_isSubtransversalWitnessBudgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit)
      encodeOptBits (fun p : (FinHypergraph × List Bool) × ℕ ↦
        isSubtransversalWitnessBudgeted p.1.1 p.1.2 p.2) := by
  let encIT := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let enc := encodeProdList encIT unaryUnit
  let encI := encodeProdList enc unaryUnit
  let encStep := encodeProdList encI (id : List Bool → List Bool)
  have hpI : ComputableInPolyTime encI encIT
      (fun q : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hITIdx : ComputableInPolyTime encI
      (encodeProdList encIT unaryUnit)
      (fun q : ((FinHypergraph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2)) :=
    hpI.prodMk psnd
  have hcard : ComputableInPolyTime encIT unaryUnit
      (fun p : FinHypergraph × List Bool ↦ #(decodeFinsetBits p.1.1 p.2)) :=
    ((pfst.comp computableInPolyTime_numVertices_finHypergraph).prodMk psnd).comp
      computableInPolyTime_card_decodeFinsetBits
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : (FinHypergraph × List Bool) × ℕ ↦
        powCap (#p.1.1.2) #(decodeFinsetBits p.1.1.1 p.1.2) p.2) :=
    ((((pfst.comp pfst).comp computableInPolyTime_numEdges_finHypergraph).prodMk psnd).prodMk
      (pfst.comp hcard)).comp computableInPolyTime_powCap
  have hcomp : ComputableInPolyTime encI (id : List Bool → List Bool)
      (fun q ↦ critComplementBits q.1.1.1 q.1.1.2 q.2) :=
    hITIdx.comp computableInPolyTime_critComplementBits
  have hvalid : ComputableInPolyTime encI encodeBool
      (fun q ↦ isValidCritTuple q.1.1.1 q.1.1.2 q.2) :=
    (hITIdx.comp computableInPolyTime_isValidCritIndex).and
      (((hpI.comp pfst).prodMk hcomp).comp computableInPolyTime_isTransversalBits)
  have hwit : ComputableInPolyTime encI (id : List Bool → List Bool)
      (fun q ↦ shrinkTransversalBits q.1.1.1 (critComplementBits q.1.1.1 q.1.1.2 q.2)) :=
    ((hpI.comp pfst).prodMk hcomp).comp computableInPolyTime_shrinkTransversalBits
  let P : ((FinHypergraph × List Bool) × ℕ) → ℕ → Bool :=
    fun p idx ↦ isValidCritTuple p.1.1 p.1.2 idx
  let W : ((FinHypergraph × List Bool) × ℕ) → ℕ → List Bool :=
    fun p idx ↦ shrinkTransversalBits p.1.1 (critComplementBits p.1.1 p.1.2 idx)
  let step : (((FinHypergraph × List Bool) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    if q.2.headD false then q.2 else if P q.1.1 q.1.2 then true :: W q.1.1 q.1.2 else []
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD) psnd
      (ComputableInPolyTime.ite (pfst.comp hvalid)
        (((pconst true).prodMk (pfst.comp hwit)).comp computableInPolyTime_list_cons)
        (pconst []))
  have hiter := hbound.iterate_unary (pconst []) hstep (Polynomial.X + Polynomial.C 1)
    fun p j _ ↦ by
    rw [iterUnary_find_eq P W p j]
    rcases (List.range j).find? (P p) with _ | idx
    · simp
    · dsimp only [enc, encIT]
      simp only [List.length_cons, W, length_shrinkTransversalBits, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, length_encodeProdList, length_encodeFinHypergraph]
      omega
  refine (ComputableInPolyTime.ite (hiter.comp computableInPolyTime_list_headD)
    ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_some_optBits)
    (computableInPolyTime_none_optBits enc)).of_eq fun p ↦ ?_
  have hres : iterUnary step (fun _ ↦ []) p
      (powCap (#p.1.1.2) #(decodeFinsetBits p.1.1.1 p.1.2) p.2) =
      match (List.range (powCap (#p.1.1.2) #(decodeFinsetBits p.1.1.1 p.1.2) p.2)).find? (P p)
      with | none => [] | some idx => true :: W p idx :=
    iterUnary_find_eq P W p _
  dsimp only [Function.comp_apply]
  simp only [hres, isSubtransversalWitnessBudgeted_def]
  dsimp only [P]
  rcases (List.range (powCap (#p.1.1.2) #(decodeFinsetBits p.1.1.1 p.1.2) p.2)).find?
      (isValidCritTuple p.1.1 p.1.2) with _ | idx
  · rfl
  · rfl

/-- Fixed-`k` Boros–Gurvich–Hammer sub-transversal decision procedure on `I : FinHypergraph` and
`T_bits : List Bool` with budget `(#I.2 + 1) ^ k`. -/
def isSubtransversalCheck (k : ℕ) (I : FinHypergraph) (T_bits : List Bool) : Bool :=
  (isSubtransversalWitnessBudgeted I T_bits ((#I.2 + 1) ^ k)).isSome

lemma isSubtransversalCheck_def (k : ℕ) (I : FinHypergraph) (T_bits : List Bool) :
    isSubtransversalCheck k I T_bits =
      (isSubtransversalWitnessBudgeted I T_bits ((#I.2 + 1) ^ k)).isSome := rfl

/-- For every fixed `k : ℕ`, `isSubtransversalCheck k` is computable in polynomial time on
`FinHypergraph × List Bool`. -/
theorem computableInPolyTime_isSubtransversalCheck (k : ℕ) :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ isSubtransversalCheck k p.1 p.2) := by
  have hB : ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      unaryUnit (fun p : FinHypergraph × List Bool ↦ (#p.1.2 + 1) ^ k) :=
    ((pfst.comp computableInPolyTime_numEdges_finHypergraph).comp
      computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  exact (((computableInPolyTime_id _).prodMk hB).comp
    computableInPolyTime_isSubtransversalWitnessBudgeted).comp computableInPolyTime_isSome_optBits

/-- Correctness of `isSubtransversalCheck k`: whenever `#(decodeFinsetBits I.1 T_bits) ≤ k`,
`isSubtransversalCheck k I T_bits = true` if and only if `I.2.IsSubtransversal T`. -/
theorem isSubtransversalCheck_eq_true_iff {k : ℕ} {I : FinHypergraph} {T_bits : List Bool}
    (hTk : #(decodeFinsetBits I.1 T_bits) ≤ k) :
    isSubtransversalCheck k I T_bits = true ↔
      I.2.IsSubtransversal (decodeFinsetBits I.1 T_bits) := by
  have hpow : (#I.2) ^ #(decodeFinsetBits I.1 T_bits) ≤ (#I.2 + 1) ^ k :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hTk)
  exact isSubtransversalWitnessBudgeted_isSome_iff hpow

/-! ### Trace Subhypergraph Reduction (Lemma 7) -/

/-- Witness correspondence for the trace subhypergraph reduction: given `T ⊆ S` and
`V' := Finset.univ \ (S \ T)`, a subset `E` is an inclusion-minimal transversal of `G.trace V'`
containing `T` if and only if `E` is an inclusion-minimal transversal of `G` realizing `(T, S)`. -/
theorem isMinimalTransversal_trace_iff_realizesTrace
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {T S E : Finset V} (hTS : T ⊆ S) :
    (G.trace (Finset.univ \ (S \ T))).IsMinimalTransversal E ∧ T ⊆ E ↔
      G.IsMinimalTransversal E ∧ RealizesTrace E (T, S) := by
  rw [Finset.isMinimalTransversal_trace_iff, realizesTrace_iff, and_assoc, and_left_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hEV, hTE⟩
    ext x
    simp only [Finset.mem_inter]
    refine ⟨fun ⟨hxE, hxS⟩ ↦ ?_, fun hxT ↦ ⟨hTE hxT, hTS hxT⟩⟩
    by_contra hxT
    exact (Finset.mem_sdiff.mp (hEV hxE)).2 (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩)
  · intro hES
    dsimp only at hES
    refine ⟨fun x hxE ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩,
      hES ▸ Finset.inter_subset_left⟩
    intro hxs
    rw [Finset.mem_sdiff] at hxs
    exact hxs.2 (hES ▸ Finset.mem_inter.mpr ⟨hxE, hxs.1⟩)

/-- **Trace subhypergraph reduction**: for any trace pair `(T, S)` with `T ⊆ S`, `G` admits an
inclusion-minimal transversal realizing `(T, S)` if and only if `T` is a sub-transversal of
`G.trace (Finset.univ \ (S \ T))`. -/
theorem exists_isMinimalTransversal_realizesTrace_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {T S : Finset V} (hTS : T ⊆ S) :
    (∃ E ∈ G.transversalDual, RealizesTrace E (T, S)) ↔
      (G.trace (Finset.univ \ (S \ T))).IsSubtransversal T := by
  rw [Finset.isSubtransversal_iff]
  constructor
  · rintro ⟨E, hEd, hER⟩
    have hEmin := Finset.mem_transversalDual_iff.mp hEd
    have htr := (isMinimalTransversal_trace_iff_realizesTrace hTS).mpr ⟨hEmin, hER⟩
    exact ⟨E, Finset.mem_transversalDual_iff.mpr htr.1, htr.2⟩
  · rintro ⟨E, hEd, hTE⟩
    have hEmin := Finset.mem_transversalDual_iff.mp hEd
    have hG := (isMinimalTransversal_trace_iff_realizesTrace hTS).mp ⟨hEmin, hTE⟩
    exact ⟨E, Finset.mem_transversalDual_iff.mpr hG.1, hG.2⟩

/-! ### Polynomial-Time `$k$-Trace` Realizability Check (Corollary 8) -/

/-- Flattened raw bit-rows for `G.2.trace (Finset.univ \ (S \ T))`. -/
def traceRawBits (G : FinHypergraph) (T_bits S_bits : List Bool) : List Bool :=
  (List.range (#G.2 * G.1)).map fun idx ↦
    hyperedgeBit G (idx / G.1) (idx % G.1) &&
      (!(S_bits.getD (idx % G.1) false) || T_bits.getD (idx % G.1) false)

lemma traceRawBits_def (G : FinHypergraph) (T_bits S_bits : List Bool) :
    traceRawBits G T_bits S_bits =
      (List.range (#G.2 * G.1)).map fun idx ↦
        hyperedgeBit G (idx / G.1) (idx % G.1) &&
          (!(S_bits.getD (idx % G.1) false) || T_bits.getD (idx % G.1) false) := rfl

private lemma getD_traceRawBits_eq_true_iff {n : ℕ} {H : Finset (Finset (Fin n))}
    {T_bits S_bits : List Bool} {j : ℕ} (hj : j < #H) (i : Fin n) :
    (traceRawBits ⟨n, H⟩ T_bits S_bits).getD (j * n + i.1) false = true ↔
      i ∈ (sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj) ∧
        i ∈ Finset.univ \ (decodeFinsetBits n S_bits \ decodeFinsetBits n T_bits) := by
  have hidx : j * n + i.1 < #H * n := by
    have h1 : (j + 1) * n ≤ #H * n := Nat.mul_le_mul_right n hj
    rw [Nat.add_one_mul] at h1
    exact lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) h1
  have hdiv : (j * n + i.1) / n = j := by
    rw [Nat.mul_comm, Nat.mul_add_div i.pos, Nat.div_eq_of_lt i.2, Nat.add_zero]
  have hmod : (j * n + i.1) % n = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  rw [traceRawBits_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hidx])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some, hdiv, hmod,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and, mem_decodeFinsetBits_iff]
  rw [hyperedgeBit_eq_decide (I := ⟨n, H⟩) hj i, decide_eq_true_eq]
  tauto

/-- Canonical `FinHypergraph` encoding of the trace subhypergraph
`⟨G.1, G.2.trace (Finset.univ \ (S \ T))⟩`, constructed via `finHypergraphOfRawBits`. -/
def traceSubhypergraph (G : FinHypergraph) (T_bits S_bits : List Bool) : FinHypergraph :=
  finHypergraphOfRawBits G.1 (#G.2) (traceRawBits G T_bits S_bits)

lemma traceSubhypergraph_def (G : FinHypergraph) (T_bits S_bits : List Bool) :
    traceSubhypergraph G T_bits S_bits =
      finHypergraphOfRawBits G.1 (#G.2) (traceRawBits G T_bits S_bits) := rfl

/-- `traceSubhypergraph G T_bits S_bits` equals `⟨G.1, G.2.trace (Finset.univ \ (S \ T))⟩`. -/
theorem traceSubhypergraph_eq (G : FinHypergraph) (T_bits S_bits : List Bool) :
    traceSubhypergraph G T_bits S_bits =
      ⟨G.1, G.2.trace
        (Finset.univ \ (decodeFinsetBits G.1 S_bits \ decodeFinsetBits G.1 T_bits))⟩ := by
  rcases G with ⟨n, H⟩
  rw [traceSubhypergraph_def]
  have hsnd : (finHypergraphOfRawBits n (#H) (traceRawBits ⟨n, H⟩ T_bits S_bits)).2 =
      H.trace (Finset.univ \ (decodeFinsetBits n S_bits \ decodeFinsetBits n T_bits)) := by
    refine Finset.ext fun (E : Finset (Fin n)) ↦
      (@mem_finHypergraphOfRawBits_snd_iff_getD n (#H)
        (traceRawBits ⟨n, H⟩ T_bits S_bits) E).trans (Iff.trans ?_ Finset.mem_trace.symm)
    constructor
    · rintro ⟨j, hj, hbit⟩
      refine ⟨(sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj),
        mem_sortedHyperedges_iff.mp (List.getElem_mem _), Finset.ext fun i ↦ ?_⟩
      rw [Finset.mem_inter, hbit i, getD_traceRawBits_eq_true_iff hj i, and_comm]
    · rintro ⟨F, hFH, rfl⟩
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hFH)
      have hj : j < #H := by rwa [← length_sortedHyperedges]
      exact ⟨j, hj, fun i ↦ Finset.mem_inter.trans
        (and_comm.trans (getD_traceRawBits_eq_true_iff hj i).symm)⟩
  exact Sigma.ext (finHypergraphOfRawBits_fst _ _ _) (heq_of_eq hsnd)

/-- Constructing `traceSubhypergraph G T_bits S_bits` is computable in polynomial time. -/
theorem computableInPolyTime_traceSubhypergraph :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      encodeFinHypergraph (fun p ↦ traceSubhypergraph p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList encodeFinHypergraph
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let encI := encodeProdList enc unaryUnit
  have hG : ComputableInPolyTime enc encodeFinHypergraph (fun p ↦ p.1) := pfst
  have hn := hG.comp computableInPolyTime_numVertices_finHypergraph
  have hm := hG.comp computableInPolyTime_numEdges_finHypergraph
  have hGI : ComputableInPolyTime encI encodeFinHypergraph
      (fun q : (FinHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hnI := hGI.comp computableInPolyTime_numVertices_finHypergraph
  have hTI : ComputableInPolyTime encI id
      (fun q : (FinHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.2.1) :=
    (pfst.comp psnd).comp pfst
  have hSI : ComputableInPolyTime encI id
      (fun q : (FinHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.2.2) :=
    (pfst.comp psnd).comp psnd
  have hraw : ComputableInPolyTime enc id (fun p ↦ traceRawBits p.1 p.2.1 p.2.2) :=
    (pmul hm hn).build_bool_list
      ((((hGI.prodMk (pdiv psnd hnI)).prodMk (pmod psnd hnI)).comp
          computableInPolyTime_hyperedgeBit).and
        ((pgetD hSI (pmod psnd hnI)).not.or (pgetD hTI (pmod psnd hnI))))
  exact ((hn.prodMk hm).prodMk hraw).comp computableInPolyTime_finHypergraphOfRawBits

/-- Budgeted witness-returning check for whether `G` admits an inclusion-minimal transversal
realizing `(decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits)`. -/
def traceCheckWitnessBudgeted (G : FinHypergraph) (T_bits S_bits : List Bool) (B : ℕ) :
    Option (List Bool) :=
  isSubtransversalWitnessBudgeted (traceSubhypergraph G T_bits S_bits) T_bits B

lemma traceCheckWitnessBudgeted_def (G : FinHypergraph) (T_bits S_bits : List Bool) (B : ℕ) :
    traceCheckWitnessBudgeted G T_bits S_bits B =
      isSubtransversalWitnessBudgeted (traceSubhypergraph G T_bits S_bits) T_bits B := rfl

/-- Unconditional soundness of `traceCheckWitnessBudgeted` for every budget `B : ℕ`: whenever
`T ⊆ S` and `traceCheckWitnessBudgeted G T_bits S_bits B = some E_bits`, `E_bits` decodes to an
inclusion-minimal transversal of `G.2` realizing `(T, S)`. -/
theorem traceCheckWitnessBudgeted_eq_some_implies
    {G : FinHypergraph} {T_bits S_bits : List Bool} {B : ℕ} {E_bits : List Bool}
    (hTS : decodeFinsetBits G.1 T_bits ⊆ decodeFinsetBits G.1 S_bits)
    (h : traceCheckWitnessBudgeted G T_bits S_bits B = some E_bits) :
    G.2.IsMinimalTransversal (decodeFinsetBits G.1 E_bits) ∧
      RealizesTrace (decodeFinsetBits G.1 E_bits)
        (decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits) := by
  rw [traceCheckWitnessBudgeted_def] at h
  obtain ⟨hmin, hTE, _⟩ := isSubtransversalWitnessBudgeted_eq_some_implies h
  rw [traceSubhypergraph_eq] at hmin
  exact (isMinimalTransversal_trace_iff_realizesTrace hTS).mp ⟨hmin, hTE⟩

/-- Completeness and soundness of `traceCheckWitnessBudgeted` under `T ⊆ S` and
`(#G.2) ^ #T ≤ B`. -/
theorem traceCheckWitnessBudgeted_isSome_iff
    {G : FinHypergraph} {T_bits S_bits : List Bool} {B : ℕ}
    (hTS : decodeFinsetBits G.1 T_bits ⊆ decodeFinsetBits G.1 S_bits)
    (hB : (#G.2) ^ #(decodeFinsetBits G.1 T_bits) ≤ B) :
    (traceCheckWitnessBudgeted G T_bits S_bits B).isSome = true ↔
      ∃ E ∈ G.2.transversalDual,
        RealizesTrace E (decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits) := by
  rw [traceCheckWitnessBudgeted_def, exists_isMinimalTransversal_realizesTrace_iff hTS,
    traceSubhypergraph_eq]
  have htr : #(G.2.trace
      (Finset.univ \ (decodeFinsetBits G.1 S_bits \ decodeFinsetBits G.1 T_bits))) ^
      #(decodeFinsetBits G.1 T_bits) ≤ B :=
    (Nat.pow_le_pow_left (Finset.card_trace_le_card _ _) _).trans hB
  exact isSubtransversalWitnessBudgeted_isSome_iff htr

/-- Budget invariance of `isSubtransversalWitnessBudgeted` once `(#I.2) ^ #T ≤ B₁, B₂`. -/
theorem isSubtransversalWitnessBudgeted_eq_of_pow_le {I : FinHypergraph} {T_bits : List Bool}
    {B₁ B₂ : ℕ} (h1 : (#I.2) ^ #(decodeFinsetBits I.1 T_bits) ≤ B₁)
    (h2 : (#I.2) ^ #(decodeFinsetBits I.1 T_bits) ≤ B₂) :
    isSubtransversalWitnessBudgeted I T_bits B₁ =
      isSubtransversalWitnessBudgeted I T_bits B₂ := by
  rw [isSubtransversalWitnessBudgeted_def, isSubtransversalWitnessBudgeted_def,
    powCap_eq_min_pow, powCap_eq_min_pow, min_eq_left (h1.trans (Nat.le_succ _)),
    min_eq_left (h2.trans (Nat.le_succ _))]

/-- Budget invariance of `traceCheckWitnessBudgeted` once `(#G.2) ^ #T ≤ B₁, B₂`. -/
theorem traceCheckWitnessBudgeted_eq_of_pow_le {G : FinHypergraph} {T_bits S_bits : List Bool}
    {B₁ B₂ : ℕ} (h1 : (#G.2) ^ #(decodeFinsetBits G.1 T_bits) ≤ B₁)
    (h2 : (#G.2) ^ #(decodeFinsetBits G.1 T_bits) ≤ B₂) :
    traceCheckWitnessBudgeted G T_bits S_bits B₁ =
      traceCheckWitnessBudgeted G T_bits S_bits B₂ := by
  rw [traceCheckWitnessBudgeted_def, traceCheckWitnessBudgeted_def]
  have htr : #(traceSubhypergraph G T_bits S_bits).2 ^
      #(decodeFinsetBits (traceSubhypergraph G T_bits S_bits).1 T_bits) ≤
      (#G.2) ^ #(decodeFinsetBits G.1 T_bits) := by
    rw [traceSubhypergraph_eq]
    exact Nat.pow_le_pow_left (Finset.card_trace_le_card _ _) _
  exact isSubtransversalWitnessBudgeted_eq_of_pow_le (htr.trans h1) (htr.trans h2)

/-- Uniform polynomial-time computability of `traceCheckWitnessBudgeted` in `((G, (T_bits,
S_bits)), B)` with unary `B`. -/
theorem computableInPolyTime_traceCheckWitnessBudgeted :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList encodeFinHypergraph
          (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
        unaryUnit)
      encodeOptBits (fun p : (FinHypergraph × (List Bool × List Bool)) × ℕ ↦
        traceCheckWitnessBudgeted p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  (((pfst.comp computableInPolyTime_traceSubhypergraph).prodMk
    ((pfst.comp psnd).comp pfst)).prodMk psnd).comp
    computableInPolyTime_isSubtransversalWitnessBudgeted

/-- Fixed-`k` trace-realizability decision procedure on `(G, T_bits, S_bits)` with budget
`(#G.2 + 1) ^ k`. -/
def traceCheck (k : ℕ) (G : FinHypergraph) (T_bits S_bits : List Bool) : Bool :=
  (traceCheckWitnessBudgeted G T_bits S_bits ((#G.2 + 1) ^ k)).isSome

lemma traceCheck_def (k : ℕ) (G : FinHypergraph) (T_bits S_bits : List Bool) :
    traceCheck k G T_bits S_bits =
      (traceCheckWitnessBudgeted G T_bits S_bits ((#G.2 + 1) ^ k)).isSome := rfl

/-- For every fixed `k : ℕ`, `traceCheck k` is computable in polynomial time on
`FinHypergraph × (List Bool × List Bool)`. -/
theorem computableInPolyTime_traceCheck (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      encodeBool (fun p ↦ traceCheck k p.1 p.2.1 p.2.2) := by
  have hB : ComputableInPolyTime
      (encodeProdList encodeFinHypergraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      unaryUnit (fun p : FinHypergraph × (List Bool × List Bool) ↦ (#p.1.2 + 1) ^ k) :=
    ((pfst.comp computableInPolyTime_numEdges_finHypergraph).comp
      computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  exact (((computableInPolyTime_id _).prodMk hB).comp
    computableInPolyTime_traceCheckWitnessBudgeted).comp computableInPolyTime_isSome_optBits

/-- Correctness of `traceCheck k`: whenever `T ⊆ S` and `#T ≤ k`, `traceCheck k G T_bits S_bits =
true` if and only if some minimal transversal of `G.2` realizes `(T, S)`. -/
theorem traceCheck_eq_true_iff {k : ℕ} {G : FinHypergraph} {T_bits S_bits : List Bool}
    (hTS : decodeFinsetBits G.1 T_bits ⊆ decodeFinsetBits G.1 S_bits)
    (hTk : #(decodeFinsetBits G.1 T_bits) ≤ k) :
    traceCheck k G T_bits S_bits = true ↔
      ∃ E ∈ G.2.transversalDual,
        RealizesTrace E (decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits) := by
  have hpow : (#G.2) ^ #(decodeFinsetBits G.1 T_bits) ≤ (#G.2 + 1) ^ k :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hTk)
  exact traceCheckWitnessBudgeted_isSome_iff hTS hpow

/-- Specialization of `traceCheck_eq_true_iff` to any `$k$-trace` `(T, S)`. -/
theorem traceCheck_eq_true_iff_of_isKTrace {k : ℕ} {G : FinHypergraph} {T_bits S_bits : List Bool}
    (hK : IsKTrace k (decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits)) :
    traceCheck k G T_bits S_bits = true ↔
      ∃ E ∈ G.2.transversalDual,
        RealizesTrace E (decodeFinsetBits G.1 T_bits, decodeFinsetBits G.1 S_bits) := by
  rw [isKTrace_iff] at hK
  exact traceCheck_eq_true_iff hK.1 ((Finset.card_le_card hK.1).trans_eq hK.2)

end Papers.arxiv_2407_00694
