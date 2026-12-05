module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.GeneralList
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Per-Iteration Multi-Tape Polynomial-Time Certificates (`arxiv-2411.01810`)

This module certifies multi-tape Turing-machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for all primitive matrix/list/option combinators,
validity predicates, and a single iteration `findSolutionStepList k` of Algorithm 2
(`FindSolution`).

## Main results

* `Papers.«arxiv-2411.01810».findSolutionStepList_polyTime`: every single iteration
  `findSolutionStepList k` is computable in polynomial time for every fixed `k : ℕ`.
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encRat encUnary encBool

/-! ### Reusable fixed-list fold and primitive polynomial-time certificates -/

section StepPolyCerts

/-- Binary tape encoding for `ℚ` valuation matrices (`List (List ℚ)`). -/
abbrev encMat : List (List ℚ) ↪ List Bool := encList (encList encRat)

/-- Binary tape encoding for list-represented algorithm states `(owner, prices)`. -/
abbrev encState : (List ℕ × List ℚ) ↪ List Bool :=
  encPair (encList encUnary) (encList encRat)

theorem length_encState (st : List ℕ × List ℚ) :
    (encState st).length = 2 * (encList encUnary st.1).length + 1 + (encList encRat st.2).length :=
  length_encPair st

/-- Input pair `(mat, state)` for a single `FindSolution` step. -/
abbrev StepIn := List (List ℚ) × (List ℕ × List ℚ)

/-- Binary tape encoding for `StepIn`. -/
abbrev encStepIn : StepIn ↪ List Bool := encPair encMat encState

private abbrev MState := ℕ × (List ℕ × List ℚ)
private abbrev encMState : MState ↪ List Bool := encPair encUnary encState
private abbrev MStepIn := ℕ × StepIn
private abbrev encMStepIn : MStepIn ↪ List Bool := encPair encUnary encStepIn

/-- Polynomial-time closure of `List.foldl` over a compile-time constant list `l`. -/
theorem foldlConst {α β ι : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    (l : List ι) {init : α → β} {step : α → β → ι → β}
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ∀ i ∈ l, ComputableInPolyTime (fun p : α × β => step p.1 p.2 i)
      (encPair encIn encB) encB) :
    ComputableInPolyTime (fun x => l.foldl (step x) (init x)) encIn encB := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    exact ih ((hstep a List.mem_cons_self).comp (id'.prod hinit))
      (fun i hi => hstep i (List.mem_cons_of_mem a hi))

private theorem iterateConst {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {step : α → β → β} (hstep : ComputableInPolyTime (fun p : α × β => step p.1 p.2)
      (encPair encIn encB) encB)
    {init : α → β} (hinit : ComputableInPolyTime init encIn encB) :
    ∀ t : ℕ, ComputableInPolyTime (fun x => (step x)^[t] (init x)) encIn encB
  | 0 => hinit
  | t + 1 => by
    have ih := iterateConst hstep hinit t
    simpa only [Function.iterate_succ_apply', Function.comp_def] using hstep.comp (id'.prod ih)

/-- Any element's encoding length is bounded by its containing list's encoding length. -/
theorem elem_enc_le_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  have h1 := List.single_le_sum (fun x _ => Nat.zero_le x) (enc a).length
    (List.mem_map_of_mem (f := fun x => (enc x).length) ha)
  exact h1.trans (sum_length_le_length_encList enc l)

/-- A list's length is bounded by its `encList` tape length. -/
theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Upper bound on `encList` tape length from a uniform element-encoding length bound `B`. -/
theorem length_encList_bound {α : Type} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hB a List.mem_cons_self
    have hl := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
    omega

/-- Composition-form `List.getD` rule for unary `ℕ` lists (supports runtime defaults). -/
@[local fun_prop]
theorem listGetD_unary' {α : Type} {encIn : α ↪ List Bool}
    {l : α → List ℕ} {idx d : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encUnary := by
  have h : ComputableInPolyTime (fun x => ((l x)[idx x]?).getD (d x)) encIn encUnary :=
    (optionGetD encUnary).comp ((ComputableInPolyTime.getElem? hl hi).prod hd)
  exact h.of_enc_eq fun x => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm

/-- Composition-form `List.getD` rule for `ℚ` lists. -/
@[local fun_prop]
theorem listGetD_rat' {α : Type} {encIn : α ↪ List Bool}
    {l : α → List ℚ} {idx : α → ℕ} (d : ℚ)
    (hl : ComputableInPolyTime l encIn (encList encRat))
    (hi : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) encIn encRat :=
  (listGetD (encA := encRat) d).comp (hl.prod hi)

/-- Composition-form `Option.some` rule for `ℚ`. -/
@[local fun_prop]
theorem optionSome_rat' {α : Type} {encIn : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat) :
    ComputableInPolyTime (fun x => some (f x)) encIn (encOption encRat) :=
  (optionSome encRat).comp hf

/-- Composition-form `Option.getD` rule for `ℚ`. -/
@[local fun_prop]
theorem optionGetD_rat' {α : Type} {encIn : α ↪ List Bool}
    {o : α → Option ℚ} (d : ℚ)
    (ho : ComputableInPolyTime o encIn (encOption encRat)) :
    ComputableInPolyTime (fun x => (o x).getD d) encIn encRat :=
  (optionGetD encRat).comp (ho.prod (const d))

/-- Composition-form `Option.getD` rule for unary `ℕ`. -/
@[local fun_prop]
theorem optionGetD_unary' {α : Type} {encIn : α ↪ List Bool}
    {o : α → Option ℕ} (d : ℕ)
    (ho : ComputableInPolyTime o encIn (encOption encUnary)) :
    ComputableInPolyTime (fun x => (o x).getD d) encIn encUnary :=
  (optionGetD encUnary).comp (ho.prod (const d))

/-- Composition-form truncated subtraction rule for unary `ℕ`. -/
@[local fun_prop]
theorem unary_sub' {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x - b x) encIn encUnary :=
  unary_sub.comp (ha.prod hb)

/-- Composition-form `min` rule for unary `ℕ`. -/
@[local fun_prop]
theorem unary_min' {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encUnary :=
  unary_min.comp (ha.prod hb)

/-- Polynomial-time certificate for `matNumGoods`. -/
theorem matNumGoods_polyTime :
    ComputableInPolyTime matNumGoods encMat encUnary := by
  change ComputableInPolyTime (fun mat => matNumGoods mat) encMat encUnary
  simp only [matNumGoods_eq_headD]
  fun_prop

/-- Composition-form polynomial-time certificate for `matNumGoods`. -/
@[local fun_prop]
theorem matNumGoods_polyTime' {α : Type} {encIn : α ↪ List Bool} {m : α → List (List ℚ)}
    (hm : ComputableInPolyTime m encIn encMat) :
    ComputableInPolyTime (fun x => matNumGoods (m x)) encIn encUnary :=
  matNumGoods_polyTime.comp hm

attribute [local irreducible] matNumGoods

/-- Polynomial-time certificate for `matGet`. -/
@[local fun_prop]
theorem matGet_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → List (List ℚ)} {i g : α → ℕ}
    (hm : ComputableInPolyTime m encIn encMat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => matGet (m x) (i x) (g x)) encIn encRat := by
  simp only [matGet_eq_getD]
  fun_prop

attribute [local irreducible] matGet

/-- Polynomial-time certificate for `ratListSum`. -/
theorem ratListSum_polyTime :
    ComputableInPolyTime ratListSum (encList encRat) encRat := by
  change ComputableInPolyTime (fun l => ratListSum l) (encList encRat) encRat
  simp only [ratListSum_eq_foldl]
  refine (foldl_spec (encIn := encList encRat) (encA := encRat) (encL := encList encRat)
    (encB := encRat) (list := id) (init := fun _ => (0 : ℚ)) (step := fun a b => a + b)
    id' (const 0) rat_add
    (fun _ consumed acc => acc = consumed.sum)
    (fun _ => rfl)
    (fun _ consumed acc v _ h => by simp [h])
    (size := fun l => 3 * ((encList encRat l).length + 1) * ((encList encRat l).length + 1) + 6)
    ((((PolyBounded.const 3).mul (PolyBounded.self.add (.const 1))).mul
      (PolyBounded.self.add (.const 1))).add (.const 6))
    (fun l consumed acc hpre hacc => ?_)).1
  subst hacc
  have hmem : ∀ q ∈ consumed, (encRat q).length ≤ (encList encRat l).length := fun q hq =>
    elem_enc_le_encList encRat (hpre.subset hq)
  have hlen := length_encRat_listSum_le consumed hmem
  have hcl : consumed.length ≤ (encList encRat l).length :=
    hpre.length_le.trans (length_le_encList encRat l)
  have hmul : 3 * (consumed.length + 1) * ((encList encRat l).length + 1) ≤
      3 * ((encList encRat l).length + 1) * ((encList encRat l).length + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hcl 1))
  omega

/-- Composition-form polynomial-time certificate for `ratListSum`. -/
@[local fun_prop]
theorem ratListSum_polyTime' {α : Type} {encIn : α ↪ List Bool} {l : α → List ℚ}
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun x => ratListSum (l x)) encIn encRat :=
  ratListSum_polyTime.comp hl

attribute [local irreducible] ratListSum

/-- Polynomial-time certificate for `optMin`. -/
theorem optMin_polyTime :
    ComputableInPolyTime (fun p : Option ℚ × Option ℚ => optMin p.1 p.2)
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
  have h : ComputableInPolyTime
      (fun p : Option ℚ × Option ℚ =>
        p.1.elim p.2 fun x =>
          p.2.elim (some x) fun y => some (if decide (x ≤ y) then x else y))
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
    fun_prop
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg (encOption encRat) ?_
  cases a <;> cases b <;> simp [optMin_eq_match]

/-- Composition-form polynomial-time certificate for `optMin`. -/
@[local fun_prop]
theorem optMin_polyTime' {α : Type} {encIn : α ↪ List Bool} {a b : α → Option ℚ}
    (ha : ComputableInPolyTime a encIn (encOption encRat))
    (hb : ComputableInPolyTime b encIn (encOption encRat)) :
    ComputableInPolyTime (fun x => optMin (a x) (b x)) encIn (encOption encRat) :=
  optMin_polyTime.comp (ha.prod hb)

attribute [local irreducible] optMin

/-- Polynomial-time certificate for `optMax`. -/
theorem optMax_polyTime :
    ComputableInPolyTime (fun p : Option ℚ × Option ℚ => optMax p.1 p.2)
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
  have h : ComputableInPolyTime
      (fun p : Option ℚ × Option ℚ =>
        p.1.elim p.2 fun x =>
          p.2.elim (some x) fun y => some (if decide (x ≤ y) then y else x))
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
    fun_prop
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg (encOption encRat) ?_
  cases a <;> cases b <;> simp [optMax_eq_match]

/-- Composition-form polynomial-time certificate for `optMax`. -/
@[local fun_prop]
theorem optMax_polyTime' {α : Type} {encIn : α ↪ List Bool} {a b : α → Option ℚ}
    (ha : ComputableInPolyTime a encIn (encOption encRat))
    (hb : ComputableInPolyTime b encIn (encOption encRat)) :
    ComputableInPolyTime (fun x => optMax (a x) (b x)) encIn (encOption encRat) :=
  optMax_polyTime.comp (ha.prod hb)

attribute [local irreducible] optMax

/-- Polynomial-time certificate for `optMinFold`. -/
theorem optMinFold_polyTime :
    ComputableInPolyTime optMinFold (encList (encOption encRat)) (encOption encRat) := by
  change ComputableInPolyTime (fun l => optMinFold l)
    (encList (encOption encRat)) (encOption encRat)
  simp only [optMinFold_eq_foldl]
  refine (foldl_spec (encIn := encList (encOption encRat)) (encA := encOption encRat)
    (encL := encList (encOption encRat)) (encB := encOption encRat)
    (list := id) (init := fun _ => none) (step := optMin)
    id' (const none) optMin_polyTime
    (fun _ consumed acc => acc = none ∨ acc ∈ consumed)
    (fun _ => Or.inl rfl)
    (fun _ consumed acc v _ h => by
      rcases optMin_mem_or acc v with h1 | h2
      · rw [h1]; exact h.imp_right (fun hm => List.mem_append_left _ hm)
      · rw [h2]; exact Or.inr (List.mem_append_right _ List.mem_cons_self))
    (size := fun l => (encList (encOption encRat) l).length + (encOption encRat none).length)
    (PolyBounded.self.add (.const _))
    (fun l consumed acc hpre h => ?_)).1
  rcases h with rfl | hmem
  · exact Nat.le_add_left _ _
  · exact (elem_enc_le_encList (encOption encRat) (hpre.subset hmem)).trans (Nat.le_add_right _ _)

/-- Composition-form polynomial-time certificate for `optMinFold`. -/
@[local fun_prop]
theorem optMinFold_polyTime' {α : Type} {encIn : α ↪ List Bool} {l : α → List (Option ℚ)}
    (hl : ComputableInPolyTime l encIn (encList (encOption encRat))) :
    ComputableInPolyTime (fun x => optMinFold (l x)) encIn (encOption encRat) :=
  optMinFold_polyTime.comp hl

attribute [local irreducible] optMinFold

/-- Polynomial-time certificate for `optMaxFold`. -/
theorem optMaxFold_polyTime :
    ComputableInPolyTime optMaxFold (encList (encOption encRat)) (encOption encRat) := by
  change ComputableInPolyTime (fun l => optMaxFold l)
    (encList (encOption encRat)) (encOption encRat)
  simp only [optMaxFold_eq_foldl]
  refine (foldl_spec (encIn := encList (encOption encRat)) (encA := encOption encRat)
    (encL := encList (encOption encRat)) (encB := encOption encRat)
    (list := id) (init := fun _ => none) (step := optMax)
    id' (const none) optMax_polyTime
    (fun _ consumed acc => acc = none ∨ acc ∈ consumed)
    (fun _ => Or.inl rfl)
    (fun _ consumed acc v _ h => by
      rcases optMax_mem_or acc v with h1 | h2
      · rw [h1]; exact h.imp_right (fun hm => List.mem_append_left _ hm)
      · rw [h2]; exact Or.inr (List.mem_append_right _ List.mem_cons_self))
    (size := fun l => (encList (encOption encRat) l).length + (encOption encRat none).length)
    (PolyBounded.self.add (.const _))
    (fun l consumed acc hpre h => ?_)).1
  rcases h with rfl | hmem
  · exact Nat.le_add_left _ _
  · exact (elem_enc_le_encList (encOption encRat) (hpre.subset hmem)).trans (Nat.le_add_right _ _)

/-- Composition-form polynomial-time certificate for `optMaxFold`. -/
@[local fun_prop]
theorem optMaxFold_polyTime' {α : Type} {encIn : α ↪ List Bool} {l : α → List (Option ℚ)}
    (hl : ComputableInPolyTime l encIn (encList (encOption encRat))) :
    ComputableInPolyTime (fun x => optMaxFold (l x)) encIn (encOption encRat) :=
  optMaxFold_polyTime.comp hl

attribute [local irreducible] optMaxFold

/-- Polynomial-time closure of `List.all` over a compile-time constant list `l`. -/
theorem allConst_poly {α : Type} {ι : Type*} {encIn : α ↪ List Bool} (l : List ι)
    {test : α → ι → Bool}
    (htest : ∀ i ∈ l, ComputableInPolyTime (fun x => test x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (test x)) encIn encBool := by
  induction l with
  | nil => exact const true
  | cons a l ih =>
    have h1 := htest a List.mem_cons_self
    have h2 := ih fun i hi => htest i (List.mem_cons_of_mem a hi)
    have h := bool_and.comp (h1.prod h2)
    simpa only [List.all_cons, Function.comp_def] using h

/-- Polynomial-time certificate for `isValidMatrixB n`. -/
theorem isValidMatrixB_polyTime (n : ℕ) :
    ComputableInPolyTime (isValidMatrixB n) encMat encBool := by
  change ComputableInPolyTime (fun mat => isValidMatrixB n mat) encMat encBool
  simp only [isValidMatrixB_eq_and]
  have h1 : ComputableInPolyTime (fun mat : List (List ℚ) => mat.length == n) encMat encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun mat : List (List ℚ) => mat.all fun row =>
        (row.length == matNumGoods mat) && row.all fun q => decide (0 ≤ q)) encMat encBool := by
    refine allWith (test := fun p : List (List ℚ) × List ℚ =>
      (p.2.length == matNumGoods p.1) && p.2.all fun q => decide (0 ≤ q)) ?_ id' id'
    have hrow : ComputableInPolyTime
        (fun p : List (List ℚ) × List ℚ => p.2.all fun q => decide (0 ≤ q))
        (encPair encMat (encList encRat)) encBool :=
      allWith (encP := encBool) (test := fun p : Bool × ℚ => decide (0 ≤ p.2))
        (rat_le' (const 0) (snd encBool encRat)) (const true) (snd _ _)
    fun_prop
  fun_prop

/-- Polynomial-time certificate for `isValidPrefixHallB k`. -/
theorem isValidPrefixHallB_polyTime (k : ℕ) :
    ComputableInPolyTime (isValidPrefixHallB k) encMat encBool := by
  change ComputableInPolyTime (fun mat => isValidPrefixHallB k mat) encMat encBool
  simp only [isValidPrefixHallB_eq_and]
  have h1 : ComputableInPolyTime (fun mat : List (List ℚ) => decide (k ≤ mat.length))
      encMat encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun mat : List (List ℚ) => mat.all fun row =>
        (row.length == matNumGoods mat) && row.all fun q => decide (0 ≤ q)) encMat encBool := by
    refine allWith (test := fun p : List (List ℚ) × List ℚ =>
      (p.2.length == matNumGoods p.1) && p.2.all fun q => decide (0 ≤ q)) ?_ id' id'
    have hrow : ComputableInPolyTime
        (fun p : List (List ℚ) × List ℚ => p.2.all fun q => decide (0 ≤ q))
        (encPair encMat (encList encRat)) encBool :=
      allWith (encP := encBool) (test := fun p : Bool × ℚ => decide (0 ≤ p.2))
        (rat_le' (const 0) (snd encBool encRat)) (const true) (snd _ _)
    fun_prop
  have h3 : ComputableInPolyTime
      (fun mat : List (List ℚ) => (List.range k).sublists.all fun S =>
        decide (S.length ≤ (List.range (matNumGoods mat)).countP fun g =>
          S.any fun i => decide (0 < matGet mat i g))) encMat encBool := by
    refine allConst_poly (List.range k).sublists fun S _ => ?_
    have hcnt : ComputableInPolyTime
        (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).countP fun g =>
          S.any fun i => decide (0 < matGet mat i g)) encMat encUnary := by
      refine countPWithInput (by fun_prop) ?_
      exact anyConst S fun i _ => by fun_prop
    fun_prop
  fun_prop

/-- Polynomial-time certificate for `isValidHallMatrixB n`. -/
theorem isValidHallMatrixB_polyTime (n : ℕ) :
    ComputableInPolyTime (isValidHallMatrixB n) encMat encBool := by
  change ComputableInPolyTime (fun mat => isValidHallMatrixB n mat) encMat encBool
  simp only [isValidHallMatrixB_eq_and]
  have h1 := isValidMatrixB_polyTime n
  have h2 : ComputableInPolyTime
      (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).all fun g =>
        (List.range n).any fun i => decide (0 < matGet mat i g)) encMat encBool := by
    refine allWith (test := fun p : List (List ℚ) × ℕ =>
      (List.range n).any fun i => decide (0 < matGet p.1 i p.2)) ?_ id' (by fun_prop)
    exact anyConst (List.range n) fun i _ => by fun_prop
  have h3 : ComputableInPolyTime
      (fun mat : List (List ℚ) => (List.range n).sublists.all fun S =>
        decide (S.length ≤ (List.range (matNumGoods mat)).countP fun g =>
          S.any fun i => decide (0 < matGet mat i g))) encMat encBool := by
    refine allConst_poly (List.range n).sublists fun S _ => ?_
    have hcnt : ComputableInPolyTime
        (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).countP fun g =>
          S.any fun i => decide (0 < matGet mat i g)) encMat encUnary := by
      refine countPWithInput (by fun_prop) ?_
      exact anyConst S fun i _ => by fun_prop
    fun_prop
  fun_prop

/-! ### Polynomial-time certificate for `findSolutionStepList k` -/

private theorem spendingList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState × ℕ => spendingList k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMState encUnary) encRat := by
  simp only [spendingList_eq_sum]
  fun_prop

@[local fun_prop]
private theorem spendingList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => spendingList k (m x) (o x) (pr x) (i x)) encIn encRat :=
  (spendingList_polyTime k).comp ((hm.prod (ho.prod hpr)).prod hi)

attribute [local irreducible] spendingList

private theorem maxBundlePriceList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState × ℕ => maxBundlePriceList k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMState encUnary) (encOption encRat) := by
  simp only [maxBundlePriceList_eq_fold]
  fun_prop

attribute [local irreducible] maxBundlePriceList

private theorem hatPriceList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState × ℕ => hatPriceList k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMState encUnary) encRat := by
  have h : ComputableInPolyTime
      (fun p : MState × ℕ =>
        (maxBundlePriceList k p.1.1 p.1.2.1 p.1.2.2 p.2).elim (0 : ℚ) fun mx =>
          spendingList k p.1.1 p.1.2.1 p.1.2.2 p.2 - mx)
      (encPair encMState encUnary) encRat :=
    optionElimWithInput (maxBundlePriceList_polyTime k) (const 0)
      (rat_sub' ((spendingList_polyTime k).comp (fst _ _)) (snd _ _))
  refine h.of_enc_eq fun p => congrArg encRat ?_
  simp only [hatPriceList_eq_match]
  cases maxBundlePriceList k p.1.1 p.1.2.1 p.1.2.2 p.2 <;> rfl

@[local fun_prop]
private theorem hatPriceList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => hatPriceList k (m x) (o x) (pr x) (i x)) encIn encRat :=
  (hatPriceList_polyTime k).comp ((hm.prod (ho.prod hpr)).prod hi)

attribute [local irreducible] hatPriceList

private theorem minSpendingList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState => minSpendingList k p.1 p.2.1 p.2.2)
      encMState encRat := by
  simp only [minSpendingList_eq_getD]
  have hm : ComputableInPolyTime
      (fun p : MState => (List.range k).map fun i => some (spendingList k p.1 p.2.1 p.2.2 i))
      encMState (encList (encOption encRat)) :=
    mapConst (List.range k) fun i _ => by fun_prop
  exact optionGetD_rat' 0 (optMinFold_polyTime' hm)

@[local fun_prop]
private theorem minSpendingList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat)) :
    ComputableInPolyTime (fun x => minSpendingList k (m x) (o x) (pr x)) encIn encRat :=
  (minSpendingList_polyTime k).comp (hm.prod (ho.prod hpr))

attribute [local irreducible] minSpendingList

private theorem maxViolationList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState => maxViolationList k p.1 p.2.1 p.2.2)
      encMState encRat := by
  simp only [maxViolationList_eq_getD]
  have hm : ComputableInPolyTime
      (fun p : MState => (List.range k).map fun i => some (hatPriceList k p.1 p.2.1 p.2.2 i))
      encMState (encList (encOption encRat)) :=
    mapConst (List.range k) fun i _ => by fun_prop
  exact optionGetD_rat' 0 (optMaxFold_polyTime' hm)

@[local fun_prop]
private theorem maxViolationList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat)) :
    ComputableInPolyTime (fun x => maxViolationList k (m x) (o x) (pr x)) encIn encRat :=
  (maxViolationList_polyTime k).comp (hm.prod (ho.prod hpr))

attribute [local irreducible] maxViolationList

private theorem inMinSpenderList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState × ℕ => inMinSpenderList k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMState encUnary) encBool := by
  simp only [inMinSpenderList_eq_decide]
  fun_prop

@[local fun_prop]
private theorem inMinSpenderList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => inMinSpenderList k (m x) (o x) (pr x) (i x)) encIn encBool :=
  (inMinSpenderList_polyTime k).comp ((hm.prod (ho.prod hpr)).prod hi)

attribute [local irreducible] inMinSpenderList

private theorem inMaxViolatorList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MState × ℕ => inMaxViolatorList k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMState encUnary) encBool := by
  simp only [inMaxViolatorList_eq_decide]
  fun_prop

@[local fun_prop]
private theorem inMaxViolatorList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {o : α → List ℕ} {pr : α → List ℚ} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => inMaxViolatorList k (m x) (o x) (pr x) (i x)) encIn encBool :=
  (inMaxViolatorList_polyTime k).comp ((hm.prod (ho.prod hpr)).prod hi)

attribute [local irreducible] inMaxViolatorList

private theorem mbbRatioList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : MStepIn × ℕ => mbbRatioList k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair encMStepIn encUnary) encRat := by
  simp only [mbbRatioList_eq_getD]
  fun_prop

@[local fun_prop]
private theorem mbbRatioList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {mat : α → List (List ℚ)} {o : α → List ℕ} {pr : α → List ℚ} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn encMat)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime
      (fun x => mbbRatioList k (m x) (mat x) (o x) (pr x) (i x)) encIn encRat :=
  (mbbRatioList_polyTime k).comp ((hm.prod (hmat.prod (ho.prod hpr))).prod hi)

attribute [local irreducible] mbbRatioList

private theorem inMbbSetList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : (MStepIn × ℕ) × ℕ =>
        inMbbSetList k p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      (encPair (encPair encMStepIn encUnary) encUnary) encBool := by
  simp only [inMbbSetList_eq_and]
  fun_prop

@[local fun_prop]
private theorem inMbbSetList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {mat : α → List (List ℚ)} {o : α → List ℕ} {pr : α → List ℚ} {i g : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn encMat)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime
      (fun x => inMbbSetList k (m x) (mat x) (o x) (pr x) (i x) (g x)) encIn encBool :=
  (inMbbSetList_polyTime k).comp (((hm.prod (hmat.prod (ho.prod hpr))).prod hi).prod hg)

attribute [local irreducible] inMbbSetList

private theorem augStepList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : (MStepIn × ℕ) × ℕ =>
        augStepList k p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      (encPair (encPair encMStepIn encUnary) encUnary) encBool := by
  simp only [augStepList_eq_any]
  exact anyWithInput (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem augStepList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {mat : α → List (List ℚ)} {o : α → List ℕ} {pr : α → List ℚ} {u v : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn encMat)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime
      (fun x => augStepList k (m x) (mat x) (o x) (pr x) (u x) (v x)) encIn encBool :=
  (augStepList_polyTime k).comp (((hm.prod (hmat.prod (ho.prod hpr))).prod hu).prod hv)

attribute [local irreducible] augStepList

private theorem augDistInitList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MStepIn => augDistInitList k p.1 p.2.2.1 p.2.2.2)
      encMStepIn (encList encUnary) := by
  simp only [augDistInitList_eq_map]
  exact mapConst (List.range k) fun i _ => by fun_prop

private theorem augDistStepList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : MStepIn × List ℕ => augDistStepList k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair encMStepIn (encList encUnary)) (encList encUnary) := by
  simp only [augDistStepList_eq_map]
  refine mapConst (List.range k) fun v _ => ?_
  refine foldlConst (List.range k) (by fun_prop) fun u _ => ?_
  fun_prop

private theorem augDistList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : MStepIn => augDistList k p.1 p.2.1 p.2.2.1 p.2.2.2)
      encMStepIn (encList encUnary) := by
  simp only [augDistList_eq_iterate]
  exact iterateConst (augDistStepList_polyTime k) (augDistInitList_polyTime k) k

@[local fun_prop]
private theorem augDistList_polyTime' {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    {m : α → ℕ} {mat : α → List (List ℚ)} {o : α → List ℕ} {pr : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn encMat)
    (ho : ComputableInPolyTime o encIn (encList encUnary))
    (hpr : ComputableInPolyTime pr encIn (encList encRat)) :
    ComputableInPolyTime
      (fun x => augDistList k (m x) (mat x) (o x) (pr x)) encIn (encList encUnary) :=
  (augDistList_polyTime k).comp (hm.prod (hmat.prod (ho.prod hpr)))

attribute [local irreducible] augDistInitList augDistStepList augDistList

private theorem hasReachableViolatorList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn => hasReachableViolatorList k (matNumGoods p.1) p.1 p.2.1 p.2.2)
      encStepIn encBool := by
  simp only [hasReachableViolatorList_eq_any]
  exact anyConst (List.range k) fun j _ => by fun_prop

private theorem reconstructPathBounded_polyTime (k : ℕ) :
    ∀ fuel : ℕ,
      ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
          reconstructPathBounded k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2
            p.1.1.2 fuel p.1.2 p.2)
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
        (encPair (encList encUnary) (encList encUnary))
  | 0 => by
    simp only [reconstructPathBounded_zero]
    fun_prop
  | fuel + 1 => by
    have ih := reconstructPathBounded_polyTime k fuel
    simp only [reconstructPathBounded_succ]
    have hpred_u : ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
          ((List.range k).find? fun u =>
            (p.1.1.2.getD u k == p.1.2 - 1) &&
              augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 u p.2).getD 0)
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary) encUnary := by
      have hfind : ComputableInPolyTime
          (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
            (List.range k).find? fun u =>
              (p.1.1.2.getD u k == p.1.2 - 1) &&
                augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 u p.2)
          (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
          (encOption encUnary) :=
        findWithInput (const (List.range k)) (by fun_prop)
      exact optionGetD_unary' 0 hfind
    have hpred_g : ComputableInPolyTime
        (fun p : (((StepIn × List ℕ) × ℕ) × ℕ) × ℕ =>
          ((List.range (matNumGoods p.1.1.1.1.1)).find? fun g =>
            inMbbSetList k (matNumGoods p.1.1.1.1.1) p.1.1.1.1.1 p.1.1.1.1.2.1 p.1.1.1.1.2.2
              p.2 g && (p.1.1.1.1.2.1.getD g k == p.1.2)).getD 0)
        (encPair (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
          encUnary) encUnary := by
      have hfind : ComputableInPolyTime
          (fun p : (((StepIn × List ℕ) × ℕ) × ℕ) × ℕ =>
            (List.range (matNumGoods p.1.1.1.1.1)).find? fun g =>
              inMbbSetList k (matNumGoods p.1.1.1.1.1) p.1.1.1.1.1 p.1.1.1.1.2.1 p.1.1.1.1.2.2
                p.2 g && (p.1.1.1.1.2.1.getD g k == p.1.2))
          (encPair (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
            encUnary) (encOption encUnary) :=
        findWithInput (by fun_prop) (by fun_prop)
      exact optionGetD_unary' 0 hfind
    have hsub : ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ => p.1.2 - 1)
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary) encUnary :=
      unary_sub.comp (((fst _ _).snd').prod (const 1))
    have hprev : ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
          let u := ((List.range k).find? fun u =>
            (p.1.1.2.getD u k == p.1.2 - 1) &&
              augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 u p.2).getD 0
          reconstructPathBounded k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2
            p.1.1.2 fuel (p.1.2 - 1) u)
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
        (encPair (encList encUnary) (encList encUnary)) :=
      ih.comp (((fst _ _).fst'.prod hsub).prod hpred_u)
    have hg_comp : ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
          let u := ((List.range k).find? fun u =>
            (p.1.1.2.getD u k == p.1.2 - 1) &&
              augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 u p.2).getD 0
          ((List.range (matNumGoods p.1.1.1.1)).find? fun g =>
            inMbbSetList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2
              u g && (p.1.1.1.2.1.getD g k == p.2)).getD 0)
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary) encUnary :=
      hpred_g.comp (id'.prod hpred_u)
    have helse : ComputableInPolyTime
        (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
          let u := ((List.range k).find? fun u =>
            (p.1.1.2.getD u k == p.1.2 - 1) &&
              augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 u p.2).getD 0
          let g := ((List.range (matNumGoods p.1.1.1.1)).find? fun g =>
            inMbbSetList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2
              u g && (p.1.1.1.2.1.getD g k == p.2)).getD 0
          let prev := reconstructPathBounded k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
            p.1.1.1.2.2 p.1.1.2 fuel (p.1.2 - 1) u
          (prev.1 ++ [p.2], prev.2 ++ [g]))
        (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
        (encPair (encList encUnary) (encList encUnary)) := by
      have h1 : ComputableInPolyTime
          (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
            (reconstructPathBounded k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
              p.1.1.1.2.2 p.1.1.2 fuel (p.1.2 - 1)
              (((List.range k).find? fun u =>
                (p.1.1.2.getD u k == p.1.2 - 1) &&
                  augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
                    p.1.1.1.2.2 u p.2).getD 0)).1 ++ [p.2])
          (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
          (encList encUnary) :=
        (listAppend encUnary).comp
          (hprev.fst'.prod ((cons encUnary).comp ((snd _ _).prod (const []))))
      have h2 : ComputableInPolyTime
          (fun p : ((StepIn × List ℕ) × ℕ) × ℕ =>
            (reconstructPathBounded k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
              p.1.1.1.2.2 p.1.1.2 fuel (p.1.2 - 1)
              (((List.range k).find? fun u =>
                (p.1.1.2.getD u k == p.1.2 - 1) &&
                  augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
                    p.1.1.1.2.2 u p.2).getD 0)).2 ++
              [(((List.range (matNumGoods p.1.1.1.1)).find? fun g =>
                inMbbSetList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2
                  (((List.range k).find? fun u =>
                    (p.1.1.2.getD u k == p.1.2 - 1) &&
                      augStepList k (matNumGoods p.1.1.1.1) p.1.1.1.1 p.1.1.1.2.1
                        p.1.1.1.2.2 u p.2).getD 0) g &&
                  (p.1.1.1.2.1.getD g k == p.2)).getD 0)])
          (encPair (encPair (encPair encStepIn (encList encUnary)) encUnary) encUnary)
          (encList encUnary) :=
        (listAppend encUnary).comp
          (hprev.snd'.prod ((cons encUnary).comp (hg_comp.prod (const []))))
      exact h1.prod h2
    exact ite' (by fun_prop) (by fun_prop) helse

attribute [local irreducible] reconstructPathBounded

private abbrev TransferAux := (StepIn × ℕ) × (List ℕ × List ℕ)
private abbrev encTransferAux : TransferAux ↪ List Bool :=
  encPair (encPair encStepIn encUnary) (encPair (encList encUnary) (encList encUnary))

private theorem transferStepList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn => transferStepList k (matNumGoods p.1) p.1 p.2.1 p.2.2)
      encStepIn (encList encUnary) := by
  have hdist : ComputableInPolyTime
      (fun p : StepIn => augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2)
      encStepIn (encList encUnary) := by fun_prop
  have hminD : ComputableInPolyTime
      (fun p : StepIn => minViolatorDistList k (matNumGoods p.1) p.2.1 p.2.2
        (augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2))
      encStepIn encUnary := by
    simp only [minViolatorDistList_eq_foldl]
    exact foldlConst (List.range k) (const k) fun j _ => by fun_prop
  have htarget : ComputableInPolyTime
      (fun p : StepIn =>
        let dist := augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2
        let minD := minViolatorDistList k (matNumGoods p.1) p.2.1 p.2.2 dist
        ((List.range k).find? fun j =>
          inMaxViolatorList k (matNumGoods p.1) p.2.1 p.2.2 j && (dist.getD j k == minD)).getD 0)
      encStepIn encUnary := by
    have hf : ComputableInPolyTime
        (fun p : StepIn =>
          let dist := augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2
          let minD := minViolatorDistList k (matNumGoods p.1) p.2.1 p.2.2 dist
          (List.range k).find? fun j =>
            inMaxViolatorList k (matNumGoods p.1) p.2.1 p.2.2 j && (dist.getD j k == minD))
        encStepIn (encOption encUnary) :=
      findWithInput (const (List.range k)) (by
        have h1 : ComputableInPolyTime
            (fun q : StepIn × ℕ =>
              (augDistList k (matNumGoods q.1.1) q.1.1 q.1.2.1 q.1.2.2).getD q.2 k)
            (encPair encStepIn encUnary) encUnary := by fun_prop
        have h2 : ComputableInPolyTime
            (fun q : StepIn × ℕ =>
              minViolatorDistList k (matNumGoods q.1.1) q.1.2.1 q.1.2.2
                (augDistList k (matNumGoods q.1.1) q.1.1 q.1.2.1 q.1.2.2))
            (encPair encStepIn encUnary) encUnary := hminD.comp (fst _ _)
        fun_prop)
    exact optionGetD_unary' 0 hf
  have hpath : ComputableInPolyTime
      (fun p : StepIn =>
        let dist := augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2
        let minD := minViolatorDistList k (matNumGoods p.1) p.2.1 p.2.2 dist
        let target := ((List.range k).find? fun j =>
          inMaxViolatorList k (matNumGoods p.1) p.2.1 p.2.2 j && (dist.getD j k == minD)).getD 0
        reconstructPathBounded k (matNumGoods p.1) p.1 p.2.1 p.2.2 dist k minD target)
      encStepIn (encPair (encList encUnary) (encList encUnary)) :=
    (reconstructPathBounded_polyTime k k).comp (((id'.prod hdist).prod hminD).prod htarget)
  have haux_in : ComputableInPolyTime
      (fun p : StepIn =>
        let dist := augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2
        let minD := minViolatorDistList k (matNumGoods p.1) p.2.1 p.2.2 dist
        let target := ((List.range k).find? fun j =>
          inMaxViolatorList k (matNumGoods p.1) p.2.1 p.2.2 j && (dist.getD j k == minD)).getD 0
        ((p, minD), reconstructPathBounded k (matNumGoods p.1) p.1 p.2.1 p.2.2 dist k minD target))
      encStepIn encTransferAux := (id'.prod hminD).prod hpath
  have ha_fn : ComputableInPolyTime
      (fun q : TransferAux =>
        let p := q.1.1
        let minD := q.1.2
        let path := q.2
        let m := matNumGoods p.1
        let maxV := maxViolationList k m p.2.1 p.2.2
        ((List.range k).find? fun r =>
          decide (r < minD) &&
            decide (maxV ≤ spendingList k m p.2.1 p.2.2 (path.1.getD (r + 1) 0) -
              p.2.2.getD (path.2.getD r 0) 0)).elim minD (fun r => r + 1))
      encTransferAux encUnary := by
    have hfind : ComputableInPolyTime
        (fun q : TransferAux =>
          (List.range k).find? fun r =>
            decide (r < q.1.2) &&
              decide (maxViolationList k (matNumGoods q.1.1.1) q.1.1.2.1 q.1.1.2.2 ≤
                spendingList k (matNumGoods q.1.1.1) q.1.1.2.1 q.1.1.2.2 (q.2.1.getD (r + 1) 0) -
                  q.1.1.2.2.getD (q.2.2.getD r 0) 0))
        encTransferAux (encOption encUnary) :=
      findWithInput (const (List.range k)) (by fun_prop)
    exact optionElimWithInput hfind (by fun_prop) (by fun_prop)
  have hb_fn : ComputableInPolyTime
      (fun q : TransferAux × ℕ =>
        let p := q.1.1.1
        let minD := q.1.1.2
        let path := q.1.2
        let a := q.2
        let m := matNumGoods p.1
        let maxV := maxViolationList k m p.2.1 p.2.2
        (List.range k).foldl (fun acc r =>
          if decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
              decide (spendingList k m p.2.1 p.2.2 (path.1.getD r 0) +
                p.2.2.getD (path.2.getD r 0) 0 -
                p.2.2.getD (path.2.getD (r - 1) 0) 0 ≤ maxV) then r else acc) 0)
      (encPair encTransferAux encUnary) encUnary :=
    foldlConst (List.range k) (const 0) fun r _ => by fun_prop
  have happly : ComputableInPolyTime
      (fun q : (TransferAux × ℕ) × ℕ =>
        let p := q.1.1.1.1
        let minD := q.1.1.1.2
        let path := q.1.1.2
        let a := q.1.2
        let b := q.2
        let m := matNumGoods p.1
        if decide (b < a) && decide (a ≤ minD) then
          (List.range m).map fun g =>
            ((List.range k).find? fun c =>
              decide (b ≤ c) && decide (c < a) && decide (c < minD) &&
                (path.2.getD c m == g)).elim (p.2.1.getD g k) (fun c => path.1.getD c k)
        else p.2.1)
      (encPair (encPair encTransferAux encUnary) encUnary) (encList encUnary) := by
    have hmap : ComputableInPolyTime
        (fun q : (TransferAux × ℕ) × ℕ =>
          (List.range (matNumGoods q.1.1.1.1.1)).map fun g =>
            ((List.range k).find? fun c =>
              decide (q.2 ≤ c) && decide (c < q.1.2) && decide (c < q.1.1.1.2) &&
                (q.1.1.2.2.getD c (matNumGoods q.1.1.1.1.1) == g)).elim
              (q.1.1.1.1.2.1.getD g k) (fun c => q.1.1.2.1.getD c k))
        (encPair (encPair encTransferAux encUnary) encUnary) (encList encUnary) := by
      refine mapWithInput (by fun_prop) ?_
      have hfind : ComputableInPolyTime
          (fun w : ((TransferAux × ℕ) × ℕ) × ℕ =>
            (List.range k).find? fun c =>
              decide (w.1.2 ≤ c) && decide (c < w.1.1.2) && decide (c < w.1.1.1.1.2) &&
                (w.1.1.1.2.2.getD c (matNumGoods w.1.1.1.1.1.1) == w.2))
          (encPair (encPair (encPair encTransferAux encUnary) encUnary) encUnary)
          (encOption encUnary) :=
        findWithInput (const (List.range k)) (by fun_prop)
      exact optionElimWithInput hfind (by fun_prop) (by fun_prop)
    exact ite' (by fun_prop) hmap (by fun_prop)
  have hcomp := happly.comp ((id'.prod hb_fn).comp ((id'.prod ha_fn).comp haux_in))
  refine hcomp.of_enc_eq fun p => congrArg (encList encUnary) ?_
  simp only [transferStepList_eq_ite]
  set m := matNumGoods p.1
  set dist := augDistList k m p.1 p.2.1 p.2.2
  set minD := minViolatorDistList k m p.2.1 p.2.2 dist
  set target := ((List.range k).find? fun j =>
    inMaxViolatorList k m p.2.1 p.2.2 j && (dist.getD j k == minD)).getD 0
  set path := reconstructPathBounded k m p.1 p.2.1 p.2.2 dist k minD target
  set maxV := maxViolationList k m p.2.1 p.2.2
  let stepB : ℕ → ℕ := fun a =>
    (List.range k).foldl (fun acc r =>
      if decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
          decide (spendingList k m p.2.1 p.2.2 (path.1.getD r 0) +
            p.2.2.getD (path.2.getD r 0) 0 -
            p.2.2.getD (path.2.getD (r - 1) 0) 0 ≤ maxV) then r else acc) 0
  set a1 := match (List.range k).find? fun r =>
      decide (r < minD) &&
        decide (maxV ≤ spendingList k m p.2.1 p.2.2 (path.1.getD (r + 1) 0) -
          p.2.2.getD (path.2.getD r 0) 0) with
    | some r => r + 1 | none => minD
  set a2 := ((List.range k).find? fun r =>
      decide (r < minD) &&
        decide (maxV ≤ spendingList k m p.2.1 p.2.2 (path.1.getD (r + 1) 0) -
          p.2.2.getD (path.2.getD r 0) 0)).elim minD (fun r => r + 1)
  have ha_eq : a1 = a2 := by
    dsimp only [a1, a2]
    cases (List.range k).find? _ <;> rfl
  change (if decide (stepB a1 < a1) && decide (a1 ≤ minD) then
      (List.range m).map fun g =>
        match (List.range k).find? fun c =>
            decide (stepB a1 ≤ c) && decide (c < a1) && decide (c < minD) &&
              (path.2.getD c m == g) with
        | some c => path.1.getD c k | none => p.2.1.getD g k
    else p.2.1) =
    (if decide (stepB a2 < a2) && decide (a2 ≤ minD) then
      (List.range m).map fun g =>
        ((List.range k).find? fun c =>
            decide (stepB a2 ≤ c) && decide (c < a2) && decide (c < minD) &&
              (path.2.getD c m == g)).elim (p.2.1.getD g k) (fun c => path.1.getD c k)
    else p.2.1)
  rw [← ha_eq]
  split_ifs
  · refine List.map_congr_left fun g _ => ?_
    cases (List.range k).find? (fun c => decide (stepB a1 ≤ c) && decide (c < a1) &&
      decide (c < minD) && (path.2.getD c m == g)) <;> rfl
  · rfl

attribute [local irreducible] transferStepList

private theorem beta1List_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn × List ℕ => beta1List k (matNumGoods p.1.1) p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encStepIn (encList encUnary)) (encOption encRat) := by
  simp only [beta1List_eq_fold]
  refine optMinFold_polyTime.comp (mapConst (List.range k) fun j _ => ?_)
  have hinner : ComputableInPolyTime
      (fun p : StepIn × List ℕ =>
        optMinFold ((List.range (matNumGoods p.1.1)).map fun g =>
          let inRM := decide (p.1.2.1.getD g k < k) &&
            (List.range k).any fun i =>
              decide (p.2.getD i k < k) &&
                inMbbSetList k (matNumGoods p.1.1) p.1.1 p.1.2.1 p.1.2.2 i g
          if decide (p.1.2.1.getD g k < k) && !inRM && decide (0 < matGet p.1.1 j g) then
            some (p.1.2.2.getD g 0 *
              mbbRatioList k (matNumGoods p.1.1) p.1.1 p.1.2.1 p.1.2.2 j / matGet p.1.1 j g)
          else none))
      (encPair encStepIn (encList encUnary)) (encOption encRat) := by
    refine optMinFold_polyTime.comp (mapWithInput (by fun_prop) ?_)
    have hinRM : ComputableInPolyTime
        (fun w : (StepIn × List ℕ) × ℕ =>
          decide (w.1.1.2.1.getD w.2 k < k) &&
            (List.range k).any fun i =>
              decide (w.1.2.getD i k < k) &&
                inMbbSetList k (matNumGoods w.1.1.1) w.1.1.1 w.1.1.2.1 w.1.1.2.2 i w.2)
        (encPair (encPair encStepIn (encList encUnary)) encUnary) encBool := by
      have hany : ComputableInPolyTime
          (fun w : (StepIn × List ℕ) × ℕ =>
            (List.range k).any fun i =>
              decide (w.1.2.getD i k < k) &&
                inMbbSetList k (matNumGoods w.1.1.1) w.1.1.1 w.1.1.2.1 w.1.1.2.2 i w.2)
          (encPair (encPair encStepIn (encList encUnary)) encUnary) encBool :=
        anyConst (List.range k) fun i _ => by fun_prop
      fun_prop
    exact ite' (by fun_prop) (by fun_prop) (const none)
  exact ite' (by fun_prop) hinner (const none)

private theorem beta2List_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn × List ℕ => beta2List k (matNumGoods p.1.1) p.1.2.1 p.1.2.2 p.2)
      (encPair encStepIn (encList encUnary)) (encOption encRat) := by
  simp only [beta2List_eq_fold]
  refine optMinFold_polyTime.comp (mapConst (List.range k) fun j _ => ?_)
  change ComputableInPolyTime
    (fun p : StepIn × List ℕ =>
      if decide (p.2.getD j k < k) &&
          decide (0 < hatPriceList k (matNumGoods p.1.1) p.1.2.1 p.1.2.2 j) then
        some (maxViolationList k (matNumGoods p.1.1) p.1.2.1 p.1.2.2 /
          hatPriceList k (matNumGoods p.1.1) p.1.2.1 p.1.2.2 j)
      else none)
    (encPair encStepIn (encList encUnary)) (encOption encRat)
  fun_prop

private theorem beta3List_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn => beta3List k (matNumGoods p.1) p.2.1 p.2.2)
      encStepIn (encOption encRat) := by
  simp only [beta3List_eq_ite]
  fun_prop

attribute [local irreducible] beta1List beta2List beta3List

private theorem priceIncreaseStepList_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : StepIn => priceIncreaseStepList k (matNumGoods p.1) p.1 p.2.1 p.2.2)
      encStepIn (encList encRat) := by
  have hdist : ComputableInPolyTime
      (fun p : StepIn => augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2)
      encStepIn (encList encUnary) := by fun_prop
  have hβ : ComputableInPolyTime
      (fun p : StepIn =>
        let dist := augDistList k (matNumGoods p.1) p.1 p.2.1 p.2.2
        (optMin (beta1List k (matNumGoods p.1) p.1 p.2.1 p.2.2 dist)
          (optMin (beta2List k (matNumGoods p.1) p.2.1 p.2.2 dist)
            (beta3List k (matNumGoods p.1) p.2.1 p.2.2))).getD 1)
      encStepIn encRat := by
    have hb1 := (beta1List_polyTime k).comp (id'.prod hdist)
    have hb2 := (beta2List_polyTime k).comp (id'.prod hdist)
    have hb3 := beta3List_polyTime k
    exact optionGetD_rat' 1 (optMin_polyTime' hb1 (optMin_polyTime' hb2 hb3))
  simp only [priceIncreaseStepList_eq_map]
  refine mapWithInput (by fun_prop) ?_
  have hinRM : ComputableInPolyTime
      (fun w : StepIn × ℕ =>
        decide (w.1.2.1.getD w.2 k < k) &&
          (List.range k).any fun i =>
            decide ((augDistList k (matNumGoods w.1.1) w.1.1 w.1.2.1 w.1.2.2).getD i k < k) &&
              inMbbSetList k (matNumGoods w.1.1) w.1.1 w.1.2.1 w.1.2.2 i w.2)
      (encPair encStepIn encUnary) encBool := by
    have hany : ComputableInPolyTime
        (fun w : StepIn × ℕ =>
          (List.range k).any fun i =>
            decide ((augDistList k (matNumGoods w.1.1) w.1.1 w.1.2.1 w.1.2.2).getD i k < k) &&
              inMbbSetList k (matNumGoods w.1.1) w.1.1 w.1.2.1 w.1.2.2 i w.2)
        (encPair encStepIn encUnary) encBool :=
      anyConst (List.range k) fun i _ => by fun_prop
    fun_prop
  exact ite' hinRM (rat_mul' (hβ.comp (fst _ _)) (by fun_prop)) (by fun_prop)

/-- Every single iteration `findSolutionStepList k` is computable in polynomial time. -/
theorem findSolutionStepList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : StepIn => findSolutionStepList k p.1 p.2)
      encStepIn encState := by
  simp only [findSolutionStepList_eq_ite]
  by_cases hk : k = 0
  · subst hk
    simpa using snd encMat encState
  · have hk0 : (k == 0) = false := beq_false_of_ne hk
    simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    have ht := transferStepList_polyTime k
    have hp := priceIncreaseStepList_polyTime k
    exact ite' (by fun_prop) (snd encMat encState)
      (ite' (hasReachableViolatorList_polyTime k)
        (ht.prod ((snd encMat encState).snd'))
        (((snd encMat encState).fst').prod hp))

end StepPolyCerts

end Papers.arxiv_2411_01810
