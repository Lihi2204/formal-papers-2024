module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Alexander Hoen, Ambros
   Gleixner, Jakob Witzig, Dieter Weninger, "A diving heuristic for mixed-integer problems with
   unbounded semi-continuous variables", arXiv:2403.19411 (2024),
   https://arxiv.org/abs/2403.19411. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2403_19411.Formulations

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Karp Reductions and NP-Hardness of Semi-Continuous MIP

Formalizes the computational complexity proof in Section 1 (`section_introduction.tex`, lines
60--74) of Halbig, Hoen, Gleixner, Witzig, and Weninger (`arXiv:2403.19411`): injective binary
encodings of integer 0-1 linear programs (`IntZeroOneIPDecision`) and integer semi-continuous
mixed-integer programs (`IntSemiContMIPDecision`), together with polynomial-time Turing-machine
many-one reductions (`Computability.PolyTimeManyOneReducible`) from binary `Partition`
(`Computability.partitionLanguage`) and `zeroOneIPLanguage` to `semiContMIPDecisionLanguage`.

## Main declarations

- **Binary encodings and decision languages**:
  `Papers.arxiv_2403_19411.encodeBinaryInt`,
  `Papers.arxiv_2403_19411.encodeBinaryInt_injective`,
  `Papers.arxiv_2403_19411.encodeOptInt`,
  `Papers.arxiv_2403_19411.encodeOptInt_injective`,
  `Papers.arxiv_2403_19411.IntZeroOneIPDecision`,
  `Papers.arxiv_2403_19411.encodeIntZeroOneIPDecision`,
  `Papers.arxiv_2403_19411.encodeIntZeroOneIPDecision_injective`,
  `Papers.arxiv_2403_19411.zeroOneIPLanguage`,
  `Papers.arxiv_2403_19411.IntSemiContMIPDecision`,
  `Papers.arxiv_2403_19411.encodeIntSemiContMIPDecision`,
  `Papers.arxiv_2403_19411.encodeIntSemiContMIPDecision_injective`,
  `Papers.arxiv_2403_19411.semiContMIPDecisionLanguage`.
- **Polynomial-time Karp reductions & separation witness**:
  `Papers.arxiv_2403_19411.partitionToZeroOneIP`,
  `Papers.arxiv_2403_19411.computableInPolyTime_partitionToZeroOneIP`,
  `Papers.arxiv_2403_19411.polyTimeManyOneReducible_partition_zeroOneIP`,
  `Papers.arxiv_2403_19411.zeroOneIPToSemiContMIP`,
  `Papers.arxiv_2403_19411.computableInPolyTime_zeroOneIPToSemiContMIP`,
  `Papers.arxiv_2403_19411.polyTimeManyOneReducible_zeroOneIP_semiContMIP`,
  `Papers.arxiv_2403_19411.polyTimeManyOneReducible_partition_semiContMIP`,
  `Papers.arxiv_2403_19411.exists_semiContMIPDecisionLanguage_separation`.

## Source correspondence

- `section_introduction.tex`: `\label{sect:introduction}`,
  `\eqref{eq:semicontMIP:decisionproblem}`, and the polynomial-time reduction from 0-1 integer
  programming (lines 60--74).
-/

@[expose] public section

open scoped Matrix
open Optimization Computability

namespace Papers.arxiv_2403_19411
/-! ### Injective Binary Encodings and Turing-Machine Reductions -/
section TuringMachineComplexity
/-- Signed LSB-first binary bit representation of `z : ℤ`: `decide (z < 0)` followed by
`encodeBinaryNat z.natAbs`. -/
def encodeBinaryInt (z : ℤ) : List Bool := decide (z < 0) :: encodeBinaryNat z.natAbs
lemma encodeBinaryInt_def (z : ℤ) :
    encodeBinaryInt z = decide (z < 0) :: encodeBinaryNat z.natAbs := rfl
/-- `encodeBinaryInt` is injective on `ℤ`. -/
theorem encodeBinaryInt_injective : Function.Injective encodeBinaryInt := fun a b h ↦ by
  obtain ⟨hsgn, hbits⟩ := List.cons.inj h
  have habs := encodeBinaryNat_injective hbits
  by_cases ha : a < 0
  · have hb : b < 0 := by simpa [ha] using hsgn.symm
    omega
  · have hb : ¬ b < 0 := by simpa [ha] using hsgn.symm
    omega
/-- Binary representation of `Option ℤ` (`none` = `[]`, `some z` = `encodeBinaryInt z`). -/
def encodeOptInt : Option ℤ → List Bool | none => [] | some z => encodeBinaryInt z
lemma encodeOptInt_def (o : Option ℤ) :
    encodeOptInt o = match o with | none => [] | some z => encodeBinaryInt z := by cases o <;> rfl
/-- `encodeOptInt` is injective on `Option ℤ`. -/
theorem encodeOptInt_injective : Function.Injective encodeOptInt := by
  rintro (_ | a) (_ | b) h <;> first | rfl | cases h |
    exact congrArg some (encodeBinaryInt_injective h)
/-- Prefix-free 2-bit item encoding terminating in `[false, false]`. -/
def encodeItem (bs : List Bool) : List Bool := bs.flatMap (fun b ↦ [true, b]) ++ [false, false]
lemma encodeItem_def (bs : List Bool) :
    encodeItem bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl
private lemma encodeItem_prefix_free {bs₁ bs₂ r₁ r₂ : List Bool}
    (h : encodeItem bs₁ ++ r₁ = encodeItem bs₂ ++ r₂) : bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil => cases bs₂ with
    | nil => exact ⟨rfl, by simpa [encodeItem_def] using h⟩
    | cons _ _ => simp [encodeItem_def] at h
  | cons b₁ bs₁ ih => cases bs₂ with
    | nil => simp [encodeItem_def] at h
    | cons b₂ bs₂ =>
      simp only [encodeItem_def, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, ht⟩ := h; obtain ⟨hbs, hr⟩ := ih ht; exact ⟨congrArg (b₁ :: ·) hbs, hr⟩
/-- Prefix-free 2-bit list-of-items encoding terminating in `[false, true]`. -/
def encodeVec (xss : List (List Bool)) : List Bool := xss.flatMap encodeItem ++ [false, true]
lemma encodeVec_def (xss : List (List Bool)) :
    encodeVec xss = xss.flatMap encodeItem ++ [false, true] := rfl
private lemma encodeVec_prefix_free {xss₁ xss₂ : List (List Bool)} {r₁ r₂ : List Bool}
    (h : encodeVec xss₁ ++ r₁ = encodeVec xss₂ ++ r₂) : xss₁ = xss₂ ∧ r₁ = r₂ := by
  induction xss₁ generalizing xss₂ with
  | nil => cases xss₂ with
    | nil => exact ⟨rfl, by simpa [encodeVec_def] using h⟩
    | cons bs₂ _ => cases bs₂ <;> simp [encodeVec_def, encodeItem_def] at h
  | cons bs₁ xss₁ ih => cases xss₂ with
    | nil => cases bs₁ <;> simp [encodeVec_def, encodeItem_def] at h
    | cons bs₂ xss₂ =>
      simp only [encodeVec_def, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hbs, hrest⟩ := encodeItem_prefix_free h
      obtain ⟨hxss, hr⟩ := ih (by simpa [encodeVec_def, List.append_assoc] using hrest)
      exact ⟨congrArg₂ List.cons hbs hxss, hr⟩
private lemma ofFn_eq_of_map_eq {n : ℕ} {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {v₁ v₂ : Fin n → α} (h : (List.ofFn v₁).map f = (List.ofFn v₂).map f) : v₁ = v₂ :=
  List.ofFn_injective (List.map_injective_iff.mpr hf h)
private lemma matrix_eq_of_flatten_ofFn_eq {m ν : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin ν) ℤ}
    (h : (List.ofFn fun r ↦ List.ofFn (M₁ r)).flatten =
      (List.ofFn fun r ↦ List.ofFn (M₂ r)).flatten) : M₁ = M₂ := by
  have hflat : ∀ {xss₁ xss₂ : List (List ℤ)}, xss₁.length = xss₂.length →
      (∀ l ∈ xss₁, l.length = ν) → (∀ l ∈ xss₂, l.length = ν) →
      xss₁.flatten = xss₂.flatten → xss₁ = xss₂ := by
    intro xss₁; induction xss₁ with
    | nil => intro xss₂ hl _ _ _; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
    | cons l₁ ls₁ ih => intro xss₂ hl h₁ h₂ hf; cases xss₂ with
      | nil => simp at hl
      | cons l₂ ls₂ =>
        obtain ⟨h12, hls⟩ := List.append_inj hf
          ((h₁ l₁ List.mem_cons_self).trans (h₂ l₂ List.mem_cons_self).symm)
        exact congrArg₂ List.cons h12 (ih (by simpa using hl)
          (fun l m ↦ h₁ l (List.mem_cons_of_mem _ m))
          (fun l m ↦ h₂ l (List.mem_cons_of_mem _ m)) hls)
  have hrows : (List.ofFn fun r ↦ List.ofFn (M₁ r)) = (List.ofFn fun r ↦ List.ofFn (M₂ r)) :=
    hflat (by simp) (fun l hl ↦ by obtain ⟨_, _, rfl⟩ := List.mem_ofFn.mp hl; simp)
      (fun l hl ↦ by obtain ⟨_, _, rfl⟩ := List.mem_ofFn.mp hl; simp) h
  ext r c; exact congrFun (List.ofFn_injective (congrFun (List.ofFn_injective hrows) r)) c
/-- Discrete integer-coefficient 0-1 integer linear programming decision instance. -/
structure IntZeroOneIPDecision where
  /-- Number of linear inequality rows. -/
  m : ℕ
  /-- Number of binary variables. -/
  ν : ℕ
  /-- Integer constraint matrix `A ∈ ℤ^{m × ν}`. -/
  A : Matrix (Fin m) (Fin ν) ℤ
  /-- Integer right-hand side vector `b ∈ ℤ^m`. -/
  b : Fin m → ℤ
  /-- Integer objective vector `d ∈ ℤ^ν`. -/
  d : Fin ν → ℤ
  /-- Integer objective threshold `k ∈ ℤ`. -/
  k : ℤ
/-- Real-valued `ZeroOneIP` associated with a discrete `IntZeroOneIPDecision`. -/
def IntZeroOneIPDecision.toZeroOneIP (I : IntZeroOneIPDecision) : ZeroOneIP I.m I.ν :=
  ⟨I.A.map (Int.cast : ℤ → ℝ), fun r ↦ (I.b r : ℝ), fun j ↦ (I.d j : ℝ), I.k⟩
lemma IntZeroOneIPDecision.toZeroOneIP_def (I : IntZeroOneIPDecision) :
    I.toZeroOneIP = ⟨I.A.map (Int.cast : ℤ → ℝ), fun r ↦ (I.b r : ℝ), fun j ↦ (I.d j : ℝ), I.k⟩ :=
  rfl
/-- Canonical binary encoding of `IntZeroOneIPDecision` into `List Bool`. -/
def encodeIntZeroOneIPDecision (I : IntZeroOneIPDecision) : List Bool :=
  encodeVec ((List.ofFn I.d).map encodeBinaryInt) ++
    encodeVec ((List.ofFn I.b).map encodeBinaryInt) ++
    encodeVec ((List.ofFn fun r ↦ List.ofFn (I.A r)).flatten.map encodeBinaryInt) ++
    encodeItem (encodeBinaryInt I.k)
lemma encodeIntZeroOneIPDecision_def (I : IntZeroOneIPDecision) :
    encodeIntZeroOneIPDecision I = encodeVec ((List.ofFn I.d).map encodeBinaryInt) ++
      encodeVec ((List.ofFn I.b).map encodeBinaryInt) ++
      encodeVec ((List.ofFn fun r ↦ List.ofFn (I.A r)).flatten.map encodeBinaryInt) ++
      encodeItem (encodeBinaryInt I.k) := rfl
/-- `encodeIntZeroOneIPDecision` is injective across all dimensions and integer entries. -/
theorem encodeIntZeroOneIPDecision_injective : Function.Injective encodeIntZeroOneIPDecision := by
  rintro ⟨m₁, ν₁, A₁, b₁, d₁, k₁⟩ ⟨m₂, ν₂, A₂, b₂, d₂, k₂⟩ h
  simp only [encodeIntZeroOneIPDecision_def, List.append_assoc] at h
  obtain ⟨hd, h⟩ := encodeVec_prefix_free h; obtain ⟨hb, h⟩ := encodeVec_prefix_free h
  obtain ⟨hA, hk⟩ := encodeVec_prefix_free h
  obtain ⟨hk', _⟩ := encodeItem_prefix_free (r₁ := []) (r₂ := []) (by simpa using hk)
  have hν : ν₁ = ν₂ := by simpa using congrArg List.length hd
  have hm : m₁ = m₂ := by simpa using congrArg List.length hb
  subst hν; subst hm
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hd
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hb
  obtain rfl :=
    matrix_eq_of_flatten_ofFn_eq (List.map_injective_iff.mpr encodeBinaryInt_injective hA)
  obtain rfl := encodeBinaryInt_injective hk'; rfl
/-- Decision language of feasible integer 0-1 linear programs. -/
def zeroOneIPLanguage : Set IntZeroOneIPDecision :=
  {I : IntZeroOneIPDecision | I.toZeroOneIP.IsFeasible}
lemma zeroOneIPLanguage_def :
    zeroOneIPLanguage = {I : IntZeroOneIPDecision | I.toZeroOneIP.IsFeasible} := rfl
@[simp, grind =] lemma mem_zeroOneIPLanguage_iff {I : IntZeroOneIPDecision} :
    I ∈ zeroOneIPLanguage ↔ I.toZeroOneIP.IsFeasible := Iff.rfl
/-- Discrete integer-encoded decision instance of the semi-continuous MIP, supporting both finite
upper bounds (`u j = some U`) and infinite upper bounds (`u j = none`). -/
structure IntSemiContMIPDecision where
  /-- Number of linear inequality rows. -/
  m : ℕ
  /-- Number of general variables `x`. -/
  η : ℕ
  /-- Number of semi-continuous variables `y`. -/
  ν : ℕ
  /-- Integer objective vector `c ∈ ℤ^η` for `x`. -/
  c : Fin η → ℤ
  /-- Integer unit-cost vector `d ∈ ℤ^ν` for `y`. -/
  d : Fin ν → ℤ
  /-- Integer setup-cost vector `e ∈ ℤ^ν` for `y`. -/
  e : Fin ν → ℤ
  /-- Integer constraint submatrix `Ax ∈ ℤ^{m × η}` for `x`. -/
  Ax : Matrix (Fin m) (Fin η) ℤ
  /-- Integer constraint submatrix `Ay ∈ ℤ^{m × ν}` for `y`. -/
  Ay : Matrix (Fin m) (Fin ν) ℤ
  /-- Integer right-hand side vector `b ∈ ℤ^m`. -/
  b : Fin m → ℤ
  /-- Integer minimal lot sizes `s ∈ ℤ^ν`. -/
  s : Fin ν → ℤ
  /-- Optional integer upper bounds (`none` = `⊤`, `some U` = `(U : ℝ)`). -/
  u : Fin ν → Option ℤ
  /-- Boolean indicator of integer-constrained `x` variables. -/
  intX : Fin η → Bool
  /-- Boolean indicator of integer-constrained `y` variables. -/
  intY : Fin ν → Bool
  /-- Integer objective threshold `k ∈ ℤ`. -/
  k : ℤ
/-- Real-valued `SemiContMIP` associated with a discrete `IntSemiContMIPDecision`. -/
def IntSemiContMIPDecision.toSemiContMIP (J : IntSemiContMIPDecision) :
    SemiContMIP J.m J.η J.ν :=
  ⟨fun i ↦ (J.c i : ℝ), fun j ↦ (J.d j : ℝ), fun j ↦ (J.e j : ℝ), J.Ax.map (Int.cast : ℤ → ℝ),
    J.Ay.map (Int.cast : ℤ → ℝ), fun r ↦ (J.b r : ℝ), fun j ↦ (J.s j : ℝ),
    fun j ↦ match J.u j with | none => ⊤ | some U => ((U : ℝ) : WithTop ℝ),
    {i | J.intX i = true}, {j | J.intY j = true}⟩
lemma IntSemiContMIPDecision.toSemiContMIP_def (J : IntSemiContMIPDecision) :
    J.toSemiContMIP = ⟨fun i ↦ (J.c i : ℝ), fun j ↦ (J.d j : ℝ), fun j ↦ (J.e j : ℝ),
      J.Ax.map (Int.cast : ℤ → ℝ), J.Ay.map (Int.cast : ℤ → ℝ), fun r ↦ (J.b r : ℝ),
      fun j ↦ (J.s j : ℝ),
      fun j ↦ match J.u j with | none => ⊤ | some U => ((U : ℝ) : WithTop ℝ),
      {i | J.intX i = true}, {j | J.intY j = true}⟩ := rfl
/-- Canonical binary encoding of `IntSemiContMIPDecision` into `List Bool`. -/
def encodeIntSemiContMIPDecision (J : IntSemiContMIPDecision) : List Bool :=
  encodeVec ((List.ofFn J.d).map encodeBinaryInt) ++
    encodeVec ((List.ofFn J.b).map encodeBinaryInt) ++
    encodeVec ((List.ofFn fun r ↦ List.ofFn (J.Ay r)).flatten.map encodeBinaryInt) ++
    encodeItem (encodeBinaryInt J.k) ++ encodeVec ((List.ofFn J.c).map encodeBinaryInt) ++
    encodeVec ((List.ofFn J.e).map encodeBinaryInt) ++
    encodeVec ((List.ofFn fun r ↦ List.ofFn (J.Ax r)).flatten.map encodeBinaryInt) ++
    encodeVec ((List.ofFn J.s).map encodeBinaryInt) ++
    encodeVec ((List.ofFn J.u).map encodeOptInt) ++
    encodeVec ((List.ofFn J.intX).map (fun b ↦ [b])) ++
    encodeVec ((List.ofFn J.intY).map (fun b ↦ [b]))
lemma encodeIntSemiContMIPDecision_def (J : IntSemiContMIPDecision) :
    encodeIntSemiContMIPDecision J = encodeVec ((List.ofFn J.d).map encodeBinaryInt) ++
      encodeVec ((List.ofFn J.b).map encodeBinaryInt) ++
      encodeVec ((List.ofFn fun r ↦ List.ofFn (J.Ay r)).flatten.map encodeBinaryInt) ++
      encodeItem (encodeBinaryInt J.k) ++ encodeVec ((List.ofFn J.c).map encodeBinaryInt) ++
      encodeVec ((List.ofFn J.e).map encodeBinaryInt) ++
      encodeVec ((List.ofFn fun r ↦ List.ofFn (J.Ax r)).flatten.map encodeBinaryInt) ++
      encodeVec ((List.ofFn J.s).map encodeBinaryInt) ++
      encodeVec ((List.ofFn J.u).map encodeOptInt) ++
      encodeVec ((List.ofFn J.intX).map (fun b ↦ [b])) ++
      encodeVec ((List.ofFn J.intY).map (fun b ↦ [b])) := rfl
/-- `encodeIntSemiContMIPDecision` is injective across all dimensions, matrices, bounds, and
integrality masks. -/
theorem encodeIntSemiContMIPDecision_injective :
    Function.Injective encodeIntSemiContMIPDecision := by
  rintro ⟨m₁, η₁, ν₁, c₁, d₁, e₁, Ax₁, Ay₁, b₁, s₁, u₁, ix₁, iy₁, k₁⟩
    ⟨m₂, η₂, ν₂, c₂, d₂, e₂, Ax₂, Ay₂, b₂, s₂, u₂, ix₂, iy₂, k₂⟩ h
  simp only [encodeIntSemiContMIPDecision_def, List.append_assoc] at h
  obtain ⟨hd, h⟩ := encodeVec_prefix_free h; obtain ⟨hb, h⟩ := encodeVec_prefix_free h
  obtain ⟨hAy, h⟩ := encodeVec_prefix_free h; obtain ⟨hk, h⟩ := encodeItem_prefix_free h
  obtain ⟨hc, h⟩ := encodeVec_prefix_free h; obtain ⟨he, h⟩ := encodeVec_prefix_free h
  obtain ⟨hAx, h⟩ := encodeVec_prefix_free h; obtain ⟨hs, h⟩ := encodeVec_prefix_free h
  obtain ⟨hu, h⟩ := encodeVec_prefix_free h; obtain ⟨hix, hiy⟩ := encodeVec_prefix_free h
  obtain ⟨hiy', _⟩ :=
    encodeVec_prefix_free (r₁ := []) (r₂ := []) (by simpa only [List.append_nil] using hiy)
  have hν : ν₁ = ν₂ := by simpa using congrArg List.length hd
  have hm : m₁ = m₂ := by simpa using congrArg List.length hb
  have hη : η₁ = η₂ := by simpa using congrArg List.length hc
  subst hν; subst hm; subst hη
  have hbool_inj : Function.Injective (fun b : Bool ↦ [b]) := fun _ _ h ↦ List.cons.inj h |>.1
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hd
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hb
  obtain rfl :=
    matrix_eq_of_flatten_ofFn_eq (List.map_injective_iff.mpr encodeBinaryInt_injective hAy)
  obtain rfl := encodeBinaryInt_injective hk
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hc
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective he
  obtain rfl :=
    matrix_eq_of_flatten_ofFn_eq (List.map_injective_iff.mpr encodeBinaryInt_injective hAx)
  obtain rfl := ofFn_eq_of_map_eq encodeBinaryInt_injective hs
  obtain rfl := ofFn_eq_of_map_eq encodeOptInt_injective hu
  obtain rfl := ofFn_eq_of_map_eq hbool_inj hix
  obtain rfl := ofFn_eq_of_map_eq hbool_inj hiy'; rfl
/-- Decision language of well-formed discrete semi-continuous MIP instances with value `≤ k`. -/
def semiContMIPDecisionLanguage : Set IntSemiContMIPDecision :=
  {J : IntSemiContMIPDecision |
    J.toSemiContMIP.WellFormedBounds ∧ J.toSemiContMIP.HasFeasibleWithValueLe J.k}
lemma semiContMIPDecisionLanguage_def :
    semiContMIPDecisionLanguage = {J : IntSemiContMIPDecision |
      J.toSemiContMIP.WellFormedBounds ∧ J.toSemiContMIP.HasFeasibleWithValueLe J.k} := rfl
@[simp, grind =] lemma mem_semiContMIPDecisionLanguage_iff {J : IntSemiContMIPDecision} :
    J ∈ semiContMIPDecisionLanguage ↔
      J.toSemiContMIP.WellFormedBounds ∧ J.toSemiContMIP.HasFeasibleWithValueLe J.k := Iff.rfl

/-! #### Shared 2-Bit Pair-Stream and Poly-Time Helpers -/
private lemma getD_two_cons (a b : Bool) (xs : List Bool) (idx : ℕ) :
    (a :: b :: xs).getD (idx + 2) false = xs.getD idx false := by
  rw [List.getD_cons_succ, List.getD_cons_succ]
private lemma encodeItem_append_getD (bs r : List Bool) (k : ℕ) :
    (k < bs.length → (encodeItem bs ++ r).getD (2 * k) false = true ∧
      (encodeItem bs ++ r).getD (2 * k + 1) false = bs.getD k false) ∧
    (encodeItem bs ++ r).getD (2 * bs.length) false = false ∧
    (encodeItem bs ++ r).getD (2 * bs.length + 1) false = false ∧
    (encodeItem bs ++ r).getD (2 * (bs.length + 1 + k)) false = r.getD (2 * k) false ∧
    (encodeItem bs ++ r).getD (2 * (bs.length + 1 + k) + 1) false = r.getD (2 * k + 1) false := by
  induction bs generalizing k with
  | nil =>
    have h0 : encodeItem [] ++ r = false :: false :: r := rfl
    rw [h0, List.length_nil]
    refine ⟨fun hk ↦ (Nat.not_lt_zero k hk).elim, rfl, rfl, ?_, ?_⟩
    · rw [show 2 * (0 + 1 + k) = 2 * k + 2 by omega, getD_two_cons]
    · rw [show 2 * (0 + 1 + k) + 1 = (2 * k + 1) + 2 by omega, getD_two_cons]
  | cons b bs ih =>
    have hc : encodeItem (b :: bs) ++ r = true :: b :: (encodeItem bs ++ r) := rfl
    rw [hc, List.length_cons]; refine ⟨fun hk ↦ ?_, ?_, ?_, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k' =>
        rw [show 2 * (k' + 1) = 2 * k' + 2 by omega,
          show 2 * k' + 2 + 1 = (2 * k' + 1) + 2 by omega, getD_two_cons, getD_two_cons,
          List.getD_cons_succ]
        exact (ih k').1 (by omega)
    · rw [show 2 * (bs.length + 1) = 2 * bs.length + 2 by omega, getD_two_cons]; exact (ih 0).2.1
    · rw [show 2 * (bs.length + 1) + 1 = (2 * bs.length + 1) + 2 by omega, getD_two_cons]
      exact (ih 0).2.2.1
    · rw [show 2 * (bs.length + 1 + 1 + k) = 2 * (bs.length + 1 + k) + 2 by omega, getD_two_cons]
      exact (ih k).2.2.2.1
    · rw [show 2 * (bs.length + 1 + 1 + k) + 1 = (2 * (bs.length + 1 + k) + 1) + 2 by omega,
        getD_two_cons]
      exact (ih k).2.2.2.2
private lemma encodeItem_length (bs : List Bool) :
    (encodeItem bs).length = 2 * (bs.length + 1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hc : encodeItem (b :: bs) = true :: b :: encodeItem bs := rfl
    rw [hc, List.length_cons, List.length_cons, List.length_cons, ih]; omega
private lemma list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append]; simp
private lemma ofFn_eq_map_range {α : Type*} (k : ℕ) (g : ℕ → α) :
    List.ofFn (fun i : Fin k ↦ g i.1) = (List.range k).map g :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp
private lemma flatten_map_eq_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    (xs.map f).flatten = xs.flatMap f := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]
private abbrev idBool : List Bool → List Bool := id
private lemma polyApp {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea idBool f)
    (hg : ComputableInPolyTime ea idBool g) :
    ComputableInPolyTime ea idBool (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma polyHalfLen : ComputableInPolyTime idBool unaryUnit (fun L ↦ L.length / 2) :=
  ((computableInPolyTime_length idBool).prodMk
    (computableInPolyTime_const idBool unaryUnit 2)).comp computableInPolyTime_div_unary

/-! #### Karp Reduction 1: `partitionLanguage ≤_m^p zeroOneIPLanguage` -/
/-- Entry `(r, c)` of the 0-1 IP constraint matrix constructed by `partitionToZeroOneIP ds`. -/
def partEntry (ds : List ℕ) (r c : ℕ) : ℤ :=
  let n := ds.length
  if r < n then if c = r ∨ c = n + r then 1 else 0
  else if r < 2 * n then if c = r - n ∨ c = r then -1 else 0
  else if r = 2 * n then if c < n then (ds.getD c 0 : ℤ) else -(ds.getD (c - n) 0 : ℤ)
  else if c < n then -(ds.getD c 0 : ℤ) else (ds.getD (c - n) 0 : ℤ)
/-- Constraint matrix `A ∈ ℤ^{(2n+2) × 2n}` for `partitionToZeroOneIP ds`. -/
def partMat (ds : List ℕ) : Matrix (Fin (2 * ds.length + 2)) (Fin (2 * ds.length)) ℤ :=
  Matrix.of fun r c ↦ partEntry ds r.1 c.1
/-- Right-hand side vector `b ∈ ℤ^{2n+2}` for `partitionToZeroOneIP ds`. -/
def partRhs (ds : List ℕ) : Fin (2 * ds.length + 2) → ℤ :=
  fun r ↦ if r.1 < ds.length then 1 else if r.1 < 2 * ds.length then -1 else 0
/-- Coefficient-copying reduction from binary `Partition` (`ds : List ℕ`) to 0-1 integer
programming with `2 * ds.length` binary variables and `2 * ds.length + 2` inequalities. -/
def partitionToZeroOneIP (ds : List ℕ) : IntZeroOneIPDecision :=
  ⟨2 * ds.length + 2, 2 * ds.length, partMat ds, partRhs ds, fun _ ↦ 0, 0⟩
private lemma fin_two_mul_sum {n : ℕ} (g : ℕ → ℝ) :
    (∑ c : Fin (2 * n), g c.1) = (∑ j : Fin n, g j.1) + ∑ j : Fin n, g (n + j.1) := by
  let e : Fin (n + n) ≃ Fin (2 * n) := finCongr (Nat.two_mul n).symm
  rw [← e.sum_comp, Fin.sum_univ_add]; rfl
private lemma partMat_mulVec (ds : List ℕ) (y : Fin (2 * ds.length) → ℝ) :
    let A := (partMat ds).map (Int.cast : ℤ → ℝ)
    (∀ i : Fin ds.length,
      (A *ᵥ y) ⟨i.1, by omega⟩ = y ⟨i.1, by omega⟩ + y ⟨ds.length + i.1, by omega⟩) ∧
    (∀ i : Fin ds.length, (A *ᵥ y) ⟨ds.length + i.1, by omega⟩ =
      -(y ⟨i.1, by omega⟩ + y ⟨ds.length + i.1, by omega⟩)) ∧
    (A *ᵥ y) ⟨2 * ds.length, by omega⟩ =
      (∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩) -
        ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩ ∧
    (A *ᵥ y) ⟨2 * ds.length + 1, by omega⟩ =
      -(∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩) +
        ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩ := by
  have hmul (r : Fin (2 * ds.length + 2)) :
      (((partMat ds).map (Int.cast : ℤ → ℝ)) *ᵥ y) r =
        (∑ j : Fin ds.length, (partEntry ds r.1 j.1 : ℝ) * y ⟨j.1, by omega⟩) +
          ∑ j : Fin ds.length,
            (partEntry ds r.1 (ds.length + j.1) : ℝ) * y ⟨ds.length + j.1, by omega⟩ := by
    have hsum := fin_two_mul_sum (n := ds.length) fun c ↦
      if hc : c < 2 * ds.length then (partEntry ds r.1 c : ℝ) * y ⟨c, hc⟩ else 0
    have hlhs : (((partMat ds).map (Int.cast : ℤ → ℝ)) *ᵥ y) r =
        ∑ c : Fin (2 * ds.length),
          (if hc : c.1 < 2 * ds.length then (partEntry ds r.1 c.1 : ℝ) * y ⟨c.1, hc⟩ else 0) := by
      simp only [Matrix.mulVec, dotProduct, partMat, Matrix.map_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [c.2]
    rw [hlhs, hsum]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · simp [show j.1 < 2 * ds.length by have := j.2; omega]
    · simp [show ds.length + j.1 < 2 * ds.length by have := j.2; omega]
  have hunit (s : ℝ) (r : ℕ) (i : Fin ds.length)
      (hL : ∀ j : Fin ds.length, (partEntry ds r j.1 : ℝ) = if j = i then s else 0)
      (hR : ∀ j : Fin ds.length, (partEntry ds r (ds.length + j.1) : ℝ) = if j = i then s else 0) :
      (∑ j : Fin ds.length, (partEntry ds r j.1 : ℝ) * y ⟨j.1, by omega⟩) +
          ∑ j : Fin ds.length,
            (partEntry ds r (ds.length + j.1) : ℝ) * y ⟨ds.length + j.1, by omega⟩ =
        s * (y ⟨i.1, by omega⟩ + y ⟨ds.length + i.1, by omega⟩) := by
    simp only [hL, hR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [hmul, hunit 1 i.1 i (fun j ↦ ?_) (fun j ↦ ?_), one_mul]
    · simp [partEntry, i.2, show j.1 ≠ ds.length + i.1 by have := j.2; omega, Fin.ext_iff]
    · simp [partEntry, i.2, show ds.length + j.1 ≠ i.1 by have := i.2; omega, Fin.ext_iff]
  · have hlt1 : ¬ (ds.length + i.1 < ds.length) := by omega
    have hlt2 : ds.length + i.1 < 2 * ds.length := by have := i.2; omega
    rw [hmul, hunit (-1) (ds.length + i.1) i (fun j ↦ ?_) (fun j ↦ ?_)]; · ring
    · simp [partEntry, hlt1, hlt2, show j.1 ≠ ds.length + i.1 by have := j.2; omega, Fin.ext_iff]
    · simp [partEntry, hlt1, hlt2, show ds.length + j.1 ≠ i.1 by have := i.2; omega, Fin.ext_iff]
  · rw [hmul]
    have h1 : ∑ j : Fin ds.length, (partEntry ds (2 * ds.length) j.1 : ℝ) * y ⟨j.1, by omega⟩ =
        ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [partEntry, show ¬ (2 * ds.length < ds.length) by omega, j.2]
    have h2 : ∑ j : Fin ds.length,
          (partEntry ds (2 * ds.length) (ds.length + j.1) : ℝ) * y ⟨ds.length + j.1, by omega⟩ =
        -(∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp [partEntry, show ¬ (2 * ds.length < ds.length) by omega,
          show ¬ (ds.length + j.1 < ds.length) by omega]
    rw [h1, h2]; ring
  · rw [hmul]
    have hlt1 : ¬ (2 * ds.length + 1 < ds.length) := by omega
    have hlt2 : ¬ (2 * ds.length + 1 < 2 * ds.length) := by omega
    have h1 : ∑ j : Fin ds.length, (partEntry ds (2 * ds.length + 1) j.1 : ℝ) * y ⟨j.1, by omega⟩ =
        -(∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp [partEntry, hlt1, hlt2, j.2]
    have h2 : ∑ j : Fin ds.length, (partEntry ds (2 * ds.length + 1) (ds.length + j.1) : ℝ) *
          y ⟨ds.length + j.1, by omega⟩ =
        ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [partEntry, hlt1, hlt2, show ¬ (ds.length + j.1 < ds.length) by omega]
    rw [h1, h2]
/-- Exact soundness and completeness of `partitionToZeroOneIP`. -/
theorem partitionToZeroOneIP_mem_zeroOneIPLanguage_iff (ds : List ℕ) :
    partitionToZeroOneIP ds ∈ zeroOneIPLanguage ↔ ds ∈ partitionLanguage := by
  classical
  rw [mem_zeroOneIPLanguage_iff]
  dsimp only [IntZeroOneIPDecision.toZeroOneIP, partitionToZeroOneIP]
  rw [ZeroOneIP.isFeasible_iff,
    mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero, Finset.twoWayPartitionImb_eq_zero_iff]
  dsimp only
  have hb_eval (r : Fin (2 * ds.length + 2)) :
      ((partRhs ds r : ℤ) : ℝ) =
        if r.1 < ds.length then 1 else if r.1 < 2 * ds.length then -1 else 0 := by
    dsimp only [partRhs]; split_ifs <;> simp
  constructor
  · rintro ⟨y, hbin, hlin, _⟩
    obtain ⟨hr1, hr2, hr3, hr4⟩ := partMat_mulVec ds y
    have hcomp : ∀ j : Fin ds.length,
        y ⟨ds.length + j.1, by omega⟩ = 1 - y ⟨j.1, by omega⟩ := fun j ↦ by
      have h1 := hlin ⟨j.1, by omega⟩; have h2 := hlin ⟨ds.length + j.1, by omega⟩
      dsimp only at h1 h2
      rw [hb_eval ⟨j.1, by omega⟩, ite_eq_left j.2, hr1 j] at h1
      rw [hb_eval ⟨ds.length + j.1, by omega⟩, ite_eq_right (by dsimp only; omega),
        ite_eq_left (by dsimp only; have := j.2; omega), hr2 j] at h2; linarith
    have hb0 := hlin ⟨2 * ds.length, by omega⟩; have hb1 := hlin ⟨2 * ds.length + 1, by omega⟩
    dsimp only at hb0 hb1
    rw [hb_eval ⟨2 * ds.length, by omega⟩, ite_eq_right (by dsimp only; omega),
      ite_eq_right (by dsimp only; omega), hr3] at hb0
    rw [hb_eval ⟨2 * ds.length + 1, by omega⟩, ite_eq_right (by dsimp only; omega),
      ite_eq_right (by dsimp only; omega), hr4] at hb1
    let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ y ⟨j.1, by omega⟩ = 1
    have hE1 : ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩ = ∑ j ∈ E, (ds[j] : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (isBinary_iff _).mp (hbin ⟨j.1, by omega⟩) with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hE2 : ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩ =
        ∑ j ∈ Eᶜ, (ds[j] : ℝ) := by
      rw [show Eᶜ = Finset.univ.filter (fun j : Fin ds.length ↦ ¬ y ⟨j.1, by omega⟩ = 1) by
        ext j; simp [E], Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcomp j]
      rcases (isBinary_iff _).mp (hbin ⟨j.1, by omega⟩) with h0 | h1 <;> [simp [h0]; simp [h1]]
    exact ⟨E, by linarith⟩
  · rintro ⟨E, hE⟩
    let y : Fin (2 * ds.length) → ℝ := fun c ↦
      if hc : c.1 < ds.length then (if (⟨c.1, hc⟩ : Fin ds.length) ∈ E then 1 else 0)
      else (if (⟨c.1 - ds.length, by omega⟩ : Fin ds.length) ∈ E then 0 else 1)
    obtain ⟨hr1, hr2, hr3, hr4⟩ := partMat_mulVec ds y
    have hy_pair : ∀ j : Fin ds.length,
        y ⟨j.1, by omega⟩ + y ⟨ds.length + j.1, by omega⟩ = 1 := fun j ↦ by
      simp only [y, j.2, show ¬ (ds.length + j.1 < ds.length) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]; split_ifs <;> norm_num
    have hsum1 : ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨j.1, by omega⟩ = ∑ j ∈ E, (ds[j] : ℝ) := by
      rw [show E = Finset.univ.filter (fun j : Fin ds.length ↦ j ∈ E) by ext j; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [y, j.2, ↓reduceDIte]; split_ifs <;> ring
    have hsum2 : ∑ j : Fin ds.length, (ds[j] : ℝ) * y ⟨ds.length + j.1, by omega⟩ =
        ∑ j ∈ Eᶜ, (ds[j] : ℝ) := by
      rw [show Eᶜ = Finset.univ.filter (fun j : Fin ds.length ↦ j ∉ E) by ext j; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [y, show ¬ (ds.length + j.1 < ds.length) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]; split_ifs <;> ring
    refine ⟨y, fun c ↦ ?_, fun r ↦ ?_, by simp [dotProduct]⟩
    · dsimp only [y]; split_ifs <;> [exact isBinary_one; exact isBinary_zero;
        exact isBinary_zero; exact isBinary_one]
    · change (partRhs ds r : ℝ) ≤ _; rw [hb_eval r]
      by_cases h1 : r.1 < ds.length
      · have hr_eq : r = ⟨r.1, by omega⟩ := Fin.ext rfl
        rw [ite_eq_left h1, hr_eq, hr1 ⟨r.1, h1⟩, hy_pair ⟨r.1, h1⟩]
      · by_cases h2 : r.1 < 2 * ds.length
        · let i : Fin ds.length := ⟨r.1 - ds.length, by omega⟩
          have hr_eq : r = ⟨ds.length + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [ite_eq_right h1, ite_eq_left h2, hr_eq, hr2 i, hy_pair i]
        · by_cases h3 : r.1 = 2 * ds.length
          · have hr_eq : r = ⟨2 * ds.length, by omega⟩ := Fin.ext h3
            rw [ite_eq_right h1, ite_eq_right h2, hr_eq, hr3, hsum1, hsum2, hE, sub_self]
          · have hr_eq : r = ⟨2 * ds.length + 1, by omega⟩ :=
              Fin.ext (by simp only; have hrlt : r.1 < 2 * ds.length + 2 := r.2; omega)
            rw [ite_eq_right h1, ite_eq_right h2, hr_eq, hr4, hsum1, hsum2, hE]; linarith
private def signedScanStep (neg : Bool) (L : List Bool) (p : ℕ) : List Bool :=
  let pair := [L.getD (2 * p) false, L.getD (2 * p + 1) false]
  if decide (p = 0) || !(L.getD (2 * (p - 1)) false) then
    [true, if neg then L.getD (2 * p) false else false] ++ pair
  else pair
private lemma signedScan_encodeBinaryNatList (neg : Bool) (ds : List ℕ) :
    ((List.range ((encodeBinaryNatList ds).length / 2)).filter
        fun p ↦ !((encodeBinaryNatList ds).getD (2 * p) false)).length = ds.length ∧
    (List.range ((encodeBinaryNatList ds).length / 2)).flatMap
        (signedScanStep neg (encodeBinaryNatList ds)) =
      ds.flatMap (fun d : ℕ ↦
        encodeItem (encodeBinaryInt (if neg then -(d : ℤ) else (d : ℤ)))) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    let bs := encodeBinaryNat d; let m := bs.length; let r := encodeBinaryNatList ds
    have hL : encodeBinaryNatList (d :: ds) = encodeItem bs ++ r := by
      rw [encodeBinaryNatList_cons, encodeItem_def, List.append_assoc]
    have hdiv : (encodeItem bs ++ r).length / 2 = m + 1 + r.length / 2 := by
      rw [List.length_append, encodeItem_length]; omega
    have hp := encodeItem_append_getD bs r
    refine ⟨?_, ?_⟩
    · rw [hL, hdiv, list_range_add_eq (m + 1), List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append]
      have h1 : ((List.range m).filter fun p ↦ !((encodeItem bs ++ r).getD (2 * p) false)).length =
          0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hpm; rw [((hp p).1 (List.mem_range.mp hpm)).1]; simp
      have h2 : ([m].filter fun p ↦ !((encodeItem bs ++ r).getD (2 * p) false)).length = 1 := by
        rw [List.filter_cons, ite_eq_left (by dsimp [m]; rw [(hp 0).2.1]; rfl)]; rfl
      have h3 : (((List.range (r.length / 2)).map (m + 1 + ·)).filter
          fun p ↦ !((encodeItem bs ++ r).getD (2 * p) false)).length = ds.length := by
        rw [List.filter_map, List.length_map, ← ih.1]; congr 1
        exact List.filter_congr fun q _ ↦ by dsimp only [Function.comp_apply]; rw [(hp q).2.2.2.1]
      rw [h1, h2, h3]; simp only [List.length_cons]; omega
    · rw [hL, hdiv, list_range_add_eq (m + 1), List.flatMap_append]
      have htail : ((List.range (r.length / 2)).map (m + 1 + ·)).flatMap
          (signedScanStep neg (encodeItem bs ++ r)) =
          ds.flatMap (fun x : ℕ ↦
            encodeItem (encodeBinaryInt (if neg then -(x : ℤ) else (x : ℤ)))) := by
        rw [← ih.2, List.flatMap_map]; refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, signedScanStep]; rw [(hp q).2.2.2.1, (hp q).2.2.2.2]
        cases q with
        | zero => rw [Nat.add_zero, Nat.add_sub_cancel]; dsimp only [m]; rw [(hp 0).2.1]; simp [r]
        | succ q' =>
          rw [show m + 1 + (q' + 1) - 1 = m + 1 + q' by omega,
            show q' + 1 - 1 = q' by omega, (hp q').2.2.2.1,
            decide_eq_false (by omega : ¬ (m + 1 + (q' + 1) = 0)),
            decide_eq_false (by omega : ¬ (q' + 1 = 0))]
      rw [htail, List.flatMap_cons]; congr 1
      have hhead : ∀ k ≤ m,
          (List.range (k + 1)).flatMap (signedScanStep neg (encodeItem bs ++ r)) =
            [true, if neg then decide (0 < d) else false] ++
              (List.range (k + 1)).flatMap fun p ↦
                [(encodeItem bs ++ r).getD (2 * p) false,
                  (encodeItem bs ++ r).getD (2 * p + 1) false] := by
        intro k hk; induction k with
        | zero =>
          simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            signedScanStep, decide_true, Bool.true_or, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          by_cases hd0 : d = 0
          · subst hd0
            have hf0 : (encodeItem bs ++ r).getD 0 false = false := by simpa [bs] using (hp 0).2.1
            rw [hf0]; cases neg <;> rfl
          · have hmpos : 0 < m := by
              by_contra h0
              have hnil := (List.eq_nil_of_length_eq_zero (by omega : m = 0)).trans
                encodeBinaryNat_zero.symm
              exact hd0 (encodeBinaryNat_injective hnil)
            have ht0 := ((hp 0).1 hmpos).1; rw [Nat.mul_zero] at ht0
            rw [ht0, decide_eq_true (Nat.pos_of_ne_zero hd0)]
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, ihk (by omega), List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
          congr 2; dsimp only [signedScanStep]
          rw [show k + 1 - 1 = k by omega, ((hp k).1 (by omega)).1]; simp
      rw [hhead m le_rfl, List.range_succ, List.flatMap_append]
      have hmid : (List.range m).flatMap (fun p ↦
          [(encodeItem bs ++ r).getD (2 * p) false,
            (encodeItem bs ++ r).getD (2 * p + 1) false]) = bs.flatMap (fun b ↦ [true, b]) := by
        have hrb : bs = (List.range m).map fun p ↦ bs.getD p false :=
          List.ext_getElem (by simp [m]) fun p hlt _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hlt)]
        conv_rhs => rw [hrb, List.flatMap_map]
        refine List.flatMap_congr fun p hlt ↦ ?_
        have hp' := (hp p).1 (List.mem_range.mp hlt); rw [hp'.1, hp'.2]
      have hend : [m].flatMap (fun p ↦
          [(encodeItem bs ++ r).getD (2 * p) false,
            (encodeItem bs ++ r).getD (2 * p + 1) false]) = [false, false] := by
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; dsimp only [m]
        rw [(hp 0).2.1, (hp 0).2.2.1]
      rw [hmid, hend]
      cases neg
      · simp [encodeItem_def, encodeBinaryInt_def, bs]
      · by_cases hd0 : d = 0
        · subst hd0; simp [encodeItem_def, encodeBinaryInt_def, bs]
        · simp [Nat.pos_of_ne_zero hd0, encodeItem_def, encodeBinaryInt_def, bs]
/-- `partitionToZeroOneIP` is computable in polynomial time from `encodeBinaryNatList` to
`encodeIntZeroOneIPDecision`. -/
theorem computableInPolyTime_partitionToZeroOneIP :
    ComputableInPolyTime encodeBinaryNatList encodeIntZeroOneIPDecision partitionToZeroOneIP := by
  let hConst {α αΓ β βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (v : β) :=
    computableInPolyTime_const ea eb v
  have hGet2p : ComputableInPolyTime (encodeProdList idBool unaryUnit) encodeBool
      (fun q : List Bool × ℕ ↦ q.1.getD (2 * q.2) false) :=
    ((computableInPolyTime_fst idBool unaryUnit).prodMk
      (((hConst 2).prodMk (computableInPolyTime_snd idBool unaryUnit)).comp
        computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD
  have hN : ComputableInPolyTime idBool unaryUnit
      (fun L : List Bool ↦ ((List.range (L.length / 2)).filter
        fun p ↦ !(L.getD (2 * p) false)).length) := polyHalfLen.count_lt hGet2p.not
  have h2N : ComputableInPolyTime idBool unaryUnit
      (fun L : List Bool ↦
        2 * ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length) :=
    ((hConst 2).prodMk hN).comp computableInPolyTime_mul_unary
  let tok0 := encodeItem (encodeBinaryInt 0)
  let tok1 := encodeItem (encodeBinaryInt 1)
  let tokM1 := encodeItem (encodeBinaryInt (-1))
  have hScan (neg : Bool) : ComputableInPolyTime idBool idBool
      (fun L : List Bool ↦ (List.range (L.length / 2)).flatMap (signedScanStep neg L)) := by
    let ea1 := encodeProdList idBool unaryUnit
    have hL1 := computableInPolyTime_fst idBool unaryUnit
    have hp1 := computableInPolyTime_snd idBool unaryUnit
    have h2p := ((hConst 2).prodMk hp1).comp computableInPolyTime_mul_unary
    have hb0 := (hL1.prodMk h2p).comp computableInPolyTime_list_getD
    have hb1 := (hL1.prodMk ((h2p.prodMk (hConst 1)).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hpair := (hb0.prodMk ((hb1.prodMk (hConst [])).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
    have hprev := ((hConst 2).prodMk ((hp1.prodMk (hConst 1)).comp
      computableInPolyTime_sub_unary)).comp computableInPolyTime_mul_unary
    have hcond := ((hp1.prodMk (hConst 0)).comp computableInPolyTime_eq_unary).or
      ((hL1.prodMk hprev).comp computableInPolyTime_list_getD).not
    have hsgn : ComputableInPolyTime ea1 encodeBool
        (fun q : List Bool × ℕ ↦ if neg then q.1.getD (2 * q.2) false else false) := by
      cases neg <;> [exact (hConst false).of_eq fun _ ↦ rfl; exact hb0.of_eq fun _ ↦ rfl]
    have hpref := ((hConst true).prodMk ((hsgn.prodMk hpair).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
    exact polyHalfLen.build_flatMap_bool (ComputableInPolyTime.ite hcond hpref hpair)
  have hRows2N : ComputableInPolyTime idBool idBool
      (fun L : List Bool ↦
        let n := ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length
        (List.range (2 * n)).flatMap fun r ↦ (List.range (2 * n)).flatMap fun c ↦
          if decide (r < n) then if decide (c = r) || decide (c = n + r) then tok1 else tok0
          else if decide (c = r - n) || decide (c = r) then tokM1 else tok0) := by
    let ea1 := encodeProdList idBool unaryUnit; let ea2 := encodeProdList ea1 unaryUnit
    have hn1 := (computableInPolyTime_fst idBool unaryUnit).comp hN
    have h2n1 := (computableInPolyTime_fst idBool unaryUnit).comp h2N
    have hn2 := (computableInPolyTime_fst ea1 unaryUnit).comp hn1
    have hr2 := (computableInPolyTime_fst ea1 unaryUnit).comp
      (computableInPolyTime_snd idBool unaryUnit)
    have hc2 := computableInPolyTime_snd ea1 unaryUnit
    have htop := ComputableInPolyTime.ite
      (((hc2.prodMk hr2).comp computableInPolyTime_eq_unary).or
        ((hc2.prodMk ((hn2.prodMk hr2).comp computableInPolyTime_add_unary)).comp
          computableInPolyTime_eq_unary))
      (computableInPolyTime_const ea2 idBool tok1) (computableInPolyTime_const ea2 idBool tok0)
    have hbot := ComputableInPolyTime.ite
      (((hc2.prodMk ((hr2.prodMk hn2).comp computableInPolyTime_sub_unary)).comp
          computableInPolyTime_eq_unary).or
        ((hc2.prodMk hr2).comp computableInPolyTime_eq_unary))
      (computableInPolyTime_const ea2 idBool tokM1) (computableInPolyTime_const ea2 idBool tok0)
    exact h2N.build_flatMap_bool (h2n1.build_flatMap_bool
      (ComputableInPolyTime.ite ((hr2.prodMk hn2).comp computableInPolyTime_lt_unary) htop hbot))
  have hbBody : ComputableInPolyTime idBool idBool
      (fun L : List Bool ↦
        let n := ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length
        (List.range (2 * n + 2)).flatMap fun r ↦
          if decide (r < n) then tok1 else if decide (r < 2 * n) then tokM1 else tok0) :=
    ((h2N.prodMk (hConst 2)).comp computableInPolyTime_add_unary).build_flatMap_bool
      (ComputableInPolyTime.ite
        (((computableInPolyTime_snd idBool unaryUnit).prodMk
          ((computableInPolyTime_fst idBool unaryUnit).comp hN)).comp
          computableInPolyTime_lt_unary) (hConst tok1)
        (ComputableInPolyTime.ite
          (((computableInPolyTime_snd idBool unaryUnit).prodMk
            ((computableInPolyTime_fst idBool unaryUnit).comp h2N)).comp
            computableInPolyTime_lt_unary) (hConst tokM1) (hConst tok0)))
  have hTot := polyApp (polyApp (polyApp
    (polyApp (h2N.build_flatMap_bool (hConst tok0)) (hConst [false, true]))
    (polyApp hbBody (hConst [false, true])))
    (polyApp (polyApp (polyApp hRows2N (polyApp (hScan false) (hScan true)))
      (polyApp (hScan true) (hScan false))) (hConst [false, true]))) (hConst tok0)
  refine hTot.reencode fun ds ↦ ?_
  obtain ⟨hn_eq, hPos⟩ := signedScan_encodeBinaryNatList false ds
  have hNeg := (signedScan_encodeBinaryNatList true ds).2
  simp only [↓reduceIte, Bool.false_eq_true] at hPos hNeg
  have hds_range (s : ℤ → ℤ) :
      (List.range ds.length).flatMap (fun c ↦ encodeItem (encodeBinaryInt (s (ds.getD c 0 : ℤ)))) =
        ds.flatMap (fun d : ℕ ↦ encodeItem (encodeBinaryInt (s (d : ℤ)))) := by
    have hm : (List.range ds.length).map (fun c ↦ encodeBinaryInt (s (ds.getD c 0 : ℤ))) =
        ds.map (fun d : ℕ ↦ encodeBinaryInt (s (d : ℤ))) :=
      List.ext_getElem (by simp) fun c hc _ ↦ by
        simp only [List.length_map, List.length_range] at hc
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    rw [← List.flatMap_map, hm, List.flatMap_map]
  have hd_eq : encodeVec ((List.ofFn (partitionToZeroOneIP ds).d).map encodeBinaryInt) =
      (List.range (2 * ds.length)).flatMap (fun _ ↦ tok0) ++ [false, true] := by
    dsimp only [partitionToZeroOneIP]
    rw [ofFn_eq_map_range (2 * ds.length) (fun _ ↦ (0 : ℤ)), encodeVec_def, List.map_map,
      List.flatMap_map]; rfl
  have hb_eq : encodeVec ((List.ofFn (partitionToZeroOneIP ds).b).map encodeBinaryInt) =
      ((List.range (2 * ds.length + 2)).flatMap fun r ↦
        if decide (r < ds.length) then tok1
        else if decide (r < 2 * ds.length) then tokM1 else tok0) ++ [false, true] := by
    change encodeVec ((List.ofFn fun i : Fin (2 * ds.length + 2) ↦
      if i.1 < ds.length then (1 : ℤ) else if i.1 < 2 * ds.length then -1 else 0).map
      encodeBinaryInt) = _
    rw [ofFn_eq_map_range (2 * ds.length + 2)
      (fun r ↦ if r < ds.length then (1 : ℤ) else if r < 2 * ds.length then -1 else 0),
      encodeVec_def, List.map_map, List.flatMap_map]
    congr 1; refine List.flatMap_congr fun r _ ↦ ?_
    by_cases h1 : r < ds.length; · simp [h1, tok1]
    · by_cases h2 : r < 2 * ds.length <;> simp [h1, h2, tokM1, tok0]
  have hA_flat : ((List.ofFn fun r ↦ List.ofFn ((partitionToZeroOneIP ds).A r)).flatten.map
      encodeBinaryInt).flatMap encodeItem =
      (List.range (2 * ds.length + 2)).flatMap fun r ↦
        (List.range (2 * ds.length)).flatMap fun c ↦
          encodeItem (encodeBinaryInt (partEntry ds r c)) := by
    have h1 : (List.ofFn fun r ↦ List.ofFn ((partitionToZeroOneIP ds).A r)) =
        (List.range (2 * ds.length + 2)).map (fun r ↦
          (List.range (2 * ds.length)).map (fun c ↦ partEntry ds r c)) := by
      refine List.ext_getElem (by simp [partitionToZeroOneIP]) fun r _ _ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact ofFn_eq_map_range (2 * ds.length) (partEntry ds r)
    rw [h1, flatten_map_eq_flatMap, List.map_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun r _ ↦ ?_; rw [List.map_map, List.flatMap_map]; rfl
  rw [encodeIntZeroOneIPDecision_def, hn_eq, hPos, hNeg, hd_eq, hb_eq, encodeVec_def, hA_flat]
  have hk_eq : (partitionToZeroOneIP ds).k = 0 := rfl
  rw [hk_eq]; simp only [List.append_assoc]; congr 4
  rw [show 2 * ds.length + 2 = (2 * ds.length + 1) + 1 by omega, List.range_succ, List.range_succ,
    List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have htop_rows : ((List.range (2 * ds.length)).flatMap fun r ↦
      (List.range (2 * ds.length)).flatMap fun c ↦
        encodeItem (encodeBinaryInt (partEntry ds r c))) =
      (List.range (2 * ds.length)).flatMap fun r ↦ (List.range (2 * ds.length)).flatMap fun c ↦
        if decide (r < ds.length) then
          if decide (c = r) || decide (c = ds.length + r) then tok1 else tok0
        else if decide (c = r - ds.length) || decide (c = r) then tokM1 else tok0 := by
    refine List.flatMap_congr fun r hr ↦ List.flatMap_congr fun c _ ↦ ?_
    have hr2n : r < 2 * ds.length := List.mem_range.mp hr
    by_cases hrn : r < ds.length
    · simp only [partEntry, hrn, ↓reduceIte, decide_true]
      by_cases hcr : c = r ∨ c = ds.length + r
      · rcases hcr with h | h <;> simp [h, tok1]
      · push Not at hcr; simp [hcr.1, hcr.2, tok0]
    · simp only [partEntry, hrn, hr2n, ↓reduceIte, decide_false]
      by_cases hcr : c = r - ds.length ∨ c = r
      · rcases hcr with h | h <;> simp [h, tokM1]
      · push Not at hcr; simp [hcr.1, hcr.2, tok0]
  have hsplit2n (g : ℕ → List Bool) : (List.range (2 * ds.length)).flatMap g =
      (List.range ds.length).flatMap g ++
        (List.range ds.length).flatMap (fun j ↦ g (ds.length + j)) := by
    rw [Nat.two_mul, list_range_add_eq, List.flatMap_append, List.flatMap_map]
  have hr_half (r sh : ℕ) (s : ℤ → ℤ)
      (heq : ∀ j < ds.length, partEntry ds r (sh + j) = s (ds.getD j 0 : ℤ)) :
      (List.range ds.length).flatMap (fun j ↦
        encodeItem (encodeBinaryInt (partEntry ds r (sh + j)))) =
        ds.flatMap (fun d : ℕ ↦ encodeItem (encodeBinaryInt (s (d : ℤ)))) := by
    rw [← hds_range s]
    exact List.flatMap_congr fun j hj ↦ by rw [heq j (List.mem_range.mp hj)]
  rw [htop_rows, hsplit2n (fun c ↦ encodeItem (encodeBinaryInt (partEntry ds (2 * ds.length) c))),
    hsplit2n (fun c ↦ encodeItem (encodeBinaryInt (partEntry ds (2 * ds.length + 1) c)))]
  have h00 := hr_half (2 * ds.length) 0 (fun x ↦ x) fun c hc ↦ by
    simp [partEntry, show ¬ (2 * ds.length < ds.length) by omega, hc]
  have h01 := hr_half (2 * ds.length) ds.length Neg.neg fun j _ ↦ by
    simp [partEntry, show ¬ (2 * ds.length < ds.length) by omega,
      show ¬ (ds.length + j < ds.length) by omega]
  have h10 := hr_half (2 * ds.length + 1) 0 Neg.neg fun c hc ↦ by
    simp [partEntry, show ¬ (2 * ds.length + 1 < ds.length) by omega,
      show ¬ (2 * ds.length + 1 < 2 * ds.length) by omega, hc]
  have h11 := hr_half (2 * ds.length + 1) ds.length (fun x ↦ x) fun j _ ↦ by
    simp [partEntry, show ¬ (2 * ds.length + 1 < ds.length) by omega,
      show ¬ (2 * ds.length + 1 < 2 * ds.length) by omega,
      show ¬ (ds.length + j < ds.length) by omega]
  simp only [Nat.zero_add] at h00 h10
  rw [h00, h01, h10, h11]; dsimp only [tok0]; simp only [List.append_assoc]
/-- Polynomial-time Karp reduction from `partitionLanguage` to `zeroOneIPLanguage`. -/
theorem polyTimeManyOneReducible_partition_zeroOneIP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeIntZeroOneIPDecision
      partitionLanguage zeroOneIPLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToZeroOneIP,
    computableInPolyTime_partitionToZeroOneIP,
    fun ds ↦ (partitionToZeroOneIP_mem_zeroOneIPLanguage_iff ds).symm⟩
/-! #### Karp Reduction 2: `zeroOneIPLanguage ≤_m^p semiContMIPDecisionLanguage` -/
/-- Exact discrete reduction mapping `I : IntZeroOneIPDecision` to a semi-continuous MIP decision
instance with `η = 0`, `s_j = 1`, `u_j = some 1`, and `e_j = 0`. -/
def zeroOneIPToSemiContMIP (I : IntZeroOneIPDecision) : IntSemiContMIPDecision :=
  ⟨I.m, 0, I.ν, Fin.elim0, I.d, fun _ ↦ 0, Matrix.of fun _ i ↦ Fin.elim0 i, I.A, I.b,
    fun _ ↦ 1, fun _ ↦ some 1, Fin.elim0, fun _ ↦ false, I.k⟩
lemma zeroOneIPToSemiContMIP_def (I : IntZeroOneIPDecision) :
    zeroOneIPToSemiContMIP I = ⟨I.m, 0, I.ν, Fin.elim0, I.d, fun _ ↦ 0,
      Matrix.of fun _ i ↦ Fin.elim0 i, I.A, I.b, fun _ ↦ 1, fun _ ↦ some 1,
      Fin.elim0, fun _ ↦ false, I.k⟩ := rfl
/-- The real `SemiContMIP` induced by `zeroOneIPToSemiContMIP I` coincides with
`I.toZeroOneIP.toSemiContMIP`. -/
theorem zeroOneIPToSemiContMIP_toSemiContMIP (I : IntZeroOneIPDecision) :
    (zeroOneIPToSemiContMIP I).toSemiContMIP = I.toZeroOneIP.toSemiContMIP := by
  rw [ZeroOneIP.toSemiContMIP_def, ZeroOneIP.toSemiContMIPWithIntY_def]
  dsimp only [IntSemiContMIPDecision.toSemiContMIP, zeroOneIPToSemiContMIP]
  refine SemiContMIP.ext (funext fun i ↦ Fin.elim0 i) rfl (by ext; simp)
    (by ext _ i; exact Fin.elim0 i) rfl rfl (by ext; simp) (by ext; simp)
    (by ext i; exact Fin.elim0 i) (by ext; simp)
/-- Exact soundness and completeness of `zeroOneIPToSemiContMIP`. -/
theorem zeroOneIPToSemiContMIP_mem_semiContMIPDecisionLanguage_iff (I : IntZeroOneIPDecision) :
    zeroOneIPToSemiContMIP I ∈ semiContMIPDecisionLanguage ↔ I ∈ zeroOneIPLanguage := by
  rw [mem_semiContMIPDecisionLanguage_iff, mem_zeroOneIPLanguage_iff,
    zeroOneIPToSemiContMIP_toSemiContMIP]
  change (I.toZeroOneIP.toSemiContMIP.WellFormedBounds ∧
    I.toZeroOneIP.toSemiContMIP.HasFeasibleWithValueLe I.k) ↔ I.toZeroOneIP.IsFeasible
  exact ⟨fun h ↦ I.toZeroOneIP.toSemiContMIP_hasFeasibleWithValueLe_iff.mp h.2,
    fun h ↦ ⟨I.toZeroOneIP.toSemiContMIP_wellFormedBounds,
      I.toZeroOneIP.toSemiContMIP_hasFeasibleWithValueLe_iff.mpr h⟩⟩
private def isFirstVecItemEnd (L : List Bool) (p : ℕ) : Bool :=
  !(L.getD (2 * p) false) && !(L.getD (2 * p + 1) false) &&
    (List.range p).all (fun q ↦ L.getD (2 * q) false || !(L.getD (2 * q + 1) false))
private lemma count_isFirstVecItemEnd_encodeVec (xss : List (List Bool)) (rest : List Bool) :
    ((List.range ((encodeVec xss ++ rest).length / 2)).filter
        (isFirstVecItemEnd (encodeVec xss ++ rest))).length = xss.length := by
  induction xss with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro p _
    have h0 : encodeVec [] ++ rest = false :: true :: rest := rfl
    rw [h0]; dsimp only [isFirstVecItemEnd]
    cases p with
    | zero => intro h; cases h
    | succ p' =>
      intro hall; have hBoth := Bool.and_eq_true_iff.mp hall
      cases (List.all_eq_true.mp hBoth.2) 0 (List.mem_range.mpr (Nat.zero_lt_succ p'))
  | cons bs xss ih =>
    let m := bs.length; let r := encodeVec xss ++ rest
    have hL : encodeVec (bs :: xss) ++ rest = encodeItem bs ++ r := by
      simp [encodeVec_def, r, List.append_assoc]
    have hdiv : (encodeItem bs ++ r).length / 2 = m + 1 + r.length / 2 := by
      rw [List.length_append, encodeItem_length]; omega
    have hp := encodeItem_append_getD bs r
    have hall_m : (List.range m).all (fun q ↦ (encodeItem bs ++ r).getD (2 * q) false ||
        !((encodeItem bs ++ r).getD (2 * q + 1) false)) = true :=
      List.all_eq_true.mpr fun q hq ↦ by rw [((hp q).1 (List.mem_range.mp hq)).1]; rfl
    rw [hL, hdiv, list_range_add_eq (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append]
    have h1 : ((List.range m).filter (isFirstVecItemEnd (encodeItem bs ++ r))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro p hlt
      dsimp only [isFirstVecItemEnd]; rw [((hp p).1 (List.mem_range.mp hlt)).1]; intro h; cases h
    have h2 : ([m].filter (isFirstVecItemEnd (encodeItem bs ++ r))).length = 1 := by
      have hm_end : isFirstVecItemEnd (encodeItem bs ++ r) m = true := by
        dsimp only [isFirstVecItemEnd]; rw [hall_m]; dsimp only [m]
        rw [(hp 0).2.1, (hp 0).2.2.1]; rfl
      rw [List.filter_cons, ite_eq_left hm_end]; rfl
    have h3 : (((List.range (r.length / 2)).map (m + 1 + ·)).filter
        (isFirstVecItemEnd (encodeItem bs ++ r))).length = xss.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      refine List.filter_congr fun p _ ↦ ?_; dsimp only [Function.comp_def, isFirstVecItemEnd]
      rw [(hp p).2.2.2.1, (hp p).2.2.2.2, list_range_add_eq (m + 1) p, List.range_succ,
        List.all_append, List.all_append, List.all_map]
      have ha2 : [m].all (fun q ↦ (encodeItem bs ++ r).getD (2 * q) false ||
          !((encodeItem bs ++ r).getD (2 * q + 1) false)) = true := by
        rw [List.all_cons, List.all_nil]; dsimp only [m]
        rw [(hp 0).2.2.1, Bool.not_false, Bool.or_true, Bool.and_true]
      have ha3 : (List.range p).all ((fun q ↦ (encodeItem bs ++ r).getD (2 * q) false ||
          !((encodeItem bs ++ r).getD (2 * q + 1) false)) ∘ (m + 1 + ·)) =
          (List.range p).all (fun q ↦ r.getD (2 * q) false || !(r.getD (2 * q + 1) false)) := by
        congr 1; funext q; dsimp only [Function.comp_apply]; rw [(hp q).2.2.2.1, (hp q).2.2.2.2]
      rw [hall_m, ha2, ha3, Bool.true_and, Bool.true_and]
    rw [h1, h2, h3]; simp only [List.length_cons]; omega
/-- `zeroOneIPToSemiContMIP` is computable in polynomial time from `encodeIntZeroOneIPDecision`
to `encodeIntSemiContMIPDecision`. -/
theorem computableInPolyTime_zeroOneIPToSemiContMIP :
    ComputableInPolyTime encodeIntZeroOneIPDecision encodeIntSemiContMIPDecision
      zeroOneIPToSemiContMIP := by
  let hConst {α αΓ β βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (v : β) :=
    computableInPolyTime_const ea eb v
  have hIsEnd : ComputableInPolyTime (encodeProdList idBool unaryUnit) encodeBool
      (fun q : List Bool × ℕ ↦ isFirstVecItemEnd q.1 q.2) := by
    let ea1 := encodeProdList idBool unaryUnit
    have hL1 := computableInPolyTime_fst idBool unaryUnit
    have hp1 := computableInPolyTime_snd idBool unaryUnit
    have h2p := ((hConst 2).prodMk hp1).comp computableInPolyTime_mul_unary
    have hb0 := (hL1.prodMk h2p).comp computableInPolyTime_list_getD
    have hb1 := (hL1.prodMk ((h2p.prodMk (hConst 1)).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hL2 := (computableInPolyTime_fst ea1 unaryUnit).comp hL1
    have h2q := ((hConst 2).prodMk (computableInPolyTime_snd ea1 unaryUnit)).comp
      computableInPolyTime_mul_unary
    have hqNot01 := ((hL2.prodMk h2q).comp computableInPolyTime_list_getD).or
      ((hL2.prodMk ((h2q.prodMk (hConst 1)).comp computableInPolyTime_add_unary)).comp
        computableInPolyTime_list_getD).not
    exact (hb0.not.and hb1.not).and (hp1.forall_lt hqNot01)
  have hNu : ComputableInPolyTime idBool unaryUnit
      (fun L : List Bool ↦ ((List.range (L.length / 2)).filter (isFirstVecItemEnd L)).length) :=
    polyHalfLen.count_lt hIsEnd
  let repVec (item : List Bool) :=
    polyApp (hNu.build_flatMap_bool (hConst item)) (hConst [false, true])
  have hTot := polyApp (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp
    (computableInPolyTime_id idBool) (hConst [false, true]))
    (repVec (encodeItem (encodeBinaryInt 0)))) (hConst [false, true]))
    (repVec (encodeItem (encodeBinaryInt 1))))
    (repVec (encodeItem (encodeOptInt (some 1)))))
    (hConst [false, true])) (repVec (encodeItem [false]))
  refine hTot.reencode fun I ↦ ?_
  have hnu_eq : ((List.range ((encodeIntZeroOneIPDecision I).length / 2)).filter
      (isFirstVecItemEnd (encodeIntZeroOneIPDecision I))).length = I.ν := by
    simpa [encodeIntZeroOneIPDecision_def, List.append_assoc] using
      count_isFirstVecItemEnd_encodeVec ((List.ofFn I.d).map encodeBinaryInt)
        (encodeVec ((List.ofFn I.b).map encodeBinaryInt) ++
          encodeVec ((List.ofFn fun r ↦ List.ofFn (I.A r)).flatten.map encodeBinaryInt) ++
          encodeItem (encodeBinaryInt I.k))
  have hconst_vec {α : Type} (v : α) (f : α → List Bool) :
      encodeVec ((List.ofFn fun _ : Fin I.ν ↦ v).map f) =
        ((List.range I.ν).flatMap fun _ ↦ encodeItem (f v)) ++ [false, true] := by
    rw [ofFn_eq_map_range I.ν (fun _ ↦ v), encodeVec_def, List.map_map, List.flatMap_map]; rfl
  have hempty_Ax : (List.ofFn fun r : Fin I.m ↦
      List.ofFn ((Matrix.of fun (_ : Fin I.m) (i : Fin 0) ↦ (Fin.elim0 i : ℤ)) r)).flatten =
      [] := by
    rw [List.flatten_eq_nil_iff]; intro row hrow; obtain ⟨_, _, rfl⟩ := List.mem_ofFn.mp hrow; rfl
  dsimp only [idBool, id_eq]
  rw [hnu_eq, encodeIntSemiContMIPDecision_def, encodeIntZeroOneIPDecision_def,
    zeroOneIPToSemiContMIP_def]; dsimp only
  rw [hconst_vec (0 : ℤ) encodeBinaryInt, hconst_vec (1 : ℤ) encodeBinaryInt,
    hconst_vec (some (1 : ℤ)) encodeOptInt, hconst_vec false (fun b ↦ [b]), hempty_Ax]
  simp [encodeVec_def, List.ofFn_zero, List.append_assoc]
/-- Polynomial-time Karp reduction from `zeroOneIPLanguage` to `semiContMIPDecisionLanguage`. -/
theorem polyTimeManyOneReducible_zeroOneIP_semiContMIP :
    PolyTimeManyOneReducible encodeIntZeroOneIPDecision encodeIntSemiContMIPDecision
      zeroOneIPLanguage semiContMIPDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨zeroOneIPToSemiContMIP,
    computableInPolyTime_zeroOneIPToSemiContMIP,
    fun I ↦ (zeroOneIPToSemiContMIP_mem_semiContMIPDecisionLanguage_iff I).symm⟩
/-- Composed polynomial-time Karp reduction from binary `Partition` (`partitionLanguage`) to
`semiContMIPDecisionLanguage`. -/
theorem polyTimeManyOneReducible_partition_semiContMIP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeIntSemiContMIPDecision
      partitionLanguage semiContMIPDecisionLanguage :=
  polyTimeManyOneReducible_partition_zeroOneIP.trans polyTimeManyOneReducible_zeroOneIP_semiContMIP
/-- Non-vacuity separation witness for `semiContMIPDecisionLanguage`: concrete yes- and
no-instances derived from `Partition` (`[5, 5, 2, 2]` vs `[4, 3, 3]`). -/
theorem exists_semiContMIPDecisionLanguage_separation :
    ∃ yesInst noInst : IntSemiContMIPDecision,
      yesInst ∈ semiContMIPDecisionLanguage ∧ noInst ∉ semiContMIPDecisionLanguage :=
  ⟨zeroOneIPToSemiContMIP (partitionToZeroOneIP [5, 5, 2, 2]),
    zeroOneIPToSemiContMIP (partitionToZeroOneIP [4, 3, 3]),
    (zeroOneIPToSemiContMIP_mem_semiContMIPDecisionLanguage_iff _).mpr
      ((partitionToZeroOneIP_mem_zeroOneIPLanguage_iff [5, 5, 2, 2]).mpr
        (((mem_posPartitionLanguage_iff [5, 5, 2, 2]).mp partition_witness_5522.2.2.1).2.2)),
    fun h ↦ partition_witness_433.2.2.1
      ((partitionToZeroOneIP_mem_zeroOneIPLanguage_iff [4, 3, 3]).mp
        ((zeroOneIPToSemiContMIP_mem_semiContMIPDecisionLanguage_iff _).mp h))⟩
end TuringMachineComplexity

end Papers.arxiv_2403_19411
