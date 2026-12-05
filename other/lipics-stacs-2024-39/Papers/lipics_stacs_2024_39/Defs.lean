module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Permutation-Invariant Communication Complexity

This module defines the objects of `lipics-stacs-2024-39` ("Quantum and Classical Communication
Complexity of Permutation-Invariant Functions", LIPIcs STACS 2024):

- Partial Boolean functions (`PartialBoolFun`), permutation-invariant functions (`IsPermInvariant`),
  their Hamming-weight slices `sliceFun`, and non-triviality (`IsNonTrivial`) (Definition 8).
- Jumps (`IsJump`, `jumpSet`) (Definition 9) and the complexity measure `measureM` (Definition 12).
- The Set-Inclusion and Exact Set-Inclusion problems `setInc` and `esetInc` (Definition 10).
- Incomplete-matrix approximate rank `ApproxMatrix`, `approxRank`, and `approxRankFun`
  (Definition 11).
- Deterministic and randomized communication complexity of partial functions (`detComplexity`,
  `randComplexity`), reusing `Cslib.Communication.Protocol` and `Cslib.Communication.PublicCoin`.
- Two-party finite-dimensional quantum communication protocols (`QuantumProtocol`), public-coin
  mixtures (`PublicCoinQuantum`), and bounded-error quantum communication complexities without
  prior entanglement (`quantumComplexity`, `Q`) and with arbitrary prior entanglement
  (`entangledQuantumComplexity`, `Q*`).
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset

/-! ### Partial Boolean Functions and Permutation Invariance (Definition 8) -/

/-- A partial Boolean function on `n`-bit inputs: `some false` encodes `+1`, `some true` encodes
`-1` (matching `Cslib.Communication.signMatrix`), and `none` encodes undefined (`*`). -/
abbrev PartialBoolFun (n : ℕ) : Type := BitString n → BitString n → Option Bool

/-- The real sign value of an `Option Bool` entry: `some false ↦ 1`, `some true ↦ -1`,
`none ↦ 0`. -/
@[expose] def optSignVal : Option Bool → ℝ
  | none => 0
  | some false => 1
  | some true => -1

@[simp] theorem optSignVal_none : optSignVal none = 0 := rfl
@[simp] theorem optSignVal_some_false : optSignVal (some false) = 1 := rfl
@[simp] theorem optSignVal_some_true : optSignVal (some true) = -1 := rfl

/-- Embed a total Boolean function as a partial Boolean function. -/
@[expose] def ofTotal {n : ℕ} (f : BitString n → BitString n → Bool) : PartialBoolFun n :=
  fun x y ↦ some (f x y)

@[simp] theorem ofTotal_apply {n : ℕ} (f : BitString n → BitString n → Bool)
    (x y : BitString n) : ofTotal f x y = some (f x y) := rfl

/-- Pointwise bitwise AND of two `n`-bit strings. -/
@[expose] def bitAnd {n : ℕ} (x y : BitString n) : BitString n :=
  fun i ↦ x i && y i

@[simp] theorem bitAnd_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    bitAnd x y i = (x i && y i) := rfl

/-- Pointwise bitwise NOT of an `n`-bit string. -/
@[expose] def bitNot {n : ℕ} (x : BitString n) : BitString n :=
  fun i ↦ !x i

@[simp] theorem bitNot_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitNot x i = !x i := rfl

/-- Pointwise bitwise XOR of two `n`-bit strings. -/
@[expose] def bitXor {n : ℕ} (x y : BitString n) : BitString n :=
  fun i ↦ x i ^^ y i

@[simp] theorem bitXor_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    bitXor x y i = (x i ^^ y i) := rfl

/-- Permute the coordinates of an `n`-bit string by `π : Equiv.Perm (Fin n)`. -/
@[expose] def permBitString {n : ℕ} (π : Equiv.Perm (Fin n)) (x : BitString n) : BitString n :=
  fun i ↦ x (π i)

@[simp] theorem permBitString_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : BitString n)
    (i : Fin n) : permBitString π x i = x (π i) := rfl

/-- A partial Boolean function `f` is **permutation-invariant** (Definition 8) if
`f (x ∘ π) (y ∘ π) = f x y` for all inputs `x, y` and all coordinate permutations `π`. -/
@[expose] def IsPermInvariant {n : ℕ} (f : PartialBoolFun n) : Prop :=
  ∀ (x y : BitString n) (π : Equiv.Perm (Fin n)),
    f (permBitString π x) (permBitString π y) = f x y

/-- A total Boolean function `f` is permutation-invariant if `ofTotal f` is. -/
@[expose] def IsPermInvariantTotal {n : ℕ} (f : BitString n → BitString n → Bool) : Prop :=
  IsPermInvariant (ofTotal f)

/-- Canonical pair of `n`-bit strings with weights `a`, `b` and intersection weight `z`, valid
whenever `z ≤ a`, `z ≤ b`, and `a + b ≤ n + z`. -/
@[expose] def canonicalPair (n a b z : ℕ) : BitString n × BitString n :=
  (fun i ↦ decide (i.val < a),
   fun i ↦ decide (i.val < z ∨ (a ≤ i.val ∧ i.val < a + (b - z))))

theorem canonicalPair_fst_apply (n a b z : ℕ) (i : Fin n) :
    (canonicalPair n a b z).1 i = decide (i.val < a) := rfl

theorem canonicalPair_snd_apply (n a b z : ℕ) (i : Fin n) :
    (canonicalPair n a b z).2 i = decide (i.val < z ∨ (a ≤ i.val ∧ i.val < a + (b - z))) := rfl

theorem weight_canonicalPair_fst {n a b z : ℕ} (ha : a ≤ n) :
    weight (canonicalPair n a b z).1 = a := by
  classical
  simp only [canonicalPair, weight, decide_eq_true_eq]
  trans #(Finset.range a)
  · refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < a := mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk' ha⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩
  · exact card_range a

private theorem card_fin_filter_lt_eq {n a : ℕ} (ha : a ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.val < a) = a := by
  simpa [canonicalPair, weight, decide_eq_true_eq] using
    weight_canonicalPair_fst (n := n) (a := a) (b := 0) (z := 0) ha

theorem weight_canonicalPair_snd {n a b z : ℕ} (hza : z ≤ a) (hzb : z ≤ b) (hab : a + b ≤ n + z) :
    weight (canonicalPair n a b z).2 = b := by
  classical
  simp only [canonicalPair, weight, decide_eq_true_eq]
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ i.val < z)
      (univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + (b - z)) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : (univ.filter fun i : Fin n ↦ i.val < z ∨ (a ≤ i.val ∧ i.val < a + (b - z))) =
      (univ.filter fun i : Fin n ↦ i.val < z) ∪
        (univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + (b - z)) := by
    ext i; simp
  rw [hunion, card_union_of_disjoint hdisj]
  have h1 : #(univ.filter fun i : Fin n ↦ i.val < z) = z :=
    card_fin_filter_lt_eq (by omega)
  have h2 : #(univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + (b - z)) = b - z := by
    trans #(Finset.range (b - z))
    · refine card_bij (fun i _ ↦ i.val - a) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro k hk
        have hk' : k < b - z := mem_range.mp hk
        exact ⟨⟨a + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by simp⟩
    · exact card_range (b - z)
  rw [h1, h2]
  omega

theorem weight_bitAnd_canonicalPair {n a b z : ℕ} (hza : z ≤ a) (hzb : z ≤ b)
    (hab : a + b ≤ n + z) :
    weight (bitAnd (canonicalPair n a b z).1 (canonicalPair n a b z).2) = z := by
  classical
  have hpred : (univ.filter fun i : Fin n ↦
      bitAnd (canonicalPair n a b z).1 (canonicalPair n a b z).2 i = true) =
      (univ.filter fun i : Fin n ↦ i.val < z) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, bitAnd, canonicalPair, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  rw [weight, hpred]
  exact card_fin_filter_lt_eq (by omega)

/-- Two pairs of `n`-bit strings with the same weights `|x|, |y|` and intersection weight `|x ∧ y|`
are related by a coordinate permutation. -/
theorem exists_perm_of_weights_eq {n : ℕ} {x y x' y' : BitString n}
    (hx : weight x = weight x') (hy : weight y = weight y')
    (hxy : weight (bitAnd x y) = weight (bitAnd x' y')) :
    ∃ π : Equiv.Perm (Fin n), permBitString π x' = x ∧ permBitString π y' = y := by
  classical
  let part (u v : BitString n) (p : Bool × Bool) : Finset (Fin n) :=
    univ.filter fun i ↦ (u i, v i) = p
  have hcard11 : #(part x y (true, true)) = #(part x' y' (true, true)) := by
    have h (u v : BitString n) : #(part u v (true, true)) = weight (bitAnd u v) := by
      simp only [part, weight, bitAnd]
      congr 1
    rw [h, h, hxy]
  have hcard10 : #(part x y (true, false)) = #(part x' y' (true, false)) := by
    have h (u v : BitString n) :
        #(part u v (true, true)) + #(part u v (true, false)) = weight u := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun i _ h1 h2 ↦ by simp_all), weight]
      congr 1; ext i
      cases hv : v i <;> simp [hv]
    have h1 := h x y
    have h2 := h x' y'
    omega
  have hcard01 : #(part x y (false, true)) = #(part x' y' (false, true)) := by
    have h (u v : BitString n) :
        #(part u v (true, true)) + #(part u v (false, true)) = weight v := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun i _ h1 h2 ↦ by simp_all), weight]
      congr 1; ext i
      cases hu : u i <;> simp [hu]
    have h1 := h x y
    have h2 := h x' y'
    omega
  have hcard00 : #(part x y (false, false)) = #(part x' y' (false, false)) := by
    have h (u v : BitString n) :
        ∑ p : Bool × Bool, #(part u v p) = n := by
      have : ∑ p : Bool × Bool, #(part u v p) = #(univ.biUnion (part u v)) := by
        rw [card_biUnion]
        intro p _ q _ hpq
        exact disjoint_filter.mpr fun i _ h1 h2 ↦ hpq (h1.symm.trans h2)
      rw [this]
      have huniv : univ.biUnion (part u v) = (univ : Finset (Fin n)) := by
        ext i; simp [part]
      rw [huniv, card_univ, Fintype.card_fin]
    have h1 := h x y
    have h2 := h x' y'
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h1 h2
    omega
  have hcard : ∀ p : Bool × Bool, Fintype.card (part x y p) = Fintype.card (part x' y' p) := by
    rintro ⟨a, b⟩
    simp only [Fintype.card_coe]
    cases a <;> cases b
    · exact hcard00
    · exact hcard01
    · exact hcard10
    · exact hcard11
  let e : ∀ p : Bool × Bool, part x y p ≃ part x' y' p :=
    fun p ↦ Fintype.equivOfCardEq (hcard p)
  let eq1 : Fin n ≃ Σ p : Bool × Bool, part x y p :=
    { toFun := fun i ↦ ⟨(x i, y i), ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨p, ⟨i, hi⟩⟩ ↦ by
        have hp : (x i, y i) = p := (mem_filter.mp hi).2
        cases hp; rfl }
  let eq2 : Fin n ≃ Σ p : Bool × Bool, part x' y' p :=
    { toFun := fun i ↦ ⟨(x' i, y' i), ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨p, ⟨i, hi⟩⟩ ↦ by
        have hp : (x' i, y' i) = p := (mem_filter.mp hi).2
        cases hp; rfl }
  let π : Equiv.Perm (Fin n) := (eq1.trans (Equiv.sigmaCongrRight e)).trans eq2.symm
  refine ⟨π, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hmem := (e (x i, y i) ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩).2
    have hp := (mem_filter.mp hmem).2
    exact congrArg Prod.fst hp
  · have hmem := (e (x i, y i) ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩).2
    have hp := (mem_filter.mp hmem).2
    exact congrArg Prod.snd hp

/-- The Hamming-weight slice `f_{a,b}(z)` of a permutation-invariant function `f` (Equation (1)).
Evaluates `f` on `canonicalPair n a b z` for feasible `(a, b, z)`, and returns `none` outside the
feasible range `max(0, a + b - n) ≤ z ≤ min(a, b)`. -/
@[expose] def sliceFun {n : ℕ} (f : PartialBoolFun n) (a b z : ℕ) : Option Bool :=
  if a ≤ n ∧ b ≤ n ∧ z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z then
    f (canonicalPair n a b z).1 (canonicalPair n a b z).2
  else
    none

theorem sliceFun_eq_ite {n : ℕ} (f : PartialBoolFun n) (a b z : ℕ) :
    sliceFun f a b z =
      if a ≤ n ∧ b ≤ n ∧ z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z then
        f (canonicalPair n a b z).1 (canonicalPair n a b z).2
      else
        none := rfl

/-- **Equation (1)**: For any permutation-invariant function `f` and any inputs `x, y` of weights
`a = |x|` and `b = |y|`, `f x y = sliceFun f a b |x ∧ y|`. -/
theorem eq_sliceFun_of_isPermInvariant {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f)
    (x y : BitString n) :
    f x y = sliceFun f (weight x) (weight y) (weight (bitAnd x y)) := by
  have ha : weight x ≤ n := weight_le_length x
  have hb : weight y ≤ n := weight_le_length y
  have hza : weight (bitAnd x y) ≤ weight x := by
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bitAnd, Bool.and_eq_true] at hi ⊢
    exact hi.1
  have hzb : weight (bitAnd x y) ≤ weight y := by
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bitAnd, Bool.and_eq_true] at hi ⊢
    exact hi.2
  have hab : weight x + weight y ≤ n + weight (bitAnd x y) := by
    classical
    have hcard : #(univ.filter fun i : Fin n ↦ x i = true ∨ y i = true) ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true ∨ y i = true)
    have hunion : (univ.filter fun i : Fin n ↦ x i = true ∨ y i = true) =
        (univ.filter fun i : Fin n ↦ x i = true) ∪ (univ.filter fun i : Fin n ↦ y i = true) := by
      ext i; simp
    have hinter : (univ.filter fun i : Fin n ↦ x i = true) ∩
        (univ.filter fun i : Fin n ↦ y i = true) =
        (univ.filter fun i : Fin n ↦ bitAnd x y i = true) := by
      ext i; simp [bitAnd, Bool.and_eq_true]
    have hcu := card_union_add_card_inter
      (univ.filter fun i : Fin n ↦ x i = true) (univ.filter fun i : Fin n ↦ y i = true)
    rw [← hunion, hinter] at hcu
    change weight x + weight y ≤ n + weight (bitAnd x y)
    simp only [weight]
    omega
  simp only [sliceFun, ha, hb, hza, hzb, hab, and_self, ↓reduceIte]
  obtain ⟨π, hπx, hπy⟩ := exists_perm_of_weights_eq
    (x := x) (y := y)
    (x' := (canonicalPair n (weight x) (weight y) (weight (bitAnd x y))).1)
    (y' := (canonicalPair n (weight x) (weight y) (weight (bitAnd x y))).2)
    (weight_canonicalPair_fst ha).symm
    (weight_canonicalPair_snd hza hzb hab).symm
    (weight_bitAnd_canonicalPair hza hzb hab).symm
  have h := hf (canonicalPair n (weight x) (weight y) (weight (bitAnd x y))).1
    (canonicalPair n (weight x) (weight y) (weight (bitAnd x y))).2 π
  rw [hπx, hπy] at h
  exact h

/-- A slice `f_{a,b}` is **non-constant** (on its defined domain) if it takes two distinct Boolean
values at two feasible intersection weights. -/
@[expose] def SliceNonConstant {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) : Prop :=
  ∃ z₁ z₂ v₁ v₂, sliceFun f a b z₁ = some v₁ ∧ sliceFun f a b z₂ = some v₂ ∧ v₁ ≠ v₂

/-- A permutation-invariant function `f` is **non-trivial** (Definition 8) if there exist weights
`a, b ≤ n` such that `f_{a,b}` is not constant on its defined domain. -/
@[expose] def IsNonTrivial {n : ℕ} (f : PartialBoolFun n) : Prop :=
  ∃ a ≤ n, ∃ b ≤ n, SliceNonConstant f a b

/-! ### Jumps and Measure `m(f)` (Definitions 9 and 12) -/

/-- `(c, g)` is a **jump** in `f_{a,b}` (Definition 9) if `l = c - g` and `u = c + g` are integers
with `l < u`, `f_{a,b}(l)` and `f_{a,b}(u)` are distinct defined Boolean values, and `f_{a,b}(r)`
is undefined for all integers `l < r < u`. -/
@[expose] def IsJump {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) (c g : ℝ) : Prop :=
  ∃ l u : ℕ, l < u ∧ (l : ℝ) = c - g ∧ (u : ℝ) = c + g ∧
    ∃ v₁ v₂ : Bool, sliceFun f a b l = some v₁ ∧ sliceFun f a b u = some v₂ ∧ v₁ ≠ v₂ ∧
      ∀ r : ℕ, l < r → r < u → sliceFun f a b r = none

/-- The smallest of the four quantities `{a - c, c, b - c, n - a - b + c}`. -/
@[expose] def n1Val (n a b : ℕ) (c : ℝ) : ℝ :=
  min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))

/-- The second smallest of the four quantities `{a - c, c, b - c, n - a - b + c}` (as a multiset).
Explicitly, for any four reals `x₁, x₂, x₃, x₄`, the second smallest equals
`min (max (min x₁ x₂) (min x₃ x₄)) (min (max x₁ x₂) (max x₃ x₄))`. -/
@[expose] def n2Val (n a b : ℕ) (c : ℝ) : ℝ :=
  let x₁ : ℝ := (a : ℝ) - c
  let x₂ : ℝ := c
  let x₃ : ℝ := (b : ℝ) - c
  let x₄ : ℝ := (n : ℝ) - a - b + c
  min (max (min x₁ x₂) (min x₃ x₄)) (min (max x₁ x₂) (max x₃ x₄))

theorem n1Val_le_n2Val (n a b : ℕ) (c : ℝ) : n1Val n a b c ≤ n2Val n a b c := by
  by_cases h1 : (a : ℝ) - c ≤ c <;>
    by_cases h2 : (b : ℝ) - c ≤ (n : ℝ) - a - b + c <;>
    simp only [n1Val, n2Val, min_def, max_def, h1, h2, ↓reduceIte] <;>
    split_ifs <;> linarith

/-- The jump contribution `√(n₁ n₂) / g` for parameters `(n, a, b, c, g)`. -/
@[expose] noncomputable def jumpMeasure (n a b : ℕ) (c g : ℝ) : ℝ :=
  Real.sqrt (n1Val n a b c * n2Val n a b c) / g

theorem jumpMeasure_def (n a b : ℕ) (c g : ℝ) :
    jumpMeasure n a b c g = Real.sqrt (n1Val n a b c * n2Val n a b c) / g := rfl

/-- The finite set of integer endpoint pairs `(l, u)` corresponding to jumps in `f_{a,b}`. -/
@[expose] noncomputable def jumpEndpoints {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦
    p.1 < p.2 ∧
      ∃ v₁ v₂ : Bool, sliceFun f a b p.1 = some v₁ ∧ sliceFun f a b p.2 = some v₂ ∧ v₁ ≠ v₂ ∧
        ∀ r : ℕ, p.1 < r → r < p.2 → sliceFun f a b r = none

theorem mem_jumpEndpoints_iff {n : ℕ} {f : PartialBoolFun n} {a b l u : ℕ} :
    (l, u) ∈ jumpEndpoints f a b ↔
      IsJump f a b (((l : ℝ) + u) / 2) (((u : ℝ) - l) / 2) := by
  classical
  simp only [jumpEndpoints, mem_filter, mem_product, mem_range, IsJump]
  constructor
  · rintro ⟨⟨_, _⟩, hlu, v₁, v₂, h1, h2, hne, hmid⟩
    exact ⟨l, u, hlu, by ring, by ring, v₁, v₂, h1, h2, hne, hmid⟩
  · rintro ⟨l', u', hlu', hl', hu', v₁, v₂, h1, h2, hne, hmid⟩
    have hl_eq : l' = l := by
      have : (l' : ℝ) = l := by linarith
      exact_mod_cast this
    have hu_eq : u' = u := by
      have : (u' : ℝ) = u := by linarith
      exact_mod_cast this
    subst hl_eq; subst hu_eq
    have h1_feas : a ≤ n ∧ b ≤ n ∧ l' ≤ a ∧ l' ≤ b ∧ a + b ≤ n + l' := by
      by_contra h
      simp [sliceFun] at h1
      omega
    have h2_feas : a ≤ n ∧ b ≤ n ∧ u' ≤ a ∧ u' ≤ b ∧ a + b ≤ n + u' := by
      by_contra h
      simp [sliceFun] at h2
      omega
    refine ⟨⟨by omega, by omega⟩, hlu', v₁, v₂, h1, h2, hne, hmid⟩

/-- The complexity measure `m(f)` of a permutation-invariant function `f` (Definition 12):
the maximum of `√(n₁ n₂) / g` over all `a, b ≤ n` and all jumps `(c, g)` in `f_{a,b}`, or `0` if
there are no jumps. -/
@[expose] noncomputable def measureM {n : ℕ} (f : PartialBoolFun n) : ℝ :=
  Finset.fold max (0 : ℝ) id
    (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).biUnion fun ab ↦
      (jumpEndpoints f ab.1 ab.2).image fun p ↦
        jumpMeasure n ab.1 ab.2 (((p.1 : ℝ) + p.2) / 2) (((p.2 : ℝ) - p.1) / 2))

private theorem le_fold_max_self (s : Finset ℝ) (x₀ : ℝ) : x₀ ≤ s.fold max x₀ id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private theorem mem_le_fold_max {s : Finset ℝ} {x₀ x : ℝ} (hx : x ∈ s) :
    x ≤ s.fold max x₀ id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private theorem fold_max_le_iff {s : Finset ℝ} {x₀ B : ℝ} :
    s.fold max x₀ id ≤ B ↔ x₀ ≤ B ∧ ∀ x ∈ s, x ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    constructor
    · rintro ⟨haB, hx₀, hs⟩
      refine ⟨hx₀, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxs
      · exact haB
      · exact hs x hxs
    · rintro ⟨hx₀, hall⟩
      exact ⟨hall a (mem_insert_self _ _), hx₀, fun x hx ↦ hall x (mem_insert_of_mem hx)⟩

theorem measureM_nonneg {n : ℕ} (f : PartialBoolFun n) : 0 ≤ measureM f := by
  unfold measureM
  exact le_fold_max_self _ _

theorem jumpMeasure_le_measureM {n a b : ℕ} {f : PartialBoolFun n} {c g : ℝ}
    (ha : a ≤ n) (hb : b ≤ n) (hjump : IsJump f a b c g) :
    jumpMeasure n a b c g ≤ measureM f := by
  obtain ⟨l, u, hlu, hl, hu, v₁, v₂, h1, h2, hne, hmid⟩ := hjump
  have hc : c = ((l : ℝ) + u) / 2 := by linarith
  have hg : g = ((u : ℝ) - l) / 2 := by linarith
  rw [hc, hg]
  unfold measureM
  refine mem_le_fold_max ?_
  rw [mem_biUnion]
  refine ⟨(a, b), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
  rw [mem_image]
  refine ⟨(l, u), ?_, rfl⟩
  rw [mem_jumpEndpoints_iff]
  exact ⟨l, u, hlu, by ring, by ring, v₁, v₂, h1, h2, hne, hmid⟩

theorem measureM_le_iff {n : ℕ} {f : PartialBoolFun n} {B : ℝ} :
    measureM f ≤ B ↔
      0 ≤ B ∧ ∀ a ≤ n, ∀ b ≤ n, ∀ c g : ℝ, IsJump f a b c g → jumpMeasure n a b c g ≤ B := by
  unfold measureM
  rw [fold_max_le_iff]
  constructor
  · rintro ⟨hB, hall⟩
    refine ⟨hB, fun a ha b hb c g hj ↦ ?_⟩
    obtain ⟨l, u, hlu, hl, hu, v₁, v₂, h1, h2, hne, hmid⟩ := hj
    have hc : c = ((l : ℝ) + u) / 2 := by linarith
    have hg : g = ((u : ℝ) - l) / 2 := by linarith
    rw [hc, hg]
    refine hall _ (mem_biUnion.mpr ⟨(a, b),
      mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      mem_image.mpr ⟨(l, u), mem_jumpEndpoints_iff.mpr
        ⟨l, u, hlu, by ring, by ring, v₁, v₂, h1, h2, hne, hmid⟩, rfl⟩⟩)
  · rintro ⟨hB, hall⟩
    refine ⟨hB, fun x hx ↦ ?_⟩
    rw [mem_biUnion] at hx
    rcases hx with ⟨⟨a, b⟩, hab, hxq⟩
    rw [mem_product, mem_range, mem_range] at hab
    rw [mem_image] at hxq
    rcases hxq with ⟨⟨l, u⟩, hlu, rfl⟩
    rw [mem_jumpEndpoints_iff] at hlu
    exact hall a (by omega) b (by omega) _ _ hlu

/-- If `(c, g)` is a jump in `f_{a,b}`, then `g > 0`, `g ≤ n1Val`, `g ≤ n2Val`, and
`1 ≤ jumpMeasure n a b c g`. -/
theorem one_le_jumpMeasure_of_isJump {n a b : ℕ} {f : PartialBoolFun n} {c g : ℝ}
    (hjump : IsJump f a b c g) :
    0 < g ∧ g ≤ n1Val n a b c ∧ g ≤ n2Val n a b c ∧ 1 ≤ jumpMeasure n a b c g := by
  obtain ⟨l, u, hlu, hl, hu, v₁, v₂, h1, h2, _, _⟩ := hjump
  have hg : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have h1_feas : a ≤ n ∧ b ≤ n ∧ l ≤ a ∧ l ≤ b ∧ a + b ≤ n + l := by
    by_contra h; simp [sliceFun, h] at h1
  have h2_feas : a ≤ n ∧ b ≤ n ∧ u ≤ a ∧ u ≤ b ∧ a + b ≤ n + u := by
    by_contra h; simp [sliceFun, h] at h2
  have hn1 : g ≤ n1Val n a b c := by
    simp only [n1Val, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (u : ℝ) ≤ a := by exact_mod_cast h2_feas.2.2.1
      linarith
    · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    · have : (u : ℝ) ≤ b := by exact_mod_cast h2_feas.2.2.2.1
      linarith
    · have : (a : ℝ) + b ≤ n + l := by exact_mod_cast h1_feas.2.2.2.2
      linarith
  have hn2 : g ≤ n2Val n a b c := hn1.trans (n1Val_le_n2Val n a b c)
  refine ⟨hg, hn1, hn2, ?_⟩
  rw [jumpMeasure, one_le_div hg]
  have hsq : g ^ 2 ≤ n1Val n a b c * n2Val n a b c := by nlinarith
  calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg.le).symm
    _ ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := Real.sqrt_le_sqrt hsq

/-- Any non-constant slice `f_{a,b}` contains at least one jump `(c, g)`. -/
theorem exists_isJump_of_sliceNonConstant {n a b : ℕ} {f : PartialBoolFun n}
    (hnc : SliceNonConstant f a b) :
    ∃ c g, IsJump f a b c g := by
  classical
  obtain ⟨z₁, z₂, v₁, v₂, h1, h2, hne⟩ := hnc
  wlog hlt : z₁ < z₂ generalizing z₁ z₂ v₁ v₂
  · have hgt : z₂ < z₁ := by
      rcases lt_trichotomy z₁ z₂ with h | rfl | h
      · exact absurd h hlt
      · exact absurd (Option.some.inj (h1.symm.trans h2)) hne
      · exact h
    exact this z₂ z₁ v₂ v₁ h2 h1 hne.symm hgt
  -- Strong induction on `z₂ - z₁`
  induction hd : z₂ - z₁ using Nat.strong_induction_on generalizing z₁ z₂ v₁ v₂ with
  | _ d ih =>
    by_cases hmid : ∃ r, z₁ < r ∧ r < z₂ ∧ sliceFun f a b r ≠ none
    · obtain ⟨r, hr1, hr2, hrdef⟩ := hmid
      cases hfr : sliceFun f a b r with
      | none => exact absurd hfr hrdef
      | some vr =>
        by_cases hvr : v₁ ≠ vr
        · exact ih (r - z₁) (by omega) z₁ r v₁ vr h1 hfr hvr hr1 rfl
        · push Not at hvr
          subst hvr
          exact ih (z₂ - r) (by omega) r z₂ v₁ v₂ hfr h2 hne hr2 rfl
    · push Not at hmid
      refine ⟨((z₁ : ℝ) + z₂) / 2, ((z₂ : ℝ) - z₁) / 2, z₁, z₂, hlt, by ring, by ring,
        v₁, v₂, h1, h2, hne, hmid⟩

/-- Every non-trivial permutation-invariant function has `measureM f ≥ 1`. -/
theorem one_le_measureM_of_isNonTrivial {n : ℕ} {f : PartialBoolFun n} (hnt : IsNonTrivial f) :
    1 ≤ measureM f := by
  obtain ⟨a, ha, b, hb, hnc⟩ := hnt
  obtain ⟨c, g, hj⟩ := exists_isJump_of_sliceNonConstant hnc
  exact (one_le_jumpMeasure_of_isJump hj).2.2.2.trans (jumpMeasure_le_measureM ha hb hj)

/-! ### Set-Inclusion and Exact Set-Inclusion Problems (Definition 10) -/

/-- The **Set-Inclusion Problem** `SetInc_{a,b,c,g}^n` (Definition 10):
outputs `some true` (`-1`) if `|x| = a, |y| = b, |x ∧ y| ≤ c - g`,
`some false` (`+1`) if `|x| = a, |y| = b, |x ∧ y| ≥ c + g`, and `none` (`*`) otherwise. -/
@[expose] noncomputable def setInc (n a b : ℕ) (c g : ℝ) : PartialBoolFun n := by
  classical
  exact fun x y ↦
    if weight x = a ∧ weight y = b then
      if (weight (bitAnd x y) : ℝ) ≤ c - g then some true
      else if c + g ≤ (weight (bitAnd x y) : ℝ) then some false
      else none
    else none

/-- The **Exact Set-Inclusion Problem** `ESetInc_{a,b,c,g}^n` (Definition 10):
outputs `some true` (`-1`) if `|x| = a, |y| = b, |x ∧ y| = c - g`,
`some false` (`+1`) if `|x| = a, |y| = b, |x ∧ y| = c + g`, and `none` (`*`) otherwise. -/
@[expose] noncomputable def esetInc (n a b : ℕ) (c g : ℝ) : PartialBoolFun n := by
  classical
  exact fun x y ↦
    if weight x = a ∧ weight y = b then
      if (weight (bitAnd x y) : ℝ) = c - g then some true
      else if (weight (bitAnd x y) : ℝ) = c + g then some false
      else none
    else none

theorem setInc_apply (n a b : ℕ) (c g : ℝ) (x y : BitString n) :
    setInc n a b c g x y =
      by
        classical
        exact if weight x = a ∧ weight y = b then
          if (weight (bitAnd x y) : ℝ) ≤ c - g then some true
          else if c + g ≤ (weight (bitAnd x y) : ℝ) then some false
          else none
        else none := by
  rfl

theorem esetInc_apply (n a b : ℕ) (c g : ℝ) (x y : BitString n) :
    esetInc n a b c g x y =
      by
        classical
        exact if weight x = a ∧ weight y = b then
          if (weight (bitAnd x y) : ℝ) = c - g then some true
          else if (weight (bitAnd x y) : ℝ) = c + g then some false
          else none
        else none := by
  rfl

theorem isPermInvariant_setInc (n a b : ℕ) (c g : ℝ) : IsPermInvariant (setInc n a b c g) := by
  classical
  intro x y π
  have hw (u : BitString n) : weight (permBitString π u) = weight u :=
    BitString.weight_comp_equiv u π
  have heq : bitAnd (permBitString π x) (permBitString π y) = (bitAnd x y) ∘ π := rfl
  have hand : weight (bitAnd (permBitString π x) (permBitString π y)) = weight (bitAnd x y) := by
    rw [heq]; exact BitString.weight_comp_equiv (bitAnd x y) π
  simp only [setInc, hw, hand]

theorem isPermInvariant_esetInc (n a b : ℕ) (c g : ℝ) : IsPermInvariant (esetInc n a b c g) := by
  classical
  intro x y π
  have hw (u : BitString n) : weight (permBitString π u) = weight u :=
    BitString.weight_comp_equiv u π
  have heq : bitAnd (permBitString π x) (permBitString π y) = (bitAnd x y) ∘ π := rfl
  have hand : weight (bitAnd (permBitString π x) (permBitString π y)) = weight (bitAnd x y) := by
    rw [heq]; exact BitString.weight_comp_equiv (bitAnd x y) π
  simp only [esetInc, hw, hand]

/-! ### Incomplete-Matrix Approximate Rank (Definition 11) -/

/-- A real matrix `A` **approximates** an incomplete Boolean matrix `F : X → Y → Option Bool` with
error `ε` (Definition 11) if `|A x y - optSignVal (F x y)| ≤ ε` whenever `F x y ≠ none`, and
`|A x y| ≤ 1` for all `(x, y)`. -/
@[expose] def ApproxMatrix {X Y : Type*} (F : X → Y →
  Option Bool) (ε : ℝ) (A : Matrix X Y ℝ) : Prop :=
  (∀ x y v, F x y = some v → |A x y - optSignVal (some v)| ≤ ε) ∧
  (∀ x y, |A x y| ≤ 1)

/-- The **approximate rank** `approxRank ε F` of an incomplete Boolean matrix `F` (Definition 11):
the least rank among all real matrices `A` approximating `F` with error `ε`. -/
@[expose] noncomputable def approxRank {X Y : Type*} [Fintype Y] (ε : ℝ) (F : X → Y → Option Bool) :
    ℕ :=
  sInf {r : ℕ | ∃ A : Matrix X Y ℝ, ApproxMatrix F ε A ∧ A.rank = r}

/-- The default `ε = 2/3` approximate rank `approxRankFun f` of a partial Boolean function `f`. -/
@[expose] noncomputable def approxRankFun {X Y : Type*} [Fintype Y] (F : X → Y → Option Bool) : ℕ :=
  approxRank (2 / 3) F

theorem approxRankFun_def {X Y : Type*} [Fintype Y] (F : X → Y → Option Bool) :
    approxRankFun F = approxRank (2 / 3) F := rfl

theorem approxMatrix_exact {X Y : Type*} (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ApproxMatrix F ε (Matrix.of fun x y ↦ optSignVal (F x y)) := by
  refine ⟨fun x y v hv ↦ by simp [hv, hε], fun x y ↦ ?_⟩
  cases h : F x y with
  | none => simp [h]
  | some b => cases b <;> simp [h]

theorem exists_approxMatrix_rank_eq {X Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    (F : X → Y → Option Bool) :
    ∃ A : Matrix X Y ℝ, ApproxMatrix F ε A ∧ A.rank = approxRank ε F := by
  have hne : {r : ℕ | ∃ A : Matrix X Y ℝ, ApproxMatrix F ε A ∧ A.rank = r}.Nonempty :=
    ⟨(Matrix.of fun x y ↦ optSignVal (F x y)).rank,
      ⟨Matrix.of fun x y ↦ optSignVal (F x y), approxMatrix_exact F hε, rfl⟩⟩
  exact Nat.sInf_mem hne

theorem approxRank_le_rank {X Y : Type*} [Fintype Y] {ε : ℝ} {F : X → Y → Option Bool}
    {A : Matrix X Y ℝ} (hA : ApproxMatrix F ε A) :
    approxRank ε F ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

theorem le_approxRank_iff {X Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    {F : X → Y → Option Bool} {r : ℕ} :
    r ≤ approxRank ε F ↔ ∀ A : Matrix X Y ℝ, ApproxMatrix F ε A → r ≤ A.rank := by
  refine ⟨fun h A hA ↦ h.trans (approxRank_le_rank hA), fun h ↦ ?_⟩
  obtain ⟨A, hA, hr⟩ := exists_approxMatrix_rank_eq hε F
  exact hr ▸ h A hA

/-! ### Classical Communication Complexity for Partial Functions -/

/-- The relation solved by a protocol computing a partial Boolean function `f`: on defined inputs
`f x y = some v`, the protocol must output `v`; on undefined inputs `f x y = none`, any output is
accepted. -/
@[expose] def PartialRel {X Y : Type*} (f : X → Y → Option Bool) : X → Y → Bool → Prop :=
  fun x y b ↦ ∀ v, f x y = some v → b = v

theorem PartialRel_def {X Y : Type*} (f : X → Y → Option Bool) (x : X) (y : Y) (b : Bool) :
    PartialRel f x y b ↔ ∀ v, f x y = some v → b = v := Iff.rfl

/-- Deterministic communication complexity `D(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def detComplexity {X Y : Type*} (f : X → Y → Option Bool) : ℕ∞ :=
  Protocol.ecomplexity (PartialRel f) Set.univ Set.univ

/-- Public-coin randomized communication complexity `R_ε(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def randComplexityEps {X Y : Type*} (ε : ℝ) (f : X → Y → Option Bool) :
    ℕ∞ :=
  PublicCoin.ecomplexity ε (PartialRel f) Set.univ Set.univ

/-- Bounded-error (`ε = 1/3`) public-coin randomized communication complexity `R(f)`. -/
@[expose] noncomputable def randComplexity {X Y : Type*} (f : X → Y → Option Bool) : ℕ∞ :=
  randComplexityEps (1 / 3) f

/-! ### Two-Party Quantum Communication Model (`Q` and `Q*`) -/

/-- One single-qubit communication step in a two-party quantum protocol with workspace dimensions
`dA` (Alice) and `dB` (Bob) and a 1-qubit channel `Bool`: either Alice applies an input-dependent
unitary to `Fin dA × Bool`, or Bob applies an input-dependent unitary to `Bool × Fin dB`. -/
inductive QuantumStep (X Y : Type*) (dA dB : ℕ) where
  | alice (U : X → (EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool)))
  | bob (V : Y → (EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB)))

/-- Lift a unitary on `Fin dA` to `Fin dA × Bool × Fin dB` acting trivially on `Bool × Fin dB`. -/
@[expose] noncomputable def liftAliceWorkspace {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, p.2.1, p.2.2))).ofLp p.1
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦ (ψ₁ + ψ₂).ofLp (a', c, b)) =
        (WithLp.toLp 2 fun a' ↦ ψ₁.ofLp (a', c, b)) +
        (WithLp.toLp 2 fun a' ↦ ψ₂.ofLp (a', c, b)) := rfl
    change (U (WithLp.toLp 2 fun a' ↦ (ψ₁ + ψ₂).ofLp (a', c, b))).ofLp a =
      (U (WithLp.toLp 2 fun a' ↦ ψ₁.ofLp (a', c, b))).ofLp a +
      (U (WithLp.toLp 2 fun a' ↦ ψ₂.ofLp (a', c, b))).ofLp a
    rw [h, U.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦ (r • ψ).ofLp (a', c, b)) =
        r • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b)) := rfl
    change (U (WithLp.toLp 2 fun a' ↦ (r • ψ).ofLp (a', c, b))).ofLp a =
      r * (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b))).ofLp a
    rw [h, U.map_smul]; rfl

/-- Lift a unitary on `Fin dB` to `Fin dA × Bool × Fin dB` acting trivially on `Fin dA × Bool`. -/
@[expose] noncomputable def liftBobWorkspace {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (V (WithLp.toLp 2 fun b ↦ ψ.ofLp (p.1, p.2.1, b))).ofLp p.2.2
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦ (ψ₁ + ψ₂).ofLp (a, c, b')) =
        (WithLp.toLp 2 fun b' ↦ ψ₁.ofLp (a, c, b')) +
        (WithLp.toLp 2 fun b' ↦ ψ₂.ofLp (a, c, b')) := rfl
    change (V (WithLp.toLp 2 fun b' ↦ (ψ₁ + ψ₂).ofLp (a, c, b'))).ofLp b =
      (V (WithLp.toLp 2 fun b' ↦ ψ₁.ofLp (a, c, b'))).ofLp b +
      (V (WithLp.toLp 2 fun b' ↦ ψ₂.ofLp (a, c, b'))).ofLp b
    rw [h, V.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦ (r • ψ).ofLp (a, c, b')) =
        r • (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b')) := rfl
    change (V (WithLp.toLp 2 fun b' ↦ (r • ψ).ofLp (a, c, b'))).ofLp b =
      r * (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b'))).ofLp b
    rw [h, V.map_smul]; rfl

/-- Lift a unitary on `Fin dA × Bool` to `Fin dA × Bool × Fin dB` acting trivially on `Fin dB`. -/
@[expose] noncomputable def liftAliceChannel {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, p.2.2))).ofLp (p.1, p.2.1)
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Fin dA × Bool ↦ (ψ₁ + ψ₂).ofLp (q.1, q.2, b)) =
        (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ₁.ofLp (q.1, q.2, b)) +
        (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ₂.ofLp (q.1, q.2, b)) := rfl
    change (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ (ψ₁ + ψ₂).ofLp (q.1, q.2, b))).ofLp (a, c) =
      (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ₁.ofLp (q.1, q.2, b))).ofLp (a, c) +
      (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ₂.ofLp (q.1, q.2, b))).ofLp (a, c)
    rw [h, U.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Fin dA × Bool ↦ (r • ψ).ofLp (q.1, q.2, b)) =
        r • (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b)) := rfl
    change (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ (r • ψ).ofLp (q.1, q.2, b))).ofLp (a, c) =
      r * (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b))).ofLp (a, c)
    rw [h, U.map_smul]; rfl

/-- Lift a unitary on `Bool × Fin dB` to `Fin dA × Bool × Fin dB` acting trivially on `Fin dA`. -/
@[expose] noncomputable def liftBobChannel {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (p.1, q.1, q.2))).ofLp (p.2.1, p.2.2)
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × Fin dB ↦ (ψ₁ + ψ₂).ofLp (a, q.1, q.2)) =
        (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ₁.ofLp (a, q.1, q.2)) +
        (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ₂.ofLp (a, q.1, q.2)) := rfl
    change (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ (ψ₁ + ψ₂).ofLp (a, q.1, q.2))).ofLp (c, b) =
      (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ₁.ofLp (a, q.1, q.2))).ofLp (c, b) +
      (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ₂.ofLp (a, q.1, q.2))).ofLp (c, b)
    rw [h, V.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × Fin dB ↦ (r • ψ).ofLp (a, q.1, q.2)) =
        r • (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (a, q.1, q.2)) := rfl
    change (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ (r • ψ).ofLp (a, q.1, q.2))).ofLp (c, b) =
      r * (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (a, q.1, q.2))).ofLp (c, b)
    rw [h, V.map_smul]; rfl

theorem liftAliceWorkspace_apply {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftAliceWorkspace U ψ).ofLp (a, c, b) =
      (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b))).ofLp a := rfl

theorem liftBobWorkspace_apply {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftBobWorkspace V ψ).ofLp (a, c, b) =
      (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b'))).ofLp b := rfl

theorem liftAliceChannel_apply {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftAliceChannel U ψ).ofLp (a, c, b) =
      (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b))).ofLp (a, c) := rfl

theorem liftBobChannel_apply {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftBobChannel V ψ).ofLp (a, c, b) =
      (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (a, q.1, q.2))).ofLp (c, b) := rfl

theorem norm_liftAliceWorkspace {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftAliceWorkspace U ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftAliceWorkspace U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, c, b)))
    simpa only [EuclideanSpace.norm_sq_eq, liftAliceWorkspace, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply] using this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_liftBobWorkspace {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftBobWorkspace V ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftBobWorkspace V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have := congrArg (· ^ 2) (V.norm_map (WithLp.toLp 2 fun b ↦ ψ.ofLp (a, c, b)))
    simpa only [EuclideanSpace.norm_sq_eq, liftBobWorkspace, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply] using this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_liftAliceChannel {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftAliceChannel U ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftAliceChannel U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcomm (f : Fin dA → Bool → Fin dB → ℝ) :
        ∑ a, ∑ c, ∑ b, f a c b = ∑ b, ∑ a, ∑ c, f a c b := by
      calc ∑ a, ∑ c, ∑ b, f a c b
          = ∑ a, ∑ b, ∑ c, f a c b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ c, f a c b := Finset.sum_comm
    rw [hcomm, hcomm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have := congrArg (· ^ 2)
      (U.norm_map (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b)))
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, liftAliceChannel,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] using this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_liftBobChannel {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftBobChannel V ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftBobChannel V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have := congrArg (· ^ 2)
      (V.norm_map (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (a, q.1, q.2)))
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, liftBobChannel,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] using this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Apply a single communication step to a joint state. -/
@[expose] noncomputable def applyStep {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y) :
    QuantumStep X Y dA dB →
      EuclideanSpace ℂ (Fin dA × Bool × Fin dB) → EuclideanSpace ℂ (Fin dA × Bool × Fin dB)
  | .alice U, ψ => liftAliceChannel (U x) ψ
  | .bob V, ψ => liftBobChannel (V y) ψ

theorem norm_applyStep {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y) (s : QuantumStep X Y dA dB)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖applyStep x y s ψ‖ = ‖ψ‖ := by
  cases s with
  | alice U => exact norm_liftAliceChannel (U x) ψ
  | bob V => exact norm_liftBobChannel (V y) ψ

/-- A finite-dimensional two-party **quantum communication protocol** (Yao / Cleve–Buhrman model).
The initial bipartite state `init` lives on `Fin dA × Fin dB` (with the channel initialized in
`|false⟩`), Alice and Bob apply initial local unitaries on their workspaces, then execute a list of
`steps.length` single-qubit communication steps, and finally Bob applies a local unitary on
`Bool × Fin dB` and measures the accepting set `accept y`. -/
structure QuantumProtocol (X Y : Type*) where
  /-- Dimension of Alice's private workspace. -/
  dA : ℕ
  /-- Dimension of Bob's private workspace. -/
  dB : ℕ
  /-- Initial bipartite pure state on Alice's and Bob's workspaces (arbitrary for `Q*`, product for
  `Q`). -/
  init : EuclideanSpace ℂ (Fin dA × Fin dB)
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Alice's initial local unitary on her workspace. -/
  initA : X → (EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA))
  /-- Bob's initial local unitary on his workspace. -/
  initB : Y → (EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB))
  /-- Sequence of single-qubit communication steps. -/
  steps : List (QuantumStep X Y dA dB)
  /-- Bob's final local unitary on the channel qubit and his workspace. -/
  finalB : Y → (EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
  /-- Bob's accepting measurement outcomes on `(channel, workspace)`. -/
  accept : Y → Finset (Bool × Fin dB)

namespace QuantumProtocol

variable {X Y : Type*}

/-- The communication cost (in qubits) of a quantum protocol. -/
@[expose] def cost (P : QuantumProtocol X Y) : ℕ := P.steps.length

theorem cost_def (P : QuantumProtocol X Y) : P.cost = P.steps.length := rfl

/-- Embed an initial bipartite state on `Fin dA × Fin dB` into `Fin dA × Bool × Fin dB` with the
channel qubit initialized to `|false⟩`. -/
@[expose] noncomputable def initState (P : QuantumProtocol X Y) :
    EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB) :=
  WithLp.toLp 2 fun p ↦ if p.2.1 then 0 else P.init.ofLp (p.1, p.2.2)

theorem initState_def (P : QuantumProtocol X Y) :
    P.initState = WithLp.toLp 2 fun p ↦ if p.2.1 then 0 else P.init.ofLp (p.1, p.2.2) := rfl

theorem initState_apply (P : QuantumProtocol X Y) (p : Fin P.dA × Bool × Fin P.dB) :
    P.initState.ofLp p = if p.2.1 then 0 else P.init.ofLp (p.1, p.2.2) := rfl

theorem norm_initState (P : QuantumProtocol X Y) : ‖P.initState‖ = 1 := by
  have hsq : ‖P.initState‖ ^ 2 = ‖P.init‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, initState,
      ite_true, Bool.false_eq_true, ite_false, norm_zero, zero_pow two_ne_zero]
    simp
  rw [P.norm_init, one_pow] at hsq
  nlinarith [norm_nonneg P.initState]

/-- The final joint quantum state of `P` on inputs `(x, y)` before Bob's measurement. -/
@[expose] noncomputable def finalState (P : QuantumProtocol X Y) (x : X) (y : Y) :
    EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB) :=
  let ψ₀ := liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState)
  let ψ₁ := P.steps.foldl (fun ψ s ↦ applyStep x y s ψ) ψ₀
  liftBobChannel (P.finalB y) ψ₁

theorem finalState_def (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.finalState x y =
      liftBobChannel (P.finalB y)
        (P.steps.foldl (fun ψ s ↦ applyStep x y s ψ)
          (liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState))) := rfl

theorem norm_finalState (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ‖P.finalState x y‖ = 1 := by
  unfold finalState
  rw [norm_liftBobChannel]
  have hfold : ∀ (l : List (QuantumStep X Y P.dA P.dB))
      (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)),
      ‖l.foldl (fun φ s ↦ applyStep x y s φ) ψ‖ = ‖ψ‖ := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons s rest ih =>
      intro ψ
      simp only [List.foldl_cons, ih, norm_applyStep]
  rw [hfold, norm_liftBobWorkspace, norm_liftAliceWorkspace, P.norm_initState]

/-- Acceptance probability (probability of outputting `true`, i.e., `-1`) of `P` on `(x, y)`. -/
@[expose] noncomputable def acceptProb (P : QuantumProtocol X Y) (x : X) (y : Y) : ℝ :=
  measureProb (P.finalState x y) (univ.filter fun p ↦ (p.2.1, p.2.2) ∈ P.accept y)

theorem acceptProb_def (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y =
      measureProb (P.finalState x y) (univ.filter fun p ↦ (p.2.1, p.2.2) ∈ P.accept y) := rfl

theorem acceptProb_nonneg (P : QuantumProtocol X Y) (x : X) (y : Y) : 0 ≤ P.acceptProb x y :=
  measureProb_nonneg _ _

theorem acceptProb_le_one (P : QuantumProtocol X Y) (x : X) (y : Y) : P.acceptProb x y ≤ 1 := by
  have h := measureProb_le_measureProb_univ (P.finalState x y)
    (univ.filter fun p ↦ (p.2.1, p.2.2) ∈ P.accept y)
  rw [measureProb_univ, P.norm_finalState, one_pow] at h
  exact h

/-- A quantum protocol uses **no prior entanglement** if its initial state `P.init` is a product
state `ψA ⊗ ψB` of unit vectors. -/
@[expose] def IsUnentangled (P : QuantumProtocol X Y) : Prop :=
  ∃ (ψA : EuclideanSpace ℂ (Fin P.dA)) (ψB : EuclideanSpace ℂ (Fin P.dB)),
    ‖ψA‖ = 1 ∧ ‖ψB‖ = 1 ∧ ∀ a b, P.init.ofLp (a, b) = ψA.ofLp a * ψB.ofLp b

theorem isUnentangled_def (P : QuantumProtocol X Y) :
    P.IsUnentangled ↔
      ∃ (ψA : EuclideanSpace ℂ (Fin P.dA)) (ψB : EuclideanSpace ℂ (Fin P.dB)),
        ‖ψA‖ = 1 ∧ ‖ψB‖ = 1 ∧ ∀ a b, P.init.ofLp (a, b) = ψA.ofLp a * ψB.ofLp b := Iff.rfl

/-- Precompose a quantum protocol's inputs with local maps `α : X' → X` and `β : Y' → Y`. -/
def comap {X' Y' : Type*} (α : X' → X) (β : Y' → Y) (P : QuantumProtocol X Y) :
    QuantumProtocol X' Y' where
  dA := P.dA
  dB := P.dB
  init := P.init
  norm_init := P.norm_init
  initA := fun x' ↦ P.initA (α x')
  initB := fun y' ↦ P.initB (β y')
  steps := P.steps.map fun
    | .alice U => .alice (fun x' ↦ U (α x'))
    | .bob V => .bob (fun y' ↦ V (β y'))
  finalB := fun y' ↦ P.finalB (β y')
  accept := fun y' ↦ P.accept (β y')

@[simp] theorem cost_comap {X' Y' : Type*} (α : X' → X) (β : Y' → Y) (P : QuantumProtocol X Y) :
    (P.comap α β).cost = P.cost := by
  simp [cost, comap]

theorem acceptProb_comap {X' Y' : Type*} (α : X' → X) (β : Y' → Y) (P : QuantumProtocol X Y)
    (x' : X') (y' : Y') :
    (P.comap α β).acceptProb x' y' = P.acceptProb (α x') (β y') := by
  have hfold : ∀ (l : List (QuantumStep X Y P.dA P.dB))
      (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)),
      (l.map fun
        | .alice U => QuantumStep.alice (fun x'' ↦ U (α x''))
        | .bob V => QuantumStep.bob (fun y'' ↦ V (β y''))).foldl
        (fun φ s ↦ applyStep x' y' s φ) ψ =
      l.foldl (fun φ s ↦ applyStep (α x') (β y') s φ) ψ := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons s rest ih =>
      intro ψ
      have hstep : applyStep x' y'
          (match s with
            | .alice U => QuantumStep.alice (fun x'' ↦ U (α x''))
            | .bob V => QuantumStep.bob (fun y'' ↦ V (β y''))) ψ =
          applyStep (α x') (β y') s ψ := by
        cases s <;> rfl
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep, ih]
  simp only [acceptProb, finalState, comap, hfold]
  rfl

theorem isUnentangled_comap {X' Y' : Type*} (α : X' → X) (β : Y' → Y) {P : QuantumProtocol X Y}
    (h : P.IsUnentangled) : (P.comap α β).IsUnentangled := h

/-- Flip the Boolean output of a quantum protocol by complementing Bob's accepting set. -/
def flipOutput (P : QuantumProtocol X Y) : QuantumProtocol X Y where
  dA := P.dA
  dB := P.dB
  init := P.init
  norm_init := P.norm_init
  initA := P.initA
  initB := P.initB
  steps := P.steps
  finalB := P.finalB
  accept := fun y ↦ (P.accept y)ᶜ

@[simp] theorem cost_flipOutput (P : QuantumProtocol X Y) : P.flipOutput.cost = P.cost := by
  simp [cost, flipOutput]

theorem acceptProb_flipOutput (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.flipOutput.acceptProb x y = 1 - P.acceptProb x y := by
  classical
  have hcomp : (univ.filter fun p : Fin P.dA × Bool × Fin P.dB ↦ (p.2.1, p.2.2) ∈ (P.accept y)ᶜ) =
      (univ.filter fun p : Fin P.dA × Bool × Fin P.dB ↦ (p.2.1, p.2.2) ∈ P.accept y)ᶜ := by
    ext p; simp
  change measureProb (P.finalState x y)
      (univ.filter fun p ↦ (p.2.1, p.2.2) ∈ (P.accept y)ᶜ) =
    1 - measureProb (P.finalState x y) (univ.filter fun p ↦ (p.2.1, p.2.2) ∈ P.accept y)
  rw [hcomp, measureProb_compl, P.norm_finalState, one_pow]

theorem isUnentangled_flipOutput {P : QuantumProtocol X Y} (h : P.IsUnentangled) :
    P.flipOutput.IsUnentangled := h

end QuantumProtocol

/-- A **public-coin quantum protocol** (Section 2.2 of the paper): a probability distribution over
quantum protocols `QuantumProtocol X Y`. -/
abbrev PublicCoinQuantum (X Y : Type*) : Type _ := PMF (QuantumProtocol X Y)

namespace PublicCoinQuantum

variable {X Y : Type*}

/-- Worst-case qubit cost over the support of a public-coin quantum protocol. -/
@[expose] noncomputable def cost (μ : PublicCoinQuantum X Y) : ℕ∞ :=
  PMF.maxCost QuantumProtocol.cost μ

/-- Acceptance probability of a public-coin quantum protocol `μ` on `(x, y)`. -/
@[expose] noncomputable def acceptProb (μ : PublicCoinQuantum X Y) (x : X) (y : Y) : ℝ :=
  ∑' P : QuantumProtocol X Y, (μ P).toReal * P.acceptProb x y

theorem acceptProb_def (μ : PublicCoinQuantum X Y) (x : X) (y : Y) :
    μ.acceptProb x y = ∑' P : QuantumProtocol X Y, (μ P).toReal * P.acceptProb x y := rfl

/-- Summability of the terms in `acceptProb`. -/
theorem summable_acceptProb (μ : PublicCoinQuantum X Y) (x : X) (y : Y) :
    Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal * P.acceptProb x y := by
  have h1 : Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal := by
    have hts : HasSum (fun P ↦ μ P) 1 := μ.hasSum_coe_one
    exact ENNReal.summable_toReal (by rw [hts.tsum_eq]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le
    (fun P ↦ mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg x y))
    (fun P ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (P.acceptProb_le_one x y)) h1

theorem acceptProb_nonneg (μ : PublicCoinQuantum X Y) (x : X) (y : Y) :
    0 ≤ μ.acceptProb x y :=
  tsum_nonneg fun P ↦ mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg x y)

theorem acceptProb_le_one (μ : PublicCoinQuantum X Y) (x : X) (y : Y) :
    μ.acceptProb x y ≤ 1 := by
  have hs1 : Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hts1 : ∑' P : QuantumProtocol X Y, (μ P).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun P ↦ μ.apply_ne_top P), μ.tsum_coe, ENNReal.toReal_one]
  calc μ.acceptProb x y
      ≤ ∑' P, (μ P).toReal :=
        (summable_acceptProb μ x y).tsum_le_tsum
          (fun P ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (P.acceptProb_le_one x y))
          hs1
    _ = 1 := hts1

/-- Error probability of `μ` on partial Boolean function `f` at `(x, y)`. -/
@[expose] noncomputable def errorProb (μ : PublicCoinQuantum X Y) (f : X → Y → Option Bool)
    (x : X) (y : Y) : ℝ :=
  match f x y with
  | none => 0
  | some true => 1 - μ.acceptProb x y
  | some false => μ.acceptProb x y

theorem errorProb_def (μ : PublicCoinQuantum X Y) (f : X → Y → Option Bool) (x : X) (y : Y) :
    μ.errorProb f x y =
      match f x y with
      | none => 0
      | some true => 1 - μ.acceptProb x y
      | some false => μ.acceptProb x y := rfl

theorem errorProb_none (μ : PublicCoinQuantum X Y) (f : X → Y → Option Bool) (x : X) (y : Y)
    (h : f x y = none) : μ.errorProb f x y = 0 := by simp [errorProb, h]

theorem errorProb_some_true (μ : PublicCoinQuantum X Y) (f : X → Y → Option Bool) (x : X) (y : Y)
    (h : f x y = some true) : μ.errorProb f x y = 1 - μ.acceptProb x y := by simp [errorProb, h]

theorem errorProb_some_false (μ : PublicCoinQuantum X Y) (f : X → Y → Option Bool)
    (x : X) (y : Y) (h : f x y = some false) :
    μ.errorProb f x y = μ.acceptProb x y := by simp [errorProb, h]

/-- `μ` **solves** partial Boolean function `f` with error `ε` if `μ.errorProb f x y ≤ ε` for all
`(x, y)`. -/
@[expose] def Solves (μ : PublicCoinQuantum X Y) (ε : ℝ) (f : X → Y → Option Bool) : Prop :=
  ∀ x y, μ.errorProb f x y ≤ ε

/-- `μ` uses **no prior entanglement** if every protocol in its support is unentangled. -/
@[expose] def IsUnentangled (μ : PublicCoinQuantum X Y) : Prop :=
  ∀ P ∈ μ.support, P.IsUnentangled

/-- Entangled quantum communication complexity `Q*_ε(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def entangledComplexity (ε : ℝ) (f : X → Y → Option Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoinQuantum X Y // μ.Solves ε f}, μ.1.cost

/-- Unentangled quantum communication complexity `Q_ε(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def complexity (ε : ℝ) (f : X → Y → Option Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoinQuantum X Y // μ.IsUnentangled ∧ μ.Solves ε f}, μ.1.cost

/-- `Q*(f) = Q*_{1/3}(f)`: bounded-error entangled quantum communication complexity. -/
@[expose] noncomputable def QStar (f : X → Y → Option Bool) : ℕ∞ := entangledComplexity (1 / 3) f

/-- `Q(f) = Q_{1/3}(f)`: bounded-error unentangled quantum communication complexity. -/
@[expose] noncomputable def Q (f : X → Y → Option Bool) : ℕ∞ := complexity (1 / 3) f

theorem QStar_eq_entangledComplexity (f : X → Y → Option Bool) :
    QStar f = entangledComplexity (1 / 3) f := rfl

theorem Q_eq_complexity (f : X → Y → Option Bool) :
    Q f = complexity (1 / 3) f := rfl

theorem entangledComplexity_le_complexity (ε : ℝ) (f : X → Y → Option Bool) :
    entangledComplexity ε f ≤ complexity ε f := by
  refine le_iInf fun ⟨μ, _, hsol⟩ ↦ ?_
  exact iInf_le (fun ν : {ν : PublicCoinQuantum X Y // ν.Solves ε f} ↦ ν.1.cost) ⟨μ, hsol⟩

theorem QStar_le_Q (f : X → Y → Option Bool) : QStar f ≤ Q f :=
  entangledComplexity_le_complexity (1 / 3) f

theorem entangledComplexity_le_cost {ε : ℝ} {f : X → Y → Option Bool}
    {μ : PublicCoinQuantum X Y} (h : μ.Solves ε f) :
    entangledComplexity ε f ≤ μ.cost :=
  ENat.iInf_subtype_le h

theorem complexity_le_cost {ε : ℝ} {f : X → Y → Option Bool}
    {μ : PublicCoinQuantum X Y} (hu : μ.IsUnentangled) (h : μ.Solves ε f) :
    complexity ε f ≤ μ.cost :=
  ENat.iInf_subtype_le ⟨hu, h⟩

theorem le_entangledComplexity_iff {ε : ℝ} {f : X → Y → Option Bool} {k : ℕ∞} :
    k ≤ entangledComplexity ε f ↔ ∀ μ : PublicCoinQuantum X Y, μ.Solves ε f → k ≤ μ.cost :=
  ENat.le_iInf_subtype_iff

theorem acceptProb_pure (P : QuantumProtocol X Y) (x : X) (y : Y) :
    acceptProb (PMF.pure P) x y = P.acceptProb x y := by
  classical
  simp only [acceptProb, PMF.pure_apply]
  rw [tsum_eq_single P]
  · simp
  · intro Q hQ; simp [hQ]

theorem cost_pure (P : QuantumProtocol X Y) : cost (PMF.pure P) = P.cost :=
  PMF.maxCost_pure QuantumProtocol.cost P

theorem acceptProb_map_comap {X' Y' : Type*} (α : X' → X) (β : Y' → Y)
    (μ : PublicCoinQuantum X Y) (x' : X') (y' : Y') :
    acceptProb (μ.map (QuantumProtocol.comap α β)) x' y' = μ.acceptProb (α x') (β y') := by
  classical
  simp only [acceptProb]
  let F : QuantumProtocol X' Y' → QuantumProtocol X Y → ℝ := fun Q P ↦
    if Q = P.comap α β then (μ P).toReal * P.acceptProb (α x') (β y') else 0
  have h1 : ∀ Q : QuantumProtocol X' Y',
      (μ.map (QuantumProtocol.comap α β) Q).toReal * Q.acceptProb x' y' = ∑' P, F Q P := by
    intro Q
    rw [PMF.map_apply]
    have hne : ∀ P : QuantumProtocol X Y,
        (if Q = P.comap α β then μ P else 0) ≠ ⊤ := fun P ↦ by
      split_ifs
      · exact μ.apply_ne_top P
      · exact ENNReal.zero_ne_top
    rw [ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
    refine tsum_congr fun P ↦ ?_
    change (if Q = P.comap α β then μ P else 0).toReal * Q.acceptProb x' y' = F Q P
    dsimp only [F]
    split_ifs with h
    · rw [h, QuantumProtocol.acceptProb_comap]
    · simp
  simp_rw [h1]
  have hs : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨Q, P⟩ ↦ ?_).mpr ⟨fun Q ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry, F]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _)
      · exact le_rfl
    · refine Summable.of_nonneg_of_le
        (fun P ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _)
          · exact le_rfl)
        (fun P ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _))
        (summable_acceptProb μ (α x') (β y'))
    · have hle : (fun Q ↦ ∑' P, Function.uncurry F (Q, P)) =
          fun Q ↦ (μ.map (QuantumProtocol.comap α β) Q).toReal * Q.acceptProb x' y' :=
        funext fun Q ↦ (h1 Q).symm
      rw [hle]
      exact summable_acceptProb (μ.map (QuantumProtocol.comap α β)) x' y'
  rw [← Summable.tsum_comm hs]
  refine tsum_congr fun P ↦ ?_
  dsimp only [F]
  rw [tsum_eq_single (P.comap α β)]
  · simp
  · intro Q hQ; simp [hQ]

/-- Precomposing inputs does not increase `Q*_ε`. -/
theorem entangledComplexity_comap_le {X' Y' : Type*} (ε : ℝ) (f : X → Y → Option Bool)
    (α : X' → X) (β : Y' → Y) :
    entangledComplexity ε (fun x' y' ↦ f (α x') (β y')) ≤ entangledComplexity ε f := by
  refine le_entangledComplexity_iff.mpr fun μ hμ ↦ ?_
  have hsol : PublicCoinQuantum.Solves (μ.map (QuantumProtocol.comap α β)) ε
      (fun x' y' ↦ f (α x') (β y')) := by
    intro x' y'
    have hacc := acceptProb_map_comap α β μ x' y'
    have := hμ (α x') (β y')
    simp only [errorProb] at this ⊢
    rw [hacc]
    exact this
  refine (entangledComplexity_le_cost hsol).trans ?_
  refine PMF.maxCost_le_iff.mpr fun Q hQ ↦ ?_
  rw [PMF.mem_support_map_iff] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  rw [QuantumProtocol.cost_comap]
  exact PMF.le_maxCost hP

/-- Flipping the outputs of `f` (swapping `some true` and `some false`) does not change `Q*_ε`. -/
theorem entangledComplexity_flip_le (ε : ℝ) (f : X → Y → Option Bool) :
    entangledComplexity ε (fun x y ↦ (f x y).map Bool.not) ≤ entangledComplexity ε f := by
  classical
  refine le_entangledComplexity_iff.mpr fun μ hμ ↦ ?_
  have hacc (x : X) (y : Y) :
      acceptProb (μ.map QuantumProtocol.flipOutput) x y = 1 - μ.acceptProb x y := by
    let F : QuantumProtocol X Y → QuantumProtocol X Y → ℝ := fun Q P ↦
      if Q = P.flipOutput then (μ P).toReal * (1 - P.acceptProb x y) else 0
    have h1 : ∀ Q : QuantumProtocol X Y,
        (μ.map QuantumProtocol.flipOutput Q).toReal * Q.acceptProb x y = ∑' P, F Q P := by
      intro Q
      rw [PMF.map_apply]
      have hne : ∀ P : QuantumProtocol X Y,
          (if Q = P.flipOutput then μ P else 0) ≠ ⊤ := fun P ↦ by
        split_ifs
        · exact μ.apply_ne_top P
        · exact ENNReal.zero_ne_top
      rw [ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
      refine tsum_congr fun P ↦ ?_
      change (if Q = P.flipOutput then μ P else 0).toReal * Q.acceptProb x y = F Q P
      dsimp only [F]
      split_ifs with h
      · rw [h, QuantumProtocol.acceptProb_flipOutput]
      · simp
    simp only [acceptProb]
    simp_rw [h1]
    have hs : Summable (Function.uncurry F) := by
      refine (summable_prod_of_nonneg (f :=
        Function.uncurry F) fun ⟨Q, P⟩ ↦ ?_).mpr ⟨fun Q ↦ ?_, ?_⟩
      · dsimp only [Function.uncurry, F]
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (by linarith [P.acceptProb_le_one x y])
        · exact le_rfl
      · refine Summable.of_nonneg_of_le
          (fun P ↦ by
            dsimp only [Function.uncurry, F]
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg (by linarith [P.acceptProb_le_one x y])
            · exact le_rfl)
          (fun P ↦ by
            dsimp only [Function.uncurry, F]
            split_ifs
            · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (by linarith [P.acceptProb_nonneg x y])
            · exact ENNReal.toReal_nonneg)
          (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top))
      · have hle : (fun Q ↦ ∑' P, Function.uncurry F (Q, P)) =
            fun Q ↦ (μ.map QuantumProtocol.flipOutput Q).toReal * Q.acceptProb x y :=
          funext fun Q ↦ (h1 Q).symm
        rw [hle]
        exact summable_acceptProb (μ.map QuantumProtocol.flipOutput) x y
    rw [← Summable.tsum_comm hs]
    have heq : ∀ P : QuantumProtocol X Y, (∑' Q, F Q P) =
        (μ P).toReal - (μ P).toReal * P.acceptProb x y := by
      intro P
      dsimp only [F]
      rw [tsum_eq_single P.flipOutput]
      · simp; ring
      · intro Q hQ; simp [hQ]
    simp_rw [heq]
    have hs1 : Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hs2 := summable_acceptProb μ x y
    rw [hs1.tsum_sub hs2]
    have hts1 : ∑' P : QuantumProtocol X Y, (μ P).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun P ↦ μ.apply_ne_top P), μ.tsum_coe, ENNReal.toReal_one]
    rw [hts1]
  have hsol : PublicCoinQuantum.Solves (μ.map QuantumProtocol.flipOutput) ε
      (fun x y ↦ (f x y).map Bool.not) := by
    intro x y
    have := hμ x y
    simp only [errorProb] at this ⊢
    rw [hacc]
    cases hf : f x y with
    | none => simpa [hf] using this
    | some b =>
      cases b <;>
        simp only [hf, Option.map_some, Bool.not_true, Bool.not_false] at this ⊢ <;> linarith
  refine (entangledComplexity_le_cost hsol).trans ?_
  refine PMF.maxCost_le_iff.mpr fun Q hQ ↦ ?_
  rw [PMF.mem_support_map_iff] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  rw [QuantumProtocol.cost_flipOutput]
  exact PMF.le_maxCost hP

/-- Subfunctions have no larger `Q*_ε`. -/
theorem entangledComplexity_mono_subfun {ε : ℝ} (hε : 0 ≤ ε) {f g : X → Y → Option Bool}
    (hsub : ∀ x y v, f x y = some v → g x y = some v) :
    entangledComplexity ε f ≤ entangledComplexity ε g := by
  refine le_entangledComplexity_iff.mpr fun μ hμ ↦ entangledComplexity_le_cost fun x y ↦ ?_
  cases hfx : f x y with
  | none => simpa [errorProb, hfx] using hε
  | some v =>
    have hgx := hsub x y v hfx
    have := hμ x y
    simp only [errorProb, hfx, hgx] at this ⊢
    exact this

end PublicCoinQuantum

end Papers.lipics_stacs_2024_39
