module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Binomial

/-!
# Core Definitions for Gotzmann Decomposition and Hilbert Polynomial Recovery

This module defines the shared mathematical objects used across the formalization of
`arXiv:2405.12886` (*The Recovery of `λ` from a Hilbert Polynomial* / *Improved Asymptotic
Runtime of Gotzmann's Decomposition*):

- `binomialPoly k d`: the `d`-th binomial polynomial `X(X - 1)⋯(X - (d - 1)) / d!` over a
  characteristic-zero field `k` (`main.tex:131`).
- `IsGotzmannPartition`, `IsGotzmannPartitionLe`, `gotzmannTerm`, `gotzmannPoly`: integer
  partitions `λ = (λ₁, ..., λ_r)` and the Gotzmann sum `∑_{i=1}^r choose (x + λ_i - i) (λ_i - 1)`
  (`main.tex:47`, `main.tex:151-155`).
- `IsValidExpPartition`, `expandExpPartition`: exponential (run-length) representation
  `(λ₁^{r₁}, ..., λ_e^{r_e})` of a Gotzmann partition (`main.tex:151-155`).
- `IsHomogeneousIdeal`, `idealHomogeneousComponent`, `hilbertFunction`, `HasHilbertPolynomial`:
  the Hilbert function and Hilbert polynomial of the quotient `ℂ[x₀, ..., x_n] / I` for a
  homogeneous ideal `I` (`main.tex:46-48`).
- `IsConstSeq`, `IsPolySeq`, `IsPolySeqDegreeLt`, `IsIntValuedPoly`: sequence and integer-valued
  polynomial predicates (`main.tex:95-99`, `main.tex:137-139`, `main.tex:206-209`).
-/

public section

namespace Papers.arxiv_2405_12886

open Polynomial

/-! ## Binomial Polynomials -/

/-- The `d`-th binomial polynomial `B_d(X) = X (X - 1) ⋯ (X - (d - 1)) / d!` over a field `k`
(`main.tex:131`). -/
noncomputable def binomialPoly (k : Type*) [Field k] (d : ℕ) : k[X] :=
  (d.factorial : k)⁻¹ • descPochhammer k d

/-- The `0`-th binomial polynomial is the constant polynomial `1` (`main.tex:132`). -/
@[simp]
theorem binomialPoly_zero (k : Type*) [Field k] :
    binomialPoly k 0 = 1 := by
  simp [binomialPoly]

/-- The `1`-st binomial polynomial is `X` (`main.tex:132`). -/
@[simp]
theorem binomialPoly_one (k : Type*) [Field k] :
    binomialPoly k 1 = X := by
  simp [binomialPoly]

/-- Multiplying `binomialPoly k d` by `d!` yields `descPochhammer k d`. -/
theorem factorial_smul_binomialPoly (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (d.factorial : k) • binomialPoly k d = descPochhammer k d := by
  have hne : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [binomialPoly, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The natural degree of `binomialPoly k d` is `d`. -/
@[simp]
theorem natDegree_binomialPoly (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (binomialPoly k d).natDegree = d := by
  have hne : ((d.factorial : k)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [binomialPoly, Polynomial.natDegree_smul _ hne, descPochhammer_natDegree]

/-- Every binomial polynomial `binomialPoly k d` is nonzero. -/
@[simp]
theorem binomialPoly_ne_zero (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    binomialPoly k d ≠ 0 := by
  have hne : ((d.factorial : k)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  exact smul_ne_zero hne (monic_descPochhammer k d).ne_zero

/-- The degree of `binomialPoly k d` is `d`. -/
@[simp]
theorem degree_binomialPoly (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (binomialPoly k d).degree = d := by
  rw [Polynomial.degree_eq_natDegree (binomialPoly_ne_zero k d), natDegree_binomialPoly]

/-- The leading coefficient of `binomialPoly k d` is `(d!)⁻¹`. -/
@[simp]
theorem leadingCoeff_binomialPoly (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (binomialPoly k d).leadingCoeff = (d.factorial : k)⁻¹ := by
  rw [Polynomial.leadingCoeff, natDegree_binomialPoly, binomialPoly,
    Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
  have hmon : (descPochhammer k d).coeff d = 1 := by
    have h := (monic_descPochhammer k d).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at h
  rw [hmon, mul_one]

/-- Evaluation of `binomialPoly k d` at any element `x : k`. -/
theorem eval_binomialPoly {k : Type*} [Field k] (d : ℕ) (x : k) :
    (binomialPoly k d).eval x = (d.factorial : k)⁻¹ * (descPochhammer k d).eval x := by
  rw [binomialPoly, Polynomial.eval_smul, smul_eq_mul]

/-- Evaluation of `binomialPoly k d` at `x : k` agrees with `Ring.choose x d`. -/
theorem eval_binomialPoly_eq_ringChoose {k : Type*} [Field k] [CharZero k] (d : ℕ) (x : k) :
    (binomialPoly k d).eval x = Ring.choose x d := by
  rw [eval_binomialPoly, Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  rw [← Polynomial.eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom]
  have hmap : (descPochhammer ℤ d).map (Int.castRingHom k) = descPochhammer k d :=
    descPochhammer_map (Int.castRingHom k) d
  rw [← hmap, Polynomial.eval_map]

/-- Evaluation of `binomialPoly k d` at a natural number `n` equals `Nat.choose n d`. -/
@[simp]
theorem eval_binomialPoly_natCast {k : Type*} [Field k] [CharZero k] (d n : ℕ) :
    (binomialPoly k d).eval (n : k) = (n.choose d : k) := by
  rw [eval_binomialPoly_eq_ringChoose, Ring.choose_natCast]

/-- Evaluation of `binomialPoly k d` at an integer `z` equals `Ring.choose z d` cast to `k`. -/
theorem eval_binomialPoly_intCast {k : Type*} [Field k] [CharZero k] (d : ℕ) (z : ℤ) :
    (binomialPoly k d).eval (z : k) = (Ring.choose (R := ℤ) z d : k) := by
  rw [eval_binomialPoly_eq_ringChoose, TauCeti.Ring.choose_intCast]

/-- Pascal's identity at the polynomial level: `B_{d+1}(X + 1) - B_{d+1}(X) = B_d(X)`
(`main.tex:141-147`). -/
theorem binomialPoly_comp_add_one_sub (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (binomialPoly k (d + 1)).comp (X + 1) - binomialPoly k (d + 1) = binomialPoly k d := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.image (Nat.cast_injective (R := k)).injOn).mono ?_
  rintro _ ⟨n, -, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [← Nat.cast_succ, eval_binomialPoly_natCast, eval_binomialPoly_natCast,
    eval_binomialPoly_natCast, Nat.choose_succ_succ', Nat.cast_add, add_sub_cancel_right]

/-! ## Gotzmann Partitions and Gotzmann Polynomials -/

/-- A valid integer partition `λ = (λ₁, ..., λ_r)` for Gotzmann's decomposition:
a non-increasing list of positive integers (`main.tex:47`, `main.tex:151-153`). -/
def IsGotzmannPartition (lam : List ℕ) : Prop :=
  lam.Pairwise (· ≥ ·) ∧ ∀ a ∈ lam, 1 ≤ a

/-- A Gotzmann partition with all parts bounded above by `n`, i.e. `n ≥ λ₁ ≥ ... ≥ λ_r ≥ 1`
(`main.tex:47`). -/
def IsGotzmannPartitionLe (n : ℕ) (lam : List ℕ) : Prop :=
  IsGotzmannPartition lam ∧ ∀ a ∈ lam, a ≤ n

/-- Characterization of `IsGotzmannPartition`. -/
theorem isGotzmannPartition_iff (lam : List ℕ) :
    IsGotzmannPartition lam ↔ lam.Pairwise (· ≥ ·) ∧ ∀ a ∈ lam, 1 ≤ a :=
  Iff.rfl

/-- Characterization of `IsGotzmannPartitionLe`. -/
theorem isGotzmannPartitionLe_iff (n : ℕ) (lam : List ℕ) :
    IsGotzmannPartitionLe n lam ↔ IsGotzmannPartition lam ∧ ∀ a ∈ lam, a ≤ n :=
  Iff.rfl

/-- The empty partition `[]` is a valid Gotzmann partition. -/
theorem isGotzmannPartition_nil : IsGotzmannPartition [] :=
  ⟨List.Pairwise.nil, by simp⟩

/-- The empty partition `[]` satisfies `IsGotzmannPartitionLe n`. -/
theorem isGotzmannPartitionLe_nil (n : ℕ) : IsGotzmannPartitionLe n [] :=
  ⟨isGotzmannPartition_nil, by simp⟩

/-- Cons characterization of `IsGotzmannPartition`. -/
theorem isGotzmannPartition_cons {a : ℕ} {l : List ℕ} :
    IsGotzmannPartition (a :: l) ↔
      1 ≤ a ∧ (∀ b ∈ l, b ≤ a) ∧ IsGotzmannPartition l := by
  constructor
  · rintro ⟨hp, hpos⟩
    rw [List.pairwise_cons] at hp
    exact ⟨hpos a (List.mem_cons_self ..), hp.1,
      ⟨hp.2, fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)⟩⟩
  · rintro ⟨ha, hle, ⟨hp, hpos⟩⟩
    refine ⟨List.pairwise_cons.mpr ⟨hle, hp⟩, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha
    · exact hpos b hb'

/-- Monotonicity of `IsGotzmannPartitionLe` in the ambient dimension bound `n`. -/
theorem IsGotzmannPartitionLe.mono {m n : ℕ} {lam : List ℕ}
    (h : IsGotzmannPartitionLe m lam) (hmn : m ≤ n) :
    IsGotzmannPartitionLe n lam :=
  ⟨h.1, fun a ha ↦ (h.2 a ha).trans hmn⟩

/-- The `i`-th summand (with `0`-based index `i`, corresponding to `1`-based index `i + 1`)
in Gotzmann's decomposition: `choose (X + a - (i + 1)) (a - 1)` (`main.tex:47`). -/
noncomputable def gotzmannTerm (a : ℕ) (i : ℕ) : ℚ[X] :=
  (binomialPoly ℚ (a - 1)).comp (X + C ((a : ℚ) - ((i + 1 : ℕ) : ℚ)))

/-- Evaluation of `gotzmannTerm a i` at `x : ℚ`. -/
theorem eval_gotzmannTerm (a i : ℕ) (x : ℚ) :
    (gotzmannTerm a i).eval x =
      (binomialPoly ℚ (a - 1)).eval (x + (a : ℚ) - ((i + 1 : ℕ) : ℚ)) := by
  simp only [gotzmannTerm, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, add_sub_assoc]

/-- Evaluation of `gotzmannTerm a i` at `x : ℚ` expressed via `Ring.choose`. -/
theorem eval_gotzmannTerm_eq_ringChoose (a i : ℕ) (x : ℚ) :
    (gotzmannTerm a i).eval x = Ring.choose (x + (a : ℚ) - ((i + 1 : ℕ) : ℚ)) (a - 1) := by
  rw [eval_gotzmannTerm, eval_binomialPoly_eq_ringChoose]

/-- Evaluation of `gotzmannTerm a i` at a sufficiently large natural number `d` (`i ≤ d`)
equals the natural binomial coefficient `Nat.choose (d + a - (i + 1)) (a - 1)`. -/
theorem eval_gotzmannTerm_natCast {a i d : ℕ} (ha : 1 ≤ a) (hid : i ≤ d) :
    (gotzmannTerm a i).eval (d : ℚ) = ((d + a - (i + 1)).choose (a - 1) : ℚ) := by
  rw [eval_gotzmannTerm]
  have hcast : (d : ℚ) + (a : ℚ) - ((i + 1 : ℕ) : ℚ) = ((d + a - (i + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast, eval_binomialPoly_natCast]

/-- The natural degree of `gotzmannTerm a i` is `a - 1`. -/
@[simp]
theorem natDegree_gotzmannTerm (a i : ℕ) :
    (gotzmannTerm a i).natDegree = a - 1 := by
  rw [gotzmannTerm, Polynomial.natDegree_comp, natDegree_binomialPoly,
    Polynomial.natDegree_X_add_C, mul_one]

/-- Every `gotzmannTerm a i` is nonzero. -/
@[simp]
theorem gotzmannTerm_ne_zero (a i : ℕ) :
    gotzmannTerm a i ≠ 0 := by
  rw [gotzmannTerm]
  have hdeg : (X + C ((a : ℚ) - ((i + 1 : ℕ) : ℚ))).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_add_C]; omega
  intro h
  have hlead := Polynomial.leadingCoeff_comp hdeg (p := binomialPoly ℚ (a - 1))
  rw [h, Polynomial.leadingCoeff_zero, leadingCoeff_binomialPoly,
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hlead
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - 1))) hlead.symm

/-- The leading coefficient of `gotzmannTerm a i` is `((a - 1)!)⁻¹`. -/
@[simp]
theorem leadingCoeff_gotzmannTerm (a i : ℕ) :
    (gotzmannTerm a i).leadingCoeff = (((a - 1).factorial : ℚ)⁻¹) := by
  have hdeg : (X + C ((a : ℚ) - ((i + 1 : ℕ) : ℚ))).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_add_C]; omega
  rw [gotzmannTerm, Polynomial.leadingCoeff_comp hdeg,
    leadingCoeff_binomialPoly, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]

/-- The Gotzmann polynomial `∑_{i=1}^r choose (x + λ_i - i) (λ_i - 1)` associated to a list
`lam = [λ₁, ..., λ_r]` (`main.tex:47`). -/
noncomputable def gotzmannPoly (lam : List ℕ) : ℚ[X] :=
  ∑ i : Fin lam.length, gotzmannTerm (lam.get i) i.val

/-- Sum formula for `gotzmannPoly lam`. -/
theorem gotzmannPoly_eq_sum (lam : List ℕ) :
    gotzmannPoly lam = ∑ i : Fin lam.length, gotzmannTerm (lam.get i) i.val := by
  rfl

/-- The Gotzmann polynomial of the empty partition is `0`. -/
@[simp]
theorem gotzmannPoly_nil : gotzmannPoly [] = 0 := by
  simp [gotzmannPoly]

/-- The Gotzmann polynomial of a singleton `[a]` is `gotzmannTerm a 0`. -/
@[simp]
theorem gotzmannPoly_singleton (a : ℕ) : gotzmannPoly [a] = gotzmannTerm a 0 := by
  simp [gotzmannPoly]

/-- Splitting `gotzmannPoly` over list append with an index shift on the right factor. -/
theorem gotzmannPoly_append (l₁ l₂ : List ℕ) :
    gotzmannPoly (l₁ ++ l₂) =
      gotzmannPoly l₁ + ∑ j : Fin l₂.length, gotzmannTerm (l₂.get j) (l₁.length + j.val) := by
  unfold gotzmannPoly
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  rw [show (∑ i : Fin (l₁ ++ l₂).length, gotzmannTerm ((l₁ ++ l₂).get i) i.val) =
      ∑ i : Fin (l₁.length + l₂.length),
        gotzmannTerm ((l₁ ++ l₂).get (Fin.cast hlen.symm i)) i.val from
    Fintype.sum_equiv (finCongr hlen) _ _ (fun i ↦ by simp)]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castAdd, List.get_eq_getElem, List.getElem_append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.natAdd, List.get_eq_getElem, List.getElem_append_right]

/-- A Gotzmann block of `r` copies of `a` starting at `1`-based index `s` (`main.tex:155, 177`):
`∑_{i=s}^{s+r-1} choose (x + a - i) (a - 1)`. -/
noncomputable def gotzmannBlock (a s r : ℕ) : ℚ[X] :=
  ∑ j : Fin r, gotzmannTerm a (s - 1 + j.val)

/-- Sum formula for `gotzmannBlock a s r`. -/
theorem gotzmannBlock_eq_sum (a s r : ℕ) :
    gotzmannBlock a s r = ∑ j : Fin r, gotzmannTerm a (s - 1 + j.val) := by
  rfl

/-- Evaluating `gotzmannBlock a s r` equals the sum over `i ∈ Finset.Icc s (s + r - 1)`
when `1 ≤ s`. -/
theorem gotzmannBlock_eq_sum_Icc {a s r : ℕ} (hs : 1 ≤ s) :
    gotzmannBlock a s r = ∑ i ∈ Finset.Icc s (s + r - 1), gotzmannTerm a (i - 1) := by
  unfold gotzmannBlock
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ gotzmannTerm a (s - 1 + j))]
  refine Finset.sum_bij (fun j _ ↦ s + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨i - s, ?_, by omega⟩
    rw [Finset.mem_range]
    omega
  · intro j _
    congr 1
    omega

/-- Appending `List.replicate r a` to `lam` adds `gotzmannBlock a (lam.length + 1) r`. -/
theorem gotzmannPoly_append_replicate (lam : List ℕ) (a r : ℕ) :
    gotzmannPoly (lam ++ List.replicate r a) =
      gotzmannPoly lam + gotzmannBlock a (lam.length + 1) r := by
  rw [gotzmannPoly_append]
  congr 1
  unfold gotzmannBlock
  have hlen : (List.replicate r a).length = r := List.length_replicate
  rw [show (∑ j : Fin (List.replicate r a).length,
      gotzmannTerm ((List.replicate r a).get j) (lam.length + j.val)) =
      ∑ j : Fin r, gotzmannTerm a (lam.length + j.val) from
    Fintype.sum_equiv (finCongr hlen) _ _ (fun j ↦ by simp)]
  simp

/-- Validity predicate for the exponential (run-length) representation `(λ₁^{r₁}, ..., λ_e^{r_e})`
with `λ₁ > λ₂ > ... > λ_e ≥ 1` and `r_j ≥ 1` (`main.tex:151-153`). -/
def IsValidExpPartition (blocks : List (ℕ × ℕ)) : Prop :=
  blocks.Pairwise (fun b₁ b₂ ↦ b₂.1 < b₁.1) ∧ ∀ b ∈ blocks, 1 ≤ b.1 ∧ 1 ≤ b.2

/-- Expands an exponential partition `[(λ₁, r₁), ..., (λ_e, r_e)]` to the flat partition
`[λ₁, ..., λ₁, ..., λ_e, ..., λ_e]` (`main.tex:151-152`). -/
def expandExpPartition (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap fun b ↦ List.replicate b.2 b.1

/-- Expanding a valid exponential partition produces a valid Gotzmann partition. -/
theorem isGotzmannPartition_expandExpPartition {blocks : List (ℕ × ℕ)}
    (h : IsValidExpPartition blocks) :
    IsGotzmannPartition (expandExpPartition blocks) := by
  induction blocks with
  | nil => exact isGotzmannPartition_nil
  | cons hd tl ih =>
    rcases h with ⟨hp, hpos⟩
    rw [List.pairwise_cons] at hp
    have htl : IsValidExpPartition tl :=
      ⟨hp.2, fun b hb ↦ hpos b (List.mem_cons_of_mem hd hb)⟩
    have htlG := ih htl
    have hhd : 1 ≤ hd.1 := (hpos hd (List.mem_cons_self ..)).1
    simp only [expandExpPartition, List.flatMap_cons]
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, htlG.1, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · intro a ha b hb
        have ha' : a = hd.1 := List.eq_of_mem_replicate ha
        rw [ha']
        simp only [List.mem_flatMap] at hb
        rcases hb with ⟨c, hc, hbc⟩
        have hb' : b = c.1 := List.eq_of_mem_replicate hbc
        rw [hb']
        exact le_of_lt (hp.1 c hc)
    · intro a ha
      rcases List.mem_append.mp ha with ha₁ | ha₂
      · rwa [List.eq_of_mem_replicate ha₁]
      · exact htlG.2 a ha₂

/-! ## Hilbert Function and Hilbert Polynomial of Homogeneous Ideals -/

/-- An ideal `I` in `ℂ[x₀, ..., x_n]` is homogeneous if every homogeneous component of every
element of `I` lies in `I`. -/
def IsHomogeneousIdeal (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I

/-- Characterization of `IsHomogeneousIdeal`. -/
theorem isHomogeneousIdeal_iff (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    IsHomogeneousIdeal n I ↔ ∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I :=
  Iff.rfl

/-- Equivalence between `IsHomogeneousIdeal` and Mathlib's `Ideal.IsHomogeneous` under the
standard degree grading `MvPolynomial.gradedAlgebra`. -/
theorem isHomogeneousIdeal_iff_mathlib (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
    IsHomogeneousIdeal n I ↔
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  constructor
  · intro h d f hf
    change ((MvPolynomial.decomposition.decompose' f d : _) : MvPolynomial (Fin (n + 1)) ℂ) ∈ I
    rw [MvPolynomial.decomposition.decompose'_apply]
    exact h f hf d
  · intro h f hf d
    exact (MvPolynomial.mem_iff_homogeneousComponent_mem h f).mp hf d

/-- The degree-`d` homogeneous component of an ideal `I` in `ℂ[x₀, ..., x_n]`, viewed as a
`ℂ`-submodule of `MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d`. -/
noncomputable def idealHomogeneousComponent (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
  (I.restrictScalars ℂ).comap
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype

/-- Membership in `idealHomogeneousComponent n I d`. -/
theorem mem_idealHomogeneousComponent_iff (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    f ∈ idealHomogeneousComponent n I d ↔ (f : MvPolynomial (Fin (n + 1)) ℂ) ∈ I :=
  Iff.rfl

/-- The Hilbert function of `ℂ[x₀, ..., x_n] / I` at degree `d`: the `ℂ`-dimension of the
degree-`d` graded quotient `(R / I)_d` (`main.tex:46-48`). -/
noncomputable def hilbertFunction (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) : ℕ :=
  Module.finrank ℂ
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d ⧸ idealHomogeneousComponent n I d)

/-- The Hilbert function equals the `ℂ`-dimension of the degree-`d` quotient module. -/
theorem hilbertFunction_eq_finrank (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    hilbertFunction n I d = Module.finrank ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d ⧸
        idealHomogeneousComponent n I d) := by
  rfl

/-- `HasHilbertPolynomial n I p` holds iff `p ∈ ℚ[X]` eventually agrees with the Hilbert function
of `ℂ[x₀, ..., x_n] / I` (`main.tex:46-48`). -/
def HasHilbertPolynomial (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (p : ℚ[X]) : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → p.eval (d : ℚ) = (hilbertFunction n I d : ℚ)

/-- Characterization of `HasHilbertPolynomial`. -/
theorem hasHilbertPolynomial_iff (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (p : ℚ[X]) :
    HasHilbertPolynomial n I p ↔
      ∃ D : ℕ, ∀ d : ℕ, D ≤ d → p.eval (d : ℚ) = (hilbertFunction n I d : ℚ) :=
  Iff.rfl

/-- Uniqueness of the Hilbert polynomial of an ideal. -/
theorem HasHilbertPolynomial.unique {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    {p q : ℚ[X]} (hp : HasHilbertPolynomial n I p) (hq : HasHilbertPolynomial n I q) :
    p = q := by
  rcases hp with ⟨D₁, hD₁⟩
  rcases hq with ⟨D₂, hD₂⟩
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Ici_infinite (max D₁ D₂)).image (Nat.cast_injective (R := ℚ)).injOn).mono ?_
  rintro _ ⟨d, hd, rfl⟩
  simp only [Set.mem_Ici, max_le_iff] at hd
  simp only [Set.mem_ofPred_eq]
  rw [hD₁ d hd.1, hD₂ d hd.2]

/-! ## Sequences, Polynomial Sequences, and Integer-Valued Polynomials -/

/-- A sequence `f : ℕ → k` is constant iff all entries equal some `c : k` (`main.tex:103`). -/
def IsConstSeq {k : Type*} (f : ℕ → k) : Prop :=
  ∃ c : k, ∀ x : ℕ, f x = c

/-- Characterization of `IsConstSeq`. -/
theorem isConstSeq_iff {k : Type*} (f : ℕ → k) :
    IsConstSeq f ↔ ∃ c : k, ∀ x : ℕ, f x = c :=
  Iff.rfl

/-- A sequence `f : ℕ → k` is a polynomial sequence of exact degree `d` if it is the restriction
to `ℕ` of a nonzero polynomial `p ∈ k[X]` of degree `d` (`main.tex:99`). -/
def IsPolySeq {k : Type*} [Field k] (f : ℕ → k) (d : ℕ) : Prop :=
  ∃ p : k[X], p ≠ 0 ∧ p.natDegree = d ∧ ∀ x : ℕ, f x = p.eval (x : k)

/-- Characterization of `IsPolySeq`. -/
theorem isPolySeq_iff {k : Type*} [Field k] (f : ℕ → k) (d : ℕ) :
    IsPolySeq f d ↔ ∃ p : k[X], p ≠ 0 ∧ p.natDegree = d ∧ ∀ x : ℕ, f x = p.eval (x : k) :=
  Iff.rfl

/-- A sequence `f : ℕ → k` is a polynomial sequence of degree `< n` (including the zero sequence,
whose degree is `⊥ < n`) (`main.tex:106`). -/
def IsPolySeqDegreeLt {k : Type*} [Field k] (f : ℕ → k) (n : ℕ) : Prop :=
  ∃ p : k[X], p.degree < (n : WithBot ℕ) ∧ ∀ x : ℕ, f x = p.eval (x : k)

/-- Characterization of `IsPolySeqDegreeLt`. -/
theorem isPolySeqDegreeLt_iff {k : Type*} [Field k] (f : ℕ → k) (n : ℕ) :
    IsPolySeqDegreeLt f n ↔
      ∃ p : k[X], p.degree < (n : WithBot ℕ) ∧ ∀ x : ℕ, f x = p.eval (x : k) :=
  Iff.rfl

/-- Uniqueness of the polynomial representing a sequence on `ℕ` over a characteristic-zero field
(`main.tex:99`). -/
theorem eq_of_eval_nat_eq {k : Type*} [Field k] [CharZero k] {p q : k[X]}
    (h : ∀ x : ℕ, p.eval (x : k) = q.eval (x : k)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.image (Nat.cast_injective (R := k)).injOn).mono ?_
  rintro _ ⟨x, -, rfl⟩
  exact h x

/-- A polynomial `p ∈ ℚ[X]` is integer-valued if `p(z) ∈ ℤ` for every `z ∈ ℤ`
(`main.tex:138, 208`). -/
def IsIntValuedPoly (p : ℚ[X]) : Prop :=
  ∀ z : ℤ, ∃ m : ℤ, p.eval (z : ℚ) = (m : ℚ)

/-- Characterization of `IsIntValuedPoly`. -/
theorem isIntValuedPoly_iff (p : ℚ[X]) :
    IsIntValuedPoly p ↔ ∀ z : ℤ, ∃ m : ℤ, p.eval (z : ℚ) = (m : ℚ) :=
  Iff.rfl

/-- The sum of two integer-valued polynomials is integer-valued. -/
theorem IsIntValuedPoly.add {p q : ℚ[X]} (hp : IsIntValuedPoly p) (hq : IsIntValuedPoly q) :
    IsIntValuedPoly (p + q) := by
  intro z
  rcases hp z with ⟨m₁, hm₁⟩
  rcases hq z with ⟨m₂, hm₂⟩
  exact ⟨m₁ + m₂, by simp [Polynomial.eval_add, hm₁, hm₂]⟩

/-- The difference of two integer-valued polynomials is integer-valued. -/
theorem IsIntValuedPoly.sub {p q : ℚ[X]} (hp : IsIntValuedPoly p) (hq : IsIntValuedPoly q) :
    IsIntValuedPoly (p - q) := by
  intro z
  rcases hp z with ⟨m₁, hm₁⟩
  rcases hq z with ⟨m₂, hm₂⟩
  exact ⟨m₁ - m₂, by simp [Polynomial.eval_sub, hm₁, hm₂]⟩

/-- The zero polynomial is integer-valued. -/
theorem isIntValuedPoly_zero : IsIntValuedPoly 0 :=
  fun _ ↦ ⟨0, by simp⟩

/-- A finite sum of integer-valued polynomials is integer-valued. -/
theorem isIntValuedPoly_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, IsIntValuedPoly (f i)) :
    IsIntValuedPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntValuedPoly_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Papers.arxiv_2405_12886
