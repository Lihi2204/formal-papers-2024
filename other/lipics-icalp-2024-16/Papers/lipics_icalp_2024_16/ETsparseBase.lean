module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.DivisibilitySupport
public import Papers.lipics_icalp_2024_16.LinearPowers
public import Papers.lipics_icalp_2024_16.Problems

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Exponent Selection, Non-Homogeneous Gadgets, and Linear-Form Helpers

This module provides shared definitions and lemmas used across `ETsparse`, `ETsparseHom`, and
`GapETsparse`:

* `nextPowGe`, `nextPowSubOne`, and polynomial-time computability rules
  `computableInPolyTime_nextPowGe` and `computableInPolyTime_nextPowSubOne`.
* Non-homogeneous gadget parameters `ETSparseParams`, variables `etVarX0`/`etVarX`/`etVarY`,
  polynomials `etQ1`/`etQ2`/`etQ3`/`etClausePoly`/`etSparsePolyAnyField`, and parameter validity
  `ValidETSparseParams`.
* Reusable algebraic helpers for `FullSparsityDeg` affine terms, `v₀`-degree intervals,
  total degree of affine substitutions (`totalDegree_affineSubst_le`), linear-independence pair
  disjointness (`pairwise_disjoint_pairs_of_linearIndep`), two-linear-form variable dichotomies
  (`linearForm_pair_of_indep`), and safe indexing (`list_getD_eq_getElem`).
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

/-! ### Full-Sparsity Exponent Selection (`p ^ k - 1`) in Polynomial Time -/

section NextPow

/-- Least power of `p` strictly greater than `n` when `2 ≤ p`, computed by a bounded left fold
of `n + 1` steps. When `p ≤ 1`, returns `n + 1`. -/
@[expose] def nextPowGe (p n : ℕ) : ℕ :=
  if p ≤ 1 then n + 1
  else (List.replicate (n + 1) true).foldl (fun acc _ ↦ if n ≤ acc then acc else p * acc) 1

/-- Exponent `d ≥ n` satisfying `FullSparsityDeg F d`: in characteristic `0` returns `n`; in prime
characteristic `p` returns `nextPowGe p (n + 1) - 1 = p ^ k - 1 ≥ n`. -/
@[expose] def nextPowSubOne (p n : ℕ) : ℕ :=
  if p ≤ 1 then n else nextPowGe p (n + 1) - 1

/-- Helper invariant for `nextPowGe`: every prefix fold stays `≤ p * (n + 1)` and equals `p ^ k`
for some `k`, and after `n + 1` steps is `≥ n`. -/
private theorem nextPowGe_foldl_spec (p n : ℕ) (hp : 2 ≤ p) :
    ∀ i : ℕ,
      let v := (List.replicate i true).foldl (fun acc _ ↦ if n ≤ acc then acc else p * acc) 1
      1 ≤ v ∧ v ≤ p * (n + 1) ∧ (∃ k : ℕ, v = p ^ k) ∧ (n ≤ v ∨ i + 1 ≤ v) := by
  intro i
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil]
    exact ⟨le_rfl, by nlinarith, ⟨0, rfl⟩, Or.inr le_rfl⟩
  | succ i ih =>
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rcases ih with ⟨h1, hle, ⟨k, hk⟩, hdisj⟩
    split_ifs with hna
    · refine ⟨h1, hle, ⟨k, hk⟩, Or.inl hna⟩
    · have hi1 : i + 1 ≤ (List.replicate i true).foldl
          (fun acc _ ↦ if n ≤ acc then acc else p * acc) 1 := by
        rcases hdisj with hge | hi1
        · exact absurd hge hna
        · exact hi1
      refine ⟨by nlinarith, by nlinarith, ⟨k + 1, by rw [hk, pow_succ']⟩, Or.inr (by nlinarith)⟩

/-- `n ≤ nextPowGe p n`, `1 ≤ nextPowGe p n`, and when `2 ≤ p`, `nextPowGe p n = p ^ k` for some
`k : ℕ` with `nextPowGe p n ≤ p * (n + 1)`. -/
theorem nextPowGe_spec (p n : ℕ) :
    n ≤ nextPowGe p n ∧ 1 ≤ nextPowGe p n ∧
      (2 ≤ p → ∃ k : ℕ, nextPowGe p n = p ^ k ∧ nextPowGe p n ≤ p * (n + 1)) := by
  unfold nextPowGe
  split_ifs with hp
  · refine ⟨by omega, by omega, fun h ↦ by omega⟩
  · have hp2 : 2 ≤ p := by omega
    have h := nextPowGe_foldl_spec p n hp2 (n + 1)
    dsimp only at h
    rcases h with ⟨h1, hle, ⟨k, hk⟩, hdisj⟩
    have hge : n ≤ (List.replicate (n + 1) true).foldl
        (fun acc _ ↦ if n ≤ acc then acc else p * acc) 1 := by
      rcases hdisj with hge | hi1
      · exact hge
      · have : n + 2 ≤ p * (n + 1) := by nlinarith
        exact le_trans (by omega) hi1
    exact ⟨hge, h1, fun _ ↦ ⟨k, hk, hle⟩⟩

/-- `nextPowSubOne (ringChar F) n` satisfies `n ≤ nextPowSubOne (ringChar F) n` and
`FullSparsityDeg F (nextPowSubOne (ringChar F) n)`. -/
theorem nextPowSubOne_spec (F : Type*) [Field F] (n : ℕ) :
    n ≤ nextPowSubOne (ringChar F) n ∧ FullSparsityDeg F (nextPowSubOne (ringChar F) n) := by
  unfold nextPowSubOne
  split_ifs with hp
  · have h0 : ringChar F = 0 := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hpr | h0
      · exact absurd hpr.two_le (by omega)
      · exact h0
    exact ⟨le_rfl, Or.inl h0⟩
  · have hp2 : 2 ≤ ringChar F := by omega
    obtain ⟨hge, _, hex⟩ := nextPowGe_spec (ringChar F) (n + 1)
    obtain ⟨k, hk, _⟩ := hex hp2
    refine ⟨by omega, Or.inr (Or.inr ⟨k, by rw [hk]⟩)⟩

/-- Upper bound on `nextPowSubOne p n`: at most `max 2 p * (n + 2)`. -/
theorem nextPowSubOne_le (p n : ℕ) : nextPowSubOne p n ≤ max 2 p * (n + 2) := by
  unfold nextPowSubOne
  split_ifs with hp
  · have : 2 ≤ max 2 p := le_max_left 2 p
    nlinarith
  · obtain ⟨_, _, hex⟩ := nextPowGe_spec p (n + 1)
    obtain ⟨_, _, hle⟩ := hex (by omega)
    rw [show n + 1 + 1 = n + 2 by omega] at hle
    have hmax : p * (n + 2) ≤ max 2 p * (n + 2) := Nat.mul_le_mul_right _ (le_max_right 2 p)
    omega

/-- For a fixed `p : ℕ`, `nextPowGe p` is computable in polynomial time from unary to unary. -/
@[fun_prop]
theorem computableInPolyTime_nextPowGe (p : ℕ) :
    ComputableInPolyTime (nextPowGe p) encUnary encUnary := by
  by_cases hp : p ≤ 1
  · have heq : nextPowGe p = fun n ↦ n + 1 := by
      funext n; simp [nextPowGe, hp]
    rw [heq]
    fun_prop
  · have hp2 : 2 ≤ p := by omega
    have hfold : ComputableInPolyTime
        (fun n : ℕ ↦ (List.replicate (n + 1) true).foldl
          (fun acc _ ↦ if n ≤ acc then acc else p * acc) 1)
        encUnary encUnary := by
      have hpar : ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encUnary :=
        ComputableInPolyTime.id'
      have hlist : ComputableInPolyTime (fun n : ℕ ↦ List.replicate (n + 1) true)
          encUnary encBits := by
        have hu : ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary := by fun_prop
        exact hu.of_enc_eq fun n ↦ by simp [encUnary_apply, encBits_apply]
      have hinit : ComputableInPolyTime (fun _ : ℕ ↦ 1) encUnary encUnary :=
        ComputableInPolyTime.const 1
      have hstep : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × Bool ↦ if q.1.1 ≤ q.1.2 then q.1.2 else p * q.1.2)
          (encPair (encPair encUnary encUnary) encBool) encUnary := by
        have hcond : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool ↦ decide (q.1.1 ≤ q.1.2))
            (encPair (encPair encUnary encUnary) encBool) encBool := by fun_prop
        have hthen : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool ↦ q.1.2)
            (encPair (encPair encUnary encUnary) encBool) encUnary := by fun_prop
        have helse : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool ↦ p * q.1.2)
            (encPair (encPair encUnary encUnary) encBool) encUnary := by fun_prop
        exact (ComputableInPolyTime.ite' hcond hthen helse).of_enc_eq fun q ↦ by
          by_cases h : q.1.1 ≤ q.1.2 <;> simp [h]
      have hB : PolyBounded (fun n : ℕ ↦ (encUnary n).length) (fun n ↦ p * (n + 1)) := by
        refine PolyBounded.of_forall_le p 1 fun n ↦ ?_
        simp only [encUnary_apply, List.length_replicate, pow_one]
        rfl
      refine ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
        (encB := encUnary) (encP := encUnary)
        hpar hlist hinit hstep hB ?_
      intro n i hi
      simp only [List.length_replicate] at hi
      rw [List.take_replicate, min_eq_left hi]
      have hspec := nextPowGe_foldl_spec p n hp2 i
      simpa only [encUnary_apply, List.length_replicate] using hspec.2.1
    exact hfold.of_enc_eq fun n ↦ by simp [nextPowGe, hp]

/-- For a fixed `p : ℕ`, `nextPowSubOne p` is computable in polynomial time from unary to unary. -/
@[fun_prop]
theorem computableInPolyTime_nextPowSubOne (p : ℕ) :
    ComputableInPolyTime (nextPowSubOne p) encUnary encUnary := by
  by_cases hp : p ≤ 1
  · have heq : nextPowSubOne p = fun n ↦ n := by funext n; simp [nextPowSubOne, hp]
    rw [heq]
    exact ComputableInPolyTime.id'
  · have heq : nextPowSubOne p = fun n ↦ nextPowGe p (n + 1) - 1 := by
      funext n; simp [nextPowSubOne, hp]
    rw [heq]
    have h1 : ComputableInPolyTime (fun n : ℕ ↦ nextPowGe p (n + 1)) encUnary encUnary :=
      (computableInPolyTime_nextPowGe p).comp (by fun_prop :
        ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary)
    have h2 : ComputableInPolyTime (fun _ : ℕ ↦ 1) encUnary encUnary :=
      ComputableInPolyTime.const 1
    exact ComputableInPolyTime.unary_sub.comp (h1.prod h2)

/-- Composition rule for `nextPowSubOne p` under `fun_prop`. -/
@[fun_prop]
theorem computableInPolyTime_nextPowSubOne' {α : Type} {input : α ↪ List Bool} (p : ℕ)
    {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ nextPowSubOne p (f a)) input encUnary :=
  (computableInPolyTime_nextPowSubOne p).comp hf

end NextPow

/-! ### Non-Homogeneous Gadget Polynomials and Parameters -/

section NonHomGadgets

/-- Degree parameters for the non-homogeneous `ETsparse` and `GapETsparse` reductions. -/
@[ext]
structure ETSparseParams where
  /-- Degree step separating consecutive variable/clause gadgets. -/
  d1 : ℕ
  /-- Exponent of `xᵢ^{d₂}` in `Q_{i,1}`. -/
  d2 : ℕ
  /-- Exponent of `yᵢ^{d₃}` and `(yᵢ + xᵢ)^{d₃}` in `Q_{i,2}, Q_{i,3}`. -/
  d3 : ℕ
  /-- Exponent of each literal factor `(yⱼ + a_{k,j} xⱼ)^{d₄}` in `R_k`. -/
  d4 : ℕ
  /-- Exponent of the top separation term `x₀^{dTop}`. -/
  dTop : ℕ
  deriving DecidableEq

/-- Variable index for `x₀` in `Fin (2 * n + 1)`. -/
@[expose] def etVarX0 (n : ℕ) : Fin (2 * n + 1) := ⟨0, by omega⟩

/-- Variable index for `xᵢ` (`i : Fin n`) in `Fin (2 * n + 1)`. -/
@[expose] def etVarX {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨1 + i.1, by omega⟩

/-- Variable index for `yᵢ` (`i : Fin n`) in `Fin (2 * n + 1)`. -/
@[expose] def etVarY {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨1 + n + i.1, by omega⟩

theorem etVarX0_ne_etVarX {n : ℕ} (i : Fin n) : etVarX0 n ≠ etVarX i := by
  simp only [etVarX0, etVarX, Fin.ext_iff, ne_eq]; omega

theorem etVarX0_ne_etVarY {n : ℕ} (i : Fin n) : etVarX0 n ≠ etVarY i := by
  simp only [etVarX0, etVarY, Fin.ext_iff, ne_eq]; omega

theorem etVarX_ne_etVarY {n : ℕ} (i j : Fin n) : etVarX i ≠ etVarY j := by
  simp only [etVarX, etVarY, Fin.ext_iff, ne_eq]; omega

theorem etVarX_injective {n : ℕ} : Function.Injective (etVarX (n := n)) := by
  intro i j h; simp only [etVarX, Fin.ext_iff] at h; exact Fin.ext (by omega)

theorem etVarY_injective {n : ℕ} : Function.Injective (etVarY (n := n)) := by
  intro i j h; simp only [etVarY, Fin.ext_iff] at h; exact Fin.ext (by omega)

/-- Polarity bit of a literal `(varIdx, pol)` as a field sign `0` (negated) or `1` (positive). -/
@[expose] noncomputable def literalCoeff (F : Type*) [Semiring F] (pol : Bool) : F :=
  if pol then 1 else 0

/-- Variable gadget `Q_{i,1} = x₀^{(3i+2)d₁} xᵢ^{d₂}`. -/
@[expose] noncomputable def etQ1 (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams)
    (i : Fin n) : MvPolynomial (Fin (2 * n + 1)) F :=
  X (etVarX0 n) ^ ((3 * i.1 + 2) * p.d1) * X (etVarX i) ^ p.d2

/-- Variable gadget `Q_{i,2} = x₀^{(3i+3)d₁} yᵢ^{d₃}`. -/
@[expose] noncomputable def etQ2 (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams)
    (i : Fin n) : MvPolynomial (Fin (2 * n + 1)) F :=
  X (etVarX0 n) ^ ((3 * i.1 + 3) * p.d1) * X (etVarY i) ^ p.d3

/-- Variable gadget `Q_{i,3} = x₀^{(3i+4)d₁} (yᵢ + xᵢ)^{d₃}`. -/
@[expose] noncomputable def etQ3 (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams)
    (i : Fin n) : MvPolynomial (Fin (2 * n + 1)) F :=
  X (etVarX0 n) ^ ((3 * i.1 + 4) * p.d1) * (X (etVarY i) + X (etVarX i)) ^ p.d3

/-- Clause gadget `R_k = x₀^{(3n + k + 2) d₁} ∏_{r=1}^3 (y_{j_r} + a_{k,j_r} x_{j_r})^{d₄}`
for a clause `c : Clause3` with indices clamped to `Fin n`. -/
@[expose] noncomputable def etClausePoly (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams)
    (k : ℕ) (c : Clause3) : MvPolynomial (Fin (2 * n + 1)) F :=
  if h : n = 0 then 0 else
  let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
  let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
  let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
  X (etVarX0 n) ^ ((3 * n + k + 2) * p.d1) *
    ((X (etVarY j1) + C (literalCoeff F c.l1.2) * X (etVarX j1)) ^ p.d4 *
     (X (etVarY j2) + C (literalCoeff F c.l2.2) * X (etVarX j2)) ^ p.d4 *
     (X (etVarY j3) + C (literalCoeff F c.l3.2) * X (etVarX j3)) ^ p.d4)

/-- Non-homogeneous any-field gadget polynomial
`f(z) = x₀^{dTop} + ∑_i (Q_{i,1} + Q_{i,2} + Q_{i,3}) + ∑_k R_k`. -/
@[expose] noncomputable def etSparsePolyAnyField (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : ETSparseParams) : MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
  X (etVarX0 ψ.numVars) ^ p.dTop +
    (∑ i : Fin ψ.numVars,
      (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)) +
    ∑ k ∈ Finset.range ψ.clauses.length,
      etClausePoly F ψ.numVars p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)

/-- Upper bound `D_rest = (3n + m + 1) d₁ + 3 d₄` on the total degree of all terms other than
`x₀^{dTop}`. -/
@[expose] def etRestMaxDeg (ψ : Normalized3CNF) (p : ETSparseParams) : ℕ :=
  (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4

/-- Target sparsity bound `s = 1 + n (d₃ + 3) + m (d₄ + 1) ^ 2` matching Eq. (1). -/
@[expose] def etTargetSparsity (ψ : Normalized3CNF) (p : ETSparseParams) : ℕ :=
  1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 2

/-- Defining equation for `etVarX0`. -/
theorem etVarX0_spec (n : ℕ) : etVarX0 n = ⟨0, by omega⟩ := rfl

/-- Defining equation for `etVarX`. -/
theorem etVarX_spec {n : ℕ} (i : Fin n) : etVarX i = ⟨1 + i.1, by omega⟩ := rfl

/-- Defining equation for `etVarY`. -/
theorem etVarY_spec {n : ℕ} (i : Fin n) : etVarY i = ⟨1 + n + i.1, by omega⟩ := rfl

/-- Defining equation for `literalCoeff`. -/
theorem literalCoeff_spec (F : Type*) [Semiring F] (pol : Bool) :
    literalCoeff F pol = if pol then (1 : F) else 0 := rfl

/-- Defining equation for `etQ1`. -/
theorem etQ1_spec (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams) (i : Fin n) :
    etQ1 F n p i = X (etVarX0 n) ^ ((3 * i.1 + 2) * p.d1) * X (etVarX i) ^ p.d2 := rfl

/-- Defining equation for `etQ2`. -/
theorem etQ2_spec (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams) (i : Fin n) :
    etQ2 F n p i = X (etVarX0 n) ^ ((3 * i.1 + 3) * p.d1) * X (etVarY i) ^ p.d3 := rfl

/-- Defining equation for `etQ3`. -/
theorem etQ3_spec (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams) (i : Fin n) :
    etQ3 F n p i =
      X (etVarX0 n) ^ ((3 * i.1 + 4) * p.d1) * (X (etVarY i) + X (etVarX i)) ^ p.d3 := rfl

/-- Defining equation for `etClausePoly`. -/
theorem etClausePoly_spec (F : Type*) [CommRing F] (n : ℕ) (p : ETSparseParams)
    (k : ℕ) (c : Clause3) :
    etClausePoly F n p k c =
      if h : n = 0 then 0 else
      let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
      let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
      let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
      X (etVarX0 n) ^ ((3 * n + k + 2) * p.d1) *
        ((X (etVarY j1) + C (literalCoeff F c.l1.2) * X (etVarX j1)) ^ p.d4 *
         (X (etVarY j2) + C (literalCoeff F c.l2.2) * X (etVarX j2)) ^ p.d4 *
         (X (etVarY j3) + C (literalCoeff F c.l3.2) * X (etVarX j3)) ^ p.d4) := rfl

/-- Defining equation for `etSparsePolyAnyField`. -/
theorem etSparsePolyAnyField_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : ETSparseParams) :
    etSparsePolyAnyField F ψ p =
      X (etVarX0 ψ.numVars) ^ p.dTop +
        (∑ i : Fin ψ.numVars,
          (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)) +
        ∑ k ∈ Finset.range ψ.clauses.length,
          etClausePoly F ψ.numVars p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) :=
  rfl

/-- Defining equation for `etRestMaxDeg`. -/
theorem etRestMaxDeg_spec (ψ : Normalized3CNF) (p : ETSparseParams) :
    etRestMaxDeg ψ p = (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4 := rfl

/-- Defining equation for `etTargetSparsity`. -/
theorem etTargetSparsity_spec (ψ : Normalized3CNF) (p : ETSparseParams) :
    etTargetSparsity ψ p =
      1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 2 := rfl

/-- Condition bundling validity of `ETSparseParams` over `F` for sparsity lower bound `B`:
full-sparsity degrees `d₂, d₃, d₄, dTop`, separation gaps, and `D_rest + B ≤ dTop`. -/
structure ValidETSparseParams (F : Type*) [Field F] (ψ : Normalized3CNF)
    (p : ETSparseParams) (B : ℕ) : Prop where
  /-- `d₄` is full-sparsity. -/
  full_d4 : FullSparsityDeg F p.d4
  /-- `d₃` is full-sparsity. -/
  full_d3 : FullSparsityDeg F p.d3
  /-- `d₂` is full-sparsity. -/
  full_d2 : FullSparsityDeg F p.d2
  /-- `dTop` is full-sparsity. -/
  full_dTop : FullSparsityDeg F p.dTop
  /-- `d₂ + 1 ≤ d₁`. -/
  d2_lt_d1 : p.d2 + 1 ≤ p.d1
  /-- `d₃ + 1 ≤ d₁`. -/
  d3_lt_d1 : p.d3 + 1 ≤ p.d1
  /-- `3 * d₄ + 1 ≤ d₁`. -/
  three_d4_lt_d1 : 3 * p.d4 + 1 ≤ p.d1
  /-- `2 * d₃ ≤ d₂`. -/
  two_d3_le_d2 : 2 * p.d3 ≤ p.d2
  /-- `m * (d₄ + 1)^2 + 1 ≤ d₃`. -/
  d3_ge : ψ.clauses.length * (p.d4 + 1) ^ 2 + 1 ≤ p.d3
  /-- `m ≤ d₄`. -/
  d4_ge : ψ.clauses.length ≤ p.d4
  /-- `1 ≤ B` and `etRestMaxDeg ψ p + B ≤ dTop`. -/
  one_le_B : 1 ≤ B
  /-- Top degree exceeds `D_rest` by at least `B`. -/
  dTop_ge : etRestMaxDeg ψ p + B ≤ p.dTop

end NonHomGadgets

/-! ### Helper Algebra for `FullSparsityDeg` Affine Terms & `v₀`-Degree Windows -/

section GadgetHelpers

variable {σ F : Type*} [Field F]

private theorem mvCoeff_add (p q : MvPolynomial σ F) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m

/-- When `FullSparsityDeg F d`, `0 ≤ k ≤ d`, `(d.choose k : F) ≠ 0`. -/
theorem choose_cast_ne_zero_of_fullSparsityDeg {d : ℕ} (hd : FullSparsityDeg F d)
    {k : ℕ} (hk : k ≤ d) : ((Nat.choose d k : ℕ) : F) ≠ 0 := by
  let ℓ : MvPolynomial Bool F := X true + X false
  have hℓ : IsLinearForm ℓ := (isHomogeneous_X F true).add (isHomogeneous_X F false)
  have hvars : ℓ.vars.card = 2 := by
    have hsup : ℓ.vars = {true, false} := by
      ext b
      rw [mem_vars_iff_mem_support]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨m, hm, hmb⟩
        rw [show ℓ = X true + X false from rfl] at hm
        rcases Finset.mem_union.mp (support_add hm) with h1 | h2
        · have h1' := Finset.mem_singleton.mp (support_monomial_subset h1)
          subst h1'
          by_cases ht : b = true
          · exact Or.inl ht
          · simp [ht] at hmb
        · have h2' := Finset.mem_singleton.mp (support_monomial_subset h2)
          subst h2'
          by_cases hf : b = false
          · exact Or.inr hf
          · simp [hf] at hmb
      · rintro (rfl | rfl)
        · refine ⟨Finsupp.single true 1, mem_support_iff.mpr ?_, by simp⟩
          rw [show ℓ = X true + X false from rfl, mvCoeff_add, coeff_X, coeff_X]
          simp [Finsupp.single_left_inj one_ne_zero]
        · refine ⟨Finsupp.single false 1, mem_support_iff.mpr ?_, by simp⟩
          rw [show ℓ = X true + X false from rfl, mvCoeff_add, coeff_X, coeff_X]
          simp [Finsupp.single_left_inj one_ne_zero]
    rw [hsup]
    decide
  have hsp := sparsity_linearForm_pow_two_vars hℓ hvars hd
  have hadd : ℓ ^ d = ∑ j ∈ Finset.range (d + 1),
      C ((Nat.choose d j : ℕ) : F) * (X true ^ j * X false ^ (d - j)) := by
    rw [show ℓ = X true + X false from rfl, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_eq_natCast]; ring
  have hsupp_sub : (ℓ ^ d).support ⊆
      (Finset.range (d + 1)).image
        (fun j ↦ Finsupp.single true j + Finsupp.single false (d - j)) := by
    intro m hm
    rw [hadd] at hm
    have hmem := mem_support_iff.mp hm
    rw [coeff_sum] at hmem
    obtain ⟨j, hj, hjne⟩ : ∃ j ∈ Finset.range (d + 1),
        (C ((Nat.choose d j : ℕ) : F) * (X true ^ j * X false ^ (d - j))).coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hmem (Finset.sum_eq_zero hall)
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial,
      mul_one, coeff_monomial] at hjne
    split_ifs at hjne with heq
    · exact Finset.mem_image.mpr ⟨j, hj, heq⟩
    · exact absurd rfl hjne
  have hinj : Function.Injective (fun j ↦ Finsupp.single (true : Bool) j +
      Finsupp.single false (d - j)) := by
    intro j₁ j₂ h
    have := Finsupp.ext_iff.mp h true
    simpa using this
  have hcard_eq : (ℓ ^ d).support.card = d + 1 := by
    change sparsity (ℓ ^ d) = d + 1 at hsp; exact hsp
  have heq_set : (ℓ ^ d).support =
      (Finset.range (d + 1)).image
        (fun j ↦ Finsupp.single true j + Finsupp.single false (d - j)) :=
    Finset.eq_of_subset_of_card_le hsupp_sub
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_range, hcard_eq])
  let m₀ : Bool →₀ ℕ := Finsupp.single true k + Finsupp.single false (d - k)
  have hm₀_mem : m₀ ∈ (ℓ ^ d).support := by
    rw [heq_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hcoeff : (ℓ ^ d).coeff m₀ = ((Nat.choose d k : ℕ) : F) := by
    rw [hadd, coeff_sum, Finset.sum_eq_single k]
    · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial,
        mul_one, coeff_monomial, ite_eq_left_iff]
      intro hne; exact absurd rfl hne
    · intro j _ hjk
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial,
        mul_one, coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hjk
      have := Finsupp.ext_iff.mp heq true
      simpa [m₀] using this
    · intro hk_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem
  rw [← hcoeff]
  exact mem_support_iff.mp hm₀_mem

/-- For `FullSparsityDeg F D`, `v`, `α ≠ 0`, `c₀ ≠ 0`, and any `fRest` with `totalDegree ≤ D_rest`,
we have `D - D_rest ≤ 𝒮((C α * X v + C c₀) ^ D + fRest)`. -/
theorem sparsity_affineSinglePow_add_ge {v : σ} {α c₀ : F} (hα : α ≠ 0) (hc₀ : c₀ ≠ 0)
    {D D_rest : ℕ} (hD : FullSparsityDeg F D) (fRest : MvPolynomial σ F)
    (hfRest : fRest.totalDegree ≤ D_rest) (_hle : D_rest ≤ D) :
    D - D_rest ≤ sparsity ((C α * X v + C c₀) ^ D + fRest) := by
  classical
  let s : Finset ℕ := Finset.Ioc D_rest D
  let emb : ℕ → (σ →₀ ℕ) := fun j ↦ Finsupp.single v j
  have hinj : Function.Injective emb := fun j₁ j₂ h ↦ by
    have := Finsupp.ext_iff.mp h v
    simpa [emb] using this
  have hpow : (C α * X v + C c₀) ^ D =
      ∑ j ∈ Finset.range (D + 1),
        C (((Nat.choose D j : ℕ) : F) * α ^ j * c₀ ^ (D - j)) * X v ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, map_mul]; ring
  have hsub : s.image emb ⊆ ((C α * X v + C c₀) ^ D + fRest).support := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    simp only [s, Finset.mem_Ioc] at hj
    have hcoeff_rest : fRest.coeff (emb j) = 0 := by
      by_contra hne
      have hdeg := le_totalDegree (mem_support_iff.mpr hne)
      have hdeg_emb : (emb j).sum (fun _ e ↦ e) = j := by simp [emb]
      rw [hdeg_emb] at hdeg
      omega
    have hcoeff_pow : ((C α * X v + C c₀) ^ D).coeff (emb j) =
        ((Nat.choose D j : ℕ) : F) * α ^ j * c₀ ^ (D - j) := by
      rw [hpow, coeff_sum, Finset.sum_eq_single j]
      · rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left_iff]
        intro hne; exact absurd rfl hne
      · intro r _ hrj
        rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right_iff]
        intro heq; exact absurd (hinj heq.symm).symm hrj
      · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)) hr
    rw [mem_support_iff, mvCoeff_add, hcoeff_pow, hcoeff_rest, add_zero]
    exact mul_ne_zero
      (mul_ne_zero (choose_cast_ne_zero_of_fullSparsityDeg hD hj.2) (pow_ne_zero j hα))
      (pow_ne_zero (D - j) hc₀)
  calc D - D_rest = s.card := by simp [s, Nat.card_Ioc]
    _ = (s.image emb).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ sparsity ((C α * X v + C c₀) ^ D + fRest) := Finset.card_le_card hsub

/-- Any affine form `(ℓ + C c₀)` satisfies `(ℓ + C c₀).totalDegree ≤ 1`. -/
theorem totalDegree_linear_add_C_le_one {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ) (c₀ : F) :
    (ℓ + C c₀).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact hℓ.totalDegree_le

/-- Multiplying a polynomial by `(C α * X v) ^ E` (`α ≠ 0`) preserves sparsity. -/
theorem sparsity_C_mul_X_pow_mul (α : F) (hα : α ≠ 0) (v : σ) (E : ℕ)
    (p : MvPolynomial σ F) :
    sparsity ((C α * X v) ^ E * p) = sparsity p := by
  rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one]
  exact sparsity_monomial_mul (Finsupp.single v E) (pow_ne_zero E hα) p

/-- If `f` is `C α * X v`-bounded (`f = (C α * X v) ^ E * g` where `g.totalDegree ≤ D`), then
every monomial `m ∈ f.support` satisfies `E ≤ m v ≤ E + D`. -/
theorem degree_var_bounds_of_X_pow_mul {α : F} {v : σ} {E D : ℕ}
    {g : MvPolynomial σ F} (hg : g.totalDegree ≤ D) :
    ∀ m ∈ ((C α * X v) ^ E * g).support, E ≤ m v ∧ m v ≤ E + D := by
  classical
  intro m hm
  rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one] at hm
  have hsub := support_mul _ _ hm
  rw [Finset.mem_add] at hsub
  rcases hsub with ⟨a, ha, b, hb, rfl⟩
  have ha' := Finset.mem_singleton.mp (support_monomial_subset ha)
  subst ha'
  have hble : b v ≤ D := by
    have h1 : b v ≤ b.sum (fun _ e ↦ e) := by
      by_cases hv : v ∈ b.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
    dsimp only [Finsupp.sum] at h1
    exact h1.trans ((le_totalDegree hb).trans hg)
  rw [Finsupp.add_apply, Finsupp.single_eq_same]
  omega

/-- Two polynomials whose `v`-degrees lie in disjoint intervals `[lo₁, hi₁]` and `[lo₂, hi₂]`
(`hi₁ < lo₂`) are `DegreeSeparatedIn v`. -/
theorem degreeSeparatedIn_of_interval {v : σ} {p q : MvPolynomial σ F} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hp : ∀ m ∈ p.support, lo₁ ≤ m v ∧ m v ≤ hi₁)
    (hq : ∀ m ∈ q.support, lo₂ ≤ m v ∧ m v ≤ hi₂) (hsep : hi₁ < lo₂) :
    DegreeSeparatedIn v p q := by
  intro m₁ hm₁ m₂ hm₂ heq
  have h1 := hp m₁ hm₁
  have h2 := hq m₂ hm₂
  omega

/-- Sparsity of `P₁ * P₂ * P₃` equals `sparsity P₁ * sparsity P₂ * sparsity P₃` when `P₁, P₂, P₃`
have pairwise disjoint `.vars`. -/
theorem sparsity_mul3_of_disjoint_vars (p₁ p₂ p₃ : MvPolynomial σ F)
    (h12 : Disjoint p₁.vars p₂.vars) (h13 : Disjoint p₁.vars p₃.vars)
    (h23 : Disjoint p₂.vars p₃.vars) :
    sparsity (p₁ * p₂ * p₃) = sparsity p₁ * sparsity p₂ * sparsity p₃ := by
  classical
  have h12_3 : Disjoint (p₁ * p₂).vars p₃.vars := by
    refine Finset.disjoint_left.mpr fun v hv₁₂ hv₃ ↦ ?_
    have hsub := vars_mul p₁ p₂ hv₁₂
    rw [Finset.mem_union] at hsub
    rcases hsub with h1 | h2
    · exact Finset.disjoint_left.mp h13 h1 hv₃
    · exact Finset.disjoint_left.mp h23 h2 hv₃
  rw [sparsity_mul_of_disjoint_vars h12_3, sparsity_mul_of_disjoint_vars h12]

/-- Variables of `(ℓ + C c₀) ^ d` are a subset of `ℓ.vars`. -/
theorem vars_linear_add_C_pow_subset (ℓ : MvPolynomial σ F) (c₀ : F) (d : ℕ) :
    ((ℓ + C c₀) ^ d).vars ⊆ ℓ.vars := by
  classical
  refine (vars_pow _ _).trans ((vars_add_subset _ _).trans ?_)
  simp [vars_C]

/-- Sparsity of `(a * X v₁ + b * X v₂) ^ d` is at most `d + 1`. -/
theorem sparsity_two_var_pow_le (a b : F) {v₁ v₂ : σ} {d : ℕ} :
    sparsity ((C a * X v₁ + C b * X v₂ : MvPolynomial σ F) ^ d) ≤ d + 1 := by
  classical
  have hpow : (C a * X v₁ + C b * X v₂ : MvPolynomial σ F) ^ d =
      ∑ j ∈ Finset.range (d + 1),
        C (((Nat.choose d j : ℕ) : F) * a ^ j * b ^ (d - j)) *
          (X v₁ ^ j * X v₂ ^ (d - j)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, map_mul]; ring
  rw [hpow]
  have hsupp : (∑ j ∈ Finset.range (d + 1),
      C (((Nat.choose d j : ℕ) : F) * a ^ j * b ^ (d - j)) *
        (X v₁ ^ j * X v₂ ^ (d - j))).support ⊆
      (Finset.range (d + 1)).image (fun j ↦ Finsupp.single v₁ j + Finsupp.single v₂ (d - j)) := by
    intro m hm
    have hmem := mem_support_iff.mp hm
    rw [coeff_sum] at hmem
    obtain ⟨j, hj, hjne⟩ : ∃ j ∈ Finset.range (d + 1),
        (C (((Nat.choose d j : ℕ) : F) * a ^ j * b ^ (d - j)) *
          (X v₁ ^ j * X v₂ ^ (d - j))).coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hmem (Finset.sum_eq_zero hall)
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial,
      mul_one, coeff_monomial] at hjne
    split_ifs at hjne with heq
    · exact Finset.mem_image.mpr ⟨j, hj, heq⟩
    · exact absurd rfl hjne
  exact (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by simp))

/-- Linear independence of the images `{A e_i}` under `A ∈ GL n F` viewed as linear forms
`linearSubst A.1 (X i)`. -/
theorem linearIndependent_linearSubst_X [Fintype σ] [DecidableEq σ]
    (A : Matrix.GeneralLinearGroup σ F) :
    LinearIndependent F (fun i : σ ↦ linearSubst A.1 (X i : MvPolynomial σ F)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : linearSubst A.1 (∑ i : σ, C (g i) * X i) = 0 := by
    simpa [map_sum, map_mul, algHom_C, algebraMap_eq, smul_eq_C_mul] using hg
  have hinj : Function.Injective (linearSubst A.1) :=
    linearSubst_injective (Matrix.isUnit_det_of_invertible A.1)
  have h0 : (∑ i : σ, C (g i) * X i : MvPolynomial σ F) = 0 := hinj (by simpa using hsum)
  intro i
  have hc := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single i 1)) h0
  rw [coeff_sum, Finset.sum_eq_single i] at hc
  · simpa [coeff_C_mul, coeff_X] using hc
  · intro j _ hji
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Every `linearSubst A.1 (X v)` is a nonzero linear form. -/
theorem isLinearForm_linearSubst_X [Fintype σ] [DecidableEq σ]
    (A : Matrix.GeneralLinearGroup σ F) (v : σ) :
    IsLinearForm (linearSubst A.1 (X v : MvPolynomial σ F)) ∧
      linearSubst A.1 (X v : MvPolynomial σ F) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [linearSubst, aeval_X]
    exact IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul (isHomogeneous_X F j) _
  · exact (linearIndependent_linearSubst_X A).ne_zero v

/-- A nonzero linear form `ℓ` in at most `1` variable equals `C α * X v` for a unique `(α, v)` with
`α ≠ 0`. -/
theorem isLinearForm_eq_C_mul_X_of_card_le_one {ℓ : MvPolynomial σ F}
    (hℓ : IsLinearForm ℓ) (hne : ℓ ≠ 0) (hcard : ℓ.vars.card ≤ 1) :
    ∃ (v : σ) (α : F), α ≠ 0 ∧ ℓ = C α * X v := by
  classical
  obtain ⟨hsum, hcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  have hpos : 1 ≤ ℓ.vars.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    exact hne hsum
  have h1 : ℓ.vars.card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  refine ⟨v, ℓ.coeff (Finsupp.single v 1),
    hcoeffs v (by rw [hv]; exact Finset.mem_singleton_self v), ?_⟩
  nth_rw 1 [hsum]
  rw [hv, Finset.sum_singleton]

/-- Total degree of `affineSubst A b g` is at most `g.totalDegree`. -/
theorem totalDegree_affineSubst_le [Fintype σ]
    (A : Matrix σ σ F) (b : σ → F) (g : MvPolynomial σ F) :
    (affineSubst A b g).totalDegree ≤ g.totalDegree := by
  classical
  have hlin : ∀ i : σ, ((∑ j : σ, C (A i j) * X j + C (b i) : MvPolynomial σ F)).totalDegree ≤
      1 := by
    intro i
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  rw [affineSubst_spec, aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support,
        (((fun i ↦ ∑ j : σ, C (A i j) * X j + C (b i) : σ → MvPolynomial σ F) i) ^
          m i).totalDegree
      ≤ ∑ i ∈ m.support, m i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hlin i))
    _ = m.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ g.totalDegree := le_totalDegree hm

/-- Sparsity of `homogeneousComponent d f` is at most `sparsity f`; for `f = (ℓ + C c₀)^d + fRest`
with `fRest.totalDegree < d`, it equals `sparsity (ℓ ^ d)`. -/
theorem sparsity_pow_le_of_add_totalDegree_lt
    {ℓ fRest : MvPolynomial σ F} (hℓ : IsLinearForm ℓ) (c₀ : F) {d : ℕ}
    (hlt : fRest.totalDegree < d) :
    sparsity (ℓ ^ d) ≤ sparsity ((ℓ + C c₀) ^ d + fRest) := by
  classical
  have htop : homogeneousComponent d ((ℓ + C c₀) ^ d + fRest) = ℓ ^ d := by
    rw [map_add]
    have hrest0 : homogeneousComponent d fRest = 0 := by
      ext m
      rw [coeff_homogeneousComponent, show (0 : MvPolynomial σ F).coeff m = 0 from rfl]
      split_ifs with hdeg
      · by_contra hne
        have hdm := le_totalDegree (mem_support_iff.mpr hne)
        change (m.sum fun _ e ↦ e) = d at hdeg
        dsimp only [Finsupp.sum] at hdm hdeg
        omega
      · rfl
    have hpow : homogeneousComponent d ((ℓ + C c₀) ^ d) = ℓ ^ d := by
      have hshift : (ℓ + C c₀) ^ d =
          ℓ ^ d + ∑ r ∈ Finset.range d,
            C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r := by
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
          mul_one, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, ← C_pow, ← C_eq_natCast]; ring
      rw [hshift, map_add,
        homogeneousComponent_of_isHomogeneous_same (by simpa [mul_one] using hℓ.pow d), map_sum]
      have hzero : ∀ r ∈ Finset.range d,
          homogeneousComponent d
            (C (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r)) * ℓ ^ r) = 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hh := isHomogeneous_C_mul (by simpa [mul_one] using hℓ.pow r)
          (((Nat.choose d r : ℕ) : F) * c₀ ^ (d - r))
        exact homogeneousComponent_of_isHomogeneous_ne hh (by omega)
      rw [Finset.sum_eq_zero hzero, add_zero]
    rw [hpow, hrest0, add_zero]
  rw [← htop]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · exact mem_support_iff.mpr hm
  · exact absurd rfl hm

/-- For `w ≠ v`, `β ≠ 0`, `α ≠ 0`, `(C β * X w + C α * X v).vars = {w, v}` with card `2`. -/
theorem vars_two_linear_terms [DecidableEq σ] {w v : σ} (hwv : w ≠ v) {α β : F}
    (hβ : β ≠ 0) (hα : α ≠ 0) :
    (C β * X w + C α * X v : MvPolynomial σ F).vars = {w, v} ∧
      (C β * X w + C α * X v : MvPolynomial σ F).vars.card = 2 := by
  have hv : (C β * X w + C α * X v : MvPolynomial σ F).vars = {w, v} := by
    ext z
    rw [mem_vars_iff_mem_support]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm, hmz⟩
      rcases Finset.mem_union.mp (support_add hm) with h1 | h2
      · rw [C_mul_X_eq_monomial] at h1
        have h1' := Finset.mem_singleton.mp (support_monomial_subset h1)
        subst h1'
        by_cases hzw : z = w
        · exact Or.inl hzw
        · simp [hzw] at hmz
      · rw [C_mul_X_eq_monomial] at h2
        have h2' := Finset.mem_singleton.mp (support_monomial_subset h2)
        subst h2'
        by_cases hzv : z = v
        · exact Or.inr hzv
        · simp [hzv] at hmz
    · rintro (rfl | rfl)
      · refine ⟨Finsupp.single z 1, mem_support_iff.mpr ?_, by simp⟩
        rw [mvCoeff_add, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X]
        have hne : Finsupp.single v 1 ≠ Finsupp.single z 1 := fun h ↦
          hwv (Finsupp.single_left_injective one_ne_zero h).symm
        simpa [hne, mul_one, mul_zero, add_zero] using hβ
      · refine ⟨Finsupp.single z 1, mem_support_iff.mpr ?_, by simp⟩
        rw [mvCoeff_add, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X]
        have hne : Finsupp.single w 1 ≠ Finsupp.single z 1 := fun h ↦
          hwv (Finsupp.single_left_injective one_ne_zero h)
        simpa [hne, mul_one, mul_zero, zero_add] using hα
  exact ⟨hv, by rw [hv, Finset.card_pair hwv]⟩

/-- Adding `C α * X v` (`α ≠ 0`) to a linear form `ℓ` with `v ∉ ℓ.vars` yields
`.vars = insert v ℓ.vars`. -/
theorem vars_add_C_mul_X_of_notMem [DecidableEq σ] {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ)
    {v : σ} (hv : v ∉ ℓ.vars) {α : F} (hα : α ≠ 0) :
    (ℓ + C α * X v).vars = insert v ℓ.vars := by
  obtain ⟨_, hcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  ext u
  constructor
  · intro hu
    have hsub := vars_add_subset ℓ (C α * X v) hu
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · exact Finset.mem_insert_of_mem h
    · rw [vars_C_mul α hα, vars_X, Finset.mem_singleton] at h
      subst h
      exact Finset.mem_insert_self _ _
  · intro hu
    rw [Finset.mem_insert] at hu
    rw [mem_vars_iff_mem_support]
    refine ⟨Finsupp.single u 1, mem_support_iff.mpr ?_, by simp⟩
    rw [mvCoeff_add, coeff_C_mul, coeff_X]
    rcases hu with rfl | huℓ
    · have h0 : ℓ.coeff (Finsupp.single u 1) = 0 := by
        by_contra hne
        exact hv ((mem_vars_iff_mem_support u).mpr
          ⟨Finsupp.single u 1, mem_support_iff.mpr hne, by simp⟩)
      simpa [h0] using hα
    · have hne : u ≠ v := fun h ↦ hv (h ▸ huℓ)
      have hs : Finsupp.single v 1 ≠ Finsupp.single u 1 := fun h ↦
        hne (Finsupp.single_left_injective one_ne_zero h).symm
      simpa [hs, mul_zero, add_zero] using hcoeffs u huℓ

/-- Pair dichotomy for linearly independent linear forms `ℓ₁ = C α * X v` (`α ≠ 0`) and `ℓ₂`:
1. If `(ℓ₂ + C c * ℓ₁).vars.card ≤ 1`, then `∃ w β, β ≠ 0 ∧ w ≠ v ∧ ℓ₂ + C c * ℓ₁ = C β * X w`,
   and for any `d ≠ c`, `(ℓ₂ + C d * ℓ₁).vars = {w, v}` (card `2`) while `ℓ₂.vars ⊆ {w, v}` and
   `(ℓ₂ + ℓ₁).vars ⊆ {w, v}`.
2. If `ℓ₂.vars.card ≤ 2` and `(ℓ₂ + ℓ₁).vars.card ≤ 2`, then `∃ w, ℓ₂.vars ⊆ {v, w} ∧
   (ℓ₂ + ℓ₁).vars ⊆ {v, w}`. -/
theorem linearForm_pair_of_indep [DecidableEq σ] {ℓ₁ ℓ₂ : MvPolynomial σ F}
    (hℓ₁ : IsLinearForm ℓ₁) (hℓ₂ : IsLinearForm ℓ₂)
    (hli : ∀ a b : F, a • ℓ₁ + b • ℓ₂ = 0 → a = 0 ∧ b = 0)
    {v : σ} {α : F} (hα : α ≠ 0) (h1 : ℓ₁ = C α * X v) :
    (∀ c : F, (ℓ₂ + C c * ℓ₁).vars.card ≤ 1 →
      ∃ w : σ, ∃ β : F, β ≠ 0 ∧ w ≠ v ∧ ℓ₂ + C c * ℓ₁ = C β * X w ∧
        ℓ₂.vars ⊆ {w, v} ∧ (ℓ₂ + ℓ₁).vars ⊆ {w, v} ∧
        ∀ d : F, d ≠ c → (ℓ₂ + C d * ℓ₁).vars = {w, v} ∧
          (ℓ₂ + C d * ℓ₁).vars.card = 2) ∧
    (ℓ₂.vars.card ≤ 2 → (ℓ₂ + ℓ₁).vars.card ≤ 2 →
      ∃ w : σ, ℓ₂.vars ⊆ {v, w} ∧ (ℓ₂ + ℓ₁).vars ⊆ {v, w}) := by
  constructor
  · intro c hc
    have hne_c : ℓ₂ + C c * ℓ₁ ≠ 0 := by
      intro h0
      have hsm : c • ℓ₁ + (1 : F) • ℓ₂ = 0 := by
        rw [smul_eq_C_mul, one_smul, add_comm, h0]
      exact one_ne_zero (hli c 1 hsm).2
    have hlin_c : IsLinearForm (ℓ₂ + C c * ℓ₁) := hℓ₂.add (isHomogeneous_C_mul hℓ₁ c)
    obtain ⟨w, β, hβ, heq⟩ := isLinearForm_eq_C_mul_X_of_card_le_one hlin_c hne_c hc
    have hwv : w ≠ v := by
      intro rfl
      have hsm : (α * c - β) • ℓ₁ + α • ℓ₂ = 0 := by
        have hsub : α • (ℓ₂ + C c * ℓ₁) = α • (C β * X w) := congrArg (α • ·) heq
        rw [smul_add, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul] at hsub
        have h1' : C α * (C β * X w) = C β * ℓ₁ := by rw [h1]; ring
        have hsub2 : C α * ℓ₂ + C α * (C c * ℓ₁) = C β * ℓ₁ := hsub.trans h1'
        rw [smul_eq_C_mul, smul_eq_C_mul, map_sub, map_mul]
        linear_combination hsub2
      exact hα (hli (α * c - β) α hsm).2
    refine ⟨w, β, hβ, hwv, heq, ?_, ?_, ?_⟩
    · have hℓ₂_eq : ℓ₂ = C β * X w + C (-c * α) * X v := by
        have h2 := congrArg (fun p ↦ p - C c * ℓ₁) heq
        rw [add_sub_cancel_right, h1] at h2
        rw [h2]; simp only [map_neg, map_mul]; ring
      rw [hℓ₂_eq]
      refine (vars_add_subset _ _).trans (fun z hz ↦ ?_)
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [vars_C_mul β hβ, vars_X, Finset.mem_singleton] at hz1
        subst hz1; exact Finset.mem_insert_self _ _
      · have hz2' := vars_mul (C (-c * α)) (X v) hz2
        rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hz2'
        subst hz2'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · have hℓ₂₁_eq : ℓ₂ + ℓ₁ = C β * X w + C ((1 - c) * α) * X v := by
        have h2 : ℓ₂ + ℓ₁ = (ℓ₂ + C c * ℓ₁) + C (1 - c) * ℓ₁ := by
          rw [map_sub, map_one]; ring
        rw [h2, heq, h1, map_mul]; ring
      rw [hℓ₂₁_eq]
      refine (vars_add_subset _ _).trans (fun z hz ↦ ?_)
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [vars_C_mul β hβ, vars_X, Finset.mem_singleton] at hz1
        subst hz1; exact Finset.mem_insert_self _ _
      · have hz2' := vars_mul (C ((1 - c) * α)) (X v) hz2
        rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hz2'
        subst hz2'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro d hdc
      have hd_eq : ℓ₂ + C d * ℓ₁ = C β * X w + C ((d - c) * α) * X v := by
        have h2 : ℓ₂ + C d * ℓ₁ = (ℓ₂ + C c * ℓ₁) + C (d - c) * ℓ₁ := by
          rw [map_sub]; ring
        rw [h2, heq, h1, map_mul]; ring
      rw [hd_eq]
      exact vars_two_linear_terms hwv hβ (mul_ne_zero (sub_ne_zero.mpr hdc) hα)
  · intro hcard2 hcard21
    by_cases hcard1 : ℓ₂.vars.card ≤ 1
    · have hne_0 : ℓ₂ ≠ 0 := fun h0 ↦ one_ne_zero (hli 0 1 (by simp [h0])).2
      obtain ⟨w, β, hβ, heq⟩ := isLinearForm_eq_C_mul_X_of_card_le_one hℓ₂ hne_0 hcard1
      refine ⟨w, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [heq, vars_C_mul β hβ, vars_X, Finset.mem_singleton] at hz
        subst hz; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hz1 : ℓ₂ + ℓ₁ = C β * X w + C α * X v := by rw [heq, h1]
        rw [hz1] at hz
        rcases Finset.mem_union.mp (vars_add_subset _ _ hz) with ha | hb
        · rw [vars_C_mul β hβ, vars_X, Finset.mem_singleton] at ha
          subst ha; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [vars_C_mul α hα, vars_X, Finset.mem_singleton] at hb
          subst hb; exact Finset.mem_insert_self _ _
    · have hcard_eq2 : ℓ₂.vars.card = 2 := by omega
      have hv_mem : v ∈ ℓ₂.vars := by
        by_contra hnot
        have hvars := vars_add_C_mul_X_of_notMem hℓ₂ hnot hα
        rw [← h1] at hvars
        have h3 : (ℓ₂ + ℓ₁).vars.card = ℓ₂.vars.card + 1 := by
          rw [hvars, Finset.card_insert_of_notMem hnot]
        omega
      have her : (ℓ₂.vars.erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc0 := congrArg Finset.card hemp
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_empty] at hc0
        omega
      obtain ⟨w, hw_mem⟩ := her
      have hw_ne : w ≠ v := (Finset.mem_erase.mp hw_mem).1
      have hw_in : w ∈ ℓ₂.vars := (Finset.mem_erase.mp hw_mem).2
      have hvw_eq : ℓ₂.vars = {v, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · exact Finset.insert_subset hv_mem (Finset.singleton_subset_iff.mpr hw_in)
        · rw [Finset.card_pair hw_ne.symm, hcard_eq2]
      refine ⟨w, hvw_eq.subset, ?_⟩
      refine (vars_add_subset ℓ₂ ℓ₁).trans ?_
      rw [hvw_eq, h1]
      intro z hz
      rcases Finset.mem_union.mp hz with hz2 | hz1
      · exact hz2
      · rw [vars_C_mul α hα, vars_X, Finset.mem_singleton] at hz1
        subst hz1; exact Finset.mem_insert_self _ _

/-- Disjointness of pairs `{vx i, w i}` when `{L_x i, L_y i}` are linearly independent linear forms
with `(L_x i).vars ⊆ {vx i}` and `(L_y i).vars ⊆ {vx i, w i}`. -/
theorem pairwise_disjoint_pairs_of_linearIndep [DecidableEq σ] {n : ℕ}
    (hn : 2 ≤ n) (u v : Fin n → MvPolynomial σ F)
    (hli : LinearIndependent F (Sum.elim u v))
    (hu : ∀ i, IsLinearForm (u i)) (hv : ∀ i, IsLinearForm (v i))
    (vx w : Fin n → σ) (hux : ∀ i, (u i).vars ⊆ {vx i})
    (hvw : ∀ i, (v i).vars ⊆ {vx i, w i}) :
    ∀ i j : Fin n, i ≠ j → Disjoint ({vx i, w i} : Finset σ) ({vx j, w j} : Finset σ) := by
  classical
  let S : Finset σ := Finset.univ.biUnion fun i : Fin n ↦ ({vx i, w i} : Finset σ)
  let φ : MvPolynomial σ F →ₗ[F] (S → F) :=
    { toFun := fun p s ↦ p.coeff (Finsupp.single s.1 1)
      map_add' := fun p q ↦ by ext s; exact mvCoeff_add p q _
      map_smul' := fun c p ↦ by ext s; exact coeff_smul _ _ _ }
  have hliφ : LinearIndependent F (fun x : Fin n ⊕ Fin n ↦ φ (Sum.elim u v x)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let P : MvPolynomial σ F := ∑ x : Fin n ⊕ Fin n, g x • Sum.elim u v x
    have hP_lin : IsLinearForm P := by
      refine IsHomogeneous.sum _ _ _ fun x _ ↦ ?_
      have hx : IsLinearForm (Sum.elim u v x) := Sum.rec hu hv x
      simpa [smul_eq_C_mul] using isHomogeneous_C_mul hx (g x)
    have hP_vars : P.vars ⊆ S := by
      refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun x _ ↦ ?_)
      rw [smul_eq_C_mul]
      refine (vars_mul _ _).trans ?_
      rw [vars_C, Finset.empty_union]
      rcases x with i | i
      · exact (hux i).trans (fun z hz ↦ Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, by
            simp only [Finset.mem_singleton] at hz; subst hz; exact Finset.mem_insert_self _ _⟩)
      · exact (hvw i).trans (Finset.subset_biUnion_of_mem (fun i : Fin n ↦ ({vx i, w i} : Finset σ))
          (Finset.mem_univ i))
    have hP_zero : P = 0 := by
      obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars hP_lin
      rw [hsum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hcoef : P.coeff (Finsupp.single t 1) = 0 := by
        have hφP : φ P = 0 := by
          rw [show P = ∑ x : Fin n ⊕ Fin n, g x • Sum.elim u v x from rfl, map_sum]
          simpa [map_smul] using hg
        exact congrFun hφP ⟨t, hP_vars ht⟩
      rw [hcoef, map_zero, zero_mul]
    exact Fintype.linearIndependent_iff.mp hli g hP_zero
  have hcard_le : 2 * n ≤ S.card := by
    have h1 := hliφ.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_sum,
      Fintype.card_fin] at h1
    omega
  intro i j hij
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨z, hzi, hzj⟩ := hnd
  have hcov : S ⊆ ({vx i, w i} ∪ {vx j, w j}) ∪
      ((Finset.univ.erase i).erase j).biUnion (fun k ↦ ({vx k, w k} : Finset σ)) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨k, _, hxk⟩
    by_cases hki : k = i
    · subst hki; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxk)
    · by_cases hkj : k = j
      · subst hkj; exact Finset.mem_union_left _ (Finset.mem_union_right _ hxk)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, hxk⟩)
  have hpair_le : ({vx i, w i} ∪ {vx j, w j} : Finset σ).card ≤ 3 := by
    have h1 := Finset.card_union_add_card_inter ({vx i, w i} : Finset σ) {vx j, w j}
    have hpos : 1 ≤ ({vx i, w i} ∩ {vx j, w j} : Finset σ).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzi, hzj⟩⟩
    have hc1 : ({vx i, w i} : Finset σ).card ≤ 2 := Finset.card_le_two
    have hc2 : ({vx j, w j} : Finset σ).card ≤ 2 := Finset.card_le_two
    omega
  have hbi_le : (((Finset.univ.erase i).erase j).biUnion (fun k : Fin n ↦
      ({vx k, w k} : Finset σ))).card ≤ 2 * (n - 2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ _k ∈ (Finset.univ.erase i).erase j, ({vx _k, w _k} : Finset σ).card
        ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
      _ = ((Finset.univ.erase i).erase j).card * 2 := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 * (n - 2) := by
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin]
          omega
  have hscard : S.card ≤ 3 + 2 * (n - 2) :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hpair_le hbi_le))
  omega

/-- Subadditivity of sparsity. -/
theorem sparsity_add_le {σ R : Type*} [CommSemiring R] (f g : MvPolynomial σ R) :
    sparsity (f + g) ≤ sparsity f + sparsity g := by
  classical
  exact (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

/-- Subadditivity of sparsity for finite sums. -/
theorem sparsity_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    sparsity (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sparsity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sparsity_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity of sparsity over an integral domain. -/
theorem sparsity_mul_le {σ R : Type*} [CommRing R] [IsDomain R] (f g : MvPolynomial σ R) :
    sparsity (f * g) ≤ sparsity f * sparsity g := by
  classical
  calc sparsity (f * g)
      = sparsity ((∑ m ∈ f.support, monomial m (f.coeff m)) * g) := by
          rw [← f.as_sum]
    _ = sparsity (∑ m ∈ f.support, monomial m (f.coeff m) * g) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ m ∈ f.support, sparsity (monomial m (f.coeff m) * g) := sparsity_sum_le _ _
    _ = ∑ _m ∈ f.support, sparsity g := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          exact sparsity_monomial_mul m (mem_support_iff.mp hm) g
    _ = sparsity f * sparsity g := by simp [sparsity_spec, Finset.sum_const, smul_eq_mul]

/-- Any power of a single variable has sparsity at most `1`. -/
theorem sparsity_X_pow_le {σ R : Type*} [CommSemiring R] (v : σ) (d : ℕ) :
    sparsity ((X v : MvPolynomial σ R) ^ d) ≤ 1 := by
  classical
  rw [X_pow_eq_monomial, sparsity_spec]
  exact (Finset.card_le_card support_monomial_subset).trans (by simp)

/-- Helper: `List.getD` equals `List.getElem` when the index is in bounds. -/
theorem list_getD_eq_getElem {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

end GadgetHelpers

end Papers.lipics_icalp_2024_16
