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

public import Papers.lipics_icalp_2024_16.ETsparse

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse-Polynomial Compiler and Theorem 2 (Part 1)

This module provides the polynomial-time sparse compiler for non-homogeneous `ETsparse` and
`GapETsparse` reductions together with the proof of Theorem 2 (Part 1):

* `mulTermLists`, `litPowTerms`, and `compileETSparseAnyField` along with their exact evaluation
  identities (`SparsePoly.toMvPoly_mulTermLists`, `SparsePoly.toMvPoly_litPowTerms`,
  `compileETSparseAnyField_toMvPoly`) and `ComputableInPolyTime` instances.
* `etParamsPart1` and Theorem 2 (Part 1): `theorem2_part1_reducible` and `theorem2_part1`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

section CompilerAndTheorem2

/-- Multiply two sparse term lists term-by-term. -/
@[expose] def mulTermLists (t₁ t₂ : List (ℤ × List (ℕ × ℕ))) : List (ℤ × List (ℕ × ℕ)) :=
  t₁.flatMap fun p₁ ↦ t₂.map fun p₂ ↦ (p₁.1 * p₂.1, p₁.2 ++ p₂.2)

/-- Specification equation for `mulTermLists`. -/
theorem mulTermLists_spec (t₁ t₂ : List (ℤ × List (ℕ × ℕ))) :
    mulTermLists t₁ t₂ =
      t₁.flatMap fun p₁ ↦ t₂.map fun p₂ ↦ (p₁.1 * p₂.1, p₁.2 ++ p₂.2) := rfl

/-- Evaluating `mulTermLists t₁ t₂` multiplies the evaluated polynomials. -/
theorem SparsePoly.toMvPoly_mulTermLists (F : Type*) [CommRing F] (n : ℕ)
    (t₁ t₂ : List (ℤ × List (ℕ × ℕ))) :
    (SparsePoly.mk n (mulTermLists t₁ t₂)).toMvPoly F =
      (SparsePoly.mk n t₁).toMvPoly F * (SparsePoly.mk n t₂).toMvPoly F := by
  let evalT : ℤ × List (ℕ × ℕ) → MvPolynomial (Fin n) F := fun t ↦
    C (t.1 : F) * (t.2.map fun ve ↦ if h : ve.1 < n then X ⟨ve.1, h⟩ ^ ve.2 else 1).prod
  have heval_mul : ∀ p₁ p₂ : ℤ × List (ℕ × ℕ),
      evalT (p₁.1 * p₂.1, p₁.2 ++ p₂.2) = evalT p₁ * evalT p₂ := by
    intro p₁ p₂
    dsimp only [evalT]
    rw [Int.cast_mul, map_mul, List.map_append, List.prod_append]
    ring
  induction t₁ with
  | nil => simp [mulTermLists, SparsePoly.toMvPoly_spec]
  | cons p₁ t₁ ih =>
    have hcons : mulTermLists (p₁ :: t₁) t₂ =
        (t₂.map fun p₂ ↦ (p₁.1 * p₂.1, p₁.2 ++ p₂.2)) ++ mulTermLists t₁ t₂ := by
      simp [mulTermLists, List.flatMap_cons]
    rw [hcons, SparsePoly.toMvPoly_append, ih]
    simp_rw [SparsePoly.toMvPoly_spec]
    rw [List.map_cons, List.sum_cons, add_mul]
    congr 1
    clear ih hcons
    induction t₂ with
    | nil => simp
    | cons p₂ t₂ ih2 =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [← ih2]
      congr 1
      simpa [evalT] using heval_mul p₁ p₂

/-- Binomial expansion terms for `(y_var + pol * x_var) ^ d`. -/
@[expose] def litPowTerms (yVar xVar d : ℕ) (pol : Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if pol then
    (List.range (d + 1)).map fun j ↦ ((Nat.choose d j : ℤ), [(yVar, j), (xVar, d - j)])
  else
    [(1, [(yVar, d)])]

/-- Evaluating `litPowTerms` matches `(X y + C (literalCoeff F pol) * X x) ^ d`. -/
theorem SparsePoly.toMvPoly_litPowTerms (F : Type*) [CommRing F] {n yVar xVar d : ℕ}
    (hy : yVar < n) (hx : xVar < n) (pol : Bool) :
    (SparsePoly.mk n (litPowTerms yVar xVar d pol)).toMvPoly F =
      (X ⟨yVar, hy⟩ + C (literalCoeff F pol) * X ⟨xVar, hx⟩) ^ d := by
  have hsum_range : ∀ (m : ℕ) (f : ℕ → MvPolynomial (Fin n) F),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  cases pol
  · simp [litPowTerms, literalCoeff_spec, SparsePoly.toMvPoly_spec, hy]
  · dsimp only [litPowTerms]
    rw [SparsePoly.toMvPoly_spec]
    simp only [↓reduceIte, List.map_map, literalCoeff_spec, add_pow, Function.comp_def,
      Int.cast_natCast, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hy, hx, ↓reduceDIte]
    rw [hsum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_one, one_mul, C_eq_natCast]; ring

/-- Unary `ETsparse` parameters equivalence for Turing-machine encoding. -/
@[expose] def etParamsEquiv : ETSparseParams ≃ ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun p := (p.d1, p.d2, p.d3, p.d4, p.dTop)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Specification equation for `etParamsEquiv.symm`. -/
theorem etParamsEquiv_symm_spec (q : ℕ × ℕ × ℕ × ℕ × ℕ) :
    etParamsEquiv.symm q = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩ := rfl

/-- Unary encoding of `ETSparseParams`. -/
@[expose] def encETSparseParams : ETSparseParams ↪ List Bool :=
  etParamsEquiv.toEmbedding.trans
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))

/-- Specification equation for `encETSparseParams`. -/
theorem encETSparseParams_spec (p : ETSparseParams) :
    encETSparseParams p =
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        (etParamsEquiv p) := rfl

/-! Framing helpers for `Normalized3CNF`, `Clause3`, `ETSparseParams`, and `SparsePoly`. -/
section FramingAccessors

@[fun_prop]
theorem computableInPolyTime_numVars :
    ComputableInPolyTime Normalized3CNF.numVars encNormalized3CNF encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encClause3)).comp
    (ComputableInPolyTime.of_eq (f := Normalized3CNF.equivProd) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_clauses :
    ComputableInPolyTime Normalized3CNF.clauses encNormalized3CNF (encList encClause3) :=
  (ComputableInPolyTime.snd encUnary (encList encClause3)).comp
    (ComputableInPolyTime.of_eq (f := Normalized3CNF.equivProd) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_clause_l1 :
    ComputableInPolyTime Clause3.l1 encClause3 (encPair encUnary encBool) :=
  (ComputableInPolyTime.fst (encPair encUnary encBool)
      (encPair (encPair encUnary encBool) (encPair encUnary encBool))).comp
    (ComputableInPolyTime.of_eq (f := Clause3.equivTuple) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_clause_l2 :
    ComputableInPolyTime Clause3.l2 encClause3 (encPair encUnary encBool) :=
  ((ComputableInPolyTime.fst (encPair encUnary encBool) (encPair encUnary encBool)).comp
    (ComputableInPolyTime.snd (encPair encUnary encBool)
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)))).comp
    (ComputableInPolyTime.of_eq (f := Clause3.equivTuple) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_clause_l3 :
    ComputableInPolyTime Clause3.l3 encClause3 (encPair encUnary encBool) :=
  ((ComputableInPolyTime.snd (encPair encUnary encBool) (encPair encUnary encBool)).comp
    (ComputableInPolyTime.snd (encPair encUnary encBool)
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)))).comp
    (ComputableInPolyTime.of_eq (f := Clause3.equivTuple) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_etParams_d1 :
    ComputableInPolyTime ETSparseParams.d1 encETSparseParams encUnary :=
  (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))).comp
    (ComputableInPolyTime.of_eq (f := etParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_etParams_d2 :
    ComputableInPolyTime ETSparseParams.d2 encETSparseParams encUnary :=
  ((ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encUnary encUnary))).comp
    (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))).comp
    (ComputableInPolyTime.of_eq (f := etParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_etParams_d3 :
    ComputableInPolyTime ETSparseParams.d3 encETSparseParams encUnary :=
  ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp
      (ComputableInPolyTime.snd encUnary
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))).comp
    (ComputableInPolyTime.of_eq (f := etParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_etParams_d4 :
    ComputableInPolyTime ETSparseParams.d4 encETSparseParams encUnary :=
  ((ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp
        (ComputableInPolyTime.snd encUnary
          (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))).comp
    (ComputableInPolyTime.of_eq (f := etParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_etParams_dTop :
    ComputableInPolyTime ETSparseParams.dTop encETSparseParams encUnary :=
  ((ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp
        (ComputableInPolyTime.snd encUnary
          (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))).comp
    (ComputableInPolyTime.of_eq (f := etParamsEquiv) fun _ ↦ rfl)

@[fun_prop]
theorem computableInPolyTime_unaryToNat :
    ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encNat :=
  (ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.intBin_natCast_unary).of_enc_eq
    fun n ↦ by simp

/-- Encoding of unary-exponent term lists. -/
abbrev encTermListUnary : List (ℤ × List (ℕ × ℕ)) ↪ List Bool :=
  encList (encPair encIntBin (encList (encPair encUnary encUnary)))

@[fun_prop]
theorem computableInPolyTime_litPowTerms {α : Type} {input : α ↪ List Bool}
    {yVar xVar d : α → ℕ} {pol : α → Bool}
    (hy : ComputableInPolyTime yVar input encUnary)
    (hx : ComputableInPolyTime xVar input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hpol : ComputableInPolyTime pol input encBool) :
    ComputableInPolyTime (fun a ↦ litPowTerms (yVar a) (xVar a) (d a) (pol a))
      input encTermListUnary := by
  have hthen : ComputableInPolyTime
      (fun a ↦ (List.range (d a + 1)).map fun j ↦
        ((Nat.choose (d a) j : ℤ), [(yVar a, j), (xVar a, d a - j)]))
      input encTermListUnary := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hcoeff : ComputableInPolyTime
        (fun p : α × ℕ ↦ (Nat.choose (d p.1) p.2 : ℤ)) (encPair input encUnary) encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop))
    have hexps : ComputableInPolyTime
        (fun p : α × ℕ ↦ [(yVar p.1, p.2), (xVar p.1, d p.1 - p.2)])
        (encPair input encUnary) (encList (encPair encUnary encUnary)) := by
      have h1 : ComputableInPolyTime (fun p : α × ℕ ↦ (yVar p.1, p.2))
          (encPair input encUnary) (encPair encUnary encUnary) := by fun_prop
      have h2 : ComputableInPolyTime (fun p : α × ℕ ↦ (xVar p.1, d p.1 - p.2))
          (encPair input encUnary) (encPair encUnary encUnary) := by fun_prop
      exact ComputableInPolyTime.cons' h1
        (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const []))
    exact hcoeff.prod hexps
  have helse : ComputableInPolyTime (fun a ↦ [((1 : ℤ), [(yVar a, d a)])])
      input encTermListUnary := by
    have ht : ComputableInPolyTime (fun a ↦ ((1 : ℤ), [(yVar a, d a)])) input
        (encPair encIntBin (encList (encPair encUnary encUnary))) := by
      have h1 : ComputableInPolyTime (fun _ : α ↦ (1 : ℤ)) input encIntBin :=
        ComputableInPolyTime.const 1
      have h2 : ComputableInPolyTime (fun a ↦ [(yVar a, d a)]) input
          (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.cons' (hy.prod hd) (ComputableInPolyTime.const [])
      exact h1.prod h2
    exact ComputableInPolyTime.cons' ht (ComputableInPolyTime.const [])
  exact (ComputableInPolyTime.ite' hpol hthen helse).of_enc_eq fun a ↦ by
    unfold litPowTerms
    cases h : pol a <;> simp

@[fun_prop]
theorem computableInPolyTime_mulTermLists {α : Type} {input : α ↪ List Bool}
    {f₁ f₂ : α → List (ℤ × List (ℕ × ℕ))}
    (hf₁ : ComputableInPolyTime f₁ input encTermListUnary)
    (hf₂ : ComputableInPolyTime f₂ input encTermListUnary) :
    ComputableInPolyTime (fun a ↦ mulTermLists (f₁ a) (f₂ a)) input encTermListUnary := by
  unfold mulTermLists
  refine ComputableInPolyTime.flatMapWithInput hf₁ ?_
  have hf₂' : ComputableInPolyTime (fun q : α × (ℤ × List (ℕ × ℕ)) ↦ f₂ q.1)
      (encPair input (encPair encIntBin (encList (encPair encUnary encUnary)))) encTermListUnary :=
    hf₂.comp (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hf₂' ?_
  have hc : ComputableInPolyTime
      (fun r : (α × (ℤ × List (ℕ × ℕ))) × (ℤ × List (ℕ × ℕ)) ↦ r.1.2.1 * r.2.1)
      (encPair (encPair input (encPair encIntBin (encList (encPair encUnary encUnary))))
        (encPair encIntBin (encList (encPair encUnary encUnary)))) encIntBin :=
    ComputableInPolyTime.intBin_mul' (by fun_prop) (by fun_prop)
  have he : ComputableInPolyTime
      (fun r : (α × (ℤ × List (ℕ × ℕ))) × (ℤ × List (ℕ × ℕ)) ↦ r.1.2.2 ++ r.2.2)
      (encPair (encPair input (encPair encIntBin (encList (encPair encUnary encUnary))))
        (encPair encIntBin (encList (encPair encUnary encUnary))))
      (encList (encPair encUnary encUnary)) := by fun_prop
  exact hc.prod he

end FramingAccessors

/-- Compile `(ψ, par)` into a `SparsePoly` representing `etSparsePolyAnyField F ψ par`. -/
@[expose] def compileETSparseAnyField (ψ : Normalized3CNF) (par : ETSparseParams) : SparsePoly :=
  let n := ψ.numVars
  let varTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range n).flatMap fun i ↦
      [((1 : ℤ), [(0, (3 * i + 2) * par.d1), (1 + i, par.d2)]),
       ((1 : ℤ), [(0, (3 * i + 3) * par.d1), (1 + n + i, par.d3)])] ++
      ((List.range (par.d3 + 1)).map fun j ↦
        ((Nat.choose par.d3 j : ℤ),
          [(0, (3 * i + 4) * par.d1), (1 + n + i, j), (1 + i, par.d3 - j)]))
  let clauseTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range ψ.clauses.length).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litPowTerms (1 + n + min c.l1.1 (n - 1)) (1 + min c.l1.1 (n - 1)) par.d4 c.l1.2
      let l2 := litPowTerms (1 + n + min c.l2.1 (n - 1)) (1 + min c.l2.1 (n - 1)) par.d4 c.l2.2
      let l3 := litPowTerms (1 + n + min c.l3.1 (n - 1)) (1 + min c.l3.1 (n - 1)) par.d4 c.l3.2
      mulTermLists [((1 : ℤ), [(0, (3 * n + k + 2) * par.d1)])]
        (mulTermLists (mulTermLists l1 l2) l3)
  ⟨2 * n + 1, [((1 : ℤ), [(0, par.dTop)])] ++ varTerms ++ clauseTerms⟩

/-- Exact evaluation theorem: `(compileETSparseAnyField ψ par).toMvPoly F` equals
`etSparsePolyAnyField F ψ par` when `1 ≤ ψ.numVars`. -/
theorem compileETSparseAnyField_toMvPoly (F : Type*) [CommRing F] {ψ : Normalized3CNF}
    (hn : 1 ≤ ψ.numVars) (par : ETSparseParams) :
    (compileETSparseAnyField ψ par).toMvPoly F = etSparsePolyAnyField F ψ par := by
  have hsum_range : ∀ (m : ℕ) (f : ℕ → MvPolynomial (Fin (2 * ψ.numVars + 1)) F),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  have hsum_fin : ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin (2 * ψ.numVars + 1)) F),
      (∑ i : Fin m, f i) = ∑ i ∈ Finset.range m, if h : i < m then f ⟨i, h⟩ else 0 := by
    intro m f
    trans (∑ i : Fin m, if h : (i : ℕ) < m then f ⟨i.1, h⟩ else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    · exact Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < m then f ⟨i, h⟩ else 0) m
  have hflatMap : ∀ {α : Type} (l : List α) (g : α → List (ℤ × List (ℕ × ℕ))),
      (SparsePoly.mk (2 * ψ.numVars + 1) (l.flatMap g)).toMvPoly F =
        (l.map fun x ↦ (SparsePoly.mk (2 * ψ.numVars + 1) (g x)).toMvPoly F).sum := by
    intro α l g
    induction l with
    | nil => simp [SparsePoly.toMvPoly_spec]
    | cons a l ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPoly_append, ih, List.map_cons, List.sum_cons]
  dsimp only [compileETSparseAnyField]
  rw [SparsePoly.toMvPoly_append, SparsePoly.toMvPoly_append]
  have htop : (SparsePoly.mk (2 * ψ.numVars + 1) [((1 : ℤ), [(0, par.dTop)])]).toMvPoly F =
      X (etVarX0 ψ.numVars) ^ par.dTop := by
    simp [SparsePoly.toMvPoly_spec, etVarX0_spec]
  have hvar : (SparsePoly.mk (2 * ψ.numVars + 1) ((List.range ψ.numVars).flatMap fun i ↦
      [((1 : ℤ), [(0, (3 * i + 2) * par.d1), (1 + i, par.d2)]),
       ((1 : ℤ), [(0, (3 * i + 3) * par.d1), (1 + ψ.numVars + i, par.d3)])] ++
      ((List.range (par.d3 + 1)).map fun j ↦
        ((Nat.choose par.d3 j : ℤ),
          [(0, (3 * i + 4) * par.d1), (1 + ψ.numVars + i, j), (1 + i, par.d3 - j)])))).toMvPoly F =
      ∑ i : Fin ψ.numVars,
        (etQ1 F ψ.numVars par i + etQ2 F ψ.numVars par i + etQ3 F ψ.numVars par i) := by
    rw [hflatMap, hsum_range, hsum_fin]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    rw [SparsePoly.toMvPoly_append]
    have hq12 : (SparsePoly.mk (2 * ψ.numVars + 1)
        [((1 : ℤ), [(0, (3 * i + 2) * par.d1), (1 + i, par.d2)]),
         ((1 : ℤ), [(0, (3 * i + 3) * par.d1), (1 + ψ.numVars + i, par.d3)])]).toMvPoly F =
        etQ1 F ψ.numVars par ⟨i, hi⟩ + etQ2 F ψ.numVars par ⟨i, hi⟩ := by
      have hx0 : 0 < 2 * ψ.numVars + 1 := by omega
      have hxi : 1 + i < 2 * ψ.numVars + 1 := by omega
      have hyi : 1 + ψ.numVars + i < 2 * ψ.numVars + 1 := by omega
      rw [SparsePoly.toMvPoly_spec, etQ1_spec, etQ2_spec, etVarX0_spec, etVarX_spec, etVarY_spec]
      simp only [hx0, hxi, hyi, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_one, map_one, one_mul, mul_one,
        add_zero]
    have hq3 : (SparsePoly.mk (2 * ψ.numVars + 1)
        ((List.range (par.d3 + 1)).map fun j ↦
          ((Nat.choose par.d3 j : ℤ),
            [(0, (3 * i + 4) * par.d1), (1 + ψ.numVars + i, j), (1 + i, par.d3 - j)]))).toMvPoly F =
        etQ3 F ψ.numVars par ⟨i, hi⟩ := by
      have hx0 : 0 < 2 * ψ.numVars + 1 := by omega
      have hxi : 1 + i < 2 * ψ.numVars + 1 := by omega
      have hyi : 1 + ψ.numVars + i < 2 * ψ.numVars + 1 := by omega
      rw [SparsePoly.toMvPoly_spec, List.map_map]
      simp only [Function.comp_def, Int.cast_natCast, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hx0, hxi, hyi, ↓reduceDIte]
      rw [hsum_range, etQ3_spec, etVarX0_spec, etVarX_spec, etVarY_spec]
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [C_eq_natCast]; ring
    rw [hq12, hq3, add_assoc]
  have hcl : (SparsePoly.mk (2 * ψ.numVars + 1) ((List.range ψ.clauses.length).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litPowTerms (1 + ψ.numVars + min c.l1.1 (ψ.numVars - 1))
        (1 + min c.l1.1 (ψ.numVars - 1)) par.d4 c.l1.2
      let l2 := litPowTerms (1 + ψ.numVars + min c.l2.1 (ψ.numVars - 1))
        (1 + min c.l2.1 (ψ.numVars - 1)) par.d4 c.l2.2
      let l3 := litPowTerms (1 + ψ.numVars + min c.l3.1 (ψ.numVars - 1))
        (1 + min c.l3.1 (ψ.numVars - 1)) par.d4 c.l3.2
      mulTermLists [((1 : ℤ), [(0, (3 * ψ.numVars + k + 2) * par.d1)])]
        (mulTermLists (mulTermLists l1 l2) l3))).toMvPoly F =
      ∑ k ∈ Finset.range ψ.clauses.length,
        etClausePoly F ψ.numVars par k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) := by
    rw [hflatMap, hsum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [etClausePoly_spec]
    split_ifs with hn0
    · exfalso; omega
    · rw [SparsePoly.toMvPoly_mulTermLists,
        SparsePoly.toMvPoly_mulTermLists, SparsePoly.toMvPoly_mulTermLists]
      have hx0 : (SparsePoly.mk (2 * ψ.numVars + 1)
          [((1 : ℤ), [(0, (3 * ψ.numVars + k + 2) * par.d1)])]).toMvPoly F =
          X (etVarX0 ψ.numVars) ^ ((3 * ψ.numVars + k + 2) * par.d1) := by
        simp [SparsePoly.toMvPoly_spec, etVarX0_spec]
      have hl1 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 1)
        (yVar := 1 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.1
          (ψ.numVars - 1))
        (xVar := 1 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l1.2
      have hl2 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 1)
        (yVar := 1 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.1
          (ψ.numVars - 1))
        (xVar := 1 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l2.2
      have hl3 := SparsePoly.toMvPoly_litPowTerms F (n := 2 * ψ.numVars + 1)
        (yVar := 1 + ψ.numVars + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.1
          (ψ.numVars - 1))
        (xVar := 1 + min (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.1
          (ψ.numVars - 1))
        (d := par.d4) (by omega) (by omega)
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).l3.2
      rw [hx0, hl1, hl2, hl3]
      rfl
  rw [htop, hvar, hcl]
  rfl

/-- `compileETSparseAnyField` is computable in polynomial time with unary exponents. -/
@[fun_prop]
theorem computableInPolyTime_compileETSparseAnyField :
    ComputableInPolyTime (fun q : Normalized3CNF × ETSparseParams ↦ compileETSparseAnyField q.1 q.2)
      (encPair encNormalized3CNF encETSparseParams) encSparsePolyUnary := by
  let encIn := encPair encNormalized3CNF encETSparseParams
  have hvar : ComputableInPolyTime
      (fun q : Normalized3CNF × ETSparseParams ↦
        (List.range q.1.numVars).flatMap fun i ↦
          [((1 : ℤ), [(0, (3 * i + 2) * q.2.d1), (1 + i, q.2.d2)]),
           ((1 : ℤ), [(0, (3 * i + 3) * q.2.d1), (1 + q.1.numVars + i, q.2.d3)])] ++
          ((List.range (q.2.d3 + 1)).map fun j ↦
            ((Nat.choose q.2.d3 j : ℤ),
              [(0, (3 * i + 4) * q.2.d1), (1 + q.1.numVars + i, j), (1 + i, q.2.d3 - j)])))
      encIn encTermListUnary := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have h12 : ComputableInPolyTime
        (fun qi : (Normalized3CNF × ETSparseParams) × ℕ ↦
          [((1 : ℤ), [(0, (3 * qi.2 + 2) * qi.1.2.d1), (1 + qi.2, qi.1.2.d2)]),
           ((1 : ℤ), [(0, (3 * qi.2 + 3) * qi.1.2.d1), (1 + qi.1.1.numVars + qi.2, qi.1.2.d3)])])
        (encPair encIn encUnary) encTermListUnary := by fun_prop
    have h3 : ComputableInPolyTime
        (fun qi : (Normalized3CNF × ETSparseParams) × ℕ ↦
          (List.range (qi.1.2.d3 + 1)).map fun j ↦
            ((Nat.choose qi.1.2.d3 j : ℤ),
              [(0, (3 * qi.2 + 4) * qi.1.2.d1), (1 + qi.1.1.numVars + qi.2, j),
                (1 + qi.2, qi.1.2.d3 - j)]))
        (encPair encIn encUnary) encTermListUnary := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hc : ComputableInPolyTime
          (fun p : ((Normalized3CNF × ETSparseParams) × ℕ) × ℕ ↦
            (Nat.choose p.1.1.2.d3 p.2 : ℤ))
          (encPair (encPair encIn encUnary) encUnary) encIntBin :=
        ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.binary_choose' (by fun_prop) (by fun_prop))
      exact hc.prod (by fun_prop)
    exact ComputableInPolyTime.listAppend' h12 h3
  have hcl : ComputableInPolyTime
      (fun q : Normalized3CNF × ETSparseParams ↦
        (List.range q.1.clauses.length).flatMap fun k ↦
          let c := q.1.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
          let l1 := litPowTerms (1 + q.1.numVars + min c.l1.1 (q.1.numVars - 1))
            (1 + min c.l1.1 (q.1.numVars - 1)) q.2.d4 c.l1.2
          let l2 := litPowTerms (1 + q.1.numVars + min c.l2.1 (q.1.numVars - 1))
            (1 + min c.l2.1 (q.1.numVars - 1)) q.2.d4 c.l2.2
          let l3 := litPowTerms (1 + q.1.numVars + min c.l3.1 (q.1.numVars - 1))
            (1 + min c.l3.1 (q.1.numVars - 1)) q.2.d4 c.l3.2
          mulTermLists [((1 : ℤ), [(0, (3 * q.1.numVars + k + 2) * q.2.d1)])]
            (mulTermLists (mulTermLists l1 l2) l3))
      encIn encTermListUnary := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hclauses : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦ qk.1.1.clauses)
        (encPair encIn encUnary) (encList encClause3) := by fun_prop
    have hk : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦ qk.2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hc : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
          qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
        (encPair encIn encUnary) encClause3 :=
      ComputableInPolyTime.listGetDWithInput hclauses hk
        (⟨(0, false), (0, false), (0, false)⟩ : Clause3)
    have hnv : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦ qk.1.1.numVars)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hd4 : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦ qk.1.2.d4)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hlit : ∀ (proj : Clause3 → ℕ × Bool),
        ComputableInPolyTime proj encClause3 (encPair encUnary encBool) →
        ComputableInPolyTime
          (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
            let l := proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
            litPowTerms (1 + qk.1.1.numVars + min l.1 (qk.1.1.numVars - 1))
              (1 + min l.1 (qk.1.1.numVars - 1)) qk.1.2.d4 l.2)
          (encPair encIn encUnary) encTermListUnary := by
      intro proj hproj
      have hl : ComputableInPolyTime
          (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
            proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩))
          (encPair encIn encUnary) (encPair encUnary encBool) := hproj.comp hc
      have hv : ComputableInPolyTime
          (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
            (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1)
          (encPair encIn encUnary) encUnary :=
        (ComputableInPolyTime.fst encUnary encBool).comp hl
      have hpol : ComputableInPolyTime
          (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
            (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).2)
          (encPair encIn encUnary) encBool :=
        (ComputableInPolyTime.snd encUnary encBool).comp hl
      have hmin : ComputableInPolyTime
          (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
            min (proj (qk.1.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1
              (qk.1.1.numVars - 1))
          (encPair encIn encUnary) encUnary :=
        ComputableInPolyTime.unary_min' hv (by fun_prop)
      exact computableInPolyTime_litPowTerms (by fun_prop) (by fun_prop) hd4 hpol
    have hl1 := hlit Clause3.l1 computableInPolyTime_clause_l1
    have hl2 := hlit Clause3.l2 computableInPolyTime_clause_l2
    have hl3 := hlit Clause3.l3 computableInPolyTime_clause_l3
    have hx0 : ComputableInPolyTime
        (fun qk : (Normalized3CNF × ETSparseParams) × ℕ ↦
          [((1 : ℤ), [(0, (3 * qk.1.1.numVars + qk.2 + 2) * qk.1.2.d1)])])
        (encPair encIn encUnary) encTermListUnary := by fun_prop
    exact computableInPolyTime_mulTermLists hx0 (computableInPolyTime_mulTermLists
      (computableInPolyTime_mulTermLists hl1 hl2) hl3)
  have htop : ComputableInPolyTime
      (fun q : Normalized3CNF × ETSparseParams ↦ [((1 : ℤ), [(0, q.2.dTop)])])
      encIn encTermListUnary := by fun_prop
  have hterms : ComputableInPolyTime
      (fun q : Normalized3CNF × ETSparseParams ↦
        (compileETSparseAnyField q.1 q.2).terms)
      encIn encTermListUnary :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htop hvar) hcl
  have hmk : ComputableInPolyTime
      (fun q : Normalized3CNF × ETSparseParams ↦
        (2 * q.1.numVars + 1, (compileETSparseAnyField q.1 q.2).terms))
      encIn (encPair encUnary encTermListUnary) :=
    (by fun_prop : ComputableInPolyTime (fun q : Normalized3CNF × ETSparseParams ↦
      2 * q.1.numVars + 1) encIn encUnary).prod hterms
  exact ((ComputableInPolyTime.of_eq (f := SparsePoly.equivProd.symm)
    fun _ ↦ by simp [encSparsePolyUnary_spec, SparsePoly.equivProd_symm_spec]).comp hmk).of_enc_eq
    fun _ ↦ rfl

/-- Parameter selection for Theorem 2 Part 1 (non-homogeneous `ETsparse` over any field). -/
@[expose] def etParamsPart1 (p : ℕ) (ψ : Normalized3CNF) : ETSparseParams :=
  let d4 := nextPowSubOne p ψ.clauses.length
  let d3 := nextPowSubOne p (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  let d2 := nextPowSubOne p (2 * d3)
  let s := 1 + ψ.numVars * (d3 + 3) + ψ.clauses.length * (d4 + 1) ^ 2
  let d1 := max (d2 + 1) s
  let dTop := nextPowSubOne p ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 + (s + 1))
  ⟨d1, d2, d3, d4, dTop⟩

/-- `etParamsPart1 (ringChar F) ψ` satisfies `ValidETSparseParams F ψ _ (etTargetSparsity ψ _ + 1)`
whenever `1 ≤ ψ.clauses.length`. -/
theorem etParamsPart1_valid (F : Type*) [Field F] {ψ : Normalized3CNF}
    (hm : 1 ≤ ψ.clauses.length) :
    ValidETSparseParams F ψ (etParamsPart1 (ringChar F) ψ)
      (etTargetSparsity ψ (etParamsPart1 (ringChar F) ψ) + 1) := by
  let d4 := nextPowSubOne (ringChar F) ψ.clauses.length
  let d3 := nextPowSubOne (ringChar F) (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  let d2 := nextPowSubOne (ringChar F) (2 * d3)
  let s := 1 + ψ.numVars * (d3 + 3) + ψ.clauses.length * (d4 + 1) ^ 2
  let d1 := max (d2 + 1) s
  let dTop := nextPowSubOne (ringChar F)
    ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 + (s + 1))
  have h4 := nextPowSubOne_spec F ψ.clauses.length
  have h3 := nextPowSubOne_spec F (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  have h2 := nextPowSubOne_spec F (2 * d3)
  have htop := nextPowSubOne_spec F
    ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 + (s + 1))
  have hd4 : 1 ≤ d4 := by have := h4.1; omega
  have hsq : ψ.clauses.length * (d4 + 1) ^ 2 + 1 ≥ (d4 + 1) ^ 2 + 1 := by
    have hmul : 1 * (d4 + 1) ^ 2 ≤ ψ.clauses.length * (d4 + 1) ^ 2 := Nat.mul_le_mul_right _ hm
    omega
  have h34 : 3 * d4 + 1 ≤ d3 := by nlinarith [h3.1]
  have hd2_lt_d1 : d2 + 1 ≤ d1 := le_max_left _ _
  have hd3_lt_d1 : d3 + 1 ≤ d1 := by have := h2.1; omega
  have h34_lt_d1 : 3 * d4 + 1 ≤ d1 := by omega
  refine ⟨h4.2, h3.2, h2.2, htop.2, hd2_lt_d1, hd3_lt_d1, h34_lt_d1, h2.1, h3.1, h4.1, ?_, ?_⟩
  · exact Nat.succ_pos _
  · have hrest_eq : etRestMaxDeg ψ (etParamsPart1 (ringChar F) ψ) =
        (3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 := rfl
    have hsp_eq : etTargetSparsity ψ (etParamsPart1 (ringChar F) ψ) = s := rfl
    rw [hrest_eq, hsp_eq]
    exact htop.1

/-- `etParamsPart1 p` is computable in polynomial time from `encNormalized3CNF` to
`encETSparseParams`. -/
@[fun_prop]
theorem computableInPolyTime_etParamsPart1 (p : ℕ) :
    ComputableInPolyTime (etParamsPart1 p) encNormalized3CNF encETSparseParams := by
  have hd4 : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ nextPowSubOne p ψ.clauses.length)
      encNormalized3CNF encUnary := by fun_prop
  have hd3 : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      nextPowSubOne p (ψ.clauses.length * (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1))
      encNormalized3CNF encUnary := by fun_prop
  have hd2 : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      nextPowSubOne p (2 * nextPowSubOne p (ψ.clauses.length *
        (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1)))
      encNormalized3CNF encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      1 + ψ.numVars * (nextPowSubOne p (ψ.clauses.length *
        (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1) + 3) +
        ψ.clauses.length * (nextPowSubOne p ψ.clauses.length + 1) ^ 2)
      encNormalized3CNF encUnary := by fun_prop
  have hd1_val : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      max (nextPowSubOne p (2 * nextPowSubOne p (ψ.clauses.length *
          (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1)) + 1)
        (1 + ψ.numVars * (nextPowSubOne p (ψ.clauses.length *
          (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1) + 3) +
          ψ.clauses.length * (nextPowSubOne p ψ.clauses.length + 1) ^ 2))
      encNormalized3CNF encUnary :=
    ComputableInPolyTime.unary_max' (by fun_prop) hs
  have hd1 : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (etParamsPart1 p ψ).d1)
      encNormalized3CNF encUnary :=
    hd1_val.of_enc_eq fun ψ ↦ rfl
  have hdTop : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (etParamsPart1 p ψ).dTop)
      encNormalized3CNF encUnary := by
    have harg : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
        nextPowSubOne p ((3 * ψ.numVars + ψ.clauses.length + 1) * (etParamsPart1 p ψ).d1 +
          3 * nextPowSubOne p ψ.clauses.length +
          (1 + ψ.numVars * (nextPowSubOne p (ψ.clauses.length *
            (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1) + 3) +
            ψ.clauses.length * (nextPowSubOne p ψ.clauses.length + 1) ^ 2 + 1)))
        encNormalized3CNF encUnary := by fun_prop
    exact harg.of_enc_eq fun ψ ↦ rfl
  have htup : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      ((etParamsPart1 p ψ).d1, (etParamsPart1 p ψ).d2, (etParamsPart1 p ψ).d3,
        (etParamsPart1 p ψ).d4, (etParamsPart1 p ψ).dTop))
      encNormalized3CNF
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) :=
    hd1.prod (hd2.prod (hd3.prod (hd4.prod hdTop)))
  exact (ComputableInPolyTime.of_eq (f := etParamsEquiv.symm)
    fun _ ↦ by simp [encETSparseParams, etParamsEquiv]).comp htup

/-- Theorem 2 (Part 1), reduction form: `ThreeSAT` reduces in polynomial time to `ETsparse F`
for every field `F` (with affine translations allowed). -/
theorem theorem2_part1_reducible (F : Type*) [Field F] :
    PolyTimeReducible encCNF encETsparse ThreeSAT (ETsparse F) := by
  refine polyTimeReducible_ThreeSAT_EUThreeSAT.trans ⟨fun φ ↦
      let ψ := normalize3CNF 3 φ
      let par := etParamsPart1 (ringChar F) ψ
      (compileETSparseAnyField ψ par, etTargetSparsity ψ par), ?_, ?_⟩
  · have hnorm : ComputableInPolyTime (normalize3CNF 3) encCNF encNormalized3CNF := by fun_prop
    have hpoly : ComputableInPolyTime (fun φ ↦
        compileETSparseAnyField (normalize3CNF 3 φ)
          (etParamsPart1 (ringChar F) (normalize3CNF 3 φ)))
        encCNF encSparsePolyUnary :=
      computableInPolyTime_compileETSparseAnyField.comp
        (hnorm.prod ((computableInPolyTime_etParamsPart1 (ringChar F)).comp hnorm))
    have hs_unary : ComputableInPolyTime (fun φ ↦
        etTargetSparsity (normalize3CNF 3 φ) (etParamsPart1 (ringChar F) (normalize3CNF 3 φ)))
        encCNF encUnary := by
      simp_rw [etTargetSparsity_spec]; fun_prop
    exact hpoly.prod (computableInPolyTime_unaryToNat.comp hs_unary)
  · intro φ
    let ψ := normalize3CNF 3 φ
    let par := etParamsPart1 (ringChar F) ψ
    have hwf : ψ.WellFormed 3 := normalize3CNF_wellFormed 3 φ
    have hsatisf_iff : ψ.Satisfiable ↔ φ ∈ EUThreeSAT := normalize3CNF_satisfiable_iff 3 φ
    change φ ∈ EUThreeSAT ↔ _
    rw [← hsatisf_iff]
    dsimp only
    change ψ.Satisfiable ↔ (compileETSparseAnyField ψ par, etTargetSparsity ψ par) ∈ ETsparse F
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨etForwardMatrix F ψ.numVars u, 0, ?_⟩
      rw [compileETSparseAnyField_toMvPoly F (by have := hwf.2.1; omega) par]
      exact etSparsePolyAnyField_forward F hwf hu
    · rintro ⟨A, b, hsp⟩
      rw [compileETSparseAnyField_toMvPoly F (by have := hwf.2.1; omega) par] at hsp
      have hv : ValidETSparseParams F ψ par (etTargetSparsity ψ par + 1) :=
        etParamsPart1_valid F hwf.2.2.1
      have hn : 3 ≤ ψ.numVars := hwf.2.1
      have htri := etSparsePolyAnyField_reverse_trichotomy F hwf hv A b
      rcases htri with h1 | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨u, _, hu⟩
      · exact absurd (h1.trans hsp) (by omega)
      · have : etTargetSparsity ψ par + 1 ≤
            1 + (ψ.numVars - 1) * (par.d3 + 3) + (par.d2 + 3) := by
          rw [etTargetSparsity_spec]
          have h23 : 2 * par.d3 ≤ par.d2 := hv.two_d3_le_d2
          have h3ge : ψ.clauses.length * (par.d4 + 1) ^ 2 + 1 ≤ par.d3 := hv.d3_ge
          have hmul : ψ.numVars * (par.d3 + 3) = (ψ.numVars - 1) * (par.d3 + 3) + (par.d3 + 3) := by
            cases hn : ψ.numVars
            · omega
            · rw [Nat.succ_sub_one, Nat.succ_mul]
          omega
        exact absurd (this.trans h2 |>.trans hsp) (by omega)
      · have : etTargetSparsity ψ par + 1 ≤
            1 + (ψ.numVars - 1) * (par.d3 + 3) + (2 * par.d3 + 3) := by
          rw [etTargetSparsity_spec]
          have h3ge : ψ.clauses.length * (par.d4 + 1) ^ 2 + 1 ≤ par.d3 := hv.d3_ge
          have hmul : ψ.numVars * (par.d3 + 3) = (ψ.numVars - 1) * (par.d3 + 3) + (par.d3 + 3) := by
            cases hn : ψ.numVars
            · omega
            · rw [Nat.succ_sub_one, Nat.succ_mul]
          omega
        exact absurd (this.trans h3 |>.trans hsp) (by omega)
      · refine ⟨u, ?_⟩
        rw [Normalized3CNF.eval_spec, List.all_eq_true]
        intro c hc
        by_contra hcf
        have hfb : c.eval u = false := Bool.eq_false_iff.mpr hcf
        obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
        have hk_range : k ∈ Finset.range ψ.clauses.length := Finset.mem_range.mpr hk
        have hfalse_k : (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u =
            false := by
          rw [list_getD_eq_getElem _ _ _ hk, hkc]
          exact hfb
        have hge := hu k hk_range hfalse_k
        have hcomp : etTargetSparsity ψ par + 1 ≤
            1 + ψ.numVars * (par.d3 + 3) + (par.d4 + 1) ^ 3 := by
          rw [etTargetSparsity_spec]
          have h4 : ψ.clauses.length ≤ par.d4 := hv.d4_ge
          have hmul : ψ.clauses.length * (par.d4 + 1) ^ 2 ≤ par.d4 * (par.d4 + 1) ^ 2 :=
            Nat.mul_le_mul_right _ h4
          have hcube : par.d4 * (par.d4 + 1) ^ 2 + 1 ≤ (par.d4 + 1) ^ 3 := by nlinarith
          omega
        exact absurd (hcomp.trans hge |>.trans hsp) (by omega)

/-- Theorem 2 (Part 1): `ETsparse F` is `NP`-hard over any field `F` (with affine translations
allowed). -/
theorem theorem2_part1 (F : Type*) [Field F] :
    NPHard encETsparse (ETsparse F) :=
  ThreeSAT_npHard.trans (theorem2_part1_reducible F)

end CompilerAndTheorem2

end Papers.lipics_icalp_2024_16
