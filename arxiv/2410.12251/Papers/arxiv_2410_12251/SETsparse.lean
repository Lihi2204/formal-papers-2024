module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.SETsparseCore
public import Papers.arxiv_2410_12251.GapETSparseNonHomog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# NP-hardness of $\mathrm{SETsparse}$, $\mathrm{Gap\text{-}SETsparse}$, and Inapproximability
(Theorem 4 & Corollary 1.2)

This module completes Section 6 (`SparseShift.tex`) and Appendix E (`Appendix.tex`) over arbitrary
integral domains `R` (`[CommRing R] [IsDomain R]`, covering every field, `ℤ`, and all prime and
zero characteristics):

- Constructive canonical sparse representation (`setSparsePoly`,
  `computableInPolyTime_setSparsePoly`, `toMvPolynomial_setSparsePoly`,
  `isCanonicalSparseRep_setSparsePoly`, `setPoly_sparsity_bounds`).
- **Theorem 4(1) (`Results.tex:105-106`)**: `setReduction`, `theorem_setSparse_npHard`, and
  `theorem_setSparse_npHard_direct`.
- **Theorem 4(2) (`Results.tex:107-108`)**: `setGapReduction` and `theorem_gapSETsparse_npHard`.
- **Corollary 1.2 (`Results.tex:112-115`)**: `corollary_shiftSparseComplexity_approx_npHard`.
- Unconditional non-degenerate witness (`witness_setSparse`) over `ℤ`, `ℚ`, and `ZMod 2`.
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### Constructive sparse representation of `setPoly` -/

section SetSparseRep

/-- Constructive term list for one $\mathrm{SETsparse}$ literal factor
`setLitForm isChar2 n j a ^ d₃`. -/
def setLitTerms (isChar2 : Bool) (d₃ : ℕ) (lit : ℕ × Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if isChar2 then
    if lit.2 then binomOneVarTerms false (lit.1 + 1) d₃
    else [(1, cleanExps [(lit.1 + 1, d₃)])]
  else
    binomOneVarTerms lit.2 (lit.1 + 1) d₃

@[fun_prop]
theorem computableInPolyTime_setLitTerms (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × Bool) => setLitTerms isChar2 p.1 p.2)
      (encPair encUnary (encPair encUnary encBool))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold setLitTerms
  let encP := encPair encUnary (encPair encUnary encBool)
  cases isChar2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have harg : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => (p.2.2, (p.2.1 + 1, p.1)))
        encP (encPair encBool (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_binomOneVarTerms.comp harg
  · simp only [↓reduceIte]
    have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => p.2.2) encP encBool := by
      fun_prop
    have hthen : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => binomOneVarTerms false (p.2.1 + 1) p.1)
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × (ℕ × Bool) => (false, (p.2.1 + 1, p.1)))
          encP (encPair encBool (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_binomOneVarTerms.comp harg
    have helse : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => [((1 : ℤ), cleanExps [(p.2.1 + 1, p.1)])])
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by fun_prop
    exact ComputableInPolyTime.ite hcond hthen helse

/-- Constructive sparse representation of `setPoly isChar2 d₁ d₂ d₃ ψ`. -/
@[expose] def setSparsePoly (isChar2 : Bool) (d₁ d₂ d₃ : ℕ) (ψ : Norm3CNF) : SparsePoly ℤ :=
  let n := ψ.numVars
  let qTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range n).flatMap fun i =>
      (if isChar2 then
        [((1 : ℤ), cleanExps [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)])]
       else
        mulLeftExpsTerms [(0, (2 * i + 1) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂)) ++
      mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))]
        (binomOneVarTerms (!isChar2) (i + 1) d₂)
  let rTerms : List (ℤ × List (ℕ × ℕ)) :=
    ψ.clauses.zipIdx.flatMap fun ck =>
      mulLeftExpsTerms [(0, ck.2 + 1)]
        (prodTerms (setLitTerms isChar2 d₃ ck.1.l1)
          (prodTerms (setLitTerms isChar2 d₃ ck.1.l2) (setLitTerms isChar2 d₃ ck.1.l3)))
  ⟨n + 1, [((1 : ℤ), cleanExps [(0, d₁)])] ++ qTerms ++ rTerms⟩

private theorem computableInPolyTime_setQBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        let d₂ := p.1
        let i := p.2
        (if isChar2 then
          [((1 : ℤ), cleanExps [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)])]
         else
          mulLeftExpsTerms [(0, (2 * i + 1) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂)) ++
        mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))]
          (binomOneVarTerms (!isChar2) (i + 1) d₂))
      (encPair encUnary encUnary)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encQ := encPair encUnary encUnary
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hq1 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if isChar2 then
          [((1 : ℤ), cleanExps [(0, (2 * p.2 + 1) * (p.1 + 1)), (p.2 + 1, p.1)])]
        else
          mulLeftExpsTerms [(0, (2 * p.2 + 1) * (p.1 + 1))] (binomOneVarTerms false (p.2 + 1) p.1))
      encQ (encList encT) := by
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb : ComputableInPolyTime
          (fun p : ℕ × ℕ => binomOneVarTerms false (p.2 + 1) p.1) encQ (encList encT) := by
        have harg : ComputableInPolyTime
            (fun p : ℕ × ℕ => (false, (p.2 + 1, p.1)))
            encQ (encPair encBool (encPair encUnary encUnary)) := by fun_prop
        exact computableInPolyTime_binomOneVarTerms.comp harg
      have hpre : ComputableInPolyTime
          (fun p : ℕ × ℕ => [(0, (2 * p.2 + 1) * (p.1 + 1))])
          encQ (encList (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb)
    · simp only [↓reduceIte]; fun_prop
  have hq2 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        mulLeftExpsTerms [(0, (2 * p.2 + 2) * (p.1 + 1))]
          (binomOneVarTerms (!isChar2) (p.2 + 1) p.1)) encQ (encList encT) := by
    have hb : ComputableInPolyTime
        (fun p : ℕ × ℕ => binomOneVarTerms (!isChar2) (p.2 + 1) p.1) encQ (encList encT) := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × ℕ => (!isChar2, (p.2 + 1, p.1)))
          encQ (encPair encBool (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_binomOneVarTerms.comp harg
    have hpre : ComputableInPolyTime
        (fun p : ℕ × ℕ => [(0, (2 * p.2 + 2) * (p.1 + 1))])
        encQ (encList (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb)
  exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hq1 hq2)

private theorem computableInPolyTime_setRBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) =>
        mulLeftExpsTerms [(0, p.2.2 + 1)]
          (prodTerms (setLitTerms isChar2 p.1 p.2.1.l1)
            (prodTerms (setLitTerms isChar2 p.1 p.2.1.l2)
              (setLitTerms isChar2 p.1 p.2.1.l3))))
      (encPair encUnary (encPair encNorm3Clause encUnary))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encR := encPair encUnary (encPair encNorm3Clause encUnary)
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hl1 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => setLitTerms isChar2 p.1 p.2.1.l1) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l1))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_setLitTerms isChar2).comp ha
  have hl2 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => setLitTerms isChar2 p.1 p.2.1.l2) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l2))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_setLitTerms isChar2).comp ha
  have hl3 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => setLitTerms isChar2 p.1 p.2.1.l3) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l3))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_setLitTerms isChar2).comp ha
  have hp23 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl2 hl3)
  have hp123 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl1 hp23)
  have hpre : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => [(0, p.2.2 + 1)])
      encR (encList (encPair encUnary encUnary)) := by fun_prop
  exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hp123)

theorem computableInPolyTime_setSparsePoly (isChar2 : Bool) :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => setSparsePoly isChar2 x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF)
      (encSparsePolyUnary ℤ encIntBin) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hvars : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => x.2.numVars + 1) encIn encUnary := by fun_prop
  have hhead : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => [((1 : ℤ), cleanExps [(0, x.1.1.1)])])
      encIn (encList encT) := by fun_prop
  have hqEnv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => x.1.1.2) encIn encUnary := by fun_prop
  have hqList : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => List.range x.2.numVars) encIn (encList encUnary) := by
    fun_prop
  have hq := ComputableInPolyTime.flatMapWith (computableInPolyTime_setQBody isChar2) hqEnv hqList
  have hzip : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => x.2.clauses.zipIdx)
      encIn (encList (encPair encNorm3Clause encUnary)) :=
    (ComputableInPolyTime.zipIdx encNorm3Clause).comp (by fun_prop)
  have hrEnv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF => x.1.2) encIn encUnary := by fun_prop
  have hr := ComputableInPolyTime.flatMapWith (computableInPolyTime_setRBody isChar2) hrEnv hzip
  have hterms : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × Norm3CNF =>
        (setSparsePoly isChar2 x.1.1.1 x.1.1.2 x.1.2 x.2).terms) encIn (encList encT) := by
    have h1 := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hhead hq)
    exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair h1 hr)
  exact encSparsePolyUnary_mk_polyTime ℤ encIntBin hvars hterms

/-- Semantic evaluation: `(setSparsePoly isChar2 d₁ d₂ d₃ ψ).toMvPolynomial Int.cast` equals
`setPoly isChar2 d₁ d₂ d₃ ψ`. -/
theorem toMvPolynomial_setSparsePoly {R : Type*} [CommRing R]
    (isChar2 : Bool) (d₁ d₂ d₃ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    (setSparsePoly isChar2 d₁ d₂ d₃ ψ).toMvPolynomial (Int.cast : ℤ → R) =
      setPoly isChar2 d₁ d₂ d₃ ψ hψ := by
  let n := ψ.numVars
  let N := n + 1
  have hsingle : ∀ (l : List (ℕ × ℕ)),
      (⟨N, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        monomial (SparsePoly.expsToFinsupp N l) 1 := by
    intro l
    rw [SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_nil, add_zero,
      SparsePoly.termToMvPolynomial_eq_monomial, expsToFinsupp_cleanExps, Int.cast_one]
  have hX0pow : ∀ (e : ℕ),
      monomial (SparsePoly.expsToFinsupp N [(0, e)]) (1 : R) = X (setIdxX0 n) ^ e := by
    intro e
    rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < N), ← MvPolynomial.X_pow_eq_monomial]
    rfl
  have hX0var : ∀ (e₀ v e : ℕ) (hv : v < N),
      monomial (SparsePoly.expsToFinsupp N [(0, e₀), (v, e)]) (1 : R) =
        X (setIdxX0 n) ^ e₀ * X ⟨v, hv⟩ ^ e := by
    intro e₀ v e hv
    rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N), dite_eq_left hv,
      ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
    rfl
  have hlit_eval : ∀ (j : Fin n) (a : Bool),
      (⟨N, setLitTerms isChar2 d₃ (j.1, a)⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        setLitForm isChar2 n j a ^ d₃ := by
    intro j a
    have hj : j.1 + 1 < N := by omega
    have hj_eq : (⟨j.1 + 1, hj⟩ : Fin N) = setIdxX n j := Fin.ext (setIdxX_val n j).symm
    cases isChar2
    · rw [setLitForm_eq]
      have hts : setLitTerms false d₃ (j.1, a) = binomOneVarTerms a (j.1 + 1) d₃ := rfl
      rw [hts, toMvPolynomial_binomOneVarTerms (R := R) hj a, hj_eq]
      cases a <;> simp
    · rw [setLitForm_eq]
      cases a
      · have hts : setLitTerms true d₃ (j.1, false) = [(1, cleanExps [(j.1 + 1, d₃)])] := rfl
        rw [hts, hsingle, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
          dite_eq_left hj, ← MvPolynomial.X_pow_eq_monomial, hj_eq]
        simp
      · have hts : setLitTerms true d₃ (j.1, true) = binomOneVarTerms false (j.1 + 1) d₃ := rfl
        rw [hts, toMvPolynomial_binomOneVarTerms (R := R) hj false, hj_eq]
        simp
  have hflatMap : ∀ {α : Type} (l : List α) (f : α → List (ℤ × List (ℕ × ℕ))),
      (⟨N, l.flatMap f⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        (l.map fun a => (⟨N, f a⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R)).sum := by
    intro α l f
    induction l with
    | nil =>
      change (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = 0
      exact SparsePoly.toMvPolynomial_nil (Int.cast : ℤ → R) N
    | cons a as ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPolynomial_append, ih, List.map_cons, List.sum_cons]
  dsimp only [setSparsePoly]
  rw [setPoly_eq, SparsePoly.toMvPolynomial_append,
    SparsePoly.toMvPolynomial_append, hsingle, hX0pow]
  congr 1
  · congr 1
    rw [hflatMap, Fin.sum_univ_def]
    have hrange : ∀ (k : ℕ) (g : ℕ → MvPolynomial (Fin N) R),
        ((List.range k).map g).sum = ((List.finRange k).map fun i : Fin k => g i.1).sum := by
      intro k g
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, List.finRange_succ_last, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.map_map]
        rfl
    rw [hrange n]
    congr 1
    rw [List.map_congr_left]
    intro i _
    have hiN : i.1 + 1 < N := by omega
    rw [setQ_eq, setQ1_eq, setQ2_eq, SparsePoly.toMvPolynomial_append]
    congr 1
    · cases isChar2
      · change (⟨N, mulLeftExpsTerms [(0, (2 * i.1 + 1) * (d₂ + 1))]
            (binomOneVarTerms false (i.1 + 1) d₂)⟩ : SparsePoly ℤ).toMvPolynomial
            (Int.cast : ℤ → R) = _
        rw [toMvPolynomial_mulLeftExpsTerms, hX0pow,
          toMvPolynomial_binomOneVarTerms (R := R) hiN false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      · change (⟨N, [((1 : ℤ), cleanExps [(0, (2 * i.1 + 1) * (d₂ + 1)), (i.1 + 1, d₂)])]⟩ :
            SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        rw [hsingle, hX0var _ _ _ hiN]
        simp only [↓reduceIte]
        rfl
    · rw [toMvPolynomial_mulLeftExpsTerms, hX0pow,
        toMvPolynomial_binomOneVarTerms (R := R) hiN (!isChar2)]
      cases isChar2
      · simp only [Bool.not_false, ↓reduceIte, ← sub_eq_add_neg]
        rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
  · rw [hflatMap]
    have hzip : ∀ (l : List Norm3Clause) (off : ℕ)
        (hl : ∀ c ∈ l, c.WellFormed n),
        (l.zipIdx off |>.map fun ck =>
          (⟨N, mulLeftExpsTerms [(0, ck.2 + 1)]
            (prodTerms (setLitTerms isChar2 d₃ ck.1.l1)
              (prodTerms (setLitTerms isChar2 d₃ ck.1.l2)
                (setLitTerms isChar2 d₃ ck.1.l3)))⟩ : SparsePoly ℤ).toMvPolynomial
            (Int.cast : ℤ → R)).sum =
          ∑ k : Fin l.length,
            setR isChar2 n d₃ (off + k.1) (l[k.1]'k.2) (hl _ (List.getElem_mem k.2)) := by
      intro l
      induction l with
      | nil => intro off _; simp
      | cons c cs ih =>
        intro off hl
        rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        congr 1
        · have hc := hl c (by simp)
          let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
          let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
          let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
          rw [toMvPolynomial_mulLeftExpsTerms, hX0pow, toMvPolynomial_prodTerms,
            toMvPolynomial_prodTerms,
            hlit_eval j₁ c.l1.2, hlit_eval j₂ c.l2.2, hlit_eval j₃ c.l3.2, setR_eq]
          simp only [Fin.val_zero, List.getElem_cons_zero, add_zero]
          ring
        · have htail := ih (off + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          rw [htail]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [List.getElem_cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 k.1]
    simpa [zero_add] using hzip ψ.clauses 0 hψ

/-- Canonicality of `setSparsePoly` over any integral domain `R` when `GoodBinomDeg R d₂`,
`GoodBinomDeg R d₃`, `m < d₂ + 1`, and `2 n (d₂ + 1) < d₁`. -/
theorem isCanonicalSparseRep_setSparsePoly {R : Type*} [CommRing R] [IsDomain R]
    {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hm_lt : ψ.clauses.length < d₂ + 1)
    (hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁)
    (hg2 : GoodBinomDeg R d₂) (hg3 : GoodBinomDeg R d₃) :
    (setSparsePoly isChar2 d₁ d₂ d₃ ψ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
  let n := ψ.numVars
  let m := ψ.clauses.length
  let N := n + 1
  have hsingle_canon : ∀ (l : List (ℕ × ℕ)),
      (∀ e ∈ l, e.1 < N) → (l.map Prod.fst).Pairwise (· < ·) →
      (⟨N, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
    intro l hlt hsort
    rw [SparsePoly.isCanonicalSparseRep_iff]
    refine ⟨fun t ht => ?_, by simp⟩
    rcases List.mem_singleton.1 ht with rfl
    exact ⟨by simp, fun e he => ⟨hlt e (cleanExps_mem_pos he).1, (cleanExps_mem_pos he).2⟩,
      cleanExps_pairwise_lt hsort⟩
  have hlit_canon : ∀ (j : ℕ) (a : Bool), j < n →
      (⟨N, setLitTerms isChar2 d₃ (j, a)⟩ : SparsePoly ℤ).IsCanonicalSparseRep R
        (Int.cast : ℤ → R) := by
    intro j a hj
    have hjN : j + 1 < N := by omega
    rw [setLitTerms]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isCanonicalSparseRep_binomOneVarTerms hjN hg3 a
    · simp only [↓reduceIte]
      cases a
      · exact hsingle_canon [(j + 1, d₃)] (by simp [hjN]) (by simp)
      · exact isCanonicalSparseRep_binomOneVarTerms hjN hg3 false
  have hlit_vars : ∀ (j : ℕ) (a : Bool) (t : ℤ × List (ℕ × ℕ)),
      t ∈ setLitTerms isChar2 d₃ (j, a) → ∀ e ∈ t.2, e.1 = j + 1 := by
    intro j a t ht e he
    rw [setLitTerms] at ht
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht
      exact mem_binomOneVarTerms_vars ht he
    · simp only [↓reduceIte] at ht
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht
        subst ht
        have hmem := (cleanExps_mem_pos he).1
        simp only [List.mem_singleton] at hmem
        rw [hmem]
      · simp only [↓reduceIte] at ht
        exact mem_binomOneVarTerms_vars ht he
  have hx0_head : ∀ t ∈ [((1 : ℤ), cleanExps [(0, d₁)])],
      SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) = d₁ := by
    intro t ht
    rcases List.mem_singleton.1 ht with rfl
    rw [expsToFinsupp_cleanExps]
    exact expsToFinsupp_apply_of_mem N (by simp) (i := setIdxX0 n) (by simp [setIdxX0_val])
  have hx0_mul : ∀ (e₀ : ℕ) (ts : List (ℤ × List (ℕ × ℕ))),
      (∀ t ∈ ts, ∀ e ∈ t.2, 1 ≤ e.1) →
      ∀ t ∈ mulLeftExpsTerms [(0, e₀)] ts,
        SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) = e₀ := by
    intro e₀ ts hge t ht
    obtain ⟨u, hu, rfl⟩ := mem_mulLeftExpsTerms_iff.1 ht
    rw [SparsePoly.expsToFinsupp_append, expsToFinsupp_cleanExps, Finsupp.add_apply,
      SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < N),
      show (⟨0, by omega⟩ : Fin N) = setIdxX0 n from rfl, Finsupp.single_eq_same,
      expsToFinsupp_apply_of_not_mem N (i := setIdxX0 n)
        (fun e he => by have := hge u hu e he; rw [setIdxX0_val]; omega),
      add_zero]
  let qBody : ℕ → List (ℤ × List (ℕ × ℕ)) := fun i =>
    (if isChar2 then
      [((1 : ℤ), cleanExps [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)])]
     else
      mulLeftExpsTerms [(0, (2 * i + 1) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂)) ++
    mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))] (binomOneVarTerms (!isChar2) (i + 1) d₂)
  have hqBody_x0 : ∀ (i : ℕ) (t : ℤ × List (ℕ × ℕ)), t ∈ qBody i →
      (2 * i + 1) * (d₂ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) ∧
      SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) ≤ (2 * i + 2) * (d₂ + 1) := by
    intro i t ht
    rcases List.mem_append.1 ht with h1 | h2
    · have heq : SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) = (2 * i + 1) * (d₂ + 1) := by
        cases isChar2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact hx0_mul _ _ (fun u hu e he => by
            have := mem_binomOneVarTerms_vars hu he; omega) t h1
        · simp only [↓reduceIte, List.mem_singleton] at h1
          subst h1
          rw [expsToFinsupp_cleanExps]
          exact expsToFinsupp_apply_of_mem N (by simp) (i := setIdxX0 n)
            (by simp [setIdxX0_val])
      rw [heq]; exact ⟨le_rfl, by nlinarith⟩
    · have heq : SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) = (2 * i + 2) * (d₂ + 1) :=
        hx0_mul _ _ (fun u hu e he => by
          have := mem_binomOneVarTerms_vars hu he; omega) t h2
      rw [heq]; exact ⟨by nlinarith, le_rfl⟩
  have hqBody_canon : ∀ i < n,
      (⟨N, qBody i⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
    intro i hi
    have hiN : i + 1 < N := by omega
    refine isCanonicalSparseRep_append ?_ ?_ ?_
    · cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isCanonicalSparseRep_mulLeftExpsTerms (cut := 1)
          (isCanonicalSparseRep_binomOneVarTerms hiN hg2 false)
          (by simp; omega) (by simp)
          (fun u hu e he => by have := mem_binomOneVarTerms_vars hu he; omega)
      · simp only [↓reduceIte]
        exact hsingle_canon [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)]
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> omega)
          (by simp)
    · exact isCanonicalSparseRep_mulLeftExpsTerms (cut := 1)
        (isCanonicalSparseRep_binomOneVarTerms hiN hg2 (!isChar2))
        (by simp; omega) (by simp)
        (fun u hu e he => by have := mem_binomOneVarTerms_vars hu he; omega)
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : SparsePoly.expsToFinsupp N t₁.2 (setIdxX0 n) = (2 * i + 1) * (d₂ + 1) := by
        cases isChar2
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht₁
          exact hx0_mul _ _ (fun u hu e he => by
            have := mem_binomOneVarTerms_vars hu he; omega) t₁ ht₁
        · simp only [↓reduceIte, List.mem_singleton] at ht₁
          subst ht₁
          rw [expsToFinsupp_cleanExps]
          exact expsToFinsupp_apply_of_mem N (by simp) (i := setIdxX0 n)
            (by simp [setIdxX0_val])
      have h2 : SparsePoly.expsToFinsupp N t₂.2 (setIdxX0 n) = (2 * i + 2) * (d₂ + 1) :=
        hx0_mul _ _ (fun u hu e he => by
          have := mem_binomOneVarTerms_vars hu he; omega) t₂ ht₂
      have hAt := congrArg (fun f : Fin N →₀ ℕ => f (setIdxX0 n)) hEq
      rw [h1, h2] at hAt; nlinarith
  have hqTerms_canon : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i < n) →
      (⟨N, l.flatMap qBody⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
    intro l
    induction l with
    | nil => intro _ _; rw [List.flatMap_nil, SparsePoly.isCanonicalSparseRep_iff]; simp
    | cons i is ih =>
      intro hnd hlt
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine isCanonicalSparseRep_append (hqBody_canon i (hlt i (by simp)))
        (ih hnd.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))) ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨j, hj, ht₂'⟩ := List.mem_flatMap.1 ht₂
      have hij : i ≠ j := fun h => hnd.1 (h ▸ hj)
      have hb₁ := hqBody_x0 i t₁ ht₁
      have hb₂ := hqBody_x0 j t₂ ht₂'
      have hAt := congrArg (fun f : Fin N →₀ ℕ => f (setIdxX0 n)) hEq
      rcases lt_or_gt_of_ne hij with hlt' | hgt' <;> nlinarith
  let rBody : Norm3Clause × ℕ → List (ℤ × List (ℕ × ℕ)) := fun ck =>
    mulLeftExpsTerms [(0, ck.2 + 1)]
      (prodTerms (setLitTerms isChar2 d₃ ck.1.l1)
        (prodTerms (setLitTerms isChar2 d₃ ck.1.l2) (setLitTerms isChar2 d₃ ck.1.l3)))
  have hrBody_x0 : ∀ (ck : Norm3Clause × ℕ) (t : ℤ × List (ℕ × ℕ)), t ∈ rBody ck →
      SparsePoly.expsToFinsupp N t.2 (setIdxX0 n) = ck.2 + 1 := by
    intro ck t ht
    refine hx0_mul (ck.2 + 1) _ (fun u hu e he => ?_) t ht
    obtain ⟨t₁, ht₁, t₂₃, ht₂₃, rfl⟩ := mem_prodTerms_iff.1 hu
    rcases List.mem_append.1 he with h1 | h23
    · have := hlit_vars _ _ t₁ ht₁ e h1; omega
    · obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht₂₃
      rcases List.mem_append.1 h23 with h2 | h3
      · have := hlit_vars _ _ t₂ ht₂ e h2; omega
      · have := hlit_vars _ _ t₃ ht₃ e h3; omega
  have hrBody_canon : ∀ (ck : Norm3Clause × ℕ), ck.1.WellFormed n →
      (⟨N, rBody ck⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
    intro ck hwf
    have h1 : ck.1.l1.1 < n := lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)
    have h2 : ck.1.l2.1 < n := lt_trans hwf.2.1 hwf.2.2
    have h3 : ck.1.l3.1 < n := hwf.2.2
    have hp23 := isCanonicalSparseRep_prodTerms (cut := ck.1.l2.1 + 2)
      (hlit_canon ck.1.l2.1 ck.1.l2.2 h2) (hlit_canon ck.1.l3.1 ck.1.l3.2 h3)
      (fun t ht e he => by have := hlit_vars _ _ t ht e he; omega)
      (fun t ht e he => by have := hlit_vars _ _ t ht e he; have := hwf.2.1; omega)
    have hp123 := isCanonicalSparseRep_prodTerms (cut := ck.1.l1.1 + 2)
      (hlit_canon ck.1.l1.1 ck.1.l1.2 h1) hp23
      (fun t ht e he => by have := hlit_vars _ _ t ht e he; omega)
      (fun t ht e he => by
        obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht
        rcases List.mem_append.1 he with he2 | he3
        · have := hlit_vars _ _ t₂ ht₂ e he2; have := hwf.1; omega
        · have := hlit_vars _ _ t₃ ht₃ e he3; have := hwf.1; have := hwf.2.1; omega)
    exact isCanonicalSparseRep_mulLeftExpsTerms (cut := 1) hp123
      (by simp; omega) (by simp)
      (fun t ht e he => by
        obtain ⟨t₁, ht₁, t₂₃, ht₂₃, rfl⟩ := mem_prodTerms_iff.1 ht
        rcases List.mem_append.1 he with h1' | h23'
        · have := hlit_vars _ _ t₁ ht₁ e h1'; omega
        · obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht₂₃
          rcases List.mem_append.1 h23' with h2' | h3'
          · have := hlit_vars _ _ t₂ ht₂ e h2'; omega
          · have := hlit_vars _ _ t₃ ht₃ e h3'; omega)
  have hrTerms_canon : ∀ l : List (Norm3Clause × ℕ),
      (l.map Prod.snd).Nodup → (∀ ck ∈ l, ck.1.WellFormed n) →
      (⟨N, l.flatMap rBody⟩ : SparsePoly ℤ).IsCanonicalSparseRep R (Int.cast : ℤ → R) := by
    intro l
    induction l with
    | nil => intro _ _; rw [List.flatMap_nil, SparsePoly.isCanonicalSparseRep_iff]; simp
    | cons ck cks ih =>
      intro hnd hwf
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine isCanonicalSparseRep_append (hrBody_canon ck (hwf ck (by simp)))
        (ih hnd.2 (fun x hx => hwf x (List.mem_cons_of_mem _ hx))) ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨ck', hck', ht₂'⟩ := List.mem_flatMap.1 ht₂
      have hne : ck.2 ≠ ck'.2 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨ck', hck', rfl⟩)
      have hAt := congrArg (fun f : Fin N →₀ ℕ => f (setIdxX0 n)) hEq
      rw [hrBody_x0 ck t₁ ht₁, hrBody_x0 ck' t₂ ht₂'] at hAt; omega
  dsimp only [setSparsePoly]
  have hzip_props : ∀ (l : List Norm3Clause) (off : ℕ),
      (l.zipIdx off).map Prod.snd = List.range' off l.length ∧
      ∀ ck ∈ l.zipIdx off, ck.1 ∈ l ∧ off ≤ ck.2 ∧ ck.2 < off + l.length := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons c cs ih =>
      intro off
      obtain ⟨hmap, hmem⟩ := ih (off + 1)
      refine ⟨by simp [List.zipIdx_cons, List.range'_succ, hmap], ?_⟩
      intro ck hck
      rw [List.zipIdx_cons, List.mem_cons] at hck
      rcases hck with rfl | htail
      · exact ⟨by simp, le_rfl, by simp⟩
      · obtain ⟨hc, hlo, hhi⟩ := hmem ck htail
        exact ⟨List.mem_cons_of_mem _ hc, by omega, by simp; omega⟩
  have hlead_canon := hsingle_canon [(0, d₁)] (by simp; omega) (by simp)
  have hQ_canon := hqTerms_canon (List.range n) List.nodup_range (fun i hi => List.mem_range.1 hi)
  have hR_canon : (⟨N, ψ.clauses.zipIdx.flatMap rBody⟩ : SparsePoly ℤ).IsCanonicalSparseRep R
      (Int.cast : ℤ → R) := by
    refine hrTerms_canon ψ.clauses.zipIdx ?_ ?_
    · rw [(hzip_props ψ.clauses 0).1]; exact List.nodup_range'
    · intro ck hck; exact hψ ck.1 ((hzip_props ψ.clauses 0).2 ck hck).1
  refine isCanonicalSparseRep_append (isCanonicalSparseRep_append hlead_canon hQ_canon ?_)
    hR_canon ?_
  · intro t₁ ht₁ t₂ ht₂ hEq
    obtain ⟨i, hi, ht₂'⟩ := List.mem_flatMap.1 ht₂
    have hin : i < n := List.mem_range.1 hi
    have hAt := congrArg (fun f : Fin N →₀ ℕ => f (setIdxX0 n)) hEq
    rw [hx0_head t₁ ht₁] at hAt
    have hb₂ := (hqBody_x0 i t₂ ht₂').2
    have : (2 * i + 2) * (d₂ + 1) ≤ 2 * n * (d₂ + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [N, n] at *; omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    obtain ⟨ck, hck, ht₂'⟩ := List.mem_flatMap.1 ht₂
    have hck_prop := (hzip_props ψ.clauses 0).2 ck hck
    have hck_lt : ck.2 < m := by dsimp only [m]; omega
    have hAt := congrArg (fun f : Fin N →₀ ℕ => f (setIdxX0 n)) hEq
    rw [hrBody_x0 ck t₂ ht₂'] at hAt
    rcases List.mem_append.1 ht₁ with hL | hQ
    · rw [hx0_head t₁ hL] at hAt
      have hn0 : 1 ≤ n := by
        have hc := hψ ck.1 hck_prop.1; have := hc.2.2; dsimp only [n]; omega
      have : 1 * (d₂ + 1) ≤ 2 * n * (d₂ + 1) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [N, n, m] at *; omega
    · obtain ⟨i, _, ht₁'⟩ := List.mem_flatMap.1 hQ
      have hb₁ := (hqBody_x0 i t₁ ht₁').1
      have : d₂ + 1 ≤ (2 * i + 1) * (d₂ + 1) :=
        (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (by omega))
      dsimp only [N, n, m] at *; omega

/-- **Observations 6.3 & 6.4 (`SparseShift.tex:30, 121`)**: exact sparsity of `setPoly` when
`isChar2 = false`, and tight bounds when `isChar2 = true`. -/
theorem setPoly_sparsity_bounds {R : Type*} [CommRing R] [IsDomain R]
    {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hm_lt : ψ.clauses.length < d₂ + 1)
    (hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁)
    (hg2 : GoodBinomDeg R d₂) (hg3 : GoodBinomDeg R d₃) :
    (isChar2 = false →
      polySparsity (setPoly (R := R) false d₁ d₂ d₃ ψ hψ.2.2.1) =
        1 + ψ.numVars * (2 * d₂ + 2) + ψ.clauses.length * (d₃ + 1) ^ 3) ∧
    (isChar2 = true →
      1 + ψ.numVars * (d₂ + 2) + (d₃ + 1) ^ 3 ≤
        polySparsity (setPoly (R := R) true d₁ d₂ d₃ ψ hψ.2.2.1) ∧
      polySparsity (setPoly (R := R) true d₁ d₂ d₃ ψ hψ.2.2.1) ≤
        1 + ψ.numVars * (d₂ + 2) + ψ.clauses.length * (d₃ + 1) ^ 3) := by
  have hcanon := isCanonicalSparseRep_setSparsePoly (R := R) (isChar2 := isChar2)
    hψ.2.2.1 hm_lt hd1_gt hg2 hg3
  have hsp_len : polySparsity (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ.2.2.1) =
      (setSparsePoly isChar2 d₁ d₂ d₃ ψ).terms.length := by
    rw [← toMvPolynomial_setSparsePoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ.2.2.1]
    exact hcanon.card_support_eq_length
  have hlen_flat_const : ∀ {α β : Type} (l : List α) (f : α → List β) (c : ℕ),
      (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
    intro α β l f c hc
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, hc a (by simp),
        ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
      omega
  constructor
  · intro hfalse
    subst hfalse
    rw [hsp_len]
    dsimp only [setSparsePoly]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_append,
      List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i : ℕ =>
        mulLeftExpsTerms [(0, (2 * i + 1) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂) ++
        mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))] (binomOneVarTerms true (i + 1) d₂)).length =
        ψ.numVars * (2 * d₂ + 2) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i : ℕ =>
          mulLeftExpsTerms [(0, (2 * i + 1) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂) ++
          mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))] (binomOneVarTerms true (i + 1) d₂))
        (2 * d₂ + 2) (fun i _ => by
          simp only [List.length_append, length_mulLeftExpsTerms, length_binomOneVarTerms]
          omega)
      simpa [List.length_range] using this
    have hr_len : (ψ.clauses.zipIdx.flatMap fun ck : Norm3Clause × ℕ =>
        mulLeftExpsTerms [(0, ck.2 + 1)]
          (prodTerms (setLitTerms false d₃ ck.1.l1)
            (prodTerms (setLitTerms false d₃ ck.1.l2) (setLitTerms false d₃ ck.1.l3)))).length =
        ψ.clauses.length * (d₃ + 1) ^ 3 := by
      have := hlen_flat_const ψ.clauses.zipIdx
        (fun ck : Norm3Clause × ℕ =>
          mulLeftExpsTerms [(0, ck.2 + 1)]
            (prodTerms (setLitTerms false d₃ ck.1.l1)
              (prodTerms (setLitTerms false d₃ ck.1.l2) (setLitTerms false d₃ ck.1.l3))))
        ((d₃ + 1) ^ 3) (fun ck _ => by
          simp only [length_mulLeftExpsTerms, length_prodTerms, setLitTerms, Bool.false_eq_true,
            ↓reduceIte, length_binomOneVarTerms]
          ring)
      simpa [List.length_zipIdx] using this
    rw [hq_len, hr_len]
  · intro htrue
    subst htrue
    rw [hsp_len]
    dsimp only [setSparsePoly]
    simp only [↓reduceIte, Bool.not_true, List.length_append, List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i : ℕ =>
        [((1 : ℤ), cleanExps [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)])] ++
        mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))]
          (binomOneVarTerms false (i + 1) d₂)).length = ψ.numVars * (d₂ + 2) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i : ℕ =>
          [((1 : ℤ), cleanExps [(0, (2 * i + 1) * (d₂ + 1)), (i + 1, d₂)])] ++
          mulLeftExpsTerms [(0, (2 * i + 2) * (d₂ + 1))] (binomOneVarTerms false (i + 1) d₂))
        (d₂ + 2) (fun i _ => by
          simp only [List.length_append, List.length_singleton, length_mulLeftExpsTerms,
            length_binomOneVarTerms]
          omega)
      simpa [List.length_range] using this
    rw [hq_len]
    obtain ⟨c₀, rest, hcl_eq, hc₀_all⟩ := hψ.2.2.2.2
    have hlit_le : ∀ lit : ℕ × Bool, (setLitTerms true d₃ lit).length ≤ d₃ + 1 := by
      intro lit; unfold setLitTerms; split_ifs <;> simp [length_binomOneVarTerms]
    have hlit_true : ∀ lit : ℕ × Bool, lit.2 = true →
      (setLitTerms true d₃ lit).length = d₃ + 1 := by
      intro lit hl; unfold setLitTerms; simp [hl, length_binomOneVarTerms]
    have hr_lo : (d₃ + 1) ^ 3 ≤
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, ck.2 + 1)]
            (prodTerms (setLitTerms true d₃ ck.1.l1)
              (prodTerms (setLitTerms true d₃ ck.1.l2) (setLitTerms true d₃ ck.1.l3)))).length := by
      rw [hcl_eq, List.zipIdx_cons, List.flatMap_cons, List.length_append]
      have hc0 : (mulLeftExpsTerms [(0, 0 + 1)]
          (prodTerms (setLitTerms true d₃ c₀.l1)
            (prodTerms (setLitTerms true d₃ c₀.l2) (setLitTerms true d₃ c₀.l3)))).length =
          (d₃ + 1) ^ 3 := by
        rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms,
          hlit_true c₀.l1 hc₀_all.1, hlit_true c₀.l2 hc₀_all.2.1, hlit_true c₀.l3 hc₀_all.2.2]
        ring
      exact hc0 ▸ Nat.le_add_right _ _
    have hr_hi :
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, ck.2 + 1)]
            (prodTerms (setLitTerms true d₃ ck.1.l1)
              (prodTerms (setLitTerms true d₃ ck.1.l2) (setLitTerms true d₃ ck.1.l3)))).length ≤
        ψ.clauses.length * (d₃ + 1) ^ 3 := by
      have hgen : ∀ l : List (Norm3Clause × ℕ),
          (l.flatMap fun ck =>
            mulLeftExpsTerms [(0, ck.2 + 1)]
              (prodTerms (setLitTerms true d₃ ck.1.l1)
                (prodTerms (setLitTerms true d₃ ck.1.l2) (setLitTerms true d₃ ck.1.l3)))).length ≤
          l.length * (d₃ + 1) ^ 3 := by
        intro l
        induction l with
        | nil => simp
        | cons ck cks ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul cks.length]
          have hck : (mulLeftExpsTerms [(0, ck.2 + 1)]
              (prodTerms (setLitTerms true d₃ ck.1.l1)
                (prodTerms (setLitTerms true d₃ ck.1.l2) (setLitTerms true d₃ ck.1.l3)))).length ≤
              (d₃ + 1) ^ 3 := by
            rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms]
            have h1 := hlit_le ck.1.l1; have h2 := hlit_le ck.1.l2; have h3 := hlit_le ck.1.l3
            calc _ ≤ (d₃ + 1) * ((d₃ + 1) * (d₃ + 1)) :=
                  Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
              _ = (d₃ + 1) ^ 3 := by ring
          omega
      simpa [List.length_zipIdx] using hgen ψ.clauses.zipIdx
    omega

end SetSparseRep

/-! ### Domain characteristic helpers, Theorem 4(1)–(2), Corollary 1.2, and witness -/

section Theorem4

/-- Over any integral domain `R`, `roundToGoodDeg (ringChar R) x` satisfies `GoodBinomDeg R`. -/
theorem goodBinomDeg_roundToGoodDeg_domain (R : Type*) [CommRing R] [IsDomain R] (x : ℕ) :
    GoodBinomDeg R (roundToGoodDeg (ringChar R) x) := by
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | h0
  · rw [roundToGoodDeg_eq_of_two_le hp.two_le x]
    exact Or.inr ⟨ringChar R, ringChar.charP R, hp, Or.inr ⟨Nat.clog (ringChar R) (x + 1), rfl⟩⟩
  · have : CharP R 0 := by simpa [h0] using ringChar.charP R
    exact Or.inl (CharP.charP_to_charZero R)

private theorem char2_flag_spec (R : Type*) [CommRing R] [IsDomain R] :
    if decide (ringChar R = 2) then (2 : R) = 0 else (2 : R) ≠ 0 := by
  by_cases hp2 : ringChar R = 2
  · simp only [hp2, decide_true, ↓reduceIte]
    have hcp : CharP R 2 := hp2 ▸ ringChar.charP R
    exact CharP.cast_eq_zero R 2
  · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
    intro h2
    have hdvd : ringChar R ∣ 2 := (ringChar.spec R 2).1 (by simpa using h2)
    rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | hp0
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hp.ne_one)
    · rw [hp0] at hdvd; norm_num at hdvd

private def setBase (p : ℕ) (φ : CNF ℕ) : (((ℕ × ℕ) × ℕ) × Norm3CNF) :=
  let ψ := normalize3CNF 1 φ
  let n := ψ.numVars
  let m := ψ.clauses.length
  let d₃ := roundToGoodDeg p m
  let d₂ := roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)
  let d₁ := roundToGoodDeg p (4 * n * (d₂ + 1) + 2 * d₂ + 2)
  (((d₁, d₂), d₃), ψ)

private def setFromBase (p : ℕ) (t : ((ℕ × ℕ) × ℕ) × Norm3CNF) : SparsePoly ℤ × ℕ :=
  (setSparsePoly (decide (p = 2)) t.1.1.1 t.1.1.2 t.1.2 t.2,
    setTargetS t.2.numVars t.2.clauses.length t.1.1.2 t.1.2)

/-- Polynomial-time reduction from `EUThreeSAT` to `SETsparseSet R Int.cast` for any integral
domain characteristic `p = ringChar R` (`SparseShift.tex` §6.1–6.2). -/
def setReduction (p : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  setFromBase p (setBase p φ)

private theorem computableInPolyTime_setBase (p : ℕ) :
    ComputableInPolyTime (setBase p) encCNF
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF) := by
  unfold setBase
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hd3 : ComputableInPolyTime (fun φ => roundToGoodDeg p (normalize3CNF 1 φ).clauses.length)
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hm
  have hsq3 : ComputableInPolyTime
      (fun φ => (roundToGoodDeg p (normalize3CNF 1 φ).clauses.length + 1) ^ 2) encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp
      (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 1))
  have hd2 : ComputableInPolyTime
      (fun φ =>
        let m := (normalize3CNF 1 φ).clauses.length
        let d₃ := roundToGoodDeg p m
        roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hsq3)
        (ComputableInPolyTime.const 1))
  have hd1 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let m := ψ.clauses.length
        let d₃ := roundToGoodDeg p m
        let d₂ := roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)
        roundToGoodDeg p (4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hn)
            (ComputableInPolyTime.unary_add' hd2 (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd2))
        (ComputableInPolyTime.const 2))
  have h12 : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd1 hd2
  have h123 : ComputableInPolyTime _ encCNF (encPair (encPair encUnary encUnary) encUnary) :=
    ComputableInPolyTime.pair h12 hd3
  exact ComputableInPolyTime.pair h123 hψ

private theorem computableInPolyTime_setFromBase (p : ℕ) :
    ComputableInPolyTime (setFromBase p)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF)
      (encPolyNatUnary ℤ encIntBin) := by
  unfold setFromBase
  simp only [setTargetS_eq]
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF
  have hpoly : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × ℕ) × Norm3CNF => setSparsePoly (decide (p = 2)) t.1.1.1 t.1.1.2 t.1.2 t.2)
      encIn (encSparsePolyUnary ℤ encIntBin) :=
    computableInPolyTime_setSparsePoly (decide (p = 2))
  have hs0 : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × ℕ) × Norm3CNF =>
        1 + t.2.numVars * (t.1.1.2 + 2) + t.2.clauses.length * (t.1.2 + 1) ^ 2)
      encIn encUnary := by
    have hsq : ComputableInPolyTime
        (fun t : ((ℕ × ℕ) × ℕ) × Norm3CNF => (t.1.2 + 1) ^ 2) encIn encUnary :=
      (ComputableInPolyTime.unary_pow 2).comp (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.pair hpoly (ComputableInPolyTime.unary_to_binary.comp hs0)

@[fun_prop]
theorem computableInPolyTime_setReduction (p : ℕ) :
    ComputableInPolyTime (setReduction p) encCNF (encPolyNatUnary ℤ encIntBin) :=
  (computableInPolyTime_setFromBase p).comp (computableInPolyTime_setBase p)

/-- **Theorem 4(1) (`Results.tex:105-106`, `Theorem: SETSparse NP-hard`)**: for every integral
domain `R` (in particular, every field and `ℤ`), `SETsparseSet R Int.cast` is NP-hard under a
deterministic polynomial-time many-one reduction from `ThreeSAT`. -/
theorem theorem_setSparse_npHard (R : Type*) [CommRing R] [IsDomain R] :
    PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      ThreeSAT (SETsparseSet R (Int.cast : ℤ → R)) ∧
    NPHard (encPolyNatUnary ℤ encIntBin) (SETsparseSet R (Int.cast : ℤ → R)) := by
  have hred : PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      EUThreeSAT (SETsparseSet R (Int.cast : ℤ → R)) := by
    refine ⟨setReduction (ringChar R), computableInPolyTime_setReduction (ringChar R), ?_⟩
    intro φ
    dsimp only [setReduction, setFromBase, setBase]
    set p := ringChar R
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
    set n := ψ.numVars
    set m := ψ.clauses.length
    set d₃ := roundToGoodDeg p m
    set d₂ := roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)
    set d₁ := roundToGoodDeg p (4 * n * (d₂ + 1) + 2 * d₂ + 2)
    have hd3 : m ≤ d₃ := le_roundToGoodDeg p m
    have hd2 : m * (d₃ + 1) ^ 2 + 1 ≤ d₂ := le_roundToGoodDeg p _
    have hd1 : 4 * n * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁ := le_roundToGoodDeg p _
    have hm_lt : m < d₂ + 1 := by
      have : m ≤ m * (d₃ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hd1_gt : 2 * n * (d₂ + 1) < d₁ := by
      have : 2 * n * (d₂ + 1) ≤ 4 * n * (d₂ + 1) := by nlinarith
      omega
    have hg1 : GoodBinomDeg R d₁ := goodBinomDeg_roundToGoodDeg_domain R _
    have hg2 : GoodBinomDeg R d₂ := goodBinomDeg_roundToGoodDeg_domain R _
    have hg3 : GoodBinomDeg R d₃ := goodBinomDeg_roundToGoodDeg_domain R _
    have hchar := char2_flag_spec R
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_SETsparseSet_iff]
    dsimp only
    rw [toMvPolynomial_setSparsePoly (R := R) _ d₁ d₂ d₃ ψ hclauses]
    change ψ.Satisfiable ↔
      shiftSparseComplexity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) ≤
        setTargetS n m d₂ d₃
    rw [shiftSparseComplexity_le_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨_, set_fwd_sparsity_le hclauses hchar hm_lt hd1_gt hg2 hg3 hu⟩
    · rintro ⟨b, hle⟩
      exact set_bwd_satisfiable hwf hchar hd1 hd2 hd3 hg1 hg2 hg3 hle
  exact ⟨polyTimeReducible_ThreeSAT_of_EUThreeSAT hred, npHard_of_polyTimeReducible_EUThreeSAT hred⟩

/-- **Theorem 4(1) for direct ring encodings**: if `(R, encR)` is an integral domain whose
`Int.cast` is polynomial-time computable, `SETsparseSet R id` is NP-hard under
`encPolyNatUnary R encR`. -/
theorem theorem_setSparse_npHard_direct (R : Type) {encR : R ↪ List Bool}
    [CommRing R] [IsDomain R]
    (hcast : ComputableInPolyTime (Int.cast : ℤ → R) encIntBin encR) :
    PolyTimeReducible encCNF (encPolyNatUnary R encR) ThreeSAT (SETsparseSet R id) ∧
    NPHard (encPolyNatUnary R encR) (SETsparseSet R id) := by
  have h := theorem_setSparse_npHard R
  have hlift := polyTimeReducible_SETsparseSet_direct hcast
  exact ⟨h.1.trans hlift, h.2.trans hlift⟩

private def setGapBase (p K : ℕ) (φ : CNF ℕ) : (((ℕ × ℕ) × ℕ) × Norm3CNF) :=
  let ψ := normalize3CNF 1 φ
  let n := ψ.numVars
  let m := ψ.clauses.length
  let C := max 1 p
  let d₃ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  let d₂ := roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)
  let d₁ := roundToGoodDeg p (d₂ ^ 2 + 4 * n * (d₂ + 1) + 2 * d₂ + 2)
  (((d₁, d₂), d₃), ψ)

/-- Polynomial-time gap reduction from `EUThreeSAT` to `GapSETsparse R Int.cast ε`
(`SparseShift.tex` §6.3). -/
def setGapReduction (p K : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  setFromBase p (setGapBase p K φ)

private theorem computableInPolyTime_setGapBase (p K : ℕ) :
    ComputableInPolyTime (setGapBase p K) encCNF
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNorm3CNF) := by
  unfold setGapBase
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hbase : ComputableInPolyTime
      (fun φ =>
        (16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow K).comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (16 * max 1 p))
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hn hm) (ComputableInPolyTime.const 1)))
  have hd3 : ComputableInPolyTime
      (fun φ => roundToGoodDeg p
        ((16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K))
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hbase
  have hsq3 : ComputableInPolyTime
      (fun φ => (roundToGoodDeg p
        ((16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K) + 1) ^ 2)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp
      (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 1))
  have hd2 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₃ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        roundToGoodDeg p (ψ.clauses.length * (d₃ + 1) ^ 2 + 1)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hsq3)
        (ComputableInPolyTime.const 1))
  have hd2_sq : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₃ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        (roundToGoodDeg p (ψ.clauses.length * (d₃ + 1) ^ 2 + 1)) ^ 2) encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp hd2
  have hd1 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₃ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₂ := roundToGoodDeg p (ψ.clauses.length * (d₃ + 1) ^ 2 + 1)
        roundToGoodDeg p (d₂ ^ 2 + 4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hd2_sq
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hn)
              (ComputableInPolyTime.unary_add' hd2 (ComputableInPolyTime.const 1))))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd2))
        (ComputableInPolyTime.const 2))
  have h12 : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd1 hd2
  have h123 : ComputableInPolyTime _ encCNF (encPair (encPair encUnary encUnary) encUnary) :=
    ComputableInPolyTime.pair h12 hd3
  exact ComputableInPolyTime.pair h123 hψ

@[fun_prop]
theorem computableInPolyTime_setGapReduction (p K : ℕ) :
    ComputableInPolyTime (setGapReduction p K) encCNF (encPolyNatUnary ℤ encIntBin) :=
  (computableInPolyTime_setFromBase p).comp (computableInPolyTime_setGapBase p K)

/-- Properties of `setGapReduction` for any integral domain `R` and `ε ∈ (0, 1/3)`. -/
private theorem setGapReduction_spec (R : Type*) [CommRing R] [IsDomain R] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) {K : ℕ}
    (hK2 : 2 ≤ K) (hKε : (3 : ℝ) ≤ (3 * K : ℕ) * ε) (φ : CNF ℕ) :
    let x := setGapReduction (ringChar R) K φ
    x.1.IsCanonicalSparseRep R (Int.cast : ℤ → R) ∧
    2 ≤ polySparsity (x.1.toMvPolynomial (Int.cast : ℤ → R)) ∧
    1 ≤ x.2 ∧
    (φ ∈ EUThreeSAT → x ∈ (GapSETsparse R (Int.cast : ℤ → R) ε).yes) ∧
    (φ ∉ EUThreeSAT → x ∈ (GapSETsparse R (Int.cast : ℤ → R) ε).no) := by
  dsimp only [setGapReduction, setFromBase, setGapBase]
  set p := ringChar R
  set ψ := normalize3CNF 1 φ
  have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
  have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
  set n := ψ.numVars
  set m := ψ.clauses.length
  set C := max 1 p
  set d₃ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  set d₂ := roundToGoodDeg p (m * (d₃ + 1) ^ 2 + 1)
  set d₁ := roundToGoodDeg p (d₂ ^ 2 + 4 * n * (d₂ + 1) + 2 * d₂ + 2)
  have hd3_ge : (16 * C * (n + m + 1)) ^ K ≤ d₃ := le_roundToGoodDeg p _
  have hd2_ge : m * (d₃ + 1) ^ 2 + 1 ≤ d₂ := le_roundToGoodDeg p _
  have hd1_ge : d₂ ^ 2 + 4 * n * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁ := le_roundToGoodDeg p _
  have hm_lt : m < d₂ + 1 := by
    have : m ≤ m * (d₃ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hd1_gt : 2 * n * (d₂ + 1) < d₁ := by
    have : 2 * n * (d₂ + 1) ≤ 4 * n * (d₂ + 1) := by nlinarith
    omega
  have hg1 : GoodBinomDeg R d₁ := goodBinomDeg_roundToGoodDeg_domain R _
  have hg2 : GoodBinomDeg R d₂ := goodBinomDeg_roundToGoodDeg_domain R _
  have hg3 : GoodBinomDeg R d₃ := goodBinomDeg_roundToGoodDeg_domain R _
  have hchar := char2_flag_spec R
  have hd2_ub : d₂ ≤ C * (m * (d₃ + 1) ^ 2 + 2) := by
    simpa [C] using roundToGoodDeg_le_max_mul p (m * (d₃ + 1) ^ 2 + 1)
  have hsp_bds := setPoly_sparsity_bounds (R := R) (isChar2 := decide (p = 2))
    hwf hm_lt hd1_gt hg2 hg3
  have hs_lo : (d₃ + 1) ^ 3 ≤ polySparsity (setPoly (R :=
    R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
      have hm1 : 1 ≤ ψ.clauses.length := hwf.2.1
      have : (d₃ + 1) ^ 3 ≤ ψ.clauses.length * (d₃ + 1) ^ 3 := Nat.le_mul_of_pos_left _ hm1
      omega
    · have := (hsp_bds.2 h2).1; omega
  have hs_hi : polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) ≤
      1 + n * (2 * d₂ + 3) + m * (d₃ + 1) ^ 3 := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
      have : ψ.numVars * (2 * d₂ + 2) ≤ ψ.numVars * (2 * d₂ + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [n, m]; omega
    · have h2le := (hsp_bds.2 h2).2
      have : ψ.numVars * (d₂ + 2) ≤ ψ.numVars * (2 * d₂ + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [n, m]; omega
  have hgap := gap_sparsity_bound hε0 hε3 hK2 hKε (le_max_left 1 p) hwf.1 hwf.2.1 hd3_ge hd2_ub
    (s₀ := 1 + n * (d₂ + 3) + m * (d₃ + 1) ^ 2) rfl hs_lo hs_hi
  have hs0_le : setTargetS n m d₂ d₃ ≤ 1 + n * (d₂ + 3) + m * (d₃ + 1) ^ 2 := by
    rw [setTargetS_eq]
    have : n * (d₂ + 2) ≤ n * (d₂ + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs0_pos : 1 ≤ setTargetS n m d₂ d₃ := by rw [setTargetS_eq]; omega
  have heval := toMvPolynomial_setSparsePoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses
  have hs_ge2 : 2 ≤ polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) :=
    hgap.2.2.1
  have hrpow_gt1 : (1 : ℝ) <
      (polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) : ℝ) ^
        ((1 : ℝ) / 3 - ε) :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 <
      polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses))) (by linarith)
  refine ⟨isCanonicalSparseRep_setSparsePoly hclauses hm_lt hd1_gt hg2 hg3,
    heval ▸ hs_ge2, hs0_pos, ?_, ?_⟩
  · intro hsat
    rw [mem_GapSETsparse_yes_iff, heval]
    obtain ⟨u, hu⟩ := (normalize3CNF_satisfiable_iff 1 φ).2 hsat
    have hle : shiftSparseComplexity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) ≤
        setTargetS n m d₂ d₃ := by
      rw [shiftSparseComplexity_le_iff]
      exact ⟨_, set_fwd_sparsity_le hclauses hchar hm_lt hd1_gt hg2 hg3 hu⟩
    exact_mod_cast hle
  · intro hno
    rw [mem_GapSETsparse_no_iff, heval]
    have hunsat : ¬ ψ.Satisfiable := fun h => hno ((normalize3CNF_satisfiable_iff 1 φ).1 h)
    have hge_nat : (d₃ + 1) ^ 3 ≤
        shiftSparseComplexity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) := by
      rw [le_shiftSparseComplexity_iff]
      intro b
      exact set_unsat_gap hwf hunsat hchar hd1_ge hd2_ge hg1 hg3 b
    have h1 : (polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) : ℝ) ^
        ((1 : ℝ) / 3 - ε) * (setTargetS n m d₂ d₃ : ℝ) ≤ ((d₃ + 1) ^ 3 : ℝ) := by
      calc _ ≤ (polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) : ℝ) ^
              ((1 : ℝ) / 3 - ε) * ((1 + n * (d₂ + 3) + m * (d₃ + 1) ^ 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hs0_le) (by positivity)
        _ ≤ ((d₃ + 1) ^ 3 : ℝ) := hgap.1
    have h2 : (setTargetS n m d₂ d₃ : ℝ) <
        (polySparsity (setPoly (R := R) (decide (p = 2)) d₁ d₂ d₃ ψ hclauses) : ℝ) ^
          ((1 : ℝ) / 3 - ε) * (setTargetS n m d₂ d₃ : ℝ) := by
      have hpos : (0 : ℝ) < (setTargetS n m d₂ d₃ : ℝ) := by exact_mod_cast hs0_pos
      nlinarith
    exact ⟨h1.trans (by exact_mod_cast hge_nat), h2⟩

/-- **Theorem 4(2) (`Results.tex:107-108`, `Theorem: SETSparse NP-hard`)**: for every integral
domain `R` and every constant `ε ∈ (0, 1/3)`, the promise problem `GapSETsparse R Int.cast ε` is
NP-hard. -/
theorem theorem_gapSETsparse_npHard (R : Type*) [CommRing R] [IsDomain R] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) :
    PromiseProblem.NPHard (encPolyNatUnary ℤ encIntBin)
      (GapSETsparse R (Int.cast : ℤ → R) ε) := by
  obtain ⟨K, hK2, hKε⟩ := exists_gapExponent hε0
  refine promiseNPHard_of_EUThreeSAT ⟨setGapReduction (ringChar R) K,
    computableInPolyTime_setGapReduction (ringChar R) K, ?_, ?_⟩
  · intro φ hφ; exact (setGapReduction_spec R hε0 hε3 hK2 hKε φ).2.2.2.1 hφ
  · intro φ hφ; exact (setGapReduction_spec R hε0 hε3 hK2 hKε φ).2.2.2.2 hφ

/-- **Corollary 1.2 (`Results.tex:112-115`)**: for every integral domain `R` and every
`ε ∈ (0, 1/3)`, any polynomial-time `s^(1/3 - ε)`-approximation algorithm for
`shiftSparseComplexity` implies `P = NP`. -/
theorem corollary_shiftSparseComplexity_approx_npHard (R : Type*) [CommRing R] [IsDomain R] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3)
    (alg : SparsePoly ℤ → ℕ)
    (halg_pt : ComputableInPolyTime alg encIntSparsePolyUnary encNat)
    (halg_approx : IsMinApprox
      (fun p : SparsePoly ℤ => shiftSparseComplexity (p.toMvPolynomial (Int.cast : ℤ → R)))
      (fun p => (polySparsity (p.toMvPolynomial (Int.cast : ℤ → R)) : ℝ) ^ ((1 : ℝ) / 3 - ε))
      alg) :
    ∀ (α : Type) (enc : α ↪ List Bool), P enc = NP enc := by
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'3 : ε' < (1 : ℝ) / 3 := by dsimp only [ε']; linarith
  obtain ⟨K, hK2, hKε'⟩ := exists_gapExponent hε'0
  refine P_eq_NP_of_isMinApprox_of_canonicalGapReduction (Int.cast : ℤ → R)
    (fun p : SparsePoly ℤ => shiftSparseComplexity (p.toMvPolynomial (Int.cast : ℤ → R)))
    (ε' := ε') (by dsimp only [ε']; linarith) hε3
    (setGapReduction (ringChar R) K)
    (computableInPolyTime_setGapReduction (ringChar R) K)
    (fun φ => (setGapReduction_spec R hε'0 hε'3 hK2 hKε' φ).1)
    (fun φ => (setGapReduction_spec R hε'0 hε'3 hK2 hKε' φ).2.1)
    (fun φ => (setGapReduction_spec R hε'0 hε'3 hK2 hKε' φ).2.2.1)
    (fun φ hφ => by
      have h := (setGapReduction_spec R hε'0 hε'3 hK2 hKε' φ).2.2.2.1 hφ
      rw [mem_GapSETsparse_yes_iff] at h
      exact_mod_cast h)
    (fun φ hφ => ((mem_GapSETsparse_no_iff R (Int.cast : ℤ → R)).1
      ((setGapReduction_spec R hε'0 hε'3 hK2 hKε' φ).2.2.2.2 hφ)).1)
    alg halg_pt halg_approx

/-- Unconditional non-degenerate witness for Theorems 4(1)–4(2): over the non-field integral domain
`ℤ` and over `ZMod 2`, `setReduction` and `setGapReduction` separate a satisfiable exact-3-CNF from
an invalid CNF with canonical sparse representations. -/
theorem witness_setSparse :
    setReduction (ringChar ℤ) [[(0, true), (1, true), (2, true)]] ∈
      SETsparseSet ℤ (Int.cast : ℤ → ℤ) ∧
    (setReduction (ringChar ℤ) [[(0, true), (1, true), (2, true)]]).1.IsCanonicalSparseRep
      ℤ (Int.cast : ℤ → ℤ) ∧
    setReduction (ringChar ℤ) [[(0, true)]] ∉ SETsparseSet ℤ (Int.cast : ℤ → ℤ) ∧
    (∃ K, setGapReduction (ringChar (ZMod 2)) K [[(0, true), (1, true), (2, true)]] ∈
        (GapSETsparse (ZMod 2) (Int.cast : ℤ → ZMod 2) ((1 : ℝ) / 6)).yes ∧
      setGapReduction (ringChar (ZMod 2)) K [[(0, true)]] ∈
        (GapSETsparse (ZMod 2) (Int.cast : ℤ → ZMod 2) ((1 : ℝ) / 6)).no) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsat : ([[(0, true), (1, true), (2, true)]] : CNF ℕ) ∈ EUThreeSAT := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_singleton.1 hc with rfl
      rw [Clause.isExactThreeDistinct_iff]
      exact ⟨(0, true), (1, true), (2, true), rfl, by decide, by decide, by decide⟩
    · refine ⟨fun _ => true, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc; rcases List.mem_singleton.1 hc with rfl
      rw [Clause.eval_eq_true_iff]; exact ⟨(0, true), by simp, rfl⟩
  have hunsat : ([[(0, true)]] : CNF ℕ) ∉ EUThreeSAT := by
    intro h
    have hc := h.1 [(0, true)] (by simp)
    rw [Clause.isExactThreeDistinct_iff] at hc
    rcases hc with ⟨a, b, d, heq, _⟩; cases heq
  have hiffZ : ∀ φ : CNF ℕ,
      setReduction (ringChar ℤ) φ ∈ SETsparseSet ℤ (Int.cast : ℤ → ℤ) ↔ φ ∈ EUThreeSAT := by
    intro φ
    dsimp only [setReduction, setFromBase, setBase]
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
    set d₃ := roundToGoodDeg (ringChar ℤ) ψ.clauses.length
    set d₂ := roundToGoodDeg (ringChar ℤ) (ψ.clauses.length * (d₃ + 1) ^ 2 + 1)
    set d₁ := roundToGoodDeg (ringChar ℤ) (4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2)
    have hd3 : ψ.clauses.length ≤ d₃ := le_roundToGoodDeg _ _
    have hd2 : ψ.clauses.length * (d₃ + 1) ^ 2 + 1 ≤ d₂ := le_roundToGoodDeg _ _
    have hd1 : 4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁ := le_roundToGoodDeg _ _
    have hm_lt : ψ.clauses.length < d₂ + 1 := by
      have : ψ.clauses.length ≤ ψ.clauses.length * (d₃ + 1) ^ 2 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁ := by
      have : 2 * ψ.numVars * (d₂ + 1) ≤ 4 * ψ.numVars * (d₂ + 1) := by nlinarith
      omega
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_SETsparseSet_iff]
    dsimp only
    rw [toMvPolynomial_setSparsePoly (R := ℤ) _ d₁ d₂ d₃ ψ hclauses]
    change shiftSparseComplexity (setPoly (R := ℤ) _ d₁ d₂ d₃ ψ hclauses) ≤ _ ↔ ψ.Satisfiable
    rw [shiftSparseComplexity_le_iff]
    constructor
    · rintro ⟨b, hle⟩
      exact set_bwd_satisfiable hwf (char2_flag_spec ℤ) hd1 hd2 hd3
        (goodBinomDeg_roundToGoodDeg_domain ℤ _) (goodBinomDeg_roundToGoodDeg_domain ℤ _)
        (goodBinomDeg_roundToGoodDeg_domain ℤ _) hle
    · rintro ⟨u, hu⟩
      exact ⟨_, set_fwd_sparsity_le hclauses (char2_flag_spec ℤ) hm_lt hd1_gt
        (goodBinomDeg_roundToGoodDeg_domain ℤ _) (goodBinomDeg_roundToGoodDeg_domain ℤ _) hu⟩
  obtain ⟨K, hK2, hKε⟩ := exists_gapExponent (show (0 : ℝ) < (1 : ℝ) / 6 by norm_num)
  refine ⟨(hiffZ _).2 hsat, ?_, fun h => hunsat ((hiffZ _).1 h),
    ⟨K, (setGapReduction_spec (ZMod 2) (by norm_num) (by norm_num) hK2 hKε _).2.2.2.1 hsat,
      (setGapReduction_spec (ZMod 2) (by norm_num) (by norm_num) hK2 hKε _).2.2.2.2 hunsat⟩⟩
  dsimp only [setReduction, setFromBase, setBase]
  let ψ := normalize3CNF 1 [[(0, true), (1, true), (2, true)]]
  let d₃ := roundToGoodDeg (ringChar ℤ) ψ.clauses.length
  let d₂ := roundToGoodDeg (ringChar ℤ) (ψ.clauses.length * (d₃ + 1) ^ 2 + 1)
  let d₁ := roundToGoodDeg (ringChar ℤ) (4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2)
  have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 [[(0, true), (1, true), (2, true)]]
  have hd2 : ψ.clauses.length * (d₃ + 1) ^ 2 + 1 ≤ d₂ := le_roundToGoodDeg (ringChar ℤ) _
  have hd1 : 4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁ := le_roundToGoodDeg (ringChar ℤ) _
  refine isCanonicalSparseRep_setSparsePoly (R := ℤ) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃)
    hwf.2.2.1 ?_ ?_ (goodBinomDeg_roundToGoodDeg_domain ℤ _)
    (goodBinomDeg_roundToGoodDeg_domain ℤ _)
  · have : ψ.clauses.length ≤ ψ.clauses.length * (d₃ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    dsimp only [ψ] at *; omega
  · dsimp only [ψ] at *; nlinarith

end Theorem4

end Papers.arxiv_2410_12251
