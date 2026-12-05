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

public import Papers.arxiv_2410_12251.ETSparseHomogCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Constructive Sparse Representation for Homogeneous $\mathrm{ETsparse}$

This module constructs the canonical sparse representation `etHomSparsePoly` of the homogeneous
reduction polynomial `etHomPoly` (`ETSparse_NPhard.tex` §3.4 & §3.5.3–3.5.4) and proves:

- Polynomial-time computability (`computableInPolyTime_etHomLitTerms`,
  `computableInPolyTime_etHomSparsePoly`).
- Exact semantic evaluation (`toMvPolynomial_etHomSparsePoly`).
- Canonicality over any field (`isCanonicalSparseRep_etHomSparsePoly`).
- Sharp sparsity formulas (**Observations 3.5 & 3.7**, `etHomPoly_sparsity_bounds`).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-- Constructive term list for one homogeneous literal factor
`etHomLitForm isChar2 n j a ^ d₅`. -/
def etHomLitTerms (isChar2 : Bool) (d₅ : ℕ) (lit : ℕ × Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if isChar2 then
    if lit.2 then binomTwoVarTerms false (2 * lit.1 + 2) (2 * lit.1 + 3) d₅
    else [(1, cleanExps [(2 * lit.1 + 2, d₅)])]
  else
    binomTwoVarTerms lit.2 (2 * lit.1 + 2) (2 * lit.1 + 3) d₅

@[fun_prop]
theorem computableInPolyTime_etHomLitTerms (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × Bool) => etHomLitTerms isChar2 p.1 p.2)
      (encPair encUnary (encPair encUnary encBool))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold etHomLitTerms
  let encP := encPair encUnary (encPair encUnary encBool)
  cases isChar2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have harg : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => ((p.2.2, 2 * p.2.1 + 2), (2 * p.2.1 + 3, p.1)))
        encP (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_binomTwoVarTerms.comp harg
  · simp only [↓reduceIte]
    have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => p.2.2) encP encBool := by
      fun_prop
    have hthen : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => binomTwoVarTerms false (2 * p.2.1 + 2) (2 * p.2.1 + 3) p.1)
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × (ℕ × Bool) => ((false, 2 * p.2.1 + 2), (2 * p.2.1 + 3, p.1)))
          encP (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_binomTwoVarTerms.comp harg
    have helse : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => [((1 : ℤ), cleanExps [(2 * p.2.1 + 2, p.1)])])
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by fun_prop
    exact ComputableInPolyTime.ite hcond hthen helse

/-- Constructive sparse representation of `etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ`. -/
@[expose] def etHomSparsePoly (isChar2 : Bool) (d₁ d₂ d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF) :
    SparsePoly ℤ :=
  let n := ψ.numVars
  let m := ψ.clauses.length
  let qTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range n).flatMap fun i =>
      [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i) * (d₃ + 1) - d₃), (2 * i + 3, d₃)])] ++
      mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i - 1) * (d₃ + 1) - d₄)]
        (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
      (if isChar2 then
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄), (2 * i + 2, d₄)])]
       else
        mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄))
  let rTerms : List (ℤ × List (ℕ × ℕ)) :=
    ψ.clauses.zipIdx.flatMap fun ck =>
      mulLeftExpsTerms [(0, d₁ + (3 * n + ck.2 + 1) * (d₃ + 1)),
        (1, d₂ + (m - ck.2) * (d₃ + 1) - 3 * d₅)]
        (prodTerms (etHomLitTerms isChar2 d₅ ck.1.l1)
          (prodTerms (etHomLitTerms isChar2 d₅ ck.1.l2) (etHomLitTerms isChar2 d₅ ck.1.l3)))
  ⟨2 * n + 2,
    [((1 : ℤ), cleanExps [(0, d₁), (1, d₂ + (3 * n + m + 1) * (d₃ + 1))])] ++ qTerms ++ rTerms⟩

private theorem computableInPolyTime_etHomQBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        let d₁ := p.1.1.1.1
        let d₂ := p.1.1.1.2
        let d₃ := p.1.1.2.1
        let d₄ := p.1.1.2.2
        let n := p.1.2.1
        let m := p.1.2.2
        let i := p.2
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i) * (d₃ + 1) - d₃), (2 * i + 3, d₃)])] ++
        mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i - 1) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
        (if isChar2 then
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄), (2 * i + 2, d₄)])]
         else
          mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄)))
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) encUnary)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encQ := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)) encUnary
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hq1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        [((1 : ℤ), cleanExps [(0, p.1.1.1.1 + (3 * p.2 + 1) * (p.1.1.2.1 + 1)),
          (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2) * (p.1.1.2.1 + 1) - p.1.1.2.1),
          (2 * p.2 + 3, p.1.1.2.1)])]) encQ (encList encT) := by fun_prop
  have hb2 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        binomTwoVarTerms false (2 * p.2 + 2) (2 * p.2 + 3) p.1.1.2.2) encQ (encList encT) := by
    have harg : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
          ((false, 2 * p.2 + 2), (2 * p.2 + 3, p.1.1.2.2)))
        encQ (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_binomTwoVarTerms.comp harg
  have hq2 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        mulLeftExpsTerms [(0, p.1.1.1.1 + (3 * p.2 + 2) * (p.1.1.2.1 + 1)),
          (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2 - 1) * (p.1.1.2.1 + 1) - p.1.1.2.2)]
          (binomTwoVarTerms false (2 * p.2 + 2) (2 * p.2 + 3) p.1.1.2.2)) encQ (encList encT) := by
    have hpre : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
          [(0, p.1.1.1.1 + (3 * p.2 + 2) * (p.1.1.2.1 + 1)),
           (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2 - 1) * (p.1.1.2.1 + 1) - p.1.1.2.2)])
        encQ (encList (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb2)
  have hq3 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        if isChar2 then
          [((1 : ℤ), cleanExps [(0, p.1.1.1.1 + (3 * p.2 + 3) * (p.1.1.2.1 + 1)),
            (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2 - 2) * (p.1.1.2.1 + 1) - p.1.1.2.2),
            (2 * p.2 + 2, p.1.1.2.2)])]
        else
          mulLeftExpsTerms [(0, p.1.1.1.1 + (3 * p.2 + 3) * (p.1.1.2.1 + 1)),
            (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2 - 2) * (p.1.1.2.1 + 1) - p.1.1.2.2)]
            (binomTwoVarTerms true (2 * p.2 + 2) (2 * p.2 + 3) p.1.1.2.2))
      encQ (encList encT) := by
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb3 : ComputableInPolyTime
          (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
            binomTwoVarTerms true (2 * p.2 + 2) (2 * p.2 + 3) p.1.1.2.2) encQ (encList encT) := by
        have harg : ComputableInPolyTime
            (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
              ((true, 2 * p.2 + 2), (2 * p.2 + 3, p.1.1.2.2)))
            encQ (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
        exact computableInPolyTime_binomTwoVarTerms.comp harg
      have hpre : ComputableInPolyTime
          (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
            [(0, p.1.1.1.1 + (3 * p.2 + 3) * (p.1.1.2.1 + 1)),
             (1, p.1.1.1.2 + (3 * p.1.2.1 + p.1.2.2 - 3 * p.2 - 2) * (p.1.1.2.1 + 1) - p.1.1.2.2)])
          encQ (encList (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb3)
    · simp only [↓reduceIte]; fun_prop
  have h12 := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hq1 hq2)
  exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair h12 hq3)

private theorem computableInPolyTime_etHomRBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) =>
        let d₁ := p.1.1.1.1
        let d₂ := p.1.1.1.2
        let d₃ := p.1.1.2.1
        let d₅ := p.1.1.2.2
        let n := p.1.2.1
        let m := p.1.2.2
        mulLeftExpsTerms [(0, d₁ + (3 * n + p.2.2 + 1) * (d₃ + 1)),
          (1, d₂ + (m - p.2.2) * (d₃ + 1) - 3 * d₅)]
          (prodTerms (etHomLitTerms isChar2 d₅ p.2.1.l1)
            (prodTerms (etHomLitTerms isChar2 d₅ p.2.1.l2)
              (etHomLitTerms isChar2 d₅ p.2.1.l3))))
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) (encPair encNorm3Clause encUnary))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encR := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)) (encPair encNorm3Clause encUnary)
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hl1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) =>
        etHomLitTerms isChar2 p.1.1.2.2 p.2.1.l1) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) => (p.1.1.2.2, p.2.1.l1))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etHomLitTerms isChar2).comp ha
  have hl2 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) =>
        etHomLitTerms isChar2 p.1.1.2.2 p.2.1.l2) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) => (p.1.1.2.2, p.2.1.l2))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etHomLitTerms isChar2).comp ha
  have hl3 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) =>
        etHomLitTerms isChar2 p.1.1.2.2 p.2.1.l3) encR (encList encT) := by
    have ha : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) => (p.1.1.2.2, p.2.1.l3))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etHomLitTerms isChar2).comp ha
  have hp23 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl2 hl3)
  have hp123 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl1 hp23)
  have hpre : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (Norm3Clause × ℕ) =>
        [(0, p.1.1.1.1 + (3 * p.1.2.1 + p.2.2 + 1) * (p.1.1.2.1 + 1)),
         (1, p.1.1.1.2 + (p.1.2.2 - p.2.2) * (p.1.1.2.1 + 1) - 3 * p.1.1.2.2)])
      encR (encList (encPair encUnary encUnary)) := by fun_prop
  exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hp123)

theorem computableInPolyTime_etHomSparsePoly (isChar2 : Bool) :
    ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF =>
        etHomSparsePoly isChar2 x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary)
        encNorm3CNF)
      (encSparsePolyUnary ℤ encIntBin) := by
  let encIn := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    encUnary) encNorm3CNF
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hvars : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF => 2 * x.2.numVars + 2) encIn encUnary := by
    fun_prop
  have hhead : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF =>
        [((1 : ℤ), cleanExps [(0, x.1.1.1.1),
          (1, x.1.1.1.2 + (3 * x.2.numVars + x.2.clauses.length + 1) * (x.1.1.2.1 + 1))])])
      encIn (encList encT) := by fun_prop
  have hqEnv : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF =>
        (((x.1.1.1.1, x.1.1.1.2), (x.1.1.2.1, x.1.1.2.2)), (x.2.numVars, x.2.clauses.length)))
      encIn (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) := by fun_prop
  have hqList : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF => List.range x.2.numVars)
      encIn (encList encUnary) := by fun_prop
  have hq := ComputableInPolyTime.flatMapWith (computableInPolyTime_etHomQBody isChar2) hqEnv hqList
  have hzip : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF => x.2.clauses.zipIdx)
      encIn (encList (encPair encNorm3Clause encUnary)) :=
    (ComputableInPolyTime.zipIdx encNorm3Clause).comp (by fun_prop)
  have hrEnv : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF =>
        (((x.1.1.1.1, x.1.1.1.2), (x.1.1.2.1, x.1.2)), (x.2.numVars, x.2.clauses.length)))
      encIn (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) := by fun_prop
  have hr := ComputableInPolyTime.flatMapWith (computableInPolyTime_etHomRBody isChar2) hrEnv hzip
  have hterms : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × Norm3CNF =>
        (etHomSparsePoly isChar2 x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2).terms)
      encIn (encList encT) := by
    have h1 := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hhead hq)
    exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair h1 hr)
  exact encSparsePolyUnary_mk_polyTime ℤ encIntBin hvars hterms

/-- Semantic evaluation: `(etHomSparsePoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ).toMvPolynomial Int.cast`
equals `etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ`. -/
theorem toMvPolynomial_etHomSparsePoly {R : Type*} [CommRing R]
    (isChar2 : Bool) (d₁ d₂ d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    (etHomSparsePoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ).toMvPolynomial (Int.cast : ℤ → R) =
      etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ := by
  set n := ψ.numVars
  set m := ψ.clauses.length
  set N := 2 * n + 2
  have hsingle : ∀ (l : List (ℕ × ℕ)),
      (⟨N, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        monomial (SparsePoly.expsToFinsupp N l) 1 := by
    intro l
    rw [SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_nil, add_zero,
      SparsePoly.termToMvPolynomial_eq_monomial, expsToFinsupp_cleanExps, Int.cast_one]
  have hXY0pow : ∀ (e₀ e₁ : ℕ),
      monomial (SparsePoly.expsToFinsupp N [(0, e₀), (1, e₁)]) (1 : R) =
        X (homIdxX0 n) ^ e₀ * X (homIdxY0 n) ^ e₁ := by
    intro e₀ e₁
    rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N),
      dite_eq_left (by omega : 1 < N), ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
    rfl
  have hXY0var : ∀ (e₀ e₁ v e : ℕ) (hv : v < N),
      monomial (SparsePoly.expsToFinsupp N [(0, e₀), (1, e₁), (v, e)]) (1 : R) =
        X (homIdxX0 n) ^ e₀ * X (homIdxY0 n) ^ e₁ * X ⟨v, hv⟩ ^ e := by
    intro e₀ e₁ v e hv
    rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < N), dite_eq_left (by omega : 1 < N), dite_eq_left hv,
      ← add_assoc, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
      ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, mul_one,
      ← MvPolynomial.X_pow_eq_monomial]
    rfl
  have hlit_eval : ∀ (j : Fin n) (a : Bool),
      (⟨N, etHomLitTerms isChar2 d₅ (j.1, a)⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) = etHomLitForm isChar2 n j a ^ d₅ := by
    intro j a
    have hy : 2 * j.1 + 2 < N := by omega
    have hx : 2 * j.1 + 3 < N := by omega
    rw [etHomLitTerms, etHomLitForm_eq]
    cases isChar2
    · change (⟨N, binomTwoVarTerms a (2 * j.1 + 2) (2 * j.1 + 3) d₅⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toMvPolynomial_binomTwoVarTerms hy hx]
      rfl
    · simp only [↓reduceIte]
      cases a
      · change (⟨N, [((1 : ℤ), cleanExps [(2 * j.1 + 2, d₅)])]⟩ :
            SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        rw [hsingle, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
          dite_eq_left hy, MvPolynomial.X_pow_eq_monomial]
        rfl
      · change (⟨N, binomTwoVarTerms false (2 * j.1 + 2) (2 * j.1 + 3) d₅⟩ :
            SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        simp only [↓reduceIte, one_mul]
        rw [toMvPolynomial_binomTwoVarTerms hy hx]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rfl
  have hflat : ∀ {α : Type} (l : List α) (f : α → List (ℤ × List (ℕ × ℕ))),
      (⟨N, l.flatMap f⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        (l.map fun a => (⟨N, f a⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R)).sum := by
    intro α l f
    induction l with
    | nil =>
      change (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = 0
      exact SparsePoly.toMvPolynomial_nil (Int.cast : ℤ → R) N
    | cons a as ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPolynomial_append, ih, List.map_cons, List.sum_cons]
  have hQ_term : ∀ (i : Fin n),
      (⟨N,
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i.1 + 1) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i.1) * (d₃ + 1) - d₃), (2 * i.1 + 3, d₃)])] ++
        mulLeftExpsTerms [(0, d₁ + (3 * i.1 + 2) * (d₃ + 1)),
          (1, d₂ + (3 * n + m - 3 * i.1 - 1) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms false (2 * i.1 + 2) (2 * i.1 + 3) d₄) ++
        (if isChar2 then
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i.1 + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄), (2 * i.1 + 2, d₄)])]
         else
          mulLeftExpsTerms [(0, d₁ + (3 * i.1 + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i.1 + 2) (2 * i.1 + 3) d₄))⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) = etHomQ isChar2 n m d₁ d₂ d₃ d₄ i := by
    intro i
    have hy : 2 * i.1 + 2 < N := by omega
    have hx : 2 * i.1 + 3 < N := by omega
    rw [SparsePoly.toMvPolynomial_append, SparsePoly.toMvPolynomial_append, hsingle,
      toMvPolynomial_mulLeftExpsTerms, hXY0pow, toMvPolynomial_binomTwoVarTerms hy hx, etHomQ_eq]
    congr 1
    · congr 1
      · rw [hXY0var _ _ _ _ hx, etHomQ1_eq]; rfl
      · rw [etHomQ2_eq]
        have hy_eq : (⟨2 * i.1 + 2, hy⟩ : Fin N) = homIdxY n i :=
          Fin.ext (homIdxY_val n i).symm
        have hx_eq : (⟨2 * i.1 + 3, hx⟩ : Fin N) = homIdxX n i :=
          Fin.ext (homIdxX_val n i).symm
        rw [hy_eq, hx_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · cases isChar2
      · change (⟨N, mulLeftExpsTerms [(0, d₁ + (3 * i.1 + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i.1 + 2) (2 * i.1 + 3) d₄)⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        rw [toMvPolynomial_mulLeftExpsTerms, hXY0pow, toMvPolynomial_binomTwoVarTerms hy hx,
          etHomQ3_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
        rfl
      · change (⟨N, [((1 : ℤ), cleanExps [(0, d₁ + (3 * i.1 + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄), (2 * i.1 + 2, d₄)])]⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        rw [hsingle, hXY0var _ _ _ _ hy, etHomQ3_eq]
        simp only [↓reduceIte]
        rfl
  dsimp only [etHomSparsePoly]
  rw [SparsePoly.toMvPolynomial_append, SparsePoly.toMvPolynomial_append,
    hsingle, hXY0pow, hflat, hflat, etHomPoly_eq]
  congr 1
  · congr 1
    rw [Fin.sum_univ_def]
    have hrange : ∀ (k : ℕ) (hk : k ≤ n) (g : ℕ → MvPolynomial (Fin N) R),
        ((List.range k).map g).sum = ((List.finRange k).map fun i : Fin k => g i.1).sum := by
      intro k _ g
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih (by omega), List.finRange_succ_last, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.map_map]
        rfl
    rw [hrange n le_rfl]
    congr 1
    rw [List.map_congr_left]
    intro i _
    exact hQ_term i
  · have hzip_sum : ∀ (l : List Norm3Clause) (off : ℕ)
        (g : Norm3Clause × ℕ → MvPolynomial (Fin N) R),
        ((l.zipIdx off).map g).sum = ∑ k : Fin l.length, g (l[k.1]'k.2, off + k.1) := by
      intro l
      induction l with
      | nil => intro off g; simp
      | cons c cs ih =>
        intro off g
        rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (off + 1)]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
          add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hzip_sum ψ.clauses 0]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := hψ _ (List.getElem_mem k.2)
    rw [toMvPolynomial_mulLeftExpsTerms, hXY0pow, toMvPolynomial_prodTerms,
      toMvPolynomial_prodTerms, etHomR_eq]
    simp only [zero_add]
    congr 1
    rw [← mul_assoc]
    have hl1 := hlit_eval
      ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
      (ψ.clauses[k.1]'k.2).l1.2
    have hl2 := hlit_eval
      ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hc.2.1 hc.2.2⟩
      (ψ.clauses[k.1]'k.2).l2.2
    have hl3 := hlit_eval ⟨(ψ.clauses[k.1]'k.2).l3.1, hc.2.2⟩ (ψ.clauses[k.1]'k.2).l3.2
    rw [hl1, hl2, hl3]

/-- Canonicality of `etHomSparsePoly` over any field `F` when `GoodBinomDeg F d₄` and
`GoodBinomDeg F d₅`. -/
theorem isCanonicalSparseRep_etHomSparsePoly {F : Type*} [Field F]
    {isChar2 : Bool} {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hg4 : GoodBinomDeg F d₄) (hg5 : GoodBinomDeg F d₅) :
    (etHomSparsePoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
  set n := ψ.numVars
  set m := ψ.clauses.length
  set N := 2 * n + 2
  have hcanon_single : ∀ (l : List (ℕ × ℕ)),
      (∀ e ∈ l, e.1 < N) → (l.map Prod.fst).Pairwise (· < ·) →
      (⟨N, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
    intro l hlt hsort
    rw [SparsePoly.isCanonicalSparseRep_iff]
    refine ⟨fun t ht => ?_, by simp⟩
    rcases List.mem_singleton.1 ht with rfl
    refine ⟨by simp, fun e he => ⟨hlt e (cleanExps_mem_pos he).1, (cleanExps_mem_pos he).2⟩,
      cleanExps_pairwise_lt hsort⟩
  have hx0_of_mulLeft : ∀ (e₀ e₁ : ℕ) (ts : List (ℤ × List (ℕ × ℕ))),
      (∀ t ∈ ts, ∀ e ∈ t.2, 2 ≤ e.1) →
      ∀ t ∈ mulLeftExpsTerms [(0, e₀), (1, e₁)] ts,
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) = e₀ := by
    intro e₀ e₁ ts hge t ht
    obtain ⟨u, hu, rfl⟩ := mem_mulLeftExpsTerms_iff.1 ht
    rw [SparsePoly.expsToFinsupp_append, expsToFinsupp_cleanExps,
      SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N),
      dite_eq_left (by omega : 1 < N), Finsupp.add_apply, Finsupp.add_apply,
      expsToFinsupp_apply_of_not_mem N (fun e he => by
        have := hge u hu e he; rw [homIdxX0_val]; omega), add_zero]
    have h1 : (Finsupp.single (⟨0, by omega⟩ : Fin N) e₀) (homIdxX0 n) = e₀ :=
      Finsupp.single_eq_same
    have h2 : (Finsupp.single (⟨1, by omega⟩ : Fin N) e₁) (homIdxX0 n) = 0 :=
      Finsupp.single_eq_of_ne (homIdxX0_ne_homIdxY0 n)
    rw [h1, h2, add_zero]
  have hx0_of_single3 : ∀ (e₀ e₁ v e : ℕ), 2 ≤ v → v < N →
      SparsePoly.expsToFinsupp N (cleanExps [(0, e₀), (1, e₁), (v, e)]) (homIdxX0 n) = e₀ := by
    intro e₀ e₁ v e hv hvN
    rw [expsToFinsupp_cleanExps, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < N), dite_eq_left (by omega : 1 < N), dite_eq_left hvN,
      Finsupp.add_apply, Finsupp.add_apply]
    have h1 : (Finsupp.single (⟨0, by omega⟩ : Fin N) e₀) (homIdxX0 n) = e₀ :=
      Finsupp.single_eq_same
    have h2 : (Finsupp.single (⟨1, by omega⟩ : Fin N) e₁) (homIdxX0 n) = 0 :=
      Finsupp.single_eq_of_ne (homIdxX0_ne_homIdxY0 n)
    have h3 : (Finsupp.single (⟨v, hvN⟩ : Fin N) e) (homIdxX0 n) = 0 :=
      Finsupp.single_eq_of_ne (fun h => by
        have := congrArg Fin.val h; rw [homIdxX0_val] at this; dsimp only at this; omega)
    rw [h1, h2, h3, add_zero, add_zero]
  let qOne : ℕ → List (ℤ × List (ℕ × ℕ)) := fun i =>
    [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
      (1, d₂ + (3 * n + m - 3 * i) * (d₃ + 1) - d₃), (2 * i + 3, d₃)])] ++
    mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
      (1, d₂ + (3 * n + m - 3 * i - 1) * (d₃ + 1) - d₄)]
      (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
    (if isChar2 then
      [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄), (2 * i + 2, d₄)])]
     else
      mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄)]
        (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄))
  have hqOne_canon : ∀ i < n,
      (⟨N, qOne i⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ qOne i,
        d₁ + (3 * i + 1) * (d₃ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) ∧
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) ≤ d₁ + (3 * i + 3) * (d₃ + 1) := by
    intro i hi
    have hy : 2 * i + 2 < N := by omega
    have hx : 2 * i + 3 < N := by omega
    have hbinom_ge2 : ∀ (s : Bool), ∀ t ∈ binomTwoVarTerms s (2 * i + 2) (2 * i + 3) d₄,
        ∀ e ∈ t.2, 2 ≤ e.1 := by
      intro s t ht e he
      rcases mem_binomTwoVarTerms_vars ht he with h | h <;> omega
    have h1 : (⟨N, [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i) * (d₃ + 1) - d₃), (2 * i + 3, d₃)])]⟩ :
        SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) :=
      hcanon_single _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                          rcases he with rfl | rfl | rfl <;> omega) (by simp)
    have h2 : (⟨N, mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i - 1) * (d₃ + 1) - d₄)]
        (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄)⟩ : SparsePoly ℤ).IsCanonicalSparseRep
        F (Int.cast : ℤ → F) :=
      isCanonicalSparseRep_mulLeftExpsTerms (cut := 2)
        (isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg4 false)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩)
        (by simp) (hbinom_ge2 false)
    have h3 : (⟨N, if isChar2 then
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄), (2 * i + 2, d₄)])]
        else
          mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄)⟩ : SparsePoly ℤ).IsCanonicalSparseRep
        F (Int.cast : ℤ → F) := by
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isCanonicalSparseRep_mulLeftExpsTerms (cut := 2)
          (isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg4 true)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩)
          (by simp) (hbinom_ge2 true)
      · simp only [↓reduceIte]
        refine hcanon_single _ (fun e he => ?_) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> omega
    have hx0_1 : ∀ t ∈ [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
        (1, d₂ + (3 * n + m - 3 * i) * (d₃ + 1) - d₃), (2 * i + 3, d₃)])],
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) = d₁ + (3 * i + 1) * (d₃ + 1) := by
      intro t ht; rcases List.mem_singleton.1 ht with rfl
      exact hx0_of_single3 _ _ _ _ (by omega) hx
    have hx0_2 := hx0_of_mulLeft (d₁ + (3 * i + 2) * (d₃ + 1))
      (d₂ + (3 * n + m - 3 * i - 1) * (d₃ + 1) - d₄) _ (hbinom_ge2 false)
    have hx0_3 : ∀ t ∈ (if isChar2 then
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄), (2 * i + 2, d₄)])]
        else
          mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄)),
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) = d₁ + (3 * i + 3) * (d₃ + 1) := by
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hx0_of_mulLeft (d₁ + (3 * i + 3) * (d₃ + 1))
          (d₂ + (3 * n + m - 3 * i - 2) * (d₃ + 1) - d₄) _ (hbinom_ge2 true)
      · simp only [↓reduceIte]
        intro t ht; rcases List.mem_singleton.1 ht with rfl
        exact hx0_of_single3 _ _ _ _ (by omega) hy
    have h12 := isCanonicalSparseRep_append h1 h2 fun t₁ ht₁ t₂ ht₂ hEq => by
      have := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
      rw [hx0_1 t₁ ht₁, hx0_2 t₂ ht₂] at this; nlinarith
    have h123 := isCanonicalSparseRep_append h12 h3 fun t₁ ht₁ t₂ ht₂ hEq => by
      have := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
      rw [hx0_3 t₂ ht₂] at this
      rcases List.mem_append.1 ht₁ with h | h
      · rw [hx0_1 t₁ h] at this; nlinarith
      · rw [hx0_2 t₁ h] at this; nlinarith
    refine ⟨h123, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rw [hx0_1 t h']; exact ⟨le_rfl, by nlinarith⟩
      · rw [hx0_2 t h']; exact ⟨by nlinarith, by nlinarith⟩
    · rw [hx0_3 t h]; exact ⟨by nlinarith, le_rfl⟩
  have hQ_block : ∀ k ≤ n,
      (⟨N, (List.range k).flatMap qOne⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ (List.range k).flatMap qOne,
        d₁ + (d₃ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) ∧
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) ≤ d₁ + 3 * k * (d₃ + 1) := by
    intro k hk
    induction k with
    | zero => refine ⟨by rw [SparsePoly.isCanonicalSparseRep_iff]; simp, by simp⟩
    | succ k ih =>
      obtain ⟨hprev, hprev_bd⟩ := ih (by omega)
      obtain ⟨hcur, hcur_bd⟩ := hqOne_canon k (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨isCanonicalSparseRep_append hprev hcur fun t₁ ht₁ t₂ ht₂ hEq => ?_, fun t ht => ?_⟩
      · have hAt := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
        have := hprev_bd t₁ ht₁; have := hcur_bd t₂ ht₂; nlinarith
      · rcases List.mem_append.1 ht with h | h
        · have := hprev_bd t h; exact ⟨this.1, by nlinarith⟩
        · have := hcur_bd t h; exact ⟨by nlinarith, by nlinarith⟩
  have hlit_canon : ∀ (j : ℕ) (a : Bool), j < n →
      (⟨N, etHomLitTerms isChar2 d₅ (j, a)⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ →
        F) ∧
      ∀ t ∈ etHomLitTerms isChar2 d₅ (j, a), ∀ e ∈ t.2, 2 * j + 2 ≤ e.1 ∧ e.1 ≤ 2 * j + 3 := by
    intro j a hj
    have hy : 2 * j + 2 < N := by omega
    have hx : 2 * j + 3 < N := by omega
    have hbin_bd : ∀ (s : Bool), ∀ t ∈ binomTwoVarTerms s (2 * j + 2) (2 * j + 3) d₅,
        ∀ e ∈ t.2, 2 * j + 2 ≤ e.1 ∧ e.1 ≤ 2 * j + 3 := by
      intro s t ht e he
      rcases mem_binomTwoVarTerms_vars ht he with h | h <;> omega
    rw [etHomLitTerms]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg5 a, hbin_bd a⟩
    · simp only [↓reduceIte]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hcanon_single _
          (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hy) (by simp), ?_⟩
        intro t ht e he
        rcases List.mem_singleton.1 ht with rfl
        have hmem := (cleanExps_mem_pos he).1
        simp only [List.mem_singleton] at hmem; subst hmem; omega
      · simp only [↓reduceIte]
        exact ⟨isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg5 false, hbin_bd false⟩
  let rOne : Norm3Clause × ℕ → List (ℤ × List (ℕ × ℕ)) := fun ck =>
    mulLeftExpsTerms [(0, d₁ + (3 * n + ck.2 + 1) * (d₃ + 1)),
      (1, d₂ + (m - ck.2) * (d₃ + 1) - 3 * d₅)]
      (prodTerms (etHomLitTerms isChar2 d₅ ck.1.l1)
        (prodTerms (etHomLitTerms isChar2 d₅ ck.1.l2) (etHomLitTerms isChar2 d₅ ck.1.l3)))
  have hrOne_canon : ∀ (c : Norm3Clause) (k : ℕ), c.WellFormed n → k < m →
      (⟨N, rOne (c, k)⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ rOne (c, k),
        SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) = d₁ + (3 * n + k + 1) * (d₃ + 1) := by
    intro c k hc hk
    have h1 := hlit_canon c.l1.1 c.l1.2 (by have := hc.1; have := hc.2.1; have := hc.2.2; omega)
    have h2 := hlit_canon c.l2.1 c.l2.2 (by have := hc.2.1; have := hc.2.2; omega)
    have h3 := hlit_canon c.l3.1 c.l3.2 hc.2.2
    have h23 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l3.1 + 2) h2.1 h3.1
      (fun t ht e he => by have := (h2.2 t ht e he).2; have := hc.2.1; omega)
      (fun t ht e he => (h3.2 t ht e he).1)
    have h23_ge : ∀ t ∈ prodTerms (etHomLitTerms isChar2 d₅ c.l2) (etHomLitTerms isChar2 d₅ c.l3),
        ∀ e ∈ t.2, 2 * c.l2.1 + 2 ≤ e.1 := by
      intro t ht e he
      obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht
      rcases List.mem_append.1 he with h | h
      · exact (h2.2 t₂ ht₂ e h).1
      · have := (h3.2 t₃ ht₃ e h).1; have := hc.2.1; omega
    have h123 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l2.1 + 2) h1.1 h23
      (fun t ht e he => by have := (h1.2 t ht e he).2; have := hc.1; omega) h23_ge
    have h123_ge2 : ∀ t ∈ prodTerms (etHomLitTerms isChar2 d₅ c.l1)
        (prodTerms (etHomLitTerms isChar2 d₅ c.l2) (etHomLitTerms isChar2 d₅ c.l3)),
        ∀ e ∈ t.2, 2 ≤ e.1 := by
      intro t ht e he
      obtain ⟨t₁, ht₁, t₂₃, ht₂₃, rfl⟩ := mem_prodTerms_iff.1 ht
      rcases List.mem_append.1 he with h | h
      · have := (h1.2 t₁ ht₁ e h).1; omega
      · have := h23_ge t₂₃ ht₂₃ e h; omega
    exact ⟨isCanonicalSparseRep_mulLeftExpsTerms (cut := 2) h123
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩)
        (by simp) h123_ge2,
      hx0_of_mulLeft (d₁ + (3 * n + k + 1) * (d₃ + 1)) _ _ h123_ge2⟩
  have hR_block : ∀ (l : List Norm3Clause) (off : ℕ),
      (∀ c ∈ l, c.WellFormed n) → off + l.length ≤ m →
      (⟨N, (l.zipIdx off).flatMap rOne⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ (l.zipIdx off).flatMap rOne,
        d₁ + (3 * n + off + 1) * (d₃ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) := by
    intro l
    induction l with
    | nil =>
      intro off _ _
      refine ⟨by rw [SparsePoly.isCanonicalSparseRep_iff]; simp, by simp⟩
    | cons c cs ih =>
      intro off hwf hlen
      rw [List.length_cons] at hlen
      obtain ⟨hc_can, hc_x0⟩ := hrOne_canon c off (hwf c (by simp)) (by omega)
      obtain ⟨hcs_can, hcs_bd⟩ := ih (off + 1)
        (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')) (by omega)
      rw [List.zipIdx_cons, List.flatMap_cons]
      refine ⟨isCanonicalSparseRep_append hc_can hcs_can fun t₁ ht₁ t₂ ht₂ hEq => ?_,
        fun t ht => ?_⟩
      · have hAt := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
        rw [hc_x0 t₁ ht₁] at hAt
        have := hcs_bd t₂ ht₂; nlinarith
      · rcases List.mem_append.1 ht with h | h
        · rw [hc_x0 t h]
        · have := hcs_bd t h; nlinarith
  have hHead : (⟨N, [((1 : ℤ), cleanExps [(0, d₁),
      (1, d₂ + (3 * n + m + 1) * (d₃ + 1))])]⟩ : SparsePoly ℤ).IsCanonicalSparseRep
      F (Int.cast : ℤ → F) :=
    hcanon_single _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with rfl | rfl <;> omega) (by simp)
  have hHead_x0 : ∀ t ∈ [((1 : ℤ), cleanExps [(0, d₁),
      (1, d₂ + (3 * n + m + 1) * (d₃ + 1))])],
      SparsePoly.expsToFinsupp N t.2 (homIdxX0 n) = d₁ := by
    intro t ht; rcases List.mem_singleton.1 ht with rfl
    rw [expsToFinsupp_cleanExps, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
      SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N),
      dite_eq_left (by omega : 1 < N), Finsupp.add_apply]
    have h1 : (Finsupp.single (⟨0, by omega⟩ : Fin N) d₁) (homIdxX0 n) = d₁ :=
      Finsupp.single_eq_same
    have h2 : (Finsupp.single (⟨1, by omega⟩ : Fin N)
        (d₂ + (3 * n + m + 1) * (d₃ + 1))) (homIdxX0 n) = 0 :=
      Finsupp.single_eq_of_ne (homIdxX0_ne_homIdxY0 n)
    rw [h1, h2, add_zero]
  obtain ⟨hQ_can, hQ_bd⟩ := hQ_block n le_rfl
  obtain ⟨hR_can, hR_bd⟩ := hR_block ψ.clauses 0 hψ (by simp [m])
  have hHQ : (⟨N, [((1 : ℤ), cleanExps [(0, d₁),
      (1, d₂ + (3 * n + m + 1) * (d₃ + 1))])] ++ (List.range n).flatMap qOne⟩ :
      SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) :=
    isCanonicalSparseRep_append hHead hQ_can fun t₁ ht₁ t₂ ht₂ hEq => by
      have hAt := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
      rw [hHead_x0 t₁ ht₁] at hAt
      have := hQ_bd t₂ ht₂; nlinarith
  exact isCanonicalSparseRep_append hHQ hR_can fun t₁ ht₁ t₂ ht₂ hEq => by
    have hAt := congrArg (fun f : Fin N →₀ ℕ => f (homIdxX0 n)) hEq
    have hR := hR_bd t₂ ht₂
    rcases List.mem_append.1 ht₁ with h | h
    · rw [hHead_x0 t₁ h] at hAt; nlinarith
    · have := hQ_bd t₁ h; nlinarith

/-- **Observations 3.5 & 3.7 (`ETSparse_NPhard.tex:166-168`, `325-327`)**: exact sparsity of
`etHomPoly` in characteristic `≠ 2`, and sharp lower/upper bounds in characteristic `2`. -/
theorem etHomPoly_sparsity_bounds {F : Type*} [Field F]
    {isChar2 : Bool} {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hg4 : GoodBinomDeg F d₄) (hg5 : GoodBinomDeg F d₅) :
    (isChar2 = false →
      polySparsity (etHomPoly (R := F) false d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1) =
        1 + ψ.numVars * (2 * d₄ + 3) + ψ.clauses.length * (d₅ + 1) ^ 3) ∧
    (isChar2 = true →
      1 + ψ.numVars * (d₄ + 3) + (d₅ + 1) ^ 3 ≤
        polySparsity (etHomPoly (R := F) true d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1) ∧
      polySparsity (etHomPoly (R := F) true d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1) ≤
        1 + ψ.numVars * (d₄ + 3) + ψ.clauses.length * (d₅ + 1) ^ 3) := by
  have hcan := isCanonicalSparseRep_etHomSparsePoly (F := F) (isChar2 := isChar2)
    (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) hψ.2.2.1 hg4 hg5
  have hsp_len : polySparsity (etHomPoly (R := F) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1) =
      (etHomSparsePoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ).terms.length := by
    rw [← toMvPolynomial_etHomSparsePoly (R := F) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1]
    exact hcan.card_support_eq_length
  have hlen_flat_const : ∀ {α : Type} (l : List α) (f : α → List (ℤ × List (ℕ × ℕ))) (c : ℕ),
      (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
    intro α l f c hf
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, hf a (by simp),
        ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, add_comm]
  constructor
  · intro hfalse
    subst hfalse
    rw [hsp_len, etHomSparsePoly]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i =>
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i) * (d₃ + 1) - d₃),
          (2 * i + 3, d₃)])] ++
        mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 1) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
        mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 2) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄)).length =
        ψ.numVars * (2 * d₄ + 3) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i =>
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i) * (d₃ + 1) - d₃),
            (2 * i + 3, d₃)])] ++
          mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 1) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
          mulLeftExpsTerms [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 2) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms true (2 * i + 2) (2 * i + 3) d₄))
        (2 * d₄ + 3) (fun i _ => by
          simp only [List.length_append, List.length_singleton, length_mulLeftExpsTerms,
            length_binomTwoVarTerms]
          omega)
      simpa [List.length_range] using this
    have hr_len : (ψ.clauses.zipIdx.flatMap fun ck =>
        mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
          (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
          (prodTerms (etHomLitTerms false d₅ ck.1.l1)
            (prodTerms (etHomLitTerms false d₅ ck.1.l2)
              (etHomLitTerms false d₅ ck.1.l3)))).length =
        ψ.clauses.length * (d₅ + 1) ^ 3 := by
      have := hlen_flat_const ψ.clauses.zipIdx
        (fun ck =>
          mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
            (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
            (prodTerms (etHomLitTerms false d₅ ck.1.l1)
              (prodTerms (etHomLitTerms false d₅ ck.1.l2)
                (etHomLitTerms false d₅ ck.1.l3))))
        ((d₅ + 1) ^ 3) (fun ck _ => by
          simp only [length_mulLeftExpsTerms, length_prodTerms, etHomLitTerms, Bool.false_eq_true,
            ↓reduceIte, length_binomTwoVarTerms]
          ring)
      simpa [List.length_zipIdx] using this
    rw [hq_len, hr_len]
  · intro htrue
    subst htrue
    rw [hsp_len, etHomSparsePoly]
    simp only [↓reduceIte, List.length_append, List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i =>
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i) * (d₃ + 1) - d₃),
          (2 * i + 3, d₃)])] ++
        mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 1) * (d₃ + 1) - d₄)]
          (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
        [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
          (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 2) * (d₃ + 1) - d₄),
          (2 * i + 2, d₄)])]).length =
        ψ.numVars * (d₄ + 3) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i =>
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 1) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i) * (d₃ + 1) - d₃),
            (2 * i + 3, d₃)])] ++
          mulLeftExpsTerms [(0, d₁ + (3 * i + 2) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 1) * (d₃ + 1) - d₄)]
            (binomTwoVarTerms false (2 * i + 2) (2 * i + 3) d₄) ++
          [((1 : ℤ), cleanExps [(0, d₁ + (3 * i + 3) * (d₃ + 1)),
            (1, d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i - 2) * (d₃ + 1) - d₄),
            (2 * i + 2, d₄)])])
        (d₄ + 3) (fun i _ => by
          simp only [List.length_append, List.length_singleton, length_mulLeftExpsTerms,
            length_binomTwoVarTerms]
          omega)
      simpa [List.length_range] using this
    rw [hq_len]
    obtain ⟨c₀, rest, hcl_eq, hc₀_all⟩ := hψ.2.2.2.2
    have hlit_le : ∀ lit : ℕ × Bool, (etHomLitTerms true d₅ lit).length ≤ d₅ + 1 := by
      intro lit; unfold etHomLitTerms; split_ifs <;> simp [length_binomTwoVarTerms]
    have hlit_true : ∀ lit : ℕ × Bool, lit.2 = true →
      (etHomLitTerms true d₅ lit).length = d₅ + 1 := by
      intro lit hl; unfold etHomLitTerms; simp [hl, length_binomTwoVarTerms]
    have hr_lo : (d₅ + 1) ^ 3 ≤
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
            (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
            (prodTerms (etHomLitTerms true d₅ ck.1.l1)
              (prodTerms (etHomLitTerms true d₅ ck.1.l2)
                (etHomLitTerms true d₅ ck.1.l3)))).length := by
      rw [hcl_eq, List.zipIdx_cons, List.flatMap_cons, List.length_append]
      have hc0 : (mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + 0 + 1) * (d₃ + 1)),
          (1, d₂ + ((c₀ :: rest).length - 0) * (d₃ + 1) - 3 * d₅)]
          (prodTerms (etHomLitTerms true d₅ c₀.l1)
            (prodTerms (etHomLitTerms true d₅ c₀.l2)
              (etHomLitTerms true d₅ c₀.l3)))).length = (d₅ + 1) ^ 3 := by
        rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms, hlit_true c₀.l1 hc₀_all.1,
          hlit_true c₀.l2 hc₀_all.2.1, hlit_true c₀.l3 hc₀_all.2.2]
        ring
      exact hc0 ▸ Nat.le_add_right _ _
    have hr_hi :
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
            (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
            (prodTerms (etHomLitTerms true d₅ ck.1.l1)
              (prodTerms (etHomLitTerms true d₅ ck.1.l2)
                (etHomLitTerms true d₅ ck.1.l3)))).length ≤
        ψ.clauses.length * (d₅ + 1) ^ 3 := by
      have hgen : ∀ l : List (Norm3Clause × ℕ),
          (l.flatMap fun ck =>
            mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
              (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
              (prodTerms (etHomLitTerms true d₅ ck.1.l1)
                (prodTerms (etHomLitTerms true d₅ ck.1.l2)
                  (etHomLitTerms true d₅ ck.1.l3)))).length ≤
          l.length * (d₅ + 1) ^ 3 := by
        intro l
        induction l with
        | nil => simp
        | cons ck cks ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul cks.length]
          have hck : (mulLeftExpsTerms [(0, d₁ + (3 * ψ.numVars + ck.2 + 1) * (d₃ + 1)),
              (1, d₂ + (ψ.clauses.length - ck.2) * (d₃ + 1) - 3 * d₅)]
              (prodTerms (etHomLitTerms true d₅ ck.1.l1)
                (prodTerms (etHomLitTerms true d₅ ck.1.l2)
                  (etHomLitTerms true d₅ ck.1.l3)))).length ≤ (d₅ + 1) ^ 3 := by
            rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms]
            have h1 := hlit_le ck.1.l1
            have h2 := hlit_le ck.1.l2
            have h3 := hlit_le ck.1.l3
            calc _ ≤ (d₅ + 1) * ((d₅ + 1) * (d₅ + 1)) :=
                  Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
              _ = (d₅ + 1) ^ 3 := by ring
          exact (Nat.add_le_add hck ih).trans (by rw [add_comm])
      simpa [List.length_zipIdx] using hgen ψ.clauses.zipIdx
    omega

end Papers.arxiv_2410_12251
