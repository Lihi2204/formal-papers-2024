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

public import Papers.arxiv_2410_12251.ETSupportCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# NP-hardness of Constant-Support Equivalence Testing ($\mathrm{ETsupport}$, Theorem 3)

This module completes Section 5 (`ETCSP.tex`) and Appendix D (`Appendix.tex` §D) for **every**
constant support parameter $\sigma \ge 5$ (both even and odd) and **every** field `F` with
$\mathrm{char}(F) = 0$ or $\mathrm{char}(F) > \sigma + 1$:

- Constructive canonical sparse representation (`etSupSparsePoly`, `toMvPolynomial_etSupSparsePoly`,
  `isCanonicalSparseRep_etSupSparsePoly`) and polynomial-time computability in both binary-exponent
  encoding (for all valid characteristics) and unary-exponent encoding (for characteristic `0`).
- **Theorem 3 (`Results.tex:77-86`, `Theorem: ETsupport NP-hard`)**:
  - `theorem_etSupport_npHard` and `theorem_etSupport_npHard_direct` (binary exponents, all fields
    with `ringChar F = 0 ∨ σ + 1 < ringChar F`).
  - `theorem_promiseETsupport_npHard` ($(\sigma + 1)$-to-$\sigma$ promise version, binary
    exponents).
  - `theorem_etSupport_npHard_charZero_unary` and `theorem_promiseETsupport_npHard_charZero_unary`
    (unary exponents in characteristic `0`, matching the Remark after Theorem 3).
- Unconditional non-degenerate witness (`witness_etSupport`) covering both odd $\sigma = 5$ (over
  `ℚ` and `ZMod 7`) and even $\sigma = 6$ (over `ℚ`).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### Constructive sparse representation and polynomial-time certificates -/

section ETSupportRep

/-- Constructive term list for one $\mathrm{ETsupport}$ literal factor:
`y_j^2` if `a = false`, and `(y_j - x_j)^3 = y_j^3 - 3 y_j^2 x_j + 3 y_j x_j^2 - x_j^3` if
`a = true`. -/
@[expose] def etSupLitTerms (lit : ℕ × Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if lit.2 then
    [(1, [(2 * lit.1, 3)]), (-3, [(2 * lit.1, 2), (2 * lit.1 + 1, 1)]),
     (3, [(2 * lit.1, 1), (2 * lit.1 + 1, 2)]), (-1, [(2 * lit.1 + 1, 3)])]
  else
    [(1, [(2 * lit.1, 2)])]

/-- Exponent list `[(2n, 1), ..., (2n + σ - 6, 1)]` for the auxiliary product `z_1 ⋯ z_{σ-5}`. -/
@[expose] def etSupZExps (n σ : ℕ) : List (ℕ × ℕ) :=
  (List.range (σ - 5)).map fun t => (2 * n + t, 1)

/-- Constructive sparse representation of `etSupPoly p σ ψ`. -/
@[expose] def etSupSparsePoly (p σ : ℕ) (ψ : Norm3CNF) : SparsePoly ℤ :=
  let n := ψ.numVars
  let pqTerms : List (ℤ × List (ℕ × ℕ)) :=
    (etSupPQSets n σ).zipIdx.map fun st =>
      ((1 : ℤ), st.1.map fun v => (v, etSupDeg p σ st.2))
  let zExps := etSupZExps n σ
  let rTerms : List (ℤ × List (ℕ × ℕ)) :=
    ψ.clauses.flatMap fun c =>
      (prodTerms (etSupLitTerms c.l1)
        (prodTerms (etSupLitTerms c.l2) (etSupLitTerms c.l3))).map fun t => (t.1, t.2 ++ zExps)
  ⟨2 * n + (σ - 5), pqTerms ++ rTerms⟩

/-- Polynomial-time computability of `rangeKSubsets k` for every fixed constant `k`. -/
private theorem computableInPolyTime_rangeKSubsets (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => rangeKSubsets k p.1 p.2)
      (encPair encUnary encUnary) (encList (encList encUnary)) := by
  induction k with
  | zero =>
    simp only [rangeKSubsets_zero]
    exact ComputableInPolyTime.const [[]]
  | succ k ih =>
    simp only [rangeKSubsets_succ]
    let encIn := encPair encUnary encUnary
    let encStep := encPair encIn encUnary
    have hrec : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => rangeKSubsets k (q.1.1 + q.2 + 1) q.1.2)
        encStep (encList (encList encUnary)) := by
      have ha : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => (q.1.1 + q.2 + 1, q.1.2)) encStep encIn := by fun_prop
      exact ih.comp ha
    have hcons : ComputableInPolyTime (fun r : ℕ × List ℕ => r.1 :: r.2)
        (encPair encUnary (encList encUnary)) (encList encUnary) := by fun_prop
    have hval : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + q.2) encStep encUnary := by
      fun_prop
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (rangeKSubsets k (q.1.1 + q.2 + 1) q.1.2).map ((q.1.1 + q.2) :: ·))
        encStep (encList (encList encUnary)) :=
      ComputableInPolyTime.mapWith hcons hval hrec
    have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.2 - p.1))
        encIn (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id' hrng

private theorem computableInPolyTime_etSupPSets (σ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => etSupPSets n σ) encUnary (encList (encList encUnary)) := by
  simp only [etSupPSets_eq]
  have hsub : ComputableInPolyTime (fun n : ℕ => rangeKSubsets σ 0 (n + (σ - 5)))
      encUnary (encList (encList encUnary)) := by
    have ha : ComputableInPolyTime (fun n : ℕ => (0, n + (σ - 5)))
        encUnary (encPair encUnary encUnary) := by fun_prop
    exact (computableInPolyTime_rangeKSubsets σ).comp ha
  have hval : ComputableInPolyTime (fun q : ℕ × ℕ => etSupXZVal q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
    simp only [etSupXZVal_eq]
    have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 < q.1))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.2 + 1)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1 + (q.2 - q.1))
        (encPair encUnary encUnary) encUnary := by fun_prop
    have hite := ComputableInPolyTime.ite hlt h1 h2
    have heq_fn :
        (fun q : ℕ × ℕ => if decide (q.2 < q.1) then 2 * q.2 + 1 else 2 * q.1 + (q.2 - q.1)) =
        (fun q : ℕ × ℕ => if q.2 < q.1 then 2 * q.2 + 1 else 2 * q.1 + (q.2 - q.1)) := by
      funext q; by_cases h : q.2 < q.1 <;> simp [h]
    exact heq_fn ▸ hite
  have hrow : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.map (etSupXZVal p.1))
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.mapWith hval (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hsub

private theorem computableInPolyTime_etSupQSets (σ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => etSupQSets n σ) encUnary (encList (encList encUnary)) := by
  simp only [etSupQSets_eq]
  by_cases hev : σ % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hsub : ComputableInPolyTime (fun n : ℕ => rangeKSubsets (σ / 2) 0 n)
        encUnary (encList (encList encUnary)) := by
      have ha : ComputableInPolyTime (fun n : ℕ => (0, n))
          encUnary (encPair encUnary encUnary) := by fun_prop
      exact (computableInPolyTime_rangeKSubsets (σ / 2)).comp ha
    have hpair : ComputableInPolyTime (fun q : Unit × ℕ => [2 * q.2, 2 * q.2 + 1])
        (encPair encUnit encUnary) (encList encUnary) := by fun_prop
    have hrow : ComputableInPolyTime
        (fun p : Unit × List ℕ => p.2.flatMap fun i => [2 * i, 2 * i + 1])
        (encPair encUnit (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.flatMapWith hpair (ComputableInPolyTime.const ())
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.mapWith hrow (ComputableInPolyTime.const ()) hsub
  · simp only [hev, ↓reduceIte]
    have hsub : ComputableInPolyTime (fun n : ℕ => rangeKSubsets (σ / 2 + 1) 0 n)
        encUnary (encList (encList encUnary)) := by
      have ha : ComputableInPolyTime (fun n : ℕ => (0, n))
          encUnary (encPair encUnary encUnary) := by fun_prop
      exact (computableInPolyTime_rangeKSubsets (σ / 2 + 1)).comp ha
    have hcell : ComputableInPolyTime
        (fun q : ℕ × ℕ => if q.2 = q.1 then [2 * q.2 + 1] else [2 * q.2, 2 * q.2 + 1])
        (encPair encUnary encUnary) (encList encUnary) := by
      have heq : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = q.1))
          (encPair encUnary encUnary) encBool :=
        ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
      have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => [2 * q.2 + 1])
          (encPair encUnary encUnary) (encList encUnary) := by fun_prop
      have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => [2 * q.2, 2 * q.2 + 1])
          (encPair encUnary encUnary) (encList encUnary) := by fun_prop
      have hite := ComputableInPolyTime.ite heq h1 h2
      have heq_fn :
          (fun q : ℕ × ℕ => if decide (q.2 = q.1) then [2 * q.2 + 1] else [2 * q.2, 2 * q.2 + 1]) =
          (fun q : ℕ × ℕ => if q.2 = q.1 then [2 * q.2 + 1] else [2 * q.2, 2 * q.2 + 1]) := by
        funext q; by_cases h : q.2 = q.1 <;> simp [h]
      exact heq_fn ▸ hite
    have hinner : ComputableInPolyTime
        (fun p : List ℕ × ℕ => p.1.flatMap fun i => if i =
          p.2 then [2 * i + 1] else [2 * i, 2 * i + 1])
        (encPair (encList encUnary) encUnary) (encList encUnary) :=
      ComputableInPolyTime.flatMapWith hcell (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)
    have houter : ComputableInPolyTime
        (fun q : Unit × List ℕ =>
          q.2.map fun r => q.2.flatMap fun i => if i = r then [2 * i + 1] else [2 * i, 2 * i + 1])
        (encPair encUnit (encList encUnary)) (encList (encList encUnary)) :=
      ComputableInPolyTime.mapWith hinner (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.flatMapWith houter (ComputableInPolyTime.const ()) hsub

private theorem computableInPolyTime_etSupPQSets (σ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => etSupPQSets n σ) encUnary (encList (encList encUnary)) := by
  simp only [etSupPQSets_eq]
  exact (ComputableInPolyTime.listAppend (encList encUnary)).comp
    (ComputableInPolyTime.pair (computableInPolyTime_etSupPSets σ)
      (computableInPolyTime_etSupQSets σ))

private theorem computableInPolyTime_etSupDeg_binary (p σ : ℕ) :
    ComputableInPolyTime (etSupDeg p σ) encUnary encNat := by
  have heq : (fun t => if 2 ≤ p then p ^ (t + 1) - 1 else σ + 1 + t) = etSupDeg p σ := by
    funext t; exact (etSupDeg_eq p σ t).symm
  rw [← heq]
  by_cases hp : 2 ≤ p
  · simp only [hp, ↓reduceIte]
    exact ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const p)
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  · simp only [hp, ↓reduceIte]
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (σ + 1))
        ComputableInPolyTime.id')

private theorem computableInPolyTime_etSupDeg_charZero_unary (σ : ℕ) :
    ComputableInPolyTime (etSupDeg 0 σ) encUnary encUnary := by
  have heq : (fun t => if 2 ≤ 0 then 0 ^ (t + 1) - 1 else σ + 1 + t) = etSupDeg 0 σ := by
    funext t; exact (etSupDeg_eq 0 σ t).symm
  rw [← heq]
  simp only [show ¬(2 ≤ 0) by decide, ↓reduceIte]
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (σ + 1))
    ComputableInPolyTime.id'

/-- Convert a term list's exponent encoding from unary to any target `encExp` in poly-time. -/
private theorem computableInPolyTime_terms_unary_to_gen (encExp : ℕ ↪ List Bool)
    (hconv : ComputableInPolyTime (fun k : ℕ => k) encUnary encExp) :
    ComputableInPolyTime
      (fun ts : List (ℤ × List (ℕ × ℕ)) => ts)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary))))
      (encList (encPair encIntBin (encList (encPair encUnary encExp)))) := by
  let encE₁ := encPair encUnary encUnary
  let encE₂ := encPair encUnary encExp
  let encT₁ := encPair encIntBin (encList encE₁)
  let encT₂ := encPair encIntBin (encList encE₂)
  have hPair : ComputableInPolyTime (fun q : Unit × (ℕ × ℕ) => (q.2.1, q.2.2))
      (encPair encUnit encE₁) encE₂ :=
    ComputableInPolyTime.pair
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (hconv.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hExps : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => l.map fun e => (e.1, e.2))
      (encList encE₁) (encList encE₂) :=
    ComputableInPolyTime.mapWith hPair (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have hTerm : ComputableInPolyTime
      (fun q : Unit × (ℤ × List (ℕ × ℕ)) => (q.2.1, q.2.2.map fun e => (e.1, e.2)))
      (encPair encUnit encT₁) encT₂ :=
    ComputableInPolyTime.pair
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (hExps.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hMap : ComputableInPolyTime
      (fun ts : List (ℤ × List (ℕ × ℕ)) => ts.map fun t => (t.1, t.2.map fun e => (e.1, e.2)))
      (encList encT₁) (encList encT₂) :=
    ComputableInPolyTime.mapWith hTerm (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have heq : (fun ts : List (ℤ × List (ℕ × ℕ)) =>
      ts.map fun t => (t.1, t.2.map fun e => (e.1, e.2))) = fun ts => ts := by
    funext ts; simp
  exact heq ▸ hMap

/-- Poly-time certificate for `etSupLitTerms` with unary exponents. -/
private theorem computableInPolyTime_etSupLitTerms_unary :
    ComputableInPolyTime etSupLitTerms (encPair encUnary encBool)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encIn := encPair encUnary encBool
  let encE := encPair encUnary encUnary
  let encT := encPair encIntBin (encList encE)
  have hcons' : ∀ {α : Type} (enc : α ↪ List Bool) {f : ℕ × Bool → α} {g : ℕ × Bool → List α},
      ComputableInPolyTime f encIn enc → ComputableInPolyTime g encIn (encList enc) →
      ComputableInPolyTime (fun p => f p :: g p) encIn (encList enc) := by
    intro α enc f g hf hg
    have h := (ComputableInPolyTime.cons enc).comp (ComputableInPolyTime.pair hf hg)
    have heq : ((fun q : α × List α => q.1 :: q.2) ∘ fun p => (f p, g p)) =
        fun p => f p :: g p := by funext p; rfl
    exact heq ▸ h
  have h2j : ComputableInPolyTime (fun p : ℕ × Bool => 2 * p.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) (ComputableInPolyTime.fst _ _)
  have h2j1 : ComputableInPolyTime (fun p : ℕ × Bool => 2 * p.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 1)
  have hnilE : ComputableInPolyTime (fun _ : ℕ × Bool => ([] : List (ℕ × ℕ)))
      encIn (encList encE) := ComputableInPolyTime.const []
  have hnilT : ComputableInPolyTime (fun _ : ℕ × Bool => ([] : List (ℤ × List (ℕ × ℕ))))
      encIn (encList encT) := ComputableInPolyTime.const []
  have hmk1 : ∀ (c : ℤ) (e : ℕ),
      ComputableInPolyTime (fun p : ℕ × Bool => (c, [(2 * p.1, e)])) encIn encT := fun c e =>
    ComputableInPolyTime.pair
      (ComputableInPolyTime.const c : ComputableInPolyTime _ encIn encIntBin)
      (hcons' encE
        (ComputableInPolyTime.pair h2j
          (ComputableInPolyTime.const e : ComputableInPolyTime _ encIn encUnary)) hnilE)
  have hmk1x : ∀ (c : ℤ) (e : ℕ),
      ComputableInPolyTime (fun p : ℕ × Bool => (c, [(2 * p.1 + 1, e)])) encIn encT := fun c e =>
    ComputableInPolyTime.pair
      (ComputableInPolyTime.const c : ComputableInPolyTime _ encIn encIntBin)
      (hcons' encE
        (ComputableInPolyTime.pair h2j1
          (ComputableInPolyTime.const e : ComputableInPolyTime _ encIn encUnary)) hnilE)
  have hmk2 : ∀ (c : ℤ) (e₁ e₂ : ℕ),
      ComputableInPolyTime (fun p : ℕ × Bool => (c, [(2 * p.1, e₁), (2 * p.1 + 1, e₂)]))
        encIn encT := fun c e₁ e₂ =>
    ComputableInPolyTime.pair
      (ComputableInPolyTime.const c : ComputableInPolyTime _ encIn encIntBin)
      (hcons' encE
        (ComputableInPolyTime.pair h2j
          (ComputableInPolyTime.const e₁ : ComputableInPolyTime _ encIn encUnary))
        (hcons' encE
          (ComputableInPolyTime.pair h2j1
            (ComputableInPolyTime.const e₂ : ComputableInPolyTime _ encIn encUnary)) hnilE))
  have hthen : ComputableInPolyTime
      (fun p : ℕ × Bool =>
        [((1 : ℤ), [(2 * p.1, 3)]), (-3, [(2 * p.1, 2), (2 * p.1 + 1, 1)]),
         (3, [(2 * p.1, 1), (2 * p.1 + 1, 2)]), (-1, [(2 * p.1 + 1, 3)])])
      encIn (encList encT) :=
    hcons' encT (hmk1 1 3)
      (hcons' encT (hmk2 (-3) 2 1)
        (hcons' encT (hmk2 3 1 2)
          (hcons' encT (hmk1x (-1) 3) hnilT)))
  have helse : ComputableInPolyTime
      (fun p : ℕ × Bool => [((1 : ℤ), [(2 * p.1, 2)])]) encIn (encList encT) :=
    hcons' encT (hmk1 1 2) hnilT
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.snd encUnary encBool) hthen helse
  have heq : (fun p : ℕ × Bool =>
      if p.2 then
        [((1 : ℤ), [(2 * p.1, 3)]), (-3, [(2 * p.1, 2), (2 * p.1 + 1, 1)]),
         (3, [(2 * p.1, 1), (2 * p.1 + 1, 2)]), (-1, [(2 * p.1 + 1, 3)])]
      else [((1 : ℤ), [(2 * p.1, 2)])]) = etSupLitTerms := by
    funext p; rfl
  exact heq ▸ hite

/-- Unified polynomial-time certificate for `(numVars, terms)` of `etSupSparsePoly p σ` given any
exponent encoding `encExp` under which `etSupDeg p σ` and unary-to-`encExp` are poly-time. -/
private theorem computableInPolyTime_etSupSparsePoly_gen (p σ : ℕ) (encExp : ℕ ↪ List Bool)
    (hdeg : ComputableInPolyTime (etSupDeg p σ) encUnary encExp)
    (hconv : ComputableInPolyTime (fun k : ℕ => k) encUnary encExp) :
    ComputableInPolyTime
      (fun ψ : Norm3CNF => ((etSupSparsePoly p σ ψ).numVars, (etSupSparsePoly p σ ψ).terms))
      encNorm3CNF
      (encPair encUnary (encList (encPair encIntBin (encList (encPair encUnary encExp))))) := by
  let encE := encPair encUnary encExp
  let encT := encPair encIntBin (encList encE)
  let encTU := encPair encIntBin (encList (encPair encUnary encUnary))
  have hvars : ComputableInPolyTime (fun ψ : Norm3CNF => 2 * ψ.numVars + (σ - 5))
      encNorm3CNF encUnary := by fun_prop
  -- `pqTerms`:
  have hzip : ComputableInPolyTime (fun ψ : Norm3CNF => (etSupPQSets ψ.numVars σ).zipIdx)
      encNorm3CNF (encList (encPair (encList encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encUnary)).comp
      ((computableInPolyTime_etSupPQSets σ).comp (by fun_prop))
  have hpq_exp : ComputableInPolyTime (fun q : ℕ × ℕ => (q.2, q.1))
      (encPair encExp encUnary) encE :=
    ComputableInPolyTime.pair (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  have hpq_row : ComputableInPolyTime
      (fun q : Unit × (List ℕ × ℕ) => ((1 : ℤ), q.2.1.map fun v => (v, etSupDeg p σ q.2.2)))
      (encPair encUnit (encPair (encList encUnary) encUnary)) encT := by
    have hdeg_q : ComputableInPolyTime
        (fun q : Unit × (List ℕ × ℕ) => etSupDeg p σ q.2.2)
        (encPair encUnit (encPair (encList encUnary) encUnary)) encExp :=
      hdeg.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hlist_q : ComputableInPolyTime
        (fun q : Unit × (List ℕ × ℕ) => q.2.1)
        (encPair encUnit (encPair (encList encUnary) encUnary)) (encList encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.pair
      (ComputableInPolyTime.const (1 : ℤ) : ComputableInPolyTime _ _ encIntBin)
      (ComputableInPolyTime.mapWith hpq_exp hdeg_q hlist_q)
  have hpq : ComputableInPolyTime
      (fun ψ : Norm3CNF =>
        (etSupPQSets ψ.numVars σ).zipIdx.map fun st =>
          ((1 : ℤ), st.1.map fun v => (v, etSupDeg p σ st.2)))
      encNorm3CNF (encList encT) :=
    ComputableInPolyTime.mapWith hpq_row (ComputableInPolyTime.const ()) hzip
  -- `zExps`:
  have hz_step : ComputableInPolyTime (fun q : ℕ × ℕ => (2 * q.1 + q.2, 1))
      (encPair encUnary encUnary) encE :=
    ComputableInPolyTime.pair
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 1 : ComputableInPolyTime _ _ encExp)
  have hzExps : ComputableInPolyTime (fun ψ : Norm3CNF => etSupZExps ψ.numVars σ)
      encNorm3CNF (encList encE) := by
    unfold etSupZExps
    exact ComputableInPolyTime.mapWith hz_step (by fun_prop)
      (ComputableInPolyTime.const (List.range (σ - 5)))
  -- `rTerms`:
  let encR := encPair (encList encE) encNorm3Clause
  have hl1 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × Norm3Clause => etSupLitTerms q.2.l1)
      encR (encList encTU) :=
    computableInPolyTime_etSupLitTerms_unary.comp (by fun_prop)
  have hl2 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × Norm3Clause => etSupLitTerms q.2.l2)
      encR (encList encTU) :=
    computableInPolyTime_etSupLitTerms_unary.comp (by fun_prop)
  have hl3 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × Norm3Clause => etSupLitTerms q.2.l3)
      encR (encList encTU) :=
    computableInPolyTime_etSupLitTerms_unary.comp (by fun_prop)
  have hp23 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl2 hl3)
  have hp123_u := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl1 hp23)
  have hp123 : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × Norm3Clause =>
        prodTerms (etSupLitTerms q.2.l1)
          (prodTerms (etSupLitTerms q.2.l2) (etSupLitTerms q.2.l3)))
      encR (encList encT) :=
    (computableInPolyTime_terms_unary_to_gen encExp hconv).comp hp123_u
  have happZ : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × (ℤ × List (ℕ × ℕ)) => (q.2.1, q.2.2 ++ q.1))
      (encPair (encList encE) encT) encT :=
    ComputableInPolyTime.pair
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.listAppend encE).comp
        (ComputableInPolyTime.pair
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.fst _ _)))
  have hrBody : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × Norm3Clause =>
        (prodTerms (etSupLitTerms q.2.l1)
          (prodTerms (etSupLitTerms q.2.l2) (etSupLitTerms q.2.l3))).map fun t => (t.1, t.2 ++ q.1))
      encR (encList encT) :=
    ComputableInPolyTime.mapWith happZ (ComputableInPolyTime.fst _ _) hp123
  have hr : ComputableInPolyTime
      (fun ψ : Norm3CNF =>
        ψ.clauses.flatMap fun c =>
          (prodTerms (etSupLitTerms c.l1)
            (prodTerms (etSupLitTerms c.l2) (etSupLitTerms c.l3))).map fun t =>
              (t.1, t.2 ++ etSupZExps ψ.numVars σ))
      encNorm3CNF (encList encT) :=
    ComputableInPolyTime.flatMapWith hrBody hzExps (by fun_prop)
  have hterms := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hpq hr)
  exact ComputableInPolyTime.pair hvars hterms

@[fun_prop]
theorem computableInPolyTime_etSupSparsePoly_binary (p σ : ℕ) :
    ComputableInPolyTime (etSupSparsePoly p σ) encNorm3CNF (encSparsePolyBinary ℤ encIntBin) := by
  have h := computableInPolyTime_etSupSparsePoly_gen p σ encNat
    (computableInPolyTime_etSupDeg_binary p σ) ComputableInPolyTime.unary_to_binary
  have hvars := (ComputableInPolyTime.fst _ _).comp h
  have hterms := (ComputableInPolyTime.snd _ _).comp h
  exact encSparsePolyBinary_mk_polyTime ℤ encIntBin hvars hterms

@[fun_prop]
theorem computableInPolyTime_etSupSparsePoly_charZero_unary (σ : ℕ) :
    ComputableInPolyTime (etSupSparsePoly 0 σ) encNorm3CNF (encSparsePolyUnary ℤ encIntBin) := by
  have h := computableInPolyTime_etSupSparsePoly_gen 0 σ encUnary
    (computableInPolyTime_etSupDeg_charZero_unary σ) ComputableInPolyTime.id'
  have hvars := (ComputableInPolyTime.fst _ _).comp h
  have hterms := (ComputableInPolyTime.snd _ _).comp h
  exact encSparsePolyUnary_mk_polyTime ℤ encIntBin hvars hterms

/-- Semantic evaluation: `(etSupSparsePoly p σ ψ).toMvPolynomial Int.cast = etSupPoly p σ ψ`. -/
theorem toMvPolynomial_etSupSparsePoly {R : Type*} [CommRing R] (p σ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    (etSupSparsePoly p σ ψ).toMvPolynomial (Int.cast : ℤ → R) =
      etSupPoly p σ ψ hψ := by
  set n := ψ.numVars
  set N := 2 * n + (σ - 5)
  have hexps_map : ∀ (S : List ℕ) (d : ℕ), S.Pairwise (· < ·) → (∀ v ∈ S, v < N) →
      SparsePoly.expsToFinsupp N (S.map fun v => (v, d)) =
        ∑ v ∈ listToFinsetFin N S, Finsupp.single v d := by
    intro S d hp hbd
    induction S with
    | nil =>
      have h0 : listToFinsetFin N [] = ∅ := by ext v; simp [mem_listToFinsetFin_iff]
      simp [h0, SparsePoly.expsToFinsupp_nil]
    | cons a as ih =>
      rw [List.pairwise_cons] at hp
      have ha_lt : a < N := hbd a (by simp)
      have has_lt : ∀ v ∈ as, v < N := fun v hv => hbd v (List.mem_cons_of_mem _ hv)
      have ha_not : (⟨a, ha_lt⟩ : Fin N) ∉ listToFinsetFin N as := by
        rw [mem_listToFinsetFin_iff]
        intro hmem; have := hp.1 a hmem; omega
      have hfin_eq : listToFinsetFin N (a :: as) = insert ⟨a, ha_lt⟩ (listToFinsetFin N as) := by
        ext v; simp [mem_listToFinsetFin_iff, Fin.ext_iff]
      rw [List.map_cons, SparsePoly.expsToFinsupp_cons, dite_eq_left ha_lt,
        ih hp.2 has_lt, hfin_eq, Finset.sum_insert ha_not]
  have hlit_eval : ∀ (j : Fin n) (a : Bool),
      (⟨N, etSupLitTerms (j.1, a)⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        etSupLitFactor n σ j a := by
    intro j a
    have hy : 2 * j.1 < N := by omega
    have hx : 2 * j.1 + 1 < N := by omega
    rw [etSupLitFactor_eq]
    cases a
    · have hts : etSupLitTerms (j.1, false) = [((1 : ℤ), [(2 * j.1, 2)])] := rfl
      rw [hts]
      simp only [Bool.false_eq_true, ↓reduceIte, SparsePoly.toMvPolynomial_cons,
        SparsePoly.toMvPolynomial_nil, add_zero, SparsePoly.termToMvPolynomial_eq_monomial,
        SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, dite_eq_left hy,
        Int.cast_one, ← MvPolynomial.X_pow_eq_monomial]
      rfl
    · have hts : etSupLitTerms (j.1, true) =
          [((1 : ℤ), [(2 * j.1, 3)]), (-3, [(2 * j.1, 2), (2 * j.1 + 1, 1)]),
           (3, [(2 * j.1, 1), (2 * j.1 + 1, 2)]), (-1, [(2 * j.1 + 1, 3)])] := rfl
      rw [hts]
      simp only [↓reduceIte, SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_nil,
        add_zero, SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.expsToFinsupp_cons,
        SparsePoly.expsToFinsupp_nil, dite_eq_left hy, dite_eq_left hx, Int.cast_one,
        Int.cast_neg, Int.cast_ofNat]
      have hY : (X (etSupIdxY n σ j) : MvPolynomial (Fin N) R) = X ⟨2 * j.1, hy⟩ := rfl
      have hX : (X (etSupIdxX n σ j) : MvPolynomial (Fin N) R) = X ⟨2 * j.1 + 1, hx⟩ := rfl
      rw [hY, hX]
      have h30 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 3) (1 : R) =
          X ⟨2 * j.1, hy⟩ ^ 3 := MvPolynomial.X_pow_eq_monomial.symm
      have h03 : monomial (Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 3) (-1 : R) =
          -X ⟨2 * j.1 + 1, hx⟩ ^ 3 := by
        rw [show (-1 : R) = (-1 : R) * 1 by ring, ← MvPolynomial.C_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, map_neg, map_one, neg_one_mul]
      have h21 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 2 +
            Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 1) (-3 : R) =
          -3 * X ⟨2 * j.1, hy⟩ ^ 2 * X ⟨2 * j.1 + 1, hx⟩ := by
        rw [← mul_one (-3 : R), ← MvPolynomial.C_mul_monomial, ← mul_one (1 : R),
          ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
          ← MvPolynomial.X_pow_eq_monomial, pow_one, map_neg, map_ofNat]
        ring
      have h12 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 1 +
            Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 2) (3 : R) =
          3 * X ⟨2 * j.1, hy⟩ * X ⟨2 * j.1 + 1, hx⟩ ^ 2 := by
        rw [← mul_one (3 : R), ← MvPolynomial.C_mul_monomial, ← mul_one (1 : R),
          ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
          ← MvPolynomial.X_pow_eq_monomial, pow_one, map_ofNat]
        ring
      rw [h30, h03, h21, h12]; ring
  have hZ_eval : monomial (SparsePoly.expsToFinsupp N (etSupZExps n σ)) (1 : R) =
      ∏ t : Fin (σ - 5), X (etSupIdxZ n σ t) := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ σ - 5),
        monomial (SparsePoly.expsToFinsupp N ((List.range k).map fun t => (2 * n + t, 1))) (1 : R) =
          ∏ t : Fin k, X ⟨2 * n + t.1, by dsimp only [N]; omega⟩ := by
      intro k
      induction k with
      | zero => intro _; simp [SparsePoly.expsToFinsupp_nil, MvPolynomial.monomial_zero']
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, SparsePoly.expsToFinsupp_append,
          SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
          dite_eq_left (by omega : 2 * n + k < N), ← mul_one (1 : R),
          ← MvPolynomial.monomial_mul_monomial, ih (by omega), Fin.prod_univ_castSucc,
          ← MvPolynomial.X_pow_eq_monomial, pow_one]
        rfl
    exact hgen (σ - 5) le_rfl
  dsimp only [etSupSparsePoly]
  rw [etSupPoly_eq, SparsePoly.toMvPolynomial_append]
  congr 1
  · -- PQ terms:
    have hzip : ∀ (l : List (List ℕ)) (off : ℕ),
        (∀ S ∈ l, S.Pairwise (· < ·) ∧ ∀ v ∈ S, v < N) →
        (⟨N, (l.zipIdx off).map fun st =>
          ((1 : ℤ), st.1.map fun v => (v, etSupDeg p σ st.2))⟩ : SparsePoly ℤ).toMvPolynomial
            (Int.cast : ℤ → R) =
        ∑ t : Fin l.length,
          etSupPQTerm n σ (l[t.1]'t.2) (etSupDeg p σ (off + t.1)) := by
      intro l
      induction l with
      | nil =>
        intro off _
        change (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        simp [SparsePoly.toMvPolynomial_nil]
      | cons S Ss ih =>
        intro off hl
        rw [List.zipIdx_cons, List.map_cons, SparsePoly.toMvPolynomial_cons,
          ih (off + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        congr 1
        · have hS := hl S (by simp)
          rw [SparsePoly.termToMvPolynomial_eq_monomial, Int.cast_one, hexps_map S _ hS.1 hS.2,
            etSupPQTerm_eq_monomial]
          simp only [Fin.val_zero, List.getElem_cons_zero, add_zero]
          rfl
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp only [List.getElem_cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.1]
    simpa [zero_add] using hzip (etSupPQSets n σ) 0 fun S hS =>
      ⟨(etSupPQSets_prop hS).2.1, (etSupPQSets_prop hS).2.2⟩
  · -- Clause terms:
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
    rw [hflatMap]
    have hcl : ∀ (l : List Norm3Clause) (hl : ∀ c ∈ l, c.WellFormed n),
        (l.map fun c =>
          (⟨N, (prodTerms (etSupLitTerms c.l1)
            (prodTerms (etSupLitTerms c.l2) (etSupLitTerms c.l3))).map
              fun t => (t.1, t.2 ++ etSupZExps n σ)⟩ : SparsePoly ℤ).toMvPolynomial
            (Int.cast : ℤ → R)).sum =
        ∑ k : Fin l.length, etSupR n σ (l[k.1]'k.2) (hl _ (List.getElem_mem k.2)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c cs ih =>
        intro hl
        rw [List.map_cons, List.sum_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        congr 1
        have hmulR : ∀ ts : List (ℤ × List (ℕ × ℕ)),
            (⟨N, ts.map fun t => (t.1, t.2 ++ etSupZExps n σ)⟩ : SparsePoly ℤ).toMvPolynomial
              (Int.cast : ℤ → R) =
            (⟨N, ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) *
              monomial (SparsePoly.expsToFinsupp N (etSupZExps n σ)) 1 := by
          intro ts
          induction ts with
          | nil =>
            change (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
              (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) * _
            rw [SparsePoly.toMvPolynomial_nil, zero_mul]
          | cons t rest ih' =>
            rw [List.map_cons, SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_cons,
              add_mul, ih']
            congr 1
            rw [SparsePoly.termToMvPolynomial_eq_monomial,
              SparsePoly.termToMvPolynomial_eq_monomial,
              SparsePoly.expsToFinsupp_append, MvPolynomial.monomial_mul_monomial, mul_one]
        have hc := hl c (by simp)
        let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
        let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
        let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
        rw [hmulR, toMvPolynomial_prodTerms, toMvPolynomial_prodTerms, hZ_eval,
          hlit_eval j₁ c.l1.2, hlit_eval j₂ c.l2.2, hlit_eval j₃ c.l3.2, etSupR_eq]
        simp only [Fin.val_zero, List.getElem_cons_zero]
        ring
    exact hcl ψ.clauses hψ

/-- Canonicality of `etSupSparsePoly` over any field `F` with `ringChar F = 0 ∨ σ + 1 < ringChar F`
(`σ ≥ 5`). -/
theorem isCanonicalSparseRep_etSupSparsePoly {F : Type*} [Field F] {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Norm3CNF} (hψ : ψ.WellFormed (σ + 4)) :
    (etSupSparsePoly (ringChar F) σ ψ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
  set p := ringChar F
  set n := ψ.numVars
  set N := 2 * n + (σ - 5)
  have hchar2 : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  have hchar3 : (3 : F) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ringChar.spec F 3).1 (by simpa using h3)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  have hlit_canon : ∀ (j : ℕ) (a : Bool), j < n →
      (⟨N, etSupLitTerms (j, a)⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
    intro j a hj
    rw [etSupLitTerms, SparsePoly.isCanonicalSparseRep_iff]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.map_cons, List.map_nil,
        List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
      rintro t rfl
      refine ⟨by simp, fun e he => ?_, by simp⟩
      rcases List.mem_singleton.1 he with rfl; omega
    · simp only [↓reduceIte]
      have hneg3 : ((-3 : ℤ) : F) ≠ 0 := by simpa using neg_ne_zero.2 hchar3
      have hpos3 : ((3 : ℤ) : F) ≠ 0 := by simpa using hchar3
      have hneg1 : ((-1 : ℤ) : F) ≠ 0 := by simp
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨by simp, fun e he => by rcases List.mem_singleton.1 he with rfl; omega, by simp⟩
        · exact ⟨hneg3, fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> omega, by simp⟩
        · exact ⟨hpos3, fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> omega, by simp⟩
        · exact ⟨hneg1, fun e he => by rcases List.mem_singleton.1 he with rfl; omega, by simp⟩
      · have hy : 2 * j < N := by omega
        have hx : 2 * j + 1 < N := by omega
        have hne : ∀ e₁ e₂ : ℕ, e₁ ≠ e₂ →
            ∀ l₁ l₂ : List (ℕ × ℕ),
              SparsePoly.expsToFinsupp N l₁ ⟨2 * j, hy⟩ = e₁ →
              SparsePoly.expsToFinsupp N l₂ ⟨2 * j, hy⟩ = e₂ →
              SparsePoly.expsToFinsupp N l₁ ≠ SparsePoly.expsToFinsupp N l₂ := by
          intro e₁ e₂ h12 l₁ l₂ hl₁ hl₂ heq
          have := congrArg (fun f : Fin N →₀ ℕ => f ⟨2 * j, hy⟩) heq
          rw [hl₁, hl₂] at this; exact h12 this
        have hv0 : SparsePoly.expsToFinsupp N [(2 * j, 3)] ⟨2 * j, hy⟩ = 3 :=
          expsToFinsupp_apply_of_mem N (by simp) (by simp)
        have hv1 : SparsePoly.expsToFinsupp N [(2 * j, 2), (2 * j + 1, 1)] ⟨2 * j, hy⟩ = 2 :=
          expsToFinsupp_apply_of_mem N (by simp) (by simp)
        have hv2 : SparsePoly.expsToFinsupp N [(2 * j, 1), (2 * j + 1, 2)] ⟨2 * j, hy⟩ = 1 :=
          expsToFinsupp_apply_of_mem N (by simp) (by simp)
        have hv3 : SparsePoly.expsToFinsupp N [(2 * j + 1, 3)] ⟨2 * j, hy⟩ = 0 :=
          expsToFinsupp_apply_of_not_mem N (fun e he => by
            rcases List.mem_singleton.1 he with rfl; dsimp only; omega)
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne 3 2 (by omega) _ _ hv0 hv1, hne 3 1 (by omega) _ _ hv0 hv2,
          hne 3 0 (by omega) _ _ hv0 hv3⟩,
          ⟨hne 2 1 (by omega) _ _ hv1 hv2, hne 2 0 (by omega) _ _ hv1 hv3⟩,
          hne 1 0 (by omega) _ _ hv2 hv3⟩
  have hlit_vars : ∀ (j : ℕ) (a : Bool) (t : ℤ × List (ℕ × ℕ)),
      t ∈ etSupLitTerms (j, a) → ∀ e ∈ t.2, e.1 = 2 * j ∨ e.1 = 2 * j + 1 := by
    intro j a t ht e he
    rw [etSupLitTerms] at ht; cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht; subst ht
      rcases List.mem_singleton.1 he with rfl; exact Or.inl rfl
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with rfl | rfl <;> simp
  have hpq_weight : ∀ (S : List ℕ) (d : ℕ), S.Pairwise (· < ·) → (∀ v ∈ S, v < N) →
      Finsupp.weight 1 (SparsePoly.expsToFinsupp N (S.map fun v => (v, d))) = S.length * d := by
    intro S d hp hbd
    induction S with
    | nil => simp [SparsePoly.expsToFinsupp_nil]
    | cons a as ih =>
      rw [List.pairwise_cons] at hp
      rw [List.map_cons, SparsePoly.expsToFinsupp_cons, dite_eq_left (hbd a (by simp)),
        map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), Pi.one_apply,
        smul_eq_mul, mul_one, ih hp.2 (fun v hv => hbd v (List.mem_cons_of_mem _ hv)),
        List.length_cons, Nat.succ_mul]
      omega
  have hzip_props : ∀ (l : List (List ℕ)) (off : ℕ),
      (l.zipIdx off).map Prod.snd = List.range' off l.length ∧
      ∀ st ∈ l.zipIdx off, st.1 ∈ l := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a as ih =>
      intro off
      obtain ⟨hmap, hmem⟩ := ih (off + 1)
      refine ⟨by simp [List.zipIdx_cons, List.range'_succ, hmap], ?_⟩
      intro st hst
      rw [List.zipIdx_cons, List.mem_cons] at hst
      rcases hst with rfl | htail
      · simp
      · exact List.mem_cons_of_mem _ (hmem st htail)
  have hpq_canon : (⟨N, (etSupPQSets n σ).zipIdx.map fun st =>
      ((1 : ℤ), st.1.map fun v => (v, etSupDeg p σ st.2))⟩ : SparsePoly ℤ).IsCanonicalSparseRep F
        (Int.cast : ℤ → F) := by
    rw [SparsePoly.isCanonicalSparseRep_iff]
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 ht
      have hS := etSupPQSets_prop ((hzip_props _ 0).2 st hst)
      have hd_pos : 0 < etSupDeg p σ st.2 := by have := etSupDeg_ge hchar st.2; omega
      refine ⟨by simp, fun e he => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
        exact ⟨hS.2.2 v hv, hd_pos⟩
      · rw [List.map_map]
        simpa [Function.comp_def] using hS.2.1
    · rw [List.map_map]
      have hmono : StrictMono (etSupDeg p σ) :=
        etSupDeg_strictMono (hchar.imp_right fun h => by omega)
      have hnd_zip : (etSupPQSets n σ).zipIdx.Nodup :=
        List.Nodup.of_map Prod.snd (by rw [(hzip_props _ 0).1]; exact List.nodup_range')
      refine List.Nodup.map_on ?_ hnd_zip
      intro st₁ hst₁ st₂ hst₂ hEq
      have hS1 := etSupPQSets_prop ((hzip_props _ 0).2 st₁ hst₁)
      have hS2 := etSupPQSets_prop ((hzip_props _ 0).2 st₂ hst₂)
      have hwt := congrArg (Finsupp.weight (1 : Fin N → ℕ)) hEq
      dsimp only [Function.comp_apply] at hwt
      rw [hpq_weight _ _ hS1.2.1 hS1.2.2, hpq_weight _ _ hS2.2.1 hS2.2.2, hS1.1, hS2.1] at hwt
      have ht_eq : st₁.2 = st₂.2 :=
        hmono.injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < σ) hwt)
      have h1 := List.mem_zipIdx_iff_getElem?.1 hst₁
      have h2 := List.mem_zipIdx_iff_getElem?.1 hst₂
      rw [ht_eq] at h1
      have hS_eq : st₁.1 = st₂.1 := Option.some.inj (h1.symm.trans h2)
      exact Prod.ext hS_eq ht_eq
  let rBody : Norm3Clause → List (ℤ × List (ℕ × ℕ)) := fun c =>
    (prodTerms (etSupLitTerms c.l1)
      (prodTerms (etSupLitTerms c.l2) (etSupLitTerms c.l3))).map fun t => (t.1,
        t.2 ++ etSupZExps n σ)
  have hrBody_canon : ∀ c : Norm3Clause, c.WellFormed n →
      (⟨N, rBody c⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
    intro c hc
    have h1 : c.l1.1 < n := lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)
    have h2 : c.l2.1 < n := lt_trans hc.2.1 hc.2.2
    have h3 : c.l3.1 < n := hc.2.2
    have hp23 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l2.1 + 2)
      (hlit_canon c.l2.1 c.l2.2 h2) (hlit_canon c.l3.1 c.l3.2 h3)
      (fun t ht e he => by rcases hlit_vars _ _ t ht e he with h | h <;> omega)
      (fun t ht e he => by rcases hlit_vars _ _ t ht e he with h | h <;> have := hc.2.1 <;> omega)
    have hp123 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l1.1 + 2)
      (hlit_canon c.l1.1 c.l1.2 h1) hp23
      (fun t ht e he => by rcases hlit_vars _ _ t ht e he with h | h <;> omega)
      (fun t ht e he => by
        obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht
        rcases List.mem_append.1 he with he2 | he3
        · rcases hlit_vars _ _ t₂ ht₂ e he2 with h | h <;> have := hc.1 <;> omega
        · rcases hlit_vars _ _ t₃ ht₃ e he3 with h | h <;>
            have := hc.1 <;> have := hc.2.1 <;> omega)
    rw [SparsePoly.isCanonicalSparseRep_iff] at hp123 ⊢
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hcu, hbdu, hpu⟩ := hp123.1 u hu
      have hu_lt2n : ∀ e ∈ u.2, e.1 < 2 * n := by
        intro e he
        obtain ⟨t₁, ht₁, t₂₃, ht₂₃, rfl⟩ := mem_prodTerms_iff.1 hu
        rcases List.mem_append.1 he with h1' | h23'
        · rcases hlit_vars c.l1.1 c.l1.2 t₁ ht₁ e h1' with h | h <;> omega
        · obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht₂₃
          rcases List.mem_append.1 h23' with h2' | h3'
          · rcases hlit_vars c.l2.1 c.l2.2 t₂ ht₂ e h2' with h | h <;> omega
          · rcases hlit_vars c.l3.1 c.l3.2 t₃ ht₃ e h3' with h | h <;> omega
      refine ⟨hcu, fun e he => ?_, ?_⟩
      · rcases List.mem_append.1 he with hu' | hz'
        · exact hbdu e hu'
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hz'
          have := List.mem_range.1 ht'; dsimp only [N]; omega
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hpu, ?_, fun a ha b hb => ?_⟩
        · unfold etSupZExps
          rw [List.map_map]
          exact List.pairwise_lt_range.map _ fun _ _ h => by dsimp only [Function.comp_apply]; omega
        · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 ha
          obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hb
          have := hu_lt2n e₁ he₁
          obtain ⟨t', _, rfl⟩ := List.mem_map.1 he₂
          omega
    · rw [List.map_map]
      have hfun : (fun u : ℤ × List (ℕ × ℕ) =>
          SparsePoly.expsToFinsupp N (u.2 ++ etSupZExps n σ)) =
          (fun m : Fin N →₀ ℕ => m + SparsePoly.expsToFinsupp N (etSupZExps n σ)) ∘
            (fun u : ℤ × List (ℕ × ℕ) => SparsePoly.expsToFinsupp N u.2) := by
        ext u i; simp [SparsePoly.expsToFinsupp_append]
      change (List.map (fun u : ℤ × List (ℕ × ℕ) =>
          SparsePoly.expsToFinsupp N (u.2 ++ etSupZExps n σ)) _).Nodup
      rw [hfun, ← List.map_map]
      exact hp123.2.map (add_left_injective _)
  -- Connect every term `t ∈ rBody c` to a monomial in `(etSupR n σ c hc).support`!
  have hrBody_mem_supp : ∀ (c : Norm3Clause) (hc : c.WellFormed n),
      ∀ t ∈ rBody c, SparsePoly.expsToFinsupp N t.2 ∈ (etSupR (R := F) n σ c hc).support := by
    intro c hc t ht
    have hcanon := hrBody_canon c hc
    have heval : (⟨N, rBody c⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F) =
        etSupR (R := F) n σ c hc := by
      have hmulR : ∀ ts : List (ℤ × List (ℕ × ℕ)),
          (⟨N, ts.map fun u => (u.1, u.2 ++ etSupZExps n σ)⟩ : SparsePoly ℤ).toMvPolynomial
            (Int.cast : ℤ → F) =
          (⟨N, ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F) *
            monomial (SparsePoly.expsToFinsupp N (etSupZExps n σ)) 1 := by
        intro ts; induction ts with
        | nil =>
          change (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F) =
            (⟨N, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F) * _
          rw [SparsePoly.toMvPolynomial_nil, zero_mul]
        | cons u rest ih' =>
          rw [List.map_cons, SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_cons,
            add_mul, ih']; congr 1
          rw [SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.termToMvPolynomial_eq_monomial,
            SparsePoly.expsToFinsupp_append, MvPolynomial.monomial_mul_monomial, mul_one]
      have hZ_eval : monomial (SparsePoly.expsToFinsupp N (etSupZExps n σ)) (1 : F) =
          ∏ t : Fin (σ - 5), X (etSupIdxZ n σ t) := by
        have hgen : ∀ (k : ℕ) (hk : k ≤ σ - 5),
            monomial (SparsePoly.expsToFinsupp N ((List.range k).map fun t => (2 * n + t, 1)))
              (1 : F) = ∏ t : Fin k, X ⟨2 * n + t.1, by dsimp only [N]; omega⟩ := by
          intro k; induction k with
          | zero => intro _; simp [SparsePoly.expsToFinsupp_nil, MvPolynomial.monomial_zero']
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.map_singleton,
              SparsePoly.expsToFinsupp_append, SparsePoly.expsToFinsupp_cons,
              SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 2 * n + k < N),
              ← mul_one (1 : F), ← MvPolynomial.monomial_mul_monomial, ih (by omega),
              Fin.prod_univ_castSucc, ← MvPolynomial.X_pow_eq_monomial, pow_one]; rfl
        exact hgen (σ - 5) le_rfl
      dsimp only [rBody]
      rw [hmulR, toMvPolynomial_prodTerms, toMvPolynomial_prodTerms, hZ_eval]
      have hlit_e : ∀ (j : Fin n) (a : Bool),
          (⟨N, etSupLitTerms (j.1, a)⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F) =
            etSupLitFactor n σ j a := by
        intro j a
        have hy : 2 * j.1 < N := by omega
        have hx : 2 * j.1 + 1 < N := by omega
        rw [etSupLitFactor_eq]; cases a
        · have hts : etSupLitTerms (j.1, false) = [((1 : ℤ), [(2 * j.1, 2)])] := rfl
          rw [hts]
          simp only [Bool.false_eq_true, ↓reduceIte, SparsePoly.toMvPolynomial_cons,
            SparsePoly.toMvPolynomial_nil, add_zero, SparsePoly.termToMvPolynomial_eq_monomial,
            SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, dite_eq_left hy,
            Int.cast_one, ← MvPolynomial.X_pow_eq_monomial]; rfl
        · have hts : etSupLitTerms (j.1, true) =
              [((1 : ℤ), [(2 * j.1, 3)]), (-3, [(2 * j.1, 2), (2 * j.1 + 1, 1)]),
               (3, [(2 * j.1, 1), (2 * j.1 + 1, 2)]), (-1, [(2 * j.1 + 1, 3)])] := rfl
          rw [hts]
          simp only [↓reduceIte, SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_nil,
            add_zero, SparsePoly.termToMvPolynomial_eq_monomial, SparsePoly.expsToFinsupp_cons,
            SparsePoly.expsToFinsupp_nil, dite_eq_left hy, dite_eq_left hx, Int.cast_one,
            Int.cast_neg, Int.cast_ofNat]
          have hY : (X (etSupIdxY n σ j) : MvPolynomial (Fin N) F) = X ⟨2 * j.1, hy⟩ := rfl
          have hX : (X (etSupIdxX n σ j) : MvPolynomial (Fin N) F) = X ⟨2 * j.1 + 1, hx⟩ := rfl
          rw [hY, hX]
          have h30 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 3) (1 : F) =
              X ⟨2 * j.1, hy⟩ ^ 3 := MvPolynomial.X_pow_eq_monomial.symm
          have h03 : monomial (Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 3) (-1 : F) =
              -X ⟨2 * j.1 + 1, hx⟩ ^ 3 := by
            rw [show (-1 : F) = (-1 : F) * 1 by ring, ← MvPolynomial.C_mul_monomial,
              ← MvPolynomial.X_pow_eq_monomial, map_neg, map_one, neg_one_mul]
          have h21 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 2 +
                Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 1) (-3 : F) =
              -3 * X ⟨2 * j.1, hy⟩ ^ 2 * X ⟨2 * j.1 + 1, hx⟩ := by
            rw [← mul_one (-3 : F), ← MvPolynomial.C_mul_monomial, ← mul_one (1 : F),
              ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
              ← MvPolynomial.X_pow_eq_monomial, pow_one, map_neg, map_ofNat]; ring
          have h12 : monomial (Finsupp.single (⟨2 * j.1, hy⟩ : Fin N) 1 +
                Finsupp.single (⟨2 * j.1 + 1, hx⟩ : Fin N) 2) (3 : F) =
              3 * X ⟨2 * j.1, hy⟩ * X ⟨2 * j.1 + 1, hx⟩ ^ 2 := by
            rw [← mul_one (3 : F), ← MvPolynomial.C_mul_monomial, ← mul_one (1 : F),
              ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
              ← MvPolynomial.X_pow_eq_monomial, pow_one, map_ofNat]; ring
          rw [h30, h03, h21, h12]; ring
      let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
      let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
      let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
      rw [hlit_e j₁ c.l1.2, hlit_e j₂ c.l2.2, hlit_e j₃ c.l3.2, etSupR_eq]; ring
    rw [← heval]
    have hcoeff_ne : ∀ (ts : List (ℤ × List (ℕ × ℕ))),
        (⟨N, ts⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) →
        ∀ u ∈ ts, SparsePoly.expsToFinsupp N u.2 ∈
          ((⟨N, ts⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F)).support := by
      intro ts
      induction ts with
      | nil => intro _ u hu; cases hu
      | cons a rest ih =>
        intro hcan u hu
        rw [SparsePoly.isCanonicalSparseRep_iff] at hcan
        rw [List.map_cons, List.nodup_cons] at hcan
        have hcan_rest : (⟨N, rest⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
          rw [SparsePoly.isCanonicalSparseRep_iff]
          exact ⟨fun x hx => hcan.1 x (List.mem_cons_of_mem _ hx), hcan.2.2⟩
        have hdisj : Disjoint
            (SparsePoly.termToMvPolynomial (Int.cast : ℤ → F) N a).support
            ((⟨N, rest⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F)).support := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          rw [SparsePoly.termToMvPolynomial_eq_monomial] at hm1
          have hm1_eq : m = SparsePoly.expsToFinsupp N a.2 :=
            Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm1)
          subst hm1_eq
          have hsub : ∀ l : List (ℤ × List (ℕ × ℕ)),
              ((⟨N, l⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F)).support ⊆
                (l.map fun x => SparsePoly.expsToFinsupp N x.2).toFinset := by
            intro l; induction l with
            | nil => simp [SparsePoly.toMvPolynomial_nil]
            | cons x xs ih' =>
              rw [SparsePoly.toMvPolynomial_cons]
              intro m' hm'
              rcases Finset.mem_union.1 (MvPolynomial.support_add hm') with hx | hxs
              · rw [SparsePoly.termToMvPolynomial_eq_monomial] at hx
                have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hx)
                simp [this]
              · exact List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_toFinset.1 (ih' hxs)))
          exact hcan.2.1 (List.mem_toFinset.1 (hsub rest hm2))
        rw [SparsePoly.toMvPolynomial_cons, MvPolynomial.mem_support_iff,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rcases List.mem_cons.1 hu with rfl | hrest
        · have ha_mem : SparsePoly.expsToFinsupp N u.2 ∈
              (SparsePoly.termToMvPolynomial (Int.cast : ℤ → F) N u).support := by
            rw [SparsePoly.termToMvPolynomial_eq_monomial, MvPolynomial.mem_support_iff,
              MvPolynomial.coeff_monomial]
            simp only [↓reduceIte]
            exact (hcan.1 u (by simp)).1
          have h0 : ((⟨N, rest⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → F)).coeff
              (SparsePoly.expsToFinsupp N u.2) = 0 :=
            MvPolynomial.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj ha_mem)
          rw [h0, add_zero]
          exact MvPolynomial.mem_support_iff.1 ha_mem
        · have hm2 := ih hcan_rest u hrest
          have h0 : (SparsePoly.termToMvPolynomial (Int.cast : ℤ → F) N a).coeff
              (SparsePoly.expsToFinsupp N u.2) = 0 :=
            MvPolynomial.notMem_support_iff.1 (Finset.disjoint_right.1 hdisj hm2)
          rw [h0, zero_add]
          exact MvPolynomial.mem_support_iff.1 hm2
    exact hcoeff_ne (rBody c) hcanon t ht
  have hrTerms_canon : ∀ l : List Norm3Clause, l.Nodup → (∀ c ∈ l, c.WellFormed n) →
      (⟨N, l.flatMap rBody⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
    intro l
    induction l with
    | nil => intro _ _; rw [List.flatMap_nil, SparsePoly.isCanonicalSparseRep_iff]; simp
    | cons c cs ih =>
      intro hnd hwf
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine isCanonicalSparseRep_append (hrBody_canon c (hwf c (by simp)))
        (ih hnd.2 (fun x hx => hwf x (List.mem_cons_of_mem _ hx))) ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨c', hc', ht₂'⟩ := List.mem_flatMap.1 ht₂
      have hne : c ≠ c' := fun h => hnd.1 (h ▸ hc')
      have hdisj := etSupR_disjoint_support_of_structured (F := F)
        (A := 1) (vx := etSupIdxX n σ) (vy := etSupIdxY n σ) (vz := etSupIdxZ n σ)
        (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 0) (δ := fun _ => 1)
        (etSupIdxX_injective _ _) (etSupIdxY_injective _ _)
        (etSupIdxY_ne_X _ _) (etSupIdxX_ne_Z _ _) (etSupIdxY_ne_Z _ _)
        (fun i => by simp [linearSubst_one]) (fun i => by simp [linearSubst_one])
        (fun t => by simp [linearSubst_one]) (hwf c (by simp))
        (hwf c' (List.mem_cons_of_mem _ hc')) hne
      rw [linearSubst_one, linearSubst_one] at hdisj
      have hm1 := hrBody_mem_supp c (hwf c (by simp)) t₁ ht₁
      have hm2 := hrBody_mem_supp c' (hwf c' (List.mem_cons_of_mem _ hc')) t₂ ht₂'
      exact Finset.disjoint_left.1 hdisj hm1 (hEq ▸ hm2)
  dsimp only [etSupSparsePoly]
  refine isCanonicalSparseRep_append hpq_canon (hrTerms_canon ψ.clauses hψ.2.2.2.1 hψ.2.2.1) ?_
  intro t₁ ht₁ t₂ ht₂ hEq
  obtain ⟨st, hst, rfl⟩ := List.mem_map.1 ht₁
  obtain ⟨c, hc, ht₂'⟩ := List.mem_flatMap.1 ht₂
  have hS := etSupPQSets_prop ((hzip_props _ 0).2 st hst)
  have hwt1 : Finsupp.weight 1 (SparsePoly.expsToFinsupp N (st.1.map fun v => (v,
    etSupDeg p σ st.2))) =
      σ * etSupDeg p σ st.2 := by
    rw [hpq_weight _ _ hS.2.1 hS.2.2, hS.1]
  have hm2 := hrBody_mem_supp c (hψ.2.2.1 c hc) t₂ ht₂'
  have hwt2 : Finsupp.weight 1 (SparsePoly.expsToFinsupp N t₂.2) ≤ σ + 4 := by
    have hle := MvPolynomial.le_totalDegree hm2
    have hwt : Finsupp.weight 1 (SparsePoly.expsToFinsupp N t₂.2) =
        (SparsePoly.expsToFinsupp N t₂.2).sum fun _ e => e := by
      rw [Finsupp.weight_apply]; simp
    rw [hwt]
    exact hle.trans (etSupR_totalDegree_le hσ c (hψ.2.2.1 c hc))
  have hwt_eq := congrArg (Finsupp.weight (1 : Fin N → ℕ))
    (show SparsePoly.expsToFinsupp N (st.1.map fun v => (v, etSupDeg p σ st.2)) =
        SparsePoly.expsToFinsupp N t₂.2 from hEq)
  rw [hwt1] at hwt_eq
  have hd_ge := etSupDeg_ge hchar st.2
  have hbig : σ + 4 < σ * (σ + 1) := by nlinarith
  have hmul : σ * (σ + 1) ≤ σ * etSupDeg p σ st.2 := Nat.mul_le_mul_left σ hd_ge
  omega

end ETSupportRep

/-! ### Reductions, Theorem 3 (binary & unary), and non-degenerate witness -/

section Theorem3

/-- Polynomial-time reduction for `PromiseETsupport` (outputs `SparsePoly ℤ`). -/
def etSupPromiseReduction (p σ : ℕ) (φ : CNF ℕ) : SparsePoly ℤ :=
  etSupSparsePoly p σ (normalize3CNF (σ + 4) φ)

/-- Polynomial-time reduction for `ETsupportSet` (outputs `(SparsePoly ℤ, σ)`). -/
def etSupReduction (p σ : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  (etSupPromiseReduction p σ φ, σ)

@[fun_prop]
theorem computableInPolyTime_etSupPromiseReduction_binary (p σ : ℕ) :
    ComputableInPolyTime (etSupPromiseReduction p σ) encCNF (encSparsePolyBinary ℤ encIntBin) :=
  (computableInPolyTime_etSupSparsePoly_binary p σ).comp
    (computableInPolyTime_normalize3CNF (σ + 4))

@[fun_prop]
theorem computableInPolyTime_etSupReduction_binary (p σ : ℕ) :
    ComputableInPolyTime (etSupReduction p σ) encCNF (encPolyNatBinary ℤ encIntBin) :=
  ComputableInPolyTime.pair (computableInPolyTime_etSupPromiseReduction_binary p σ)
    (ComputableInPolyTime.const σ : ComputableInPolyTime _ encCNF encNat)

@[fun_prop]
theorem computableInPolyTime_etSupPromiseReduction_charZero_unary (σ : ℕ) :
    ComputableInPolyTime (etSupPromiseReduction 0 σ) encCNF (encSparsePolyUnary ℤ encIntBin) :=
  (computableInPolyTime_etSupSparsePoly_charZero_unary σ).comp
    (computableInPolyTime_normalize3CNF (σ + 4))

@[fun_prop]
theorem computableInPolyTime_etSupReduction_charZero_unary (σ : ℕ) :
    ComputableInPolyTime (etSupReduction 0 σ) encCNF (encPolyNatUnary ℤ encIntBin) :=
  ComputableInPolyTime.pair (computableInPolyTime_etSupPromiseReduction_charZero_unary σ)
    (ComputableInPolyTime.const σ : ComputableInPolyTime _ encCNF encNat)

private theorem etSup_reduction_iff (F : Type*) [Field F] {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) (φ : CNF ℕ) :
    let q := etSupPromiseReduction (ringChar F) σ φ
    polySupport (q.toMvPolynomial (Int.cast : ℤ → F)) = σ + 1 ∧
    (φ ∈ EUThreeSAT ↔ (q, σ) ∈ ETsupportSet F (Int.cast : ℤ → F)) := by
  dsimp only [etSupPromiseReduction]
  set p := ringChar F
  set ψ := normalize3CNF (σ + 4) φ
  have hwf : ψ.WellFormed (σ + 4) := normalize3CNF_wellFormed (σ + 4) φ
  have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
  have hchar2 : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  have hchar3 : (3 : F) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ringChar.spec F 3).1 (by simpa using h3)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  have heval := toMvPolynomial_etSupSparsePoly (R := F) p σ ψ hclauses
  refine ⟨by rw [heval]; exact etSupPoly_support_eq hσ hchar hchar2 hchar3 hwf, ?_⟩
  rw [← normalize3CNF_satisfiable_iff (σ + 4) φ, mem_ETsupportSet_iff]
  change ψ.Satisfiable ↔
    ∃ A : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F,
      IsUnit A.det ∧
        polySupport (linearSubst A (etSupSparsePoly p σ ψ |>.toMvPolynomial Int.cast)) ≤ σ
  rw [heval]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨etSupFwdMatrix u, ?_, etSup_fwd_support_le hσ hchar hchar2 hchar3 hclauses hu⟩
    rw [etSupFwdMatrix_det]; exact isUnit_one
  · rintro ⟨A, hA, hle⟩
    exact etSup_bwd_satisfiable hσ hchar hwf hA hle

/-- **Theorem 3 (`Results.tex:77-86`, `Theorem: ETsupport NP-hard`)**: for every constant
$\sigma \ge 5$ (even or odd) and every field `F` with $\mathrm{char}(F) = 0$ or
$\mathrm{char}(F) > \sigma + 1$, `ETsupportSet F Int.cast` is NP-hard under binary-exponent
sparse representation. -/
theorem theorem_etSupport_npHard (F : Type*) [Field F] {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    PolyTimeReducible encCNF (encPolyNatBinary ℤ encIntBin)
      ThreeSAT (ETsupportSet F (Int.cast : ℤ → F)) ∧
    NPHard (encPolyNatBinary ℤ encIntBin) (ETsupportSet F (Int.cast : ℤ → F)) := by
  have hred : PolyTimeReducible encCNF (encPolyNatBinary ℤ encIntBin)
      EUThreeSAT (ETsupportSet F (Int.cast : ℤ → F)) :=
    ⟨etSupReduction (ringChar F) σ, computableInPolyTime_etSupReduction_binary (ringChar F) σ,
      fun φ => (etSup_reduction_iff F hσ hchar φ).2⟩
  exact ⟨polyTimeReducible_ThreeSAT_of_EUThreeSAT hred, npHard_of_polyTimeReducible_EUThreeSAT hred⟩

/-- **Theorem 3 for direct ring encodings**: if `(F, encF)` is a field with
`ringChar F = 0 ∨ σ + 1 < ringChar F` whose `Int.cast` is polynomial-time computable, then
`ETsupportSet F id` is NP-hard under `encPolyNatBinary F encF`. -/
theorem theorem_etSupport_npHard_direct (F : Type) {encF : F ↪ List Bool} [Field F] {σ : ℕ}
    (hσ : 5 ≤ σ) (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    (hcast : ComputableInPolyTime (Int.cast : ℤ → F) encIntBin encF) :
    PolyTimeReducible encCNF (encPolyNatBinary F encF) ThreeSAT (ETsupportSet F id) ∧
    NPHard (encPolyNatBinary F encF) (ETsupportSet F id) := by
  have h := theorem_etSupport_npHard F hσ hchar
  have hlift := polyTimeReducible_ETsupportSet_direct_binary hcast
  exact ⟨h.1.trans hlift, h.2.trans hlift⟩

/-- **Theorem 3 (Promise version, `Results.tex:77-86`)**: for every constant $\sigma \ge 5$ and
every field `F` with $\mathrm{char}(F) = 0$ or $\mathrm{char}(F) > \sigma + 1$,
$(\sigma + 1)\text{-to-}\sigma\ \mathrm{ETsupport}$ (`PromiseETsupport F Int.cast σ`) is NP-hard
under binary-exponent representation. -/
theorem theorem_promiseETsupport_npHard (F : Type*) [Field F] {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    PromiseProblem.NPHard (encSparsePolyBinary ℤ encIntBin)
      (PromiseETsupport F (Int.cast : ℤ → F) σ) := by
  refine promiseNPHard_of_EUThreeSAT ⟨etSupPromiseReduction (ringChar F) σ,
    computableInPolyTime_etSupPromiseReduction_binary (ringChar F) σ, ?_, ?_⟩
  · intro φ hφ
    have h := etSup_reduction_iff F hσ hchar φ
    rw [mem_PromiseETsupport_yes_iff]
    exact ⟨h.2.1 hφ, h.1⟩
  · intro φ hφ
    have h := etSup_reduction_iff F hσ hchar φ
    rw [mem_PromiseETsupport_no_iff]
    exact ⟨fun hm => hφ (h.2.2 hm), h.1⟩

/-- **Theorem 3 (Unary exponents in characteristic `0`, Remark at `Results.tex:86`)**: over any
characteristic-0 field `F` and any constant $\sigma \ge 5$, `ETsupportSet F Int.cast` is NP-hard
even under unary-exponent sparse representation. -/
theorem theorem_etSupport_npHard_charZero_unary (F : Type*) [Field F] [CharZero F] {σ : ℕ}
    (hσ : 5 ≤ σ) :
    PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      ThreeSAT (ETsupportSet F (Int.cast : ℤ → F)) ∧
    NPHard (encPolyNatUnary ℤ encIntBin) (ETsupportSet F (Int.cast : ℤ → F)) := by
  have hchar : ringChar F = 0 ∨ σ + 1 < ringChar F := Or.inl ringChar.eq_zero
  have hred : PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      EUThreeSAT (ETsupportSet F (Int.cast : ℤ → F)) :=
    ⟨etSupReduction 0 σ, computableInPolyTime_etSupReduction_charZero_unary σ, fun φ => by
      have h := (etSup_reduction_iff F hσ hchar φ).2
      rwa [ringChar.eq_zero] at h⟩
  exact ⟨polyTimeReducible_ThreeSAT_of_EUThreeSAT hred, npHard_of_polyTimeReducible_EUThreeSAT hred⟩

/-- **Theorem 3 (Promise version, unary exponents in characteristic `0`)**: over any
characteristic-0 field `F` and any constant $\sigma \ge 5$, `PromiseETsupport F Int.cast σ` is
NP-hard under unary-exponent sparse representation. -/
theorem theorem_promiseETsupport_npHard_charZero_unary (F : Type*) [Field F] [CharZero F] {σ : ℕ}
    (hσ : 5 ≤ σ) :
    PromiseProblem.NPHard (encSparsePolyUnary ℤ encIntBin)
      (PromiseETsupport F (Int.cast : ℤ → F) σ) := by
  have hchar : ringChar F = 0 ∨ σ + 1 < ringChar F := Or.inl ringChar.eq_zero
  refine promiseNPHard_of_EUThreeSAT ⟨etSupPromiseReduction 0 σ,
    computableInPolyTime_etSupPromiseReduction_charZero_unary σ, ?_, ?_⟩
  · intro φ hφ
    have h := etSup_reduction_iff F hσ hchar φ
    rw [ringChar.eq_zero] at h
    rw [mem_PromiseETsupport_yes_iff]
    exact ⟨h.2.1 hφ, h.1⟩
  · intro φ hφ
    have h := etSup_reduction_iff F hσ hchar φ
    rw [ringChar.eq_zero] at h
    rw [mem_PromiseETsupport_no_iff]
    exact ⟨fun hm => hφ (h.2.2 hm), h.1⟩

/-- Unconditional non-degenerate witness for Theorem 3: covers odd $\sigma = 5$ (over `ℚ` and over
the finite field `ZMod 7`) and even $\sigma = 6$ (over `ℚ`), exhibiting genuine yes/no instances of
`PromiseETsupport` and canonical sparse representations. -/
theorem witness_etSupport :
    (etSupPromiseReduction (ringChar ℚ) 5 [[(0, true), (1, true), (2, true)]] ∈
        (PromiseETsupport ℚ (Int.cast : ℤ → ℚ) 5).yes ∧
      etSupPromiseReduction (ringChar ℚ) 5 [[(0, true)]] ∈
        (PromiseETsupport ℚ (Int.cast : ℤ → ℚ) 5).no ∧
      (etSupPromiseReduction (ringChar ℚ) 5
        [[(0, true), (1, true), (2, true)]]).IsCanonicalSparseRep ℚ (Int.cast : ℤ → ℚ)) ∧
    (etSupPromiseReduction (ringChar ℚ) 6 [[(0, true), (1, true), (2, true)]] ∈
        (PromiseETsupport ℚ (Int.cast : ℤ → ℚ) 6).yes ∧
      etSupPromiseReduction (ringChar ℚ) 6 [[(0, true)]] ∈
        (PromiseETsupport ℚ (Int.cast : ℤ → ℚ) 6).no) ∧
    (etSupPromiseReduction (ringChar (ZMod 7)) 5 [[(0, true), (1, true), (2, true)]] ∈
        (PromiseETsupport (ZMod 7) (Int.cast : ℤ → ZMod 7) 5).yes ∧
      etSupPromiseReduction (ringChar (ZMod 7)) 5 [[(0, true)]] ∈
        (PromiseETsupport (ZMod 7) (Int.cast : ℤ → ZMod 7) 5).no) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsat : ([[(0, true), (1, true), (2, true)]] : CNF ℕ) ∈ EUThreeSAT := by
    refine ⟨?_, ?_⟩
    · intro c hc; rcases List.mem_singleton.1 hc with rfl
      rw [Clause.isExactThreeDistinct_iff]
      exact ⟨(0, true), (1, true), (2, true), rfl, by decide, by decide, by decide⟩
    · refine ⟨fun _ => true, ?_⟩
      rw [CNF.eval_eq_true_iff]; intro c hc; rcases List.mem_singleton.1 hc with rfl
      rw [Clause.eval_eq_true_iff]; exact ⟨(0, true), by simp, rfl⟩
  have hunsat : ([[(0, true)]] : CNF ℕ) ∉ EUThreeSAT := by
    intro h; have hc := h.1 [(0, true)] (by simp)
    rw [Clause.isExactThreeDistinct_iff] at hc
    rcases hc with ⟨a, b, d, heq, _⟩; cases heq
  have hQ5 := etSup_reduction_iff ℚ (σ := 5) (by omega) (Or.inl ringChar.eq_zero)
  have hQ6 := etSup_reduction_iff ℚ (σ := 6) (by omega) (Or.inl ringChar.eq_zero)
  have hZ7_char : ringChar (ZMod 7) = 0 ∨ 5 + 1 < ringChar (ZMod 7) :=
    Or.inr (by rw [ZMod.ringChar_zmod_n]; omega)
  have hZ7 := etSup_reduction_iff (ZMod 7) (σ := 5) (by omega) hZ7_char
  refine ⟨⟨(mem_PromiseETsupport_yes_iff ℚ (Int.cast : ℤ → ℚ)).2 ⟨(hQ5 _).2.1 hsat, (hQ5 _).1⟩,
      (mem_PromiseETsupport_no_iff ℚ (Int.cast : ℤ → ℚ)).2
        ⟨fun hm => hunsat ((hQ5 _).2.2 hm), (hQ5 _).1⟩,
      isCanonicalSparseRep_etSupSparsePoly (F := ℚ) (by omega) (Or.inl ringChar.eq_zero)
        (normalize3CNF_wellFormed 9 _)⟩,
    ⟨(mem_PromiseETsupport_yes_iff ℚ (Int.cast : ℤ → ℚ)).2 ⟨(hQ6 _).2.1 hsat, (hQ6 _).1⟩,
      (mem_PromiseETsupport_no_iff ℚ (Int.cast : ℤ → ℚ)).2
        ⟨fun hm => hunsat ((hQ6 _).2.2 hm), (hQ6 _).1⟩⟩,
    ⟨(mem_PromiseETsupport_yes_iff (ZMod 7) (Int.cast : ℤ → ZMod 7)).2
        ⟨(hZ7 _).2.1 hsat, (hZ7 _).1⟩,
      (mem_PromiseETsupport_no_iff (ZMod 7) (Int.cast : ℤ → ZMod 7)).2
        ⟨fun hm => hunsat ((hZ7 _).2.2 hm), (hZ7 _).1⟩⟩⟩

end Theorem3

end Papers.arxiv_2410_12251
