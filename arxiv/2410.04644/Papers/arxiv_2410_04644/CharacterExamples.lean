module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlee J. Westrem, "A New Symmetric
   Function Identity With an Application to symmetric group character values",
   arXiv:2410.04644 (v1), https://arxiv.org/abs/2410.04644v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_04644/README.md.
-/

public import Papers.arxiv_2410_04644.AlternantEval
public import Papers.arxiv_2410_04644.CharacterSum
public import Papers.arxiv_2410_04644.PartitionMultiset

import Mathlib.Tactic.Ring
import Papers.arxiv_2410_04644.SymmetricIdentity
import TauCeti.RepresentationTheory.Symmetric.Specht.Character

/-!
# Concrete Character Sum Evaluations, Errata Disproofs, and Conjecture Counterexamples

This module formalizes the Section 3 examples, errata disproofs, repaired evaluations, and
counterexample to Amdeberhan's character-table conjecture from Karlee J. Westrem, *A New Symmetric
Function Identity With an Application to symmetric group character values* (`arXiv:2410.04644v1`),
under standard Lean axioms.

## Main declarations

- **Schur-bead bridges**: `evAltCharRowSum_eq_lookupBeadCoeff`, `stepEvPlusBeads`,
  `foldEvPlusBeads`, `evalBeadState_stepEvPlusBeads`, `evalBeadState_foldEvPlusBeads`,
  `stepEvPlusBeads_wf`, `foldEvPlusBeads_wf`, `evCharRowSum_eq_lookupBeadCoeff`.
- **Halved even-partition enumerations**: `genSortedPartsAux`, `genSortedParts`, `evenPartOfHalf`,
  characterizing `evenRowPartitionsUnbounded 10`, `evenRowPartitions 10 3`,
  `evenColPartitionsUnbounded 10`, `evenColPartitions 10 2`, `evenRowPartitionsUnbounded 16`,
  `evenRowPartitions 20 3`, and `evenColPartitions 20 2`.
- **Example 3.2 & Corollary 3.4**: `part211111111_notMem_evenColPartitionsUnbounded`, Table
  3.2/3.3 row sums, `evenRowAltCharSum_partition221_eq`, `evenColCharSum_partition221_eq`,
  `evenRowAltCharSum_partition221_eq_evenColCharSum(_cases)`, and
  `corollary1_literal_unfiltered_counterexample`.
- **Example 3.3 & Conjecture 3.1**: `evenRowAltCharSum_partition2412_one`,
  `evenColCharSum_partition2412_one`, `ev_partition2412_card_ne_listed`,
  `evAltCharRowSum_partition2312_rows`, `evenRowAltCharSum_partition2312_vals`,
  `evenColCharSum_partition2312_vals`, `partition53`, `evenRowAltCharSum_partition53_three_ne`,
  `conjecture_characters_counterexample`.

## Source correspondence (`main.tex`, `arXiv:2410.04644v1`)

- Section 3, Conjecture 3.1 (`\label{conjecture-characters}`, lines 214–216, 363): `partition53`,
  `evenRowAltCharSum_partition53_three_ne`, `conjecture_characters_counterexample`.
- Section 3, Example 3.2, Tables 3.2–3.3 (lines 225–307) & Corollary 3.4 (`\label{corollary: 1}`,
  line 343): `part211111111_notMem_evenColPartitionsUnbounded`, `evAltCharRowSum_partition221_*`,
  `evCharRowSum_partition221_*`, `evenRowAltCharSum_partition221_eq`,
  `evenColCharSum_partition221_eq`, `corollary1_literal_unfiltered_counterexample`.
- Section 3, Example 3.3 (lines 313–330): `evenRowAltCharSum_partition2412_one`,
  `evenColCharSum_partition2412_one`, `ev_partition2412_card_ne_listed`,
  `evAltCharRowSum_partition2312_rows`, `evenRowAltCharSum_partition2312_vals`,
  `evenColCharSum_partition2312_vals`.

## Formalization Notes

- Tables 3.1/3.3 (lines 249, 295): $s[2^1 1^8] \notin \mathcal{R}_\infty^c(10)$ ($(9, 1)$ is odd).
- Example 3.3 (lines 315–329): labels $\lambda = (2^4, 1^2) \vdash 10$ ($N = 1$ gives $1216 \ne
  224$) while listing $12$ size-$16$ terms, stray $(4, 2^2, 1^4)$ (mult. $34 \ne 64$), and sums
  $224, 2176, 3616, 3840$ of $(2^3, 1^2)$.
- Corollary 3.4 (line 343): unfiltered $\mathcal{R}_3(10)$ for $\lambda = (2, 2, 1)$ gives
  $-16 \ne 0$.
- Conjecture 3.1 (lines 214–216, 363): fails at $\lambda = (5, 3), N = 3$ ($4 \ne 8$).
-/

public section

namespace Papers.arxiv_2410_04644

open Finset MvPolynomial
open scoped BigOperators

/-! ### 1. General Schur-bead bridges and unsigned bead-step engine -/

/-- For $\lambda \vdash n$ with part list `lamParts` and $\mu \vdash 2n$ with sorted part list
`muParts` of length at most $d$, the alternating character row sum `evAltCharRowSum lam μ` equals
the $\beta$-bead coefficient `lookupBeadCoeff (betaListFromSorted d muParts) (foldEvBeads d
lamParts)`. -/
theorem evAltCharRowSum_eq_lookupBeadCoeff {n d : ℕ} (lam : n.Partition) (lamParts : List ℕ)
    (hlam : lam.parts = (lamParts : Multiset ℕ)) (μ : (2 * n).Partition) (muParts : List ℕ)
    (hμ : μ.parts = (muParts : Multiset ℕ)) (hsort : muParts.Pairwise (· ≥ ·))
    (hlen : muParts.length ≤ d) :
    evAltCharRowSum lam μ =
      lookupBeadCoeff (betaListFromSorted d muParts) (foldEvBeads d lamParts) := by
  refine schurCoeff_prod_psum_sq_sub_eq_lookupBeadCoeff (evAltCharRowSum lam) lamParts ?_ μ
    muParts hμ hsort hlen
  have h1 := sum_ev_alternating_psumPart_eq_list_prod (σ := Fin d) ℤ lam lamParts hlam
  have h2 :=
    sum_ev_alternating_psumPart_eq_sum_evAltCharRowSum_smul_schurPoly (σ := Fin d) ℤ lam
  simpa only [Int.cast_id] using h1.symm.trans h2

/-- Apply multiplication by $(p_k^2 + p_{2k})(x_1, \dots, x_d)$ to a bead state, merging matching
keys and removing zero coefficients. -/
@[expose] def stepEvPlusBeads (d k : ℕ) (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  mergeBeadState <| stepPsumBeads d k (stepPsumBeads d k st) ++ stepPsumBeads d (2 * k) st

/-- Unfolding lemma for `stepEvPlusBeads`. -/
theorem stepEvPlusBeads_def (d k : ℕ) (st : List (List ℕ × ℤ)) :
    stepEvPlusBeads d k st = mergeBeadState
      (stepPsumBeads d k (stepPsumBeads d k st) ++ stepPsumBeads d (2 * k) st) := rfl

/-- Iteratively multiply the initial staircase bead state $\Delta_d$ by $p_k^2 + p_{2k}$ for each
part $k \in \mathrm{lamParts}$. -/
@[expose] def foldEvPlusBeads (d : ℕ) (lamParts : List ℕ) : List (List ℕ × ℤ) :=
  lamParts.foldl (fun acc k ↦ stepEvPlusBeads d k acc) (initBeadState d)

/-- Unfolding lemma for `foldEvPlusBeads`. -/
theorem foldEvPlusBeads_def (d : ℕ) (lamParts : List ℕ) :
    foldEvPlusBeads d lamParts =
      lamParts.foldl (fun acc k ↦ stepEvPlusBeads d k acc) (initBeadState d) := rfl

private theorem evalBeadState_cons (d : ℕ) (p : List ℕ × ℤ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (p :: st) =
      p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0) +
        evalBeadState d st := by
  rw [evalBeadState_def, evalBeadState_def, List.map_cons, List.sum_cons]

private theorem evalBeadState_append (d : ℕ) (st₁ st₂ : List (List ℕ × ℤ)) :
    evalBeadState d (st₁ ++ st₂) = evalBeadState d st₁ + evalBeadState d st₂ := by
  simp [evalBeadState_def]

private theorem evalBeadState_insertBeadTerm (d : ℕ) (α : List ℕ) (c : ℤ) :
    ∀ st : List (List ℕ × ℤ),
      evalBeadState d (insertBeadTerm α c st) =
        c • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ α.getD j.1 0) + evalBeadState d st
  | [] => by rw [evalBeadState_def, evalBeadState_def]; simp [insertBeadTerm]
  | (β, c') :: rest => by
    simp only [insertBeadTerm]; split_ifs with hαβ hsum
    · subst hαβ; rw [evalBeadState_cons, ← add_assoc, ← add_smul, hsum, zero_smul, zero_add]
    · subst hαβ; rw [evalBeadState_cons, evalBeadState_cons, add_smul, add_assoc]
    · rw [evalBeadState_cons, evalBeadState_cons, evalBeadState_insertBeadTerm d α c rest,
        add_left_comm]

private theorem evalBeadState_addBeadTerm (d : ℕ) (α : List ℕ) (c : ℤ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (addBeadTerm α c st) =
      c • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ α.getD j.1 0) + evalBeadState d st := by
  change evalBeadState d (if c = 0 then st else insertBeadTerm α c st) = _
  split_ifs with hc <;> [simp [hc]; exact evalBeadState_insertBeadTerm d α c st]

private theorem evalBeadState_mergeBeadState (d : ℕ) :
    ∀ st : List (List ℕ × ℤ), evalBeadState d (mergeBeadState st) = evalBeadState d st
  | [] => rfl
  | p :: rest => by
    have ih := evalBeadState_mergeBeadState d rest
    change evalBeadState d (addBeadTerm p.1 p.2 (mergeBeadState rest)) =
      evalBeadState d (p :: rest)
    rw [evalBeadState_addBeadTerm, ih, evalBeadState_cons]

private theorem mem_insertBeadTerm {P : List ℕ → Prop} {α : List ℕ} {c : ℤ} (hα : P α) :
    ∀ {st : List (List ℕ × ℤ)}, (∀ p ∈ st, P p.1) → ∀ p ∈ insertBeadTerm α c st, P p.1
  | [], _, p, hp => by simp only [insertBeadTerm, List.mem_singleton] at hp; subst hp; exact hα
  | (β, c') :: rest, hst, p, hp => by
    simp only [insertBeadTerm] at hp; split_ifs at hp with hαβ hsum
    · exact hst p (List.mem_cons_of_mem _ hp)
    · exact (List.mem_cons.mp hp).elim
        (fun h ↦ by subst h; exact hst (β, c') (List.mem_cons_self ..))
        (fun hp' ↦ hst p (List.mem_cons_of_mem _ hp'))
    · exact (List.mem_cons.mp hp).elim
        (fun h ↦ by subst h; exact hst (β, c') (List.mem_cons_self ..))
        (mem_insertBeadTerm hα (fun r hr ↦ hst r (List.mem_cons_of_mem _ hr)) p)

private theorem mem_addBeadTerm {P : List ℕ → Prop} {α : List ℕ} {c : ℤ}
    {st : List (List ℕ × ℤ)} (hα : P α) (hst : ∀ p ∈ st, P p.1) :
    ∀ p ∈ addBeadTerm α c st, P p.1 := by
  change ∀ p ∈ (if c = 0 then st else insertBeadTerm α c st), P p.1
  split_ifs <;> [exact hst; exact mem_insertBeadTerm hα hst]

private theorem mem_mergeBeadState {P : List ℕ → Prop} :
    ∀ {st : List (List ℕ × ℤ)}, (∀ p ∈ st, P p.1) → ∀ p ∈ mergeBeadState st, P p.1
  | [], _, _, hp => by cases hp
  | p :: rest, hst, q, hp => by
    simp only [mergeBeadState, List.foldr_cons] at hp
    exact mem_addBeadTerm (hst p (List.mem_cons_self ..))
      (mem_mergeBeadState fun r hr ↦ hst r (List.mem_cons_of_mem _ hr)) q hp

/-- Soundness of `stepEvPlusBeads`: stepping by $k$ multiplies the polynomial interpretation by
$p_k(x_1, \dots, x_d)^2 + p_{2k}(x_1, \dots, x_d)$. -/
theorem evalBeadState_stepEvPlusBeads (d k : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (stepEvPlusBeads d k st) =
      (MvPolynomial.psum (Fin d) ℤ k ^ 2 + MvPolynomial.psum (Fin d) ℤ (2 * k)) *
        evalBeadState d st := by
  rw [stepEvPlusBeads_def, evalBeadState_mergeBeadState, evalBeadState_append,
    evalBeadState_stepPsumBeads, evalBeadState_stepPsumBeads, evalBeadState_stepPsumBeads]; ring

/-- Soundness of `foldEvPlusBeads`: folding `lamParts` multiplies $\Delta_d$ by
$\prod_{k \in \mathrm{lamParts}} (p_k^2 + p_{2k})$. -/
theorem evalBeadState_foldEvPlusBeads (d : ℕ) (lamParts : List ℕ) :
    evalBeadState d (foldEvPlusBeads d lamParts) =
      (lamParts.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 + MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) := by
  have haux : ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
      evalBeadState d (L.foldl (fun acc k ↦ stepEvPlusBeads d k acc) st) = (L.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 + MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
        evalBeadState d st := fun L ↦ by
    induction L with
    | nil => simp
    | cons k _ ih =>
      intro st; rw [List.foldl_cons, ih, evalBeadState_stepEvPlusBeads, List.map_cons,
        List.prod_cons]; ring
  rw [foldEvPlusBeads_def, haux, evalBeadState_initBeadState]

/-- Every bead list produced by `stepEvPlusBeads d k st` has length $d$ and is strictly
decreasing. -/
theorem stepEvPlusBeads_wf (d k : ℕ) (st : List (List ℕ × ℤ)) :
    ∀ p ∈ stepEvPlusBeads d k st, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  rw [stepEvPlusBeads_def]
  refine mem_mergeBeadState (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·)) fun p hp ↦ ?_
  rcases List.mem_append.mp hp with hp | hp
  · exact stepPsumBeads_wf d k _ p hp
  · exact stepPsumBeads_wf d (2 * k) st p hp

/-- Every bead list produced by `foldEvPlusBeads d lamParts` has length $d$ and is strictly
decreasing. -/
theorem foldEvPlusBeads_wf (d : ℕ) (lamParts : List ℕ) :
    ∀ p ∈ foldEvPlusBeads d lamParts, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  have haux : ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
      (∀ p ∈ st, p.1.length = d ∧ p.1.Pairwise (· > ·)) →
      ∀ p ∈ L.foldl (fun acc k ↦ stepEvPlusBeads d k acc) st,
        p.1.length = d ∧ p.1.Pairwise (· > ·) := fun L ↦ by
    induction L with
    | nil => exact fun _ h ↦ h
    | cons k _ ih => exact fun st _ ↦ ih _ (stepEvPlusBeads_wf d k st)
  exact haux lamParts (initBeadState d) (initBeadState_wf d)

/-- For $\lambda \vdash n$ with part list `lamParts` and $\mu \vdash 2n$ with sorted part list
`muParts` of length at most $d$, the unsigned character row sum `evCharRowSum lam μ` equals
`lookupBeadCoeff (betaListFromSorted d muParts) (foldEvPlusBeads d lamParts)`. -/
theorem evCharRowSum_eq_lookupBeadCoeff {n d : ℕ} (lam : n.Partition) (lamParts : List ℕ)
    (hlam : lam.parts = (lamParts : Multiset ℕ)) (μ : (2 * n).Partition) (muParts : List ℕ)
    (hμ : μ.parts = (muParts : Multiset ℕ)) (hsort : muParts.Pairwise (· ≥ ·))
    (hlen : muParts.length ≤ d) :
    evCharRowSum lam μ =
      lookupBeadCoeff (betaListFromSorted d muParts) (foldEvPlusBeads d lamParts) := by
  apply schurCoeff_of_mul_staircase_eq_evalBeadState (evCharRowSum lam)
    (foldEvPlusBeads d lamParts) (foldEvPlusBeads_wf d lamParts) _ μ muParts hμ hsort hlen
  have h1 := sum_ev_unsigned_psumPart_eq_list_prod (σ := Fin d) ℤ lam lamParts hlam
  have h2 := sum_ev_unsigned_psumPart_eq_sum_evCharRowSum_smul_schurPoly (σ := Fin d) ℤ lam
  have hprod : (lamParts.map fun k ↦
      MvPolynomial.psum (Fin d) ℤ k ^ 2 + MvPolynomial.psum (Fin d) ℤ (2 * k)).prod =
      ∑ ν : (2 * n).Partition, evCharRowSum lam ν • TauCeti.schurPoly (Fin d) ℤ ν := by
    simpa only [Int.cast_id] using h1.symm.trans h2
  rw [← hprod, evalBeadState_foldEvPlusBeads]

/-! ### 2. Tree-merge fast bead engine, lookup helpers, and partition enumeration -/

private def listLexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listLexLt as bs

private def mergeBeadSortedCons (α : List ℕ) (c₁ : ℤ) (r₁ : List (List ℕ × ℤ))
    (mergeR₁ : List (List ℕ × ℤ) → List (List ℕ × ℤ)) :
    List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => (α, c₁) :: r₁
  | (β, c₂) :: r₂ =>
    if α = β then
      if c₁ + c₂ = 0 then mergeR₁ r₂ else (α, c₁ + c₂) :: mergeR₁ r₂
    else if listLexLt α β then
      (α, c₁) :: mergeR₁ ((β, c₂) :: r₂)
    else
      (β, c₂) :: mergeBeadSortedCons α c₁ r₁ mergeR₁ r₂

private def mergeBeadSorted : List (List ℕ × ℤ) → List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [], st₂ => st₂
  | (α, c₁) :: r₁, st₂ => mergeBeadSortedCons α c₁ r₁ (mergeBeadSorted r₁) st₂

private def mergeBeadPairs : List (List (List ℕ × ℤ)) → List (List (List ℕ × ℤ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeBeadSorted x y :: mergeBeadPairs rest

private def mergeBeadAllAux : ℕ → List (List (List ℕ × ℤ)) → List (List ℕ × ℤ)
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xs => mergeBeadAllAux fuel (mergeBeadPairs xs)

private def mergeBeadAll (xs : List (List (List ℕ × ℤ))) : List (List ℕ × ℤ) :=
  mergeBeadAllAux (xs.length + 1) xs

private def stepPsumFast (d r : ℕ) (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  mergeBeadAll (st.map fun p ↦ mergeBeadAll ((stepPsumBeads d r [p]).map fun q ↦ [q]))

private def stepEvFast (d k : ℕ) (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  mergeBeadSorted (stepPsumFast d k (stepPsumFast d k st))
    ((stepPsumFast d (2 * k) st).map fun p ↦ (p.1, -p.2))

private def foldEvFast (d : ℕ) (lamParts : List ℕ) : List (List ℕ × ℤ) :=
  lamParts.foldl (fun acc k ↦ stepEvFast d k acc) (initBeadState d)

private theorem evalBeadState_singleton (d : ℕ) (p : List ℕ × ℤ) :
    evalBeadState d [p] =
      p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0) := by
  simp only [evalBeadState_def, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

private theorem evalBeadState_mergeBeadSorted (d : ℕ) :
    ∀ s₁ s₂ : List (List ℕ × ℤ),
      evalBeadState d (mergeBeadSorted s₁ s₂) = evalBeadState d s₁ + evalBeadState d s₂
  | [], s₂ => by simp [mergeBeadSorted, evalBeadState_def]
  | (α, c₁) :: r₁, s₂ => by
    have ih₁ := evalBeadState_mergeBeadSorted d r₁
    induction s₂ with
    | nil => simp [mergeBeadSorted, mergeBeadSortedCons, evalBeadState_def]
    | cons p₂ r₂ ih₂ =>
      rcases p₂ with ⟨β, c₂⟩; rw [mergeBeadSorted, mergeBeadSortedCons]
      split_ifs with hαβ hc _
      · subst hαβ; rw [ih₁ r₂, evalBeadState_cons, evalBeadState_cons, add_add_add_comm,
          ← add_smul, hc, zero_smul, zero_add]
      · subst hαβ; rw [evalBeadState_cons, evalBeadState_cons, evalBeadState_cons, ih₁ r₂,
          add_smul, add_add_add_comm]
      · rw [evalBeadState_cons, evalBeadState_cons, ih₁ ((β, c₂) :: r₂), ← add_assoc]
      · rw [evalBeadState_cons,
          show mergeBeadSortedCons α c₁ r₁ (mergeBeadSorted r₁) r₂ =
            mergeBeadSorted ((α, c₁) :: r₁) r₂ from rfl,
          ih₂, evalBeadState_cons (p := (β, c₂)), add_left_comm]

private theorem mem_mergeBeadSorted {P : List ℕ → Prop} :
    ∀ {s₁ s₂ : List (List ℕ × ℤ)}, (∀ p ∈ s₁, P p.1) → (∀ p ∈ s₂, P p.1) →
      ∀ p ∈ mergeBeadSorted s₁ s₂, P p.1
  | [], _, _, h₂, p, hp => h₂ p hp
  | (α, c₁) :: r₁, s₂, h₁, h₂, p, hp => by
    have hr₁ : ∀ q ∈ r₁, P q.1 := fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)
    have hα : P α := h₁ (α, c₁) (List.mem_cons_self ..)
    induction s₂ generalizing p with
    | nil => exact h₁ p hp
    | cons q₂ r₂ ih₂ =>
      rcases q₂ with ⟨β, c₂⟩; rw [mergeBeadSorted, mergeBeadSortedCons] at hp
      have hr₂ : ∀ q ∈ r₂, P q.1 := fun q hq ↦ h₂ q (List.mem_cons_of_mem _ hq)
      have hβ : P β := h₂ (β, c₂) (List.mem_cons_self ..)
      split_ifs at hp with hαβ hc _
      · exact mem_mergeBeadSorted hr₁ hr₂ p hp
      · exact (List.mem_cons.mp hp).elim (fun h ↦ by subst h; exact hα)
          (mem_mergeBeadSorted hr₁ hr₂ p)
      · exact (List.mem_cons.mp hp).elim (fun h ↦ by subst h; exact hα)
          (mem_mergeBeadSorted hr₁ h₂ p)
      · exact (List.mem_cons.mp hp).elim (fun h ↦ by subst h; exact hβ) (ih₂ hr₂ p)

private theorem evalBeadState_mergeBeadPairs (d : ℕ) :
    ∀ xs : List (List (List ℕ × ℤ)),
      ((mergeBeadPairs xs).map (evalBeadState d)).sum = (xs.map (evalBeadState d)).sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [mergeBeadPairs, List.map_cons, List.sum_cons,
      evalBeadState_mergeBeadSorted, evalBeadState_mergeBeadPairs d rest, add_assoc]

private theorem mem_mergeBeadPairs {P : List ℕ → Prop} :
    ∀ {xs : List (List (List ℕ × ℤ))}, (∀ s ∈ xs, ∀ p ∈ s, P p.1) →
      ∀ s ∈ mergeBeadPairs xs, ∀ p ∈ s, P p.1
  | [], _, _, hs => by cases hs
  | [x], hxs, s, hs => by
    simp only [mergeBeadPairs, List.mem_singleton] at hs
    rw [hs]; exact hxs x (List.mem_singleton_self _)
  | x :: y :: rest, hxs, s, hs => by
    rw [mergeBeadPairs, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact mem_mergeBeadSorted (hxs x (by simp)) (hxs y (by simp))
    · exact mem_mergeBeadPairs (fun z hz ↦ hxs z (by simp [hz])) s hs'

private theorem mergeBeadPairs_length_lt :
    ∀ (x y : List (List ℕ × ℤ)) (rest : List (List (List ℕ × ℤ))),
      (mergeBeadPairs (x :: y :: rest)).length < (x :: y :: rest).length
  | _, _, [] => by simp [mergeBeadPairs]
  | _, _, [_] => by simp [mergeBeadPairs]
  | _, _, z :: w :: rest => by
    have ih := mergeBeadPairs_length_lt z w rest
    simp only [mergeBeadPairs, List.length_cons] at ih ⊢; omega

private theorem evalBeadState_mergeBeadAllAux (d : ℕ) :
    ∀ (fuel : ℕ) (xs : List (List (List ℕ × ℤ))), xs.length ≤ fuel →
      evalBeadState d (mergeBeadAllAux fuel xs) = (xs.map (evalBeadState d)).sum
  | 0, [], _ => by simp [mergeBeadAllAux, evalBeadState_def]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [mergeBeadAllAux, evalBeadState_def]
  | _ + 1, [x], _ => by simp [mergeBeadAllAux]
  | fuel + 1, x :: y :: rest, h => by
    have hlt := mergeBeadPairs_length_lt x y rest
    change evalBeadState d (mergeBeadAllAux fuel (mergeBeadPairs (x :: y :: rest))) = _
    rw [evalBeadState_mergeBeadAllAux d fuel _ (by omega), evalBeadState_mergeBeadPairs]

private theorem mem_mergeBeadAllAux {P : List ℕ → Prop} :
    ∀ (fuel : ℕ) (xs : List (List (List ℕ × ℤ))), (∀ s ∈ xs, ∀ p ∈ s, P p.1) →
      ∀ p ∈ mergeBeadAllAux fuel xs, P p.1
  | 0, _, _, _, hp => by cases hp
  | _ + 1, [], _, _, hp => by cases hp
  | _ + 1, [x], hxs, p, hp => hxs x (List.mem_singleton_self _) p hp
  | fuel + 1, x :: y :: rest, hxs, p, hp =>
    mem_mergeBeadAllAux fuel (mergeBeadPairs (x :: y :: rest)) (mem_mergeBeadPairs hxs) p hp

private theorem evalBeadState_mergeBeadAll (d : ℕ) (xs : List (List (List ℕ × ℤ))) :
    evalBeadState d (mergeBeadAll xs) = (xs.map (evalBeadState d)).sum :=
  evalBeadState_mergeBeadAllAux d (xs.length + 1) xs (Nat.le_succ _)

private theorem mem_mergeBeadAll {P : List ℕ → Prop} {xs : List (List (List ℕ × ℤ))}
    (hxs : ∀ s ∈ xs, ∀ p ∈ s, P p.1) : ∀ p ∈ mergeBeadAll xs, P p.1 :=
  mem_mergeBeadAllAux (xs.length + 1) xs hxs

private theorem evalBeadState_stepPsumFast (d r : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (stepPsumFast d r st) =
      MvPolynomial.psum (Fin d) ℤ r * evalBeadState d st := by
  rw [stepPsumFast, evalBeadState_mergeBeadAll, List.map_map]
  have hterm : (st.map ((evalBeadState d) ∘ fun p ↦
        mergeBeadAll ((stepPsumBeads d r [p]).map fun q ↦ [q]))) =
      st.map fun p ↦ MvPolynomial.psum (Fin d) ℤ r * evalBeadState d [p] := by
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply, evalBeadState_mergeBeadAll, List.map_map]
    have hm : (stepPsumBeads d r [p]).map ((evalBeadState d) ∘ fun q ↦ [q]) =
        (stepPsumBeads d r [p]).map fun q ↦
          q.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ q.1.getD j.1 0) :=
      List.map_congr_left fun q _ ↦ evalBeadState_singleton d q
    rw [hm, ← evalBeadState_def, evalBeadState_stepPsumBeads]
  rw [hterm]; clear hterm; induction st with
  | nil => simp [evalBeadState_def]
  | cons p rest ih =>
    rw [List.map_cons, List.sum_cons, ih, evalBeadState_singleton, evalBeadState_cons, mul_add]

private theorem stepPsumFast_wf (d r : ℕ) (st : List (List ℕ × ℤ)) :
    ∀ p ∈ stepPsumFast d r st, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  rw [stepPsumFast]
  refine mem_mergeBeadAll (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·)) fun s hs ↦ ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
  refine mem_mergeBeadAll (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·)) fun t ht ↦ ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro p hp; rcases List.mem_singleton.mp hp with rfl; exact stepPsumBeads_wf d r [q] _ hu

private theorem evalBeadState_map_neg_fast (d : ℕ) :
    ∀ st : List (List ℕ × ℤ), evalBeadState d (st.map fun p ↦ (p.1, -p.2)) = -evalBeadState d st
  | [] => by simp [evalBeadState_def]
  | p :: rest => by
    rw [List.map_cons, evalBeadState_cons, evalBeadState_cons,
      evalBeadState_map_neg_fast d rest, neg_smul, neg_add]

private theorem evalBeadState_stepEvFast (d k : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (stepEvFast d k st) =
      (MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)) *
        evalBeadState d st := by
  rw [stepEvFast, evalBeadState_mergeBeadSorted, evalBeadState_map_neg_fast,
    evalBeadState_stepPsumFast, evalBeadState_stepPsumFast, evalBeadState_stepPsumFast]; ring

private theorem stepEvFast_wf (d k : ℕ) (st : List (List ℕ × ℤ)) :
    ∀ p ∈ stepEvFast d k st, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  rw [stepEvFast]
  refine mem_mergeBeadSorted (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·))
    (stepPsumFast_wf d k _) fun p hp ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact stepPsumFast_wf d (2 * k) st q hq

private theorem evalBeadState_foldEvFast (d : ℕ) (lamParts : List ℕ) :
    evalBeadState d (foldEvFast d lamParts) =
      (lamParts.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) := by
  have haux : ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
      evalBeadState d (L.foldl (fun acc k ↦ stepEvFast d k acc) st) = (L.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
        evalBeadState d st := fun L ↦ by
    induction L with
    | nil => simp
    | cons k _ ih =>
      intro st; rw [List.foldl_cons, ih, evalBeadState_stepEvFast, List.map_cons, List.prod_cons]
      ring
  rw [foldEvFast, haux, evalBeadState_initBeadState]

private theorem foldEvFast_wf (d : ℕ) (lamParts : List ℕ) :
    ∀ p ∈ foldEvFast d lamParts, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  have haux : ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
      (∀ p ∈ st, p.1.length = d ∧ p.1.Pairwise (· > ·)) →
      ∀ p ∈ L.foldl (fun acc k ↦ stepEvFast d k acc) st,
        p.1.length = d ∧ p.1.Pairwise (· > ·) := fun L ↦ by
    induction L with
    | nil => exact fun _ h ↦ h
    | cons k _ ih => exact fun st _ ↦ ih _ (stepEvFast_wf d k st)
  exact haux lamParts (initBeadState d) (initBeadState_wf d)

private theorem evAltCharRowSum_eq_lookupBeadCoeff_fast {n d : ℕ} (lam : n.Partition)
    (lamParts : List ℕ) (hlam : lam.parts = (lamParts : Multiset ℕ))
    (μ : (2 * n).Partition) (muParts : List ℕ) (hμ : μ.parts = (muParts : Multiset ℕ))
    (hsort : muParts.Pairwise (· ≥ ·)) (hlen : muParts.length ≤ d) :
    evAltCharRowSum lam μ =
      lookupBeadCoeff (betaListFromSorted d muParts) (foldEvFast d lamParts) := by
  refine schurCoeff_of_mul_staircase_eq_evalBeadState (evAltCharRowSum lam)
    (foldEvFast d lamParts) (foldEvFast_wf d lamParts) ?_ μ muParts hμ hsort hlen
  have h1 := sum_ev_alternating_psumPart_eq_list_prod (σ := Fin d) ℤ lam lamParts hlam
  have h2 := sum_ev_alternating_psumPart_eq_sum_evAltCharRowSum_smul_schurPoly (σ := Fin d) ℤ lam
  have hprod : (lamParts.map fun k ↦
      MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod =
      ∑ ν : (2 * n).Partition, evAltCharRowSum lam ν • TauCeti.schurPoly (Fin d) ℤ ν := by
    simpa only [Int.cast_id] using h1.symm.trans h2
  rw [← hprod, evalBeadState_foldEvFast]

private theorem lookupBeadCoeff_eq_sum_ite (β : List ℕ) (st : List (List ℕ × ℤ)) :
    lookupBeadCoeff β st = (st.map fun p ↦ if p.1 = β then p.2 else 0).sum := by
  rw [lookupBeadCoeff_def]
  induction st with
  | nil => simp
  | cons p _ ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : p.1 = β <;> simp [hp, ih]

private def updateMatchingCoeffs (α : List ℕ) (c : ℤ) :
    List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => []
  | (β, acc) :: rest => (β, if α = β then acc + c else acc) :: updateMatchingCoeffs α c rest

private def lookupBeadCoeffsFold (st init : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  st.foldl (fun acc p ↦ updateMatchingCoeffs p.1 p.2 acc) init

private theorem updateMatchingCoeffs_eq_map (α : List ℕ) (c : ℤ) (init : List (List ℕ × ℤ)) :
    updateMatchingCoeffs α c init =
      init.map fun q ↦ (q.1, if α = q.1 then q.2 + c else q.2) := by
  induction init with
  | nil => rfl
  | cons q _ ih => rcases q with ⟨_, _⟩; simp [updateMatchingCoeffs, ih]

private theorem lookupBeadCoeffsFold_eq_map (st init : List (List ℕ × ℤ)) :
    lookupBeadCoeffsFold st init = init.map fun q ↦ (q.1, q.2 + lookupBeadCoeff q.1 st) := by
  induction st generalizing init with
  | nil => simp [lookupBeadCoeffsFold, lookupBeadCoeff_def]
  | cons p _ ih =>
    rcases p with ⟨α, c⟩
    rw [lookupBeadCoeffsFold, List.foldl_cons, ← lookupBeadCoeffsFold, ih,
      updateMatchingCoeffs_eq_map, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    rw [lookupBeadCoeff_eq_sum_ite, lookupBeadCoeff_eq_sum_ite, List.map_cons, List.sum_cons]
    by_cases h : α = q.1 <;> simp [h]; ring

private theorem map_snd_lookupBeadCoeffsFold (st : List (List ℕ × ℤ)) (betas : List (List ℕ)) :
    (lookupBeadCoeffsFold st (betas.map fun β ↦ (β, 0))).map Prod.snd =
      betas.map (lookupBeadCoeff · st) := by
  rw [lookupBeadCoeffsFold_eq_map, List.map_map, List.map_map]
  exact List.map_congr_left fun β _ ↦ by simp

/-- Structurally recursive helper enumerating all weakly decreasing lists of positive integers
`≤ m` summing to `rem` within recursion budget `fuel`. -/
@[expose] def genSortedPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, rem => if rem = 0 then [[]] else []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, rem + 1 =>
    (if m + 1 ≤ rem + 1 then
      (genSortedPartsAux fuel (m + 1) (rem + 1 - (m + 1))).map ((m + 1) :: ·)
     else []) ++ genSortedPartsAux fuel m (rem + 1)

/-- Enumerate all weakly decreasing lists of positive integers `≤ m` summing to `rem`. -/
@[expose] def genSortedParts (m rem : ℕ) : List (List ℕ) := genSortedPartsAux (m + rem) m rem

private theorem genSortedPartsAux_spec :
    ∀ fuel m rem (L : List ℕ), L ∈ genSortedPartsAux fuel m rem →
      (∀ x ∈ L, 0 < x ∧ x ≤ m) ∧ L.sum = rem ∧ L.Pairwise (· ≥ ·)
  | 0, _, _, L, hL => by
    rw [genSortedPartsAux] at hL; split_ifs at hL with h0
    · rw [List.mem_singleton] at hL; subst hL h0; simp
    · cases hL
  | _ + 1, _, 0, L, hL => by rw [genSortedPartsAux, List.mem_singleton] at hL; subst hL; simp
  | _ + 1, 0, _ + 1, L, hL => by rw [genSortedPartsAux] at hL; cases hL
  | fuel + 1, m + 1, rem + 1, L, hL => by
    rw [genSortedPartsAux, List.mem_append] at hL
    rcases hL with hL | hL
    · split_ifs at hL with hle
      · obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
        have ih := genSortedPartsAux_spec fuel (m + 1) (rem + 1 - (m + 1)) L' hL'
        refine ⟨fun x hx ↦ ?_, by rw [List.sum_cons, ih.2.1]; omega,
          List.pairwise_cons.mpr ⟨fun x hx ↦ (ih.1 x hx).2, ih.2.2⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx' <;> [omega; exact ih.1 x hx']
      · cases hL
    · have ih := genSortedPartsAux_spec fuel m (rem + 1) L hL
      exact ⟨fun x hx ↦ ⟨(ih.1 x hx).1, Nat.le_succ_of_le (ih.1 x hx).2⟩, ih.2.1, ih.2.2⟩

private theorem genSortedParts_spec {m rem : ℕ} {L : List ℕ} (hL : L ∈ genSortedParts m rem) :
    (∀ x ∈ L, 0 < x ∧ x ≤ m) ∧ L.sum = rem ∧ L.Pairwise (· ≥ ·) :=
  genSortedPartsAux_spec (m + rem) m rem L hL

private theorem mem_genSortedPartsAux_of_spec :
    ∀ fuel m rem (L : List ℕ), m + rem ≤ fuel →
      (∀ x ∈ L, 0 < x ∧ x ≤ m) → L.sum = rem → L.Pairwise (· ≥ ·) →
      L ∈ genSortedPartsAux fuel m rem
  | 0, m, rem, L, hfuel, hb, hs, _ => by
    have hrem : rem = 0 := by omega
    subst hrem; cases L with
    | nil => simp [genSortedPartsAux]
    | cons a _ => have := (hb a (List.mem_cons_self ..)).1; rw [List.sum_cons] at hs; omega
  | _ + 1, m, 0, L, _, hb, hs, _ => by
    cases L with
    | nil => rw [genSortedPartsAux]; exact List.mem_singleton_self []
    | cons a _ => have := (hb a (List.mem_cons_self ..)).1; rw [List.sum_cons] at hs; omega
  | _ + 1, 0, rem + 1, L, _, hb, hs, _ => by
    cases L with
    | nil => simp at hs
    | cons a _ => have := hb a (List.mem_cons_self ..); omega
  | fuel + 1, m + 1, rem + 1, L, hfuel, hb, hs, hpw => by
    cases L with
    | nil => simp at hs
    | cons a L' =>
      have ha := hb a (List.mem_cons_self ..); rw [genSortedPartsAux, List.mem_append]
      rcases Nat.lt_or_eq_of_le ha.2 with hlt | rfl
      · right
        refine mem_genSortedPartsAux_of_spec fuel m (rem + 1) (a :: L') (by omega) ?_ hs hpw
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ha.1, Nat.le_of_lt_succ hlt⟩
        · exact ⟨(hb x (List.mem_cons_of_mem _ hx')).1,
            le_trans ((List.pairwise_cons.mp hpw).1 x hx') (Nat.le_of_lt_succ hlt)⟩
      · left; have hle : m + 1 ≤ rem + 1 := by rw [List.sum_cons] at hs; omega
        simp only [hle, ↓reduceIte, List.mem_map]
        exact ⟨L', mem_genSortedPartsAux_of_spec fuel (m + 1) (rem + 1 - (m + 1)) L' (by omega)
          (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)) (by rw [List.sum_cons] at hs; omega)
          (List.pairwise_cons.mp hpw).2, rfl⟩

private theorem genSortedPartsAux_nodup :
    ∀ fuel m rem, (genSortedPartsAux fuel m rem).Nodup
  | 0, _, _ => by rw [genSortedPartsAux]; split_ifs <;> simp
  | _ + 1, _, 0 => by rw [genSortedPartsAux]; exact List.nodup_singleton []
  | _ + 1, 0, _ + 1 => by rw [genSortedPartsAux]; exact List.nodup_nil
  | fuel + 1, m + 1, rem + 1 => by
    rw [genSortedPartsAux, List.nodup_append]
    refine ⟨?_, genSortedPartsAux_nodup fuel m (rem + 1), ?_⟩
    · split_ifs
      · exact (genSortedPartsAux_nodup fuel (m + 1) (rem + 1 - (m + 1))).map List.cons_injective
      · exact List.nodup_nil
    · intro L₁ hL₁ L₂ hL₂ heq; subst heq; split_ifs at hL₁
      · obtain ⟨L', -, rfl⟩ := List.mem_map.mp hL₁
        have := (genSortedPartsAux_spec fuel m (rem + 1) ((m + 1) :: L') hL₂).1 (m + 1)
          (List.mem_cons_self ..); omega
      · cases hL₁

private theorem sum_map_two_mul : ∀ Q : List ℕ, (Q.map (2 * ·)).sum = 2 * Q.sum
  | [] => by simp
  | a :: Q' => by simp [List.map_cons, List.sum_cons, sum_map_two_mul Q']; omega

private theorem length_le_sum_of_pos : ∀ {Q : List ℕ}, (∀ x ∈ Q, 1 ≤ x) → Q.length ≤ Q.sum
  | [], _ => by simp
  | a :: Q', h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := length_le_sum_of_pos fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.sum_cons]; omega

/-- Construct the even partition $2Q \vdash 2n$ from a half-part list `Q ∈ genSortedParts n n`. -/
def evenPartOfHalf (n : ℕ) (Q : List ℕ) (hQ : Q ∈ genSortedParts n n) : (2 * n).Partition :=
  mkPartition (2 * n) (Q.map (2 * ·))
    (fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := (genSortedParts_spec hQ).1 q hq; omega)
    (by rw [sum_map_two_mul, (genSortedParts_spec hQ).2.1])

/-- Parts multiset of `evenPartOfHalf n Q hQ`. -/
theorem evenPartOfHalf_parts (n : ℕ) (Q : List ℕ) (hQ : Q ∈ genSortedParts n n) :
    (evenPartOfHalf n Q hQ).parts = ((Q.map (2 * ·)) : Multiset ℕ) := by
  dsimp [evenPartOfHalf]; rw [mkPartition_parts]

private theorem pairwise_two_mul_of_mem_genSortedParts {n : ℕ} {Q : List ℕ}
    (hQ : Q ∈ genSortedParts n n) : (Q.map (2 * ·)).Pairwise (· ≥ ·) :=
  List.pairwise_map.mpr ((genSortedParts_spec hQ).2.2.imp fun {a b} hab ↦ by omega)

private theorem evenPartOfHalf_inj {n : ℕ} {Q₁ Q₂ : List ℕ} (h₁ : Q₁ ∈ genSortedParts n n)
    (h₂ : Q₂ ∈ genSortedParts n n) (heq : evenPartOfHalf n Q₁ h₁ = evenPartOfHalf n Q₂ h₂) :
    Q₁ = Q₂ := by
  have hp := congrArg Nat.Partition.parts heq
  rw [evenPartOfHalf_parts, evenPartOfHalf_parts] at hp
  have hmap : Q₁.map (2 * ·) = Q₂.map (2 * ·) := by
    rw [← List.mergeSort_eq_self (· ≥ ·) (pairwise_two_mul_of_mem_genSortedParts h₁),
      ← List.mergeSort_eq_self (· ≥ ·) (pairwise_two_mul_of_mem_genSortedParts h₂),
      ← Multiset.coe_sort, ← Multiset.coe_sort, hp]
  exact List.map_injective_iff.mpr (fun _ _ h ↦ by omega) hmap

private theorem exists_mem_genSortedParts_of_mem_evenRowPartitionsUnbounded {n : ℕ}
    {μ : (2 * n).Partition} (hμ : μ ∈ evenRowPartitionsUnbounded (2 * n)) :
    ∃ Q ∈ genSortedParts n n, μ.parts = ((Q.map (2 * ·)) : Multiset ℕ) := by
  rw [mem_evenRowPartitionsUnbounded] at hμ
  set L := μ.parts.sort (· ≥ ·); set Q := L.map (· / 2)
  have hL_even : ∀ p ∈ L, 0 < p ∧ Even p := fun p hp ↦
    ⟨μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hp), hμ p ((Multiset.mem_sort (· ≥ ·)).mp hp)⟩
  have hmap : Q.map (2 * ·) = L := List.ext_getElem (by simp [Q]) fun i hi₁ hi₂ ↦ by
    rw [List.getElem_map, List.getElem_map]
    obtain ⟨k, hk⟩ := (hL_even L[i] (List.getElem_mem hi₂)).2; omega
  have hL_sum : L.sum = 2 * n := by
    have hs : (L : Multiset ℕ).sum = μ.parts.sum := congrArg Multiset.sum (Multiset.sort_eq _ _)
    rwa [Multiset.sum_coe, μ.parts_sum] at hs
  have hQ_sum : Q.sum = n := by
    have h2 : 2 * Q.sum = L.sum := by rw [← hmap, sum_map_two_mul]
    omega
  refine ⟨Q, mem_genSortedPartsAux_of_spec (n + n) n n Q (le_refl _) (fun q hq ↦ ?_) hQ_sum
    (List.pairwise_map.mpr ((Multiset.pairwise_sort _ _).imp fun {a b} ↦ Nat.div_le_div_right)),
    by rw [hmap]; exact (Multiset.sort_eq _ _).symm⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hle : p / 2 ≤ Q.sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem (f := (· / 2)) hp)
  obtain ⟨hpos, k, rfl⟩ := hL_even p hp; omega

private theorem rowLen_zero_of_parts {m : ℕ} {μ : m.Partition} (L : List ℕ)
    (hμ : μ.parts = (L : Multiset ℕ)) (hsort : L.Pairwise (· ≥ ·)) :
    (YoungDiagram.ofPartition μ).rowLen 0 = L.getD 0 0 := by
  rw [YoungDiagram.rowLen_ofPartition, hμ, Multiset.coe_sort,
    List.mergeSort_eq_self (· ≥ ·) hsort]

private theorem rowLen_zero_evenPartOfHalf {n : ℕ} (Q : List ℕ) (hQ : Q ∈ genSortedParts n n) :
    (YoungDiagram.ofPartition (evenPartOfHalf n Q hQ)).rowLen 0 = 2 * Q.getD 0 0 := by
  rw [rowLen_zero_of_parts _ (evenPartOfHalf_parts n Q hQ)
    (pairwise_two_mul_of_mem_genSortedParts hQ)]; cases Q <;> simp

private theorem sum_evenRowPartitionsUnbounded_eq_pmap {n : ℕ} (f : (2 * n).Partition → ℤ) :
    ∑ μ ∈ evenRowPartitionsUnbounded (2 * n), f μ =
      ((genSortedParts n n).pmap (fun Q hQ ↦ f (evenPartOfHalf n Q hQ)) (fun _ h ↦ h)).sum := by
  set ps := (genSortedParts n n).pmap (evenPartOfHalf n) (fun _ h ↦ h)
  have hnd : ps.Nodup := List.Nodup.pmap
    (fun _ h₁ _ h₂ heq ↦ evenPartOfHalf_inj h₁ h₂ heq) (genSortedPartsAux_nodup (n + n) n n)
  have hset : evenRowPartitionsUnbounded (2 * n) = ps.toFinset := by
    ext μ; rw [List.mem_toFinset]; constructor
    · intro hμ
      obtain ⟨Q, hQ, hparts⟩ := exists_mem_genSortedParts_of_mem_evenRowPartitionsUnbounded hμ
      exact List.mem_pmap.mpr ⟨Q, hQ, Nat.Partition.ext (by rw [evenPartOfHalf_parts, ← hparts])⟩
    · intro hμ; obtain ⟨Q, hQ, rfl⟩ := List.mem_pmap.mp hμ
      rw [mem_evenRowPartitionsUnbounded, evenPartOfHalf_parts]
      intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hp)
      exact even_two_mul q
  rw [hset, List.sum_toFinset _ hnd, ← Multiset.sum_coe, ← Multiset.map_coe, ← List.map_pmap]
  rfl

private theorem sum_filter_pmap_lookup {n d : ℕ} (L : List (List ℕ))
    (hL : ∀ Q ∈ L, Q ∈ genSortedParts n n) (lam : n.Partition) (lamParts : List ℕ)
    (hlam : lam.parts = (lamParts : Multiset ℕ)) (N : ℕ)
    (hd : ∀ Q ∈ genSortedParts n n, Q.length ≤ 2 * N + 1 → 2 * Q.getD 0 0 ≤ n → Q.length ≤ d) :
    (L.pmap (fun Q hQ ↦
        if (evenPartOfHalf n Q hQ).parts.card ≤ 2 * N + 1 then
          evAltCharRowSum lam (evenPartOfHalf n Q hQ)
        else 0) hL).sum =
      ((L.filter fun Q ↦ Q.length ≤ 2 * N + 1 ∧ 2 * Q.getD 0 0 ≤ n).map fun Q ↦
        lookupBeadCoeff (betaListFromSorted d (Q.map (2 * ·))) (foldEvFast d lamParts)).sum := by
  induction L with
  | nil => simp
  | cons Q rest ih =>
    have hQmem := hL Q (List.mem_cons_self ..)
    have hcard : (evenPartOfHalf n Q hQmem).parts.card = Q.length := by
      rw [evenPartOfHalf_parts, Multiset.coe_card, List.length_map]
    have hrow := rowLen_zero_evenPartOfHalf Q hQmem
    have ih' := ih fun Q' hQ' ↦ hL Q' (List.mem_cons_of_mem _ hQ')
    simp only [List.pmap, List.sum_cons, List.filter_cons]
    by_cases hlen : Q.length ≤ 2 * N + 1
    · by_cases hmu : 2 * Q.getD 0 0 ≤ n
      · have hlen_d : (Q.map (2 * ·)).length ≤ d := by
          rw [List.length_map]; exact hd Q hQmem hlen hmu
        simp only [hcard, hlen, hmu, and_self, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons, ih', add_left_inj]
        exact evAltCharRowSum_eq_lookupBeadCoeff_fast lam lamParts hlam _ (Q.map (2 * ·))
          (evenPartOfHalf_parts n Q hQmem) (pairwise_two_mul_of_mem_genSortedParts hQmem) hlen_d
      · have hlt : n < (YoungDiagram.ofPartition (evenPartOfHalf n Q hQmem)).rowLen 0 := by omega
        simp only [hcard, hlen, hmu, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih']
        rw [evAltCharRowSum_eq_zero_of_lt lam (evenPartOfHalf n Q hQmem) hlt, zero_add]
    · simp [hcard, hlen, ih']

private theorem evenRowAltCharSum_eq_lookupBeadFold {n d : ℕ} (lam : n.Partition)
    (lamParts : List ℕ) (hlam : lam.parts = (lamParts : Multiset ℕ)) (N : ℕ)
    (hd : ∀ Q ∈ genSortedParts n n, Q.length ≤ 2 * N + 1 → 2 * Q.getD 0 0 ≤ n → Q.length ≤ d) :
    evenRowAltCharSum lam N =
      ((lookupBeadCoeffsFold (foldEvFast d lamParts) (((genSortedParts n n).filter fun Q ↦
        Q.length ≤ 2 * N + 1 ∧ 2 * Q.getD 0 0 ≤ n).map fun Q ↦
          (betaListFromSorted d (Q.map (2 * ·)), 0))).map Prod.snd).sum := by
  have hflt : evenRowPartitions (2 * n) (2 * N + 1) =
      (evenRowPartitionsUnbounded (2 * n)).filter fun μ ↦ μ.parts.card ≤ 2 * N + 1 := by
    ext μ; simp [and_comm]
  rw [evenRowAltCharSum_def, hflt, Finset.sum_filter,
    sum_evenRowPartitionsUnbounded_eq_pmap (n := n) fun μ ↦
      if μ.parts.card ≤ 2 * N + 1 then evAltCharRowSum lam μ else 0]
  have hmap : (((genSortedParts n n).filter fun Q ↦ Q.length ≤ 2 * N + 1 ∧ 2 * Q.getD 0 0 ≤ n).map
        fun Q ↦ (betaListFromSorted d (Q.map (2 * ·)), (0 : ℤ))) =
      (((genSortedParts n n).filter fun Q ↦ Q.length ≤ 2 * N + 1 ∧ 2 * Q.getD 0 0 ≤ n).map
        fun Q ↦ betaListFromSorted d (Q.map (2 * ·))).map fun β ↦ (β, 0) := by simp [List.map_map]
  rw [hmap, map_snd_lookupBeadCoeffsFold, List.map_map]
  exact sum_filter_pmap_lookup (genSortedParts n n) (fun _ h ↦ h) lam lamParts hlam N hd

private def mkPartList (m : ℕ) (ls : List (List ℕ))
    (hpos : ∀ xs ∈ ls, ∀ x ∈ xs, 0 < x) (hsum : ∀ xs ∈ ls, xs.sum = m) : List m.Partition :=
  ls.pmap (fun xs hxs ↦ mkPartition m xs (hpos xs hxs) (hsum xs hxs)) (fun _ h ↦ h)

private theorem evenRowPartitionsUnbounded_eq_mkPartList {n : ℕ} (ls : List (List ℕ))
    (hpos : ∀ xs ∈ ls, ∀ x ∈ xs, 0 < x) (hsum : ∀ xs ∈ ls, xs.sum = 2 * n)
    (heven : ∀ xs ∈ ls, ∀ x ∈ xs, Even x)
    (hcover : ∀ Q ∈ genSortedParts n n, Q.map (2 * ·) ∈ ls) :
    evenRowPartitionsUnbounded (2 * n) = (mkPartList (2 * n) ls hpos hsum).toFinset := by
  ext μ; rw [List.mem_toFinset, mem_evenRowPartitionsUnbounded]; constructor
  · intro hμ
    obtain ⟨Q, hQ, hparts⟩ := exists_mem_genSortedParts_of_mem_evenRowPartitionsUnbounded
      (mem_evenRowPartitionsUnbounded.mpr hμ)
    exact List.mem_pmap.mpr
      ⟨Q.map (2 * ·), hcover Q hQ, Nat.Partition.ext (by rw [mkPartition_parts, hparts])⟩
  · intro hμ; rw [mkPartList, List.mem_pmap] at hμ; obtain ⟨xs, hxs, rfl⟩ := hμ
    rw [mkPartition_parts]; exact fun p hp ↦ heven xs hxs p (Multiset.mem_coe.mp hp)

private theorem evenRowPartitions_eq_mkPartList {n N : ℕ} (ls : List (List ℕ))
    (hpos : ∀ xs ∈ ls, ∀ x ∈ xs, 0 < x) (hsum : ∀ xs ∈ ls, xs.sum = 2 * n)
    (hvalid : ∀ xs ∈ ls, xs.length ≤ N ∧ ∀ x ∈ xs, Even x)
    (hcover : ∀ Q ∈ genSortedParts n n, Q.length ≤ N → Q.map (2 * ·) ∈ ls) :
    evenRowPartitions (2 * n) N = (mkPartList (2 * n) ls hpos hsum).toFinset := by
  ext μ; rw [List.mem_toFinset, mem_evenRowPartitions]; constructor
  · rintro ⟨hlen, hev⟩
    obtain ⟨Q, hQ, hparts⟩ := exists_mem_genSortedParts_of_mem_evenRowPartitionsUnbounded
      (mem_evenRowPartitionsUnbounded.mpr hev)
    have hQlen : Q.length ≤ N := by
      have hc : (Q.map (2 * ·)).length = μ.parts.card := by rw [hparts, Multiset.coe_card]
      rw [List.length_map] at hc; omega
    exact List.mem_pmap.mpr
      ⟨Q.map (2 * ·), hcover Q hQ hQlen, Nat.Partition.ext (by rw [mkPartition_parts, hparts])⟩
  · intro hμ; rw [mkPartList, List.mem_pmap] at hμ; obtain ⟨xs, hxs, rfl⟩ := hμ
    rw [mkPartition_parts, Multiset.coe_card]
    exact ⟨(hvalid xs hxs).1, fun p hp ↦ (hvalid xs hxs).2 p (Multiset.mem_coe.mp hp)⟩

/-- The partition $(10, 10) \vdash 20$. -/
def part10_10 : (20 : ℕ).Partition := mkPartition 20 [10, 10] (by decide) (by decide)

/-- Unfolding lemma for `part10_10`. -/
theorem part10_10_def : part10_10 = mkPartition 20 [10, 10] (by decide) (by decide) := by rfl

/-- Exact enumeration of $\mathcal{R}_\infty(10)$ ($7$ partitions). -/
theorem evenRowPartitionsUnbounded_ten_eq :
    evenRowPartitionsUnbounded 10 =
      {part10, part82, part64, part442, part622, part4222, part22222} := by
  rw [evenRowPartitionsUnbounded_eq_mkPartList (n := 5)
    [[10], [8, 2], [6, 4], [4, 4, 2], [6, 2, 2], [4, 2, 2, 2], [2, 2, 2, 2, 2]]
    (by decide) (by decide) (by decide) (by decide)]
  dsimp only [mkPartList, List.pmap]; ext μ
  simp only [part10_def, part82_def, part64_def, part442_def, part622_def, part4222_def,
    part22222_def, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]

/-- Exact enumeration of $\mathcal{R}_3(10)$ ($5$ partitions). -/
theorem evenRowPartitions_ten_three_eq :
    evenRowPartitions 10 3 = {part10, part82, part64, part442, part622} := by
  rw [evenRowPartitions_eq_mkPartList (n := 5) (N := 3)
    [[10], [8, 2], [6, 4], [4, 4, 2], [6, 2, 2]] (by decide) (by decide) (by decide) (by decide)]
  dsimp only [mkPartList, List.pmap]; ext μ
  simp only [part10_def, part82_def, part64_def, part442_def, part622_def, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private theorem conj_eq_of_parts {m : ℕ} {μ ν : m.Partition} (L C : List ℕ)
    (hμ : μ.parts = (L : Multiset ℕ)) (hsort : L.Pairwise (· ≥ ·))
    (hν : ν.parts = (C : Multiset ℕ))
    (hcalc : (List.range (L.getD 0 0)).map (fun j ↦ (L.filter (j < ·)).length) = C) :
    μ.conjugate = ν := by
  apply Nat.Partition.ext; rw [conjugate_parts_of_parts_eq μ L hμ hsort, hν, hcalc]

private theorem conj_part10 : part10.conjugate = part1111111111 :=
  conj_eq_of_parts [10] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by rw [part10_def, mkPartition_parts])
    (by decide) (by rw [part1111111111_def, mkPartition_parts]) (by decide)

private theorem conj_part82 : part82.conjugate = part22111111 :=
  conj_eq_of_parts [8, 2] [2, 2, 1, 1, 1, 1, 1, 1] (by rw [part82_def, mkPartition_parts])
    (by decide) (by rw [part22111111_def, mkPartition_parts]) (by decide)

private theorem conj_part64 : part64.conjugate = part222211 :=
  conj_eq_of_parts [6, 4] [2, 2, 2, 2, 1, 1] (by rw [part64_def, mkPartition_parts])
    (by decide) (by rw [part222211_def, mkPartition_parts]) (by decide)

private theorem conj_part442 : part442.conjugate = part3322 :=
  conj_eq_of_parts [4, 4, 2] [3, 3, 2, 2] (by rw [part442_def, mkPartition_parts])
    (by decide) (by rw [part3322_def, mkPartition_parts]) (by decide)

private theorem conj_part622 : part622.conjugate = part331111 :=
  conj_eq_of_parts [6, 2, 2] [3, 3, 1, 1, 1, 1] (by rw [part622_def, mkPartition_parts])
    (by decide) (by rw [part331111_def, mkPartition_parts]) (by decide)

private theorem conj_part4222 : part4222.conjugate = part4411 :=
  conj_eq_of_parts [4, 2, 2, 2] [4, 4, 1, 1] (by rw [part4222_def, mkPartition_parts])
    (by decide) (by rw [part4411_def, mkPartition_parts]) (by decide)

private theorem conj_part22222 : part22222.conjugate = part55 :=
  conj_eq_of_parts [2, 2, 2, 2, 2] [5, 5] (by rw [part22222_def, mkPartition_parts])
    (by decide) (by rw [part55_def, mkPartition_parts]) (by decide)

/-- Exact enumeration of $\mathcal{R}_\infty^c(10)$ ($7$ conjugate partitions). -/
theorem evenColPartitionsUnbounded_ten_eq :
    evenColPartitionsUnbounded 10 =
      {part55, part4411, part3322, part331111, part222211, part22111111, part1111111111} := by
  ext μ; nth_rw 1 [← Nat.Partition.conjugate_conjugate μ]
  rw [conjugate_mem_evenColPartitionsUnbounded_iff, evenRowPartitionsUnbounded_ten_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro (h | h | h | h | h | h | h) <;>
      have hc := congrArg Nat.Partition.conjugate h <;>
      rw [Nat.Partition.conjugate_conjugate] at hc <;>
      simp [hc, conj_part10, conj_part82, conj_part64, conj_part442, conj_part622,
        conj_part4222, conj_part22222]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [← conj_part10, ← conj_part82, ← conj_part64, ← conj_part442, ← conj_part622,
        ← conj_part4222, ← conj_part22222, Nat.Partition.conjugate_conjugate]

/-- Exact enumeration of $\mathcal{R}_2^c(10) = \{(5, 5)\}$. -/
theorem evenColPartitions_ten_two_eq : evenColPartitions 10 2 = {part55} := by
  ext μ; nth_rw 1 [← Nat.Partition.conjugate_conjugate μ]
  rw [conjugate_mem_evenColPartitions_iff, evenRowPartitionsUnbounded_ten_eq,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hrow⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hbad : ∀ {L : List ℕ}, μ.conjugate.parts = (L : Multiset ℕ) → L.Pairwise (· ≥ ·) →
        2 < L.getD 0 0 → μ = part55 := fun hL hs hgt ↦ by
      rw [rowLen_zero_of_parts _ hL hs] at hrow; omega
    rcases hmem with h | h | h | h | h | h | h
    · exact hbad (by rw [h, part10_def, mkPartition_parts]) (by decide) (by decide)
    · exact hbad (by rw [h, part82_def, mkPartition_parts]) (by decide) (by decide)
    · exact hbad (by rw [h, part64_def, mkPartition_parts]) (by decide) (by decide)
    · exact hbad (by rw [h, part442_def, mkPartition_parts]) (by decide) (by decide)
    · exact hbad (by rw [h, part622_def, mkPartition_parts]) (by decide) (by decide)
    · exact hbad (by rw [h, part4222_def, mkPartition_parts]) (by decide) (by decide)
    · have hc := congrArg Nat.Partition.conjugate h
      rwa [Nat.Partition.conjugate_conjugate, conj_part22222] at hc
  · rintro rfl
    refine ⟨by simp [← conj_part22222, Nat.Partition.conjugate_conjugate], ?_⟩
    rw [← conj_part22222, Nat.Partition.conjugate_conjugate,
      rowLen_zero_of_parts [2, 2, 2, 2, 2] (by rw [part22222_def, mkPartition_parts]) (by decide)]
    decide

private def evenPart16Lists : List (List ℕ) :=
  [ [16], [14, 2], [12, 4], [12, 2, 2], [10, 6], [10, 4, 2], [10, 2, 2, 2],
    [8, 8], [8, 6, 2], [8, 4, 4], [8, 4, 2, 2], [8, 2, 2, 2, 2],
    [6, 6, 4], [6, 6, 2, 2], [6, 4, 4, 2], [6, 4, 2, 2, 2], [6, 2, 2, 2, 2, 2],
    [4, 4, 4, 4], [4, 4, 4, 2, 2], [4, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2] ]

private def evenPart16Le8Lists : List (List ℕ) :=
  evenPart16Lists.drop 7

private def evenPart20Len3Lists : List (List ℕ) :=
  [ [20], [18, 2], [16, 4], [16, 2, 2], [14, 6], [14, 4, 2], [12, 8], [12, 6, 2],
    [12, 4, 4], [10, 10], [10, 8, 2], [10, 6, 4], [8, 8, 4], [8, 6, 6] ]

/-- Exact enumeration of $\mathcal{R}_\infty(16)$ ($22$ even partitions of $16$). -/
theorem evenRowPartitionsUnbounded_sixteen_eq :
    evenRowPartitionsUnbounded 16 = ({
      mkPartition 16 [16] (by decide) (by decide), mkPartition 16 [14, 2] (by decide) (by decide),
      mkPartition 16 [12, 4] (by decide) (by decide),
      mkPartition 16 [12, 2, 2] (by decide) (by decide),
      mkPartition 16 [10, 6] (by decide) (by decide),
      mkPartition 16 [10, 4, 2] (by decide) (by decide),
      mkPartition 16 [10, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [8, 8] (by decide) (by decide),
      mkPartition 16 [8, 6, 2] (by decide) (by decide),
      mkPartition 16 [8, 4, 4] (by decide) (by decide),
      mkPartition 16 [8, 4, 2, 2] (by decide) (by decide),
      mkPartition 16 [8, 2, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [6, 6, 4] (by decide) (by decide),
      mkPartition 16 [6, 6, 2, 2] (by decide) (by decide),
      mkPartition 16 [6, 4, 4, 2] (by decide) (by decide),
      mkPartition 16 [6, 4, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [6, 2, 2, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [4, 4, 4, 4] (by decide) (by decide),
      mkPartition 16 [4, 4, 4, 2, 2] (by decide) (by decide),
      mkPartition 16 [4, 4, 2, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [4, 2, 2, 2, 2, 2, 2] (by decide) (by decide),
      mkPartition 16 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide) } :
        Finset (16 : ℕ).Partition) := by
  rw [evenRowPartitionsUnbounded_eq_mkPartList (n := 8) evenPart16Lists
    (by decide) (by decide) (by decide) (by decide)]
  dsimp only [mkPartList, evenPart16Lists, List.pmap]; ext μ
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]

/-- Exact enumeration of $\mathcal{R}_3(20)$ ($14$ partitions of $20$ into at most $3$ even
parts). -/
theorem evenRowPartitions_twenty_three_eq :
    evenRowPartitions 20 3 = ({
      mkPartition 20 [20] (by decide) (by decide), mkPartition 20 [18, 2] (by decide) (by decide),
      mkPartition 20 [16, 4] (by decide) (by decide),
      mkPartition 20 [16, 2, 2] (by decide) (by decide),
      mkPartition 20 [14, 6] (by decide) (by decide),
      mkPartition 20 [14, 4, 2] (by decide) (by decide),
      mkPartition 20 [12, 8] (by decide) (by decide),
      mkPartition 20 [12, 6, 2] (by decide) (by decide),
      mkPartition 20 [12, 4, 4] (by decide) (by decide), part10_10,
      mkPartition 20 [10, 8, 2] (by decide) (by decide),
      mkPartition 20 [10, 6, 4] (by decide) (by decide),
      mkPartition 20 [8, 8, 4] (by decide) (by decide),
      mkPartition 20 [8, 6, 6] (by decide) (by decide) } : Finset (20 : ℕ).Partition) := by
  rw [evenRowPartitions_eq_mkPartList (n := 10) (N := 3) evenPart20Len3Lists
    (by decide) (by decide) (by decide) (by decide)]
  dsimp only [mkPartList, evenPart20Len3Lists, List.pmap]; ext μ
  simp only [part10_10_def, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]

/-- Exact enumeration of $\mathcal{R}_2^c(20) = \{(10, 10)\}$. -/
theorem evenColPartitions_twenty_two_eq : evenColPartitions 20 2 = {part10_10} := by
  have hconj10 :
      (mkPartition 20 (List.replicate 10 2) (by decide) (by decide)).conjugate = part10_10 :=
    conj_eq_of_parts (List.replicate 10 2) [10, 10] (by simp) (by decide)
      (by rw [part10_10_def, mkPartition_parts]) (by decide)
  ext ν; nth_rw 1 [← Nat.Partition.conjugate_conjugate ν]
  rw [conjugate_mem_evenColPartitions_iff, mem_evenRowPartitionsUnbounded, Finset.mem_singleton]
  constructor
  · rintro ⟨hev, hrow⟩; set μ := ν.conjugate
    have hall2 : ∀ p ∈ μ.parts, p = 2 := fun p hp ↦ by
      have hpos := μ.parts_pos hp; have hmem := (Multiset.mem_sort (· ≥ ·)).mpr hp
      have hle : p ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
        rw [YoungDiagram.rowLen_ofPartition]
        cases hL : μ.parts.sort (· ≥ ·) with
        | nil => simp [hL] at hmem
        | cons a t =>
          rcases List.mem_cons.mp (hL ▸ hmem) with rfl | ht
          · exact le_rfl
          · exact (List.pairwise_cons.mp (hL ▸ Multiset.pairwise_sort _ _)).1 p ht
      obtain ⟨k, hk⟩ := hev p hp; omega
    have hcard : μ.parts.card = 10 := by
      have hsum := μ.parts_sum
      rw [Multiset.eq_replicate_card.mpr hall2, Multiset.sum_replicate, smul_eq_mul] at hsum
      omega
    have hμeq : μ = mkPartition 20 (List.replicate 10 2) (by decide) (by decide) :=
      Nat.Partition.ext
        (by rw [mkPartition_parts, Multiset.eq_replicate_card.mpr hall2, hcard]; rfl)
    rw [← Nat.Partition.conjugate_conjugate ν]; change μ.conjugate = part10_10; rw [hμeq, hconj10]
  · rintro rfl; refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [← hconj10, Nat.Partition.conjugate_conjugate, mkPartition_parts, Multiset.mem_coe,
        List.mem_replicate] at hp; rcases hp with ⟨_, rfl⟩; exact even_two_mul 1
    · rw [← hconj10, Nat.Partition.conjugate_conjugate,
        rowLen_zero_of_parts (List.replicate 10 2) (by rw [mkPartition_parts]) (by decide)]
      decide

/-! ### 3. Evaluations at `λ = (2, 2, 1)` and unfiltered-sum counterexample -/

/-- The partition $(2, 1^8) \vdash 10$ does not belong to $\mathcal{R}_\infty^c(10)$ because its
conjugate $(9, 1)$ has odd parts. -/
theorem part211111111_notMem_evenColPartitionsUnbounded :
    part211111111 ∉ evenColPartitionsUnbounded 10 := by
  rw [mem_evenColPartitionsUnbounded]
  intro h
  have hconj : part211111111.conjugate.parts = ([9, 1] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part211111111 [2, 1, 1, 1, 1, 1, 1, 1, 1]
      (by rw [part211111111_def, mkPartition_parts]) (by decide)]
    rfl
  exact (by decide : ¬ Even 9) (h 9 (by rw [hconj]; simp))

private theorem evAlt221_of_row {μ : (10 : ℕ).Partition} {a b c d e f val : ℤ}
    (hr : (TauCeti.spechtCharValue μ col2412, TauCeti.spechtCharValue μ col25,
      TauCeti.spechtCharValue μ col42212, TauCeti.spechtCharValue μ col423,
      TauCeti.spechtCharValue μ col4212, TauCeti.spechtCharValue μ col422) = (a, b, c, d, e, f))
    (hv : a - b - 2 * c + 2 * d + e - f = val) : evAltCharRowSum partition221 μ = val := by
  simp only [Prod.mk.injEq] at hr
  rw [evAltCharRowSum_def, ev_partition221]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    mkPartition_parts, Multiset.coe_card, List.length_cons, List.length_nil]
  simp only [← col422_def, ← col4212_def, ← col423_def, ← col42212_def, ← col25_def,
    ← col2412_def, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, ← hv]; ring

private theorem evChar221_of_row {μ : (10 : ℕ).Partition} {a b c d e f val : ℤ}
    (hr : (TauCeti.spechtCharValue μ col2412, TauCeti.spechtCharValue μ col25,
      TauCeti.spechtCharValue μ col42212, TauCeti.spechtCharValue μ col423,
      TauCeti.spechtCharValue μ col4212, TauCeti.spechtCharValue μ col422) = (a, b, c, d, e, f))
    (hv : a + b + 2 * c + 2 * d + e + f = val) : evCharRowSum partition221 μ = val := by
  simp only [Prod.mk.injEq] at hr
  rw [evCharRowSum_def, ev_partition221]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    ← col422_def, ← col4212_def, ← col423_def, ← col42212_def, ← col25_def, ← col2412_def,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, ← hv]; ring

/-- Alternating character row sum for $\mu = (10)$: `evAltCharRowSum partition221 part10 = 0`. -/
theorem evAltCharRowSum_partition221_part10 : evAltCharRowSum partition221 part10 = 0 :=
  evAlt221_of_row spechtCharValue_row_part10 (by norm_num)

/-- Alternating character row sum for $\mu = (8, 2)$:
`evAltCharRowSum partition221 part82 = 0`. -/
theorem evAltCharRowSum_partition221_part82 : evAltCharRowSum partition221 part82 = 0 :=
  evAlt221_of_row spechtCharValue_row_part82 (by norm_num)

/-- Alternating character row sum for $\mu = (6, 4)$:
`evAltCharRowSum partition221 part64 = 0`. -/
theorem evAltCharRowSum_partition221_part64 : evAltCharRowSum partition221 part64 = 0 :=
  evAlt221_of_row spechtCharValue_row_part64 (by norm_num)

/-- Alternating character row sum for $\mu = (4, 4, 2)$:
`evAltCharRowSum partition221 part442 = -16`. -/
theorem evAltCharRowSum_partition221_part442 : evAltCharRowSum partition221 part442 = -16 :=
  evAlt221_of_row spechtCharValue_row_part442 (by norm_num)

/-- Alternating character row sum for $\mu = (6, 2, 2)$:
`evAltCharRowSum partition221 part622 = 0`. -/
theorem evAltCharRowSum_partition221_part622 : evAltCharRowSum partition221 part622 = 0 :=
  evAlt221_of_row spechtCharValue_row_part622 (by norm_num)

/-- Alternating character row sum for $\mu = (4, 2, 2, 2)$:
`evAltCharRowSum partition221 part4222 = -16`. -/
theorem evAltCharRowSum_partition221_part4222 : evAltCharRowSum partition221 part4222 = -16 :=
  evAlt221_of_row spechtCharValue_row_part4222 (by norm_num)

/-- Alternating character row sum for $\mu = (2^5)$:
`evAltCharRowSum partition221 part22222 = -16`. -/
theorem evAltCharRowSum_partition221_part22222 : evAltCharRowSum partition221 part22222 = -16 :=
  evAlt221_of_row spechtCharValue_row_part22222 (by norm_num)

/-- Unsigned character row sum for $\mu = (5, 5)$:
`evCharRowSum partition221 part55 = -16`. -/
theorem evCharRowSum_partition221_part55 : evCharRowSum partition221 part55 = -16 :=
  evChar221_of_row spechtCharValue_row_part55 (by norm_num)

/-- Unsigned character row sum for $\mu = (4, 4, 1, 1)$:
`evCharRowSum partition221 part4411 = -16`. -/
theorem evCharRowSum_partition221_part4411 : evCharRowSum partition221 part4411 = -16 :=
  evChar221_of_row spechtCharValue_row_part4411 (by norm_num)

/-- Unsigned character row sum for $\mu = (3, 3, 2, 2)$:
`evCharRowSum partition221 part3322 = -16`. -/
theorem evCharRowSum_partition221_part3322 : evCharRowSum partition221 part3322 = -16 :=
  evChar221_of_row spechtCharValue_row_part3322 (by norm_num)

/-- Unsigned character row sum for $\mu = (3, 3, 1^4)$:
`evCharRowSum partition221 part331111 = 0`. -/
theorem evCharRowSum_partition221_part331111 : evCharRowSum partition221 part331111 = 0 :=
  evChar221_of_row spechtCharValue_row_part331111 (by norm_num)

/-- Unsigned character row sum for $\mu = (2^4, 1^2)$:
`evCharRowSum partition221 part222211 = 0`. -/
theorem evCharRowSum_partition221_part222211 : evCharRowSum partition221 part222211 = 0 :=
  evChar221_of_row spechtCharValue_row_part222211 (by norm_num)

/-- Unsigned character row sum for $\mu = (2^2, 1^6)$:
`evCharRowSum partition221 part22111111 = 0`. -/
theorem evCharRowSum_partition221_part22111111 : evCharRowSum partition221 part22111111 = 0 :=
  evChar221_of_row spechtCharValue_row_part22111111 (by norm_num)

/-- Unsigned character row sum for $\mu = (2, 1^8)$:
`evCharRowSum partition221 part211111111 = 0`. -/
theorem evCharRowSum_partition221_part211111111 : evCharRowSum partition221 part211111111 = 0 :=
  evChar221_of_row spechtCharValue_row_part211111111 (by norm_num)

/-- Unsigned character row sum for $\mu = (1^{10})$:
`evCharRowSum partition221 part1111111111 = 0`. -/
theorem evCharRowSum_partition221_part1111111111 : evCharRowSum partition221 part1111111111 = 0 :=
  evChar221_of_row spechtCharValue_row_part1111111111 (by norm_num)

private theorem nodup_of_parts_list {m : ℕ} {ps : List m.Partition} {ls : List (List ℕ)}
    (hparts : ps.map Nat.Partition.parts = ls.map (fun xs : List ℕ ↦ (xs : Multiset ℕ)))
    (hsort : ∀ xs ∈ ls, xs.Pairwise (· ≥ ·)) (hnd : ls.Nodup) : ps.Nodup := by
  have h1 : (ls.map (fun xs : List ℕ ↦ (xs : Multiset ℕ))).Nodup := hnd.map_on fun xs hxs ys hys
    heq ↦ by
      rw [← List.mergeSort_eq_self (· ≥ ·) (hsort xs hxs),
        ← List.mergeSort_eq_self (· ≥ ·) (hsort ys hys), ← Multiset.coe_sort,
        ← Multiset.coe_sort, heq]
  exact (hparts ▸ h1).of_map Nat.Partition.parts

private theorem sum_finset_of_nodup {α : Type*} [DecidableEq α] (l : List α) (f : α → ℤ)
    (hnd : l.Nodup) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  rw [List.sum_toFinset _ hnd, ← Multiset.sum_coe, ← Multiset.map_coe]

private theorem nodup_ten_unbounded :
    [part10, part82, part64, part442, part622, part4222, part22222].Nodup :=
  nodup_of_parts_list
    (ls := [[10], [8, 2], [6, 4], [4, 4, 2], [6, 2, 2], [4, 2, 2, 2], [2, 2, 2, 2, 2]])
    (by simp [part10_def, part82_def, part64_def, part442_def, part622_def, part4222_def,
      part22222_def, mkPartition_parts]) (by decide) (by decide)

private theorem nodup_ten_three : [part10, part82, part64, part442, part622].Nodup :=
  nodup_of_parts_list (ls := [[10], [8, 2], [6, 4], [4, 4, 2], [6, 2, 2]])
    (by simp [part10_def, part82_def, part64_def, part442_def, part622_def, mkPartition_parts])
    (by decide) (by decide)

private theorem sum_ten_unbounded (f : (10 : ℕ).Partition → ℤ) :
    ∑ μ ∈ evenRowPartitionsUnbounded 10, f μ =
      ([part10, part82, part64, part442, part622, part4222, part22222].map f).sum := by
  have hs : ({part10, part82, part64, part442, part622, part4222, part22222} :
      Finset (10 : ℕ).Partition) =
      [part10, part82, part64, part442, part622, part4222, part22222].toFinset := by ext x; simp
  rw [evenRowPartitionsUnbounded_ten_eq, hs, sum_finset_of_nodup _ _ nodup_ten_unbounded]

/-- Exact evaluation of `evenRowAltCharSum partition221 N` for all $N \in \mathbb{N}$: $0$ at
$N = 0$, $-16$ at $N = 1$, and $-48$ for all $N \ge 2$. -/
theorem evenRowAltCharSum_partition221_eq (N : ℕ) :
    evenRowAltCharSum partition221 N = if N = 0 then 0 else if N = 1 then -16 else -48 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [↓reduceIte]
    rw [evenRowAltCharSum_zero_eq_evenColCharSum_zero, evenColCharSum_def, Nat.mul_zero,
      evenColPartitions_zero_right (by omega), Finset.sum_empty]
  · rcases eq_or_ne N 1 with rfl | hN1
    · simp only [one_ne_zero, ↓reduceIte]; rw [evenRowAltCharSum_def]
      change (∑ μ ∈ evenRowPartitions 10 3, evAltCharRowSum partition221 μ) = -16
      have hs : ({part10, part82, part64, part442, part622} : Finset (10 : ℕ).Partition) =
          [part10, part82, part64, part442, part622].toFinset := by ext x; simp
      rw [evenRowPartitions_ten_three_eq, hs, sum_finset_of_nodup _ _ nodup_ten_three]
      simp [evAltCharRowSum_partition221_part10, evAltCharRowSum_partition221_part82,
        evAltCharRowSum_partition221_part64, evAltCharRowSum_partition221_part442,
        evAltCharRowSum_partition221_part622]
    · simp only [hN0, hN1, ↓reduceIte]
      rw [evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le (by omega),
        evenRowAltCharSumUnbounded_def]
      change (∑ μ ∈ evenRowPartitionsUnbounded 10, evAltCharRowSum partition221 μ) = -48
      rw [sum_ten_unbounded]
      simp [evAltCharRowSum_partition221_part10, evAltCharRowSum_partition221_part82,
        evAltCharRowSum_partition221_part64, evAltCharRowSum_partition221_part442,
        evAltCharRowSum_partition221_part622, evAltCharRowSum_partition221_part4222,
        evAltCharRowSum_partition221_part22222]

/-- Exact evaluation of `evenColCharSum partition221 N` for all $N \in \mathbb{N}$: $0$ at
$N = 0$, $-16$ at $N = 1$, and $-48$ for all $N \ge 2$. -/
theorem evenColCharSum_partition221_eq (N : ℕ) :
    evenColCharSum partition221 N = if N = 0 then 0 else if N = 1 then -16 else -48 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [↓reduceIte]
    rw [evenColCharSum_def, Nat.mul_zero, evenColPartitions_zero_right (by omega),
      Finset.sum_empty]
  · rcases eq_or_ne N 1 with rfl | hN1
    · simp only [one_ne_zero, ↓reduceIte]; rw [evenColCharSum_def]
      change (∑ μ ∈ evenColPartitions 10 2, evCharRowSum partition221 μ) = -16
      rw [evenColPartitions_ten_two_eq, Finset.sum_singleton, evCharRowSum_partition221_part55]
    · simp only [hN0, hN1, ↓reduceIte]
      rw [evenColCharSum_eq_sum_evenRowPartitionsUnbounded_filter_rowLen_le]
      change (∑ μ ∈ (evenRowPartitionsUnbounded 10).filter
        (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N),
        evAltCharRowSum partition221 μ) = -48
      rw [Finset.sum_filter, sum_ten_unbounded]
      have hr : ∀ (μ : (10 : ℕ).Partition) (L : List ℕ), μ.parts = (L : Multiset ℕ) →
          L.Pairwise (· ≥ ·) → L.getD 0 0 ≤ 4 → (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N :=
        fun _ _ hL hs h4 ↦ by rw [rowLen_zero_of_parts _ hL hs]; omega
      have hr442 := hr part442 [4, 4, 2] (by rw [part442_def, mkPartition_parts])
        (by decide) (by decide)
      have hr4222 := hr part4222 [4, 2, 2, 2] (by rw [part4222_def, mkPartition_parts])
        (by decide) (by decide)
      have hr22222 := hr part22222 [2, 2, 2, 2, 2] (by rw [part22222_def, mkPartition_parts])
        (by decide) (by decide)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        evAltCharRowSum_partition221_part10, evAltCharRowSum_partition221_part82,
        evAltCharRowSum_partition221_part64, evAltCharRowSum_partition221_part622,
        evAltCharRowSum_partition221_part442, evAltCharRowSum_partition221_part4222,
        evAltCharRowSum_partition221_part22222, hr442, hr4222, hr22222, ↓reduceIte, ite_self,
        add_zero, zero_add]
      norm_num

/-- Amdeberhan's conjecture holds for $\lambda = (2, 2, 1)$ at every $N \in \mathbb{N}$. -/
theorem evenRowAltCharSum_partition221_eq_evenColCharSum (N : ℕ) :
    evenRowAltCharSum partition221 N = evenColCharSum partition221 N := by
  rw [evenRowAltCharSum_partition221_eq, evenColCharSum_partition221_eq]

/-- Explicit verification of `evenRowAltCharSum partition221 N = evenColCharSum partition221 N` at
$N = 0, 1, 2, 3, 4, 5$. -/
theorem evenRowAltCharSum_partition221_eq_evenColCharSum_cases :
    evenRowAltCharSum partition221 0 = 0 ∧ evenColCharSum partition221 0 = 0 ∧
    evenRowAltCharSum partition221 1 = -16 ∧ evenColCharSum partition221 1 = -16 ∧
    evenRowAltCharSum partition221 2 = -48 ∧ evenColCharSum partition221 2 = -48 ∧
    evenRowAltCharSum partition221 3 = -48 ∧ evenColCharSum partition221 3 = -48 ∧
    evenRowAltCharSum partition221 4 = -48 ∧ evenColCharSum partition221 4 = -48 ∧
    evenRowAltCharSum partition221 5 = -48 ∧ evenColCharSum partition221 5 = -48 := by
  simp [evenRowAltCharSum_partition221_eq, evenColCharSum_partition221_eq]

/-- Counterexample to the unfiltered $\mathcal{R}_N(2n)$ sum vanishing claim: although
`(10) ∈ evenRowPartitions (2 * 5) 3` satisfies $\mu_1 = 10 > 5 = |\lambda|$, the full sum of
`evAltCharRowSum partition221 μ` over $\mu \in \mathcal{R}_3(10)$ equals $-16 \ne 0$. -/
theorem corollary1_literal_unfiltered_counterexample :
    (5 < (YoungDiagram.ofPartition part10).rowLen 0) ∧
      (∑ μ ∈ evenRowPartitions (2 * 5) 3, evAltCharRowSum partition221 μ = -16) ∧
      (∑ μ ∈ evenRowPartitions (2 * 5) 3, evAltCharRowSum partition221 μ ≠ 0) := by
  have hrow : 5 < (YoungDiagram.ofPartition part10).rowLen 0 := by
    rw [rowLen_zero_of_parts [10] (by rw [part10_def, mkPartition_parts]) (by decide)]; decide
  have hsum : ∑ μ ∈ evenRowPartitions (2 * 5) 3, evAltCharRowSum partition221 μ = -16 := by
    have h1 := evenRowAltCharSum_partition221_eq 1
    rw [evenRowAltCharSum_def] at h1; simpa using h1
  exact ⟨hrow, hsum, by omega⟩

/-! ### 4. Evaluations for `λ = (2^4, 1^2)` and `λ = (2^3, 1^2)` -/

/-- For $\lambda = (2^4, 1^2) \vdash 10$ at $N = 1$, the unsigned row sum at $\mu = (10, 10) \in
\mathcal{R}_2^c(20)$ equals $1216$. -/
theorem evCharRowSum_partition2412_part10_10 : evCharRowSum partition2412 part10_10 = 1216 := by
  rw [evCharRowSum_eq_lookupBeadCoeff (d := 2) partition2412 [2, 2, 2, 2, 1, 1]
    (by rw [partition2412_def, mkPartition_parts]) part10_10 [10, 10]
    (by rw [part10_10_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Disproof of the claimed $N = 1$ character sum $224$ for $\lambda = (2^4, 1^2)$ on the
column-parity side: `evenColCharSum partition2412 1 = 1216 ≠ 224`. -/
theorem evenColCharSum_partition2412_one :
    evenColCharSum partition2412 1 = 1216 ∧ evenColCharSum partition2412 1 ≠ 224 := by
  have hval : evenColCharSum partition2412 1 = 1216 := by
    rw [evenColCharSum_def]
    change (∑ μ ∈ evenColPartitions 20 2, evCharRowSum partition2412 μ) = 1216
    rw [evenColPartitions_twenty_two_eq, Finset.sum_singleton,
      evCharRowSum_partition2412_part10_10]
  exact ⟨hval, by omega⟩

/-- Disproof of the claimed $N = 1$ character sum $224$ for $\lambda = (2^4, 1^2)$ on the
row-parity side: `evenRowAltCharSum partition2412 1 = 1216 ≠ 224`. -/
theorem evenRowAltCharSum_partition2412_one :
    evenRowAltCharSum partition2412 1 = 1216 ∧ evenRowAltCharSum partition2412 1 ≠ 224 := by
  have hval : evenRowAltCharSum partition2412 1 = 1216 := by
    rw [evenRowAltCharSum_eq_lookupBeadFold (n := 10) (d := 3) partition2412 [2, 2, 2, 2, 1, 1]
      (by rw [partition2412_def, mkPartition_parts]) 1 (fun _ _ hQ _ ↦ hQ)]
    decide
  exact ⟨hval, by omega⟩

/-- The true cardinality of $\mathrm{Ev}((2^4, 1^2))$ is $2^6 = 64$, separating it from the
$13$-term list of total multiplicity $34$ and its stray size-$12$ entry $(4, 2^2, 1^4)$. -/
theorem ev_partition2412_card_ne_listed :
    (ev partition2412).card = 64 ∧
      (1 + 2 + 1 + 3 + 6 + 3 + 3 + 6 + 3 + 1 + 2 + 1 + 2 : ℕ) = 34 ∧
      (34 : ℕ) ≠ 64 ∧ (4 + 2 + 2 + 1 + 1 + 1 + 1 : ℕ) ≠ 20 :=
  ⟨card_ev_partition2412, by norm_num, by decide, by decide⟩

private theorem eval_evAlt_genSorted8_le8 (lam : (8 : ℕ).Partition) (lamParts : List ℕ)
    (hlam : lam.parts = (lamParts : Multiset ℕ)) :
    ((genSortedParts 8 8).pmap (fun Q hQ ↦ evAltCharRowSum lam (evenPartOfHalf 8 Q hQ))
        (fun _ h ↦ h)) = (genSortedParts 8 8).map fun Q ↦ if Q.getD 0 0 ≤ 4 then
        lookupBeadCoeff (betaListFromSorted 8 (Q.map (2 * ·))) (foldEvFast 8 lamParts)
      else 0 := by
  have haux : ∀ (L : List (List ℕ)) (hL : ∀ Q ∈ L, Q ∈ genSortedParts 8 8),
      (L.pmap (fun Q hQ ↦ evAltCharRowSum lam (evenPartOfHalf 8 Q hQ)) hL) = L.map fun Q ↦
        if Q.getD 0 0 ≤ 4 then
          lookupBeadCoeff (betaListFromSorted 8 (Q.map (2 * ·))) (foldEvFast 8 lamParts)
        else 0 := by
    intro L; induction L with
    | nil => intro _; simp
    | cons Q rest ih =>
      intro hL; have hQmem := hL Q (List.mem_cons_self ..)
      have hsum := (genSortedParts_spec hQmem).2.1
      have hle_sum := length_le_sum_of_pos fun x hx ↦ (genSortedParts_spec hQmem).1 x hx |>.1
      have hlen : (Q.map (2 * ·)).length ≤ 8 := by rw [List.length_map]; omega
      have hrow := rowLen_zero_evenPartOfHalf Q hQmem
      simp only [List.pmap, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih fun Q' hQ' ↦ hL Q' (List.mem_cons_of_mem _ hQ')⟩
      by_cases hle4 : Q.getD 0 0 ≤ 4 <;> simp only [hle4, ↓reduceIte]
      · exact evAltCharRowSum_eq_lookupBeadCoeff_fast lam lamParts hlam _ (Q.map (2 * ·))
          (evenPartOfHalf_parts 8 Q hQmem) (pairwise_two_mul_of_mem_genSortedParts hQmem) hlen
      · exact evAltCharRowSum_eq_zero_of_lt lam (evenPartOfHalf 8 Q hQmem) (by omega)
  exact haux (genSortedParts 8 8) (fun _ h ↦ h)

private theorem eval_genSorted8_split_rows (lam : (8 : ℕ).Partition) (lamParts : List ℕ)
    (hlam : lam.parts = (lamParts : Multiset ℕ)) (vals : List ℤ)
    (hvals : (lookupBeadCoeffsFold (foldEvFast 8 lamParts)
      (evenPart16Le8Lists.map fun L ↦ (betaListFromSorted 8 L, 0))).map Prod.snd = vals) :
    ((genSortedParts 8 8).pmap (fun Q hQ ↦ evAltCharRowSum lam (evenPartOfHalf 8 Q hQ))
        (fun _ h ↦ h)) = [0, 0, 0, 0, 0, 0, 0] ++ vals := by
  rw [eval_evAlt_genSorted8_le8 lam lamParts hlam]
  set st := foldEvFast 8 lamParts
  have hmap : (evenPart16Le8Lists.map fun L ↦ (betaListFromSorted 8 L, (0 : ℤ))) =
      (evenPart16Le8Lists.map (betaListFromSorted 8)).map fun β ↦ (β, 0) := by simp [List.map_map]
  have h15 : (evenPart16Le8Lists.map fun L ↦ lookupBeadCoeff (betaListFromSorted 8 L) st) =
      vals := by rw [← hvals, hmap, map_snd_lookupBeadCoeffsFold, List.map_map]; rfl
  have hq : ((genSortedParts 8 8).map fun Q ↦
      if Q.getD 0 0 ≤ 4 then some (betaListFromSorted 8 (Q.map (2 * ·))) else none) =
      List.replicate 7 none ++ evenPart16Le8Lists.map (some ∘ betaListFromSorted 8) := by decide
  have hm := congrArg (List.map (Option.elim · 0 (lookupBeadCoeff · st))) hq
  simp only [List.map_map, List.map_append, List.map_replicate, Function.comp_def,
    Option.elim_none, Option.elim_some] at hm
  have hcongr : ((genSortedParts 8 8).map fun Q ↦ if Q.getD 0 0 ≤ 4 then
        lookupBeadCoeff (betaListFromSorted 8 (Q.map (2 * ·))) st else 0) =
      (genSortedParts 8 8).map fun Q ↦ (if Q.getD 0 0 ≤ 4 then
        some (betaListFromSorted 8 (Q.map (2 * ·))) else none).elim 0 (lookupBeadCoeff · st) :=
    List.map_congr_left fun Q _ ↦ by split_ifs <;> rfl
  rw [hcongr, hm, h15]; rfl

private theorem sum_filter_pmap_eq_zip {n : ℕ} (L : List (List ℕ))
    (hL : ∀ Q ∈ L, Q ∈ genSortedParts n n) (pμ : (2 * n).Partition → Prop) [DecidablePred pμ]
    (P : List ℕ → Prop) [DecidablePred P]
    (hP : ∀ Q (hQ : Q ∈ genSortedParts n n), pμ (evenPartOfHalf n Q hQ) ↔ P Q)
    (f : (2 * n).Partition → ℤ) :
    (L.pmap (fun Q hQ ↦
        if pμ (evenPartOfHalf n Q hQ) then f (evenPartOfHalf n Q hQ) else 0) hL).sum =
      ((L.zip (L.pmap (fun Q hQ ↦ f (evenPartOfHalf n Q hQ)) hL)).map
        fun p ↦ if P p.1 then p.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons Q rest ih =>
    simp only [List.pmap, List.zip_cons_cons, List.map_cons, List.sum_cons]
    refine congrArg₂ (· + ·) ?_ (ih fun Q' hQ' ↦ hL Q' (List.mem_cons_of_mem _ hQ'))
    have hiff := hP Q (hL Q (List.mem_cons_self ..))
    by_cases hp : pμ (evenPartOfHalf n Q (hL Q (List.mem_cons_self ..)))
    · simp [hp, hiff.mp hp]
    · have hNP : ¬ P Q := fun h ↦ hp (hiff.mpr h); simp [hp, hNP]

private theorem evenRowAltCharSum_of_pmap {lam : (8 : ℕ).Partition} {N : ℕ} {vals : List ℤ}
    (hrows : ((genSortedParts 8 8).pmap
        (fun Q hQ ↦ evAltCharRowSum lam (evenPartOfHalf 8 Q hQ)) (fun _ h ↦ h)) = vals) :
    evenRowAltCharSum lam N = (((genSortedParts 8 8).zip vals).map fun p ↦
        if p.1.length ≤ 2 * N + 1 then p.2 else 0).sum := by
  have hflt : evenRowPartitions (2 * 8) (2 * N + 1) =
      (evenRowPartitionsUnbounded (2 * 8)).filter fun μ ↦ μ.parts.card ≤ 2 * N + 1 := by
    ext μ; simp [and_comm]
  rw [evenRowAltCharSum_def, hflt, Finset.sum_filter,
    sum_evenRowPartitionsUnbounded_eq_pmap (n := 8) fun μ ↦
      if μ.parts.card ≤ 2 * N + 1 then evAltCharRowSum lam μ else 0, ← hrows]
  exact sum_filter_pmap_eq_zip (genSortedParts 8 8) (fun _ h ↦ h)
    (fun μ ↦ μ.parts.card ≤ 2 * N + 1) (fun Q ↦ Q.length ≤ 2 * N + 1)
    (fun Q hQ ↦ by rw [evenPartOfHalf_parts, Multiset.coe_card, List.length_map])
    (evAltCharRowSum lam)

private theorem evenColCharSum_of_pmap {lam : (8 : ℕ).Partition} {N : ℕ} {vals : List ℤ}
    (hrows : ((genSortedParts 8 8).pmap
        (fun Q hQ ↦ evAltCharRowSum lam (evenPartOfHalf 8 Q hQ)) (fun _ h ↦ h)) = vals) :
    evenColCharSum lam N =
      (((genSortedParts 8 8).zip vals).map fun p ↦ if p.1.getD 0 0 ≤ N then p.2 else 0).sum := by
  rw [evenColCharSum_eq_sum_evenRowPartitionsUnbounded_filter_rowLen_le, Finset.sum_filter,
    sum_evenRowPartitionsUnbounded_eq_pmap (n := 8) fun μ ↦
      if (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N then evAltCharRowSum lam μ else 0,
    ← hrows]
  exact sum_filter_pmap_eq_zip (genSortedParts 8 8) (fun _ h ↦ h)
    (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N) (fun Q ↦ Q.getD 0 0 ≤ N)
    (fun Q hQ ↦ by rw [rowLen_zero_evenPartOfHalf Q hQ]; omega) (evAltCharRowSum lam)

/-- Exact signed character row sums for $\lambda = (2^3, 1^2)$ across all $22$ partitions in
$\mathcal{R}_\infty(16)$ ordered as `genSortedParts 8 8` (zero on the $7$ partitions with
$\mu_1 > 8$, and $[32, 64, 0, 128, 0, 128, 480, 256, 384, 192, 320, 384, 1056, 192, 224]$ on the
$15$ partitions with $\mu_1 \le 8$). -/
theorem evAltCharRowSum_partition2312_rows :
    ((genSortedParts 8 8).pmap
        (fun Q hQ ↦ evAltCharRowSum partition2312 (evenPartOfHalf 8 Q hQ)) (fun _ h ↦ h)) =
      [0, 0, 0, 0, 0, 0, 0, 32, 64, 0, 128, 0, 128, 480, 256, 384, 192,
       320, 384, 1056, 192, 224] :=
  eval_genSorted8_split_rows partition2312 [2, 2, 2, 1, 1]
    (by rw [partition2312_def, mkPartition_parts]) _ (by decide)

/-- Alternating row-parity sums for $\lambda = (2^3, 1^2)$: `evenRowAltCharSum` evaluates to
$224$ ($N = 1$), $2176$ ($N = 2$), $3616$ ($N = 3$), and $3840$ ($N \ge 4$). -/
theorem evenRowAltCharSum_partition2312_vals :
    evenRowAltCharSum partition2312 1 = 224 ∧ evenRowAltCharSum partition2312 2 = 2176 ∧
      evenRowAltCharSum partition2312 3 = 3616 ∧
      (∀ N : ℕ, 4 ≤ N → evenRowAltCharSum partition2312 N = 3840) := by
  refine ⟨?_, ?_, ?_, fun N hN ↦ ?_⟩
  · rw [evenRowAltCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenRowAltCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenRowAltCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le (by omega),
      evenRowAltCharSumUnbounded_def, sum_evenRowPartitionsUnbounded_eq_pmap,
      evAltCharRowSum_partition2312_rows]
    norm_num

/-- Unsigned column-parity sums for $\lambda = (2^3, 1^2)$: `evenColCharSum` evaluates to
$224$ ($N = 1$), $2176$ ($N = 2$), $3616$ ($N = 3$), and $3840$ ($N \ge 4$). -/
theorem evenColCharSum_partition2312_vals :
    evenColCharSum partition2312 1 = 224 ∧ evenColCharSum partition2312 2 = 2176 ∧
      evenColCharSum partition2312 3 = 3616 ∧
      (∀ N : ℕ, 4 ≤ N → evenColCharSum partition2312 N = 3840) := by
  refine ⟨?_, ?_, ?_, fun N hN ↦ ?_⟩
  · rw [evenColCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenColCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenColCharSum_of_pmap evAltCharRowSum_partition2312_rows]; decide
  · rw [evenColCharSum_of_pmap evAltCharRowSum_partition2312_rows]
    set v : List ℤ := [0, 0, 0, 0, 0, 0, 0, 32, 64, 0, 128, 0, 128, 480, 256, 384, 192,
      320, 384, 1056, 192, 224]
    have h4 : ∀ p ∈ (genSortedParts 8 8).zip v, p.1.getD 0 0 ≤ 4 ∨ p.2 = 0 := by decide
    have hsum4 : (((genSortedParts 8 8).zip v).map
        fun p ↦ if p.1.getD 0 0 ≤ 4 then p.2 else 0).sum = 3840 := by decide
    rw [← hsum4]; congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    rcases h4 p hp with hle | hz
    · simp only [hle, le_trans hle hN, ↓reduceIte]
    · simp [hz]

/-! ### 5. Conjecture counterexample (`λ = (5, 3), N = 3`) -/

/-- The partition $\lambda = (5, 3) \vdash 8$. -/
def partition53 : (8 : ℕ).Partition := mkPartition 8 [5, 3] (by decide) (by decide)

/-- Unfolding lemma for `partition53`. -/
theorem partition53_def : partition53 = mkPartition 8 [5, 3] (by decide) (by decide) := by rfl

/-- Exact signed character row sums for $\lambda = (5, 3)$ across all $22$ partitions in
$\mathcal{R}_\infty(16)$ ordered as `genSortedParts 8 8`. -/
theorem evAltCharRowSum_partition53_rows :
    ((genSortedParts 8 8).pmap
        (fun Q hQ ↦ evAltCharRowSum partition53 (evenPartOfHalf 8 Q hQ)) (fun _ h ↦ h)) =
      [0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 4, -4, 4, 0, -4, 0, 4, 4, 0, 0, -4, 4] :=
  eval_genSorted8_split_rows partition53 [5, 3]
    (by rw [partition53_def, mkPartition_parts]) _ (by decide)

/-- At $\lambda = (5, 3)$ and $N = 3$, the left-hand side `evenRowAltCharSum partition53 3`
equals $4$. -/
theorem evenRowAltCharSum_partition53_three_eq : evenRowAltCharSum partition53 3 = 4 := by
  rw [evenRowAltCharSum_of_pmap evAltCharRowSum_partition53_rows]; decide

/-- At $\lambda = (5, 3)$ and $N = 3$, the right-hand side `evenColCharSum partition53 3`
equals $8$. -/
theorem evenColCharSum_partition53_three_eq : evenColCharSum partition53 3 = 8 := by
  rw [evenColCharSum_of_pmap evAltCharRowSum_partition53_rows]; decide

/-- Explicit separation between `evenRowAltCharSum` and `evenColCharSum` at $\lambda = (5, 3)$,
$N = 3$: $4 \ne 8$. -/
theorem evenRowAltCharSum_partition53_three_ne :
    evenRowAltCharSum partition53 3 = 4 ∧ evenColCharSum partition53 3 = 8 ∧
      evenRowAltCharSum partition53 3 ≠ evenColCharSum partition53 3 := by
  rw [evenRowAltCharSum_partition53_three_eq, evenColCharSum_partition53_three_eq]
  exact ⟨rfl, rfl, by decide⟩

/-- Counterexample to the general character-sum equality conjecture: there exist $n$,
$\lambda \vdash n$, and $N$ such that `evenRowAltCharSum lam N ≠ evenColCharSum lam N`. -/
theorem conjecture_characters_counterexample :
    ∃ (n : ℕ) (lam : n.Partition) (N : ℕ), evenRowAltCharSum lam N ≠ evenColCharSum lam N :=
  ⟨8, partition53, 3, evenRowAltCharSum_partition53_three_ne.2.2⟩

end Papers.arxiv_2410_04644
