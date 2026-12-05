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

public import Papers.arxiv_2410_04644.PartitionMultiset
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Computable Alternant Bead-Step Engine and Partial Character Table of $\Sigma_{10}$

This module builds a verified, purely computable alternant bead-step engine over `ℤ` for
evaluating irreducible symmetric group character values $\chi^\mu_\rho$ and Schur coordinates of
signed power-sum products $\prod_i (p_{\lambda_i}^2 - p_{2\lambda_i})$ under standard Lean axioms,
and applies it to prove all $15 \times 6 = 90$ entries of the partial character table of
$\Sigma_{10}$ on $\mathrm{Ev}((2, 2, 1))$ in Karlee J. Westrem, *A New Symmetric Function
Identity With an Application to symmetric group character values* (`arXiv:2410.04644v1`).

Multiplying a homogeneous symmetric polynomial $\sum_\nu c_\nu s_\nu(x_1, \dots, x_d)$ by the
staircase Vandermonde alternant $\Delta_d = \det(x_i^{d - 1 - j})$ converts each Schur polynomial
$s_\nu$ with $\ell(\nu) \le d$ into the $\beta$-number alternant
$a_{\beta_d(\nu)}(x_1, \dots, x_d)$ by the bialternant identity, while annihilating $s_\nu$ for
$\ell(\nu) > d$. Simultaneously, multiplying an alternant $a_\alpha$ by a power sum $p_r$ shifts
one bead position $\alpha_j \mapsto \alpha_j + r$ at a time (`TauCeti.psum_mul_alternant`),
dropping colliding bead configurations and sorting distinct configurations into strictly
decreasing order with swap-parity sign.

## Main declarations

- **Computable alternant bead-step engine**:
  - `Papers.arxiv_2410_04644.betaListFromSorted`, `initBeadState`, `stepPsumBeads`,
    `foldPsumBeads`, `stepEvFactorBeads`, `foldEvBeads`, and `lookupBeadCoeff`: list-based
    strictly decreasing $\beta$-bead state transitions with key merging and zero filtering.
- **Alternant evaluation and Schur-coordinate extraction**:
  - `Papers.arxiv_2410_04644.evalBeadState`: polynomial interpretation in
    `MvPolynomial (Fin d) ℤ` as a linear combination of alternants, with
    `evalBeadState_initBeadState`, `evalBeadState_stepPsumBeads`,
    `evalBeadState_foldPsumBeads`, `evalBeadState_stepEvFactorBeads`, and
    `evalBeadState_foldEvBeads`.
  - `Papers.arxiv_2410_04644.schurCoeff_of_mul_staircase_eq_evalBeadState`: extracts $c_\mu$
    from $(\sum_\nu c_\nu s_\nu) \cdot \Delta_d = \mathrm{evalBeadState}\,d\,\mathrm{st}$ for
    every $\mu$ with $\ell(\mu) \le d$.
  - `Papers.arxiv_2410_04644.spechtCharValue_eq_lookupBeadCoeff` and
    `spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate`: turnkey character evaluations for
    $\chi^\mu_\rho$ via $\beta$-bead folding on $\mu$ or $\mu'$.
  - `Papers.arxiv_2410_04644.schurCoeff_prod_psum_sq_sub_eq_lookupBeadCoeff`: turnkey Schur
    coordinate evaluation for $\prod_k (p_k^2 - p_{2k})$.
- **Partial character table of $\Sigma_{10}$ on $\mathrm{Ev}((2, 2, 1))$**:
  - Column partitions `col2412`, `col25`, `col42212`, `col423`, `col4212`, `col422` and row
    partitions `part10`, `part82`, `part64`, `part442`, `part622`, `part4222`, `part22222`,
    `part55`, `part4411`, `part3322`, `part331111`, `part222211`, `part22111111`,
    `part211111111`, `part1111111111`, with row evaluation theorems
    `spechtCharValue_row_part10` through `spechtCharValue_row_part1111111111`.

## Source correspondence

- Section 1 (`main.tex`, lines 90–92): irreducible symmetric group
  characters $\chi^\mu_\lambda$ computed via symmetric polynomials:
  `spechtCharValue_eq_lookupBeadCoeff`, `spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate`.
- Section 3, Example 3.2, Table 3.1 (`\label{table:1}`, `main.tex`,
  lines 230–255): all $15$ rows ($90$ character entries) of the partial character table of
  $\Sigma_{10}$ restricted to columns in $\mathrm{Ev}((2, 2, 1))$:
  `spechtCharValue_row_part10`, `spechtCharValue_row_part82`, `spechtCharValue_row_part64`,
  `spechtCharValue_row_part442`, `spechtCharValue_row_part622`, `spechtCharValue_row_part4222`,
  `spechtCharValue_row_part22222`, `spechtCharValue_row_part55`, `spechtCharValue_row_part4411`,
  `spechtCharValue_row_part3322`, `spechtCharValue_row_part331111`,
  `spechtCharValue_row_part222211`, `spechtCharValue_row_part22111111`,
  `spechtCharValue_row_part211111111`, `spechtCharValue_row_part1111111111`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04644

open scoped BigOperators

/-! ### 1. Computable alternant bead-step engine -/

/-- Insert a bead `x` into a strictly decreasing list of natural numbers, returning `none` if `x`
collides with an existing bead and `some (ys, sgn)` with swap-parity sign `sgn = ±1` otherwise. -/
@[expose] def insertDescSigned (x : ℕ) : List ℕ → Option (List ℕ × ℤ)
  | [] => some ([x], 1)
  | y :: ys =>
    if y < x then some (x :: y :: ys, 1)
    else if x = y then none
    else
      match insertDescSigned x ys with
      | none => none
      | some (zs, s) => some (y :: zs, -s)

/-- Sort a list of natural numbers into strictly decreasing order `(· > ·)` while tracking the
permutation sign `±1`, returning `none` whenever the list contains a duplicate entry. -/
@[expose] def sortDescSigned : List ℕ → Option (List ℕ × ℤ)
  | [] => some ([], 1)
  | x :: xs =>
    match sortDescSigned xs with
    | none => none
    | some (ys, s₁) =>
      match insertDescSigned x ys with
      | none => none
      | some (zs, s₂) => some (zs, s₁ * s₂)

/-- Insert a nonzero weighted bead configuration `(α, c)` into an association list, merging equal
keys and dropping the entry if the combined coefficient vanishes. -/
@[expose] def insertBeadTerm (α : List ℕ) (c : ℤ) :
    List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => [(α, c)]
  | (β, c') :: rest =>
    if α = β then
      if c + c' = 0 then rest else (β, c + c') :: rest
    else
      (β, c') :: insertBeadTerm α c rest

/-- Add `(α, c)` to a bead state list, ignoring zero coefficients and coalescing matching keys. -/
@[expose] def addBeadTerm (α : List ℕ) (c : ℤ) (st : List (List ℕ × ℤ)) :
    List (List ℕ × ℤ) :=
  if c = 0 then st else insertBeadTerm α c st

/-- Merge equal bead lists and remove zero-coefficient entries across a bead state list. -/
@[expose] def mergeBeadState (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  st.foldr (fun p acc ↦ addBeadTerm p.1 p.2 acc) []

/-- The strictly decreasing list of $d$ $\beta$-numbers $\mu_j + (d - 1 - j)$ ($0 \le j < d$)
computed from a weakly decreasing part list `muParts`. -/
@[expose] def betaListFromSorted (d : ℕ) (muParts : List ℕ) : List ℕ :=
  (List.range d).map fun j ↦ muParts.getD j 0 + (d - 1 - j)

/-- Unfolding lemma for `betaListFromSorted`. -/
theorem betaListFromSorted_def (d : ℕ) (muParts : List ℕ) :
    betaListFromSorted d muParts =
      (List.range d).map fun j ↦ muParts.getD j 0 + (d - 1 - j) :=
  rfl

/-- Initial staircase bead state $[([d - 1, d - 2, \dots, 0], 1)]$ representing the Vandermonde
alternant $\Delta_d$. -/
@[expose] def initBeadState (d : ℕ) : List (List ℕ × ℤ) :=
  [((List.range d).map fun j ↦ d - 1 - j, 1)]

/-- Unfolding lemma for `initBeadState`. -/
theorem initBeadState_def (d : ℕ) :
    initBeadState d = [((List.range d).map fun j ↦ d - 1 - j, 1)] :=
  rfl

/-- Apply multiplication by the power sum $p_r(x_1, \dots, x_d)$ to a bead state: for each
`(α, c)` with `c ≠ 0` and each bead index `j < d`, shift position `j` by `+ r`, discard duplicate
configurations, sort into strictly decreasing order with swap sign, and merge equal keys. -/
@[expose] def stepPsumBeads (d r : ℕ) (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  mergeBeadState <|
    st.flatMap fun p ↦
      if p.2 = (0 : ℤ) then []
      else
        (List.range d).filterMap fun j ↦
          match sortDescSigned
              ((List.range d).map fun i ↦ if i = j then p.1.getD i 0 + r else p.1.getD i 0) with
          | none => none
          | some (β, sgn) => some (β, p.2 * sgn)

/-- Unfolding lemma for `stepPsumBeads`. -/
theorem stepPsumBeads_def (d r : ℕ) (st : List (List ℕ × ℤ)) :
    stepPsumBeads d r st =
      mergeBeadState
        (st.flatMap fun p ↦
          if p.2 = (0 : ℤ) then []
          else
            (List.range d).filterMap fun j ↦
              match sortDescSigned
                  ((List.range d).map fun i ↦
                    if i = j then p.1.getD i 0 + r else p.1.getD i 0) with
              | none => none
              | some (β, sgn) => some (β, p.2 * sgn)) :=
  rfl

/-- Iteratively multiply the initial staircase bead state $\Delta_d$ by $p_r$ for each part
$r \in \mathrm{parts}$. -/
@[expose] def foldPsumBeads (d : ℕ) (parts : List ℕ) : List (List ℕ × ℤ) :=
  parts.foldl (fun acc r ↦ stepPsumBeads d r acc) (initBeadState d)

/-- Unfolding lemma for `foldPsumBeads`. -/
theorem foldPsumBeads_def (d : ℕ) (parts : List ℕ) :
    foldPsumBeads d parts =
      parts.foldl (fun acc r ↦ stepPsumBeads d r acc) (initBeadState d) :=
  rfl

/-- Apply multiplication by $(p_k^2 - p_{2k})(x_1, \dots, x_d)$ to a bead state, merging matching
keys and removing zero coefficients. -/
@[expose] def stepEvFactorBeads (d k : ℕ) (st : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  mergeBeadState <|
    stepPsumBeads d k (stepPsumBeads d k st) ++
      (stepPsumBeads d (2 * k) st).map fun p ↦ (p.1, -p.2)

/-- Unfolding lemma for `stepEvFactorBeads`. -/
theorem stepEvFactorBeads_def (d k : ℕ) (st : List (List ℕ × ℤ)) :
    stepEvFactorBeads d k st =
      mergeBeadState
        (stepPsumBeads d k (stepPsumBeads d k st) ++
          (stepPsumBeads d (2 * k) st).map fun p ↦ (p.1, -p.2)) :=
  rfl

/-- Iteratively multiply the initial staircase bead state $\Delta_d$ by $p_k^2 - p_{2k}$ for each
part $k \in \mathrm{lamParts}$. -/
@[expose] def foldEvBeads (d : ℕ) (lamParts : List ℕ) : List (List ℕ × ℤ) :=
  lamParts.foldl (fun acc k ↦ stepEvFactorBeads d k acc) (initBeadState d)

/-- Unfolding lemma for `foldEvBeads`. -/
theorem foldEvBeads_def (d : ℕ) (lamParts : List ℕ) :
    foldEvBeads d lamParts =
      lamParts.foldl (fun acc k ↦ stepEvFactorBeads d k acc) (initBeadState d) :=
  rfl

/-- Extract the total integer coefficient of a target $\beta$-number list `β` in a bead state. -/
@[expose] def lookupBeadCoeff (β : List ℕ) (st : List (List ℕ × ℤ)) : ℤ :=
  ((st.filter fun p ↦ decide (p.1 = β)).map Prod.snd).sum

/-- Unfolding lemma for `lookupBeadCoeff`. -/
theorem lookupBeadCoeff_def (β : List ℕ) (st : List (List ℕ × ℤ)) :
    lookupBeadCoeff β st = ((st.filter fun p ↦ decide (p.1 = β)).map Prod.snd).sum :=
  rfl

/-! ### 2. Polynomial interpretation, bead-state invariants, and step soundness -/

/-- Interpret a bead state `st` in $d$ variables as the linear combination
$\sum_{(\alpha, c) \in \mathrm{st}} c \cdot a_\alpha(x_1, \dots, x_d)$ in
`MvPolynomial (Fin d) ℤ`. -/
noncomputable def evalBeadState (d : ℕ) (st : List (List ℕ × ℤ)) : MvPolynomial (Fin d) ℤ :=
  (st.map fun p ↦ p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0)).sum

/-- Unfolding lemma for `evalBeadState`. -/
theorem evalBeadState_def (d : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d st =
      (st.map fun p ↦
        p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0)).sum := by
  rfl

private theorem evalBeadState_nil (d : ℕ) : evalBeadState d [] = 0 :=
  rfl

private theorem evalBeadState_cons (d : ℕ) (p : List ℕ × ℤ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (p :: st) =
      p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0) +
        evalBeadState d st :=
  rfl

private theorem evalBeadState_append (d : ℕ) (st₁ st₂ : List (List ℕ × ℤ)) :
    evalBeadState d (st₁ ++ st₂) = evalBeadState d st₁ + evalBeadState d st₂ := by
  simp [evalBeadState]

/-- Evaluating `initBeadState d` yields the staircase Vandermonde alternant $\Delta_d$. -/
theorem evalBeadState_initBeadState (d : ℕ) :
    evalBeadState d (initBeadState d) =
      TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) := by
  rw [initBeadState_def, evalBeadState_cons, evalBeadState_nil, add_zero, one_smul]
  congr 1
  funext j
  have hj : j.1 < ((List.range d).map fun k ↦ d - 1 - k).length := by simp [j.2]
  rw [List.getD_eq_getElem _ _ hj]
  simp

private theorem insertDescSigned_spec {x : ℕ} {ys zs : List ℕ} {s : ℤ}
    (hys : ys.Pairwise (· > ·)) (h : insertDescSigned x ys = some (zs, s)) :
    zs.length = ys.length + 1 ∧ zs.Pairwise (· > ·) ∧ (∀ a ∈ zs, a = x ∨ a ∈ ys) := by
  induction ys generalizing zs s with
  | nil =>
    simp only [insertDescSigned, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons y ys ih =>
    simp only [insertDescSigned] at h
    split_ifs at h with hyx hxy
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, List.pairwise_cons.mpr ⟨?_, hys⟩, fun a ha ↦ by simpa using ha⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hyx
      · exact lt_trans ((List.pairwise_cons.mp hys).1 a ha') hyx
    · cases hrec : insertDescSigned x ys with
      | none => simp [hrec] at h
      | some p =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hxy' : x < y := by omega
        obtain ⟨hlen, hpw, hmem⟩ := ih (List.pairwise_cons.mp hys).2 hrec
        refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
        · intro a ha
          rcases hmem a ha with rfl | ha'
          · exact hxy'
          · exact (List.pairwise_cons.mp hys).1 a ha'
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases hmem a ha' with rfl | ha''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem y ha'')

private theorem sortDescSigned_spec {xs zs : List ℕ} {s : ℤ}
    (h : sortDescSigned xs = some (zs, s)) :
    zs.length = xs.length ∧ zs.Pairwise (· > ·) := by
  induction xs generalizing zs s with
  | nil =>
    simp only [sortDescSigned, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons x xs ih =>
    simp only [sortDescSigned] at h
    cases h1 : sortDescSigned xs with
    | none => simp [h1] at h
    | some p =>
      simp only [h1] at h
      cases h2 : insertDescSigned x p.1 with
      | none => simp [h2] at h
      | some q =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlen1, hpw1⟩ := ih h1
        obtain ⟨hlen2, hpw2, -⟩ := insertDescSigned_spec hpw1 h2
        exact ⟨by simp [hlen2, hlen1], hpw2⟩

private theorem getD_middle_eq {pre suf : List ℕ} {a : ℕ} :
    (pre ++ a :: suf).getD pre.length 0 = a := by
  have hlt : pre.length < (pre ++ a :: suf).length := by simp
  rw [List.getD_eq_getElem _ _ hlt,
    List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem getD_middle_succ_eq {pre suf : List ℕ} {a b : ℕ} :
    (pre ++ a :: b :: suf).getD (pre.length + 1) 0 = b := by
  have hlt : pre.length + 1 < (pre ++ a :: b :: suf).length := by simp
  rw [List.getD_eq_getElem _ _ hlt,
    List.getElem_append_right (Nat.le_add_right _ 1)]
  simp

private theorem alternant_adj_swap {d : ℕ} (pre : List ℕ) (a b : ℕ) (suf : List ℕ)
    (hlen : (pre ++ a :: b :: suf).length = d) :
    TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ a :: b :: suf).getD j.1 0) =
      -TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ b :: a :: suf).getD j.1 0) := by
  have hk0 : pre.length < d := by simp at hlen; omega
  have hk1 : pre.length + 1 < d := by simp at hlen; omega
  let i₀ : Fin d := ⟨pre.length, hk0⟩
  let i₁ : Fin d := ⟨pre.length + 1, hk1⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [i₀, i₁] at this
    omega
  have hcomp :
      (fun j : Fin d ↦ (pre ++ a :: b :: suf).getD j.1 0) =
        (fun j : Fin d ↦ (pre ++ b :: a :: suf).getD j.1 0) ∘ Equiv.swap i₀ i₁ := by
    funext j
    simp only [Function.comp_apply]
    by_cases hj0 : j = i₀
    · subst hj0
      rw [Equiv.swap_apply_left]
      dsimp [i₀, i₁]
      rw [getD_middle_eq, getD_middle_succ_eq]
    · by_cases hj1 : j = i₁
      · subst hj1
        rw [Equiv.swap_apply_right]
        dsimp [i₀, i₁]
        rw [getD_middle_succ_eq, getD_middle_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        have hj0' : j.1 ≠ pre.length := fun hv ↦ hj0 (Fin.ext hv)
        have hj1' : j.1 ≠ pre.length + 1 := fun hv ↦ hj1 (Fin.ext hv)
        have hlen' : (pre ++ b :: a :: suf).length = d := by simp at hlen ⊢; omega
        rw [List.getD_eq_getElem _ _ (hlen.symm ▸ j.2),
          List.getD_eq_getElem _ _ (hlen'.symm ▸ j.2)]
        rcases lt_or_ge j.1 pre.length with hlt | hge
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · rw [List.getElem_append_right hge, List.getElem_append_right hge]
          have hge2 : 2 ≤ j.1 - pre.length := by omega
          obtain ⟨t, ht⟩ : ∃ t, j.1 - pre.length = t + 2 := ⟨j.1 - pre.length - 2, by omega⟩
          simp [ht]
  rw [hcomp, TauCeti.alternant_comp_perm, Equiv.Perm.sign_swap hne]
  simp

private theorem alternant_adj_dup {d : ℕ} (pre : List ℕ) (a : ℕ) (suf : List ℕ)
    (hlen : (pre ++ a :: a :: suf).length = d) :
    TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ a :: a :: suf).getD j.1 0) = 0 := by
  apply TauCeti.alternant_eq_zero_of_not_injective
  intro hinj
  have hk0 : pre.length < d := by simp at hlen; omega
  have hk1 : pre.length + 1 < d := by simp at hlen; omega
  let i₀ : Fin d := ⟨pre.length, hk0⟩
  let i₁ : Fin d := ⟨pre.length + 1, hk1⟩
  have heval :
      (pre ++ a :: a :: suf).getD i₀.1 0 = (pre ++ a :: a :: suf).getD i₁.1 0 := by
    dsimp [i₀, i₁]
    rw [getD_middle_eq, getD_middle_succ_eq]
  have hi := congrArg Fin.val (hinj heval)
  dsimp [i₀, i₁] at hi
  omega

private theorem alternant_insertDescSigned {d : ℕ} (pre : List ℕ) (x : ℕ) (ys : List ℕ)
    (hys : ys.Pairwise (· > ·)) (hlen : (pre ++ x :: ys).length = d) :
    TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ x :: ys).getD j.1 0) =
      match insertDescSigned x ys with
      | none => 0
      | some (zs, s) =>
        s • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ zs).getD j.1 0) := by
  induction ys generalizing pre with
  | nil =>
    simp [insertDescSigned]
  | cons y ys ih =>
    simp only [insertDescSigned]
    split_ifs with hyx hxy
    · simp
    · subst hxy
      exact alternant_adj_dup pre x ys hlen
    · rw [alternant_adj_swap pre x y ys hlen]
      have hlen' : ((pre ++ [y]) ++ x :: ys).length = d := by
        simp at hlen ⊢; omega
      have hsub : pre ++ y :: x :: ys = (pre ++ [y]) ++ x :: ys := by simp
      rw [hsub, ih (pre ++ [y]) (List.pairwise_cons.mp hys).2 hlen']
      cases insertDescSigned x ys with
      | none => simp
      | some p => simp [neg_smul]

private theorem alternant_sortDescSigned_aux {d : ℕ} (pre xs : List ℕ)
    (hlen : (pre ++ xs).length = d) :
    TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ xs).getD j.1 0) =
      match sortDescSigned xs with
      | none => 0
      | some (zs, s) =>
        s • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ (pre ++ zs).getD j.1 0) := by
  induction xs generalizing pre with
  | nil =>
    simp [sortDescSigned]
  | cons x xs ih =>
    simp only [sortDescSigned]
    have hsub : pre ++ x :: xs = (pre ++ [x]) ++ xs := by simp
    have hlen' : ((pre ++ [x]) ++ xs).length = d := hsub ▸ hlen
    rw [hsub, ih (pre ++ [x]) hlen']
    cases h1 : sortDescSigned xs with
    | none => simp
    | some p =>
      rcases p with ⟨ys, s₁⟩
      dsimp only
      obtain ⟨hlenp, hpwp⟩ := sortDescSigned_spec h1
      have hsub2 : (pre ++ [x]) ++ ys = pre ++ x :: ys := by simp
      have hlen2 : (pre ++ x :: ys).length = d := by
        simp [hlenp] at hlen ⊢; omega
      rw [hsub2, alternant_insertDescSigned pre x ys hpwp hlen2]
      cases insertDescSigned x ys with
      | none => simp
      | some q => simp [mul_smul]

private theorem alternant_sortDescSigned {d : ℕ} (xs : List ℕ) (hlen : xs.length = d) :
    TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ xs.getD j.1 0) =
      match sortDescSigned xs with
      | none => 0
      | some (zs, s) =>
        s • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ zs.getD j.1 0) := by
  simpa using alternant_sortDescSigned_aux [] xs (by simpa using hlen)

private theorem evalBeadState_insertBeadTerm (d : ℕ) (α : List ℕ) (c : ℤ)
    (st : List (List ℕ × ℤ)) :
    evalBeadState d (insertBeadTerm α c st) =
      c • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ α.getD j.1 0) +
        evalBeadState d st := by
  induction st with
  | nil => simp [insertBeadTerm, evalBeadState]
  | cons p rest ih =>
    rcases p with ⟨β, c'⟩
    simp only [insertBeadTerm]
    split_ifs with hαβ hsum
    · subst hαβ
      rw [evalBeadState_cons, ← add_assoc, ← add_smul, hsum, zero_smul, zero_add]
    · subst hαβ
      rw [evalBeadState_cons, evalBeadState_cons, add_smul, add_assoc]
    · rw [evalBeadState_cons, evalBeadState_cons, ih, add_left_comm]

private theorem evalBeadState_addBeadTerm (d : ℕ) (α : List ℕ) (c : ℤ)
    (st : List (List ℕ × ℤ)) :
    evalBeadState d (addBeadTerm α c st) =
      c • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ α.getD j.1 0) +
        evalBeadState d st := by
  rw [addBeadTerm]
  split_ifs with hc
  · simp [hc]
  · exact evalBeadState_insertBeadTerm d α c st

private theorem evalBeadState_mergeBeadState (d : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (mergeBeadState st) = evalBeadState d st := by
  induction st with
  | nil => rfl
  | cons p rest ih =>
    simp only [mergeBeadState, List.foldr_cons]
    rw [evalBeadState_addBeadTerm, evalBeadState_cons]
    congr 1

private theorem mem_insertBeadTerm {P : List ℕ → Prop} {α : List ℕ} {c : ℤ}
    {st : List (List ℕ × ℤ)} (hα : P α) (hst : ∀ p ∈ st, P p.1) :
    ∀ p ∈ insertBeadTerm α c st, P p.1 := by
  induction st with
  | nil =>
    intro p hp
    simp only [insertBeadTerm, List.mem_singleton] at hp
    subst hp
    exact hα
  | cons q rest ih =>
    rcases q with ⟨β, c'⟩
    intro p hp
    simp only [insertBeadTerm] at hp
    split_ifs at hp with hαβ hsum
    · exact hst p (List.mem_cons_of_mem _ hp)
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hst (β, c') (List.mem_cons_self ..)
      · exact hst p (List.mem_cons_of_mem _ hp')
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hst (β, c') (List.mem_cons_self ..)
      · exact ih (fun r hr ↦ hst r (List.mem_cons_of_mem _ hr)) p hp'

private theorem mem_addBeadTerm {P : List ℕ → Prop} {α : List ℕ} {c : ℤ}
    {st : List (List ℕ × ℤ)} (hα : P α) (hst : ∀ p ∈ st, P p.1) :
    ∀ p ∈ addBeadTerm α c st, P p.1 := by
  rw [addBeadTerm]
  split_ifs
  · exact hst
  · exact mem_insertBeadTerm hα hst

private theorem mem_mergeBeadState {P : List ℕ → Prop} {st : List (List ℕ × ℤ)}
    (hst : ∀ p ∈ st, P p.1) :
    ∀ p ∈ mergeBeadState st, P p.1 := by
  induction st with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    simp only [mergeBeadState, List.foldr_cons]
    exact mem_addBeadTerm (hst p (List.mem_cons_self ..))
      (ih fun q hq ↦ hst q (List.mem_cons_of_mem _ hq))

private theorem evalBeadState_flatMap (d : ℕ) {ι : Type*} (L : List ι)
    (f : ι → List (List ℕ × ℤ)) :
    evalBeadState d (L.flatMap f) = (L.map fun x ↦ evalBeadState d (f x)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, evalBeadState_append, List.map_cons, List.sum_cons, ih]

private theorem evalBeadState_filterMap (d : ℕ) {ι : Type*} (L : List ι)
    (f : ι → Option (List ℕ × ℤ)) :
    evalBeadState d (L.filterMap f) =
      (L.map fun x ↦
        match f x with
        | none => 0
        | some p =>
          p.2 • TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases f x with
    | none => simp [ih]
    | some p => rw [evalBeadState_cons, ih]

/-- Soundness of `stepPsumBeads`: stepping by $r$ multiplies the polynomial interpretation by the
power sum $p_r(x_1, \dots, x_d)$. -/
theorem evalBeadState_stepPsumBeads (d r : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (stepPsumBeads d r st) =
      MvPolynomial.psum (Fin d) ℤ r * evalBeadState d st := by
  rw [stepPsumBeads_def, evalBeadState_mergeBeadState, evalBeadState_flatMap]
  induction st with
  | nil => simp [evalBeadState]
  | cons p rest ih =>
    rcases p with ⟨α, c⟩
    rw [List.map_cons, List.sum_cons, evalBeadState_cons, mul_add, ih]
    congr 1
    by_cases hc : c = 0
    · simp [hc, evalBeadState]
    · simp only [hc, ↓reduceIte, evalBeadState_filterMap]
      have hterm :
          ∀ j : ℕ,
            (match
                (match sortDescSigned
                    ((List.range d).map fun i ↦
                      if i = j then α.getD i 0 + r else α.getD i 0) with
                | none => none
                | some (β, sgn) => some (β, c * sgn)) with
            | none => (0 : MvPolynomial (Fin d) ℤ)
            | some q =>
              q.2 • TauCeti.alternant (Fin d) ℤ (fun i : Fin d ↦ q.1.getD i.1 0)) =
            c • TauCeti.alternant (Fin d) ℤ (fun i : Fin d ↦
              if i.1 = j then α.getD i.1 0 + r else α.getD i.1 0) := by
        intro j
        set xs := (List.range d).map fun i ↦ if i = j then α.getD i 0 + r else α.getD i 0
        have hxs_len : xs.length = d := by simp [xs]
        have hxs_get :
            (fun i : Fin d ↦ xs.getD i.1 0) =
              fun i : Fin d ↦ if i.1 = j then α.getD i.1 0 + r else α.getD i.1 0 := by
          funext i
          rw [List.getD_eq_getElem _ _ (hxs_len.symm ▸ i.2)]
          simp [xs]
        rw [← hxs_get, alternant_sortDescSigned xs hxs_len]
        cases sortDescSigned xs with
        | none => simp
        | some q =>
          rcases q with ⟨β, sgn⟩
          simp [mul_smul]
      simp_rw [hterm]
      rw [mul_smul_comm, TauCeti.psum_mul_alternant, Finset.smul_sum, Fin.sum_univ_def]
      have hrange : List.range d = (List.finRange d).map Fin.val :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hrange, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · have hij' : i.1 ≠ j.1 := fun hv ↦ hij (Fin.ext hv)
        simp [Function.update_of_ne hij, hij']

/-- Soundness of `foldPsumBeads`: folding a list of parts multiplies $\Delta_d$ by the product of
the corresponding power sums. -/
theorem evalBeadState_foldPsumBeads (d : ℕ) (parts : List ℕ) :
    evalBeadState d (foldPsumBeads d parts) =
      (parts.map (MvPolynomial.psum (Fin d) ℤ)).prod *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) := by
  have haux :
      ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
        evalBeadState d (L.foldl (fun acc r ↦ stepPsumBeads d r acc) st) =
          (L.map (MvPolynomial.psum (Fin d) ℤ)).prod * evalBeadState d st := by
    intro L
    induction L with
    | nil => simp
    | cons r rs ih =>
      intro st
      rw [List.foldl_cons, ih, evalBeadState_stepPsumBeads, List.map_cons, List.prod_cons]
      ring
  rw [foldPsumBeads_def, haux, evalBeadState_initBeadState]

private theorem evalBeadState_map_neg (d : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (st.map fun p ↦ (p.1, -p.2)) = -evalBeadState d st := by
  induction st with
  | nil => simp [evalBeadState]
  | cons p rest ih =>
    rw [List.map_cons, evalBeadState_cons, evalBeadState_cons, ih, neg_smul, neg_add]

/-- Soundness of `stepEvFactorBeads`: stepping by $k$ multiplies the polynomial interpretation by
$p_k(x_1, \dots, x_d)^2 - p_{2k}(x_1, \dots, x_d)$. -/
theorem evalBeadState_stepEvFactorBeads (d k : ℕ) (st : List (List ℕ × ℤ)) :
    evalBeadState d (stepEvFactorBeads d k st) =
      (MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)) *
        evalBeadState d st := by
  rw [stepEvFactorBeads_def, evalBeadState_mergeBeadState, evalBeadState_append,
    evalBeadState_map_neg, evalBeadState_stepPsumBeads, evalBeadState_stepPsumBeads,
    evalBeadState_stepPsumBeads]
  ring

/-- Soundness of `foldEvBeads`: folding `lamParts` multiplies $\Delta_d$ by
$\prod_{k \in \mathrm{lamParts}} (p_k^2 - p_{2k})$. -/
theorem evalBeadState_foldEvBeads (d : ℕ) (lamParts : List ℕ) :
    evalBeadState d (foldEvBeads d lamParts) =
      (lamParts.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) := by
  have haux :
      ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
        evalBeadState d (L.foldl (fun acc k ↦ stepEvFactorBeads d k acc) st) =
          (L.map fun k ↦
            MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod *
            evalBeadState d st := by
    intro L
    induction L with
    | nil => simp
    | cons k ks ih =>
      intro st
      rw [List.foldl_cons, ih, evalBeadState_stepEvFactorBeads, List.map_cons, List.prod_cons]
      ring
  rw [foldEvBeads_def, haux, evalBeadState_initBeadState]

/-- Every bead list in `initBeadState d` has length $d$ and is strictly decreasing. -/
theorem initBeadState_wf (d : ℕ) :
    ∀ p ∈ initBeadState d, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  intro p hp
  rw [initBeadState_def, List.mem_singleton] at hp
  subst hp
  refine ⟨by simp, ?_⟩
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro a b ha hb hab
  rw [List.mem_range] at ha hb
  omega

/-- Every bead list produced by `stepPsumBeads d r st` has length $d$ and is strictly decreasing. -/
theorem stepPsumBeads_wf (d r : ℕ) (st : List (List ℕ × ℤ)) :
    ∀ p ∈ stepPsumBeads d r st, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  rw [stepPsumBeads_def]
  apply mem_mergeBeadState (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·))
  intro p hp
  rw [List.mem_flatMap] at hp
  obtain ⟨q, -, hp⟩ := hp
  split_ifs at hp
  · cases hp
  · rw [List.mem_filterMap] at hp
    obtain ⟨j, -, hp⟩ := hp
    cases hsort : sortDescSigned
        ((List.range d).map fun i ↦ if i = j then q.1.getD i 0 + r else q.1.getD i 0) with
    | none =>
      rw [hsort] at hp
      cases hp
    | some u =>
      rcases u with ⟨β, sgn⟩
      rw [hsort] at hp
      dsimp only at hp
      simp only [Option.some.injEq] at hp
      subst hp
      obtain ⟨hlen, hpw⟩ := sortDescSigned_spec hsort
      exact ⟨by simpa using hlen, hpw⟩

/-- Every bead list produced by `foldPsumBeads d parts` has length $d$ and is strictly
decreasing. -/
theorem foldPsumBeads_wf (d : ℕ) (parts : List ℕ) :
    ∀ p ∈ foldPsumBeads d parts, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  have haux :
      ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
        (∀ p ∈ st, p.1.length = d ∧ p.1.Pairwise (· > ·)) →
        ∀ p ∈ L.foldl (fun acc r ↦ stepPsumBeads d r acc) st,
          p.1.length = d ∧ p.1.Pairwise (· > ·) := by
    intro L
    induction L with
    | nil => intro st hst; exact hst
    | cons r rs ih => intro st _; exact ih _ (stepPsumBeads_wf d r st)
  exact haux parts (initBeadState d) (initBeadState_wf d)

/-- Every bead list produced by `stepEvFactorBeads d k st` has length $d$ and is strictly
decreasing. -/
theorem stepEvFactorBeads_wf (d k : ℕ) (st : List (List ℕ × ℤ)) :
    ∀ p ∈ stepEvFactorBeads d k st, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  rw [stepEvFactorBeads_def]
  apply mem_mergeBeadState (P := fun α ↦ α.length = d ∧ α.Pairwise (· > ·))
  intro p hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · exact stepPsumBeads_wf d k _ p hp
  · rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact stepPsumBeads_wf d (2 * k) st q hq

/-- Every bead list produced by `foldEvBeads d lamParts` has length $d$ and is strictly
decreasing. -/
theorem foldEvBeads_wf (d : ℕ) (lamParts : List ℕ) :
    ∀ p ∈ foldEvBeads d lamParts, p.1.length = d ∧ p.1.Pairwise (· > ·) := by
  have haux :
      ∀ (L : List ℕ) (st : List (List ℕ × ℤ)),
        (∀ p ∈ st, p.1.length = d ∧ p.1.Pairwise (· > ·)) →
        ∀ p ∈ L.foldl (fun acc k ↦ stepEvFactorBeads d k acc) st,
          p.1.length = d ∧ p.1.Pairwise (· > ·) := by
    intro L
    induction L with
    | nil => intro st hst; exact hst
    | cons k ks ih => intro st _; exact ih _ (stepEvFactorBeads_wf d k st)
  exact haux lamParts (initBeadState d) (initBeadState_wf d)

/-! ### 3. Schur-coefficient extraction and character evaluation theorems -/

private theorem coeff_alternant_of_strictAnti {d : ℕ} {η β : Fin d → ℕ}
    (hη : StrictAnti η) (hβ : StrictAnti β) :
    (TauCeti.alternant (Fin d) ℤ η).coeff (Finsupp.equivFunOnFinite.symm β) =
      if η = β then 1 else 0 := by
  rw [TauCeti.coeff_alternant]
  have hcoe : (⇑(Finsupp.equivFunOnFinite.symm β) : Fin d → ℕ) = β := rfl
  rw [hcoe]
  by_cases hηβ : η = β
  · subst hηβ
    have hflt :
        (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦ η ∘ ⇑τ = η) = {1} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcomp
        exact StrictAnti.perm_eq (f := η) (τ₁ := τ) (τ₂ := 1)
          (hcomp.symm ▸ hη) (by simpa using hη)
      · rintro rfl
        rfl
    simp [hflt]
  · simp only [hηβ, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    have hτ1 : τ = 1 :=
      StrictAnti.perm_eq (f := β) (τ₁ := τ) (τ₂ := 1)
        (hτ.2.symm ▸ hη) (by simpa using hβ)
    subst hτ1
    exact False.elim (hηβ hτ.2.symm)

private theorem strictAnti_getD_of_pairwise {d : ℕ} {α : List ℕ}
    (hlen : α.length = d) (hpw : α.Pairwise (· > ·)) :
    StrictAnti fun j : Fin d ↦ α.getD j.1 0 := by
  intro i j hij
  have hi : i.1 < α.length := hlen.symm ▸ i.2
  have hj : j.1 < α.length := hlen.symm ▸ j.2
  dsimp only
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hpw i.1 j.1 hi hj hij

private theorem coeff_evalBeadState_eq {d : ℕ} (st : List (List ℕ × ℤ))
    (mon : Fin d →₀ ℕ) :
    (evalBeadState d st).coeff mon =
      (st.map fun p ↦
        p.2 * (TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ p.1.getD j.1 0)).coeff mon).sum := by
  induction st with
  | nil => simp [evalBeadState]
  | cons p rest ih =>
    rw [evalBeadState_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_smul, smul_eq_mul, List.map_cons, List.sum_cons, ih]

private theorem sum_ite_eq_lookupBeadCoeff (β : List ℕ) (st : List (List ℕ × ℤ)) :
    (st.map fun p ↦ if p.1 = β then p.2 else 0).sum = lookupBeadCoeff β st := by
  rw [lookupBeadCoeff_def]
  induction st with
  | nil => simp
  | cons p rest ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : p.1 = β <;> simp [hp, ih]

/-- General Schur-coordinate extraction via the staircase alternant $\Delta_d$: whenever
$(\sum_\nu c_\nu s_\nu(x_1, \dots, x_d)) \cdot \Delta_d = \mathrm{evalBeadState}\,d\,\mathrm{st}$
on a well-formed bead state `st`, the coefficient $c_\mu$ of any partition $\mu \vdash m$ of length
$\ell(\mu) \le d$ equals `lookupBeadCoeff (betaListFromSorted d muParts) st`. -/
theorem schurCoeff_of_mul_staircase_eq_evalBeadState {m d : ℕ}
    (c : m.Partition → ℤ) (st : List (List ℕ × ℤ))
    (hst : ∀ p ∈ st, p.1.length = d ∧ p.1.Pairwise (· > ·))
    (heq : (∑ ν : m.Partition, c ν • TauCeti.schurPoly (Fin d) ℤ ν) *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ)) =
      evalBeadState d st)
    (μ : m.Partition) (muParts : List ℕ)
    (hμ : μ.parts = (muParts : Multiset ℕ))
    (hsort : muParts.Pairwise (· ≥ ·))
    (hlen : muParts.length ≤ d) :
    c μ = lookupBeadCoeff (betaListFromSorted d muParts) st := by
  set βμ : Fin d → ℕ := fun j ↦ (YoungDiagram.ofPartition μ).betaNumber d j
  set monμ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm βμ
  have hβμ_anti : StrictAnti βμ := YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition μ) d
  have hμ_col : (YoungDiagram.ofPartition μ).colLen 0 ≤ d := by
    rw [YoungDiagram.colLen_zero_ofPartition, hμ, Multiset.coe_card]
    exact hlen
  have hsort_eq : μ.parts.sort (· ≥ ·) = muParts := by
    rw [hμ, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) hsort
  have hβμ_list : ∀ j : Fin d, (betaListFromSorted d muParts).getD j.1 0 = βμ j := by
    intro j
    have hj : j.1 < (betaListFromSorted d muParts).length := by
      simp [betaListFromSorted_def, j.2]
    rw [List.getD_eq_getElem _ _ hj]
    simp only [betaListFromSorted_def, List.getElem_map, List.getElem_range, βμ,
      YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, hsort_eq]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℤ ↦ p.coeff monμ) heq
  have hlhs :
      ((∑ ν : m.Partition, c ν • TauCeti.schurPoly (Fin d) ℤ ν) *
        TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ))).coeff monμ = c μ := by
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm :
        ∀ ν : m.Partition,
          (c ν • TauCeti.schurPoly (Fin d) ℤ ν *
            TauCeti.alternant (Fin d) ℤ (fun j : Fin d ↦ d - 1 - (j : ℕ))).coeff monμ =
            if ν = μ then c μ else 0 := by
      intro ν
      rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul]
      rcases lt_or_ge d ν.parts.card with hlt | hle
      · have hzero : TauCeti.schurPoly (Fin d) ℤ ν = 0 :=
          TauCeti.schurPoly_eq_zero_of_card_lt ν (by simpa using hlt)
        have hne : ν ≠ μ := by
          intro hνμ
          have hcard : ν.parts.card = muParts.length := by rw [hνμ, hμ, Multiset.coe_card]
          omega
        simp [hzero, hne]
      · have hν_col : (YoungDiagram.ofPartition ν).colLen 0 ≤ d := by
          rwa [YoungDiagram.colLen_zero_ofPartition]
        rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
          TauCeti.diagramSchurPoly_mul_alternant d (YoungDiagram.ofPartition ν) hν_col,
          coeff_alternant_of_strictAnti
            (YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition ν) d) hβμ_anti]
        by_cases hνμ : ν = μ
        · subst hνμ
          simp [βμ]
        · have hβne : (fun j : Fin d ↦ (YoungDiagram.ofPartition ν).betaNumber d j) ≠ βμ := by
            intro hβeq
            apply hνμ
            apply YoungDiagram.ofPartition_injective
            apply YoungDiagram.eq_of_betaNumber_eq hν_col hμ_col
            intro i hi
            exact congrFun hβeq ⟨i, hi⟩
          simp [hνμ, hβne]
    simp_rw [hterm]
    simp
  have hrhs :
      (evalBeadState d st).coeff monμ =
        lookupBeadCoeff (betaListFromSorted d muParts) st := by
    rw [coeff_evalBeadState_eq, ← sum_ite_eq_lookupBeadCoeff]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    obtain ⟨hp_len, hp_pw⟩ := hst p hp
    rw [coeff_alternant_of_strictAnti (strictAnti_getD_of_pairwise hp_len hp_pw) hβμ_anti]
    have hiff :
        ((fun j : Fin d ↦ p.1.getD j.1 0) = βμ) ↔ p.1 = betaListFromSorted d muParts := by
      constructor
      · intro hfun
        refine List.ext_getElem (by simp [hp_len, betaListFromSorted_def]) fun i hi₁ hi₂ ↦ ?_
        have hid : i < d := hp_len ▸ hi₁
        have h1 : p.1[i]'hi₁ = p.1.getD i 0 := (List.getD_eq_getElem p.1 0 hi₁).symm
        have h2 : (betaListFromSorted d muParts)[i]'hi₂ =
            (betaListFromSorted d muParts).getD i 0 :=
          (List.getD_eq_getElem _ 0 hi₂).symm
        rw [h1, h2, congrFun hfun ⟨i, hid⟩, hβμ_list ⟨i, hid⟩]
      · intro hpeq
        funext j
        rw [hpeq]
        exact hβμ_list j
    simp only [hiff]
    split_ifs <;> simp
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Turnkey irreducible character evaluation: for $\mu, \rho \vdash m$ with $\ell(\mu) \le d$, the
Specht character value $\chi^\mu_\rho$ equals the $\beta$-bead coefficient of $\mu$ in
`foldPsumBeads d rhoParts`. -/
theorem spechtCharValue_eq_lookupBeadCoeff {m d : ℕ} (μ ρ : m.Partition)
    (muParts rhoParts : List ℕ) (hμ : μ.parts = (muParts : Multiset ℕ))
    (hsort : muParts.Pairwise (· ≥ ·)) (hlen : muParts.length ≤ d)
    (hρ : ρ.parts = (rhoParts : Multiset ℕ)) :
    TauCeti.spechtCharValue μ ρ =
      lookupBeadCoeff (betaListFromSorted d muParts) (foldPsumBeads d rhoParts) := by
  apply schurCoeff_of_mul_staircase_eq_evalBeadState
    (fun ν ↦ TauCeti.spechtCharValue ν ρ) (foldPsumBeads d rhoParts)
    (foldPsumBeads_wf d rhoParts) _ μ muParts hμ hsort hlen
  rw [← TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin d) (R := ℤ) ρ,
    evalBeadState_foldPsumBeads]
  congr 1
  change (ρ.parts.map (MvPolynomial.psum (Fin d) ℤ)).prod = _
  rw [hρ, Multiset.map_coe, Multiset.prod_coe]

/-- Explicit decreasing part-list formula for the conjugate partition $\mu'$ when $\mu \vdash m$
has sorted parts `L`. -/
theorem conjugate_parts_of_parts_eq {m : ℕ} (μ : m.Partition) (L : List ℕ)
    (hL : μ.parts = (L : Multiset ℕ)) (hsort : L.Pairwise (· ≥ ·)) :
    μ.conjugate.parts =
      (((List.range (L.getD 0 0)).map fun j ↦ (L.filter (j < ·)).length) : Multiset ℕ) := by
  have hsort_eq : μ.parts.sort (· ≥ ·) = L := by
    rw [hL, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) hsort
  rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, YoungDiagram.colLen_transpose,
    YoungDiagram.rowLen_ofPartition, hsort_eq]
  have hrange : (Finset.range (L.getD 0 0)).val = (List.range (L.getD 0 0) : Multiset ℕ) := rfl
  rw [hrange, Multiset.map_coe]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition, hL,
    Multiset.filter_coe, Multiset.coe_card]

/-- Conjugate character evaluation: for $\mu, \rho \vdash m$ whose conjugate $\mu'$ has sorted
parts `conjParts` of length $\ell(\mu') \le d$, $\chi^\mu_\rho = (-1)^{m - \ell(\rho)}
\chi^{\mu'}_\rho$ reduces to `d` bead variables. -/
theorem spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate {m d : ℕ}
    (μ ρ : m.Partition) (conjParts rhoParts : List ℕ)
    (hconj : μ.conjugate.parts = (conjParts : Multiset ℕ))
    (hsort : conjParts.Pairwise (· ≥ ·)) (hlen : conjParts.length ≤ d)
    (hρ : ρ.parts = (rhoParts : Multiset ℕ)) :
    TauCeti.spechtCharValue μ ρ =
      (-1 : ℤ) ^ (m - rhoParts.length) *
        lookupBeadCoeff (betaListFromSorted d conjParts) (foldPsumBeads d rhoParts) := by
  have hcc : μ.conjugate.conjugate = μ := Nat.Partition.conjugate_conjugate μ
  calc
    TauCeti.spechtCharValue μ ρ
      = TauCeti.spechtCharValue μ.conjugate.conjugate ρ := by rw [hcc]
    _ = (-1 : ℤ) ^ (m - ρ.parts.card) * TauCeti.spechtCharValue μ.conjugate ρ :=
        TauCeti.spechtCharValue_conjugate μ.conjugate ρ
    _ = (-1 : ℤ) ^ (m - rhoParts.length) *
          lookupBeadCoeff (betaListFromSorted d conjParts) (foldPsumBeads d rhoParts) := by
        have hcard : ρ.parts.card = rhoParts.length := by rw [hρ, Multiset.coe_card]
        rw [hcard,
          spechtCharValue_eq_lookupBeadCoeff μ.conjugate ρ conjParts rhoParts
            hconj hsort hlen hρ]

/-- Turnkey Schur-coordinate evaluation for $\prod_{k \in \mathrm{lamParts}} (p_k^2 - p_{2k})$:
whenever the product expands in $d$ variables as $\sum_\nu c_\nu s_\nu(x_1, \dots, x_d)$, the
coordinate $c_\mu$ for $\ell(\mu) \le d$ equals
`lookupBeadCoeff (betaListFromSorted d muParts) (foldEvBeads d lamParts)`. -/
theorem schurCoeff_prod_psum_sq_sub_eq_lookupBeadCoeff {m d : ℕ}
    (c : m.Partition → ℤ) (lamParts : List ℕ)
    (hprod : (lamParts.map fun k ↦
        MvPolynomial.psum (Fin d) ℤ k ^ 2 - MvPolynomial.psum (Fin d) ℤ (2 * k)).prod =
      ∑ ν : m.Partition, c ν • TauCeti.schurPoly (Fin d) ℤ ν)
    (μ : m.Partition) (muParts : List ℕ)
    (hμ : μ.parts = (muParts : Multiset ℕ))
    (hsort : muParts.Pairwise (· ≥ ·))
    (hlen : muParts.length ≤ d) :
    c μ = lookupBeadCoeff (betaListFromSorted d muParts) (foldEvBeads d lamParts) := by
  apply schurCoeff_of_mul_staircase_eq_evalBeadState c (foldEvBeads d lamParts)
    (foldEvBeads_wf d lamParts) _ μ muParts hμ hsort hlen
  rw [← hprod, evalBeadState_foldEvBeads]

/-! ### 4. Partial character table of $\Sigma_{10}$ on $\mathrm{Ev}((2, 2, 1))$ -/

/-- Column partition $[2^4 1^2] = (2, 2, 2, 2, 1, 1) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col2412 : (10 : ℕ).Partition := mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `col2412`. -/
theorem col2412_def : col2412 = mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide) := by
  rfl

/-- Column partition $[2^5] = (2, 2, 2, 2, 2) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col25 : (10 : ℕ).Partition := mkPartition 10 [2, 2, 2, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `col25`. -/
theorem col25_def : col25 = mkPartition 10 [2, 2, 2, 2, 2] (by decide) (by decide) := by
  rfl

/-- Column partition $[4^1 2^2 1^2] = (4, 2, 2, 1, 1) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col42212 : (10 : ℕ).Partition := mkPartition 10 [4, 2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `col42212`. -/
theorem col42212_def : col42212 = mkPartition 10 [4, 2, 2, 1, 1] (by decide) (by decide) := by
  rfl

/-- Column partition $[4^1 2^3] = (4, 2, 2, 2) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col423 : (10 : ℕ).Partition := mkPartition 10 [4, 2, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `col423`. -/
theorem col423_def : col423 = mkPartition 10 [4, 2, 2, 2] (by decide) (by decide) := by
  rfl

/-- Column partition $[4^2 1^2] = (4, 4, 1, 1) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col4212 : (10 : ℕ).Partition := mkPartition 10 [4, 4, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `col4212`. -/
theorem col4212_def : col4212 = mkPartition 10 [4, 4, 1, 1] (by decide) (by decide) := by
  rfl

/-- Column partition $[4^2 2^1] = (4, 4, 2) \vdash 10$ of $\mathrm{Ev}((2, 2, 1))$. -/
def col422 : (10 : ℕ).Partition := mkPartition 10 [4, 4, 2] (by decide) (by decide)

/-- Unfolding lemma for `col422`. -/
theorem col422_def : col422 = mkPartition 10 [4, 4, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(10) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part10 : (10 : ℕ).Partition := mkPartition 10 [10] (by decide) (by decide)

/-- Unfolding lemma for `part10`. -/
theorem part10_def : part10 = mkPartition 10 [10] (by decide) (by decide) := by
  rfl

/-- Row partition $(8, 2) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part82 : (10 : ℕ).Partition := mkPartition 10 [8, 2] (by decide) (by decide)

/-- Unfolding lemma for `part82`. -/
theorem part82_def : part82 = mkPartition 10 [8, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(6, 4) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part64 : (10 : ℕ).Partition := mkPartition 10 [6, 4] (by decide) (by decide)

/-- Unfolding lemma for `part64`. -/
theorem part64_def : part64 = mkPartition 10 [6, 4] (by decide) (by decide) := by
  rfl

/-- Row partition $(4, 4, 2) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part442 : (10 : ℕ).Partition := mkPartition 10 [4, 4, 2] (by decide) (by decide)

/-- Unfolding lemma for `part442`. -/
theorem part442_def : part442 = mkPartition 10 [4, 4, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(6, 2, 2) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part622 : (10 : ℕ).Partition := mkPartition 10 [6, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `part622`. -/
theorem part622_def : part622 = mkPartition 10 [6, 2, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(4, 2, 2, 2) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part4222 : (10 : ℕ).Partition := mkPartition 10 [4, 2, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `part4222`. -/
theorem part4222_def : part4222 = mkPartition 10 [4, 2, 2, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(2, 2, 2, 2, 2) \vdash 10$ in $\mathcal{R}_\infty(10)$. -/
def part22222 : (10 : ℕ).Partition := mkPartition 10 [2, 2, 2, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `part22222`. -/
theorem part22222_def : part22222 = mkPartition 10 [2, 2, 2, 2, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(5, 5) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part55 : (10 : ℕ).Partition := mkPartition 10 [5, 5] (by decide) (by decide)

/-- Unfolding lemma for `part55`. -/
theorem part55_def : part55 = mkPartition 10 [5, 5] (by decide) (by decide) := by
  rfl

/-- Row partition $(4, 4, 1, 1) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part4411 : (10 : ℕ).Partition := mkPartition 10 [4, 4, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part4411`. -/
theorem part4411_def : part4411 = mkPartition 10 [4, 4, 1, 1] (by decide) (by decide) := by
  rfl

/-- Row partition $(3, 3, 2, 2) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part3322 : (10 : ℕ).Partition := mkPartition 10 [3, 3, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `part3322`. -/
theorem part3322_def : part3322 = mkPartition 10 [3, 3, 2, 2] (by decide) (by decide) := by
  rfl

/-- Row partition $(3, 3, 1, 1, 1, 1) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part331111 : (10 : ℕ).Partition := mkPartition 10 [3, 3, 1, 1, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part331111`. -/
theorem part331111_def :
    part331111 = mkPartition 10 [3, 3, 1, 1, 1, 1] (by decide) (by decide) := by
  rfl

/-- Row partition $(2, 2, 2, 2, 1, 1) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part222211 : (10 : ℕ).Partition := mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part222211`. -/
theorem part222211_def :
    part222211 = mkPartition 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide) := by
  rfl

/-- Row partition $(2, 2, 1^6) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part22111111 : (10 : ℕ).Partition :=
  mkPartition 10 [2, 2, 1, 1, 1, 1, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part22111111`. -/
theorem part22111111_def :
    part22111111 = mkPartition 10 [2, 2, 1, 1, 1, 1, 1, 1] (by decide) (by decide) := by
  rfl

/-- Row partition $(2, 1^8) \vdash 10$ of $\Sigma_{10}$. -/
def part211111111 : (10 : ℕ).Partition :=
  mkPartition 10 [2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part211111111`. -/
theorem part211111111_def :
    part211111111 = mkPartition 10 [2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) := by
  rfl

/-- Row partition $(1^{10}) \vdash 10$ in $\mathcal{R}_\infty^c(10)$. -/
def part1111111111 : (10 : ℕ).Partition :=
  mkPartition 10 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `part1111111111`. -/
theorem part1111111111_def :
    part1111111111 = mkPartition 10 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) := by
  rfl

private theorem eval_row_short (μ : (10 : ℕ).Partition) (L : List ℕ)
    (hμ : μ.parts = (L : Multiset ℕ)) (hsort : L.Pairwise (· ≥ ·)) (hlen : L.length ≤ 5) :
    (TauCeti.spechtCharValue μ col2412,
     TauCeti.spechtCharValue μ col25,
     TauCeti.spechtCharValue μ col42212,
     TauCeti.spechtCharValue μ col423,
     TauCeti.spechtCharValue μ col4212,
     TauCeti.spechtCharValue μ col422) =
      (lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [2, 2, 2, 2, 1, 1]),
       lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [2, 2, 2, 2, 2]),
       lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [4, 2, 2, 1, 1]),
       lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [4, 2, 2, 2]),
       lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [4, 4, 1, 1]),
       lookupBeadCoeff (betaListFromSorted 5 L) (foldPsumBeads 5 [4, 4, 2])) := by
  rw [spechtCharValue_eq_lookupBeadCoeff μ col2412 L [2, 2, 2, 2, 1, 1] hμ hsort hlen
      (by rw [col2412_def, mkPartition_parts]),
    spechtCharValue_eq_lookupBeadCoeff μ col25 L [2, 2, 2, 2, 2] hμ hsort hlen
      (by rw [col25_def, mkPartition_parts]),
    spechtCharValue_eq_lookupBeadCoeff μ col42212 L [4, 2, 2, 1, 1] hμ hsort hlen
      (by rw [col42212_def, mkPartition_parts]),
    spechtCharValue_eq_lookupBeadCoeff μ col423 L [4, 2, 2, 2] hμ hsort hlen
      (by rw [col423_def, mkPartition_parts]),
    spechtCharValue_eq_lookupBeadCoeff μ col4212 L [4, 4, 1, 1] hμ hsort hlen
      (by rw [col4212_def, mkPartition_parts]),
    spechtCharValue_eq_lookupBeadCoeff μ col422 L [4, 4, 2] hμ hsort hlen
      (by rw [col422_def, mkPartition_parts])]

private theorem eval_row_conj (μ : (10 : ℕ).Partition) (C : List ℕ)
    (hconj : μ.conjugate.parts = (C : Multiset ℕ))
    (hsort : C.Pairwise (· ≥ ·)) (hlen : C.length ≤ 5) :
    (TauCeti.spechtCharValue μ col2412,
     TauCeti.spechtCharValue μ col25,
     TauCeti.spechtCharValue μ col42212,
     TauCeti.spechtCharValue μ col423,
     TauCeti.spechtCharValue μ col4212,
     TauCeti.spechtCharValue μ col422) =
      (lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [2, 2, 2, 2, 1, 1]),
       -lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [2, 2, 2, 2, 2]),
       -lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [4, 2, 2, 1, 1]),
       lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [4, 2, 2, 2]),
       lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [4, 4, 1, 1]),
       -lookupBeadCoeff (betaListFromSorted 5 C) (foldPsumBeads 5 [4, 4, 2])) := by
  rw [spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col2412 C
      [2, 2, 2, 2, 1, 1] hconj hsort hlen (by rw [col2412_def, mkPartition_parts]),
    spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col25 C
      [2, 2, 2, 2, 2] hconj hsort hlen (by rw [col25_def, mkPartition_parts]),
    spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col42212 C
      [4, 2, 2, 1, 1] hconj hsort hlen (by rw [col42212_def, mkPartition_parts]),
    spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col423 C
      [4, 2, 2, 2] hconj hsort hlen (by rw [col423_def, mkPartition_parts]),
    spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col4212 C
      [4, 4, 1, 1] hconj hsort hlen (by rw [col4212_def, mkPartition_parts]),
    spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate μ col422 C
      [4, 4, 2] hconj hsort hlen (by rw [col422_def, mkPartition_parts])]
  simp

/-- Irreducible character values of $S^{(10)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part10 :
    (TauCeti.spechtCharValue part10 col2412,
     TauCeti.spechtCharValue part10 col25,
     TauCeti.spechtCharValue part10 col42212,
     TauCeti.spechtCharValue part10 col423,
     TauCeti.spechtCharValue part10 col4212,
     TauCeti.spechtCharValue part10 col422) = (1, 1, 1, 1, 1, 1) := by
  rw [eval_row_short part10 [10] (by rw [part10_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(8, 2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part82 :
    (TauCeti.spechtCharValue part82 col2412,
     TauCeti.spechtCharValue part82 col25,
     TauCeti.spechtCharValue part82 col42212,
     TauCeti.spechtCharValue part82 col423,
     TauCeti.spechtCharValue part82 col4212,
     TauCeti.spechtCharValue part82 col422) = (3, 5, 1, 3, -1, 1) := by
  rw [eval_row_short part82 [8, 2]
    (by rw [part82_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(6, 4)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part64 :
    (TauCeti.spechtCharValue part64 col2412,
     TauCeti.spechtCharValue part64 col25,
     TauCeti.spechtCharValue part64 col42212,
     TauCeti.spechtCharValue part64 col423,
     TauCeti.spechtCharValue part64 col4212,
     TauCeti.spechtCharValue part64 col422) = (2, 10, 0, 4, 2, 2) := by
  rw [eval_row_short part64 [6, 4]
    (by rw [part64_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(4, 4, 2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part442 :
    (TauCeti.spechtCharValue part442 col2412,
     TauCeti.spechtCharValue part442 col25,
     TauCeti.spechtCharValue part442 col42212,
     TauCeti.spechtCharValue part442 col423,
     TauCeti.spechtCharValue part442 col4212,
     TauCeti.spechtCharValue part442 col422) = (4, 20, 2, 2, 0, 0) := by
  rw [eval_row_short part442 [4, 4, 2]
    (by rw [part442_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(6, 2, 2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part622 :
    (TauCeti.spechtCharValue part622 col2412,
     TauCeti.spechtCharValue part622 col25,
     TauCeti.spechtCharValue part622 col42212,
     TauCeti.spechtCharValue part622 col423,
     TauCeti.spechtCharValue part622 col4212,
     TauCeti.spechtCharValue part622 col422) = (9, 15, 1, 3, 1, -1) := by
  rw [eval_row_short part622 [6, 2, 2]
    (by rw [part622_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(4, 2, 2, 2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part4222 :
    (TauCeti.spechtCharValue part4222 col2412,
     TauCeti.spechtCharValue part4222 col25,
     TauCeti.spechtCharValue part4222 col42212,
     TauCeti.spechtCharValue part4222 col423,
     TauCeti.spechtCharValue part4222 col4212,
     TauCeti.spechtCharValue part4222 col422) = (4, 20, -2, -2, 0, 0) := by
  rw [eval_row_short part4222 [4, 2, 2, 2]
    (by rw [part4222_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(2^5)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part22222 :
    (TauCeti.spechtCharValue part22222 col2412,
     TauCeti.spechtCharValue part22222 col25,
     TauCeti.spechtCharValue part22222 col42212,
     TauCeti.spechtCharValue part22222 col423,
     TauCeti.spechtCharValue part22222 col4212,
     TauCeti.spechtCharValue part22222 col422) = (2, 10, 0, -4, 2, 2) := by
  rw [eval_row_short part22222 [2, 2, 2, 2, 2]
    (by rw [part22222_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(5, 5)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part55 :
    (TauCeti.spechtCharValue part55 col2412,
     TauCeti.spechtCharValue part55 col25,
     TauCeti.spechtCharValue part55 col42212,
     TauCeti.spechtCharValue part55 col423,
     TauCeti.spechtCharValue part55 col4212,
     TauCeti.spechtCharValue part55 col422) = (2, -10, 0, -4, 2, -2) := by
  rw [eval_row_short part55 [5, 5]
    (by rw [part55_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(4, 4, 1, 1)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part4411 :
    (TauCeti.spechtCharValue part4411 col2412,
     TauCeti.spechtCharValue part4411 col25,
     TauCeti.spechtCharValue part4411 col42212,
     TauCeti.spechtCharValue part4411 col423,
     TauCeti.spechtCharValue part4411 col4212,
     TauCeti.spechtCharValue part4411 col422) = (4, -20, 2, -2, 0, 0) := by
  rw [eval_row_short part4411 [4, 4, 1, 1]
    (by rw [part4411_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(3, 3, 2, 2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part3322 :
    (TauCeti.spechtCharValue part3322 col2412,
     TauCeti.spechtCharValue part3322 col25,
     TauCeti.spechtCharValue part3322 col42212,
     TauCeti.spechtCharValue part3322 col423,
     TauCeti.spechtCharValue part3322 col4212,
     TauCeti.spechtCharValue part3322 col422) = (4, -20, -2, 2, 0, 0) := by
  rw [eval_row_short part3322 [3, 3, 2, 2]
    (by rw [part3322_def, mkPartition_parts]) (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(3, 3, 1^4)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part331111 :
    (TauCeti.spechtCharValue part331111 col2412,
     TauCeti.spechtCharValue part331111 col25,
     TauCeti.spechtCharValue part331111 col42212,
     TauCeti.spechtCharValue part331111 col423,
     TauCeti.spechtCharValue part331111 col4212,
     TauCeti.spechtCharValue part331111 col422) = (9, -15, -1, 3, 1, 1) := by
  have hconj : part331111.conjugate.parts = ([6, 2, 2] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part331111 [3, 3, 1, 1, 1, 1]
      (by rw [part331111_def, mkPartition_parts]) (by decide)]
    rfl
  rw [eval_row_conj part331111 [6, 2, 2] hconj (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(2^4, 1^2)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part222211 :
    (TauCeti.spechtCharValue part222211 col2412,
     TauCeti.spechtCharValue part222211 col25,
     TauCeti.spechtCharValue part222211 col42212,
     TauCeti.spechtCharValue part222211 col423,
     TauCeti.spechtCharValue part222211 col4212,
     TauCeti.spechtCharValue part222211 col422) = (2, -10, 0, 4, 2, -2) := by
  have hconj : part222211.conjugate.parts = ([6, 4] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part222211 [2, 2, 2, 2, 1, 1]
      (by rw [part222211_def, mkPartition_parts]) (by decide)]
    rfl
  rw [eval_row_conj part222211 [6, 4] hconj (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(2^2, 1^6)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part22111111 :
    (TauCeti.spechtCharValue part22111111 col2412,
     TauCeti.spechtCharValue part22111111 col25,
     TauCeti.spechtCharValue part22111111 col42212,
     TauCeti.spechtCharValue part22111111 col423,
     TauCeti.spechtCharValue part22111111 col4212,
     TauCeti.spechtCharValue part22111111 col422) = (3, -5, -1, 3, -1, -1) := by
  have hconj : part22111111.conjugate.parts = ([8, 2] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part22111111 [2, 2, 1, 1, 1, 1, 1, 1]
      (by rw [part22111111_def, mkPartition_parts]) (by decide)]
    rfl
  rw [eval_row_conj part22111111 [8, 2] hconj (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(2, 1^8)}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part211111111 :
    (TauCeti.spechtCharValue part211111111 col2412,
     TauCeti.spechtCharValue part211111111 col25,
     TauCeti.spechtCharValue part211111111 col42212,
     TauCeti.spechtCharValue part211111111 col423,
     TauCeti.spechtCharValue part211111111 col4212,
     TauCeti.spechtCharValue part211111111 col422) = (1, 1, -1, -1, 1, 1) := by
  have hconj : part211111111.conjugate.parts = ([9, 1] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part211111111 [2, 1, 1, 1, 1, 1, 1, 1, 1]
      (by rw [part211111111_def, mkPartition_parts]) (by decide)]
    rfl
  rw [eval_row_conj part211111111 [9, 1] hconj (by decide) (by decide)]
  decide

/-- Irreducible character values of $S^{(1^{10})}$ across the six cycle types of
$\mathrm{Ev}((2, 2, 1))$. -/
theorem spechtCharValue_row_part1111111111 :
    (TauCeti.spechtCharValue part1111111111 col2412,
     TauCeti.spechtCharValue part1111111111 col25,
     TauCeti.spechtCharValue part1111111111 col42212,
     TauCeti.spechtCharValue part1111111111 col423,
     TauCeti.spechtCharValue part1111111111 col4212,
     TauCeti.spechtCharValue part1111111111 col422) = (1, -1, -1, 1, 1, -1) := by
  have hconj : part1111111111.conjugate.parts = ([10] : Multiset ℕ) := by
    rw [conjugate_parts_of_parts_eq part1111111111
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      (by rw [part1111111111_def, mkPartition_parts]) (by decide)]
    rfl
  rw [eval_row_conj part1111111111 [10] hconj (by decide) (by decide)]
  decide

end Papers.arxiv_2410_04644
