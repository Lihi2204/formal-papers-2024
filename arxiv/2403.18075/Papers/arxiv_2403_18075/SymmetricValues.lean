module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.Defs
public import PaperLib.NumberTheory.MultipleZeta.SymmetricMultipleZeta
public import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization
public import PaperLib.NumberTheory.MultipleZeta.ShuffleComparison
public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegralPolylog
public import PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog
public import Mathlib.Analysis.Complex.AbelLimit

/-!
# Regularized and Symmetric Euler Sums and Multiple $T$- and $S$-Values

This module formalizes regularized and symmetric Euler sums, the Kaneko--Zagier conjecture for
Euler sums, regularized and symmetric multiple $T$- and $S$-values, their compatibility under
$f_{\mathsf{ES}}$, and symmetric reversal relations from Jianqiang Zhao, *Finite and Symmetric
Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`,
*Axioms* 2024, 13(4), 210):

1. **Regularized and symmetric Euler sums** (`main.tex` lines 244--250):
   - `RegularizationType` ($\sharp \in \{*, \shuffle\}$), `eulerHarmonicReg`, `eulerShuffleReg`,
     `eulerReg`, and `symmetricEulerSum`.
   - Agreement with `MultipleZeta.eulerSum` on admissible signed index lists.
2. **Conjecture 1.1 (`conj:KanekoZagierAltVersion`, lines 252--260)**:
   - `zetaTwoEsSubmodule` ($\zeta(2)\mathsf{ES}_{w-2} \subseteq \mathsf{ES}_w$) and
     `KanekoZagierEulerSumConjecture`.
3. **Definition 2.1 (`main.tex` lines 300--320)**:
   - `regMultipleT` ($T_\sharp(\mathbf{s})$), `regMultipleS` ($S_\sharp(\mathbf{s})$),
     `symmetricMultipleT` ($T_\sharp^{\mathcal{S}}(\mathbf{s})$), and
     `symmetricMultipleS` ($S_\sharp^{\mathcal{S}}(\mathbf{s})$).
4. **Proposition 2.1 (`prop:fESofTS`, lines 322--348)**:
   - `fES_finiteMultipleT_eq_symmetricMultipleT` and `fES_finiteMultipleS_eq_symmetricMultipleS`
     for both even and odd depths.
5. **Proposition 2.2 (`prop:FMMVreversal`, lines 354--367, symmetric part)**:
   - `symmetricMultipleT_reverse_of_even`, `symmetricMultipleS_reverse_of_even`,
     `symmetricMultipleT_reverse_of_odd`, and `symmetricMultipleS_reverse_of_odd`.

## Main declarations

- `RegularizationType`, `eulerHarmonicReg`, `eulerShuffleReg`, `eulerReg`, `symmetricEulerSum`
- `zetaTwoEsSubmodule`, `KanekoZagierEulerSumConjecture`
- `regMultipleT`, `regMultipleS`, `symmetricMultipleT`, `symmetricMultipleS`
- `fES_finiteMultipleT_eq_symmetricMultipleT`, `fES_finiteMultipleS_eq_symmetricMultipleS`
- `symmetricMultipleT_reverse_of_even`, `symmetricMultipleS_reverse_of_even`,
  `symmetricMultipleT_reverse_of_odd`, `symmetricMultipleS_reverse_of_odd`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Sections 1--2):
- Section 1 (`lines 244--260`): $\zeta_\sharp^{\mathcal{S}}(\mathbf{s})$ and Conjecture 1.1
  (`conj:KanekoZagierAltVersion`)
- Section 2 (`lines 300--367`): Definition 2.1, Proposition 2.1 (`prop:fESofTS`), Proposition 2.2
  (`prop:FMMVreversal`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 1: Regularized Euler Sums and Symmetric Euler Sums -/

section RegularizedEulerSums

/-- Regularization scheme $\sharp \in \{*, \shuffle\}$ for divergent Euler sums and multiple
$T$- and $S$-values (`main.tex` line 248). -/
inductive RegularizationType : Type
  /-- Harmonic (stuffle) regularization $\sharp = *$. -/
  | harmonic
  /-- Shuffle (iterated-integral) regularization $\sharp = \shuffle$. -/
  | shuffle
  deriving DecidableEq, Repr

/-- Number of leading `.pos 1` entries in a `List SignedIndex`. -/
def leadingPosOne : List SignedIndex → ℕ
  | [] => 0
  | .pos a :: rest => if a = 1 then leadingPosOne rest + 1 else 0
  | .neg _ :: _ => 0

private lemma leadingPosOne_eq_zero_iff (s : List SignedIndex) :
    leadingPosOne s = 0 ↔ ∀ hne : s ≠ [], s.head hne ≠ .pos 1 := by
  cases s with
  | nil => simp [leadingPosOne]
  | cons x rest =>
    cases x with
    | neg a => simp [leadingPosOne]
    | pos a =>
      simp only [leadingPosOne, ne_eq, List.cons_ne_nil, not_false_eq_true, List.head_cons,
        SignedIndex.pos.injEq]
      split_ifs with ha <;> simp [ha]

private lemma leadingPosOne_insertIdx_pos_one_of_gt {rest : List SignedIndex} {j : ℕ}
    (hj1 : leadingPosOne rest < j) (hj2 : j ≤ rest.length) :
    leadingPosOne (rest.insertIdx j (.pos 1)) = leadingPosOne rest := by
  induction rest generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hj2
    subst hj2
    simp [leadingPosOne] at hj1
  | cons x rest ih =>
    cases x with
    | neg a =>
      cases j with
      | zero => simp [leadingPosOne] at hj1
      | succ j' => simp [List.insertIdx_succ_cons, leadingPosOne]
    | pos a =>
      by_cases ha : a = 1
      · subst ha
        cases j with
        | zero => simp [leadingPosOne] at hj1
        | succ j' =>
          simp only [leadingPosOne, ↓reduceIte, List.length_cons] at hj1 hj2
          rw [List.insertIdx_succ_cons]
          simp only [leadingPosOne, ↓reduceIte]
          rw [ih (by omega) (by omega)]
      · cases j with
        | zero => simp [leadingPosOne, ha] at hj1
        | succ j' => simp [List.insertIdx_succ_cons, leadingPosOne, ha]

/-- Increment the magnitude of a `SignedIndex` by $1$ while preserving its sign. -/
def addOneToSigned : SignedIndex → SignedIndex
  | .pos a => .pos (a + 1)
  | .neg a => .neg (a + 1)

private lemma leadingPosOne_modify_addOne_lt {rest : List SignedIndex} {j : ℕ}
    (hj : j < rest.length) :
    leadingPosOne (rest.modify j addOneToSigned) ≤ leadingPosOne rest := by
  induction rest generalizing j with
  | nil => simp at hj
  | cons x rest ih =>
    cases j with
    | zero =>
      cases x with
      | pos a =>
        have hne : a + 1 ≠ 1 := by intro h; have := congrArg PNat.val h; simp at this
        simp [List.modify, addOneToSigned, leadingPosOne, hne]
      | neg a => simp [List.modify, addOneToSigned, leadingPosOne]
    | succ j' =>
      simp only [List.modify_succ_cons, List.length_cons] at hj ⊢
      cases x with
      | neg a => simp [leadingPosOne]
      | pos a =>
        simp only [leadingPosOne]
        split_ifs with ha
        · exact Nat.add_le_add_right (ih (by omega)) 1
        · exact le_rfl

/-- Harmonic-regularized Euler sum $\zeta_*(s_1, \dots, s_d) \in \mathbb{R}$, extending
`MultipleZeta.eulerSum` on admissible tuples via the harmonic stuffle recurrence
$\zeta_*(1) * \zeta_*(v) = 0$. -/
noncomputable def eulerHarmonicReg : List SignedIndex → ℝ
  | [] => 1
  | .neg a :: rest => eulerSum (.neg a :: rest)
  | .pos a :: rest =>
      if ha : a = 1 then
        let m := leadingPosOne rest;
        -((1 / ((m + 1 : ℕ) : ℝ)) *
          ((∑ j ∈ (Finset.Icc (m + 1) rest.length).attach,
              eulerHarmonicReg (rest.insertIdx j.1 (.pos 1))) +
            ∑ j ∈ (Finset.range rest.length).attach,
              eulerHarmonicReg (rest.modify j.1 addOneToSigned)))
      else
        eulerSum (.pos a :: rest)
termination_by s => leadingPosOne s
decreasing_by
  · simp only [leadingPosOne, ha, ↓reduceIte]
    have hj := Finset.mem_Icc.mp j.2
    rw [leadingPosOne_insertIdx_pos_one_of_gt (by omega) hj.2]
    omega
  · simp only [leadingPosOne, ha, ↓reduceIte]
    have hj := Finset.mem_range.mp j.2
    exact Nat.lt_succ_of_le (leadingPosOne_modify_addOne_lt hj)

/-- On admissible signed index lists ($s = \varnothing$ or $s_1 \ne 1$), `eulerHarmonicReg`
agrees with `MultipleZeta.eulerSum`. -/
theorem eulerHarmonicReg_of_admissible {s : List SignedIndex}
    (hs : ∀ hne : s ≠ [], s.head hne ≠ .pos 1) :
    eulerHarmonicReg s = eulerSum s := by
  cases s with
  | nil => simp [eulerHarmonicReg]
  | cons x rest =>
    cases x with
    | neg a => simp [eulerHarmonicReg]
    | pos a =>
      have ha : a ≠ 1 := fun h ↦ hs (List.cons_ne_nil _ _) (by simp [h])
      simp [eulerHarmonicReg, ha]

@[simp, grind =]
theorem eulerHarmonicReg_nil : eulerHarmonicReg [] = 1 := by
  simp [eulerHarmonicReg]

@[simp, grind =]
theorem eulerHarmonicReg_singleton_pos_one : eulerHarmonicReg [.pos 1] = 0 := by
  unfold eulerHarmonicReg
  simp only [leadingPosOne, ↓reduceDIte, List.length_nil, Nat.zero_add, neg_eq_zero,
    mul_eq_zero]
  right
  rw [Finset.sum_eq_zero (M := ℝ) fun x _ ↦ ?_, Finset.sum_eq_zero (M := ℝ) fun x _ ↦ ?_,
    add_zero]
  · have hx := Finset.mem_range.mp x.2; omega
  · have hx := Finset.mem_Icc.mp x.2; omega

/-- Split off leading `.pos` ($\mathtt{y}_1$) letters from a `List Letter3`. -/
def splitLeadingPos3 : List Letter3 → ℕ × List Letter3
  | [] => (0, [])
  | .pos :: rest =>
      let p := splitLeadingPos3 rest
      (p.1 + 1, p.2)
  | c :: rest => (0, c :: rest)

lemma splitLeadingPos3_def (l : List Letter3) :
    splitLeadingPos3 l = match l with
      | [] => (0, [])
      | .pos :: rest =>
          let p := splitLeadingPos3 rest
          (p.1 + 1, p.2)
      | c :: rest => (0, c :: rest) := by
  cases l with | nil => rfl | cons c rest => cases c <;> rfl

/-- Shuffle-regularization basis element on `Word3`, eliminating leading $\mathtt{y}_1$ letters via
iterated-integral shuffle relations. -/
noncomputable def regLeftElem3 (w : Word3) : WordAlg3 :=
  let p := splitLeadingPos3 w.toList
  match p.2 with
  | [] => if p.1 = 0 then 1 else 0
  | .pos :: _ => 0
  | .zero :: v =>
      ((-1 : ℚ) ^ p.1) •
        (MonoidAlgebra.single (FreeMonoid.of .zero) 1 *
          algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p.1) 1)
            (MonoidAlgebra.single (FreeMonoid.ofList v) 1))
  | .neg :: v =>
      ((-1 : ℚ) ^ p.1) •
        (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
          algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p.1) 1)
            (MonoidAlgebra.single (FreeMonoid.ofList v) 1))

lemma regLeftElem3_def (w : Word3) :
    regLeftElem3 w =
      let p := splitLeadingPos3 w.toList
      match p.2 with
      | [] => if p.1 = 0 then 1 else 0
      | .pos :: _ => 0
      | .zero :: v =>
          ((-1 : ℚ) ^ p.1) •
            (MonoidAlgebra.single (FreeMonoid.of .zero) 1 *
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p.1) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1))
      | .neg :: v =>
          ((-1 : ℚ) ^ p.1) •
            (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p.1) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1)) := rfl

/-- $\mathbb{Q}$-linear shuffle-regularization projection on `WordAlg3`. -/
noncomputable def regLeftProj3 : WordAlg3 →ₗ[ℚ] WordAlg3 where
  toFun f := (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • regLeftElem3 w
  map_add' f g := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℚ _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' r f := by
    simp only [RingHom.id_apply]
    change (r • MonoidAlgebra.coeffAddEquiv f).sum (fun w c ↦ c • regLeftElem3 w) =
      r • (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • regLeftElem3 w
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    have hsupp : (r • MonoidAlgebra.coeffAddEquiv f).support ⊆
        (MonoidAlgebra.coeffAddEquiv f).support := Finsupp.support_smul
    rw [Finset.sum_subset hsupp fun w _ hw ↦ by
      have hw0 : r = 0 ∨ f.coeff w = 0 := by
        have h := Finsupp.notMem_support_iff.mp hw
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h
        exact h
      rcases hw0 with hr0 | hfw0
      · simp [hr0]
      · simp [hfw0]]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [Finsupp.coe_smul, Pi.smul_apply]
    change (r * f.coeff w) • regLeftElem3 w = r • (f.coeff w • regLeftElem3 w)
    rw [mul_smul]

lemma regLeftProj3_def (f : WordAlg3) :
    regLeftProj3 f = (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • regLeftElem3 w := rfl

lemma regLeftProj3_single (w : Word3) (c : ℚ) :
    regLeftProj3 (MonoidAlgebra.single w c) = c • regLeftElem3 w := by
  dsimp only [regLeftProj3, LinearMap.coe_mk, AddHom.coe_mk]
  change (Finsupp.single w c).sum (fun u r ↦ r • regLeftElem3 u) = c • regLeftElem3 w
  exact Finsupp.sum_single_index (zero_smul ℚ _)

/-- Real Euler-sum evaluation of a word in `Word3` via $\mathbf{q}$. -/
noncomputable def eulerSumWord (w : Word3) : ℝ :=
  eulerSum (signedListOfWord (wordToSeries w))

lemma eulerSumWord_def (w : Word3) :
    eulerSumWord w = eulerSum (signedListOfWord (wordToSeries w)) := rfl

/-- $\mathbb{Q}$-linear real Euler-sum evaluation on `WordAlg3`. -/
noncomputable def eulerSumLin : WordAlg3 →ₗ[ℚ] ℝ where
  toFun f := (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ (c : ℝ) * eulerSumWord w
  map_add' f g := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
  map_smul' r f := by
    simp only [RingHom.id_apply]
    change (r • MonoidAlgebra.coeffAddEquiv f).sum (fun w c ↦ (c : ℝ) * eulerSumWord w) =
      r • (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ (c : ℝ) * eulerSumWord w
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    have hsupp : (r • MonoidAlgebra.coeffAddEquiv f).support ⊆
        (MonoidAlgebra.coeffAddEquiv f).support := Finsupp.support_smul
    rw [Finset.sum_subset hsupp fun w _ hw ↦ by
      have hw0 : r = 0 ∨ f.coeff w = 0 := by
        have h := Finsupp.notMem_support_iff.mp hw
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h
        exact h
      rcases hw0 with hr0 | hfw0
      · simp [hr0]
      · simp [hfw0]]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [Finsupp.coe_smul, Pi.smul_apply]
    symm
    rw [Rat.smul_def, smul_eq_mul, Rat.cast_mul, mul_assoc]

lemma eulerSumLin_def (f : WordAlg3) :
    eulerSumLin f = (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ (c : ℝ) * eulerSumWord w := rfl

lemma eulerSumLin_single (w : Word3) (c : ℚ) :
    eulerSumLin (MonoidAlgebra.single w c) = (c : ℝ) * eulerSumWord w := by
  dsimp only [eulerSumLin, LinearMap.coe_mk, AddHom.coe_mk]
  change (Finsupp.single w c).sum (fun u r ↦ (r : ℝ) * eulerSumWord u) = (c : ℝ) * eulerSumWord w
  exact Finsupp.sum_single_index (by simp)

/-- Shuffle-regularized Euler sum $\zeta_{\shuffle}(s_1, \dots, s_d) \in \mathbb{R}$, extending
`MultipleZeta.eulerSum` on admissible tuples via iterated-integral shuffle regularization. -/
noncomputable def eulerShuffleReg (s : List SignedIndex) : ℝ :=
  eulerSumLin (regLeftProj3 (MonoidAlgebra.single (wordToIntegral (wordOfSignedList s)) 1))

lemma eulerShuffleReg_def (s : List SignedIndex) :
    eulerShuffleReg s =
      eulerSumLin (regLeftProj3 (MonoidAlgebra.single (wordToIntegral (wordOfSignedList s)) 1)) :=
  rfl

private def signedIndexSignZ : SignedIndex → ℤ
  | .pos _ => 1
  | .neg _ => -1

private def signedIndexValPNat : SignedIndex → ℕ+
  | .pos x => x
  | .neg x => x

private lemma signedListOfWord_wordToIntegral (w : Word3) :
    signedListOfWord (wordToIntegral w) =
      let s := signedListOfWord w
      List.ofFn fun j : Fin s.length ↦
        let η : ℤ := (List.range (j.1 + 1)).foldl
          (fun acc i ↦ if hi : i < s.length then acc * signedIndexSignZ s[i] else acc) 1
        if η = -1 then .neg (signedIndexValPNat s[j]) else .pos (signedIndexValPNat s[j]) :=
  signedListOfWord_wordOfSignedList _

private lemma signedListOfWord_wordToSeries (w : Word3) :
    signedListOfWord (wordToSeries w) =
      let s := signedListOfWord w
      List.ofFn fun j : Fin s.length ↦
        let sgnJ : ℤ := signedIndexSignZ s[j]
        let σ : ℤ := if hj : 0 < j.1 then sgnJ * signedIndexSignZ s[j.1 - 1] else sgnJ
        if σ = -1 then .neg (signedIndexValPNat s[j]) else .pos (signedIndexValPNat s[j]) :=
  signedListOfWord_wordOfSignedList _

private lemma wordToSeries_wordToIntegral_wordOfSignedList (s : List SignedIndex) :
    signedListOfWord (wordToSeries (wordToIntegral (wordOfSignedList s))) = s := by
  have hs0 : signedListOfWord (wordOfSignedList s) = s := signedListOfWord_wordOfSignedList s
  let η : ℕ → ℤ := fun k ↦ (List.range (k + 1)).foldl
    (fun acc i ↦ if hi : i < s.length then acc * signedIndexSignZ s[i] else acc) 1
  have h1 : ∀ (k : ℕ) (hk : k < s.length),
      (signedListOfWord (wordToIntegral (wordOfSignedList s)))[k]'(by
        rw [signedListOfWord_wordToIntegral]; simp [hs0, hk]) =
      if η k = -1 then .neg (signedIndexValPNat s[k]) else .pos (signedIndexValPNat s[k]) := by
    intro k hk
    have hfold : ∀ (l : List ℕ) (init : ℤ),
        l.foldl (fun acc i ↦ if hi : i < (signedListOfWord (wordOfSignedList s)).length then
          acc * signedIndexSignZ (s[i]'(hs0 ▸ hi)) else acc) init =
        l.foldl
          (fun acc i ↦ if hi : i < s.length then acc * signedIndexSignZ s[i] else acc)
          init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons i is ihl =>
        intro init; simp only [List.foldl_cons]
        by_cases hi : i < s.length
        · have hi' : i < (signedListOfWord (wordOfSignedList s)).length := by simp [hs0, hi]
          rw [dite_eq_left hi', dite_eq_left hi]; exact ihl _
        · have hi' : ¬ (i < (signedListOfWord (wordOfSignedList s)).length) := by
            simp [hs0, hi]
          rw [dite_eq_right hi', dite_eq_right hi]; exact ihl _
    simp only [signedListOfWord_wordToIntegral, List.getElem_ofFn, Fin.getElem_fin,
      List.getElem_of_eq hs0 _]
    exact congrArg (fun z : ℤ ↦ if z = -1 then SignedIndex.neg (signedIndexValPNat s[k])
      else SignedIndex.pos (signedIndexValPNat s[k])) (hfold (List.range (k + 1)) 1)
  rw [signedListOfWord_wordToSeries]
  have hlen : (signedListOfWord (wordToIntegral (wordOfSignedList s))).length = s.length := by
    rw [signedListOfWord_wordToIntegral]; simp [hs0]
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
  simp only [List.getElem_ofFn, Fin.getElem_fin]
  have hη_step : ∀ k (hk : k + 1 < s.length), η (k + 1) = η k * signedIndexSignZ s[k + 1] := by
    intro k hk; dsimp only [η]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dite_eq_left hk]
  have hη_pm : ∀ k, k < s.length → η k = 1 ∨ η k = -1 := by
    intro k hk; induction k with
    | zero =>
      dsimp only [η]
      rw [zero_add, List.range_one, List.foldl_cons, List.foldl_nil, dite_eq_left hk]
      cases s[0] <;> simp [signedIndexSignZ]
    | succ k ih =>
      rw [hη_step k hk]; rcases ih (by omega) with h1 | h1 <;> cases s[k + 1] <;>
        simp [h1, signedIndexSignZ]
  rcases j with _ | j'
  · have h0 : η 0 = signedIndexSignZ s[0] := by
      dsimp only [η]
      rw [zero_add, List.range_one, List.foldl_cons, List.foldl_nil, dite_eq_left hj2]
      cases s[0] <;> simp [signedIndexSignZ]
    simp only [lt_irrefl, ↓reduceDIte, h1 0 hj2]
    rw [h0]
    cases s[0] <;> simp [signedIndexSignZ, signedIndexValPNat]
  · simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, h1 (j' + 1) hj2, h1 j' (by omega)]
    rw [hη_step j' hj2]
    rcases hη_pm j' (by omega) with hj' | hj'
    · rw [hj']; cases s[j' + 1] <;> simp [signedIndexSignZ, signedIndexValPNat]
    · rw [hj']; cases s[j' + 1] <;> simp [signedIndexSignZ, signedIndexValPNat]

private lemma wordToIntegral_wordOfSignedList_head_ne_pos (x : SignedIndex) (xs : List SignedIndex)
    (hx : x ≠ .pos 1) :
    (wordToIntegral (wordOfSignedList (x :: xs))).toList.head? ≠ some .pos := by
  have hs0 : signedListOfWord (wordOfSignedList (x :: xs)) = x :: xs :=
    signedListOfWord_wordOfSignedList _
  have hw_eq : wordToIntegral (wordOfSignedList (x :: xs)) =
      wordOfSignedList
        (List.ofFn fun j : Fin (signedListOfWord (wordOfSignedList (x :: xs))).length ↦
          let s0 := signedListOfWord (wordOfSignedList (x :: xs))
          let η : ℤ := (List.range (j.1 + 1)).foldl
            (fun acc i ↦ if hi : i < s0.length then
              acc * (match s0[i] with | SignedIndex.pos _ => 1 | SignedIndex.neg _ => -1)
              else acc) 1
          let a : ℕ+ := match s0[j] with | SignedIndex.pos y => y | SignedIndex.neg y => y
          if η = -1 then SignedIndex.neg a else SignedIndex.pos a) := rfl
  rw [hw_eq]
  set L : List SignedIndex :=
    List.ofFn fun j : Fin (signedListOfWord (wordOfSignedList (x :: xs))).length ↦
      let s0 := signedListOfWord (wordOfSignedList (x :: xs))
      let η : ℤ := (List.range (j.1 + 1)).foldl
        (fun acc i ↦ if hi : i < s0.length then
          acc * (match s0[i] with | SignedIndex.pos _ => 1 | SignedIndex.neg _ => -1)
          else acc) 1
      let a : ℕ+ := match s0[j] with | SignedIndex.pos y => y | SignedIndex.neg y => y
      if η = -1 then SignedIndex.neg a else SignedIndex.pos a
  have hL_len : 0 < L.length := by simp [L, hs0]
  have hL0 : L[0] = x := by
    simp only [L, List.getElem_ofFn, Fin.getElem_fin, zero_add, List.range_one,
      List.foldl_cons, List.foldl_nil]
    have h0 : 0 < (signedListOfWord (wordOfSignedList (x :: xs))).length := by simp [hs0]
    simp only [h0, ↓reduceDIte]
    have he0 : (signedListOfWord (wordOfSignedList (x :: xs)))[0] = x := by
      have := List.getElem_of_eq hs0 h0
      simp only [List.getElem_cons_zero] at this
      exact this
    rw [he0]
    cases x with
    | pos a => simp
    | neg a => simp
  cases hL_eq : L with
  | nil => simp [hL_eq] at hL_len
  | cons y ys =>
    simp only [hL_eq, List.getElem_cons_zero] at hL0
    subst hL0
    rcases y with a | a
    · have ha1 : a.1 ≠ 1 := fun h ↦ hx (congrArg SignedIndex.pos (PNat.eq h))
      have ha_pos : 0 < a.1 := a.pos
      obtain ⟨k, hk⟩ : ∃ k, a.1 - 1 = k + 1 := ⟨a.1 - 2, by omega⟩
      simp [wordOfSignedList_def, hk, List.replicate_succ]
    · cases ha1 : a.1 - 1 with
      | zero => simp [wordOfSignedList_def, ha1]
      | succ k => simp [wordOfSignedList_def, ha1, List.replicate_succ]

/-- On admissible signed index lists ($s = \varnothing$ or $s_1 \ne 1$), `eulerShuffleReg`
agrees with `MultipleZeta.eulerSum`. -/
theorem eulerShuffleReg_of_admissible {s : List SignedIndex}
    (hs : ∀ hne : s ≠ [], s.head hne ≠ .pos 1) :
    eulerShuffleReg s = eulerSum s := by
  dsimp only [eulerShuffleReg]
  rw [regLeftProj3_single, one_smul]
  set w := wordToIntegral (wordOfSignedList s)
  have hreg : regLeftElem3 w = MonoidAlgebra.single w 1 := by
    dsimp only [regLeftElem3]
    cases hlist : w.toList with
    | nil =>
      have hw1 : w = 1 := FreeMonoid.toListEquiv.injective hlist
      simp [splitLeadingPos3, hw1, MonoidAlgebra.one_def]
    | cons c v =>
      have hc : c ≠ .pos := by
        intro hc_eq
        subst hc_eq
        rcases s with _ | ⟨x, xs⟩
        · have hw0 : w = 1 := rfl
          simp [hw0] at hlist
        · have hhead := wordToIntegral_wordOfSignedList_head_ne_pos x xs
            (hs (List.cons_ne_nil x xs))
          change w.toList.head? ≠ some .pos at hhead
          simp [hlist] at hhead
      have hsplit : splitLeadingPos3 (c :: v) = (0, c :: v) := by
        cases c with
        | zero => rfl
        | pos => exact absurd rfl hc
        | neg => rfl
      rw [hsplit]
      have hw_eq : MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ) *
          MonoidAlgebra.single (FreeMonoid.ofList v) 1 = MonoidAlgebra.single w 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
        congr 1
        apply FreeMonoid.ext
        simp [hlist, FreeMonoid.toList_mul]
      have hsh_one : algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ 0) (1 : ℚ))
          (MonoidAlgebra.single (FreeMonoid.ofList v) 1) =
          MonoidAlgebra.single (FreeMonoid.ofList v) 1 := by
        rw [pow_zero]
        dsimp only [algShuffle3_def]
        change (Finsupp.single (1 : Word3) (1 : ℚ)).sum _ = _
        rw [Finsupp.sum_single_index (by simp)]
        change (Finsupp.single (FreeMonoid.ofList v) (1 : ℚ)).sum _ = _
        rw [Finsupp.sum_single_index (by simp)]
        simp [wordShuffle3_def, listShuffle3_def]
      cases c with
      | zero =>
        dsimp only
        rw [pow_zero, one_smul, hsh_one, hw_eq]
      | pos => exact absurd rfl hc
      | neg =>
        dsimp only
        rw [pow_zero, one_smul, hsh_one, hw_eq]
  rw [hreg, eulerSumLin_single, Rat.cast_one, one_mul, eulerSumWord]
  exact congrArg eulerSum (wordToSeries_wordToIntegral_wordOfSignedList s)

@[simp, grind =]
theorem eulerShuffleReg_nil : eulerShuffleReg [] = 1 :=
  (eulerShuffleReg_of_admissible (fun hne ↦ (hne rfl).elim)).trans eulerSum_nil

/-- Regularized Euler sum $\zeta_\sharp(\mathbf{s}) \in \mathbb{R}$ for
$\sharp \in \{*, \shuffle\}$. -/
noncomputable def eulerReg : RegularizationType → List SignedIndex → ℝ
  | .harmonic => eulerHarmonicReg
  | .shuffle => eulerShuffleReg

lemma eulerReg_def (sharp : RegularizationType) (s : List SignedIndex) :
    eulerReg sharp s = match sharp with
      | .harmonic => eulerHarmonicReg s
      | .shuffle => eulerShuffleReg s := by
  cases sharp <;> rfl

theorem eulerReg_of_admissible (sharp : RegularizationType) {s : List SignedIndex}
    (hs : ∀ hne : s ≠ [], s.head hne ≠ .pos 1) :
    eulerReg sharp s = eulerSum s := by
  cases sharp with
  | harmonic => exact eulerHarmonicReg_of_admissible hs
  | shuffle => exact eulerShuffleReg_of_admissible hs

@[simp, grind =]
theorem eulerReg_nil (sharp : RegularizationType) : eulerReg sharp [] = 1 := by
  cases sharp <;> simp [eulerReg]

/-- $\sharp$-regularized symmetric Euler sum (`main.tex` lines 245--247):
$$\zeta_\sharp^{\mathcal{S}}(s_1, \dots, s_d) = \sum_{i=0}^d
  \left(\prod_{j=1}^i (-1)^{|s_j|}\mathrm{sgn}(s_j)\right)
  \zeta_\sharp(s_i, \dots, s_1)\,\zeta_\sharp(s_{i+1}, \dots, s_d).$$ -/
noncomputable def symmetricEulerSum (sharp : RegularizationType) (s : List SignedIndex) : ℝ :=
  ∑ i ∈ Finset.range (s.length + 1),
    (((s.take i).map fun x ↦ (-1 : ℝ) ^ x.abs * x.sgn).prod) *
      eulerReg sharp (s.take i).reverse * eulerReg sharp (s.drop i)

lemma symmetricEulerSum_def (sharp : RegularizationType) (s : List SignedIndex) :
    symmetricEulerSum sharp s =
      ∑ i ∈ Finset.range (s.length + 1),
        (((s.take i).map fun x ↦ (-1 : ℝ) ^ x.abs * x.sgn).prod) *
          eulerReg sharp (s.take i).reverse * eulerReg sharp (s.drop i) := rfl

@[simp, grind =]
theorem symmetricEulerSum_nil (sharp : RegularizationType) : symmetricEulerSum sharp [] = 1 := by
  simp [symmetricEulerSum]

end RegularizedEulerSums

/-! ### Section 2: Conjecture 1.1 (`conj:KanekoZagierAltVersion`) -/

section KanekoZagierConjecture

/-- Every finite Euler sum $\zeta_{\mathcal{A}}(\mathbf{s})$ belongs to
$\mathsf{FES}_{|\mathbf{s}|}$. -/
lemma finiteEulerSum_mem_fesSubspace (s : List SignedIndex) :
    finiteEulerSum s ∈ fesSubspace (SignedIndex.weight s) :=
  Submodule.subset_span ⟨s, rfl, rfl⟩

/-- The $\mathbb{Q}$-subspace $\zeta(2)\mathsf{ES}_{w-2} \subseteq \mathsf{ES}_w$ (empty/trivial
for $w < 2$, using $\zeta(2) = \pi^2 / 6$). -/
noncomputable def zetaTwoEsSubmodule (w : ℕ) : Submodule ℚ (esSubspace w) :=
  Submodule.span ℚ {x : esSubspace w |
    2 ≤ w ∧ ∃ y ∈ esSubspace (w - 2), (x : ℝ) = (Real.pi ^ 2 / 6) * y}

/-- **Conjecture 1.1** (`conj:KanekoZagierAltVersion`, `main.tex` lines 252--260): for every weight
$w \in \mathbb{N}_+$, there is a $\mathbb{Q}$-linear isomorphism
$f_{\mathsf{ES}} : \mathsf{FES}_w \xrightarrow{\sim} \mathsf{ES}_w / \zeta(2)\mathsf{ES}_{w-2}$
sending $\zeta_{\mathcal{A}}(\mathbf{s}) \mapsto \zeta_\sharp^{\mathcal{S}}(\mathbf{s})
\bmod \zeta(2)\mathsf{ES}_{w-2}$. -/
def KanekoZagierEulerSumConjecture (sharp : RegularizationType) : Prop :=
  ∃ fES : ∀ (w : ℕ), 1 ≤ w → fesSubspace w ≃ₗ[ℚ] (esSubspace w ⧸ zetaTwoEsSubmodule w),
    ∀ (s : List SignedIndex) (hs_wt : 1 ≤ SignedIndex.weight s),
      ∃ hs : symmetricEulerSum sharp s ∈ esSubspace (SignedIndex.weight s),
        fES (SignedIndex.weight s) hs_wt
            ⟨finiteEulerSum s, finiteEulerSum_mem_fesSubspace s⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp s, hs⟩

end KanekoZagierConjecture

/-! ### Section 3: Definition 2.1 and Proposition 2.1 (`prop:fESofTS`) -/

section SymmetricMTV

/-- $\sharp$-regularized multiple $T$-value (`main.tex` line 305):
$$T_\sharp(\mathbf{s}) = \frac{1}{2^d} \sum_{\sigma \in \{\pm 1\}^d}
  \left(\prod_{2 \mid d - j} \sigma_j\right) \zeta_\sharp(\mathbf{s}; \boldsymbol{\sigma}).$$ -/
noncomputable def regMultipleT (sharp : RegularizationType) (s : List ℕ+) : ℝ :=
  (1 / (2 : ℝ) ^ s.length) *
    ∑ σ : Fin s.length → Bool, (tSignWeight σ : ℝ) * eulerReg sharp (signedListOfSigns s σ)

/-- $\sharp$-regularized multiple $S$-value (`main.tex` line 305):
$$S_\sharp(\mathbf{s}) = \frac{1}{2^d} \sum_{\sigma \in \{\pm 1\}^d}
  \left(\prod_{2 \nmid d - j} \sigma_j\right) \zeta_\sharp(\mathbf{s}; \boldsymbol{\sigma}).$$ -/
noncomputable def regMultipleS (sharp : RegularizationType) (s : List ℕ+) : ℝ :=
  (1 / (2 : ℝ) ^ s.length) *
    ∑ σ : Fin s.length → Bool, (sSignWeight σ : ℝ) * eulerReg sharp (signedListOfSigns s σ)

@[simp, grind =]
theorem regMultipleT_nil (sharp : RegularizationType) : regMultipleT sharp [] = 1 := by
  simp [regMultipleT, tSignWeight_def, signedListOfSigns_def]

@[simp, grind =]
theorem regMultipleS_nil (sharp : RegularizationType) : regMultipleS sharp [] = 1 := by
  simp [regMultipleS, sSignWeight_def, signedListOfSigns_def]

/-- $\sharp$-symmetric multiple $T$-value (`main.tex` lines 311--319):
$$T_\sharp^{\mathcal{S}}(\mathbf{s}) = \begin{cases}
  \sum_{i=0}^d (-1)^{s_1+\dots+s_i} T_\sharp(s_i,\dots,s_1)\,T_\sharp(s_{i+1},\dots,s_d), &
    2 \mid d, \\
  \sum_{i=0}^d (-1)^{s_1+\dots+s_i} S_\sharp(s_i,\dots,s_1)\,T_\sharp(s_{i+1},\dots,s_d), &
    2 \nmid d.
\end{cases}$$ -/
noncomputable def symmetricMultipleT (sharp : RegularizationType) (s : List ℕ+) : ℝ :=
  if Even s.length then
    ∑ i ∈ Finset.range (s.length + 1),
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        regMultipleT sharp (s.take i).reverse * regMultipleT sharp (s.drop i)
  else
    ∑ i ∈ Finset.range (s.length + 1),
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        regMultipleS sharp (s.take i).reverse * regMultipleT sharp (s.drop i)

/-- $\sharp$-symmetric multiple $S$-value (`main.tex` lines 311--319):
$$S_\sharp^{\mathcal{S}}(\mathbf{s}) = \begin{cases}
  \sum_{i=0}^d (-1)^{s_1+\dots+s_i} S_\sharp(s_i,\dots,s_1)\,S_\sharp(s_{i+1},\dots,s_d), &
    2 \mid d, \\
  \sum_{i=0}^d (-1)^{s_1+\dots+s_i} T_\sharp(s_i,\dots,s_1)\,S_\sharp(s_{i+1},\dots,s_d), &
    2 \nmid d.
\end{cases}$$ -/
noncomputable def symmetricMultipleS (sharp : RegularizationType) (s : List ℕ+) : ℝ :=
  if Even s.length then
    ∑ i ∈ Finset.range (s.length + 1),
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        regMultipleS sharp (s.take i).reverse * regMultipleS sharp (s.drop i)
  else
    ∑ i ∈ Finset.range (s.length + 1),
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        regMultipleT sharp (s.take i).reverse * regMultipleS sharp (s.drop i)

private def boolSignReal (b : Bool) : ℝ := if b then -1 else 1

private lemma boolSignReal_sq (b : Bool) : boolSignReal b * boolSignReal b = 1 := by
  cases b <;> norm_num [boolSignReal]

private def splitSignsEquiv {d i : ℕ} (hi : i ≤ d) :
    (Fin d → Bool) ≃ (Fin i → Bool) × (Fin (d - i) → Bool) where
  toFun σ := (fun k ↦ σ ⟨k.1, by omega⟩, fun k ↦ σ ⟨i + k.1, by omega⟩)
  invFun p j := if h : j.1 < i then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - i, by omega⟩
  left_inv σ := by
    funext j
    by_cases h : j.1 < i
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  right_inv p := Prod.ext
    (funext fun k ↦ by simp only [k.2, ↓reduceDIte])
    (funext fun k ↦ by
      have hnot : ¬ (i + k.1 < i) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega)))

private lemma signedListOfSigns_take_reverse (s : List ℕ+) (σ : Fin s.length → Bool) {i : ℕ}
    (hi : i ≤ s.length) :
    ((signedListOfSigns s σ).take i).reverse =
      signedListOfSigns (s.take i).reverse
        (fun k : Fin (s.take i).reverse.length ↦
          σ ⟨i - 1 - k.1, by
            have hk : k.1 < min i s.length := by
              simpa [List.length_reverse, List.length_take] using k.2
            omega⟩) := by
  have hlen : ((signedListOfSigns s σ).take i).reverse.length =
      (signedListOfSigns (s.take i).reverse
        (fun k : Fin (s.take i).reverse.length ↦
          σ ⟨i - 1 - k.1, by
            have hk : k.1 < min i s.length := by
              simpa [List.length_reverse, List.length_take] using k.2
            omega⟩)).length := by
    simp [signedListOfSigns_def, hi]
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  have hlen_take : (s.take i).length = i := List.length_take_of_le hi
  have hk_lt : k < i := by simpa [signedListOfSigns_def, hi] using hk1
  simp only [List.getElem_reverse, List.getElem_take, signedListOfSigns_def, List.getElem_ofFn,
    Fin.getElem_fin, Fin.val_cast, List.length_take, List.length_ofFn, Nat.min_eq_left hi,
    hlen_take, List.length_reverse]

private lemma signedListOfSigns_drop (s : List ℕ+) (σ : Fin s.length → Bool) {i : ℕ}
    (hi : i ≤ s.length) :
    (signedListOfSigns s σ).drop i =
      signedListOfSigns (s.drop i)
        (fun k : Fin (s.drop i).length ↦
          σ ⟨i + k.1, by
            have hk : k.1 < s.length - i := by simpa [List.length_drop] using k.2
            omega⟩) := by
  have hlen : ((signedListOfSigns s σ).drop i).length =
      (signedListOfSigns (s.drop i)
        (fun k : Fin (s.drop i).length ↦
          σ ⟨i + k.1, by
            have hk : k.1 < s.length - i := by simpa [List.length_drop] using k.2
            omega⟩)).length := by
    simp [signedListOfSigns_def]
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_drop, signedListOfSigns_def, List.getElem_ofFn, Fin.getElem_fin]

private lemma take_signedListOfSigns_prod (s : List ℕ+) (σ : Fin s.length → Bool) {i : ℕ}
    (hi : i ≤ s.length) :
    (((signedListOfSigns s σ).take i).map fun x ↦ (-1 : ℝ) ^ x.abs * x.sgn).prod =
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        ∏ j : Fin i, boolSignReal (σ ⟨j.1, by omega⟩) := by
  have hlen_s : (signedListOfSigns s σ).length = s.length := by simp [signedListOfSigns_def]
  have hprod :
      (((signedListOfSigns s σ).take i).map fun x ↦ (-1 : ℝ) ^ x.abs * x.sgn).prod =
        ∏ j : Fin i,
          ((-1 : ℝ) ^ (s[j.1] : ℕ)) * boolSignReal (σ ⟨j.1, by omega⟩) := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen_s, hi]) fun k hk1 hk2 ↦ ?_
    have hk_lt : k < i := by simp only [List.length_ofFn] at hk2; exact hk2
    simp only [List.getElem_map, List.getElem_take, signedListOfSigns_def, List.getElem_ofFn,
      Fin.getElem_fin]
    cases σ ⟨k, by omega⟩ <;> simp [boolSignReal]
  rw [hprod, Finset.prod_mul_distrib]
  congr 1
  have hsum : ((s.take i).map PNat.val).sum = ∑ j : Fin i, (s[j.1] : ℕ) := by
    have h1 : (s.take i).map PNat.val = List.ofFn (fun j : Fin i ↦ (s[j.1] : ℕ)) :=
      List.ext_getElem (by simp [hi]) fun k hk1 hk2 ↦ by simp
    rw [h1, List.sum_ofFn]
  rw [hsum, Finset.prod_pow_eq_pow_sum]

private lemma sum_signWeight_symmetricEulerSum (sharp : RegularizationType) (s : List ℕ+)
    (isT : Bool) :
    (1 / (2 : ℝ) ^ s.length) *
        ∑ σ : Fin s.length → Bool,
          ((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
            symmetricEulerSum sharp (signedListOfSigns s σ) =
      if isT then symmetricMultipleT sharp s else symmetricMultipleS sharp s := by
  obtain ⟨d, hd_def⟩ : ∃ d, s.length = d := ⟨s.length, rfl⟩
  have hlen_sig : ∀ σ : Fin s.length → Bool, (signedListOfSigns s σ).length = d := by
    intro σ; simp [signedListOfSigns_def, hd_def]
  have hswap :
      (∑ σ : Fin s.length → Bool,
        ((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
          symmetricEulerSum sharp (signedListOfSigns s σ)) =
      ∑ i : Fin (d + 1),
        ((-1 : ℝ) ^ ((s.take i.1).map PNat.val).sum) *
          ∑ σ : Fin s.length → Bool,
            (((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
              ∏ j : Fin i.1, boolSignReal (σ ⟨j.1, by have := j.2; have := i.2; omega⟩)) *
            eulerReg sharp ((signedListOfSigns s σ).take i.1).reverse *
            eulerReg sharp ((signedListOfSigns s σ).drop i.1) := by
    simp_rw [symmetricEulerSum_def, hlen_sig, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : i.1 ≤ s.length := by have := i.2; omega
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [take_signedListOfSigns_prod s σ hi_le]
    ring
  rw [hswap]
  rw (occs := .pos [1]) [hd_def]
  have hinner : ∀ i : Fin (d + 1),
      (1 / (2 : ℝ) ^ d) *
        (((-1 : ℝ) ^ ((s.take i.1).map PNat.val).sum) *
          ∑ σ : Fin s.length → Bool,
            (((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
              ∏ j : Fin i.1, boolSignReal (σ ⟨j.1, by have := j.2; have := i.2; omega⟩)) *
            eulerReg sharp ((signedListOfSigns s σ).take i.1).reverse *
            eulerReg sharp ((signedListOfSigns s σ).drop i.1)) =
      ((-1 : ℝ) ^ ((s.take i.1).map PNat.val).sum) *
        (if (if isT then Even d else ¬ Even d) then
          regMultipleT sharp (s.take i.1).reverse
        else
          regMultipleS sharp (s.take i.1).reverse) *
        (if isT then regMultipleT sharp (s.drop i.1) else regMultipleS sharp (s.drop i.1)) := by
    rintro ⟨i, hi_lt⟩
    dsimp only
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp hi_lt
    have hlen_rev : (s.take i).reverse.length = i := by simp [hi_le, hd_def]
    have hlen_drop : (s.drop i).length = d - i := by simp [hd_def]
    let τL (σL : Fin i → Bool) : Fin (s.take i).reverse.length → Bool :=
      fun k ↦ σL ⟨i - 1 - k.1, by omega⟩
    let τR (σR : Fin (s.length - i) → Bool) : Fin (s.drop i).length → Bool :=
      fun k ↦ σR ⟨k.1, by have := k.2; omega⟩
    let e := splitSignsEquiv (d := s.length) (by omega : i ≤ s.length)
    have hfactor : ∀ (σL : Fin i → Bool) (σR : Fin (s.length - i) → Bool),
        (((if isT then tSignWeight (e.symm (σL, σR)) else sSignWeight (e.symm (σL, σR)) : ℚ) :
            ℝ) *
          ∏ j : Fin i, boolSignReal ((e.symm (σL, σR)) ⟨j.1, by have := j.2; omega⟩)) *
        eulerReg sharp ((signedListOfSigns s (e.symm (σL, σR))).take i).reverse *
        eulerReg sharp ((signedListOfSigns s (e.symm (σL, σR))).drop i) =
        ((if (if isT then Even d else ¬ Even d) then
            (tSignWeight (τL σL) : ℝ)
          else
            (sSignWeight (τL σL) : ℝ)) *
          eulerReg sharp (signedListOfSigns (s.take i).reverse (τL σL))) *
        ((if isT then (tSignWeight (τR σR) : ℝ) else (sSignWeight (τR σR) : ℝ)) *
          eulerReg sharp (signedListOfSigns (s.drop i) (τR σR))) := by
      intro σL σR
      have hi_s : i ≤ s.length := by omega
      rw [signedListOfSigns_take_reverse s (e.symm (σL, σR)) hi_s,
        signedListOfSigns_drop s (e.symm (σL, σR)) hi_s]
      have hargL : (fun k : Fin (s.take i).reverse.length ↦
          (e.symm (σL, σR)) ⟨i - 1 - k.1, by
            have hk : k.1 < min i s.length := by
              simpa [List.length_reverse, List.length_take] using k.2
            omega⟩) = τL σL := by
        funext k
        dsimp only [e, τL, splitSignsEquiv, Equiv.coe_fn_symm_mk]
        have hlt : i - 1 - k.1 < i := by omega
        simp [hlt]
      have hargR : (fun k : Fin (s.drop i).length ↦
          (e.symm (σL, σR)) ⟨i + k.1, by
            have hk : k.1 < s.length - i := by simpa [List.length_drop] using k.2
            omega⟩) = τR σR := by
        funext k
        dsimp only [e, τR, splitSignsEquiv, Equiv.coe_fn_symm_mk]
        have hnot : ¬ (i + k.1 < i) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        exact Fin.ext (by simp)
      rw [hargL, hargR]
      have hsplit_prod :
          (((if isT then tSignWeight (e.symm (σL, σR)) else sSignWeight (e.symm (σL, σR)) : ℚ) :
              ℝ) *
            ∏ j : Fin i, boolSignReal ((e.symm (σL, σR)) ⟨j.1, by have := j.2; omega⟩)) =
          (if (if isT then Even d else ¬ Even d) then
            (tSignWeight (τL σL) : ℝ)
          else
            (sSignWeight (τL σL) : ℝ)) *
          (if isT then (tSignWeight (τR σR) : ℝ) else (sSignWeight (τR σR) : ℝ)) := by
        let r : ℕ := if isT then 0 else 1
        have hw_full :
            ((if isT then tSignWeight (e.symm (σL, σR)) else sSignWeight (e.symm (σL, σR)) : ℚ) :
              ℝ) =
            ∏ j : Fin s.length, if (s.length - 1 - j.1) % 2 = r then
              boolSignReal (e.symm (σL, σR) j) else 1 := by
          cases isT <;>
            simp only [Bool.false_eq_true, ↓reduceIte, r,
              tSignWeight_def, sSignWeight_def, Rat.cast_prod] <;>
            refine Finset.prod_congr rfl fun j _ ↦ ?_
          · by_cases hc1 : (s.length - 1 - j.1) % 2 = 1
            · rw [ite_eq_left hc1, ite_eq_left hc1]; cases e.symm (σL, σR) j <;> simp [boolSignReal]
            · rw [ite_eq_right hc1, ite_eq_right hc1]; norm_num
          · by_cases hc1 : (s.length - 1 - j.1) % 2 = 0
            · rw [ite_eq_left hc1, ite_eq_left hc1]; cases e.symm (σL, σR) j <;> simp [boolSignReal]
            · rw [ite_eq_right hc1, ite_eq_right hc1]; norm_num
        rw [hw_full]
        have hw_split :
            (∏ j : Fin s.length, if (s.length - 1 - j.1) % 2 = r then
              boolSignReal (e.symm (σL, σR) j) else 1) =
            (∏ j : Fin i, if (s.length - 1 - (Fin.castLE hi_s j).1) % 2 = r then
              boolSignReal (e.symm (σL, σR) (Fin.castLE hi_s j)) else 1) *
            (∏ k : Fin (s.length - i),
              if (s.length - 1 - (i + k.1)) % 2 = r then
                boolSignReal (e.symm (σL, σR) ⟨i + k.1, by omega⟩) else 1) := by
          let eIdx : Fin i ⊕ Fin (s.length - i) ≃ Fin s.length :=
            finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hi_s))
          rw [← eIdx.prod_comp, Fintype.prod_sum_type]
          congr 1
        rw [hw_split, mul_right_comm, ← Finset.prod_mul_distrib]
        congr 1
        · have hrev_prod :
              (if (if isT then Even d else ¬ Even d) then
                (tSignWeight (τL σL) : ℝ)
              else
                (sSignWeight (τL σL) : ℝ)) =
              ∏ j : Fin i,
                if j.1 % 2 = (if (if isT then Even d else ¬ Even d) then 0 else 1) then
                  boolSignReal (σL j) else 1 := by
            let rL : ℕ := if (if isT then Even d else ¬ Even d) then 0 else 1
            have h1 :
                (if (if isT then Even d else ¬ Even d) then
                  (tSignWeight (τL σL) : ℝ)
                else
                  (sSignWeight (τL σL) : ℝ)) =
                ∏ k : Fin (s.take i).reverse.length,
                  if ((s.take i).reverse.length - 1 - k.1) % 2 = rL then
                    boolSignReal (τL σL k) else 1 := by
              by_cases hcond : (if isT then Even d else ¬ Even d)
              · simp only [hcond, ↓reduceIte, rL, tSignWeight_def, Rat.cast_prod]
                refine Finset.prod_congr rfl fun k _ ↦ ?_
                by_cases hc : ((s.take i).reverse.length - 1 - k.1) % 2 = rL <;>
                  simp [boolSignReal] <;> split_ifs <;> norm_num
              · simp only [hcond, ↓reduceIte, rL, sSignWeight_def, Rat.cast_prod]
                refine Finset.prod_congr rfl fun k _ ↦ ?_
                by_cases hc : ((s.take i).reverse.length - 1 - k.1) % 2 = rL <;>
                  simp [boolSignReal] <;> split_ifs <;> norm_num
            rw [h1]
            let erev : Fin i ≃ Fin (s.take i).reverse.length :=
              ⟨fun j ↦ ⟨i - 1 - j.1, by omega⟩, fun k ↦ ⟨i - 1 - k.1, by omega⟩,
                fun j ↦ by ext; dsimp only; omega, fun k ↦ by ext; dsimp only; omega⟩
            refine (Fintype.prod_equiv erev _ _ fun j ↦ ?_).symm
            dsimp only [erev, τL, Equiv.coe_fn_mk, rL]
            have hidx : (s.take i).reverse.length - 1 - (i - 1 - j.1) = j.1 := by omega
            have hfin : (⟨i - 1 - (i - 1 - j.1), by omega⟩ : Fin i) = j := by
              ext; dsimp only; omega
            rw [hidx, hfin]
          rw [hrev_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [e, splitSignsEquiv, Equiv.coe_fn_symm_mk]
          simp only [j.2, ↓reduceDIte]
          have hj : j.1 < i := j.2
          have hpar2 :
              (((s.length - 1 - (Fin.castLE hi_s j).1) % 2 = r) ↔
                ¬ (j.1 % 2 =
                  if (if isT then Even d else ¬ Even d) then 0 else 1)) := by
            dsimp only [r, Fin.val_castLE]
            rw [hd_def]
            generalize hd_eq : d = n
            cases isT <;> rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp <;> omega
          by_cases hc1 : (s.length - 1 - (Fin.castLE hi_s j).1) % 2 = r
          · rw [ite_eq_left hc1]
            have hc2 := hpar2.mp hc1
            rw [ite_eq_right (by simpa using hc2)]
            simp only [Fin.val_castLE, j.2, ↓reduceDIte]
            cases σL j <;> simp [boolSignReal]
          · rw [ite_eq_right hc1]
            have hc2 : j.1 % 2 = if (if isT then Even d else ¬ Even d) then 0 else 1 := by tauto
            rw [ite_eq_left (by simpa using hc2), one_mul]
        · have hlen_drop' : (s.drop i).length = s.length - i := List.length_drop
          have hR_prod :
              (if isT then (tSignWeight (τR σR) : ℝ) else (sSignWeight (τR σR) : ℝ)) =
              ∏ k : Fin (s.length - i), if (s.length - i - 1 - k.1) % 2 = r then
                boolSignReal (σR k) else 1 := by
            cases isT <;>
              simp only [Bool.false_eq_true, ↓reduceIte, r, τR, tSignWeight_def, sSignWeight_def,
                Rat.cast_prod] <;>
              refine (Fintype.prod_equiv (finCongr hlen_drop').symm _ _ fun k ↦ ?_).symm <;>
              by_cases hc : (s.length - i - 1 - k.1) % 2 = r <;>
              simp [finCongr_apply, hlen_drop', boolSignReal, hc] <;>
              split_ifs <;> norm_num
          rw [hR_prod]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp only [e, splitSignsEquiv, Equiv.coe_fn_symm_mk]
          have hnot : ¬ (i + k.1 < i) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : s.length - 1 - (i + k.1) = s.length - i - 1 - k.1 := by omega
          have hfin : (⟨i + k.1 - i, by omega⟩ : Fin (s.length - i)) = k := by
            ext; dsimp only; omega
          rw [hsub, hfin]
      rw [hsplit_prod]
      ring
    let erevS : (Fin i → Bool) ≃ (Fin (s.take i).reverse.length → Bool) :=
      ⟨τL, fun τ j ↦ τ ⟨i - 1 - j.1, by omega⟩,
       fun σL ↦ by funext j; dsimp only [τL]; congr 1; ext; dsimp only; omega,
       fun τ ↦ by funext k; dsimp only [τL]; congr 1; ext; dsimp only; omega⟩
    let edropS : (Fin (s.length - i) → Bool) ≃ (Fin (s.drop i).length → Bool) :=
      ⟨τR, fun τ j ↦ τ ⟨j.1, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsumL :
        (∑ σL : Fin i → Bool,
          (if (if isT then Even d else ¬ Even d) then
            (tSignWeight (τL σL) : ℝ)
          else
            (sSignWeight (τL σL) : ℝ)) *
          eulerReg sharp (signedListOfSigns (s.take i).reverse (τL σL))) =
        (2 : ℝ) ^ i *
          (if (if isT then Even d else ¬ Even d) then
            regMultipleT sharp (s.take i).reverse
          else
            regMultipleS sharp (s.take i).reverse) := by
      refine (erevS.sum_comp fun τ ↦
        (if (if isT then Even d else ¬ Even d) then
          (tSignWeight τ : ℝ)
        else
          (sSignWeight τ : ℝ)) *
        eulerReg sharp (signedListOfSigns (s.take i).reverse τ)).trans ?_
      by_cases hcond : (if isT then Even d else ¬ Even d)
      · simp only [hcond, ↓reduceIte, regMultipleT, hlen_rev]
        have h2ne : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
        field_simp [h2ne]
      · simp only [hcond, ↓reduceIte, regMultipleS, hlen_rev]
        have h2ne : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
        field_simp [h2ne]
    have hsumR :
        (∑ σR : Fin (s.length - i) → Bool,
          (if isT then (tSignWeight (τR σR) : ℝ) else (sSignWeight (τR σR) : ℝ)) *
          eulerReg sharp (signedListOfSigns (s.drop i) (τR σR))) =
        (2 : ℝ) ^ (d - i) *
          (if isT then regMultipleT sharp (s.drop i) else regMultipleS sharp (s.drop i)) := by
      refine (edropS.sum_comp fun τ ↦
        (if isT then (tSignWeight τ : ℝ) else (sSignWeight τ : ℝ)) *
        eulerReg sharp (signedListOfSigns (s.drop i) τ)).trans ?_
      cases isT
      · simp only [Bool.false_eq_true, ↓reduceIte, regMultipleS, hlen_drop]
        have h2ne : (2 : ℝ) ^ (d - i) ≠ 0 := pow_ne_zero (d - i) two_ne_zero
        field_simp [h2ne]
      · simp only [↓reduceIte, regMultipleT, hlen_drop]
        have h2ne : (2 : ℝ) ^ (d - i) ≠ 0 := pow_ne_zero (d - i) two_ne_zero
        field_simp [h2ne]
    have hsum_σ :
        (∑ σ : Fin s.length → Bool,
          (((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
            ∏ j : Fin i, boolSignReal (σ ⟨j.1, by have := j.2; omega⟩)) *
          eulerReg sharp ((signedListOfSigns s σ).take i).reverse *
          eulerReg sharp ((signedListOfSigns s σ).drop i)) =
        ((2 : ℝ) ^ i *
          (if (if isT then Even d else ¬ Even d) then
            regMultipleT sharp (s.take i).reverse
          else
            regMultipleS sharp (s.take i).reverse)) *
        ((2 : ℝ) ^ (d - i) *
          (if isT then regMultipleT sharp (s.drop i) else regMultipleS sharp (s.drop i))) := by
      rw [← e.symm.sum_comp fun σ ↦
        (((if isT then tSignWeight σ else sSignWeight σ : ℚ) : ℝ) *
          ∏ j : Fin i, boolSignReal (σ ⟨j.1, by have := j.2; omega⟩)) *
        eulerReg sharp ((signedListOfSigns s σ).take i).reverse *
        eulerReg sharp ((signedListOfSigns s σ).drop i),
        Fintype.sum_prod_type]
      simp_rw [hfactor]
      rw [← Finset.sum_mul_sum, hsumL, hsumR]
    rw [hsum_σ]
    have h2pow : (2 : ℝ) ^ d = (2 : ℝ) ^ i * (2 : ℝ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    rw [h2pow]
    have h2i : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
    have h2di : (2 : ℝ) ^ (d - i) ≠ 0 := pow_ne_zero (d - i) two_ne_zero
    field_simp [h2i, h2di]
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ hinner i),
    Fin.sum_univ_eq_sum_range fun i : ℕ ↦
      ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
        (if (if isT then Even d else ¬ Even d) then
          regMultipleT sharp (s.take i).reverse
        else
          regMultipleS sharp (s.take i).reverse) *
        (if isT then regMultipleT sharp (s.drop i) else regMultipleS sharp (s.drop i))]
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte, symmetricMultipleS, hd_def]
    split_ifs <;> rfl
  · simp only [↓reduceIte, symmetricMultipleT, hd_def]
    split_ifs <;> rfl

/-- **Proposition 2.1 (`prop:fESofTS`, $T$-case, `main.tex` lines 322--348)**: for any
$\mathbb{Q}$-linear map $f_{\mathsf{ES}} : \mathcal{A} \to \mathbb{R} / I$ sending
$\zeta_{\mathcal{A}}(\mathbf{u}) \mapsto \zeta_\sharp^{\mathcal{S}}(\mathbf{u}) \bmod I$, we have
$f_{\mathsf{ES}}(T_{\mathcal{A}}(\mathbf{s})) = T_\sharp^{\mathcal{S}}(\mathbf{s}) \bmod I$ for
all $\mathbf{s} \in \mathbb{N}_+^d$ (both even and odd depths $d$). -/
theorem fES_finiteMultipleT_eq_symmetricMultipleT (sharp : RegularizationType)
    {I : Submodule ℚ ℝ} (fES : KanekoZagierRing →ₗ[ℚ] (ℝ ⧸ I))
    (hfES : ∀ u : List SignedIndex,
      fES (finiteEulerSum u) = Submodule.Quotient.mk (symmetricEulerSum sharp u))
    (s : List ℕ+) :
    fES (finiteMultipleT (s.map PNat.val)) =
      Submodule.Quotient.mk (symmetricMultipleT sharp s) := by
  have hmk : ∀ x : ℝ, Submodule.Quotient.mk (p := I) x = Submodule.mkQ I x := fun _ ↦ rfl
  rw [finiteMultipleT_eq_sum_signs, map_smul, map_sum]
  simp_rw [map_smul, hfES, hmk, ← map_smul, ← map_sum, ← map_smul]
  congr 1
  have h := sum_signWeight_symmetricEulerSum sharp s true
  simp only [↓reduceIte, Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat] at h ⊢
  exact h

/-- **Proposition 2.1 (`prop:fESofTS`, $S$-case, `main.tex` lines 322--348)**: for any
$\mathbb{Q}$-linear map $f_{\mathsf{ES}} : \mathcal{A} \to \mathbb{R} / I$ sending
$\zeta_{\mathcal{A}}(\mathbf{u}) \mapsto \zeta_\sharp^{\mathcal{S}}(\mathbf{u}) \bmod I$, we have
$f_{\mathsf{ES}}(S_{\mathcal{A}}(\mathbf{s})) = S_\sharp^{\mathcal{S}}(\mathbf{s}) \bmod I$ for
all $\mathbf{s} \in \mathbb{N}_+^d$ (both even and odd depths $d$). -/
theorem fES_finiteMultipleS_eq_symmetricMultipleS (sharp : RegularizationType)
    {I : Submodule ℚ ℝ} (fES : KanekoZagierRing →ₗ[ℚ] (ℝ ⧸ I))
    (hfES : ∀ u : List SignedIndex,
      fES (finiteEulerSum u) = Submodule.Quotient.mk (symmetricEulerSum sharp u))
    (s : List ℕ+) :
    fES (finiteMultipleS (s.map PNat.val)) =
      Submodule.Quotient.mk (symmetricMultipleS sharp s) := by
  have hmk : ∀ x : ℝ, Submodule.Quotient.mk (p := I) x = Submodule.mkQ I x := fun _ ↦ rfl
  rw [finiteMultipleS_eq_sum_signs, map_smul, map_sum]
  simp_rw [map_smul, hfES, hmk, ← map_smul, ← map_sum, ← map_smul]
  congr 1
  have h := sum_signWeight_symmetricEulerSum sharp s false
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.smul_def, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat] at h ⊢
  exact h

private lemma weight_signedListOfSigns (s : List ℕ+) (σ : Fin s.length → Bool) :
    SignedIndex.weight (signedListOfSigns s σ) = (s.map PNat.val).sum := by
  induction s with
  | nil => simp [signedListOfSigns_def]
  | cons a rest ih =>
    have hcons : signedListOfSigns (a :: rest) σ =
        (if σ 0 then SignedIndex.neg a else SignedIndex.pos a) ::
          signedListOfSigns rest (fun j ↦ σ j.succ) := by
      rw [signedListOfSigns_def, signedListOfSigns_def]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      cases k <;> simp
    rw [hcons, SignedIndex.weight_cons, ih, List.map_cons, List.sum_cons]
    congr 1
    cases σ 0 <;> simp

/-- Every nonempty positive index list has total weight at least $1$. -/
lemma one_le_sum_map_val_of_ne_nil {s : List ℕ+} (hs : s ≠ []) :
    1 ≤ (s.map PNat.val).sum := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a _ =>
    rw [List.map_cons, List.sum_cons]
    have ha := a.pos
    omega

/-- Every finite multiple $T$-value $T_{\mathcal{A}}(\mathbf{s})$ belongs to
$\mathsf{FES}_{|\mathbf{s}|}$. -/
lemma finiteMultipleT_mem_fesSubspace (s : List ℕ+) :
    finiteMultipleT (s.map PNat.val) ∈ fesSubspace (s.map PNat.val).sum := by
  rw [finiteMultipleT_eq_sum_signs]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_)
  have hmem := finiteEulerSum_mem_fesSubspace (signedListOfSigns s σ)
  rwa [weight_signedListOfSigns s σ] at hmem

/-- Every finite multiple $S$-value $S_{\mathcal{A}}(\mathbf{s})$ belongs to
$\mathsf{FES}_{|\mathbf{s}|}$. -/
lemma finiteMultipleS_mem_fesSubspace (s : List ℕ+) :
    finiteMultipleS (s.map PNat.val) ∈ fesSubspace (s.map PNat.val).sum := by
  rw [finiteMultipleS_eq_sum_signs]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_)
  have hmem := finiteEulerSum_mem_fesSubspace (signedListOfSigns s σ)
  rwa [weight_signedListOfSigns s σ] at hmem

private lemma fES_eq_mk_of_weight {sharp : RegularizationType}
    (fES : ∀ (w : ℕ), 1 ≤ w → fesSubspace w ≃ₗ[ℚ] (esSubspace w ⧸ zetaTwoEsSubmodule w))
    (hfES : ∀ (u : List SignedIndex) (hu : 1 ≤ SignedIndex.weight u),
      ∃ hu_mem : symmetricEulerSum sharp u ∈ esSubspace (SignedIndex.weight u),
        fES (SignedIndex.weight u) hu
            ⟨finiteEulerSum u, finiteEulerSum_mem_fesSubspace u⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp u, hu_mem⟩)
    {w : ℕ} (hw : 1 ≤ w) (u : List SignedIndex) (hu_wt : SignedIndex.weight u = w) :
    ∃ hu_mem : symmetricEulerSum sharp u ∈ esSubspace w,
      fES w hw ⟨finiteEulerSum u, hu_wt ▸ finiteEulerSum_mem_fesSubspace u⟩ =
        Submodule.Quotient.mk ⟨symmetricEulerSum sharp u, hu_mem⟩ := by
  subst hu_wt
  exact hfES u hw

private lemma fES_sum_signs_of_conjecture (sharp : RegularizationType)
    {fES : ∀ (w : ℕ), 1 ≤ w → fesSubspace w ≃ₗ[ℚ] (esSubspace w ⧸ zetaTwoEsSubmodule w)}
    (hfES : ∀ (u : List SignedIndex) (hu : 1 ≤ SignedIndex.weight u),
      ∃ hu_mem : symmetricEulerSum sharp u ∈ esSubspace (SignedIndex.weight u),
        fES (SignedIndex.weight u) hu
            ⟨finiteEulerSum u, finiteEulerSum_mem_fesSubspace u⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp u, hu_mem⟩)
    (isT : Bool) {s : List ℕ+} (hs_ne : s ≠ []) :
    let w := (s.map PNat.val).sum
    let valA : KanekoZagierRing :=
      if isT then finiteMultipleT (s.map PNat.val) else finiteMultipleS (s.map PNat.val)
    let hmemA : valA ∈ fesSubspace w := by
      cases isT <;> simp only [valA, ↓reduceIte, Bool.false_eq_true]
      · exact finiteMultipleS_mem_fesSubspace s
      · exact finiteMultipleT_mem_fesSubspace s
    let valR : ℝ := if isT then symmetricMultipleT sharp s else symmetricMultipleS sharp s
    ∃ hmemR : valR ∈ esSubspace w,
      fES w (one_le_sum_map_val_of_ne_nil hs_ne) ⟨valA, hmemA⟩ =
        Submodule.Quotient.mk ⟨valR, hmemR⟩ := by
  intro w valA hmemA valR
  have hw := one_le_sum_map_val_of_ne_nil hs_ne
  have hσ_fes : ∀ σ : Fin s.length → Bool,
      finiteEulerSum (signedListOfSigns s σ) ∈ fesSubspace w := fun σ ↦ by
    simpa only [w, weight_signedListOfSigns] using
      finiteEulerSum_mem_fesSubspace (signedListOfSigns s σ)
  have hex : ∀ σ : Fin s.length → Bool,
      ∃ hσ : symmetricEulerSum sharp (signedListOfSigns s σ) ∈ esSubspace w,
        fES w hw ⟨finiteEulerSum (signedListOfSigns s σ), hσ_fes σ⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp (signedListOfSigns s σ), hσ⟩ :=
    fun σ ↦ fES_eq_mk_of_weight fES hfES hw (signedListOfSigns s σ) (weight_signedListOfSigns s σ)
  choose hσ_mem hσ_eq using hex
  let wtQ (σ : Fin s.length → Bool) : ℚ := if isT then tSignWeight σ else sSignWeight σ
  let rhsElem : esSubspace w :=
    (1 / (2 : ℚ) ^ s.length) •
      ∑ σ : Fin s.length → Bool,
        wtQ σ • ⟨symmetricEulerSum sharp (signedListOfSigns s σ), hσ_mem σ⟩
  have hvalR_eq : (rhsElem : ℝ) = valR := by
    have hsum := sum_signWeight_symmetricEulerSum sharp s isT
    simp only [rhsElem, Submodule.coe_smul, Submodule.coe_sum, Rat.smul_def,
      Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, wtQ]
    cases isT <;> simpa [valR] using hsum
  have hmemR : valR ∈ esSubspace w := hvalR_eq ▸ rhsElem.2
  refine ⟨hmemR, ?_⟩
  have hlhsElem :
      (⟨valA, hmemA⟩ : fesSubspace w) =
        (1 / (2 : ℚ) ^ s.length) •
          ∑ σ : Fin s.length → Bool,
            wtQ σ • ⟨finiteEulerSum (signedListOfSigns s σ), hσ_fes σ⟩ := by
    apply Subtype.ext
    simp only [valA, wtQ, Submodule.coe_smul, Submodule.coe_sum]
    cases isT
    · simpa using finiteMultipleS_eq_sum_signs s
    · simpa using finiteMultipleT_eq_sum_signs s
  have hmkQ : ∀ x : esSubspace w,
      (Submodule.Quotient.mk x : esSubspace w ⧸ zetaTwoEsSubmodule w) =
        (zetaTwoEsSubmodule w).mkQ x := fun _ ↦ rfl
  rw [hlhsElem, map_smul, map_sum]
  simp_rw [map_smul, hσ_eq, hmkQ, ← map_smul, ← map_sum, ← map_smul]
  congr 1
  exact Subtype.ext hvalR_eq

/-- **Proposition 2.1 (`prop:fESofTS`, Conjecture 1.1 compatibility, $T$-case,
`main.tex` lines 322--348)**: if $f_{\mathsf{ES}}$ witnesses Conjecture 1.1
(`KanekoZagierEulerSumConjecture`), then for every nonempty $\mathbf{s} \in \mathbb{N}_+^d$ of
weight $w = |\mathbf{s}| \ge 1$, $T_\sharp^{\mathcal{S}}(\mathbf{s}) \in \mathsf{ES}_w$ and
$f_{\mathsf{ES}, w}(T_{\mathcal{A}}(\mathbf{s})) =
T_\sharp^{\mathcal{S}}(\mathbf{s}) \bmod \zeta(2)\mathsf{ES}_{w-2}$. -/
theorem fES_finiteMultipleT_eq_symmetricMultipleT_of_conjecture (sharp : RegularizationType)
    {fES : ∀ (w : ℕ), 1 ≤ w → fesSubspace w ≃ₗ[ℚ] (esSubspace w ⧸ zetaTwoEsSubmodule w)}
    (hfES : ∀ (u : List SignedIndex) (hu : 1 ≤ SignedIndex.weight u),
      ∃ hu_mem : symmetricEulerSum sharp u ∈ esSubspace (SignedIndex.weight u),
        fES (SignedIndex.weight u) hu
            ⟨finiteEulerSum u, finiteEulerSum_mem_fesSubspace u⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp u, hu_mem⟩)
    {s : List ℕ+} (hs_ne : s ≠ []) :
    ∃ hs_mem : symmetricMultipleT sharp s ∈ esSubspace (s.map PNat.val).sum,
      fES (s.map PNat.val).sum (one_le_sum_map_val_of_ne_nil hs_ne)
          ⟨finiteMultipleT (s.map PNat.val), finiteMultipleT_mem_fesSubspace s⟩ =
        Submodule.Quotient.mk ⟨symmetricMultipleT sharp s, hs_mem⟩ := by
  simpa using fES_sum_signs_of_conjecture sharp hfES true hs_ne

/-- **Proposition 2.1 (`prop:fESofTS`, Conjecture 1.1 compatibility, $S$-case,
`main.tex` lines 322--348)**: if $f_{\mathsf{ES}}$ witnesses Conjecture 1.1
(`KanekoZagierEulerSumConjecture`), then for every nonempty $\mathbf{s} \in \mathbb{N}_+^d$ of
weight $w = |\mathbf{s}| \ge 1$, $S_\sharp^{\mathcal{S}}(\mathbf{s}) \in \mathsf{ES}_w$ and
$f_{\mathsf{ES}, w}(S_{\mathcal{A}}(\mathbf{s})) =
S_\sharp^{\mathcal{S}}(\mathbf{s}) \bmod \zeta(2)\mathsf{ES}_{w-2}$. -/
theorem fES_finiteMultipleS_eq_symmetricMultipleS_of_conjecture (sharp : RegularizationType)
    {fES : ∀ (w : ℕ), 1 ≤ w → fesSubspace w ≃ₗ[ℚ] (esSubspace w ⧸ zetaTwoEsSubmodule w)}
    (hfES : ∀ (u : List SignedIndex) (hu : 1 ≤ SignedIndex.weight u),
      ∃ hu_mem : symmetricEulerSum sharp u ∈ esSubspace (SignedIndex.weight u),
        fES (SignedIndex.weight u) hu
            ⟨finiteEulerSum u, finiteEulerSum_mem_fesSubspace u⟩ =
          Submodule.Quotient.mk ⟨symmetricEulerSum sharp u, hu_mem⟩)
    {s : List ℕ+} (hs_ne : s ≠ []) :
    ∃ hs_mem : symmetricMultipleS sharp s ∈ esSubspace (s.map PNat.val).sum,
      fES (s.map PNat.val).sum (one_le_sum_map_val_of_ne_nil hs_ne)
          ⟨finiteMultipleS (s.map PNat.val), finiteMultipleS_mem_fesSubspace s⟩ =
        Submodule.Quotient.mk ⟨symmetricMultipleS sharp s, hs_mem⟩ := by
  simpa using fES_sum_signs_of_conjecture sharp hfES false hs_ne

private lemma rev_take_rev_eq_drop {α : Type*} (l : List α) {i : ℕ} (hi : i ≤ l.length) :
    (l.reverse.take i).reverse = l.drop (l.length - i) := by
  have h1 : l.reverse.take i = (l.drop (l.length - i)).reverse := by
    refine List.ext_getElem (by simp [hi]; omega) fun k hk1 hk2 ↦ ?_
    have hk : k < i := by simpa [hi] using hk1
    simp [List.getElem_take, List.getElem_reverse, List.getElem_drop]
    congr 1; omega
  rw [h1, List.reverse_reverse]

private lemma rev_drop_eq_take_rev {α : Type*} (l : List α) (i : ℕ) :
    l.reverse.drop i = (l.take (l.length - i)).reverse := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  have hk : k < l.length - i := by simpa using hk1
  simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take,
    List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  congr 1; omega

private lemma neg_one_pow_drop_sum (s : List ℕ+) (j : ℕ) :
    ((-1 : ℝ) ^ ((s.drop j).map PNat.val).sum) =
      ((-1 : ℝ) ^ (s.map PNat.val).sum) * ((-1 : ℝ) ^ ((s.take j).map PNat.val).sum) := by
  have hsum : ((s.take j).map PNat.val).sum + ((s.drop j).map PNat.val).sum =
      (s.map PNat.val).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  calc
    ((-1 : ℝ) ^ ((s.drop j).map PNat.val).sum)
        = ((-1 : ℝ) ^ (((s.take j).map PNat.val).sum + ((s.drop j).map PNat.val).sum)) *
            ((-1 : ℝ) ^ ((s.take j).map PNat.val).sum) := by
          rw [pow_add]; ring_nf; norm_num
    _ = ((-1 : ℝ) ^ (s.map PNat.val).sum) * ((-1 : ℝ) ^ ((s.take j).map PNat.val).sum) := by
          rw [hsum]

private lemma symmetricMultiple_reverse_sum (A B : List ℕ+ → ℝ) (s : List ℕ+) :
    (∑ i ∈ Finset.range (s.reverse.length + 1),
      ((-1 : ℝ) ^ ((s.reverse.take i).map PNat.val).sum) *
        A (s.reverse.take i).reverse * B (s.reverse.drop i)) =
    ((-1 : ℝ) ^ (s.map PNat.val).sum) *
      ∑ j ∈ Finset.range (s.length + 1),
        ((-1 : ℝ) ^ ((s.take j).map PNat.val).sum) *
          B (s.take j).reverse * A (s.drop j) := by
  rw [List.length_reverse,
    ← Finset.sum_range_reflect (fun i ↦
      ((-1 : ℝ) ^ ((s.reverse.take i).map PNat.val).sum) *
        A (s.reverse.take i).reverse * B (s.reverse.drop i)) (s.length + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ s.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : s.length + 1 - 1 - j = s.length - j := by omega
  have hsub_le : s.length - j ≤ s.length := Nat.sub_le _ _
  have hsub_sub : s.length - (s.length - j) = j := Nat.sub_sub_self hj_le
  rw [hsub, rev_take_rev_eq_drop s hsub_le, rev_drop_eq_take_rev s (s.length - j), hsub_sub]
  have hsum_eq : ((s.reverse.take (s.length - j)).map PNat.val).sum =
      ((s.drop j).map PNat.val).sum := by
    have h1 := congrArg (fun l : List ℕ+ ↦ (l.map PNat.val).sum)
      (rev_take_rev_eq_drop s hsub_le)
    rw [hsub_sub] at h1
    simpa [List.map_reverse, List.sum_reverse] using h1
  rw [hsum_eq, neg_one_pow_drop_sum s j]
  ring

/-- Even-depth reversal for symmetric multiple $T$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 358): $T_\sharp^{\mathcal{S}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} T_\sharp^{\mathcal{S}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is
even. -/
theorem symmetricMultipleT_reverse_of_even (sharp : RegularizationType) {s : List ℕ+}
    (hs : Even s.length) :
    symmetricMultipleT sharp s.reverse =
      ((-1 : ℝ) ^ (s.map PNat.val).sum) * symmetricMultipleT sharp s := by
  have hs_rev : Even s.reverse.length := by simpa using hs
  simp only [symmetricMultipleT, hs, hs_rev, ↓reduceIte]
  exact symmetricMultiple_reverse_sum (regMultipleT sharp) (regMultipleT sharp) s

/-- Even-depth reversal for symmetric multiple $S$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 359): $S_\sharp^{\mathcal{S}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} S_\sharp^{\mathcal{S}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is
even. -/
theorem symmetricMultipleS_reverse_of_even (sharp : RegularizationType) {s : List ℕ+}
    (hs : Even s.length) :
    symmetricMultipleS sharp s.reverse =
      ((-1 : ℝ) ^ (s.map PNat.val).sum) * symmetricMultipleS sharp s := by
  have hs_rev : Even s.reverse.length := by simpa using hs
  simp only [symmetricMultipleS, hs, hs_rev, ↓reduceIte]
  exact symmetricMultiple_reverse_sum (regMultipleS sharp) (regMultipleS sharp) s

/-- Odd-depth reversal for symmetric multiple $T$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 364): $T_\sharp^{\mathcal{S}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} S_\sharp^{\mathcal{S}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is
odd. -/
theorem symmetricMultipleT_reverse_of_odd (sharp : RegularizationType) {s : List ℕ+}
    (hs : Odd s.length) :
    symmetricMultipleT sharp s.reverse =
      ((-1 : ℝ) ^ (s.map PNat.val).sum) * symmetricMultipleS sharp s := by
  have hnot : ¬ Even s.length := Nat.not_even_iff_odd.mpr hs
  have hnot_rev : ¬ Even s.reverse.length := by simpa using hnot
  simp only [symmetricMultipleT, symmetricMultipleS, hnot, hnot_rev, ↓reduceIte]
  exact symmetricMultiple_reverse_sum (regMultipleS sharp) (regMultipleT sharp) s

/-- Odd-depth reversal for symmetric multiple $S$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 365): $S_\sharp^{\mathcal{S}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} T_\sharp^{\mathcal{S}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is
odd. -/
theorem symmetricMultipleS_reverse_of_odd (sharp : RegularizationType) {s : List ℕ+}
    (hs : Odd s.length) :
    symmetricMultipleS sharp s.reverse =
      ((-1 : ℝ) ^ (s.map PNat.val).sum) * symmetricMultipleT sharp s := by
  have hnot : ¬ Even s.length := Nat.not_even_iff_odd.mpr hs
  have hnot_rev : ¬ Even s.reverse.length := by simpa using hnot
  simp only [symmetricMultipleT, symmetricMultipleS, hnot, hnot_rev, ↓reduceIte]
  exact symmetricMultiple_reverse_sum (regMultipleT sharp) (regMultipleS sharp) s

end SymmetricMTV


lemma regMultipleT_def (sharp : RegularizationType) (s : List ℕ+) :
    regMultipleT sharp s = (1 / (2 : ℝ) ^ s.length) *
      ∑ σ : Fin s.length → Bool, (tSignWeight σ : ℝ) * eulerReg sharp (signedListOfSigns s σ) := rfl

lemma regMultipleS_def (sharp : RegularizationType) (s : List ℕ+) :
    regMultipleS sharp s = (1 / (2 : ℝ) ^ s.length) *
      ∑ σ : Fin s.length → Bool, (sSignWeight σ : ℝ) * eulerReg sharp (signedListOfSigns s σ) := rfl

lemma symmetricMultipleT_def (sharp : RegularizationType) (s : List ℕ+) :
    symmetricMultipleT sharp s =
      if Even s.length then
        ∑ i ∈ Finset.range (s.length + 1),
          ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
            regMultipleT sharp (s.take i).reverse * regMultipleT sharp (s.drop i)
      else
        ∑ i ∈ Finset.range (s.length + 1),
          ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
            regMultipleS sharp (s.take i).reverse * regMultipleT sharp (s.drop i) := rfl

lemma symmetricMultipleS_def (sharp : RegularizationType) (s : List ℕ+) :
    symmetricMultipleS sharp s =
      if Even s.length then
        ∑ i ∈ Finset.range (s.length + 1),
          ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
            regMultipleS sharp (s.take i).reverse * regMultipleS sharp (s.drop i)
      else
        ∑ i ∈ Finset.range (s.length + 1),
          ((-1 : ℝ) ^ ((s.take i).map PNat.val).sum) *
            regMultipleT sharp (s.take i).reverse * regMultipleS sharp (s.drop i) := rfl

end Papers.arxiv_2403_18075
