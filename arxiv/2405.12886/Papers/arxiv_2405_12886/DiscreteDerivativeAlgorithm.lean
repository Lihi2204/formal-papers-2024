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

public import Mathlib.Algebra.Group.ForwardDiff
public import Papers.arxiv_2405_12886.Defs
public import Papers.arxiv_2405_12886.NaiveAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12886.DiscreteDerivatives
import Papers.arxiv_2405_12886.MacaulayTheorem

/-!
# Discrete Derivative Recovery Algorithm and Complexity Analysis (Section 4)

This module formalizes Section 4 (`main.tex:149-220`) of `arXiv:2405.12886`:

## Main definitions

- `notConstant`, `diffStep`, `reduceSeq`: **Algorithm 2** (`main.tex:157-176`).
- `subtractBlock`, `isIntegerSeq`, `isZeroSeq`, `discreteDerivativeLoop`,
  `discreteDerivativeRecover`: **Algorithm 3** (`main.tex:177-204`).
- `reduceSeqSubOps`, `subtractBlockCost`, `discreteDerivativeReduceOps`,
  `discreteDerivativeBinomCost`, `discreteDerivativeTotalCost`: exact operation-count and
  binomial-evaluation cost models (`main.tex:219-220`).

## Main results

- `reduceSeq_evalList`, `reduceSeq_evalList_minimal`: exact correctness and minimality of
  Algorithm 2 (`main.tex:162-163, 176`).
- `reduceSeq_rat_not_int`: **Theorem 6** (`main.tex:211-216`).
- `discreteDerivativeRecover_eq_some_iff`: exact soundness and completeness of Algorithm 3
  (`main.tex:179-204`).
- `discreteDerivativeRecover_iff_hilbertPolynomial`: end-to-end decision and recovery equivalence
  combining Algorithm 3 with Macaulay's Theorem 1 (`main.tex:46-48, 179-204`).
- `reduceSeqSubOps_evalList_X`: compiling witness for the fixed-`n` single-call complexity note
  (`main.tex:219`).
- `discreteDerivativeBinomCost_eq_compareCost`, `discreteDerivativeReduceOps_le`,
  `discreteDerivativeBinomCost_le_naiveActualBinomCost`, `discreteDerivativeTotalCost_le`: exact
  binomial conservation and overall worst-case complexity bounds (`main.tex:219-220`).
- `witness_gotzmann_example_2_1`, `witness_gotzmann_example_3_2_2_1`,
  `witness_non_hilbert_negative`, `witness_non_int_poly`: non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2405_12886

open Polynomial fwdDiff

/-! ## Algorithm 2: `notConstant`, `diffStep`, and `reduceSeq` (`main.tex:157-176`) -/

/-- `notConstant v` returns `true` iff `v` has at least two entries and is not constant
(`main.tex:157, 166`; note `main.tex:157` prose accidentally swaps true/false while Algorithm 2
`main.tex:166` uses `notConstant` as the loop guard). -/
def notConstant : List ℚ → Bool
  | [] => false
  | a :: rest => rest.any (· != a)

/-- Characterization of `notConstant v = false`. -/
theorem notConstant_eq_false_iff : ∀ v : List ℚ,
    notConstant v = false ↔ ∀ i j : Fin v.length, v.get i = v.get j
  | [] => by simp [notConstant]
  | a :: rest => by
    simp only [notConstant, Bool.eq_false_iff, ne_eq, List.any_eq_true, bne_iff_ne, not_exists,
      not_and, not_not]
    constructor
    · intro h i j
      have hall : ∀ x ∈ a :: rest, x = a := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · rfl
        · exact h x hrest
      rw [hall _ (List.get_mem _ i), hall _ (List.get_mem _ j)]
    · intro h x hx
      obtain ⟨j, hj⟩ := List.get_of_mem hx
      have h0 := h j.succ 0
      rw [← hj]
      exact h0

/-- Single forward-difference pass `i ↦ v[i + 1] - v[i]` (`main.tex:167-169`). -/
def diffStep : List ℚ → List ℚ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: diffStep (b :: rest)

/-- Length of `diffStep v` is `v.length - 1`. -/
@[simp]
theorem length_diffStep : ∀ v : List ℚ, (diffStep v).length = v.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [diffStep, List.length_cons]
    have ih := length_diffStep (b :: rest)
    simp only [List.length_cons] at ih
    omega

/-- `diffStep` preserves integrality of all entries (`main.tex:215`). -/
theorem diffStep_all_int : ∀ v : List ℚ,
    (∀ q ∈ v, ∃ z : ℤ, q = (z : ℚ)) → ∀ q ∈ diffStep v, ∃ z : ℤ, q = (z : ℚ)
  | [], _, _, hq => by simp [diffStep] at hq
  | [_], _, _, hq => by simp [diffStep] at hq
  | a :: b :: rest, hv, q, hq => by
    simp only [diffStep, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · rcases hv a (List.mem_cons_self ..) with ⟨za, hza⟩
      rcases hv b (List.mem_cons_of_mem a (List.mem_cons_self ..)) with ⟨zb, hzb⟩
      exact ⟨zb - za, by rw [hza, hzb]; push_cast; ring⟩
    · exact diffStep_all_int (b :: rest)
        (fun x hx ↦ hv x (List.mem_cons_of_mem a hx)) q hrest

private theorem getElem_diffStep : ∀ (v : List ℚ) (i : ℕ) (hi : i < (diffStep v).length),
    (diffStep v)[i] = v[i + 1]'(by rw [length_diffStep] at hi; omega) -
      v[i]'(by rw [length_diffStep] at hi; omega)
  | [], _, hi => by simp [diffStep] at hi
  | [_], _, hi => by simp [diffStep] at hi
  | a :: b :: rest, 0, _ => rfl
  | a :: b :: rest, i + 1, hi => by
    simp only [diffStep, List.getElem_cons_succ]
    exact getElem_diffStep (b :: rest) i (by simp only [diffStep, List.length_cons] at hi; omega)

/-- Applying `diffStep` to `evalList p (n + 1)` gives `evalList (p(X + 1) - p) n`. -/
theorem diffStep_evalList (p : ℚ[X]) (n : ℕ) :
    diffStep (evalList p (n + 1)) = evalList (p.comp (X + 1) - p) n := by
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp
  · rw [getElem_diffStep, getElem_evalList, getElem_evalList, getElem_evalList]
    simp [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]

/-- **Algorithm 2** (`main.tex:158-175`): `reduce(p, n)`.
Repeatedly applies `diffStep` while `notConstant v` holds, returning `(m, c)` where `m` is the
number of difference passes applied and `c` is the resulting constant entry `v[0]`. -/
def reduceSeq (v : List ℚ) : ℕ × ℚ :=
  if h : notConstant v then
    let res := reduceSeq (diffStep v)
    (res.1 + 1, res.2)
  else
    (0, v.headD 0)
termination_by v.length
decreasing_by
  cases v with
  | nil => simp [notConstant] at h
  | cons a rest =>
    cases rest with
    | nil => simp [notConstant] at h
    | cons b tl => simp [diffStep]

private theorem reduceSeq_all_int : ∀ (k : ℕ) (v : List ℚ), v.length = k →
    (∀ q ∈ v, ∃ z : ℤ, q = (z : ℚ)) → ∃ z : ℤ, (reduceSeq v).2 = (z : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hvlen hvint
    rw [reduceSeq]
    split_ifs with hnc
    · have hlt : (diffStep v).length < k := by
        cases v with
        | nil => simp [notConstant] at hnc
        | cons a rest =>
          cases rest with
          | nil => simp [notConstant] at hnc
          | cons b tl => simp [diffStep] at hvlen ⊢; omega
      exact ih (diffStep v).length hlt (diffStep v) rfl (diffStep_all_int v hvint)
    · cases v with
      | nil => exact ⟨0, by simp⟩
      | cons a rest => exact hvint a (List.mem_cons_self ..)

/-- **Theorem 6** (`main.tex:211-216`): if `(m, r) = reduceSeq v` has `r ∈ ℚ \ ℤ`, then at least
one entry of `v` lies in `ℚ \ ℤ`. -/
theorem reduceSeq_rat_not_int {v : List ℚ} (h : ¬ ∃ z : ℤ, (reduceSeq v).2 = (z : ℚ)) :
    ∃ q ∈ v, ¬ ∃ z : ℤ, q = (z : ℚ) := by
  by_contra hall
  push Not at hall
  exact h (reduceSeq_all_int v.length v rfl hall)

/-- Exact correctness of **Algorithm 2** (`main.tex:162-163, 176`): for any polynomial `p ∈ ℚ[X]`
with `p.natDegree ≤ n`, `reduceSeq (evalList p n) = (p.natDegree, p.natDegree! * lc(p))`. -/
theorem reduceSeq_evalList : ∀ (d : ℕ) (p : ℚ[X]) (n : ℕ),
    p.natDegree = d → d ≤ n →
      reduceSeq (evalList p n) = (d, (d.factorial : ℚ) * p.leadingCoeff) := by
  intro d
  induction d with
  | zero =>
    intro p n hdeg _
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hev : ∀ k : ℕ, p.eval (k : ℚ) = p.coeff 0 := fun k ↦ by
      rw [hpC, Polynomial.eval_C, Polynomial.coeff_C_zero]
    have hconst : notConstant (evalList p n) = false := by
      rw [notConstant_eq_false_iff]
      intro i j
      simp only [List.get_eq_getElem, getElem_evalList]
      rw [hev i.val, hev j.val]
    rw [reduceSeq]
    simp only [hconst, Bool.false_eq_true, ↓reduceDIte]
    have hhead : (evalList p n).headD 0 = p.eval 0 := by
      have hlen : 0 < (evalList p n).length := by simp
      cases hv : evalList p n with
      | nil => simp [hv] at hlen
      | cons a rest =>
        have h0 := getElem_evalList p n 0 (by simp)
        simpa [hv] using h0
    rw [hhead, hpC, Polynomial.eval_C]
    simp [Polynomial.leadingCoeff]
  | succ d ih =>
    intro p n hdeg hdn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [Nat.add_comm] at hdn ⊢
    have hnc : notConstant (evalList p (n' + 1)) = true := by
      cases h : notConstant (evalList p (n' + 1))
      · exfalso
        have hall := (notConstant_eq_false_iff _).mp h
        have hp_eq : p = C (p.eval 0) := by
          refine eq_of_natDegree_le_of_eval_range_eq (n := n' + 1) (by omega)
            (by rw [Polynomial.natDegree_C]; omega) fun j hj ↦ ?_
          have hjlt : j < (evalList p (n' + 1)).length := by
            rw [length_evalList]; exact Finset.mem_range.mp hj
          have h0lt : 0 < (evalList p (n' + 1)).length := by simp
          have hget := hall ⟨j, hjlt⟩ ⟨0, h0lt⟩
          simp only [List.get_eq_getElem, getElem_evalList] at hget
          simpa [Polynomial.eval_C] using hget
        have hdeg0 : p.natDegree = 0 := by rw [hp_eq, Polynomial.natDegree_C]
        omega
      · rfl
    rw [reduceSeq]
    simp only [hnc, ↓reduceDIte]
    rw [diffStep_evalList]
    have hpos : 0 < p.natDegree := by omega
    obtain ⟨_, hqdeg, hqlc⟩ := comp_add_one_sub_degree_and_leadingCoeff hpos
    have hqdeg' : (p.comp (X + 1) - p).natDegree = d := by omega
    rw [ih (p.comp (X + 1) - p) n' hqdeg' (by omega), hqlc, hdeg]
    simp only [Prod.mk.injEq, true_and]
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Exact minimality of **Algorithm 2** (`main.tex:162-163`): for `p.natDegree ≤ n` and
`(m, c) = reduceSeq (evalList p n)`, `Δ^m p` is the constant sequence `c`, and no strictly smaller
iterate `Δ^k p` (`k < m`) is constant. -/
theorem reduceSeq_evalList_minimal {p : ℚ[X]} {n : ℕ} (hdn : p.natDegree ≤ n) :
    let m := (reduceSeq (evalList p n)).1
    let c := (reduceSeq (evalList p n)).2
    (Δ_[1]^[m] (fun x : ℕ ↦ p.eval (x : ℚ)) = fun _ ↦ c) ∧
      ∀ k < m, ¬ IsConstSeq (Δ_[1]^[k] (fun x : ℕ ↦ p.eval (x : ℚ))) := by
  have hred := reduceSeq_evalList p.natDegree p n rfl hdn
  dsimp only
  rw [hred]
  refine ⟨?_, fun k hk hconst ↦ ?_⟩
  · rw [fwdDiff_iter_natDegree_eval_nat]
    ext x; ring
  · have hzero : Δ_[1]^[k + 1] (fun x : ℕ ↦ p.eval (x : ℚ)) = 0 := by
      rw [Function.iterate_succ_apply']
      exact (fwdDiff_eq_zero_iff_isConstSeq _).mpr hconst
    rcases (isPolySeqDegreeLt_iff _ _).mp
      ((fwdDiff_iter_eq_zero_iff_isPolySeqDegreeLt _ _).mp hzero) with ⟨q, hqdeg, hqeval⟩
    have hpq : p = q := eq_of_eval_nat_eq hqeval
    subst hpq
    by_cases hp0 : p = 0
    · subst hp0; simp at hk
    · rw [Polynomial.degree_eq_natDegree hp0] at hqdeg
      have : p.natDegree < k + 1 := WithBot.coe_lt_coe.mp hqdeg
      omega

/-! ## Algorithm 3: `subtractBlock`, `isIntegerSeq`, and `discreteDerivativeRecover`
(`main.tex:177-204`) -/

/-- Subtracts the Gotzmann block `∑_{i=s}^e choose (x + lamVal - i) (lamVal - 1)` from each entry
`x ∈ {0, ..., v.length - 1}` (`main.tex:177`). -/
def subtractBlock (v : List ℚ) (lamVal s e : ℕ) : List ℚ :=
  (List.finRange v.length).map fun x ↦
    v.get x - ((List.range (e + 1 - s)).map fun j ↦
      ratChoose ((x.val : ℤ) + (lamVal : ℤ) - ((s + j : ℕ) : ℤ)) (lamVal - 1)).sum

/-- Length of `subtractBlock v lamVal s e` equals `v.length`. -/
@[simp]
theorem length_subtractBlock (v : List ℚ) (lamVal s e : ℕ) :
    (subtractBlock v lamVal s e).length = v.length := by
  simp [subtractBlock]

/-- Subtracting a Gotzmann block on `evalList q n` matches polynomial subtraction of
`gotzmannBlock a s r` (`1 ≤ s`, `1 ≤ r`, `e = s + r - 1`, `main.tex:177, 198-199`). -/
theorem subtractBlock_evalList {q : ℚ[X]} {n a s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    subtractBlock (evalList q n) a s (s + r - 1) = evalList (q - gotzmannBlock a s r) n := by
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp
  · have hi : i < (evalList q n).length := by simpa using h2
    have hsub_at : (subtractBlock (evalList q n) a s (s + r - 1))[i] =
        q.eval (i : ℚ) - ((List.range (s + r - 1 + 1 - s)).map fun j ↦
          ratChoose ((i : ℤ) + (a : ℤ) - ((s + j : ℕ) : ℤ)) (a - 1)).sum := by
      simp only [subtractBlock, List.getElem_map, List.getElem_finRange, List.get_eq_getElem,
        getElem_evalList, Fin.val_cast]
    rw [hsub_at, getElem_evalList, Polynomial.eval_sub, gotzmannBlock_eq_sum,
      Polynomial.eval_finsetSum, Fin.sum_univ_def]
    congr 1
    have hlen : s + r - 1 + 1 - s = r := by omega
    rw [hlen]
    have hrange : ∀ (m : ℕ) (f : ℕ → ℚ),
        ((List.range m).map f).sum = ((List.finRange m).map fun j : Fin m ↦ f j.val).sum := by
      intro m f
      congr 1
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ by simp
    rw [hrange]
    change ((List.finRange r).map _).sum =
      ((List.finRange r).map fun j : Fin r ↦ (gotzmannTerm a (s - 1 + j.val)).eval (i : ℚ)).sum
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    rw [ratChoose_eq_eval_binomialPoly, eval_gotzmannTerm]
    congr 1
    have hsj : s - 1 + j.val + 1 = s + j.val := by omega
    rw [hsj]
    push_cast
    ring

/-- `isIntegerSeq v` returns `true` iff every entry of `v` is an integer (`main.tex:178`). -/
def isIntegerSeq (v : List ℚ) : Bool :=
  v.all fun q ↦ q.den == 1

/-- Characterization of `isIntegerSeq v = true`. -/
theorem isIntegerSeq_eq_true_iff (v : List ℚ) :
    isIntegerSeq v = true ↔ ∀ q ∈ v, ∃ z : ℤ, q = (z : ℚ) := by
  simp only [isIntegerSeq, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h q hq
    refine ⟨q.num, ?_⟩
    rw [← Rat.num_div_den q, h q hq]
    simp
  · intro h q hq
    rcases h q hq with ⟨z, rfl⟩
    simp

/-- `isZeroSeq v` returns `true` iff every entry of `v` is `0` (`main.tex:191`). -/
def isZeroSeq (v : List ℚ) : Bool :=
  v.all (· == 0)

/-- Characterization of `isZeroSeq v = true`. -/
theorem isZeroSeq_eq_true_iff (v : List ℚ) :
    isZeroSeq v = true ↔ ∀ q ∈ v, q = 0 := by
  simp [isZeroSeq]

/-- Characterization of `isZeroSeq (evalList q n) = true` when `q.natDegree ≤ n`. -/
theorem isZeroSeq_evalList_iff {q : ℚ[X]} {n : ℕ} (hq : q.natDegree ≤ n) :
    isZeroSeq (evalList q n) = true ↔ q = 0 := by
  rw [isZeroSeq_eq_true_iff]
  constructor
  · intro h
    refine eq_of_natDegree_le_of_eval_range_eq hq (by simp) fun j hj ↦ ?_
    have hjlt : j < (evalList q n).length := by rw [length_evalList]; exact Finset.mem_range.mp hj
    have hmem : (evalList q n)[j] ∈ evalList q n := List.getElem_mem hjlt
    have hev := h _ hmem
    rw [getElem_evalList] at hev
    simpa using hev
  · rintro rfl x hx
    rcases (mem_evalList_iff 0 n x).mp hx with ⟨j, -, rfl⟩
    simp

/-- Fuel-bounded `while` loop of **Algorithm 3** (`main.tex:191-202`).
Starting with `fuel = n + 1` on `evalList p n` (`n = deg(p)`), the polynomial degree strictly
decreases by at least `1` at every iteration, so termination occurs within `≤ n + 1` steps. -/
def discreteDerivativeLoop : ℕ → List ℚ → List ℕ → ℕ → Option (List ℕ)
  | 0, v, acc, _ => if isZeroSeq v then some acc else none
  | fuel + 1, v, acc, s =>
      if isZeroSeq v then
        some acc
      else
        let res := reduceSeq v
        if res.2 ≤ 0 then
          none
        else
          let r : ℕ := res.2.num.toNat
          let lamVal : ℕ := res.1 + 1
          let e : ℕ := s + r - 1
          discreteDerivativeLoop fuel (subtractBlock v lamVal s e)
            (acc ++ List.replicate r lamVal) (s + r)

/-- **Algorithm 3** (`main.tex:179-204`): Discrete Derivative Recovery Algorithm.
Given `p ∈ ℚ[X]`, evaluates `[p(0), ..., p(deg(p))]`, checks integrality via `isIntegerSeq`
(sufficient by Theorem 5), and iterates `reduceSeq` + `subtractBlock` to recover the unique
Gotzmann partition `λ` iff `p` is a Gotzmann polynomial. -/
noncomputable def discreteDerivativeRecover (p : ℚ[X]) : Option (List ℕ) :=
  let n := p.natDegree
  let v := evalList p n
  if !isIntegerSeq v then
    none
  else
    discreteDerivativeLoop (n + 1) v [] 1

private theorem natDegree_sub_gotzmannBlock_lt {q : ℚ[X]} {s r : ℕ}
    (hr : 1 ≤ r)
    (hlc : (q.natDegree.factorial : ℚ) * q.leadingCoeff = (r : ℚ)) :
    q - gotzmannBlock (q.natDegree + 1) s r = 0 ∨
      (q - gotzmannBlock (q.natDegree + 1) s r).natDegree < q.natDegree := by
  set b := gotzmannBlock (q.natDegree + 1) s r
  obtain ⟨_, hbdeg, hblc⟩ :=
    gotzmannBlock_degree_and_leadingCoeff (a := q.natDegree + 1) (s := s) hr
  simp only [Nat.add_sub_cancel] at hbdeg hblc
  have hfac : ((q.natDegree.factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hqlc : q.leadingCoeff = (r : ℚ) * ((q.natDegree.factorial : ℚ)⁻¹) := by
    field_simp at hlc ⊢
    linarith
  by_cases hsub0 : q - b = 0
  · exact Or.inl hsub0
  · right
    have hdeg_le : (q - b).natDegree ≤ q.natDegree := by
      have h1 := Polynomial.natDegree_sub_le q b
      have hbdeg' : b.natDegree = q.natDegree := hbdeg
      omega
    have hcoeff0 : (q - b).coeff q.natDegree = 0 := by
      rw [Polynomial.coeff_sub, ← Polynomial.leadingCoeff,
        show b.coeff q.natDegree = b.leadingCoeff by rw [← hbdeg]; rfl, hqlc, hblc, sub_self]
    refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
    have hne : (q - b).coeff (q - b).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub0
    rw [heq] at hne
    exact hne hcoeff0

private theorem discreteDerivativeLoop_sound :
    ∀ (fuel n : ℕ) (q : ℚ[X]) (acc lam : List ℕ),
      IsIntValuedPoly q →
      q.natDegree ≤ n →
      (q = 0 ∨ q.natDegree < fuel) →
      IsGotzmannPartition acc →
      (∀ a ∈ acc, q = 0 ∨ q.natDegree + 1 < a) →
      discreteDerivativeLoop fuel (evalList q n) acc (acc.length + 1) = some lam →
        IsGotzmannPartition lam ∧ gotzmannPoly lam = gotzmannPoly acc + q := by
  intro fuel
  induction fuel with
  | zero =>
    intro n q acc lam _ hqn hqf hacc _ hloop
    have hq0 : q = 0 := hqf.resolve_right (Nat.not_lt_zero _)
    subst hq0
    have hz : isZeroSeq (evalList 0 n) = true := (isZeroSeq_evalList_iff (by simp)).mpr rfl
    simp only [discreteDerivativeLoop, hz, ↓reduceIte, Option.some.injEq] at hloop
    subst hloop
    exact ⟨hacc, by simp⟩
  | succ fuel ih =>
    intro n q acc lam hqint hqn hqf hacc hbound hloop
    simp only [discreteDerivativeLoop] at hloop
    by_cases hq0 : q = 0
    · subst hq0
      have hz : isZeroSeq (evalList 0 n) = true := (isZeroSeq_evalList_iff (by simp)).mpr rfl
      simp only [hz, ↓reduceIte, Option.some.injEq] at hloop
      subst hloop
      exact ⟨hacc, by simp⟩
    · have hz : isZeroSeq (evalList q n) = false := by
        cases h : isZeroSeq (evalList q n)
        · rfl
        · exact absurd ((isZeroSeq_evalList_iff hqn).mp h) hq0
      simp only [hz, Bool.false_eq_true, ↓reduceIte] at hloop
      have hred := reduceSeq_evalList q.natDegree q n rfl hqn
      rw [hred] at hloop
      dsimp only at hloop
      by_cases hle0 : (q.natDegree.factorial : ℚ) * q.leadingCoeff ≤ 0
      · simp [hle0] at hloop
      · simp only [hle0, ↓reduceIte] at hloop
        have hpos_r : 0 < (q.natDegree.factorial : ℚ) * q.leadingCoeff := lt_of_not_ge hle0
        have hint_v : ∀ x ∈ evalList q n, ∃ z : ℤ, x = (z : ℚ) := by
          intro x hx
          rcases (mem_evalList_iff q n x).mp hx with ⟨j, -, rfl⟩
          exact (isIntValuedPoly_iff q).mp hqint (j : ℤ)
        have hr_int : ∃ z : ℤ, (q.natDegree.factorial : ℚ) * q.leadingCoeff = (z : ℚ) := by
          have := reduceSeq_all_int (evalList q n).length (evalList q n) rfl hint_v
          rwa [hred] at this
        rcases hr_int with ⟨z, hz_eq⟩
        have hz_pos : 0 < z := by
          have : (0 : ℚ) < (z : ℚ) := by rwa [← hz_eq]
          exact_mod_cast this
        set r : ℕ := ((q.natDegree.factorial : ℚ) * q.leadingCoeff).num.toNat
        have hr_eq : r = z.toNat := by simp [r, hz_eq]
        have hr_cast : (r : ℚ) = (q.natDegree.factorial : ℚ) * q.leadingCoeff := by
          rw [hr_eq, hz_eq]
          have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
          exact_mod_cast this
        have hr_pos : 1 ≤ r := by omega
        set a := q.natDegree + 1
        set q' := q - gotzmannBlock a (acc.length + 1) r
        have hsub : subtractBlock (evalList q n) a (acc.length + 1) (acc.length + 1 + r - 1) =
            evalList q' n :=
          subtractBlock_evalList (by omega) hr_pos
        rw [hsub] at hloop
        have hdrop : q' = 0 ∨ q'.natDegree < q.natDegree :=
          natDegree_sub_gotzmannBlock_lt (s := acc.length + 1) hr_pos hr_cast.symm
        have hq'_int : IsIntValuedPoly q' := hqint.sub (isIntValuedPoly_gotzmannBlock a _ r)
        have hq'_n : q'.natDegree ≤ n := by
          rcases hdrop with h0 | hlt
          · rw [h0]; simp
          · omega
        have hq'_f : q' = 0 ∨ q'.natDegree < fuel := by
          rcases hdrop with h0 | hlt
          · exact Or.inl h0
          · rcases hqf with h0' | hlt'
            · exact absurd h0' hq0
            · exact Or.inr (by omega)
        have hacc' : IsGotzmannPartition (acc ++ List.replicate r a) := by
          have haccG := (isGotzmannPartition_iff acc).mp hacc
          refine (isGotzmannPartition_iff _).mpr ⟨?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨haccG.1, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
            rw [List.eq_of_mem_replicate hy]
            rcases hbound x hx with h0' | hlt'
            · exact absurd h0' hq0
            · omega
          · intro x hx
            rcases List.mem_append.mp hx with hx₁ | hx₂
            · exact haccG.2 x hx₁
            · rw [List.eq_of_mem_replicate hx₂]; omega
        have hbound' : ∀ x ∈ acc ++ List.replicate r a, q' = 0 ∨ q'.natDegree + 1 < x := by
          intro x hx
          rcases hdrop with h0 | hlt
          · exact Or.inl h0
          · right
            rcases List.mem_append.mp hx with hx₁ | hx₂
            · rcases hbound x hx₁ with h0' | hlt'
              · exact absurd h0' hq0
              · omega
            · rw [List.eq_of_mem_replicate hx₂]; omega
        have hlen_eq : acc.length + 1 + r = (acc ++ List.replicate r a).length + 1 := by
          simp; omega
        rw [hlen_eq] at hloop
        obtain ⟨hlamG, hpoly⟩ := ih n q' (acc ++ List.replicate r a) lam hq'_int hq'_n hq'_f
          hacc' hbound' hloop
        refine ⟨hlamG, ?_⟩
        rw [hpoly, gotzmannPoly_append_replicate]
        simp only [q']
        ring

private theorem discreteDerivativeLoop_complete :
    ∀ (fuel n : ℕ) (acc tl : List ℕ),
      IsGotzmannPartition (acc ++ tl) →
      (∀ a ∈ acc, ∀ b ∈ tl, b < a) →
      let q := gotzmannPoly (acc ++ tl) - gotzmannPoly acc
      q.natDegree ≤ n →
      (q = 0 ∨ q.natDegree < fuel) →
      discreteDerivativeLoop fuel (evalList q n) acc (acc.length + 1) = some (acc ++ tl) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n acc tl hG _ q _ hqf
    have hq0 : q = 0 := hqf.resolve_right (Nat.not_lt_zero _)
    have htl0 : tl = [] := by
      have heq : gotzmannPoly (acc ++ tl) = gotzmannPoly acc := sub_eq_zero.mp hq0
      have haccG : IsGotzmannPartition acc := by
        have h' := (isGotzmannPartition_iff _).mp hG
        exact (isGotzmannPartition_iff acc).mpr ⟨(List.pairwise_append.mp h'.1).1,
          fun x hx ↦ h'.2 x (List.mem_append_left tl hx)⟩
      have hlist := gotzmannPoly_injective hG haccG heq
      have hlen : acc.length + tl.length = acc.length := by
        have := congrArg List.length hlist
        simpa using this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst htl0
    have hz : isZeroSeq (evalList q n) = true := (isZeroSeq_evalList_iff (by simp [hq0])).mpr hq0
    simp [discreteDerivativeLoop, hz]
  | succ fuel ih =>
    intro n acc tl hG hsep q hqn hqf
    simp only [discreteDerivativeLoop]
    cases tl with
    | nil =>
      have hq0 : q = 0 := by simp [q]
      have hz : isZeroSeq (evalList q n) = true := (isZeroSeq_evalList_iff hqn).mpr hq0
      simp [hz]
    | cons a rest =>
      have htlG : IsGotzmannPartition (a :: rest) := by
        have h' := (isGotzmannPartition_iff _).mp hG
        exact (isGotzmannPartition_iff _).mpr ⟨(List.pairwise_append.mp h'.1).2.1,
          fun x hx ↦ h'.2 x (List.mem_append_right acc hx)⟩
      obtain ⟨tl', htl_eq, hr_pos, htl'_G, htl'_lt⟩ :=
        isGotzmannPartition_split_head htlG (List.cons_ne_nil a rest)
      simp only [List.head_cons] at htl_eq hr_pos htl'_lt
      set r := (a :: rest).count a
      have ha_pos : 1 ≤ a := ((isGotzmannPartition_iff _).mp htlG).2 a (List.mem_cons_self ..)
      -- Decompose `q = gotzmannBlock a (acc.length + 1) r + q'`.
      set acc' := acc ++ List.replicate r a
      set q' := gotzmannPoly (acc' ++ tl') - gotzmannPoly acc'
      have hlist_eq : acc ++ (a :: rest) = acc' ++ tl' := by
        simp [acc', htl_eq, List.append_assoc]
      have hq_split : q = gotzmannBlock a (acc.length + 1) r + q' := by
        simp only [q, q', acc', hlist_eq, gotzmannPoly_append_replicate]
        ring
      have hq'_deg_lt : q' = 0 ∨ q'.natDegree < a - 1 := by
        by_cases hq'0 : q' = 0
        · exact Or.inl hq'0
        · right
          have hq'_sum : q' = ∑ j : Fin tl'.length,
              gotzmannTerm (tl'.get j) (acc'.length + j.val) := by
            simp only [q', gotzmannPoly_append, add_sub_cancel_left]
          rw [hq'_sum]
          have hle : (∑ j : Fin tl'.length,
              gotzmannTerm (tl'.get j) (acc'.length + j.val)).natDegree ≤ a - 2 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
            rw [natDegree_gotzmannTerm]
            have hlt_a := htl'_lt (tl'.get j) (List.get_mem _ _)
            omega
          have htl'_ne : tl' ≠ [] := by
            intro hnil; subst hnil; simp [q'] at hq'0
          have h1 : 1 ≤ tl'.head htl'_ne :=
            ((isGotzmannPartition_iff tl').mp htl'_G).2 _ (List.head_mem htl'_ne)
          have h2 : tl'.head htl'_ne < a := htl'_lt _ (List.head_mem htl'_ne)
          omega
      obtain ⟨hb_ne, hb_deg, hb_lc⟩ :=
        gotzmannBlock_degree_and_leadingCoeff (a := a) (s := acc.length + 1) hr_pos
      have hq_ne : q ≠ 0 := by
        rw [hq_split]
        intro h0
        have hba : gotzmannBlock a (acc.length + 1) r = -q' := eq_neg_of_add_eq_zero_left h0
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, neg_zero] at hba; exact hb_ne hba
        · have : (gotzmannBlock a (acc.length + 1) r).natDegree = q'.natDegree := by
            rw [hba, Polynomial.natDegree_neg]
          omega
      have hq_deg : q.natDegree = a - 1 := by
        rw [hq_split]
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, add_zero, hb_deg]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hb_deg]
      have hq_lc : q.leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
        rw [hq_split]
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, add_zero, hb_lc]
        · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
          · exact hb_lc
          · by_cases hq'0 : q' = 0
            · rw [hq'0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_ne]
              exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hb_ne, hb_deg]
              exact WithBot.coe_lt_coe.mpr hlt
      have hz : isZeroSeq (evalList q n) = false := by
        cases h : isZeroSeq (evalList q n)
        · rfl
        · exact absurd ((isZeroSeq_evalList_iff hqn).mp h) hq_ne
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hred := reduceSeq_evalList q.natDegree q n rfl hqn
      rw [hred, hq_deg, hq_lc]
      have hfac : (((a - 1).factorial : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hprod : ((a - 1).factorial : ℚ) * ((r : ℚ) * (((a - 1).factorial : ℚ)⁻¹)) = (r : ℚ) := by
        field_simp
      rw [hprod]
      have hnot_le : ¬ ((r : ℚ) ≤ 0) := by
        have : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos
        linarith
      simp only [hnot_le, ↓reduceIte]
      have htoNat : ((r : ℚ).num).toNat = r := by simp
      have ha_eq : a - 1 + 1 = a := by omega
      rw [htoNat, ha_eq]
      have hsub : subtractBlock (evalList q n) a (acc.length + 1) (acc.length + 1 + r - 1) =
          evalList q' n := by
        rw [subtractBlock_evalList (by omega) hr_pos]
        congr 1
        rw [hq_split]
        ring
      rw [hsub]
      have hlen_eq : acc.length + 1 + r = acc'.length + 1 := by simp [acc']; omega
      rw [hlen_eq, hlist_eq]
      have hsep' : ∀ x ∈ acc', ∀ y ∈ tl', y < x := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact hsep x hx₁ y (by rw [htl_eq]; exact List.mem_append_right _ hy)
        · rw [List.eq_of_mem_replicate hx₂]; exact htl'_lt y hy
      have hq'_n : q'.natDegree ≤ n := by
        rcases hq'_deg_lt with h0 | hlt
        · simp [h0]
        · omega
      have hq'_f : q' = 0 ∨ q'.natDegree < fuel := by
        rcases hq'_deg_lt with h0 | hlt
        · exact Or.inl h0
        · rcases hqf with h0' | hlt'
          · exact absurd h0' hq_ne
          · exact Or.inr (by omega)
      exact ih n acc' tl' (hlist_eq ▸ hG) hsep' hq'_n hq'_f

/-- **Exact correctness of Algorithm 3** (`main.tex:179-204`):
`discreteDerivativeRecover p = some lam` if and only if `lam` is a valid Gotzmann partition
and `p = gotzmannPoly lam`. -/
theorem discreteDerivativeRecover_eq_some_iff (p : ℚ[X]) (lam : List ℕ) :
    discreteDerivativeRecover p = some lam ↔ IsGotzmannPartition lam ∧ p = gotzmannPoly lam := by
  constructor
  · intro h
    rw [discreteDerivativeRecover] at h
    by_cases hint : isIntegerSeq (evalList p p.natDegree) = true
    · simp only [hint, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hvals := (isIntegerSeq_eq_true_iff _).mp hint
      have hp_int : IsIntValuedPoly p := by
        refine (isIntValuedPoly_iff_consecutive_at le_rfl 0).mpr fun j hj ↦ ?_
        have hjlt : j < (evalList p p.natDegree).length := by
          rw [length_evalList]; exact Finset.mem_range.mp hj
        have hmem := hvals _ (List.getElem_mem hjlt)
        rw [getElem_evalList] at hmem
        simpa using hmem
      obtain ⟨hlamG, hpoly⟩ := discreteDerivativeLoop_sound (p.natDegree + 1) p.natDegree p [] lam
        hp_int le_rfl (Or.inr (Nat.lt_succ_self _)) isGotzmannPartition_nil (by simp) h
      exact ⟨hlamG, by simpa using hpoly.symm⟩
    · have hf : isIntegerSeq (evalList p p.natDegree) = false := Bool.eq_false_iff.mpr hint
      simp [hf] at h
  · rintro ⟨hlamG, rfl⟩
    rw [discreteDerivativeRecover]
    have hint : isIntegerSeq (evalList (gotzmannPoly lam) (gotzmannPoly lam).natDegree) = true := by
      rw [isIntegerSeq_eq_true_iff]
      intro x hx
      rcases (mem_evalList_iff _ _ x).mp hx with ⟨j, -, rfl⟩
      exact (isIntValuedPoly_iff _).mp (isIntValuedPoly_gotzmannPoly lam) (j : ℤ)
    simp only [hint, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcomp := discreteDerivativeLoop_complete ((gotzmannPoly lam).natDegree + 1)
      (gotzmannPoly lam).natDegree [] lam (by simpa using hlamG) (by simp)
      (by simp) (Or.inr (by simp))
    simpa using hcomp

/-- **End-to-end decision and recovery equivalence** (`main.tex:46-48, 179-204`):
combining Macaulay's Theorem 1 with Algorithm 3, `p ∈ ℚ[X]` is the Hilbert polynomial of a nonzero
homogeneous ideal in `ℂ[x₀, ..., x_n]` iff `discreteDerivativeRecover p` returns `some lam` with
all parts `≤ n`. -/
theorem discreteDerivativeRecover_iff_hilbertPolynomial (n : ℕ) (p : ℚ[X]) :
    (∃ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
        IsHomogeneousIdeal n I ∧ I ≠ ⊥ ∧ HasHilbertPolynomial n I p) ↔
      ∃ lam : List ℕ, discreteDerivativeRecover p = some lam ∧ ∀ a ∈ lam, a ≤ n := by
  rw [macaulay_hilbertPolynomial_iff]
  constructor
  · rintro ⟨lam, hlam_le, rfl⟩
    have h' := (isGotzmannPartitionLe_iff n lam).mp hlam_le
    exact ⟨lam, (discreteDerivativeRecover_eq_some_iff _ _).mpr ⟨h'.1, rfl⟩, h'.2⟩
  · rintro ⟨lam, hrec, hle⟩
    rcases (discreteDerivativeRecover_eq_some_iff p lam).mp hrec with ⟨hlamG, rfl⟩
    exact ⟨lam, (isGotzmannPartitionLe_iff n lam).mpr ⟨hlamG, hle⟩, rfl⟩

/-! ## Complexity Analysis of Algorithms 2 & 3 (`main.tex:219-220`) -/

/-- Exact number of elementary subtractions executed by Algorithm 2 (`reduceSeq v`)
(`main.tex:167-169, 219`). -/
def reduceSeqSubOps (v : List ℚ) : ℕ :=
  if h : notConstant v then
    (v.length - 1) + reduceSeqSubOps (diffStep v)
  else
    0
termination_by v.length
decreasing_by
  cases v with
  | nil => simp [notConstant] at h
  | cons a rest =>
    cases rest with
    | nil => simp [notConstant] at h
    | cons b tl => simp [diffStep]

/-- Exact subtraction count of `reduceSeq (evalList p n)` for `p.natDegree = d ≤ n`:
`∑ j ∈ Finset.range d, (n - j)`. -/
theorem reduceSeqSubOps_evalList : ∀ (d : ℕ) (p : ℚ[X]) (n : ℕ),
    p.natDegree = d → d ≤ n →
      reduceSeqSubOps (evalList p n) = ∑ j ∈ Finset.range d, (n - j) := by
  intro d
  induction d with
  | zero =>
    intro p n hdeg _
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hev : ∀ k : ℕ, p.eval (k : ℚ) = p.coeff 0 := fun k ↦ by
      rw [hpC, Polynomial.eval_C, Polynomial.coeff_C_zero]
    have hconst : notConstant (evalList p n) = false := by
      rw [notConstant_eq_false_iff]
      intro i j
      simp only [List.get_eq_getElem, getElem_evalList]
      rw [hev i.val, hev j.val]
    rw [reduceSeqSubOps]
    simp only [hconst, Bool.false_eq_true, ↓reduceDIte]
    simp
  | succ d ih =>
    intro p n hdeg hdn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [Nat.add_comm] at hdn ⊢
    have hnc : notConstant (evalList p (n' + 1)) = true := by
      cases h : notConstant (evalList p (n' + 1))
      · exfalso
        have hall := (notConstant_eq_false_iff _).mp h
        have hp_eq : p = C (p.eval 0) := by
          refine eq_of_natDegree_le_of_eval_range_eq (n := n' + 1) (by omega)
            (by rw [Polynomial.natDegree_C]; omega) fun j hj ↦ ?_
          have hjlt : j < (evalList p (n' + 1)).length := by
            rw [length_evalList]; exact Finset.mem_range.mp hj
          have h0lt : 0 < (evalList p (n' + 1)).length := by simp
          have hget := hall ⟨j, hjlt⟩ ⟨0, h0lt⟩
          simp only [List.get_eq_getElem, getElem_evalList] at hget
          simpa [Polynomial.eval_C] using hget
        have hdeg0 : p.natDegree = 0 := by rw [hp_eq, Polynomial.natDegree_C]
        omega
      · rfl
    rw [reduceSeqSubOps]
    simp only [hnc, ↓reduceDIte]
    rw [diffStep_evalList, length_evalList, Nat.add_sub_cancel]
    have hpos : 0 < p.natDegree := by omega
    obtain ⟨_, hqdeg, _⟩ := comp_add_one_sub_degree_and_leadingCoeff hpos
    rw [ih (p.comp (X + 1) - p) n' (by omega) (by omega), Finset.sum_range_succ']
    simp [Nat.add_comm]

/-- **Single-call fixed-`n` complexity witness (`main.tex:219`)**:
when `reduceSeq` is called on a linear polynomial `X` (`deg = 1`) sampled on `0, ..., n`
(`n ≥ 1`), it performs exactly `n` subtractions (so a single call with fixed `n` scales as
`Θ((deg(p*) + 1)(n + 1))`, not `O(deg(p*)^2)` individually, though the total across the outer
loop still satisfies the paper's `O(∑_{k=1}^{deg(p)+1} k^2)` bound). -/
theorem reduceSeqSubOps_evalList_X {n : ℕ} (hn : 1 ≤ n) :
    reduceSeqSubOps (evalList (X : ℚ[X]) n) = n := by
  rw [reduceSeqSubOps_evalList 1 X n Polynomial.natDegree_X hn]
  simp

/-- Exact binomial-coefficient cost of `subtractBlock v lamVal s e` on a vector of length `n + 1`
(`main.tex:219`): `∑_{x=0}^n ∑_{i=s}^e cb (x + lamVal - i) (lamVal - 1)`. -/
def subtractBlockCost (cb : ℤ → ℕ → ℕ) (n lamVal s e : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (n + 1),
    ∑ i ∈ Finset.Icc s e,
      cb ((x : ℤ) + (lamVal : ℤ) - (i : ℤ)) (lamVal - 1)

/-- Appending a Gotzmann block of `r` copies of `a` adds
`subtractBlockCost cb n a (|acc| + 1) (|acc| + r)` to `compareCost cb n acc`. -/
theorem compareCost_append_replicate (cb : ℤ → ℕ → ℕ) (n : ℕ) (acc : List ℕ) (a r : ℕ) :
    compareCost cb n (acc ++ List.replicate r a) =
      compareCost cb n acc + subtractBlockCost cb n a (acc.length + 1) (acc.length + r) := by
  simp only [compareCost_eq_sum, subtractBlockCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hlen : (acc ++ List.replicate r a).length = acc.length + r := by simp
  rw [show (∑ i : Fin (acc ++ List.replicate r a).length,
      cb ((x : ℤ) + ((acc ++ List.replicate r a).get i : ℤ) - ((i.val + 1 : ℕ) : ℤ))
        ((acc ++ List.replicate r a).get i - 1)) =
      ∑ i : Fin (acc.length + r),
        cb ((x : ℤ) + ((acc ++ List.replicate r a).get (Fin.cast hlen.symm i) : ℤ) -
          ((i.val + 1 : ℕ) : ℤ))
          ((acc ++ List.replicate r a).get (Fin.cast hlen.symm i) - 1) from
    Fintype.sum_equiv (finCongr hlen) _ _ (fun i ↦ by simp)]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castAdd, List.get_eq_getElem, List.getElem_append_left]
  · refine Finset.sum_bij (fun j _ ↦ acc.length + 1 + j.val) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by omega)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨⟨i - (acc.length + 1), by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      have hget : (acc ++ List.replicate r a).get
          (Fin.cast hlen.symm (Fin.natAdd acc.length j)) = a := by
        simp [Fin.natAdd, List.get_eq_getElem, List.getElem_append_right]
      simp only [hget, Fin.val_natAdd]
      congr 1
      have : acc.length + j.val + 1 = acc.length + 1 + j.val := by omega
      rw [this]

/-- Exact `reduceSeq` subtraction count and binomial-evaluation cost accumulated across the
iterations of `discreteDerivativeLoop` (`main.tex:219-220`). -/
def discreteDerivativeLoopCost (cb : ℤ → ℕ → ℕ) : ℕ → List ℚ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | fuel + 1, v, s =>
      if isZeroSeq v then
        (0, 0)
      else
        let res := reduceSeq v
        let ops := reduceSeqSubOps v
        if res.2 ≤ 0 then
          (ops, 0)
        else
          let r : ℕ := res.2.num.toNat
          let lamVal : ℕ := res.1 + 1
          let e : ℕ := s + r - 1
          let bcost := subtractBlockCost cb (v.length - 1) lamVal s e
          let rest := discreteDerivativeLoopCost cb fuel (subtractBlock v lamVal s e) (s + r)
          (ops + rest.1, bcost + rest.2)

/-- Total `reduceSeq` subtraction operations executed by Algorithm 3 on `p`. -/
noncomputable def discreteDerivativeReduceOps (p : ℚ[X]) : ℕ :=
  let v := evalList p p.natDegree
  if !isIntegerSeq v then 0 else (discreteDerivativeLoopCost (fun _ _ ↦ 0) (p.natDegree + 1) v 1).1

/-- Total binomial-coefficient evaluation cost executed by Algorithm 3 on `p` under `cb`. -/
noncomputable def discreteDerivativeBinomCost (cb : ℤ → ℕ → ℕ) (p : ℚ[X]) : ℕ :=
  let v := evalList p p.natDegree
  if !isIntegerSeq v then 0 else (discreteDerivativeLoopCost cb (p.natDegree + 1) v 1).2

/-- Total cost (reduce operations + binomial evaluations) of Algorithm 3 on `p`. -/
noncomputable def discreteDerivativeTotalCost (cb : ℤ → ℕ → ℕ) (p : ℚ[X]) : ℕ :=
  discreteDerivativeReduceOps p + discreteDerivativeBinomCost cb p

private theorem discreteDerivativeLoopCost_fst_indep (cb₁ cb₂ : ℤ → ℕ → ℕ) :
    ∀ (fuel : ℕ) (v : List ℚ) (s : ℕ),
      (discreteDerivativeLoopCost cb₁ fuel v s).1 = (discreteDerivativeLoopCost cb₂ fuel v s).1
  | 0, _, _ => rfl
  | fuel + 1, v, s => by
    simp only [discreteDerivativeLoopCost]
    split_ifs
    · rfl
    · rfl
    · dsimp only
      congr 1
      exact discreteDerivativeLoopCost_fst_indep cb₁ cb₂ fuel _ _

private theorem discreteDerivativeLoopCost_reduce_le :
    ∀ (fuel n : ℕ) (q : ℚ[X]) (s : ℕ),
      IsIntValuedPoly q →
      q.natDegree ≤ n →
      (q = 0 ∨ q.natDegree < fuel) →
      1 ≤ s →
      (discreteDerivativeLoopCost (fun _ _ ↦ 0) fuel (evalList q n) s).1 ≤
        ∑ d ∈ Finset.range fuel, d * n := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _
    simp [discreteDerivativeLoopCost]
  | succ fuel ih =>
    intro n q s hqint hqn hqf hs
    simp only [discreteDerivativeLoopCost]
    by_cases hq0 : q = 0
    · subst hq0
      have hz : isZeroSeq (evalList 0 n) = true := (isZeroSeq_evalList_iff (by simp)).mpr rfl
      simp [hz]
    · have hz : isZeroSeq (evalList q n) = false := by
        cases h : isZeroSeq (evalList q n)
        · rfl
        · exact absurd ((isZeroSeq_evalList_iff hqn).mp h) hq0
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hred := reduceSeq_evalList q.natDegree q n rfl hqn
      have hops : reduceSeqSubOps (evalList q n) ≤ q.natDegree * n := by
        rw [reduceSeqSubOps_evalList q.natDegree q n rfl hqn]
        calc ∑ j ∈ Finset.range q.natDegree, (n - j)
            ≤ ∑ _j ∈ Finset.range q.natDegree, n := Finset.sum_le_sum fun j _ ↦ Nat.sub_le n j
          _ = q.natDegree * n := by simp
      have hqdeg_le : q.natDegree ≤ fuel := by
        rcases hqf with h0 | hlt
        · exact absurd h0 hq0
        · omega
      rw [hred]
      dsimp only
      by_cases hle0 : (q.natDegree.factorial : ℚ) * q.leadingCoeff ≤ 0
      · simp only [hle0, ↓reduceIte]
        rw [Finset.sum_range_succ]
        have h1 : q.natDegree * n ≤ fuel * n := Nat.mul_le_mul_right n hqdeg_le
        omega
      · simp only [hle0, ↓reduceIte]
        have hint_v : ∀ x ∈ evalList q n, ∃ z : ℤ, x = (z : ℚ) := by
          intro x hx
          rcases (mem_evalList_iff q n x).mp hx with ⟨j, -, rfl⟩
          exact (isIntValuedPoly_iff q).mp hqint (j : ℤ)
        have hr_int : ∃ z : ℤ, (q.natDegree.factorial : ℚ) * q.leadingCoeff = (z : ℚ) := by
          have := reduceSeq_all_int (evalList q n).length (evalList q n) rfl hint_v
          rwa [hred] at this
        rcases hr_int with ⟨z, hz_eq⟩
        have hz_pos : 0 < z := by
          have : (0 : ℚ) < (z : ℚ) := by rw [← hz_eq]; exact lt_of_not_ge hle0
          exact_mod_cast this
        set r : ℕ := ((q.natDegree.factorial : ℚ) * q.leadingCoeff).num.toNat
        have hr_eq : r = z.toNat := by simp [r, hz_eq]
        have hr_cast : (r : ℚ) = (q.natDegree.factorial : ℚ) * q.leadingCoeff := by
          rw [hr_eq, hz_eq]
          have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
          exact_mod_cast this
        have hr_pos : 1 ≤ r := by omega
        set q' := q - gotzmannBlock (q.natDegree + 1) s r
        have hsub : subtractBlock (evalList q n) (q.natDegree + 1) s (s + r - 1) =
            evalList q' n := subtractBlock_evalList hs hr_pos
        rw [hsub]
        have hdrop : q' = 0 ∨ q'.natDegree < q.natDegree :=
          natDegree_sub_gotzmannBlock_lt (s := s) hr_pos hr_cast.symm
        have hq'_int : IsIntValuedPoly q' := hqint.sub (isIntValuedPoly_gotzmannBlock _ _ _)
        have hq'_n : q'.natDegree ≤ n := by
          rcases hdrop with h0 | hlt
          · rw [h0]; simp
          · omega
        have hq'_f : q' = 0 ∨ q'.natDegree < fuel := by
          rcases hdrop with h0 | hlt
          · exact Or.inl h0
          · exact Or.inr (by omega)
        have hrec := ih n q' (s + r) hq'_int hq'_n hq'_f (by omega)
        rw [Finset.sum_range_succ]
        have h1 : q.natDegree * n ≤ fuel * n := Nat.mul_le_mul_right n hqdeg_le
        omega

private theorem sum_range_mul_le_two_sum_sq (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), d * n ≤ 2 * ∑ k ∈ Finset.Icc 1 (n + 1), k ^ 2 := by
  have h2 : ∀ m : ℕ, 6 * (∑ k ∈ Finset.Icc 1 (m + 1), k ^ 2) =
      (m + 1) * (m + 2) * (2 * m + 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have h1 : ∀ m : ℕ, 2 * (∑ d ∈ Finset.range (m + 1), d) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hlhs : 2 * (∑ d ∈ Finset.range (n + 1), d * n) = n * (n + 1) * n := by
    rw [← Finset.sum_mul, ← mul_assoc, h1 n]
  have hrhs := h2 n
  have hquad : 3 * (n * n) ≤ 2 * ((n + 2) * (2 * n + 3)) := by nlinarith
  have hcub : 3 * (n * (n + 1) * n) ≤ 2 * ((n + 1) * (n + 2) * (2 * n + 3)) := by
    calc 3 * (n * (n + 1) * n) = (n + 1) * (3 * (n * n)) := by ring
      _ ≤ (n + 1) * (2 * ((n + 2) * (2 * n + 3))) := Nat.mul_le_mul_left (n + 1) hquad
      _ = 2 * ((n + 1) * (n + 2) * (2 * n + 3)) := by ring
  omega

/-- **Quadratic-sum bound on Algorithm 3's `reduce` operations** (`main.tex:219`):
for every `p ∈ ℚ[X]`, even though Algorithm 3 passes fixed `n = deg(p)` to `reduceSeq`, the total
number of `reduce` subtractions across all iterations satisfies
`discreteDerivativeReduceOps p ≤ 2 * ∑_{k=1}^{deg(p)+1} k^2`. -/
theorem discreteDerivativeReduceOps_le (p : ℚ[X]) :
    discreteDerivativeReduceOps p ≤ 2 * ∑ k ∈ Finset.Icc 1 (p.natDegree + 1), k ^ 2 := by
  rw [discreteDerivativeReduceOps]
  by_cases hint : isIntegerSeq (evalList p p.natDegree) = true
  · simp only [hint, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hvals := (isIntegerSeq_eq_true_iff _).mp hint
    have hp_int : IsIntValuedPoly p := by
      refine (isIntValuedPoly_iff_consecutive_at le_rfl 0).mpr fun j hj ↦ ?_
      have hjlt : j < (evalList p p.natDegree).length := by
        rw [length_evalList]; exact Finset.mem_range.mp hj
      have hmem := hvals _ (List.getElem_mem hjlt)
      rw [getElem_evalList] at hmem
      simpa using hmem
    exact (discreteDerivativeLoopCost_reduce_le (p.natDegree + 1) p.natDegree p 1
      hp_int le_rfl (Or.inr (Nat.lt_succ_self _)) le_rfl).trans
      (sum_range_mul_le_two_sum_sq p.natDegree)
  · have hf : isIntegerSeq (evalList p p.natDegree) = false := Bool.eq_false_iff.mpr hint
    simp [hf]

private theorem discreteDerivativeLoopCost_binom_eq (cb : ℤ → ℕ → ℕ) :
    ∀ (fuel n : ℕ) (acc tl : List ℕ),
      IsGotzmannPartition (acc ++ tl) →
      (∀ a ∈ acc, ∀ b ∈ tl, b < a) →
      let q := gotzmannPoly (acc ++ tl) - gotzmannPoly acc
      q.natDegree ≤ n →
      (q = 0 ∨ q.natDegree < fuel) →
      compareCost cb n acc +
          (discreteDerivativeLoopCost cb fuel (evalList q n) (acc.length + 1)).2 =
        compareCost cb n (acc ++ tl) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n acc tl hG _ q _ hqf
    have hq0 : q = 0 := hqf.resolve_right (Nat.not_lt_zero _)
    have htl0 : tl = [] := by
      have heq : gotzmannPoly (acc ++ tl) = gotzmannPoly acc := sub_eq_zero.mp hq0
      have haccG : IsGotzmannPartition acc := by
        have h' := (isGotzmannPartition_iff _).mp hG
        exact (isGotzmannPartition_iff acc).mpr ⟨(List.pairwise_append.mp h'.1).1,
          fun x hx ↦ h'.2 x (List.mem_append_left tl hx)⟩
      have hlist := gotzmannPoly_injective hG haccG heq
      have hlen : acc.length + tl.length = acc.length := by
        have := congrArg List.length hlist
        simpa using this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst htl0
    simp [discreteDerivativeLoopCost]
  | succ fuel ih =>
    intro n acc tl hG hsep q hqn hqf
    simp only [discreteDerivativeLoopCost]
    cases tl with
    | nil =>
      have hq0 : q = 0 := by simp [q]
      have hz : isZeroSeq (evalList q n) = true := (isZeroSeq_evalList_iff hqn).mpr hq0
      simp [hz]
    | cons a rest =>
      have htlG : IsGotzmannPartition (a :: rest) := by
        have h' := (isGotzmannPartition_iff _).mp hG
        exact (isGotzmannPartition_iff _).mpr ⟨(List.pairwise_append.mp h'.1).2.1,
          fun x hx ↦ h'.2 x (List.mem_append_right acc hx)⟩
      obtain ⟨tl', htl_eq, hr_pos, htl'_G, htl'_lt⟩ :=
        isGotzmannPartition_split_head htlG (List.cons_ne_nil a rest)
      simp only [List.head_cons] at htl_eq hr_pos htl'_lt
      set r := (a :: rest).count a
      have ha_pos : 1 ≤ a := ((isGotzmannPartition_iff _).mp htlG).2 a (List.mem_cons_self ..)
      set acc' := acc ++ List.replicate r a
      set q' := gotzmannPoly (acc' ++ tl') - gotzmannPoly acc'
      have hlist_eq : acc ++ (a :: rest) = acc' ++ tl' := by
        simp [acc', htl_eq, List.append_assoc]
      have hq_split : q = gotzmannBlock a (acc.length + 1) r + q' := by
        simp only [q, q', acc', hlist_eq, gotzmannPoly_append_replicate]
        ring
      have hq'_deg_lt : q' = 0 ∨ q'.natDegree < a - 1 := by
        by_cases hq'0 : q' = 0
        · exact Or.inl hq'0
        · right
          have hq'_sum : q' = ∑ j : Fin tl'.length,
              gotzmannTerm (tl'.get j) (acc'.length + j.val) := by
            simp only [q', gotzmannPoly_append, add_sub_cancel_left]
          rw [hq'_sum]
          have hle : (∑ j : Fin tl'.length,
              gotzmannTerm (tl'.get j) (acc'.length + j.val)).natDegree ≤ a - 2 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
            rw [natDegree_gotzmannTerm]
            have hlt_a := htl'_lt (tl'.get j) (List.get_mem _ _)
            omega
          have htl'_ne : tl' ≠ [] := by
            intro hnil; subst hnil; simp [q'] at hq'0
          have h1 : 1 ≤ tl'.head htl'_ne :=
            ((isGotzmannPartition_iff tl').mp htl'_G).2 _ (List.head_mem htl'_ne)
          have h2 : tl'.head htl'_ne < a := htl'_lt _ (List.head_mem htl'_ne)
          omega
      obtain ⟨hb_ne, hb_deg, hb_lc⟩ :=
        gotzmannBlock_degree_and_leadingCoeff (a := a) (s := acc.length + 1) hr_pos
      have hq_ne : q ≠ 0 := by
        rw [hq_split]
        intro h0
        have hba : gotzmannBlock a (acc.length + 1) r = -q' := eq_neg_of_add_eq_zero_left h0
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, neg_zero] at hba; exact hb_ne hba
        · have : (gotzmannBlock a (acc.length + 1) r).natDegree = q'.natDegree := by
            rw [hba, Polynomial.natDegree_neg]
          omega
      have hq_deg : q.natDegree = a - 1 := by
        rw [hq_split]
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, add_zero, hb_deg]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hb_deg]
      have hq_lc : q.leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
        rw [hq_split]
        rcases hq'_deg_lt with hq'0 | hlt
        · rw [hq'0, add_zero, hb_lc]
        · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
          · exact hb_lc
          · by_cases hq'0 : q' = 0
            · rw [hq'0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_ne]
              exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hb_ne, hb_deg]
              exact WithBot.coe_lt_coe.mpr hlt
      have hz : isZeroSeq (evalList q n) = false := by
        cases h : isZeroSeq (evalList q n)
        · rfl
        · exact absurd ((isZeroSeq_evalList_iff hqn).mp h) hq_ne
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hred := reduceSeq_evalList q.natDegree q n rfl hqn
      rw [hred, hq_deg, hq_lc]
      have hfac : (((a - 1).factorial : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hprod : ((a - 1).factorial : ℚ) * ((r : ℚ) * (((a - 1).factorial : ℚ)⁻¹)) = (r : ℚ) := by
        field_simp
      rw [hprod]
      have hnot_le : ¬ ((r : ℚ) ≤ 0) := by
        have : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos
        linarith
      simp only [hnot_le, ↓reduceIte, length_evalList, Nat.add_sub_cancel]
      have htoNat : ((r : ℚ).num).toNat = r := by simp
      have ha_eq : a - 1 + 1 = a := by omega
      rw [htoNat, ha_eq]
      have hsub : subtractBlock (evalList q n) a (acc.length + 1) (acc.length + 1 + r - 1) =
          evalList q' n := by
        rw [subtractBlock_evalList (by omega) hr_pos]
        congr 1
        rw [hq_split]
        ring
      rw [hsub]
      have he_eq : acc.length + 1 + r - 1 = acc.length + r := by omega
      have hlen_eq : acc.length + 1 + r = acc'.length + 1 := by simp [acc']; omega
      rw [he_eq, hlen_eq, ← Nat.add_assoc, ← compareCost_append_replicate, hlist_eq]
      have hsep' : ∀ x ∈ acc', ∀ y ∈ tl', y < x := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact hsep x hx₁ y (by rw [htl_eq]; exact List.mem_append_right _ hy)
        · rw [List.eq_of_mem_replicate hx₂]; exact htl'_lt y hy
      have hq'_n : q'.natDegree ≤ n := by
        rcases hq'_deg_lt with h0 | hlt
        · simp [h0]
        · omega
      have hq'_f : q' = 0 ∨ q'.natDegree < fuel := by
        rcases hq'_deg_lt with h0 | hlt
        · exact Or.inl h0
        · rcases hqf with h0' | hlt'
          · exact absurd h0' hq_ne
          · exact Or.inr (by omega)
      exact ih n acc' tl' (hlist_eq ▸ hG) hsep' hq'_n hq'_f

/-- **Exact binomial-evaluation conservation theorem (`main.tex:220`)**:
on any Hilbert/Gotzmann polynomial `p = gotzmannPoly lam`, Algorithm 3 evaluates the EXACT same
binomial coefficients as a single `compare` call on the true partition `lam` — zero wasted
candidate binomial evaluations! -/
theorem discreteDerivativeBinomCost_eq_compareCost (cb : ℤ → ℕ → ℕ) {lam : List ℕ}
    (hlam : IsGotzmannPartition lam) :
    discreteDerivativeBinomCost cb (gotzmannPoly lam) =
      compareCost cb (gotzmannPoly lam).natDegree lam := by
  rw [discreteDerivativeBinomCost]
  have hint : isIntegerSeq (evalList (gotzmannPoly lam) (gotzmannPoly lam).natDegree) = true := by
    rw [isIntegerSeq_eq_true_iff]
    intro x hx
    rcases (mem_evalList_iff _ _ x).mp hx with ⟨j, -, rfl⟩
    exact (isIntValuedPoly_iff _).mp (isIntValuedPoly_gotzmannPoly lam) (j : ℤ)
  simp only [hint, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h := discreteDerivativeLoopCost_binom_eq cb ((gotzmannPoly lam).natDegree + 1)
    (gotzmannPoly lam).natDegree [] lam (by simpa using hlam) (by simp)
    (by simp) (Or.inr (by simp))
  simpa using h

/-- **Direct complexity comparison with Algorithm 1 (`main.tex:220`)**:
for any nonempty Gotzmann partition `lam` and `rmax ≥ lam.length`, Algorithm 3's binomial
evaluation cost on `gotzmannPoly lam` is `≤` Algorithm 1's actual binomial evaluation cost. -/
theorem discreteDerivativeBinomCost_le_naiveActualBinomCost (cb : ℤ → ℕ → ℕ) {lam : List ℕ}
    {rmax : ℕ} (hlam : IsGotzmannPartition lam) (hne : lam ≠ []) (hlen : lam.length ≤ rmax) :
    discreteDerivativeBinomCost cb (gotzmannPoly lam) ≤
      naiveActualBinomCost cb (gotzmannPoly lam) rmax := by
  rw [discreteDerivativeBinomCost_eq_compareCost cb hlam]
  exact compareCost_le_naiveActualBinomCost_of_some cb (naiveRecover_complete hlam hne hlen)

/-- **Overall worst-case complexity bound of Algorithm 3 (`main.tex:219`)**:
for any Gotzmann polynomial `p = gotzmannPoly lam`, the total cost (all `reduce` subtractions plus
all `subtract` binomial evaluations) satisfies
`discreteDerivativeTotalCost cb p ≤ 2 * ∑_{k=1}^{deg(p)+1} k^2 + compareCost cb (deg p) lam`. -/
theorem discreteDerivativeTotalCost_le (cb : ℤ → ℕ → ℕ) {lam : List ℕ}
    (hlam : IsGotzmannPartition lam) :
    discreteDerivativeTotalCost cb (gotzmannPoly lam) ≤
      2 * (∑ k ∈ Finset.Icc 1 ((gotzmannPoly lam).natDegree + 1), k ^ 2) +
        compareCost cb (gotzmannPoly lam).natDegree lam := by
  rw [discreteDerivativeTotalCost, discreteDerivativeBinomCost_eq_compareCost cb hlam]
  exact Nat.add_le_add_right (discreteDerivativeReduceOps_le (gotzmannPoly lam)) _

/-! ## Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete non-degenerate joint witness (`n = 2`, `λ = [2, 1]`, `p(x) = x + 2`):
demonstrates simultaneous satisfaction of Macaulay's Theorem 1, Algorithm 1 (`naiveRecover`),
and Algorithm 3 (`discreteDerivativeRecover`) on a genuine degree-`1` Hilbert polynomial. -/
theorem witness_gotzmann_example_2_1 :
    let p : ℚ[X] := X + C 2
    IsGotzmannPartitionLe 2 [2, 1] ∧
      p = gotzmannPoly [2, 1] ∧
      (∃ I : Ideal (MvPolynomial (Fin 3) ℂ),
        IsHomogeneousIdeal 2 I ∧ I ≠ ⊥ ∧ HasHilbertPolynomial 2 I p) ∧
      naiveRecover p 2 = some [2, 1] ∧
      discreteDerivativeRecover p = some [2, 1] := by
  intro p
  have hG : IsGotzmannPartition [2, 1] :=
    isGotzmannPartition_cons.mpr ⟨by omega, by simp,
      isGotzmannPartition_cons.mpr ⟨by omega, by simp, isGotzmannPartition_nil⟩⟩
  have hLe : IsGotzmannPartitionLe 2 [2, 1] :=
    (isGotzmannPartitionLe_iff 2 [2, 1]).mpr ⟨hG, by simp⟩
  have hp : p = gotzmannPoly [2, 1] := by
    refine eq_of_eval_nat_eq fun x ↦ ?_
    rw [gotzmannPoly_eq_sum, Polynomial.eval_finsetSum]
    change p.eval (x : ℚ) = ∑ i : Fin 2, (gotzmannTerm ([2, 1].get i) i.val).eval (x : ℚ)
    rw [Fin.sum_univ_two]
    simp only [p, List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, eval_gotzmannTerm, Nat.reduceSub, binomialPoly_one,
      binomialPoly_zero, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    push_cast
    ring
  refine ⟨hLe, hp,
    (macaulay_hilbertPolynomial_iff 2 p).mpr ⟨[2, 1], hLe, hp⟩,
    by rw [hp]; exact naiveRecover_complete hG (by simp) (by simp),
    (discreteDerivativeRecover_eq_some_iff p [2, 1]).mpr ⟨hG, hp⟩⟩

/-- Concrete non-degenerate multi-block witness (`n = 3`, `λ = [3, 2, 2, 1]`, degree `2`):
shows exact recovery and concrete binomial-cost separation (`12` vs `195` worst-case naive). -/
theorem witness_gotzmann_example_3_2_2_1 :
    IsGotzmannPartitionLe 3 [3, 2, 2, 1] ∧
      discreteDerivativeRecover (gotzmannPoly [3, 2, 2, 1]) = some [3, 2, 2, 1] ∧
      discreteDerivativeBinomCost (fun _ _ ↦ 1) (gotzmannPoly [3, 2, 2, 1]) = 12 ∧
      naiveWorstBinomCost (fun _ _ ↦ 1) 2 4 = 195 := by
  have hG : IsGotzmannPartition [3, 2, 2, 1] :=
    isGotzmannPartition_cons.mpr ⟨by omega, by simp,
      isGotzmannPartition_cons.mpr ⟨by omega, by simp,
        isGotzmannPartition_cons.mpr ⟨by omega, by simp,
          isGotzmannPartition_cons.mpr ⟨by omega, by simp, isGotzmannPartition_nil⟩⟩⟩⟩
  have hLe : IsGotzmannPartitionLe 3 [3, 2, 2, 1] :=
    (isGotzmannPartitionLe_iff 3 [3, 2, 2, 1]).mpr ⟨hG, by simp⟩
  have hdeg : (gotzmannPoly [3, 2, 2, 1]).natDegree = 2 := by
    have h := (gotzmannPoly_leading_data hG (by simp)).2.1
    simpa using h
  refine ⟨hLe,
    (discreteDerivativeRecover_eq_some_iff _ _).mpr ⟨hG, rfl⟩,
    by rw [discreteDerivativeBinomCost_eq_compareCost _ hG, compareCost_const, hdeg]; norm_num,
    by rw [naiveWorstBinomCost_const]; decide⟩

/-- Non-Hilbert integer-valued polynomial witness (`p = X - 1`): Algorithm 3 rejects it via the
negative leading-constant check (`main.tex:194-196, 218`); no Gotzmann partition yields `X - 1`. -/
theorem witness_non_hilbert_negative :
    discreteDerivativeRecover (X - 1 : ℚ[X]) = none ∧
      ¬ ∃ lam : List ℕ, IsGotzmannPartition lam ∧ (X - 1 : ℚ[X]) = gotzmannPoly lam := by
  have hnot : ¬ ∃ lam : List ℕ, IsGotzmannPartition lam ∧ (X - 1 : ℚ[X]) = gotzmannPoly lam := by
    rintro ⟨lam, hlam, heq⟩
    have hne : lam ≠ [] := by
      intro hnil; subst hnil; rw [gotzmannPoly_nil] at heq
      have := congrArg (Polynomial.eval 0) heq; norm_num at this
    have hlead := gotzmannPoly_leading_data hlam hne
    have hdeg1 : (X - 1 : ℚ[X]).natDegree = 1 := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
    have hlc1 : (X - 1 : ℚ[X]).leadingCoeff = 1 := by
      rw [← Polynomial.C_1]
      exact (Polynomial.monic_X_sub_C (1 : ℚ)).leadingCoeff
    have ha1 : 1 ≤ lam.head hne := ((isGotzmannPartition_iff lam).mp hlam).2 _ (List.head_mem hne)
    have ha2 : lam.head hne = 2 := by
      have : lam.head hne - 1 = 1 := by rw [← hlead.2.1, ← heq, hdeg1]
      omega
    have hcnt : lam.count 2 = 1 := by
      have hlc := hlead.2.2
      rw [← heq, hlc1, ha2] at hlc
      simp at hlc
      exact_mod_cast hlc.symm
    obtain ⟨tl, htl_eq, _, htlG, htl_lt⟩ := isGotzmannPartition_split_head hlam hne
    rw [ha2, hcnt] at htl_eq
    rw [ha2] at htl_lt
    have htl_sub : (X - 1 : ℚ[X]) =
        gotzmannPoly [2] + (gotzmannPoly ([2] ++ tl) - gotzmannPoly [2]) := by
      have : lam = [2] ++ tl := by simpa using htl_eq
      rw [heq, this]; ring
    have h2 : gotzmannPoly [2] = X + 1 := by
      refine eq_of_eval_nat_eq fun x ↦ ?_
      rw [gotzmannPoly_singleton, eval_gotzmannTerm]
      simp [binomialPoly_one]
      ring
    have hrem : gotzmannPoly ([2] ++ tl) - gotzmannPoly [2] = C (tl.length : ℚ) := by
      rw [gotzmannPoly_append, add_sub_cancel_left]
      have hterm : ∀ j : Fin tl.length, gotzmannTerm (tl.get j) (1 + j.val) = 1 := by
        intro j
        have h1 : 1 ≤ tl.get j := ((isGotzmannPartition_iff tl).mp htlG).2 _ (List.get_mem _ _)
        have hlt2 : tl.get j < 2 := htl_lt _ (List.get_mem _ _)
        have heq1 : tl.get j = 1 := by omega
        rw [heq1]
        refine eq_of_eval_nat_eq fun x ↦ ?_
        rw [eval_gotzmannTerm]; simp
      simp_rw [List.length_singleton, hterm]
      simp
    rw [hrem, h2] at htl_sub
    have hev := congrArg (Polynomial.eval 0) htl_sub
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, zero_sub, zero_add] at hev
    have hnonneg : (0 : ℚ) ≤ (tl.length : ℚ) := Nat.cast_nonneg _
    linarith
  refine ⟨?_, hnot⟩
  cases h : discreteDerivativeRecover (X - 1 : ℚ[X]) with
  | none => rfl
  | some lam => exact absurd ⟨lam, (discreteDerivativeRecover_eq_some_iff _ _).mp h⟩ hnot

/-- Non-integer-valued polynomial witness (`p = (1/2) * X`): rejected by Algorithm 3's initial
`isIntegerSeq` check (`main.tex:188-190`) and witnesses Theorem 6 (`main.tex:211-216`). -/
theorem witness_non_int_poly :
    let p : ℚ[X] := C (1 / 2 : ℚ) * X
    discreteDerivativeRecover p = none ∧
      ¬ (∃ z : ℤ, (reduceSeq (evalList p 1)).2 = (z : ℚ)) ∧
      ∃ q ∈ evalList p 1, ¬ ∃ z : ℤ, q = (z : ℚ) := by
  intro p
  have hp_deg : p.natDegree = 1 := by
    have hne : (1 / 2 : ℚ) ≠ 0 := by norm_num
    rw [show p = (1 / 2 : ℚ) • X by simp [p, Polynomial.smul_eq_C_mul],
      Polynomial.natDegree_smul _ hne, Polynomial.natDegree_X]
  have hp_lc : p.leadingCoeff = 1 / 2 := by
    rw [show p = C (1 / 2 : ℚ) * X from rfl, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hred : (reduceSeq (evalList p 1)).2 = 1 / 2 := by
    rw [reduceSeq_evalList 1 p 1 hp_deg le_rfl, hp_lc]
    norm_num
  have hnotint : ¬ ∃ z : ℤ, (reduceSeq (evalList p 1)).2 = (z : ℚ) := by
    rw [hred]
    rintro ⟨z, hz⟩
    have h2 : (1 : ℚ) = 2 * (z : ℚ) := by linarith
    have h2z : (1 : ℤ) = 2 * z := by exact_mod_cast h2
    omega
  have hnone : discreteDerivativeRecover p = none := by
    cases h : discreteDerivativeRecover p with
    | none => rfl
    | some lam =>
      exfalso
      rcases (discreteDerivativeRecover_eq_some_iff p lam).mp h with ⟨_, hpeq⟩
      have hint := (isIntValuedPoly_iff _).mp (isIntValuedPoly_gotzmannPoly lam) 1
      rw [← hpeq] at hint
      rcases hint with ⟨z, hz⟩
      simp only [p, Int.cast_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_one] at hz
      have h2 : (1 : ℚ) = 2 * (z : ℚ) := by linarith
      have h2z : (1 : ℤ) = 2 * z := by exact_mod_cast h2
      omega
  exact ⟨hnone, hnotint, reduceSeq_rat_not_int hnotint⟩

end Papers.arxiv_2405_12886
