module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2402_02062.SmoothPoly
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 & Appendix A.5: General Smooth PIPs, `\textsc{LA-PTAS}`, and `\textsc{LAA-General}`

This module formalizes Section 4 (`\label{general}`, `main.tex:379-419`) and
Appendix A.5 (`\label{pip_2}`, `main.tex:663-689`) of `arXiv:2402.02062`:

## Main definitions

* `Papers.arxiv_2402_02062.LinearSystemFeasible`, `Papers.arxiv_2402_02062.pipLinearSystem`:
  linearized feasibility system `(d-LP)` for a smooth PIP at objective threshold `M`.
* `Papers.arxiv_2402_02062.binarySearchInterval`: `T`-step binary search reducing optimization
  of a smooth PIP over `[-2 c e n^d, 2 c e n^d]` to feasibility (`main.tex:382, 394`).
* `Papers.arxiv_2402_02062.laPtasEps`, `Papers.arxiv_2402_02062.pipFailBound`,
  `Papers.arxiv_2402_02062.laPtasFixedErrorPMF`, `Papers.arxiv_2402_02062.laPtasPMF`:
  algorithm `\textsc{LA-PTAS}` (`main.tex:398-404, 666-689`).
* `Papers.arxiv_2402_02062.laaGeneralMeasure`, `Papers.arxiv_2402_02062.laaGeneralVal`:
  algorithm `\textsc{LAA-General}` combining `\textsc{LA-PTAS}` in parallel with any
  `α`-approximation algorithm `ALG` (`main.tex:407-419`).

## Main results

* `Papers.arxiv_2402_02062.pipLinearSystem_length_le`: exact constraint-count bound
  `≤ 2 * (m + 1) * n ^ (d - 1)`.
* `Papers.arxiv_2402_02062.laPtas_approx_prob`, `Papers.arxiv_2402_02062.laPtas_approx`:
  **Theorem `general_theorem`** (`main.tex:398-404, 663-689`).
* `Papers.arxiv_2402_02062.laPtasFixedError_approx_feasible`: simultaneous objective and
  all-constraint approximate feasibility at the true error value.
* `Papers.arxiv_2402_02062.laPtas_runtime`, `Papers.arxiv_2402_02062.exists_binarySearchSteps`:
  `O(n ln(c n^d) ((m + 1) n^(d - 1))^{2.5})` running-time bound (`main.tex:403, 688`).
* `Papers.arxiv_2402_02062.laaGeneral_guarantee`, `Papers.arxiv_2402_02062.laaGeneral_runtime`:
  **Theorem `general-fixed-time`** (`main.tex:415-419`).
-/

public section

namespace Papers.arxiv_2402_02062

open Cslib.Probability Cslib.Probability.PMF MeasureTheory
open scoped BigOperators ENNReal

/-! ### Linearized Feasibility System and Binary Search (`main.tex:382, 394, 669-677`) -/

/-- Effective degree used to linearize a constraint polynomial `q`: degree-`≤ 1` constraints are
linearized directly (with zero sampling/prediction error), while higher-degree constraints use the
global degree `d`. -/
noncomputable def constrLinDeg {n : ℕ} (d : ℕ) (q : MvPolynomial (Fin n) ℝ) : ℕ :=
  if q.totalDegree ≤ 1 then q.totalDegree else d

/-- Maximum absolute linear coefficient of a polynomial `q` (exact coefficient bound for
degree-`≤ 1` constraints under randomized rounding). -/
noncomputable def linCoeffMax {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin n ↦ |(decompTerm q i).coeff 0|

/-- `linCoeffMax q` is nonnegative. -/
theorem linCoeffMax_nonneg {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : 0 ≤ linCoeffMax q := by
  unfold linCoeffMax
  exact (Finset.le_fold_max (s := Finset.univ) (b := (0 : ℝ))
    (f := fun i : Fin n ↦ |(decompTerm q i).coeff 0|) (c := 0)).mpr (Or.inl le_rfl)

/-- Every first-order coefficient `|(decompTerm q i).coeff 0|` is bounded by `linCoeffMax q`. -/
theorem abs_decompTerm_coeff_zero_le_linCoeffMax {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    |(decompTerm q i).coeff 0| ≤ linCoeffMax q := by
  unfold linCoeffMax
  have h := (Finset.le_fold_max (s := Finset.univ) (b := (0 : ℝ))
    (f := fun j : Fin n ↦ |(decompTerm q j).coeff 0|) (c := |(decompTerm q i).coeff 0|)).mpr
    (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  exact h

/-- Upper-bound characterization of `linCoeffMax q`. -/
theorem linCoeffMax_le_iff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {b : ℝ} :
    linCoeffMax q ≤ b ↔ 0 ≤ b ∧ ∀ i : Fin n, |(decompTerm q i).coeff 0| ≤ b := by
  unfold linCoeffMax
  rw [Finset.fold_max_le]
  simp

/-- Feasible polytope `{y ∈ [0, 1]^n | ∀ lc ∈ lcs, lc.Satisfies y}` of a list of two-sided linear
constraints. -/
def LinearSystemFeasible {n : ℕ} (lcs : List (LinearConstraint n)) : Set (Fin n → ℝ) :=
  {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ lc ∈ lcs, lc.Satisfies y}

/-- Characterization of membership in `LinearSystemFeasible`. -/
theorem mem_linearSystemFeasible_iff {n : ℕ} (lcs : List (LinearConstraint n)) (y : Fin n → ℝ) :
    y ∈ LinearSystemFeasible lcs ↔
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ lc ∈ lcs, lc.Satisfies y :=
  Iff.rfl

/-- Complete linearized constraint list for a `c`-smooth degree-`d` PIP `P` at objective threshold
`M` and error value `errVal` (`main.tex:394, 672`): combines `linearize` of
`M ≤ P.obj(x) ≤ 2 c e n^d` with `linearize` of every constraint of `P`. -/
noncomputable def pipLinearSystem {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d : ℕ) (M : ℝ) (S : Fin s → Fin n) (aHat : Fin n → Bool) :
    List (LinearConstraint n) :=
  linearize c ε' errVal d P.obj M (2 * c * Real.exp 1 * (n : ℝ) ^ d) S aHat ++
    (List.finRange m).flatMap fun j ↦
      linearize c ε' errVal (constrLinDeg d (P.constr j)) (P.constr j) (P.lower j) (P.upper j)
        S aHat

/-- Exact constraint count of `pipLinearSystem`: for `n ≥ 2` and `d ≥ 1`, the linearized LP has
at most `2 * (m + 1) * n ^ (d - 1)` two-sided linear constraints (`≤ 4 * (m + 1) * n ^ (d - 1)`
one-sided inequalities) (`main.tex:672`). -/
theorem pipLinearSystem_length_le {n m s d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (P : PolynomialIntegerProgram n m) (c ε' errVal M : ℝ)
    (S : Fin s → Fin n) (aHat : Fin n → Bool) :
    (pipLinearSystem P c ε' errVal d M S aHat).length ≤ 2 * (m + 1) * n ^ (d - 1) := by
  unfold pipLinearSystem
  rw [List.length_append, List.length_flatMap]
  have hobj : (linearize c ε' errVal d P.obj M (2 * c * Real.exp 1 * (n : ℝ) ^ d) S aHat).length ≤
      2 * n ^ (d - 1) :=
    linearize_length_le hn hd c ε' errVal P.obj M _ S aHat
  have hcon_each : ∀ j : Fin m,
      (linearize c ε' errVal (constrLinDeg d (P.constr j)) (P.constr j) (P.lower j) (P.upper j)
        S aHat).length ≤ 2 * n ^ (d - 1) := by
    intro j
    unfold constrLinDeg
    split_ifs with h1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
      · rw [h0, linearize_zero]
        simp only [List.length_singleton]
        have : 1 ≤ n ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      · rw [h1', linearize_one]
        simp only [List.length_singleton]
        have : 1 ≤ n ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
        omega
    · exact linearize_length_le hn hd c ε' errVal (P.constr j) (P.lower j) (P.upper j) S aHat
  have hflat : ((List.finRange m).map fun j ↦
      (linearize c ε' errVal (constrLinDeg d (P.constr j)) (P.constr j) (P.lower j) (P.upper j)
        S aHat).length).sum ≤ m * (2 * n ^ (d - 1)) := by
    have hle : ∀ x ∈ ((List.finRange m).map fun j ↦
        (linearize c ε' errVal (constrLinDeg d (P.constr j)) (P.constr j) (P.lower j) (P.upper j)
          S aHat).length), x ≤ 2 * n ^ (d - 1) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact hcon_each j
    have hsum := List.sum_le_length_nsmul _ (2 * n ^ (d - 1)) hle
    simpa [List.length_map, List.length_finRange, smul_eq_mul] using hsum
  calc
    (linearize c ε' errVal d P.obj M (2 * c * Real.exp 1 * (n : ℝ) ^ d) S aHat).length +
        ((List.finRange m).map fun j ↦
          (linearize c ε' errVal (constrLinDeg d (P.constr j)) (P.constr j) (P.lower j) (P.upper j)
            S aHat).length).sum
      ≤ 2 * n ^ (d - 1) + m * (2 * n ^ (d - 1)) := Nat.add_le_add hobj hflat
    _ = 2 * (m + 1) * n ^ (d - 1) := by ring

/-- Antitonicity of `pipLinearSystem` feasibility in the objective threshold `M`. -/
theorem pipLinearSystem_feasible_mono {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d : ℕ) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (S : Fin s → Fin n) (aHat : Fin n → Bool) {y : Fin n → ℝ}
    (hy : y ∈ LinearSystemFeasible (pipLinearSystem P c ε' errVal d M₂ S aHat)) :
    y ∈ LinearSystemFeasible (pipLinearSystem P c ε' errVal d M₁ S aHat) := by
  rw [mem_linearSystemFeasible_iff] at hy ⊢
  refine ⟨hy.1, fun lc hlc ↦ ?_⟩
  simp only [pipLinearSystem, List.mem_append] at hlc
  rcases hlc with hobj | hcon
  · exact linearize_mono_lower c ε' errVal S aHat y d P.obj hM
      (fun lc' hlc' ↦ hy.2 lc' (by simp [pipLinearSystem, hlc'])) lc hobj
  · exact hy.2 lc (by simp [pipLinearSystem, hcon])

/-- `T`-step binary search narrowing `[lo, hi]` for an antitone predicate `pred : ℝ → Prop`,
returning the final interval `(lo_T, hi_T)` (`main.tex:382, 394, 669`). -/
noncomputable def binarySearchInterval (pred : ℝ → Prop) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, lo, hi => (lo, hi)
  | T + 1, lo, hi => by
      classical
      exact if pred ((lo + hi) / 2) then
        binarySearchInterval pred T ((lo + hi) / 2) hi
      else
        binarySearchInterval pred T lo ((lo + hi) / 2)

/-- Width of the interval after `T` binary-search steps is `(hi - lo) / 2 ^ T`. -/
theorem binarySearchInterval_width (pred : ℝ → Prop) :
    ∀ (T : ℕ) (lo hi : ℝ),
      (binarySearchInterval pred T lo hi).2 - (binarySearchInterval pred T lo hi).1 =
        (hi - lo) / (2 : ℝ) ^ T
  | 0, lo, hi => by simp [binarySearchInterval]
  | T + 1, lo, hi => by
      classical
      unfold binarySearchInterval
      split_ifs
      · rw [binarySearchInterval_width pred T ((lo + hi) / 2) hi]
        rw [pow_succ]
        ring
      · rw [binarySearchInterval_width pred T lo ((lo + hi) / 2)]
        rw [pow_succ]
        ring

/-- Left endpoint invariant: if `pred lo` holds, then `pred` holds at the final left endpoint. -/
theorem binarySearchInterval_fst_spec (pred : ℝ → Prop) :
    ∀ (T : ℕ) (lo hi : ℝ), pred lo → pred (binarySearchInterval pred T lo hi).1
  | 0, lo, hi, hlo => hlo
  | T + 1, lo, hi, hlo => by
      classical
      unfold binarySearchInterval
      split_ifs with hmid
      · exact binarySearchInterval_fst_spec pred T ((lo + hi) / 2) hi hmid
      · exact binarySearchInterval_fst_spec pred T lo ((lo + hi) / 2) hlo

/-- Right endpoint invariant: if `pred` is antitone, `M ≤ hi`, and `pred M`, then `M` stays below
the final right endpoint. -/
theorem binarySearchInterval_le_snd (pred : ℝ → Prop)
    (hanti : ∀ x y, x ≤ y → pred y → pred x) :
    ∀ (T : ℕ) (lo hi M : ℝ), M ≤ hi → pred M → M ≤ (binarySearchInterval pred T lo hi).2
  | 0, lo, hi, M, hMhi, _ => hMhi
  | T + 1, lo, hi, M, hMhi, hM => by
      classical
      unfold binarySearchInterval
      split_ifs with hmid
      · exact binarySearchInterval_le_snd pred hanti T ((lo + hi) / 2) hi M hMhi hM
      · have hle : M ≤ (lo + hi) / 2 := by
          by_contra hgt
          exact hmid (hanti _ _ (le_of_lt (not_le.mp hgt)) hM)
        exact binarySearchInterval_le_snd pred hanti T lo ((lo + hi) / 2) M hle hM

/-- Combined binary-search guarantee: after `T` steps on `[lo, hi]`, if `lo ≤ M ≤ hi` and `pred M`
holds for an antitone predicate `pred`, then `pred lo_T` holds and `M - (hi - lo) / 2^T ≤ lo_T`. -/
theorem binarySearchInterval_guarantee (pred : ℝ → Prop)
    (hanti : ∀ x y, x ≤ y → pred y → pred x) (T : ℕ) {lo hi M : ℝ}
    (hloM : lo ≤ M) (hMhi : M ≤ hi) (hM : pred M) :
    pred (binarySearchInterval pred T lo hi).1 ∧
      M - (hi - lo) / (2 : ℝ) ^ T ≤ (binarySearchInterval pred T lo hi).1 := by
  have hlo : pred lo := hanti lo M hloM hM
  have hfst := binarySearchInterval_fst_spec pred T lo hi hlo
  have hsnd := binarySearchInterval_le_snd pred hanti T lo hi M hMhi hM
  have hwid := binarySearchInterval_width pred T lo hi
  exact ⟨hfst, by linarith⟩

/-! ### Algorithm `\textsc{LA-PTAS}` and Theorem `general_theorem` (`main.tex:398-404, 663-689`) -/

/-- Internal accuracy parameter `ε' = ε / (2 (4 c e + 2) max 1 (d (d - 1)))` (`main.tex:672`). -/
noncomputable def laPtasEps (c ε : ℝ) (d : ℕ) : ℝ :=
  ε / (2 * (4 * c * Real.exp 1 + 2) * max 1 ((d : ℝ) * ((d : ℝ) - 1)))

/-- `laPtasEps c ε d` is strictly positive for `c ≥ 0` and `ε > 0`. -/
theorem laPtasEps_pos {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (d : ℕ) : 0 < laPtasEps c ε d := by
  unfold laPtasEps
  have h1 : 0 < 4 * c * Real.exp 1 + 2 := by positivity
  have h2 : (0 : ℝ) < max 1 ((d : ℝ) * ((d : ℝ) - 1)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- The `ε'`-component of `linErrRadius` at `ε' = laPtasEps c ε d` is at most `(ε / 2) * n ^ d`. -/
theorem linErrRadius_laPtasEps_le {n s d : ℕ} {c ε errVal : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    linErrRadius n s c (laPtasEps c ε d) errVal d ≤
      (ε / 2 + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) * (errVal / (s : ℝ))) *
        (n : ℝ) ^ d := by
  rw [linErrRadius_eq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hterm : (4 * c * Real.exp 1 + 2) * (d : ℝ) * ((d : ℝ) - 1) * laPtasEps c ε d ≤ ε / 2 := by
    unfold laPtasEps
    have h1 : 0 < 4 * c * Real.exp 1 + 2 := by positivity
    have h2 : (0 : ℝ) < max 1 ((d : ℝ) * ((d : ℝ) - 1)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle : (d : ℝ) * ((d : ℝ) - 1) ≤ max 1 ((d : ℝ) * ((d : ℝ) - 1)) := le_max_right _ _
    have hrew : (4 * c * Real.exp 1 + 2) * (d : ℝ) * ((d : ℝ) - 1) *
        (ε / (2 * (4 * c * Real.exp 1 + 2) * max 1 ((d : ℝ) * ((d : ℝ) - 1)))) =
        (ε / 2) * (((d : ℝ) * ((d : ℝ) - 1)) / max 1 ((d : ℝ) * ((d : ℝ) - 1))) := by
      field_simp
    rw [hrew]
    have hdiv : ((d : ℝ) * ((d : ℝ) - 1)) / max 1 ((d : ℝ) * ((d : ℝ) - 1)) ≤ 1 :=
      (div_le_one h2).mpr hle
    nlinarith
  linarith

/-- Exact union-bound failure probability of `\textsc{LA-PTAS}` across all `m + 1` polynomials:
`((m + 1) * (n + 4) * n ^ d) / n ^ (f + 1)`. -/
noncomputable def pipFailBound (n m d f : ℕ) : ℝ :=
  (((m : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ d) / (n : ℝ) ^ (f + 1)

/-- Formula for `pipFailBound`. -/
theorem pipFailBound_eq (n m d f : ℕ) :
    pipFailBound n m d f = (((m : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ d) / (n : ℝ) ^ (f + 1) := by
  rfl

/-- `pipFailBound n m d f` is nonnegative. -/
theorem pipFailBound_nonneg (n m d f : ℕ) : 0 ≤ pipFailBound n m d f := by
  unfold pipFailBound
  positivity

/-- Binary-search threshold `M_e` found by `\textsc{LA-PTAS}` at error guess `errVal`. -/
noncomputable def pipSearchThreshold {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d T : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool) : ℝ :=
  let B : ℝ := 2 * c * Real.exp 1 * (n : ℝ) ^ d
  (binarySearchInterval
    (fun M ↦ (LinearSystemFeasible (pipLinearSystem P c ε' errVal d M S aHat)).Nonempty)
    T (-B) B).1

/-- Fractional LP solution picked by `\textsc{LA-PTAS}` at error guess `errVal` after `T` steps of
binary search (or `fun _ ↦ 0` if infeasible). -/
noncomputable def pipLPSolve {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d T : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool) : Fin n → ℝ := by
  classical
  let M := pipSearchThreshold P c ε' errVal d T S aHat
  exact if h : (LinearSystemFeasible (pipLinearSystem P c ε' errVal d M S aHat)).Nonempty then
    h.some
  else fun _ ↦ 0

/-- Every coordinate of `pipLPSolve` lies in `[0, 1]`. -/
theorem pipLPSolve_mem_Icc {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d T : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool) (i : Fin n) :
    pipLPSolve P c ε' errVal d T S aHat i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold pipLPSolve
  split_ifs with h
  · exact ((mem_linearSystemFeasible_iff _ _).mp h.some_mem).1 i
  · exact ⟨le_rfl, zero_le_one⟩

/-- When the LP at `pipSearchThreshold` is feasible, `pipLPSolve` returns a feasible fractional
solution. -/
theorem pipLPSolve_spec {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' errVal : ℝ) (d T : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool)
    (hne : (LinearSystemFeasible
      (pipLinearSystem P c ε' errVal d
        (pipSearchThreshold P c ε' errVal d T S aHat) S aHat)).Nonempty) :
    pipLPSolve P c ε' errVal d T S aHat ∈
      LinearSystemFeasible
        (pipLinearSystem P c ε' errVal d (pipSearchThreshold P c ε' errVal d T S aHat) S aHat) := by
  classical
  unfold pipLPSolve
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact hne.some_mem

/-- Linear-constraint approximate feasibility check on a binary vector `z`: every degree-`≤ 1`
constraint of `P` is satisfied within `± linCoeffMax (P.constr j) * √(f * n * ln n)`. -/
def PipLinCheck {n m : ℕ} (P : PolynomialIntegerProgram n m) (f : ℕ) (z : Fin n → Bool) : Prop :=
  ∀ j : Fin m, (P.constr j).totalDegree ≤ 1 →
    P.lower j - linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) ≤
      MvPolynomial.eval (vecToReal z) (P.constr j) ∧
    MvPolynomial.eval (vecToReal z) (P.constr j) ≤
      P.upper j + linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)

/-- Characterization of `PipLinCheck`. -/
theorem pipLinCheck_iff {n m : ℕ} (P : PolynomialIntegerProgram n m) (f : ℕ) (z : Fin n → Bool) :
    PipLinCheck P f z ↔
      ∀ j : Fin m, (P.constr j).totalDegree ≤ 1 →
        P.lower j - linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) ≤
          MvPolynomial.eval (vecToReal z) (P.constr j) ∧
        MvPolynomial.eval (vecToReal z) (P.constr j) ≤
          P.upper j + linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) :=
  Iff.rfl

/-- Pick the candidate binary vector maximizing `P.evalObj` among those passing `PipLinCheck P f`
(or among all candidates if none passes). -/
noncomputable def bestPipCand {n m k : ℕ} (P : PolynomialIntegerProgram n m) (f : ℕ)
    (cand : Fin (k + 1) → (Fin n → Bool)) : Fin n → Bool := by
  classical
  let ok : Finset (Fin (k + 1)) := Finset.univ.filter fun e ↦ PipLinCheck P f (cand e)
  exact if h : ok.Nonempty then
    cand ((Finset.exists_max_image ok (fun e ↦ P.evalObj (cand e)) h).choose)
  else
    cand ((Finset.exists_max_image Finset.univ (fun e ↦ P.evalObj (cand e))
      Finset.univ_nonempty).choose)

/-- Whenever candidate `cand e` passes `PipLinCheck P f`, `bestPipCand P f cand` also passes
`PipLinCheck P f` and has objective value at least `P.evalObj (cand e)`. -/
theorem bestPipCand_spec {n m k : ℕ} (P : PolynomialIntegerProgram n m) (f : ℕ)
    (cand : Fin (k + 1) → (Fin n → Bool)) {e : Fin (k + 1)} (he : PipLinCheck P f (cand e)) :
    PipLinCheck P f (bestPipCand P f cand) ∧
      P.evalObj (cand e) ≤ P.evalObj (bestPipCand P f cand) := by
  classical
  let ok : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ PipLinCheck P f (cand i)
  have he_mem : e ∈ ok := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  have hne : ok.Nonempty := ⟨e, he_mem⟩
  have hdef : bestPipCand P f cand =
      cand ((Finset.exists_max_image ok (fun i ↦ P.evalObj (cand i)) hne).choose) := by
    unfold bestPipCand
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne)]
  rw [hdef]
  have hspec := (Finset.exists_max_image ok (fun i ↦ P.evalObj (cand i)) hne).choose_spec
  exact ⟨(Finset.mem_filter.mp hspec.1).2, hspec.2 e he_mem⟩

/-- Rounding stage of `\textsc{LA-PTAS}` for a fixed sample `S`: iterates over all integer error
guesses `e ∈ {0, ..., s}`, solves the binary-search linearized LP, rounds independently, and
returns `bestPipCand`. -/
noncomputable def laPtasRoundPMF {n m s : ℕ} (P : PolynomialIntegerProgram n m)
    (c ε' : ℝ) (d T f : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool) : PMF (Fin n → Bool) :=
  let y (e : Fin (s + 1)) : Fin n → ℝ := pipLPSolve P c ε' (e : ℝ) d T S aHat
  let hy (e : Fin (s + 1)) : ∀ i, y e i ∈ Set.Icc (0 : ℝ) 1 :=
    pipLPSolve_mem_Icc P c ε' (e : ℝ) d T S aHat
  (Cslib.Probability.PMF.pi fun e : Fin (s + 1) ↦ roundingPMF (y e) (hy e)).map (bestPipCand P f)

/-- Joint distribution of `(sample S, binary output z)` produced by `\textsc{LA-PTAS}`
(`main.tex:398-404, 666-689`). -/
noncomputable def laPtasPMF {n m s : ℕ} [NeZero n] (P : PolynomialIntegerProgram n m)
    (c ε' : ℝ) (d T f : ℕ) (aHat : Fin n → Bool) : PMF ((Fin s → Fin n) × (Fin n → Bool)) :=
  (samplePMF n s).bind fun S ↦ (laPtasRoundPMF P c ε' d T f S aHat).map (S, ·)

/-- Single-error variant of `\textsc{LA-PTAS}` evaluated at a fixed error oracle `errFn S`
(used to state simultaneous approximate feasibility of ALL `m` general degree-`d` constraints at
the true error `predictionError S a aHat`). -/
noncomputable def laPtasFixedErrorPMF {n m s : ℕ} [NeZero n] (P : PolynomialIntegerProgram n m)
    (c ε' : ℝ) (d T : ℕ) (errFn : (Fin s → Fin n) → ℝ) (aHat : Fin n → Bool) :
    PMF ((Fin s → Fin n) × (Fin n → Bool)) :=
  (samplePMF n s).bind fun S ↦
    let y := pipLPSolve P c ε' (errFn S) d T S aHat
    let hy := pipLPSolve_mem_Icc P c ε' (errFn S) d T S aHat
    (roundingPMF y hy).map (S, ·)

/-- Simultaneous `EvaluateGood` event across the objective and all `m` constraints of `P`. -/
def PipEvaluateGood {n m s : ℕ} (P : PolynomialIntegerProgram n m) (d : ℕ)
    (a : Fin n → Bool) (c ε' : ℝ) (S : Fin s → Fin n) : Prop :=
  EvaluateGood d P.obj a c ε' S ∧ ∀ j : Fin m, EvaluateGood d (P.constr j) a c ε' S

/-- Union-bound failure probability of `PipEvaluateGood`:
at most `4 (m + 1) n ^ d / n ^ (f + 1)`. -/
theorem pipEvaluateGood_compl_prob {n m s d f : ℕ} [NeZero n] (hn : 2 ≤ n)
    {c β ε' : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε' : 0 < ε')
    (P : PolynomialIntegerProgram n m) (hP : IsSmoothPIP c d P) (a : Fin n → Bool)
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n / min ε' (ε' ^ 2) ≤ (s : ℝ)) :
    ((samplePMF n s).toOuterMeasure {S | ¬PipEvaluateGood P d a c ε' S}).toReal ≤
      4 * ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := by
  rw [isSmoothPIP_iff] at hP
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hsingle : ∀ p : MvPolynomial (Fin n) ℝ, IsSmooth c d p →
      ((samplePMF n s).toOuterMeasure {S | ¬EvaluateGood d p a c ε' S}).toReal ≤
        4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := fun p hp ↦ by
    have h0 := evaluateGood_compl_prob (f := f) hn hc hβ1 hβc hε' a d p hp hs
    refine h0.trans ?_
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ (f + 1) := by positivity
    calc
      4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))
        ≤ 4 * (n : ℝ) ^ d / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 4 * (n : ℝ) ^ d / (1 * (n : ℝ) ^ (f + 1)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hn1 hden_pos.le
      _ = 4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := by rw [one_mul]
  let badObj : Set (Fin s → Fin n) := {S | ¬EvaluateGood d P.obj a c ε' S}
  let badCon (j : Fin m) : Set (Fin s → Fin n) := {S | ¬EvaluateGood d (P.constr j) a c ε' S}
  have hsub : {S : Fin s → Fin n | ¬PipEvaluateGood P d a c ε' S} ⊆
      badObj ∪ ⋃ j ∈ (Finset.univ : Finset (Fin m)), badCon j := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
    apply hS
    exact ⟨not_not.mp hnot.1, fun j ↦ not_not.mp (hnot.2 j trivial)⟩
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (samplePMF n s).toOuterMeasure (badCon j) ≠ ⊤ :=
    fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hunion : (samplePMF n s).toOuterMeasure {S | ¬PipEvaluateGood P d a c ε' S} ≤
      (samplePMF n s).toOuterMeasure badObj +
        ∑ j : Fin m, (samplePMF n s).toOuterMeasure (badCon j) := by
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le _ _).trans ?_)
    gcongr
    exact MeasureTheory.measure_biUnion_finset_le (μ := (samplePMF n s).toOuterMeasure)
      Finset.univ badCon
  have htoReal : ((samplePMF n s).toOuterMeasure {S | ¬PipEvaluateGood P d a c ε' S}).toReal ≤
      ((samplePMF n s).toOuterMeasure badObj).toReal +
        ∑ j : Fin m, ((samplePMF n s).toOuterMeasure (badCon j)).toReal := by
    have h1 := ENNReal.toReal_le_add hunion
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
    rwa [ENNReal.toReal_sum hfin] at h1
  have hsum : ∑ j : Fin m, ((samplePMF n s).toOuterMeasure (badCon j)).toReal ≤
      (m : ℝ) * (4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1)) := by
    calc
      ∑ j : Fin m, ((samplePMF n s).toOuterMeasure (badCon j)).toReal
        ≤ ∑ _j : Fin m, (4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hsingle (P.constr j) (hP.2 j)
      _ = (m : ℝ) * (4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1)) := by simp
  have hobj_b := hsingle P.obj hP.1
  have halg : 4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) +
      (m : ℝ) * (4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1)) =
      4 * ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := by ring
  linarith

/-- Helper: feasibility of `vecToReal a` in `pipLinearSystem` at threshold `P.optValue` and error
`predictionError S a aHat` whenever `PipEvaluateGood` holds. -/
private theorem pipLinearSystem_feasible_of_good {n m s d : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {c ε' : ℝ} (hc : 0 ≤ c) (hε' : 0 ≤ ε') (P : PolynomialIntegerProgram n m)
    (hP : IsSmoothPIP c d P) {a aHat : Fin n → Bool}
    (ha_feas : P.IsFeasibleSol a) (ha_opt : P.evalObj a = P.optValue)
    {S : Fin s → Fin n} (hgood : PipEvaluateGood P d a c ε' S) :
    vecToReal a ∈
      LinearSystemFeasible
        (pipLinearSystem P c ε' (predictionError S a aHat) d P.optValue S aHat) := by
  rw [isSmoothPIP_iff] at hP
  rw [PolynomialIntegerProgram.isFeasibleSol_iff] at ha_feas
  rw [PolynomialIntegerProgram.evalObj_eq] at ha_opt
  rw [mem_linearSystemFeasible_iff]
  refine ⟨vecToReal_mem_Icc a, fun lc hlc ↦ ?_⟩
  simp only [pipLinearSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hlc
  rcases hlc with hobj | ⟨j, hcon⟩
  · have hub : MvPolynomial.eval (vecToReal a) P.obj ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d :=
      (le_abs_self _).trans
        (abs_eval_le_two_mul_c_mul_e_mul_pow hn hc hP.1 fun i ↦ abs_boolToReal_le_one (a i))
    exact linearize_feasible_of_evaluateGood hn hs hc hε' a aHat S d P.obj P.optValue
      (2 * c * Real.exp 1 * (n : ℝ) ^ d) hP.1 hgood.1 ha_opt.ge hub lc hobj
  · unfold constrLinDeg at hcon
    split_ifs at hcon with h1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
      · rw [h0, linearize_zero] at hcon
        simp only [List.mem_singleton] at hcon
        subst hcon
        have hpc : P.constr j = MvPolynomial.C ((P.constr j).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have heval : MvPolynomial.eval (vecToReal a) (P.constr j) = (P.constr j).coeff 0 := by
          conv_lhs => rw [hpc]; simp
        simp only [LinearConstraint.satisfies_iff, mul_zero, Finset.sum_const_zero, add_zero]
        rw [← heval]
        exact ha_feas j
      · rw [h1', linearize_one] at hcon
        simp only [List.mem_singleton] at hcon
        subst hcon
        have hlin : MvPolynomial.eval (vecToReal a) (P.constr j) =
            decompConst (P.constr j) +
              ∑ i : Fin n, vecToReal a i * (decompTerm (P.constr j) i).coeff 0 := by
          rw [eval_decompTerm_eq (P.constr j) (vecToReal a)]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdi : (decompTerm (P.constr j) i).totalDegree = 0 :=
            Nat.eq_zero_of_le_zero (totalDegree_decompTerm_le h1 i)
          have hci : decompTerm (P.constr j) i =
              MvPolynomial.C ((decompTerm (P.constr j) i).coeff 0) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdi
          conv_lhs => rw [hci]; simp
        simp only [LinearConstraint.satisfies_iff]
        rw [← hlin]
        exact ha_feas j
    · exact linearize_feasible_of_evaluateGood hn hs hc hε' a aHat S d (P.constr j) (P.lower j)
        (P.upper j) (hP.2 j) (hgood.2 j) (ha_feas j).1 (ha_feas j).2 lc hcon

/-- Rounding concentration for a degree-`≤ 1` polynomial `q` via `randomized_rounding_linear_tight`:
`|q(z) - q(y)| > linCoeffMax q * √(f * n * ln n)` with probability at most `2 / n ^ (2 * f)`. -/
private theorem rounding_deg_le_one_fail_prob {n f : ℕ} (hn : 2 ≤ n)
    (q : MvPolynomial (Fin n) ℝ) (hq : q.totalDegree ≤ 1)
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ((roundingPMF y hy).toOuterMeasure
      {z | linCoeffMax q * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
            |MvPolynomial.eval (vecToReal z) q - MvPolynomial.eval y q|}).toReal ≤
      2 / (n : ℝ) ^ (2 * f) := by
  have heval_lin : ∀ x : Fin n → ℝ,
      MvPolynomial.eval x q = decompConst q + ∑ i : Fin n, (decompTerm q i).coeff 0 * x i := by
    intro x
    rw [eval_decompTerm_eq q x]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : (decompTerm q i).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (totalDegree_decompTerm_le hq i)
    have hci : decompTerm q i = MvPolynomial.C ((decompTerm q i).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdi
    rw [mul_comm]
    conv_lhs => rw [hci]
    simp
  have hset : {z : Fin n → Bool | linCoeffMax q * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
        |MvPolynomial.eval (vecToReal z) q - MvPolynomial.eval y q|} =
      {z : Fin n → Bool | linCoeffMax q * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
        |∑ i : Fin n, (decompTerm q i).coeff 0 * boolToReal (z i) -
          ∑ i : Fin n, (decompTerm q i).coeff 0 * y i|} := by
    ext z
    simp only [Set.mem_ofPred_eq, heval_lin, vecToReal_apply, add_sub_add_left_eq_sub]
  rw [hset]
  exact randomized_rounding_linear_tight (f := f) hn (linCoeffMax_nonneg q)
    (fun i ↦ (decompTerm q i).coeff 0) y hy (abs_decompTerm_coeff_zero_le_linCoeffMax q)

/-- Exact-probability guarantee for `\textsc{LA-PTAS}` (`main.tex:398-404, 663-689`):
with probability at least `1 - pipFailBound n m d f`, `\textsc{LA-PTAS}` outputs `(S, z)`
satisfying BOTH:
1. `P.evalObj z ≥ P.optValue - (ε + 4 c e d (d - 1) * error / s) * n ^ d`, and
2. `PipLinCheck P f z` (every degree-`≤ 1` constraint holds within
   `± linCoeffMax * √(f n ln n)`). -/
theorem laPtas_approx_prob {n m s d f T : ℕ} [NeZero n] (hn : 2 ≤ n) (hf : 1 ≤ f) (hs1 : 1 ≤ s)
    {c β ε : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε : 0 < ε)
    (P : PolynomialIntegerProgram n m) (hP : IsSmoothPIP c d P)
    (a aHat : Fin n → Bool) (ha_feas : P.IsFeasibleSol a) (ha_opt : P.evalObj a = P.optValue)
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n /
      min (laPtasEps c ε d) (laPtasEps c ε d ^ 2) ≤ (s : ℝ))
    (hT : 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ ε * (n : ℝ) ^ d / 4)
    (hn_round : (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ ε * (n : ℝ) ^ d / 4) :
    1 - pipFailBound n m d f ≤
      ((laPtasPMF (s := s) P c (laPtasEps c ε d) d T f aHat).toOuterMeasure
        {q | P.optValue -
              (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d ≤
              P.evalObj q.2 ∧
            PipLinCheck P f q.2}).toReal := by
  set ε' : ℝ := laPtasEps c ε d
  have hε'_pos : 0 < ε' := laPtasEps_pos hc hε d
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hP_sm := (isSmoothPIP_iff c d P).mp hP
  let goodOut : Set ((Fin s → Fin n) × (Fin n → Bool)) :=
    {q | P.optValue -
          (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
            (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d ≤
          P.evalObj q.2 ∧
        PipLinCheck P f q.2}
  have hstep : ∀ S ∈ (samplePMF n s).support, PipEvaluateGood P d a c ε' S →
      (((laPtasRoundPMF P c ε' d T f S aHat).map (S, ·)).toOuterMeasure goodOutᶜ).toReal ≤
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := by
    intro S _ hSgood
    let eIdx : Fin (s + 1) := ⟨predictionErrorNat S a aHat,
      Nat.lt_succ_of_le (predictionErrorNat_le S a aHat)⟩
    have heIdx_val : (eIdx : ℝ) = predictionError S a aHat := by
      dsimp only [eIdx]
      exact (predictionError_eq_natCast S a aHat).symm
    set B : ℝ := 2 * c * Real.exp 1 * (n : ℝ) ^ d
    have hopt_abs : |P.optValue| ≤ B := by
      rw [← ha_opt, PolynomialIntegerProgram.evalObj_eq]
      exact abs_eval_le_two_mul_c_mul_e_mul_pow hn hc hP_sm.1 fun i ↦ abs_boolToReal_le_one (a i)
    have hopt_bounds := abs_le.mp hopt_abs
    let pred : ℝ → Prop := fun M ↦
      (LinearSystemFeasible (pipLinearSystem P c ε' (eIdx : ℝ) d M S aHat)).Nonempty
    have hanti : ∀ x y, x ≤ y → pred y → pred x := fun x y hxy ⟨v, hv⟩ ↦
      ⟨v, pipLinearSystem_feasible_mono P c ε' (eIdx : ℝ) d hxy S aHat hv⟩
    have hpred_opt : pred P.optValue := by
      refine ⟨vecToReal a, ?_⟩
      rw [heIdx_val]
      exact pipLinearSystem_feasible_of_good hn hs1 hc hε'_pos.le P hP ha_feas ha_opt hSgood
    have hbs := binarySearchInterval_guarantee pred hanti T hopt_bounds.1 hopt_bounds.2 hpred_opt
    set M_e : ℝ := pipSearchThreshold P c ε' (eIdx : ℝ) d T S aHat
    have hM_feas : pred M_e := hbs.1
    have hM_lb : P.optValue - 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ M_e := by
      have h2B : B - (-B) = 4 * c * Real.exp 1 * (n : ℝ) ^ d := by dsimp only [B]; ring
      change P.optValue - 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤
        (binarySearchInterval pred T (-B) B).1
      simpa only [h2B] using hbs.2
    set y : Fin n → ℝ := pipLPSolve P c ε' (eIdx : ℝ) d T S aHat
    have hy_Icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := pipLPSolve_mem_Icc P c ε' (eIdx : ℝ) d T S aHat
    have hy_feas := (mem_linearSystemFeasible_iff _ _).mp
      (pipLPSolve_spec P c ε' (eIdx : ℝ) d T S aHat hM_feas)
    have herr_nonneg : 0 ≤ (eIdx : ℝ) := Nat.cast_nonneg _
    have hy_obj : M_e - linErrRadius n s c ε' (eIdx : ℝ) d ≤ MvPolynomial.eval y P.obj := by
      have hsat_obj : ∀ lc ∈ linearize c ε' (eIdx : ℝ) d P.obj M_e B S aHat, lc.Satisfies y :=
        fun lc hlc ↦ hy_feas.2 lc (List.mem_append_left _ hlc)
      exact (linearize_error_dependence hc hε'_pos.le herr_nonneg S aHat hy_Icc d P.obj M_e B
        ((isSmooth_iff c d P.obj).mp hP_sm.1).1 hsat_obj).1
    have hy_lin : ∀ j : Fin m, (P.constr j).totalDegree ≤ 1 →
        P.lower j ≤ MvPolynomial.eval y (P.constr j) ∧
          MvPolynomial.eval y (P.constr j) ≤ P.upper j := by
      intro j hj1
      have hsat_j : ∀ lc ∈ linearize c ε' (eIdx : ℝ) (constrLinDeg d (P.constr j)) (P.constr j)
          (P.lower j) (P.upper j) S aHat, lc.Satisfies y :=
        fun lc hlc ↦ hy_feas.2 lc (by
          simp only [pipLinearSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and]
          exact Or.inr ⟨j, hlc⟩)
      have hdeg_eq : constrLinDeg d (P.constr j) = (P.constr j).totalDegree := by
        unfold constrLinDeg
        simp [hj1]
      rw [hdeg_eq] at hsat_j
      have hdep := linearize_error_dependence hc hε'_pos.le herr_nonneg S aHat hy_Icc
        (P.constr j).totalDegree (P.constr j) (P.lower j) (P.upper j) le_rfl hsat_j
      have hrad0 : linErrRadius n s c ε' (eIdx : ℝ) (P.constr j).totalDegree = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with h0 | h1'
        · rw [h0, linErrRadius_eq]; simp
        · rw [h1', linErrRadius_eq]; simp
      rw [hrad0, sub_zero, add_zero] at hdep
      exact hdep
    let badObj : Set (Fin n → Bool) :=
      {z | (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) <
          |MvPolynomial.eval (vecToReal z) P.obj - MvPolynomial.eval y P.obj|}
    let badLin (j : Fin m) : Set (Fin n → Bool) :=
      {z | (P.constr j).totalDegree ≤ 1 ∧
        linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
          |MvPolynomial.eval (vecToReal z) (P.constr j) - MvPolynomial.eval y (P.constr j)|}
    let badRound : Set (Fin n → Bool) :=
      badObj ∪ ⋃ j ∈ (Finset.univ : Finset (Fin m)), badLin j
    have hgood_z : ∀ z : Fin n → Bool, z ∉ badRound →
        (S, z) ∈ goodOut := by
      intro z hz
      simp only [badRound, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hz
      have hobj_z : |MvPolynomial.eval (vecToReal z) P.obj - MvPolynomial.eval y P.obj| ≤
          (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) := by
        simpa only [badObj, Set.mem_ofPred_eq, not_lt] using hz.1
      have hlin_err := linErrRadius_laPtasEps_le (n := n) (s := s) (d := d) (errVal := (eIdx : ℝ))
        hc hε
      rw [heIdx_val] at hlin_err
      have hobj_ge : P.optValue -
          (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
            (predictionError S a aHat / (s : ℝ))) * (n : ℝ) ^ d ≤ P.evalObj z := by
        rw [PolynomialIntegerProgram.evalObj_eq]
        have habs := (abs_le.mp hobj_z).1
        have hlin_e : linErrRadius n s c ε' (eIdx : ℝ) d ≤
            (ε / 2 + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
              (predictionError S a aHat / (s : ℝ))) * (n : ℝ) ^ d := by
          simpa only [ε', heIdx_val] using hlin_err
        linarith
      have hlin_ok : PipLinCheck P f z := by
        intro j hj1
        have hnotj : ¬((P.constr j).totalDegree ≤ 1 ∧
            linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
              |MvPolynomial.eval (vecToReal z) (P.constr j) - MvPolynomial.eval y (P.constr j)|) :=
          hz.2 j trivial
        have hle : |MvPolynomial.eval (vecToReal z) (P.constr j) -
            MvPolynomial.eval y (P.constr j)| ≤
            linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) := by
          by_contra hlt
          exact hnotj ⟨hj1, not_le.mp hlt⟩
        have habs := abs_le.mp hle
        have hyj := hy_lin j hj1
        constructor <;> linarith
      exact ⟨hobj_ge, hlin_ok⟩
    let yFam (e : Fin (s + 1)) : Fin n → ℝ := pipLPSolve P c ε' (e : ℝ) d T S aHat
    let hyFam (e : Fin (s + 1)) : ∀ i, yFam e i ∈ Set.Icc (0 : ℝ) 1 :=
      pipLPSolve_mem_Icc P c ε' (e : ℝ) d T S aHat
    let piRound : PMF (Fin (s + 1) → (Fin n → Bool)) :=
      Cslib.Probability.PMF.pi fun e : Fin (s + 1) ↦ roundingPMF (yFam e) (hyFam e)
    have hmap_eq : (laPtasRoundPMF P c ε' d T f S aHat).map (S, ·) =
        piRound.map (fun cand ↦ (S, bestPipCand P f cand)) := by
      rw [laPtasRoundPMF, PMF.map_comp]
      rfl
    rw [hmap_eq, PMF.toOuterMeasure_map_apply]
    have hpre_sub : (fun cand ↦ (S, bestPipCand P f cand)) ⁻¹' goodOutᶜ ⊆
        (fun cand : Fin (s + 1) → (Fin n → Bool) ↦ cand eIdx) ⁻¹' badRound := by
      intro cand hcand
      by_contra hnot
      have hgood_e := hgood_z (cand eIdx) hnot
      have hbest := bestPipCand_spec P f cand hgood_e.2
      exact hcand ⟨hgood_e.1.trans hbest.2, hbest.1⟩
    have hmono : piRound.toOuterMeasure ((fun cand ↦ (S, bestPipCand P f cand)) ⁻¹' goodOutᶜ) ≤
        (piRound.map (fun cand ↦ cand eIdx)).toOuterMeasure badRound := by
      rw [PMF.toOuterMeasure_map_apply]
      exact MeasureTheory.measure_mono hpre_sub
    have hmarg : piRound.map (fun cand ↦ cand eIdx) = roundingPMF y hy_Icc :=
      Cslib.Probability.PMF.pi_map_eval (fun e ↦ roundingPMF (yFam e) (hyFam e)) eIdx
    rw [hmarg] at hmono
    have htoReal_mono :
        (piRound.toOuterMeasure ((fun cand ↦ (S, bestPipCand P f cand)) ⁻¹' goodOutᶜ)).toReal ≤
        ((roundingPMF y hy_Icc).toOuterMeasure badRound).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono
    have hbadObj_le : ((roundingPMF y hy_Icc).toOuterMeasure badObj).toReal ≤
        (n : ℝ) ^ d / (n : ℝ) ^ f := by
      have hgood := randomized_rounding_smooth_poly (f := f) hn hf hc P.obj hP_sm.1 y hy_Icc
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (roundingPMF y hy_Icc)
        {z | |MvPolynomial.eval (vecToReal z) P.obj - MvPolynomial.eval y P.obj| ≤
              (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
                Real.sqrt (Real.log n)}
      have hcompl : badObj =
          {z | |MvPolynomial.eval (vecToReal z) P.obj - MvPolynomial.eval y P.obj| ≤
                (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
                  Real.sqrt (Real.log n)}ᶜ := by
        ext z
        simp [badObj]
      rw [← hcompl] at hadd
      rw [zpow_sub₀ hn_pos.ne', zpow_natCast, zpow_natCast] at hgood
      linarith
    have hbadLin_le : ∀ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badLin j)).toReal ≤
        (n : ℝ) ^ d / (n : ℝ) ^ f := by
      intro j
      by_cases hj1 : (P.constr j).totalDegree ≤ 1
      · have hsub_j : badLin j ⊆
            {z | linCoeffMax (P.constr j) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
              |MvPolynomial.eval (vecToReal z) (P.constr j) - MvPolynomial.eval y (P.constr j)|} :=
          fun _ hz ↦ hz.2
        have h1 := (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub_j)).trans
          (rounding_deg_le_one_fail_prob (f := f) hn (P.constr j) hj1 y hy_Icc)
        refine h1.trans ?_
        have h2le : (2 : ℝ) ≤ (n : ℝ) ^ f := by
          have : 2 ≤ n ^ f := (hn.trans_eq (pow_one n).symm).trans
            (Nat.pow_le_pow_right (by omega) hf)
          exact_mod_cast this
        have h1le : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
        have hpow2f : (n : ℝ) ^ (2 * f) = (n : ℝ) ^ f * (n : ℝ) ^ f := by rw [two_mul, pow_add]
        rw [hpow2f, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos_f : (0 : ℝ) < (n : ℝ) ^ f := by positivity
        nlinarith
      · have hempty : badLin j = ∅ := by
          ext z
          simp [badLin, hj1]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
    have hfin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (roundingPMF y hy_Icc).toOuterMeasure (badLin j) ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hunion : (roundingPMF y hy_Icc).toOuterMeasure badRound ≤
        (roundingPMF y hy_Icc).toOuterMeasure badObj +
          ∑ j : Fin m, (roundingPMF y hy_Icc).toOuterMeasure (badLin j) := by
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      exact MeasureTheory.measure_biUnion_finset_le (μ := (roundingPMF y hy_Icc).toOuterMeasure)
        Finset.univ badLin
    have htoReal_u : ((roundingPMF y hy_Icc).toOuterMeasure badRound).toReal ≤
        ((roundingPMF y hy_Icc).toOuterMeasure badObj).toReal +
          ∑ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badLin j)).toReal := by
      have h1 := ENNReal.toReal_le_add hunion
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
      rwa [ENNReal.toReal_sum hfin] at h1
    have hsum_lin : ∑ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badLin j)).toReal ≤
        (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) := by
      calc
        ∑ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badLin j)).toReal
          ≤ ∑ _j : Fin m, ((n : ℝ) ^ d / (n : ℝ) ^ f) :=
            Finset.sum_le_sum fun j _ ↦ hbadLin_le j
        _ = (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) := by simp
    have halg : (n : ℝ) ^ d / (n : ℝ) ^ f + (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) =
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := by ring
    linarith
  have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (samplePMF n s) (fun S ↦ (laPtasRoundPMF P c ε' d T f S aHat).map (S, ·))
    {S | PipEvaluateGood P d a c ε' S} goodOutᶜ (by positivity) hstep
  have hsample := pipEvaluateGood_compl_prob (f := f) hn hc hβ1 hβc hε'_pos P hP a hs
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (laPtasPMF (s := s) P c ε' d T f aHat) goodOut
  have hcomb : 4 * ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) +
      ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f = pipFailBound n m d f := by
    unfold pipFailBound
    rw [pow_succ]
    field_simp
    ring
  have hfail' : ((laPtasPMF (s := s) P c ε' d T f aHat).toOuterMeasure goodOutᶜ).toReal ≤
      ((samplePMF n s).toOuterMeasure {S | ¬PipEvaluateGood P d a c ε' S}).toReal +
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := hfail
  change 1 - pipFailBound n m d f ≤
    ((laPtasPMF (s := s) P c ε' d T f aHat).toOuterMeasure goodOut).toReal
  linarith

/-- **Theorem `general_theorem`** (`main.tex:398-404, 663-689`):
given a feasible `c`-smooth degree-`d` PIP with `n ≥ 2` variables and `m` constraints, choosing `f`
with `2 (m + 1) (n + 4) n ^ d ≤ n ^ (f + 1)` (as in `main.tex:671`), `\textsc{LA-PTAS}` outputs a
binary vector `z` with probability at least `1 / 2` such that
`P.evalObj z ≥ P.optValue - (ε + 4 c e d (d - 1) * error / s) * n ^ d`
(and every degree-`≤ 1` constraint holds within `± linCoeffMax * √(f n ln n)`). -/
theorem laPtas_approx {n m s d f T : ℕ} [NeZero n] (hn : 2 ≤ n) (hf : 1 ≤ f) (hs1 : 1 ≤ s)
    {c β ε : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε : 0 < ε)
    (P : PolynomialIntegerProgram n m) (hP : IsSmoothPIP c d P)
    (a aHat : Fin n → Bool) (ha_feas : P.IsFeasibleSol a) (ha_opt : P.evalObj a = P.optValue)
    (hf_bound : 2 * ((m : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ d ≤ (n : ℝ) ^ (f + 1))
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n /
      min (laPtasEps c ε d) (laPtasEps c ε d ^ 2) ≤ (s : ℝ))
    (hT : 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ ε * (n : ℝ) ^ d / 4)
    (hn_round : (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ ε * (n : ℝ) ^ d / 4) :
    (1 : ℝ) / 2 ≤
      ((laPtasPMF (s := s) P c (laPtasEps c ε d) d T f aHat).toOuterMeasure
        {q | P.optValue -
              (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d ≤
              P.evalObj q.2 ∧
            PipLinCheck P f q.2}).toReal := by
  have hprob := laPtas_approx_prob hn hf hs1 hc hβ1 hβc hε P hP a aHat ha_feas ha_opt hs hT
    hn_round
  have hfail_le : pipFailBound n m d f ≤ 1 / 2 := by
    unfold pipFailBound
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ (f + 1) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

/-- Simultaneous objective and all-constraint approximate feasibility at the true prediction error
`predictionError S a aHat`: with probability at least `1 - pipFailBound n m d f`,
`laPtasFixedErrorPMF` outputs `(S, z)` satisfying BOTH the objective guarantee AND
`P.constr j z ∈ [P.lower j, P.upper j] ± (ε + 4 c e d (d - 1) * error / s) * n ^ d` for ALL `j`
(matching `main.tex:380, 679`). -/
theorem laPtasFixedError_approx_feasible {n m s d f T : ℕ} [NeZero n] (hn : 2 ≤ n) (hf : 1 ≤ f)
    (hs1 : 1 ≤ s) {c β ε : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β)
    (hε : 0 < ε) (P : PolynomialIntegerProgram n m) (hP : IsSmoothPIP c d P)
    (a aHat : Fin n → Bool) (ha_feas : P.IsFeasibleSol a) (ha_opt : P.evalObj a = P.optValue)
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n /
      min (laPtasEps c ε d) (laPtasEps c ε d ^ 2) ≤ (s : ℝ))
    (hT : 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ ε * (n : ℝ) ^ d / 4)
    (hn_round : (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ ε * (n : ℝ) ^ d / 4) :
    1 - pipFailBound n m d f ≤
      ((laPtasFixedErrorPMF (s := s) P c (laPtasEps c ε d) d T
        (fun S ↦ predictionError S a aHat) aHat).toOuterMeasure
        {q | let tol := (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d
             P.optValue - tol ≤ P.evalObj q.2 ∧
             ∀ j : Fin m, P.lower j - tol ≤ MvPolynomial.eval (vecToReal q.2) (P.constr j) ∧
               MvPolynomial.eval (vecToReal q.2) (P.constr j) ≤ P.upper j + tol}).toReal := by
  set ε' : ℝ := laPtasEps c ε d
  have hε'_pos : 0 < ε' := laPtasEps_pos hc hε d
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hP_sm := (isSmoothPIP_iff c d P).mp hP
  let goodOut : Set ((Fin s → Fin n) × (Fin n → Bool)) :=
    {q | let tol := (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
            (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d
         P.optValue - tol ≤ P.evalObj q.2 ∧
         ∀ j : Fin m, P.lower j - tol ≤ MvPolynomial.eval (vecToReal q.2) (P.constr j) ∧
           MvPolynomial.eval (vecToReal q.2) (P.constr j) ≤ P.upper j + tol}
  have hstep : ∀ S ∈ (samplePMF n s).support, PipEvaluateGood P d a c ε' S →
      let y := pipLPSolve P c ε' (predictionError S a aHat) d T S aHat
      let hy := pipLPSolve_mem_Icc P c ε' (predictionError S a aHat) d T S aHat
      (((roundingPMF y hy).map (S, ·)).toOuterMeasure goodOutᶜ).toReal ≤
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := by
    intro S _ hSgood
    set err := predictionError S a aHat
    have herr_nonneg : 0 ≤ err := predictionError_nonneg S a aHat
    set B : ℝ := 2 * c * Real.exp 1 * (n : ℝ) ^ d
    have hopt_abs : |P.optValue| ≤ B := by
      rw [← ha_opt, PolynomialIntegerProgram.evalObj_eq]
      exact abs_eval_le_two_mul_c_mul_e_mul_pow hn hc hP_sm.1 fun i ↦ abs_boolToReal_le_one (a i)
    have hopt_bounds := abs_le.mp hopt_abs
    let pred : ℝ → Prop := fun M ↦
      (LinearSystemFeasible (pipLinearSystem P c ε' err d M S aHat)).Nonempty
    have hanti : ∀ x y, x ≤ y → pred y → pred x := fun x y hxy ⟨v, hv⟩ ↦
      ⟨v, pipLinearSystem_feasible_mono P c ε' err d hxy S aHat hv⟩
    have hpred_opt : pred P.optValue :=
      ⟨vecToReal a, pipLinearSystem_feasible_of_good hn hs1 hc hε'_pos.le P hP ha_feas ha_opt
        hSgood⟩
    have hbs := binarySearchInterval_guarantee pred hanti T hopt_bounds.1 hopt_bounds.2 hpred_opt
    set M_e : ℝ := pipSearchThreshold P c ε' err d T S aHat
    have hM_lb : P.optValue - 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ M_e := by
      have h2B : B - (-B) = 4 * c * Real.exp 1 * (n : ℝ) ^ d := by dsimp only [B]; ring
      change P.optValue - 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤
        (binarySearchInterval pred T (-B) B).1
      simpa only [h2B] using hbs.2
    set y : Fin n → ℝ := pipLPSolve P c ε' err d T S aHat
    have hy_Icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := pipLPSolve_mem_Icc P c ε' err d T S aHat
    have hy_feas := (mem_linearSystemFeasible_iff _ _).mp
      (pipLPSolve_spec P c ε' err d T S aHat hbs.1)
    have hy_obj : M_e - linErrRadius n s c ε' err d ≤ MvPolynomial.eval y P.obj := by
      have hsat_obj : ∀ lc ∈ linearize c ε' err d P.obj M_e B S aHat, lc.Satisfies y :=
        fun lc hlc ↦ hy_feas.2 lc (List.mem_append_left _ hlc)
      exact (linearize_error_dependence hc hε'_pos.le herr_nonneg S aHat hy_Icc d P.obj M_e B
        ((isSmooth_iff c d P.obj).mp hP_sm.1).1 hsat_obj).1
    have hy_con : ∀ j : Fin m,
        P.lower j - linErrRadius n s c ε' err d ≤ MvPolynomial.eval y (P.constr j) ∧
          MvPolynomial.eval y (P.constr j) ≤ P.upper j + linErrRadius n s c ε' err d := by
      intro j
      have hsat_j : ∀ lc ∈ linearize c ε' err (constrLinDeg d (P.constr j)) (P.constr j)
          (P.lower j) (P.upper j) S aHat, lc.Satisfies y :=
        fun lc hlc ↦ hy_feas.2 lc (by
          simp only [pipLinearSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and]
          exact Or.inr ⟨j, hlc⟩)
      unfold constrLinDeg at hsat_j
      split_ifs at hsat_j with hj1
      · have hdep := linearize_error_dependence hc hε'_pos.le herr_nonneg S aHat hy_Icc
          (P.constr j).totalDegree (P.constr j) (P.lower j) (P.upper j) le_rfl hsat_j
        have hrad0 : linErrRadius n s c ε' err (P.constr j).totalDegree = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with h0 | h1'
          · rw [h0, linErrRadius_eq]; simp
          · rw [h1', linErrRadius_eq]; simp
        rw [hrad0, sub_zero, add_zero] at hdep
        have hrad_nn : 0 ≤ linErrRadius n s c ε' err d := by
          rw [linErrRadius_eq]
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos d with rfl | hdpos
            · simp
            · have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hdpos
              nlinarith
          have h1 : 0 ≤ (4 * c * Real.exp 1 + 2) * ((d : ℝ) * ((d : ℝ) - 1)) * ε' := by positivity
          have h2 : 0 ≤ 4 * c * Real.exp 1 * ((d : ℝ) * ((d : ℝ) - 1)) * (err / (s : ℝ)) := by
            positivity
          refine mul_nonneg ?_ (by positivity)
          linarith
        exact ⟨by linarith [hdep.1], by linarith [hdep.2]⟩
      · exact linearize_error_dependence hc hε'_pos.le herr_nonneg S aHat hy_Icc d (P.constr j)
          (P.lower j) (P.upper j) ((isSmooth_iff c d (P.constr j)).mp (hP_sm.2 j)).1 hsat_j
    let badPoly (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → Bool) :=
      {z | (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) <
          |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|}
    have hbad_single : ∀ p : MvPolynomial (Fin n) ℝ, IsSmooth c d p →
        ((roundingPMF y hy_Icc).toOuterMeasure (badPoly p)).toReal ≤
          (n : ℝ) ^ d / (n : ℝ) ^ f := fun p hp ↦ by
      have hgood := randomized_rounding_smooth_poly (f := f) hn hf hc p hp y hy_Icc
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (roundingPMF y hy_Icc)
        {z | |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p| ≤
              (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
                Real.sqrt (Real.log n)}
      have hcompl : badPoly p =
          {z | |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p| ≤
                (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
                  Real.sqrt (Real.log n)}ᶜ := by
        ext z; simp [badPoly]
      rw [← hcompl] at hadd
      rw [zpow_sub₀ hn_pos.ne', zpow_natCast, zpow_natCast] at hgood
      linarith
    dsimp only
    rw [PMF.toOuterMeasure_map_apply]
    have hpre_sub : (S, ·) ⁻¹' goodOutᶜ ⊆
        badPoly P.obj ∪ ⋃ j ∈ (Finset.univ : Finset (Fin m)), badPoly (P.constr j) := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
      apply hz
      have hlin_e := linErrRadius_laPtasEps_le (n := n) (s := s) (d := d) (errVal := err) hc hε
      have hobj_z : |MvPolynomial.eval (vecToReal z) P.obj - MvPolynomial.eval y P.obj| ≤
          (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) := by
        simpa only [badPoly, Set.mem_ofPred_eq, not_lt] using hnot.1
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [PolynomialIntegerProgram.evalObj_eq]
        have := (abs_le.mp hobj_z).1
        linarith
      · have hcon_z : |MvPolynomial.eval (vecToReal z) (P.constr j) -
            MvPolynomial.eval y (P.constr j)| ≤
            (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
              Real.sqrt (Real.log n) := by
          simpa only [badPoly, Set.mem_ofPred_eq, not_lt] using hnot.2 j trivial
        have habs := abs_le.mp hcon_z
        have hyj := hy_con j
        have hε_nn : 0 ≤ ε * (n : ℝ) ^ d / 4 := by positivity
        constructor <;> linarith
    have hfin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (roundingPMF y hy_Icc).toOuterMeasure (badPoly (P.constr j)) ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hunion : (roundingPMF y hy_Icc).toOuterMeasure ((S, ·) ⁻¹' goodOutᶜ) ≤
        (roundingPMF y hy_Icc).toOuterMeasure (badPoly P.obj) +
          ∑ j : Fin m, (roundingPMF y hy_Icc).toOuterMeasure (badPoly (P.constr j)) := by
      refine (MeasureTheory.measure_mono hpre_sub).trans
        ((MeasureTheory.measure_union_le _ _).trans ?_)
      gcongr
      exact MeasureTheory.measure_biUnion_finset_le (μ := (roundingPMF y hy_Icc).toOuterMeasure)
        Finset.univ (fun j ↦ badPoly (P.constr j))
    have htoReal_u : ((roundingPMF y hy_Icc).toOuterMeasure ((S, ·) ⁻¹' goodOutᶜ)).toReal ≤
        ((roundingPMF y hy_Icc).toOuterMeasure (badPoly P.obj)).toReal +
          ∑ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badPoly (P.constr j))).toReal := by
      have h1 := ENNReal.toReal_le_add hunion
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
      rwa [ENNReal.toReal_sum hfin] at h1
    have hsum : ∑ j : Fin m,
        ((roundingPMF y hy_Icc).toOuterMeasure (badPoly (P.constr j))).toReal ≤
        (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) := by
      calc
        ∑ j : Fin m, ((roundingPMF y hy_Icc).toOuterMeasure (badPoly (P.constr j))).toReal
          ≤ ∑ _j : Fin m, ((n : ℝ) ^ d / (n : ℝ) ^ f) :=
            Finset.sum_le_sum fun j _ ↦ hbad_single (P.constr j) (hP_sm.2 j)
        _ = (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) := by simp
    have hobj_b := hbad_single P.obj hP_sm.1
    have halg : (n : ℝ) ^ d / (n : ℝ) ^ f + (m : ℝ) * ((n : ℝ) ^ d / (n : ℝ) ^ f) =
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := by ring
    linarith
  have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (samplePMF n s)
    (fun S ↦
      let y := pipLPSolve P c ε' (predictionError S a aHat) d T S aHat
      let hy := pipLPSolve_mem_Icc P c ε' (predictionError S a aHat) d T S aHat
      (roundingPMF y hy).map (S, ·))
    {S | PipEvaluateGood P d a c ε' S} goodOutᶜ (by positivity) hstep
  have hsample := pipEvaluateGood_compl_prob (f := f) hn hc hβ1 hβc hε'_pos P hP a hs
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (laPtasFixedErrorPMF (s := s) P c ε' d T (fun S ↦ predictionError S a aHat) aHat) goodOut
  have hcomb : 4 * ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) +
      ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f = pipFailBound n m d f := by
    unfold pipFailBound
    rw [pow_succ]
    field_simp
    ring
  have hfail' :
      ((laPtasFixedErrorPMF (s := s) P c ε' d T (fun S ↦ predictionError S a aHat)
        aHat).toOuterMeasure goodOutᶜ).toReal ≤
      ((samplePMF n s).toOuterMeasure {S | ¬PipEvaluateGood P d a c ε' S}).toReal +
        ((m : ℝ) + 1) * (n : ℝ) ^ d / (n : ℝ) ^ f := hfail
  change 1 - pipFailBound n m d f ≤
    ((laPtasFixedErrorPMF (s := s) P c ε' d T (fun S ↦ predictionError S a aHat)
      aHat).toOuterMeasure goodOut).toReal
  linarith

/-! ### Running-Time Bound for `\textsc{LA-PTAS}` (`main.tex:382, 403, 688`) -/

/-- Existence of `T = O(ln(c n ^ d))` binary-search steps achieving precision `≤ 1 ≤ ε n ^ d / 4`
(`main.tex:382, 669`). -/
theorem exists_binarySearchSteps {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {c ε : ℝ}
    (hc : 1 ≤ c) (hεn : 4 ≤ ε * (n : ℝ) ^ d) :
    ∃ T : ℕ,
      4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ ε * (n : ℝ) ^ d / 4 ∧
      (T : ℝ) ≤ 12 * Real.log (c * (n : ℝ) ^ d) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2_le_nd : (2 : ℝ) ≤ (n : ℝ) ^ d := by
    have : 2 ≤ n ^ d := (hn.trans_eq (pow_one n).symm).trans (Nat.pow_le_pow_right (by omega) hd)
    exact_mod_cast this
  have hcnd_ge2 : (2 : ℝ) ≤ c * (n : ℝ) ^ d := by nlinarith
  have hcnd_pos : 0 < c * (n : ℝ) ^ d := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (c * (n : ℝ) ^ d) :=
    Real.log_le_log zero_lt_two hcnd_ge2
  have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.exp_neg] at h1
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at h2
    linarith
  have he4 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog2_lb : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos ((1 : ℝ) / 2)) hexp_half
    rwa [Real.log_exp] at h
  set target : ℝ := 4 * c * Real.exp 1 * (n : ℝ) ^ d
  have htarget_pos : 0 < target := by positivity
  let T : ℕ := Nat.ceil (Real.log target / Real.log 2)
  refine ⟨T, ?_, ?_⟩
  · have hT_ge : Real.log target / Real.log 2 ≤ (T : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log target ≤ (T : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hT_ge
    have h2T : target ≤ (2 : ℝ) ^ T := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log htarget_pos] at hexp
      have hpow : Real.exp ((T : ℝ) * Real.log 2) = (2 : ℝ) ^ T := by
        rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
      rwa [hpow] at hexp
    have hle1 : target / (2 : ℝ) ^ T ≤ 1 := (div_le_one (by positivity)).mpr h2T
    have h1le : (1 : ℝ) ≤ ε * (n : ℝ) ^ d / 4 := by linarith
    exact hle1.trans h1le
  · have htarget_le : target ≤ (c * (n : ℝ) ^ d) ^ 5 := by
      have h4e : 4 * Real.exp 1 ≤ 16 := by linarith
      have h16 : (16 : ℝ) ≤ (c * (n : ℝ) ^ d) ^ 4 := by
        have h4 : (2 : ℝ) ^ 4 ≤ (c * (n : ℝ) ^ d) ^ 4 := pow_le_pow_left₀ zero_le_two hcnd_ge2 4
        norm_num at h4
        exact h4
      have hrew : target = (4 * Real.exp 1) * (c * (n : ℝ) ^ d) := by dsimp only [target]; ring
      rw [hrew, show (c * (n : ℝ) ^ d) ^ 5 = (c * (n : ℝ) ^ d) ^ 4 * (c * (n : ℝ) ^ d) by ring]
      exact mul_le_mul_of_nonneg_right (h4e.trans h16) hcnd_pos.le
    have hlog_target : Real.log target ≤ 5 * Real.log (c * (n : ℝ) ^ d) := by
      calc
        Real.log target ≤ Real.log ((c * (n : ℝ) ^ d) ^ 5) :=
          Real.log_le_log htarget_pos htarget_le
        _ = 5 * Real.log (c * (n : ℝ) ^ d) := by rw [Real.log_pow]; norm_num
    have hquot : Real.log target / Real.log 2 ≤ 10 * Real.log (c * (n : ℝ) ^ d) := by
      calc
        Real.log target / Real.log 2
          ≤ 5 * Real.log (c * (n : ℝ) ^ d) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_target hlog2_pos.le
        _ ≤ 5 * Real.log (c * (n : ℝ) ^ d) / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith [hlog_ge, hlog2_pos]) (by norm_num) hlog2_lb
        _ = 10 * Real.log (c * (n : ℝ) ^ d) := by ring
    have hceil : (T : ℝ) < Real.log target / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have : (1 : ℝ) ≤ target := by dsimp only [target]; nlinarith
        exact this)) hlog2_pos.le)
    linarith

/-- Running-time bound for `\textsc{LA-PTAS}` (`main.tex:403, 688`):
with `s ≤ n` error guesses, `T ≤ C_bs * ln(c n ^ d)` binary-search steps, and
`4 (m + 1) n ^ (d - 1)` one-sided linear constraints (`d ≥ 2`), an LP solver of cost at most
`C_LP * (max vars constrs)^(5/2)` yields total time
`≤ 64 * C_LP * C_bs * n * ln(c n ^ d) * ((m + 1) * n ^ (d - 1)) ^ (5/2)`
(`O(n ln(c n^d) (m n^(d-1))^{2.5})`). -/
theorem laPtas_runtime {n m s d T : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hs : s ≤ n)
    {c C_LP C_bs : ℝ} (hC_LP : 0 ≤ C_LP)
    (hT_log : (T : ℝ) ≤ C_bs * Real.log (c * (n : ℝ) ^ d))
    (T_LP : ℕ → ℕ → ℝ)
    (hLP : ∀ v r : ℕ, T_LP v r ≤ C_LP * (max v r : ℝ) ^ ((5 : ℝ) / 2)) :
    ((s + 1 : ℕ) : ℝ) * (T : ℝ) * T_LP n (4 * (m + 1) * n ^ (d - 1)) ≤
      64 * C_LP * C_bs * (n : ℝ) * Real.log (c * (n : ℝ) ^ d) *
        (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_le_con : n ≤ 4 * (m + 1) * n ^ (d - 1) := by
    have hpow : n ≤ n ^ (d - 1) := by
      calc
        n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : n ≤ (m + 1) * n ^ (d - 1) := hpow.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
    calc
      n ≤ (m + 1) * n ^ (d - 1) := h2
      _ ≤ 4 * ((m + 1) * n ^ (d - 1)) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 4 * (m + 1) * n ^ (d - 1) := by ring
  have hmax : max (n : ℝ) ((4 * (m + 1) * n ^ (d - 1) : ℕ) : ℝ) =
      4 * (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) := by
    rw [max_eq_right (Nat.cast_le.mpr hn_le_con)]
    push_cast
    ring
  have h4pow : (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul zero_le_two]
    norm_num
  have hLP_step : T_LP n (4 * (m + 1) * n ^ (d - 1)) ≤
      32 * C_LP * (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2) := by
    have h0 := hLP n (4 * (m + 1) * n ^ (d - 1))
    rw [hmax, Real.mul_rpow (by norm_num) (by positivity), h4pow] at h0
    linarith
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : s + 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hs1_nn : 0 ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg (s + 1)
  have hlog_nn : 0 ≤ C_bs * Real.log (c * (n : ℝ) ^ d) := hT_nn.trans hT_log
  calc
    ((s + 1 : ℕ) : ℝ) * (T : ℝ) * T_LP n (4 * (m + 1) * n ^ (d - 1))
      ≤ ((s + 1 : ℕ) : ℝ) * (T : ℝ) *
          (32 * C_LP * (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hLP_step (mul_nonneg hs1_nn hT_nn)
    _ ≤ (2 * (n : ℝ)) * (C_bs * Real.log (c * (n : ℝ) ^ d)) *
          (32 * C_LP * (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hs1 hT_log hT_nn (by positivity)
    _ = 64 * C_LP * C_bs * (n : ℝ) * Real.log (c * (n : ℝ) ^ d) *
          (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2) := by ring

/-! ### Algorithm `\textsc{LAA-General}` and Theorem `general-fixed-time` (`main.tex:407-419`) -/

/-- Product probability space for `\textsc{LAA-General}`: joint randomness of `\textsc{LA-PTAS}`
and a parallel `α`-approximation algorithm `ALG` on sample space `Ω_ALG` (`main.tex:412-419`). -/
abbrev LaaGeneralSpace (n s : ℕ) (Ω_ALG : Type*) : Type _ :=
  ((Fin s → Fin n) × (Fin n → Bool)) × Ω_ALG

/-- Joint probability measure of `\textsc{LAA-General}` for predictor `aHat`, combining
`\textsc{LA-PTAS}` independently with `μ_ALG`. -/
noncomputable def laaGeneralMeasure {n m s : ℕ} [NeZero n] {Ω_ALG : Type*}
    [MeasurableSpace Ω_ALG] (P : PolynomialIntegerProgram n m)
    (c ε' : ℝ) (d T f : ℕ) (μ_ALG : Measure Ω_ALG) (aHat : Fin n → Bool) :
    Measure (LaaGeneralSpace n s Ω_ALG) :=
  (laPtasPMF (s := s) P c ε' d T f aHat).toMeasure.prod μ_ALG

/-- Objective value output by `\textsc{LAA-General}`: the maximum of `\textsc{LA-PTAS}` and the
parallel `α`-approximation algorithm `ALG` (`main.tex:413-418`). -/
noncomputable def laaGeneralVal {n m s : ℕ} {Ω_ALG : Type*} (P : PolynomialIntegerProgram n m)
    (val_ALG : Ω_ALG → ℝ) (ω : LaaGeneralSpace n s Ω_ALG) : ℝ :=
  max (P.evalObj ω.1.2) (val_ALG ω.2)

/-- Observed prediction error on the sample `S` drawn by `\textsc{LAA-General}`. -/
def laaGeneralErr {n s : ℕ} {Ω_ALG : Type*} (a aHat : Fin n → Bool)
    (ω : LaaGeneralSpace n s Ω_ALG) : ℝ :=
  predictionError ω.1.1 a aHat

/-- Helper: real measure of any set under a probability measure is at most `1`. -/
private theorem measureReal_le_one_pip {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := s))).trans_eq ENNReal.toReal_one

/-- **Theorem `general-fixed-time`** (`main.tex:415-419`):
combining `\textsc{LA-PTAS}` in parallel with any (deterministic or randomized) algorithm `ALG`
achieving at least `α * P.optValue` with probability at least `1 - η_ALG`, `\textsc{LAA-General}`
outputs a solution of value at least
`max (P.optValue - (ε + 4 c e d (d - 1) * error / s) * n ^ d) (α * P.optValue)`
with probability at least `1 - pipFailBound n m d f - η_ALG` (which is `≥ 1/2 - η_ALG` at the
Theorem `general_theorem` threshold and `1 - o(1)` for `f` chosen with `pipFailBound → 0`). -/
theorem laaGeneral_guarantee {n m s d f T : ℕ} [NeZero n] {Ω_ALG : Type*}
    [MeasurableSpace Ω_ALG] (hn : 2 ≤ n) (hf : 1 ≤ f) (hs1 : 1 ≤ s)
    {c β ε α η_ALG : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε : 0 < ε)
    (P : PolynomialIntegerProgram n m) (hP : IsSmoothPIP c d P)
    (a aHat : Fin n → Bool) (ha_feas : P.IsFeasibleSol a) (ha_opt : P.evalObj a = P.optValue)
    (μ_ALG : Measure Ω_ALG) [IsProbabilityMeasure μ_ALG] (val_ALG : Ω_ALG → ℝ)
    (hALG : 1 - η_ALG ≤ μ_ALG.real {ω | α * P.optValue ≤ val_ALG ω})
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n /
      min (laPtasEps c ε d) (laPtasEps c ε d ^ 2) ≤ (s : ℝ))
    (hT : 4 * c * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ ε * (n : ℝ) ^ d / 4)
    (hn_round : (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ ε * (n : ℝ) ^ d / 4) :
    1 - pipFailBound n m d f - η_ALG ≤
      (laaGeneralMeasure (s := s) P c (laPtasEps c ε d) d T f μ_ALG aHat).real
        {ω | max (P.optValue -
                (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                  (laaGeneralErr a aHat ω / (s : ℝ))) * (n : ℝ) ^ d)
              (α * P.optValue) ≤
            laaGeneralVal P val_ALG ω} := by
  set ε' : ℝ := laPtasEps c ε d
  set μ₁ : Measure ((Fin s → Fin n) × (Fin n → Bool)) :=
    (laPtasPMF (s := s) P c ε' d T f aHat).toMeasure
  have : IsProbabilityMeasure μ₁ := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure (laaGeneralMeasure (s := s) P c ε' d T f μ_ALG aHat) :=
    Measure.prod.instIsProbabilityMeasure _ _
  let good₁ : Set ((Fin s → Fin n) × (Fin n → Bool)) :=
    {q | P.optValue -
          (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
            (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d ≤
          P.evalObj q.2 ∧
        PipLinCheck P f q.2}
  let good₂ : Set Ω_ALG := {ω | α * P.optValue ≤ val_ALG ω}
  let target : Set (LaaGeneralSpace n s Ω_ALG) :=
    {ω | max (P.optValue -
              (ε + 4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                (laaGeneralErr a aHat ω / (s : ℝ))) * (n : ℝ) ^ d)
            (α * P.optValue) ≤
          laaGeneralVal P val_ALG ω}
  have hprod_sub : good₁ ×ˢ good₂ ⊆ target := by
    intro ⟨q, ω₂⟩ ⟨hq, hω₂⟩
    exact max_le_max hq.1 hω₂
  have hμ₁_good : 1 - pipFailBound n m d f ≤ μ₁.real good₁ := by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.to_countable good₁).measurableSet]
    exact laPtas_approx_prob hn hf hs1 hc hβ1 hβc hε P hP a aHat ha_feas ha_opt hs hT hn_round
  have hprod_val :
      (laaGeneralMeasure (s := s) P c ε' d T f μ_ALG aHat).real (good₁ ×ˢ good₂) =
        μ₁.real good₁ * μ_ALG.real good₂ := by
    change (μ₁.prod μ_ALG).real (good₁ ×ˢ good₂) = μ₁.real good₁ * μ_ALG.real good₂
    rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hmono :
      (laaGeneralMeasure (s := s) P c ε' d T f μ_ALG aHat).real (good₁ ×ˢ good₂) ≤
        (laaGeneralMeasure (s := s) P c ε' d T f μ_ALG aHat).real target :=
    measureReal_mono hprod_sub
  have h1le1 : μ₁.real good₁ ≤ 1 := measureReal_le_one_pip μ₁ good₁
  have h2le1 : μ_ALG.real good₂ ≤ 1 := measureReal_le_one_pip μ_ALG good₂
  have hprod_ge : μ₁.real good₁ + μ_ALG.real good₂ - 1 ≤ μ₁.real good₁ * μ_ALG.real good₂ := by
    nlinarith
  change 1 - pipFailBound n m d f - η_ALG ≤
    (laaGeneralMeasure (s := s) P c ε' d T f μ_ALG aHat).real target
  linarith

/-- Running-time bound for `\textsc{LAA-General}` (`main.tex:416`): running `\textsc{LA-PTAS}` and
`ALG` in parallel takes time bounded by the maximum of `T_ALG` and the `\textsc{LA-PTAS}` bound. -/
theorem laaGeneral_runtime {n m s d T : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hs : s ≤ n)
    {c C_LP C_bs T_ALG : ℝ} (hC_LP : 0 ≤ C_LP)
    (hT_log : (T : ℝ) ≤ C_bs * Real.log (c * (n : ℝ) ^ d))
    (T_LP : ℕ → ℕ → ℝ)
    (hLP : ∀ v r : ℕ, T_LP v r ≤ C_LP * (max v r : ℝ) ^ ((5 : ℝ) / 2)) :
    max (((s + 1 : ℕ) : ℝ) * (T : ℝ) * T_LP n (4 * (m + 1) * n ^ (d - 1))) T_ALG ≤
      max (64 * C_LP * C_bs * (n : ℝ) * Real.log (c * (n : ℝ) ^ d) *
        (((m : ℝ) + 1) * (n : ℝ) ^ (d - 1)) ^ ((5 : ℝ) / 2)) T_ALG :=
  max_le_max_right T_ALG (laPtas_runtime hn hd hs hC_LP hT_log T_LP hLP)

end Papers.arxiv_2402_02062
