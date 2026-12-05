module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2409_13395.Group

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lattice-Path Area Model, Alternating Words, and `SL_3(ℤ)` Embedding

This module develops the geometric path model for `TauCeti.HeisenbergGroup ℤ`, the closed-form
normal forms for alternating `x`-`t` words in `VirtHeisenberg`, and the faithful embedding of
`VirtHeisenberg` into `SL_3(ℤ)` for Corentin Bodart, *A virtually nilpotent group whose Green series
is not D-finite* (`arXiv:2409.13395`):

1. **Lattice-path and algebraic-area model (`sec3_proof.tex`, Section 3.1)**: maps words over
   `{x, x⁻¹, y, y⁻¹}` to lattice paths in `ℤ²` with endpoint `(a, b)` and closed algebraic area
   `c = latticePathArea (heisClosedWord w)`, proving `heisWord_eval_eq_algebraicArea` and
   `heisWord_prod_eq_one_iff`, together with the Figure 1 benchmark `heisWord_figure_one_eval`.
2. **Normal form of alternating `x`-`t` words (`Papers.arxiv_2409_13395.altWordEval`)**: closed-
form
   coordinates for even and odd numbers of `t`-insertions, odd-parity non-triviality, and sharp
   identity characterizations at `m = 0, 2, 4, 6` (yielding the hyperbola condition
   `a 1 * a 2 = a 4 * a 5` at `m = 6`).
3. **Faithful embedding into `SL_3(ℤ)` (`Papers.arxiv_2409_13395.virtHeisenbergToSL3`)**: explicit
injective
   homomorphism `VirtHeisenberg →* Matrix.SpecialLinearGroup (Fin 3) ℤ` mapping `genX`, `genY`, and
   `genT` to `sl3X`, `sl3Y`, and `sl3T`.

## Main declarations

* `Papers.arxiv_2409_13395.heisStepElem`, `Papers.arxiv_2409_13395.virtStepElem`,
  `Papers.arxiv_2409_13395.heisStepVec`,
  `Papers.arxiv_2409_13395.heisPathEnd`, `Papers.arxiv_2409_13395.heisClosedWord`,
  `Papers.arxiv_2409_13395.latticePathArea`,
  `Papers.arxiv_2409_13395.heisWord_eval_eq_algebraicArea`,
  `Papers.arxiv_2409_13395.virtWord_eval_eq_algebraicArea`,
  `Papers.arxiv_2409_13395.heisWord_prod_eq_one_iff`,
  `Papers.arxiv_2409_13395.virtWord_prod_eq_one_iff`,
  `Papers.arxiv_2409_13395.heisWord_figure_one_eval`.
* `Papers.arxiv_2409_13395.altWordEval`, `Papers.arxiv_2409_13395.altWordEval_two_mul_eq`,
  `Papers.arxiv_2409_13395.altWordEval_ne_one_of_odd`,
  `Papers.arxiv_2409_13395.altWordEval_zero_eq_one_iff`,
  `Papers.arxiv_2409_13395.altWordEval_two_eq_one_iff`,
  `Papers.arxiv_2409_13395.altWordEval_four_eq_one_iff`,
  `Papers.arxiv_2409_13395.altWordEval_six_eq_one_iff`.
* `Papers.arxiv_2409_13395.sl3X`, `Papers.arxiv_2409_13395.sl3Y`,
  `Papers.arxiv_2409_13395.sl3T`,
  `Papers.arxiv_2409_13395.heisToSL3Hom`, `Papers.arxiv_2409_13395.virtHeisenbergToSL3`,
  `Papers.arxiv_2409_13395.virtHeisenbergToSL3_injective`.

## Source correspondence

* `Source_files/sec0_intro.tex`:
  * Lines 54–59 (injective embedding `vH ↪ SL_3(ℤ)` for the `SL_3(ℤ)` corollary):
    `Papers.arxiv_2409_13395.sl3X`, `Papers.arxiv_2409_13395.sl3Y`,
    `Papers.arxiv_2409_13395.sl3T`,
    `Papers.arxiv_2409_13395.virtHeisenbergToSL3`,
    `Papers.arxiv_2409_13395.virtHeisenbergToSL3_injective`.
* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Lines 3–30 (Section 3.1 lattice-path and algebraic-area model for `H_3(ℤ)` and Figure 1):
    `Papers.arxiv_2409_13395.heisPathEnd`, `Papers.arxiv_2409_13395.heisClosedWord`,
    `Papers.arxiv_2409_13395.latticePathArea`,
    `Papers.arxiv_2409_13395.heisWord_eval_eq_algebraicArea`,
    `Papers.arxiv_2409_13395.heisWord_prod_eq_one_iff`,
    `Papers.arxiv_2409_13395.heisWord_figure_one_eval`.
  * Lines 50–60 and 152–155 (Section 3.3 alternating `x`-`t` word normal forms for `R_1` and
    `R_2`): `Papers.arxiv_2409_13395.altWordEval`,
    `Papers.arxiv_2409_13395.altWordEval_two_mul_eq`,
    `Papers.arxiv_2409_13395.altWordEval_ne_one_of_odd`,
    `Papers.arxiv_2409_13395.altWordEval_zero_eq_one_iff`,
    `Papers.arxiv_2409_13395.altWordEval_two_eq_one_iff`,
    `Papers.arxiv_2409_13395.altWordEval_four_eq_one_iff`,
    `Papers.arxiv_2409_13395.altWordEval_six_eq_one_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13395

/-! ### 1. Lattice-Path and Algebraic-Area Model for `H_3(ℤ)` (Section 3.1) -/

section LatticePathModel

/-- Interpretation of a signed generator `(isY, isPos) : Bool × Bool` in
`TauCeti.HeisenbergGroup ℤ`: `(false, true) ↦ x`, `(false, false) ↦ x⁻¹`, `(true, true) ↦ y`,
`(true, false) ↦ y⁻¹`. -/
def heisStepElem (l : Bool × Bool) : TauCeti.HeisenbergGroup ℤ :=
  cond l.1 (cond l.2 heisY heisY⁻¹) (cond l.2 heisX heisX⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisStepElem`. -/
theorem heisStepElem_def (l : Bool × Bool) :
    heisStepElem l = cond l.1 (cond l.2 heisY heisY⁻¹) (cond l.2 heisX heisX⁻¹) := rfl

/-- Interpretation of a signed generator `(isY, isPos) : Bool × Bool` in `VirtHeisenberg`. -/
def virtStepElem (l : Bool × Bool) : VirtHeisenberg :=
  cond l.1 (cond l.2 genY genY⁻¹) (cond l.2 genX genX⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2409_13395.virtStepElem`. -/
theorem virtStepElem_def (l : Bool × Bool) :
    virtStepElem l = cond l.1 (cond l.2 genY genY⁻¹) (cond l.2 genX genX⁻¹) := rfl

@[simp]
theorem fromHeis_heisStepElem (l : Bool × Bool) :
    fromHeis (heisStepElem l) = virtStepElem l := by
  rcases l with ⟨_ | _, _ | _⟩ <;> simp [heisStepElem, virtStepElem, fromHeis_heisX, fromHeis_heisY]

/-- Unit lattice step vector in `ℤ × ℤ` associated to a letter `(isY, isPos) : Bool × Bool`:
right `(1, 0)` for `x`, left `(-1, 0)` for `x⁻¹`, up `(0, 1)` for `y`, down `(0, -1)` for `y⁻¹`. -/
def heisStepVec (l : Bool × Bool) : ℤ × ℤ :=
  cond l.1 (0, cond l.2 1 (-1)) (cond l.2 1 (-1), 0)

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisStepVec`. -/
theorem heisStepVec_def (l : Bool × Bool) :
    heisStepVec l = cond l.1 (0, cond l.2 1 (-1)) (cond l.2 1 (-1), 0) := rfl

/-- Endpoint `(a, b) ∈ ℤ × ℤ` of the lattice path starting at `(0, 0)` determined by a word
`w : List (Bool × Bool)` over `{x, x⁻¹, y, y⁻¹}`. -/
def heisPathEnd (w : List (Bool × Bool)) : ℤ × ℤ :=
  (w.map heisStepVec).sum

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisPathEnd`. -/
theorem heisPathEnd_def (w : List (Bool × Bool)) :
    heisPathEnd w = (w.map heisStepVec).sum := rfl

@[simp]
theorem heisPathEnd_nil : heisPathEnd [] = (0, 0) := rfl

@[simp]
theorem heisPathEnd_cons (l : Bool × Bool) (w : List (Bool × Bool)) :
    heisPathEnd (l :: w) = heisStepVec l + heisPathEnd w := by
  simp [heisPathEnd]

@[simp]
theorem heisPathEnd_append (w₁ w₂ : List (Bool × Bool)) :
    heisPathEnd (w₁ ++ w₂) = heisPathEnd w₁ + heisPathEnd w₂ := by
  simp [heisPathEnd]

/-- Reduced word representing `x ^ n` (`gen = false`) or `y ^ n` (`gen = true`) for `n : ℤ`. -/
def intPowWord (gen : Bool) (n : ℤ) : List (Bool × Bool) :=
  List.replicate n.natAbs (gen, decide (0 ≤ n))

/-- Closing lattice path `x ^ (-a) * y ^ (-b)` returning `(a, b)` to the origin `(0, 0)`. -/
def heisClosingWord (a b : ℤ) : List (Bool × Bool) :=
  intPowWord false (-a) ++ intPowWord true (-b)

/-- Closed lattice curve obtained by concatenating `w` with `x ^ (-a) * y ^ (-b)` where
`(a, b) = heisPathEnd w`. -/
def heisClosedWord (w : List (Bool × Bool)) : List (Bool × Bool) :=
  w ++ heisClosingWord (heisPathEnd w).1 (heisPathEnd w).2

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisClosedWord`. -/
theorem heisClosedWord_def (w : List (Bool × Bool)) :
    heisClosedWord w = w ++ heisClosingWord (heisPathEnd w).1 (heisPathEnd w).2 := rfl

private lemma heisPathEnd_intPowWord_false (n : ℤ) :
    heisPathEnd (intPowWord false n) = (n, 0) := by
  simp only [heisPathEnd, intPowWord, List.map_replicate, List.sum_replicate]
  by_cases hn : 0 ≤ n
  · simp only [hn, decide_true, heisStepVec, Bool.cond_false, Bool.cond_true, Prod.smul_mk,
      nsmul_eq_mul, mul_one, mul_zero]
    exact Prod.ext (by omega) rfl
  · simp only [hn, decide_false, heisStepVec, Bool.cond_false, Prod.smul_mk,
      nsmul_eq_mul, mul_neg, mul_one, mul_zero]
    exact Prod.ext (by omega) rfl

private lemma heisPathEnd_intPowWord_true (n : ℤ) :
    heisPathEnd (intPowWord true n) = (0, n) := by
  simp only [heisPathEnd, intPowWord, List.map_replicate, List.sum_replicate]
  by_cases hn : 0 ≤ n
  · simp only [hn, decide_true, heisStepVec, Bool.cond_true, Prod.smul_mk,
      nsmul_eq_mul, mul_one, mul_zero]
    exact Prod.ext rfl (by omega)
  · simp only [hn, decide_false, heisStepVec, Bool.cond_true, Bool.cond_false, Prod.smul_mk,
      nsmul_eq_mul, mul_neg, mul_one, mul_zero]
    exact Prod.ext rfl (by omega)

/-- The concatenated path `heisClosedWord w` is a closed lattice curve ending at `(0, 0)`. -/
@[simp]
theorem heisPathEnd_heisClosedWord (w : List (Bool × Bool)) :
    heisPathEnd (heisClosedWord w) = (0, 0) := by
  rw [heisClosedWord_def, heisPathEnd_append, heisClosingWord, heisPathEnd_append,
    heisPathEnd_intPowWord_false, heisPathEnd_intPowWord_true]
  ext <;> simp

/-- Discrete Green's-theorem line integral `∑ x_curr * Δy` starting from `p : ℤ × ℤ` along a word
`w : List (Bool × Bool)`. -/
def latticePathAreaFrom : ℤ × ℤ → List (Bool × Bool) → ℤ
  | _, [] => 0
  | p, l :: ws => p.1 * (heisStepVec l).2 + latticePathAreaFrom (p + heisStepVec l) ws

/-- Algebraic (signed) area `∮ x dy` accumulated from `(0, 0)` along a lattice word `w`. -/
def latticePathArea (w : List (Bool × Bool)) : ℤ :=
  latticePathAreaFrom (0, 0) w

/-- Definitional unfolding of `Papers.arxiv_2409_13395.latticePathArea`. -/
theorem latticePathArea_def (w : List (Bool × Bool)) :
    latticePathArea w = latticePathAreaFrom (0, 0) w := rfl

private lemma zero_add_pair (p : ℤ × ℤ) : (0, 0) + p = p := by ext <;> simp
private lemma add_zero_pair (p : ℤ × ℤ) : p + (0, 0) = p := by ext <;> simp

private lemma latticePathAreaFrom_append (p : ℤ × ℤ) (w₁ w₂ : List (Bool × Bool)) :
    latticePathAreaFrom p (w₁ ++ w₂) =
      latticePathAreaFrom p w₁ + latticePathAreaFrom (p + heisPathEnd w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => simp [latticePathAreaFrom, add_zero_pair]
  | cons l ws ih =>
    simp only [List.cons_append, latticePathAreaFrom, heisPathEnd_cons, ih]
    rw [← add_assoc p (heisStepVec l) (heisPathEnd ws)]
    ring

private lemma latticePathAreaFrom_shift (p q : ℤ × ℤ) (w : List (Bool × Bool)) :
    latticePathAreaFrom (p + q) w = p.1 * (heisPathEnd w).2 + latticePathAreaFrom q w := by
  induction w generalizing q with
  | nil => simp [latticePathAreaFrom]
  | cons l ws ih =>
    simp only [latticePathAreaFrom, heisPathEnd_cons, Prod.fst_add, Prod.snd_add]
    rw [add_assoc p q (heisStepVec l), ih (q + heisStepVec l)]
    ring

private lemma latticePathAreaFrom_intPowWord_false (p : ℤ × ℤ) (n : ℤ) :
    latticePathAreaFrom p (intPowWord false n) = 0 := by
  simp only [intPowWord]
  set k := n.natAbs
  set s := decide (0 ≤ n)
  induction k generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, latticePathAreaFrom]
    have hdy : (heisStepVec (false, s)).2 = 0 := by cases s <;> rfl
    rw [hdy, mul_zero, zero_add, ih]

private lemma latticePathAreaFrom_intPowWord_true_zero_x (y n : ℤ) :
    latticePathAreaFrom (0, y) (intPowWord true n) = 0 := by
  simp only [intPowWord]
  set k := n.natAbs
  set s := decide (0 ≤ n)
  induction k generalizing y with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, latticePathAreaFrom, zero_mul, zero_add]
    have hstep : (0, y) + heisStepVec (true, s) = (0, y + (heisStepVec (true, s)).2) := by
      cases s <;> ext <;> simp [heisStepVec]
    rw [hstep, ih]

/-- Closing the lattice path `w` by `x ^ (-a) * y ^ (-b)` contributes zero additional line integral,
so `latticePathArea (heisClosedWord w) = latticePathArea w`. -/
@[simp]
theorem latticePathArea_heisClosedWord (w : List (Bool × Bool)) :
    latticePathArea (heisClosedWord w) = latticePathArea w := by
  rw [latticePathArea_def, heisClosedWord_def, latticePathAreaFrom_append, zero_add_pair,
    heisClosingWord, latticePathAreaFrom_append, latticePathAreaFrom_intPowWord_false,
    heisPathEnd_intPowWord_false]
  have hpt : heisPathEnd w + (-((heisPathEnd w).1), (0 : ℤ)) = (0, (heisPathEnd w).2) := by
    ext <;> simp
  rw [hpt, latticePathAreaFrom_intPowWord_true_zero_x, add_zero, add_zero, latticePathArea_def]

/-- **Lattice-path and algebraic-area evaluation formula in `H_3(ℤ)`** (Section 3.1): a word `w`
over `{x, x⁻¹, y, y⁻¹}` evaluates in `TauCeti.HeisenbergGroup ℤ` to `⟨a, b, c⟩`, where
`(a, b) = heisPathEnd w` is the lattice endpoint and `c = latticePathArea (heisClosedWord w)` is
the algebraic area of the closed curve `w · x^{-a} y^{-b}`. -/
theorem heisWord_eval_eq_algebraicArea (w : List (Bool × Bool)) :
    (w.map heisStepElem).prod =
      ⟨(heisPathEnd w).1, (heisPathEnd w).2, latticePathArea (heisClosedWord w)⟩ := by
  rw [latticePathArea_heisClosedWord, latticePathArea_def]
  induction w with
  | nil => ext <;> simp [latticePathAreaFrom]
  | cons l ws ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [heisPathEnd_cons, latticePathAreaFrom, zero_add_pair]
    rw [← add_zero_pair (heisStepVec l), latticePathAreaFrom_shift (heisStepVec l) (0, 0) ws,
      add_zero_pair]
    rcases l with ⟨_ | _, _ | _⟩ <;> ext <;> simp [heisStepElem, heisStepVec] <;> ring

/-- Evaluation of a `{genX, genX⁻¹, genY, genY⁻¹}`-word in `VirtHeisenberg` via endpoint and
algebraic area. -/
theorem virtWord_eval_eq_algebraicArea (w : List (Bool × Bool)) :
    (w.map virtStepElem).prod =
      ⟨⟨(heisPathEnd w).1, (heisPathEnd w).2, latticePathArea (heisClosedWord w)⟩, 1⟩ := by
  have hmap : w.map virtStepElem = (w.map heisStepElem).map fromHeis := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ ↦ (fromHeis_heisStepElem l).symm
  rw [hmap, ← map_list_prod, heisWord_eval_eq_algebraicArea]
  rfl

/-- A word over `{x, x⁻¹, y, y⁻¹}` represents `1` in `TauCeti.HeisenbergGroup ℤ` if and only if
its lattice path ends at `(0, 0)` and has zero algebraic area. -/
theorem heisWord_prod_eq_one_iff (w : List (Bool × Bool)) :
    (w.map heisStepElem).prod = 1 ↔
      heisPathEnd w = (0, 0) ∧ latticePathArea (heisClosedWord w) = 0 := by
  rw [heisWord_eval_eq_algebraicArea]
  refine ⟨fun h ↦ ?_, fun ⟨hend, harea⟩ ↦ ?_⟩
  · exact ⟨Prod.ext (congrArg TauCeti.HeisenbergGroup.x h)
      (congrArg TauCeti.HeisenbergGroup.y h), congrArg TauCeti.HeisenbergGroup.z h⟩
  · rw [harea, show (heisPathEnd w).1 = 0 from congrArg Prod.fst hend,
      show (heisPathEnd w).2 = 0 from congrArg Prod.snd hend]
    rfl

/-- A word over `{genX, genX⁻¹, genY, genY⁻¹}` represents `1` in `VirtHeisenberg` if and only if
its lattice path ends at `(0, 0)` and has zero algebraic area. -/
theorem virtWord_prod_eq_one_iff (w : List (Bool × Bool)) :
    (w.map virtStepElem).prod = 1 ↔
      heisPathEnd w = (0, 0) ∧ latticePathArea (heisClosedWord w) = 0 := by
  rw [virtWord_eval_eq_algebraicArea, ← heisWord_prod_eq_one_iff, heisWord_eval_eq_algebraicArea]
  exact ⟨fun h ↦ congrArg SemidirectProduct.left h, fun h ↦ SemidirectProduct.ext h rfl⟩

/-- Figure 1 benchmark (`sec3_proof.tex`, line 30): the word
`x^2 * y^4 * x^4 * y⁻¹^2 * x⁻¹^2 * y^6 * x⁻¹^2 * y⁻¹^3 * x^6 * y^4` evaluates to `(8, 9, 46)`,
matching both its lattice-path endpoint `(8, 9)` and closed algebraic area `46`. -/
theorem heisWord_figure_one_eval :
    let w :=
      intPowWord false 2 ++ intPowWord true 4 ++ intPowWord false 4 ++ intPowWord true (-2) ++
      intPowWord false (-2) ++ intPowWord true 6 ++ intPowWord false (-2) ++
      intPowWord true (-3) ++ intPowWord false 6 ++ intPowWord true 4
    heisPathEnd w = (8, 9) ∧ latticePathArea (heisClosedWord w) = 46 ∧
      (w.map heisStepElem).prod = ⟨8, 9, 46⟩ := by
  intro w
  have hend : heisPathEnd w = (8, 9) := by decide
  have harea : latticePathArea (heisClosedWord w) = 46 := by decide
  refine ⟨hend, harea, ?_⟩
  rw [heisWord_eval_eq_algebraicArea, harea, show (heisPathEnd w).1 = 8 from congrArg Prod.fst hend,
    show (heisPathEnd w).2 = 9 from congrArg Prod.snd hend]

end LatticePathModel

/-! ### 2. Normal Form of Alternating `x`-`t` Words in `VirtHeisenberg` -/

section AlternatingWords

/-- Evaluation of the alternating word
`genX ^ a 0 * genT * genX ^ a 1 * genT * ⋯ * genT * genX ^ a m` in `VirtHeisenberg` with `m`
insertions of `genT`. -/
def altWordEval : (m : ℕ) → (Fin (m + 1) → ℤ) → VirtHeisenberg
  | 0, a => genX ^ a 0
  | m + 1, a => altWordEval m (fun i ↦ a i.castSucc) * genT * genX ^ a (Fin.last (m + 1))

/-- Base unfolding of `Papers.arxiv_2409_13395.altWordEval` at `m = 0`. -/
@[simp]
theorem altWordEval_zero (a : Fin 1 → ℤ) :
    altWordEval 0 a = genX ^ a 0 := rfl

/-- Right-recursive unfolding of `Papers.arxiv_2409_13395.altWordEval` at `m + 1`. -/
theorem altWordEval_succ (m : ℕ) (a : Fin (m + 2) → ℤ) :
    altWordEval (m + 1) a =
      altWordEval m (fun i ↦ a i.castSucc) * genT * genX ^ a (Fin.last (m + 1)) := rfl

/-- Left-recursive decomposition of `Papers.arxiv_2409_13395.altWordEval`:
`altWordEval (m + 1) a = genX ^ a 0 * genT * altWordEval m (fun i ↦ a i.succ)`. -/
theorem altWordEval_succ_left (m : ℕ) (a : Fin (m + 2) → ℤ) :
    altWordEval (m + 1) a = genX ^ a 0 * genT * altWordEval m (fun i ↦ a i.succ) := by
  induction m with
  | zero =>
    rw [altWordEval_succ, altWordEval_zero, altWordEval_zero]
    rfl
  | succ m ih =>
    rw [altWordEval_succ (m + 1) a, ih (fun i ↦ a i.castSucc)]
    have hfun : (fun i : Fin (m + 1) ↦ a i.succ.castSucc) =
        fun i : Fin (m + 1) ↦ a i.castSucc.succ :=
      funext fun i ↦ congrArg a (Fin.succ_castSucc i).symm
    rw [hfun]
    calc (genX ^ a 0 * genT * altWordEval m (fun i ↦ a i.castSucc.succ)) * genT *
            genX ^ a (Fin.last (m + 2))
        = genX ^ a 0 * genT *
            (altWordEval m (fun i ↦ a i.castSucc.succ) * genT *
              genX ^ a (Fin.last (m + 1)).succ) := by
          rw [Fin.succ_last]; group
      _ = genX ^ a 0 * genT * altWordEval (m + 1) (fun i ↦ a i.succ) := by
        rw [← altWordEval_succ m (fun i ↦ a i.succ)]

/-- Exact coordinate formula for `altWordEval (2 * k) a` with an even number `2 * k` of
`genT`-insertions. -/
theorem altWordEval_two_mul_eq (k : ℕ) (a : Fin (2 * k + 1) → ℤ) :
    altWordEval (2 * k) a =
      ⟨⟨∑ i : Fin (k + 1), a ⟨2 * i.1, by omega⟩,
        ∑ j : Fin k, a ⟨2 * j.1 + 1, by omega⟩,
        ∑ j : Fin k,
          (∑ i : Fin (j.1 + 1), a ⟨2 * i.1, by omega⟩) * a ⟨2 * j.1 + 1, by omega⟩⟩, 1⟩ := by
  induction k with
  | zero =>
    simp [genX_zpow]
  | succ k ih =>
    have hpair : ∀ (g : TauCeti.HeisenbergGroup ℤ) (u v : ℤ),
        (⟨g, 1⟩ : VirtHeisenberg) * genT * genX ^ u * genT * genX ^ v =
          ⟨⟨g.x + v, g.y + u, g.z + g.x * u⟩, 1⟩ := by
      intro g u v
      calc (⟨g, 1⟩ : VirtHeisenberg) * genT * genX ^ u * genT * genX ^ v
          = ⟨g, 1⟩ * (genT * genX ^ u * genT) * genX ^ v := by group
        _ = ⟨g, 1⟩ * genY ^ u * genX ^ v := by rw [genT_mul_genX_zpow_mul_genT]
        _ = ⟨⟨g.x + v, g.y + u, g.z + g.x * u⟩, 1⟩ := by
          rw [genY_zpow, genX_zpow]
          ext <;> simp
    have hstep : altWordEval (2 * (k + 1)) a =
        altWordEval (2 * k) (fun i ↦ a i.castSucc.castSucc) * genT *
          genX ^ a (Fin.last (2 * k + 1)).castSucc * genT * genX ^ a (Fin.last (2 * k + 2)) :=
      rfl
    rw [hstep, ih (fun i ↦ a i.castSucc.castSucc), hpair]
    refine SemidirectProduct.ext (TauCeti.HeisenbergGroup.ext ?_ ?_ ?_) rfl
    · simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rfl
    · simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rfl
    · simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rfl

/-- For even `2 * k`, `(altWordEval (2 * k) a).right = 1`. -/
@[simp]
theorem altWordEval_two_mul_right (k : ℕ) (a : Fin (2 * k + 1) → ℤ) :
    (altWordEval (2 * k) a).right = 1 := by
  rw [altWordEval_two_mul_eq]

/-- For odd `2 * k + 1`, `(altWordEval (2 * k + 1) a).right = Multiplicative.ofAdd 1`. -/
@[simp]
theorem altWordEval_two_mul_add_one_right (k : ℕ) (a : Fin (2 * k + 2) → ℤ) :
    (altWordEval (2 * k + 1) a).right = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [altWordEval_succ, genX_zpow]
  simp [altWordEval_two_mul_right]

/-- For any odd `m`, the `ZMod 2` component of `altWordEval m a` is `Multiplicative.ofAdd 1`. -/
theorem altWordEval_odd_right {m : ℕ} (hm : Odd m) (a : Fin (m + 1) → ℤ) :
    (altWordEval m a).right = Multiplicative.ofAdd (1 : ZMod 2) := by
  obtain ⟨k, rfl⟩ := hm
  exact altWordEval_two_mul_add_one_right k a

/-- An alternating word `altWordEval m a` with an odd number `m` of `genT`-insertions is never
equal to `1` in `VirtHeisenberg`. -/
theorem altWordEval_ne_one_of_odd {m : ℕ} (hm : Odd m) (a : Fin (m + 1) → ℤ) :
    altWordEval m a ≠ 1 := by
  intro h
  have hr := congrArg SemidirectProduct.right h
  rw [altWordEval_odd_right hm, SemidirectProduct.one_right] at hr
  have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hr
  exact (by decide : (1 : ZMod 2) ≠ 0) h01

/-- Identity criterion at `m = 0`: `altWordEval 0 a = 1 ↔ a 0 = 0`. -/
theorem altWordEval_zero_eq_one_iff (a : Fin 1 → ℤ) :
    altWordEval 0 a = 1 ↔ a 0 = 0 := by
  rw [altWordEval_zero, genX_zpow]
  refine ⟨fun h ↦ congrArg (fun g : VirtHeisenberg ↦ g.left.x) h, fun h ↦ ?_⟩
  rw [h]
  rfl

/-- Explicit evaluation at `m = 2`: `altWordEval 2 a = ⟨⟨a 0 + a 2, a 1, a 0 * a 1⟩, 1⟩`. -/
theorem altWordEval_two_eq (a : Fin 3 → ℤ) :
    altWordEval 2 a = ⟨⟨a 0 + a 2, a 1, a 0 * a 1⟩, 1⟩ := by
  rw [altWordEval_two_mul_eq 1 a]
  refine SemidirectProduct.ext (TauCeti.HeisenbergGroup.ext ?_ ?_ ?_) rfl
  · simp [Fin.sum_univ_two]
  · simp
  · simp

/-- Identity criterion at `m = 2`: `altWordEval 2 a = 1 ↔ a 0 + a 2 = 0 ∧ a 1 = 0`. -/
theorem altWordEval_two_eq_one_iff (a : Fin 3 → ℤ) :
    altWordEval 2 a = 1 ↔ a 0 + a 2 = 0 ∧ a 1 = 0 := by
  rw [altWordEval_two_eq]
  refine ⟨fun h ↦ ⟨congrArg (fun g : VirtHeisenberg ↦ g.left.x) h,
      congrArg (fun g : VirtHeisenberg ↦ g.left.y) h⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  ext <;> simp [hx, hy]

/-- Explicit evaluation at `m = 4`:
`altWordEval 4 a = ⟨⟨a 0 + a 2 + a 4, a 1 + a 3, a 0 * a 1 + (a 0 + a 2) * a 3⟩, 1⟩`. -/
theorem altWordEval_four_eq (a : Fin 5 → ℤ) :
    altWordEval 4 a =
      ⟨⟨a 0 + a 2 + a 4, a 1 + a 3, a 0 * a 1 + (a 0 + a 2) * a 3⟩, 1⟩ := by
  rw [altWordEval_two_mul_eq 2 a]
  refine SemidirectProduct.ext (TauCeti.HeisenbergGroup.ext ?_ ?_ ?_) rfl
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- Identity criterion at `m = 4`:
`altWordEval 4 a = 1 ↔ a 0 + a 2 + a 4 = 0 ∧ a 1 + a 3 = 0 ∧ (a 1 = 0 ∨ a 2 = 0 ∨ a 3 = 0)`. -/
theorem altWordEval_four_eq_one_iff (a : Fin 5 → ℤ) :
    altWordEval 4 a = 1 ↔
      a 0 + a 2 + a 4 = 0 ∧ a 1 + a 3 = 0 ∧ (a 1 = 0 ∨ a 2 = 0 ∨ a 3 = 0) := by
  rw [altWordEval_four_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hdeg⟩ ↦ ?_⟩
  · have hx : a 0 + a 2 + a 4 = 0 := congrArg (fun g : VirtHeisenberg ↦ g.left.x) h
    have hy : a 1 + a 3 = 0 := congrArg (fun g : VirtHeisenberg ↦ g.left.y) h
    have hz : a 0 * a 1 + (a 0 + a 2) * a 3 = 0 := congrArg (fun g : VirtHeisenberg ↦ g.left.z) h
    have hprod : a 2 * a 3 = 0 := by linear_combination hz - a 0 * hy
    rcases mul_eq_zero.mp hprod with h2 | h3
    · exact ⟨hx, hy, Or.inr (Or.inl h2)⟩
    · exact ⟨hx, hy, Or.inr (Or.inr h3)⟩
  · have hz : a 0 * a 1 + (a 0 + a 2) * a 3 = 0 := by
      rcases hdeg with h1 | h2 | h3
      · have h3 : a 3 = 0 := by omega
        simp [h1, h3]
      · linear_combination a 0 * hy + a 3 * h2
      · have h1 : a 1 = 0 := by omega
        simp [h1, h3]
    ext <;> simp [hx, hy, hz]

/-- Explicit evaluation at `m = 6`:
`altWordEval 6 a` has coordinates
`x = a 0 + a 2 + a 4 + a 6`, `y = a 1 + a 3 + a 5`,
`z = a 0 * a 1 + (a 0 + a 2) * a 3 + (a 0 + a 2 + a 4) * a 5`, and `right = 1`. -/
theorem altWordEval_six_eq (a : Fin 7 → ℤ) :
    altWordEval 6 a =
      ⟨⟨a 0 + a 2 + a 4 + a 6, a 1 + a 3 + a 5,
        a 0 * a 1 + (a 0 + a 2) * a 3 + (a 0 + a 2 + a 4) * a 5⟩, 1⟩ := by
  rw [altWordEval_two_mul_eq 3 a]
  refine SemidirectProduct.ext (TauCeti.HeisenbergGroup.ext ?_ ?_ ?_) rfl
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three, Fin.sum_univ_two]

/-- **Hyperbola identity criterion at `m = 6`** (Section 3.3):
`altWordEval 6 a = 1 ↔ a 0 + a 2 + a 4 + a 6 = 0 ∧ a 1 + a 3 + a 5 = 0 ∧ a 1 * a 2 = a 4 * a 5`. -/
theorem altWordEval_six_eq_one_iff (a : Fin 7 → ℤ) :
    altWordEval 6 a = 1 ↔
      a 0 + a 2 + a 4 + a 6 = 0 ∧ a 1 + a 3 + a 5 = 0 ∧ a 1 * a 2 = a 4 * a 5 := by
  rw [altWordEval_six_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hhyp⟩ ↦ ?_⟩
  · have hx : a 0 + a 2 + a 4 + a 6 = 0 := congrArg (fun g : VirtHeisenberg ↦ g.left.x) h
    have hy : a 1 + a 3 + a 5 = 0 := congrArg (fun g : VirtHeisenberg ↦ g.left.y) h
    have hz : a 0 * a 1 + (a 0 + a 2) * a 3 + (a 0 + a 2 + a 4) * a 5 = 0 :=
      congrArg (fun g : VirtHeisenberg ↦ g.left.z) h
    exact ⟨hx, hy, by linear_combination (a 0 + a 2) * hy - hz⟩
  · have hz : a 0 * a 1 + (a 0 + a 2) * a 3 + (a 0 + a 2 + a 4) * a 5 = 0 := by
      linear_combination (a 0 + a 2) * hy - hhyp
    ext <;> simp [hx, hy, hz]

end AlternatingWords

/-! ### 3. Faithful Embedding of `VirtHeisenberg` into `SL_3(ℤ)` (Section 0, Corollary 2) -/

section SL3Embedding

/-- Image of `genX` in `SL_3(ℤ)`: upper unitriangular matrix with `(0, 1) = 1` and `(1, 2) = 1`. -/
def sl3X : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
    else if i = 1 then if j = 1 then 1 else if j = 2 then 1 else 0
    else if j = 2 then 1 else 0, by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.sl3X`. -/
theorem sl3X_def (i j : Fin 3) :
    sl3X.1 i j =
      if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
      else if i = 1 then if j = 1 then 1 else if j = 2 then 1 else 0
      else if j = 2 then 1 else 0 := rfl

/-- Image of `genY` in `SL_3(ℤ)`: upper unitriangular matrix with `(0, 1) = 1` and `(1, 2) = -1`. -/
def sl3Y : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
    else if i = 1 then if j = 1 then 1 else if j = 2 then -1 else 0
    else if j = 2 then 1 else 0, by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.sl3Y`. -/
theorem sl3Y_def (i j : Fin 3) :
    sl3Y.1 i j =
      if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
      else if i = 1 then if j = 1 then 1 else if j = 2 then -1 else 0
      else if j = 2 then 1 else 0 := rfl

/-- Image of `genT` in `SL_3(ℤ)`: diagonal involution `diag(-1, -1, 1)`. -/
def sl3T : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = j then if i = 2 then 1 else -1 else 0, by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.sl3T`. -/
theorem sl3T_def (i j : Fin 3) :
    sl3T.1 i j = if i = j then if i = 2 then 1 else -1 else 0 := rfl

private lemma two_mul_intTri (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact Int.mul_ediv_cancel' hdvd

/-- Group homomorphism `TauCeti.HeisenbergGroup ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ` sending
`heisX ↦ sl3X` and `heisY ↦ sl3Y`. -/
def heisToSL3Hom : TauCeti.HeisenbergGroup ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun g :=
    ⟨Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1
        else if j = 1 then g.x + g.y
        else g.x * (g.x - 1) / 2 - g.y * (g.y - 1) / 2 + g.x * g.y - 2 * g.z
      else if i = 1 then
        if j = 1 then 1 else if j = 2 then g.x - g.y else 0
      else if j = 2 then 1 else 0, by
      rw [Matrix.det_fin_three]
      simp⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    ext i j
    change
      (Matrix.of fun (i j : Fin 3) ↦
        if i = 0 then
          if j = 0 then 1
          else if j = 1 then (a * b).x + (a * b).y
          else (a * b).x * ((a * b).x - 1) / 2 - (a * b).y * ((a * b).y - 1) / 2 +
            (a * b).x * (a * b).y - 2 * (a * b).z
        else if i = 1 then
          if j = 1 then 1 else if j = 2 then (a * b).x - (a * b).y else 0
        else if j = 2 then 1 else 0) i j =
      ((Matrix.of fun (i j : Fin 3) ↦
          if i = 0 then
            if j = 0 then 1
            else if j = 1 then a.x + a.y
            else a.x * (a.x - 1) / 2 - a.y * (a.y - 1) / 2 + a.x * a.y - 2 * a.z
          else if i = 1 then
            if j = 1 then 1 else if j = 2 then a.x - a.y else 0
          else if j = 2 then 1 else 0) *
        (Matrix.of fun (i j : Fin 3) ↦
          if i = 0 then
            if j = 0 then 1
            else if j = 1 then b.x + b.y
            else b.x * (b.x - 1) / 2 - b.y * (b.y - 1) / 2 + b.x * b.y - 2 * b.z
          else if i = 1 then
            if j = 1 then 1 else if j = 2 then b.x - b.y else 0
          else if j = 2 then 1 else 0)) i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
        TauCeti.HeisenbergGroup.mul_z, Fin.zero_eta, Fin.reduceFinMk, Matrix.of_apply, ↓reduceIte,
        Fin.reduceEq, one_mul, one_ne_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    · ring
    · suffices h2 :
          2 * ((a.x + b.x) * (a.x + b.x - 1) / 2 - (a.y + b.y) * (a.y + b.y - 1) / 2 +
                (a.x + b.x) * (a.y + b.y) - 2 * (a.z + b.z + a.x * b.y)) =
            2 * ((b.x * (b.x - 1) / 2 - b.y * (b.y - 1) / 2 + b.x * b.y - 2 * b.z) +
                (a.x + a.y) * (b.x - b.y) +
                (a.x * (a.x - 1) / 2 - a.y * (a.y - 1) / 2 + a.x * a.y - 2 * a.z)) by
        omega
      have hax := two_mul_intTri a.x
      have hay := two_mul_intTri a.y
      have hbx := two_mul_intTri b.x
      have hby := two_mul_intTri b.y
      have habx := two_mul_intTri (a.x + b.x)
      have haby := two_mul_intTri (a.y + b.y)
      linear_combination habx - haby - hax + hay - hbx + hby
    · ring

private lemma heisToSL3Hom_apply (g : TauCeti.HeisenbergGroup ℤ) (i j : Fin 3) :
    (heisToSL3Hom g).1 i j =
      if i = 0 then
        if j = 0 then 1
        else if j = 1 then g.x + g.y
        else g.x * (g.x - 1) / 2 - g.y * (g.y - 1) / 2 + g.x * g.y - 2 * g.z
      else if i = 1 then
        if j = 1 then 1 else if j = 2 then g.x - g.y else 0
      else if j = 2 then 1 else 0 := rfl

private lemma sl3X_apply (i j : Fin 3) :
    sl3X.1 i j =
      if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
      else if i = 1 then if j = 1 then 1 else if j = 2 then 1 else 0
      else if j = 2 then 1 else 0 := rfl

private lemma sl3Y_apply (i j : Fin 3) :
    sl3Y.1 i j =
      if i = 0 then if j = 0 then 1 else if j = 1 then 1 else 0
      else if i = 1 then if j = 1 then 1 else if j = 2 then -1 else 0
      else if j = 2 then 1 else 0 := rfl

private lemma sl3T_apply (i j : Fin 3) :
    sl3T.1 i j = if i = j then if i = 2 then 1 else -1 else 0 := rfl

@[simp]
theorem heisToSL3Hom_heisX : heisToSL3Hom heisX = sl3X := by
  apply Subtype.ext
  ext i j
  change (heisToSL3Hom heisX).1 i j = sl3X.1 i j
  fin_cases i <;> fin_cases j <;> simp [heisToSL3Hom_apply, sl3X_apply]

@[simp]
theorem heisToSL3Hom_heisY : heisToSL3Hom heisY = sl3Y := by
  apply Subtype.ext
  ext i j
  change (heisToSL3Hom heisY).1 i j = sl3Y.1 i j
  fin_cases i <;> fin_cases j <;> simp [heisToSL3Hom_apply, sl3Y_apply]

/-- `Papers.arxiv_2409_13395.heisToSL3Hom` is injective. -/
theorem heisToSL3Hom_injective : Function.Injective heisToSL3Hom := by
  intro a b h
  have hmat := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℤ ↦ M.1) h
  have h01 : a.x + a.y = b.x + b.y := by
    have h1 := congrFun (congrFun hmat 0) 1
    simpa [heisToSL3Hom_apply] using h1
  have h12 : a.x - a.y = b.x - b.y := by
    have h1 := congrFun (congrFun hmat 1) 2
    simpa [heisToSL3Hom_apply] using h1
  have hx : a.x = b.x := by omega
  have hy : a.y = b.y := by omega
  have h02 : a.x * (a.x - 1) / 2 - a.y * (a.y - 1) / 2 + a.x * a.y - 2 * a.z =
      b.x * (b.x - 1) / 2 - b.y * (b.y - 1) / 2 + b.x * b.y - 2 * b.z := by
    have h1 := congrFun (congrFun hmat 0) 2
    simpa [heisToSL3Hom_apply] using h1
  rw [hx, hy] at h02
  have hz : a.z = b.z := by omega
  ext <;> assumption

private lemma sl3T_mul_self : sl3T * sl3T = 1 := by
  apply Subtype.ext
  ext i j
  change (sl3T.1 * sl3T.1) i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, sl3T_apply]

private lemma sl3T_inv : sl3T⁻¹ = sl3T :=
  inv_eq_of_mul_eq_one_right sl3T_mul_self

private lemma mult_zmod2_cases (p : Multiplicative (ZMod 2)) :
    p = 1 ∨ p = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h (Multiplicative.toAdd p) with ha | ha
  · exact Or.inl (Multiplicative.toAdd.injective ha)
  · exact Or.inr (Multiplicative.toAdd.injective ha)

private lemma ofAdd_one_mul_self_zmod2 :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  decide

private lemma sl3T_conj_heis (g : TauCeti.HeisenbergGroup ℤ) :
    heisToSL3Hom (swapAut g) = sl3T * heisToSL3Hom g * sl3T⁻¹ := by
  apply Subtype.ext
  rw [sl3T_inv]
  ext i j
  change (heisToSL3Hom (swapAut g)).1 i j = ((sl3T.1 * (heisToSL3Hom g).1) * sl3T.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, heisToSL3Hom_apply, sl3T_apply,
      swapAut_x, swapAut_y, swapAut_z] <;>
    ring

/-- **Bodart's embedding `vH →* SL_3(ℤ)`** (Section 0, Corollary 2): explicit group homomorphism
`VirtHeisenberg →* Matrix.SpecialLinearGroup (Fin 3) ℤ` mapping `genX ↦ sl3X`, `genY ↦ sl3Y`, and
`genT ↦ sl3T`. -/
noncomputable def virtHeisenbergToSL3 : VirtHeisenberg →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  SemidirectProduct.lift heisToSL3Hom
    { toFun := fun p ↦ if Multiplicative.toAdd p = 0 then 1 else sl3T
      map_one' := rfl
      map_mul' := fun p q ↦ by
        rcases mult_zmod2_cases p with rfl | rfl <;>
          rcases mult_zmod2_cases q with rfl | rfl
        · simp
        · simp
        · simp
        · rw [ofAdd_one_mul_self_zmod2]
          simp [(by decide : (1 : ZMod 2) ≠ 0), sl3T_mul_self] }
    fun p ↦ by
      rcases mult_zmod2_cases p with rfl | rfl
      · ext1 g
        simp
      · ext1 g
        have hif : (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
            (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) else sl3T) = sl3T := by
          simp [(by decide : (1 : ZMod 2) ≠ 0)]
        change heisToSL3Hom (swapAut g) =
          (MulAut.conj (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
            (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) else sl3T)) (heisToSL3Hom g)
        rw [hif, MulAut.conj_apply]
        exact sl3T_conj_heis g

@[simp]
theorem virtHeisenbergToSL3_fromHeis (g : TauCeti.HeisenbergGroup ℤ) :
    virtHeisenbergToSL3 (fromHeis g) = heisToSL3Hom g :=
  SemidirectProduct.lift_inl _ _ _ g

@[simp]
theorem virtHeisenbergToSL3_genX : virtHeisenbergToSL3 genX = sl3X := by
  rw [← fromHeis_heisX, virtHeisenbergToSL3_fromHeis, heisToSL3Hom_heisX]

@[simp]
theorem virtHeisenbergToSL3_genY : virtHeisenbergToSL3 genY = sl3Y := by
  rw [← fromHeis_heisY, virtHeisenbergToSL3_fromHeis, heisToSL3Hom_heisY]

@[simp]
theorem virtHeisenbergToSL3_genT : virtHeisenbergToSL3 genT = sl3T := by
  change virtHeisenbergToSL3
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) = sl3T
  rw [virtHeisenbergToSL3, SemidirectProduct.lift_inr]
  simp [(by decide : (1 : ZMod 2) ≠ 0)]

/-- **Faithfulness of `virtHeisenbergToSL3`**: `VirtHeisenberg` embeds injectively into
`Matrix.SpecialLinearGroup (Fin 3) ℤ`. -/
theorem virtHeisenbergToSL3_injective : Function.Injective virtHeisenbergToSL3 := by
  intro u v h
  have hdecomp : ∀ w : VirtHeisenberg,
      virtHeisenbergToSL3 w =
        heisToSL3Hom w.left * (if Multiplicative.toAdd w.right = 0 then 1 else sl3T) :=
    fun w ↦ by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right w]
      rw [map_mul, virtHeisenbergToSL3, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
      rfl
  have entry00 : ∀ w : VirtHeisenberg,
      (virtHeisenbergToSL3 w).1 0 0 = if Multiplicative.toAdd w.right = 0 then 1 else -1 := by
    intro w
    rw [hdecomp w]
    rcases mult_zmod2_cases w.right with hr | hr
    · rw [hr]
      have hif : (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then
          (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) else sl3T) = 1 :=
        ite_eq_left rfl
      have hifZ : (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then
          (1 : ℤ) else -1) = 1 :=
        ite_eq_left rfl
      rw [hif, hifZ, mul_one]
      exact heisToSL3Hom_apply w.left 0 0
    · rw [hr]
      have hne : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by
        decide
      have hif : (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
          (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) else sl3T) = sl3T :=
        ite_eq_right hne
      have hifZ : (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
          (1 : ℤ) else -1) = -1 :=
        ite_eq_right hne
      rw [hif, hifZ]
      change ((heisToSL3Hom w.left).1 * sl3T.1) 0 0 = -1
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      rw [heisToSL3Hom_apply w.left 0 0, heisToSL3Hom_apply w.left 0 1,
        heisToSL3Hom_apply w.left 0 2, sl3T_apply 0 0, sl3T_apply 1 0, sl3T_apply 2 0]
      norm_num
  have h00 : (virtHeisenbergToSL3 u).1 0 0 = (virtHeisenbergToSL3 v).1 0 0 := by rw [h]
  rw [entry00 u, entry00 v] at h00
  have hright : u.right = v.right := by
    rcases mult_zmod2_cases u.right with hu | hu <;>
      rcases mult_zmod2_cases v.right with hv | hv <;>
      rw [hu, hv] at h00
    · rw [hu, hv]
    · simp [(by decide : (1 : ZMod 2) ≠ 0)] at h00
    · simp [(by decide : (1 : ZMod 2) ≠ 0)] at h00
    · rw [hu, hv]
  rw [hdecomp u, hdecomp v, hright] at h
  have hleft : u.left = v.left := heisToSL3Hom_injective (mul_right_cancel h)
  exact SemidirectProduct.ext hleft hright

end SL3Embedding

end Papers.arxiv_2409_13395
