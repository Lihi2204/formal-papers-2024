module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.DiaconisHolmesNeal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Section 8.1: Diaconis–Holmes–Neal Permuted-Mixture Universal Cover Entropy Bound

Supports the formalization of Proposition 8.3 (`main_May2025_black.tex:1330–1339`) of
Choi–Hird–Wang (`arXiv:2411.08295`):

* `Papers.«arxiv-2411.08295».isPrimitive_dhnWalk`: every `dhnWalk n` is primitive.
* `Papers.«arxiv-2411.08295».pow_permutedMixture_dhnWalk_apply_eq`: exact $t$-step word-evaluation
  representation of $\overline{\mathrm{dhnWalk}_n}(Q_\sigma)^t$.
* `Papers.«arxiv-2411.08295».ucEntropy_ge`: explicit universal-cover $L^2$ collision lower bound
  $H(\mathrm{ucEval}(U_t)) \ge t \ln(256 / 121) - \ln 27$ via generating-function parameter
  $v = 8/11$ (note $\ln(256 / 121) \approx 0.749 > \ln 2 \approx 0.693$).
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix Topology
open Finset Filter Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section DiaconisHolmesNealEntropy

/-- Left boundary-holding move for `dhnWalk n`. -/
def dhnStepLeft (n : ℕ) (x : Fin (n + 2)) : Fin (n + 2) :=
  if _h : x.val = 0 then x else ⟨x.val - 1, by omega⟩

/-- Right boundary-holding move for `dhnWalk n`. -/
def dhnStepRight (n : ℕ) (x : Fin (n + 2)) : Fin (n + 2) :=
  if _h : x.val = n + 1 then x else ⟨x.val + 1, by omega⟩

lemma dhnStepLeft_val (n : ℕ) (x : Fin (n + 2)) :
    (dhnStepLeft n x).val = if x.val = 0 then 0 else x.val - 1 := by
  unfold dhnStepLeft
  split_ifs with h <;> simp [h]

lemma dhnStepRight_val (n : ℕ) (x : Fin (n + 2)) :
    (dhnStepRight n x).val = if x.val = n + 1 then n + 1 else x.val + 1 := by
  unfold dhnStepRight
  split_ifs with h <;> simp [h]

lemma dhnStepLeft_ne_dhnStepRight (n : ℕ) (x : Fin (n + 2)) :
    dhnStepLeft n x ≠ dhnStepRight n x := by
  intro h
  have hv := congrArg Fin.val h
  rw [dhnStepLeft_val, dhnStepRight_val] at hv
  split_ifs at hv <;> omega

lemma dhnWalk_eq_half_pair_indicators (n : ℕ) (x y : Fin (n + 2)) :
    dhnWalk n x y =
      (1 / 2 : ℝ) * ((if y = dhnStepLeft n x then 1 else 0) +
        (if y = dhnStepRight n x then 1 else 0)) := by
  rw [dhnWalk_apply]
  have hcond : ((x.val = 0 ∧ y.val = 0) ∨ (x.val = n + 1 ∧ y.val = n + 1) ∨
      x.val + 1 = y.val ∨ y.val + 1 = x.val) ↔
      y = dhnStepLeft n x ∨ y = dhnStepRight n x := by
    have hl := dhnStepLeft_val n x
    have hr := dhnStepRight_val n x
    constructor
    · intro h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | hxy | hyx
      · left; exact Fin.ext (by rw [hl]; split_ifs; omega)
      · right; exact Fin.ext (by rw [hr]; split_ifs; omega)
      · right; exact Fin.ext (by rw [hr]; split_ifs <;> omega)
      · left; exact Fin.ext (by rw [hl]; split_ifs <;> omega)
    · intro h
      rcases h with h | h
      · have hv := congrArg Fin.val h; rw [hl] at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [hr] at hv; split_ifs at hv <;> omega
  rw [if_congr hcond rfl rfl]
  by_cases hl : y = dhnStepLeft n x
  · subst hl
    simp [dhnStepLeft_ne_dhnStepRight]
  · by_cases hr : y = dhnStepRight n x
    · subst hr
      simp [(dhnStepLeft_ne_dhnStepRight n x).symm]
    · simp [hl, hr]

/-- The four equiprobable transitions generating `permutedMixture (uniformDist _) (σ.permMatrix ℝ)
(dhnWalk n)`. -/
def dhnMixMove (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    Fin 4 → Fin (n + 2) → Fin (n + 2)
  | 0 => dhnStepLeft n
  | 1 => dhnStepRight n
  | 2 => fun x ↦ σ (dhnStepLeft n (σ x))
  | 3 => fun x ↦ σ (dhnStepRight n (σ x))

@[simp] lemma dhnMixMove_zero (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    dhnMixMove n σ 0 x = dhnStepLeft n x := by rfl

@[simp] lemma dhnMixMove_one (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    dhnMixMove n σ 1 x = dhnStepRight n x := by rfl

@[simp] lemma dhnMixMove_two (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    dhnMixMove n σ 2 x = σ (dhnStepLeft n (σ x)) := by rfl

@[simp] lemma dhnMixMove_three (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    dhnMixMove n σ 3 x = σ (dhnStepRight n (σ x)) := by rfl

lemma permutedMixture_dhnWalk_apply_eq (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) (x y : Fin (n + 2)) :
    permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n) x y =
      (1 / 4 : ℝ) * ∑ i : Fin 4, if y = dhnMixMove n σ i x then 1 else 0 := by
  rw [permutedMixture_apply, permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    dhnWalk_symm n (σ.symm y) (σ x),
    dhnWalk_eq_half_pair_indicators, dhnWalk_eq_half_pair_indicators]
  have hlin (a b c d : ℝ) :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (a + b) + (1 / 2 : ℝ) * (c + d)) =
        (1 / 4 : ℝ) * (a + b + c + d) := by ring
  rw [hlin]
  simp only [Fin.sum_univ_four, dhnMixMove, Equiv.symm_apply_eq]
  ring_nf
  convert rfl <;> exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Endpoint reached on `Fin (n + 2)` from `x` under a length-`t` sequence of moves in `Fin 4`. -/
def walkEval (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    ∀ {t : ℕ}, (Fin t → Fin 4) → Fin (n + 2)
  | 0, _ => x
  | t + 1, w => dhnMixMove n σ (w (Fin.last t)) (walkEval n σ x fun i ↦ w i.castSucc)

@[simp] lemma walkEval_zero (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2))
    (w : Fin 0 → Fin 4) : walkEval n σ x w = x := by rfl

@[simp] lemma walkEval_succ (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2))
    {t : ℕ} (w : Fin (t + 1) → Fin 4) :
    walkEval n σ x w = dhnMixMove n σ (w (Fin.last t)) (walkEval n σ x fun i ↦ w i.castSucc) := by
  rfl

theorem pow_permutedMixture_dhnWalk_apply_eq (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ (t : ℕ) (x y : Fin (n + 2)),
      ((permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x y =
        (1 / 4 : ℝ) ^ t *
          ((univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = y).card : ℝ)
  | 0, x, y => by
    rw [pow_zero, pow_zero, one_mul, Matrix.one_apply]
    have hcard : (univ.filter fun w : Fin 0 → Fin 4 ↦ walkEval n σ x w = y).card =
        if x = y then 1 else 0 := by
      split_ifs with h
      · have : (univ.filter fun w : Fin 0 → Fin 4 ↦ walkEval n σ x w = y) = univ := by
          ext w; simp [walkEval_zero, h]
        rw [this]; simp
      · have : (univ.filter fun w : Fin 0 → Fin 4 ↦ walkEval n σ x w = y) = ∅ := by
          ext w; simp [walkEval_zero, h]
        rw [this, card_empty]
    rw [hcard]
    split_ifs <;> simp
  | t + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [pow_permutedMixture_dhnWalk_apply_eq n σ t x, permutedMixture_dhnWalk_apply_eq]
    have hsum_step :
        ∑ z : Fin (n + 2),
            ((1 / 4 : ℝ) ^ t *
              ((univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = z).card : ℝ)) *
            ((1 / 4 : ℝ) * ∑ i : Fin 4, if y = dhnMixMove n σ i z then 1 else 0) =
          (1 / 4 : ℝ) ^ (t + 1) *
            ∑ w : Fin t → Fin 4, ∑ i : Fin 4,
              if y = dhnMixMove n σ i (walkEval n σ x w) then (1 : ℝ) else 0 := by
      have hfactor : ∀ z : Fin (n + 2),
          ((1 / 4 : ℝ) ^ t *
            ((univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = z).card : ℝ)) *
          ((1 / 4 : ℝ) * ∑ i : Fin 4, if y = dhnMixMove n σ i z then 1 else 0) =
          (1 / 4 : ℝ) ^ (t + 1) *
            ∑ w ∈ univ.filter (fun w : Fin t → Fin 4 ↦ walkEval n σ x w = z),
              ∑ i : Fin 4, if y = dhnMixMove n σ i (walkEval n σ x w) then 1 else 0 := by
        intro z
        have hconst : ∑ w ∈ univ.filter (fun w : Fin t → Fin 4 ↦ walkEval n σ x w = z),
            (∑ i : Fin 4, if y = dhnMixMove n σ i (walkEval n σ x w) then (1 : ℝ) else 0) =
            ((univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = z).card : ℝ) *
              ∑ i : Fin 4, if y = dhnMixMove n σ i z then 1 else 0 := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun w hw ↦ ?_
          rw [(mem_filter.mp hw).2]
        rw [hconst, pow_succ]
        ring
      simp_rw [hfactor, ← mul_sum]
      congr 1
      rw [← sum_fiberwise (univ : Finset (Fin t → Fin 4)) (walkEval n σ x)]
    rw [hsum_step]
    congr 1
    let e : (Fin (t + 1) → Fin 4) ≃ (Fin t → Fin 4) × Fin 4 :=
      { toFun := fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last t))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun w ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun p ↦ by
          ext i <;> simp }
    have hcard_eq :
        (univ.filter fun w : Fin (t + 1) → Fin 4 ↦ walkEval n σ x w = y).card =
          (univ.filter fun p : (Fin t → Fin 4) × Fin 4 ↦
            dhnMixMove n σ p.2 (walkEval n σ x p.1) = y).card := by
      refine card_bij (fun w _ ↦ e w) ?_ ?_ ?_
      · intro w hw
        rw [mem_filter] at hw ⊢
        exact ⟨mem_univ _, by simpa [e, walkEval_succ] using hw.2⟩
      · intro w₁ _ w₂ _ h
        exact e.injective h
      · intro p hp
        rw [mem_filter] at hp
        refine ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        simpa [e, walkEval_succ] using hp.2
    rw [hcard_eq]
    have hnat : ((univ.filter fun p : (Fin t → Fin 4) × Fin 4 ↦
          dhnMixMove n σ p.2 (walkEval n σ x p.1) = y).card : ℝ) =
        ∑ p : (Fin t → Fin 4) × Fin 4,
          if y = dhnMixMove n σ p.2 (walkEval n σ x p.1) then (1 : ℝ) else 0 := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      have hsw : (y = dhnMixMove n σ p.2 (walkEval n σ x p.1)) ↔
          (dhnMixMove n σ p.2 (walkEval n σ x p.1) = y) := eq_comm
      rw [if_congr hsw rfl rfl]
      split_ifs <;> simp
    rw [hnat, ← Fintype.sum_prod_type']

/-- Every Diaconis–Holmes–Neal walk `dhnWalk n` is primitive. -/
theorem isPrimitive_dhnWalk (n : ℕ) : (dhnWalk n).IsPrimitive := by
  rw [Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨isIrreducible_dhnWalk n, ?_⟩
  rw [Matrix.isAperiodic_iff]
  have hnn : ∀ i j : Fin (n + 2), 0 ≤ dhnWalk n i j := (isStochasticMatrix_dhnWalk n).nonneg
  have hmul : ∀ {k₁ k₂ : ℕ} {i w j : Fin (n + 2)},
      0 < (dhnWalk n ^ k₁) i w → 0 < (dhnWalk n ^ k₂) w j →
      0 < (dhnWalk n ^ (k₁ + k₂)) i j := by
    intro k₁ k₂ i w j h1 h2
    have hpow_nn : ∀ k a b, 0 ≤ (dhnWalk n ^ k) a b := fun k a b ↦
      ((isStochasticMatrix_dhnWalk n).pow k).nonneg a b
    rw [pow_add, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (single_le_sum (fun c _ ↦ mul_nonneg (hpow_nn k₁ i c) (hpow_nn k₂ c j)) (mem_univ w))
  have hdiag : ∀ m : ℕ, 0 < (dhnWalk n ^ m) 0 0 := by
    intro m
    induction m with
    | zero => simp [pow_zero]
    | succ m ih =>
      have h00 : 0 < (dhnWalk n ^ 1) 0 0 := by
        rw [pow_one, dhnWalk_apply]
        simp
      exact hmul ih h00
  have hirr := (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp (isIrreducible_dhnWalk n)
  intro x
  obtain ⟨k₁, _, h1⟩ := hirr x 0
  obtain ⟨k₂, _, h2⟩ := hirr 0 x
  refine ⟨k₁ + k₂, fun k hk ↦ ?_⟩
  have hk_eq : k = (k₁ + (k - (k₁ + k₂))) + k₂ := by omega
  rw [hk_eq]
  exact hmul (hmul h1 (hdiag _)) h2

lemma dhnWalk_entry_ge_half (n : ℕ) (x y : Fin (n + 2))
    (hne : dhnWalk n x y ≠ 0) : (1 / 2 : ℝ) ≤ dhnWalk n x y := by
  rw [dhnWalk_apply] at hne ⊢
  split_ifs at hne ⊢ <;> first | exact absurd rfl hne | norm_num

/-- Universal-cover state `ℤ × List (Bool × ℤ)` for the non-reversible mixture `(P, Q P Q)`. -/
public abbrev UCState := ℤ × List (Bool × ℤ)

/-- Universal-cover transition corresponding to the four equiprobable moves of
$\overline{\mathrm{dhnWalk}_n}(Q_\sigma)$. -/
def ucMove : Fin 4 → UCState → UCState
  | 0 => fun s ↦ (s.1 - 1, s.2)
  | 1 => fun s ↦ (s.1 + 1, s.2)
  | 2 => fun s ↦ (0, (false, s.1) :: s.2)
  | 3 => fun s ↦ (0, (true, s.1) :: s.2)

@[simp] lemma ucMove_zero (s : UCState) : ucMove 0 s = (s.1 - 1, s.2) := by rfl
@[simp] lemma ucMove_one (s : UCState) : ucMove 1 s = (s.1 + 1, s.2) := by rfl
@[simp] lemma ucMove_two (s : UCState) : ucMove 2 s = (0, (false, s.1) :: s.2) := by rfl
@[simp] lemma ucMove_three (s : UCState) : ucMove 3 s = (0, (true, s.1) :: s.2) := by rfl

/-- Universal-cover state reached by a length-`t` sequence of moves in `Fin 4`. -/
def ucEval : ∀ {t : ℕ}, (Fin t → Fin 4) → UCState
  | 0, _ => (0, [])
  | t + 1, w => ucMove (w (Fin.last t)) (ucEval fun i ↦ w i.castSucc)

@[simp] lemma ucEval_zero (w : Fin 0 → Fin 4) : ucEval w = (0, []) := by rfl

@[simp] lemma ucEval_succ {t : ℕ} (w : Fin (t + 1) → Fin 4) :
    ucEval w = ucMove (w (Fin.last t)) (ucEval fun i ↦ w i.castSucc) := by rfl

/-- Tree complexity weight of a universal-cover state: sum of current segment displacement and
all recorded branch displacements plus segment count. -/
def ucWeight (s : UCState) : ℕ :=
  s.1.natAbs + s.2.length + (s.2.map fun q ↦ q.2.natAbs).sum

lemma ucWeight_def (s : UCState) :
    ucWeight s = s.1.natAbs + s.2.length + (s.2.map fun q ↦ q.2.natAbs).sum := by rfl

lemma ucWeight_ucEval_le : ∀ {t : ℕ} (w : Fin t → Fin 4), ucWeight (ucEval w) ≤ t
  | 0, _ => by simp [ucWeight_def, ucEval_zero]
  | t + 1, w => by
    have ih := ucWeight_ucEval_le (fun i : Fin t ↦ w i.castSucc)
    rw [ucEval_succ]
    have hcases : w (Fin.last t) = 0 ∨ w (Fin.last t) = 1 ∨
        w (Fin.last t) = 2 ∨ w (Fin.last t) = 3 := by
      rcases (by omega : (w (Fin.last t)).1 = 0 ∨ (w (Fin.last t)).1 = 1 ∨
        (w (Fin.last t)).1 = 2 ∨ (w (Fin.last t)).1 = 3) with h | h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; left; exact Fin.ext h
      · right; right; right; exact Fin.ext h
    rcases hcases with h | h | h | h
    · rw [h, ucMove_zero]; simp only [ucWeight_def] at ih ⊢; omega
    · rw [h, ucMove_one]; simp only [ucWeight_def] at ih ⊢; omega
    · rw [h, ucMove_two]; simp only [ucWeight_def, List.length_cons, List.map_cons,
        List.sum_cons, Int.natAbs_zero, zero_add] at ih ⊢; omega
    · rw [h, ucMove_three]; simp only [ucWeight_def, List.length_cons, List.map_cons,
        List.sum_cons, Int.natAbs_zero, zero_add] at ih ⊢; omega

private def ucDisp (a : List Bool) : ℤ :=
  a.foldl (fun acc b ↦ if b then acc + 1 else acc - 1) 0

private lemma ucDisp_nil : ucDisp [] = 0 := rfl

private lemma ucDisp_append_bool (a : List Bool) (b : Bool) :
    ucDisp (a ++ [b]) = if b then ucDisp a + 1 else ucDisp a - 1 := by
  simp [ucDisp, List.foldl_append]

private def ucParseAux (cur : List Bool) (segs : List (Bool × List Bool)) :
    List (Fin 4) → List Bool × List (Bool × List Bool)
  | [] => (cur, segs)
  | x :: xs =>
    match x with
    | 0 => ucParseAux (cur ++ [false]) segs xs
    | 1 => ucParseAux (cur ++ [true]) segs xs
    | 2 => ucParseAux [] ((false, cur) :: segs) xs
    | 3 => ucParseAux [] ((true, cur) :: segs) xs

private def ucParse (l : List (Fin 4)) : List Bool × List (Bool × List Bool) :=
  ucParseAux [] [] l

private lemma ucParseAux_append_singleton (cur : List Bool) (segs : List (Bool × List Bool))
    (l : List (Fin 4)) (a : Fin 4) :
    ucParseAux cur segs (l ++ [a]) =
      let p := ucParseAux cur segs l
      match a with
      | 0 => (p.1 ++ [false], p.2)
      | 1 => (p.1 ++ [true], p.2)
      | 2 => ([], (false, p.1) :: p.2)
      | 3 => ([], (true, p.1) :: p.2) := by
  induction l generalizing cur segs with
  | nil =>
    fin_cases a <;> rfl
  | cons x xs ih =>
    fin_cases x <;> simpa [ucParseAux] using ih _ _

private lemma ucEval_eq_of_ofFn {t : ℕ} (w : Fin t → Fin 4) :
    let p := ucParse (List.ofFn w)
    ucEval w = (ucDisp p.1, p.2.map fun q ↦ (q.1, ucDisp q.2)) := by
  induction t with
  | zero =>
    simp [ucEval_zero, ucParse, ucParseAux, ucDisp_nil]
  | succ t ih =>
    have hofFn : List.ofFn w = List.ofFn (fun i : Fin t ↦ w i.castSucc) ++ [w (Fin.last t)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [ucEval_succ]
    dsimp [ucParse] at ih ⊢
    rw [hofFn, ucParseAux_append_singleton]
    have ih' := ih (fun i : Fin t ↦ w i.castSucc)
    rw [ih']
    generalize w (Fin.last t) = a
    fin_cases a <;> simp [ucMove, ucDisp_append_bool, ucDisp_nil]

private def ucUnparse (p : List Bool × List (Bool × List Bool)) : List (Fin 4) :=
  (p.2.reverse.flatMap fun q ↦
    q.2.map (fun b ↦ if b then (1 : Fin 4) else 0) ++ [if q.1 then (3 : Fin 4) else 2]) ++
    p.1.map (fun b ↦ if b then (1 : Fin 4) else 0)

private lemma ucParseAux_append_aList (cur : List Bool) (segs : List (Bool × List Bool))
    (bs : List Bool) :
    ucParseAux cur segs (bs.map fun b ↦ if b then (1 : Fin 4) else 0) = (cur ++ bs, segs) := by
  induction bs generalizing cur with
  | nil => simp [ucParseAux]
  | cons b bs ih =>
    cases b <;> simp [ucParseAux, ih, List.append_assoc]

private lemma ucParseAux_append_list (cur : List Bool) (segs : List (Bool × List Bool))
    (l₁ l₂ : List (Fin 4)) :
    ucParseAux cur segs (l₁ ++ l₂) =
      let p := ucParseAux cur segs l₁
      ucParseAux p.1 p.2 l₂ := by
  induction l₁ generalizing cur segs with
  | nil => rfl
  | cons x xs ih =>
    fin_cases x <;> simpa [ucParseAux] using ih _ _

private lemma ucParseAux_append_segs (segs : List (Bool × List Bool))
    (rs : List (Bool × List Bool)) :
    ucParseAux [] segs
        (rs.flatMap fun q ↦
          q.2.map (fun b ↦ if b then (1 : Fin 4) else 0) ++
            [if q.1 then (3 : Fin 4) else 2]) =
      ([], rs.reverse ++ segs) := by
  induction rs generalizing segs with
  | nil => simp [ucParseAux]
  | cons q rs ih =>
    rw [List.flatMap_cons, ucParseAux_append_list, ucParseAux_append_list,
      ucParseAux_append_aList]
    cases hq : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      dsimp only [ucParseAux]
      rw [ih]
      simp [← hq]
    · simp only [↓reduceIte, List.nil_append]
      dsimp only [ucParseAux]
      rw [ih]
      simp [← hq]

private lemma ucParse_ucUnparse (p : List Bool × List (Bool × List Bool)) :
    ucParse (ucUnparse p) = p := by
  unfold ucParse ucUnparse
  rw [ucParseAux_append_list, ucParseAux_append_segs, ucParseAux_append_aList]
  simp

private lemma ucUnparse_ucParseAux (cur : List Bool) (segs : List (Bool × List Bool))
    (l : List (Fin 4)) :
    ucUnparse (ucParseAux cur segs l) = ucUnparse (cur, segs) ++ l := by
  induction l generalizing cur segs with
  | nil => simp [ucParseAux]
  | cons x xs ih =>
    fin_cases x <;>
      · dsimp only [ucParseAux]
        rw [ih]
        simp [ucUnparse, List.append_assoc]

private lemma ucUnparse_ucParse (l : List (Fin 4)) :
    ucUnparse (ucParse l) = l := by
  simpa [ucParse, ucUnparse] using ucUnparse_ucParseAux [] [] l

private lemma ucUnparse_length (p : List Bool × List (Bool × List Bool)) :
    (ucUnparse p).length =
      p.1.length + p.2.length + (p.2.map fun q ↦ q.2.length).sum := by
  unfold ucUnparse
  simp only [List.length_append, List.length_map]
  have hsum : ∀ rs : List (Bool × List Bool),
      (rs.flatMap fun q ↦
        q.2.map (fun b ↦ if b then (1 : Fin 4) else 0) ++
          [if q.1 then (3 : Fin 4) else 2]).length =
        rs.length + (rs.map fun q ↦ q.2.length).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons q rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        List.length_nil, zero_add, List.map_cons, List.sum_cons, ih]
      omega
  rw [hsum p.2.reverse, List.length_reverse, List.map_reverse, List.sum_reverse]
  omega

private def listsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (listsOfLen k).biUnion fun l ↦ {l ++ [false], l ++ [true]}

private lemma mem_listsOfLen_iff (k : ℕ) (l : List Bool) :
    l ∈ listsOfLen k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [listsOfLen]
  | succ k ih =>
    rw [listsOfLen, mem_biUnion]
    constructor
    · rintro ⟨l', hl', hl⟩
      rw [mem_insert, mem_singleton] at hl
      have := (ih l').mp hl'
      rcases hl with rfl | rfl <;> simp [this]
    · intro hlen
      obtain ⟨l', b, rfl⟩ : ∃ l' : List Bool, ∃ b : Bool, l = l' ++ [b] := by
        cases l using List.reverseRecOn with
        | nil => simp at hlen
        | append_singleton xs x => exact ⟨xs, x, rfl⟩
      refine ⟨l', (ih l').mpr (by simpa using hlen), ?_⟩
      cases b <;> simp

private def dispCount (k : ℕ) (d : ℤ) : ℕ :=
  ((listsOfLen k).filter fun l ↦ ucDisp l = d).card

private def pairZeroCount (s : ℕ) : ℕ := dispCount s 0

private lemma ucDisp_bound {l : List Bool} :
    -(l.length : ℤ) ≤ ucDisp l ∧ ucDisp l ≤ (l.length : ℤ) := by
  induction l using List.reverseRecOn with
  | nil => simp [ucDisp_nil]
  | append_singleton xs x ih =>
    rw [ucDisp_append_bool, List.length_append, List.length_singleton]
    push_cast
    cases x <;> simp <;> omega

private lemma ucDisp_map_not (l : List Bool) :
    ucDisp (l.map not) = -ucDisp l := by
  induction l using List.reverseRecOn with
  | nil => simp [ucDisp_nil]
  | append_singleton xs x ih =>
    rw [List.map_append, List.map_singleton, ucDisp_append_bool, ucDisp_append_bool, ih]
    cases x <;> simp <;> omega

private lemma ucDisp_append (l₁ l₂ : List Bool) :
    ucDisp (l₁ ++ l₂) = ucDisp l₁ + ucDisp l₂ := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [ucDisp_nil]
  | append_singleton xs x ih =>
    rw [← List.append_assoc, ucDisp_append_bool, ucDisp_append_bool, ih]
    cases x <;> simp <;> ring

private lemma sum_dispCount_mul_eq (k k' : ℕ) :
    ∑ d ∈ Icc (-(k : ℤ)) (k : ℤ), dispCount k d * dispCount k' d = pairZeroCount (k + k') := by
  let S₁ := (listsOfLen k ×ˢ listsOfLen k').filter fun p ↦ ucDisp p.1 = ucDisp p.2
  have hlhs : ∑ d ∈ Icc (-(k : ℤ)) (k : ℤ), dispCount k d * dispCount k' d = S₁.card := by
    have hsplit : S₁ = (Icc (-(k : ℤ)) (k : ℤ)).biUnion fun d ↦
        ((listsOfLen k).filter fun l ↦ ucDisp l = d) ×ˢ
          ((listsOfLen k').filter fun l' ↦ ucDisp l' = d) := by
      ext ⟨l, l'⟩
      simp only [S₁, mem_filter, mem_product, mem_biUnion, mem_Icc]
      constructor
      · rintro ⟨⟨hl, hl'⟩, heq⟩
        have hlen := (mem_listsOfLen_iff k l).mp hl
        have hbd := ucDisp_bound (l := l)
        rw [hlen] at hbd
        exact ⟨ucDisp l, hbd, ⟨hl, rfl⟩, ⟨hl', heq.symm⟩⟩
      · rintro ⟨d, _, ⟨hl, rfl⟩, ⟨hl', hd'⟩⟩
        exact ⟨⟨hl, hl'⟩, hd'.symm⟩
    rw [hsplit, card_biUnion]
    · refine sum_congr rfl fun d _ ↦ ?_
      rw [card_product]
      rfl
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨l, l'⟩ h1 h2
      rw [mem_product, mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hlhs, pairZeroCount, dispCount]
  refine card_bij (fun p _ ↦ p.1 ++ p.2.map not) ?_ ?_ ?_
  · rintro ⟨l₁, l₂⟩ hp
    rw [mem_filter, mem_product] at hp
    have h1 := (mem_listsOfLen_iff k l₁).mp hp.1.1
    have h2 := (mem_listsOfLen_iff k' l₂).mp hp.1.2
    rw [mem_filter, mem_listsOfLen_iff, List.length_append, List.length_map, h1, h2]
    refine ⟨rfl, ?_⟩
    rw [ucDisp_append, ucDisp_map_not, hp.2, add_neg_cancel]
  · rintro ⟨l₁, l₂⟩ hp₁ ⟨l₁', l₂'⟩ hp₂ heq
    rw [mem_filter, mem_product] at hp₁ hp₂
    have h1 := (mem_listsOfLen_iff k l₁).mp hp₁.1.1
    have h1' := (mem_listsOfLen_iff k l₁').mp hp₂.1.1
    have hfst := List.append_inj_left heq (h1.trans h1'.symm)
    have hsnd : l₂.map not = l₂'.map not := List.append_inj_right heq (h1.trans h1'.symm)
    have hl2 : l₂ = l₂' := List.map_injective_iff.mpr
      (fun a b h ↦ by cases a <;> cases b <;> simp_all) hsnd
    exact Prod.ext hfst hl2
  · intro l hl
    rw [mem_filter, mem_listsOfLen_iff] at hl
    let l₁ := l.take k
    let l₂ := (l.drop k).map not
    have hlen1 : l₁.length = k := by simp [l₁, hl.1]
    have hlen2 : l₂.length = k' := by simp [l₂, hl.1]
    have hl_eq : l₁ ++ l₂.map not = l := by
      simp [l₁, l₂, List.map_map, Function.comp_def]
    refine ⟨(l₁, l₂), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_listsOfLen_iff k l₁).mpr hlen1,
      (mem_listsOfLen_iff k' l₂).mpr hlen2⟩, ?_⟩, hl_eq⟩
    have h0 := hl.2
    rw [← hl_eq, ucDisp_append, ucDisp_map_not] at h0
    linarith

private lemma ucDisp_add_two_count_false (l : List Bool) :
    ucDisp l + 2 * (l.count false : ℤ) = (l.length : ℤ) := by
  induction l using List.reverseRecOn with
  | nil => simp [ucDisp_nil]
  | append_singleton xs x ih =>
    rw [ucDisp_append_bool, List.count_append, List.count_singleton, List.length_append,
      List.length_singleton]
    cases x <;> simp <;> omega

private lemma pairZeroCount_odd (m : ℕ) : pairZeroCount (2 * m + 1) = 0 := by
  rw [pairZeroCount, dispCount, card_eq_zero, filter_eq_empty_iff]
  intro l hl h0
  have hlen := (mem_listsOfLen_iff (2 * m + 1) l).mp hl
  have heq := ucDisp_add_two_count_false l
  rw [h0, hlen] at heq
  omega

private lemma pairZeroCount_even (m : ℕ) : pairZeroCount (2 * m) = Nat.choose (2 * m) m := by
  rw [pairZeroCount, dispCount]
  let e : (Fin (2 * m) → Bool) ≃ { l : List Bool // l.length = 2 * m } :=
    { toFun := fun a ↦ ⟨List.ofFn a, List.length_ofFn⟩
      invFun := fun l i ↦ l.1[i.1]'(l.2.symm ▸ i.isLt)
      left_inv := fun a ↦ by ext i; simp
      right_inv := fun l ↦ Subtype.ext (List.ext_get (by simp [l.2]) (fun i h1 h2 ↦ by simp)) }
  have hcard₁ : ((listsOfLen (2 * m)).filter fun l ↦ ucDisp l = 0).card =
      (univ.filter fun a : Fin (2 * m) → Bool ↦
        (univ.filter fun i : Fin (2 * m) ↦ a i = false).card = m).card := by
    refine card_bij
      (fun l hl ↦ e.symm ⟨l, (mem_listsOfLen_iff (2 * m) l).mp (mem_filter.mp hl).1⟩)
      ?_ ?_ ?_
    · intro l hl
      rw [mem_filter] at hl ⊢
      have hlen := (mem_listsOfLen_iff (2 * m) l).mp hl.1
      have heq := ucDisp_add_two_count_false l
      rw [hl.2, hlen] at heq
      have hcf : l.count false = m := by omega
      have hcount : (univ.filter fun i : Fin (2 * m) ↦
          (e.symm ⟨l, hlen⟩) i = false).card = l.count false := by
        have he1 : List.ofFn (e.symm ⟨l, hlen⟩) = l :=
          congrArg Subtype.val (e.apply_symm_apply ⟨l, hlen⟩)
        conv_rhs => rw [← he1]
        rw [List.count_ofFn]
      exact ⟨mem_univ _, hcount.trans hcf⟩
    · intro l₁ hl₁ l₂ hl₂ h
      have h' := congrArg (fun a ↦ (e a).1) h
      simpa [e.apply_symm_apply] using h'
    · intro a ha
      rw [mem_filter] at ha
      have hcf : (List.ofFn a).count false = m := by
        rw [List.count_ofFn]
        exact ha.2
      have heq := ucDisp_add_two_count_false (List.ofFn a)
      rw [List.length_ofFn, hcf] at heq
      have hd0 : ucDisp (List.ofFn a) = 0 := by omega
      exact ⟨List.ofFn a, mem_filter.mpr ⟨(mem_listsOfLen_iff (2 * m) _).mpr List.length_ofFn,
        hd0⟩, e.symm_apply_apply a⟩
  rw [hcard₁]
  have hcard₂ : (univ.filter fun a : Fin (2 * m) → Bool ↦
        (univ.filter fun i : Fin (2 * m) ↦ a i = false).card = m).card =
      ((univ : Finset (Fin (2 * m))).powersetCard m).card := by
    refine card_bij (fun a _ ↦ univ.filter fun i ↦ a i = false) ?_ ?_ ?_
    · intro a ha
      rw [mem_powersetCard]
      exact ⟨subset_univ _, (mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h
      ext i
      have hi := Finset.ext_iff.mp h i
      simp only [mem_filter, mem_univ, true_and] at hi
      cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> simp_all
    · intro s hs
      rw [mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∉ s), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · convert hs.2
        ext i; simp
      · ext i; simp
  rw [hcard₂, card_powersetCard, card_univ, Fintype.card_fin]

private lemma choose_sq_le (m : ℕ) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hch : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h2 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) m :=
        (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
      have h3 : (m + 1) * Nat.choose (2 * m + 1) m =
          (2 * m + 1) * Nat.choose (2 * m) m := by
        have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
          congr 1; omega
        have h4 := Nat.add_one_mul_choose_eq (2 * m) m
        rw [hsymm] at h4
        linarith
      have h2' : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
          2 * ((m + 1) * Nat.choose (2 * m + 1) m) := by
        have hm2 : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [hm2, h2]
        ring
      rw [h2', h3]
      ring
    have hstep : (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * ((m + 1) ^ 2) =
        (2 * m + 3) * (2 * m + 1) * 4 * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
      calc (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * ((m + 1) ^ 2)
          = (2 * m + 3) * (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1)) ^ 2 := by ring
        _ = (2 * m + 3) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := by rw [hch]
        _ = (2 * m + 3) * (2 * m + 1) * 4 * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by ring
    have hmul : (2 * m + 3) * (2 * m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
    have hbound : (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (m + 1) ^ 2 ≤
        16 ^ (m + 1) * (m + 1) ^ 2 := by
      calc (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (m + 1) ^ 2
          = (2 * m + 3) * (2 * m + 1) * 4 * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := hstep
        _ ≤ (4 * (m + 1) ^ 2) * 4 * 16 ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul_right 4 hmul) ih
        _ = 16 ^ (m + 1) * (m + 1) ^ 2 := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hbound (by positivity)

private lemma weighted_choose_le (m : ℕ) :
    ((2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ)) / (4 : ℝ) ^ m ≤ (m : ℝ) / 2 + 1 := by
  rcases lt_or_ge m 4 with hm4 | hm4
  · interval_cases m <;> norm_num [Nat.choose]
  · have hsq : (((2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ)) / (4 : ℝ) ^ m) ^ 2 ≤
        ((m : ℝ) / 2 + 1) ^ 2 := by
      have h1 : ((2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ) ^ 2) ≤ (16 : ℝ) ^ m := by
        exact_mod_cast choose_sq_le m
      have hm : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have h2 : (2 * m + 1 : ℝ) ≤ ((m : ℝ) / 2 + 1) ^ 2 := by nlinarith
      have hpow : (16 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ 2 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc ((2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ)) ^ 2
          = (2 * m + 1 : ℝ) * ((2 * m + 1 : ℝ) * (Nat.choose (2 * m) m : ℝ) ^ 2) := by ring
        _ ≤ ((m : ℝ) / 2 + 1) ^ 2 * (16 : ℝ) ^ m :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = ((m : ℝ) / 2 + 1) ^ 2 * ((4 : ℝ) ^ m) ^ 2 := by rw [hpow]
    exact le_of_sq_le_sq hsq (by positivity)

private lemma sum_linear_geom_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) :
    ∑ m ∈ range M, ((m : ℝ) / 2 + 1) * u ^ m ≤ (2 - u) / (2 * (1 - u) ^ 2) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hgeom : ∀ N : ℕ, ∑ m ∈ range N, u ^ m ≤ 1 / (1 - u) := by
    intro N
    have hid : (1 - u) * ∑ m ∈ range N, u ^ m = 1 - u ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hle : (1 - u) * ∑ m ∈ range N, u ^ m ≤ 1 := by
      rw [hid]
      linarith [pow_nonneg hu0 N]
    rwa [le_div_iff₀' h1u]
  have hlin : ∑ m ∈ range M, (m : ℝ) * u ^ m ≤ u / (1 - u) ^ 2 := by
    have hid : (1 - u) * ∑ m ∈ range M, (m : ℝ) * u ^ m =
        u * ∑ m ∈ range M, u ^ m - (M : ℝ) * u ^ M := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, mul_add, ih, sum_range_succ, pow_succ]
        push_cast
        ring
    have hle : (1 - u) * ∑ m ∈ range M, (m : ℝ) * u ^ m ≤ u / (1 - u) := by
      rw [hid]
      have h1 : u * ∑ m ∈ range M, u ^ m ≤ u / (1 - u) := by
        rw [div_eq_mul_inv]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hgeom M) hu0
      have h2 : 0 ≤ (M : ℝ) * u ^ M := mul_nonneg (Nat.cast_nonneg M) (pow_nonneg hu0 M)
      linarith
    have hdiv := div_le_div_of_nonneg_right hle h1u.le
    rw [mul_div_cancel_left₀ _ h1u.ne', div_div, ← sq] at hdiv
    exact hdiv
  have hsplit : ∑ m ∈ range M, ((m : ℝ) / 2 + 1) * u ^ m =
      (1 / 2 : ℝ) * (∑ m ∈ range M, (m : ℝ) * u ^ m) + ∑ m ∈ range M, u ^ m := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ by ring
  calc ∑ m ∈ range M, ((m : ℝ) / 2 + 1) * u ^ m
      = (1 / 2 : ℝ) * (∑ m ∈ range M, (m : ℝ) * u ^ m) + ∑ m ∈ range M, u ^ m := hsplit
    _ ≤ (1 / 2 : ℝ) * (u / (1 - u) ^ 2) + 1 / (1 - u) := by gcongr; exact hgeom M
    _ = (2 - u) / (2 * (1 - u) ^ 2) := by
          field_simp [h1u.ne']
          ring

private lemma uc_l2_collision_bound (t : ℕ) :
    ((univ.filter fun p : (Fin t → Fin 4) × (Fin t → Fin 4) ↦
        ucEval p.1 = ucEval p.2).card : ℝ) / ((4 : ℝ) ^ (2 * t)) ≤
      27 * ((121 / 256 : ℝ) ^ t) := by
  let v : ℝ := 8 / 11
  let u : ℝ := v ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by norm_num [u, v]
  let Sval : ℝ := 10769 / 3249
  have hSval_eq : (2 - u) / (2 * (1 - u) ^ 2) = Sval := by norm_num [Sval, u, v]
  let fib (t' : ℕ) (r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
    ((univ : Finset (Fin (r + 1) → Fin (t' + 1))).image (fun f j ↦ (f j).val)).filter
      (fun k ↦ ∑ j : Fin (r + 1), k j = t')
  have hsum_pair : ∀ M : ℕ,
      ∑ k ∈ range (M + 1), ∑ k' ∈ range (M + 1),
          (pairZeroCount (k + k') : ℝ) * (v / 2) ^ (k + k') ≤ Sval := by
    intro M
    have hre : ∑ k ∈ range (M + 1), ∑ k' ∈ range (M + 1),
          (pairZeroCount (k + k') : ℝ) * (v / 2) ^ (k + k') ≤
        ∑ s ∈ range (2 * M + 1), (s + 1 : ℝ) * (pairZeroCount s : ℝ) * (v / 2) ^ s := by
      have hsub : range (M + 1) ×ˢ range (M + 1) ⊆
          (range (2 * M + 1)).biUnion fun s ↦
            (range (M + 1) ×ˢ range (M + 1)).filter (fun p ↦ p.1 + p.2 = s) := by
        rintro ⟨k, k'⟩ hk
        rw [mem_product, mem_range, mem_range] at hk
        rw [mem_biUnion]
        exact ⟨k + k', mem_range.mpr (by omega), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr hk.1, mem_range.mpr hk.2⟩, rfl⟩⟩
      rw [← sum_product']
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
      rw [sum_biUnion]
      · refine sum_le_sum fun s _ ↦ ?_
        have hconst : ∑ p ∈ (range (M + 1) ×ˢ range (M + 1)).filter (fun p ↦ p.1 + p.2 = s),
            (pairZeroCount (p.1 + p.2) : ℝ) * (v / 2) ^ (p.1 + p.2) =
            (((range (M + 1) ×ˢ range (M + 1)).filter
              (fun p ↦ p.1 + p.2 = s)).card : ℝ) *
              ((pairZeroCount s : ℝ) * (v / 2) ^ s) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun p hp ↦ ?_
          rw [(mem_filter.mp hp).2]
        rw [hconst, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard_le : ((range (M + 1) ×ˢ range (M + 1)).filter
            (fun p ↦ p.1 + p.2 = s)).card ≤ s + 1 := by
          have hinj : ((range (M + 1) ×ˢ range (M + 1)).filter
              (fun p ↦ p.1 + p.2 = s)).image Prod.fst ⊆ range (s + 1) := by
            intro k hk
            rw [mem_image] at hk
            rcases hk with ⟨⟨k, k'⟩, hp, rfl⟩
            rw [mem_filter] at hp
            exact mem_range.mpr (by omega)
          have hcard_img : (((range (M + 1) ×ˢ range (M + 1)).filter
              (fun p ↦ p.1 + p.2 = s)).image Prod.fst).card =
              ((range (M + 1) ×ˢ range (M + 1)).filter
                (fun p ↦ p.1 + p.2 = s)).card := by
            refine card_image_of_injOn ?_
            rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
            rw [mem_coe, mem_filter] at h1 h2
            dsimp at heq
            exact Prod.ext heq (by omega)
          rw [← hcard_img]
          exact (card_le_card hinj).trans_eq (card_range (s + 1))
        exact_mod_cast hcard_le
      · intro s₁ _ s₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    refine hre.trans ?_
    have heven : ∑ s ∈ range (2 * M + 1),
          (s + 1 : ℝ) * (pairZeroCount s : ℝ) * (v / 2) ^ s ≤
        ∑ m ∈ range (M + 1), (2 * m + 1 : ℝ) * (pairZeroCount (2 * m) : ℝ) *
          (v / 2) ^ (2 * m) := by
      have hsub : range (2 * M + 1) ⊆ (range (M + 1)).biUnion fun m ↦ {2 * m, 2 * m + 1} := by
        intro s hs
        rw [mem_range] at hs
        rw [mem_biUnion]
        refine ⟨s / 2, mem_range.mpr (by omega), ?_⟩
        rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩ <;> simp <;> omega
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
      rw [sum_biUnion]
      · refine sum_le_sum fun m _ ↦ ?_
        have hne : 2 * m ≠ 2 * m + 1 := by omega
        rw [sum_pair hne, pairZeroCount_odd]
        simp
      · intro m₁ _ m₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro s h1 h2
        simp only [mem_insert, mem_singleton] at h1 h2
        omega
    refine heven.trans ?_
    have hle : ∑ m ∈ range (M + 1), (2 * m + 1 : ℝ) * (pairZeroCount (2 * m) : ℝ) *
          (v / 2) ^ (2 * m) ≤
        ∑ m ∈ range (M + 1), ((m : ℝ) / 2 + 1) * u ^ m := by
      refine sum_le_sum fun m _ ↦ ?_
      rw [pairZeroCount_even]
      have hpow : (v / 2) ^ (2 * m) = u ^ m / (4 : ℝ) ^ m := by
        rw [pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow]
      rw [hpow]
      have hrew : (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) * (u ^ m / (4 : ℝ) ^ m) =
          (((2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) / (4 : ℝ) ^ m) * u ^ m := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (weighted_choose_le m) (pow_nonneg hu0 m)
    exact hle.trans ((sum_linear_geom_le hu0 hu1 (M + 1)).trans_eq hSval_eq)
  let W := (univ.filter fun p : (Fin t → Fin 4) × (Fin t → Fin 4) ↦ ucEval p.1 = ucEval p.2)
  have hW_le : (W.card : ℝ) ≤
      ∑ r ∈ range (t + 1),
        (2 : ℝ) ^ r *
          (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ)) := by
    have hword_data : ∀ (w : Fin t → Fin 4),
        let p := ucParse (List.ofFn w)
        p.2.length ≤ t ∧
        let r := p.2.length
        let a : Fin (r + 1) → List Bool := Fin.cases p.1 (fun j ↦ (p.2.get j).2)
        let k : Fin (r + 1) → ℕ := fun j ↦ (a j).length
        k ∈ fib (t - r) r ∧
        (∀ j : Fin (r + 1), -(t : ℤ) ≤ ucDisp (a j) ∧ ucDisp (a j) ≤ (t : ℤ)) := by
      intro w
      dsimp only
      let p := ucParse (List.ofFn w)
      have hlen : (ucUnparse p).length = t := by rw [ucUnparse_ucParse, List.length_ofFn]
      have hlen2 := ucUnparse_length p
      have hr : p.2.length ≤ t := by omega
      let a : Fin (p.2.length + 1) → List Bool := Fin.cases p.1 (fun j ↦ (p.2.get j).2)
      let k : Fin (p.2.length + 1) → ℕ := fun j ↦ (a j).length
      have htail : ∑ j : Fin p.2.length, k j.succ = (p.2.map fun q ↦ q.2.length).sum := by
        calc ∑ j : Fin p.2.length, k j.succ
            = ∑ j : Fin p.2.length, (p.2.get j).2.length := by
                refine sum_congr rfl fun j _ ↦ rfl
          _ = ((List.ofFn fun j : Fin p.2.length ↦ p.2.get j).map fun q ↦ q.2.length).sum := by
                rw [List.map_ofFn, List.sum_ofFn]
                rfl
          _ = (p.2.map fun q ↦ q.2.length).sum := by rw [List.ofFn_get]
      have hksum : ∑ j : Fin (p.2.length + 1), k j = t - p.2.length := by
        rw [Fin.sum_univ_succ, htail]
        change p.1.length + (p.2.map fun q ↦ q.2.length).sum = t - p.2.length
        omega
      have hk_mem : k ∈ fib (t - p.2.length) p.2.length := by
        rw [mem_filter, mem_image]
        refine ⟨⟨fun j ↦ ⟨k j, by
          have hle : k j ≤ ∑ i, k i := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
          omega⟩, mem_univ _, ?_⟩, hksum⟩
        ext j; rfl
      refine ⟨hr, hk_mem, fun j ↦ ?_⟩
      change -(t : ℤ) ≤ ucDisp (a j) ∧ ucDisp (a j) ≤ (t : ℤ)
      have hle_j : k j ≤ ∑ i, k i := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      have hbd := ucDisp_bound (l := a j)
      have hlen_aj : ((a j).length : ℤ) ≤ (t : ℤ) := by
        exact_mod_cast (by change k j ≤ t; omega : (a j).length ≤ t)
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    have hfiber_nat : ∀ (r : ℕ) (_hr : r ≤ t) (b : Fin r → Bool)
        (d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ)),
        (univ.filter fun w : Fin t → Fin 4 ↦
          ucEval w = ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card ≤
          ∑ k ∈ fib (t - r) r, ∏ j : Fin (r + 1), dispCount (k j) (d j : ℤ) := by
      intro r hr b d
      let T_w := (fib (t - r) r).biUnion fun k ↦
        (Fintype.piFinset fun j : Fin (r + 1) ↦
          (listsOfLen (k j)).filter fun l ↦ ucDisp l = (d j : ℤ)).image (fun a ↦ (k, a))
      have hT_card : T_w.card =
          ∑ k ∈ fib (t - r) r, ∏ j : Fin (r + 1), dispCount (k j) (d j : ℤ) := by
        rw [card_biUnion]
        · refine sum_congr rfl fun k _ ↦ ?_
          rw [card_image_of_injective _ (fun a₁ a₂ h ↦ by simpa using h)]
          rw [Fintype.card_piFinset]
          rfl
        · intro k₁ _ k₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          rintro ⟨k, a⟩ h1 h2
          rw [mem_image] at h1 h2
          rcases h1 with ⟨a₁, _, h1eq⟩
          rcases h2 with ⟨a₂, _, h2eq⟩
          exact hne ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)
      rw [← hT_card]
      refine card_le_card_of_injOn
        (fun w ↦
          let p := ucParse (List.ofFn w)
          let a : Fin (r + 1) → List Bool := fun j ↦
            if hj : j.1 = 0 then p.1
            else if hlt : j.1 - 1 < p.2.length then (p.2[j.1 - 1]'hlt).2 else []
          (fun j ↦ (a j).length, a)) ?_ ?_
      · intro w hw
        rw [mem_coe, mem_filter] at hw
        have hev := hw.2
        rw [ucEval_eq_of_ofFn] at hev
        let p := ucParse (List.ofFn w)
        have hlen_p2 : p.2.length = r := by
          have := congrArg (fun q : UCState ↦ q.2.length) hev
          simpa using this
        have hd := hword_data w
        dsimp only at hd
        let a' : Fin (p.2.length + 1) → List Bool := Fin.cases p.1 (fun j ↦ (p.2.get j).2)
        let k' : Fin (p.2.length + 1) → ℕ := fun j ↦ (a' j).length
        let a : Fin (r + 1) → List Bool := fun j ↦
          if hj : j.1 = 0 then p.1
          else if hlt : j.1 - 1 < p.2.length then (p.2[j.1 - 1]'hlt).2 else []
        have ha_eq : ∀ j : Fin (r + 1), a j = a' ⟨j.1, by omega⟩ := by
          intro j
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => simp [a, a']
          | succ jv =>
            have hlt : jv < p.2.length := by omega
            simp [a, a', hlt, List.get_eq_getElem]
        have hk_mem : (fun j ↦ (a j).length) ∈ fib (t - r) r := by
          have hk' := hd.2.1
          have hlen_raw : (ucParse (List.ofFn w)).2.length = r := hlen_p2
          rw [mem_filter, mem_image] at hk' ⊢
          rcases hk' with ⟨⟨f, _, hf⟩, hfsum⟩
          refine ⟨⟨fun j ↦ ⟨(f ⟨j.1, by have := j.isLt; omega⟩).1, by
            have hlt := (f ⟨j.1, by have := j.isLt; omega⟩).isLt
            omega⟩, mem_univ _, ?_⟩, ?_⟩
          · ext j
            have hfj := congrFun hf ⟨j.1, by have := j.isLt; omega⟩
            have ha'_eq : ∀ i : Fin (p.2.length + 1),
                a' i = Fin.cases p.1 (fun q ↦ p.2[q.1].2) i := fun i ↦ by
              refine Fin.cases rfl (fun q ↦ ?_) i
              dsimp only [a']
              simp [List.get_eq_getElem]
            simpa [k', ha_eq j, ha'_eq] using hfj
          · have hsum_eq : ∑ j : Fin (r + 1), (a j).length =
                ∑ j : Fin (p.2.length + 1), k' j := by
              let e : Fin (r + 1) ≃ Fin (p.2.length + 1) := finCongr (by omega)
              rw [← e.sum_comp]
              refine sum_congr rfl fun j _ ↦ ?_
              dsimp [k']
              rw [ha_eq j]
              exact congrArg (fun i ↦ (a' i).length) (Fin.ext rfl)
            rw [hsum_eq, hfsum, hlen_p2]
        rw [mem_coe, mem_biUnion]
        refine ⟨fun j ↦ (a j).length, hk_mem, mem_image.mpr ⟨a, ?_, rfl⟩⟩
        rw [Fintype.mem_piFinset]
        intro j
        rw [mem_filter, mem_listsOfLen_iff]
        refine ⟨rfl, ?_⟩
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero =>
          have hfst := congrArg Prod.fst hev
          simpa [a] using hfst
        | succ jv =>
          have hsnd := congrArg Prod.snd hev
          have hlt : jv < p.2.length := by omega
          have hjv' : jv < r := by omega
          have hget := congrArg (fun l : List (Bool × ℤ) ↦ l[jv]?) hsnd
          have hlt_map :
              jv < (List.map (fun q : Bool × List Bool ↦ (q.1, ucDisp q.2)) p.2).length := by
            simp [hlt]
          have hlt_ofFn :
              jv < (List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ))).length := by
            simp [hjv']
          rw [show (ucParse (List.ofFn w)).2 = p.2 from rfl,
            List.getElem?_eq_getElem hlt_map, List.getElem_map,
            List.getElem?_eq_getElem hlt_ofFn, List.getElem_ofFn] at hget
          have hp2 := congrArg Prod.snd (Option.some.inj hget)
          dsimp only at hp2
          have ha_succ : a ⟨jv + 1, hjv⟩ = (p.2[jv]'hlt).2 := by
            simp [a, hlt]
          rw [ha_succ]
          exact hp2
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [mem_coe, mem_filter] at hw₁ hw₂
        have hev1 := hw₁.2
        have hev2 := hw₂.2
        rw [ucEval_eq_of_ofFn] at hev1 hev2
        have hlen1 : (ucParse (List.ofFn w₁)).2.length = r := by
          simpa using congrArg (fun q : UCState ↦ q.2.length) hev1
        have hlen2 : (ucParse (List.ofFn w₂)).2.length = r := by
          simpa using congrArg (fun q : UCState ↦ q.2.length) hev2
        have ha_eq := congrArg Prod.snd heq
        dsimp at ha_eq
        have hfst : (ucParse (List.ofFn w₁)).1 = (ucParse (List.ofFn w₂)).1 := by
          simpa using congrFun ha_eq 0
        have hsnd : (ucParse (List.ofFn w₁)).2 = (ucParse (List.ofFn w₂)).2 := by
          refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi1 hi2 ↦ ?_
          have hir : i < r := hlen1 ▸ hi1
          have hb1 := congrArg Prod.fst (Option.some.inj (by
            have h := congrArg (fun l : List (Bool × ℤ) ↦ l[i]?) (congrArg Prod.snd hev1)
            simp only [List.getElem?_eq_getElem, hi1, List.length_map, List.getElem_map,
              List.length_ofFn, hir, List.getElem_ofFn] at h
            exact h))
          have hb2 := congrArg Prod.fst (Option.some.inj (by
            have h := congrArg (fun l : List (Bool × ℤ) ↦ l[i]?) (congrArg Prod.snd hev2)
            simp only [List.getElem?_eq_getElem, hi2, List.length_map, List.getElem_map,
              List.length_ofFn, hir, List.getElem_ofFn] at h
            exact h))
          have ha_i := congrFun ha_eq ⟨i + 1, by omega⟩
          dsimp only at ha_i
          have hne0 : (i + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, hi1, hi2] at ha_i
          exact Prod.ext (hb1.trans hb2.symm) ha_i
        have hparse : ucParse (List.ofFn w₁) = ucParse (List.ofFn w₂) := Prod.ext hfst hsnd
        have hlist : List.ofFn w₁ = List.ofFn w₂ := by
          rw [← ucUnparse_ucParse (List.ofFn w₁), ← ucUnparse_ucParse (List.ofFn w₂), hparse]
        exact List.ofFn_injective hlist
    have hW_decomp : (W.card : ℝ) ≤
        ∑ r ∈ range (t + 1), ∑ b : Fin r → Bool,
          ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
            ((univ.filter fun w : Fin t → Fin 4 ↦
              ucEval w =
                ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ^ 2 := by
      let UCode := Σ r : range (t + 1),
        (Fin r.1 → Bool) × (Fin (r.1 + 1) → Icc (-(t : ℤ)) (t : ℤ))
      let codeVal : UCode → UCState := fun c ↦
        ((c.2.2 0 : ℤ), List.ofFn fun j : Fin c.1.1 ↦ (c.2.1 j, (c.2.2 j.succ : ℤ)))
      have hW_sub : W ⊆ (univ : Finset UCode).biUnion fun c ↦
          (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = codeVal c) ×ˢ
            (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = codeVal c) := by
        rintro ⟨w₁, w₂⟩ hw
        rw [mem_filter] at hw
        have hd := hword_data w₁
        dsimp only at hd
        let p := ucParse (List.ofFn w₁)
        have hp_len : p.2.length ≤ t := hd.1
        let r : range (t + 1) := ⟨p.2.length, mem_range.mpr (by omega)⟩
        let b : Fin r.1 → Bool := fun j ↦ (p.2.get j).1
        let a : Fin (r.1 + 1) → List Bool := Fin.cases p.1 (fun j ↦ (p.2.get j).2)
        have hbd_j : ∀ j : Fin (r.1 + 1), -(t : ℤ) ≤ ucDisp (a j) ∧ ucDisp (a j) ≤ (t : ℤ) :=
          fun j ↦ hd.2.2 j
        let d : Fin (r.1 + 1) → Icc (-(t : ℤ)) (t : ℤ) :=
          fun j ↦ ⟨ucDisp (a j), mem_Icc.mpr (hbd_j j)⟩
        have huc : ucEval w₁ = codeVal ⟨r, (b, d)⟩ := by
          rw [ucEval_eq_of_ofFn]
          congr 1
          refine List.ext_getElem (by simp [r, p]) fun i hi1 hi2 ↦ ?_
          simp [b, d, a, p, List.get_eq_getElem]
        rw [mem_biUnion]
        refine ⟨⟨r, (b, d)⟩, mem_univ _, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, huc⟩,
          mem_filter.mpr ⟨mem_univ _, hw.2.symm.trans huc⟩⟩⟩
      have hle_nat : W.card ≤ ∑ c : UCode,
          (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = codeVal c).card ^ 2 := by
        refine (card_le_card hW_sub).trans ?_
        refine card_biUnion_le.trans_eq ?_
        refine sum_congr rfl fun c _ ↦ ?_
        rw [card_product, sq]
      have hcast : (W.card : ℝ) ≤ ∑ c : UCode,
          ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = codeVal c).card : ℝ) ^ 2 := by
        exact_mod_cast hle_nat
      refine hcast.trans_eq ?_
      rw [Fintype.sum_sigma]
      let G : ℕ → ℝ := fun r ↦
        ∑ b : Fin r → Bool, ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
          ((univ.filter fun w : Fin t → Fin 4 ↦
            ucEval w = ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ^ 2
      have hG : ∀ r : range (t + 1), (∑ y : (Fin r.1 → Bool) ×
          (Fin (r.1 + 1) → Icc (-(t : ℤ)) (t : ℤ)),
          ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = codeVal ⟨r, y⟩).card : ℝ) ^ 2) =
          G r.1 := fun r ↦ by
        rw [Fintype.sum_prod_type]
      refine (sum_congr rfl fun r _ ↦ hG r).trans ?_
      exact Finset.sum_coe_sort (range (t + 1)) G
    refine hW_decomp.trans ?_
    refine sum_le_sum fun r hr ↦ ?_
    have hrle : r ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hinner : ∀ (b : Fin r → Bool),
        (∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
          ((univ.filter fun w : Fin t → Fin 4 ↦
            ucEval w =
              ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ^ 2) ≤
        ∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
          ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) := by
      intro b
      calc ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
            ((univ.filter fun w : Fin t → Fin 4 ↦
              ucEval w =
                ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ^ 2
          ≤ ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
              (∑ k ∈ fib (t - r) r, ∏ j : Fin (r + 1), (dispCount (k j) (d j : ℤ) : ℝ)) ^ 2 := by
            refine sum_le_sum fun d _ ↦ ?_
            have hle := hfiber_nat r hrle b d
            have hleR : ((univ.filter fun w : Fin t → Fin 4 ↦
                ucEval w =
                  ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ≤
                ∑ k ∈ fib (t - r) r, ∏ j : Fin (r + 1), (dispCount (k j) (d j : ℤ) : ℝ) := by
              exact_mod_cast hle
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2
        _ = ∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
                ∏ j : Fin (r + 1),
                  ((dispCount (k j) (d j : ℤ) : ℝ) * (dispCount (k' j) (d j : ℤ) : ℝ)) := by
            simp_rw [sq, sum_mul, mul_sum, ← prod_mul_distrib]
            rw [sum_comm]
            refine sum_congr rfl fun k _ ↦ ?_
            rw [sum_comm]
        _ = ∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∏ j : Fin (r + 1),
                ∑ d : Icc (-(t : ℤ)) (t : ℤ),
                  ((dispCount (k j) (d : ℤ) : ℝ) * (dispCount (k' j) (d : ℤ) : ℝ)) := by
            refine sum_congr rfl fun k _ ↦ sum_congr rfl fun k' _ ↦ ?_
            exact (Fintype.prod_sum (fun j (d : Icc (-(t : ℤ)) (t : ℤ)) ↦
              (dispCount (k j) (d : ℤ) : ℝ) * (dispCount (k' j) (d : ℤ) : ℝ))).symm
        _ ≤ ∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) := by
            refine sum_le_sum fun k hk ↦ sum_le_sum fun k' _ ↦ ?_
            gcongr with j
            have hkj : k j ≤ t := by
              have hsum := (mem_filter.mp hk).2
              have hle := single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (mem_univ j)
              omega
            have hsub_icc : Icc (-(k j : ℤ)) (k j : ℤ) ⊆ Icc (-(t : ℤ)) (t : ℤ) :=
              Icc_subset_Icc (by omega) (by omega)
            have hcoe : (∑ d : Icc (-(t : ℤ)) (t : ℤ),
                (dispCount (k j) (d : ℤ) : ℝ) * (dispCount (k' j) (d : ℤ) : ℝ)) =
                ∑ d ∈ Icc (-(t : ℤ)) (t : ℤ),
                  (dispCount (k j) d : ℝ) * (dispCount (k' j) d : ℝ) :=
              Finset.sum_coe_sort (Icc (-(t : ℤ)) (t : ℤ))
                (fun d : ℤ ↦ (dispCount (k j) d : ℝ) * (dispCount (k' j) d : ℝ))
            rw [hcoe]
            have hzero : ∀ d ∈ Icc (-(t : ℤ)) (t : ℤ), d ∉ Icc (-(k j : ℤ)) (k j : ℤ) →
                (dispCount (k j) d : ℝ) * (dispCount (k' j) d : ℝ) = 0 := by
              intro d _ hd
              have hdc : dispCount (k j) d = 0 := by
                rw [dispCount, card_eq_zero, filter_eq_empty_iff]
                intro l hl hdl
                have hlen := (mem_listsOfLen_iff (k j) l).mp hl
                have hbd := ucDisp_bound (l := l)
                rw [hdl, hlen] at hbd
                exact hd (mem_Icc.mpr hbd)
              simp [hdc]
            rw [← sum_subset hsub_icc hzero]
            exact_mod_cast (sum_dispCount_mul_eq (k j) (k' j)).le
    calc ∑ b : Fin r → Bool,
          ∑ d : Fin (r + 1) → Icc (-(t : ℤ)) (t : ℤ),
            ((univ.filter fun w : Fin t → Fin 4 ↦
              ucEval w =
                ((d 0 : ℤ), List.ofFn fun j : Fin r ↦ (b j, (d j.succ : ℤ)))).card : ℝ) ^ 2
        ≤ ∑ _b : Fin r → Bool,
            (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ)) :=
          sum_le_sum fun b _ ↦ hinner b
      _ = (2 : ℝ) ^ r *
            (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hr_bound : ∀ r ∈ range (t + 1),
      ((2 : ℝ) ^ r *
        (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
          ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ))) / ((4 : ℝ) ^ (2 * t)) ≤
        Sval * ((121 / 256 : ℝ) ^ t) * ((2848 / 3249 : ℝ) ^ r) := by
    intro r hr
    have hrle : r ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hprod_v :
        (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
          ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ)) * (v / 2) ^ (2 * (t - r)) ≤
          Sval ^ (r + 1) := by
      have hfactor :
          (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ)) * (v / 2) ^ (2 * (t - r)) =
            ∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
              ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) * (v / 2) ^ (k j + k' j) := by
        rw [sum_mul]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun k' hk' ↦ ?_
        have hsum_k : ∑ j : Fin (r + 1), k j = t - r := (mem_filter.mp hk).2
        have hsum_k' : ∑ j : Fin (r + 1), k' j = t - r := (mem_filter.mp hk').2
        have hsum_tot : ∑ j : Fin (r + 1), (k j + k' j) = 2 * (t - r) := by
          rw [sum_add_distrib, hsum_k, hsum_k']
          ring
        rw [← hsum_tot, ← Finset.prod_pow_eq_pow_sum, prod_mul_distrib]
      rw [hfactor]
      let B_fn := (univ : Finset (Fin (r + 1) → Fin (t - r + 1))).image (fun f j ↦ (f j).val)
      have hsub : fib (t - r) r ⊆ B_fn := filter_subset _ _
      have hle_B : (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) * (v / 2) ^ (k j + k' j)) ≤
          ∑ k ∈ B_fn, ∑ k' ∈ B_fn,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) * (v / 2) ^ (k j + k' j) := by
        refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
        refine sum_le_sum fun k _ ↦ sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ ↦ by positivity)
      refine hle_B.trans ?_
      have heq_pi :
          ∑ k ∈ B_fn, ∑ k' ∈ B_fn,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ) * (v / 2) ^ (k j + k' j) =
          ∑ f : Fin (r + 1) → Fin (t - r + 1), ∑ f' : Fin (r + 1) → Fin (t - r + 1),
            ∏ j : Fin (r + 1),
              (pairZeroCount ((f j).1 + (f' j).1) : ℝ) * (v / 2) ^ ((f j).1 + (f' j).1) := by
        have hinj : Function.Injective (fun (f : Fin (r + 1) → Fin (t - r + 1)) (j : Fin (r + 1)) ↦
            (f j).val) := fun f₁ f₂ h ↦ by
          ext j
          exact congrFun h j
        simp only [B_fn, sum_image (fun f₁ _ f₂ _ h ↦ hinj h)]
      rw [heq_pi]
      have hsum_prod :
          ∑ f : Fin (r + 1) → Fin (t - r + 1), ∑ f' : Fin (r + 1) → Fin (t - r + 1),
            ∏ j : Fin (r + 1),
              (pairZeroCount ((f j).1 + (f' j).1) : ℝ) * (v / 2) ^ ((f j).1 + (f' j).1) =
          ∏ j : Fin (r + 1),
            (∑ a : Fin (t - r + 1), ∑ b : Fin (t - r + 1),
              (pairZeroCount (a.1 + b.1) : ℝ) * (v / 2) ^ (a.1 + b.1)) := by
        have hpair :
            (∑ f : Fin (r + 1) → Fin (t - r + 1), ∑ f' : Fin (r + 1) → Fin (t - r + 1),
              ∏ j : Fin (r + 1),
                (pairZeroCount ((f j).1 + (f' j).1) : ℝ) * (v / 2) ^ ((f j).1 + (f' j).1)) =
            ∑ p : Fin (r + 1) → Fin (t - r + 1) × Fin (t - r + 1),
              ∏ j : Fin (r + 1),
                (pairZeroCount ((p j).1.1 + (p j).2.1) : ℝ) *
                  (v / 2) ^ ((p j).1.1 + (p j).2.1) := by
          let e : (Fin (r + 1) → Fin (t - r + 1)) × (Fin (r + 1) → Fin (t - r + 1)) ≃
              (Fin (r + 1) → Fin (t - r + 1) × Fin (t - r + 1)) :=
            { toFun := fun p j ↦ (p.1 j, p.2 j)
              invFun := fun g ↦ (fun j ↦ (g j).1, fun j ↦ (g j).2)
              left_inv := fun p ↦ by ext <;> rfl
              right_inv := fun g ↦ by ext <;> rfl }
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        have hprod_sum :
            (∑ p : Fin (r + 1) → Fin (t - r + 1) × Fin (t - r + 1),
              ∏ j : Fin (r + 1),
                (pairZeroCount ((p j).1.1 + (p j).2.1) : ℝ) *
                  (v / 2) ^ ((p j).1.1 + (p j).2.1)) =
            ∏ j : Fin (r + 1),
              ∑ ab : Fin (t - r + 1) × Fin (t - r + 1),
                (pairZeroCount (ab.1.1 + ab.2.1) : ℝ) *
                  (v / 2) ^ (ab.1.1 + ab.2.1) :=
          (Fintype.prod_sum fun (_j : Fin (r + 1)) (ab : Fin (t - r + 1) × Fin (t - r + 1)) ↦
            (pairZeroCount (ab.1.1 + ab.2.1) : ℝ) * (v / 2) ^ (ab.1.1 + ab.2.1)).symm
        rw [hpair, hprod_sum]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [← Fintype.sum_prod_type']
      rw [hsum_prod, prod_const, card_univ, Fintype.card_fin]
      refine pow_le_pow_left₀ (by positivity) ?_ (r + 1)
      have hconv : (∑ a : Fin (t - r + 1), ∑ b : Fin (t - r + 1),
            (pairZeroCount (a.1 + b.1) : ℝ) * (v / 2) ^ (a.1 + b.1)) =
          ∑ k ∈ range (t - r + 1), ∑ k' ∈ range (t - r + 1),
            (pairZeroCount (k + k') : ℝ) * (v / 2) ^ (k + k') := by
        have h1 : ∀ a : ℕ, (∑ b : Fin (t - r + 1),
            (pairZeroCount (a + b.1) : ℝ) * (v / 2) ^ (a + b.1)) =
            ∑ k' ∈ range (t - r + 1),
              (pairZeroCount (a + k') : ℝ) * (v / 2) ^ (a + k') :=
          fun a ↦ Fin.sum_univ_eq_sum_range
            (fun k' ↦ (pairZeroCount (a + k') : ℝ) * (v / 2) ^ (a + k')) (t - r + 1)
        simp_rw [h1]
        exact Fin.sum_univ_eq_sum_range
          (fun k ↦ ∑ k' ∈ range (t - r + 1),
            (pairZeroCount (k + k') : ℝ) * (v / 2) ^ (k + k')) (t - r + 1)
      rw [hconv]
      exact hsum_pair (t - r)
    have hdiv := div_le_div_of_nonneg_right hprod_v (by positivity : 0 ≤ (v / 2) ^ (2 * (t - r)))
    rw [mul_div_cancel_right₀ _ (by positivity)] at hdiv
    have hscale : ((2 : ℝ) ^ r * (Sval ^ (r + 1) / (v / 2) ^ (2 * (t - r)))) / (4 : ℝ) ^ (2 * t) =
        Sval * ((121 / 256 : ℝ) ^ t) * ((2848 / 3249 : ℝ) ^ r) := by
      have ht_eq : (4 : ℝ) ^ (2 * t) = (16 : ℝ) ^ t := by rw [pow_mul]; norm_num
      have hsub_t : (v / 2) ^ (2 * (t - r)) = (v / 2) ^ (2 * t) / (v / 2) ^ (2 * r) := by
        have h2 : 2 * t = 2 * (t - r) + 2 * r := by omega
        rw [h2, pow_add, mul_div_cancel_right₀ _ (by positivity)]
      rw [hsub_t, div_div_eq_mul_div, ht_eq]
      have hv2 : (v / 2) ^ (2 * t) = (16 / 121 : ℝ) ^ t := by
        rw [pow_mul]; norm_num [v]
      have hvr : (v / 2) ^ (2 * r) = (16 / 121 : ℝ) ^ r := by
        rw [pow_mul]; norm_num [v]
      rw [hv2, hvr]
      have hpow_t : ((16 / 121 : ℝ) ^ t * (16 : ℝ) ^ t)⁻¹ = (121 / 256 : ℝ) ^ t := by
        rw [← mul_pow, ← inv_pow]; norm_num
      have hpow_r : (2 : ℝ) ^ r * (Sval ^ r * (16 / 121 : ℝ) ^ r) = (2848 / 3249 : ℝ) ^ r := by
        rw [← mul_pow, ← mul_pow]; norm_num [Sval]
      calc (2 : ℝ) ^ r * (Sval ^ (r + 1) * (16 / 121 : ℝ) ^ r / (16 / 121 : ℝ) ^ t) /
            (16 : ℝ) ^ t
          = Sval * ((16 / 121 : ℝ) ^ t * (16 : ℝ) ^ t)⁻¹ *
              ((2 : ℝ) ^ r * (Sval ^ r * (16 / 121 : ℝ) ^ r)) := by
            rw [pow_succ]; ring
        _ = Sval * ((121 / 256 : ℝ) ^ t) * ((2848 / 3249 : ℝ) ^ r) := by
            rw [hpow_t, hpow_r]
    calc ((2 : ℝ) ^ r *
          (∑ k ∈ fib (t - r) r, ∑ k' ∈ fib (t - r) r,
            ∏ j : Fin (r + 1), (pairZeroCount (k j + k' j) : ℝ))) / (4 : ℝ) ^ (2 * t)
        ≤ ((2 : ℝ) ^ r * (Sval ^ (r + 1) / (v / 2) ^ (2 * (t - r)))) / (4 : ℝ) ^ (2 * t) := by
          gcongr
      _ = Sval * ((121 / 256 : ℝ) ^ t) * ((2848 / 3249 : ℝ) ^ r) := hscale
  have hsum_all := (div_le_div_of_nonneg_right hW_le (by positivity : 0 ≤ (4 : ℝ) ^ (2 * t)))
  rw [sum_div] at hsum_all
  refine hsum_all.trans ((sum_le_sum hr_bound).trans ?_)
  rw [← mul_sum]
  have hgeom : ∑ r ∈ range (t + 1), (2848 / 3249 : ℝ) ^ r ≤ 3249 / 401 := by
    let q : ℝ := 2848 / 3249
    have hq0 : 0 ≤ q := by norm_num [q]
    have h1q : 0 < 1 - q := by norm_num [q]
    have hid : ∀ N : ℕ, (1 - q) * ∑ r ∈ range N, q ^ r = 1 - q ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
    have hle : (1 - q) * ∑ r ∈ range (t + 1), q ^ r ≤ 1 := by
      rw [hid (t + 1)]; linarith [pow_nonneg hq0 (t + 1)]
    have hdiv := (le_div_iff₀' h1q).mpr hle
    norm_num [q] at hdiv ⊢
    exact hdiv
  have hSval_mul : Sval * ((121 / 256 : ℝ) ^ t) * (3249 / 401 : ℝ) =
      (10769 / 401 : ℝ) * ((121 / 256 : ℝ) ^ t) := by
    dsimp [Sval]
    ring
  calc Sval * ((121 / 256 : ℝ) ^ t) * ∑ r ∈ range (t + 1), (2848 / 3249 : ℝ) ^ r
      ≤ Sval * ((121 / 256 : ℝ) ^ t) * (3249 / 401 : ℝ) := by gcongr
    _ = (10769 / 401 : ℝ) * ((121 / 256 : ℝ) ^ t) := hSval_mul
    _ ≤ 27 * ((121 / 256 : ℝ) ^ t) := by
        have : (10769 / 401 : ℝ) ≤ 27 := by norm_num
        gcongr

private lemma shannon_entropy_ge_neg_log_l2 {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) (hsq_pos : 0 < ∑ a : α, p a ^ 2) :
    -Real.log (∑ a : α, p a ^ 2) ≤ -∑ a : α, p a * Real.log (p a) := by
  let S := ∑ a : α, p a ^ 2
  have hle : ∀ a : α, p a * Real.log (p a) ≤ p a * Real.log S + (p a ^ 2 / S - p a) := by
    intro a
    by_cases ha : p a = 0
    · simp [ha]
    · have ha_pos : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm ha)
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos ha_pos hsq_pos)
      rw [Real.log_div ha_pos.ne' hsq_pos.ne'] at hlog2
      have hmul2 := mul_le_mul_of_nonneg_left hlog2 ha_pos.le
      have hrhs2 : p a * (p a / S - 1) = p a ^ 2 / S - p a := by ring
      rw [hrhs2] at hmul2
      linarith
  have hsum : ∑ a : α, p a * Real.log (p a) ≤ Real.log S := by
    calc ∑ a : α, p a * Real.log (p a)
        ≤ ∑ a : α, (p a * Real.log S + (p a ^ 2 / S - p a)) := sum_le_sum fun a _ ↦ hle a
      _ = (∑ a : α, p a) * Real.log S + ((∑ a : α, p a ^ 2) / S - ∑ a : α, p a) := by
          simp_rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div]
      _ = Real.log S := by
          rw [hp1, one_mul, div_self hsq_pos.ne', sub_self, add_zero]
  linarith

/-- Lower bound on the Shannon entropy of the $t$-step universal-cover distribution `ucEval`:
$$H(\mathrm{ucEval}(U_t)) \ge t \ln(256 / 121) - \ln 27.$$ -/
theorem ucEntropy_ge (t : ℕ) :
    (t : ℝ) * Real.log (256 / 121 : ℝ) - Real.log 27 ≤
      -∑ u ∈ (univ : Finset (Fin t → Fin 4)).image ucEval,
        (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) *
          Real.log
            (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) := by
  let U := (univ : Finset (Fin t → Fin 4)).image ucEval
  let p0 : UCState → ℝ := fun u ↦
    ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t
  let p : U → ℝ := fun u ↦ p0 u.1
  have hp0 : ∀ u : U, 0 ≤ p u := fun u ↦ by positivity
  have hp1 : ∑ u : U, p u = 1 := by
    dsimp only [p]
    rw [Finset.sum_coe_sort U p0]
    dsimp only [p0]
    rw [← sum_div]
    have hpart : ∑ u ∈ U, ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) =
        (4 : ℝ) ^ t := by
      have hnat : ∑ u ∈ U, (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card =
          (univ : Finset (Fin t → Fin 4)).card := by
        rw [← card_biUnion]
        · congr 1
          ext w
          simp [U]
        · intro u₁ _ u₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro w h1 h2
          rw [mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      exact_mod_cast (by simpa [card_univ, Fintype.card_fun, Fintype.card_fin] using hnat :
        ∑ u ∈ U, (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card = 4 ^ t)
    rw [hpart, div_self (by positivity)]
  have hsq_eq : ∑ u : U, p u ^ 2 =
      ((univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦
          ucEval q.1 = ucEval q.2).card : ℝ) / (4 : ℝ) ^ (2 * t) := by
    dsimp only [p]
    rw [Finset.sum_coe_sort U (fun u ↦ p0 u ^ 2)]
    dsimp only [p0]
    have hsplit :
        (univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦ ucEval q.1 = ucEval q.2) =
          U.biUnion fun u ↦
            (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u) ×ˢ
              (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u) := by
      ext ⟨w₁, w₂⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_product, U]
      constructor
      · intro heq
        exact ⟨ucEval w₁, ⟨w₁, rfl⟩, heq ▸ rfl, heq.symm⟩
      · rintro ⟨u, _, h1, h2⟩
        exact h1.trans h2.symm
    have hnat :
        (univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦ ucEval q.1 = ucEval q.2).card =
          ∑ u ∈ U, (univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card ^ 2 := by
      rw [hsplit, card_biUnion]
      · refine sum_congr rfl fun u _ ↦ ?_
        rw [card_product, sq]
      · intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨w₁, w₂⟩ h1 h2
        rw [mem_product, mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    have hcast :
        ((univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦
            ucEval q.1 = ucEval q.2).card : ℝ) =
          ∑ u ∈ U, ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) ^ 2 := by
      exact_mod_cast hnat
    rw [hcast, sum_div]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [div_pow, ← pow_mul]
    congr 2
    ring
  have hsq_pos : 0 < ∑ u : U, p u ^ 2 := by
    rw [hsq_eq]
    have hmem : ((fun _ : Fin t ↦ (0 : Fin 4)), (fun _ : Fin t ↦ (0 : Fin 4))) ∈
        univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦ ucEval q.1 = ucEval q.2 := by
      simp
    have hpos_card : 0 < (univ.filter fun q : (Fin t → Fin 4) × (Fin t → Fin 4) ↦
        ucEval q.1 = ucEval q.2).card := card_pos.mpr ⟨_, hmem⟩
    exact div_pos (Nat.cast_pos.mpr hpos_card) (by positivity)
  have hjensen := shannon_entropy_ge_neg_log_l2 hp0 hp1 hsq_pos
  have hbd : ∑ u : U, p u ^ 2 ≤ 27 * (121 / 256 : ℝ) ^ t := hsq_eq ▸ uc_l2_collision_bound t
  have hlog_bd : -Real.log (27 * (121 / 256 : ℝ) ^ t) ≤ -Real.log (∑ u : U, p u ^ 2) :=
    neg_le_neg (Real.log_le_log hsq_pos hbd)
  have hlog_eq : -Real.log (27 * (121 / 256 : ℝ) ^ t) =
      (t : ℝ) * Real.log (256 / 121 : ℝ) - Real.log 27 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, neg_add]
    have hinv : Real.log (121 / 256 : ℝ) = -Real.log (256 / 121 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    ring
  have hsum_eq : -∑ u : U, p u * Real.log (p u) =
      -∑ u ∈ U,
        (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) *
          Real.log
            (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) := by
    dsimp only [p]
    rw [Finset.sum_coe_sort U (fun u ↦ p0 u * Real.log (p0 u))]
  rw [← hlog_eq, ← hsum_eq]
  exact hlog_bd.trans hjensen

end DiaconisHolmesNealEntropy

end Papers.arxiv_2411_08295
