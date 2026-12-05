module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15963.AuxInequalities
public import Papers.arxiv_2405_15963.RandLines

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competitive Analysis of Algorithm 2 on Lines (Section 4)

This module completes the competitive analysis of Algorithm 2 (`alg:lines`) from Section 4 of
Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid, *Learning Minimum
Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`): the per-merge rearranging inequality
(`lem_merge_inequality`), the total expected moving and rearranging cost bound
(`th:ub_rearranging_costs`), and the `8 ln n` (and sharper `4 ln n`) competitive ratio
(`thm:final_comp_ratio_lines`).

## Main definitions

* `Papers.arxiv_2405_15963.rearrCostAt`: exact expected rearranging cost at a valid line merge
  from a fixed permutation `π`.
* `Papers.arxiv_2405_15963.rearrExpectedCost`: expected rearranging cost `E[R_{X, Z}]` of
  Algorithm 2 on request `r` after prefix `reqs`.

## Main results

* `merge_inequality` (`lem_merge_inequality`): per-merge expected rearranging cost bound.
* `ub_rearranging_costs_sharp`, `ub_rearranging_costs` (`th:ub_rearranging_costs`):
  `E[M + R] ≤ 4 (H_n - 1) |L₀ \ L_{π*}|` and `E[M + R] ≤ 8 H_n |L₀ \ L_{π*}|`.
* `final_comp_ratio_lines_sharp`, `final_comp_ratio_lines` (`thm:final_comp_ratio_lines`):
  `randLineStrategy n` is `4 ln n`-competitive and `8 ln n`-competitive for all `n ≥ 1`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### Lemma `lem_merge_inequality` (`main.tex:896-907`) -/

/-- Real-valued expected rearranging cost at a single valid merge `r` given current permutation
`π`: `2 c₁ c₂ / (c₁ + c₂)`. -/
noncomputable def rearrCostAt {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n)
    (π : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact if h : IsLineGraph G ∧ IsValidLineMerge G r then
    let X := compFinset G r.1
    let Z := compFinset G r.2
    let LX := pathOrderEndingAt h.1 r.1
    let LZ := pathOrderStartingAt h.1 r.2
    let c₂ : ℕ :=
      (if orientedAlong π LX then X.card.choose 2 else 0) +
      (if blockLeft π X Z then X.card * Z.card else 0) +
      (if orientedAlong π LZ then Z.card.choose 2 else 0)
    let c₁ : ℕ :=
      (if ¬ orientedAlong π LX then X.card.choose 2 else 0) +
      (if ¬ blockLeft π X Z then X.card * Z.card else 0) +
      (if ¬ orientedAlong π LZ then Z.card.choose 2 else 0)
    (2 * (c₁ : ℝ) * (c₂ : ℝ)) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)
  else 0

/-- Expected rearranging cost `E[R_{X, Z}]` of Algorithm 2 on request `r` after prefix `reqs`. -/
noncomputable def rearrExpectedCost {n : ℕ} (s₀ : (lineProblem n).State)
    (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n) : ℝ :=
  ∑ π : Equiv.Perm (Fin n),
    (randLinePermDist s₀ reqs π).toReal * rearrCostAt (lineGraphAfter s₀.1 reqs) r π

/-- **Lemma `lem_merge_inequality` (`main.tex:896-907`)**: half the expected rearranging cost at a
valid line merge `r` of components `X, Z` is bounded by
`|(L₀ \ L_{π*}) ∩ L_{X,X}| · (|X||Z| + C(|Z|,2)) / C(|X|+|Z|,2) +
 |(L₀ \ L_{π*}) ∩ L_{X,Z}| · (C(|X|,2) + C(|Z|,2)) / C(|X|+|Z|,2) +
 |(L₀ \ L_{π*}) ∩ L_{Z,Z}| · (|X||Z| + C(|X|,2)) / C(|X|+|Z|,2)`. -/
theorem merge_inequality {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {r : Fin n × Fin n} (hval : IsValidLineMerge (lineGraphAfter s₀.1 reqs) r)
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : IsMinLA (lineMergeStep (lineGraphAfter s₀.1 reqs) r) πStar) :
    let G := lineGraphAfter s₀.1 reqs
    let X := compFinset G r.1
    let Z := compFinset G r.2
    let I := leftOfSet s₀.2 \ leftOfSet πStar
    (1 / 2 : ℝ) * rearrExpectedCost s₀ reqs r ≤
      ((I ∩ pairSet X X).card : ℝ) *
        (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) +
      ((I ∩ pairSet X Z).card : ℝ) *
        (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) +
      ((I ∩ pairSet Z Z).card : ℝ) *
        (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
          (((X.card + Z.card).choose 2 : ℕ) : ℝ)) := by
  classical
  dsimp only
  set G := lineGraphAfter s₀.1 reqs
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set I := leftOfSet s₀.2 \ leftOfSet πStar
  set ν := randLinePermDist s₀ reqs
  have hG_line : IsLineGraph G := isLineGraph_lineGraphAfter (hs₀ ▸ isLineGraph_bot) reqs
  have hG'_line : IsLineGraph (lineMergeStep G r) := isLineGraph_lineMergeStep hG_line r
  obtain ⟨hnr, hdeg1, hdeg2⟩ := isValidLineMerge_iff.mp hval
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have hXZ_ne : X ≠ Z := fun heq ↦ hnr (compFinset_eq_iff.mp heq)
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  set LX := pathOrderEndingAt hG_line r.1
  set LZ := pathOrderStartingAt hG_line r.2
  set L := mergedPathOrder hG_line r
  obtain ⟨hLX, _, _⟩ := pathOrderEndingAt_spec hG_line hdeg1
  obtain ⟨hLZ, _, _⟩ := pathOrderStartingAt_spec hG_line hdeg2
  obtain ⟨hLX_nd, hLX_mem, _, _⟩ := isPathOrder_iff.mp hLX
  obtain ⟨hLZ_nd, hLZ_mem, _, _⟩ := isPathOrder_iff.mp hLZ
  have hL := mergedPathOrder_isPathOrder hG_line hval
  obtain ⟨hL_nd, hL_mem, _, _⟩ := isPathOrder_iff.mp hL
  set a : Fin 3 → ℝ := ![((X.card.choose 2 : ℕ) : ℝ), ((X.card * Z.card : ℕ) : ℝ),
    ((Z.card.choose 2 : ℕ) : ℝ)]
  have ha_nn : ∀ i : Fin 3, 0 ≤ a i := fun i ↦ by fin_cases i <;> exact Nat.cast_nonneg _
  have hchoose_add : (X.card + Z.card).choose 2 =
      X.card.choose 2 + X.card * Z.card + Z.card.choose 2 := by
    have h1 : 2 * X.card.choose 2 = X.card * (X.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self X.card).two_dvd]
    have h2 : 2 * Z.card.choose 2 = Z.card * (Z.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self Z.card).two_dvd]
    have h3 : 2 * (X.card + Z.card).choose 2 = (X.card + Z.card) * (X.card + Z.card - 1) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (X.card + Z.card)).two_dvd]
    have hx1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩
    have hz1 : 1 ≤ Z.card := Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩
    zify [hx1, hz1, (show 1 ≤ X.card + Z.card by omega)] at h1 h2 h3 ⊢; linarith
  have hA_sum : (∑ i : Fin 3, a i) = (((X.card + Z.card).choose 2 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_three, hchoose_add]; simp [a]
  have hA_pos : (0 : ℝ) < (((X.card + Z.card).choose 2 : ℕ) : ℝ) := by
    have hx1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩
    have hz1 : 1 ≤ Z.card := Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩
    exact_mod_cast Nat.choose_pos (show 2 ≤ X.card + Z.card by omega)
  -- Bound `a_0 P[E_0]`, `a_1 P[E_1]`, `a_2 P[E_2]` uniformly for both orientations of `πStar`:
  have hbound_dir : ∀ (dir : Bool),
      (dir = true → orientedAlong πStar L) →
      (dir = false → orientedAlong πStar L.reverse) →
      (1 / 2 : ℝ) * rearrExpectedCost s₀ reqs r ≤
        ((I ∩ pairSet X X).card : ℝ) *
          (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) +
        ((I ∩ pairSet X Z).card : ℝ) *
          (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) +
        ((I ∩ pairSet Z Z).card : ℝ) *
          (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ)) := by
    intro dir hdirT hdirF
    -- Define indicator `t π : Fin 3 → Bool` of disagreement with `πStar`:
    let E0 : Equiv.Perm (Fin n) → Prop :=
      fun π ↦ if dir then ¬ orientedAlong π LX else orientedAlong π LX
    let E1 : Equiv.Perm (Fin n) → Prop :=
      fun π ↦ if dir then ¬ blockLeft π X Z else blockLeft π X Z
    let E2 : Equiv.Perm (Fin n) → Prop :=
      fun π ↦ if dir then ¬ orientedAlong π LZ else orientedAlong π LZ
    -- Pointwise bound via `pointwise_cross_product_le`:
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (1 / 2 : ℝ) * rearrCostAt G r π ≤
          (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
            (a 0 * if E0 π then (1 : ℝ) else 0) +
          (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
            (a 1 * if E1 π then (1 : ℝ) else 0) +
          (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
            (a 2 * if E2 π then (1 : ℝ) else 0) := by
      intro π
      have hcond : IsLineGraph G ∧ IsValidLineMerge G r := ⟨hG_line, hval⟩
      have hrearr_def : rearrCostAt G r π =
          (2 * (((if ¬ orientedAlong π LX then X.card.choose 2 else 0) +
                (if ¬ blockLeft π X Z then X.card * Z.card else 0) +
                (if ¬ orientedAlong π LZ then Z.card.choose 2 else 0) : ℕ) : ℝ) *
               (((if orientedAlong π LX then X.card.choose 2 else 0) +
                (if blockLeft π X Z then X.card * Z.card else 0) +
                (if orientedAlong π LZ then Z.card.choose 2 else 0) : ℕ) : ℝ)) /
          (((X.card + Z.card).choose 2 : ℕ) : ℝ) := by
        unfold rearrCostAt
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
      let t : Fin 3 → Bool := ![decide (E0 π), decide (E1 π), decide (E2 π)]
      have hcross := pointwise_cross_product_le ha_nn t
      rw [hA_sum] at hcross
      have hlhs :
          (∑ i : Fin 3, (if !t i then a i else 0)) * (∑ i : Fin 3, (if t i then a i else 0)) =
          (((if ¬ orientedAlong π LX then X.card.choose 2 else 0) +
            (if ¬ blockLeft π X Z then X.card * Z.card else 0) +
            (if ¬ orientedAlong π LZ then Z.card.choose 2 else 0) : ℕ) : ℝ) *
          (((if orientedAlong π LX then X.card.choose 2 else 0) +
            (if blockLeft π X Z then X.card * Z.card else 0) +
            (if orientedAlong π LZ then Z.card.choose 2 else 0) : ℕ) : ℝ) := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        change (((if !decide (E0 π) then ((X.card.choose 2 : ℕ) : ℝ) else 0) +
            (if !decide (E1 π) then ((X.card * Z.card : ℕ) : ℝ) else 0)) +
            (if !decide (E2 π) then ((Z.card.choose 2 : ℕ) : ℝ) else 0)) *
          (((if decide (E0 π) then ((X.card.choose 2 : ℕ) : ℝ) else 0) +
            (if decide (E1 π) then ((X.card * Z.card : ℕ) : ℝ) else 0)) +
            (if decide (E2 π) then ((Z.card.choose 2 : ℕ) : ℝ) else 0)) = _
        have hterm : ∀ (p : Prop) [Decidable p] (c : ℕ),
            (if !(decide (if dir then ¬ p else p)) then (c : ℝ) else 0) =
              (if dir then (if p then (c : ℝ) else 0) else (if ¬ p then (c : ℝ) else 0)) ∧
            (if decide (if dir then ¬ p else p) then (c : ℝ) else 0) =
              (if dir then (if ¬ p then (c : ℝ) else 0) else (if p then (c : ℝ) else 0)) := by
          intro p _ c; cases dir <;> by_cases hp : p <;> simp [hp]
        dsimp only [E0, E1, E2]
        obtain ⟨h0L, h0R⟩ := hterm (orientedAlong π LX) (X.card.choose 2)
        obtain ⟨h1L, h1R⟩ := hterm (blockLeft π X Z) (X.card * Z.card)
        obtain ⟨h2L, h2R⟩ := hterm (orientedAlong π LZ) (Z.card.choose 2)
        rw [h0L, h1L, h2L, h0R, h1R, h2R]
        cases dir <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_ite,
          Nat.cast_zero]
        ring
      have hrhs :
          (∑ i : Fin 3,
            (if t i then (1 : ℝ) else 0) * a i *
              ((((X.card + Z.card).choose 2 : ℕ) : ℝ) - a i)) =
          (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) * (a 0 * if E0 π then (1 : ℝ) else 0) +
           ((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) * (a 1 * if E1 π then (1 : ℝ) else 0) +
           ((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) *
             (a 2 * if E2 π then (1 : ℝ) else 0)) := by
        rw [Fin.sum_univ_three, hchoose_add]
        by_cases h1 : E0 π <;> by_cases h2 : E1 π <;> by_cases h3 : E2 π <;>
          simp only [t, a, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, decide_true, decide_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add,
            one_mul, zero_mul, mul_one, mul_zero, Nat.cast_add] <;> ring
      rw [hrearr_def, mul_assoc (2 : ℝ), ← hlhs]
      have hdiv := div_le_div_of_nonneg_right hcross (le_of_lt hA_pos)
      rw [hrhs] at hdiv
      calc (1 / 2 : ℝ) *
            (2 * ((∑ i : Fin 3, if !t i then a i else 0) *
              (∑ i : Fin 3, if t i then a i else 0)) / (((X.card + Z.card).choose 2 : ℕ) : ℝ))
          = ((∑ i : Fin 3, if !t i then a i else 0) *
              (∑ i : Fin 3, if t i then a i else 0)) /
                (((X.card + Z.card).choose 2 : ℕ) : ℝ) := by ring
        _ ≤ _ := by
          convert hdiv using 1; ring
    -- Sum `hpt` weighted by `(ν π).toReal`:
    have hsum_le : (1 / 2 : ℝ) * rearrExpectedCost s₀ reqs r ≤
        (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
          (a 0 * permProb ν E0) +
        (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
          (a 1 * permProb ν E1) +
        (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) / (((X.card + Z.card).choose 2 : ℕ) : ℝ)) *
          (a 2 * permProb ν E2) := by
      unfold rearrExpectedCost
      rw [Finset.mul_sum]
      calc ∑ π : Equiv.Perm (Fin n), (1 / 2 : ℝ) * ((ν π).toReal * rearrCostAt G r π)
          = ∑ π : Equiv.Perm (Fin n), (ν π).toReal * ((1 / 2 : ℝ) * rearrCostAt G r π) := by
            refine Finset.sum_congr rfl fun π _ ↦ by ring
        _ ≤ ∑ π : Equiv.Perm (Fin n), (ν π).toReal *
              ((((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
                  (((X.card + Z.card).choose 2 : ℕ) : ℝ)) * (a 0 * if E0 π then (1 : ℝ) else 0) +
               (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
                  (((X.card + Z.card).choose 2 : ℕ) : ℝ)) * (a 1 * if E1 π then (1 : ℝ) else 0) +
               (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
                  (((X.card + Z.card).choose 2 : ℕ) : ℝ)) * (a 2 * if E2 π then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_left (hpt π) ENNReal.toReal_nonneg
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            rw [permProb_eq_sum_indicator, permProb_eq_sum_indicator, permProb_eq_sum_indicator]
            simp only [Finset.mul_sum]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring
              · refine Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring
            · refine Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring
    -- Bound each of the 3 probability terms by the corresponding `I ∩ pairSet` cardinality!
    have hsupp_min : ∀ π ∈ ν.support, IsMinLA G π :=
      randLinePermDist_support_isMinLA hs₀ reqs
    have hpp_L : pathPairs L = pathPairs LX ∪ (X ×ˢ Z) ∪ pathPairs LZ := by
      rw [show L = LX ++ LZ from mergedPathOrder_eq hG_line r]
      exact pathPairs_append hLX_nd hLZ_nd hLX_mem hLZ_mem hXZ
    have hprob_comp : ∀ (C : Finset (Fin n)) (M : List (Fin n)),
        C ∈ components G → IsPathOrder G C M →
        (∀ p ∈ pathPairs M, p ∈ pathPairs L) →
        ((C.card.choose 2 : ℕ) : ℝ) *
            permProb ν (fun π ↦ if dir then ¬ orientedAlong π M else orientedAlong π M) ≤
          ((I ∩ pairSet C C).card : ℝ) := by
      intro C M hC_mem hM hsub_L
      obtain ⟨hM_nd, hM_mem, _, _⟩ := isPathOrder_iff.mp hM
      by_cases hC2 : 2 ≤ C.card
      · have hlen_M : 2 ≤ M.length := by
          have : M.toFinset = C := by ext x; simp [hM_mem]
          rw [← this, List.toFinset_card_of_nodup hM_nd] at hC2; exact hC2
        have hposC : ((C.card.choose 2 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hC2).ne'
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [proba_direction hs₀ reqs hC_mem hC2 hM]
          have hsub : pathPairs M ∩ leftOfSet s₀.2 ⊆ I ∩ pairSet C C := by
            rintro ⟨u, v⟩ hp
            rw [Finset.mem_inter] at hp
            rw [Finset.mem_inter, mem_leftOfSet_sdiff, mem_pairSet]
            have hlt_star : πStar v < πStar u :=
              (lt_of_mem_pathPairs hL_nd (hsub_L (u, v) hp.1)).2 (hdirF rfl)
            have huv_M := mem_pathPairs.mp hp.1
            exact ⟨⟨mem_leftOfSet.mp hp.2, hlt_star⟩,
              Or.inl ⟨(hM_mem u).mp huv_M.1, (hM_mem v).mp huv_M.2.1⟩⟩
          have hle : ((pathPairs M ∩ leftOfSet s₀.2).card : ℝ) ≤ ((I ∩ pairSet C C).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          calc ((C.card.choose 2 : ℕ) : ℝ) *
                (((pathPairs M ∩ leftOfSet s₀.2).card : ℝ) / ((C.card.choose 2 : ℕ) : ℝ))
              = ((pathPairs M ∩ leftOfSet s₀.2).card : ℝ) := mul_div_cancel₀ _ hposC
            _ ≤ ((I ∩ pairSet C C).card : ℝ) := hle
        · simp only [↓reduceIte]
          have hcongr : permProb ν (fun π ↦ ¬ orientedAlong π M) =
              permProb ν (fun π ↦ orientedAlong π M.reverse) :=
            permProb_congr_on_support fun π hπ ↦
              (orientedAlong_reverse_iff hG_line (hsupp_min π hπ) hM hlen_M).symm
          rw [hcongr, proba_direction hs₀ reqs hC_mem hC2 hM.reverse]
          have hsub : pathPairs M.reverse ∩ leftOfSet s₀.2 ⊆ I ∩ pairSet C C := by
            rintro ⟨u, v⟩ hp
            rw [Finset.mem_inter] at hp
            rw [Finset.mem_inter, mem_leftOfSet_sdiff, mem_pairSet]
            have hvu : (v, u) ∈ pathPairs M := (mem_pathPairs_reverse hM_nd).mp hp.1
            have hlt_star : πStar v < πStar u :=
              (lt_of_mem_pathPairs hL_nd (hsub_L (v, u) hvu)).1 (hdirT rfl)
            have hvu_M := mem_pathPairs.mp hvu
            exact ⟨⟨mem_leftOfSet.mp hp.2, hlt_star⟩,
              Or.inl ⟨(hM_mem u).mp hvu_M.2.1, (hM_mem v).mp hvu_M.1⟩⟩
          have hle : ((pathPairs M.reverse ∩ leftOfSet s₀.2).card : ℝ) ≤
              ((I ∩ pairSet C C).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          calc ((C.card.choose 2 : ℕ) : ℝ) *
                (((pathPairs M.reverse ∩ leftOfSet s₀.2).card : ℝ) / ((C.card.choose 2 : ℕ) : ℝ))
              = ((pathPairs M.reverse ∩ leftOfSet s₀.2).card : ℝ) := mul_div_cancel₀ _ hposC
            _ ≤ ((I ∩ pairSet C C).card : ℝ) := hle
      · have h0 : C.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    have hb0 : a 0 * permProb ν E0 ≤ ((I ∩ pairSet X X).card : ℝ) :=
      hprob_comp X LX hX_mem hLX fun p hp ↦ by
        rw [hpp_L]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    have hb2 : a 2 * permProb ν E2 ≤ ((I ∩ pairSet Z Z).card : ℝ) :=
      hprob_comp Z LZ hZ_mem hLZ fun p hp ↦ by
        rw [hpp_L]; exact Finset.mem_union_right _ hp
    have hb1 : a 1 * permProb ν E1 ≤ ((I ∩ pairSet X Z).card : ℝ) := by
      have hposXZ : ((X.card * Z.card : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩)
          (Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩)).ne'
      cases dir
      · simp only [a, E1, Matrix.cons_val_one, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
        rw [proba_left_or_right_line hs₀ reqs hX_mem hZ_mem hXZ_ne]
        have hsub : (X ×ˢ Z) ∩ leftOfSet s₀.2 ⊆ I ∩ pairSet X Z := by
          rintro ⟨u, v⟩ hp
          rw [Finset.mem_inter, Finset.mem_product] at hp
          rw [Finset.mem_inter, mem_leftOfSet_sdiff, mem_pairSet]
          have huv_L : (u, v) ∈ pathPairs L := by
            rw [hpp_L]; exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr hp.1))
          exact ⟨⟨mem_leftOfSet.mp hp.2, (lt_of_mem_pathPairs hL_nd huv_L).2 (hdirF rfl)⟩,
            Or.inl hp.1⟩
        have hle : (((X ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) ≤ ((I ∩ pairSet X Z).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        calc ((X.card * Z.card : ℕ) : ℝ) *
              ((((X ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) / ((X.card * Z.card : ℕ) : ℝ))
            = (((X ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) := mul_div_cancel₀ _ hposXZ
          _ ≤ ((I ∩ pairSet X Z).card : ℝ) := hle
      · simp only [a, E1, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
        have hcongr : permProb ν (fun π ↦ ¬ blockLeft π X Z) =
            permProb ν (fun π ↦ blockLeft π Z X) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          have hX_c := isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hX_mem
          have hZ_c := isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hZ_mem
          constructor
          · intro hnot
            rcases block_left_or_right hX_c hZ_c hXZ with h | h
            · exact absurd h hnot
            · exact h
          · exact blockLeft_asymm ⟨r.2, self_mem_compFinset G r.2⟩ ⟨r.1, self_mem_compFinset G r.1⟩
        rw [hcongr, proba_left_or_right_line hs₀ reqs hZ_mem hX_mem hXZ_ne.symm]
        have hsub : (Z ×ˢ X) ∩ leftOfSet s₀.2 ⊆ I ∩ pairSet X Z := by
          rintro ⟨u, v⟩ hp
          rw [Finset.mem_inter, Finset.mem_product] at hp
          rw [Finset.mem_inter, mem_leftOfSet_sdiff, mem_pairSet]
          have hvu_L : (v, u) ∈ pathPairs L := by
            rw [hpp_L]; exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩))
          exact ⟨⟨mem_leftOfSet.mp hp.2, (lt_of_mem_pathPairs hL_nd hvu_L).1 (hdirT rfl)⟩,
            Or.inr hp.1⟩
        have hle : (((Z ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) ≤ ((I ∩ pairSet X Z).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hposZX : ((Z.card * X.card : ℕ) : ℝ) ≠ 0 := by rw [mul_comm]; exact hposXZ
        calc ((X.card * Z.card : ℕ) : ℝ) *
              ((((Z ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) / ((Z.card * X.card : ℕ) : ℝ))
            = (((Z ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) := by
              rw [mul_comm X.card Z.card]; exact mul_div_cancel₀ _ hposZX
          _ ≤ ((I ∩ pairSet X Z).card : ℝ) := hle
    refine hsum_le.trans ?_
    have hc0 : 0 ≤ ((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
        (((X.card + Z.card).choose 2 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc1 : 0 ≤ ((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
        (((X.card + Z.card).choose 2 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc2 : 0 ≤ ((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
        (((X.card + Z.card).choose 2 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  rcases orientedAlong_or_reverse hG'_line hπStar hL with hfwd | hbwd
  · exact hbound_dir true (fun _ ↦ hfwd) (fun h ↦ Bool.noConfusion h)
  · exact hbound_dir false (fun h ↦ Bool.noConfusion h) (fun _ ↦ hbwd)

/-! ### Expected moving swaps for Algorithm 2 -/

private theorem expected_number_of_swaps_line {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {r : Fin n × Fin n} (hval : IsValidLineMerge (lineGraphAfter s₀.1 reqs) r)
    {Y : Finset (Fin n)}
    (hY : Y ∈ (((components (lineGraphAfter s₀.1 reqs)).erase
      (compFinset (lineGraphAfter s₀.1 reqs) r.1)).erase
      (compFinset (lineGraphAfter s₀.1 reqs) r.2)))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : IsMinLA (lineMergeStep (lineGraphAfter s₀.1 reqs) r) πStar) :
    let G := lineGraphAfter s₀.1 reqs
    let X := compFinset G r.1
    let Z := compFinset G r.2
    ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
      permProb (randLinePermDist s₀ reqs) (fun π ↦ blockBetween π X Y Z) ≤
      (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) +
      (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) := by
  classical
  dsimp only
  set G := lineGraphAfter s₀.1 reqs
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set ν := randLinePermDist s₀ reqs
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  rw [Finset.mem_erase, Finset.mem_erase] at hY
  obtain ⟨hYZ_ne, hYX_ne, hY_mem⟩ := hY
  have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
  have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
  have hneY : Y.Nonempty := nonempty_of_mem_components hY_mem
  have hG_line : IsLineGraph G := isLineGraph_lineGraphAfter (hs₀ ▸ isLineGraph_bot) reqs
  have hG'_line : IsLineGraph (lineMergeStep G r) := isLineGraph_lineMergeStep hG_line r
  have hcomps := (components_lineMergeStep hval).1
  have hXZ_contig : IsContiguous πStar (X ∪ Z) :=
    isMinLA_lineGraph_contiguous hG'_line hπStar (by rw [hcomps]; exact Finset.mem_insert_self ..)
  have hY_contig : IsContiguous πStar Y :=
    isMinLA_lineGraph_contiguous hG'_line hπStar
      (by rw [hcomps]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hYZ_ne, Finset.mem_erase.mpr ⟨hYX_ne, hY_mem⟩⟩))
  have hUZY_disj : Disjoint (X ∪ Z) Y :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_of_mem_components hX_mem hY_mem hYX_ne.symm,
       disjoint_of_mem_components hZ_mem hY_mem hYZ_ne.symm⟩
  have hcoeff_nn : 0 ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by
    positivity
  have hX_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneX).ne'
  have hZ_ne : (Z.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneZ).ne'
  have hY_ne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneY).ne'
  have hXZ_neR : ((X.card + Z.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.add_pos_left (Finset.card_pos.mpr hneX) _).ne'
  rcases block_left_or_right hXZ_contig hY_contig hUZY_disj with hUZY | hYUZ
  · have hprob_le : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
        permProb ν (fun π ↦ blockLeft π Y Z) + permProb ν (fun π ↦ blockLeft π Y X) :=
      (permProb_mono_on_support fun π _ hbet ↦ by
        rcases hbet with ⟨_, hYZ⟩ | ⟨_, hYX⟩
        · exact Or.inl hYZ
        · exact Or.inr hYX).trans (permProb_or_le ν _ _)
    have hsub_YZ : (Y ×ˢ Z) ∩ leftOfSet s₀.2 ⊆
        pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨y, z⟩ hyz
      rw [Finset.mem_inter, Finset.mem_product] at hyz
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inr hyz.1, mem_leftOfSet.mp hyz.2,
        hUZY z (Finset.mem_union_right X hyz.1.2) y hyz.1.1⟩
    have hsub_YX : (Y ×ˢ X) ∩ leftOfSet s₀.2 ⊆
        pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨y, x⟩ hyx
      rw [Finset.mem_inter, Finset.mem_product] at hyx
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inr hyx.1, mem_leftOfSet.mp hyx.2,
        hUZY x (Finset.mem_union_left Z hyx.1.2) y hyx.1.1⟩
    have hc1 : (((Y ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_YZ)
    have hc2 : (((Y ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_YX)
    have hp1 := proba_left_or_right_line hs₀ reqs hY_mem hZ_mem hYZ_ne
    have hp2 := proba_left_or_right_line hs₀ reqs hY_mem hX_mem hYX_ne
    calc ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)
        ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            (permProb ν (fun π ↦ blockLeft π Y Z) + permProb ν (fun π ↦ blockLeft π Y X)) :=
          mul_le_mul_of_nonneg_left hprob_le hcoeff_nn
      _ = (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Y ×ˢ Z) ∩ leftOfSet s₀.2).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Y ×ˢ X) ∩ leftOfSet s₀.2).card : ℝ) := by
          rw [hp1, hp2]; push_cast; field_simp
      _ ≤ _ := by gcongr
  · have hprob_le : permProb ν (fun π ↦ blockBetween π X Y Z) ≤
        permProb ν (fun π ↦ blockLeft π Z Y) + permProb ν (fun π ↦ blockLeft π X Y) :=
      (permProb_mono_on_support fun π _ hbet ↦ by
        rcases hbet with ⟨hXY, _⟩ | ⟨hZY, _⟩
        · exact Or.inr hXY
        · exact Or.inl hZY).trans (permProb_or_le ν _ _)
    have hsub_ZY : (Z ×ˢ Y) ∩ leftOfSet s₀.2 ⊆
        pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨z, y⟩ hzy
      rw [Finset.mem_inter, Finset.mem_product] at hzy
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inl hzy.1, mem_leftOfSet.mp hzy.2,
        hYUZ y hzy.1.2 z (Finset.mem_union_right X hzy.1.1)⟩
    have hsub_XY : (X ×ˢ Y) ∩ leftOfSet s₀.2 ⊆
        pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar) := by
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_inter, Finset.mem_product] at hxy
      rw [Finset.mem_inter, mem_pairSet, mem_leftOfSet_sdiff]
      exact ⟨Or.inl hxy.1, mem_leftOfSet.mp hxy.2,
        hYUZ y hxy.1.2 x (Finset.mem_union_left Z hxy.1.1)⟩
    have hc1 : (((Z ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet Z Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_ZY)
    have hc2 : (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) ≤
        ((pairSet X Y ∩ (leftOfSet s₀.2 \ leftOfSet πStar)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_XY)
    have hp1 := proba_left_or_right_line hs₀ reqs hZ_mem hY_mem hYZ_ne.symm
    have hp2 := proba_left_or_right_line hs₀ reqs hX_mem hY_mem hYX_ne.symm
    calc ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)
        ≤ ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            (permProb ν (fun π ↦ blockLeft π Z Y) + permProb ν (fun π ↦ blockLeft π X Y)) :=
          mul_le_mul_of_nonneg_left hprob_le hcoeff_nn
      _ = (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((Z ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) +
          (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) := by
          rw [hp1, hp2]; push_cast; field_simp
      _ ≤ _ := by gcongr

/-! ### Theorem `th:ub_rearranging_costs` (`main.tex:953-960`) and `thm:final_comp_ratio_lines` -/

private theorem harmonic_mono_real' {a b : ℕ} (h : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  have hsub := sub_div_le_harmonic_sub_real h
  have hnn : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) := by positivity
  linarith

/-- Unified moving + rearranging potential of a pair `(u, v)` at graph `G`:
`2 (H_{|C_G(u)|} - 1) + 2 (H_{|C_G(v)|} - 1)` (note when `G.Reachable u v`, this equals
`4 (H_{|C_G(u)|} - 1)`!). -/
private noncomputable def linePotential {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    ℝ :=
  2 * ((harmonic (compFinset G p.1).card : ℝ) - 1) +
    2 * ((harmonic (compFinset G p.2).card : ℝ) - 1)

private theorem linePotential_bot {n : ℕ} (p : Fin n × Fin n) :
    linePotential (⊥ : SimpleGraph (Fin n)) p = 0 := by
  simp [linePotential, compFinset_bot, harmonic_succ]

private theorem linePotential_le {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) :
    linePotential G p ≤ 4 * ((harmonic n : ℝ) - 1) := by
  have h1 : (compFinset G p.1).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h2 : (compFinset G p.2).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hh1 := harmonic_mono_real' h1
  have hh2 := harmonic_mono_real' h2
  unfold linePotential; linarith

/-- Per-state triangle-inequality upper bound on `stepExpectedCost` for Algorithm 2 on a valid
line merge: moving cost plus rearranging cost. -/
private theorem randLine_stepExpectedCost_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG_line : IsLineGraph G) {r : Fin n × Fin n} (hval : IsValidLineMerge G r)
    {s : (lineProblem n).State} (hsG : s.1 = G) (hs_min : IsMinLA G s.2) :
    let X := compFinset G r.1
    let Z := compFinset G r.2
    let S := ((components G).erase X).erase Z
    (randLineStrategy n).stepExpectedCost s r ≤
      ENNReal.ofReal ((∑ Y ∈ S,
        if blockBetween s.2 X Y Z then
          ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
        else 0) + rearrCostAt G r s.2) := by
  classical
  dsimp only
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set S := ((components G).erase X).erase Z
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have hXZ_ne : X ≠ Z := fun heq ↦ (isValidLineMerge_iff.mp hval).1 (compFinset_eq_iff.mp heq)
  have hXZ_disj : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
  have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
  have hpos : 0 < X.card + Z.card := Nat.add_pos_left (Finset.card_pos.mpr hneX) _
  obtain ⟨_, hdeg1, hdeg2⟩ := isValidLineMerge_iff.mp hval
  set LX := pathOrderEndingAt hG_line r.1
  set LZ := pathOrderStartingAt hG_line r.2
  set L := mergedPathOrder hG_line r
  obtain ⟨hLX, _, _⟩ := pathOrderEndingAt_spec hG_line hdeg1
  obtain ⟨hLZ, _, _⟩ := pathOrderStartingAt_spec hG_line hdeg2
  have hL := mergedPathOrder_isPathOrder hG_line hval
  obtain ⟨hL_nd, hL_mem, _, _⟩ := isPathOrder_iff.mp hL
  have hL_fin : L.toFinset = X ∪ Z := by
    ext w; rw [List.mem_toFinset]; exact hL_mem w
  have hL_ne : L.toFinset.Nonempty :=
    hL_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
  have hcard_u : (X ∪ Z).card = X.card + Z.card := Finset.card_union_of_disjoint hXZ_disj
  have hX_c := isMinLA_lineGraph_contiguous hG_line hs_min hX_mem
  have hZ_c := isMinLA_lineGraph_contiguous hG_line hs_min hZ_mem
  have hcontig_G : ∀ C ∈ components G, IsContiguous s.2 C := fun C hC ↦
    isMinLA_lineGraph_contiguous hG_line hs_min hC
  have hrearr_exp : ∀ π_mid : Equiv.Perm (Fin n),
      IsMinLA G π_mid → IsContiguous π_mid (X ∪ Z) →
      (orientedAlong π_mid LX ↔ orientedAlong s.2 LX) →
      (orientedAlong π_mid LZ ↔ orientedAlong s.2 LZ) →
      (blockLeft π_mid X Z ↔ blockLeft s.2 X Z) →
      (∑' π', (randLineRearrStep G π_mid r) π' * (kendallDist s.2 π' : ℝ≥0∞)) ≤
        (kendallDist s.2 π_mid : ℝ≥0∞) + ENNReal.ofReal (rearrCostAt G r s.2) := by
    intro π_mid hmid_min hmid_c horX horZ hbl
    obtain ⟨hpos_r, hrearr_eq⟩ := randLineRearrStep_of_valid hG_line hval hmid_c
    have hdec := kendallDist_rearrange_decomp hG_line hval hmid_min hmid_c horX horZ hbl
    have hsum_c := kendallDist_rearrangeBlock_add_reverse hL_nd hL_ne (hL_fin ▸ hmid_c)
    rw [hL_fin, hcard_u] at hsum_c
    have htri : ∀ π', (kendallDist s.2 π' : ℝ≥0∞) ≤
        (kendallDist s.2 π_mid : ℝ≥0∞) + (kendallDist π_mid π' : ℝ≥0∞) := fun π' ↦ by
      exact_mod_cast kendallDist_triangle s.2 π_mid π'
    calc ∑' π', (randLineRearrStep G π_mid r) π' * (kendallDist s.2 π' : ℝ≥0∞)
        ≤ ∑' π', (randLineRearrStep G π_mid r) π' *
            ((kendallDist s.2 π_mid : ℝ≥0∞) + (kendallDist π_mid π' : ℝ≥0∞)) :=
          tsum_le_tsum fun π' ↦ mul_le_mul_of_nonneg_left (htri π') zero_le
      _ = (kendallDist s.2 π_mid : ℝ≥0∞) +
            ∑' π', (randLineRearrStep G π_mid r) π' * (kendallDist π_mid π' : ℝ≥0∞) := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right,
            (randLineRearrStep G π_mid r).tsum_coe, one_mul]
      _ = (kendallDist s.2 π_mid : ℝ≥0∞) + ENNReal.ofReal (rearrCostAt G r s.2) := by
          congr 1
          rw [hrearr_eq, Cslib.Probability.PMF.tsum_map_mul, tsum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true, coinPMF_false]
          set c₁ := kendallDist π_mid (rearrangeBlock π_mid L)
          set c₂ := kendallDist π_mid (rearrangeBlock π_mid L.reverse)
          have hrearr_def : rearrCostAt G r s.2 =
              (2 * (c₁ : ℝ) * (c₂ : ℝ)) / (((X.card + Z.card).choose 2 : ℕ) : ℝ) := by
            unfold rearrCostAt
            rw [dite_eq_left_of_eq_true (eq_true ⟨hG_line, hval⟩)]
            dsimp only
            have hc1 : c₁ = (if ¬ orientedAlong s.2 LX then X.card.choose 2 else 0) +
                (if ¬ blockLeft s.2 X Z then X.card * Z.card else 0) +
                (if ¬ orientedAlong s.2 LZ then Z.card.choose 2 else 0) := by
              convert hdec.2
            have hc2 : c₂ = (if orientedAlong s.2 LX then X.card.choose 2 else 0) +
                (if blockLeft s.2 X Z then X.card * Z.card else 0) +
                (if orientedAlong s.2 LZ then Z.card.choose 2 else 0) := by
              convert hdec.1
            rw [hc1, hc2]
          rw [hrearr_def, ENNReal.ofReal_div_of_pos (by
            have hx1 : 1 ≤ X.card := Finset.card_pos.mpr hneX
            have hz1 : 1 ≤ Z.card := Finset.card_pos.mpr hneZ
            exact_mod_cast Nat.choose_pos (show 2 ≤ X.card + Z.card by omega))]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast, add_comm c₂ c₁, hsum_c]
          simp only [div_eq_mul_inv]
          rw [mul_right_comm (c₁ : ℝ≥0∞), mul_right_comm (c₂ : ℝ≥0∞), ← add_mul]
          congr 1; ring
  have hstep_eq : (randLineStrategy n).stepExpectedCost s r =
      ∑' π', (randLinePermStep G s.2 r) π' * (kendallDist s.2 π' : ℝ≥0∞) := by
    rw [BehavioralStrategy.stepExpectedCost]
    change ∑' s', (PMF.map (fun π' ↦ (lineMergeStep s.1 r, π'))
      (randLinePermStep s.1 s.2 r)) s' * (kendallDist s.2 s'.2 : ℝ≥0∞) = _
    rw [hsG, Cslib.Probability.PMF.tsum_map_mul]
  rw [hstep_eq, tsum_randLinePermStep_mul,
    randLineMoveStep_of_valid hval, Cslib.Probability.PMF.tsum_map_mul, tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true, coinPMF_false]
  have hmid_BA_min := moveBlockTo_isMinLA_line_pre hG_line hs_min hZ_mem hX_mem hXZ_ne.symm
  have hmid_AB_min := moveBlockTo_isMinLA_line_pre hG_line hs_min hX_mem hZ_mem hXZ_ne
  have hmid_BA_c : IsContiguous (moveBlockTo s.2 Z X) (X ∪ Z) := by
    rw [Finset.union_comm]
    exact moveBlockTo_isContiguous_union hZ_c hX_c hXZ_disj.symm hneZ hneX
  have hmid_AB_c : IsContiguous (moveBlockTo s.2 X Z) (X ∪ Z) :=
    moveBlockTo_isContiguous_union hX_c hZ_c hXZ_disj hneX hneZ
  have hbl_BA : blockLeft (moveBlockTo s.2 Z X) X Z ↔ blockLeft s.2 X Z := by
    constructor <;> intro h a ha b hb
    · by_contra hnot
      have hba : s.2 b < s.2 a := by
        rcases block_left_or_right hX_c hZ_c hXZ_disj with h1 | h1
        · exact absurd (h1 a ha b hb) hnot
        · exact h1 b hb a ha
      exact lt_irrefl _ (lt_trans (h a ha b hb)
        ((moveBlockTo_rel_XZ hZ_c hX_c hXZ_disj.symm hneZ hneX hb ha).mpr hba))
    · by_contra hnot
      have hba' : moveBlockTo s.2 Z X b < moveBlockTo s.2 Z X a := by
        rcases block_left_or_right
          (moveBlockTo_isContiguous_target hZ_c hX_c hXZ_disj.symm hneZ hneX)
          (moveBlockTo_isContiguous_self hZ_c hX_c hXZ_disj.symm hneZ hneX)
          hXZ_disj with h1 | h1
        · exact absurd (h1 a ha b hb) hnot
        · exact h1 b hb a ha
      exact lt_irrefl _ (lt_trans (h a ha b hb)
        ((moveBlockTo_rel_XZ hZ_c hX_c hXZ_disj.symm hneZ hneX hb ha).mp hba'))
  have hbl_AB : blockLeft (moveBlockTo s.2 X Z) X Z ↔ blockLeft s.2 X Z :=
    ⟨fun h a ha b hb ↦
      (moveBlockTo_rel_XZ hX_c hZ_c hXZ_disj hneX hneZ ha hb).mp (h a ha b hb),
     fun h a ha b hb ↦
      (moveBlockTo_rel_XZ hX_c hZ_c hXZ_disj hneX hneZ ha hb).mpr (h a ha b hb)⟩
  have h1 := hrearr_exp _ hmid_AB_min hmid_AB_c
    (moveBlockTo_orientedAlong_iff hG_line hs_min hX_mem hZ_mem hXZ_ne hX_mem hLX)
    (moveBlockTo_orientedAlong_iff hG_line hs_min hX_mem hZ_mem hXZ_ne hZ_mem hLZ)
    hbl_AB
  have h2 := hrearr_exp _ hmid_BA_min hmid_BA_c
    (moveBlockTo_orientedAlong_iff hG_line hs_min hZ_mem hX_mem hXZ_ne.symm hX_mem hLX)
    (moveBlockTo_orientedAlong_iff hG_line hs_min hZ_mem hX_mem hXZ_ne.symm hZ_mem hLZ)
    hbl_BA
  have hmove_eq :
      (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 X Z) : ℝ≥0∞) +
      (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 Z X) : ℝ≥0∞) =
      ENNReal.ofReal (∑ Y ∈ S,
        if blockBetween s.2 X Y Z then
          ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
        else 0) := by
    rw [kendallDist_moveBlockTo hcontig_G hX_mem hZ_mem hXZ_ne,
      kendallDist_moveBlockTo hcontig_G hZ_mem hX_mem hXZ_ne.symm]
    have hS_sym : ((components G).erase Z).erase X = S := Finset.erase_right_comm
    have hbet_sym : ∀ Y, blockBetween s.2 Z Y X ↔ blockBetween s.2 X Y Z := fun Y ↦ by
      simp only [blockBetween_iff, or_comm]
    rw [hS_sym]; simp_rw [hbet_sym]
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ ↦ by split_ifs <;> positivity),
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hbet : blockBetween s.2 X Y Z
    · simp only [hbet, ↓reduceIte]
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]
      rw [mul_right_comm (Z.card : ℝ≥0∞), mul_right_comm (X.card : ℝ≥0∞), ← add_mul]
      congr 1; push_cast; ring
    · simp [hbet]
  have hsum_coin :
      (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) +
      (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, add_comm, ← Nat.cast_add]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) (ENNReal.natCast_ne_top _)
  have hrearr_nn : 0 ≤ rearrCostAt G r s.2 := by
    unfold rearrCostAt; split_ifs <;> positivity
  calc (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (∑' π', (randLineRearrStep G (moveBlockTo s.2 X Z) r) π' *
            (kendallDist s.2 π' : ℝ≥0∞)) +
        (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (∑' π', (randLineRearrStep G (moveBlockTo s.2 Z X) r) π' *
            (kendallDist s.2 π' : ℝ≥0∞))
      ≤ (Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          ((kendallDist s.2 (moveBlockTo s.2 X Z) : ℝ≥0∞) +
            ENNReal.ofReal (rearrCostAt G r s.2)) +
        (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          ((kendallDist s.2 (moveBlockTo s.2 Z X) : ℝ≥0∞) +
            ENNReal.ofReal (rearrCostAt G r s.2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le) (mul_le_mul_of_nonneg_left h2 zero_le)
    _ = ((Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 X Z) : ℝ≥0∞) +
         (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) *
          (kendallDist s.2 (moveBlockTo s.2 Z X) : ℝ≥0∞)) +
        ((Z.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞) +
         (X.card : ℝ≥0∞) / ((X.card + Z.card : ℕ) : ℝ≥0∞)) *
          ENNReal.ofReal (rearrCostAt G r s.2) := by ring
    _ = ENNReal.ofReal ((∑ Y ∈ S,
          if blockBetween s.2 X Y Z then
            ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
          else 0) + rearrCostAt G r s.2) := by
        rw [hmove_eq, hsum_coin, one_mul,
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun Y _ ↦ by split_ifs <;> positivity)
            hrearr_nn]

/-- One-step expected cost of `randLineStrategy n` on request `r` after `pre` is bounded by the
change in `∑ p ∈ L₀ \ L_{π*}, linePotential G p`. -/
private theorem randLine_step_cost_le_potential {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (pre : List (Fin n × Fin n)) (r : Fin n × Fin n)
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : IsMinLA (lineMergeStep (lineGraphAfter s₀.1 pre) r) πStar) :
    let G := lineGraphAfter s₀.1 pre
    let G' := lineMergeStep G r
    let μ := (randLineStrategy n).runMemDist (PMF.pure s₀) pre
    (∑' s, μ s * (randLineStrategy n).stepExpectedCost s r) ≤
      ENNReal.ofReal
        (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar, (linePotential G' p - linePotential G p)) := by
  classical
  dsimp only
  set G := lineGraphAfter s₀.1 pre
  set G' := lineMergeStep G r
  set μ := (randLineStrategy n).runMemDist (PMF.pure s₀) pre
  set ν := randLinePermDist s₀ pre
  set I := leftOfSet s₀.2 \ leftOfSet πStar
  have hG_line : IsLineGraph G := isLineGraph_lineGraphAfter (hs₀ ▸ isLineGraph_bot) pre
  by_cases hval : IsValidLineMerge G r
  · set X := compFinset G r.1
    set Z := compFinset G r.2
    set S := ((components G).erase X).erase Z
    have hX_mem : X ∈ components G := compFinset_mem_components G r.1
    have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
    have hXZ_ne : X ≠ Z := fun heq ↦ (isValidLineMerge_iff.mp hval).1 (compFinset_eq_iff.mp heq)
    have hXZ_disj : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
    have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
    have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
    have hcard_u : (X ∪ Z).card = X.card + Z.card := Finset.card_union_of_disjoint hXZ_disj
    -- Step 1: Bound `stepExpectedCost s r` by `movingCost + rearrCostAt`.
    have hstep_le : ∀ s ∈ μ.support,
        (randLineStrategy n).stepExpectedCost s r ≤
          ENNReal.ofReal ((∑ Y ∈ S,
            if blockBetween s.2 X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) + rearrCostAt G r s.2) := fun s hs ↦ by
      obtain ⟨hsG, _, hs_min⟩ := randLine_runMemDist_support hs₀ pre s hs
      change s.1 = G at hsG
      exact randLine_stepExpectedCost_le hG_line hval hsG (hsG ▸ hs_min)
    -- Step 2: Average over `s ~ μ` to get `ENNReal.ofReal (movingExp + rearrExpectedCost)`:
    have htsum_le : (∑' s, μ s * (randLineStrategy n).stepExpectedCost s r) ≤
        ENNReal.ofReal ((∑ Y ∈ S,
          ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
            permProb ν (fun π ↦ blockBetween π X Y Z)) + rearrExpectedCost s₀ pre r) := by
      have h1 : (∑' s, μ s * (randLineStrategy n).stepExpectedCost s r) ≤
          ∑' s, μ s * ENNReal.ofReal ((∑ Y ∈ S,
            if blockBetween s.2 X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) + rearrCostAt G r s.2) := by
        refine tsum_le_tsum fun s ↦ ?_
        by_cases hs : s ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hstep_le s hs) zero_le
        · simp [(PMF.apply_eq_zero_iff μ s).mpr hs]
      refine h1.trans_eq ?_
      rw [show μ = (randLineStrategy n).runMemDist (PMF.pure s₀) pre from rfl,
        tsum_randLine_runMemDist_mul s₀ pre (fun π ↦ ENNReal.ofReal ((∑ Y ∈ S,
          if blockBetween π X Y Z then
            ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
          else 0) + rearrCostAt G r π)),
        show randLinePermDist s₀ pre = ν from rfl, tsum_fintype]
      have htoReal : ∀ π : Equiv.Perm (Fin n),
          ν π * ENNReal.ofReal ((∑ Y ∈ S,
            if blockBetween π X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) + rearrCostAt G r π) =
          ENNReal.ofReal ((ν π).toReal * ((∑ Y ∈ S,
            if blockBetween π X Y Z then
              ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ)
            else 0) + rearrCostAt G r π)) := fun π ↦ by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top ν π)]
      simp_rw [htoReal]
      have hrearr_nn : ∀ π, 0 ≤ rearrCostAt G r π := fun π ↦ by
        unfold rearrCostAt; split_ifs <;> positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (add_nonneg (Finset.sum_nonneg fun Y _ ↦ by split_ifs <;> positivity) (hrearr_nn π)))]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [permProb_eq_sum_indicator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      split_ifs <;> ring
    refine htsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    -- Step 3: Apply `expected_number_of_swaps_line` + `merge_inequality`, rewrite as `∑ p ∈ I`.
    have hswaps : (∑ Y ∈ S,
        ((2 * X.card * Z.card * Y.card : ℕ) : ℝ) / ((X.card + Z.card : ℕ) : ℝ) *
          permProb ν (fun π ↦ blockBetween π X Y Z)) ≤
        ∑ Y ∈ S,
          ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet Z Y ∩ I).card : ℝ) +
           (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet X Y ∩ I).card : ℝ)) :=
      Finset.sum_le_sum fun Y hY ↦ expected_number_of_swaps_line hs₀ pre hval hY hπStar
    have hmrg := merge_inequality hs₀ pre hval hπStar
    have hrearr_ub : rearrExpectedCost s₀ pre r ≤
        (2 * (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet X X).card : ℝ) +
        (2 * (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet X Z).card : ℝ) +
        (2 * (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet Z Z).card : ℝ) := by
      linarith
    have hcard_as_sum : ∀ (A : Finset (Fin n)),
        (∑ Y ∈ S, ((pairSet A Y ∩ I).card : ℝ)) =
          ∑ p ∈ I, ∑ Y ∈ S, if p ∈ pairSet A Y then (1 : ℝ) else 0 := by
      intro A
      have h1 : ∀ Y ∈ S, ((pairSet A Y ∩ I).card : ℝ) =
          ∑ p ∈ I, if p ∈ pairSet A Y then (1 : ℝ) else 0 := fun Y _ ↦ by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hpair_card : ∀ (A B : Finset (Fin n)),
        ((I ∩ pairSet A B).card : ℝ) = ∑ p ∈ I, if p ∈ pairSet A B then (1 : ℝ) else 0 := by
      intro A B
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
    have hrewrite :
        (∑ Y ∈ S,
            ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet Z Y ∩ I).card : ℝ) +
             (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) * ((pairSet X Y ∩ I).card : ℝ))) +
        ((2 * (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet X X).card : ℝ) +
         (2 * (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet X Z).card : ℝ) +
         (2 * (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * ((I ∩ pairSet Z Z).card : ℝ)) =
        ∑ p ∈ I,
          ((2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              (∑ Y ∈ S, if p ∈ pairSet Z Y then (1 : ℝ) else 0) +
           (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
              (∑ Y ∈ S, if p ∈ pairSet X Y then (1 : ℝ) else 0) +
           (2 * (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * (if p ∈ pairSet X X then (1 : ℝ) else 0) +
           (2 * (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * (if p ∈ pairSet X Z then (1 : ℝ) else 0) +
           (2 * (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
              (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
                (if p ∈ pairSet Z Z then (1 : ℝ) else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcard_as_sum Z, hcard_as_sum X, hpair_card X X, hpair_card X Z, hpair_card Z Z]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    refine (add_le_add hswaps hrearr_ub).trans (hrewrite ▸ Finset.sum_le_sum fun p hp ↦ ?_)
    -- Step 4: Pointwise potential bound for `p = (u, v) ∈ I` (`u ≠ v`!).
    rcases p with ⟨u, v⟩
    have huv_ne : u ≠ v := by
      have hlt := (mem_leftOfSet_sdiff.mp hp).1
      intro heq; subst heq; exact lt_irrefl _ hlt
    have hstep_X : 2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) ≤
        2 * ((harmonic (X ∪ Z).card : ℝ) - (harmonic X.card : ℝ)) := by
      rw [hcard_u, mul_div_assoc]
      have hsub := sub_div_le_harmonic_sub_real (Nat.le_add_right X.card Z.card)
      have hdiff : X.card + Z.card - X.card = Z.card := by omega
      rw [hdiff] at hsub; linarith
    have hstep_Z : 2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) ≤
        2 * ((harmonic (X ∪ Z).card : ℝ) - (harmonic Z.card : ℝ)) := by
      rw [hcard_u, mul_div_assoc]
      have hsub := sub_div_le_harmonic_sub_real (Nat.le_add_left Z.card X.card)
      have hdiff : X.card + Z.card - Z.card = X.card := by omega
      rw [hdiff] at hsub; linarith
    have hcomp_delta : ∀ w : Fin n,
        (0 : ℝ) ≤ (harmonic (compFinset G' w).card : ℝ) - (harmonic (compFinset G w).card : ℝ) ∧
        (w ∈ X → (compFinset G' w).card = (X ∪ Z).card ∧ (compFinset G w).card = X.card) ∧
        (w ∈ Z → (compFinset G' w).card = (X ∪ Z).card ∧ (compFinset G w).card = Z.card) := by
      intro w
      have hsub : compFinset G w ⊆ compFinset G' w := fun z hz ↦
        mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_lineMergeStep G r))
      have hmono := harmonic_mono_real' (Finset.card_le_card hsub)
      refine ⟨by linarith, fun hwX ↦ ?_, fun hwZ ↦ ?_⟩
      · have hr1 : G.Reachable r.1 w := mem_compFinset.mp hwX
        exact ⟨congr_arg Finset.card (compFinset_lineMergeStep_of_mem hval (Or.inl hr1)),
          congr_arg Finset.card (compFinset_eq_iff.mpr hr1.symm)⟩
      · have hr2 : G.Reachable r.2 w := mem_compFinset.mp hwZ
        exact ⟨congr_arg Finset.card (compFinset_lineMergeStep_of_mem hval (Or.inr hr2)),
          congr_arg Finset.card (compFinset_eq_iff.mpr hr2.symm)⟩
    have hcount_le : ∀ (A : Finset (Fin n)), (A = X ∨ A = Z) →
        (∑ Y ∈ S, if (u, v) ∈ pairSet A Y then (1 : ℝ) else 0) ≤
          if (u ∈ A ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ A ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0 := by
      intro A hA
      have hdisj_A : ∀ Y ∈ S, Disjoint A Y := fun Y hY ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hY
        rcases hA with rfl | rfl
        · exact disjoint_of_mem_components hX_mem hY.2.2 hY.2.1.symm
        · exact disjoint_of_mem_components hZ_mem hY.2.2 hY.1.symm
      have hmem_pair : ∀ Y ∈ S, (u, v) ∈ pairSet A Y →
          (u ∈ A ∧ v ∈ Y ∧ v ∉ X ∧ v ∉ Z ∧ Y = compFinset G v) ∨
          (v ∈ A ∧ u ∈ Y ∧ u ∉ X ∧ u ∉ Z ∧ Y = compFinset G u) := by
        intro Y hY hmem
        rw [Finset.mem_erase, Finset.mem_erase] at hY
        have hYX := disjoint_of_mem_components hY.2.2 hX_mem hY.2.1
        have hYZ := disjoint_of_mem_components hY.2.2 hZ_mem hY.1
        obtain ⟨z, rfl⟩ := mem_components_iff.mp hY.2.2
        rw [mem_pairSet] at hmem
        rcases hmem with ⟨huA, hvY⟩ | ⟨huY, hvA⟩
        · exact Or.inl ⟨huA, hvY, Finset.disjoint_left.mp hYX hvY,
            Finset.disjoint_left.mp hYZ hvY, compFinset_eq_iff.mpr (mem_compFinset.mp hvY)⟩
        · exact Or.inr ⟨hvA, huY, Finset.disjoint_left.mp hYX huY,
            Finset.disjoint_left.mp hYZ huY, compFinset_eq_iff.mpr (mem_compFinset.mp huY)⟩
      split_ifs with hcond
      · rcases hcond with ⟨huA, hvX, hvZ⟩ | ⟨hvA, huX, huZ⟩
        · refine (Finset.sum_le_sum
              (g := fun Y ↦ if Y = compFinset G v then (1 : ℝ) else 0) fun Y hY ↦ ?_).trans
            (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            rcases hmem_pair Y hY h1 with ⟨_, _, _, _, heq⟩ | ⟨_, huY, _, _, _⟩
            · exact h2 heq
            · exact Finset.disjoint_left.mp (hdisj_A Y hY) huA huY
          · norm_num
          · exact le_rfl
        · refine (Finset.sum_le_sum
              (g := fun Y ↦ if Y = compFinset G u then (1 : ℝ) else 0) fun Y hY ↦ ?_).trans
            (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            rcases hmem_pair Y hY h1 with ⟨_, hvY, _, _, _⟩ | ⟨_, _, _, _, heq⟩
            · exact Finset.disjoint_left.mp (hdisj_A Y hY) hvA hvY
            · exact h2 heq
          · norm_num
          · exact le_rfl
      · have hzero : ∀ Y ∈ S, (u, v) ∉ pairSet A Y := fun Y hY hmem ↦ by
          rcases hmem_pair Y hY hmem with ⟨huA, _, hvX, hvZ, _⟩ | ⟨hvA, _, huX, huZ, _⟩
          · exact hcond (Or.inl ⟨huA, hvX, hvZ⟩)
          · exact hcond (Or.inr ⟨hvA, huX, huZ⟩)
        rw [Finset.sum_eq_zero fun Y hY ↦ by simp [hzero Y hY]]
    have hcZ := hcount_le Z (Or.inr rfl)
    have hcX := hcount_le X (Or.inl rfl)
    have hd_u := hcomp_delta u
    have hd_v := hcomp_delta v
    have hΔΦ : linePotential G' (u, v) - linePotential G (u, v) =
        2 * ((harmonic (compFinset G' u).card : ℝ) - (harmonic (compFinset G u).card : ℝ)) +
        2 * ((harmonic (compFinset G' v).card : ℝ) - (harmonic (compFinset G v).card : ℝ)) := by
      unfold linePotential; ring
    rw [hΔΦ]
    have hcoeffX_nn : 0 ≤ 2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by positivity
    have hcoeffZ_nn : 0 ≤ 2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ) := by positivity
    have hle_step :
        (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (∑ Y ∈ S, if (u, v) ∈ pairSet Z Y then (1 : ℝ) else 0) +
        (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (∑ Y ∈ S, if (u, v) ∈ pairSet X Y then (1 : ℝ) else 0) +
        (2 * (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
              (if (u, v) ∈ pairSet X X then (1 : ℝ) else 0) +
        (2 * (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
              (if (u, v) ∈ pairSet X Z then (1 : ℝ) else 0) +
        (2 * (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
              (if (u, v) ∈ pairSet Z Z then (1 : ℝ) else 0) ≤
        (2 * (X.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (if (u ∈ Z ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ Z ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0) +
        (2 * (Z.card : ℝ) / ((X.card + Z.card : ℕ) : ℝ)) *
            (if (u ∈ X ∧ v ∉ X ∧ v ∉ Z) ∨ (v ∈ X ∧ u ∉ X ∧ u ∉ Z) then (1 : ℝ) else 0) +
        (2 * (((X.card * Z.card + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) * (if (u ∈ X ∧ v ∈ X) then (1 : ℝ) else 0) +
        (2 * (((X.card.choose 2 + Z.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
            (if (u ∈ X ∧ v ∈ Z) ∨ (u ∈ Z ∧ v ∈ X) then (1 : ℝ) else 0) +
        (2 * (((X.card * Z.card + X.card.choose 2 : ℕ) : ℝ) /
            (((X.card + Z.card).choose 2 : ℕ) : ℝ))) *
              (if (u ∈ Z ∧ v ∈ Z) then (1 : ℝ) else 0) := by
      have h1 := mul_le_mul_of_nonneg_left hcZ hcoeffX_nn
      have h2 := mul_le_mul_of_nonneg_left hcX hcoeffZ_nn
      simp only [mem_pairSet, or_self] at h1 h2 ⊢
      linarith
    refine hle_step.trans ?_
    by_cases huX : u ∈ X <;> by_cases huZ : u ∈ Z <;>
      by_cases hvX : v ∈ X <;> by_cases hvZ : v ∈ Z
    all_goals try exact absurd huZ (Finset.disjoint_left.mp hXZ_disj huX)
    all_goals try exact absurd hvZ (Finset.disjoint_left.mp hXZ_disj hvX)
    all_goals simp only [huX, huZ, hvX, hvZ, not_false_eq_true, not_true_eq_false, and_true,
      and_false, or_self, or_true, or_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · -- `u ∈ X, v ∈ X`: `2 ≤ X.card`, use `rearranging_merge_coeff_le`!
      have hX2 : 2 ≤ X.card := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ X := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
      have hZ1 : 1 ≤ Z.card := Finset.card_pos.mpr hneZ
      obtain ⟨h1, h2⟩ := hd_u.2.1 huX
      obtain ⟨h3, h4⟩ := hd_v.2.1 hvX
      rw [h1, h2, h3, h4, hcard_u]
      linarith [rearranging_merge_coeff_le hX2 hZ1]
    · -- `u ∈ X, v ∈ Z`: use `pair_total_coeff_le` with `n := X.card + Z.card`!
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hneX
      have hZ1 : 1 ≤ Z.card := Finset.card_pos.mpr hneZ
      obtain ⟨h1, h2⟩ := hd_u.2.1 huX
      obtain ⟨h3, h4⟩ := hd_v.2.2 hvZ
      rw [h1, h2, h3, h4, hcard_u]
      linarith [pair_total_coeff_le hX1 hZ1 (le_refl (X.card + Z.card))]
    · -- `u ∈ X, v ∉ X ∪ Z`:
      obtain ⟨h1, h2⟩ := hd_u.2.1 huX; rw [h1, h2]; linarith [hstep_X, hd_v.1]
    · -- `u ∈ Z, v ∈ X`: use `pair_total_coeff_le`!
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hneX
      have hZ1 : 1 ≤ Z.card := Finset.card_pos.mpr hneZ
      obtain ⟨h1, h2⟩ := hd_u.2.2 huZ
      obtain ⟨h3, h4⟩ := hd_v.2.1 hvX
      rw [h1, h2, h3, h4, hcard_u]
      linarith [pair_total_coeff_le hX1 hZ1 (le_refl (X.card + Z.card))]
    · -- `u ∈ Z, v ∈ Z`: `2 ≤ Z.card`, use `rearranging_merge_coeff_le`!
      have hZ2 : 2 ≤ Z.card := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ Z := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hneX
      obtain ⟨h1, h2⟩ := hd_u.2.2 huZ
      obtain ⟨h3, h4⟩ := hd_v.2.2 hvZ
      rw [h1, h2, h3, h4, hcard_u, Nat.add_comm X.card Z.card, Nat.mul_comm X.card Z.card]
      linarith [rearranging_merge_coeff_le hZ2 hX1]
    · -- `u ∈ Z, v ∉ X ∪ Z`:
      obtain ⟨h1, h2⟩ := hd_u.2.2 huZ; rw [h1, h2]; linarith [hstep_Z, hd_v.1]
    · -- `u ∉ X ∪ Z, v ∈ X`:
      obtain ⟨h1, h2⟩ := hd_v.2.1 hvX; rw [h1, h2]; linarith [hstep_X, hd_u.1]
    · -- `u ∉ X ∪ Z, v ∈ Z`:
      obtain ⟨h1, h2⟩ := hd_v.2.2 hvZ; rw [h1, h2]; linarith [hstep_Z, hd_u.1]
    · -- `u ∉ X ∪ Z, v ∉ X ∪ Z`:
      linarith [hd_u.1, hd_v.1]
  · -- Non-valid line request: step cost is `0` and `G' = G`.
    have hG'_eq : G' = G := lineMergeStep_of_not_valid hval
    have hzero : (∑' s, μ s * (randLineStrategy n).stepExpectedCost s r) = 0 := by
      refine tsum_eq_zero_iff.mpr fun s ↦ ?_
      by_cases hs : s ∈ μ.support
      · have hsG : s.1 = G := (randLine_runMemDist_support hs₀ pre s hs).1
        have hstep_s : (randLineStrategy n).step s r = PMF.pure s := by
          change PMF.map (fun π' ↦ (lineMergeStep s.1 r, π')) (randLinePermStep s.1 s.2 r) = _
          rw [hsG, randLinePermStep_of_not_valid hval, PMF.map, PMF.pure_bind]
          change PMF.pure (G', s.2) = PMF.pure s
          rw [hG'_eq, ← hsG]
        rw [BehavioralStrategy.stepExpectedCost, hstep_s, tsum_eq_single s (fun s' hs' ↦ by
          rw [PMF.pure_apply_of_ne _ _ hs', zero_mul])]
        rw [PMF.pure_apply_self, one_mul]
        change μ s * (kendallDist s.2 s.2 : ℝ≥0∞) = 0
        rw [kendallDist_self, Nat.cast_zero, mul_zero]
      · rw [(PMF.apply_eq_zero_iff μ s).mpr hs, zero_mul]
    rw [hzero, hG'_eq]; simp

/-- **Sharp form of Theorem `th:ub_rearranging_costs`**: for any request sequence `reqs` and any
permutation `πStar` that is a MinLA of every intermediate line graph along `reqs`,
`E[M + R] ≤ 4 (H_n - 1) |L_{π₀} \ L_{π*}|`. -/
theorem ub_rearranging_costs_sharp {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : ∀ pre suf, pre ++ suf = reqs →
      IsMinLA (lineGraphAfter s₀.1 pre) πStar) :
    (randLineStrategy n).expectedCost s₀ reqs ≤
      ENNReal.ofReal (4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ)) := by
  have hmain : ∀ (pre : List (Fin n × Fin n)),
      (∀ p s, p ++ s = pre → IsMinLA (lineGraphAfter s₀.1 p) πStar) →
      (randLineStrategy n).expectedCost s₀ pre ≤
        ENNReal.ofReal
          (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
            linePotential (lineGraphAfter s₀.1 pre) p) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _
      rw [BehavioralStrategy.expectedCost_nil, lineGraphAfter_nil]
      have hs₀_bot : s₀.1 = ⊥ := hs₀
      rw [hs₀_bot]; simp [linePotential_bot]
    | append_singleton rs r ih =>
      intro hall
      have hall_rs : ∀ p s, p ++ s = rs → IsMinLA (lineGraphAfter s₀.1 p) πStar := fun p s hps ↦
        hall p (s ++ [r]) (by rw [← List.append_assoc, hps])
      have hih := ih hall_rs
      have hmin_r : IsMinLA (lineMergeStep (lineGraphAfter s₀.1 rs) r) πStar := by
        have h := hall (rs ++ [r]) [] (List.append_nil _)
        rwa [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil] at h
      have hstep := randLine_step_cost_le_potential hs₀ rs r hmin_r
      rw [BehavioralStrategy.expectedCost, ← BehavioralStrategy.expectedCostDist_pure,
        BehavioralStrategy.expectedCostDist_append, BehavioralStrategy.expectedCostDist_cons,
        BehavioralStrategy.expectedCostDist_nil, add_zero]
      change (randLineStrategy n).expectedCostDist (PMF.pure s₀) rs +
        (∑' s, ((randLineStrategy n).runMemDist (PMF.pure s₀) rs) s *
          (randLineStrategy n).stepExpectedCost s r) ≤ _
      rw [BehavioralStrategy.expectedCostDist_pure]
      change (randLineStrategy n).expectedCost s₀ rs + _ ≤ _
      have hnn1 : 0 ≤ ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
          linePotential (lineGraphAfter s₀.1 rs) p := by
        refine Finset.sum_nonneg fun p _ ↦ ?_
        have h1 : (1 : ℝ) ≤ (harmonic (compFinset (lineGraphAfter s₀.1 rs) p.1).card : ℝ) := by
          have := harmonic_mono_real'
            (Finset.card_pos.mpr ⟨p.1, self_mem_compFinset (lineGraphAfter s₀.1 rs) p.1⟩)
          rw [harmonic_succ, harmonic_zero] at this; norm_num at this; exact this
        have h2 : (1 : ℝ) ≤ (harmonic (compFinset (lineGraphAfter s₀.1 rs) p.2).card : ℝ) := by
          have := harmonic_mono_real'
            (Finset.card_pos.mpr ⟨p.2, self_mem_compFinset (lineGraphAfter s₀.1 rs) p.2⟩)
          rw [harmonic_succ, harmonic_zero] at this; norm_num at this; exact this
        unfold linePotential; linarith
      have hnn2 : 0 ≤ ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
          (linePotential (lineMergeStep (lineGraphAfter s₀.1 rs) r) p -
            linePotential (lineGraphAfter s₀.1 rs) p) := by
        refine Finset.sum_nonneg fun p _ ↦ ?_
        have h1 : (harmonic (compFinset (lineGraphAfter s₀.1 rs) p.1).card : ℝ) ≤
            (harmonic (compFinset (lineMergeStep (lineGraphAfter s₀.1 rs) r) p.1).card : ℝ) :=
          harmonic_mono_real' (Finset.card_le_card fun z hz ↦
            mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_lineMergeStep _ r)))
        have h2 : (harmonic (compFinset (lineGraphAfter s₀.1 rs) p.2).card : ℝ) ≤
            (harmonic (compFinset (lineMergeStep (lineGraphAfter s₀.1 rs) r) p.2).card : ℝ) :=
          harmonic_mono_real' (Finset.card_le_card fun z hz ↦
            mem_compFinset.mpr ((mem_compFinset.mp hz).mono (le_lineMergeStep _ r)))
        unfold linePotential; linarith
      calc (randLineStrategy n).expectedCost s₀ rs +
              (∑' s, ((randLineStrategy n).runMemDist (PMF.pure s₀) rs) s *
                (randLineStrategy n).stepExpectedCost s r)
          ≤ ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              linePotential (lineGraphAfter s₀.1 rs) p) +
            ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              (linePotential (lineMergeStep (lineGraphAfter s₀.1 rs) r) p -
                linePotential (lineGraphAfter s₀.1 rs) p)) := add_le_add hih hstep
        _ = ENNReal.ofReal (∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar,
              linePotential (lineGraphAfter s₀.1 (rs ++ [r])) p) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2, ← Finset.sum_add_distrib,
              lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil]
            congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
  refine (hmain reqs hπStar).trans (ENNReal.ofReal_le_ofReal ?_)
  calc ∑ p ∈ leftOfSet s₀.2 \ leftOfSet πStar, linePotential (lineGraphAfter s₀.1 reqs) p
      ≤ ∑ _p ∈ leftOfSet s₀.2 \ leftOfSet πStar, 4 * ((harmonic n : ℝ) - 1) :=
        Finset.sum_le_sum fun p _ ↦ linePotential_le _ p
    _ = 4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← kendallDist_eq_card_sdiff, mul_comm]

/-- **Theorem `th:ub_rearranging_costs` (`main.tex:953-960`)**: for any request sequence `reqs` and
any permutation `πStar` that is a MinLA of every intermediate line graph along `reqs`,
`E[M + R] ≤ 8 H_n |L_{π₀} \ L_{π*}|`. -/
theorem ub_rearranging_costs {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {πStar : Equiv.Perm (Fin n)}
    (hπStar : ∀ pre suf, pre ++ suf = reqs →
      IsMinLA (lineGraphAfter s₀.1 pre) πStar) :
    (randLineStrategy n).expectedCost s₀ reqs ≤
      ENNReal.ofReal (8 * (harmonic n : ℝ) * (kendallDist s₀.2 πStar : ℝ)) := by
  refine (ub_rearranging_costs_sharp hs₀ reqs hπStar).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk : (0 : ℝ) ≤ (kendallDist s₀.2 πStar : ℝ) := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    have := harmonic_mono_real' (Nat.zero_le n); simpa using this
  nlinarith

private theorem isMinLA_lineGraphAfter_of_schedule {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) {reqs : List (Fin n × Fin n)}
    {offStates : List (lineProblem n).State}
    (hv : (lineProblem n).ValidSchedule s₀ reqs offStates)
    {πStar : Equiv.Perm (Fin n)} (hπStar : ∀ s ∈ offStates, IsMinLA s.1 πStar) :
    ∀ pre suf, pre ++ suf = reqs → IsMinLA (lineGraphAfter s₀.1 pre) πStar := by
  have haux : ∀ (s : (lineProblem n).State) (rs : List (Fin n × Fin n))
      (st : List (lineProblem n).State),
      (lineProblem n).ValidSchedule s rs st →
      IsMinLA s.1 πStar → (∀ t ∈ st, IsMinLA t.1 πStar) →
      ∀ pre suf, pre ++ suf = rs → IsMinLA (lineGraphAfter s.1 pre) πStar := by
    intro s rs st hv'
    induction hv' using Problem.ValidSchedule.induction (P := lineProblem n) with
    | nil s =>
      intro hms _ pre suf hps
      have hpre : pre = [] := by cases pre <;> simp at hps ⊢
      subst hpre; rw [lineGraphAfter_nil]; exact hms
    | cons s r rs s' ss hstep _ ih =>
      intro hms hst pre suf hps
      cases pre with
      | nil => rw [lineGraphAfter_nil]; exact hms
      | cons r' pre' =>
        simp only [List.cons_append, List.cons.injEq] at hps
        obtain ⟨rfl, htail⟩ := hps
        rw [lineGraphAfter_cons, ← hstep.2.1]
        exact ih (hst s' (List.mem_cons_self ..))
          (fun t ht ↦ hst t (List.mem_cons_of_mem _ ht)) pre' suf htail
  have hs₀_bot : s₀.1 = ⊥ := hs₀
  exact haux s₀ reqs offStates hv (hs₀_bot ▸ isMinLA_bot πStar) hπStar

/-- Sharp competitive ratio for Algorithm 2 on lines: `randLineStrategy n` is `4 ln n`-competitive
for all `n ≥ 1`. -/
theorem final_comp_ratio_lines_sharp {n : ℕ} (hn : 1 ≤ n) :
    (randLineStrategy n).IsCompetitive (ENNReal.ofReal (4 * Real.log (n : ℝ))) 0 := by
  intro s₀ hs₀ reqs offStates hv
  set πStar := ((lineProblem n).finalState s₀ offStates).2
  obtain ⟨hπStar_all, hπStar_cost⟩ := exists_static_opt_line hs₀ hv
  have hpref := isMinLA_lineGraphAfter_of_schedule hs₀ hv hπStar_all
  have hub := ub_rearranging_costs_sharp hs₀ reqs hpref
  have hlog_nn : 0 ≤ 4 * Real.log (n : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have hharm_log : 4 * ((harmonic n : ℝ) - 1) ≤ 4 * Real.log (n : ℝ) := by
    linarith [harmonic_sub_one_le_log n]
  have hcost_r : (kendallDist s₀.2 πStar : ℝ) ≤
      ((lineProblem n).scheduleCost s₀ reqs offStates : ℝ) := by exact_mod_cast hπStar_cost
  rw [add_zero]
  refine hub.trans ?_
  calc ENNReal.ofReal (4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ))
      ≤ ENNReal.ofReal ((4 * Real.log (n : ℝ)) *
          ((lineProblem n).scheduleCost s₀ reqs offStates : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        calc 4 * ((harmonic n : ℝ) - 1) * (kendallDist s₀.2 πStar : ℝ)
            ≤ 4 * Real.log (n : ℝ) * (kendallDist s₀.2 πStar : ℝ) :=
              mul_le_mul_of_nonneg_right hharm_log (Nat.cast_nonneg _)
          _ ≤ 4 * Real.log (n : ℝ) * ((lineProblem n).scheduleCost s₀ reqs offStates : ℝ) :=
              mul_le_mul_of_nonneg_left hcost_r hlog_nn
    _ = ENNReal.ofReal (4 * Real.log (n : ℝ)) *
          ((lineProblem n).scheduleCost s₀ reqs offStates : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul hlog_nn, ENNReal.ofReal_natCast]

/-- **Theorem `thm:final_comp_ratio_lines` (`main.tex:735-738`)**: for every `n ≥ 1`, Algorithm 2
(`randLineStrategy n`) is `8 ln n`-competitive (with additive constant `0`) against an oblivious
adversary for online learning of MinLA of lines. -/
theorem final_comp_ratio_lines {n : ℕ} (hn : 1 ≤ n) :
    (randLineStrategy n).IsCompetitive (ENNReal.ofReal (8 * Real.log (n : ℝ))) 0 := by
  intro s₀ hs₀ reqs offStates hv
  have hsharp := final_comp_ratio_lines_sharp hn s₀ hs₀ reqs offStates hv
  have hle : ENNReal.ofReal (4 * Real.log (n : ℝ)) ≤ ENNReal.ofReal (8 * Real.log (n : ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  exact hsharp.trans (add_le_add (mul_le_mul_of_nonneg_right hle zero_le) le_rfl)

end Papers.arxiv_2405_15963
