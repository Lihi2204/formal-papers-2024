module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2405_01424.Derivatives
public import Papers.arxiv_2405_01424.Existence
public import Papers.arxiv_2405_01424.Reformulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Strict Monotonicity, Well-Posedness, Variational Structure, and Equilibrium Uniqueness

Positive definiteness of the tridiagonal Jacobian quadratic form on `𝔾`, strict monotonicity of
the bubble mass map `F` on `𝔾`, uniqueness and full well-posedness of `F(C) = a` for positive
weights `a`, strict convexity and variational characterization of the potential `Φ`, existence and
uniqueness of Nash equilibrium couplings and densities, and Newton initialization with the concrete
four-atom benchmark instance for the static first-order mean field game of P. Jameson Graber and
Brady Zimmerman (*A Model Problem for First Order Mean Field Games with Discrete Initial Data*,
`arXiv:2405.01424v2`, Involve 19 (2026), 121–143), proved under standard Lean axioms.

1. **Jacobian quadratic form identity and positive definiteness**:
   `inner_bubbleMassFDeriv_self_eq`, `sum_bubbleLength_sq_le_inner_bubbleMassFDeriv_self`, and
   `inner_bubbleMassFDeriv_self_pos`.
2. **Strict monotonicity of `F` on `𝔾`**:
   `isStrictlyMonotoneOperatorOn_bubbleMassMap`, `isMonotoneOperatorOn_bubbleMassMap`, and
   `inner_bubbleMassMap_sub_pos`.
3. **Uniqueness and well-posedness of `F(C) = a`**:
   `eq_of_mem_bubbleDomain_of_bubbleMassMap_eq`, `bubbleMassMap_eq_unique`,
   `existsUnique_mem_bubbleDomain_bubbleMassMap_eq`, and `existsUnique_bubbleMassMap_eq`.
4. **Strict convexity of `Φ` and variational characterization on `𝔾`**:
   `bubblePotential_add_inner_lt`, `strictConvexOn_bubblePotential`,
   `isMinOn_bubblePotential_sub_inner_iff`, and `existsUnique_isMinOn_bubblePotential_sub_inner`.
5. **Existence and uniqueness of Nash equilibrium couplings and densities**:
   `existsUnique_isNashEquilibrium`, `existsUnique_isEquilibriumPair`, and
   `existsUnique_prod_isEquilibriumPair`.
6. **Newton initialization and concrete four-atom equilibrium benchmark**:
   `newtonInitialGuess`, `newtonInitialGuess_pos`, `bubbleMass_newtonInitialGuess_le`,
   `example1Positions`, `example1Weights`, `strictMono_example1Positions`,
   `isWeightVec_example1Weights`, `pos_example1Weights`,
   `newtonInitialGuess_example1Weights_mem_bubbleDomain`,
   `existsUnique_bubbleMassMap_eq_example1`, and `existsUnique_isNashEquilibrium_example1`.

## Main declarations

- `Papers.«arxiv-2405.01424».inner_bubbleMassFDeriv_self_eq`,
  `Papers.«arxiv-2405.01424».sum_bubbleLength_sq_le_inner_bubbleMassFDeriv_self`,
  `Papers.«arxiv-2405.01424».inner_bubbleMassFDeriv_self_pos`.
- `Papers.«arxiv-2405.01424».isStrictlyMonotoneOperatorOn_bubbleMassMap`,
  `Papers.«arxiv-2405.01424».isMonotoneOperatorOn_bubbleMassMap`,
  `Papers.«arxiv-2405.01424».inner_bubbleMassMap_sub_pos`.
- `Papers.«arxiv-2405.01424».eq_of_mem_bubbleDomain_of_bubbleMassMap_eq`,
  `Papers.«arxiv-2405.01424».bubbleMassMap_eq_unique`,
  `Papers.«arxiv-2405.01424».existsUnique_mem_bubbleDomain_bubbleMassMap_eq`,
  `Papers.«arxiv-2405.01424».existsUnique_bubbleMassMap_eq`.
- `Papers.«arxiv-2405.01424».bubblePotential_add_inner_lt`,
  `Papers.«arxiv-2405.01424».strictConvexOn_bubblePotential`,
  `Papers.«arxiv-2405.01424».isMinOn_bubblePotential_sub_inner_iff`,
  `Papers.«arxiv-2405.01424».existsUnique_isMinOn_bubblePotential_sub_inner`.
- `Papers.«arxiv-2405.01424».existsUnique_isNashEquilibrium`,
  `Papers.«arxiv-2405.01424».existsUnique_isEquilibriumPair`,
  `Papers.«arxiv-2405.01424».existsUnique_prod_isEquilibriumPair`.
- `Papers.«arxiv-2405.01424».newtonInitialGuess`,
  `Papers.«arxiv-2405.01424».newtonInitialGuess_pos`,
  `Papers.«arxiv-2405.01424».bubbleMass_newtonInitialGuess_le`,
  `Papers.«arxiv-2405.01424».example1Positions`,
  `Papers.«arxiv-2405.01424».example1Weights`,
  `Papers.«arxiv-2405.01424».strictMono_example1Positions`,
  `Papers.«arxiv-2405.01424».isWeightVec_example1Weights`,
  `Papers.«arxiv-2405.01424».pos_example1Weights`,
  `Papers.«arxiv-2405.01424».newtonInitialGuess_example1Weights_mem_bubbleDomain`,
  `Papers.«arxiv-2405.01424».existsUnique_bubbleMassMap_eq_example1`,
  `Papers.«arxiv-2405.01424».existsUnique_isNashEquilibrium_example1`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`):
  - Section 2, Theorem 2.8 (`\label{thm:wellposed}`, lines 295–298):
    `existsUnique_bubbleMassMap_eq`, `existsUnique_isNashEquilibrium`,
    `existsUnique_isEquilibriumPair`.
  - Section 5, Lemma 5.1 (`\label{MONOTONE}`, lines 766–799):
    `inner_bubbleMassFDeriv_self_eq`, `sum_bubbleLength_sq_le_inner_bubbleMassFDeriv_self`,
    `inner_bubbleMassFDeriv_self_pos`, `isStrictlyMonotoneOperatorOn_bubbleMassMap`,
    `inner_bubbleMassMap_sub_pos`.
  - Section 5, Theorem 5.2 (`\label{thm:uniqueness}`, lines 802–807):
    `eq_of_mem_bubbleDomain_of_bubbleMassMap_eq`, `bubbleMassMap_eq_unique`.
  - Section 5, Remark 5.3 (`\label{rem:convexity}`, lines 809–812, 866):
    `bubblePotential_add_inner_lt`, `strictConvexOn_bubblePotential`,
    `isMinOn_bubblePotential_sub_inner_iff`, `existsUnique_isMinOn_bubblePotential_sub_inner`.
  - Section 6, Newton initialization and Example 1 (`\label{fig:example1}`, lines 817–839):
    `newtonInitialGuess`, `newtonInitialGuess_pos`, `bubbleMass_newtonInitialGuess_le`,
    `example1Positions`, `example1Weights`, `existsUnique_bubbleMassMap_eq_example1`,
    `existsUnique_isNashEquilibrium_example1`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2405_01424

variable {n : ℕ}

/-! ### 1. Jacobian quadratic form identity and positive definiteness -/

private def edgeWeight (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (k : Fin (n - 1)) : ℝ :=
  bubbleParabola x C ⟨k.1, by omega⟩ (bubbleRight x C ⟨k.1, by omega⟩) /
    (2 * (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩))

private def edgeIncidence (k : Fin (n - 1)) (j : Fin n) : ℝ :=
  (if j.1 = k.1 + 1 then 1 else 0) - (if j.1 = k.1 then 1 else 0)

private theorem sum_edgeIncidence_mul (k : Fin (n - 1)) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, edgeIncidence k j * v j = v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ := by
  have h1 : ∀ j : Fin n, (if j.1 = k.1 + 1 then (1 : ℝ) else 0) * v j =
      if j = ⟨k.1 + 1, by omega⟩ then v j else 0 := fun j ↦ by
    by_cases hj : j = ⟨k.1 + 1, by omega⟩
    · subst hj; simp
    · have hjv : j.1 ≠ k.1 + 1 := fun h ↦ hj (Fin.ext h)
      simp [hj, hjv]
  have h0 : ∀ j : Fin n, (if j.1 = k.1 then (1 : ℝ) else 0) * v j =
      if j = ⟨k.1, by omega⟩ then v j else 0 := fun j ↦ by
    by_cases hj : j = ⟨k.1, by omega⟩
    · subst hj; simp
    · have hjv : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
      simp [hj, hjv]
  dsimp [edgeIncidence]
  simp_rw [sub_mul, h1, h0]
  rw [Finset.sum_sub_distrib]
  simp

private theorem edgeIncidence_sq (k : Fin (n - 1)) (i : Fin n) :
    edgeIncidence k i * edgeIncidence k i =
      (if k.1 = i.1 then 1 else 0) + (if k.1 + 1 = i.1 then 1 else 0) := by
  dsimp [edgeIncidence]
  split_ifs <;> norm_num <;> omega

private theorem edgeIncidence_mul_of_ne (k : Fin (n - 1)) {j i : Fin n} (hij : i ≠ j) :
    edgeIncidence k j * edgeIncidence k i =
      -(if k.1 = i.1 ∧ k.1 + 1 = j.1 then 1 else 0) -
        (if k.1 = j.1 ∧ k.1 + 1 = i.1 then 1 else 0) := by
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  dsimp [edgeIncidence]
  split_ifs <;> norm_num <;> omega

private theorem bubbleMassPartial_eq_diag_add_sum_edge {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j i : Fin n) :
    bubbleMassPartial x C j i =
      (if i = j then bubbleLength x C j else 0) +
        ∑ k : Fin (n - 1), edgeWeight x C k * (edgeIncidence k j * edgeIncidence k i) := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, bubbleMassPartial_self]
    simp_rw [edgeIncidence_sq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hsumR : (∑ k : Fin (n - 1), if k.1 = i.1 then edgeWeight x C k else 0) =
        if hR : i.1 + 1 < n then
          bubbleParabola x C i (bubbleRight x C i) / (2 * (x ⟨i.1 + 1, hR⟩ - x i))
        else 0 := by
      by_cases hR : i.1 + 1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hR),
          Finset.sum_eq_single ⟨i.1, by omega⟩]
        · dsimp [edgeWeight]
          exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        · intro k _ hk
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hR)]
        exact Finset.sum_eq_zero fun k _ ↦
          ite_eq_right_iff.mpr fun h ↦ by have := k.2; omega
    have hsumL : (∑ k : Fin (n - 1), if k.1 + 1 = i.1 then edgeWeight x C k else 0) =
        if hL : 0 < i.1 then
          bubbleParabola x C i (bubbleLeft x C i) / (2 * (x i - x ⟨i.1 - 1, by omega⟩))
        else 0 := by
      by_cases hL : 0 < i.1
      · rw [dite_eq_left_of_eq_true (eq_true hL),
          Finset.sum_eq_single ⟨i.1 - 1, by have := i.2; omega⟩]
        · have hk1 : (i.1 - 1) + 1 = i.1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
          dsimp [edgeWeight]
          have hsucc : (⟨(i.1 - 1) + 1, by have := i.2; omega⟩ : Fin n) = i := Fin.ext hk1
          have hmatch := bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight hx hC
            (j := ⟨i.1 - 1, by have := i.2; omega⟩) (by dsimp; have := i.2; omega)
          rw [hsucc] at hmatch
          rw [← hmatch, hsucc]
        · intro k _ hk
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hk
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hL)]
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hsumR, hsumL, add_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_add]
    simp_rw [edgeIncidence_mul_of_ne _ hij]
    have hsplit : (∑ k : Fin (n - 1), edgeWeight x C k *
        (-(if k.1 = i.1 ∧ k.1 + 1 = j.1 then (1 : ℝ) else 0) -
          if k.1 = j.1 ∧ k.1 + 1 = i.1 then 1 else 0)) =
        -(∑ k : Fin (n - 1), if k.1 = i.1 ∧ k.1 + 1 = j.1 then edgeWeight x C k else 0) -
          (∑ k : Fin (n - 1), if k.1 = j.1 ∧ k.1 + 1 = i.1 then edgeWeight x C k else 0) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]
    by_cases hL : i.1 + 1 = j.1
    · have hj_pos : 0 < j.1 := by omega
      have hi_eq : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : (∑ k : Fin (n - 1), if k.1 = i.1 ∧ k.1 + 1 = j.1 then edgeWeight x C k else 0) =
          bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x i)) := by
        rw [Finset.sum_eq_single ⟨i.1, by have := j.2; omega⟩]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hL⟩ h]
          dsimp [edgeWeight]
          have hsucc : (⟨i.1 + 1, by have := j.2; omega⟩ : Fin n) = j := Fin.ext hL
          have hmatch := bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight hx hC
            (j := i) (by have := j.2; omega)
          rw [hsucc] at hmatch
          rw [← hmatch, hsucc]
        · intro k _ hk
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hk
        · simp
      have h2 : (∑ k : Fin (n - 1), if k.1 = j.1 ∧ k.1 + 1 = i.1 then edgeWeight x C k else 0) =
          0 := Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h1, h2, sub_zero, hi_eq, bubbleMassPartial_pred x C hj_pos]
    · by_cases hR : j.1 + 1 = i.1
      · have hj_lt : j.1 + 1 < n := hR ▸ i.2
        have hi_eq : i = ⟨j.1 + 1, hj_lt⟩ := Fin.ext hR.symm
        have h1 : (∑ k : Fin (n - 1), if k.1 = i.1 ∧ k.1 + 1 = j.1 then edgeWeight x C k else 0) =
            0 := Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have h2 : (∑ k : Fin (n - 1), if k.1 = j.1 ∧ k.1 + 1 = i.1 then edgeWeight x C k else 0) =
            bubbleParabola x C j (bubbleRight x C j) / (2 * (x i - x j)) := by
          rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hR⟩ h]
            dsimp [edgeWeight]
            have hsucc : (⟨j.1 + 1, by have := i.2; omega⟩ : Fin n) = i := Fin.ext hR
            rw [hsucc]
          · intro k _ hk
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hk
          · simp
        rw [h1, h2, neg_zero, zero_sub, hi_eq, bubbleMassPartial_succ x C hj_lt]
      · rw [bubbleMassPartial_of_nonadj x C hij hL hR]
        have h1 : (∑ k : Fin (n - 1), if k.1 = i.1 ∧ k.1 + 1 = j.1 then edgeWeight x C k else 0) =
            0 := Finset.sum_eq_zero fun k _ ↦
              ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ (hL (ha ▸ hb)).elim
        have h2 : (∑ k : Fin (n - 1), if k.1 = j.1 ∧ k.1 + 1 = i.1 then edgeWeight x C k else 0) =
            0 := Finset.sum_eq_zero fun k _ ↦
              ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ (hR (ha ▸ hb)).elim
        rw [h1, h2]; ring

/-- Tridiagonal sum-of-squares decomposition of the Jacobian quadratic form
`⟪DF(C) v, v⟫` on `bubbleDomain x`. -/
theorem inner_bubbleMassFDeriv_self_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (bubbleMassFDeriv x C v) v =
      (∑ j : Fin n, bubbleLength x C j * (v j) ^ 2) +
        ∑ k : Fin (n - 1),
          (bubbleParabola x C ⟨k.1, by omega⟩ (bubbleRight x C ⟨k.1, by omega⟩) /
            (2 * (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩))) *
            (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, bubbleMassFDeriv_apply, Finset.mul_sum]
  have hrewrite :
      (∑ j : Fin n, ∑ i : Fin n, v j * (bubbleMassPartial x C j i * v i)) =
        (∑ j : Fin n, ∑ i : Fin n,
          (if i = j then bubbleLength x C j else 0) * (v j * v i)) +
        (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin (n - 1),
          edgeWeight x C k * (edgeIncidence k j * edgeIncidence k i) * (v j * v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul, ← bubbleMassPartial_eq_diag_add_sum_edge hx hC j i]
    ring
  rw [hrewrite]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro i _ hij; simp [hij]
    · simp
  · have hswap :
        (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin (n - 1),
          edgeWeight x C k * (edgeIncidence k j * edgeIncidence k i) * (v j * v i)) =
        ∑ k : Fin (n - 1), ∑ j : Fin n, ∑ i : Fin n,
          edgeWeight x C k * (edgeIncidence k j * edgeIncidence k i) * (v j * v i) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_edgeIncidence_mul k v, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [edgeWeight]
    ring

/-- Weighted diagonal coercivity bound `∑ j, ‖E_j‖ v_j^2 ≤ ⟪DF(C) v, v⟫` on `bubbleDomain x`. -/
theorem sum_bubbleLength_sq_le_inner_bubbleMassFDeriv_self {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, bubbleLength x C j * (v j) ^ 2 ≤ inner ℝ (bubbleMassFDeriv x C v) v := by
  rw [inner_bubbleMassFDeriv_self_eq hx hC v]
  suffices 0 ≤ ∑ k : Fin (n - 1),
      (bubbleParabola x C ⟨k.1, by omega⟩ (bubbleRight x C ⟨k.1, by omega⟩) /
        (2 * (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩))) *
        (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 by linarith
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hpar : 0 ≤ bubbleParabola x C ⟨k.1, by omega⟩ (bubbleRight x C ⟨k.1, by omega⟩) :=
    bubbleParabola_bubbleRight_nonneg hC ⟨k.1, by omega⟩
  have hlt : (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, by omega⟩ := Nat.lt_succ_self k.1
  have hden : 0 < 2 * (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) := by linarith [hx hlt]
  exact mul_nonneg (div_nonneg hpar hden.le) (sq_nonneg _)

/-- Strict positive definiteness of `bubbleMassFDeriv x C` on `bubbleDomain x`: for every nonzero
vector `v`, `0 < ⟪DF(C) v, v⟫`. -/
theorem inner_bubbleMassFDeriv_self_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < inner ℝ (bubbleMassFDeriv x C v) v := by
  have hex : ∃ j : Fin n, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (by ext j; exact hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos_term : 0 < bubbleLength x C j₀ * (v j₀) ^ 2 :=
    mul_pos (bubbleLength_pos_of_mem_bubbleDomain hC j₀) (sq_pos_of_ne_zero hj₀)
  have hle_sum : bubbleLength x C j₀ * (v j₀) ^ 2 ≤
      ∑ j : Fin n, bubbleLength x C j * (v j) ^ 2 :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (bubbleLength_nonneg x C j) (sq_nonneg (v j)))
      (Finset.mem_univ j₀)
  exact hpos_term.trans_le
    (hle_sum.trans (sum_bubbleLength_sq_le_inner_bubbleMassFDeriv_self hx hC v))

/-! ### 2. Strict monotonicity of `bubbleMassMap` on `bubbleDomain` -/

/-- Under `StrictMono x`, `bubbleMassMap x` is a strictly monotone operator on `bubbleDomain x`. -/
theorem isStrictlyMonotoneOperatorOn_bubbleMassMap {x : Fin n → ℝ} (hx : StrictMono x) :
    GameTheory.IsStrictlyMonotoneOperatorOn (bubbleDomain x) (bubbleMassMap x) := by
  rw [GameTheory.isStrictlyMonotoneOperatorOn_iff]
  intro C₁ hC₁ C₂ hC₂ hne
  let v : EuclideanSpace ℝ (Fin n) := C₁ - C₂
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ C₂ + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ bubbleDomain x := fun t ⟨ht0, ht1⟩ ↦ by
    have heq : γ t = (1 - t) • C₂ + t • C₁ := by
      dsimp [γ, v]; module
    rw [heq]
    exact convex_bubbleDomain hx hC₂ hC₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  let g : ℝ → ℝ := fun t ↦ inner ℝ (bubbleMassMap x (γ t)) v
  let g' : ℝ → ℝ := fun t ↦ inner ℝ (bubbleMassFDeriv x (γ t) v) v
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hγ_d : HasDerivAt γ v t := by
      have h1 := ((hasDerivAt_id' t).smul_const v).const_add C₂
      rwa [one_smul] at h1
    have hF_d : HasDerivAt (fun s ↦ bubbleMassMap x (γ s))
        (bubbleMassFDeriv x (γ t) v) t :=
      (hasFDerivAt_bubbleMassMap hx (hγ_mem t ht)).comp_hasDerivAt t hγ_d
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v
    have hL_d : HasDerivAt (fun s ↦ L (bubbleMassMap x (γ s)))
        (L (bubbleMassFDeriv x (γ t) v)) t :=
      L.hasFDerivAt.comp_hasDerivAt t hF_d
    have hfn : (fun s ↦ L (bubbleMassMap x (γ s))) = g := by
      ext s
      change inner ℝ v (bubbleMassMap x (γ s)) = inner ℝ (bubbleMassMap x (γ s)) v
      exact real_inner_comm _ _
    have hval : L (bubbleMassFDeriv x (γ t) v) = g' t := by
      change inner ℝ v (bubbleMassFDeriv x (γ t) v) = inner ℝ (bubbleMassFDeriv x (γ t) v) v
      exact real_inner_comm _ _
    rwa [hfn, hval] at hL_d
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont
    (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hpos : 0 < g' c :=
    inner_bubbleMassFDeriv_self_pos hx (hγ_mem c ⟨hc.1.le, hc.2.le⟩) hv
  have hg0 : γ 0 = C₂ := by simp [γ]
  have hg1 : γ 1 = C₁ := by simp [γ, v]
  have hdiff : g 1 - g 0 = inner ℝ (bubbleMassMap x C₁ - bubbleMassMap x C₂) (C₁ - C₂) := by
    dsimp [g]
    rw [hg1, hg0, ← inner_sub_left]
  rw [sub_zero, div_one, hdiff] at hslope
  linarith

/-- Under `StrictMono x`, `bubbleMassMap x` is a monotone operator on `bubbleDomain x`. -/
theorem isMonotoneOperatorOn_bubbleMassMap {x : Fin n → ℝ} (hx : StrictMono x) :
    GameTheory.IsMonotoneOperatorOn (bubbleDomain x) (bubbleMassMap x) :=
  (isStrictlyMonotoneOperatorOn_bubbleMassMap hx).isMonotoneOperatorOn

/-- Pointwise strict monotonicity inequality `0 < ⟪F(C₁) - F(C₂), C₁ - C₂⟫` for distinct
`C₁, C₂ ∈ bubbleDomain x`. -/
theorem inner_bubbleMassMap_sub_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C₁ C₂ : EuclideanSpace ℝ (Fin n)} (hC₁ : C₁ ∈ bubbleDomain x)
    (hC₂ : C₂ ∈ bubbleDomain x) (hne : C₁ ≠ C₂) :
    0 < inner ℝ (bubbleMassMap x C₁ - bubbleMassMap x C₂) (C₁ - C₂) :=
  isStrictlyMonotoneOperatorOn_bubbleMassMap hx C₁ hC₁ C₂ hC₂ hne

/-! ### 3. Uniqueness and well-posedness of `F(C) = a` -/

/-- Injectivity of `bubbleMassMap x` on `bubbleDomain x`: if `C₁, C₂ ∈ bubbleDomain x` satisfy
`bubbleMassMap x C₁ = bubbleMassMap x C₂`, then `C₁ = C₂`. -/
theorem eq_of_mem_bubbleDomain_of_bubbleMassMap_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {C₁ C₂ : EuclideanSpace ℝ (Fin n)} (hC₁ : C₁ ∈ bubbleDomain x)
    (hC₂ : C₂ ∈ bubbleDomain x) (heq : bubbleMassMap x C₁ = bubbleMassMap x C₂) :
    C₁ = C₂ := by
  by_contra hne
  have hpos := inner_bubbleMassMap_sub_pos hx hC₁ hC₂ hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Uniqueness of solutions to `bubbleMassMap x C = a` across `EuclideanSpace ℝ (Fin n)` whenever
`∀ j, 0 < a j`. -/
theorem bubbleMassMap_eq_unique {x : Fin n → ℝ} (hx : StrictMono x)
    {a C₁ C₂ : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j)
    (h₁ : bubbleMassMap x C₁ = a) (h₂ : bubbleMassMap x C₂ = a) :
    C₁ = C₂ := by
  have hC₁ : C₁ ∈ bubbleDomain x := mem_bubbleDomain_iff.mpr fun j ↦ by
    rw [← bubbleMassMap_apply, h₁]; exact ha j
  have hC₂ : C₂ ∈ bubbleDomain x := mem_bubbleDomain_iff.mpr fun j ↦ by
    rw [← bubbleMassMap_apply, h₂]; exact ha j
  exact eq_of_mem_bubbleDomain_of_bubbleMassMap_eq hx hC₁ hC₂ (h₁.trans h₂.symm)

/-- Existence and uniqueness on `bubbleDomain x` of the solution to `bubbleMassMap x C = a` for
strictly positive weights `a`. -/
theorem existsUnique_mem_bubbleDomain_bubbleMassMap_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j) :
    ∃! C, C ∈ bubbleDomain x ∧ bubbleMassMap x C = a := by
  obtain ⟨C, hC_dom, hC_eq⟩ := exists_mem_bubbleDomain_bubbleMassMap_eq hx ha
  exact ⟨C, ⟨hC_dom, hC_eq⟩, fun C' ⟨_, hC'_eq⟩ ↦ bubbleMassMap_eq_unique hx ha hC'_eq hC_eq⟩

/-- Main finite-dimensional well-posedness theorem: for strictly increasing initial positions `x`
and strictly positive weights `a`, there exists a unique `C : EuclideanSpace ℝ (Fin n)` such that
`bubbleMassMap x C = a`. -/
theorem existsUnique_bubbleMassMap_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j) :
    ∃! C, bubbleMassMap x C = a := by
  obtain ⟨C, hC⟩ := exists_bubbleMassMap_eq hx ha
  exact ⟨C, hC, fun C' hC' ↦ bubbleMassMap_eq_unique hx ha hC' hC⟩

/-! ### 4. Strict convexity of `Φ` and variational characterization -/

/-- Strict first-order tangent inequality for `bubblePotential x` on `bubbleDomain x`: for distinct
`C₁, C₂ ∈ bubbleDomain x`, `Φ(C₁) + ⟪F(C₁), C₂ - C₁⟫ < Φ(C₂)`. -/
theorem bubblePotential_add_inner_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C₁ C₂ : EuclideanSpace ℝ (Fin n)} (hC₁ : C₁ ∈ bubbleDomain x)
    (hC₂ : C₂ ∈ bubbleDomain x) (hne : C₁ ≠ C₂) :
    bubblePotential x C₁ + inner ℝ (bubbleMassMap x C₁) (C₂ - C₁) < bubblePotential x C₂ := by
  let M : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • C₂
  have hM_mem : M ∈ bubbleDomain x :=
    convex_bubbleDomain hx hC₁ hC₂ (by norm_num) (by norm_num) (by norm_num)
  have hMC₁ : M - C₁ = (1 / 2 : ℝ) • (C₂ - C₁) := by dsimp [M]; module
  have hC₂M : C₂ - M = (1 / 2 : ℝ) • (C₂ - C₁) := by dsimp [M]; module
  have hM_ne_C₁ : M ≠ C₁ := by
    intro heq
    have h0 : M - C₁ = 0 := sub_eq_zero.mpr heq
    rw [hMC₁, smul_eq_zero] at h0
    rcases h0 with hbad | hsub
    · norm_num at hbad
    · exact hne (sub_eq_zero.mp hsub).symm
  have hsub₁ := subgradient_bubblePotential hx.injective C₁ M
  have hsub₂ := subgradient_bubblePotential hx.injective M C₂
  rw [hMC₁, real_inner_smul_right] at hsub₁
  rw [hC₂M, real_inner_smul_right] at hsub₂
  have hmon := inner_bubbleMassMap_sub_pos hx hM_mem hC₁ hM_ne_C₁
  rw [hMC₁, real_inner_smul_right, inner_sub_left] at hmon
  linarith

/-- Under `StrictMono x`, the envelope potential `bubblePotential x` is strictly convex on
`bubbleDomain x`. -/
theorem strictConvexOn_bubblePotential {x : Fin n → ℝ} (hx : StrictMono x) :
    StrictConvexOn ℝ (bubbleDomain x) (bubblePotential x) := by
  refine ⟨convex_bubbleDomain hx, fun C₁ hC₁ C₂ hC₂ hne a b ha hb hab ↦ ?_⟩
  let C : EuclideanSpace ℝ (Fin n) := a • C₁ + b • C₂
  have hC_mem : C ∈ bubbleDomain x := convex_bubbleDomain hx hC₁ hC₂ ha.le hb.le hab
  have hCC₁ : C - C₁ = b • (C₂ - C₁) := by
    dsimp [C]
    calc
      a • C₁ + b • C₂ - C₁ = (a + b - 1) • C₁ + b • (C₂ - C₁) := by module
      _ = b • (C₂ - C₁) := by rw [hab, sub_self, zero_smul, zero_add]
  have hCC₂ : C - C₂ = a • (C₁ - C₂) := by
    dsimp [C]
    calc
      a • C₁ + b • C₂ - C₂ = a • (C₁ - C₂) + (a + b - 1) • C₂ := by module
      _ = a • (C₁ - C₂) := by rw [hab, sub_self, zero_smul, add_zero]
  have hC_ne_C₁ : C ≠ C₁ := by
    intro heq
    have h0 : C - C₁ = 0 := sub_eq_zero.mpr heq
    rw [hCC₁, smul_eq_zero] at h0
    exact h0.elim (fun hb0 ↦ hb.ne' hb0) (fun hsub ↦ hne (sub_eq_zero.mp hsub).symm)
  have hC_ne_C₂ : C ≠ C₂ := by
    intro heq
    have h0 : C - C₂ = 0 := sub_eq_zero.mpr heq
    rw [hCC₂, smul_eq_zero] at h0
    exact h0.elim (fun ha0 ↦ ha.ne' ha0) (fun hsub ↦ hne (sub_eq_zero.mp hsub))
  have ht₁ := bubblePotential_add_inner_lt hx hC_mem hC₁ hC_ne_C₁
  have ht₂ := bubblePotential_add_inner_lt hx hC_mem hC₂ hC_ne_C₂
  have hlin : a * inner ℝ (bubbleMassMap x C) (C₁ - C) +
      b * inner ℝ (bubbleMassMap x C) (C₂ - C) = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (C₁ - C) + b • (C₂ - C) = 0 := by
      dsimp [C]
      calc
        a • (C₁ - (a • C₁ + b • C₂)) + b • (C₂ - (a • C₁ + b • C₂))
          = (1 - (a + b)) • (a • C₁ + b • C₂) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    rw [hzero, inner_zero_right]
  have ha₁ := mul_lt_mul_of_pos_left ht₁ ha
  have hb₂ := mul_lt_mul_of_pos_left ht₂ hb
  have hab_pot : (a + b) * bubblePotential x C = bubblePotential x C := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  change bubblePotential x C < a * bubblePotential x C₁ + b * bubblePotential x C₂
  linarith

/-- Variational optimality equivalence on `bubbleDomain x`: a point `C ∈ bubbleDomain x` minimizes
`D ↦ bubblePotential x D - inner ℝ D a` over `bubbleDomain x` if and only if
`bubbleMassMap x C = a`. -/
theorem isMinOn_bubblePotential_sub_inner_iff {x : Fin n → ℝ} (hx : StrictMono x)
    {a C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) :
    IsMinOn (fun D ↦ bubblePotential x D - inner ℝ D a) (bubbleDomain x) C ↔
      bubbleMassMap x C = a := by
  let J : EuclideanSpace ℝ (Fin n) → ℝ := fun D ↦ bubblePotential x D - inner ℝ D a
  refine ⟨fun hmin ↦ ?_, fun hFC D _ ↦ ?_⟩
  · let v : EuclideanSpace ℝ (Fin n) := bubbleMassMap x C - a
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ C + t • v
    have hγ0 : γ 0 = C := by simp [γ]
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem_nhds : {t : ℝ | γ t ∈ bubbleDomain x} ∈ nhds (0 : ℝ) :=
      ((isOpen_bubbleDomain hx).preimage hγ_cont).mem_nhds
        (by change γ 0 ∈ bubbleDomain x; rw [hγ0]; exact hC)
    have hloc : IsLocalMin (J ∘ γ) 0 := by
      refine Filter.eventually_of_mem hmem_nhds fun t ht ↦ ?_
      change J (γ 0) ≤ J (γ t)
      rw [hγ0]
      exact hmin ht
    have hγ_d : HasDerivAt γ v 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add C
      rwa [one_smul] at h1
    have hΦ_d : HasDerivAt (fun t ↦ bubblePotential x (γ t))
        (inner ℝ (bubbleMassMap x C) v) 0 := by
      have hf : HasFDerivAt (bubblePotential x)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (bubbleMassMap x C)) (γ 0) := by
        rw [hγ0]
        exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_bubblePotential hx C)
      exact (hf.comp_hasDerivAt (0 : ℝ) hγ_d).congr_deriv rfl
    have hlin_eq : (fun t : ℝ ↦ inner ℝ (γ t) a) =
        fun t ↦ inner ℝ C a + t * inner ℝ v a := by
      ext t
      dsimp [γ]
      rw [inner_add_left, real_inner_smul_left]
    have hlin_d : HasDerivAt (fun t ↦ inner ℝ (γ t) a) (inner ℝ v a) 0 := by
      rw [hlin_eq]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (inner ℝ v a)).const_add (inner ℝ C a)
      rwa [one_mul] at h1
    have hJ_d : HasDerivAt (J ∘ γ) (inner ℝ v v) 0 := by
      have hd : HasDerivAt (J ∘ γ) (inner ℝ (bubbleMassMap x C) v - inner ℝ v a) 0 :=
        hΦ_d.sub hlin_d
      refine hd.congr_deriv ?_
      rw [real_inner_comm a v, ← inner_sub_left]
    have hv0 : inner ℝ v v = 0 := hloc.hasDerivAt_eq_zero hJ_d
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hv0)
  · have hsub := subgradient_bubblePotential hx.injective C D
    rw [hFC, real_inner_comm, inner_sub_left] at hsub
    change bubblePotential x C - inner ℝ C a ≤ bubblePotential x D - inner ℝ D a
    linarith

/-- For strictly increasing initial positions `x` and strictly positive weights `a`, there exists a
unique `C ∈ bubbleDomain x` minimizing `D ↦ bubblePotential x D - inner ℝ D a` over
`bubbleDomain x`. -/
theorem existsUnique_isMinOn_bubblePotential_sub_inner {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ j, 0 < a j) :
    ∃! C, C ∈ bubbleDomain x ∧
      IsMinOn (fun D ↦ bubblePotential x D - inner ℝ D a) (bubbleDomain x) C := by
  obtain ⟨C, ⟨hC_dom, hC_eq⟩, huniq⟩ := existsUnique_mem_bubbleDomain_bubbleMassMap_eq hx ha
  refine ⟨C, ⟨hC_dom, (isMinOn_bubblePotential_sub_inner_iff hx hC_dom).mpr hC_eq⟩, ?_⟩
  rintro C' ⟨hC'_dom, hC'_min⟩
  exact huniq C' ⟨hC'_dom, (isMinOn_bubblePotential_sub_inner_iff hx hC'_dom).mp hC'_min⟩

/-! ### 5. Existence and uniqueness of Nash equilibrium couplings and densities -/

/-- Full well-posedness of Nash equilibrium couplings: for strictly increasing initial positions
`x` and strictly positive probability weights `a`, there exists a unique coupling measure
`π : Measure (ℝ × ℝ)` satisfying `IsNashEquilibrium x a π`. -/
theorem existsUnique_isNashEquilibrium {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (hw : MeasureTheory.IsWeightVec a.ofLp)
    (ha : ∀ j, 0 < a j) :
    ∃! π : Measure (ℝ × ℝ), IsNashEquilibrium x a π := by
  obtain ⟨C, hFC⟩ := exists_bubbleMassMap_eq hx ha
  refine ⟨bubbleEquilibriumMeasure x C,
    isNashEquilibrium_bubbleEquilibriumMeasure hx.injective hw hFC, fun π' hπ' ↦ ?_⟩
  obtain ⟨f', hf'⟩ := isNashEquilibrium_iff.mp hπ'
  have hFC' : bubbleMassMap x (equilibriumMinCost x f') = a :=
    hf'.bubbleMassMap_equilibriumMinCost_eq hx.injective hw
  have hC_eq : equilibriumMinCost x f' = C := bubbleMassMap_eq_unique hx ha hFC' hFC
  rw [hf'.eq_bubbleEquilibriumMeasure hx.injective hw, hC_eq]

/-- Existence and uniqueness of the continuous equilibrium final density `f : ℝ → ℝ`: for strictly
increasing initial positions `x` and strictly positive probability weights `a`, there exists a
unique `f` admitting an equilibrium coupling `π` with `IsEquilibriumPair x a π f`. -/
theorem existsUnique_isEquilibriumPair {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (hw : MeasureTheory.IsWeightVec a.ofLp)
    (ha : ∀ j, 0 < a j) :
    ∃! f : ℝ → ℝ, ∃ π : Measure (ℝ × ℝ), IsEquilibriumPair x a π f := by
  obtain ⟨C, hFC⟩ := exists_bubbleMassMap_eq hx ha
  refine ⟨bubbleDensity x C,
    ⟨bubbleEquilibriumMeasure x C,
      isEquilibriumPair_bubbleEquilibriumMeasure hx.injective hw hFC⟩, ?_⟩
  rintro f' ⟨π', hf'⟩
  have hFC' : bubbleMassMap x (equilibriumMinCost x f') = a :=
    hf'.bubbleMassMap_equilibriumMinCost_eq hx.injective hw
  have hC_eq : equilibriumMinCost x f' = C := bubbleMassMap_eq_unique hx ha hFC' hFC
  rw [hf'.eq_bubbleDensity, hC_eq]

/-- Joint existence and uniqueness of the equilibrium coupling-density pair `(π, f)`. -/
theorem existsUnique_prod_isEquilibriumPair {x : Fin n → ℝ} (hx : StrictMono x)
    {a : EuclideanSpace ℝ (Fin n)} (hw : MeasureTheory.IsWeightVec a.ofLp)
    (ha : ∀ j, 0 < a j) :
    ∃! p : Measure (ℝ × ℝ) × (ℝ → ℝ), IsEquilibriumPair x a p.1 p.2 := by
  obtain ⟨C, hFC⟩ := exists_bubbleMassMap_eq hx ha
  refine ⟨(bubbleEquilibriumMeasure x C, bubbleDensity x C),
    isEquilibriumPair_bubbleEquilibriumMeasure hx.injective hw hFC, ?_⟩
  rintro ⟨π', f'⟩ hf'
  have hFC' : bubbleMassMap x (equilibriumMinCost x f') = a :=
    hf'.bubbleMassMap_equilibriumMinCost_eq hx.injective hw
  have hC_eq : equilibriumMinCost x f' = C := bubbleMassMap_eq_unique hx ha hFC' hFC
  ext1
  · exact (hf'.eq_bubbleEquilibriumMeasure hx.injective hw).trans (congrArg _ hC_eq)
  · exact hf'.eq_bubbleDensity.trans (congrArg _ hC_eq)

/-! ### 6. Newton initial guess and concrete four-atom benchmark instance -/

/-- Decoupled-parabola Newton initial guess `C_j^{(0)} = ((3 / 4) a_j)^{2 / 3}` obtained by solving
`(4 / 3) C_j^{3 / 2} = a_j` componentwise. -/
def newtonInitialGuess (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ((3 / 4 : ℝ) * a j) ^ ((2 : ℝ) / 3)

theorem newtonInitialGuess_def (a : EuclideanSpace ℝ (Fin n)) :
    newtonInitialGuess a =
      WithLp.toLp 2 fun j ↦ ((3 / 4 : ℝ) * a j) ^ ((2 : ℝ) / 3) := by rfl

@[simp, grind =]
theorem newtonInitialGuess_apply (a : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    newtonInitialGuess a j = ((3 / 4 : ℝ) * a j) ^ ((2 : ℝ) / 3) := by rfl

/-- When `0 < a j`, the `j`-th Newton initial coordinate `newtonInitialGuess a j` is strictly
positive. -/
theorem newtonInitialGuess_pos {a : EuclideanSpace ℝ (Fin n)} {j : Fin n} (haj : 0 < a j) :
    0 < newtonInitialGuess a j := by
  rw [newtonInitialGuess_apply]
  exact Real.rpow_pos_of_pos (by linarith) _

/-- At `newtonInitialGuess a`, every bubble mass satisfies `bubbleMass x (newtonInitialGuess a) j ≤
a j` whenever `0 ≤ a j`. -/
theorem bubbleMass_newtonInitialGuess_le (x : Fin n → ℝ) {a : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (haj : 0 ≤ a j) :
    bubbleMass x (newtonInitialGuess a) j ≤ a j := by
  have hC : 0 ≤ newtonInitialGuess a j := by
    rw [newtonInitialGuess_apply]
    positivity
  have hbound := (bubbleMass_bounds_rpow x hC).2
  rw [newtonInitialGuess_apply,
    ← Real.rpow_mul (by positivity : 0 ≤ (3 / 4 : ℝ) * a j),
    show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hbound
  linarith

/-- Initial positions `x = (1, 9 / 4, 3, 15 / 4)` (`(1, 2.25, 3, 3.75)`) of the four-atom benchmark
configuration. -/
def example1Positions : Fin 4 → ℝ :=
  ![1, 9 / 4, 3, 15 / 4]

theorem example1Positions_def : example1Positions = ![1, 9 / 4, 3, 15 / 4] := by rfl

/-- Uniform four-atom probability weights `a = (1 / 4, 1 / 4, 1 / 4, 1 / 4)`. -/
def example1Weights : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

theorem example1Weights_def :
    example1Weights = WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by rfl

/-- Every coordinate of `example1Weights` equals `1 / 4`. -/
@[simp, grind =]
theorem example1Weights_apply (j : Fin 4) : example1Weights j = 1 / 4 := by
  fin_cases j <;> simp [example1Weights_def]

/-- The four-atom positions `example1Positions` are strictly increasing. -/
theorem strictMono_example1Positions : StrictMono example1Positions := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [example1Positions_def] at hij ⊢ <;> norm_num

/-- The four-atom weights `example1Weights` form a valid probability weight vector. -/
theorem isWeightVec_example1Weights : MeasureTheory.IsWeightVec example1Weights.ofLp := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · change 0 ≤ example1Weights j
    rw [example1Weights_apply]; norm_num
  · calc
      ∑ j : Fin 4, example1Weights j = ∑ _j : Fin 4, (1 / 4 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ example1Weights_apply j
      _ = 1 := by norm_num

/-- Every coordinate of `example1Weights` is strictly positive. -/
theorem pos_example1Weights : ∀ j, 0 < example1Weights j := fun j ↦ by
  rw [example1Weights_apply]; norm_num

/-- For the uniform four-atom benchmark, `newtonInitialGuess example1Weights` lies strictly inside
the effective domain `bubbleDomain example1Positions`. -/
theorem newtonInitialGuess_example1Weights_mem_bubbleDomain :
    newtonInitialGuess example1Weights ∈ bubbleDomain example1Positions := by
  rw [mem_bubbleDomain_iff_bubbleLengthFormula_pos strictMono_example1Positions]
  let c : ℝ := ((3 / 4 : ℝ) * (1 / 4)) ^ ((2 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
  have hC_eq : ∀ j : Fin 4, newtonInitialGuess example1Weights j = c := fun j ↦ by
    rw [newtonInitialGuess_apply, example1Weights_apply]
  have hpar_mid : ∀ i j : Fin 4,
      parabolaIntersection example1Positions (newtonInitialGuess example1Weights) i j =
        (example1Positions j + example1Positions i) / 2 := fun i j ↦ by
    rw [parabolaIntersection_def, hC_eq i, hC_eq j, sub_self, zero_div, zero_add]
  intro j
  rw [bubbleLengthFormula_def]
  have hL : bubbleLeftFormula example1Positions (newtonInitialGuess example1Weights) j <
      example1Positions j := by
    by_cases hj : 0 < j.1
    · rw [bubbleLeftFormula_of_pos _ _ hj, hpar_mid, hC_eq j]
      have hlt : (⟨j.1 - 1, by omega⟩ : Fin 4) < j := by change j.1 - 1 < j.1; omega
      have hx_lt := strictMono_example1Positions hlt
      exact max_lt (by linarith) (by linarith)
    · have hj0 : j.1 = 0 := by omega
      rw [bubbleLeftFormula_of_eq_zero _ _ hj0, hC_eq j]
      linarith
  have hR : example1Positions j <
      bubbleRightFormula example1Positions (newtonInitialGuess example1Weights) j := by
    by_cases hj : j.1 + 1 < 4
    · rw [bubbleRightFormula_of_lt _ _ hj, hpar_mid, hC_eq j]
      have hlt : j < (⟨j.1 + 1, hj⟩ : Fin 4) := Nat.lt_succ_self j.1
      have hx_lt := strictMono_example1Positions hlt
      exact lt_min (by linarith) (by linarith)
    · rw [bubbleRightFormula_of_not_lt _ _ hj, hC_eq j]
      linarith
  linarith

/-- Unique existence of the bubble-height vector `C` solving
`bubbleMassMap example1Positions C = example1Weights` for the four-atom benchmark. -/
theorem existsUnique_bubbleMassMap_eq_example1 :
    ∃! C, bubbleMassMap example1Positions C = example1Weights :=
  existsUnique_bubbleMassMap_eq strictMono_example1Positions pos_example1Weights

/-- Unique existence of the Nash equilibrium coupling `π` for the four-atom benchmark
`(example1Positions, example1Weights)`. -/
theorem existsUnique_isNashEquilibrium_example1 :
    ∃! π, IsNashEquilibrium example1Positions example1Weights π :=
  existsUnique_isNashEquilibrium strictMono_example1Positions
    isWeightVec_example1Weights pos_example1Weights

end Papers.arxiv_2405_01424
