module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.PricingModel
public import Papers.arxiv_2412_15665.Qubo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TSP QUBO Matrix Representation and Density Bound

This module constructs the explicit `n² × n²` upper-triangular QUBO matrix realizing the standard
TSP QUBO cost function `tspCost` (`eq:TSP`, `main.tex:596-611`) and proves its exact evaluation
identity, cubic quadratic-monomial count, and `O(n⁻¹)` density bound (`main.tex:683`).

## Main definitions

* `idxTsp`: variable index of `x_{v, i}` in `Fin (n * n)`.
* `tspPackVars`: packs binary tour variables `x : Fin n → Fin n → Bool` into `Fin (n * n) → Bool`.
* `tspQuboMatrix`: explicit upper-triangular QUBO matrix realizing `tspCost`.

## Main results

* `tspQuboMatrix_isUpperTriangular`: `tspQuboMatrix` is upper-triangular.
* `quboEval_tspQuboMatrix`: `quboEval (tspQuboMatrix n t P) (tspPackVars x) + 2 n P = tspCost`.
* `tsp_numQuad_le`: `#Quad(C^TSP) ≤ n³ + 2 n C(n, 2)`.
* `tsp_density_le`: `ρ(C^TSP) ≤ 8 / n` for all `n ≥ 2` (`ρ(C^TSP) ∈ O(n⁻¹)`, `main.tex:683`).
-/

public section

namespace Papers.arxiv_2412_15665

private def tspPairMatrix {N : ℕ} (a b : Fin N) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then c else 0

private theorem quboEval_tspPairMatrix {N : ℕ} (a b : Fin N) (c : ℝ) (z : Fin N → Bool) :
    quboEval (tspPairMatrix a b c) z = c * bitVal (z a) * bitVal (z b) := by
  rw [quboEval_eq_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [tspPairMatrix]
    · intro j _ hjb; simp [tspPairMatrix, hjb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · intro i _ hia
    exact Finset.sum_eq_zero fun j _ ↦ by simp [tspPairMatrix, hia]
  · intro h; exact (h (Finset.mem_univ a)).elim

private theorem quboEval_sum_tsp {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Bool) :
    quboEval (∑ t ∈ s, M t) z = ∑ t ∈ s, quboEval (M t) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [quboEval_eq_sum]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, quboEval_add, ih, Finset.sum_insert ha]

private theorem mat_sum_apply_tsp {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (∑ t ∈ s, M t) i j = ∑ t ∈ s, M t i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_apply, ih]

private theorem tspPairMatrix_ne_zero_imp {N : ℕ} {a b i j : Fin N} {c : ℝ}
    (h : tspPairMatrix a b c i j ≠ 0) : i = a ∧ j = b := by
  unfold tspPairMatrix at h
  simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  exact h.1

private theorem sum_matrix_ne_zero_imp_tsp {N : ℕ} {ι : Type*} {s : Finset ι}
    {M : ι → Matrix (Fin N) (Fin N) ℝ} {i j : Fin N}
    (h : (∑ t ∈ s, M t) i j ≠ 0) : ∃ t ∈ s, M t i j ≠ 0 := by
  rw [mat_sum_apply_tsp] at h
  exact Finset.exists_ne_zero_of_sum_ne_zero h

private theorem two_dvd_mul_pred_tsp (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨m * (k - 1), ?_⟩
    rw [hm]; ring
  · refine ⟨k * m, ?_⟩
    have hsub : k - 1 = 2 * m := by omega
    rw [hsub]; ring

private theorem card_strictUpperPairs_tsp (K : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1 < p.2)).card = K.choose 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    let S := (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1))).filter (fun p ↦ p.1 < p.2)
    let S_old := ((Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1 < p.2)).image
      (fun p : Fin K × Fin K ↦ (p.1.castSucc, p.2.castSucc))
    let S_new := (Finset.univ : Finset (Fin K)).image
      (fun i : Fin K ↦ (i.castSucc, Fin.last K))
    have hS : S = S_old ∪ S_new := by
      ext ⟨a, b⟩
      simp only [S, S_old, S_new, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hab
        by_cases hb : b = Fin.last K
        · right
          have ha : a.val < K := by
            have h1 : a.val < b.val := hab
            rw [hb, Fin.val_last] at h1
            exact h1
          exact ⟨⟨a.val, ha⟩, by ext; rfl, hb.symm⟩
        · left
          have hb_lt : b.val < K := by
            have := b.isLt
            have hne : b.val ≠ K := fun h ↦ hb (Fin.ext h)
            omega
          have ha_lt : a.val < K := lt_trans hab hb_lt
          exact ⟨(⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩), hab, by constructor <;> ext <;> rfl⟩
      · rintro (⟨⟨a', b'⟩, hab', rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact hab'
        · exact i.isLt
    have hdisj : Disjoint S_old S_new := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨q, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨i, _, heq⟩
      have hb : q.2.castSucc = Fin.last K := (Prod.mk.inj heq).2.symm
      have := congr_arg Fin.val hb
      simp at this
      omega
    have hc1 : S_old.card = K.choose 2 := by
      rw [Finset.card_image_of_injective]
      · exact ih
      · intro p q h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_injective K h1) (Fin.castSucc_injective K h2)
    have hc2 : S_new.card = K := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        exact Fin.castSucc_injective K (Prod.mk.inj h).1
    change S.card = (K + 1).choose 2
    rw [hS, Finset.card_union_of_disjoint hdisj, hc1, hc2, Nat.choose_succ_succ,
      Nat.choose_one_right]
    ring

private theorem one_sub_sum_bits_sq {K : ℕ} (z : Fin K → Bool) :
    (1 - ∑ i : Fin K, bitVal (z i)) ^ 2 =
      1 + (∑ i : Fin K, (-1 : ℝ) * bitVal (z i)) +
      ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
        2 * bitVal (z i) * bitVal (z j) := by
  have hsq : (∑ i : Fin K, bitVal (z i)) ^ 2 =
      (∑ i : Fin K, bitVal (z i)) +
      ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
        2 * bitVal (z i) * bitVal (z j) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin K,
        ∑ j : Fin K, bitVal (z i) * bitVal (z j) =
          bitVal (z i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j), bitVal (z i) * bitVal (z j)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), bitVal (z i) * bitVal (z j) := by
      intro i
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
        (fun j : Fin K ↦ j = i) (fun j ↦ bitVal (z i) * bitVal (z j))
      rw [← h1]
      have hdiag : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j = i),
          bitVal (z i) * bitVal (z j) = bitVal (z i) := by
        simp [Finset.filter_eq', bitVal_mul_self]
      have hne := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun j : Fin K ↦ ¬ j = i))
        (fun j : Fin K ↦ i < j) (fun j ↦ bitVal (z i) * bitVal (z j))
      have hf1 : (Finset.univ.filter (fun j : Fin K ↦ ¬ j = i)).filter (fun j ↦ i < j) =
          Finset.univ.filter (fun j : Fin K ↦ i < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
      have hf2 : (Finset.univ.filter (fun j : Fin K ↦ ¬ j = i)).filter (fun j ↦ ¬ i < j) =
          Finset.univ.filter (fun j : Fin K ↦ j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne', hnot⟩; exact lt_of_le_of_ne (not_lt.mp hnot) hne'
        · intro hlt; exact ⟨ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)⟩
      rw [hf1, hf2] at hne
      rw [hdiag, ← hne, add_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsymm :
        (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i),
          bitVal (z i) * bitVal (z j)) =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
          bitVal (z i) * bitVal (z j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsymm, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (1 - ∑ i : Fin K, bitVal (z i)) ^ 2 =
      1 - 2 * (∑ i : Fin K, bitVal (z i)) + (∑ i : Fin K, bitVal (z i)) ^ 2 := by ring
  rw [hlin, hsq, ← Finset.mul_sum]
  ring

/-- Variable index of `x_{v, i}` in `Fin (n * n)` for the TSP QUBO model (`eq:TSP`). -/
def idxTsp (n : ℕ) (v i : Fin n) : Fin (n * n) :=
  ⟨i.val * n + v.val, by
    have h : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    nlinarith [v.isLt]⟩

/-- Pack TSP binary variables `x : Fin n → Fin n → Bool` into `Fin (n * n) → Bool`. -/
def tspPackVars {n : ℕ} (x : Fin n → Fin n → Bool) (a : Fin (n * n)) : Bool :=
  if hn : 0 < n then
    x ⟨a.val % n, Nat.mod_lt _ hn⟩ ⟨a.val / n, Nat.div_lt_of_lt_mul (by nlinarith [a.isLt])⟩
  else false

private theorem tspPackVars_idxTsp {n : ℕ} (x : Fin n → Fin n → Bool) (v i : Fin n) :
    tspPackVars x (idxTsp n v i) = x v i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 v)
  unfold tspPackVars idxTsp
  simp only [hn, dite_true]
  congr 1
  · ext
    simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt v.isLt]
  · ext
    have hdiv : (i.val * n + v.val) / n = i.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, zero_add]
    exact hdiv

/-- Explicit upper-triangular QUBO matrix of size `n² × n²` realizing `tspCost` (`eq:TSP`). -/
def tspQuboMatrix (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ) : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  upperTriangularize <|
    (if hn : 0 < n then
      ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin n,
        tspPairMatrix (idxTsp n u i) (idxTsp n v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) (t u v)
    else 0) +
    P • (
      (∑ v : Fin n,
        ((∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) +
         ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
           tspPairMatrix (idxTsp n v i) (idxTsp n v j) 2)) +
      (∑ i : Fin n,
        ((∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) +
         ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
           tspPairMatrix (idxTsp n u i) (idxTsp n v i) 2)))

/-- `tspQuboMatrix` is upper-triangular. -/
theorem tspQuboMatrix_isUpperTriangular (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ) :
    IsUpperTriangular (tspQuboMatrix n t P) :=
  upperTriangularize_isUpperTriangular _

/-- Exact QUBO matrix realization of the TSP cost function (`eq:TSP`, `main.tex:603`): evaluating
`tspQuboMatrix` on `tspPackVars x` recovers `tspCost n t P x` up to the constant `2 n P`. -/
theorem quboEval_tspQuboMatrix (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ)
    (x : Fin n → Fin n → Bool) :
    quboEval (tspQuboMatrix n t P) (tspPackVars x) + 2 * (n : ℝ) * P = tspCost n t P x := by
  unfold tspQuboMatrix
  rw [quboEval_upperTriangularize, quboEval_add, quboEval_smul, quboEval_add]
  have hlen :
      quboEval (if hn : 0 < n then
        ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin n,
          tspPairMatrix (idxTsp n u i) (idxTsp n v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) (t u v)
        else 0) (tspPackVars x) = tspC1 n t x := by
    rw [tspC1_eq]
    split_ifs with hn
    · simp_rw [quboEval_sum_tsp, quboEval_tspPairMatrix, tspPackVars_idxTsp, mul_assoc,
        ← Finset.mul_sum]
    · rw [quboEval_eq_sum]; simp
  have hv :
      quboEval (∑ v : Fin n,
        ((∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) +
         ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
           tspPairMatrix (idxTsp n v i) (idxTsp n v j) 2)) (tspPackVars x) + (n : ℝ) =
      ∑ v : Fin n, (1 - ∑ i : Fin n, bitVal (x v i)) ^ 2 := by
    rw [quboEval_sum_tsp]
    have hcard : (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [quboEval_add, quboEval_sum_tsp, quboEval_sum_tsp]
    simp_rw [quboEval_sum_tsp, quboEval_tspPairMatrix, tspPackVars_idxTsp, mul_assoc,
      bitVal_mul_self, ← mul_assoc]
    rw [one_sub_sum_bits_sq (fun i ↦ x v i)]
    ring
  have hi :
      quboEval (∑ i : Fin n,
        ((∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) +
         ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
           tspPairMatrix (idxTsp n u i) (idxTsp n v i) 2)) (tspPackVars x) + (n : ℝ) =
      ∑ i : Fin n, (1 - ∑ v : Fin n, bitVal (x v i)) ^ 2 := by
    rw [quboEval_sum_tsp]
    have hcard : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quboEval_add, quboEval_sum_tsp, quboEval_sum_tsp]
    simp_rw [quboEval_sum_tsp, quboEval_tspPairMatrix, tspPackVars_idxTsp, mul_assoc,
      bitVal_mul_self, ← mul_assoc]
    rw [one_sub_sum_bits_sq (fun u ↦ x u i)]
    ring
  rw [tspCost_eq, tspC2_eq, ← hlen, ← hv, ← hi]
  ring

/-- Quadratic monomial count bound for the TSP QUBO model (`main.tex:683`):
`quboNumQuad (tspQuboMatrix n t P) ≤ n³ + 2 n C(n, 2)`. -/
theorem tsp_numQuad_le (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ) :
    quboNumQuad (tspQuboMatrix n t P) ≤ n ^ 3 + 2 * n * n.choose 2 := by
  classical
  let M : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
    (if hn : 0 < n then
      ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin n,
        tspPairMatrix (idxTsp n u i) (idxTsp n v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) (t u v)
    else 0) +
    P • (
      (∑ v : Fin n,
        ((∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) +
         ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
           tspPairMatrix (idxTsp n v i) (idxTsp n v j) 2)) +
      (∑ i : Fin n,
        ((∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) +
         ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
           tspPairMatrix (idxTsp n u i) (idxTsp n v i) 2)))
  let orderPair : Fin (n * n) → Fin (n * n) → Fin (n * n) × Fin (n * n) :=
    fun a b ↦ if a ≤ b then (a, b) else (b, a)
  let Slen : Finset (Fin (n * n) × Fin (n * n)) :=
    if hn : 0 < n then
      (Finset.univ : Finset (Fin n × Fin n × Fin n)).image fun q ↦
        orderPair (idxTsp n q.1 q.2.2) (idxTsp n q.2.1 ⟨(q.2.2.val + 1) % n, Nat.mod_lt _ hn⟩)
    else ∅
  let Sv : Finset (Fin (n * n) × Fin (n * n)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun v ↦
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image
        fun p ↦ (idxTsp n v p.1, idxTsp n v p.2)
  let Si : Finset (Fin (n * n) × Fin (n * n)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun i ↦
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image
        fun p ↦ (idxTsp n p.1 i, idxTsp n p.2 i)
  let S := Slen ∪ Sv ∪ Si
  have hM_ne : ∀ a b : Fin (n * n), a ≠ b → M a b ≠ 0 → orderPair a b ∈ S := by
    intro a b hab hne
    dsimp only [M] at hne
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hne
    by_cases h1 : (if hn : 0 < n then
        ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin n,
          tspPairMatrix (idxTsp n u i) (idxTsp n v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) (t u v)
      else 0) a b ≠ 0
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      split_ifs at h1 with hn
      · simp only [Slen, hn, dite_true]
        rcases sum_matrix_ne_zero_imp_tsp h1 with ⟨u, _, hu⟩
        rcases sum_matrix_ne_zero_imp_tsp hu with ⟨v, _, hv⟩
        rcases sum_matrix_ne_zero_imp_tsp hv with ⟨i, _, hi⟩
        rcases tspPairMatrix_ne_zero_imp hi with ⟨rfl, rfl⟩
        exact Finset.mem_image.mpr ⟨(u, v, i), Finset.mem_univ _, rfl⟩
      · simp at h1
    · have hrest :
          (∑ v : Fin n,
            ((∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) +
             ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
               tspPairMatrix (idxTsp n v i) (idxTsp n v j) 2)) a b +
          (∑ i : Fin n,
            ((∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) +
             ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
               tspPairMatrix (idxTsp n u i) (idxTsp n v i) 2)) a b ≠ 0 := by
        intro hz; apply hne
        rw [Classical.not_not.mp h1, zero_add, hz, mul_zero]
      by_cases h2 : (∑ v : Fin n,
          ((∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) +
           ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
             tspPairMatrix (idxTsp n v i) (idxTsp n v j) 2)) a b ≠ 0
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rcases sum_matrix_ne_zero_imp_tsp h2 with ⟨v, _, hv⟩
        rw [Matrix.add_apply] at hv
        have hd0 : (∑ i : Fin n, tspPairMatrix (idxTsp n v i) (idxTsp n v i) (-1)) a b = 0 := by
          rw [mat_sum_apply_tsp]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp only [tspPairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
          intro ha hb; exact (hab (ha.trans hb.symm)).elim
        rw [hd0, zero_add] at hv
        rcases sum_matrix_ne_zero_imp_tsp hv with ⟨i, _, hi⟩
        rcases sum_matrix_ne_zero_imp_tsp hi with ⟨j, hj, hpair⟩
        rcases tspPairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        have hle : idxTsp n v i ≤ idxTsp n v j := by
          change (idxTsp n v i).val ≤ (idxTsp n v j).val
          simp only [idxTsp]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right n (le_of_lt hij)) v.val
        simp only [orderPair, hle, ite_true]
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
          Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩⟩
      · refine Finset.mem_union_right _ ?_
        have h3 : (∑ i : Fin n,
            ((∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) +
             ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
               tspPairMatrix (idxTsp n u i) (idxTsp n v i) 2)) a b ≠ 0 := by
          intro hz; apply hrest; rw [Classical.not_not.mp h2, hz, add_zero]
        rcases sum_matrix_ne_zero_imp_tsp h3 with ⟨i, _, hi⟩
        rw [Matrix.add_apply] at hi
        have hd0 : (∑ u : Fin n, tspPairMatrix (idxTsp n u i) (idxTsp n u i) (-1)) a b = 0 := by
          rw [mat_sum_apply_tsp]; refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp only [tspPairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
          intro ha hb; exact (hab (ha.trans hb.symm)).elim
        rw [hd0, zero_add] at hi
        rcases sum_matrix_ne_zero_imp_tsp hi with ⟨u, _, hu⟩
        rcases sum_matrix_ne_zero_imp_tsp hu with ⟨v, hv, hpair⟩
        rcases tspPairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
        have huv : u < v := (Finset.mem_filter.mp hv).2
        have hle : idxTsp n u i ≤ idxTsp n v i := by
          change (idxTsp n u i).val ≤ (idxTsp n v i).val
          simp only [idxTsp]; omega
        simp only [orderPair, hle, ite_true]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩⟩
  have hbound : quboNumQuad (tspQuboMatrix n t P) ≤ S.card := by
    refine quboNumQuad_le_card (tspQuboMatrix n t P) S fun a b hab hne ↦ ?_
    have hU : tspQuboMatrix n t P a b = M a b + M b a := by
      unfold tspQuboMatrix
      exact upperTriangularize_apply_of_lt M hab
    rw [hU] at hne
    by_cases h1 : M a b ≠ 0
    · have := hM_ne a b (ne_of_lt hab) h1
      simpa [orderPair, le_of_lt hab] using this
    · have h2 : M b a ≠ 0 := by
        intro hz; apply hne; rw [Classical.not_not.mp h1, hz, add_zero]
      have := hM_ne b a (ne_of_gt hab) h2
      simpa [orderPair, not_le.mpr hab] using this
  have hSlen : Slen.card ≤ n ^ 3 := by
    dsimp only [Slen]
    split_ifs with hn
    · calc
        _ ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_image_le
        _ = n ^ 3 := by simp; ring
    · simp
  have hSv : Sv.card ≤ n * n.choose 2 := by
    calc
      Sv.card ≤ ∑ _v : Fin n,
          (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image _).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin n,
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = n * n.choose 2 := by simp [card_strictUpperPairs_tsp]
  have hSi : Si.card ≤ n * n.choose 2 := by
    calc
      Si.card ≤ ∑ _i : Fin n,
          (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image _).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n,
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = n * n.choose 2 := by simp [card_strictUpperPairs_tsp]
  have hScard : S.card ≤ Slen.card + Sv.card + Si.card := by
    calc
      S.card ≤ (Slen ∪ Sv).card + Si.card := Finset.card_union_le _ _
      _ ≤ Slen.card + Sv.card + Si.card := by linarith [Finset.card_union_le Slen Sv]
  have h2mul : n * n.choose 2 + n * n.choose 2 = 2 * n * n.choose 2 := by ring
  omega

/-- Density bound `ρ(C^TSP) ≤ 8 / n` for all `n ≥ 2` (`main.tex:683`), establishing
`ρ(C^TSP) ∈ O(n⁻¹)`. -/
theorem tsp_density_le {n : ℕ} (hn : 2 ≤ n) (t : Fin n → Fin n → ℝ) (P : ℝ) :
    quboDensity (tspQuboMatrix n t P) ≤ 8 / (n : ℝ) := by
  have hnum : quboNumQuad (tspQuboMatrix n t P) ≤ 2 * n ^ 3 := by
    have h := tsp_numQuad_le n t P
    have hc : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      nlinarith
    nlinarith
  have hchoose_ge : n ^ 4 ≤ 4 * (n * n).choose 2 := by
    rw [Nat.choose_two_right]
    have h2 := Nat.mul_div_cancel' (two_dvd_mul_pred_tsp (n * n))
    have hge2 : 2 ≤ n * n := by nlinarith
    have hle : n * n ≤ 2 * (n * n - 1) := by omega
    have hmul : n * n * (n * n) ≤ 2 * ((n * n) * (n * n - 1)) := by nlinarith
    nlinarith
  rw [quboDensity_eq]
  have hn4_pos : 0 < n ^ 4 := by positivity
  have hch_pos_nat : 0 < (n * n).choose 2 := by linarith [hchoose_ge, hn4_pos]
  have hch_pos : (0 : ℝ) < ((n * n).choose 2 : ℝ) := Nat.cast_pos.mpr hch_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hch_pos hn_pos]
  have hnum_r : (quboNumQuad (tspQuboMatrix n t P) : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    exact_mod_cast hnum
  have hch_r : (n : ℝ) ^ 4 ≤ 4 * ((n * n).choose 2 : ℝ) := by
    exact_mod_cast hchoose_ge
  nlinarith

end Papers.arxiv_2412_15665
