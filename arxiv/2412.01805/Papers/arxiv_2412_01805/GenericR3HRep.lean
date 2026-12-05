module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v1),
   https://arxiv.org/abs/2412.01805v1, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.GenericR3Constraints
public import Papers.arxiv_2412_01805.SingletR2Constraints

import PaperLib.Analysis.Convex.MajorizationPolytope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Spin-Adapted Spectral Polytope H-Representation and Hierarchy (`r = 3`)

Formalization of the generic `r = 3` V-representation / H-representation equivalence (`Eq. (31)`,
Appendix A.1), `w 2 = 0` reduction to `r = 2`, and `N = d = 6, twoS = 2` strict-refinement
witness from Section 4.3 of Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2412_01805.generic_r3_vrep_iff_hrep`: exact equivalence between
  `spectralPolytopeVRep N twoS d 3 w` and `SatisfiesGenericR3Constraints N twoS d w` via the
  6-cone normal-fan ray decomposition.
* `Papers.arxiv_2412_01805.satisfiesGenericR3Constraints_zero_last_iff` and
  `Papers.arxiv_2412_01805.spectralPolytopeVRep_three_zero_last_eq_two`: reduction from `r = 3`
  to `r = 2` when `w 2 = 0`.
* `Papers.arxiv_2412_01805.generic_r3_strict_refinement_witness`: concrete `N = d = 6, twoS = 2`
  strict inclusion `Σ(![1/2, 1/3, 1/6]) ⊊ Σ(![1/2, 1/2])`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v1`), Section 4.3
  (`\label{sec:r3}`, Eq. (31)) and Appendix A.1.

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section GenericR3HRep

private lemma half_sub_add_cast_eq {N twoS : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS)) :
    ∃ k : ℕ, (N - twoS) / 2 = k ∧ (N + twoS) / 2 = k + twoS ∧
      (N : ℝ) = 2 * (k : ℝ) + (twoS : ℝ) := by
  obtain ⟨k, hk⟩ := id heven
  refine ⟨k, by omega, by omega, ?_⟩
  exact_mod_cast (by omega : N = 2 * k + twoS)

private lemma genericV3_rKJ_eq {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    let K := (N - twoS) / 2
    let J := (N + twoS) / 2
    let R := 2 * (N : ℝ) - (twoS : ℝ) - 1 + w 0
    (TauCeti.prefixSum K (genericV3_1 N twoS d w) +
      TauCeti.prefixSum J (genericV3_1 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_2 N twoS d w) +
      TauCeti.prefixSum J (genericV3_2 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_3 N twoS d w) +
      TauCeti.prefixSum J (genericV3_3 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_4 N twoS d w) +
      TauCeti.prefixSum J (genericV3_4 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_5 N twoS d w) +
      TauCeti.prefixSum J (genericV3_5 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_6 N twoS d w) +
      TauCeti.prefixSum J (genericV3_6 N twoS d w) = R) := by
  intro K J R; dsimp only [K, J, R]
  obtain ⟨k, hK_eq, hJ_eq, hN_eq⟩ := half_sub_add_cast_eq hle heven
  have hKJ : (N - twoS) / 2 ≤ (N + twoS) / 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefixSum_genericV3_1 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_1 hle heven hd hK htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_2 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_2 hle heven hd hK htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_3 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_3 hle heven hd hK htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 + 1 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_4 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_4 hle heven hd hK htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 - 1 from by omega,
      or_true, or_false, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_5 hle heven hd htwoS hwsum,
      prefixSum_genericV3_5 hle heven hd htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 + 1 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_6 hle heven hd htwoS hwsum,
      prefixSum_genericV3_6 hle heven hd htwoS hwsum]
    simp only [min_self, min_eq_left hKJ, min_eq_right hKJ,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 - 1 from by omega,
      or_true, or_false, ↓reduceIte]
    rw [hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith

private lemma genericV3_rB_le {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hwsum : w 0 + w 1 + w 2 = 1) :
    let K := (N - twoS) / 2
    let J := (N + twoS) / 2
    let R := 3 * (N : ℝ) - 2 * (twoS : ℝ) - 2 + w 0 + w 1
    (TauCeti.prefixSum (K - 1) (genericV3_1 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_1 N twoS d w) +
      TauCeti.prefixSum J (genericV3_1 N twoS d w) = R) ∧
    (TauCeti.prefixSum (K - 1) (genericV3_2 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_2 N twoS d w) +
      TauCeti.prefixSum J (genericV3_2 N twoS d w) ≤ R) ∧
    (TauCeti.prefixSum (K - 1) (genericV3_3 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_3 N twoS d w) +
      TauCeti.prefixSum J (genericV3_3 N twoS d w) = R) ∧
    (TauCeti.prefixSum (K - 1) (genericV3_4 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_4 N twoS d w) +
      TauCeti.prefixSum J (genericV3_4 N twoS d w) = R) ∧
    (TauCeti.prefixSum (K - 1) (genericV3_5 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_5 N twoS d w) +
      TauCeti.prefixSum J (genericV3_5 N twoS d w) ≤ R) ∧
    (TauCeti.prefixSum (K - 1) (genericV3_6 N twoS d w) +
      TauCeti.prefixSum (K + 1) (genericV3_6 N twoS d w) +
      TauCeti.prefixSum J (genericV3_6 N twoS d w) ≤ R) := by
  intro K J R; dsimp only [K, J, R]
  obtain ⟨k, hK_eq, hJ_eq, hN_eq⟩ := half_sub_add_cast_eq hle heven
  have hKm1_cast : (((N - twoS) / 2 - 1 + ((N - twoS) / 2 - 1) : ℕ) : ℝ) =
      2 * (k : ℝ) - 2 := by
    rw [hK_eq, show k - 1 + (k - 1) = 2 * k - 2 from by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have hw2_0 : 0 ≤ 1 - w 0 - w 1 := by linarith [hw0 2]
  have hw2_1 : 1 - w 0 - w 1 ≤ w 1 := by linarith [hw (by decide : (1 : Fin 3) ≤ 2)]
  have hw1_0 : 0 ≤ w 1 := hw0 1
  have hm1 : min ((N - twoS) / 2 - 1) ((N - twoS) / 2) = (N - twoS) / 2 - 1 :=
    min_eq_left (by omega)
  have hm2 : min ((N - twoS) / 2 - 1) ((N + twoS) / 2) = (N - twoS) / 2 - 1 :=
    min_eq_left (by omega)
  have hm3 : min ((N - twoS) / 2 + 1) ((N - twoS) / 2) = (N - twoS) / 2 :=
    min_eq_right (by omega)
  have hm4 : min ((N - twoS) / 2 + 1) ((N + twoS) / 2) = (N - twoS) / 2 + 1 :=
    min_eq_left (by omega)
  have hm5 : min ((N + twoS) / 2) ((N - twoS) / 2) = (N - twoS) / 2 :=
    min_eq_right (by omega)
  have hm6 : min ((N + twoS) / 2) ((N + twoS) / 2) = (N + twoS) / 2 := min_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefixSum_genericV3_1 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_1 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_1 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_2 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_2 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_2 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_3 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_3 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_3 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 + 1 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 + 1 from by omega,
      or_true, false_or, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_4 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_4 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_4 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N - twoS) / 2 - 1 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 - 1 from by omega,
      show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_5 hle heven hd htwoS hwsum,
      prefixSum_genericV3_5 hle heven hd htwoS hwsum,
      prefixSum_genericV3_5 hle heven hd htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 + 1 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N + twoS) / 2 + 1 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_6 hle heven hd htwoS hwsum,
      prefixSum_genericV3_6 hle heven hd htwoS hwsum,
      prefixSum_genericV3_6 hle heven hd htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 - 1 from by omega,
      show (N - twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      or_false, or_true, ↓reduceIte]
    rw [hKm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]
    split_ifs <;> linarith

private lemma genericV3_rA_le {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hwsum : w 0 + w 1 + w 2 = 1) :
    let K := (N - twoS) / 2
    let J := (N + twoS) / 2
    let R := 3 * (N : ℝ) - (twoS : ℝ) - 2 + w 0 + w 1
    (TauCeti.prefixSum K (genericV3_1 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_1 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_1 N twoS d w) ≤ R) ∧
    (TauCeti.prefixSum K (genericV3_2 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_2 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_2 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_3 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_3 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_3 N twoS d w) ≤ R) ∧
    (TauCeti.prefixSum K (genericV3_4 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_4 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_4 N twoS d w) ≤ R) ∧
    (TauCeti.prefixSum K (genericV3_5 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_5 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_5 N twoS d w) = R) ∧
    (TauCeti.prefixSum K (genericV3_6 N twoS d w) +
      TauCeti.prefixSum (J - 1) (genericV3_6 N twoS d w) +
      TauCeti.prefixSum (J + 1) (genericV3_6 N twoS d w) = R) := by
  intro K J R; dsimp only [K, J, R]
  obtain ⟨k, hK_eq, hJ_eq, hN_eq⟩ := half_sub_add_cast_eq hle heven
  have hJm1_cast : (((N - twoS) / 2 + ((N + twoS) / 2 - 1) : ℕ) : ℝ) =
      2 * (k : ℝ) + (twoS : ℝ) - 1 := by
    rw [hK_eq, hJ_eq, show k + (k + twoS - 1) = 2 * k + twoS - 1 from by omega,
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hw2_0 : 0 ≤ 1 - w 0 - w 1 := by linarith [hw0 2]
  have hw2_1 : 1 - w 0 - w 1 ≤ w 1 := by linarith [hw (by decide : (1 : Fin 3) ≤ 2)]
  have hw1_0 : 0 ≤ w 1 := hw0 1
  have hm1 : min ((N - twoS) / 2) ((N - twoS) / 2) = (N - twoS) / 2 := min_self _
  have hm2 : min ((N - twoS) / 2) ((N + twoS) / 2) = (N - twoS) / 2 := min_eq_left (by omega)
  have hm3 : min ((N + twoS) / 2 - 1) ((N - twoS) / 2) = (N - twoS) / 2 :=
    min_eq_right (by omega)
  have hm4 : min ((N + twoS) / 2 - 1) ((N + twoS) / 2) = (N + twoS) / 2 - 1 :=
    min_eq_left (by omega)
  have hm5 : min ((N + twoS) / 2 + 1) ((N - twoS) / 2) = (N - twoS) / 2 :=
    min_eq_right (by omega)
  have hm6 : min ((N + twoS) / 2 + 1) ((N + twoS) / 2) = (N + twoS) / 2 :=
    min_eq_right (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefixSum_genericV3_1 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_1 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_1 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_2 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_2 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_2 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_3 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_3 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_3 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N + twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 + 1 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]
    split_ifs <;> linarith
  · rw [prefixSum_genericV3_4 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_4 hle heven hd hK htwoS hwsum,
      prefixSum_genericV3_4 hle heven hd hK htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N + twoS) / 2 - 1 ≠ (N - twoS) / 2 - 1 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 - 1 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N - twoS) / 2 from by omega,
      or_true, or_false, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_5 hle heven hd htwoS hwsum,
      prefixSum_genericV3_5 hle heven hd htwoS hwsum,
      prefixSum_genericV3_5 hle heven hd htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 + 1 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 + 1 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      false_or, or_true, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith
  · rw [prefixSum_genericV3_6 hle heven hd htwoS hwsum,
      prefixSum_genericV3_6 hle heven hd htwoS hwsum,
      prefixSum_genericV3_6 hle heven hd htwoS hwsum]
    simp only [hm1, hm2, hm3, hm4, hm5, hm6,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 - 1 from by omega,
      show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N + twoS) / 2 - 1 from by omega,
      show (N + twoS) / 2 + 1 ≠ (N + twoS) / 2 from by omega,
      true_or, false_or, ↓reduceIte]
    rw [hJm1_cast, hK_eq, hJ_eq]; push_cast; rw [hN_eq]; linarith

private lemma three_way_cone_split (a b c d_ : ℝ) :
    (d_ ≤ b + c ∧ d_ ≤ b + a) ∨ (c ≤ a ∧ b + c ≤ d_) ∨ (a ≤ c ∧ a + b ≤ d_) := by
  rcases le_total c a with hca | hac
  · rcases le_or_gt d_ (b + c) with h1 | h2
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr (Or.inl ⟨hca, h2.le⟩)
  · rcases le_or_gt d_ (b + a) with h1 | h2
    · exact Or.inl ⟨by linarith, h1⟩
    · exact Or.inr (Or.inr ⟨hac, by linarith⟩)

/-- **Generic `r = 3` V-rep = H-rep (`Sec. 4.3`, `Eq. (31)`, Appendix A.1)**: under
`SatisfiesStability N twoS d 3`, nonnegative antitone `w : Fin 3 → ℝ` with `w 0 + w 1 + w 2 = 1`,
`lam ∈ spectralPolytopeVRep N twoS d 3 w ↔ SatisfiesGenericR3Constraints N twoS d w lam`. -/
theorem generic_r3_vrep_iff_hrep {N twoS d : ℕ} (hstab : SatisfiesStability N twoS d 3)
    {w : Fin 3 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hwsum : w 0 + w 1 + w 2 = 1)
    {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N twoS d 3 w ↔ SatisfiesGenericR3Constraints N twoS d w lam := by
  obtain ⟨_, hle, heven, hd, hK, htwoS⟩ := (satisfiesStability_def N twoS d 3).mp hstab
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd2 : (N + twoS) / 2 + 2 ≤ d' + 1 := by omega
  have hK2 : 2 ≤ (N - twoS) / 2 := by omega
  have h2S2 : 2 ≤ twoS := by omega
  let K := (N - twoS) / 2
  let J := (N + twoS) / 2
  let v₁ := genericV3_1 N twoS (d' + 1) w
  let v₂ := genericV3_2 N twoS (d' + 1) w
  let v₃ := genericV3_3 N twoS (d' + 1) w
  let v₄ := genericV3_4 N twoS (d' + 1) w
  let v₅ := genericV3_5 N twoS (d' + 1) w
  let v₆ := genericV3_6 N twoS (d' + 1) w
  let V : Finset (Fin (d' + 1) → ℝ) := {v₁, v₂, v₃, v₄, v₅, v₆}
  have hv_mem_gen : ∀ v ∈ V, v ∈ generatingVertices N twoS (d' + 1) 3 w := by
    rw [generatingVertices_generic_three hstab hwsum]
    intro v hv
    simpa only [V, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hv
  have hV_anti : ∀ v ∈ V, Antitone v := fun v hv ↦ by
    have hv' := hv_mem_gen v hv
    rw [generatingVertices_def] at hv'
    obtain ⟨l, hl, rfl⟩ := hv'
    exact lineupVertex_antitone hw hw0 hl
  have hV_sum : ∀ v ∈ V, ∑ i, v i = (N : ℝ) := fun v hv ↦ by
    have hv' := hv_mem_gen v hv
    rw [generatingVertices_def] at hv'
    obtain ⟨l, _, rfl⟩ := hv'
    exact sum_lineupVertex (by simpa only [Fin.sum_univ_three] using hwsum) l
  have hvrep : spectralPolytopeVRep N twoS (d' + 1) 3 w =
      Convex.permOrbitHull (d' + 1) (V : Set (Fin (d' + 1) → ℝ)) := by
    rw [spectralPolytopeVRep_def, generatingVertices_generic_three hstab hwsum]
    simp only [V, Finset.coe_insert, Finset.coe_singleton, v₁, v₂, v₃, v₄, v₅, v₆]
  have hsupp_iff : lam ∈ spectralPolytopeVRep N twoS (d' + 1) 3 w ↔
      ∀ η : Fin (d' + 1) → ℝ, Antitone η →
        ∃ v ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v i := by
    rw [hvrep, Convex.mem_permOrbitHull_iff_antitone_support hV_anti]
  obtain ⟨hKJ1, hKJ2, hKJ3, hKJ4, hKJ5, hKJ6⟩ := genericV3_rKJ_eq hle heven hd2 hK2 h2S2 hwsum
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := genericV3_rB_le hle heven hd2 hK2 h2S2 hw hw0 hwsum
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := genericV3_rA_le hle heven hd2 hK2 h2S2 hw hw0 hwsum
  constructor
  · intro hmem
    have hsp := satisfiesSpinPauli_of_mem_spectralPolytopeVRep hle heven (by omega) hw hw0
      (by rw [Fin.sum_univ_three, hwsum]) hmem
    have hsupp := hsupp_iff.mp hmem
    rw [satisfiesGenericR3Constraints_def, satisfiesGenericR2Constraints_def]
    refine ⟨⟨hsp, ?_⟩, ?_, ?_⟩
    · rw [two_mul_prefixSum_add_Ico_eq (by omega)]
      let η : Fin (d' + 1) → ℝ :=
        Convex.fundamentalDualVec (d' + 1) ⟨K - 1, by omega⟩ +
          Convex.fundamentalDualVec (d' + 1) ⟨J - 1, by omega⟩
      have hη : Antitone η :=
        (Convex.fundamentalDualVec_antitone _ _).add (Convex.fundamentalDualVec_antitone _ _)
      obtain ⟨v, hv, hle_v⟩ := hsupp η hη
      have hpair : ∀ y : Fin (d' + 1) → ℝ,
          ∑ i, η i * y i = TauCeti.prefixSum K y + TauCeti.prefixSum J y := fun y ↦ by
        simp only [η, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          Convex.sum_fundamentalDualVec_mul_eq_prefixSum]
        rw [show K - 1 + 1 = K from by omega, show J - 1 + 1 = J from by omega]
      rw [hpair, hpair] at hle_v
      refine hle_v.trans_eq ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hKJ1 | exact hKJ2 | exact hKJ3 | exact hKJ4 | exact hKJ5 | exact hKJ6
    · rw [sum_r3_ineq2_eq (by omega) (by omega)]
      let η : Fin (d' + 1) → ℝ :=
        Convex.fundamentalDualVec (d' + 1) ⟨K - 2, by omega⟩ +
          Convex.fundamentalDualVec (d' + 1) ⟨K, by omega⟩ +
          Convex.fundamentalDualVec (d' + 1) ⟨J - 1, by omega⟩
      have hη : Antitone η :=
        ((Convex.fundamentalDualVec_antitone _ _).add
          (Convex.fundamentalDualVec_antitone _ _)).add
          (Convex.fundamentalDualVec_antitone _ _)
      obtain ⟨v, hv, hle_v⟩ := hsupp η hη
      have hpair : ∀ y : Fin (d' + 1) → ℝ,
          ∑ i, η i * y i =
            TauCeti.prefixSum (K - 1) y + TauCeti.prefixSum (K + 1) y +
              TauCeti.prefixSum J y := fun y ↦ by
        simp only [η, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          Convex.sum_fundamentalDualVec_mul_eq_prefixSum]
        rw [show K - 2 + 1 = K - 1 from by omega, show J - 1 + 1 = J from by omega]
      rw [hpair, hpair] at hle_v
      refine hle_v.trans ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hB1.le | exact hB2 | exact hB3.le | exact hB4.le | exact hB5 | exact hB6
    · rw [sum_r3_ineq3_eq (by omega)]
      let η : Fin (d' + 1) → ℝ :=
        Convex.fundamentalDualVec (d' + 1) ⟨K - 1, by omega⟩ +
          Convex.fundamentalDualVec (d' + 1) ⟨J - 2, by omega⟩ +
          Convex.fundamentalDualVec (d' + 1) ⟨J, by omega⟩
      have hη : Antitone η :=
        ((Convex.fundamentalDualVec_antitone _ _).add
          (Convex.fundamentalDualVec_antitone _ _)).add
          (Convex.fundamentalDualVec_antitone _ _)
      obtain ⟨v, hv, hle_v⟩ := hsupp η hη
      have hpair : ∀ y : Fin (d' + 1) → ℝ,
          ∑ i, η i * y i =
            TauCeti.prefixSum K y + TauCeti.prefixSum (J - 1) y +
              TauCeti.prefixSum (J + 1) y := fun y ↦ by
        simp only [η, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          Convex.sum_fundamentalDualVec_mul_eq_prefixSum]
        rw [show K - 1 + 1 = K from by omega, show J - 2 + 1 = J - 1 from by omega]
      rw [hpair, hpair] at hle_v
      refine hle_v.trans ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hA1 | exact hA2.le | exact hA3 | exact hA4 | exact hA5.le | exact hA6.le
  · intro hr3
    rw [satisfiesGenericR3Constraints_def, satisfiesGenericR2Constraints_def] at hr3
    obtain ⟨⟨hsp, hr2_ineq⟩, hr3_ineq2, hr3_ineq3⟩ := hr3
    rw [two_mul_prefixSum_add_Ico_eq (by omega)] at hr2_ineq
    rw [sum_r3_ineq2_eq (by omega) (by omega)] at hr3_ineq2
    rw [sum_r3_ineq3_eq (by omega)] at hr3_ineq3
    rw [satisfiesSpinPauliConstraints_def] at hsp
    obtain ⟨hbounds, hsum_dec, hpauli⟩ := hsp
    have hP_le : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤
        ((min m K + min m J : ℕ) : ℝ) := fun m ↦ by
      rcases lt_or_ge m K with hmK | hmK
      · rw [min_eq_left hmK.le, min_eq_left (by omega : m ≤ J)]
        have := prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2) m
        push_cast; linarith
      · rcases le_or_gt m J with hmJ | hmJ
        · rw [min_eq_right hmK, min_eq_left hmJ]; push_cast; exact hpauli m hmK hmJ
        · rw [min_eq_right hmK, min_eq_right hmJ.le]
          have hKN : K + J = N := by obtain ⟨k, hk⟩ := id heven; dsimp [K, J]; omega
          rw [hKN, ← hsum_dec]
          exact prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m
    rw [hsupp_iff]
    intro η hη
    let c : Fin d' → ℝ := fun j ↦ η j.castSucc - η j.succ
    have hc0 : ∀ j : Fin d', 0 ≤ c j := fun j ↦ sub_nonneg.mpr (hη (Fin.castSucc_le_succ j))
    let P : Fin d' → ℝ := fun j ↦ TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam)
    let jKm1 : Fin d' := ⟨K - 2, by omega⟩
    let jK : Fin d' := ⟨K - 1, by omega⟩
    let jKp1 : Fin d' := ⟨K, by omega⟩
    let jJm1 : Fin d' := ⟨J - 2, by omega⟩
    let jJ : Fin d' := ⟨J - 1, by omega⟩
    let jJp1 : Fin d' := ⟨J, by omega⟩
    let rKJ : Fin d' → ℝ := fun j ↦ (if j.1 = K - 1 then 1 else 0) + (if j.1 = J - 1 then 1 else 0)
    let rB : Fin d' → ℝ := fun j ↦
      (if j.1 = K - 2 then (1 : ℝ) else 0) + (if j.1 = K then 1 else 0) +
        (if j.1 = J - 1 then 1 else 0)
    let rA : Fin d' → ℝ := fun j ↦
      (if j.1 = K - 1 then (1 : ℝ) else 0) + (if j.1 = J - 2 then 1 else 0) +
        (if j.1 = J then 1 else 0)
    have hrKJ_eval : ∀ y : Fin (d' + 1) → ℝ,
        ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) y =
          TauCeti.prefixSum K y + TauCeti.prefixSum J y := fun y ↦ by
      simp only [rKJ, add_mul, Finset.sum_add_distrib,
        sum_eRay (show K - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
        sum_eRay (show J - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
      rw [show K - 1 + 1 = K from by omega, show J - 1 + 1 = J from by omega]
    have hrB_eval : ∀ y : Fin (d' + 1) → ℝ,
        ∑ j : Fin d', rB j * TauCeti.prefixSum (j.1 + 1) y =
          TauCeti.prefixSum (K - 1) y + TauCeti.prefixSum (K + 1) y +
            TauCeti.prefixSum J y := fun y ↦ by
      simp only [rB, add_mul, Finset.sum_add_distrib,
        sum_eRay (show K - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
        sum_eRay (show K < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
        sum_eRay (show J - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
      rw [show K - 2 + 1 = K - 1 from by omega, show J - 1 + 1 = J from by omega]
    have hrA_eval : ∀ y : Fin (d' + 1) → ℝ,
        ∑ j : Fin d', rA j * TauCeti.prefixSum (j.1 + 1) y =
          TauCeti.prefixSum K y + TauCeti.prefixSum (J - 1) y +
            TauCeti.prefixSum (J + 1) y := fun y ↦ by
      simp only [rA, add_mul, Finset.sum_add_distrib,
        sum_eRay (show K - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
        sum_eRay (show J - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
        sum_eRay (show J < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
      rw [show K - 1 + 1 = K from by omega, show J - 2 + 1 = J - 1 from by omega]
    have hB_rem : ∀ α₂ : ℝ, α₂ ≤ c jKm1 → α₂ ≤ c jKp1 → c jK + α₂ ≤ c jJ →
        ∀ j : Fin d', 0 ≤ c j - (c jK * rKJ j + α₂ * rB j) := by
      intro α₂ h1 h3 h5 j
      rcases eq_or_ne j jKm1 with rfl | hn1
      · simp only [rKJ, rB, jKm1, show K - 2 ≠ K - 1 from by omega,
          show K - 2 ≠ J - 1 from by omega, show K - 2 ≠ K from by omega, ↓reduceIte]; linarith
      · rcases eq_or_ne j jK with rfl | hn2
        · simp only [rKJ, rB, jK, show K - 1 ≠ J - 1 from by omega,
            show K - 1 ≠ K - 2 from by omega, show K - 1 ≠ K from by omega, ↓reduceIte]; linarith
        · rcases eq_or_ne j jKp1 with rfl | hn3
          · simp only [rKJ, rB, jKp1, show K ≠ K - 1 from by omega,
              show K ≠ J - 1 from by omega, show K ≠ K - 2 from by omega, ↓reduceIte]; linarith
          · rcases eq_or_ne j jJ with rfl | hn4
            · simp only [rKJ, rB, jJ, show J - 1 ≠ K - 1 from by omega,
                show J - 1 ≠ K - 2 from by omega, show J - 1 ≠ K from by omega, ↓reduceIte]
              linarith
            · have hk1 : j.1 ≠ K - 2 := fun h ↦ hn1 (Fin.ext h)
              have hk2 : j.1 ≠ K - 1 := fun h ↦ hn2 (Fin.ext h)
              have hk3 : j.1 ≠ K := fun h ↦ hn3 (Fin.ext h)
              have hk4 : j.1 ≠ J - 1 := fun h ↦ hn4 (Fin.ext h)
              simp only [rKJ, rB, hk1, hk2, hk3, hk4, ↓reduceIte]; linarith [hc0 j]
    have hA_rem : ∀ α₂ : ℝ, α₂ ≤ c jJm1 → α₂ ≤ c jJp1 → c jJ + α₂ ≤ c jK →
        ∀ j : Fin d', 0 ≤ c j - (c jJ * rKJ j + α₂ * rA j) := by
      intro α₂ h4 h6 h2 j
      rcases eq_or_ne j jK with rfl | hn2
      · simp only [rKJ, rA, jK, show K - 1 ≠ J - 1 from by omega,
          show K - 1 ≠ J - 2 from by omega, show K - 1 ≠ J from by omega, ↓reduceIte]; linarith
      · rcases eq_or_ne j jJm1 with rfl | hn4
        · simp only [rKJ, rA, jJm1, show J - 2 ≠ K - 1 from by omega,
            show J - 2 ≠ J - 1 from by omega, show J - 2 ≠ J from by omega, ↓reduceIte]; linarith
        · rcases eq_or_ne j jJ with rfl | hn5
          · simp only [rKJ, rA, jJ, show J - 1 ≠ K - 1 from by omega,
              show J - 1 ≠ J - 2 from by omega, show J - 1 ≠ J from by omega, ↓reduceIte]
            linarith
          · rcases eq_or_ne j jJp1 with rfl | hn6
            · simp only [rKJ, rA, jJp1, show J ≠ K - 1 from by omega,
                show J ≠ J - 1 from by omega, show J ≠ J - 2 from by omega, ↓reduceIte]; linarith
            · have hk2 : j.1 ≠ K - 1 := fun h ↦ hn2 (Fin.ext h)
              have hk4 : j.1 ≠ J - 2 := fun h ↦ hn4 (Fin.ext h)
              have hk5 : j.1 ≠ J - 1 := fun h ↦ hn5 (Fin.ext h)
              have hk6 : j.1 ≠ J := fun h ↦ hn6 (Fin.ext h)
              simp only [rKJ, rA, hk2, hk4, hk5, hk6, ↓reduceIte]; linarith [hc0 j]
    rcases le_total (c jK) (c jJ) with hKJ_cmp | hJK_cmp
    · rcases three_way_cone_split (c jKm1) (c jK) (c jKp1) (c jJ) with
        ⟨hc_1, hc_2⟩ | ⟨hc_1, hc_2⟩ | ⟨hc_1, hc_2⟩
      · refine ⟨v₁, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₁
        refine ray_decomp_two_le (bad := {jK, jJ}) (r₁ := rKJ) (r₂ := rB) (α₁ := c jK)
          (α₂ := c jJ - c jK) ?_ (hc0 jK) (sub_nonneg.mpr hKJ_cmp)
          (hB_rem (c jJ - c jK) (by linarith) (by linarith) (by linarith)) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ1]; exact hr2_ineq)
          (by rw [hrB_eval, hrB_eval, hB1]; exact hr3_ineq2)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N - twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jK, K]; omega))))
          have h2 : j.1 + 1 ≠ (N + twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jJ, J]; omega)))))
          dsimp only [P, v₁]; rw [prefixSum_genericV3_1 hle heven hd2 hK2 h2S2 hwsum]
          simp only [h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rB, jK, show K - 1 ≠ J - 1 from by omega,
              show K - 1 ≠ K - 2 from by omega, show K - 1 ≠ K from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rB, jJ, show J - 1 ≠ K - 1 from by omega,
              show J - 1 ≠ K - 2 from by omega, show J - 1 ≠ K from by omega, ↓reduceIte]; ring
      · refine ⟨v₃, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₃
        refine ray_decomp_two_le (bad := {jK, jKp1}) (r₁ := rKJ) (r₂ := rB) (α₁ := c jK)
          (α₂ := c jKp1) ?_ (hc0 jK) (hc0 jKp1) (hB_rem (c jKp1) hc_1 le_rfl hc_2) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ3]; exact hr2_ineq)
          (by rw [hrB_eval, hrB_eval, hB3]; exact hr3_ineq2)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N - twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jK, K]; omega))))
          have h2 : j.1 + 1 ≠ (N - twoS) / 2 + 1 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jKp1, K]; omega)))))
          dsimp only [P, v₃]; rw [prefixSum_genericV3_3 hle heven hd2 hK2 h2S2 hwsum]
          simp only [h1, h2, or_self, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rB, jK, show K - 1 ≠ J - 1 from by omega,
              show K - 1 ≠ K - 2 from by omega, show K - 1 ≠ K from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rB, jKp1, show K ≠ K - 1 from by omega,
              show K ≠ J - 1 from by omega, show K ≠ K - 2 from by omega, ↓reduceIte]; ring
      · refine ⟨v₄, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₄
        refine ray_decomp_two_le (bad := {jKm1, jK}) (r₁ := rKJ) (r₂ := rB) (α₁ := c jK)
          (α₂ := c jKm1) ?_ (hc0 jK) (hc0 jKm1) (hB_rem (c jKm1) le_rfl hc_1 (by linarith)) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ4]; exact hr2_ineq)
          (by rw [hrB_eval, hrB_eval, hB4]; exact hr3_ineq2)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N - twoS) / 2 - 1 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jKm1, K]; omega))))
          have h2 : j.1 + 1 ≠ (N - twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jK, K]; omega)))))
          dsimp only [P, v₄]; rw [prefixSum_genericV3_4 hle heven hd2 hK2 h2S2 hwsum]
          simp only [h1, h2, or_self, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rB, jKm1, show K - 2 ≠ K - 1 from by omega,
              show K - 2 ≠ J - 1 from by omega, show K - 2 ≠ K from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rB, jK, show K - 1 ≠ J - 1 from by omega,
              show K - 1 ≠ K - 2 from by omega, show K - 1 ≠ K from by omega, ↓reduceIte]; ring
    · rcases three_way_cone_split (c jJm1) (c jJ) (c jJp1) (c jK) with
        ⟨hc_1, hc_2⟩ | ⟨hc_1, hc_2⟩ | ⟨hc_1, hc_2⟩
      · refine ⟨v₂, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₂
        refine ray_decomp_two_le (bad := {jK, jJ}) (r₁ := rKJ) (r₂ := rA) (α₁ := c jJ)
          (α₂ := c jK - c jJ) ?_ (hc0 jJ) (sub_nonneg.mpr hJK_cmp)
          (hA_rem (c jK - c jJ) (by linarith) (by linarith) (by linarith)) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ2]; exact hr2_ineq)
          (by rw [hrA_eval, hrA_eval, hA2]; exact hr3_ineq3)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N - twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jK, K]; omega))))
          have h2 : j.1 + 1 ≠ (N + twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jJ, J]; omega)))))
          dsimp only [P, v₂]; rw [prefixSum_genericV3_2 hle heven hd2 hK2 h2S2 hwsum]
          simp only [h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rA, jK, show K - 1 ≠ J - 1 from by omega,
              show K - 1 ≠ J - 2 from by omega, show K - 1 ≠ J from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rA, jJ, show J - 1 ≠ K - 1 from by omega,
              show J - 1 ≠ J - 2 from by omega, show J - 1 ≠ J from by omega, ↓reduceIte]; ring
      · refine ⟨v₅, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₅
        refine ray_decomp_two_le (bad := {jJ, jJp1}) (r₁ := rKJ) (r₂ := rA) (α₁ := c jJ)
          (α₂ := c jJp1) ?_ (hc0 jJ) (hc0 jJp1) (hA_rem (c jJp1) hc_1 le_rfl hc_2) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ5]; exact hr2_ineq)
          (by rw [hrA_eval, hrA_eval, hA5]; exact hr3_ineq3)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N + twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jJ, J]; omega))))
          have h2 : j.1 + 1 ≠ (N + twoS) / 2 + 1 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jJp1, J]; omega)))))
          dsimp only [P, v₅]; rw [prefixSum_genericV3_5 hle heven hd2 h2S2 hwsum]
          simp only [h1, h2, or_self, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rA, jJ, show J - 1 ≠ K - 1 from by omega,
              show J - 1 ≠ J - 2 from by omega, show J - 1 ≠ J from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rA, jJp1, show J ≠ K - 1 from by omega,
              show J ≠ J - 1 from by omega, show J ≠ J - 2 from by omega, ↓reduceIte]; ring
      · refine ⟨v₆, by simp [V], abel_sum_le_of_cone (by rw [hsum_dec, hV_sum _ (by simp [V])]) ?_⟩
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * P j ≤ ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v₆
        refine ray_decomp_two_le (bad := {jJm1, jJ}) (r₁ := rKJ) (r₂ := rA) (α₁ := c jJ)
          (α₂ := c jJm1) ?_ (hc0 jJ) (hc0 jJm1) (hA_rem (c jJm1) le_rfl hc_1 (by linarith)) ?_
          (by rw [hrKJ_eval, hrKJ_eval, hKJ6]; exact hr2_ineq)
          (by rw [hrA_eval, hrA_eval, hA6]; exact hr3_ineq3)
        · intro j hj
          have h1 : j.1 + 1 ≠ (N + twoS) / 2 - 1 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only [jJm1, J]; omega))))
          have h2 : j.1 + 1 ≠ (N + twoS) / 2 := fun h ↦
            hj (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp only [jJ, J]; omega)))))
          dsimp only [P, v₆]; rw [prefixSum_genericV3_6 hle heven hd2 h2S2 hwsum]
          simp only [h1, h2, or_self, ↓reduceIte, mul_zero, sub_zero]; exact hP_le (j.1 + 1)
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [rKJ, rA, jJm1, show J - 2 ≠ K - 1 from by omega,
              show J - 2 ≠ J - 1 from by omega, show J - 2 ≠ J from by omega, ↓reduceIte]; ring
          · simp only [rKJ, rA, jJ, show J - 1 ≠ K - 1 from by omega,
              show J - 1 ≠ J - 2 from by omega, show J - 1 ≠ J from by omega, ↓reduceIte]; ring

/-- **Hierarchy reduction (`r = 3` to `r = 2`)**: when `w 2 = 0` and `w 0 + w 1 + w 2 = 1`,
`SatisfiesGenericR3Constraints N twoS d w lam` is equivalent to
`SatisfiesGenericR2Constraints N twoS d ![w 0, w 1] lam`. -/
theorem satisfiesGenericR3Constraints_zero_last_iff {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS)
    {w : Fin 3 → ℝ} (hw2 : w 2 = 0) (hwsum : w 0 + w 1 + w 2 = 1) {lam : Fin d → ℝ} :
    SatisfiesGenericR3Constraints N twoS d w lam ↔
      SatisfiesGenericR2Constraints N twoS d ![w 0, w 1] lam := by
  refine ⟨fun h ↦ satisfiesGenericR2Constraints_of_satisfiesGenericR3Constraints (w 1) h, ?_⟩
  intro hr2
  have hw01 : w 0 + w 1 = 1 := by linarith
  obtain ⟨k, hk⟩ := id heven
  let K := (N - twoS) / 2
  let J := (N + twoS) / 2
  have hK_eq : K = k := by dsimp [K]; omega
  have hJ_eq : J = k + twoS := by dsimp [J]; omega
  have hN_eq : (N : ℝ) = 2 * (k : ℝ) + (twoS : ℝ) := by
    exact_mod_cast (by omega : N = 2 * k + twoS)
  have hKJ : K + 1 ≤ J := by omega
  rw [satisfiesGenericR2Constraints_def] at hr2
  obtain ⟨hsp, hr2_ineq⟩ := hr2
  have hsp' := (satisfiesSpinPauliConstraints_def N twoS d lam).mp hsp
  obtain ⟨hbounds, hsum_dec, hpauli⟩ := hsp'
  rw [satisfiesGenericR3Constraints_def, satisfiesGenericR2Constraints_def]
  refine ⟨⟨hsp, by simpa only [Matrix.cons_val_zero] using hr2_ineq⟩, ?_, ?_⟩
  · rw [sum_r3_ineq2_eq hK hKJ]
    have h1 : TauCeti.prefixSum (K - 1) (TauCeti.decSort lam) ≤
        (N : ℝ) - (twoS : ℝ) - 2 := by
      have hle2 := prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2) (K - 1)
      have hcast : 2 * ((K - 1 : ℕ) : ℝ) = (N : ℝ) - (twoS : ℝ) - 2 := by
        rw [hK_eq, Nat.cast_sub (by omega), Nat.cast_one]; linarith
      linarith
    have h2 : TauCeti.prefixSum (K + 1) (TauCeti.decSort lam) ≤
        (N : ℝ) - (twoS : ℝ) + 1 := by
      have hp := hpauli (K + 1) (by omega) hKJ
      have hcast : (((N - twoS) / 2 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) =
          (N : ℝ) - (twoS : ℝ) + 1 := by
        change (K : ℝ) + ((K + 1 : ℕ) : ℝ) = _
        rw [hK_eq]; push_cast; linarith
      linarith
    have h3 : TauCeti.prefixSum J (TauCeti.decSort lam) ≤ (N : ℝ) :=
      (prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) J).trans_eq hsum_dec
    linarith
  · rw [sum_r3_ineq3_eq hKJ]
    have h1 : TauCeti.prefixSum K (TauCeti.decSort lam) ≤ (N : ℝ) - (twoS : ℝ) := by
      have hp := hpauli K le_rfl (by omega)
      have hcast : (((N - twoS) / 2 : ℕ) : ℝ) + (K : ℝ) = (N : ℝ) - (twoS : ℝ) := by
        change (K : ℝ) + (K : ℝ) = _; rw [hK_eq]; linarith
      linarith
    have h2 : TauCeti.prefixSum (J - 1) (TauCeti.decSort lam) ≤ (N : ℝ) - 1 := by
      have hp := hpauli (J - 1) (by omega) (by omega)
      have hcast : (((N - twoS) / 2 : ℕ) : ℝ) + ((J - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        change (K : ℝ) + ((J - 1 : ℕ) : ℝ) = _
        rw [hK_eq, hJ_eq, Nat.cast_sub (by omega)]; push_cast; linarith
      linarith
    have h3 : TauCeti.prefixSum (J + 1) (TauCeti.decSort lam) ≤ (N : ℝ) :=
      (prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) (J + 1)).trans_eq hsum_dec
    linarith

/-- **Polytope hierarchy collapse (`r = 3` to `r = 2`)**: under
`SatisfiesStability N twoS d 3`, when `w 2 = 0`,
`spectralPolytopeVRep N twoS d 3 w = spectralPolytopeVRep N twoS d 2 ![w 0, w 1]`. -/
theorem spectralPolytopeVRep_three_zero_last_eq_two {N twoS d : ℕ}
    (hstab : SatisfiesStability N twoS d 3) {w : Fin 3 → ℝ} (hw : Antitone w)
    (hw0 : ∀ J, 0 ≤ w J) (hwsum : w 0 + w 1 + w 2 = 1) (hw2 : w 2 = 0) :
    spectralPolytopeVRep N twoS d 3 w = spectralPolytopeVRep N twoS d 2 ![w 0, w 1] := by
  obtain ⟨_, hle, heven, hd, hK, htwoS⟩ := (satisfiesStability_def N twoS d 3).mp hstab
  have hstab2 : SatisfiesStability N twoS d 2 :=
    (satisfiesStability_def N twoS d 2).mpr ⟨by omega, hle, heven, by omega, by omega, by omega⟩
  have hw2_anti : Antitone (![w 0, w 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact hw (by decide)
  have hw2_0 : ∀ J : Fin 2, 0 ≤ (![w 0, w 1] : Fin 2 → ℝ) J := fun J ↦ by
    fin_cases J <;> [exact hw0 0; exact hw0 1]
  have hw2_sum : (![w 0, w 1] : Fin 2 → ℝ) 0 + (![w 0, w 1] : Fin 2 → ℝ) 1 = 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  ext lam
  rw [generic_r3_vrep_iff_hrep hstab hw hw0 hwsum,
    satisfiesGenericR3Constraints_zero_last_iff hle heven (by omega) (by omega) hw2 hwsum,
    generic_r2_vrep_iff_hrep hstab2 hw2_anti hw2_0 hw2_sum]

/-- Concrete generic `r = 3` strict-refinement witness (`N = d = 6, twoS = 2`, `S = 1`) at
`w₃ = ![1 / 2, 1 / 3, 1 / 6]` and `w₂ = ![1 / 2, 1 / 2]`: inclusion `Σ(w₃) ⊆ Σ(w₂)`, a feasible
`r = 3` vertex `genericV3_1 6 2 6 w₃`, and a separating point `![2, 3 / 2, 3 / 2, 1, 0, 0]` lying
in `Σ(w₂)` but outside `Σ(w₃)`. -/
theorem generic_r3_strict_refinement_witness :
    let w₃ : Fin 3 → ℝ := ![(1 : ℝ) / 2, 1 / 3, 1 / 6]
    let w₂ : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1 / 2]
    let lam : Fin 6 → ℝ := ![(2 : ℝ), 3 / 2, 3 / 2, 1, 0, 0]
    spectralPolytopeVRep 6 2 6 3 w₃ ⊆ spectralPolytopeVRep 6 2 6 2 w₂ ∧
      genericV3_1 6 2 6 w₃ ∈ spectralPolytopeVRep 6 2 6 3 w₃ ∧
      lam ∈ spectralPolytopeVRep 6 2 6 2 w₂ ∧
      lam ∉ spectralPolytopeVRep 6 2 6 3 w₃ := by
  intro w₃ w₂ lam
  have hstab3 : SatisfiesStability 6 2 6 3 := by
    rw [satisfiesStability_def]
    exact ⟨by decide, by decide, ⟨2, rfl⟩, by decide, by decide, by decide⟩
  have hstab2 : SatisfiesStability 6 2 6 2 := by
    rw [satisfiesStability_def]
    exact ⟨by decide, by decide, ⟨2, rfl⟩, by decide, by decide, by decide⟩
  have hw3_anti : Antitone w₃ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [w₃]
  have hw2_anti : Antitone w₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [w₂]
  have hw3_0 : ∀ J : Fin 3, 0 ≤ w₃ J := fun J ↦ by fin_cases J <;> norm_num [w₃]
  have hw2_0 : ∀ J : Fin 2, 0 ≤ w₂ J := fun J ↦ by fin_cases J <;> norm_num [w₂]
  have hw3_sum : w₃ 0 + w₃ 1 + w₃ 2 = 1 := by norm_num [w₃]
  have hw2_sum : w₂ 0 + w₂ 1 = 1 := by norm_num [w₂]
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lam]
  refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rw [generic_r3_vrep_iff_hrep hstab3 hw3_anti hw3_0 hw3_sum] at hx
    rw [generic_r2_vrep_iff_hrep hstab2 hw2_anti hw2_0 hw2_sum]
    have hx2 := satisfiesGenericR2Constraints_of_satisfiesGenericR3Constraints (1 / 2 : ℝ) hx
    have hw_eq : (![w₃ 0, (1 : ℝ) / 2] : Fin 2 → ℝ) = w₂ := by
      ext i; fin_cases i <;> norm_num [w₃, w₂]
    rwa [hw_eq] at hx2
  · rw [spectralPolytopeVRep_def, generatingVertices_generic_three hstab3 hw3_sum]
    exact Convex.subset_permOrbitHull _ (by simp)
  · rw [generic_r2_vrep_iff_hrep hstab2 hw2_anti hw2_0 hw2_sum,
      satisfiesGenericR2Constraints_def, satisfiesSpinPauliConstraints_def,
      TauCeti.decSort_eq_self_of_antitone hlam_anti]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [lam],
        by norm_num [Fin.sum_univ_six, lam], fun k hk1 hk2 ↦ ?_⟩, ?_⟩
    · have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk with rfl | rfl | rfl <;>
        · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_six]
          norm_num [lam]
    · simp only [Finset.sum_filter, Fin.sum_univ_six]
      norm_num [lam, w₂]
  · rw [generic_r3_vrep_iff_hrep hstab3 hw3_anti hw3_0 hw3_sum,
      satisfiesGenericR3Constraints_def, TauCeti.decSort_eq_self_of_antitone hlam_anti]
    rintro ⟨_, hineq2, _⟩
    simp only [Finset.sum_filter, Fin.sum_univ_six] at hineq2
    norm_num [lam, w₃] at hineq2

end GenericR3HRep

end Papers.arxiv_2412_01805
