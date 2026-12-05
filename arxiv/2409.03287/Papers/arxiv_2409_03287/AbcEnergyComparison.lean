module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03287.Defs

import Papers.arxiv_2409_03287.SpectralMatrixTools
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Comparison Between $\mathcal{ABS}$ Energy and $\mathcal{ABC}$ Energy

Formalization (under standard Lean axioms) of the comparison between $\mathcal{ABS}$ energy and
$\mathcal{ABC}$ energy for graphs without pendent vertices (Theorem 4.4, Section 4 `\label{sec5}`)
from Shetty, Rakshith, and Sayinath Udupa, "On the $\mathcal{ABS}$ spectrum and energy of
graphs" (`arXiv:2409.03287`).

## Main declarations and source correspondence

- **Theorem 4.4 (Section 4)**: `absEnergy_ge_sqrt_two_div_card_mul_abcEnergy`.
-/

@[expose] public section

open scoped Matrix Finset

namespace Papers.arxiv_2409_03287

open SimpleGraph Matrix

section AbcEnergyComparison

private lemma sum_weightedAdjEigenvalues_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    ∑ i : Fin (Fintype.card V), G.weightedAdjEigenvalues φ hφ i ^ 2 =
      ∑ u : V, ∑ v : V, if G.Adj u v then φ (G.degree u) (G.degree v) ^ 2 else 0 := by
  have hH : (G.weightedAdjMatrix φ).IsHermitian := G.isHermitian_weightedAdjMatrix φ hφ
  have hsum : ∑ i : Fin (Fintype.card V), G.weightedAdjEigenvalues φ hφ i ^ 2 =
      ∑ v : V, hH.eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [G.weightedAdjEigenvalues_def]
    exact congrArg (· ^ 2) (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH i).symm
  have htr : ((G.weightedAdjMatrix φ) ^ 2).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2
  rw [hsum, ← htr, sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [SimpleGraph.weightedAdjMatrix_apply, huv, huv.symm, ↓reduceIte,
      hφ (G.degree v), sq]
  · simp [SimpleGraph.weightedAdjMatrix_apply, huv, G.adj_comm]

private lemma sq_sum_abs_eq_sum_sq_add_two_sum_lt {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, |f i|) ^ 2 =
      (∑ i, f i ^ 2) + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |f i| * |f j| := by
  rw [sq, Finset.sum_mul_sum]
  have htri : ∑ i, ∑ j, |f i| * |f j| =
      (∑ i, f i ^ 2) +
        (∑ i, ∑ j, (if i < j then |f i| * |f j| else 0)) +
        (∑ i, ∑ j, (if j < i then |f i| * |f j| else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : f i ^ 2 = ∑ j, if j = i then |f i| * |f j| else 0 := by simp [sq]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne', hij.asymm]
    · simp
    · simp [hji, hji.ne, hji.asymm]
  have hswap : ∑ i, ∑ j, (if j < i then |f i| * |f j| else 0) =
      ∑ i, ∑ j, (if i < j then |f i| * |f j| else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [htri, hswap]; simp_rw [← Finset.sum_filter]; ring

/-- **Comparison between $\mathcal{ABS}$ energy and $\mathcal{ABC}$ energy**: for any finite
simple graph `G` without pendent vertices (`∀ v : V, G.degree v ≠ 1`),
$$\sqrt{\frac{2}{|V|}}\,\mathcal{E}_{\mathcal{ABC}}(G) \le \mathcal{E}_{\mathcal{ABS}}(G).$$ -/
theorem absEnergy_ge_sqrt_two_div_card_mul_abcEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpend : ∀ v : V, G.degree v ≠ 1) :
    Real.sqrt (2 / (Fintype.card V : ℝ)) * abcEnergy G ≤ absEnergy G := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · simp [hn0, absEnergy_nonneg]
  · let f : Fin (Fintype.card V) → ℝ := absEigenvalues G
    have habs_tri :
        |∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j| ≤
          ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |f i| * |f j| := by
      calc |∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j|
          ≤ ∑ i, |∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |f i * f j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |f i| * |f j| := by simp_rw [abs_mul]
    have hlt_sum := sum_lt_absEigenvalues_mul_eq G
    have hsq_sum := sum_absEigenvalues_sq_eq G
    change ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j =
      harmonicIndex G - (G.edgeFinset.card : ℝ) at hlt_sum
    change ∑ i, f i ^ 2 = 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) at hsq_sum
    have hsq_nn : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have habs_val : |∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j| =
        (∑ i, f i ^ 2) / 2 := by
      rw [hlt_sum, show harmonicIndex G - (G.edgeFinset.card : ℝ) = -((∑ i, f i ^ 2) / 2) by
        linarith, abs_neg, abs_of_nonneg (by linarith)]
    have habs_energy_sq : 2 * ∑ i, absEigenvalues G i ^ 2 ≤ absEnergy G ^ 2 := by
      rw [absEnergy_eq_sum_absEigenvalues]
      change 2 * ∑ i, f i ^ 2 ≤ (∑ i, |f i|) ^ 2
      rw [sq_sum_abs_eq_sum_sq_add_two_sum_lt]
      linarith
    have hdeg_comp : ∑ i, abcEigenvalues G i ^ 2 ≤ ∑ i, absEigenvalues G i ^ 2 := by
      simp only [abcEigenvalues_def, absEigenvalues_def,
        sum_weightedAdjEigenvalues_sq_eq G SimpleGraph.abcWeight SimpleGraph.abcWeight_comm,
        sum_weightedAdjEigenvalues_sq_eq G absWeight absWeight_comm]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs with huv
      · have hdu1 : 1 ≤ G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
        have hdv1 : 1 ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
        have hdu2 : 2 ≤ G.degree u := by have := hpend u; omega
        have hdv2 : 2 ≤ G.degree v := by have := hpend v; omega
        have hdu_real : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu2
        have hdv_real : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdv2
        rw [SimpleGraph.abcWeight_def, absWeight_sq_of_two_le (by linarith),
          Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
        refine div_le_div_of_nonneg_left (by linarith) (by linarith) ?_
        nlinarith
      · exact le_rfl
    have hcs_abc := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (Fintype.card V)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |abcEigenvalues G i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs_abc
    rw [← abcEnergy_eq_sum_abcEigenvalues] at hcs_abc
    have hn_real_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hfinal_sq : (2 / (Fintype.card V : ℝ)) * abcEnergy G ^ 2 ≤ absEnergy G ^ 2 := by
      have h1 : abcEnergy G ^ 2 / (Fintype.card V : ℝ) ≤ ∑ i, abcEigenvalues G i ^ 2 :=
        (div_le_iff₀ hn_real_pos).mpr (mul_comm (Fintype.card V : ℝ) _ ▸ hcs_abc)
      have h2 : (2 / (Fintype.card V : ℝ)) * abcEnergy G ^ 2 =
          2 * (abcEnergy G ^ 2 / (Fintype.card V : ℝ)) := by ring
      linarith
    calc Real.sqrt (2 / (Fintype.card V : ℝ)) * abcEnergy G
        = Real.sqrt (2 / (Fintype.card V : ℝ)) * Real.sqrt (abcEnergy G ^ 2) := by
          rw [Real.sqrt_sq (abcEnergy_nonneg G)]
      _ = Real.sqrt ((2 / (Fintype.card V : ℝ)) * abcEnergy G ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt (absEnergy G ^ 2) := Real.sqrt_le_sqrt hfinal_sq
      _ = absEnergy G := Real.sqrt_sq (absEnergy_nonneg G)

end AbcEnergyComparison

end Papers.arxiv_2409_03287
