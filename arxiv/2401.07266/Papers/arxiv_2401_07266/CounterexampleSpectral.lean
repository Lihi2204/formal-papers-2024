module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.CounterexampleFamily
public import Papers.arxiv_2401_07266.CounterexampleExtremal

import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Separation and Disjointness of `SPEX` and `EX` (Proposition 1.2)

Equitable quotient matrices for `counterexampleH` and `counterexampleG`, strict spectral-radius
separation `λ₁(counterexampleH n) < λ₁(counterexampleG n)` for sufficiently large `n ≡ 2 (mod 4)`,
and proof of Proposition 1.2 (`\label{counterexample}`) of Byrne, Desai, and Tait
(`arXiv:2401.07266`, `main2.tex`, lines 129–130 and 526–554) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.07266».adjSpectralRadius_counterexampleH_lt_counterexampleG`
- `Papers.«arxiv-2401.07266».counterexampleH_not_mem_SPEXFamily`
- `Papers.«arxiv-2401.07266».disjoint_SPEXFamily_EXFamily_counterexample`
- `Papers.«arxiv-2401.07266».counterexample_disjoint_spex_ex` (Proposition 1.2)

## Source correspondence

Corresponds to `main2.tex`, Section 1.2 Proposition 1.2
(`\label{counterexample}`, lines 129–130) and Section 2.5 (`main2.tex`, lines 526–554).

## Formalization notes

In `main2.tex`, line 553 (`arXiv:2401.07266`), the printed
constraint on `C` reverses the two endpoints (`13 / (32 √2) < C < 5 / (32 √2)` instead of
`5 / (32 √2) < C < 13 / (32 √2)`). Evaluating at the midpoint `C = 9 / (32 √2)` avoids this
typo and directly separates the two quotient spectra.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Perron-Style Upper Bound for Nonnegative Matrices -/

private lemma isRoot_charpoly_lt_of_nonneg_mulVec_lt {m : ℕ} [NeZero m]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {x₀ : ℝ}
    (hBw : ∀ i, (B *ᵥ w) i < x₀ * w i) {μ : ℝ} (hμ : B.charpoly.IsRoot μ) :
    μ < x₀ := by
  have hmem : μ ∈ spectrum ℝ B := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ
  obtain ⟨v, hv_ne, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin m ↦ |v i| / w i) Finset.univ_nonempty
  set c : ℝ := |v i₀| / w i₀
  have hc : 0 < c := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hj₀) (hw j₀)) (hi₀ j₀ (Finset.mem_univ j₀))
  have hvi₀ : |v i₀| = c * w i₀ := (div_mul_cancel₀ _ (hw i₀).ne').symm
  have hvj : ∀ j : Fin m, |v j| ≤ c * w j := fun j ↦
    (div_le_iff₀ (hw j)).mp (hi₀ j (Finset.mem_univ j))
  have h1 : |μ| * (c * w i₀) ≤ c * (B *ᵥ w) i₀ := by
    calc
      |μ| * (c * w i₀) = |μ| * |v i₀| := by rw [hvi₀]
      _ = |μ * v i₀| := (abs_mul μ (v i₀)).symm
      _ = |(B *ᵥ v) i₀| := by rw [congrFun hBv i₀, Pi.smul_apply, smul_eq_mul]
      _ = |∑ j : Fin m, B i₀ j * v j| := rfl
      _ ≤ ∑ j : Fin m, |B i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, B i₀ j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hB i₀ j)]
      _ ≤ ∑ j : Fin m, B i₀ j * (c * w j) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hvj j) (hB i₀ j)
      _ = c * (B *ᵥ w) i₀ := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : c * (B *ᵥ w) i₀ < x₀ * (c * w i₀) := by
    have hmul := mul_lt_mul_of_pos_left (hBw i₀) hc
    linarith [show c * (x₀ * w i₀) = x₀ * (c * w i₀) by ring]
  have habs_lt : |μ| < x₀ := lt_of_mul_lt_mul_right (h1.trans_lt h2) (mul_pos hc (hw i₀)).le
  exact (le_abs_self μ).trans_lt habs_lt

/-! ### 2. Equitable Partition and Spectral Upper Bound for `counterexampleH` -/

private def partH (q : ℕ) : Fin 2 ⊕ (Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) → Fin 7
  | .inl _ => 0
  | .inr (.inr ⟨_, j⟩) => if j = 1 ∨ j = 2 then 1 else 2
  | .inr (.inl k) =>
      if k = 3 ∨ k = 4 then 3
      else if k = 2 ∨ k = 5 then 4
      else if k = 1 ∨ k = 6 then 5
      else 6

private noncomputable def quotH (q : ℕ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 2 * (q : ℝ), 2 * (q : ℝ), 2, 2, 2, 2;
     2, 1, 1, 0, 0, 0, 0;
     2, 1, 0, 0, 0, 0, 0;
     2, 0, 0, 1, 1, 0, 0;
     2, 0, 0, 1, 0, 1, 0;
     2, 0, 0, 0, 1, 0, 1;
     2, 0, 0, 0, 0, 1, 0]

private lemma partH_surjective {q : ℕ} (hq : 0 < q) : Function.Surjective (partH q) := by
  intro b
  fin_cases b
  · exact ⟨.inl 0, rfl⟩
  · exact ⟨.inr (.inr ⟨⟨0, hq⟩, 1⟩), rfl⟩
  · exact ⟨.inr (.inr ⟨⟨0, hq⟩, 0⟩), rfl⟩
  · exact ⟨.inr (.inl 3), rfl⟩
  · exact ⟨.inr (.inl 2), rfl⟩
  · exact ⟨.inr (.inl 1), rfl⟩
  · exact ⟨.inr (.inl 0), rfl⟩

private lemma sum_vertexH {q : ℕ} (f : Fin 2 ⊕ (Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) → ℝ) :
    ∑ j, f j = (∑ a : Fin 2, f (.inl a)) +
      ((∑ k : Fin 8, f (.inr (.inl k))) +
        ∑ p : Fin q, ∑ r : Fin 4, f (.inr (.inr ⟨p, r⟩))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]

private lemma isEquitablePartition_partH (q : ℕ) [DecidableRel (counterexampleHModel q).Adj] :
    Matrix.IsEquitablePartition (partH q) (quotH q) ((counterexampleHModel q).adjMatrix ℝ) := by
  intro i b
  rw [Finset.sum_filter, sum_vertexH]
  rcases i with a | k | ⟨p₀, r₀⟩
  · have hsum_p : (∑ p : Fin q, ∑ r : Fin 4,
        if partH q (.inr (.inr ⟨p, r⟩)) = b then
          ((counterexampleHModel q).adjMatrix ℝ) (.inl a) (.inr (.inr ⟨p, r⟩))
        else 0) =
        (q : ℝ) * ∑ r : Fin 4,
          if (if r = 1 ∨ r = 2 then (1 : Fin 7) else 2) = b then (1 : ℝ) else 0 := by
      have hconst : ∀ p : Fin q, (∑ r : Fin 4,
          if partH q (.inr (.inr ⟨p, r⟩)) = b then
            ((counterexampleHModel q).adjMatrix ℝ) (.inl a) (.inr (.inr ⟨p, r⟩))
          else 0) =
          ∑ r : Fin 4, if (if r = 1 ∨ r = 2 then (1 : Fin 7) else 2) = b then (1 : ℝ) else 0 :=
        fun p ↦ Finset.sum_congr rfl fun r _ ↦ by
          rw [SimpleGraph.adjMatrix_apply]
          simp [partH]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_p, Fin.sum_univ_two, Fin.sum_univ_eight, Fin.sum_univ_four]
    simp only [SimpleGraph.adjMatrix_apply]
    fin_cases a <;> fin_cases b <;>
      simp [partH, quotH] <;> ring
  · have hzero_p : (∑ p : Fin q, ∑ r : Fin 4,
        if partH q (.inr (.inr ⟨p, r⟩)) = b then
          ((counterexampleHModel q).adjMatrix ℝ) (.inr (.inl k)) (.inr (.inr ⟨p, r⟩))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs with h1 h2
      · simp at h2
      · rfl
      · rfl
    rw [hzero_p, Fin.sum_univ_two, Fin.sum_univ_eight]
    simp only [SimpleGraph.adjMatrix_apply]
    fin_cases k <;> fin_cases b <;>
      simp [partH, quotH, SimpleGraph.pathGraph_adj] <;> norm_num
  · have hzero_k : (∑ k : Fin 8,
        if partH q (.inr (.inl k)) = b then
          ((counterexampleHModel q).adjMatrix ℝ) (.inr (.inr ⟨p₀, r₀⟩)) (.inr (.inl k))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs with h1 h2
      · simp at h2
      · rfl
      · rfl
    have hsingle_p : (∑ p : Fin q, ∑ r : Fin 4,
        if partH q (.inr (.inr ⟨p, r⟩)) = b then
          ((counterexampleHModel q).adjMatrix ℝ) (.inr (.inr ⟨p₀, r₀⟩)) (.inr (.inr ⟨p, r⟩))
        else 0) =
        ∑ r : Fin 4,
          if partH q (.inr (.inr ⟨p₀, r⟩)) = b then
            ((counterexampleHModel q).adjMatrix ℝ) (.inr (.inr ⟨p₀, r₀⟩)) (.inr (.inr ⟨p₀, r⟩))
          else 0 := by
      refine Finset.sum_eq_single p₀
        (fun p _ hp ↦ Finset.sum_eq_zero fun r _ ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ p₀) h)
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs with h1 h2
      · exact False.elim (hp h2.1.symm)
      · rfl
      · rfl
    rw [hzero_k, hsingle_p, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [SimpleGraph.adjMatrix_apply]
    fin_cases r₀ <;> fin_cases b <;>
      simp [partH, quotH, SimpleGraph.pathGraph_adj] <;> norm_num

private lemma quotH_isRoot_charpoly_lt {n : ℕ} (hn : 33000 ≤ n) (hmod : n % 4 = 2)
    {μ : ℝ} (hμ : (quotH ((n - 10) / 4)).charpoly.IsRoot μ) :
    μ < Real.sqrt (2 * ((n : ℝ) - 2)) + 5 / 4 + 9 / (32 * Real.sqrt (2 * ((n : ℝ) - 2))) := by
  set u : ℝ := Real.sqrt (2 * ((n : ℝ) - 2))
  set x₀ : ℝ := u + 5 / 4 + 9 / (32 * u)
  have hn_real : (33000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_sq : u ^ 2 = 2 * ((n : ℝ) - 2) := Real.sq_sqrt (by linarith)
  have hu_ge : (256 : ℝ) ≤ u := by
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hq_nat : 4 * ((n - 10) / 4) + 10 = n := by omega
  have hq_cast : (((n - 10) / 4 : ℕ) : ℝ) = (u ^ 2 - 16) / 8 := by
    have hq_real : 4 * (((n - 10) / 4 : ℕ) : ℝ) + 10 = (n : ℝ) := by exact_mod_cast hq_nat
    linarith
  let w : Fin 7 → ℝ :=
    ![1,
      2 / u + 3 / (2 * u ^ 2) - 1 / u ^ 3,
      2 / u - 1 / (2 * u ^ 2) + 2 / u ^ 3,
      2 / u + 2 / u ^ 2,
      2 / u + 2 / u ^ 2,
      2 / u + 2 / u ^ 2,
      2 / u]
  have hw_pos : ∀ i : Fin 7, 0 < w i := by
    intro i
    fin_cases i
    · change 0 < w 0; dsimp [w]; norm_num
    · change 0 < w 1
      have hid : w 1 = (4 * u ^ 2 + 3 * u - 2) / (2 * u ^ 3) := by dsimp [w]; field_simp; ring
      rw [hid]; exact div_pos (by nlinarith) (by positivity)
    · change 0 < w 2
      have hid : w 2 = (4 * u ^ 2 - u + 4) / (2 * u ^ 3) := by dsimp [w]; field_simp; ring
      rw [hid]; exact div_pos (by nlinarith) (by positivity)
    · change 0 < w 3; dsimp [w]; positivity
    · change 0 < w 4; dsimp [w]; positivity
    · change 0 < w 5; dsimp [w]; positivity
    · change 0 < w 6; dsimp [w]; positivity
  have hBw : ∀ i : Fin 7, (quotH ((n - 10) / 4) *ᵥ w) i < x₀ * w i := by
    intro i
    fin_cases i
    · have hid : x₀ * w 0 - (quotH ((n - 10) / 4) *ᵥ w) 0 =
          (u ^ 2 - 256 * u + 128) / (32 * u ^ 3) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀, hq_cast]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 1 - (quotH ((n - 10) / 4) *ᵥ w) 1 =
          (28 * u ^ 2 - 117 * u - 18) / (64 * u ^ 4) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 2 - (quotH ((n - 10) / 4) *ᵥ w) 2 =
          (28 * u ^ 2 + 215 * u + 36) / (64 * u ^ 4) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 3 - (quotH ((n - 10) / 4) *ᵥ w) 3 =
          (8 * u ^ 2 - 15 * u + 9) / (16 * u ^ 3) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 4 - (quotH ((n - 10) / 4) *ᵥ w) 4 =
          (8 * u ^ 2 - 15 * u + 9) / (16 * u ^ 3) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 5 - (quotH ((n - 10) / 4) *ᵥ w) 5 =
          (8 * u ^ 2 + 17 * u + 9) / (16 * u ^ 3) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
    · have hid : x₀ * w 6 - (quotH ((n - 10) / 4) *ᵥ w) 6 =
          (8 * u - 23) / (16 * u ^ 2) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, quotH, w, x₀]
        field_simp; ring
      exact sub_pos.mp (hid.symm ▸ div_pos (by nlinarith) (by positivity))
  have hB_nn : ∀ i j : Fin 7, 0 ≤ quotH ((n - 10) / 4) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [quotH]
  exact isRoot_charpoly_lt_of_nonneg_mulVec_lt hB_nn hw_pos hBw hμ

private lemma adjSpectralRadius_counterexampleH_lt {n : ℕ} (hn : 33000 ≤ n) (hmod : n % 4 = 2) :
    (by classical exact (counterexampleH n).adjSpectralRadius) <
      Real.sqrt (2 * ((n : ℝ) - 2)) + 5 / 4 + 9 / (32 * Real.sqrt (2 * ((n : ℝ) - 2))) := by
  classical
  rw [(counterexampleHIso (by omega : 10 ≤ n) hmod).adjSpectralRadius_eq,
    SimpleGraph.adjSpectralRadius_eq_maxEigenvalue]
  have hgreat := (isEquitablePartition_partH ((n -
    10) / 4)).isGreatest_isRoot_charpoly_maxEigenvalue
    (partH_surjective (by omega))
    ((counterexampleHModel ((n - 10) / 4)).isHermitian_adjMatrix (R := ℝ))
    fun i j ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  exact quotH_isRoot_charpoly_lt hn hmod hgreat.1

/-! ### 3. Equitable Partition and Spectral Lower Bound for `counterexampleG` -/

private def partG (q : ℕ) : Fin 2 ⊕ (Σ _ : Fin q, Fin 4) → Fin 3
  | .inl _ => 0
  | .inr ⟨_, j⟩ => if j = 0 then 1 else 2

private noncomputable def quotG (q : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, (q : ℝ), 3 * (q : ℝ);
     2, 0, 3;
     2, 1, 0]

private lemma partG_surjective {q : ℕ} (hq : 0 < q) : Function.Surjective (partG q) := by
  intro b
  fin_cases b
  · exact ⟨.inl 0, rfl⟩
  · exact ⟨.inr ⟨⟨0, hq⟩, 0⟩, rfl⟩
  · exact ⟨.inr ⟨⟨0, hq⟩, 1⟩, rfl⟩

private lemma isEquitablePartition_partG (q : ℕ) [DecidableRel (counterexampleGModel q).Adj] :
    Matrix.IsEquitablePartition (partG q) (quotG q) ((counterexampleGModel q).adjMatrix ℝ) := by
  intro i b
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  rcases i with a | ⟨p₀, r₀⟩
  · have hsum_p : (∑ p : Fin q, ∑ r : Fin 4,
        if partG q (.inr ⟨p, r⟩) = b then
          ((counterexampleGModel q).adjMatrix ℝ) (.inl a) (.inr ⟨p, r⟩)
        else 0) =
        (q : ℝ) * ∑ r : Fin 4,
          if (if r = 0 then (1 : Fin 3) else 2) = b then (1 : ℝ) else 0 := by
      have hconst : ∀ p : Fin q, (∑ r : Fin 4,
          if partG q (.inr ⟨p, r⟩) = b then
            ((counterexampleGModel q).adjMatrix ℝ) (.inl a) (.inr ⟨p, r⟩)
          else 0) =
          ∑ r : Fin 4, if (if r = 0 then (1 : Fin 3) else 2) = b then (1 : ℝ) else 0 :=
        fun p ↦ Finset.sum_congr rfl fun r _ ↦ by
          rw [SimpleGraph.adjMatrix_apply]
          simp [partG]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_p, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [SimpleGraph.adjMatrix_apply]
    fin_cases a <;> fin_cases b <;>
      simp [partG, quotG] <;> ring
  · have hsingle_p : (∑ p : Fin q, ∑ r : Fin 4,
        if partG q (.inr ⟨p, r⟩) = b then
          ((counterexampleGModel q).adjMatrix ℝ) (.inr ⟨p₀, r₀⟩) (.inr ⟨p, r⟩)
        else 0) =
        ∑ r : Fin 4,
          if partG q (.inr ⟨p₀, r⟩) = b then
            ((counterexampleGModel q).adjMatrix ℝ) (.inr ⟨p₀, r₀⟩) (.inr ⟨p₀, r⟩)
          else 0 := by
      refine Finset.sum_eq_single p₀
        (fun p _ hp ↦ Finset.sum_eq_zero fun r _ ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ p₀) h)
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs with h1 h2
      · exact False.elim (hp h2.1.symm)
      · rfl
      · rfl
    rw [hsingle_p, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [SimpleGraph.adjMatrix_apply]
    fin_cases r₀ <;> fin_cases b <;>
      simp [partG, quotG, SimpleGraph.starGraph_adj] <;> ring

private lemma charpoly_quotG_eval (q : ℕ) (x : ℝ) :
    (quotG q).charpoly.eval x =
      x ^ 3 - x ^ 2 - (8 * (q : ℝ) + 3) * x + (3 - 12 * (q : ℝ)) := by
  change (Polynomial.evalRingHom x) (quotG q).charmatrix.det = _
  rw [RingHom.map_det, Matrix.det_fin_three]
  simp [Matrix.charmatrix, quotG]
  ring

private lemma exists_isRoot_charpoly_quotG_gt {n : ℕ} (hn : 33000 ≤ n) (hmod : n % 4 = 2) :
    ∃ r : ℝ,
      Real.sqrt (2 * ((n : ℝ) - 2)) + 5 / 4 + 9 / (32 * Real.sqrt (2 * ((n : ℝ) - 2))) < r ∧
        (quotG ((n - 2) / 4)).charpoly.IsRoot r := by
  set u : ℝ := Real.sqrt (2 * ((n : ℝ) - 2))
  set x₀ : ℝ := u + 5 / 4 + 9 / (32 * u)
  have hn_real : (33000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_sq : u ^ 2 = 2 * ((n : ℝ) - 2) := Real.sq_sqrt (by linarith)
  have hu_ge : (256 : ℝ) ≤ u := by
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hu2 : (256 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
  have hu3 : (256 : ℝ) ^ 3 ≤ u ^ 3 := by nlinarith
  have hu4 : (256 : ℝ) ^ 4 ≤ u ^ 4 := by nlinarith
  have hq_nat : 4 * ((n - 2) / 4) + 2 = n := by omega
  have hq_cast : (((n - 2) / 4 : ℕ) : ℝ) = u ^ 2 / 8 := by
    have hq_real : 4 * (((n - 2) / 4 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hq_nat
    linarith
  have hx₀_neg : (quotG ((n - 2) / 4)).charpoly.eval x₀ < 0 := by
    have hid : (quotG ((n - 2) / 4)).charpoly.eval x₀ =
        -(8192 * u ^ 4 - 38912 * u ^ 3 - 288 * u ^ 2 - 7128 * u - 729) / (32768 * u ^ 3) := by
      rw [charpoly_quotG_eval, hq_cast]
      dsimp [x₀]
      field_simp
      ring
    rw [hid]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hx₁_pos : 0 < (quotG ((n - 2) / 4)).charpoly.eval (x₀ + 10) := by
    rw [charpoly_quotG_eval, hq_cast]
    set y : ℝ := x₀ + 10
    have hy : u + 11 ≤ y := by
      dsimp [y, x₀]
      linarith [show (0 : ℝ) < 9 / (32 * u) by positivity]
    have hquad : 20 * u ≤ y ^ 2 - y - u ^ 2 - 3 := by nlinarith
    have hcubic : 20 * u ^ 2 ≤ y * (y ^ 2 - y - u ^ 2 - 3) := by nlinarith
    nlinarith [show y ^ 3 - y ^ 2 - (8 * (u ^ 2 / 8) + 3) * y + (3 - 12 * (u ^ 2 / 8)) =
      y * (y ^ 2 - y - u ^ 2 - 3) + (3 - 3 / 2 * u ^ 2) by ring]
  obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_Icc
    (by linarith : x₀ ≤ x₀ + 10)
    (quotG ((n - 2) / 4)).charpoly.continuous.continuousOn
    ⟨hx₀_neg.le, hx₁_pos.le⟩
  refine ⟨r, lt_of_le_of_ne hr_mem.1 fun h ↦ ?_, hr_eval⟩
  dsimp only at hr_eval
  rw [h, hr_eval] at hx₀_neg
  exact lt_irrefl 0 hx₀_neg

private lemma lt_adjSpectralRadius_counterexampleG {n : ℕ} (hn : 33000 ≤ n) (hmod : n % 4 = 2) :
    Real.sqrt (2 * ((n : ℝ) - 2)) + 5 / 4 + 9 / (32 * Real.sqrt (2 * ((n : ℝ) - 2))) <
      (by classical exact (counterexampleG n).adjSpectralRadius) := by
  classical
  obtain ⟨r, hx₀r, hr_root⟩ := exists_isRoot_charpoly_quotG_gt hn hmod
  have hrootG : ((counterexampleGModel ((n - 2) / 4)).adjMatrix ℝ).charpoly.IsRoot r :=
    (isEquitablePartition_partG ((n - 2) / 4)).isRoot_charpoly (partG_surjective (by omega)) hr_root
  have hmem : r ∈ spectrum ℝ ((counterexampleGModel ((n - 2) / 4)).adjMatrix ℝ) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootG
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hAv
  have hx₀_pos : 0 <
      Real.sqrt (2 * ((n : ℝ) - 2)) + 5 / 4 + 9 / (32 * Real.sqrt (2 * ((n : ℝ) - 2))) := by
    have hn_real : (33000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < Real.sqrt (2 * ((n : ℝ) - 2)) := Real.sqrt_pos.mpr (by linarith)
    positivity
  rw [(counterexampleGIso (by omega : 2 ≤ n) hmod).adjSpectralRadius_eq,
    SimpleGraph.adjSpectralRadius_def]
  exact hx₀r.trans_le ((le_abs_self r).trans habs)

/-! ### 4. Spectral Separation and Proposition 1.2 (`\label{counterexample}`) -/

/-- For sufficiently large `n ≡ 2 (mod 4)`, the spectral competitor `counterexampleG n` has
strictly larger adjacency spectral radius than the edge-extremal graph `counterexampleH n`. -/
theorem adjSpectralRadius_counterexampleH_lt_counterexampleG {n : ℕ} (hn : 33000 ≤ n)
    (hmod : n % 4 = 2) :
    (by classical exact (counterexampleH n).adjSpectralRadius : ℝ) <
      (by classical exact (counterexampleG n).adjSpectralRadius) :=
  (adjSpectralRadius_counterexampleH_lt hn hmod).trans
    (lt_adjSpectralRadius_counterexampleG hn hmod)

/-- For sufficiently large `n ≡ 2 (mod 4)`, `counterexampleH n` is not in `SPEX(n, ℱ)`. -/
theorem counterexampleH_not_mem_SPEXFamily {n : ℕ} (hn : 33000 ≤ n) (hmod : n % 4 = 2) :
    counterexampleH n ∉ SPEXFamily n counterexampleFamily := by
  classical
  intro hH
  have hle : (counterexampleG n).adjSpectralRadius ≤ (counterexampleH n).adjSpectralRadius :=
    (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hH)).2
      (familyFree_counterexampleG (by omega) hmod)
  exact not_lt_of_ge hle (adjSpectralRadius_counterexampleH_lt_counterexampleG hn hmod)

/-- For all sufficiently large `n ≡ 2 (mod 4)`, `SPEX(n, counterexampleFamily)` and
`EX(n, counterexampleFamily)` are disjoint. -/
theorem disjoint_SPEXFamily_EXFamily_counterexample :
    ∀ᶠ n : ℕ in Filter.atTop, n % 4 = 2 →
      Disjoint (SPEXFamily n counterexampleFamily) (EXFamily n counterexampleFamily) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp extremal_graphs_for_counterexample
  refine Filter.eventually_atTop.mpr ⟨max N₀ 33000, fun n hn hmod ↦ ?_⟩
  rw [Set.disjoint_left]
  intro H' hSPEX hEX
  obtain ⟨e⟩ := ((hN₀ n (le_of_max_le_left hn) hmod).2 H').mp hEX
  have hH_spex : counterexampleH n ∈ SPEXFamily n counterexampleFamily :=
    isGraphInSPEX_fin_iff.mp ((isGraphInSPEX_iso_iff e).mp (isGraphInSPEX_fin_iff.mpr hSPEX))
  exact counterexampleH_not_mem_SPEXFamily (le_of_max_le_right hn) hmod hH_spex

/-- **Proposition 1.2 (`\label{counterexample}`, `main2.tex` lines 129–130 and 526–554)**:
there exists a finite family of graphs `ℱ` (`counterexampleFamily`) such that for sufficiently
large `n ≡ 2 (mod 4)`, `EX(n, ℱ) = {K₂ + X}` with `|e(X) - (3 / 4) n| ≤ 1` (hence
`e(X) = (3 / 4) n + O(1)`), and for infinitely many `n` (in fact all sufficiently large
`n ≡ 2 (mod 4)`), `SPEX(n, ℱ) ∩ EX(n, ℱ) = ∅`. -/
theorem counterexample_disjoint_spex_ex :
    ∃ (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (X : ∀ n : ℕ, SimpleGraph (Fin (n - 2))),
      ℱ.Finite ∧
      (∀ᶠ n : ℕ in Filter.atTop, n % 4 = 2 →
        (∀ H' : SimpleGraph (Fin n),
          H' ∈ EXFamily n ℱ ↔ Nonempty (H' ≃g (⊤ : SimpleGraph (Fin 2)).join (X n))) ∧
        |((by classical exact (X n).edgeFinset.card : ℕ) : ℝ) - (3 / 4 : ℝ) * (n : ℝ)| ≤ 1 ∧
        Disjoint (SPEXFamily n ℱ) (EXFamily n ℱ)) ∧
      (∀ N : ℕ, ∃ n ≥ N, Disjoint (SPEXFamily n ℱ) (EXFamily n ℱ)) := by
  refine ⟨counterexampleFamily, counterexampleX, counterexampleFamily_finite, ?_, ?_⟩
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp extremal_graphs_for_counterexample
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp disjoint_SPEXFamily_EXFamily_counterexample
    refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) 10, fun n hn hmod ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_of_max_le_left (le_of_max_le_left hn))
    have hn2 : N₂ ≤ n := (le_of_max_le_right (le_of_max_le_left hn))
    have hn10 : 10 ≤ n := le_of_max_le_right hn
    refine ⟨fun H' ↦ ((hN₁ n hn1 hmod).2 H').trans ?_,
      card_edgeFinset_counterexampleX_real_sub_le hn10 hmod,
      hN₂ n hn2 hmod⟩
    exact ⟨fun ⟨e⟩ ↦ ⟨e.trans (counterexampleHIsoJoinX hn10 hmod)⟩,
      fun ⟨e⟩ ↦ ⟨e.trans (counterexampleHIsoJoinX hn10 hmod).symm⟩⟩
  · obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp disjoint_SPEXFamily_EXFamily_counterexample
    intro N
    let k := max N N₂
    refine ⟨4 * k + 2, by omega, hN₂ (4 * k + 2) (by omega) (by omega)⟩

end Papers.arxiv_2401_07266
