module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2409_11614.Quadtree

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $O(\log n)$-Approximation, Derandomization, and Multi-Color Generalization

This module formalizes Section 2.3 (Lemma 3, `main.tex:326-346`),
Section 2.4 (Lemma 4, `main.tex:379-408`), Section 2.5
(`main.tex:414-417`), and Theorem 1 (`main.tex:195, 209-212`) of Akitaya, Biniaz, Demaine, Kleist,
Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`).

## Main definitions

* `unitSquare`: the continuous random shift domain $[0, 1] \times [0, 1] \subseteq \mathbb{R}^2$.
* `discreteShift`: the $N \times N$ discrete shift grid $\{(r/N, s/N) : 0 \le r, s < N\}$.

## Main results

* `expected_optPrime_le`, `expected_optPrime_le_logb`: **Lemma 3** (`\label{opt-lemma-logn}`,
  `main.tex:326-346`): $\mathbb{E}[\mathrm{OPT}'] \le \sqrt{2}(1 + \log_2 n)\,\mathrm{OPT}$.
* `discreteAverage_optPrime_le`, `discreteAverage_optPrime_le_logb`: **Lemma 4**
  (`\label{opt-lemma-discrete}`, `main.tex:382-408`): under discrete shifts,
  $\mathbb{E}[\mathrm{OPT}'] \le (\sqrt{2} + 2)(1 + \log_2 n)\,\mathrm{OPT}$.
* `randomized_quadtree_approx_proper`: continuous randomized $O(\log n)$-approximation (arbitrary
  number of colors, §2.2–2.3 & §2.5).
* `discrete_quadtree_approx_proper`: discrete randomized $O(\log n)$-approximation over
  $N^2 < 4n^2$ shifts (§2.4 & §2.5).
* `exists_log_approx_planeProperSpanningTree`, `exists_log_approx_planeBichromaticSpanningTree`:
  **Theorem 1** (`main.tex:209-212`) and its multi-color generalization (`main.tex:414-417`).
* `minPBST_le_log_mul_minBST`: ratio bound $\rho_n \le 31 \log_2 n = O(\log n)$ (`main.tex:195`).
-/

public section

open SimpleGraph Set MeasureTheory

namespace Papers.arxiv_2409_11614

/-! ### Continuous and Discrete Shift Domains -/

/-- The continuous random shift square $[0, 1] \times [0, 1] \subseteq \mathbb{R}^2$
(`main.tex:248`). -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Characterization of `unitSquare`. -/
theorem unitSquare_eq : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Discrete grid shift $(p_1 / N, p_2 / N)$ for $p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N$
(`main.tex:380`). -/
noncomputable def discreteShift (N : ℕ) (p : Fin N × Fin N) : ℝ × ℝ :=
  ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ))

/-- Characterization of `discreteShift`. -/
theorem discreteShift_eq (N : ℕ) (p : Fin N × Fin N) :
    discreteShift N p = ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ)) := by
  rfl

/-! ### Private Measure, Counting, and Logarithm Helpers -/

section Helpers

private lemma abs_add_abs_le_sqrt_two_mul_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| + |p 1 - q 1| ≤ Real.sqrt 2 * dist p q := by
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have hrhs_sq : (Real.sqrt 2 * dist p q) ^ 2 = 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
  have hlhs_sq : (|p 0 - q 0| + |p 1 - q 1|) ^ 2 ≤ (Real.sqrt 2 * dist p q) ^ 2 := by
    rw [hrhs_sq]
    have hdiff := sq_nonneg (|p 0 - q 0| - |p 1 - q 1|)
    have h0 : |p 0 - q 0| ^ 2 = (p 0 - q 0) ^ 2 := sq_abs _
    have h1 : |p 1 - q 1| ^ 2 = (p 1 - q 1) ^ 2 := sq_abs _
    nlinarith
  have hnn_l : 0 ≤ |p 0 - q 0| + |p 1 - q 1| := by positivity
  have hnn_r : 0 ≤ Real.sqrt 2 * dist p q := by positivity
  nlinarith [sq_nonneg (Real.sqrt 2 * dist p q - (|p 0 - q 0| + |p 1 - q 1|))]

private lemma measurableSet_hitsGrid1D (i : ℕ) (a b : ℝ) :
    MeasurableSet {s : ℝ | hitsGrid1D i s a b} := by
  have heq : {s : ℝ | hitsGrid1D i s a b} =
      ⋃ j : ℤ, Set.Icc (min a b - (j : ℝ) / (2 : ℝ) ^ i) (max a b - (j : ℝ) / (2 : ℝ) ^ i) := by
    ext s
    simp only [Set.mem_ofPred_eq, hitsGrid1D_iff, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨j, h1, h2⟩; exact ⟨j, by linarith, by linarith⟩
    · rintro ⟨j, h1, h2⟩; exact ⟨j, by linarith, by linarith⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

private lemma volume_hitsGrid1D_inter_Icc_le (i : ℕ) (a b : ℝ) :
    (volume (Set.Icc (0 : ℝ) 1 ∩ {s : ℝ | hitsGrid1D i s a b})).toReal ≤
      |a - b| * (2 : ℝ) ^ i := by
  let u := min a b
  let v := max a b
  have huv : v - u = |a - b| := by
    dsimp only [u, v]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have huv_nn : 0 ≤ v - u := by rw [huv]; exact abs_nonneg _
  let h : ℝ := 1 / (2 : ℝ) ^ i
  have hh_pos : 0 < h := by positivity
  let E : Set ℝ := {s : ℝ | hitsGrid1D i s a b}
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ∩ E ⊆ (Set.Ico (0 : ℝ) 1 ∩ E) ∪ {(1 : ℝ)} := by
    intro s ⟨hs, hE⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨hs.1, hlt⟩, hE⟩
  have hcover : Set.Ico (0 : ℝ) 1 ∩ E ⊆
      ⋃ r ∈ Finset.range (2 ^ i), (Set.Ico ((r : ℝ) * h) (((r : ℝ) + 1) * h) ∩ E) := by
    intro s ⟨⟨hs0, hs1⟩, hE⟩
    let r : ℕ := ⌊s * (2 : ℝ) ^ i⌋₊
    have hr_lt : r < 2 ^ i := by
      have hmul : s * (2 : ℝ) ^ i < ((2 ^ i : ℕ) : ℝ) := by
        push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ i by positivity]
      exact (Nat.floor_lt (by positivity)).mpr hmul
    refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt, ⟨?_, ?_⟩, hE⟩
    · have hfl : (r : ℝ) ≤ s * (2 : ℝ) ^ i := Nat.floor_le (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hfl hh_pos.le
      have h2 : s * (2 : ℝ) ^ i * h = s := by dsimp [h]; field_simp
      linarith
    · have hfl : s * (2 : ℝ) ^ i < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := mul_lt_mul_of_pos_right hfl hh_pos
      have h2 : s * (2 : ℝ) ^ i * h = s := by dsimp [h]; field_simp
      linarith
  have hper_block : ∀ r ∈ Finset.range (2 ^ i),
      volume (Set.Ico ((r : ℝ) * h) (((r : ℝ) + 1) * h) ∩ E) ≤ ENNReal.ofReal (v - u) := by
    intro r _
    let t₀ : ℝ := (r : ℝ) * h
    let t₁ : ℝ := ((r : ℝ) + 1) * h
    have ht₁ : t₁ = t₀ + h := by dsimp [t₀, t₁]; ring
    by_cases hlen : h ≤ v - u
    · calc
        volume (Set.Ico t₀ t₁ ∩ E) ≤ volume (Set.Ico t₀ t₁) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal (t₁ - t₀) := Real.volume_Ico
        _ = ENNReal.ofReal h := by rw [ht₁]; ring_nf
        _ ≤ ENNReal.ofReal (v - u) := ENNReal.ofReal_le_ofReal hlen
    · push Not at hlen
      let j₀ : ℤ := ⌊(u - t₀) / h⌋
      have hj₀_le : (j₀ : ℝ) * h ≤ u - t₀ := by
        have := mul_le_mul_of_nonneg_right (Int.floor_le ((u - t₀) / h)) hh_pos.le
        rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
      have hj₀_lt : u - t₀ < ((j₀ : ℝ) + 1) * h := by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((u - t₀) / h)) hh_pos
        rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
      have hj_cases : ∀ s ∈ Set.Ico t₀ t₁ ∩ E,
          s ∈ Set.Icc (u - (j₀ : ℝ) * h) (v - (j₀ : ℝ) * h) ∨
          s ∈ Set.Icc (u - ((j₀ : ℝ) + 1) * h) (v - ((j₀ : ℝ) + 1) * h) := by
        intro s ⟨⟨hs_lo, hs_hi⟩, hE⟩
        obtain ⟨j, hj_lo, hj_hi⟩ := hitsGrid1D_iff.mp hE
        have hstep : (j : ℝ) / (2 : ℝ) ^ i = (j : ℝ) * h := by dsimp [h]; ring
        rw [hstep] at hj_lo hj_hi
        have hge : j₀ ≤ j := by
          by_contra hlt; push Not at hlt
          have hle_j : (j : ℝ) ≤ (j₀ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        have hle : j ≤ j₀ + 1 := by
          by_contra hgt; push Not at hgt
          have hge_j : (j₀ : ℝ) + 2 ≤ (j : ℝ) := by
            have : j₀ + 2 ≤ j := by omega
            exact_mod_cast this
          nlinarith
        have hj_eq : j = j₀ ∨ j = j₀ + 1 := by omega
        rcases hj_eq with rfl | rfl
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by push_cast at hj_lo ⊢; linarith, by push_cast at hj_hi ⊢; linarith⟩
      by_cases hsplit : v - ((j₀ : ℝ) + 1) * h < t₀
      · have hsub : Set.Ico t₀ t₁ ∩ E ⊆ Set.Icc (u - (j₀ : ℝ) * h) (v - (j₀ : ℝ) * h) := by
          intro s hs
          rcases hj_cases s hs with h0 | h1
          · exact h0
          · linarith [hs.1.1, h1.2]
        calc
          volume (Set.Ico t₀ t₁ ∩ E) ≤ volume (Set.Icc (u - (j₀ : ℝ) * h) (v - (j₀ : ℝ) * h)) :=
            measure_mono hsub
          _ = ENNReal.ofReal ((v - (j₀ : ℝ) * h) - (u - (j₀ : ℝ) * h)) := Real.volume_Icc
          _ = ENNReal.ofReal (v - u) := by ring_nf
      · push Not at hsplit
        have hsub : Set.Ico t₀ t₁ ∩ E ⊆
            Set.Icc t₀ (v - ((j₀ : ℝ) + 1) * h) ∪ Set.Icc (u - (j₀ : ℝ) * h) (t₀ + h) := by
          intro s hs
          rcases hj_cases s hs with h0 | h1
          · exact Or.inr ⟨h0.1, by linarith [hs.1.2, ht₁]⟩
          · exact Or.inl ⟨hs.1.1, h1.2⟩
        calc
          volume (Set.Ico t₀ t₁ ∩ E)
              ≤ volume (Set.Icc t₀ (v - ((j₀ : ℝ) + 1) * h) ∪
                  Set.Icc (u - (j₀ : ℝ) * h) (t₀ + h)) := measure_mono hsub
          _ ≤ volume (Set.Icc t₀ (v - ((j₀ : ℝ) + 1) * h)) +
                volume (Set.Icc (u - (j₀ : ℝ) * h) (t₀ + h)) := measure_union_le _ _
          _ = ENNReal.ofReal (v - ((j₀ : ℝ) + 1) * h - t₀) +
                ENNReal.ofReal (t₀ + h - (u - (j₀ : ℝ) * h)) := by
            rw [Real.volume_Icc, Real.volume_Icc]
          _ = ENNReal.ofReal ((v - ((j₀ : ℝ) + 1) * h - t₀) +
                (t₀ + h - (u - (j₀ : ℝ) * h))) := by
            rw [ENNReal.ofReal_add (by linarith) (by linarith)]
          _ = ENNReal.ofReal (v - u) := by ring_nf
  have hvol_le : volume (Set.Icc (0 : ℝ) 1 ∩ E) ≤ ENNReal.ofReal ((v - u) * (2 : ℝ) ^ i) := by
    calc
      volume (Set.Icc (0 : ℝ) 1 ∩ E)
          ≤ volume ((Set.Ico (0 : ℝ) 1 ∩ E) ∪ {(1 : ℝ)}) := measure_mono hIcc_sub
      _ ≤ volume (Set.Ico (0 : ℝ) 1 ∩ E) + volume {(1 : ℝ)} := measure_union_le _ _
      _ = volume (Set.Ico (0 : ℝ) 1 ∩ E) := by simp
      _ ≤ volume (⋃ r ∈ Finset.range (2 ^ i),
            (Set.Ico ((r : ℝ) * h) (((r : ℝ) + 1) * h) ∩ E)) := measure_mono hcover
      _ ≤ ∑ r ∈ Finset.range (2 ^ i),
            volume (Set.Ico ((r : ℝ) * h) (((r : ℝ) + 1) * h) ∩ E) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Finset.range (2 ^ i), ENNReal.ofReal (v - u) := Finset.sum_le_sum hper_block
      _ = (2 ^ i : ℕ) • ENNReal.ofReal (v - u) := by rw [Finset.sum_const, Finset.card_range]
      _ = ENNReal.ofReal ((v - u) * (2 : ℝ) ^ i) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast; ring_nf
  have hfin : ENNReal.ofReal ((v - u) * (2 : ℝ) ^ i) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    (volume (Set.Icc (0 : ℝ) 1 ∩ E)).toReal
        ≤ (ENNReal.ofReal ((v - u) * (2 : ℝ) ^ i)).toReal := ENNReal.toReal_mono hfin hvol_le
    _ = (v - u) * (2 : ℝ) ^ i := ENNReal.toReal_ofReal (by positivity)
    _ = |a - b| * (2 : ℝ) ^ i := by rw [huv]

private lemma measurableSet_edgeIntersectsLevelGrid {V : Type*}
    (pos : V → EuclideanSpace ℝ (Fin 2)) (i : ℕ) (e : Sym2 V) :
    MeasurableSet {shift : ℝ × ℝ | edgeIntersectsLevelGrid pos i shift e} := by
  induction e using Sym2.ind with | _ u v =>
  have heq : {shift : ℝ × ℝ | edgeIntersectsLevelGrid pos i shift s(u, v)} =
      (Prod.fst ⁻¹' {s : ℝ | hitsGrid1D i s (pos u 0) (pos v 0)}) ∪
      (Prod.snd ⁻¹' {s : ℝ | hitsGrid1D i s (pos u 1) (pos v 1)}) := by
    ext shift
    simp only [Set.mem_ofPred_eq, edgeIntersectsLevelGrid_mk, intersectsLevelGrid_iff,
      Set.mem_union, Set.mem_preimage]
  rw [heq]
  exact ((measurableSet_hitsGrid1D i (pos u 0) (pos v 0)).preimage measurable_fst).union
    ((measurableSet_hitsGrid1D i (pos u 1) (pos v 1)).preimage measurable_snd)

private lemma integrableOn_indicator_const_unitSquare {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (c : ℝ) : IntegrableOn (S.indicator fun _ ↦ c) unitSquare volume := by
  have hfin : volume unitSquare < ⊤ := by
    rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  exact (integrableOn_const hfin.ne).indicator hS

private lemma setIntegral_hitsGrid1D_fst_le (i : ℕ) (a b : ℝ) :
    ∫ shift in unitSquare, ({s : ℝ | hitsGrid1D i s a b}.indicator (fun _ ↦ (1 : ℝ)) shift.1)
      ≤ |a - b| * (2 : ℝ) ^ i := by
  let E : Set ℝ := {s : ℝ | hitsGrid1D i s a b}
  have hmeas : MeasurableSet E := measurableSet_hitsGrid1D i a b
  have hmul : (fun shift : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) shift.1) =
      (fun shift : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) shift.1 * (1 : ℝ)) := by
    ext shift; simp
  rw [unitSquare_eq, hmul, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := E.indicator (fun _ ↦ (1 : ℝ))) (g := fun _ ↦ (1 : ℝ))]
  have h1 : ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    norm_num
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, E.indicator (fun _ ↦ (1 : ℝ)) x =
      (volume (Set.Icc (0 : ℝ) 1 ∩ E)).toReal := by
    rw [MeasureTheory.setIntegral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one, Measure.real]
  rw [h1, mul_one, h2]
  exact volume_hitsGrid1D_inter_Icc_le i a b

private lemma setIntegral_hitsGrid1D_snd_le (i : ℕ) (a b : ℝ) :
    ∫ shift in unitSquare, ({s : ℝ | hitsGrid1D i s a b}.indicator (fun _ ↦ (1 : ℝ)) shift.2)
      ≤ |a - b| * (2 : ℝ) ^ i := by
  let E : Set ℝ := {s : ℝ | hitsGrid1D i s a b}
  have hmeas : MeasurableSet E := measurableSet_hitsGrid1D i a b
  have hmul : (fun shift : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) shift.2) =
      (fun shift : ℝ × ℝ ↦ (1 : ℝ) * E.indicator (fun _ ↦ (1 : ℝ)) shift.2) := by
    ext shift; simp
  rw [unitSquare_eq, hmul, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := E.indicator (fun _ ↦ (1 : ℝ)))]
  have h1 : ∫ _x in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    norm_num
  have h2 : ∫ y in Set.Icc (0 : ℝ) 1, E.indicator (fun _ ↦ (1 : ℝ)) y =
      (volume (Set.Icc (0 : ℝ) 1 ∩ E)).toReal := by
    rw [MeasureTheory.setIntegral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one, Measure.real]
  rw [h1, one_mul, h2]
  exact volume_hitsGrid1D_inter_Icc_le i a b

private lemma integrableOn_finset_sum_local {ι : Type*} (s : Finset ι)
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) unitSquare volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) unitSquare volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_optPrimeLevel {V : Type*} [Fintype V]
    (pos : V → EuclideanSpace ℝ (Fin 2)) (T : SimpleGraph V) (i : ℕ) :
    IntegrableOn (optPrimeLevel pos T i) unitSquare volume := by
  classical
  have heq : optPrimeLevel pos T i = fun shift ↦ ∑ e ∈ T.edgeFinset,
      ({sh : ℝ × ℝ | edgeIntersectsLevelGrid pos i sh e}.indicator
        (fun _ ↦ (1 : ℝ) / (2 : ℝ) ^ i) shift) := by
    ext shift
    rw [optPrimeLevel_eq pos T i shift]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : edgeIntersectsLevelGrid pos i shift e <;> simp [Set.indicator, h]
  rw [heq]
  exact integrableOn_finset_sum_local T.edgeFinset fun e _ ↦
    integrableOn_indicator_const_unitSquare (measurableSet_edgeIntersectsLevelGrid pos i e) _

private lemma integrableOn_optPrime {V : Type*} [Fintype V]
    (pos : V → EuclideanSpace ℝ (Fin 2)) (T : SimpleGraph V) (k : ℕ) :
    IntegrableOn (optPrime pos T k) unitSquare volume := by
  have heq : optPrime pos T k = fun shift ↦ ∑ i ∈ Finset.range (k + 1),
      optPrimeLevel pos T i shift := by
    ext shift; exact optPrime_eq pos T k shift
  rw [heq]
  exact integrableOn_finset_sum_local _ fun i _ ↦ integrableOn_optPrimeLevel pos T i

private lemma discrete_hitsGrid1D_card_le {i k : ℕ} (hik : i ≤ k) (a b : ℝ)
    (s : Finset ℕ) (hs : ∀ m ∈ s, m < 2 ^ k ∧ hitsGrid1D i ((m : ℝ) / (2 : ℝ) ^ k) a b) :
    (s.card : ℝ) ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ k * |a - b| + 1) := by
  let N : ℕ := 2 ^ k
  let M : ℕ := 2 ^ (k - i)
  have hNM : N = 2 ^ i * M := by dsimp [N, M]; rw [← pow_add, Nat.add_sub_of_le hik]
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let u := min a b
  let v := max a b
  have huv : v - u = |a - b| := by
    dsimp only [u, v]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  let Z : Finset ℤ := Finset.Icc ⌈(N : ℝ) * u⌉ ⌊(N : ℝ) * v⌋
  let f : ℕ × ℤ → ℕ := fun p ↦ p.1 * M + (p.2 % (M : ℤ)).toNat
  have hsub : s ⊆ (Finset.range (2 ^ i) ×ˢ Z).image f := by
    intro m hm
    obtain ⟨hm_lt, hhit⟩ := hs m hm
    obtain ⟨j, hj_lo, hj_hi⟩ := hitsGrid1D_iff.mp hhit
    let z : ℤ := (m : ℤ) + j * (M : ℤ)
    have hz_eq : (z : ℝ) = (N : ℝ) * ((m : ℝ) / (N : ℝ) + (j : ℝ) / (2 : ℝ) ^ i) := by
      have hNr : (N : ℝ) = (2 : ℝ) ^ i * (M : ℝ) := by exact_mod_cast hNM
      dsimp only [z]; push_cast
      rw [mul_add, mul_div_cancel₀ _ hN_pos.ne', hNr]
      field_simp
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ k := by dsimp [N]; push_cast; rfl
    have hz_lo : ⌈(N : ℝ) * u⌉ ≤ z := Int.ceil_le.mpr (by
      rw [hz_eq, hN_cast]; exact mul_le_mul_of_nonneg_left hj_lo (by positivity))
    have hz_hi : z ≤ ⌊(N : ℝ) * v⌋ := Int.le_floor.mpr (by
      rw [hz_eq, hN_cast]; exact mul_le_mul_of_nonneg_left hj_hi (by positivity))
    have hz_mem : z ∈ Z := Finset.mem_Icc.mpr ⟨hz_lo, hz_hi⟩
    have hq_lt : m / M < 2 ^ i := by
      rw [Nat.div_lt_iff_lt_mul hM_pos, ← hNM]
      exact hm_lt
    have hmod : (z % (M : ℤ)).toNat = m % M := by
      have h1 : z % (M : ℤ) = ((m % M : ℕ) : ℤ) := by
        dsimp only [z]
        rw [Int.add_mul_emod_self_right, Int.natCast_emod]
      rw [h1, Int.toNat_natCast]
    refine Finset.mem_image.mpr ⟨(m / M, z),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt, hz_mem⟩, ?_⟩
    dsimp only [f]
    rw [hmod, mul_comm, Nat.div_add_mod]
  have hcard_nat : s.card ≤ 2 ^ i * Z.card := by
    calc
      s.card ≤ ((Finset.range (2 ^ i) ×ˢ Z).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (2 ^ i) ×ˢ Z).card := Finset.card_image_le
      _ = 2 ^ i * Z.card := by rw [Finset.card_product, Finset.card_range]
  have hZ_le : (Z.card : ℝ) ≤ (N : ℝ) * |a - b| + 1 := by
    by_cases hle : ⌈(N : ℝ) * u⌉ ≤ ⌊(N : ℝ) * v⌋
    · have hcardZ : (Z.card : ℤ) = ⌊(N : ℝ) * v⌋ + 1 - ⌈(N : ℝ) * u⌉ := by
        dsimp [Z]; rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
      have hcardZ_r : (Z.card : ℝ) = (⌊(N : ℝ) * v⌋ : ℝ) + 1 - (⌈(N : ℝ) * u⌉ : ℝ) := by
        exact_mod_cast hcardZ
      have h1 : (⌊(N : ℝ) * v⌋ : ℝ) ≤ (N : ℝ) * v := Int.floor_le _
      have h2 : (N : ℝ) * u ≤ (⌈(N : ℝ) * u⌉ : ℝ) := Int.le_ceil _
      rw [hcardZ_r, ← huv]
      linarith
    · have hZe : Z = ∅ := Finset.Icc_eq_empty hle
      rw [hZe, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_r : (s.card : ℝ) ≤ (2 : ℝ) ^ i * (Z.card : ℝ) := by
    exact_mod_cast hcard_nat
  calc
    (s.card : ℝ) ≤ (2 : ℝ) ^ i * (Z.card : ℝ) := hcard_r
    _ ≤ (2 : ℝ) ^ i * ((N : ℝ) * |a - b| + 1) :=
      mul_le_mul_of_nonneg_left hZ_le (by positivity)
    _ = (2 : ℝ) ^ i * ((2 : ℝ) ^ k * |a - b| + 1) := by simp [N]

private lemma clog_two_bounds {n : ℕ} (hn : 2 ≤ n) :
    let k := Nat.clog 2 n
    1 ≤ k ∧ n ≤ 2 ^ k ∧ 2 ^ k < 2 * n ∧
      (1 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      ((k : ℝ) + 1) ≤ 3 * Real.logb 2 (n : ℝ) := by
  intro k
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    have hle : n ≤ 2 ^ 0 := hk0 ▸ Nat.le_pow_clog (by decide) n
    omega
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hpred_lt : 2 ^ (k - 1) < n := by
    have hlt : k - 1 < k := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt
  have hpow_lt : 2 ^ k < 2 * n := by
    have heq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hk_lt_log : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (k - 1)) < Real.logb 2 (n : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hpred_lt)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hk_cast] at hk_lt_log
  exact ⟨hk_pos, hn_le, hpow_lt, hlog_ge_one, by linarith⟩

end Helpers

/-! ### Lemma 3: Continuous Expected Surrogate Weight -/

section ContinuousExpectation

variable {V : Type*}

/-- Per-level expectation bound (`main.tex:345`):
$\mathbb{E}[\mathrm{OPT}'_i] \le \sqrt{2}\,|T|$ for every finite geometric graph $T$ and every
level $i \ge 0$. -/
theorem expected_optPrimeLevel_le [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (i : ℕ) :
    ∫ shift in unitSquare, optPrimeLevel pos T i shift ≤ Real.sqrt 2 * graphWeight pos T := by
  classical
  have hpoint : optPrimeLevel pos T i = fun shift ↦ ∑ e ∈ T.edgeFinset,
      ({sh : ℝ × ℝ | edgeIntersectsLevelGrid pos i sh e}.indicator
        (fun _ ↦ (1 : ℝ) / (2 : ℝ) ^ i) shift) := by
    ext shift
    rw [optPrimeLevel_eq pos T i shift]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : edgeIntersectsLevelGrid pos i shift e <;> simp [Set.indicator, h]
  rw [hpoint, MeasureTheory.integral_finsetSum T.edgeFinset (fun e _ ↦
    integrableOn_indicator_const_unitSquare (measurableSet_edgeIntersectsLevelGrid pos i e) _),
    graphWeight_eq_sum pos T, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [edgeLength_mk]
  let Ex : Set ℝ := {s : ℝ | hitsGrid1D i s (pos u 0) (pos v 0)}
  let Ey : Set ℝ := {s : ℝ | hitsGrid1D i s (pos u 1) (pos v 1)}
  have hEx_m : MeasurableSet Ex := measurableSet_hitsGrid1D i (pos u 0) (pos v 0)
  have hEy_m : MeasurableSet Ey := measurableSet_hitsGrid1D i (pos u 1) (pos v 1)
  let c : ℝ := (1 : ℝ) / (2 : ℝ) ^ i
  have hc_nn : 0 ≤ c := by positivity
  have hle_pt : ∀ shift : ℝ × ℝ,
      ({sh : ℝ × ℝ | edgeIntersectsLevelGrid pos i sh s(u, v)}.indicator (fun _ ↦ c) shift) ≤
      c * (Ex.indicator (fun _ ↦ (1 : ℝ)) shift.1 + Ey.indicator (fun _ ↦ (1 : ℝ)) shift.2) := by
    intro shift
    by_cases hx : shift.1 ∈ Ex <;> by_cases hy : shift.2 ∈ Ey <;>
      simp only [Set.indicator, Set.mem_ofPred_eq, edgeIntersectsLevelGrid_mk,
        intersectsLevelGrid_iff, Ex, Ey] at hx hy ⊢
    · simp [hx, hy]; linarith
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  have hint_lhs : IntegrableOn
      ({sh : ℝ × ℝ | edgeIntersectsLevelGrid pos i sh s(u, v)}.indicator fun _ ↦ c)
      unitSquare volume :=
    integrableOn_indicator_const_unitSquare (measurableSet_edgeIntersectsLevelGrid pos i s(u, v)) c
  have hint_x : IntegrableOn (fun shift : ℝ × ℝ ↦ Ex.indicator (fun _ ↦ (1 : ℝ)) shift.1)
      unitSquare volume := by
    have heq : (fun shift : ℝ × ℝ ↦ Ex.indicator (fun _ ↦ (1 : ℝ)) shift.1) =
        (Prod.fst ⁻¹' Ex).indicator (fun _ ↦ (1 : ℝ)) := by
      ext shift; by_cases h : shift.1 ∈ Ex <;> simp [Set.indicator, h]
    rw [heq]
    exact integrableOn_indicator_const_unitSquare (hEx_m.preimage measurable_fst) 1
  have hint_y : IntegrableOn (fun shift : ℝ × ℝ ↦ Ey.indicator (fun _ ↦ (1 : ℝ)) shift.2)
      unitSquare volume := by
    have heq : (fun shift : ℝ × ℝ ↦ Ey.indicator (fun _ ↦ (1 : ℝ)) shift.2) =
        (Prod.snd ⁻¹' Ey).indicator (fun _ ↦ (1 : ℝ)) := by
      ext shift; by_cases h : shift.2 ∈ Ey <;> simp [Set.indicator, h]
    rw [heq]
    exact integrableOn_indicator_const_unitSquare (hEy_m.preimage measurable_snd) 1
  have hint_rhs : IntegrableOn
      (fun shift : ℝ × ℝ ↦ c * (Ex.indicator (fun _ ↦ (1 : ℝ)) shift.1 +
        Ey.indicator (fun _ ↦ (1 : ℝ)) shift.2)) unitSquare volume :=
    (hint_x.add hint_y).const_mul c
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs
    (measurableSet_Icc.prod measurableSet_Icc) (fun shift _ ↦ hle_pt shift)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_x hint_y] at hmono
  have hbx := setIntegral_hitsGrid1D_fst_le i (pos u 0) (pos v 0)
  have hby := setIntegral_hitsGrid1D_snd_le i (pos u 1) (pos v 1)
  have hdist := abs_add_abs_le_sqrt_two_mul_dist (pos u) (pos v)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  calc
    ∫ shift in unitSquare,
        ({sh : ℝ × ℝ | edgeIntersectsLevelGrid pos i sh s(u, v)}.indicator (fun _ ↦ c) shift)
        ≤ c * ((∫ shift in unitSquare, Ex.indicator (fun _ ↦ (1 : ℝ)) shift.1) +
            (∫ shift in unitSquare, Ey.indicator (fun _ ↦ (1 : ℝ)) shift.2)) := hmono
    _ ≤ c * (|pos u 0 - pos v 0| * (2 : ℝ) ^ i + |pos u 1 - pos v 1| * (2 : ℝ) ^ i) :=
      mul_le_mul_of_nonneg_left (add_le_add hbx hby) hc_nn
    _ = |pos u 0 - pos v 0| + |pos u 1 - pos v 1| := by dsimp [c]; field_simp [hpow_pos.ne']
    _ ≤ Real.sqrt 2 * dist (pos u) (pos v) := hdist

/-- **Lemma 3 (`\label{opt-lemma-logn}`, `main.tex:326-346`, general depth `k`)**:
Under the continuous uniform random shift on $[0, 1]^2$,
$$\mathbb{E}[\mathrm{OPT}'] \le \sqrt{2}(k + 1)\,|T|.$$
-/
theorem expected_optPrime_le [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (k : ℕ) :
    ∫ shift in unitSquare, optPrime pos T k shift ≤
      Real.sqrt 2 * ((k : ℝ) + 1) * graphWeight pos T := by
  have heq : optPrime pos T k = fun shift ↦ ∑ i ∈ Finset.range (k + 1),
      optPrimeLevel pos T i shift := by
    ext shift; exact optPrime_eq pos T k shift
  rw [heq, MeasureTheory.integral_finsetSum _ fun i _ ↦ integrableOn_optPrimeLevel pos T i]
  calc
    ∑ i ∈ Finset.range (k + 1), ∫ shift in unitSquare, optPrimeLevel pos T i shift
        ≤ ∑ _i ∈ Finset.range (k + 1), (Real.sqrt 2 * graphWeight pos T) :=
      Finset.sum_le_sum fun i _ ↦ expected_optPrimeLevel_le pos T i
    _ = ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2 * graphWeight pos T) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = Real.sqrt 2 * ((k : ℝ) + 1) * graphWeight pos T := by push_cast; ring

/-- **Lemma 3 (`\label{opt-lemma-logn}`, `main.tex:328`, exact $n = 2^k$ form)**:
When $n = |V| = 2^k$, $\mathbb{E}[\mathrm{OPT}'] \le \sqrt{2}(1 + \log_2 n)\,|T|$. -/
theorem expected_optPrime_le_logb [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) {k : ℕ} (hn : Fintype.card V = 2 ^ k) :
    ∫ shift in unitSquare, optPrime pos T k shift ≤
      Real.sqrt 2 * (1 + Real.logb 2 (Fintype.card V)) * graphWeight pos T := by
  have hlog : Real.logb 2 (Fintype.card V : ℝ) = (k : ℝ) := by
    rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  rw [hlog, add_comm]
  exact expected_optPrime_le pos T k

end ContinuousExpectation

/-! ### Lemma 4: Discrete Expected Surrogate Weight -/

section DiscreteExpectation

variable {V : Type*}

/-- Per-level discrete expectation bound (`main.tex:407`):
for $N = 2^k \ge |V|$, $i \le k$, normalized `pos`, and any spanning tree $T$,
$$\frac{1}{N^2}\sum_{p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N}
  \mathrm{OPT}'_i(p / N) \le (\sqrt{2} + 2)\,|T|.$$
-/
theorem discreteAverage_optPrimeLevel_le [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    {T : SimpleGraph V} (hnorm : IsNormalizedPos pos) (hT : T.IsTree)
    {i k : ℕ} (hik : i ≤ k) (hk : Fintype.card V ≤ 2 ^ k) :
    ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) *
        ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrimeLevel pos T i (discreteShift (2 ^ k) p) ≤
      (Real.sqrt 2 + 2) * graphWeight pos T := by
  classical
  let N : ℕ := 2 ^ k
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hpow_i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hswap : ∑ p : Fin N × Fin N, optPrimeLevel pos T i (discreteShift N p) =
      ∑ e ∈ T.edgeFinset, ∑ p : Fin N × Fin N,
        (if edgeIntersectsLevelGrid pos i (discreteShift N p) e then
          (1 : ℝ) / (2 : ℝ) ^ i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ optPrimeLevel_eq pos T i (discreteShift N p)
  rw [hswap, Finset.mul_sum]
  have hedge : ∀ e ∈ T.edgeFinset,
      ((1 : ℝ) / (N : ℝ) ^ 2) *
        ∑ p : Fin N × Fin N,
          (if edgeIntersectsLevelGrid pos i (discreteShift N p) e then
            (1 : ℝ) / (2 : ℝ) ^ i else 0) ≤
        Real.sqrt 2 * edgeLength pos e + 2 / (N : ℝ) := by
    intro e _
    induction e using Sym2.ind with | _ u v =>
    rw [edgeLength_mk]
    let Px : Fin N → Prop := fun r ↦ hitsGrid1D i ((r.1 : ℝ) / (N : ℝ)) (pos u 0) (pos v 0)
    let Py : Fin N → Prop := fun s ↦ hitsGrid1D i ((s.1 : ℝ) / (N : ℝ)) (pos u 1) (pos v 1)
    let c : ℝ := (1 : ℝ) / (2 : ℝ) ^ i
    have hc_nn : 0 ≤ c := by positivity
    have hle_sum : ∑ p : Fin N × Fin N,
          (if edgeIntersectsLevelGrid pos i (discreteShift N p) s(u, v) then c else 0) ≤
        ∑ p : Fin N × Fin N, ((if Px p.1 then c else 0) + (if Py p.2 then c else 0)) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [edgeIntersectsLevelGrid_mk, intersectsLevelGrid_iff, discreteShift_eq]
      by_cases hx : Px p.1 <;> by_cases hy : Py p.2 <;> simp only [Px, Py] at hx hy ⊢
      · simp [hx, hy]; linarith
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have hsplit : ∑ p : Fin N × Fin N, ((if Px p.1 then c else 0) + (if Py p.2 then c else 0)) =
        (N : ℝ) * (((Finset.univ.filter Px).card : ℝ) * c +
          ((Finset.univ.filter Py).card : ℝ) * c) := by
      have hx_sum : ∑ p : Fin N × Fin N, (if Px p.1 then c else 0) =
          (N : ℝ) * (((Finset.univ.filter Px).card : ℝ) * c) := by
        rw [Fintype.sum_prod_type]
        calc
          ∑ x : Fin N, ∑ _ : Fin N, (if Px x then c else 0)
              = ∑ x : Fin N, (N : ℝ) * (if Px x then c else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (N : ℝ) * (((Finset.univ.filter Px).card : ℝ) * c) := by
                rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hy_sum : ∑ p : Fin N × Fin N, (if Py p.2 then c else 0) =
          (N : ℝ) * (((Finset.univ.filter Py).card : ℝ) * c) := by
        rw [Fintype.sum_prod_type_right]
        calc
          ∑ y : Fin N, ∑ _ : Fin N, (if Py y then c else 0)
              = ∑ y : Fin N, (N : ℝ) * (if Py y then c else 0) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (N : ℝ) * (((Finset.univ.filter Py).card : ℝ) * c) := by
                rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, hx_sum, hy_sum, mul_add]
    have hcard_x : ((Finset.univ.filter Px).card : ℝ) ≤
        (2 : ℝ) ^ i * ((N : ℝ) * |pos u 0 - pos v 0| + 1) := by
      have hbij : (Finset.univ.filter Px).card =
          ((Finset.range N).filter fun m : ℕ ↦
            hitsGrid1D i ((m : ℝ) / (N : ℝ)) (pos u 0) (pos v 0)).card := by
        refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.2, (Finset.mem_filter.mp hr).2⟩
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro m hm
          obtain ⟨hm_lt, hmP⟩ := Finset.mem_filter.mp hm
          exact ⟨⟨m, Finset.mem_range.mp hm_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmP⟩, rfl⟩
      rw [hbij]
      simpa [N] using discrete_hitsGrid1D_card_le hik (pos u 0) (pos v 0) _ (fun m hm ↦ by
        obtain ⟨hm_lt, hmP⟩ := Finset.mem_filter.mp hm
        exact ⟨Finset.mem_range.mp hm_lt, by simpa [N] using hmP⟩)
    have hcard_y : ((Finset.univ.filter Py).card : ℝ) ≤
        (2 : ℝ) ^ i * ((N : ℝ) * |pos u 1 - pos v 1| + 1) := by
      have hbij : (Finset.univ.filter Py).card =
          ((Finset.range N).filter fun m : ℕ ↦
            hitsGrid1D i ((m : ℝ) / (N : ℝ)) (pos u 1) (pos v 1)).card := by
        refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.2, (Finset.mem_filter.mp hs).2⟩
        · intro s₁ _ s₂ _ h; exact Fin.ext h
        · intro m hm
          obtain ⟨hm_lt, hmP⟩ := Finset.mem_filter.mp hm
          exact ⟨⟨m, Finset.mem_range.mp hm_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmP⟩, rfl⟩
      rw [hbij]
      simpa [N] using discrete_hitsGrid1D_card_le hik (pos u 1) (pos v 1) _ (fun m hm ↦ by
        obtain ⟨hm_lt, hmP⟩ := Finset.mem_filter.mp hm
        exact ⟨Finset.mem_range.mp hm_lt, by simpa [N] using hmP⟩)
    have hxc : ((Finset.univ.filter Px).card : ℝ) * c ≤ (N : ℝ) * |pos u 0 - pos v 0| + 1 := by
      calc
        ((Finset.univ.filter Px).card : ℝ) * c
            ≤ (2 : ℝ) ^ i * ((N : ℝ) * |pos u 0 - pos v 0| + 1) * c :=
          mul_le_mul_of_nonneg_right hcard_x hc_nn
        _ = (N : ℝ) * |pos u 0 - pos v 0| + 1 := by dsimp [c]; field_simp [hpow_i.ne']
    have hyc : ((Finset.univ.filter Py).card : ℝ) * c ≤ (N : ℝ) * |pos u 1 - pos v 1| + 1 := by
      calc
        ((Finset.univ.filter Py).card : ℝ) * c
            ≤ (2 : ℝ) ^ i * ((N : ℝ) * |pos u 1 - pos v 1| + 1) * c :=
          mul_le_mul_of_nonneg_right hcard_y hc_nn
        _ = (N : ℝ) * |pos u 1 - pos v 1| + 1 := by dsimp [c]; field_simp [hpow_i.ne']
    have hdist := abs_add_abs_le_sqrt_two_mul_dist (pos u) (pos v)
    calc
      ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N,
            (if edgeIntersectsLevelGrid pos i (discreteShift N p) s(u, v) then c else 0)
          ≤ ((1 : ℝ) / (N : ℝ) ^ 2) *
              ((N : ℝ) * (((Finset.univ.filter Px).card : ℝ) * c +
                ((Finset.univ.filter Py).card : ℝ) * c)) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ ≤ ((1 : ℝ) / (N : ℝ) ^ 2) *
            ((N : ℝ) * (((N : ℝ) * |pos u 0 - pos v 0| + 1) +
              ((N : ℝ) * |pos u 1 - pos v 1| + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (add_le_add hxc hyc) hN_pos.le
      _ = |pos u 0 - pos v 0| + |pos u 1 - pos v 1| + 2 / (N : ℝ) := by
            field_simp [hN_pos.ne']; ring
      _ ≤ Real.sqrt 2 * dist (pos u) (pos v) + 2 / (N : ℝ) := by linarith
  have hcard_le : T.edgeFinset.card ≤ N := by
    have h1 := hT.card_edgeFinset
    dsimp [N]; omega
  have hcard_r : (T.edgeFinset.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le
  have hopt_ge_one : (1 : ℝ) ≤ graphWeight pos T :=
    one_le_graphWeight_of_isNormalizedPos hnorm hT.connected
  calc
    ∑ e ∈ T.edgeFinset, ((1 : ℝ) / (N : ℝ) ^ 2) *
          ∑ p : Fin N × Fin N,
            (if edgeIntersectsLevelGrid pos i (discreteShift N p) e then
              (1 : ℝ) / (2 : ℝ) ^ i else 0)
        ≤ ∑ e ∈ T.edgeFinset, (Real.sqrt 2 * edgeLength pos e + 2 / (N : ℝ)) :=
      Finset.sum_le_sum hedge
    _ = Real.sqrt 2 * (∑ e ∈ T.edgeFinset, edgeLength pos e) +
          (T.edgeFinset.card : ℝ) * (2 / (N : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt 2 * graphWeight pos T + (T.edgeFinset.card : ℝ) * (2 / (N : ℝ)) := by
      rw [graphWeight_eq_sum pos T]
    _ ≤ Real.sqrt 2 * graphWeight pos T + (N : ℝ) * (2 / (N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hcard_r (show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity)
      linarith
    _ = Real.sqrt 2 * graphWeight pos T + 2 := by field_simp [hN_pos.ne']
    _ ≤ (Real.sqrt 2 + 2) * graphWeight pos T := by nlinarith

/-- **Lemma 4 (`\label{opt-lemma-discrete}`, `main.tex:382-408`, general depth `k`)**:
Under the discrete uniform random shift on $\mathrm{Fin}\,N \times \mathrm{Fin}\,N$ with
$N = 2^k \ge |V|$,
$$\mathbb{E}[\mathrm{OPT}'] \le (\sqrt{2} + 2)(k + 1)\,|T|.$$
-/
theorem discreteAverage_optPrime_le [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    {T : SimpleGraph V} (hnorm : IsNormalizedPos pos) (hT : T.IsTree)
    {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k) :
    ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) *
        ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrime pos T k (discreteShift (2 ^ k) p) ≤
      (Real.sqrt 2 + 2) * ((k : ℝ) + 1) * graphWeight pos T := by
  have hswap : ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrime pos T k (discreteShift (2 ^ k) p) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrimeLevel pos T i (discreteShift (2 ^ k) p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ optPrime_eq pos T k _
  rw [hswap, Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range (k + 1), ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) *
          ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrimeLevel pos T i (discreteShift (2 ^ k) p)
        ≤ ∑ _i ∈ Finset.range (k + 1), ((Real.sqrt 2 + 2) * graphWeight pos T) := by
      refine Finset.sum_le_sum fun i hi ↦
        discreteAverage_optPrimeLevel_le hnorm hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk
    _ = ((k + 1 : ℕ) : ℝ) * ((Real.sqrt 2 + 2) * graphWeight pos T) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (Real.sqrt 2 + 2) * ((k : ℝ) + 1) * graphWeight pos T := by push_cast; ring

/-- **Lemma 4 (`\label{opt-lemma-discrete}`, `main.tex:385`, exact $n = 2^k$ form)**:
When $n = |V| = 2^k$,
$\mathbb{E}[\mathrm{OPT}'] \le (\sqrt{2} + 2)(1 + \log_2 n)\,|T|$. -/
theorem discreteAverage_optPrime_le_logb [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    {T : SimpleGraph V} (hnorm : IsNormalizedPos pos) (hT : T.IsTree)
    {k : ℕ} (hn : Fintype.card V = 2 ^ k) :
    ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) *
        ∑ p : Fin (2 ^ k) × Fin (2 ^ k), optPrime pos T k (discreteShift (2 ^ k) p) ≤
      (Real.sqrt 2 + 2) * (1 + Real.logb 2 (Fintype.card V)) * graphWeight pos T := by
  have hlog : Real.logb 2 (Fintype.card V : ℝ) = (k : ℝ) := by
    rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  rw [hlog, add_comm (1 : ℝ)]
  exact discreteAverage_optPrime_le hnorm hT (le_of_eq hn)

end DiscreteExpectation

/-! ### Theorem 1: Continuous, Discrete, Derandomized, and Multi-Color Approximation -/

section Theorem1

variable {V κ : Type*}

/-- **Theorem 1 — Continuous Randomized Algorithm (general multi-color §2.2–2.3 & §2.5,
`main.tex:209-212, 372, 414-417`)**:
For every finite planar point set in general position with at least two colors, there is a
measurable family of plane properly colored spanning trees indexed by shifts
$(x, y) \in [0, 1]^2$ whose expected weight is at most $14 \log_2 n$ times the weight of any
properly colored spanning tree $T_{\mathrm{opt}}$. -/
theorem randomized_quadtree_approx_proper [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasTwoColors c) :
    ∃ T : ℝ × ℝ → SimpleGraph V,
      (∀ shift ∈ unitSquare, IsPlaneProperSpanningTree pos c (T shift)) ∧
      Measurable (fun shift ↦ graphWeight pos (T shift)) ∧
      ∀ T_opt : SimpleGraph V, IsProperSpanningTree c T_opt →
        ∫ shift in unitSquare, graphWeight pos (T shift) ≤
          14 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt := by
  have hn : 2 ≤ Fintype.card V := hcol.two_le_card
  obtain ⟨v₀, a, ha_pos, hnorm⟩ := exists_normalizePoints hn hp
  let pos' : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ v₀ + a • pos v
  have hp' : EuclideanSpace.InGeneralPosition pos' :=
    (inGeneralPosition_add_smul_iff pos v₀ ha_pos.ne').mpr hp
  let k : ℕ := Nat.clog 2 (Fintype.card V)
  obtain ⟨_, hn_le, _, hlog_ge_one, hk_le⟩ := clog_two_bounds hn
  let T : ℝ × ℝ → SimpleGraph V := quadtreeTree pos' c k
  have hwt_rel : ∀ G : SimpleGraph V, graphWeight pos' G = a * graphWeight pos G := fun G ↦ by
    dsimp [pos']
    rw [graphWeight_add_smul, abs_of_pos ha_pos]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro shift hshift
    have hT' := isPlaneProperSpanningTree_quadtreeTree hnorm hp' hcol k hshift.1 hshift.2
    have hparts := isPlaneProperSpanningTree_iff.mp hT'
    exact isPlaneProperSpanningTree_iff.mpr
      ⟨hparts.1, (isPlane_add_smul_iff pos v₀ ha_pos.ne' (T shift)).mp hparts.2⟩
  · have hm' : Measurable (fun shift ↦ graphWeight pos' (T shift)) :=
      measurable_graphWeight_quadtreeTree pos' c k
    have heq : (fun shift ↦ graphWeight pos (T shift)) =
        fun shift ↦ (1 / a) * graphWeight pos' (T shift) := by
      ext shift; rw [hwt_rel]; field_simp [ha_pos.ne']
    rw [heq]
    exact hm'.const_mul (1 / a)
  · intro T_opt hT_opt
    have hT_int' : IntegrableOn (fun shift ↦ graphWeight pos' (T shift)) unitSquare volume := by
      have hm' := measurable_graphWeight_quadtreeTree pos' c k
      have hfin : volume unitSquare < ⊤ := by
        rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        simp
      refine Integrable.mono' (integrableOn_const (C := graphWeight pos' ⊤) hfin.ne)
        hm'.aestronglyMeasurable (ae_of_all _ fun shift ↦ ?_)
      rw [Real.norm_of_nonneg (graphWeight_nonneg pos' (T shift))]
      exact graphWeight_mono pos' le_top
    have hrhs_int : IntegrableOn
        (fun shift ↦ Real.sqrt 2 * graphWeight pos' T_opt +
          2 * Real.sqrt 2 * optPrime pos' T_opt k shift) unitSquare volume := by
      have hfin : volume unitSquare < ⊤ := by
        rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        simp
      exact (integrableOn_const hfin.ne).add ((integrableOn_optPrime pos' T_opt k).const_mul _)
    have hmono := MeasureTheory.setIntegral_mono_on hT_int' hrhs_int
      (measurableSet_Icc.prod measurableSet_Icc) fun shift hshift ↦
        graphWeight_quadtreeTree_le_tight hnorm hp' hcol hn_le hshift.1 hshift.2 hT_opt
    have hvol_unit : (volume unitSquare).toReal = 1 := by
      rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num
    have hfin : volume unitSquare < ⊤ := by
      rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      simp
    rw [MeasureTheory.integral_add (integrableOn_const hfin.ne)
        ((integrableOn_optPrime pos' T_opt k).const_mul _),
      MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_unit, one_mul,
      MeasureTheory.integral_const_mul] at hmono
    have hexp := expected_optPrime_le pos' T_opt k
    have hsq2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hsq2_le : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hsq2_nn]
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hopt_nn : 0 ≤ graphWeight pos' T_opt := graphWeight_nonneg pos' T_opt
    have hbound' : ∫ shift in unitSquare, graphWeight pos' (T shift) ≤
        14 * Real.logb 2 (Fintype.card V) * graphWeight pos' T_opt := by
      have h1 : ∫ shift in unitSquare, graphWeight pos' (T shift) ≤
          (Real.sqrt 2 + 4 * ((k : ℝ) + 1)) * graphWeight pos' T_opt := by
        have hmul := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 2 * Real.sqrt 2 by positivity)
        have halg : 2 * Real.sqrt 2 * (Real.sqrt 2 * ((k : ℝ) + 1) * graphWeight pos' T_opt) =
            4 * ((k : ℝ) + 1) * graphWeight pos' T_opt := by
          calc
            2 * Real.sqrt 2 * (Real.sqrt 2 * ((k : ℝ) + 1) * graphWeight pos' T_opt)
                = 2 * (Real.sqrt 2 * Real.sqrt 2) * (((k : ℝ) + 1) * graphWeight pos' T_opt) := by
              ring
            _ = 4 * ((k : ℝ) + 1) * graphWeight pos' T_opt := by rw [hsq2_sq]; ring
        linarith
      have hcoeff : Real.sqrt 2 + 4 * ((k : ℝ) + 1) ≤ 14 * Real.logb 2 (Fintype.card V) := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hopt_nn)
    have hint_scale : ∫ shift in unitSquare, graphWeight pos' (T shift) =
        a * ∫ shift in unitSquare, graphWeight pos (T shift) := by
      have heq : (fun shift ↦ graphWeight pos' (T shift)) =
          fun shift ↦ a * graphWeight pos (T shift) := by ext shift; exact hwt_rel (T shift)
      rw [heq, MeasureTheory.integral_const_mul]
    rw [hint_scale, hwt_rel T_opt] at hbound'
    have hbound'' : a * ∫ shift in unitSquare, graphWeight pos (T shift) ≤
        a * (14 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt) := by linarith
    exact le_of_mul_le_mul_left hbound'' ha_pos

/-- **Theorem 1 — Discrete Randomized Algorithm over $N^2 < 4n^2$ Shifts (§2.4 & §2.5,
`main.tex:380-408, 414-417`)**:
For every finite planar point set of size $n \ge 2$ in general position with at least two colors,
letting $N = 2^{\lceil \log_2 n \rceil}$ (so $N^2 < 4n^2$), there is a family of $N^2$ plane
properly colored spanning trees whose average weight is at most $31 \log_2 n$ times the weight of
any properly colored spanning tree $T_{\mathrm{opt}}$. -/
theorem discrete_quadtree_approx_proper [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasTwoColors c) :
    let N : ℕ := 2 ^ Nat.clog 2 (Fintype.card V)
    N * N < 4 * (Fintype.card V) ^ 2 ∧
      ∃ T : Fin N × Fin N → SimpleGraph V,
        (∀ p, IsPlaneProperSpanningTree pos c (T p)) ∧
        ∀ T_opt : SimpleGraph V, IsProperSpanningTree c T_opt →
          ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos (T p) ≤
            31 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt := by
  intro N
  have hn : 2 ≤ Fintype.card V := hcol.two_le_card
  let k : ℕ := Nat.clog 2 (Fintype.card V)
  obtain ⟨_, hn_le, hN_lt, hlog_ge_one, hk_le⟩ := clog_two_bounds hn
  have hN_sq : N * N < 4 * (Fintype.card V) ^ 2 := by
    dsimp [N, k] at hN_lt ⊢
    nlinarith
  obtain ⟨v₀, a, ha_pos, hnorm⟩ := exists_normalizePoints hn hp
  let pos' : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ v₀ + a • pos v
  have hp' : EuclideanSpace.InGeneralPosition pos' :=
    (inGeneralPosition_add_smul_iff pos v₀ ha_pos.ne').mpr hp
  have hwt_rel : ∀ G : SimpleGraph V, graphWeight pos' G = a * graphWeight pos G := fun G ↦ by
    dsimp [pos']
    rw [graphWeight_add_smul, abs_of_pos ha_pos]
  let T : Fin N × Fin N → SimpleGraph V := fun p ↦ quadtreeTree pos' c k (discreteShift N p)
  have hshift_mem : ∀ p : Fin N × Fin N,
      (discreteShift N p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (discreteShift N p).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    rw [discreteShift_eq]
    refine ⟨⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast p.1.2.le)⟩,
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast p.2.2.le)⟩⟩
  refine ⟨hN_sq, T, ?_, ?_⟩
  · intro p
    have hT' := isPlaneProperSpanningTree_quadtreeTree hnorm hp' hcol k
      (hshift_mem p).1 (hshift_mem p).2
    have hparts := isPlaneProperSpanningTree_iff.mp hT'
    exact isPlaneProperSpanningTree_iff.mpr
      ⟨hparts.1, (isPlane_add_smul_iff pos v₀ ha_pos.ne' (T p)).mp hparts.2⟩
  · intro T_opt hT_opt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    have hsum_le : ∑ p : Fin N × Fin N, graphWeight pos' (T p) ≤
        ∑ p : Fin N × Fin N, (Real.sqrt 2 * graphWeight pos' T_opt +
          2 * Real.sqrt 2 * optPrime pos' T_opt k (discreteShift N p)) :=
      Finset.sum_le_sum fun p _ ↦
        graphWeight_quadtreeTree_le_tight hnorm hp' hcol hn_le
          (hshift_mem p).1 (hshift_mem p).2 hT_opt
    have havg' : ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos' (T p) ≤
        Real.sqrt 2 * graphWeight pos' T_opt +
          2 * Real.sqrt 2 *
            (((1 : ℝ) / (N : ℝ) ^ 2) *
              ∑ p : Fin N × Fin N, optPrime pos' T_opt k (discreteShift N p)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity)
      have hcard : (Fintype.card (Fin N × Fin N) : ℝ) = (N : ℝ) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have h2 : ((1 : ℝ) / (N : ℝ) ^ 2) *
            ∑ p : Fin N × Fin N, (Real.sqrt 2 * graphWeight pos' T_opt +
              2 * Real.sqrt 2 * optPrime pos' T_opt k (discreteShift N p)) =
          Real.sqrt 2 * graphWeight pos' T_opt +
            2 * Real.sqrt 2 *
              (((1 : ℝ) / (N : ℝ) ^ 2) *
                ∑ p : Fin N × Fin N, optPrime pos' T_opt k (discreteShift N p)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          ← Finset.mul_sum]
        field_simp [hN_pos.ne']
      linarith
    have hdisc := discreteAverage_optPrime_le hnorm hT_opt.isTree hn_le
    have hsq2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hsq2_le : Real.sqrt 2 ≤ 142 / 100 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hopt_nn : 0 ≤ graphWeight pos' T_opt := graphWeight_nonneg pos' T_opt
    have hbound' : ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos' (T p) ≤
        31 * Real.logb 2 (Fintype.card V) * graphWeight pos' T_opt := by
      have hmul := mul_le_mul_of_nonneg_left hdisc (show (0 : ℝ) ≤ 2 * Real.sqrt 2 by positivity)
      have halg : 2 * Real.sqrt 2 *
            ((Real.sqrt 2 + 2) * ((k : ℝ) + 1) * graphWeight pos' T_opt) =
          (4 + 4 * Real.sqrt 2) * ((k : ℝ) + 1) * graphWeight pos' T_opt := by
        calc
          2 * Real.sqrt 2 * ((Real.sqrt 2 + 2) * ((k : ℝ) + 1) * graphWeight pos' T_opt)
              = (2 * (Real.sqrt 2 * Real.sqrt 2) + 4 * Real.sqrt 2) *
                  (((k : ℝ) + 1) * graphWeight pos' T_opt) := by ring
          _ = (4 + 4 * Real.sqrt 2) * ((k : ℝ) + 1) * graphWeight pos' T_opt := by
            rw [hsq2_sq]; ring
      have h1 : ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos' (T p) ≤
          (Real.sqrt 2 + (4 + 4 * Real.sqrt 2) * ((k : ℝ) + 1)) * graphWeight pos' T_opt := by
        have hdisc' : ((1 : ℝ) / (N : ℝ) ^ 2) *
              ∑ p : Fin N × Fin N, optPrime pos' T_opt k (discreteShift N p) ≤
            (Real.sqrt 2 + 2) * ((k : ℝ) + 1) * graphWeight pos' T_opt := by
          simpa [N, k] using hdisc
        have hmul' := mul_le_mul_of_nonneg_left hdisc'
          (show (0 : ℝ) ≤ 2 * Real.sqrt 2 by positivity)
        linarith
      have hcoeff : Real.sqrt 2 + (4 + 4 * Real.sqrt 2) * ((k : ℝ) + 1) ≤
          31 * Real.logb 2 (Fintype.card V) := by
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hopt_nn)
    have hsum_scale : ∑ p : Fin N × Fin N, graphWeight pos' (T p) =
        a * ∑ p : Fin N × Fin N, graphWeight pos (T p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ hwt_rel (T p)
    rw [hsum_scale, hwt_rel T_opt] at hbound'
    have hbound'' : a * (((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos (T p)) ≤
        a * (31 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt) := by linarith
    exact le_of_mul_le_mul_left hbound'' ha_pos

/-- **Theorem 1 — Derandomized Deterministic Approximation (multi-color §2.4 & §2.5,
`main.tex:209-212, 380, 414-417`)**:
For every finite planar point set of size $n \ge 2$ in general position with at least two colors,
taking the shortest tree over the $N^2 < 4n^2$ discrete shifts yields a plane properly colored
spanning tree of weight at most $31 \log_2 n$ times the weight of any properly colored spanning
tree $T_{\mathrm{opt}}$. -/
theorem exists_log_approx_planeProperSpanningTree [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasTwoColors c) :
    ∃ T : SimpleGraph V,
      IsPlaneProperSpanningTree pos c T ∧
      ∀ T_opt : SimpleGraph V, IsProperSpanningTree c T_opt →
        graphWeight pos T ≤ 31 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt := by
  let N : ℕ := 2 ^ Nat.clog 2 (Fintype.card V)
  obtain ⟨_, fam, hfam_plane, hfam_avg⟩ := discrete_quadtree_approx_proper hp hcol
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩), Finset.mem_univ _⟩
  obtain ⟨p_min, _, hp_min⟩ :=
    (Finset.univ : Finset (Fin N × Fin N)).exists_min_image (fun p ↦ graphWeight pos (fam p)) hne
  refine ⟨fam p_min, hfam_plane p_min, fun T_opt hT_opt ↦ ?_⟩
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hcard : (Fintype.card (Fin N × Fin N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hle_avg : graphWeight pos (fam p_min) ≤
      ((1 : ℝ) / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N, graphWeight pos (fam p) := by
    have hsum : (N : ℝ) ^ 2 * graphWeight pos (fam p_min) ≤
        ∑ p : Fin N × Fin N, graphWeight pos (fam p) := by
      calc
        (N : ℝ) ^ 2 * graphWeight pos (fam p_min)
            = ∑ _p : Fin N × Fin N, graphWeight pos (fam p_min) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ ∑ p : Fin N × Fin N, graphWeight pos (fam p) :=
          Finset.sum_le_sum fun p _ ↦ hp_min p (Finset.mem_univ p)
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity)
    have hlhs : ((1 : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * graphWeight pos (fam p_min)) =
        graphWeight pos (fam p_min) := by field_simp [hN_r.ne']
    linarith
  exact hle_avg.trans (hfam_avg T_opt hT_opt)

/-- **Theorem 1 (`main.tex:209-212`, bichromatic specialization)**:
For every finite set of $n \ge 2$ red and blue points in general position in the plane (with at
least one point of each color), there exists a plane bichromatic spanning tree of weight at most
$31 \log_2 n$ times the weight of any bichromatic spanning tree (in particular, any MinBST or
MinPBST). -/
theorem exists_log_approx_planeBichromaticSpanningTree [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) :
    ∃ T : SimpleGraph V,
      IsPlaneBichromaticSpanningTree pos c T ∧
      ∀ T_opt : SimpleGraph V, IsBichromaticSpanningTree c T_opt →
        graphWeight pos T ≤ 31 * Real.logb 2 (Fintype.card V) * graphWeight pos T_opt := by
  obtain ⟨T, hT_plane, hT_approx⟩ :=
    exists_log_approx_planeProperSpanningTree hp (hasBothColors_iff_hasTwoColors.mp hcol)
  exact ⟨T, isPlaneBichromaticSpanningTree_iff.mpr hT_plane, fun T_opt hT_opt ↦
    hT_approx T_opt (isProperSpanningTree_iff.mpr (isBichromaticSpanningTree_iff.mp hT_opt))⟩

/-- **Ratio Bound $\rho_n = O(\log n)$ (`main.tex:195, 546`)**:
For every finite set of $n \ge 2$ red and blue points in general position in the plane, the weight
of a minimum plane bichromatic spanning tree is at most $31 \log_2 n$ times the weight of a minimum
bichromatic spanning tree. -/
theorem minPBST_le_log_mul_minBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool}
    {T_bst T_pbst : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c)
    (hbst : IsMinBST pos c T_bst) (hpbst : IsMinPBST pos c T_pbst) :
    graphWeight pos T_pbst ≤ 31 * Real.logb 2 (Fintype.card V) * graphWeight pos T_bst := by
  obtain ⟨T, hT_plane, hT_approx⟩ := exists_log_approx_planeBichromaticSpanningTree hp hcol
  have hle : graphWeight pos T_pbst ≤ graphWeight pos T :=
    (isMinPlaneProperST_iff.mp (isMinPBST_iff.mp hpbst)).2 T
      (isPlaneBichromaticSpanningTree_iff.mp hT_plane)
  exact hle.trans (hT_approx T_bst
    (isBichromaticSpanningTree_iff.mpr
      (isProperSpanningTree_iff.mp (isMinProperST_iff.mp (isMinBST_iff.mp hbst)).1)))

end Theorem1

end Papers.arxiv_2409_11614
