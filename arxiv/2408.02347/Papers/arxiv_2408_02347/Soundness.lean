module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.Divergences

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Pinsker
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinsker's Inequality and Slice-Wise Chi-Square Soundness (Subsection 4.1)

This module proves the soundness conversion from total-variation distance to slice-wise chi-square
divergence from Section 4 and Subsection 4.1 of `arXiv:2408.02347`:

- `two_mul_tvDist_sq_le_klDivNat`: Pinsker's inequality for finite `PMF`s.
- `slicewiseChiSq_ge_of_nice_nat`, `slicewiseChiSq_ge_of_nice`:
  `lemma:closeness-linearithmic-fd-soundness-if-nice` (`main.tex:478`).
- `slicewiseChiSq_ge_tvDist_sq_div_nat`, `slicewiseChiSq_ge_tvDist_sq_div`:
  `lemma:closeness-linearithmic-fd-soundness` (`main.tex:371, 496-519`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib
open scoped ENNReal

/-! ### Pinsker's inequality and Lemma 4.6 (`lemma:closeness-linearithmic-fd-soundness-if-nice`) -/

/-- Pinsker's inequality for finite `PMF`s (natural logarithm):
`2 * d_TV(τ, μ)² ≤ D_KL_ln(τ, μ)` whenever `supp(τ) ⊆ supp(μ)`. -/
theorem two_mul_tvDist_sq_le_klDivNat {α : Type*} [Fintype α]
    (τ μ : PMF α) (hsupp : τ.support ⊆ μ.support) :
    2 * tvDist τ μ ^ 2 ≤ klDivNat τ μ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let _ := Cslib.Probability.PMF.instMetricSpace (α := α)
  have hp := Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv τ.toMeasure μ.toMeasure
  have hkl_eq := Cslib.Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp
  rw [hkl_eq] at hp
  have htv : MeasureTheory.tvDist τ.toMeasure μ.toMeasure = 2 * tvDist τ μ := by
    have h := Cslib.Probability.PMF.dist_eq_tvDist_toMeasure_div_two τ μ
    have hd : tvDist τ μ = dist τ μ := by
      rw [tvDist_eq_sum, Cslib.Probability.PMF.dist_eq]
    linarith
  rw [htv] at hp
  have hlhs : (2 * tvDist τ μ) ^ 2 / 2 = 2 * tvDist τ μ ^ 2 := by ring
  rw [hlhs] at hp
  have hnn : 0 ≤ ∑ a : α, (τ a).toReal * Real.log ((τ a).toReal / (μ a).toReal) :=
    Cslib.Probability.PMF.sum_mul_log_div_nonneg hsupp
  rw [klDivNat_eq_sum]
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hp

/-- **Lemma 4.6** (`lemma:closeness-linearithmic-fd-soundness-if-nice`, `main.tex:478`),
natural-log form (valid for `0 < q ≤ 1/2`): if every prefix marginal of `μ` either agrees with
`τ` or lies in `[q, 1 - q]`, then `Δ_{χ²}(τ, μ) ≥ d_TV(τ, μ)² / (6 ln(1/q))`. -/
theorem slicewiseChiSq_ge_of_nice_nat {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2)
    (τ μ : PMF (Fin n → Bool))
    (hnice : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      prefixCondBitProb μ i w = prefixCondBitProb τ i w ∨
        prefixCondBitProb μ i w ∈ Set.Icc q (1 - q))
    (hsupp : τ.support ⊆ μ.support) :
    tvDist τ μ ^ 2 / (6 * Real.log (1 / q)) ≤ slicewiseDiv singleBitChiSq τ μ := by
  have hlog_pos : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have hpinsker := two_mul_tvDist_sq_le_klDivNat τ μ hsupp
  rw [klDivNat_eq_slicewiseKLNat τ μ hsupp] at hpinsker
  have hbound : slicewiseDiv singleBitKLNat τ μ ≤
      12 * Real.log (1 / q) * slicewiseDiv singleBitChiSq τ μ := by
    rw [slicewiseDiv_eq_sum, slicewiseDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ τ.support
    · have hτw : 0 ≤ (τ w).toReal := ENNReal.toReal_nonneg
      have hterm :
          singleBitKLNat (prefixCondBitProb τ i w) (prefixCondBitProb μ i w) ≤
            12 * Real.log (1 / q) *
              singleBitChiSq (prefixCondBitProb τ i w) (prefixCondBitProb μ i w) := by
        rcases hnice i w hw with heq | hmem
        · rw [heq, singleBitChiSq_self, mul_zero, singleBitKLNat_eq_add]
          set p := prefixCondBitProb τ i w
          have h1 : p * Real.log (p / p) = 0 := by
            by_cases h0 : p = 0
            · simp [h0]
            · rw [div_self h0, Real.log_one, mul_zero]
          have h2 : (1 - p) * Real.log ((1 - p) / (1 - p)) = 0 := by
            by_cases h1p : 1 - p = 0
            · simp [h1p]
            · rw [div_self h1p, Real.log_one, mul_zero]
          linarith
        · have hμ_oo : prefixCondBitProb μ i w ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le hq0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
          have hmax_le : max (1 / prefixCondBitProb μ i w) (1 / (1 - prefixCondBitProb μ i w)) ≤
              1 / q :=
            max_le (one_div_le_one_div_of_le hq0 hmem.1)
              (one_div_le_one_div_of_le hq0 (by linarith [hmem.2]))
          have hlog_le :
              Real.log (max (1 / prefixCondBitProb μ i w) (1 / (1 - prefixCondBitProb μ i w))) ≤
                Real.log (1 / q) :=
            Real.log_le_log (lt_of_lt_of_le (div_pos one_pos hμ_oo.1) (le_max_left _ _)) hmax_le
          have hps := singleBitChiSq_ge_klNat_div_log (prefixCondBitProb_mem_Icc τ i w) hμ_oo
          have hlog_m_pos :
              0 < Real.log
                (max (1 / prefixCondBitProb μ i w) (1 / (1 - prefixCondBitProb μ i w))) := by
            refine Real.log_pos ?_
            by_cases hle : prefixCondBitProb μ i w ≤ 1 / 2
            · exact lt_of_lt_of_le (by rw [one_lt_div hμ_oo.1]; linarith) (le_max_left _ _)
            · exact lt_of_lt_of_le
                (by rw [one_lt_div (by linarith [hμ_oo.2])]; linarith) (le_max_right _ _)
          rw [div_le_iff₀ hlog_m_pos] at hps
          have hchi_nn := singleBitChiSq_nonneg (prefixCondBitProb_mem_Icc τ i w)
            (prefixCondBitProb_mem_Icc μ i w)
          nlinarith
      calc (τ w).toReal * singleBitKLNat (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)
          ≤ (τ w).toReal * (12 * Real.log (1 / q) *
              singleBitChiSq (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)) :=
            mul_le_mul_of_nonneg_left hterm hτw
        _ = 12 * Real.log (1 / q) *
              ((τ w).toReal *
                singleBitChiSq (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)) := by ring
    · have h0 : τ w = 0 := by rwa [PMF.apply_eq_zero_iff]
      simp [h0]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 4.6** (`lemma:closeness-linearithmic-fd-soundness-if-nice`, `main.tex:478`),
base-2 form: `Δ_{χ²}(τ, μ) ≥ d_TV(τ, μ)² / (6 log₂(1/q))`. -/
theorem slicewiseChiSq_ge_of_nice {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2)
    (τ μ : PMF (Fin n → Bool))
    (hnice : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      prefixCondBitProb μ i w = prefixCondBitProb τ i w ∨
        prefixCondBitProb μ i w ∈ Set.Icc q (1 - q))
    (hsupp : τ.support ⊆ μ.support) :
    tvDist τ μ ^ 2 / (6 * Real.logb 2 (1 / q)) ≤ slicewiseDiv singleBitChiSq τ μ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_pos : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have hle : Real.log (1 / q) ≤ Real.logb 2 (1 / q) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    (slicewiseChiSq_ge_of_nice_nat hq0 hqhalf τ μ hnice hsupp)

/-! ### Probability tree construction and Lemma 4.2 (`lemma:closeness-linearithmic-fd-soundness`) -/

private noncomputable def treeWeight :
    (n : ℕ) → ((i : Fin n) → (Fin n → Bool) → ℝ) → (Fin n → Bool) → ℝ
  | 0, _, _ => 1
  | n + 1, f, x =>
    treeWeight n (fun j u => f j.castSucc (Fin.snoc u false)) (Fin.init x) *
      if x (Fin.last n) then f (Fin.last n) x else 1 - f (Fin.last n) x

private theorem treeWeight_nonneg {n : ℕ} (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    0 ≤ treeWeight n f x := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    unfold treeWeight
    refine mul_nonneg (ih (fun j u => f j.castSucc (Fin.snoc u false))
      (fun j u => hf j.castSucc _) (Fin.init x)) ?_
    split_ifs
    · exact (hf _ _).1
    · linarith [(hf (Fin.last n) x).2]

private theorem sum_treeWeight {n : ℕ} (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y) :
    ∑ x : Fin n → Bool, treeWeight n f x = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [sum_fin_succ_bool]
    have hinner : ∀ u : Fin n → Bool,
        treeWeight (n + 1) f (Fin.snoc u true) + treeWeight (n + 1) f (Fin.snoc u false) =
          treeWeight n (fun j v => f j.castSucc (Fin.snoc v false)) u := by
      intro u
      simp only [treeWeight, Fin.init_snoc, Fin.snoc_last, ↓reduceIte, Bool.false_eq_true]
      have hsame : f (Fin.last n) (Fin.snoc u false) = f (Fin.last n) (Fin.snoc u true) := by
        refine hf_dep (Fin.last n) _ _ fun j hj => ?_
        have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hsame]; ring
    simp_rw [hinner]
    refine ih (fun j u => f j.castSucc (Fin.snoc u false)) fun j x y hxy => ?_
    refine hf_dep j.castSucc _ _ fun k hk => ?_
    have hk' : k.val < n := lt_trans hk j.isLt
    have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
    rw [hkeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hxy ⟨k.val, hk'⟩ hk

private noncomputable def treePMF {n : ℕ} (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (treeWeight n f x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => treeWeight_nonneg f hf x),
      sum_treeWeight f hf_dep, ENNReal.ofReal_one])

private theorem treePMF_apply_toReal {n : ℕ} (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    (x : Fin n → Bool) :
    (treePMF f hf hf_dep x).toReal = treeWeight n f x := by
  simp [treePMF, ENNReal.toReal_ofReal (treeWeight_nonneg f hf x)]

private theorem treePMF_map_init {n : ℕ} (f : (i : Fin (n + 1)) → (Fin (n + 1) → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin (n + 1)) (x y : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), j.val < i.val → x j = y j) → f i x = f i y) :
    (treePMF f hf hf_dep).map Fin.init =
      treePMF (fun j u => f j.castSucc (Fin.snoc u false))
        (fun j u => hf j.castSucc _)
        (fun j x y hxy => hf_dep j.castSucc _ _ fun k hk => by
          have hk' : k.val < n := lt_trans hk j.isLt
          have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
          rw [hkeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hxy ⟨k.val, hk'⟩ hk) := by
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [map_init_apply_toReal_eq_add, treePMF_apply_toReal, treePMF_apply_toReal,
    treePMF_apply_toReal]
  simp only [treeWeight, Fin.init_snoc, Fin.snoc_last, ↓reduceIte, Bool.false_eq_true]
  have hsame : f (Fin.last n) (Fin.snoc u false) = f (Fin.last n) (Fin.snoc u true) := by
    refine hf_dep (Fin.last n) _ _ fun j hj => ?_
    have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [hsame]; ring

private theorem prefixCondBitProb_treePMF {n : ℕ} (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    (i : Fin n) (w : Fin n → Bool)
    (hpos : ∃ x ∈ prefixEvent i.val w, x ∈ (treePMF f hf hf_dep).support) :
    prefixCondBitProb (treePMF f hf hf_dep) i w = f i w := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    revert hpos
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hpos
      have hu : Fin.init w ∈ ((treePMF f hf hf_dep).map Fin.init).support := by
        rcases hpos with ⟨x, hx, hxs⟩
        rw [prefixEvent_last] at hx
        rw [PMF.mem_support_map_iff]
        exact ⟨x, hxs, hx⟩
      have hsnoc : Fin.snoc (Fin.init w) (w (Fin.last n)) = w := Fin.snoc_init_self w
      rw [← hsnoc, prefixCondBitProb_last_eq_div _ _ _ hu]
      rw [treePMF_apply_toReal, treePMF_map_init, treePMF_apply_toReal]
      simp only [treeWeight, Fin.init_snoc, Fin.snoc_last, ↓reduceIte]
      have hne : treeWeight n (fun j u => f j.castSucc (Fin.snoc u false)) (Fin.init w) ≠ 0 := by
        have hposu : 0 < (((treePMF f hf hf_dep).map Fin.init) (Fin.init w)).toReal :=
          ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)
        rw [treePMF_map_init, treePMF_apply_toReal] at hposu
        exact ne_of_gt hposu
      rw [mul_div_cancel_left₀ _ hne]
      refine hf_dep (Fin.last n) _ _ fun k hk => ?_
      have hkeq : k = Fin.castSucc ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hkeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · intro hpos
      rw [prefixCondBitProb_castSucc, treePMF_map_init]
      have hpos' : ∃ u ∈ prefixEvent j.val (Fin.init w),
          u ∈ (treePMF (fun j u => f j.castSucc (Fin.snoc u false))
            (fun j u => hf j.castSucc _)
            (fun j x y hxy => hf_dep j.castSucc _ _ fun k hk => by
              have hk' : k.val < n := lt_trans hk j.isLt
              have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
              rw [hkeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hxy ⟨k.val, hk'⟩ hk)).support := by
        rw [← treePMF_map_init]
        rcases hpos with ⟨x, hx, hxs⟩
        rw [prefixEvent_castSucc] at hx
        exact ⟨Fin.init x, hx, by rw [PMF.mem_support_map_iff]; exact ⟨x, hxs, rfl⟩⟩
      rw [ih _ _ _ j (Fin.init w) hpos']
      refine hf_dep j.castSucc _ _ fun k hk => ?_
      have hk' : k.val < n := lt_trans hk j.isLt
      have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
      rw [hkeq, Fin.snoc_castSucc]; rfl

private theorem support_subset_treePMF {n : ℕ} (τ : PMF (Fin n → Bool))
    (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    (hpos : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      (w i = true → 0 < f i w) ∧ (w i = false → f i w < 1)) :
    τ.support ⊆ (treePMF f hf hf_dep).support := by
  induction n with
  | zero =>
    intro x _
    rw [PMF.mem_support_iff]
    simp [treePMF, treeWeight]
  | succ n ih =>
    intro x hx
    have hinit : Fin.init x ∈ (τ.map Fin.init).support := by
      rw [PMF.mem_support_map_iff]; exact ⟨x, hx, rfl⟩
    have hrec : Fin.init x ∈ ((treePMF f hf hf_dep).map Fin.init).support := by
      rw [treePMF_map_init]
      refine ih (τ.map Fin.init) _ _ _ (fun j u hu => ?_) hinit
      rw [PMF.mem_support_map_iff] at hu
      rcases hu with ⟨y, hys, rfl⟩
      have hsame : f j.castSucc (Fin.snoc (Fin.init y) false) = f j.castSucc y := by
        refine hf_dep j.castSucc _ _ fun k hk => ?_
        have hk' : k.val < n := lt_trans hk j.isLt
        have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
        rw [hkeq, Fin.snoc_castSucc]; rfl
      rw [hsame]
      exact hpos j.castSucc y hys
    have hw_pos : 0 < treeWeight n (fun j u => f j.castSucc (Fin.snoc u false)) (Fin.init x) := by
      have hp := ENNReal.toReal_pos hrec (PMF.apply_ne_top _ _)
      rwa [treePMF_map_init, treePMF_apply_toReal] at hp
    have hlast_pos : 0 < if x (Fin.last n) then f (Fin.last n) x else 1 - f (Fin.last n) x := by
      cases hb : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [(hpos (Fin.last n) x hx).2 hb]
      · simp only [↓reduceIte]
        exact (hpos (Fin.last n) x hx).1 hb
    rw [PMF.mem_support_iff]
    intro hz
    have h0 : (treePMF f hf hf_dep x).toReal = 0 := by simp [hz]
    rw [treePMF_apply_toReal] at h0
    have hmul_pos : 0 < treeWeight (n + 1) f x := mul_pos hw_pos hlast_pos
    linarith

private theorem tvDist_treePMF_le {n : ℕ} (μ : PMF (Fin n → Bool))
    (f : (i : Fin n) → (Fin n → Bool) → ℝ)
    (hf : ∀ i w, f i w ∈ Set.Icc (0 : ℝ) 1)
    (hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    {q : ℝ} (hq : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ μ.support →
      |prefixCondBitProb μ i w - f i w| ≤ q) :
    tvDist μ (treePMF f hf hf_dep) ≤ (n : ℝ) * q := by
  induction n with
  | zero =>
    rw [pmf_fin_zero_eq μ (treePMF f hf hf_dep), tvDist_eq_zero_iff.mpr rfl]; simp
  | succ n ih =>
    let f₀ : (j : Fin n) → (Fin n → Bool) → ℝ := fun j u => f j.castSucc (Fin.snoc u false)
    have hf₀ : ∀ j u, f₀ j u ∈ Set.Icc (0 : ℝ) 1 := fun j u => hf j.castSucc _
    have hf₀_dep : ∀ (j : Fin n) (x y : Fin n → Bool),
        (∀ k : Fin n, k.val < j.val → x k = y k) → f₀ j x = f₀ j y := by
      intro j x y hxy
      refine hf_dep j.castSucc _ _ fun k hk => ?_
      have hk' : k.val < n := lt_trans hk j.isLt
      have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
      rw [hkeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hxy ⟨k.val, hk'⟩ hk
    have hq₀ : ∀ (j : Fin n) (u : Fin n → Bool), u ∈ (μ.map Fin.init).support →
        |prefixCondBitProb (μ.map Fin.init) j u - f₀ j u| ≤ q := by
      intro j u hu
      rw [PMF.mem_support_map_iff] at hu
      rcases hu with ⟨x, hx, rfl⟩
      have h1 := hq j.castSucc x hx
      rw [prefixCondBitProb_castSucc] at h1
      have hsame : f₀ j (Fin.init x) = f j.castSucc x := by
        refine hf_dep j.castSucc _ _ fun k hk => ?_
        have hk' : k.val < n := lt_trans hk j.isLt
        have hkeq : k = Fin.castSucc ⟨k.val, hk'⟩ := Fin.ext rfl
        rw [hkeq, Fin.snoc_castSucc]; rfl
      rwa [hsame]
    have hih := ih (μ.map Fin.init) f₀ hf₀ hf₀_dep hq₀
    rw [← treePMF_map_init f hf hf_dep] at hih
    have hstep : tvDist μ (treePMF f hf hf_dep) ≤
        tvDist (μ.map Fin.init) ((treePMF f hf hf_dep).map Fin.init) + q := by
      rw [tvDist_eq_sum, tvDist_eq_sum, sum_fin_succ_bool]
      have hterm : ∀ u : Fin n → Bool,
          |(μ (Fin.snoc u true)).toReal - (treePMF f hf hf_dep (Fin.snoc u true)).toReal| +
            |(μ (Fin.snoc u false)).toReal - (treePMF f hf hf_dep (Fin.snoc u false)).toReal| ≤
            |((μ.map Fin.init) u).toReal - (((treePMF f hf hf_dep).map Fin.init) u).toReal| +
              2 * (((μ.map Fin.init) u).toReal * q) := by
        intro u
        set pμ := ((μ.map Fin.init) u).toReal
        set p' := (((treePMF f hf hf_dep).map Fin.init) u).toReal
        set a := prefixCondBitProb μ (Fin.last n) (Fin.snoc u true)
        set b := f (Fin.last n) (Fin.snoc u true)
        have hbI : b ∈ Set.Icc (0 : ℝ) 1 := hf (Fin.last n) (Fin.snoc u true)
        have hpμ0 : 0 ≤ pμ := ENNReal.toReal_nonneg
        have hsame : f (Fin.last n) (Fin.snoc u false) = b := by
          refine hf_dep (Fin.last n) _ _ fun j hj => ?_
          have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        have hμsum := map_init_apply_toReal_eq_add μ u
        have hμt : (μ (Fin.snoc u true)).toReal = pμ * a := by
          by_cases hu : u ∈ (μ.map Fin.init).support
          · have hpos : pμ ≠ 0 := ne_of_gt (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _))
            rw [show a = (μ (Fin.snoc u true)).toReal / pμ from
              prefixCondBitProb_last_eq_div μ u true hu]
            field_simp [hpos]
          · have hz : pμ = 0 := by
              have h0 : (μ.map Fin.init) u = 0 := by rwa [PMF.apply_eq_zero_iff]
              simp [pμ, h0]
            have h1 : 0 ≤ (μ (Fin.snoc u true)).toReal := ENNReal.toReal_nonneg
            have h2 : 0 ≤ (μ (Fin.snoc u false)).toReal := ENNReal.toReal_nonneg
            have hz' : ((μ.map Fin.init) u).toReal = 0 := hz
            rw [hz'] at hμsum
            rw [hz]
            linarith
        have hμf : (μ (Fin.snoc u false)).toReal = pμ * (1 - a) := by linarith
        have hp'eq : p' = treeWeight n f₀ u := by
          simp only [p']
          rw [treePMF_map_init, treePMF_apply_toReal]
        have h't : (treePMF f hf hf_dep (Fin.snoc u true)).toReal = p' * b := by
          rw [treePMF_apply_toReal, hp'eq]
          simp [treeWeight, f₀, b]
        have h'f : (treePMF f hf hf_dep (Fin.snoc u false)).toReal = p' * (1 - b) := by
          rw [treePMF_apply_toReal, hp'eq]
          simp [treeWeight, f₀, hsame]
        rw [hμt, hμf, h't, h'f]
        have hab : pμ * |a - b| ≤ pμ * q := by
          by_cases hu : u ∈ (μ.map Fin.init).support
          · rw [PMF.mem_support_map_iff] at hu
            rcases hu with ⟨x, hx, hxu⟩
            have hax : prefixCondBitProb μ (Fin.last n) x = a := by
              refine prefixCondBitProb_congr_prefix μ (Fin.last n) fun j hj => ?_
              have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
              rw [hjeq, Fin.snoc_castSucc]
              exact congrFun hxu ⟨j.val, hj⟩
            have hbx : f (Fin.last n) x = b := by
              refine hf_dep (Fin.last n) _ _ fun j hj => ?_
              have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
              rw [hjeq, Fin.snoc_castSucc]
              exact congrFun hxu ⟨j.val, hj⟩
            have hle := hq (Fin.last n) x hx
            rw [hax, hbx] at hle
            exact mul_le_mul_of_nonneg_left hle hpμ0
          · have hz : pμ = 0 := by
              have h0 : (μ.map Fin.init) u = 0 := by rwa [PMF.apply_eq_zero_iff]
              simp [pμ, h0]
            simp [hz]
        have htri1 : |pμ * a - p' * b| ≤ |pμ - p'| * b + pμ * |a - b| := by
          calc |pμ * a - p' * b|
              = |(pμ - p') * b + pμ * (a - b)| := by ring_nf
            _ ≤ |(pμ - p') * b| + |pμ * (a - b)| := abs_add_le _ _
            _ = |pμ - p'| * |b| + |pμ| * |a - b| := by rw [abs_mul, abs_mul]
            _ = |pμ - p'| * b + pμ * |a - b| := by
                rw [abs_of_nonneg hbI.1, abs_of_nonneg hpμ0]
        have htri2 : |pμ * (1 - a) - p' * (1 - b)| ≤ |pμ - p'| * (1 - b) + pμ * |a - b| := by
          calc |pμ * (1 - a) - p' * (1 - b)|
              = |(pμ - p') * (1 - b) - pμ * (a - b)| := by ring_nf
            _ ≤ |(pμ - p') * (1 - b)| + |pμ * (a - b)| := abs_sub _ _
            _ = |pμ - p'| * |1 - b| + |pμ| * |a - b| := by rw [abs_mul, abs_mul]
            _ = |pμ - p'| * (1 - b) + pμ * |a - b| := by
                rw [abs_of_nonneg (sub_nonneg.mpr hbI.2), abs_of_nonneg hpμ0]
        linarith
      have hsum :
          ∑ u : Fin n → Bool,
              (|(μ (Fin.snoc u true)).toReal - (treePMF f hf hf_dep (Fin.snoc u true)).toReal| +
                |(μ (Fin.snoc u false)).toReal -
                  (treePMF f hf hf_dep (Fin.snoc u false)).toReal|) ≤
            (∑ u : Fin n → Bool,
              |((μ.map Fin.init) u).toReal - (((treePMF f hf hf_dep).map Fin.init) u).toReal|) +
              2 * q := by
        calc _ ≤ ∑ u : Fin n → Bool,
                (|((μ.map Fin.init) u).toReal - (((treePMF f hf hf_dep).map Fin.init) u).toReal| +
                  2 * (((μ.map Fin.init) u).toReal * q)) :=
              Finset.sum_le_sum fun u _ => hterm u
          _ = (∑ u : Fin n → Bool,
                |((μ.map Fin.init) u).toReal - (((treePMF f hf hf_dep).map Fin.init) u).toReal|) +
                2 * ((∑ u : Fin n → Bool, ((μ.map Fin.init) u).toReal) * q) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [Cslib.Probability.PMF.sum_toReal (μ.map Fin.init), one_mul]
      linarith
    push_cast
    linarith

private noncomputable def clampProb {n : ℕ} (q : ℝ) (τ μ : PMF (Fin n → Bool))
    (i : Fin n) (w : Fin n → Bool) : ℝ :=
  match prefixCondBit μ i w with
  | none => prefixCondBitProb τ i w
  | some p =>
    let pm := (p true).toReal
    let pt := prefixCondBitProb τ i w
    if pm < q then min q pt
    else if 1 - q < pm then 1 - min q (1 - pt)
    else pm

private theorem pos_of_ne_pmf {n : ℕ} {τ μ : PMF (Fin n → Bool)} (hne : τ ≠ μ) : 0 < n := by
  by_contra h0
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
  subst hn0
  exact hne (pmf_fin_zero_eq τ μ)

/-- **Lemma 4.2** (`lemma:closeness-linearithmic-fd-soundness`, `main.tex:371, 496-519`),
natural-log form: if `τ ≠ μ` over `{0, 1}^n`, then
`Δ_{χ²}(τ, μ) ≥ d_TV(τ, μ)² / (24 ln(2n / d_TV(τ, μ)))`. -/
theorem slicewiseChiSq_ge_tvDist_sq_div_nat {n : ℕ} {τ μ : PMF (Fin n → Bool)} (hne : τ ≠ μ) :
    tvDist τ μ ^ 2 / (24 * Real.log (2 * (n : ℝ) / tvDist τ μ)) ≤
      slicewiseDiv singleBitChiSq τ μ := by
  have hn_pos : 0 < n := pos_of_ne_pmf hne
  have hd_pos : 0 < tvDist τ μ :=
    lt_of_le_of_ne (tvDist_nonneg τ μ) (Ne.symm (mt tvDist_eq_zero_iff.mp hne))
  have hd_le : tvDist τ μ ≤ 1 := tvDist_le_one τ μ
  set q : ℝ := tvDist τ μ / (2 * (n : ℝ))
  have hq0 : 0 < q := by positivity
  have hqhalf : q ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    rw [show q = tvDist τ μ / (2 * (n : ℝ)) from rfl, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hf_mem : ∀ i w, clampProb q τ μ i w ∈ Set.Icc (0 : ℝ) 1 := by
    intro i w
    unfold clampProb
    cases h : prefixCondBit μ i w with
    | none => exact prefixCondBitProb_mem_Icc τ i w
    | some p =>
      have hpI : (p true).toReal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one p true⟩
      have htI := prefixCondBitProb_mem_Icc τ i w
      dsimp only
      split_ifs
      · exact ⟨le_min (le_of_lt hq0) htI.1, le_trans (min_le_right _ _) htI.2⟩
      · exact ⟨by linarith [min_le_right q (1 - prefixCondBitProb τ i w), htI.1],
          by linarith [le_min (le_of_lt hq0) (sub_nonneg.mpr htI.2)]⟩
      · exact hpI
  have hf_dep : ∀ (i : Fin n) (x y : Fin n → Bool),
      (∀ j : Fin n, j.val < i.val → x j = y j) → clampProb q τ μ i x = clampProb q τ μ i y := by
    intro i x y hxy
    have hev : prefixEvent i.val x = prefixEvent i.val y := by
      ext z; simp only [mem_prefixEvent_iff]
      exact ⟨fun h j hj => (h j hj).trans (hxy j hj),
        fun h j hj => (h j hj).trans (hxy j hj).symm⟩
    have hbit : prefixCondBit μ i x = prefixCondBit μ i y := by
      by_cases hx : ∃ z ∈ prefixEvent i.val x, z ∈ μ.support
      · have hy : ∃ z ∈ prefixEvent i.val y, z ∈ μ.support := by rwa [← hev]
        rw [prefixCondBit_of_exists μ i x hx, prefixCondBit_of_exists μ i y hy]
        congr 3
      · have hy : ¬∃ z ∈ prefixEvent i.val y, z ∈ μ.support := by rwa [← hev]
        rw [prefixCondBit_of_not_exists μ i x hx, prefixCondBit_of_not_exists μ i y hy]
    have htp : prefixCondBitProb τ i x = prefixCondBitProb τ i y :=
      prefixCondBitProb_congr_prefix τ i hxy
    unfold clampProb
    rw [hbit, htp]
  let μ' : PMF (Fin n → Bool) := treePMF (clampProb q τ μ) hf_mem hf_dep
  -- Step 1: `supp(τ) ⊆ supp(μ')` and `μ'` satisfies Lemma 4.6 with parameter `q`.
  have hτ_supp : τ.support ⊆ μ'.support := by
    refine support_subset_treePMF τ (clampProb q τ μ) hf_mem hf_dep fun i w hw => ?_
    have htw_pos : w ∈ prefixEvent i.val w := mem_prefixEvent_self i.val w
    have hexτ : ∃ x ∈ prefixEvent i.val w, x ∈ τ.support := ⟨w, htw_pos, hw⟩
    have hpt_pos : w i = true → 0 < prefixCondBitProb τ i w := by
      intro hwi
      rw [prefixCondBitProb_of_some (prefixCondBit_of_exists τ i w hexτ)]
      have hsup : true ∈ ((condDist τ (prefixEvent i.val w) hexτ).map (· i)).support := by
        rw [PMF.mem_support_map_iff]
        exact ⟨w, (mem_support_condDist_iff _ _ _).mpr ⟨htw_pos, hw⟩, hwi⟩
      exact ENNReal.toReal_pos hsup (PMF.apply_ne_top _ _)
    have hpt_lt1 : w i = false → prefixCondBitProb τ i w < 1 := by
      intro hwi
      rw [prefixCondBitProb_of_some (prefixCondBit_of_exists τ i w hexτ)]
      have hsup : false ∈ ((condDist τ (prefixEvent i.val w) hexτ).map (· i)).support := by
        rw [PMF.mem_support_map_iff]
        exact ⟨w, (mem_support_condDist_iff _ _ _).mpr ⟨htw_pos, hw⟩, hwi⟩
      have hfpos : 0 < (((condDist τ (prefixEvent i.val w) hexτ).map (· i)) false).toReal :=
        ENNReal.toReal_pos hsup (PMF.apply_ne_top _ _)
      have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
        ((condDist τ (prefixEvent i.val w) hexτ).map (· i))
      linarith
    unfold clampProb
    cases h : prefixCondBit μ i w with
    | none => exact ⟨hpt_pos, hpt_lt1⟩
    | some p =>
      dsimp only
      split_ifs with h1 h2
      · refine ⟨fun ht => lt_min hq0 (hpt_pos ht), fun _ => ?_⟩
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · refine ⟨fun _ => ?_, fun hf => ?_⟩
        · linarith [min_le_left q (1 - prefixCondBitProb τ i w)]
        · have : 0 < min q (1 - prefixCondBitProb τ i w) :=
            lt_min hq0 (by linarith [hpt_lt1 hf])
          linarith
      · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hnice : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      prefixCondBitProb μ' i w = prefixCondBitProb τ i w ∨
        prefixCondBitProb μ' i w ∈ Set.Icc q (1 - q) := by
    intro i w hw
    have hex' : ∃ x ∈ prefixEvent i.val w, x ∈ μ'.support :=
      ⟨w, mem_prefixEvent_self i.val w, hτ_supp hw⟩
    rw [prefixCondBitProb_treePMF (clampProb q τ μ) hf_mem hf_dep i w hex']
    unfold clampProb
    cases h : prefixCondBit μ i w with
    | none => exact Or.inl rfl
    | some p =>
      dsimp only
      split_ifs with h1 h2
      · by_cases hle : q ≤ prefixCondBitProb τ i w
        · right; rw [min_eq_left hle]; exact ⟨le_rfl, by linarith⟩
        · left; exact min_eq_right (le_of_not_ge hle)
      · by_cases hle : q ≤ 1 - prefixCondBitProb τ i w
        · right; rw [min_eq_left hle]; exact ⟨by linarith, le_rfl⟩
        · left; rw [min_eq_right (le_of_not_ge hle)]; ring
      · right; exact ⟨not_lt.mp h1, not_lt.mp h2⟩
  -- Step 2: `d_TV(μ, μ') ≤ n * q = (1/2) d_TV(τ, μ)`, hence `d_TV(τ, μ') ≥ (1/2) d_TV(τ, μ)`.
  have hdist_μμ' : tvDist μ μ' ≤ (n : ℝ) * q := by
    refine tvDist_treePMF_le μ (clampProb q τ μ) hf_mem hf_dep fun i w hw => ?_
    have hexμ : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support := ⟨w, mem_prefixEvent_self i.val w, hw⟩
    have hbit := prefixCondBit_of_exists μ i w hexμ
    have hpm_eq := prefixCondBitProb_of_some hbit
    have hpmI := prefixCondBitProb_mem_Icc μ i w
    have hptI := prefixCondBitProb_mem_Icc τ i w
    unfold clampProb
    rw [hbit]
    dsimp only
    rw [← hpm_eq]
    split_ifs with h1 h2
    · rw [abs_le]
      exact ⟨by linarith [min_le_left q (prefixCondBitProb τ i w), hpmI.1],
        by linarith [le_min (le_of_lt hq0) hptI.1]⟩
    · rw [abs_le]
      exact ⟨by linarith [le_min (le_of_lt hq0) (sub_nonneg.mpr hptI.2), hpmI.2],
        by linarith [min_le_left q (1 - prefixCondBitProb τ i w), hpmI.2]⟩
    · rw [sub_self, abs_zero]; exact le_of_lt hq0
  have hnq : (n : ℝ) * q = tvDist τ μ / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    simp only [q]
    field_simp [hn0]
  have hdist_τμ' : tvDist τ μ / 2 ≤ tvDist τ μ' := by
    have htri := tvDist_triangle τ μ' μ
    rw [tvDist_comm μ' μ] at htri
    linarith
  -- Step 3: Monotonicity of `χ²` gives `Δ_{χ²}(τ, μ') ≤ Δ_{χ²}(τ, μ)`.
  have hmono : slicewiseDiv singleBitChiSq τ μ' ≤ slicewiseDiv singleBitChiSq τ μ := by
    rw [slicewiseDiv_eq_sum, slicewiseDiv_eq_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ τ.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hex' : ∃ x ∈ prefixEvent i.val w, x ∈ μ'.support :=
        ⟨w, mem_prefixEvent_self i.val w, hτ_supp hw⟩
      rw [prefixCondBitProb_treePMF (clampProb q τ μ) hf_mem hf_dep i w hex']
      have hptI := prefixCondBitProb_mem_Icc τ i w
      have hpmI := prefixCondBitProb_mem_Icc μ i w
      unfold clampProb
      cases hbit : prefixCondBit μ i w with
      | none =>
        rw [singleBitChiSq_self]
        exact singleBitChiSq_nonneg hptI hpmI
      | some p =>
        have hpm_eq := prefixCondBitProb_of_some hbit
        rw [hpm_eq] at hpmI ⊢
        dsimp only
        split_ifs with h1 h2
        · by_cases hle : prefixCondBitProb τ i w ≤ (p true).toReal
          · have hmin : min q (prefixCondBitProb τ i w) = prefixCondBitProb τ i w :=
              min_eq_right (le_of_lt (lt_of_le_of_lt hle h1))
            rw [hmin, singleBitChiSq_self]
            exact singleBitChiSq_nonneg hptI hpmI
          · push Not at hle
            simpa only [singleBitChiSqDiv_toFun] using
              singleBitChiSqDiv.mono_ge (p true).toReal (min q (prefixCondBitProb τ i w))
                (prefixCondBitProb τ i w) (prefixCondBitProb τ i w) hpmI hptI
                (le_min (le_of_lt h1) (le_of_lt hle)) (min_le_right _ _) le_rfl
        · by_cases hle : (p true).toReal ≤ prefixCondBitProb τ i w
          · have hmin : min q (1 - prefixCondBitProb τ i w) = 1 - prefixCondBitProb τ i w :=
              min_eq_right (by linarith)
            rw [hmin, sub_sub_cancel, singleBitChiSq_self]
            exact singleBitChiSq_nonneg hptI hpmI
          · push Not at hle
            have hbet1 : prefixCondBitProb τ i w ≤ 1 - min q (1 - prefixCondBitProb τ i w) := by
              linarith [min_le_right q (1 - prefixCondBitProb τ i w)]
            have hbet2 : 1 - min q (1 - prefixCondBitProb τ i w) ≤ (p true).toReal := by
              linarith [le_min (le_of_lt (by linarith : 1 - (p true).toReal < q))
                (by linarith : 1 - (p true).toReal ≤ 1 - prefixCondBitProb τ i w)]
            simpa only [singleBitChiSqDiv_toFun] using
              singleBitChiSqDiv.mono_le (prefixCondBitProb τ i w) (prefixCondBitProb τ i w)
                (1 - min q (1 - prefixCondBitProb τ i w)) (p true).toReal hptI hpmI
                le_rfl hbet1 hbet2
        · exact le_rfl
    · have h0 : τ w = 0 := by rwa [PMF.apply_eq_zero_iff]
      simp [h0]
  -- Step 4: Combine Lemma 4.6 on `μ'` with `d_TV(τ, μ') ≥ (1/2) d_TV(τ, μ)`.
  have hnice_bound := slicewiseChiSq_ge_of_nice_nat hq0 hqhalf τ μ' hnice hτ_supp
  have h1q : 1 / q = 2 * (n : ℝ) / tvDist τ μ := by
    simp only [q]
    field_simp [ne_of_gt hd_pos]
  rw [h1q] at hnice_bound
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / tvDist τ μ) := by
    rw [← h1q]
    exact Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have hsq : (tvDist τ μ / 2) ^ 2 ≤ tvDist τ μ' ^ 2 := by nlinarith
  have hfinal : tvDist τ μ ^ 2 / (24 * Real.log (2 * (n : ℝ) / tvDist τ μ)) ≤
      tvDist τ μ' ^ 2 / (6 * Real.log (2 * (n : ℝ) / tvDist τ μ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact le_trans hfinal (le_trans hnice_bound hmono)

/-- **Lemma 4.2** (`lemma:closeness-linearithmic-fd-soundness`, `main.tex:371`), base-2 form:
if `τ ≠ μ` over `{0, 1}^n`, then `Δ_{χ²}(τ, μ) ≥ d_TV(τ, μ)² / (24 log₂(2n / d_TV(τ, μ)))`. -/
theorem slicewiseChiSq_ge_tvDist_sq_div {n : ℕ} {τ μ : PMF (Fin n → Bool)} (hne : τ ≠ μ) :
    tvDist τ μ ^ 2 / (24 * Real.logb 2 (2 * (n : ℝ) / tvDist τ μ)) ≤
      slicewiseDiv singleBitChiSq τ μ := by
  have hn_pos : 0 < n := pos_of_ne_pmf hne
  have hd_pos : 0 < tvDist τ μ :=
    lt_of_le_of_ne (tvDist_nonneg τ μ) (Ne.symm (mt tvDist_eq_zero_iff.mp hne))
  have hd_le : tvDist τ μ ≤ 1 := tvDist_le_one τ μ
  have harg : 2 ≤ 2 * (n : ℝ) / tvDist τ μ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    rw [le_div_iff₀ hd_pos]
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / tvDist τ μ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hle : Real.log (2 * (n : ℝ) / tvDist τ μ) ≤ Real.logb 2 (2 * (n : ℝ) / tvDist τ μ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  exact le_trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    (slicewiseChiSq_ge_tvDist_sq_div_nat hne)

/-- `Δ_{χ²}(τ, μ) = 0 ↔ τ = μ`. -/
theorem slicewiseChiSq_eq_zero_iff {n : ℕ} {τ μ : PMF (Fin n → Bool)} :
    slicewiseDiv singleBitChiSq τ μ = 0 ↔ τ = μ := by
  constructor
  · intro h
    by_contra hne
    have hlb := slicewiseChiSq_ge_tvDist_sq_div_nat hne
    have hn_pos : 0 < n := pos_of_ne_pmf hne
    have hd_pos : 0 < tvDist τ μ :=
      lt_of_le_of_ne (tvDist_nonneg τ μ) (Ne.symm (mt tvDist_eq_zero_iff.mp hne))
    have hd_le : tvDist τ μ ≤ 1 := tvDist_le_one τ μ
    have harg : 2 ≤ 2 * (n : ℝ) / tvDist τ μ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      rw [le_div_iff₀ hd_pos]; nlinarith
    have hlog_pos : 0 < Real.log (2 * (n : ℝ) / tvDist τ μ) := Real.log_pos (by linarith)
    have hpos : 0 < tvDist τ μ ^ 2 / (24 * Real.log (2 * (n : ℝ) / tvDist τ μ)) := by positivity
    linarith
  · exact slicewiseChiSq_self

end Papers.arxiv_2408_02347
