module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shape-Class Similarity, Dissimilar Overlap, and Total Class Volume (§4.2)

This module formalizes the geometric shape-classification analysis in Section 4.2 of
`arXiv:2410.00996` (`main-arxiv.tex:535-595`):

* `Papers.arxiv_2410_00996.obs_similar`: sharp form of Observation 1
  (`main-arxiv.tex:550-557`), bounding the number of classes similar to a given class by
  `(8 log₂ n + 1)^d` for all `n ≥ 1` (and `(9 log₂ n)^d` for `n ≥ 2`), accounting for the `+ 1`
  zero-offset term `L'_k = L_k`.
* `Papers.arxiv_2410_00996.not_obs_similar_literal`: compiling counterexample at `d = 2`,
  `n = 32769` showing that the literal unshifted expression `8^d log^d(n)` in Observation 1 is
  strictly exceeded (`14640 > 8^2 (log₂ 32769)^2 > 8^2 (ln 32769)^2`), documented in
  `README.md` `## Formalization Notes`.
* `Papers.arxiv_2410_00996.obs_dissimilar`: Observation 2 (`main-arxiv.tex:559-573`), bounding
  `Vol(O ∩ O') ≤ 2 V / n^4` for any two input boxes from dissimilar classes.
* `Papers.arxiv_2410_00996.lem_quotient`: Lemma 5 (`main-arxiv.tex:538-541, 575-595`), proving
  the exact unweakened bound `∑_{t=1}^m Vol(U_t) ≤ 2^{3d + 1} log₂^d(n) · V` for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2410_00996

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ## Observation 1: Bounding similar classes (`main-arxiv.tex:550-557`) -/

/-- Explicit integer cube `[L_k - K, L_k + K]^d ⊆ ℤ^d` (with `K = ⌊4 log₂ n⌋₊`) containing all
dyadic types similar to `L`. -/
noncomputable def similarTypeCube {d : ℕ} (n : ℕ) (L : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  let K : ℤ := (⌊4 * Real.logb 2 n⌋₊ : ℤ)
  Fintype.piFinset fun k : Fin d ↦ Finset.Icc (L k - K) (L k + K)

/-- Every dyadic type `L'` similar to `L` (for `n ≥ 1`) lies in `similarTypeCube n L`. -/
theorem mem_similarTypeCube_of_similar {d n : ℕ} (hn : 1 ≤ n) {L L' : Fin d → ℤ}
    (hsim : AreSimilarTypes n L L') :
    L' ∈ similarTypeCube n L := by
  rw [similarTypeCube, Fintype.mem_piFinset]
  intro k
  have hk := areSimilarTypes_iff.mp hsim k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : ((L k - L' k).natAbs : ℝ) < 4 * Real.logb 2 n := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (L k - L' k).natAbs) < Real.logb 2 ((n : ℝ) ^ 4) :=
      Real.logb_lt_logb one_lt_two (by positivity) hk
    have h2 : Real.logb 2 ((2 : ℝ) ^ (L k - L' k).natAbs) = (L k - L' k).natAbs := by
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two one_lt_two.ne']
    have h3 : Real.logb 2 ((n : ℝ) ^ 4) = 4 * Real.logb 2 n := by
      rw [← Real.rpow_natCast (n : ℝ) 4, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
      norm_num
    linarith
  have hle_floor : (L k - L' k).natAbs ≤ ⌊4 * Real.logb 2 n⌋₊ :=
    Nat.le_floor hlog.le
  have habs : |L k - L' k| ≤ (⌊4 * Real.logb 2 n⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle_floor
  rw [Finset.mem_Icc]
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by omega, by omega⟩

/-- Cardinality of `similarTypeCube n L` is `(2 * ⌊4 log₂ n⌋₊ + 1)^d`. -/
theorem card_similarTypeCube {d : ℕ} (n : ℕ) (L : Fin d → ℤ) :
    (similarTypeCube n L).card = (2 * ⌊4 * Real.logb 2 n⌋₊ + 1) ^ d := by
  rw [similarTypeCube, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  have h1 (k : Fin d) :
      ((L k + (⌊4 * Real.logb 2 n⌋₊ : ℤ) + 1 - (L k - (⌊4 * Real.logb 2 n⌋₊ : ℤ))).toNat) =
        2 * ⌊4 * Real.logb 2 n⌋₊ + 1 := by
    omega
  simp [h1]

/-- **Observation 1 (`obs:similar`, `main-arxiv.tex:550-557`, sharp repaired bound)**:
For every `n ≥ 1` and every class `s`, at most `(8 log₂ n + 1)^d` classes in `P` are similar to
`s`. -/
theorem obs_similar {d n : ℕ} (hn : 1 ≤ n) {O : Fin n → Box d}
    (P : BoxClassPartition O) (s : Fin P.numClasses) :
    ((Finset.univ.filter fun t : Fin P.numClasses ↦
        AreSimilarTypes n (P.classType s) (P.classType t)).card : ℝ) ≤
      (8 * Real.logb 2 n + 1) ^ d := by
  let S := Finset.univ.filter fun t : Fin P.numClasses ↦
    AreSimilarTypes n (P.classType s) (P.classType t)
  have hsub : S.image P.classType ⊆ similarTypeCube n (P.classType s) := by
    intro L' hL'
    rcases Finset.mem_image.mp hL' with ⟨t, ht, rfl⟩
    exact mem_similarTypeCube_of_similar hn (Finset.mem_filter.mp ht).2
  have hcard_nat : S.card ≤ (2 * ⌊4 * Real.logb 2 n⌋₊ + 1) ^ d := by
    calc S.card = (S.image P.classType).card :=
          (Finset.card_image_of_injective S P.classType_injective).symm
      _ ≤ (similarTypeCube n (P.classType s)).card := Finset.card_le_card hsub
      _ = (2 * ⌊4 * Real.logb 2 n⌋₊ + 1) ^ d := card_similarTypeCube n (P.classType s)
  have hlog_nonneg : 0 ≤ 4 * Real.logb 2 n := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two hn1)
  have hbase : ((2 * ⌊4 * Real.logb 2 n⌋₊ + 1 : ℕ) : ℝ) ≤ 8 * Real.logb 2 n + 1 := by
    have hfl : (⌊4 * Real.logb 2 n⌋₊ : ℝ) ≤ 4 * Real.logb 2 n := Nat.floor_le hlog_nonneg
    push_cast
    linarith
  exact (Nat.cast_le.mpr hcard_nat).trans (by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hbase d)

/-- Multiplicative corollary of Observation 1 for `n ≥ 2`: every class is similar to at most
`9^d log₂^d(n)` classes. -/
theorem obs_similar_le_nine_pow {d n : ℕ} (hn : 2 ≤ n) {O : Fin n → Box d}
    (P : BoxClassPartition O) (s : Fin P.numClasses) :
    ((Finset.univ.filter fun t : Fin P.numClasses ↦
        AreSimilarTypes n (P.classType s) (P.classType t)).card : ℝ) ≤
      (9 : ℝ) ^ d * (Real.logb 2 n) ^ d := by
  have hlog_ge_one : 1 ≤ Real.logb 2 n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by norm_num) h2
  refine (obs_similar (by omega) P s).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) d

/-- **Counterexample to literal unshifted Observation 1 (`main-arxiv.tex:550-557`)**:
At `d = 2` and `n = 32769`, there exists a family `O : Fin 32769 → Box 2` of `32769` proper boxes
in `ℝ^2` such that in every valid `BoxClassPartition O`, the class `s₀` of type `(0, 0)` is
similar to `14640` strictly other classes (`14641` classes including `s₀`), strictly exceeding
both `8^2 (log₂ 32769)^2` and `8^2 (ln 32769)^2`. -/
theorem not_obs_similar_literal :
    ∃ (O : Fin 32769 → Box 2), (∀ i, (O i).IsProper) ∧
      ∀ (P : BoxClassPartition O), ∃ s₀ : Fin P.numClasses,
        (8 : ℝ) ^ 2 * (Real.logb 2 32769) ^ 2 <
          ((Finset.univ.filter fun t : Fin P.numClasses ↦
              t ≠ s₀ ∧ AreSimilarTypes 32769 (P.classType s₀) (P.classType t)).card : ℝ) ∧
        (8 : ℝ) ^ 2 * (Real.log 32769) ^ 2 <
          ((Finset.univ.filter fun t : Fin P.numClasses ↦
              t ≠ s₀ ∧ AreSimilarTypes 32769 (P.classType s₀) (P.classType t)).card : ℝ) := by
  let mkBox (a b : ℤ) : Box 2 :=
    Box.mk ![0, 0] ![(2 : ℝ) ^ a, (2 : ℝ) ^ b]
  have hmkProper (a b : ℤ) : (mkBox a b).IsProper := by
    rw [Box.isProper_iff]
    intro k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mkBox, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      exact zpow_pos two_pos _
  have hmkType (a b : ℤ) : HasBoxType (mkBox a b) ![a, b] := by
    rw [hasBoxType_iff]
    intro k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mkBox, Box.sideLength_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, le_refl, true_and] <;>
      exact zpow_lt_zpow_right₀ one_lt_two (by omega)
  let O : Fin 32769 → Box 2 := fun i ↦
    if i.1 < 14641 then
      mkBox (((i.1 / 121 : ℕ) : ℤ) - 60) (((i.1 % 121 : ℕ) : ℤ) - 60)
    else mkBox 0 0
  have hProper : ∀ i, (O i).IsProper := by
    intro i
    dsimp only [O]
    split_ifs <;> exact hmkProper _ _
  refine ⟨O, hProper, fun P ↦ ?_⟩
  let idx₀ : Fin 32769 := ⟨14641, by decide⟩
  obtain ⟨s₀, hs₀⟩ := (P.mem_classes_iff_proper idx₀).mpr (hProper idx₀)
  have htype₀ : P.classType s₀ = ![0, 0] := by
    have hO₀ : O idx₀ = mkBox 0 0 := by simp [O, idx₀]
    exact (P.hasBoxType_of_mem hs₀).eq (hO₀ ▸ hmkType 0 0)
  have hexClass (u v : Fin 121) :
      ∃ t : Fin P.numClasses, P.classType t = ![(u.1 : ℤ) - 60, (v.1 : ℤ) - 60] := by
    let idx : Fin 32769 := ⟨u.1 * 121 + v.1, by omega⟩
    obtain ⟨t, ht⟩ := (P.mem_classes_iff_proper idx).mpr (hProper idx)
    have hlt : idx.1 < 14641 := by dsimp [idx]; omega
    have hdiv : idx.1 / 121 = u.1 := by dsimp [idx]; omega
    have hmod : idx.1 % 121 = v.1 := by dsimp [idx]; omega
    have hOidx : O idx = mkBox ((u.1 : ℤ) - 60) ((v.1 : ℤ) - 60) := by
      dsimp only [O]
      split_ifs
      rw [hdiv, hmod]
    exact ⟨t, (P.hasBoxType_of_mem ht).eq (hOidx ▸ hmkType _ _)⟩
  choose clsOf hclsOf using fun p : Fin 121 × Fin 121 ↦ hexClass p.1 p.2
  have hinj : Function.Injective clsOf := by
    intro p₁ p₂ hp
    have heq := (hclsOf p₁).symm.trans (by rw [hp, hclsOf p₂])
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let center : Fin 121 × Fin 121 := (⟨60, by omega⟩, ⟨60, by omega⟩)
  obtain ⟨nonZeroPairs, hmem_pairs, hcard_pairs⟩ :
      ∃ S : Finset (Fin 121 × Fin 121), (∀ p, p ∈ S ↔ p ≠ center) ∧ S.card = 14640 := by
    refine ⟨Finset.univ.erase center, fun p ↦ by simp, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  let Tset := Finset.univ.filter fun t : Fin P.numClasses ↦
    t ≠ s₀ ∧ AreSimilarTypes 32769 (P.classType s₀) (P.classType t)
  have hsub : nonZeroPairs.image clsOf ⊆ Tset := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    have hp_ne : p ≠ center := (hmem_pairs p).mp hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · intro heq
      apply hp_ne
      have hct := (hclsOf p).symm.trans (heq ▸ htype₀)
      have h0 := congr_fun hct 0
      have h1 := congr_fun hct 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hp1 : p.1 = ⟨60, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp2 : p.2 = ⟨60, by omega⟩ := Fin.ext (by dsimp; omega)
      exact Prod.ext hp1 hp2
    · rw [areSimilarTypes_iff, htype₀, hclsOf p]
      intro k
      have hpow60 : ((2 : ℝ) ^ 60 : ℝ) < (32769 : ℝ) ^ 4 := by norm_num
      fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have habs : (0 - ((p.1.1 : ℤ) - 60)).natAbs ≤ 60 := by omega
        exact (pow_le_pow_right₀ one_le_two habs).trans_lt hpow60
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        have habs : (0 - ((p.2.1 : ℤ) - 60)).natAbs ≤ 60 := by omega
        exact (pow_le_pow_right₀ one_le_two habs).trans_lt hpow60
  have hTcard : 14640 ≤ Tset.card := by
    calc 14640 = nonZeroPairs.card := hcard_pairs.symm
      _ = (nonZeroPairs.image clsOf).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Tset.card := Finset.card_le_card hsub
  have hlog2_bound : 8 * Real.logb 2 32769 < (241 : ℝ) / 2 := by
    have hpow : ((32769 : ℝ) ^ (16 : ℕ)) < (2 : ℝ) ^ (241 : ℕ) := by norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hpow
    have hL : Real.logb 2 ((32769 : ℝ) ^ (16 : ℕ)) = 16 * Real.logb 2 32769 := by
      rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      norm_num
    have hR : Real.logb 2 ((2 : ℝ) ^ (241 : ℕ)) = 241 := by
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two one_lt_two.ne']
      norm_num
    linarith
  have hlog2_pos : 0 ≤ 8 * Real.logb 2 32769 :=
    mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num))
  have hsq_log2 : (8 : ℝ) ^ 2 * (Real.logb 2 32769) ^ 2 < 14640 := by
    calc (8 : ℝ) ^ 2 * (Real.logb 2 32769) ^ 2 = (8 * Real.logb 2 32769) ^ 2 := by ring
      _ < ((241 : ℝ) / 2) ^ 2 := sq_lt_sq' (by linarith) hlog2_bound
      _ < 14640 := by norm_num
  have hln_le_log2 : Real.log 32769 ≤ Real.logb 2 32769 := by
    rw [Real.logb]
    have hlog2_lt_one : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) :=
            Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
        _ = 1 := Real.log_exp 1
    have hlog2_gt : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpos : 0 ≤ Real.log 32769 := Real.log_nonneg (by norm_num)
    exact (le_div_iff₀ hlog2_gt).mpr (mul_le_of_le_one_right hpos hlog2_lt_one.le)
  have hsq_ln : (8 : ℝ) ^ 2 * (Real.log 32769) ^ 2 < 14640 := by
    refine lt_of_le_of_lt ?_ hsq_log2
    have : 0 ≤ Real.log 32769 := Real.log_nonneg (by norm_num)
    gcongr
  refine ⟨s₀, hsq_log2.trans_le (by exact_mod_cast hTcard),
    hsq_ln.trans_le (by exact_mod_cast hTcard)⟩

/-! ## Observation 2: Dissimilar box intersection bound (`main-arxiv.tex:559-573`) -/

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ht0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
      have hale : f a ≤ g a := hle a (Finset.mem_insert_self a t)
      exact mul_le_mul hale
        (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
        ht0 (ha0.trans hale)

private theorem inter_vol_le_of_type_gap {d n : ℕ} (hn : 1 ≤ n)
    {B₁ B₂ : Box d} {L₁ L₂ : Fin d → ℤ} {k : Fin d}
    (h₁ : HasBoxType B₁ L₁) (h₂ : HasBoxType B₂ L₂)
    (hgap : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (L₁ k - L₂ k)) :
    (B₁.inter B₂).vol ≤ 2 * B₁.vol / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  by_cases hprop : (B₁.inter B₂).IsProper
  · rw [Box.vol_eq_prod_of_le hprop.le, Box.vol_eq_prod_of_le h₁.isProper.le]
    have hside_k : (B₁.inter B₂).sideLength k ≤ (2 / (n : ℝ) ^ 4) * B₁.sideLength k := by
      have hlen_le : (B₁.inter B₂).sideLength k ≤ B₂.sideLength k :=
        Box.sideLength_inter_le_right B₁ B₂ k
      have hB₂_lt : B₂.sideLength k < 2 * (2 : ℝ) ^ (L₂ k) := by
        simpa only [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm] using h₂.upper_lt k
      have hpow_le : (2 : ℝ) ^ (L₂ k) ≤ (2 : ℝ) ^ (L₁ k) / (n : ℝ) ^ 4 := by
        rw [le_div_iff₀ hn_pos]
        calc (2 : ℝ) ^ (L₂ k) * (n : ℝ) ^ 4
            ≤ (2 : ℝ) ^ (L₂ k) * (2 : ℝ) ^ (L₁ k - L₂ k) :=
              mul_le_mul_of_nonneg_left hgap (zpow_nonneg zero_le_two _)
          _ = (2 : ℝ) ^ (L₁ k) := by
              rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_sub_cancel]
      have hB₁_ge : (2 : ℝ) ^ (L₁ k) ≤ B₁.sideLength k := h₁.lower_le k
      calc (B₁.inter B₂).sideLength k ≤ B₂.sideLength k := hlen_le
        _ ≤ 2 * (2 : ℝ) ^ (L₂ k) := hB₂_lt.le
        _ ≤ 2 * ((2 : ℝ) ^ (L₁ k) / (n : ℝ) ^ 4) := by gcongr
        _ ≤ 2 * (B₁.sideLength k / (n : ℝ) ^ 4) := by gcongr
        _ = (2 / (n : ℝ) ^ 4) * B₁.sideLength k := by ring
    have hprod : ∏ j : Fin d, (B₁.inter B₂).sideLength j ≤
        ∏ j : Fin d, (if j = k then (2 / (n : ℝ) ^ 4) * B₁.sideLength j else B₁.sideLength j) := by
      refine finset_prod_le_prod_real Finset.univ _ _
        (fun j _ ↦ (hprop.sideLength_pos j).le) (fun j _ ↦ ?_)
      split_ifs with hjk
      · subst hjk; exact hside_k
      · exact Box.sideLength_inter_le_left B₁ B₂ j
    have hfactor : (∏ j : Fin d,
        (if j = k then (2 / (n : ℝ) ^ 4) * B₁.sideLength j else B₁.sideLength j)) =
        (2 / (n : ℝ) ^ 4) * ∏ j : Fin d, B₁.sideLength j := by
      rw [← Finset.mul_prod_erase Finset.univ B₁.sideLength (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      split_ifs with hjk
      · exact (Finset.ne_of_mem_erase hj hjk).elim
      · rfl
    calc ∏ j : Fin d, (B₁.inter B₂).sideLength j
        ≤ (2 / (n : ℝ) ^ 4) * ∏ j : Fin d, B₁.sideLength j := hprod.trans_eq hfactor
      _ = 2 * (∏ j : Fin d, B₁.sideLength j) / (n : ℝ) ^ 4 := by ring
  · have hn0 : ¬ 0 < (B₁.inter B₂).vol := mt Box.vol_pos_iff.mp hprop
    have hv0 : (B₁.inter B₂).vol = 0 := le_antisymm (not_lt.mp hn0) (B₁.inter B₂).vol_nonneg
    rw [hv0]
    exact div_nonneg (mul_nonneg zero_le_two B₁.vol_nonneg) hn_pos.le

/-- **Observation 2 (`obs:dissimilar`, `main-arxiv.tex:559-573`)**:
If two input boxes `O_i` and `O_j` belong to dissimilar classes, then
`Vol(O_i ∩ O_j) ≤ 2 V / n^4`. -/
theorem obs_dissimilar {d n : ℕ} {O : Fin n → Box d} (P : BoxClassPartition O)
    {s t : Fin P.numClasses} (hdis : AreDissimilarTypes n (P.classType s) (P.classType t))
    {i j : Fin n} (hi : i ∈ P.classes s) (hj : j ∈ P.classes t) :
    ((O i).inter (O j)).vol ≤ 2 * kleeVolume O / (n : ℝ) ^ 4 := by
  have hn : 1 ≤ n := Fin.pos i
  rw [areDissimilarTypes_iff_not_similar, areSimilarTypes_iff_zpow] at hdis
  push Not at hdis
  rcases hdis with ⟨k, hk⟩
  have h₁ := P.hasBoxType_of_mem hi
  have h₂ := P.hasBoxType_of_mem hj
  rcases le_total (P.classType t k) (P.classType s k) with hle | hle
  · have habs : |P.classType s k - P.classType t k| = P.classType s k - P.classType t k :=
      abs_of_nonneg (by omega)
    rw [habs] at hk
    refine (inter_vol_le_of_type_gap hn h₁ h₂ hk).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vol_le_kleeVolume O i) zero_le_two) (by positivity)
  · have habs : |P.classType s k - P.classType t k| = P.classType t k - P.classType s k := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by omega)
    rw [habs] at hk
    rw [Box.vol_inter_comm]
    refine (inter_vol_le_of_type_gap hn h₂ h₁ hk).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vol_le_kleeVolume O j) zero_le_two) (by positivity)

/-! ## Lemma 5: Total class volume quotient bound (`main-arxiv.tex:538-541, 575-595`) -/

/-- Pairwise Bonferroni upper bound for finite families of finite-measure measurable sets:
`∑_{t ∈ T} μ(U_t) ≤ μ(⋃_{t ∈ T} U_t) + (1/2) ∑_{s ∈ T} ∑_{t ∈ T \ {s}} μ(U_s ∩ U_t)`. -/
private theorem sum_toReal_le_biUnion_add_half_orderedPairs {α ι : Type*} [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) (T : Finset ι) (U : ι → Set α)
    (hmeas : ∀ t ∈ T, MeasurableSet (U t)) (hfin : ∀ t ∈ T, μ (U t) < ∞) :
    (∑ t ∈ T, (μ (U t)).toReal) ≤
      (μ (⋃ t ∈ T, U t)).toReal +
        (1 / 2 : ℝ) * ∑ s ∈ T, ∑ t ∈ T.erase s, (μ (U s ∩ U t)).toReal := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hmeasS : ∀ t ∈ S, MeasurableSet (U t) := fun t ht ↦ hmeas t (Finset.mem_insert_of_mem ht)
      have hfinS : ∀ t ∈ S, μ (U t) < ∞ := fun t ht ↦ hfin t (Finset.mem_insert_of_mem ht)
      have hmeasA : MeasurableSet (U a) := hmeas a (Finset.mem_insert_self a S)
      have hfinA : μ (U a) < ∞ := hfin a (Finset.mem_insert_self a S)
      let BS : Set α := ⋃ t ∈ S, U t
      have hmeasBS : MeasurableSet BS :=
        MeasurableSet.biUnion S.countable_toSet hmeasS
      have hfinBS : μ BS < ∞ :=
        (measure_biUnion_finset_le S U).trans_lt (ENNReal.sum_lt_top.mpr hfinS)
      have hadd := measure_union_add_inter' (μ := μ) hmeasA BS
      have hfinUnion : μ (U a ∪ BS) < ∞ :=
        (measure_union_le (U a) BS).trans_lt (ENNReal.add_lt_top.mpr ⟨hfinA, hfinBS⟩)
      have hfinInter : μ (U a ∩ BS) < ∞ :=
        (measure_mono Set.inter_subset_left).trans_lt hfinA
      have htoReal_eq : (μ (U a ∪ BS)).toReal + (μ (U a ∩ BS)).toReal =
          (μ (U a)).toReal + (μ BS).toReal := by
        rw [← ENNReal.toReal_add hfinUnion.ne hfinInter.ne, hadd,
          ENNReal.toReal_add hfinA.ne hfinBS.ne]
      have hinter_le : (μ (U a ∩ BS)).toReal ≤ ∑ t ∈ S, (μ (U a ∩ U t)).toReal := by
        have heq_set : U a ∩ BS = ⋃ t ∈ S, (U a ∩ U t) := Set.inter_iUnion₂ _ _
        have hle_enn : μ (U a ∩ BS) ≤ ∑ t ∈ S, μ (U a ∩ U t) := by
          rw [heq_set]
          exact measure_biUnion_finset_le S fun t ↦ U a ∩ U t
        have hsum_fin : (∑ t ∈ S, μ (U a ∩ U t)) < ∞ :=
          ENNReal.sum_lt_top.mpr fun t _ ↦
            (measure_mono Set.inter_subset_left).trans_lt hfinA
        exact (ENNReal.toReal_mono hsum_fin.ne hle_enn).trans_eq
          (ENNReal.toReal_sum fun t _ ↦
            ((measure_mono Set.inter_subset_left).trans_lt hfinA).ne)
      have hord : (∑ s ∈ insert a S, ∑ t ∈ (insert a S).erase s, (μ (U s ∩ U t)).toReal) =
          2 * (∑ t ∈ S, (μ (U a ∩ U t)).toReal) +
            ∑ s ∈ S, ∑ t ∈ S.erase s, (μ (U s ∩ U t)).toReal := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha]
        have hinner (s : ι) (hs : s ∈ S) :
            (∑ t ∈ (insert a S).erase s, (μ (U s ∩ U t)).toReal) =
              (μ (U s ∩ U a)).toReal + ∑ t ∈ S.erase s, (μ (U s ∩ U t)).toReal := by
          have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
          rw [Finset.erase_insert_of_ne hsa.symm, Finset.sum_insert
            (fun h ↦ ha (Finset.mem_of_mem_erase h))]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hsymm : (∑ s ∈ S, (μ (U s ∩ U a)).toReal) = ∑ t ∈ S, (μ (U a ∩ U t)).toReal :=
          Finset.sum_congr rfl fun s _ ↦ by rw [Set.inter_comm]
        linarith
      have hU_insert : (⋃ t ∈ insert a S, U t) = U a ∪ BS := by
        ext x
        simp [BS]
      rw [Finset.sum_insert ha, hU_insert, hord]
      linarith [ih hmeasS hfinS]

/-- Forward-order greedy accumulator matching `main-arxiv.tex:579-581`: scan `t` in list order,
adding `t` to `acc` iff `t` is dissimilar from all `s ∈ acc`. -/
private def greedyDissimilarAcc {d n : ℕ} {O : Fin n → Box d} (P : BoxClassPartition O) :
    Finset (Fin P.numClasses) → List (Fin P.numClasses) → Finset (Fin P.numClasses)
  | acc, [] => acc
  | acc, t :: rest =>
      let acc' := if ∀ s ∈ acc, AreDissimilarTypes n (P.classType s) (P.classType t)
        then insert t acc else acc
      greedyDissimilarAcc P acc' rest

private theorem subset_greedyDissimilarAcc {d n : ℕ} {O : Fin n → Box d} (P : BoxClassPartition O)
    (acc : Finset (Fin P.numClasses)) (L : List (Fin P.numClasses)) :
    acc ⊆ greedyDissimilarAcc P acc L := by
  induction L generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons t rest ih =>
      simp only [greedyDissimilarAcc]
      split_ifs
      · exact (Finset.subset_insert t acc).trans (ih _)
      · exact ih _

private theorem pairwise_dissimilar_greedyDissimilarAcc {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O)
    (acc : Finset (Fin P.numClasses)) (L : List (Fin P.numClasses))
    (hacc : (acc : Set (Fin P.numClasses)).Pairwise fun s t ↦
      AreDissimilarTypes n (P.classType s) (P.classType t)) :
    ((greedyDissimilarAcc P acc L : Finset _) : Set (Fin P.numClasses)).Pairwise fun s t ↦
      AreDissimilarTypes n (P.classType s) (P.classType t) := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
      simp only [greedyDissimilarAcc]
      split_ifs with hall
      · apply ih
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (hall b hb').symm
        · exact hall a ha'
        · exact hacc ha' hb' hab
      · exact ih acc hacc

private theorem exists_witness_greedyDissimilarAcc {d n : ℕ} (hn : 2 ≤ n)
    {O : Fin n → Box d} (P : BoxClassPartition O)
    (acc : Finset (Fin P.numClasses)) (L : List (Fin P.numClasses))
    (hsorted : L.Pairwise fun a b ↦ P.classVol b ≤ P.classVol a)
    (hacc_ge : ∀ s ∈ acc, ∀ b ∈ L, P.classVol b ≤ P.classVol s) :
    ∀ t ∈ L, ∃ s ∈ greedyDissimilarAcc P acc L,
      AreSimilarTypes n (P.classType s) (P.classType t) ∧ P.classVol t ≤ P.classVol s := by
  induction L generalizing acc with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
      rcases List.pairwise_cons.mp hsorted with ⟨ha_rest, hrest_sorted⟩
      simp only [greedyDissimilarAcc]
      let acc' := if ∀ s ∈ acc, AreDissimilarTypes n (P.classType s) (P.classType a)
        then insert a acc else acc
      have hacc'_ge : ∀ s ∈ acc', ∀ b ∈ rest, P.classVol b ≤ P.classVol s := by
        intro s hs b hb
        dsimp only [acc'] at hs
        split_ifs at hs with hall
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact ha_rest b hb
          · exact hacc_ge s hs' b (List.mem_cons_of_mem a hb)
        · exact hacc_ge s hs b (List.mem_cons_of_mem a hb)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht_rest
      · by_cases hall : ∀ s ∈ acc, AreDissimilarTypes n (P.classType s) (P.classType t)
        · have ht_mem : t ∈ acc' := by
            dsimp only [acc']
            split_ifs
            exact Finset.mem_insert_self t acc
          exact ⟨t, subset_greedyDissimilarAcc P acc' rest ht_mem,
            AreSimilarTypes.refl hn (P.classType t), le_rfl⟩
        · push Not at hall
          rcases hall with ⟨s, hs, hnot_dis⟩
          have hsim : AreSimilarTypes n (P.classType s) (P.classType t) :=
            not_areDissimilarTypes_iff.mp hnot_dis
          have hs_mem : s ∈ acc' := by
            dsimp only [acc']
            split_ifs
            · exact Finset.mem_insert_of_mem hs
            · exact hs
          exact ⟨s, subset_greedyDissimilarAcc P acc' rest hs_mem, hsim,
            hacc_ge s hs t List.mem_cons_self⟩
      · exact ih acc' hrest_sorted hacc'_ge t ht_rest

/-- Crucial numerical inequality combining `(8 log₂ n + 1)^d (1 + 1 / n^2)` and `n` into
`2^{3d + 1} log₂^d(n)` for all `n ≥ 2` and `d : ℕ`. -/
private theorem min_class_factor_le_two_pow {d n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≤ (2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d ∨
      (8 * Real.logb 2 n + 1) ^ d * (1 + 1 / (n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d := by
  have hlog_ge_one : 1 ≤ Real.logb 2 n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by norm_num) h2
  have hrhs_eq : (2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d =
      2 * (8 * Real.logb 2 n) ^ d := by
    rw [pow_succ', show (2 : ℝ) ^ (3 * d) = (8 : ℝ) ^ d by
      rw [pow_mul]; norm_num, mul_assoc, ← mul_pow]
  rw [hrhs_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · left
    have h8 : (1 : ℝ) ≤ (8 * Real.logb 2 (2 : ℕ)) ^ d :=
      one_le_pow₀ (by linarith)
    push_cast at h8 ⊢
    linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
  · cases d with
    | zero =>
        right
        push_cast
        norm_num
    | succ d' =>
        left
        have h8 : (8 : ℝ) ≤ (8 * Real.logb 2 (3 : ℕ)) ^ (d' + 1) := by
          calc (8 : ℝ) = 8 ^ 1 := (pow_one 8).symm
            _ ≤ (8 * Real.logb 2 (3 : ℕ)) ^ 1 := by gcongr; linarith
            _ ≤ (8 * Real.logb 2 (3 : ℕ)) ^ (d' + 1) :=
                pow_le_pow_right₀ (by linarith) (by omega)
        push_cast at h8 ⊢
        linarith
  have hn_ge_4 : 4 ≤ n := Nat.succ_le_of_lt hn4
  by_cases hd : (d : ℝ) ≤ 4 * Real.logb 2 n
  · right
    have hpos8 : 0 < 8 * Real.logb 2 n := by positivity
    have hratio : (8 * Real.logb 2 n + 1) ^ d =
        (8 * Real.logb 2 n) ^ d * (1 + 1 / (8 * Real.logb 2 n)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hrew : (8 * Real.logb 2 n + 1) ^ d * (1 + 1 / (n : ℝ) ^ 2) =
        ((1 + 1 / (8 * Real.logb 2 n)) ^ d * (1 + 1 / (n : ℝ) ^ 2)) *
          (8 * Real.logb 2 n) ^ d := by
      rw [hratio]
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hexp1 : (1 + 1 / (8 * Real.logb 2 n)) ^ d ≤ Real.exp (1 / 2) := by
      have h1le : 1 + 1 / (8 * Real.logb 2 n) ≤ Real.exp (1 / (8 * Real.logb 2 n)) := by
        linarith [Real.add_one_le_exp (1 / (8 * Real.logb 2 n))]
      calc (1 + 1 / (8 * Real.logb 2 n)) ^ d
          ≤ (Real.exp (1 / (8 * Real.logb 2 n))) ^ d :=
            pow_le_pow_left₀ (by positivity) h1le d
        _ = Real.exp ((d : ℝ) * (1 / (8 * Real.logb 2 n))) := (Real.exp_nat_mul _ d).symm
        _ ≤ Real.exp (1 / 2) := by
            apply Real.exp_le_exp.mpr
            rw [mul_one_div, div_le_div_iff₀ hpos8 zero_lt_two]
            linarith
    have hexp_half : Real.exp (1 / 2) ≤ 32 / 17 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ (32 / 17 : ℝ) * (32 / 17) := by
        have hsq' : (Real.exp (1 / 2)) ^ 2 ≤ (32 / 17 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        simpa only [sq] using hsq'
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hsq
    have hn_sq : 1 + 1 / (n : ℝ) ^ 2 ≤ 17 / 16 := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge_4
        nlinarith
      have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
      linarith
    calc (1 + 1 / (8 * Real.logb 2 n)) ^ d * (1 + 1 / (n : ℝ) ^ 2)
        ≤ (32 / 17 : ℝ) * (17 / 16) :=
          mul_le_mul (hexp1.trans hexp_half) hn_sq (by positivity) (by norm_num)
      _ = 2 := by norm_num
  · left
    push Not at hd
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ d := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have h1 : Real.logb 2 n < d := by linarith
      calc (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 n) :=
            (Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos).symm
        _ ≤ (2 : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h1.le
        _ = (2 : ℝ) ^ d := Real.rpow_natCast 2 d
    have h2_le_8 : (2 : ℝ) ^ d ≤ (8 * Real.logb 2 n) ^ d :=
      pow_le_pow_left₀ zero_le_two (by linarith) d
    linarith [show 0 ≤ (8 * Real.logb 2 n) ^ d by positivity]

/-- **Lemma 5 (`lem:quotient`, `main-arxiv.tex:538-541, 575-595`)**:
For every `n ≥ 2` and every shape-class partition `C₁, …, C_m` of `O₁, …, O_n`,
`∑_{t=1}^m Vol(U_t) ≤ 2^{3d + 1} log₂^d(n) · V`. -/
theorem lem_quotient {d n : ℕ} (hn : 2 ≤ n) (O : Fin n → Box d)
    (P : BoxClassPartition O) :
    ∑ t : Fin P.numClasses, P.classVol t ≤
      (2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d * kleeVolume O := by
  classical
  have hV_nonneg : 0 ≤ kleeVolume O := kleeVolume_nonneg O
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have htriv : ∑ t : Fin P.numClasses, P.classVol t ≤ (n : ℝ) * kleeVolume O := by
    calc ∑ t : Fin P.numClasses, P.classVol t
        ≤ ∑ _t : Fin P.numClasses, kleeVolume O :=
          Finset.sum_le_sum fun t _ ↦ P.classVol_le_kleeVolume t
      _ = (P.numClasses : ℝ) * kleeVolume O := by simp
      _ ≤ (n : ℝ) * kleeVolume O :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.numClasses_le) hV_nonneg
  rcases min_class_factor_le_two_pow (d := d) hn with hn_le | hfactor_le
  · exact htriv.trans (mul_le_mul_of_nonneg_right hn_le hV_nonneg)
  -- Tie-broken linear order descending by `P.classVol` (`main-arxiv.tex:576`)
  let rOrder : Fin P.numClasses → Fin P.numClasses → Prop :=
    fun a b ↦ P.classVol b < P.classVol a ∨ (P.classVol b = P.classVol a ∧ a ≤ b)
  have : Std.Total rOrder := ⟨fun a b ↦ by
    rcases lt_trichotomy (P.classVol b) (P.classVol a) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)⟩
  have : Std.Antisymm rOrder := ⟨fun a b hab hba ↦ by
    rcases hab with h1 | ⟨h1, hab'⟩ <;> rcases hba with h2 | ⟨h2, hba'⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm hab' hba'⟩
  have : IsTrans (Fin P.numClasses) rOrder := ⟨fun a b c hab hbc ↦ by
    rcases hab with h1 | ⟨h1, hab'⟩ <;> rcases hbc with h2 | ⟨h2, hbc'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2.trans_lt h1)
    · exact Or.inl (h2.trans_le h1.le)
    · exact Or.inr ⟨h2.trans h1, hab'.trans hbc'⟩⟩
  let L_sorted : List (Fin P.numClasses) :=
    (Finset.univ : Finset (Fin P.numClasses)).sort rOrder
  have hsorted : L_sorted.Pairwise (fun a b ↦ P.classVol b ≤ P.classVol a) :=
    (Finset.pairwise_sort _ rOrder).imp (by
      rintro a b (hlt | ⟨heq, _⟩)
      · exact hlt.le
      · exact heq.le)
  have hmem_L (t : Fin P.numClasses) : t ∈ L_sorted :=
    (Finset.mem_sort rOrder).mpr (Finset.mem_univ t)
  let T : Finset (Fin P.numClasses) := greedyDissimilarAcc P ∅ L_sorted
  have hT_dis : (T : Set (Fin P.numClasses)).Pairwise fun s t ↦
      AreDissimilarTypes n (P.classType s) (P.classType t) :=
    pairwise_dissimilar_greedyDissimilarAcc P ∅ L_sorted (by simp)
  have hwit_all := exists_witness_greedyDissimilarAcc hn P ∅ L_sorted hsorted (by simp)
  choose wit hwit_mem hwit_sim hwit_vol using fun t : Fin P.numClasses ↦ hwit_all t (hmem_L t)
  -- Step 1 (`eq:1`, `main-arxiv.tex:585`): group classes by their witness `s ∈ T`
  have hstep1 : ∑ t : Fin P.numClasses, P.classVol t ≤
      (8 * Real.logb 2 n + 1) ^ d * ∑ s ∈ T, P.classVol s := by
    calc ∑ t : Fin P.numClasses, P.classVol t
        ≤ ∑ t : Fin P.numClasses, P.classVol (wit t) :=
          Finset.sum_le_sum fun t _ ↦ hwit_vol t
      _ = ∑ s ∈ T, ∑ t ∈ Finset.univ.filter (fun t ↦ wit t = s), P.classVol (wit t) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun t _ ↦ hwit_mem t)]
      _ = ∑ s ∈ T, ((Finset.univ.filter (fun t ↦ wit t = s)).card : ℝ) * P.classVol s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hcongr : ∑ t ∈ Finset.univ.filter (fun t ↦ wit t = s), P.classVol (wit t) =
              ∑ _t ∈ Finset.univ.filter (fun t ↦ wit t = s), P.classVol s :=
            Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, (8 * Real.logb 2 n + 1) ^ d * P.classVol s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hsub_fib : Finset.univ.filter (fun t ↦ wit t = s) ⊆
              Finset.univ.filter (fun t ↦ AreSimilarTypes n (P.classType s) (P.classType t)) := by
            intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨Finset.mem_univ t, ht.2 ▸ hwit_sim t⟩
          have hcard_le : ((Finset.univ.filter (fun t ↦ wit t = s)).card : ℝ) ≤
              (8 * Real.logb 2 n + 1) ^ d :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub_fib)).trans (obs_similar (by omega) P s)
          exact mul_le_mul_of_nonneg_right hcard_le (P.classVol_nonneg s)
      _ = (8 * Real.logb 2 n + 1) ^ d * ∑ s ∈ T, P.classVol s := by rw [← Finset.mul_sum]
  -- Step 2 (`main-arxiv.tex:589-593`): bound `∑ s ∈ T, Vol(U_s)` via Bonferroni + Observation 2
  have hbonf := sum_toReal_le_biUnion_add_half_orderedPairs volume T P.classUnion
    (fun s _ ↦ P.measurableSet_classUnion s) (fun s _ ↦ P.volume_classUnion_lt_top s)
  have hbiU_le : (volume (⋃ s ∈ T, P.classUnion s)).toReal ≤ kleeVolume O := by
    rw [kleeVolume_eq_toReal]
    refine ENNReal.toReal_mono (volume_boxUnion_lt_top O).ne (measure_mono ?_)
    exact Set.iUnion₂_subset fun s _ ↦ P.classUnion_subset_boxUnion s
  have hpair_vol (s : Fin P.numClasses) (hs : s ∈ T) (t : Fin P.numClasses)
      (ht : t ∈ T.erase s) :
      (volume (P.classUnion s ∩ P.classUnion t)).toReal ≤
        ((P.classes s).card * (P.classes t).card : ℝ) * (2 * kleeVolume O / (n : ℝ) ^ 4) := by
    have hts_ne : t ≠ s := (Finset.mem_erase.mp ht).1
    have htT : t ∈ T := Finset.mem_of_mem_erase ht
    have hdis : AreDissimilarTypes n (P.classType s) (P.classType t) :=
      hT_dis hs htT hts_ne.symm
    have hset : P.classUnion s ∩ P.classUnion t =
        ⋃ i ∈ P.classes s, ⋃ j ∈ P.classes t, ((O i).inter (O j)).toSet := by
      ext x
      simp only [Set.mem_inter_iff, P.mem_classUnion_iff, Set.mem_iUnion, exists_prop,
        Box.toSet_inter]
      tauto
    have hle_enn : volume (P.classUnion s ∩ P.classUnion t) ≤
        ∑ i ∈ P.classes s, ∑ j ∈ P.classes t, volume ((O i).inter (O j)).toSet := by
      rw [hset]
      exact (measure_biUnion_finset_le (P.classes s) _).trans
        (Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le (P.classes t) _)
    have hsum_fin : (∑ i ∈ P.classes s, ∑ j ∈ P.classes t,
        volume ((O i).inter (O j)).toSet) < ∞ :=
      ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
        ((O i).inter (O j)).volume_toSet_lt_top
    calc (volume (P.classUnion s ∩ P.classUnion t)).toReal
        ≤ (∑ i ∈ P.classes s, ∑ j ∈ P.classes t,
            volume ((O i).inter (O j)).toSet).toReal :=
          ENNReal.toReal_mono hsum_fin.ne hle_enn
      _ = ∑ i ∈ P.classes s, ∑ j ∈ P.classes t, ((O i).inter (O j)).vol := by
          rw [ENNReal.toReal_sum fun i _ ↦ (ENNReal.sum_lt_top.mpr fun j _ ↦
            ((O i).inter (O j)).volume_toSet_lt_top).ne]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.toReal_sum fun j _ ↦ ((O i).inter (O j)).volume_toSet_lt_top.ne]
          exact Finset.sum_congr rfl fun j _ ↦ (((O i).inter (O j)).vol_eq_toReal).symm
      _ ≤ ∑ _i ∈ P.classes s, ∑ _j ∈ P.classes t, (2 * kleeVolume O / (n : ℝ) ^ 4) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            obs_dissimilar P hdis hi hj
      _ = ((P.classes s).card * (P.classes t).card : ℝ) * (2 * kleeVolume O / (n : ℝ) ^ 4) := by
          simp [mul_assoc]
  have hcards_pair : (∑ s ∈ T, ∑ t ∈ T.erase s,
      ((P.classes s).card * (P.classes t).card : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have hnat : (∑ s ∈ T, ∑ t ∈ T.erase s, (P.classes s).card * (P.classes t).card) ≤ n ^ 2 := by
      calc ∑ s ∈ T, ∑ t ∈ T.erase s, (P.classes s).card * (P.classes t).card
          ≤ ∑ s ∈ T, ∑ t ∈ T, (P.classes s).card * (P.classes t).card :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset (Finset.erase_subset s T)
        _ = (∑ s ∈ T, (P.classes s).card) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum T _ _).symm
        _ ≤ n ^ 2 := Nat.pow_le_pow_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans P.sum_card_classes_le) 2
    exact_mod_cast hnat
  have hstep2 : ∑ s ∈ T, P.classVol s ≤ (1 + 1 / (n : ℝ) ^ 2) * kleeVolume O := by
    have hpairs : (1 / 2 : ℝ) * ∑ s ∈ T, ∑ t ∈ T.erase s,
        (volume (P.classUnion s ∩ P.classUnion t)).toReal ≤
        (1 / (n : ℝ) ^ 2) * kleeVolume O := by
      calc (1 / 2 : ℝ) * ∑ s ∈ T, ∑ t ∈ T.erase s,
              (volume (P.classUnion s ∩ P.classUnion t)).toReal
          ≤ (1 / 2 : ℝ) * ∑ s ∈ T, ∑ t ∈ T.erase s,
              ((P.classes s).card * (P.classes t).card : ℝ) *
                (2 * kleeVolume O / (n : ℝ) ^ 4) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ hpair_vol s hs t ht)
              (by norm_num)
        _ = (1 / 2 : ℝ) * (∑ s ∈ T, ∑ t ∈ T.erase s,
              ((P.classes s).card * (P.classes t).card : ℝ)) *
                (2 * kleeVolume O / (n : ℝ) ^ 4) := by
            simp only [← Finset.sum_mul]
            ring
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (2 * kleeVolume O / (n : ℝ) ^ 4) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcards_pair (by norm_num))
              (div_nonneg (mul_nonneg zero_le_two hV_nonneg) (by positivity))
        _ = (1 / (n : ℝ) ^ 2) * kleeVolume O := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
    have hsum_vol : ∑ s ∈ T, P.classVol s = ∑ s ∈ T, (volume (P.classUnion s)).toReal :=
      Finset.sum_congr rfl fun s _ ↦ P.classVol_eq_toReal s
    calc ∑ s ∈ T, P.classVol s
        ≤ kleeVolume O + (1 / (n : ℝ) ^ 2) * kleeVolume O := by
          rw [hsum_vol]
          linarith [hbonf, hbiU_le, hpairs]
      _ = (1 + 1 / (n : ℝ) ^ 2) * kleeVolume O := by ring
  calc ∑ t : Fin P.numClasses, P.classVol t
      ≤ (8 * Real.logb 2 n + 1) ^ d * ∑ s ∈ T, P.classVol s := hstep1
    _ ≤ (8 * Real.logb 2 n + 1) ^ d * ((1 + 1 / (n : ℝ) ^ 2) * kleeVolume O) :=
        mul_le_mul_of_nonneg_left hstep2 (pow_nonneg (by linarith) d)
    _ = ((8 * Real.logb 2 n + 1) ^ d * (1 + 1 / (n : ℝ) ^ 2)) * kleeVolume O := by ring
    _ ≤ (2 : ℝ) ^ (3 * d + 1) * (Real.logb 2 n) ^ d * kleeVolume O :=
        mul_le_mul_of_nonneg_right hfactor_le hV_nonneg

end Papers.arxiv_2410_00996
