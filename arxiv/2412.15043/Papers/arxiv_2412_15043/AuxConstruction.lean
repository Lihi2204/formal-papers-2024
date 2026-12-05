/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.DyadicScheme

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Auxiliary Backward Conditional Quantile Construction

Formalization of Section 5.2.2 of Grama and Nussbaum, reconstructing an
independent tuple `ξ̃_0, ..., ξ̃_n` from an already-constructed target sum `S̃` via backward
sequential conditional quantile transformations, repaired via Gram–Schmidt orthogonalized
Gaussians so that the auxiliary normal variables remain independent of `S̃` even when `S̃` is a
function of `∑ i, η i` and auxiliary independent data `W`.

## Main declarations

* `Papers.arxiv_2412_15043.auxPrefixVar`, `Papers.arxiv_2412_15043.auxOrthGaussVar`,
  `Papers.arxiv_2412_15043.auxOrthGauss`, `Papers.arxiv_2412_15043.auxSumAndOrthVar`,
  `Papers.arxiv_2412_15043.auxSumAndOrthTuple`: Gram–Schmidt orthogonalized centered Gaussians
  `Z_r = V_r η_r - v_r ∑_{i < r} η_i` (`1 ≤ r < n`) together with `hasLaw_pi_auxSumAndOrthTuple`,
  `iIndepFun_auxSumAndOrthTuple`, `hasLaw_auxOrthGauss`, `iIndepFun_auxOrthGauss`,
  `indepFun_sum_auxOrthGauss`, and `indepFun_comp_sum_auxOrthGauss`.
* `Papers.arxiv_2412_15043.auxBackwardMap`, `Papers.arxiv_2412_15043.auxBackwardTuple`:
  backward sequential conditional quantile decomposition and
  `auxBackwardTuple_sum`, `auxBackwardTuple_eq_map`, `measurable_auxBackwardMap`, and
  `measurable_auxBackwardTuple`.
* `Papers.arxiv_2412_15043.lemma_AUX_CNSTR`,
  `Papers.arxiv_2412_15043.lemma_AUX_CNSTR_of_joint_iIndepFun`,
  `Papers.arxiv_2412_15043.lemma_AUX_CNSTR_orthGauss`: full proof of Lemma `AUX-CNSTR` and its
  Gram–Schmidt instantiation when `S̃` depends measurably on `(∑ i, η i, W)`.
* `Papers.arxiv_2412_15043.aux_raw_counterexample`: concrete counterexample on
  `(gaussianReal 0 1).prod (gaussianReal 0 1)` showing why un-orthogonalized raw `η₁` fails
  `HasLaw ... (gaussianReal 0 1) P` when `S̃ = η₀ + η₁` (second moment `1 + 1 / √2 ≠ 1`).

## Source correspondence

* `main.tex`: Section 5.2.2 (`\label{sec:AUX-CON}`, lines
  1002–1057) and Lemma `\label{Lemma AUX-CNSTR}` (lines 1048–1056).

## Formalization Notes

* In Lemma `\label{Lemma AUX-CNSTR}` (`main.tex`, lines 1018–1030
  and 1048–1056), the raw statement omits independence between `S̃_n` and `(η_1, ..., η_n)`,
  which fails in the paper's own application in Section 5.2.3 (lines 1197–1205) where
  `S̃_n = Ỹ_{m, j}^m` depends on `∑_{i ∈ I_{m, j}^m} W_i^m` (`aux_raw_counterexample`). Replacing
  the raw normals with the orthogonalized Gaussians `auxOrthGauss` restores independence and
  repairs the construction (`lemma_AUX_CNSTR_orthGauss`).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Independence Swapping Helpers -/

section Helpers

private lemma indepFun_prodMk_swap {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun (fun ω ↦ (X ω, Z ω)) Y P := by
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, Z ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hZ)).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hXZ : IndepFun X Z P := hXYZ.comp measurable_fst measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hZ) hY]
  refine Measure.ext_prod₃' fun {s u t} hs hu ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hX.prodMk hZ).prodMk hY) ((hs.prod hu).prod ht),
    Measure.prod_prod (s ×ˢ u) t,
    Measure.map_apply_of_aemeasurable (hX.prodMk hZ) (hs.prod hu),
    Measure.map_apply_of_aemeasurable hY ht]
  have hpre1 : (fun ω ↦ ((X ω, Z ω), Y ω)) ⁻¹' ((s ×ˢ u) ×ˢ t) =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) ∩ Z ⁻¹' u := by
    ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff]; tauto
  have hpre2 : (fun ω ↦ (X ω, Z ω)) ⁻¹' (s ×ˢ u) = X ⁻¹' s ∩ Z ⁻¹' u := by
    ext ω; simp [mem_prod]
  have hpre3 : (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) = X ⁻¹' s ∩ Y ⁻¹' t := by
    ext ω; simp [mem_prod]
  rw [hpre1, hXYZ.measure_inter_preimage_eq_mul (s ×ˢ t) u (hs.prod ht) hu, hpre3,
    hXY.measure_inter_preimage_eq_mul s t hs ht, hpre2,
    hXZ.measure_inter_preimage_eq_mul s u hs hu, mul_right_comm]

private lemma marginals_and_indepFun_of_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {X : Ω → α} {Y : Ω → β} (h : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) :
    HasLaw X μ P ∧ HasLaw Y ν P ∧ IndepFun X Y P := by
  have hX : HasLaw X μ P := by
    refine ⟨measurable_fst.comp_aemeasurable h.aemeasurable, ?_⟩
    have h1 : P.map X = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.aemeasurable]; rfl
    rw [h1, h.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hY : HasLaw Y ν P := by
    refine ⟨measurable_snd.comp_aemeasurable h.aemeasurable, ?_⟩
    have h1 : P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.aemeasurable]; rfl
    rw [h1, h.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun X Y P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      hX.map_eq, hY.map_eq]
    exact h.map_eq
  exact ⟨hX, hY, hind⟩

end Helpers

/-! ### Gram–Schmidt Orthogonalized Gaussians -/

section AuxOrthGauss

/-- Prefix variance sum `V_r = ∑_{i < r} v_i` for Gram–Schmidt orthogonalization of
independent Gaussians. -/
def auxPrefixVar {n : ℕ} (v : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ i : Fin n, if i.1 < r.1 then v i else 0

/-- Unfolding lemma for `auxPrefixVar`. -/
lemma auxPrefixVar_def {n : ℕ} (v : Fin n → ℝ) (r : Fin n) :
    auxPrefixVar v r = ∑ i : Fin n, if i.1 < r.1 then v i else 0 := by rfl

/-- At index `0`, the prefix variance sum is `0`. -/
@[simp] lemma auxPrefixVar_zero {n : ℕ} (v : Fin (n + 1) → ℝ) : auxPrefixVar v 0 = 0 := by
  simp [auxPrefixVar_def]

/-- Prefix variance sum commutes with restriction along `Fin.castSucc`. -/
lemma auxPrefixVar_castSucc {n : ℕ} (v : Fin (n + 1) → ℝ) (r : Fin n) :
    auxPrefixVar (v ∘ Fin.castSucc) r = auxPrefixVar v r.castSucc := by
  rw [auxPrefixVar_def, auxPrefixVar_def, Fin.sum_univ_castSucc]
  simp [show ¬ n < r.1 by omega]

/-- Prefix variance sum at `Fin.last n` equals the sum over all `Fin n` prefix entries. -/
lemma auxPrefixVar_last {n : ℕ} (v : Fin (n + 1) → ℝ) :
    auxPrefixVar v (Fin.last n) = ∑ i : Fin n, v i.castSucc := by
  rw [auxPrefixVar_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

/-- Nonnegativity of `auxPrefixVar` when all variances are nonnegative. -/
lemma auxPrefixVar_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (r : Fin n) :
    0 ≤ auxPrefixVar v r := by
  rw [auxPrefixVar_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hv i; exact le_rfl]

/-- Strict positivity of `auxPrefixVar v r` whenever `0 < r.1` and `∀ i, 0 < v i`. -/
lemma auxPrefixVar_pos {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {r : Fin n} (hr : 0 < r.1) :
    0 < auxPrefixVar v r := by
  rw [auxPrefixVar_def]
  have hn : 0 < n := lt_trans hr r.2
  have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  refine Finset.sum_pos' (fun i _ ↦ by split_ifs <;> [exact (hv i).le; exact le_rfl])
    ⟨⟨0, hn⟩, hmem, ?_⟩
  simpa [hr] using hv ⟨0, hn⟩

/-- Variance `V_r ^ 2 * v_r + v_r ^ 2 * V_r` of the `r`-th Gram–Schmidt orthogonalized
Gaussian. -/
def auxOrthGaussVar {n : ℕ} (v : Fin n → ℝ) (r : Fin n) : ℝ :=
  auxPrefixVar v r ^ 2 * v r + v r ^ 2 * auxPrefixVar v r

/-- Unfolding lemma for `auxOrthGaussVar`. -/
lemma auxOrthGaussVar_def {n : ℕ} (v : Fin n → ℝ) (r : Fin n) :
    auxOrthGaussVar v r = auxPrefixVar v r ^ 2 * v r + v r ^ 2 * auxPrefixVar v r := by rfl

/-- Variance of `auxOrthGauss` commutes with `Fin.castSucc`. -/
lemma auxOrthGaussVar_castSucc {n : ℕ} (v : Fin (n + 1) → ℝ) (r : Fin n) :
    auxOrthGaussVar (v ∘ Fin.castSucc) r = auxOrthGaussVar v r.castSucc := by
  rw [auxOrthGaussVar_def, auxOrthGaussVar_def, auxPrefixVar_castSucc]; rfl

/-- Strict positivity of `auxOrthGaussVar v r` for `0 < r.1` when `∀ i, 0 < v i`. -/
lemma auxOrthGaussVar_pos {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {r : Fin n}
    (hr : 0 < r.1) : 0 < auxOrthGaussVar v r := by
  rw [auxOrthGaussVar_def]
  have hV := auxPrefixVar_pos hv hr
  have hvr := hv r
  positivity

/-- Strict positivity of `auxOrthGaussVar v r.succ` for every `r : Fin n`. -/
lemma auxOrthGaussVar_succ_pos {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) (r : Fin n) :
    0 < auxOrthGaussVar v r.succ :=
  auxOrthGaussVar_pos hv (by simp)

/-- Gram–Schmidt orthogonalized Gaussian `Z_r = V_r * η_r - v_r * ∑_{i < r} η_i`. -/
def auxOrthGauss {n : ℕ} {Ω : Type*} (v : Fin n → ℝ) (η : Fin n → Ω → ℝ) (r : Fin n)
    (ω : Ω) : ℝ :=
  auxPrefixVar v r * η r ω - v r * ∑ i : Fin n, if i.1 < r.1 then η i ω else 0

/-- Unfolding lemma for `auxOrthGauss`. -/
lemma auxOrthGauss_def {n : ℕ} {Ω : Type*} (v : Fin n → ℝ) (η : Fin n → Ω → ℝ) (r : Fin n)
    (ω : Ω) : auxOrthGauss v η r ω =
      auxPrefixVar v r * η r ω - v r * ∑ i : Fin n, if i.1 < r.1 then η i ω else 0 := by rfl

/-- Measurability of `auxOrthGauss v η r`. -/
@[fun_prop] lemma measurable_auxOrthGauss {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin n → ℝ) {η : Fin n → Ω → ℝ} (hη : ∀ i, Measurable (η i)) (r : Fin n) :
    Measurable (auxOrthGauss v η r) := by
  simp_rw [funext (auxOrthGauss_def v η r)]
  refine (measurable_const.mul (hη r)).sub (measurable_const.mul (Finset.measurable_sum _ ?_))
  intro i _; split_ifs <;> [exact hη i; exact measurable_const]

/-- `auxOrthGauss` commutes with restriction along `Fin.castSucc`. -/
lemma auxOrthGauss_castSucc {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ) (η : Fin (n + 1) → Ω → ℝ)
    (r : Fin n) (ω : Ω) :
    auxOrthGauss (v ∘ Fin.castSucc) (η ∘ Fin.castSucc) r ω = auxOrthGauss v η r.castSucc ω := by
  rw [auxOrthGauss_def, auxOrthGauss_def, auxPrefixVar_castSucc, Fin.sum_univ_castSucc]
  simp [show ¬ n < r.1 by omega]

/-- At `Fin.last n`, `auxOrthGauss v η (Fin.last n)` equals
`(∑ i, v i.castSucc) * η (Fin.last n) - v (Fin.last n) * ∑ i, η i.castSucc`. -/
lemma auxOrthGauss_last {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ) (η : Fin (n + 1) → Ω → ℝ)
    (ω : Ω) :
    auxOrthGauss v η (Fin.last n) ω =
      (∑ i : Fin n, v i.castSucc) * η (Fin.last n) ω -
        v (Fin.last n) * ∑ i : Fin n, η i.castSucc ω := by
  rw [auxOrthGauss_def, auxPrefixVar_last, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

/-- Variance tuple combining `∑ i, v i` at index `0` and `auxOrthGaussVar v i` for `1 ≤ i`. -/
def auxSumAndOrthVar {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i.1 = 0 then ∑ j : Fin (n + 1), v j else auxOrthGaussVar v i

/-- Unfolding lemma for `auxSumAndOrthVar`. -/
lemma auxSumAndOrthVar_def {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    auxSumAndOrthVar v i =
      if i.1 = 0 then ∑ j : Fin (n + 1), v j else auxOrthGaussVar v i := by rfl

/-- At index `0`, `auxSumAndOrthVar v 0` is the total variance `∑ j, v j`. -/
@[simp] lemma auxSumAndOrthVar_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    auxSumAndOrthVar v 0 = ∑ j : Fin (n + 1), v j := by
  simp [auxSumAndOrthVar_def]

/-- At index `r.succ`, `auxSumAndOrthVar v r.succ` equals `auxOrthGaussVar v r.succ`. -/
lemma auxSumAndOrthVar_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (r : Fin n) :
    auxSumAndOrthVar v r.succ = auxOrthGaussVar v r.succ := by
  simp [auxSumAndOrthVar_def]

/-- Strict positivity of `auxSumAndOrthVar v i` for all `i : Fin (n + 1)`. -/
lemma auxSumAndOrthVar_pos {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    (i : Fin (n + 1)) : 0 < auxSumAndOrthVar v i := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · rw [auxSumAndOrthVar_zero]
    exact Finset.sum_pos (fun j _ ↦ hv j) Finset.univ_nonempty
  · rw [auxSumAndOrthVar_succ]
    exact auxOrthGaussVar_succ_pos hv r

/-- Tuple combining `∑ j, η j` at index `0` and `auxOrthGauss v η i` for `1 ≤ i`. -/
def auxSumAndOrthTuple {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ) (η : Fin (n + 1) → Ω → ℝ)
    (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  if i.1 = 0 then ∑ j : Fin (n + 1), η j ω else auxOrthGauss v η i ω

/-- Unfolding lemma for `auxSumAndOrthTuple`. -/
lemma auxSumAndOrthTuple_def {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ) (η : Fin (n + 1) → Ω → ℝ)
    (i : Fin (n + 1)) (ω : Ω) : auxSumAndOrthTuple v η i ω =
      if i.1 = 0 then ∑ j : Fin (n + 1), η j ω else auxOrthGauss v η i ω := by rfl

/-- At index `0`, `auxSumAndOrthTuple v η 0 ω` equals `∑ j, η j ω`. -/
@[simp] lemma auxSumAndOrthTuple_zero {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ)
    (η : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    auxSumAndOrthTuple v η 0 ω = ∑ j : Fin (n + 1), η j ω := by
  simp [auxSumAndOrthTuple_def]

/-- At index `r.succ`, `auxSumAndOrthTuple v η r.succ ω` equals `auxOrthGauss v η r.succ ω`. -/
lemma auxSumAndOrthTuple_succ {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ)
    (η : Fin (n + 1) → Ω → ℝ) (r : Fin n) (ω : Ω) :
    auxSumAndOrthTuple v η r.succ ω = auxOrthGauss v η r.succ ω := by
  simp [auxSumAndOrthTuple_def]

/-- Measurability of `auxSumAndOrthTuple v η i`. -/
@[fun_prop] lemma measurable_auxSumAndOrthTuple {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin (n + 1) → ℝ) {η : Fin (n + 1) → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    (i : Fin (n + 1)) : Measurable (auxSumAndOrthTuple v η i) := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp_rw [funext (auxSumAndOrthTuple_zero v η)]
    exact Finset.measurable_sum _ fun j _ ↦ hη j
  · simp_rw [funext (auxSumAndOrthTuple_succ v η r)]
    exact measurable_auxOrthGauss v hη r.succ

private noncomputable def auxSumAndOrthLinearMap {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x i ↦
  if i.1 = 0 then ∑ j : Fin (n + 1), x j
  else auxPrefixVar v i * x i - v i * ∑ j : Fin (n + 1), if j.1 < i.1 then x j else 0

private lemma measurable_auxSumAndOrthLinearMap {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Measurable (auxSumAndOrthLinearMap v) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [auxSumAndOrthLinearMap]
  split_ifs
  · exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  · refine (measurable_const.mul (measurable_pi_apply i)).sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
    split_ifs <;> [exact measurable_pi_apply j; exact measurable_const]

private lemma auxSumAndOrthTuple_eq_linearMap {n : ℕ} {Ω : Type*} (v : Fin (n + 1) → ℝ)
    (η : Fin (n + 1) → Ω → ℝ) (ω : Ω) (i : Fin (n + 1)) :
    auxSumAndOrthTuple v η i ω = auxSumAndOrthLinearMap v (fun j ↦ η j ω) i := by
  dsimp only [auxSumAndOrthLinearMap]
  rw [auxSumAndOrthTuple_def, auxOrthGauss_def]

/-- Master joint product-Gaussian law for `auxSumAndOrthTuple`: for independent centered Gaussians
`η : Fin (n + 1) → Ω → ℝ` with positive variances `v`, the tuple combining `∑ i, η i` and
`auxOrthGauss v η r.succ` (`r : Fin n`) has exact product law
`Measure.pi (fun i ↦ gaussianReal 0 (auxSumAndOrthVar v i).toNNReal)`. -/
theorem hasLaw_pi_auxSumAndOrthTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {v : Fin (n + 1) → ℝ} (_ : ∀ i, 0 < v i)
      {η : Fin (n + 1) → Ω → ℝ} (_ : iIndepFun η P) (_ : ∀ i, Measurable (η i))
      (_ : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P),
      HasLaw (fun ω i ↦ auxSumAndOrthTuple v η i ω)
        (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal 0 (auxSumAndOrthVar v i).toNNReal) P
  | 0, v, _, η, hη_indep, _, hη_law => by
    have hpi := hη_indep.hasLaw_pi hη_law
    have hfun : (fun ω (i : Fin 1) ↦ auxSumAndOrthTuple v η i ω) = fun ω i ↦ η i ω := by
      ext ω i; rw [Fin.eq_zero i, auxSumAndOrthTuple_zero]; simp
    have hvar : (fun i : Fin 1 ↦ gaussianReal 0 (auxSumAndOrthVar v i).toNNReal) =
        fun i : Fin 1 ↦ gaussianReal 0 (v i).toNNReal := by
      ext i; rw [Fin.eq_zero i, auxSumAndOrthVar_zero]; simp
    rwa [hfun, hvar]
  | n + 1, v, hv, η, hη_indep, hη_meas, hη_law => by
    let v' : Fin (n + 1) → ℝ := v ∘ Fin.castSucc
    let η' : Fin (n + 1) → Ω → ℝ := η ∘ Fin.castSucc
    have hv' : ∀ j, 0 < v' j := fun j ↦ hv j.castSucc
    have hη'_indep : iIndepFun η' P :=
      iIndepFun.precomp (g := Fin.castSucc) (Fin.castSucc_injective (n + 1)) hη_indep
    have hη'_meas : ∀ j, Measurable (η' j) := fun j ↦ hη_meas j.castSucc
    have hη'_law : ∀ j, HasLaw (η' j) (gaussianReal 0 (v' j).toNNReal) P :=
      fun j ↦ hη_law j.castSucc
    have ih := hasLaw_pi_auxSumAndOrthTuple hv' hη'_indep hη'_meas hη'_law
    let S' : Ω → ℝ := fun ω ↦ auxSumAndOrthTuple v' η' 0 ω
    let Z_rest : Ω → Fin n → ℝ := fun ω r ↦ auxSumAndOrthTuple v' η' r.succ ω
    let η_last : Ω → ℝ := η (Fin.last (n + 1))
    let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp0 := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ gaussianReal 0 (auxSumAndOrthVar v' i).toNNReal) 0).hasLaw.comp ih
    have hpair_eq0 : (e₀ ∘ fun ω i ↦ auxSumAndOrthTuple v' η' i ω) =
        fun ω ↦ (S' ω, Z_rest ω) := by
      ext ω <;> [simp [e₀, S']; (simp [e₀, Z_rest]; rfl)]
    rw [hpair_eq0] at hmp0
    have h_suc0 : (fun r : Fin n ↦
          gaussianReal 0 (auxSumAndOrthVar v' ((0 : Fin (n + 1)).succAbove r)).toNNReal) =
        fun r : Fin n ↦ gaussianReal 0 (auxSumAndOrthVar v' r.succ).toNNReal := by
      ext r; simp
    rw [h_suc0] at hmp0
    obtain ⟨hS'_law, hZ_rest_law, hS'_Z_indep⟩ := marginals_and_indepFun_of_hasLaw_prod hmp0
    have hη_pi := hη_indep.hasLaw_pi hη_law
    let e_last_in := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
    have hmp_last := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 2) ↦ gaussianReal 0 (v i).toNNReal)
      (Fin.last (n + 1))).hasLaw.comp hη_pi
    have hpair_last : (e_last_in ∘ fun ω i ↦ η i ω) =
        fun ω ↦ (η_last ω, fun j ↦ η' j ω) := by
      ext ω <;> [simp [e_last_in, η_last]; (simp [e_last_in, η']; rfl)]
    rw [hpair_last] at hmp_last
    obtain ⟨hη_last_law, _, h_last_η'_indep⟩ := marginals_and_indepFun_of_hasLaw_prod hmp_last
    have h_η'_last_indep : IndepFun (fun ω j ↦ η' j ω) η_last P := h_last_η'_indep.symm
    have hSZ_last_indep : IndepFun (fun ω ↦ (S' ω, Z_rest ω)) η_last P := by
      have hcomp_eq : (fun ω ↦ e₀ (auxSumAndOrthLinearMap v' (fun j ↦ η' j ω))) =
          fun ω ↦ (S' ω, Z_rest ω) := by
        ext ω <;> [simp [e₀, S', auxSumAndOrthTuple_eq_linearMap];
          (simp [e₀, Z_rest, auxSumAndOrthTuple_eq_linearMap]; rfl)]
      have hcomp := h_η'_last_indep.comp
        (e₀.measurable.comp (measurable_auxSumAndOrthLinearMap v')) measurable_id
      change IndepFun (fun ω ↦ e₀ (auxSumAndOrthLinearMap v' (fun j ↦ η' j ω))) η_last P at hcomp
      rwa [hcomp_eq] at hcomp
    have hS'_last_Z_indep : IndepFun (fun ω ↦ (S' ω, η_last ω)) Z_rest P :=
      indepFun_prodMk_swap hS'_law.aemeasurable hZ_rest_law.aemeasurable
        hη_last_law.aemeasurable hS'_Z_indep hSZ_last_indep
    have hS'_last_indep : IndepFun η_last S' P :=
      (hSZ_last_indep.comp measurable_fst measurable_id).symm
    have hV_pos : 0 < auxSumAndOrthVar v' 0 := auxSumAndOrthVar_pos hv' 0
    have hv_last_pos : 0 < v (Fin.last (n + 1)) := hv (Fin.last (n + 1))
    have hcov : auxSumAndOrthVar v' 0 * ((v (Fin.last (n + 1))).toNNReal : ℝ) =
        v (Fin.last (n + 1)) * ((auxSumAndOrthVar v' 0).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ hv_last_pos.le, Real.coe_toNNReal _ hV_pos.le, mul_comm]
    have hgauss := hasLaw_prod_sum_weightedDiff_gaussian hη_last_law hS'_law hS'_last_indep hcov
    dsimp only at hgauss
    have hS'_eq : ∀ ω, S' ω = ∑ j : Fin (n + 1), η j.castSucc ω := fun ω ↦ by
      rw [show S' ω = auxSumAndOrthTuple v' η' 0 ω from rfl, auxSumAndOrthTuple_zero]; rfl
    have hV'_eq : auxSumAndOrthVar v' 0 = ∑ j : Fin (n + 1), v j.castSucc := by
      rw [auxSumAndOrthVar_zero]; rfl
    have hpair_fn : (fun ω ↦ (η_last ω + S' ω,
          auxSumAndOrthVar v' 0 * η_last ω - v (Fin.last (n + 1)) * S' ω)) =
        fun ω ↦ (auxSumAndOrthTuple v η 0 ω, auxSumAndOrthTuple v η (Fin.last (n + 1)) ω) := by
      refine funext fun ω ↦ Prod.ext ?_ ?_
      · rw [auxSumAndOrthTuple_zero, Fin.sum_univ_castSucc, hS'_eq, add_comm]
      · rw [← Fin.succ_last n, auxSumAndOrthTuple_succ, Fin.succ_last,
          auxOrthGauss_last, hV'_eq, hS'_eq]
    have hvar_sum : (v (Fin.last (n + 1))).toNNReal + (auxSumAndOrthVar v' 0).toNNReal =
        (auxSumAndOrthVar v 0).toNNReal := by
      rw [← Real.toNNReal_add hv_last_pos.le hV_pos.le]
      congr 1
      rw [hV'_eq, auxSumAndOrthVar_zero, Fin.sum_univ_castSucc (f := v), add_comm]
    have hvar_diff : (auxSumAndOrthVar v' 0 ^ 2 * ((v (Fin.last (n + 1))).toNNReal : ℝ) +
          v (Fin.last (n + 1)) ^ 2 * ((auxSumAndOrthVar v' 0).toNNReal : ℝ)).toNNReal =
        (auxSumAndOrthVar v (Fin.last (n + 1))).toNNReal := by
      rw [Real.coe_toNNReal _ hv_last_pos.le, Real.coe_toNNReal _ hV_pos.le, hV'_eq]
      symm
      rw [← Fin.succ_last n, auxSumAndOrthVar_succ, Fin.succ_last, auxOrthGaussVar_def,
        auxPrefixVar_last]
    rw [hpair_fn, hvar_sum, hvar_diff] at hgauss
    let S_all : Ω → ℝ := fun ω ↦ auxSumAndOrthTuple v η 0 ω
    let Z_last : Ω → ℝ := fun ω ↦ auxSumAndOrthTuple v η (Fin.last (n + 1)) ω
    let Ψ_pair : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (p.2 + p.1, auxSumAndOrthVar v' 0 * p.2 - v (Fin.last (n + 1)) * p.1)
    have hΨ_pair : Measurable Ψ_pair :=
      (measurable_snd.add measurable_fst).prodMk
        ((measurable_const.mul measurable_snd).sub (measurable_const.mul measurable_fst))
    have h_pair_Z_indep : IndepFun (fun ω ↦ (S_all ω, Z_last ω)) Z_rest P := by
      have hcomp := hS'_last_Z_indep.comp hΨ_pair measurable_id
      change IndepFun (fun ω ↦ Ψ_pair (S' ω, η_last ω)) Z_rest P at hcomp
      rwa [show (fun ω ↦ Ψ_pair (S' ω, η_last ω)) = fun ω ↦ (S_all ω, Z_last ω) from hpair_fn]
        at hcomp
    have hZ_rest_eq : (fun r : Fin n ↦ gaussianReal 0 (auxSumAndOrthVar v' r.succ).toNNReal) =
        fun r : Fin n ↦ gaussianReal 0 (auxSumAndOrthVar v r.succ.castSucc).toNNReal := by
      ext r
      rw [auxSumAndOrthVar_succ, auxOrthGaussVar_castSucc, Fin.castSucc_succ,
        auxSumAndOrthVar_succ]
    rw [hZ_rest_eq] at hZ_rest_law
    have h_triple := h_pair_Z_indep.hasLaw_prod hgauss hZ_rest_law
    let μ : Fin (n + 2) → Measure ℝ :=
      fun i ↦ gaussianReal 0 (auxSumAndOrthVar v i).toNNReal
    let μ₀ := μ 0
    let μL := μ (Fin.last (n + 1))
    let μR : Measure (Fin n → ℝ) := Measure.pi fun r : Fin n ↦ μ r.succ.castSucc
    have hmp_swap := (Measure.measurePreserving_swap (μ := μ₀) (ν := μL)).prod
      (MeasurePreserving.id μR)
    have hmp_assoc := measurePreserving_prodAssoc μL μ₀ μR
    have _ : ∀ j : Fin (n + 1), IsProbabilityMeasure ((μ ∘ Fin.castSucc) j) := fun j ↦ by
      dsimp [μ]; infer_instance
    have hmp_e0 : MeasurePreserving e₀.symm (μ₀.prod μR) (Measure.pi (μ ∘ Fin.castSucc)) := by
      have h1 := (measurePreserving_piFinSuccAbove (μ ∘ Fin.castSucc) 0).symm
      have h_eq : (fun r : Fin n ↦ (μ ∘ Fin.castSucc) ((0 : Fin (n + 1)).succAbove r)) =
          fun r : Fin n ↦ μ r.succ.castSucc := by
        ext r; simp
      rwa [h_eq] at h1
    have hmp_e0_prod := (MeasurePreserving.id μL).prod hmp_e0
    have hmp_elast : MeasurePreserving e_last_in.symm
        (μL.prod (Measure.pi (μ ∘ Fin.castSucc))) (Measure.pi μ) := by
      have h1 := (measurePreserving_piFinSuccAbove μ (Fin.last (n + 1))).symm
      have h_eq : (fun j : Fin (n + 1) ↦ μ ((Fin.last (n + 1)).succAbove j)) =
          μ ∘ Fin.castSucc := by
        ext j; simp
      rwa [h_eq] at h1
    have hmp_full := hmp_elast.comp (hmp_e0_prod.comp (hmp_assoc.comp hmp_swap))
    have hres := hmp_full.hasLaw.comp h_triple
    have hfun_full : (e_last_in.symm ∘ Prod.map id e₀.symm ∘ MeasurableEquiv.prodAssoc ∘
          Prod.map Prod.swap id ∘ fun ω ↦ ((S_all ω, Z_last ω), Z_rest ω)) =
        fun ω i ↦ auxSumAndOrthTuple v η i ω := by
      change (fun ω ↦ e_last_in.symm (Z_last ω, e₀.symm (S_all ω, Z_rest ω))) = _
      ext ω i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e_last_in, Z_last]
      · simp only [e_last_in, MeasurableEquiv.piFinSuccAbove_symm_apply]
        dsimp [Fin.insertNthEquiv]
        conv_lhs => rw [← congrFun Fin.succAbove_last j]
        rw [Fin.insertNth_apply_succAbove]
        refine Fin.cases ?_ (fun r ↦ ?_) j
        · simp [e₀, S_all]
        · simp only [e₀, MeasurableEquiv.piFinSuccAbove_symm_apply]
          dsimp [Fin.insertNthEquiv]
          conv_lhs => rw [← congrFun Fin.succAbove_zero r]
          rw [Fin.insertNth_apply_succAbove]
          simp only [Z_rest, auxSumAndOrthTuple_succ]
          rw [auxOrthGauss_castSucc, Fin.castSucc_succ]
    change HasLaw (e_last_in.symm ∘ Prod.map id e₀.symm ∘ MeasurableEquiv.prodAssoc ∘
        Prod.map Prod.swap id ∘ fun ω ↦ ((S_all ω, Z_last ω), Z_rest ω)) (Measure.pi μ) P at hres
    rwa [hfun_full] at hres

/-- Mutual independence of `auxSumAndOrthTuple v η`. -/
theorem iIndepFun_auxSumAndOrthTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) :
    iIndepFun (auxSumAndOrthTuple v η) P := by
  have hpi := hasLaw_pi_auxSumAndOrthTuple hv hη_indep hη_meas hη_law
  exact (iIndepFun_iff_hasLaw_pi_pi fun i ↦ (measurePreserving_eval _ i).hasLaw.comp hpi).mpr hpi

/-- Exact Gaussian marginal laws of `auxSumAndOrthTuple v η`. -/
theorem hasLaw_auxSumAndOrthTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) (i : Fin (n + 1)) :
    HasLaw (auxSumAndOrthTuple v η i) (gaussianReal 0 (auxSumAndOrthVar v i).toNNReal) P :=
  (measurePreserving_eval _ i).hasLaw.comp
    (hasLaw_pi_auxSumAndOrthTuple hv hη_indep hη_meas hη_law)

/-- Exact Gaussian law of the total sum `∑ i, η i`. -/
theorem hasLaw_sum_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) :
    HasLaw (fun ω ↦ ∑ i : Fin (n + 1), η i ω)
      (gaussianReal 0 (∑ i : Fin (n + 1), v i).toNNReal) P := by
  have h0 := hasLaw_auxSumAndOrthTuple hv hη_indep hη_meas hη_law 0
  simpa only [funext (auxSumAndOrthTuple_zero v η), auxSumAndOrthVar_zero] using h0

/-- Exact centered Gaussian law of each Gram–Schmidt component `auxOrthGauss v η r.succ`. -/
theorem hasLaw_auxOrthGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) (r : Fin n) :
    HasLaw (auxOrthGauss v η r.succ) (gaussianReal 0 (auxOrthGaussVar v r.succ).toNNReal) P := by
  have hr := hasLaw_auxSumAndOrthTuple hv hη_indep hη_meas hη_law r.succ
  simpa only [funext (auxSumAndOrthTuple_succ v η r), auxSumAndOrthVar_succ] using hr

/-- Mutual independence of `(auxOrthGauss v η r.succ)_{r : Fin n}`. -/
theorem iIndepFun_auxOrthGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) :
    iIndepFun (fun r : Fin n ↦ auxOrthGauss v η r.succ) P := by
  have hind := (iIndepFun_auxSumAndOrthTuple hv hη_indep hη_meas hη_law).precomp
    (Fin.succ_injective n)
  simpa only [Function.comp_def, funext fun r ↦ funext (auxSumAndOrthTuple_succ v η r)] using hind

/-- Independence of the total sum `∑ i, η i` from the Gram–Schmidt vector
`r ↦ auxOrthGauss v η r.succ`. -/
theorem indepFun_sum_auxOrthGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) :
    IndepFun (fun ω ↦ ∑ i : Fin (n + 1), η i ω)
      (fun ω (r : Fin n) ↦ auxOrthGauss v η r.succ ω) P := by
  have hpi := hasLaw_pi_auxSumAndOrthTuple hv hη_indep hη_meas hη_law
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove
    (fun i : Fin (n + 1) ↦ gaussianReal 0 (auxSumAndOrthVar v i).toNNReal) 0).hasLaw.comp hpi
  have hfun : (e₀ ∘ fun ω i ↦ auxSumAndOrthTuple v η i ω) =
      fun ω ↦ (∑ i : Fin (n + 1), η i ω, fun r : Fin n ↦ auxOrthGauss v η r.succ ω) := by
    ext ω <;> [simp [e₀]; (simp [e₀]; rfl)]
  rw [hfun] at hmp
  exact (marginals_and_indepFun_of_hasLaw_prod hmp).2.2

/-- If `W` is independent of `η` and `Stilde =ᵐ[P] fun ω ↦ g (∑ i, η i ω, W ω)` for a measurable
map `g`, then `Stilde` is independent of the Gram–Schmidt vector
`r ↦ auxOrthGauss v η r.succ`. -/
theorem indepFun_comp_sum_auxOrthGauss {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {η : Fin (n + 1) → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)
    {W : Ω → γ} (hW_meas : AEMeasurable W P) (hW_indep : IndepFun (fun ω i ↦ η i ω) W P)
    {g : ℝ × γ → ℝ} (hg_meas : Measurable g) {Stilde : Ω → ℝ}
    (hStilde_eq : Stilde =ᵐ[P] fun ω ↦ g (∑ i : Fin (n + 1), η i ω, W ω)) :
    IndepFun Stilde (fun ω (r : Fin n) ↦ auxOrthGauss v η r.succ ω) P := by
  let S_eta : Ω → ℝ := fun ω ↦ ∑ i : Fin (n + 1), η i ω
  let Z : Ω → Fin n → ℝ := fun ω r ↦ auxOrthGauss v η r.succ ω
  have hS_meas : Measurable S_eta := Finset.measurable_sum _ fun i _ ↦ hη_meas i
  have hZ_meas : Measurable Z :=
    Measurable.of_eval fun r ↦ measurable_auxOrthGauss v hη_meas r.succ
  have hSZ_indep : IndepFun S_eta Z P :=
    indepFun_sum_auxOrthGauss hv hη_indep hη_meas hη_law
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hSZW_indep : IndepFun (fun ω ↦ (S_eta ω, Z ω)) W P := by
    have hcomp := hW_indep.comp (e₀.measurable.comp (measurable_auxSumAndOrthLinearMap v))
      measurable_id
    have hfun : (fun ω ↦ e₀ (auxSumAndOrthLinearMap v (fun i ↦ η i ω))) =
        fun ω ↦ (S_eta ω, Z ω) := by
      funext ω; refine Prod.ext ?_ (funext fun r ↦ ?_) <;>
        simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
          Fin.consEquiv_symm_apply, e₀]
      · change auxSumAndOrthLinearMap v (fun i ↦ η i ω) 0 = S_eta ω
        rw [← auxSumAndOrthTuple_eq_linearMap, auxSumAndOrthTuple_zero]
      · change auxSumAndOrthLinearMap v (fun i ↦ η i ω) r.succ = Z ω r
        rw [← auxSumAndOrthTuple_eq_linearMap, auxSumAndOrthTuple_succ]
    change IndepFun (fun ω ↦ e₀ (auxSumAndOrthLinearMap v (fun i ↦ η i ω))) W P at hcomp
    rwa [hfun] at hcomp
  have hSW_Z_indep : IndepFun (fun ω ↦ (S_eta ω, W ω)) Z P :=
    indepFun_prodMk_swap hS_meas.aemeasurable hZ_meas.aemeasurable hW_meas hSZ_indep hSZW_indep
  exact (hSW_Z_indep.comp hg_meas measurable_id).congr hStilde_eq.symm EventuallyEq.rfl

end AuxOrthGauss

/-! ### Backward Sequential Conditional Quantile Decomposition -/

section AuxBackward

/-- Deterministic Borel-measurable map underlying `auxBackwardTuple`, mapping `(s, z)` to the
reconstructed `(n + 1)`-tuple. -/
noncomputable def auxBackwardMap {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] :
    ∀ {n : ℕ}, (Fin (n + 1) → Ω' → ℝ) → (Fin n → ℝ) → ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ
  | 0, _, _, p => fun _ ↦ p.1
  | n + 1, ξ, w, p =>
    let x_last : ℝ :=
      condQuantileMap
        (condDistrib (ξ (Fin.last (n + 1))) (fun ω' ↦ ∑ i : Fin (n + 2), ξ i ω') P')
        (w (Fin.last n)).toNNReal p.1 (p.2 (Fin.last n))
    let s_rem : ℝ := p.1 - x_last
    let rest := auxBackwardMap P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc)
      (s_rem, p.2 ∘ Fin.castSucc)
    Fin.snoc rest x_last

/-- Backward sequential conditional quantile decomposition of a target
sum `Stilde` into `n + 1` coupled variables using `n` auxiliary centered normal variables `ζ` with
positive variances `w`. -/
noncomputable def auxBackwardTuple {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] :
    ∀ {n : ℕ}, (Fin (n + 1) → Ω' → ℝ) → (Fin n → ℝ) → (Ω → ℝ) → (Fin n → Ω → ℝ) →
      Fin (n + 1) → Ω → ℝ
  | 0, _, _, Stilde, _ => fun _ ↦ Stilde
  | n + 1, ξ, w, Stilde, ζ =>
    let xi_last : Ω → ℝ := fun ω ↦
      condQuantileMap
        (condDistrib (ξ (Fin.last (n + 1))) (fun ω' ↦ ∑ i : Fin (n + 2), ξ i ω') P')
        (w (Fin.last n)).toNNReal (Stilde ω) (ζ (Fin.last n) ω)
    let S_rem : Ω → ℝ := fun ω ↦ Stilde ω - xi_last ω
    let rest := auxBackwardTuple P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc) S_rem
      (ζ ∘ Fin.castSucc)
    Fin.snoc rest xi_last

/-- Base case `n = 0` for `auxBackwardMap`. -/
@[simp] lemma auxBackwardMap_zero {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (ξ : Fin 1 → Ω' → ℝ) (w : Fin 0 → ℝ)
    (p : ℝ × (Fin 0 → ℝ)) (i : Fin 1) : auxBackwardMap P' ξ w p i = p.1 := by
  simp [auxBackwardMap]

/-- Last coordinate of `auxBackwardMap` at step `n + 1`. -/
lemma auxBackwardMap_succ_last {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] {n : ℕ} (ξ : Fin (n + 2) → Ω' → ℝ)
    (w : Fin (n + 1) → ℝ) (p : ℝ × (Fin (n + 1) → ℝ)) :
    auxBackwardMap P' ξ w p (Fin.last (n + 1)) =
      condQuantileMap
        (condDistrib (ξ (Fin.last (n + 1))) (fun ω' ↦ ∑ i : Fin (n + 2), ξ i ω') P')
        (w (Fin.last n)).toNNReal p.1 (p.2 (Fin.last n)) := by
  simp [auxBackwardMap]

/-- Prefix coordinate `i.castSucc` of `auxBackwardMap` at step `n + 1`. -/
lemma auxBackwardMap_succ_castSucc {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] {n : ℕ} (ξ : Fin (n + 2) → Ω' → ℝ)
    (w : Fin (n + 1) → ℝ) (p : ℝ × (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) :
    auxBackwardMap P' ξ w p i.castSucc =
      auxBackwardMap P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc)
        (p.1 - auxBackwardMap P' ξ w p (Fin.last (n + 1)), p.2 ∘ Fin.castSucc) i := by
  simp [auxBackwardMap]

/-- Base case `n = 0` for `auxBackwardTuple`. -/
@[simp] lemma auxBackwardTuple_zero {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (ξ : Fin 1 → Ω' → ℝ) (w : Fin 0 → ℝ)
    (Stilde : Ω → ℝ) (ζ : Fin 0 → Ω → ℝ) (i : Fin 1) (ω : Ω) :
    auxBackwardTuple P' ξ w Stilde ζ i ω = Stilde ω := by
  simp [auxBackwardTuple]

/-- Last coordinate of `auxBackwardTuple` at step `n + 1`. -/
lemma auxBackwardTuple_succ_last {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] {n : ℕ} (ξ : Fin (n + 2) → Ω' → ℝ)
    (w : Fin (n + 1) → ℝ) (Stilde : Ω → ℝ) (ζ : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    auxBackwardTuple P' ξ w Stilde ζ (Fin.last (n + 1)) ω =
      condQuantileMap
        (condDistrib (ξ (Fin.last (n + 1))) (fun ω' ↦ ∑ i : Fin (n + 2), ξ i ω') P')
        (w (Fin.last n)).toNNReal (Stilde ω) (ζ (Fin.last n) ω) := by
  simp [auxBackwardTuple]

/-- Prefix coordinate `i.castSucc` of `auxBackwardTuple` at step `n + 1`. -/
lemma auxBackwardTuple_succ_castSucc {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] {n : ℕ} (ξ : Fin (n + 2) → Ω' → ℝ)
    (w : Fin (n + 1) → ℝ) (Stilde : Ω → ℝ) (ζ : Fin (n + 1) → Ω → ℝ) (i : Fin (n + 1))
    (ω : Ω) :
    auxBackwardTuple P' ξ w Stilde ζ i.castSucc ω =
      auxBackwardTuple P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc)
        (fun ω' ↦ Stilde ω' - auxBackwardTuple P' ξ w Stilde ζ (Fin.last (n + 1)) ω')
        (ζ ∘ Fin.castSucc) i ω := by
  simp [auxBackwardTuple]

/-- Pointwise equality
`auxBackwardTuple P' ξ w Stilde ζ i ω = auxBackwardMap P' ξ w (Stilde ω, ζ · ω) i`. -/
theorem auxBackwardTuple_eq_map {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] :
    ∀ {n : ℕ} (ξ : Fin (n + 1) → Ω' → ℝ) (w : Fin n → ℝ) (Stilde : Ω → ℝ) (ζ : Fin n → Ω → ℝ)
      (i : Fin (n + 1)) (ω : Ω),
      auxBackwardTuple P' ξ w Stilde ζ i ω = auxBackwardMap P' ξ w (Stilde ω, fun r ↦ ζ r ω) i
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, ξ, w, Stilde, ζ, i, ω => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [auxBackwardTuple_succ_last, auxBackwardMap_succ_last]
    · rw [auxBackwardTuple_succ_castSucc, auxBackwardMap_succ_castSucc,
        auxBackwardTuple_eq_map P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc)]
      rw [auxBackwardTuple_succ_last, auxBackwardMap_succ_last]; rfl

/-- Joint Borel measurability of `auxBackwardMap P' ξ w` whenever `∀ r, 0 < w r`. -/
@[fun_prop] theorem measurable_auxBackwardMap {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] :
    ∀ {n : ℕ} (ξ : Fin (n + 1) → Ω' → ℝ) {w : Fin n → ℝ} (_ : ∀ r, 0 < w r),
      Measurable (auxBackwardMap P' ξ w)
  | 0, _, _, _ => Measurable.of_eval fun _ ↦ measurable_fst
  | n + 1, ξ, w, hw => by
    have hw_last : (w (Fin.last n)).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (hw (Fin.last n))).ne'
    have hx_last : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        auxBackwardMap P' ξ w p (Fin.last (n + 1))) := by
      simp_rw [auxBackwardMap_succ_last]
      exact (measurable_condQuantileMap _ hw_last).comp
        (measurable_fst.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
    have ih := measurable_auxBackwardMap P' (ξ ∘ Fin.castSucc) (fun r ↦ hw r.castSucc)
    have hrem : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        (p.1 - auxBackwardMap P' ξ w p (Fin.last (n + 1)),
          fun r : Fin n ↦ p.2 r.castSucc)) :=
      (measurable_fst.sub hx_last).prodMk
        (Measurable.of_eval fun r ↦ (measurable_pi_apply r.castSucc).comp measurable_snd)
    refine Measurable.of_eval fun i ↦ Fin.lastCases hx_last (fun j ↦ ?_) i
    simp_rw [auxBackwardMap_succ_castSucc]
    exact (measurable_pi_apply j).comp (ih.comp hrem)

/-- Measurability of each coordinate `auxBackwardTuple P' ξ w Stilde ζ i`. -/
@[fun_prop] theorem measurable_auxBackwardTuple {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') [IsFiniteMeasure P'] {n : ℕ}
    (ξ : Fin (n + 1) → Ω' → ℝ) {w : Fin n → ℝ} (hw : ∀ r, 0 < w r) {Stilde : Ω → ℝ}
    (hStilde : Measurable Stilde) {ζ : Fin n → Ω → ℝ} (hζ : ∀ r, Measurable (ζ r))
    (i : Fin (n + 1)) : Measurable (auxBackwardTuple P' ξ w Stilde ζ i) := by
  have hfun : auxBackwardTuple P' ξ w Stilde ζ i =
      fun ω ↦ auxBackwardMap P' ξ w (Stilde ω, fun r ↦ ζ r ω) i :=
    funext fun ω ↦ auxBackwardTuple_eq_map P' ξ w Stilde ζ i ω
  rw [hfun]
  exact (measurable_pi_apply i).comp
    ((measurable_auxBackwardMap P' ξ hw).comp
      (hStilde.prodMk (Measurable.of_eval fun r ↦ hζ r)))

/-- Exact pointwise summation identity `∑ i, auxBackwardTuple P' ξ w Stilde ζ i ω = Stilde ω`. -/
theorem auxBackwardTuple_sum {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] :
    ∀ {n : ℕ} (ξ : Fin (n + 1) → Ω' → ℝ) (w : Fin n → ℝ) (Stilde : Ω → ℝ) (ζ : Fin n → Ω → ℝ)
      (ω : Ω), ∑ i : Fin (n + 1), auxBackwardTuple P' ξ w Stilde ζ i ω = Stilde ω
  | 0, _, _, Stilde, _, ω => by simp
  | n + 1, ξ, w, Stilde, ζ, ω => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [auxBackwardTuple_succ_castSucc]
    rw [auxBackwardTuple_sum P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc) _ (ζ ∘ Fin.castSucc) ω]
    ring

/-- **Lemma AUX-CNSTR**: given independent source random variables
`ξ : Fin (n + 1) → Ω' → ℝ`, independent centered Gaussians `ζ : Fin n → Ω → ℝ` with positive
variances `w`, and a target sum `Stilde` having law `P'.map (∑ i, ξ i)` and independent of the
vector `ζ`, the backward conditional quantile tuple `xiTilde = auxBackwardTuple P' ξ w Stilde ζ`
satisfies:
1. `iIndepFun xiTilde P`,
2. `∀ i, HasLaw (xiTilde i) (P'.map (ξ i)) P`,
3. `∀ ω, ∑ i, xiTilde i ω = Stilde ω`,
4. `xiTilde` equals a Borel-measurable function of `(Stilde, ζ)`. -/
theorem lemma_AUX_CNSTR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    ∀ {n : ℕ} {ξ : Fin (n + 1) → Ω' → ℝ} (_ : iIndepFun ξ P') (_ : ∀ i, Measurable (ξ i))
      {w : Fin n → ℝ} (_ : ∀ r, 0 < w r) {ζ : Fin n → Ω → ℝ}
      (_ : iIndepFun ζ P) (_ : ∀ r, Measurable (ζ r))
      (_ : ∀ r, HasLaw (ζ r) (gaussianReal 0 (w r).toNNReal) P)
      {Stilde : Ω → ℝ} (_ : HasLaw Stilde (P'.map (fun ω' ↦ ∑ i : Fin (n + 1), ξ i ω')) P)
      (_ : IndepFun Stilde (fun ω r ↦ ζ r ω) P),
      let xiTilde := auxBackwardTuple P' ξ w Stilde ζ
      iIndepFun xiTilde P ∧
        (∀ i : Fin (n + 1), HasLaw (xiTilde i) (P'.map (ξ i)) P) ∧
        (∀ ω : Ω, ∑ i : Fin (n + 1), xiTilde i ω = Stilde ω) ∧
        ∃ Φ : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ, Measurable Φ ∧
          ∀ (ω : Ω) (i : Fin (n + 1)), xiTilde i ω = Φ (Stilde ω, fun r ↦ ζ r ω) i
  | 0, ξ, _, _, w, hw, ζ, _, _, _, Stilde, hStilde_law, _ => by
    refine ⟨?_, fun i ↦ ?_, fun ω ↦ auxBackwardTuple_sum P' ξ w Stilde ζ ω,
      auxBackwardMap P' ξ w, measurable_auxBackwardMap P' ξ hw,
      fun ω i ↦ auxBackwardTuple_eq_map P' ξ w Stilde ζ i ω⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
      · simp
      · have hS : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi₀, fun j _ ↦ by rw [Fin.eq_zero j, Fin.eq_zero i₀]⟩
        subst hS; simp
    · rw [Fin.eq_zero i]
      have hξ_sum : (fun ω' ↦ ∑ j : Fin 1, ξ j ω') = ξ 0 := by ext ω'; simp
      have h0 : auxBackwardTuple P' ξ w Stilde ζ 0 = Stilde := by
        ext ω; exact auxBackwardTuple_zero P' ξ w Stilde ζ 0 ω
      rw [h0, ← hξ_sum]
      exact hStilde_law
  | n + 1, ξ, hξ_indep, hξ_meas, w, hw, ζ, hζ_indep, hζ_meas, hζ_law,
      Stilde, hStilde_law, hStilde_indep => by
    let S_all : Ω' → ℝ := fun ω' ↦ ∑ i : Fin (n + 2), ξ i ω'
    let S_init : Ω' → ℝ := fun ω' ↦ ∑ i : Fin (n + 1), ξ i.castSucc ω'
    let ξ_last' : Ω' → ℝ := ξ (Fin.last (n + 1))
    have hS_all_meas : Measurable S_all := Finset.measurable_sum _ fun i _ ↦ hξ_meas i
    have hS_init_meas : Measurable S_init := Finset.measurable_sum _ fun i _ ↦ hξ_meas i.castSucc
    have _ : ∀ i : Fin (n + 2), IsProbabilityMeasure (P'.map (ξ i)) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (hξ_meas i).aemeasurable).mpr inferInstance
    have hξ_pi := hξ_indep.hasLaw_pi fun i ↦ ⟨(hξ_meas i).aemeasurable, rfl⟩
    let e_src := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
    have hmp_src := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 2) ↦ P'.map (ξ i)) (Fin.last (n + 1))).hasLaw.comp hξ_pi
    have hsrc_pair : (e_src ∘ fun ω' i ↦ ξ i ω') =
        fun ω' ↦ (ξ_last' ω', fun j : Fin (n + 1) ↦ ξ j.castSucc ω') := by
      ext ω' <;> [simp [e_src, ξ_last']; (simp [e_src]; rfl)]
    rw [hsrc_pair] at hmp_src
    have hsrc_indep_init : IndepFun S_init ξ_last' P' := by
      have h_last_init := (marginals_and_indepFun_of_hasLaw_prod hmp_src).2.2
      exact (h_last_init.symm.comp (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
        measurable_id)
    have hζ_pi := hζ_indep.hasLaw_pi hζ_law
    have hStilde_ζ_law : HasLaw (fun ω ↦ (Stilde ω, fun r ↦ ζ r ω))
        ((P'.map S_all).prod (Measure.pi fun r : Fin (n + 1) ↦
          gaussianReal 0 (w r).toNNReal)) P :=
      hStilde_indep.hasLaw_prod hStilde_law hζ_pi
    let e_ζ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp_ζ : MeasurePreserving e_ζ
        (Measure.pi fun r : Fin (n + 1) ↦ gaussianReal 0 (w r).toNNReal)
        ((gaussianReal 0 (w (Fin.last n)).toNNReal).prod
          (Measure.pi fun r : Fin n ↦ gaussianReal 0 (w r.castSucc).toNNReal)) := by
      have h1 := measurePreserving_piFinSuccAbove
        (fun r : Fin (n + 1) ↦ gaussianReal 0 (w r).toNNReal) (Fin.last n)
      have h_eq : (fun r : Fin n ↦ gaussianReal 0 (w ((Fin.last n).succAbove r)).toNNReal) =
          fun r : Fin n ↦ gaussianReal 0 (w r.castSucc).toNNReal := by
        ext r; simp
      rwa [h_eq] at h1
    have hmp_assoc_ζ := (measurePreserving_prodAssoc (P'.map S_all)
      (gaussianReal 0 (w (Fin.last n)).toNNReal)
      (Measure.pi fun r : Fin n ↦ gaussianReal 0 (w r.castSucc).toNNReal)).symm.comp
      ((MeasurePreserving.id (P'.map S_all)).prod hmp_ζ)
    have h_split_ζ := hmp_assoc_ζ.hasLaw.comp hStilde_ζ_law
    let ζ_last : Ω → ℝ := ζ (Fin.last n)
    let ζ_init : Ω → Fin n → ℝ := fun ω r ↦ ζ r.castSucc ω
    have h_split_eq : (((MeasurableEquiv.prodAssoc).symm ∘ Prod.map id e_ζ) ∘
          fun ω ↦ (Stilde ω, fun r ↦ ζ r ω)) =
        fun ω ↦ ((Stilde ω, ζ_last ω), ζ_init ω) := by
      ext ω <;> [rfl; (simp [e_ζ, ζ_last]; rfl); (simp [e_ζ, ζ_init]; rfl)]
    rw [h_split_eq] at h_split_ζ
    obtain ⟨h_pair_law, hζ_init_law, h_pair_indep⟩ :=
      marginals_and_indepFun_of_hasLaw_prod h_split_ζ
    obtain ⟨_, hζ_last_law, hStilde_ζ_last_indep⟩ :=
      marginals_and_indepFun_of_hasLaw_prod h_pair_law
    let xi_last : Ω → ℝ := auxBackwardTuple P' ξ w Stilde ζ (Fin.last (n + 1))
    let S_rem : Ω → ℝ := fun ω ↦ Stilde ω - xi_last ω
    have hw_last_ne : (w (Fin.last n)).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (hw (Fin.last n))).ne'
    have h_cond_pair : HasLaw (fun ω ↦ (Stilde ω, xi_last ω))
        (P'.map (fun ω' ↦ (S_all ω', ξ_last' ω'))) P := by
      have h0 := hasLaw_pair_condQuantileMap_condDistrib hS_all_meas.aemeasurable
        (hξ_meas (Fin.last (n + 1))).aemeasurable hw_last_ne hStilde_law hζ_last_law
        hStilde_ζ_last_indep
      have h_eq_fn : (fun ω ↦ (Stilde ω, xi_last ω)) = fun ω ↦
          (Stilde ω, condQuantileMap (condDistrib ξ_last' S_all P')
            (w (Fin.last n)).toNNReal (Stilde ω) (ζ_last ω)) := by
        ext ω <;> [rfl; exact auxBackwardTuple_succ_last P' ξ w Stilde ζ ω]
      rw [h_eq_fn]; exact h0
    let T_sub : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 - q.2, q.2)
    have hT_sub : Measurable T_sub := (measurable_fst.sub measurable_snd).prodMk measurable_snd
    have h_rem_last_law : HasLaw (fun ω ↦ (S_rem ω, xi_last ω))
        ((P'.map S_init).prod (P'.map ξ_last')) P := by
      have h1 := HasLaw.comp ⟨hT_sub.aemeasurable, rfl⟩ h_cond_pair
      have hsrc_sub : (P'.map (fun ω' ↦ (S_all ω', ξ_last' ω'))).map T_sub =
          (P'.map S_init).prod (P'.map ξ_last') := by
        rw [AEMeasurable.map_map_of_aemeasurable hT_sub.aemeasurable
          (hS_all_meas.prodMk (hξ_meas (Fin.last (n + 1)))).aemeasurable]
        have hfn : (T_sub ∘ fun ω' ↦ (S_all ω', ξ_last' ω')) =
            fun ω' ↦ (S_init ω', ξ_last' ω') := by
          ext ω' <;> simp [T_sub, S_all, S_init, ξ_last', Fin.sum_univ_castSucc]
        rw [hfn, hsrc_indep_init.map_prod_eq_prod_map_map hS_init_meas.aemeasurable
          (hξ_meas (Fin.last (n + 1))).aemeasurable]
      rw [hsrc_sub] at h1
      simpa only [Function.comp_def, T_sub] using h1
    obtain ⟨hS_rem_law, hxi_last_law, h_rem_last_indep⟩ :=
      marginals_and_indepFun_of_hasLaw_prod h_rem_last_law
    let Ψ_step : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let y := condQuantileMap (condDistrib ξ_last' S_all P') (w (Fin.last n)).toNNReal p.1 p.2
      (p.1 - y, y)
    have hΨ_step : Measurable Ψ_step := by
      have hm := measurable_condQuantileMap (condDistrib ξ_last' S_all P') hw_last_ne
      exact (measurable_fst.sub hm).prodMk hm
    have h_remlast_ζinit_indep : IndepFun (fun ω ↦ (S_rem ω, xi_last ω)) ζ_init P := by
      have hc := h_pair_indep.comp hΨ_step measurable_id
      have hfn : (fun ω ↦ Ψ_step (Stilde ω, ζ_last ω)) =
          fun ω ↦ (S_rem ω, xi_last ω) := by
        ext ω <;> simp [Ψ_step, S_rem, xi_last, auxBackwardTuple_succ_last, S_all,
          ξ_last', ζ_last]
      simpa only [Function.comp_def, id_eq, hfn] using hc
    have hS_rem_indep : IndepFun S_rem ζ_init P :=
      h_remlast_ζinit_indep.comp measurable_fst measurable_id
    have h_ih := lemma_AUX_CNSTR (hξ_indep.precomp (Fin.castSucc_injective (n + 1)))
      (fun i ↦ hξ_meas i.castSucc) (fun r ↦ hw r.castSucc)
      (hζ_indep.precomp (Fin.castSucc_injective n)) (fun r ↦ hζ_meas r.castSucc)
      (fun r ↦ hζ_law r.castSucc) hS_rem_law hS_rem_indep
    obtain ⟨h_rest_indep, h_rest_law, _, Φ_rest, hΦ_rest_meas, hΦ_rest_eq⟩ := h_ih
    have h_rem_ζinit_last_indep : IndepFun (fun ω ↦ (S_rem ω, ζ_init ω)) xi_last P :=
      indepFun_prodMk_swap hS_rem_law.aemeasurable hxi_last_law.aemeasurable
        hζ_init_law.aemeasurable h_rem_last_indep h_remlast_ζinit_indep
    let rest : Fin (n + 1) → Ω → ℝ :=
      auxBackwardTuple P' (ξ ∘ Fin.castSucc) (w ∘ Fin.castSucc) S_rem (ζ ∘ Fin.castSucc)
    have h_rest_last_indep : IndepFun (fun ω i ↦ rest i ω) xi_last P := by
      have hc := h_rem_ζinit_last_indep.comp hΦ_rest_meas measurable_id
      have hfn : (fun ω ↦ Φ_rest (S_rem ω, ζ_init ω)) = fun ω i ↦ rest i ω := by
        ext ω i; exact (hΦ_rest_eq ω i).symm
      simpa only [Function.comp_def, id_eq, hfn] using hc
    have h_rest_pi := h_rest_indep.hasLaw_pi h_rest_law
    have h_prod_pi := h_rest_last_indep.hasLaw_prod h_rest_pi hxi_last_law
    have hmp_out : MeasurePreserving (e_src.symm ∘ Prod.swap)
        ((Measure.pi fun i : Fin (n + 1) ↦ P'.map (ξ i.castSucc)).prod (P'.map ξ_last'))
        (Measure.pi fun i : Fin (n + 2) ↦ P'.map (ξ i)) := by
      have h1 := (measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 2) ↦ P'.map (ξ i)) (Fin.last (n + 1))).symm
      have h_eq : (fun j : Fin (n + 1) ↦ P'.map (ξ ((Fin.last (n + 1)).succAbove j))) =
          fun j : Fin (n + 1) ↦ P'.map (ξ j.castSucc) := by
        ext j; simp
      rw [h_eq] at h1
      exact h1.comp Measure.measurePreserving_swap
    have h_full_pi := hmp_out.hasLaw.comp h_prod_pi
    have h_full_eq : (e_src.symm ∘ Prod.swap ∘ fun ω ↦ (fun i ↦ rest i ω, xi_last ω)) =
        fun ω i ↦ auxBackwardTuple P' ξ w Stilde ζ i ω := by
      change (fun ω ↦ e_src.symm (xi_last ω, fun i ↦ rest i ω)) = _
      ext ω i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e_src, xi_last]
      · simp only [e_src, MeasurableEquiv.piFinSuccAbove_symm_apply]
        dsimp [Fin.insertNthEquiv]
        conv_lhs => rw [← congrFun Fin.succAbove_last j]
        rw [Fin.insertNth_apply_succAbove]
        rw [auxBackwardTuple_succ_castSucc]
    change HasLaw (e_src.symm ∘ Prod.swap ∘ fun ω ↦ (fun i ↦ rest i ω, xi_last ω))
      (Measure.pi fun i : Fin (n + 2) ↦ P'.map (ξ i)) P at h_full_pi
    rw [h_full_eq] at h_full_pi
    have h_all_law : ∀ i : Fin (n + 2),
        HasLaw (auxBackwardTuple P' ξ w Stilde ζ i) (P'.map (ξ i)) P :=
      fun i ↦ (measurePreserving_eval _ i).hasLaw.comp h_full_pi
    have h_all_indep : iIndepFun (auxBackwardTuple P' ξ w Stilde ζ) P :=
      (iIndepFun_iff_hasLaw_pi_pi h_all_law).mpr h_full_pi
    exact ⟨h_all_indep, h_all_law, fun ω ↦ auxBackwardTuple_sum P' ξ w Stilde ζ ω,
      auxBackwardMap P' ξ w, measurable_auxBackwardMap P' ξ hw,
      fun ω i ↦ auxBackwardTuple_eq_map P' ξ w Stilde ζ i ω⟩

/-- Version of `lemma_AUX_CNSTR` assuming joint mutual independence
`iIndepFun (Fin.cons Stilde ζ) P` of `(Stilde, ζ_0, ..., ζ_{n-1})`. -/
theorem lemma_AUX_CNSTR_of_joint_iIndepFun
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {ξ : Fin (n + 1) → Ω' → ℝ} (hξ_indep : iIndepFun ξ P')
    (hξ_meas : ∀ i, Measurable (ξ i))
    {w : Fin n → ℝ} (hw : ∀ r, 0 < w r) {ζ : Fin n → Ω → ℝ}
    (hζ_meas : ∀ r, Measurable (ζ r))
    (hζ_law : ∀ r, HasLaw (ζ r) (gaussianReal 0 (w r).toNNReal) P)
    {Stilde : Ω → ℝ} (hStilde_law : HasLaw Stilde (P'.map (fun ω' ↦ ∑ i : Fin (n + 1), ξ i ω')) P)
    (h_joint : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Stilde ζ) P) :
    let xiTilde := auxBackwardTuple P' ξ w Stilde ζ
    iIndepFun xiTilde P ∧
      (∀ i : Fin (n + 1), HasLaw (xiTilde i) (P'.map (ξ i)) P) ∧
      (∀ ω : Ω, ∑ i : Fin (n + 1), xiTilde i ω = Stilde ω) ∧
      ∃ Φ : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ, Measurable Φ ∧
        ∀ (ω : Ω) (i : Fin (n + 1)), xiTilde i ω = Φ (Stilde ω, fun r ↦ ζ r ω) i := by
  have hζ_indep : iIndepFun ζ P := by
    have hp := h_joint.precomp (Fin.succ_injective n)
    simpa only [Function.comp_def, Fin.cons_succ] using hp
  let ν : Fin (n + 1) → Measure ℝ :=
    Fin.cases (motive := fun _ ↦ Measure ℝ) (P'.map (fun ω' ↦ ∑ j : Fin (n + 1), ξ j ω'))
      fun r ↦ gaussianReal 0 (w r).toNNReal
  have _ : IsProbabilityMeasure (P'.map (fun ω' ↦ ∑ j : Fin (n + 1), ξ j ω')) :=
    hStilde_law.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hStilde_law.aemeasurable).mpr
      inferInstance
  have _ : ∀ i : Fin (n + 1), IsProbabilityMeasure (ν i) :=
    Fin.cases (by dsimp [ν]; infer_instance) fun _ ↦ by dsimp [ν]; infer_instance
  have h_all_law : ∀ i : Fin (n + 1), HasLaw (Fin.cons (α := fun _ ↦ Ω → ℝ) Stilde ζ i)
      (ν i) P :=
    Fin.cases hStilde_law hζ_law
  have h_pi := h_joint.hasLaw_pi h_all_law
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove ν 0).hasLaw.comp h_pi
  have h_eq : (e₀ ∘ fun ω i ↦ Fin.cons (α := fun _ ↦ Ω → ℝ) Stilde ζ i ω) =
      fun ω ↦ (Stilde ω, fun r ↦ ζ r ω) := by
    ext ω <;> [simp [e₀]; (simp [e₀]; rfl)]
  rw [h_eq] at hmp
  have hStilde_indep := (marginals_and_indepFun_of_hasLaw_prod hmp).2.2
  exact lemma_AUX_CNSTR hξ_indep hξ_meas hw hζ_indep hζ_meas hζ_law hStilde_law hStilde_indep

/-- Repaired Gram–Schmidt version of Lemma `AUX-CNSTR`: when `η` are
independent centered Gaussians with positive variances `v`, `W` is independent of `η`, and
`Stilde` is a measurable function of `(∑ i, η i, W)` with law `P'.map (∑ i, ξ i)`, running the
backward conditional quantile decomposition on `ζ_r = auxOrthGauss v η r.succ` yields mutually
independent `xiTilde_i ~ P'.map (ξ i)` summing to `Stilde` as a Borel-measurable function of
`(Stilde, η)`. -/
theorem lemma_AUX_CNSTR_orthGauss
    {Ω Ω' γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {ξ : Fin (n + 1) → Ω' → ℝ} (hξ_indep : iIndepFun ξ P')
    (hξ_meas : ∀ i, Measurable (ξ i))
    {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) {η : Fin (n + 1) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)
    {W : Ω → γ} (hW_meas : AEMeasurable W P) (hW_indep : IndepFun (fun ω i ↦ η i ω) W P)
    {g : ℝ × γ → ℝ} (hg_meas : Measurable g) {Stilde : Ω → ℝ}
    (hStilde_eq : Stilde =ᵐ[P] fun ω ↦ g (∑ i : Fin (n + 1), η i ω, W ω))
    (hStilde_law : HasLaw Stilde (P'.map (fun ω' ↦ ∑ i : Fin (n + 1), ξ i ω')) P) :
    let w : Fin n → ℝ := fun r ↦ auxOrthGaussVar v r.succ
    let ζ : Fin n → Ω → ℝ := fun r ↦ auxOrthGauss v η r.succ
    let xiTilde := auxBackwardTuple P' ξ w Stilde ζ
    iIndepFun xiTilde P ∧
      (∀ i : Fin (n + 1), HasLaw (xiTilde i) (P'.map (ξ i)) P) ∧
      (∀ ω : Ω, ∑ i : Fin (n + 1), xiTilde i ω = Stilde ω) ∧
      ∃ Ψ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, Measurable Ψ ∧
        ∀ (ω : Ω) (i : Fin (n + 1)), xiTilde i ω = Ψ (Stilde ω, fun j ↦ η j ω) i := by
  intro w ζ xiTilde
  have hw : ∀ r : Fin n, 0 < w r := fun r ↦ auxOrthGaussVar_succ_pos hv r
  have hζ_indep : iIndepFun ζ P := iIndepFun_auxOrthGauss hv hη_indep hη_meas hη_law
  have hζ_meas : ∀ r : Fin n, Measurable (ζ r) :=
    fun r ↦ measurable_auxOrthGauss v hη_meas r.succ
  have hζ_law : ∀ r : Fin n, HasLaw (ζ r) (gaussianReal 0 (w r).toNNReal) P :=
    fun r ↦ hasLaw_auxOrthGauss hv hη_indep hη_meas hη_law r
  have hStilde_indep : IndepFun Stilde (fun ω r ↦ ζ r ω) P :=
    indepFun_comp_sum_auxOrthGauss hv hη_indep hη_meas hη_law hW_meas hW_indep hg_meas hStilde_eq
  obtain ⟨h_indep, h_law, h_sum, Φ, hΦ_meas, hΦ_eq⟩ :=
    lemma_AUX_CNSTR hξ_indep hξ_meas hw hζ_indep hζ_meas hζ_law hStilde_law hStilde_indep
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let orthFromEta : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun x r ↦
    (e₀ (auxSumAndOrthLinearMap v x)).2 r
  have h_orthFromEta_meas : Measurable orthFromEta :=
    Measurable.of_eval fun r ↦ (measurable_pi_apply r).comp
      (measurable_snd.comp (e₀.measurable.comp (measurable_auxSumAndOrthLinearMap v)))
  let Ψ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun q ↦ Φ (q.1, orthFromEta q.2)
  have hΨ_meas : Measurable Ψ :=
    hΦ_meas.comp (measurable_fst.prodMk (h_orthFromEta_meas.comp measurable_snd))
  refine ⟨h_indep, h_law, h_sum, Ψ, hΨ_meas, fun ω i ↦ ?_⟩
  dsimp only [xiTilde]
  rw [hΦ_eq ω i]
  have h_eq_orth : orthFromEta (fun j ↦ η j ω) = fun r ↦ ζ r ω := by
    ext r
    simp only [orthFromEta, e₀, MeasurableEquiv.piFinSuccAbove_apply]
    change (auxSumAndOrthLinearMap v (fun j ↦ η j ω) r.succ) = ζ r ω
    rw [← auxSumAndOrthTuple_eq_linearMap, auxSumAndOrthTuple_succ]
  simp only [Ψ, h_eq_orth]

end AuxBackward

/-! ### Raw Un-Orthogonalized Scheme Counterexample -/

section Counterexample

/-- Concrete counterexample on `Ω = ℝ × ℝ` with `P = (gaussianReal 0 1).prod (gaussianReal 0 1)`
showing that the raw (un-orthogonalized) auxiliary construction in Section `\ref{sec:AUX-CON}`
fails when `S̃` depends on `η₀ + η₁`: all hypotheses stated in Lemma `AUX-CNSTR` hold for
`ξ₀ = η₀ = Prod.fst`, `ξ₁ = η₁ = Prod.snd`, and `S̃ = η₀ + η₁`, yet
`ξ̃₁ := condQuantileMap (condDistrib ξ₁ (ξ₀ + ξ₁) P) 1 S̃ η₁` satisfies
`ξ̃₁ =ᵐ[P] fun ω ↦ (ω.1 + ω.2) / 2 + (1 / √2) * ω.2`, has second moment
`∫ ω, ξ̃₁ ω ^ 2 ∂P = 1 + 1 / √2 ≠ 1`, and therefore `¬ HasLaw ξ̃₁ (gaussianReal 0 1) P`. -/
theorem aux_raw_counterexample :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let η₀ : ℝ × ℝ → ℝ := Prod.fst
    let η₁ : ℝ × ℝ → ℝ := Prod.snd
    let Stilde : ℝ × ℝ → ℝ := fun ω ↦ η₀ ω + η₁ ω
    let xiTilde1 : ℝ × ℝ → ℝ := fun ω ↦
      condQuantileMap (condDistrib η₁ (fun ω' ↦ η₀ ω' + η₁ ω') P) 1 (Stilde ω) (η₁ ω)
    IndepFun η₀ η₁ P ∧
      HasLaw η₀ (gaussianReal 0 1) P ∧
      HasLaw η₁ (gaussianReal 0 1) P ∧
      HasLaw Stilde (P.map (fun ω' ↦ η₀ ω' + η₁ ω')) P ∧
      (xiTilde1 =ᵐ[P] fun ω ↦ (ω.1 + ω.2) / 2 + (1 / √2) * ω.2) ∧
      ∫ ω, xiTilde1 ω ^ 2 ∂P = 1 + 1 / √2 ∧
      ∫ ω, xiTilde1 ω ^ 2 ∂P ≠ 1 ∧
      ¬ HasLaw xiTilde1 (gaussianReal 0 1) P := by
  intro P η₀ η₁ Stilde xiTilde1
  have hη₀ : HasLaw η₀ (gaussianReal 0 1) P := measurePreserving_fst.hasLaw
  have hη₁ : HasLaw η₁ (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hind : IndepFun η₀ η₁ P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hη₀.map_eq, hη₁.map_eq]
    exact Measure.map_id
  have hStilde_self : HasLaw Stilde (P.map (fun ω' ↦ η₀ ω' + η₁ ω')) P :=
    ⟨(measurable_fst.add measurable_snd).aemeasurable, rfl⟩
  have hStilde_gauss : HasLaw Stilde (gaussianReal 0 2) P := by
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hη₀ hη₁
    rw [zero_add, show (1 : ℝ≥0) + 1 = 2 by norm_num] at hadd
    exact ⟨(measurable_fst.add measurable_snd).aemeasurable, hadd⟩
  let κ : Kernel ℝ ℝ :=
    (Kernel.deterministic (fun s : ℝ ↦ s / 2) (measurable_id.div_const 2) ×ₖ
      Kernel.const ℝ (gaussianReal 0 (1 / 2 : ℝ≥0))).map (fun q : ℝ × ℝ ↦ q.1 + q.2)
  have hκ_apply : ∀ s : ℝ, κ s = gaussianReal (s / 2) (1 / 2 : ℝ≥0) := fun s ↦ by
    dsimp only [κ]
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
      Kernel.deterministic_apply, Kernel.const_apply]
    have hdir : ((Measure.dirac (s / 2)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        (fun q : ℝ × ℝ ↦ q.1 + q.2) =
        (gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun y : ℝ ↦ y + s / 2) := by
      ext A hA
      have hsum_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := by fun_prop
      rw [Measure.map_apply hsum_meas hA, Measure.map_apply (by fun_prop) hA,
        Measure.prod_apply (hsum_meas hA)]
      simp only [lintegral_dirac]
      congr 1; ext y; simp [add_comm]
    rw [hdir, gaussianReal_map_add_const, zero_add]
  have h_compProd : P.map (fun ω ↦ (Stilde ω, η₁ ω)) = (P.map Stilde) ⊗ₘ κ := by
    have h_orth := hasLaw_prod_sum_weightedDiff_gaussian (α₁ := 1) (α₂ := 1) hη₀ hη₁ hind
      (by norm_num)
    dsimp only at h_orth
    have h11 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    have h12 : ((1 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) + (1 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ)).toNNReal = 2 := by
      norm_num
    rw [h11, h12] at h_orth
    let L₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (-1 / 2 : ℝ) * p.2)
    have hL₁ : Measurable L₁ := measurable_fst.prodMk (measurable_const.mul measurable_snd)
    have h_half_law : HasLaw (fun ω ↦ (Stilde ω, (η₁ ω - η₀ ω) / 2))
        ((gaussianReal 0 2).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) P := by
      refine ⟨(measurable_fst.add measurable_snd).aemeasurable.prodMk
        (((measurable_snd.sub measurable_fst).div_const 2).aemeasurable), ?_⟩
      have hfn : (fun ω ↦ (Stilde ω, (η₁ ω - η₀ ω) / 2)) =
          L₁ ∘ fun ω ↦ (η₀ ω + η₁ ω, 1 * η₀ ω - 1 * η₁ ω) := by
        ext ω <;> simp [L₁, Stilde, η₀, η₁]; ring
      rw [hfn, ← AEMeasurable.map_map_of_aemeasurable hL₁.aemeasurable h_orth.aemeasurable,
        h_orth.map_eq]
      change ((gaussianReal 0 2).prod (gaussianReal 0 2)).map
        (Prod.map id ((-1 / 2 : ℝ) * ·)) = _
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _), Measure.map_id,
        gaussianReal_map_const_mul, mul_zero]
      congr 2; ext; norm_num
    let L₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 / 2 + p.2)
    have hL₂ : Measurable L₂ :=
      measurable_fst.prodMk ((measurable_fst.div_const 2).add measurable_snd)
    have h_pair_eq : P.map (fun ω ↦ (Stilde ω, η₁ ω)) =
        ((gaussianReal 0 2).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map L₂ := by
      have hfn : (fun ω ↦ (Stilde ω, η₁ ω)) = L₂ ∘ fun ω ↦ (Stilde ω, (η₁ ω - η₀ ω) / 2) := by
        ext ω <;> simp [L₂, Stilde, η₀, η₁]; ring
      rw [hfn, ← AEMeasurable.map_map_of_aemeasurable hL₂.aemeasurable h_half_law.aemeasurable,
        h_half_law.map_eq]
    rw [h_pair_eq, hStilde_gauss.map_eq]
    ext A hA
    rw [Measure.map_apply hL₂ hA, Measure.prod_apply (hL₂ hA), Measure.compProd_apply hA]
    refine lintegral_congr fun s ↦ ?_
    rw [hκ_apply s, ← zero_add (s / 2),
      ← gaussianReal_map_add_const (s / 2) (μ := 0) (v := (1 / 2 : ℝ≥0)),
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hA)]
    congr 1; ext z; simp [L₂, add_comm]
  have h_cond_ae := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_fst.add measurable_snd).aemeasurable measurable_snd.aemeasurable h_compProd
  have hae_ω : ∀ᵐ ω ∂P, condDistrib η₁ Stilde P (Stilde ω) = κ (Stilde ω) :=
    ae_of_ae_map hStilde_self.aemeasurable h_cond_ae
  have hxiTilde1_ae : xiTilde1 =ᵐ[P] fun ω ↦ (ω.1 + ω.2) / 2 + (1 / √2) * ω.2 := by
    filter_upwards [hae_ω] with ω hω
    change condQuantileMap (condDistrib η₁ Stilde P) 1 (Stilde ω) (η₁ ω) = _
    rw [condQuantileMap_def, hω, hκ_apply]
    have hu : cdf (gaussianReal 0 1) (η₁ ω) ∈ Ioo (0 : ℝ) 1 :=
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (η₁ ω),
       TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (η₁ ω)⟩
    rw [TauCeti.Probability.quantile_gaussianReal_eq_add_mul (Stilde ω / 2) (1 / 2 : ℝ≥0) hu]
    have hq : (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) (η₁ ω)) = η₁ ω :=
      Measure.quantile_cdf (gaussianReal 0 1)
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _) hu
    rw [hq, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  let f : ℝ × ℝ → ℝ := fun ω ↦ (ω.1 + ω.2) / 2 + (1 / √2) * ω.2
  have hf_sq_int_1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hf_id_int_1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h_prod_int1 : Integrable (fun ω : ℝ × ℝ ↦ (1 / 4 : ℝ) * ω.1 ^ 2) P :=
    (hf_sq_int_1.comp_fst (gaussianReal 0 1)).const_mul (1 / 4)
  have h_prod_int2 : Integrable (fun ω : ℝ × ℝ ↦ (1 / 2 + 1 / √2) * (ω.1 * ω.2)) P :=
    (hf_id_int_1.mul_prod hf_id_int_1).const_mul (1 / 2 + 1 / √2)
  have h_prod_int3 : Integrable (fun ω : ℝ × ℝ ↦ (1 / 2 + 1 / √2) ^ 2 * ω.2 ^ 2) P :=
    (hf_sq_int_1.comp_snd (gaussianReal 0 1)).const_mul ((1 / 2 + 1 / √2) ^ 2)
  have h_prod_int12 : Integrable (fun ω : ℝ × ℝ ↦
      (1 / 4 : ℝ) * ω.1 ^ 2 + (1 / 2 + 1 / √2) * (ω.1 * ω.2)) P :=
    h_prod_int1.add h_prod_int2
  have h_sq_eq : (fun ω : ℝ × ℝ ↦ f ω ^ 2) = fun ω : ℝ × ℝ ↦
      (1 / 4 : ℝ) * ω.1 ^ 2 + (1 / 2 + 1 / √2) * (ω.1 * ω.2) +
        (1 / 2 + 1 / √2) ^ 2 * ω.2 ^ 2 := by
    ext ω; dsimp only [f]; ring
  have h_int_f2 : ∫ ω, f ω ^ 2 ∂P = 1 + 1 / √2 := by
    rw [h_sq_eq, integral_add h_prod_int12 h_prod_int3,
      integral_add h_prod_int1 h_prod_int2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have h1 : ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P = 1 := by
      rw [integral_prod _ (hf_sq_int_1.comp_fst (gaussianReal 0 1))]
      simp [TauCeti.Probability.integral_sq_gaussianReal]
    have h2 : ∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂P = 0 := by
      rw [integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
    have h3 : ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂P = 1 := by
      rw [integral_prod _ (hf_sq_int_1.comp_snd (gaussianReal 0 1))]
      simp [TauCeti.Probability.integral_sq_gaussianReal]
    rw [h1, h2, h3, mul_zero, add_zero, mul_one, mul_one]
    have hsq2 : (1 / √2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    linear_combination hsq2
  have h_int_xiTilde12 : ∫ ω, xiTilde1 ω ^ 2 ∂P = 1 + 1 / √2 := by
    rw [integral_congr_ae (hxiTilde1_ae.mono fun ω hω ↦ by rw [hω]), h_int_f2]
  have h_ne : ∫ ω, xiTilde1 ω ^ 2 ∂P ≠ 1 := by
    rw [h_int_xiTilde12]
    have hpos : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  have h_not_law : ¬ HasLaw xiTilde1 (gaussianReal 0 1) P := by
    intro hlaw
    have h_eq1 : ∫ ω, xiTilde1 ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
    rw [TauCeti.Probability.integral_sq_gaussianReal] at h_eq1
    exact h_ne (by simpa using h_eq1)
  exact ⟨hind, hη₀, hη₁, hStilde_self, hxiTilde1_ae, h_int_xiTilde12, h_ne, h_not_law⟩

end Counterexample

end Papers.arxiv_2412_15043
