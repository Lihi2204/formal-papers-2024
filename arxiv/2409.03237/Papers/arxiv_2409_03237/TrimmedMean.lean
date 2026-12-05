module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.TrimmedMeanOrder
public import Papers.arxiv_2409_03237.TrimmedMeanEvents

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Univariate Trimmed-Mean Concentration (`Algorithm 1` / Theorem 3)

High-probability estimation guarantee for the sample-splitting univariate trimmed-mean estimator
(`Algorithm 1` of Maity and Mitra, `arXiv:2409.03237v1`, Section 4, Theorem 3, citing Lugosi and
Mendelson 2021) under the strong-contamination attack model when the clean reward distribution
has finite variance $\le \sigma_Z^2$ and trimming level
$\zeta = 8\varepsilon + 24\log(4/\delta)/M < 1/2$.

## Main declarations

* `Papers.«arxiv-2409.03237».trimMeanSplit_high_prob`: high-probability concentration of the
  sample-splitting trimmed mean `trimMeanSplit` on $M = 2m$ observations (`Theorem 3`).
* `Papers.«arxiv-2409.03237».trimMeanHistory_high_prob`: high-probability concentration of the
  historical reward filter `trimMeanHistory` for $t \ge T_{\lim}(\delta) + 1$ with
  $\zeta < 1/2$.

## Source correspondence

* Section 4 (`\label{sec:Algorithm}`), Theorem 3 (`\label{thm:lugosi}`, Eq. `(7)`):
  `trimMeanSplit_high_prob`, `trimMeanHistory_high_prob`.

## Implementation notes

* `trimMeanSplit_high_prob` and `trimMeanHistory_high_prob` replace the source sample-size
  condition $\delta \ge 4 e^{-M/2}$ with `trimZeta ε δ (2 * m) < 1 / 2` (respectively
  `trimZeta ε δ (2 * ((t + 1) / 2)) < 1 / 2`) so that the lower and upper quantile indices in
  `Algorithm 1` do not cross.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2409_03237

/-! ### Main High-Probability Concentration Theorems (Theorem 3) -/

section MainTheorems

private lemma trimMeanSplit_high_prob_zero_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {m : ℕ} (hm : 0 < m) (hζ : trimZeta ε δ (2 * m) < 1 / 2)
    {Z₁ Z₂ Y₁ Y₂ : Fin m → Ω → ℝ}
    (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ_mem : MemLp (Z₁ ⟨0, hm⟩) 2 μ)
    (hZ_var : variance (Z₁ ⟨0, hm⟩) μ ≤ 0 ^ 2)
    (hcont : ∀ ω,
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
      (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
        ⌊ε * (2 * (m : ℝ) + 1)⌋₊) :
    μ.real {ω | trimMeanConst * 0 *
        (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) <
      |trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) -
        ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} ≤ δ := by
  classical
  set Z₀ := Z₁ ⟨0, hm⟩
  set μ_Z := ∫ ω', Z₀ ω' ∂μ
  set L := Real.log (4 / δ)
  set ζ := trimZeta ε δ (2 * m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_gt_one : 1 < L := log_four_div_gt_one hδ₀ hδ₁
  have hζ_eq : ζ = 8 * ε + 12 * L / (m : ℝ) := by
    simp only [ζ, trimZeta_def, L, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hζ_pos : 0 < ζ := by rw [hζ_eq]; positivity
  have hζm_eq : ζ * (m : ℝ) = 8 * ε * (m : ℝ) + 12 * L := by
    rw [hζ_eq]; field_simp [hm_pos.ne']
  have hZ₀_meas : AEMeasurable Z₀ μ := hZ_mem.aestronglyMeasurable.aemeasurable
  have hvar0 : variance Z₀ μ = 0 := le_antisymm (by simpa using hZ_var) (variance_nonneg Z₀ μ)
  have hae0 : ∀ᵐ ω ∂μ, Z₀ ω = μ_Z := ae_eq_integral_of_variance_eq_zero hZ_mem hvar0
  have hae₁ : ∀ i : Fin m, ∀ᵐ ω ∂μ, Z₁ i ω = μ_Z := fun i ↦ by
    refine ae_iff.mpr ?_
    have hpre : (Z₁ i) ⁻¹' {μ_Z}ᶜ = {ω | Z₁ i ω ≠ μ_Z} := rfl
    have hpre0 : Z₀ ⁻¹' {μ_Z}ᶜ = {ω | Z₀ ω ≠ μ_Z} := rfl
    rw [← hpre, ← Measure.map_apply_of_aemeasurable (hZ₁_ident i).aemeasurable_fst
      (measurableSet_singleton μ_Z).compl, (hZ₁_ident i).map_eq,
      Measure.map_apply_of_aemeasurable hZ₀_meas (measurableSet_singleton μ_Z).compl, hpre0]
    exact ae_iff.mp hae0
  have hae₂ : ∀ i : Fin m, ∀ᵐ ω ∂μ, Z₂ i ω = μ_Z := fun i ↦ by
    refine ae_iff.mpr ?_
    have hpre : (Z₂ i) ⁻¹' {μ_Z}ᶜ = {ω | Z₂ i ω ≠ μ_Z} := rfl
    have hpre0 : Z₀ ⁻¹' {μ_Z}ᶜ = {ω | Z₀ ω ≠ μ_Z} := rfl
    rw [← hpre, ← Measure.map_apply_of_aemeasurable (hZ₂_ident i).aemeasurable_fst
      (measurableSet_singleton μ_Z).compl, (hZ₂_ident i).map_eq,
      Measure.map_apply_of_aemeasurable hZ₀_meas (measurableSet_singleton μ_Z).compl, hpre0]
    exact ae_iff.mp hae0
  have hall : ∀ᵐ ω ∂μ, (∀ i, Z₁ i ω = μ_Z) ∧ (∀ i, Z₂ i ω = μ_Z) :=
    (ae_all_iff.mpr hae₁).and (ae_all_iff.mpr hae₂)
  have hnull_bad : μ {ω | trimMeanConst * 0 *
      (Real.sqrt ε + Real.sqrt (L / (2 * (m : ℝ)))) <
      |trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) - μ_Z|} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
    simp only [Set.mem_ofPred_eq, mul_zero, zero_mul] at hω
    simp only [Set.mem_ofPred_eq, not_and, not_forall]
    intro hZ1_eq
    by_contra hZ2_eq
    push Not at hZ2_eq
    set c := ⌊ε * (2 * (m : ℝ) + 1)⌋₊
    have hc_real : (c : ℝ) ≤ ε * (2 * (m : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg hε₀ (by positivity))
    have hc_le_k : c ≤ ⌊ζ * (m : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have hεm : 0 ≤ 6 * ε * (m : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hε₀) hm_pos.le
      have hrem : 0 ≤ 12 * L / (m : ℝ) := by positivity
      have h8ε : 8 * ε ≤ ζ := by linarith
      have hexp : ε * (2 * (m : ℝ) + 1) = 2 * ε * (m : ℝ) + ε := by ring
      linarith
    have hout₁ : (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ∉ Set.Icc μ_Z μ_Z)).card ≤
        ⌊ζ * (m : ℝ)⌋₊ := by
      have hsub : Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ∉ Set.Icc μ_Z μ_Z) ⊆
          Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, not_and_or] at hi ⊢
        rw [hZ1_eq i]; intro heq; rcases hi with h | h <;> exact h (by linarith)
      exact ((Finset.card_le_card hsub).trans ((Nat.le_add_right _ _).trans (hcont ω))).trans
        hc_le_k
    have hq := trimQuantiles_subset_Icc hm hζ_pos.le hζ hout₁
    have hq_eq : (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).1 = μ_Z ∧
        (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).2 = μ_Z := by
      have hord := trimQuantiles_fst_le_snd ε δ hm (fun i ↦ Y₁ i ω)
      exact ⟨le_antisymm (hord.trans hq.2) hq.1, le_antisymm hq.2 (hq.1.trans hord)⟩
    have hest : trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) = μ_Z := by
      rw [trimMeanSplit_def]; dsimp only; rw [hq_eq.1, hq_eq.2]
      have hcl : ∀ x : ℝ, clampInterval μ_Z μ_Z x = μ_Z := fun x ↦ by
        have := clampInterval_mem_Icc (le_rfl : μ_Z ≤ μ_Z) x
        simp only [Set.mem_Icc] at this; linarith [this.1, this.2]
      simp [hcl, hm_pos.ne']
    rw [hest, sub_self, abs_zero] at hω; exact lt_irrefl 0 hω
  rw [(measureReal_eq_zero_iff).mpr hnull_bad]; exact hδ₀.le

private lemma trimMeanSplit_good_event_bound
    {ε δ σ_Z μ_Z q_lo q_hi : ℝ} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ_pos : 0 < σ_Z) {m : ℕ} (hm : 0 < m)
    (hζ_pos : 0 < trimZeta ε δ (2 * m)) (hζ : trimZeta ε δ (2 * m) < 1 / 2)
    {z₁ z₂ y₁ y₂ : Fin m → ℝ}
    (hcont₁ : (Finset.univ.filter (fun i : Fin m ↦ y₁ i ≠ z₁ i)).card ≤ ⌊ε * (2 * (m : ℝ) + 1)⌋₊)
    (hcont₂ : (Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card ≤ ⌊ε * (2 * (m : ℝ) + 1)⌋₊)
    (h1 : ((Finset.univ.filter (fun i : Fin m ↦
        z₁ i ∉ Set.Icc (μ_Z - 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m)))
          (μ_Z + 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m))))).card : ℝ) ≤
      (3 / 8) * trimZeta ε δ (2 * m) * (m : ℝ))
    (h2l : (trimQuantiles ε δ hm y₁).1 ≤ q_lo)
    (h2h : q_hi ≤ (trimQuantiles ε δ hm y₁).2)
    (h3 : ((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) ≤
      6 * trimZeta ε δ (2 * m) * (m : ℝ))
    (h4 : |(1 / (m : ℝ)) * ∑ i : Fin m,
        (clampInterval (μ_Z - 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m)))
          (μ_Z + 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m))) (z₂ i) - μ_Z)| ≤
      12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
        (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m))) :
    |trimMeanSplit ε δ hm y₁ y₂ - μ_Z| ≤
      trimMeanConst * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_gt_one : 1 < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have hζ_eq : trimZeta ε δ (2 * m) = 8 * ε + 12 * Real.log (4 / δ) / (m : ℝ) := by
    simp only [trimZeta_def, Nat.cast_mul, Nat.cast_ofNat]; ring
  set τ := 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m))
  have hsqrtζ_pos : 0 < Real.sqrt (trimZeta ε δ (2 * m)) := Real.sqrt_pos.mpr hζ_pos
  have hτ_pos : 0 < τ := div_pos (mul_pos (by norm_num) hσ_pos) hsqrtζ_pos
  have hsqrtζ_le : Real.sqrt (trimZeta ε δ (2 * m)) ≤
      3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
    have h1_le : trimZeta ε δ (2 * m) ≤ 9 * ε + 25 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by
      have hL2 : Real.log (4 / δ) / (m : ℝ) = 2 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by ring
      have hL_div_nn : 0 ≤ Real.log (4 / δ) / (2 * (m : ℝ)) := by positivity
      rw [hζ_eq, mul_div_assoc, hL2]; linarith
    calc
      Real.sqrt (trimZeta ε δ (2 * m))
        ≤ Real.sqrt (9 * ε + 25 * (Real.log (4 / δ) / (2 * (m : ℝ)))) := Real.sqrt_le_sqrt h1_le
      _ ≤ Real.sqrt (9 * ε) + Real.sqrt (25 * (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
          sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ = 3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε_div_sqrtζ : ε / Real.sqrt (trimZeta ε δ (2 * m)) ≤ (1 / 2) * Real.sqrt ε := by
    rcases hε₀.eq_or_lt with rfl | hε_pos
    · simp
    · have hRε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have h4ε : 4 * ε ≤ trimZeta ε δ (2 * m) := by
        have hrem : 0 ≤ 12 * Real.log (4 / δ) / (m : ℝ) := by positivity
        linarith
      have hsqrtζ_ge : 2 * Real.sqrt ε ≤ Real.sqrt (trimZeta ε δ (2 * m)) := by
        calc
          2 * Real.sqrt ε = Real.sqrt (4 * ε) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (trimZeta ε δ (2 * m)) := Real.sqrt_le_sqrt h4ε
      rw [div_le_iff₀ hsqrtζ_pos]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε₀
      nlinarith
  have hout₁_le : (Finset.univ.filter (fun i : Fin m ↦
      y₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card ≤ ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ := by
    have hsub : Finset.univ.filter (fun i : Fin m ↦ y₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ)) ⊆
        Finset.univ.filter (fun i : Fin m ↦ z₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ)) ∪
        Finset.univ.filter (fun i : Fin m ↦ y₁ i ≠ z₁ i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, not_and_or,
        Finset.mem_union] at hi ⊢
      by_cases heq : y₁ i = z₁ i
      · left; rwa [← heq]
      · right; exact heq
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc1r : ((Finset.univ.filter (fun i : Fin m ↦
        y₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin m ↦ z₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin m ↦ y₁ i ≠ z₁ i)).card : ℝ) := by exact_mod_cast hc1
    have hc2 : ((Finset.univ.filter (fun i : Fin m ↦ y₁ i ≠ z₁ i)).card : ℝ) ≤
        ε * (2 * (m : ℝ) + 1) :=
      (Nat.cast_le.mpr hcont₁).trans (Nat.floor_le (mul_nonneg hε₀ (by positivity)))
    have hsum_le : ((Finset.univ.filter (fun i : Fin m ↦
        y₁ i ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ) ≤
        trimZeta ε δ (2 * m) * (m : ℝ) := by
      have hrem : 0 ≤ 12 * Real.log (4 / δ) / (m : ℝ) := by positivity
      have h8ε : 8 * ε ≤ trimZeta ε δ (2 * m) := by rw [hζ_eq]; linarith
      have h8εm : 8 * (ε * (m : ℝ)) ≤ trimZeta ε δ (2 * m) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right h8ε hm_pos.le; linarith
      have hexp : ε * (2 * (m : ℝ) + 1) = 2 * ε * (m : ℝ) + ε := by ring
      have hεm : ε ≤ ε * (m : ℝ) := le_mul_of_one_le_right hε₀ (by exact_mod_cast hm)
      linarith
    exact Nat.le_floor hsum_le
  have hq_box := trimQuantiles_subset_Icc hm hζ_pos.le hζ hout₁_le
  have hdet := abs_trimMeanSplit_sub_le (y₂ := y₂) (z₂ := z₂) hm hq_box.1 h2l h2h hq_box.2
  have hc₂_le : ((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) ≤
      ε * (2 * (m : ℝ) + 1) :=
    (Nat.cast_le.mpr hcont₂).trans (Nat.floor_le (mul_nonneg hε₀ (by positivity)))
  have hadv_term : (1 / (m : ℝ)) *
      (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ)) ≤
      12 * σ_Z * Real.sqrt ε := by
    have h2m1 : (2 * (m : ℝ) + 1) / (m : ℝ) ≤ 3 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]; linarith
    calc
      (1 / (m : ℝ)) *
          (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ))
        ≤ (1 / (m : ℝ)) * ((ε * (2 * (m : ℝ) + 1)) * (2 * τ)) := by gcongr
      _ = 8 * σ_Z * ((2 * (m : ℝ) + 1) / (m : ℝ)) *
            (ε / Real.sqrt (trimZeta ε δ (2 * m))) := by dsimp only [τ]; ring
      _ ≤ 8 * σ_Z * 3 * ((1 / 2) * Real.sqrt ε) := by gcongr
      _ = 12 * σ_Z * Real.sqrt ε := by ring
  have hbnd_term : (1 / (m : ℝ)) *
      (((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) *
        (2 * τ)) ≤ 48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by
    calc
      (1 / (m : ℝ)) *
          (((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) *
            (2 * τ))
        ≤ (1 / (m : ℝ)) * ((6 * trimZeta ε δ (2 * m) * (m : ℝ)) * (2 * τ)) := by gcongr
      _ = 48 * σ_Z * (trimZeta ε δ (2 * m) / Real.sqrt (trimZeta ε δ (2 * m))) := by
          dsimp only [τ]; field_simp [hm_pos.ne']; ring
      _ = 48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by
          congr 1; rw [div_eq_iff hsqrtζ_pos.ne', Real.mul_self_sqrt hζ_pos.le]
  have h49 : (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) +
      48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) ≤
      (193 / 4) * σ_Z * (3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := by
    calc
      (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) +
          48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m))
        = (193 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by ring
      _ ≤ (193 / 4) * σ_Z * (3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsqrtζ_le (by positivity)
  have h256 : 12 * σ_Z * Real.sqrt ε +
      12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
      (193 / 4) * σ_Z * (3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) ≤
      256 * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := by
    calc
      12 * σ_Z * Real.sqrt ε +
          12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
          (193 / 4) * σ_Z * (3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))))
        = (627 / 4) * (σ_Z * Real.sqrt ε) +
          (1013 / 4) * (σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := by ring
      _ ≤ 256 * (σ_Z * Real.sqrt ε) +
          256 * (σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (show (627 / 4 : ℝ) ≤ 256 by norm_num) (by positivity))
            (mul_le_mul_of_nonneg_right (show (1013 / 4 : ℝ) ≤ 256 by norm_num) (by positivity))
      _ = 256 * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := by ring
  rw [trimMeanConst_def]
  calc
    |trimMeanSplit ε δ hm y₁ y₂ - μ_Z|
      ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, (clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i) - μ_Z)| +
        (1 / (m : ℝ)) *
          (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ) +
            ((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) *
              (2 * τ)) := hdet
    _ = |(1 / (m : ℝ)) * ∑ i : Fin m, (clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i) - μ_Z)| +
        (1 / (m : ℝ)) * (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ)) +
        (1 / (m : ℝ)) *
          (((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) *
            (2 * τ)) := by ring
    _ ≤ (12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
          (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m))) +
        12 * σ_Z * Real.sqrt ε +
        48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) :=
        add_le_add (add_le_add h4 hadv_term) hbnd_term
    _ = 12 * σ_Z * Real.sqrt ε +
        12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
        ((1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) +
          48 * σ_Z * Real.sqrt (trimZeta ε δ (2 * m))) := by ring
    _ ≤ 12 * σ_Z * Real.sqrt ε +
        12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
        (193 / 4) * σ_Z * (3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
        add_le_add_right h49
          (12 * σ_Z * Real.sqrt ε + 12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))))
    _ ≤ 256 * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) := h256

private lemma trimMeanSplit_high_prob_core {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε δ σ_Z : ℝ} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : 0 ≤ σ_Z) {m : ℕ} (hm : 0 < m)
    (hζ : trimZeta ε δ (2 * m) < 1 / 2)
    {Z₁ Z₂ Y₁ Y₂ : Fin m → Ω → ℝ}
    (hZ_indep : iIndepFun (Sum.elim Z₁ Z₂) μ)
    (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ_mem : MemLp (Z₁ ⟨0, hm⟩) 2 μ)
    (hZ_var : variance (Z₁ ⟨0, hm⟩) μ ≤ σ_Z ^ 2)
    (hcont : ∀ ω,
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
      (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
        ⌊ε * (2 * (m : ℝ) + 1)⌋₊) :
    μ.real {ω | trimMeanConst * σ_Z *
        (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) <
      |trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) -
        ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} ≤ δ := by
  classical
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · exact trimMeanSplit_high_prob_zero_var hε₀ hδ₀ hδ₁ hm hζ
      hZ₁_ident hZ₂_ident hZ_mem hZ_var hcont
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_gt_one : 1 < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have hζ_eq : trimZeta ε δ (2 * m) = 8 * ε + 12 * Real.log (4 / δ) / (m : ℝ) := by
    simp only [trimZeta_def, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hζ_pos : 0 < trimZeta ε δ (2 * m) := by rw [hζ_eq]; positivity
  have hζm_eq : trimZeta ε δ (2 * m) * (m : ℝ) =
      8 * ε * (m : ℝ) + 12 * Real.log (4 / δ) := by
    rw [hζ_eq]; field_simp [hm_pos.ne']
  have hζm_ge : 12 * Real.log (4 / δ) ≤ trimZeta ε δ (2 * m) * (m : ℝ) := by
    rw [hζm_eq]; linarith [show (0 : ℝ) ≤ 8 * ε * (m : ℝ) by positivity]
  have hZ₀_meas : AEMeasurable (Z₁ ⟨0, hm⟩) μ := hZ_mem.aestronglyMeasurable.aemeasurable
  let τ := 4 * σ_Z / Real.sqrt (trimZeta ε δ (2 * m))
  have hsqrtζ_pos : 0 < Real.sqrt (trimZeta ε δ (2 * m)) := Real.sqrt_pos.mpr hζ_pos
  have hτ_pos : 0 < τ := div_pos (mul_pos (by norm_num) hσ_pos) hsqrtζ_pos
  have hν_prob : IsProbabilityMeasure (μ.map (Z₁ ⟨0, hm⟩)) :=
    isProbabilityMeasure_map_of_aemeasurable μ hZ₀_meas
  have htail_tau : μ.real {ω | τ ≤ |Z₁ ⟨0, hm⟩ ω - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} ≤
      trimZeta ε δ (2 * m) / 16 := by
    calc
      μ.real {ω | τ ≤ |Z₁ ⟨0, hm⟩ ω - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|}
        ≤ variance (Z₁ ⟨0, hm⟩) μ / τ ^ 2 := by
          have h := meas_ge_le_variance_div_sq hZ_mem hτ_pos
          have hnn : 0 ≤ variance (Z₁ ⟨0, hm⟩) μ / τ ^ 2 :=
            div_nonneg (variance_nonneg (Z₁ ⟨0, hm⟩) μ) (sq_nonneg τ)
          rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      _ ≤ σ_Z ^ 2 / τ ^ 2 := div_le_div_of_nonneg_right hZ_var (sq_nonneg τ)
      _ = trimZeta ε δ (2 * m) / 16 := by
        dsimp only [τ]; rw [div_pow, Real.sq_sqrt hζ_pos.le]
        field_simp [hσ_pos.ne', hζ_pos.ne']; ring
  have hq_lo_ge : (∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ ≤
      lowerQuantile (μ.map (Z₁ ⟨0, hm⟩)) (2 * trimZeta ε δ (2 * m)) := by
    refine le_csSup (lowerQuantile_set_bddAbove (μ.map (Z₁ ⟨0, hm⟩)) (by linarith)) ?_
    have hsub : {ω | Z₁ ⟨0, hm⟩ ω ∈ Set.Iio ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)} ⊆
        {ω | τ ≤ |Z₁ ⟨0, hm⟩ ω - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hω ⊢; rw [le_abs]; right; linarith
    have hmap : (μ.map (Z₁ ⟨0, hm⟩)).real (Set.Iio ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)) =
        μ.real {ω | Z₁ ⟨0, hm⟩ ω ∈ Set.Iio ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)} := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Iio]; rfl
    change (μ.map (Z₁ ⟨0, hm⟩)).real (Set.Iio ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)) ≤
      2 * trimZeta ε δ (2 * m)
    rw [hmap]; exact ((measureReal_mono hsub).trans htail_tau).trans (by linarith)
  have hq_hi_le : upperQuantile (μ.map (Z₁ ⟨0, hm⟩)) (2 * trimZeta ε δ (2 * m)) ≤
      (∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ := by
    have : IsProbabilityMeasure ((μ.map (Z₁ ⟨0, hm⟩)).map Neg.neg) :=
      isProbabilityMeasure_map_of_aemeasurable (μ.map (Z₁ ⟨0, hm⟩)) measurable_neg.aemeasurable
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ)) =
        Set.Ioi ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) := by ext x; simp
    have hsub : {ω | Z₁ ⟨0, hm⟩ ω ∈ Set.Ioi ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ)} ⊆
        {ω | τ ≤ |Z₁ ⟨0, hm⟩ ω - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hω ⊢; rw [le_abs]; left; linarith
    have hmem : -((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) ∈
        {x : ℝ | ((μ.map (Z₁ ⟨0, hm⟩)).map Neg.neg).real (Set.Iio x) ≤
          2 * trimZeta ε δ (2 * m)} := by
      change ((μ.map (Z₁ ⟨0, hm⟩)).map Neg.neg).real
        (Set.Iio (-((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ))) ≤ 2 * trimZeta ε δ (2 * m)
      rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Iio, hpre, ← Measure.real]
      have hmap : (μ.map (Z₁ ⟨0, hm⟩)).real (Set.Ioi ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ)) =
          μ.real {ω | Z₁ ⟨0, hm⟩ ω ∈ Set.Ioi ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ)} := by
        rw [Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Ioi]; rfl
      rw [hmap]; exact ((measureReal_mono hsub).trans htail_tau).trans (by linarith)
    have hle := le_csSup
      (lowerQuantile_set_bddAbove ((μ.map (Z₁ ⟨0, hm⟩)).map Neg.neg) (by linarith)) hmem
    rw [upperQuantile_def, lowerQuantile_def]
    linarith
  have hZ₁_indep : iIndepFun Z₁ μ := hZ_indep.precomp (g := Sum.inl) Sum.inl_injective
  have hZ₂_indep : iIndepFun Z₂ μ := hZ_indep.precomp (g := Sum.inr) Sum.inr_injective
  have hcont₁ : ∀ ω, (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card ≤
      ⌊ε * (2 * (m : ℝ) + 1)⌋₊ := fun ω ↦ (Nat.le_add_right _ _).trans (hcont ω)
  have hE₁_prob := event1_clean_outliers_prob_le hm hZ₁_indep hZ₁_ident hZ₀_meas
    hδ₀ hδ₁ hζ_pos hζm_ge htail_tau
  have hE₂_lo_prob := event2_lo_quantile_prob_le hm hZ₁_indep hZ₁_ident hZ₀_meas
    hε₀ hδ₀ hδ₁ rfl hζ_pos hζ hζm_ge hcont₁
  have hE₂_hi_prob := event2_hi_quantile_prob_le hm hZ₁_indep hZ₁_ident hZ₀_meas
    hε₀ hδ₀ hδ₁ rfl hζ_pos hζ hζm_ge hcont₁
  have hE₃_prob := event3_boundary_prob_le hm hZ₂_indep hZ₂_ident hZ₀_meas
    hδ₀ hδ₁ hζ_pos hζ hζm_ge
  have hE₄_prob := event4_clamped_avg_prob_le hm hZ₂_indep hZ₂_ident hZ_mem
    hδ₀ hδ₁ hσ hτ_pos hZ_var
  have hsqrtζ_le : Real.sqrt (trimZeta ε δ (2 * m)) ≤
      3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
    have h1 : trimZeta ε δ (2 * m) ≤ 9 * ε + 25 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by
      have hL2 : Real.log (4 / δ) / (m : ℝ) = 2 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by ring
      have hL_div_nn : 0 ≤ Real.log (4 / δ) / (2 * (m : ℝ)) := by positivity
      rw [hζ_eq, mul_div_assoc, hL2]; linarith
    calc
      Real.sqrt (trimZeta ε δ (2 * m))
        ≤ Real.sqrt (9 * ε + 25 * (Real.log (4 / δ) / (2 * (m : ℝ)))) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (9 * ε) + Real.sqrt (25 * (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
          sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ = 3 * Real.sqrt ε + 5 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε_div_sqrtζ : ε / Real.sqrt (trimZeta ε δ (2 * m)) ≤ (1 / 2) * Real.sqrt ε := by
    rcases hε₀.eq_or_lt with rfl | hε_pos
    · simp
    · have hRε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have h4ε : 4 * ε ≤ trimZeta ε δ (2 * m) := by
        have hrem : 0 ≤ 12 * Real.log (4 / δ) / (m : ℝ) := by positivity
        linarith
      have hsqrtζ_ge : 2 * Real.sqrt ε ≤ Real.sqrt (trimZeta ε δ (2 * m)) := by
        calc
          2 * Real.sqrt ε = Real.sqrt (4 * ε) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (trimZeta ε δ (2 * m)) := Real.sqrt_le_sqrt h4ε
      rw [div_le_iff₀ hsqrtζ_pos]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε₀
      nlinarith
  have hRL_div_sqrtζ : (Real.log (4 / δ) / (2 * (m : ℝ))) / Real.sqrt (trimZeta ε δ (2 * m)) ≤
      (1 / 4) * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
    have hRL_pos : 0 < Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    have h16L : 16 * (Real.log (4 / δ) / (2 * (m : ℝ))) ≤ trimZeta ε δ (2 * m) := by
      have h16eq : 16 * (Real.log (4 / δ) / (2 * (m : ℝ))) =
          8 * Real.log (4 / δ) / (m : ℝ) := by ring
      have h12eq : 12 * Real.log (4 / δ) / (m : ℝ) =
          8 * Real.log (4 / δ) / (m : ℝ) + 4 * Real.log (4 / δ) / (m : ℝ) := by ring
      have h8ε : 0 ≤ 8 * ε := by positivity
      have h4L : 0 ≤ 4 * Real.log (4 / δ) / (m : ℝ) := by positivity
      rw [h16eq, hζ_eq, h12eq]; linarith
    have hsqrtζ_ge : 4 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) ≤
        Real.sqrt (trimZeta ε δ (2 * m)) := by
      calc
        4 * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))
          = Real.sqrt (16 * (Real.log (4 / δ) / (2 * (m : ℝ)))) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (trimZeta ε δ (2 * m)) := Real.sqrt_le_sqrt h16L
    rw [div_le_iff₀ hsqrtζ_pos]
    have hsq : Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) ^ 2 =
        Real.log (4 / δ) / (2 * (m : ℝ)) := Real.sq_sqrt (by positivity)
    nlinarith
  have hW_mean_eq : ∀ i : Fin m,
      μ[fun ω ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
        ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ] =
      μ[fun ω ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
        ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ ⟨0, hm⟩ ω) - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ] := fun i ↦ by
    have hcl_meas : Measurable (fun x : ℝ ↦
        clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) x -
        ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) :=
      (measurable_clampInterval _ _).sub measurable_const
    exact (((hZ₂_ident i).trans (hZ₂_ident ⟨0, hm⟩).symm).comp hcl_meas).integral_eq
  have hW_bias : |μ[fun ω ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
      ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ ⟨0, hm⟩ ω) - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ]| ≤
      (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by
    have h1 := abs_integral_clampInterval_sub_le ((hZ₂_ident ⟨0, hm⟩).memLp_iff.mpr hZ_mem) hτ_pos
      (((hZ₂_ident ⟨0, hm⟩).variance_eq).le.trans hZ_var)
    rw [(hZ₂_ident ⟨0, hm⟩).integral_eq] at h1
    have h2 : σ_Z ^ 2 / τ = (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by
      dsimp only [τ]; field_simp [hσ_pos.ne', hsqrtζ_pos.ne']
    exact h1.trans_eq h2
  have hL₁₆_le : Real.log (16 / δ) ≤ 3 * Real.log (4 / δ) :=
    log_sixteen_div_le_three_mul hδ₀ hδ₁
  have hdev_le : σ_Z * Real.sqrt (2 * Real.log (16 / δ) / (m : ℝ)) +
      (4 * τ / 3) * (Real.log (16 / δ) / (m : ℝ)) ≤
      12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
    have hterm1 : σ_Z * Real.sqrt (2 * Real.log (16 / δ) / (m : ℝ)) ≤
        4 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
      have h1 : 2 * Real.log (16 / δ) / (m : ℝ) ≤ 16 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by
        have h16eq : 16 * (Real.log (4 / δ) / (2 * (m : ℝ))) =
            8 * Real.log (4 / δ) / (m : ℝ) := by ring
        rw [h16eq, div_le_div_iff₀ hm_pos hm_pos]; nlinarith
      calc
        σ_Z * Real.sqrt (2 * Real.log (16 / δ) / (m : ℝ))
          ≤ σ_Z * Real.sqrt (16 * (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hσ_pos.le
        _ = 4 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]; ring
    have hterm2 : (4 * τ / 3) * (Real.log (16 / δ) / (m : ℝ)) ≤
        8 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by
      have h1 : Real.log (16 / δ) / (m : ℝ) ≤ 6 * (Real.log (4 / δ) / (2 * (m : ℝ))) := by
        have h6eq : 6 * (Real.log (4 / δ) / (2 * (m : ℝ))) =
            3 * Real.log (4 / δ) / (m : ℝ) := by ring
        rw [h6eq, div_le_div_iff₀ hm_pos hm_pos]; nlinarith
      calc
        (4 * τ / 3) * (Real.log (16 / δ) / (m : ℝ))
          ≤ (4 * τ / 3) * (6 * (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 32 * σ_Z * ((Real.log (4 / δ) / (2 * (m : ℝ))) /
              Real.sqrt (trimZeta ε δ (2 * m))) := by dsimp only [τ]; ring
        _ ≤ 32 * σ_Z * ((1 / 4) * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hRL_div_sqrtζ (by positivity)
        _ = 8 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) := by ring
    linarith
  refine (measureReal_le_of_subset_five μ
    ?_ hE₁_prob hE₂_lo_prob hE₂_hi_prob hE₃_prob hE₄_prob).trans (by linarith)
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨h1, h2l, h2h, h3, h4⟩
  simp only [Set.mem_ofPred_eq, not_lt] at h1 h2l h2h h3 h4 hω
  have hW_avg : |(1 / (m : ℝ)) * ∑ i : Fin m,
      (clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) -
        ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ)| ≤
      12 * σ_Z * Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ))) +
      (1 / 4) * σ_Z * Real.sqrt (trimZeta ε δ (2 * m)) := by
    have hrew : (1 / (m : ℝ)) * ∑ i : Fin m,
        (clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) -
          ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) =
        (1 / (m : ℝ)) * ∑ i : Fin m,
          ((clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) -
            ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) -
            μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
              ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ]) +
        μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
          ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ ⟨0, hm⟩ ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ] := by
      have hsum : ∑ i : Fin m,
          ((clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) -
            ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) -
            μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
              ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ]) =
          (∑ i : Fin m, (clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
            ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ)) -
            (m : ℝ) * μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
              ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ ⟨0, hm⟩ ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ] := by
        rw [Finset.sum_sub_distrib]; simp [hW_mean_eq]
      rw [hsum]; field_simp [hm_pos.ne']; ring
    rw [hrew]
    have htri := abs_add_le
      ((1 / (m : ℝ)) * ∑ i : Fin m,
        ((clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ) ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω) -
          ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) -
          μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
            ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ i ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ]))
      (μ[fun ω' ↦ clampInterval ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) - τ)
        ((∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ) + τ) (Z₂ ⟨0, hm⟩ ω') - ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ])
    linarith
  have hcont₂ : (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
      ⌊ε * (2 * (m : ℝ) + 1)⌋₊ := (Nat.le_add_left _ _).trans (hcont ω)
  have hbound := trimMeanSplit_good_event_bound hε₀ hδ₀ hδ₁ hσ_pos hm hζ_pos hζ
    (hcont₁ ω) hcont₂ h1 h2l h2h h3 hW_avg
  exact not_lt_of_ge hbound hω

/-- High-probability concentration of the sample-splitting univariate trimmed-mean estimator
`trimMeanSplit` on $M = 2m$ observations under strong contamination (`Algorithm 1` / Theorem 3
of `arXiv:2409.03237v1`). -/
theorem trimMeanSplit_high_prob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε δ σ_Z : ℝ} (hε₀ : 0 ≤ ε) (_hε₁ : ε < 1 / 16) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : 0 ≤ σ_Z) {m : ℕ} (hm : 0 < m)
    (hζ : trimZeta ε δ (2 * m) < 1 / 2)
    {Z₁ Z₂ Y₁ Y₂ : Fin m → Ω → ℝ}
    (hZ_indep : iIndepFun (Sum.elim Z₁ Z₂) μ)
    (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) (Z₁ ⟨0, hm⟩) μ μ)
    (hZ_mem : MemLp (Z₁ ⟨0, hm⟩) 2 μ)
    (hZ_var : variance (Z₁ ⟨0, hm⟩) μ ≤ σ_Z ^ 2)
    (hcont : ∀ ω, IsStrongContaminationOnFin ε
      (Fin.append (fun i ↦ Z₁ i ω) (fun i ↦ Z₂ i ω))
      (Fin.append (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω))) :
    μ.real {ω | trimMeanConst * σ_Z *
        (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) <
      |trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) -
        ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} ≤ δ := by
  classical
  refine trimMeanSplit_high_prob_core hε₀ hδ₀ hδ₁ hσ hm hζ
    hZ_indep hZ₁_ident hZ₂_ident hZ_mem hZ_var fun ω ↦ ?_
  have hc := hcont ω
  rw [isStrongContaminationOnFin_iff] at hc
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).map (Fin.castAddEmb m))
      ((Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).map (Fin.natAddEmb m)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at hval
    have hi := i.2
    omega
  have hunion :
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).map (Fin.castAddEmb m) ∪
      (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).map (Fin.natAddEmb m) ⊆
      Finset.univ.filter (fun idx : Fin (m + m) ↦
        Fin.append (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) idx ≠
        Fin.append (fun i ↦ Z₁ i ω) (fun i ↦ Z₂ i ω) idx) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simp only [Fin.castAddEmb_apply, Fin.append_left]; exact hi
    · simp only [Fin.natAddEmb_apply, Fin.append_right]; exact hi
  have hcard_le :
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
      (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
      ⌊ε * ((m + m : ℕ) : ℝ)⌋₊ := by
    calc
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
          (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card
        = ((Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).map (Fin.castAddEmb m) ∪
            (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).map
              (Fin.natAddEmb m)).card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      _ ≤ (Finset.univ.filter (fun idx : Fin (m + m) ↦
            Fin.append (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) idx ≠
            Fin.append (fun i ↦ Z₁ i ω) (fun i ↦ Z₂ i ω) idx)).card :=
          Finset.card_le_card hunion
      _ ≤ ⌊ε * ((m + m : ℕ) : ℝ)⌋₊ := hc
  have hfloor_le : ⌊ε * ((m + m : ℕ) : ℝ)⌋₊ ≤ ⌊ε * (2 * (m : ℝ) + 1)⌋₊ := by
    refine Nat.floor_mono ?_; push_cast; linarith
  exact hcard_le.trans hfloor_le

/-- High-probability concentration of the historical trimmed-mean operator `trimMeanHistory` on
$\{y_0, \dots, y_t\}$ when $t \ge T_{\lim}(\delta) + 1$ and $\zeta = 8\varepsilon +
24\log(4/\delta)/(2\lfloor(t+1)/2\rfloor) < 1/2$ (`Algorithm 1` / `Algorithm 2`, Theorem 3 of
`arXiv:2409.03237v1`). -/
theorem trimMeanHistory_high_prob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε δ σ_Z : ℝ} (hε₀ : 0 ≤ ε) (_hε₁ : ε < 1 / 16) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : 0 ≤ σ_Z) {t : ℕ} (ht : tLim δ + 1 ≤ t)
    (hζ : trimZeta ε δ (2 * ((t + 1) / 2)) < 1 / 2)
    {rClean yObs : ℕ → Ω → ℝ}
    (hr_indep : iIndepFun rClean μ)
    (hr_ident : ∀ k, IdentDistrib (rClean k) (rClean 0) μ μ)
    (hr_mem : MemLp (rClean 0) 2 μ)
    (hvar : variance (rClean 0) μ ≤ σ_Z ^ 2)
    (hcont : ∀ ω, ((Finset.range (t + 1)).filter (fun k ↦ yObs k ω ≠ rClean k ω)).card ≤
      ⌊ε * (t + 1 : ℝ)⌋₊) :
    μ.real {ω | trimMeanConst * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (t : ℝ))) <
      |trimMeanHistory ε δ (fun k ↦ yObs k ω) t - ∫ ω', rClean 0 ω' ∂μ|} ≤ δ := by
  classical
  have hL_gt_one : 1 < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have htlim_ge : 3 ≤ tLim δ := by
    rw [tLim_def]
    have hceil_nat : 2 < Nat.ceil (2 * Real.log (4 / δ)) := by
      exact_mod_cast (show (2 : ℝ) < 2 * Real.log (4 / δ) by linarith).trans_le (Nat.le_ceil _)
    omega
  set m := (t + 1) / 2
  have h2m_le : 2 * m ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hm : 0 < m := by omega
  have ht_le_2m : t ≤ 2 * m := by omega
  let Z₁ : Fin m → Ω → ℝ := fun i ω ↦ rClean i.1 ω
  let Z₂ : Fin m → Ω → ℝ := fun i ω ↦ rClean (m + i.1) ω
  let Y₁ : Fin m → Ω → ℝ := fun i ω ↦ yObs i.1 ω
  let Y₂ : Fin m → Ω → ℝ := fun i ω ↦ yObs (m + i.1) ω
  have hinj : Function.Injective (Sum.elim (fun i : Fin m ↦ i.1) (fun i : Fin m ↦ m + i.1)) := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (Fin.ext hab)
    · have hi := i.2; omega
    · have hj := j.2; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hZ_indep : iIndepFun (Sum.elim Z₁ Z₂) μ := by
    have hcomp : Sum.elim Z₁ Z₂ =
        fun idx : Fin m ⊕ Fin m ↦ rClean (Sum.elim (fun i : Fin m ↦ i.1)
          (fun i : Fin m ↦ m + i.1) idx) := by
      ext idx ω; rcases idx with i | i <;> rfl
    rw [hcomp]; exact hr_indep.precomp hinj
  have hZ₀_eq : Z₁ ⟨0, hm⟩ = rClean 0 := rfl
  have hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) (Z₁ ⟨0, hm⟩) μ μ := fun i ↦ by
    rw [hZ₀_eq]; exact hr_ident i.1
  have hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) (Z₁ ⟨0, hm⟩) μ μ := fun i ↦ by
    rw [hZ₀_eq]; exact hr_ident (m + i.1)
  have hZ_mem : MemLp (Z₁ ⟨0, hm⟩) 2 μ := by rwa [hZ₀_eq]
  have hZ_var : variance (Z₁ ⟨0, hm⟩) μ ≤ σ_Z ^ 2 := by rwa [hZ₀_eq]
  have hcont_split : ∀ ω,
      (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
      (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
        ⌊ε * (2 * (m : ℝ) + 1)⌋₊ := by
    intro ω
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).image (fun i : Fin m ↦ i.1))
        ((Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).image
          (fun i : Fin m ↦ m + i.1)) := by
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨j, _, hj⟩
      have hi := i.2
      omega
    have hunion :
        (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).image (fun i : Fin m ↦ i.1) ∪
        (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).image (fun i : Fin m ↦ m + i.1) ⊆
        (Finset.range (t + 1)).filter (fun k ↦ yObs k ω ≠ rClean k ω) := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_range] at hk ⊢
      rcases hk with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have hi_lt := i.2; exact ⟨by omega, hi⟩
      · have hi_lt := i.2; exact ⟨by omega, hi⟩
    have hinj₂ : Function.Injective (fun i : Fin m ↦ m + i.1) := fun i j h ↦ Fin.ext (by
      have hv : m + i.1 = m + j.1 := h
      omega)
    have hcard_le :
        (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
        (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card ≤
        ⌊ε * (t + 1 : ℝ)⌋₊ := by
      calc
        (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card +
            (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).card
          = ((Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).image (fun i : Fin m ↦ i.1) ∪
              (Finset.univ.filter (fun i : Fin m ↦ Y₂ i ω ≠ Z₂ i ω)).image
                (fun i : Fin m ↦ m + i.1)).card := by
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ Fin.val_injective,
              Finset.card_image_of_injective _ hinj₂]
        _ ≤ ((Finset.range (t + 1)).filter (fun k ↦ yObs k ω ≠ rClean k ω)).card :=
            Finset.card_le_card hunion
        _ ≤ ⌊ε * (t + 1 : ℝ)⌋₊ := hcont ω
    have hfloor_le : ⌊ε * (t + 1 : ℝ)⌋₊ ≤ ⌊ε * (2 * (m : ℝ) + 1)⌋₊ := by
      refine Nat.floor_mono ?_
      have ht1 : (t + 1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        exact_mod_cast (show t + 1 ≤ 2 * m + 1 by omega)
      exact mul_le_mul_of_nonneg_left ht1 hε₀
    exact hcard_le.trans hfloor_le
  have hcore := trimMeanSplit_high_prob_core hε₀ hδ₀ hδ₁ hσ hm hζ
    hZ_indep hZ₁_ident hZ₂_ident hZ_mem hZ_var hcont_split
  have hsub : {ω | trimMeanConst * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (t : ℝ))) <
      |trimMeanHistory ε δ (fun k ↦ yObs k ω) t - ∫ ω', rClean 0 ω' ∂μ|} ⊆
      {ω | trimMeanConst * σ_Z *
          (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) <
        |trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) -
          ∫ ω', Z₁ ⟨0, hm⟩ ω' ∂μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hhist : trimMeanHistory ε δ (fun k ↦ yObs k ω) t =
        trimMeanSplit ε δ hm (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) := by
      rw [trimMeanHistory_def]; split_ifs with h
      · rfl
      · exact False.elim (h hm)
    rw [hhist] at hω; rw [hZ₀_eq]
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_le_r : (t : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast ht_le_2m
    have hdiv : Real.log (4 / δ) / (2 * (m : ℝ)) ≤ Real.log (4 / δ) / (t : ℝ) :=
      div_le_div_of_nonneg_left (zero_le_one.trans hL_gt_one.le) ht_pos ht_le_r
    have hsqrt := Real.sqrt_le_sqrt hdiv
    have hconst_nn : 0 ≤ trimMeanConst * σ_Z :=
      mul_nonneg (zero_le_one.trans one_le_trimMeanConst) hσ
    have hthresh : trimMeanConst * σ_Z *
        (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (2 * (m : ℝ)))) ≤
        trimMeanConst * σ_Z * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ) / (t : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsqrt _) hconst_nn
    exact hthresh.trans_lt hω
  exact (measureReal_mono hsub).trans hcore

end MainTheorems

end Papers.arxiv_2409_03237
