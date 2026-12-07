module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10458.DempsterHillRisk

import PaperLib.Probability.EmpiricalProcess.Generalization
import Papers.arxiv_2405_10458.ConvexEndpoint

/-!
# Pointwise and Uniform Consistency of the MFGF Upper Risk

Formalization of the pointwise nonasymptotic concentration bound
(Theorem 3.1, `manuscript_mfgf_risk.tex:222-228`), uniform convergence property
(Definition 2, `manuscript_mfgf_risk.tex:275-281`), and uniform consistency of the MFGF upper risk
(Theorem 3.2, `manuscript_mfgf_risk.tex:284-289`) in Section 3.1 of `manuscript_mfgf_risk.tex`.

## Main declarations

- `measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le`: pointwise nonasymptotic concentration bound
  (Theorem 3.1, `manuscript_mfgf_risk.tex:222-228`), proving
  `P{|\risk_\mu(\vartheta) - \risk(\vartheta)| > \varepsilon} ≤`
  `2 exp(-2 n \varepsilon^2 / (9 L(\vartheta)^2))` for all `n ≥ 3 M / \varepsilon - 1`.
- `HasUniformConvergenceProperty`, `hasUniformConvergenceProperty_def`,
  `hasUniformConvergenceProperty_iff`: uniform convergence property
  (Definition 2, `manuscript_mfgf_risk.tex:275-281`).
- `measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt`: uniform consistency of the MFGF upper
  risk (Theorem 3.2, `manuscript_mfgf_risk.tex:284-289`) for all
  `n ≥ max (g (\varepsilon / 3) \alpha) (3 M / \varepsilon - 1)`.

## Source correspondence

- `manuscript_mfgf_risk.tex` (arXiv:2405.10458v1):
  - Theorem 3.1 (`L222-228`): `measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le`
    and `measureReal_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_le`.
  - Definition 2 (`L275-281`): `HasUniformConvergenceProperty`.
  - Theorem 3.2 (`L284-289`): `measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt`
    and `measureReal_iSup_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_lt`.
  See `README.md#formalization-notes` for discussion of the `g(ε / 3, α)` sample-size threshold.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset

section NonasymptoticConcentration

private lemma convexOn_bddBelow_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) :
    BddBelow (f '' Icc a b) := by
  refine ⟨2 * f ((a + b) / 2) - max (f a) (f b), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' : a + b - y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (a + b - y) = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have hconv := hf.2 hy hy' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  have hle_max : f (a + b - y) ≤ max (f a) (f b) :=
    hf.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hy'
  linarith

private lemma lossOscillation_nonneg {a b : ℝ} (hab : a ≤ b) {Θ : Type*}
    {ℓ : Θ → ℝ → ℝ} (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ)) (ϑ : Θ) :
    0 ≤ lossOscillation a b ℓ ϑ := by
  rw [lossOscillation_def]
  obtain ⟨z, hz⟩ := Set.nonempty_Icc.mpr hab
  have hbdd_hi := convexOn_bddAbove_Icc (hℓ_conv ϑ) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hbdd_lo := convexOn_bddBelow_Icc hab (hℓ_conv ϑ)
  have h1 : sInf (ℓ ϑ '' Icc a b) ≤ ℓ ϑ z := csInf_le hbdd_lo ⟨z, hz, rfl⟩
  have h2 : ℓ ϑ z ≤ sSup (ℓ ϑ '' Icc a b) := le_csSup hbdd_hi ⟨z, hz, rfl⟩
  linarith

private lemma mem_Icc_sInf_sSup_of_convexOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) {z : ℝ} (hz : z ∈ Icc a b) :
    f z ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) := by
  have hbdd_hi := convexOn_bddAbove_Icc hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hbdd_lo := convexOn_bddBelow_Icc hab hf
  exact ⟨csInf_le hbdd_lo ⟨z, hz, rfl⟩, le_csSup hbdd_hi ⟨z, hz, rfl⟩⟩

/-- **Pointwise consistency of the MFGF upper risk** (Theorem 3.1,
`manuscript_mfgf_risk.tex:222-228`).
Assume `\ell(\vartheta, \cdot) : [a, b] \to \mathbb{R}_{\ge 0}` is convex for every
`\vartheta \in \Theta`. Then for every `\epsilon > 0` and all `n \ge 3M / \epsilon - 1` (`0 < n`),
`P\{|\risk_\mu(\vartheta) - \risk(\vartheta)| > \epsilon\} \le`
`2 \exp(-2 n \epsilon^2 / (9 L^2(\vartheta)))`. -/
theorem measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le {n : ℕ} (hn : 0 < n) {Θ : Type*}
    [Nonempty Θ] {a b : ℝ} (hab : a ≤ b) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : ∀ᵐ z ∂P, z ∈ Icc a b) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_meas : ∀ ϑ : Θ, Measurable (ℓ ϑ))
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    (ϑ : Θ) {ε : ℝ} (hε : 0 < ε)
    (hn_ge : 3 * boundarySupConst a b ℓ / ε - 1 ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ≤
      2 * Real.exp (-2 / 9 * (n : ℝ) * ε ^ 2 / lossOscillation a b ℓ ϑ ^ 2) := by
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  let lo : ℝ := sInf (ℓ ϑ '' Icc a b)
  let hi : ℝ := sSup (ℓ ϑ '' Icc a b)
  have hM_bound : 2 * boundarySupConst a b ℓ / ((n : ℝ) + 1) ≤ 2 * ε / 3 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hM_nonneg := boundarySupConst_nonneg hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b
    have h1 : 3 * boundarySupConst a b ℓ / ε ≤ (n : ℝ) + 1 := by linarith
    have h2 : 3 * boundarySupConst a b ℓ ≤ ((n : ℝ) + 1) * ε :=
      (div_le_iff₀ hε).mp h1
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hP_ae_all : ∀ᵐ y ∂Pn, ∀ i : Fin n, y i ∈ Icc a b := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hP_supp)
  have hP_ℓ_bdd : ∀ᵐ z ∂P, ℓ ϑ z ∈ Icc lo hi :=
    hP_supp.mono fun z hz ↦ mem_Icc_sInf_sSup_of_convexOn hab (hℓ_conv ϑ) hz
  have hsub :
      {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ⊆
        {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
          {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} := by
    intro y hy
    by_cases hy_mem : ∀ i : Fin n, y i ∈ Icc a b
    · left
      have hdet := abs_dhUpperRisk_sub_trueRisk_le hn hab P hℓ_conv hℓ_nonneg
        hℓ_bdd_a hℓ_bdd_b hy_mem ϑ
      have hgt : ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ| := hy
      change ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|
      linarith
    · exact Or.inr hy_mem
  have hnull_compl : Pn.real {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} = 0 := by
    have h0 : Pn {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} = 0 :=
      ae_iff.mp hP_ae_all
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hmono : Pn.real {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ≤
      Pn.real {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} := by
    calc Pn.real {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|}
        ≤ Pn.real ({y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
            {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b}) := measureReal_mono hsub
      _ ≤ Pn.real {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} +
            Pn.real {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} :=
          measureReal_union_le _ _
      _ = Pn.real {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} := by
          rw [hnull_compl, add_zero]
  have hL_nonneg := lossOscillation_nonneg hab hℓ_conv ϑ
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
  · have hlo_eq_hi : lo = hi := by
      have : hi - lo = 0 := by simpa [lossOscillation_def, lo, hi] using hL0.symm
      linarith
    have hint_eq : trueRisk P ℓ ϑ = lo := by
      have hconst : ℓ ϑ =ᵐ[P] fun _ ↦ lo := hP_ℓ_bdd.mono fun z hz ↦ by
        have hle : ℓ ϑ z ≤ lo := hlo_eq_hi ▸ hz.2
        exact le_antisymm hle hz.1
      rw [trueRisk_def, integral_congr_ae hconst, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hzero_ae :
        ∀ᵐ y ∂Pn, ¬ (ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|) := by
      refine hP_ae_all.mono fun y hy ↦ ?_
      have hval : ∀ i : Fin n, ℓ ϑ (y i) = lo := fun i ↦ by
        have hmem := mem_Icc_sInf_sSup_of_convexOn hab (hℓ_conv ϑ) (hy i)
        change ℓ ϑ (y i) ∈ Icc lo hi at hmem
        have hle : ℓ ϑ (y i) ≤ lo := hlo_eq_hi ▸ hmem.2
        exact le_antisymm hle hmem.1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [not_le, empiricalRisk_def, hval, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, hint_eq]
      rw [inv_mul_cancel_left₀ hn_ne, sub_self, abs_zero]
      positivity
    have hprob0 : Pn.real {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} = 0 := by
      have h0 : Pn {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} = 0 := by
        convert ae_iff.mp hzero_ae using 2
        ext y
        simp
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    exact hmono.trans (by rw [hprob0]; positivity)
  · have hlo_lt_hi : lo < hi := by
      have : 0 < hi - lo := by simpa [lossOscillation_def, lo, hi] using hL_pos
      linarith
    have hhoef := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
      hn (hℓ_meas ϑ) hlo_lt_hi hP_ℓ_bdd (by positivity : 0 ≤ ε / 3)
    have hset_eq :
        {y : Fin n → ℝ | ε / 3 ≤ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} =
          {y : Fin n → ℝ | ε / 3 ≤ |empiricalExpectation y (ℓ ϑ) - ∫ z, ℓ ϑ z ∂P|} := by
      ext y
      simp only [Set.mem_ofPred_eq, empiricalRisk_eq_empiricalExpectation, trueRisk_def]
    refine hmono.trans ((hset_eq ▸ hhoef).trans_eq ?_)
    congr 2
    rw [lossOscillation_def]
    ring

end NonasymptoticConcentration

section UniformConsistency

/-- **Uniform convergence property (Definition 2, `manuscript_mfgf_risk.tex:275-281`).** A
data-generating distribution `P` and loss function `\ell : \Theta \times \mathcal{Y} \to \mathbb{R}`
satisfy the uniform convergence property if there exists a witness function
`g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}` such that for every `n \ge 1`, `\epsilon > 0`, and
`\alpha > 0`, `n \ge g(\epsilon, \alpha)` implies
`P\{\sup_{\vartheta} |\risk_n(\vartheta) - \risk(\vartheta)| > \epsilon\} < \alpha`. -/
@[expose] def HasUniformConvergenceProperty {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) (ℓ : Θ → 𝒴 → ℝ) : Prop :=
  ∃ g : ℝ → ℝ → ℝ, ∀ (n : ℕ) (ε α : ℝ), 0 < n → 0 < ε → 0 < α → g ε α ≤ (n : ℝ) →
    (Measure.pi fun _ : Fin n ↦ P).real
      {y : Fin n → 𝒴 | ε < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α

/-- Definitional unfolding of `HasUniformConvergenceProperty`. -/
lemma hasUniformConvergenceProperty_def {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) (ℓ : Θ → 𝒴 → ℝ) :
    HasUniformConvergenceProperty P ℓ =
      (∃ g : ℝ → ℝ → ℝ, ∀ (n : ℕ) (ε α : ℝ), 0 < n → 0 < ε → 0 < α → g ε α ≤ (n : ℝ) →
        (Measure.pi fun _ : Fin n ↦ P).real
          {y : Fin n → 𝒴 | ε < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α) := rfl

/-- Characterization of `HasUniformConvergenceProperty`. -/
@[simp, grind =]
lemma hasUniformConvergenceProperty_iff {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) (ℓ : Θ → 𝒴 → ℝ) :
    HasUniformConvergenceProperty P ℓ ↔
      ∃ g : ℝ → ℝ → ℝ, ∀ (n : ℕ) (ε α : ℝ), 0 < n → 0 < ε → 0 < α → g ε α ≤ (n : ℝ) →
        (Measure.pi fun _ : Fin n ↦ P).real
          {y : Fin n → 𝒴 | ε < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α := Iff.rfl

private lemma bddAbove_abs_empiricalRisk_sub_trueRisk {n : ℕ} {Θ : Type*} [Nonempty Θ]
    {a b : ℝ} (hab : a ≤ b) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : ∀ᵐ z ∂P, z ∈ Icc a b) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_meas : ∀ ϑ : Θ, Measurable (ℓ ϑ))
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) :
    BddAbove (Set.range fun ϑ : Θ ↦ |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|) := by
  let M : ℝ := boundarySupConst a b ℓ
  have hM_nonneg := boundarySupConst_nonneg hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b
  refine ⟨M, ?_⟩
  rintro _ ⟨ϑ, rfl⟩
  have hle_M : ∀ z ∈ Icc a b, ℓ ϑ z ≤ M := fun z hz ↦ by
    have h1 := (hℓ_conv ϑ).le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hz
    have h2 : max (ℓ ϑ a) (ℓ ϑ b) ≤ ℓ ϑ a + ℓ ϑ b :=
      max_le (le_add_of_nonneg_right (hℓ_nonneg ϑ b (right_mem_Icc.mpr hab)))
        (le_add_of_nonneg_left (hℓ_nonneg ϑ a (left_mem_Icc.mpr hab)))
    have ha : ℓ ϑ a ≤ ⨆ θ : Θ, ℓ θ a := le_ciSup hℓ_bdd_a ϑ
    have hb : ℓ ϑ b ≤ ⨆ θ : Θ, ℓ θ b := le_ciSup hℓ_bdd_b ϑ
    dsimp [M]; rw [boundarySupConst_def]; linarith
  have hemp_nonneg : 0 ≤ empiricalRisk ℓ y ϑ := by
    rw [empiricalRisk_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hℓ_nonneg ϑ (y i) (hy i))
  have hemp_le : empiricalRisk ℓ y ϑ ≤ M := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [empiricalRisk_def]
      simp only [CharP.cast_eq_zero, inv_zero, univ_eq_empty, sum_empty, mul_zero]
      exact hM_nonneg
    · have hsum : ∑ i : Fin n, ℓ ϑ (y i) ≤ (n : ℝ) * M := by
        calc ∑ i : Fin n, ℓ ϑ (y i) ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ hle_M _ (hy i)
          _ = (n : ℝ) * M := by simp
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [empiricalRisk_def]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (y i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = M := inv_mul_cancel_left₀ hn_pos.ne' _
  have hint_nonneg : 0 ≤ trueRisk P ℓ ϑ :=
    integral_nonneg_of_ae (hP_supp.mono fun z hz ↦ hℓ_nonneg ϑ z hz)
  have hint_int : Integrable (ℓ ϑ) P :=
    Integrable.of_mem_Icc 0 M (hℓ_meas ϑ).aemeasurable
      (hP_supp.mono fun z hz ↦ ⟨hℓ_nonneg ϑ z hz, hle_M z hz⟩)
  have hint_le : trueRisk P ℓ ϑ ≤ M := by
    calc ∫ z, ℓ ϑ z ∂P ≤ ∫ _ : ℝ, M ∂P :=
          integral_mono_ae hint_int (integrable_const M) (hP_supp.mono fun z hz ↦ hle_M z hz)
      _ = M := by simp
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform consistency of the MFGF upper risk** (Theorem 3.2,
`manuscript_mfgf_risk.tex:284-289`).
Assume `\ell(\vartheta, \cdot) : [a, b] \to \mathbb{R}_{\ge 0}` is convex for every
`\vartheta \in \Theta`, and `g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}` is a uniform
convergence witness function
(`g \varepsilon' \alpha \le n` implies
`P\{\sup_\vartheta |\risk_n(\vartheta) - \risk(\vartheta)| > \varepsilon'\} < \alpha`).
Then for every `\epsilon > 0`, `\alpha > 0`, and all
`n \ge \max \{g(\epsilon / 3, \alpha), 3M / \epsilon - 1}` (`0 < n`),
`P\{\sup_{\vartheta \in \Theta} |\risk_\mu(\vartheta) - \risk(\vartheta)| > \epsilon\} < \alpha`. -/
theorem measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt {n : ℕ} (hn : 0 < n) {Θ : Type*}
    [Nonempty Θ] {a b : ℝ} (hab : a ≤ b) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : ∀ᵐ z ∂P, z ∈ Icc a b) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_meas : ∀ ϑ : Θ, Measurable (ℓ ϑ))
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {g : ℝ → ℝ → ℝ}
    (hg : ∀ (m : ℕ) (ε' α : ℝ), 0 < m → 0 < ε' → 0 < α → g ε' α ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin m ↦ P).real
        {y : Fin m → ℝ | ε' < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hn_ge : max (g (ε / 3) α) (3 * boundarySupConst a b ℓ / ε - 1) ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} < α := by
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hg_le : g (ε / 3) α ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge
  have hM_le : 3 * boundarySupConst a b ℓ / ε - 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn_ge
  have hM_bound : 2 * boundarySupConst a b ℓ / ((n : ℝ) + 1) ≤ 2 * ε / 3 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hM_nonneg := boundarySupConst_nonneg hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b
    have h1 : 3 * boundarySupConst a b ℓ / ε ≤ (n : ℝ) + 1 := by linarith
    have h2 : 3 * boundarySupConst a b ℓ ≤ ((n : ℝ) + 1) * ε := (div_le_iff₀ hε).mp h1
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hP_ae_all : ∀ᵐ y ∂Pn, ∀ i : Fin n, y i ∈ Icc a b := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hP_supp)
  have hsub :
      {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ⊆
        {y : Fin n → ℝ | ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
          {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} := by
    intro y hy
    by_cases hy_mem : ∀ i : Fin n, y i ∈ Icc a b
    · left
      have hbdd := bddAbove_abs_empiricalRisk_sub_trueRisk hab hP_supp hℓ_conv hℓ_nonneg
        hℓ_meas hℓ_bdd_a hℓ_bdd_b hy_mem
      have hsup_le :
          (⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|) ≤
            2 * boundarySupConst a b ℓ / ((n : ℝ) + 1) +
              (⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|) := by
        refine ciSup_le fun ϑ ↦ ?_
        have hdet := abs_dhUpperRisk_sub_trueRisk_le hn hab P hℓ_conv hℓ_nonneg
          hℓ_bdd_a hℓ_bdd_b hy_mem ϑ
        have hci : |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| ≤
            ⨆ θ : Θ, |empiricalRisk ℓ y θ - trueRisk P ℓ θ| := le_ciSup hbdd ϑ
        linarith
      have hgt : ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ| := hy
      change ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|
      linarith
    · exact Or.inr hy_mem
  have hnull_compl : Pn.real {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} = 0 := by
    have h0 : Pn {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} = 0 := ae_iff.mp hP_ae_all
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hmono :
      Pn.real {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ≤
        Pn.real {y : Fin n → ℝ | ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} := by
    calc Pn.real {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|}
        ≤ Pn.real ({y : Fin n → ℝ | ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
            {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b}) := measureReal_mono hsub
      _ ≤ Pn.real {y : Fin n → ℝ | ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} +
            Pn.real {y : Fin n → ℝ | ¬ ∀ i : Fin n, y i ∈ Icc a b} := measureReal_union_le _ _
      _ = Pn.real {y : Fin n → ℝ | ε / 3 < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} := by
          rw [hnull_compl, add_zero]
  exact hmono.trans_lt (hg n (ε / 3) α hn (by positivity) hα hg_le)

end UniformConsistency

section CredalUpperRiskWrappers

/-- **Pointwise consistency of `mfgfCredalUpperRisk` (Theorem 3.1).**
Under `a < b` and an atomless law `[NullSingletonClass P]` supported on `[a, b]`, i.i.d. samples
are almost surely pairwise distinct in `(a, b)`, so `mfgfCredalUpperRisk` under
`dhNonconformityIcc n` satisfies the same nonasymptotic Hoeffding-type concentration bound as
`dhUpperRisk`. -/
theorem measureReal_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_le {n : ℕ} (hn : 0 < n) {Θ : Type*}
    [Nonempty Θ] {a b : ℝ} (hab : a < b) {P : Measure ℝ} [IsProbabilityMeasure P]
    [NullSingletonClass P] (hP_supp : ∀ᵐ z ∂P, z ∈ Icc a b) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_meas : ∀ ϑ : Θ, Measurable (ℓ ϑ))
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    (ϑ : Θ) {ε : ℝ} (hε : 0 < ε)
    (hn_ge : 3 * boundarySupConst a b ℓ / ε - 1 ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
          ε < |mfgfCredalUpperRisk (dhNonconformityIcc n)
            (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} ≤
      2 * Real.exp (-2 / 9 * (n : ℝ) * ε ^ 2 / lossOscillation a b ℓ ϑ ^ 2) := by
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hP_int : ∀ᵐ z ∂P, z ∈ Ioo a b := by
    have hna : ∀ᵐ z ∂P, z ≠ a := ae_iff.mpr (by simp)
    have hnb : ∀ᵐ z ∂P, z ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hP_supp, hna, hnb] with z hz hza hzb
    exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hza), lt_of_le_of_ne hz.2 hzb⟩
  have hP_ae_int : ∀ᵐ y ∂Pn, ∀ i : Fin n, y i ∈ Ioo a b := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hP_int)
  have hP_ae_inj : ∀ᵐ y ∂Pn, Function.Injective y := ae_injective_pi P
  have hsub :
      {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
        ε < |mfgfCredalUpperRisk (dhNonconformityIcc n)
          (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} ⊆
        {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
          {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} := by
    intro y hy
    by_cases hgood : Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b
    · left
      obtain ⟨hy_mem, hlt⟩ := hy
      have hy_inj : Function.Injective (fun i ↦ (⟨y i, hy_mem i⟩ : Icc a b)) :=
        fun i j h ↦ hgood.1 (congrArg Subtype.val h)
      have heq := mfgfCredalUpperRisk_dhNonconformityIcc_eq_dhUpperRisk hab hy_inj hgood.2 ϑ
        (hℓ_conv ϑ) (hℓ_nonneg ϑ) (hℓ_meas ϑ)
      simpa [heq] using hlt
    · exact Or.inr hgood
  have hnull :
      Pn.real {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} = 0 := by
    have h0 : Pn {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} = 0 :=
      ae_iff.mp (hP_ae_inj.and hP_ae_int)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hmono :
      Pn.real {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
        ε < |mfgfCredalUpperRisk (dhNonconformityIcc n)
          (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} ≤
        Pn.real {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} := by
    calc Pn.real _
        ≤ Pn.real ({y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
            {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)}) :=
          measureReal_mono hsub
      _ ≤ Pn.real {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} +
            Pn.real {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} :=
          measureReal_union_le _ _
      _ = Pn.real {y : Fin n → ℝ | ε < |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} := by
          rw [hnull, add_zero]
  exact hmono.trans (measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le hn hab.le hP_supp
    hℓ_conv hℓ_nonneg hℓ_meas hℓ_bdd_a hℓ_bdd_b ϑ hε hn_ge)

/-- **Uniform consistency of `mfgfCredalUpperRisk` (Theorem 3.2).**
Under `a < b` and an atomless law `[NullSingletonClass P]` supported on `[a, b]`,
`mfgfCredalUpperRisk`
under `dhNonconformityIcc n` satisfies the same uniform consistency bound as `dhUpperRisk` for all
`n ≥ max {g(ε / 3, α), 3M / ε - 1}`. -/
theorem measureReal_iSup_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_lt {n : ℕ} (hn : 0 < n)
    {Θ : Type*} [Nonempty Θ] {a b : ℝ} (hab : a < b) {P : Measure ℝ} [IsProbabilityMeasure P]
    [NullSingletonClass P] (hP_supp : ∀ᵐ z ∂P, z ∈ Icc a b) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_meas : ∀ ϑ : Θ, Measurable (ℓ ϑ))
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {g : ℝ → ℝ → ℝ}
    (hg : ∀ (m : ℕ) (ε' α : ℝ), 0 < m → 0 < ε' → 0 < α → g ε' α ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin m ↦ P).real
        {y : Fin m → ℝ | ε' < ⨆ ϑ : Θ, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hn_ge : max (g (ε / 3) α) (3 * boundarySupConst a b ℓ / ε - 1) ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
          ε < ⨆ ϑ : Θ, |mfgfCredalUpperRisk (dhNonconformityIcc n)
            (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} <
      α := by
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hP_int : ∀ᵐ z ∂P, z ∈ Ioo a b := by
    have hna : ∀ᵐ z ∂P, z ≠ a := ae_iff.mpr (by simp)
    have hnb : ∀ᵐ z ∂P, z ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hP_supp, hna, hnb] with z hz hza hzb
    exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hza), lt_of_le_of_ne hz.2 hzb⟩
  have hP_ae_int : ∀ᵐ y ∂Pn, ∀ i : Fin n, y i ∈ Ioo a b := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hP_int)
  have hP_ae_inj : ∀ᵐ y ∂Pn, Function.Injective y := ae_injective_pi P
  have hsub :
      {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
        ε < ⨆ ϑ : Θ, |mfgfCredalUpperRisk (dhNonconformityIcc n)
          (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} ⊆
        {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
          {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} := by
    intro y hy
    by_cases hgood : Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b
    · left
      obtain ⟨hy_mem, hlt⟩ := hy
      have hy_inj : Function.Injective (fun i ↦ (⟨y i, hy_mem i⟩ : Icc a b)) :=
        fun i j h ↦ hgood.1 (congrArg Subtype.val h)
      have heq : ∀ ϑ : Θ,
          mfgfCredalUpperRisk (dhNonconformityIcc n) (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ))
            (fun i ↦ ⟨y i, hy_mem i⟩) ϑ = dhUpperRisk a b ℓ y ϑ := fun ϑ ↦
        mfgfCredalUpperRisk_dhNonconformityIcc_eq_dhUpperRisk hab hy_inj hgood.2 ϑ
          (hℓ_conv ϑ) (hℓ_nonneg ϑ) (hℓ_meas ϑ)
      simpa [heq] using hlt
    · exact Or.inr hgood
  have hnull :
      Pn.real {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} = 0 := by
    have h0 : Pn {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} = 0 :=
      ae_iff.mp (hP_ae_inj.and hP_ae_int)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hmono :
      Pn.real {y : Fin n → ℝ | ∃ hy : ∀ i, y i ∈ Icc a b,
        ε < ⨆ ϑ : Θ, |mfgfCredalUpperRisk (dhNonconformityIcc n)
          (fun θ (z : Icc a b) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ - trueRisk P ℓ ϑ|} ≤
        Pn.real {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} := by
    calc Pn.real _
        ≤ Pn.real ({y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} ∪
            {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)}) :=
          measureReal_mono hsub
      _ ≤ Pn.real {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} +
            Pn.real {y : Fin n → ℝ | ¬ (Function.Injective y ∧ ∀ i : Fin n, y i ∈ Ioo a b)} :=
          measureReal_union_le _ _
      _ = Pn.real {y : Fin n → ℝ | ε < ⨆ ϑ : Θ, |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|} := by
          rw [hnull, add_zero]
  exact hmono.trans_lt (measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt hn hab.le hP_supp
    hℓ_conv hℓ_nonneg hℓ_meas hℓ_bdd_a hℓ_bdd_b hg hε hα hn_ge)

end CredalUpperRiskWrappers

end Papers.arxiv_2405_10458
