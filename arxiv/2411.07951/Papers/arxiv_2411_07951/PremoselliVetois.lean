module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.SlabMinkowski

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Premoselli–Vétois `Ω₁` Integral Estimate and Pairwise Bubble Interactions

Unconditional proof of Lemma A.1 (`lemma_PremoselliVetois`), its fixed-`k` specialization
(`lemma_PremoselliVetois_fixed_k`), and the off-diagonal pairwise bubble bound
(`integral_Utj_pair_le`) for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive
critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.integrableOn_Omega1_PremoselliVetois`:
  integrability of the Premoselli–Vétois integrand on `Ω₁`.
* `lemma_PremoselliVetois`:
  uniform Premoselli–Vétois `Ω₁` integral estimate (Lemma A.1, L812–840).
* `lemma_PremoselliVetois_fixed_k`:
  fixed-`k` specialization `O(δ_β^{(ν+γ)/2} + f₂(δ_β, k, ν, γ))`.
* `integral_Utj_pair_le`:
  pairwise off-diagonal bubble interaction bound `∫ U_{t,j}^p U_{t,i}^{6-p} ≤ C f₂(δ_β, k, p, 0)`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Lemma `\ref{L.PremoselliVetois}` (L812–840): `lemma_PremoselliVetois`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Premoselli–Vétois `Ω₁` Integral Estimate (Lemma A.1) -/

private lemma pv_lintegral_bound {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∫⁻ x in Omega1 k t β, ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ +
          ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨Ch, hCh, hhalf⟩ := pv_case_half_to_one hν hγ hνγ hb
  obtain ⟨Co, hCo, hout⟩ := pv_outer_bound hν hγ hνγ hb
  obtain ⟨Cb, hCb, hball⟩ := pv_ball_bound hν hγ hνγ ha hab
  obtain ⟨Cs, hCs, hslab⟩ := pv_slab_bound hν hγ hνγ ha hab
  refine ⟨max Ch (Co + Cs + Cb), lt_max_of_lt_left hCh, fun k _ hk β hβ t ht ↦ ?_⟩
  have hk_log : 0 ≤ (k : ℝ) * Real.log k :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
  have h2_nn : 0 ≤ ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ :=
    mul_nonneg (Real.rpow_nonneg hk_log _) (f2_pos hk hβ ν γ).le
  have h1_nn : 0 ≤ deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ :=
    mul_nonneg (Real.rpow_nonneg (deltaBeta_pos hβ).le _) (f1_pos hk ν γ).le
  by_cases h1 : 1 ≤ t * deltaBeta β
  · rw [Omega1_eq_empty_of_one_le hk h1, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  · push Not at h1
    by_cases hhalf_le : 1 / 2 ≤ t * deltaBeta β
    · refine (hhalf k hk hβ ht.2 hhalf_le h1).trans (ENNReal.ofReal_le_ofReal ?_)
      calc Ch * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)
          ≤ max Ch (Co + Cs + Cb) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) := by
            gcongr; exact le_max_left _ _
        _ ≤ max Ch (Co + Cs + Cb) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ +
              ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ) := by
            gcongr; exact le_add_of_nonneg_right h2_nn
    · push Not at hhalf_le
      have ht0 : 0 < t := ha.trans_le ht.1
      have hcov : Omega1 k t β ⊆
          (Omega1 k t β \ ball 0 2) ∪
          ((Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹) ∪
           (Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹))) := fun x hx ↦ by
        by_cases hx2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2
        · by_cases hxb : x ∈ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
          · exact Or.inr (Or.inr ⟨hx, hxb⟩)
          · exact Or.inr (Or.inl ⟨⟨hx, hx2⟩, hxb⟩)
        · exact Or.inl ⟨hx, hx2⟩
      let Fpv : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
        fun x ↦ ENNReal.ofReal (pvIntegrand k t β ν γ x)
      have hOut' : ∫⁻ x in Omega1 k t β \ ball 0 2, Fpv x ≤
          ENNReal.ofReal (Co * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) :=
        hout k hk hβ ht.2 ht0 hhalf_le
      have hSlab' : ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹), Fpv x ≤
          ENNReal.ofReal (Cs * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) :=
        hslab k hk hβ ht hhalf_le
      have hBall' : ∫⁻ x in Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹), Fpv x ≤
          ENNReal.ofReal (Cb * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) :=
        hball k hk hβ ht hhalf_le
      have hSubU : ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹) ∪
            Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹), Fpv x ≤
          ENNReal.ofReal (Cs * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) +
            ENNReal.ofReal (Cb * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) :=
        (lintegral_union_le Fpv _ _).trans (add_le_add hSlab' hBall')
      calc ∫⁻ x in Omega1 k t β, Fpv x
          ≤ ∫⁻ x in (Omega1 k t β \ ball 0 2) ∪
                ((Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹) ∪
                 (Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹))), Fpv x :=
              lintegral_mono_set hcov
        _ ≤ (∫⁻ x in Omega1 k t β \ ball 0 2, Fpv x) +
              ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹) ∪
                Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹), Fpv x :=
            lintegral_union_le Fpv _ _
        _ ≤ ENNReal.ofReal (Co * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) +
              (ENNReal.ofReal (Cs * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) +
                ENNReal.ofReal (Cb * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ))) :=
            add_le_add hOut' hSubU
        _ = ENNReal.ofReal ((Co + Cs) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) +
              Cb * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hCs.le h1_nn) (mul_nonneg hCb.le h2_nn),
              ← ENNReal.ofReal_add (mul_nonneg hCo.le h1_nn) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (max Ch (Co + Cs + Cb) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ +
              ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hM : Co + Cs ≤ max Ch (Co + Cs + Cb) :=
              (le_add_of_nonneg_right hCb.le).trans (le_max_right _ _)
            have hM2 : Cb ≤ max Ch (Co + Cs + Cb) :=
              (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
            nlinarith

/-- Integrability of the Premoselli–Vétois integrand on `Omega1 k t β`. -/
theorem integrableOn_Omega1_PremoselliVetois {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    IntegrableOn
      (fun x ↦ U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ)
      (Omega1 k t β) volume := by
  obtain ⟨C, _, hbd⟩ := pv_lintegral_bound hν hγ hνγ (a := t / 2) (b := 2 * t)
    (by positivity) (by linarith)
  have ht_mem : t ∈ Set.Icc (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hlt := (hbd k hk hβ ht_mem).trans_lt ENNReal.ofReal_lt_top
  have hm_int : Measurable (fun x ↦ U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
      (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ) := by
    simpa only [← pvIntegrand_def] using measurable_pvIntegrand k t β ν γ
  have hnn_int : ∀ x, 0 ≤ U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
      (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ := fun x ↦ by
    simpa only [← pvIntegrand_def] using pvIntegrand_nonneg ht.le hβ ν γ x
  refine ⟨hm_int.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_int)]
  simpa only [← pvIntegrand_def] using hlt

/-- Uniform Premoselli–Vétois `Ω₁` integral estimate (Lemma A.1, `arXiv:2411.07951` L812–840)
proved unconditionally under standard Lean axioms. -/
theorem lemma_PremoselliVetois {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∫ x in Omega1 k t β,
          U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ ≤
        C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ +
          ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ) := by
  obtain ⟨C, hC, hbd⟩ := pv_lintegral_bound hν hγ hνγ ha hab
  refine ⟨C, hC, fun k _ hk β hβ t ht ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hlt : ∫⁻ x in Omega1 k t β, ENNReal.ofReal (pvIntegrand k t β ν γ x) < ∞ :=
    (hbd k hk hβ ht).trans_lt ENNReal.ofReal_lt_top
  have hfi : IntegrableOn (pvIntegrand k t β ν γ) (Omega1 k t β) volume :=
    ⟨(measurable_pvIntegrand k t β ν γ).aestronglyMeasurable.restrict,
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun x ↦ pvIntegrand_nonneg ht0.le hβ ν γ x)).mpr hlt⟩
  simp_rw [← pvIntegrand_def]
  rw [← ENNReal.ofReal_le_ofReal_iff (by
    have hk_log : 0 ≤ (k : ℝ) * Real.log k :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
    have := (f1_pos hk ν γ).le; have := (f2_pos hk hβ ν γ).le
    have := (deltaBeta_pos hβ).le; positivity),
    ofReal_integral_eq_lintegral_ofReal hfi
      (ae_of_all _ fun x ↦ pvIntegrand_nonneg ht0.le hβ ν γ x)]
  exact hbd k hk hβ ht

/-- Fixed-`k` Premoselli–Vétois estimate `O(δ_β^{(ν+γ)/2} + f₂(δ_β, k, ν, γ))` on `t ∈ [a, b]`. -/
theorem lemma_PremoselliVetois_fixed_k (k : ℕ) (hk : 2 ≤ k)
    {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∫ x in Omega1 k t β,
          U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ ≤
        C * (deltaBeta β ^ ((ν + γ) / 2) + f2 (deltaBeta β) k ν γ) := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨C, hC, hbd⟩ := lemma_PremoselliVetois hν hγ hνγ ha hab
  have hk_log : 0 ≤ (k : ℝ) * Real.log k :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
  let M : ℝ := max (f1 k ν γ) (((k : ℝ) * Real.log k) ^ γ)
  have hM : 0 < M := lt_max_of_lt_left (f1_pos hk ν γ)
  refine ⟨C * M, mul_pos hC hM, fun {β} hβ {t} ht ↦ ?_⟩
  refine (hbd k hk hβ ht).trans ?_
  have h1 : deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ ≤ M * deltaBeta β ^ ((ν + γ) / 2) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
  have h2 : ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ ≤
      M * f2 (deltaBeta β) k ν γ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (f2_pos hk hβ ν γ).le
  calc C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ +
        ((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)
      ≤ C * (M * deltaBeta β ^ ((ν + γ) / 2) + M * f2 (deltaBeta β) k ν γ) := by gcongr
    _ = C * M * (deltaBeta β ^ ((ν + γ) / 2) + f2 (deltaBeta β) k ν γ) := by ring

/-! ### 2. Off-Diagonal Pairwise Bubble Interactions -/

private lemma delta_rpow_six_le_f2 {p : ℝ} (_hp0 : 0 ≤ p) (hp6 : p ≤ 6) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_f2 > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)),
      δ ^ (3 : ℝ) ≤ C_f2 * f2 δ k p 0 ∧
      δ ^ (p / 2) * f2 δ k (6 - p) 0 ≤ C_f2 * f2 δ k p 0 ∧
      f2 δ k p 0 ≤ C_f2 * f2 δ k p 0 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have h3 : ∃ C1 > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)), δ ^ (3 : ℝ) ≤ C1 * f2 δ k p 0 := by
    by_cases hp3 : p < 3
    · refine ⟨(k : ℝ) ^ (3 - p), by positivity, fun δ hδ ↦ ?_⟩
      rw [f2_def, ite_eq_left_iff.mpr fun h ↦ absurd hp3 h, add_zero]
      have hδ_le : δ ^ (3 : ℝ) ≤ δ ^ (p / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hδ.1
          (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
      calc δ ^ (3 : ℝ) ≤ δ ^ (p / 2) := hδ_le
        _ = (k : ℝ) ^ (3 - p) * (δ ^ (p / 2) * (k : ℝ) ^ (p - 3)) := by
            rw [mul_left_comm, mul_comm ((k : ℝ) ^ (3 - p)), ← Real.rpow_add hk0,
              show (p - 3) + (3 - p) = 0 by ring, Real.rpow_zero, mul_one]
    · by_cases heq3 : p = 3
      · subst heq3
        refine ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
        rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by simp), add_zero]
        have hlog : 2 < |Real.log δ| := by
          have := Real.log_lt_log hδ.1 hδ.2; rw [Real.log_exp] at this
          rw [abs_of_neg (by linarith)]; linarith
        have hδ_le : δ ^ (3 : ℝ) ≤ δ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hδ.1
            (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by norm_num)
        calc δ ^ (3 : ℝ) ≤ δ ^ (3 / 2 : ℝ) := hδ_le
          _ ≤ 1 / 2 * (δ ^ (3 / 2 : ℝ) * |Real.log δ|) := by
              nlinarith [Real.rpow_nonneg hδ.1.le (3 / 2 : ℝ)]
      · have hgt3 : 3 < p := lt_of_le_of_ne (not_lt.mp hp3) (Ne.symm heq3)
        refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
        rw [f2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp3,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq3, zero_sub, one_mul]
        exact Real.rpow_le_rpow_of_exponent_ge hδ.1
          (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
  have hcomp : ∃ C2 > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)),
      δ ^ (p / 2) * f2 δ k (6 - p) 0 ≤ C2 * f2 δ k p 0 := by
    by_cases hp3 : p < 3
    · have hq3 : ¬ (6 - p < 3) ∧ (6 - p ≠ 3) := ⟨by linarith, by linarith⟩
      refine ⟨(k : ℝ) ^ (3 - p), by positivity, fun δ hδ ↦ ?_⟩
      rw [f2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq3.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq3.2,
        f2_def, ite_eq_left_iff.mpr fun h ↦ absurd hp3 h,
        add_zero, zero_sub]
      have hδ_pow : δ ^ (p / 2) * δ ^ (3 + -(6 - p) / 2) = δ ^ p := by
        rw [← Real.rpow_add hδ.1]; congr 1; ring
      have hδ_le : δ ^ p ≤ δ ^ (p / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hδ.1
          (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
      calc δ ^ (p / 2) * δ ^ (3 + -(6 - p) / 2) = δ ^ p := hδ_pow
        _ ≤ δ ^ (p / 2) := hδ_le
        _ = (k : ℝ) ^ (3 - p) * (δ ^ (p / 2) * (k : ℝ) ^ (p - 3)) := by
            rw [mul_left_comm, mul_comm ((k : ℝ) ^ (3 - p)), ← Real.rpow_add hk0,
              show (p - 3) + (3 - p) = 0 by ring, Real.rpow_zero, mul_one]
    · by_cases heq3 : p = 3
      · subst heq3
        refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
        have hf2_3 : f2 δ k 3 0 = δ ^ ((3 + (0 : ℝ)) / 2) * |Real.log δ| := by
          rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by simp)]
        rw [show (6 - (3 : ℝ)) = 3 by norm_num, hf2_3, add_zero, one_mul]
        have hδ_le : δ ^ (3 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one hδ.1.le (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num)))
            (by positivity)
        have hpos : 0 ≤ δ ^ (3 / 2 : ℝ) * |Real.log δ| :=
          mul_nonneg (Real.rpow_nonneg hδ.1.le _) (abs_nonneg _)
        calc δ ^ (3 / 2 : ℝ) * (δ ^ (3 / 2 : ℝ) * |Real.log δ|)
            ≤ 1 * (δ ^ (3 / 2 : ℝ) * |Real.log δ|) := mul_le_mul_of_nonneg_right hδ_le hpos
          _ = δ ^ (3 / 2 : ℝ) * |Real.log δ| := one_mul _
      · have hgt3 : 3 < p := lt_of_le_of_ne (not_lt.mp hp3) (Ne.symm heq3)
        have hq3 : 6 - p < 3 := by linarith
        refine ⟨(k : ℝ) ^ (3 - p), by positivity, fun δ hδ ↦ ?_⟩
        rw [f2_def, ite_eq_left_iff.mpr fun h ↦ absurd hq3 h,
          f2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp3,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq3,
          add_zero, zero_sub]
        have hδ_pow : δ ^ (p / 2) * δ ^ ((6 - p) / 2) = δ ^ (3 : ℝ) := by
          rw [← Real.rpow_add hδ.1]; congr 1; ring
        have hδ_le : δ ^ (3 : ℝ) ≤ δ ^ (3 + -p / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hδ.1
            (hδ.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
        calc δ ^ (p / 2) * (δ ^ ((6 - p) / 2) * (k : ℝ) ^ (6 - p - 3))
            = (k : ℝ) ^ (3 - p) * (δ ^ (p / 2) * δ ^ ((6 - p) / 2)) := by
              rw [show (6 - p - 3 : ℝ) = 3 - p by ring]; ring
          _ ≤ (k : ℝ) ^ (3 - p) * δ ^ (3 + -p / 2) := by rw [hδ_pow]; gcongr
  obtain ⟨C1, hC1, h1⟩ := h3
  obtain ⟨C2, hC2, h2⟩ := hcomp
  have hf2_pos : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)), 0 ≤ f2 δ k p 0 := fun δ hδ ↦ by
    have hlog : 0 ≤ |Real.log δ| := abs_nonneg _
    rw [f2_def]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hk0.le _)
    · exact mul_nonneg (Real.rpow_nonneg hδ.1.le _) hlog
    · exact Real.rpow_nonneg hδ.1.le _
  exact ⟨max 1 (max C1 C2), lt_max_of_lt_left zero_lt_one, fun δ hδ ↦
    ⟨(h1 δ hδ).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (hf2_pos δ hδ)),
      (h2 δ hδ).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (hf2_pos δ hδ)),
      le_mul_of_one_le_left (hf2_pos δ hδ) (le_max_left _ _)⟩⟩

/-- Pairwise off-diagonal bubble interaction bound `∫ U_{t,j}^p U_{t,i}^{6-p} ≤ C f₂(δ_β, k, p, 0)`
for fixed `k ≥ 2`, `0 ≤ p ≤ 6`, `j ≠ i`, and `t ∈ [a, b]`. -/
theorem integral_Utj_pair_le (k : ℕ) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp6 : p ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ j i : Fin k, j ≠ i →
      ∫ x : EuclideanSpace ℝ (Fin 3), Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) ≤
        C * f2 (deltaBeta β) k p 0 := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  have hk0 : (0 : ℝ) < k := by positivity
  obtain ⟨Cr1, hCr1, hrad1⟩ := pv_ball_radial_bound hp0 hp6 ha hab
  obtain ⟨Cr2, hCr2, hrad2⟩ := pv_ball_radial_bound (ν := 6 - p) (by linarith) (by linarith) ha hab
  have hsv : 0 < sphereVol 3 := sphereVol_pos (by omega)
  have hS3 : 0 < TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) :=
    Real.rpow_pos_of_pos (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)) _
  let r0 : ℝ := Real.sqrt 3 / k
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  let M0 : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b
  let C1 : ℝ := (3 : ℝ) ^ (p / 4) * (M0 / r0) ^ (6 - p) * sphereVol 3 * Cr1
  let C2 : ℝ := (3 : ℝ) ^ ((6 - p) / 4) * (M0 / r0) ^ p * sphereVol 3 * Cr2
  let C3 : ℝ := M0 ^ 6 * (2 * sphereVol 3 * (2 * k : ℝ) ^ 3 / 3)
  let C_hi : ℝ := 2 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) * (2 * b) ^ 3
  obtain ⟨Cf, hCf, hf_bd⟩ := delta_rpow_six_le_f2 hp0 hp6 k hk
  refine ⟨(C1 + C2 + C3 + C_hi) * Cf, by positivity, fun {β} hβ {t} ht j i hji ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ_pos := deltaBeta_pos hβ
  have hδ_mem : deltaBeta β ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) :=
    ⟨hδ_pos, deltaBeta_lt_exp_neg_two hβ⟩
  obtain ⟨hδ3_f2, hδp_f2, hf2_refl⟩ := hf_bd (deltaBeta β) hδ_mem
  have hf2p : 0 ≤ f2 (deltaBeta β) k p 0 := (f2_pos hk hβ p 0).le
  have h1Cf : 1 ≤ Cf := le_of_mul_le_mul_right (by simpa only [one_mul] using hf2_refl)
    (f2_pos hk hβ p 0)
  have htd_pos : 0 < t * deltaBeta β := mul_pos ht0 hδ_pos
  have hlin_pt : ∀ x : EuclideanSpace ℝ (Fin 3),
      Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) ≤
        Utj k t β j x ^ (6 : ℝ) + Utj k t β i x ^ (6 : ℝ) := fun x ↦ by
    have hjp := Utj_nonneg ht0.le hβ j x
    have hip := Utj_nonneg ht0.le hβ i x
    rcases le_total (Utj k t β j x) (Utj k t β i x) with hle | hle
    · have hp_le : Utj k t β j x ^ p ≤ Utj k t β i x ^ p := Real.rpow_le_rpow hjp hle hp0
      have hmul : Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) ≤
          Utj k t β i x ^ p * Utj k t β i x ^ (6 - p) := by gcongr
      have hip_pos : 0 < Utj k t β i x := by rw [Utj_def]; exact bubble_pos htd_pos _ _
      rw [← Real.rpow_add hip_pos, add_sub_cancel] at hmul
      exact hmul.trans (le_add_of_nonneg_left (Real.rpow_nonneg hjp _))
    · have hq_le : Utj k t β i x ^ (6 - p) ≤ Utj k t β j x ^ (6 - p) :=
        Real.rpow_le_rpow hip hle (by linarith)
      have hmul : Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) ≤
          Utj k t β j x ^ p * Utj k t β j x ^ (6 - p) := by gcongr
      have hjp_pos : 0 < Utj k t β j x := by rw [Utj_def]; exact bubble_pos htd_pos _ _
      rw [← Real.rpow_add hjp_pos, add_sub_cancel] at hmul
      exact hmul.trans (le_add_of_nonneg_right (Real.rpow_nonneg hip _))
  have hint_rpow6 (l : Fin k) : Integrable (fun x ↦ Utj k t β l x ^ (6 : ℝ)) volume := by
    have heq : (fun x ↦ Utj k t β l x ^ (6 : ℝ)) = fun x ↦ ‖Utj k t β l x‖ ^ (6 : ℝ) :=
      funext fun x ↦ by rw [Real.norm_of_nonneg (Utj_nonneg ht0.le hβ l x)]
    rw [heq]; exact ((memLp_embVal (UtjD1p0 k t β l)).ae_eq (by
      rw [UtjD1p0_def]; exact (embVal_bubbleD1p0_ae htd_pos (xi k t β l)).mono fun x hx ↦ by
        rw [hx, Utj_def])).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_pair : Integrable (fun x ↦ Utj k t β j x ^ p * Utj k t β i x ^ (6 - p)) volume :=
    ((hint_rpow6 j).add (hint_rpow6 i)).mono'
      ((((measurable_Utj k t β j).pow_const p).mul
        ((measurable_Utj k t β i).pow_const (6 - p))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ i x) _))]
        exact hlin_pt x)
  have hpair_nn : ∀ x, 0 ≤ Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) := fun x ↦
    mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)
      (Real.rpow_nonneg (Utj_nonneg ht0.le hβ i x) _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_pair (ae_of_all _ hpair_nn)]
  by_cases hhalf : 1 / 2 ≤ t * deltaBeta β
  · have h6_int (l : Fin k) :
        ∫⁻ x, ENNReal.ofReal (Utj k t β l x ^ (6 : ℝ)) =
          ENNReal.ofReal (TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)) := by
      have heq6 : ∫ x, Utj k t β l x ^ (6 : ℝ) = TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) := by
        have htr : ∫ x, Utj k t β l x ^ (6 : ℝ) =
            ∫ x, (t * deltaBeta β) ^ (-(3 : ℝ)) *
              U ((t * deltaBeta β)⁻¹ • (x - xi k t β l)) ^ (6 : ℝ) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Utj_def, bubble_def, Real.mul_rpow (by positivity) (U_nonneg _),
            ← Real.rpow_mul htd_pos.le]; congr 2; norm_num
        rw [htr, integral_const_mul, TauCeti.integral_comp_inv_smul_sub htd_pos (xi k t β l)
          (fun y ↦ U y ^ (6 : ℝ)), integral_U_pow_six, ← mul_assoc,
          ← Real.rpow_add htd_pos]
        norm_num
      rw [← heq6, ofReal_integral_eq_lintegral_ofReal (hint_rpow6 l)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (Utj_nonneg ht0.le hβ l x) _)]
    have h1_le : (1 : ℝ) ≤ (2 * b) ^ (3 : ℝ) * deltaBeta β ^ (3 : ℝ) := by
      have : 1 ≤ 2 * b * deltaBeta β := by
        calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
          _ ≤ 2 * (t * deltaBeta β) := by gcongr
          _ ≤ 2 * (b * deltaBeta β) := by gcongr; exact ht.2
          _ = 2 * b * deltaBeta β := by ring
      exact (Real.one_rpow 3).symm.trans_le
        ((Real.rpow_le_rpow zero_le_one this (by norm_num)).trans_eq
          (Real.mul_rpow (by positivity) hδ_pos.le))
    calc ∫⁻ x, ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p))
        ≤ ∫⁻ x, (ENNReal.ofReal (Utj k t β j x ^ (6 : ℝ)) +
              ENNReal.ofReal (Utj k t β i x ^ (6 : ℝ))) :=
            lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hlin_pt x)).trans_eq
              (ENNReal.ofReal_add (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)
                (Real.rpow_nonneg (Utj_nonneg ht0.le hβ i x) _))
      _ = ENNReal.ofReal (TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)) +
            ENNReal.ofReal (TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)) := by
          rw [lintegral_add_left (((measurable_Utj k t β j).pow_const _).ennreal_ofReal),
            h6_int j, h6_int i]
      _ ≤ ENNReal.ofReal ((C1 + C2 + C3 + C_hi) * Cf * f2 (deltaBeta β) k p 0) := by
          rw [← ENNReal.ofReal_add hS3.le hS3.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2S : 2 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) ≤
              C_hi * deltaBeta β ^ (3 : ℝ) := by
            calc 2 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)
                ≤ 2 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) *
                    ((2 * b) ^ (3 : ℝ) * deltaBeta β ^ (3 : ℝ)) :=
                  le_mul_of_one_le_right (by positivity) h1_le
              _ = C_hi * deltaBeta β ^ (3 : ℝ) := by dsimp only [C_hi]; norm_num; ring
          calc TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) +
                TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)
              = 2 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) := by ring
            _ ≤ C_hi * deltaBeta β ^ (3 : ℝ) := h2S
            _ ≤ C_hi * (Cf * f2 (deltaBeta β) k p 0) := by gcongr
            _ ≤ (C1 + C2 + C3 + C_hi) * Cf * f2 (deltaBeta β) k p 0 := by
                have : C_hi ≤ C1 + C2 + C3 + C_hi := by
                  linarith [show 0 ≤ C1 + C2 + C3 by positivity]
                nlinarith [mul_nonneg hCf.le hf2p]
  · push Not at hhalf
    have hsep : 2 * r0 ≤ ‖xi k t β j - xi k t β i‖ := by
      have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by nlinarith
      have hs := xi_dist_ge (k := k) (t := t) (β := β) htd2 hji
      have hR : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := by
        rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      calc 2 * r0 = 4 * (Real.sqrt 3 / 2) / (k : ℝ) := by dsimp only [r0]; ring
        _ ≤ 4 * Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) / (k : ℝ) := by gcongr
        _ ≤ ‖xi k t β j - xi k t β i‖ := hs
    have hr0_sep : ∀ {c₁ c₂ x : EuclideanSpace ℝ (Fin 3)},
        2 * r0 ≤ ‖c₁ - c₂‖ → ‖x - c₁‖ < (2 * k : ℝ)⁻¹ →
        r0 ≤ ‖x - c₂‖ := fun {c₁ c₂ x} hc hx ↦ by
      have htr : ‖c₁ - c₂‖ ≤ ‖c₁ - x‖ + ‖x - c₂‖ := norm_sub_le_norm_sub_add_norm_sub c₁ x c₂
      rw [norm_sub_rev c₁ x] at htr
      have h12 : (2 * k : ℝ)⁻¹ < r0 := by
        dsimp only [r0]
        rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hk0]
        have : 1 < 2 * Real.sqrt 3 := by
          have : 1 < Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          linarith
        nlinarith
      linarith
    let Bj := ball (xi k t β j) ((2 * k : ℝ)⁻¹)
    let Bi := ball (xi k t β i) ((2 * k : ℝ)⁻¹)
    let Bout := (Bj ∪ Bi)ᶜ
    have hcov : (univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Bj ∪ (Bi ∪ Bout) := fun x _ ↦ by
      by_cases h1 : x ∈ Bj
      · exact Or.inl h1
      · by_cases h2 : x ∈ Bi
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by simp [Bout, h1, h2]))
    have hball_gen (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (q : ℝ) (hq0 : 0 ≤ q) (hq6 : q ≤ 6)
        (Cr : ℝ)
        (hrad : ENNReal.ofReal ((t * deltaBeta β) ^ (q / 2)) *
          ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2))) ≤
          ENNReal.ofReal (Cr * f2 (deltaBeta β) k q 0))
        (j1 i1 : Fin k) (hc1 : c₁ = xi k t β j1) (hc2 : c₂ = xi k t β i1)
        (hc_sep : 2 * r0 ≤ ‖c₁ - c₂‖) :
        ∫⁻ x in ball c₁ ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (Utj k t β j1 x ^ q * Utj k t β i1 x ^ (6 - q)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (q / 4) * (M0 / r0) ^ (6 - q) * sphereVol 3 * Cr *
            (deltaBeta β ^ ((6 - q) / 2) * f2 (deltaBeta β) k q 0)) := by
      subst hc1; subst hc2
      have hCr0 : 0 ≤ Cr := by
        have hpos := hrad
        by_contra hneg
        push Not at hneg
        have hneg2 : ENNReal.ofReal (Cr * f2 (deltaBeta β) k q 0) = 0 :=
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le (f2_pos hk hβ q 0).le)
        rw [hneg2, le_zero_iff, mul_eq_zero] at hpos
        rcases hpos with h | h
        · have : 0 < (t * deltaBeta β) ^ (q / 2) := by positivity
          exact absurd h (ENNReal.ofReal_pos.mpr this).ne'
        · have hm0 : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)),
              ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2))) = 0 :=
            (lintegral_eq_zero_iff' (by fun_prop)).mp h
          have hpos_ae : ∀ r ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
              ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2))) ≠ 0 :=
            fun r hr ↦ (ENNReal.ofReal_pos.mpr (by have := hr.1; positivity)).ne'
          have h2k_pos : (0 : ℝ) < (2 * (k : ℝ))⁻¹ := by positivity
          have hvol_pos : volume (Ioo (0 : ℝ) ((2 * (k : ℝ))⁻¹)) ≠ 0 := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h2k_pos)
          have hne_ae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)),
              r ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹) := ae_restrict_mem measurableSet_Ioo
          have hfalse : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)), False := by
            filter_upwards [hm0, hne_ae] with r hr1 hr2
            exact hpos_ae r hr2 hr1
          rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
          exact hvol_pos hfalse
      let A : ℝ := (3 : ℝ) ^ (q / 4) * (M0 / r0) ^ (6 - q) * deltaBeta β ^ ((6 - q) / 2)
      have hA : 0 ≤ A := by dsimp only [A, M0]; positivity
      have hpt : ∀ x ∈ ball (xi k t β j1) ((2 * k : ℝ)⁻¹),
          Utj k t β j1 x ^ q * Utj k t β i1 x ^ (6 - q) ≤
            A * (t * deltaBeta β) ^ (q / 2) *
              ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2)) := fun x hx ↦ by
        have hx_ball : ‖x - xi k t β j1‖ < (2 * k : ℝ)⁻¹ := by
          simpa [mem_ball, dist_eq_norm] using hx
        have hr0_le : r0 ≤ ‖x - xi k t β i1‖ := hr0_sep hc_sep hx_ball
        have hne_i1 : x ≠ xi k t β i1 :=
          sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr0_pos hr0_le))
        have hinv_i1 : ‖x - xi k t β i1‖⁻¹ ≤ r0⁻¹ := inv_anti₀ hr0_pos hr0_le
        have hi_bd : Utj k t β i1 x ^ (6 - q) ≤
            (M0 / r0) ^ (6 - q) * deltaBeta β ^ ((6 - q) / 2) := by
          have h1 := Real.rpow_le_rpow (Utj_nonneg ht0.le hβ i1 x)
            ((Utj_le_of_ne ht0 ht.2 hβ i1 hne_i1).trans
              (mul_le_mul_of_nonneg_left hinv_i1 (by positivity))) (sub_nonneg.mpr hq6)
          rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * r0⁻¹ =
              (M0 / r0) * Real.sqrt (deltaBeta β) by dsimp only [M0]; ring,
            Real.mul_rpow (div_nonneg (by positivity) hr0_pos.le) (Real.sqrt_nonneg _),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le] at h1
          simpa only [one_div_mul_eq_div] using h1
        have hj_eq : Utj k t β j1 x ^ q = (3 : ℝ) ^ (q / 4) * (t * deltaBeta β) ^ (q / 2) *
            ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2)) := by
          rw [Utj_def, bubble_eq_sqrt_div htd_pos,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul htd_pos.le,
            ← Real.rpow_mul (by positivity)]
          rw [show (1 / 4 : ℝ) * q = q / 4 by ring, show (1 / 2 : ℝ) * q = q / 2 by ring,
            show -(1 / 2 : ℝ) * q = -(q / 2) by ring]
        rw [hj_eq]
        refine (mul_le_mul_of_nonneg_left hi_bd (by positivity)).trans_eq ?_
        dsimp only [A]; ring
      let g : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)).indicator fun r ↦
        ENNReal.ofReal (((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2)))
      have hg : Measurable g :=
        ((measurable_const.add (measurable_id.pow_const 2)).pow_const _).ennreal_ofReal.indicator
          measurableSet_Ioo
      have hrad_set : ∫⁻ x in ball (xi k t β j1) ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2))) ≤
          ENNReal.ofReal (sphereVol 3) * ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2))) := by
        have hle1 : ∫⁻ x in ball (xi k t β j1) ((2 * k : ℝ)⁻¹),
              ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2))) ≤
            ∫⁻ x, g ‖x - xi k t β j1‖ := by
          refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
          have hne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ xi k t β j1 :=
            compl_mem_ae_iff.mpr (measure_singleton (xi k t β j1))
          filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with x hx0 hx
          have hn : ‖x - xi k t β j1‖ ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹) :=
            ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hx0), by simpa [mem_ball, dist_eq_norm] using hx⟩
          simp only [g, indicator_of_mem hn, le_refl]
        have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * g r =
            ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)).indicator
              (fun r ↦
                ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2)))) r := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          by_cases hr' : r ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)
          · dsimp only [g]; rw [indicator_of_mem hr', indicator_of_mem hr',
              ← ENNReal.ofReal_mul (pow_nonneg hr.le _), show (3 - 1 : ℕ) = 2 by decide]
          · dsimp only [g]; rw [indicator_of_notMem hr', indicator_of_notMem hr', mul_zero]
        refine hle1.trans ?_
        rw [lintegral_radial_fin_ofReal 3 (by omega) (xi k t β j1) g hg, hrew,
          setLIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_left.mpr fun _ (hr : _ ∈ Ioo _ _) ↦ hr.1]
      calc ∫⁻ x in ball (xi k t β j1) ((2 * k : ℝ)⁻¹),
              ENNReal.ofReal (Utj k t β j1 x ^ q * Utj k t β i1 x ^ (6 - q))
          ≤ ENNReal.ofReal (A * (t * deltaBeta β) ^ (q / 2)) *
              ∫⁻ x in ball (xi k t β j1) ((2 * k : ℝ)⁻¹),
                ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2))) := by
            have hm_rad : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
                ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β j1‖ ^ 2) ^ (-(q / 2))) :=
              ((measurable_const.add
                ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).pow_const
                  _).ennreal_ofReal
            rw [← lintegral_const_mul (μ := volume.restrict (ball (xi k t β j1) ((2 * k : ℝ)⁻¹)))
              _ hm_rad]
            exact setLIntegral_mono' measurableSet_ball fun x hx ↦
              (ENNReal.ofReal_le_ofReal (hpt x hx)).trans_eq
                (ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg htd_pos.le _)))
        _ ≤ ENNReal.ofReal (A * sphereVol 3) * (ENNReal.ofReal ((t * deltaBeta β) ^ (q / 2)) *
              ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
                ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(q / 2)))) := by
            refine (mul_le_mul_of_nonneg_left hrad_set zero_le).trans_eq ?_
            rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hA, mul_assoc, mul_left_comm
              (ENNReal.ofReal ((t * deltaBeta β) ^ (q / 2))) (ENNReal.ofReal (sphereVol 3)),
              ← mul_assoc]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (q / 4) * (M0 / r0) ^ (6 - q) * sphereVol 3 * Cr *
              (deltaBeta β ^ ((6 - q) / 2) * f2 (deltaBeta β) k q 0)) := by
            refine (mul_le_mul_of_nonneg_left hrad zero_le).trans ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg hA hsv.le)]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            dsimp only [A]; ring
    have hBj : ∫⁻ x in Bj, ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p)) ≤
        ENNReal.ofReal (C1 * Cf * f2 (deltaBeta β) k p 0) := by
      refine (hball_gen (xi k t β j) (xi k t β i) p hp0 hp6 Cr1 (hrad1 k hk hβ ht hhalf)
        j i rfl rfl hsep).trans (ENNReal.ofReal_le_ofReal ?_)
      have hδ_le1 : deltaBeta β ^ ((6 - p) / 2) ≤ 1 :=
        Real.rpow_le_one hδ_pos.le
          (hδ_mem.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
      calc (3 : ℝ) ^ (p / 4) * (M0 / r0) ^ (6 - p) * sphereVol 3 * Cr1 *
            (deltaBeta β ^ ((6 - p) / 2) * f2 (deltaBeta β) k p 0)
          ≤ C1 * (1 * f2 (deltaBeta β) k p 0) := by dsimp only [C1]; gcongr
        _ ≤ C1 * (Cf * f2 (deltaBeta β) k p 0) := by rw [one_mul]; gcongr
        _ = C1 * Cf * f2 (deltaBeta β) k p 0 := by ring
    have hBi : ∫⁻ x in Bi, ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p)) ≤
        ENNReal.ofReal (C2 * Cf * f2 (deltaBeta β) k p 0) := by
      have hcomm : ∀ x, Utj k t β j x ^ p * Utj k t β i x ^ (6 - p) =
          Utj k t β i x ^ (6 - p) * Utj k t β j x ^ (6 - (6 - p)) := fun x ↦ by
        rw [show 6 - (6 - p) = p by ring, mul_comm]
      simp_rw [hcomm]
      have hsep_symm : 2 * r0 ≤ ‖xi k t β i - xi k t β j‖ := by
        simpa only [norm_sub_rev] using hsep
      refine (hball_gen (xi k t β i) (xi k t β j) (6 - p) (by linarith) (by linarith) Cr2
        (hrad2 k hk hβ ht hhalf) i j rfl rfl hsep_symm).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsub_eq : (6 - (6 - p)) / 2 = p / 2 := by ring
      have h6pp : 6 - (6 - p) = p := by ring
      rw [hsub_eq, h6pp]
      calc (3 : ℝ) ^ ((6 - p) / 4) * (M0 / r0) ^ p * sphereVol 3 * Cr2 *
            (deltaBeta β ^ (p / 2) * f2 (deltaBeta β) k (6 - p) 0)
          = C2 * (deltaBeta β ^ (p / 2) * f2 (deltaBeta β) k (6 - p) 0) := rfl
        _ ≤ C2 * (Cf * f2 (deltaBeta β) k p 0) := by gcongr
        _ = C2 * Cf * f2 (deltaBeta β) k p 0 := by ring
    have hBout : ∫⁻ x in Bout, ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p)) ≤
        ENNReal.ofReal (C3 * Cf * f2 (deltaBeta β) k p 0) := by
      have hout_le (l : Fin k) :
          ∫⁻ x in (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ,
              ENNReal.ofReal (Utj k t β l x ^ (6 : ℝ)) ≤
            ENNReal.ofReal
              (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) := by
        have hpt_l : ∀ x ∈ (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ,
            Utj k t β l x ^ (6 : ℝ) ≤
              M0 ^ 6 * deltaBeta β ^ (3 : ℝ) * ‖x - xi k t β l‖ ^ (-6 : ℝ) := fun x hx ↦ by
          have hge : (2 * k : ℝ)⁻¹ ≤ ‖x - xi k t β l‖ := by
            simpa [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hx
          have hne : x ≠ xi k t β l :=
            sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge))
          have h1 := Utj_rpow_le_of_ne (by norm_num : (0 : ℝ) ≤ 6) ht0 ht.2 hβ l hne
          rw [show (6 : ℝ) / 2 = (3 : ℝ) by norm_num] at h1
          exact h1.trans_eq (by
            dsimp only [M0]
            rw [← Real.rpow_natCast _ 6]
            rfl)
        let g : ℝ → ℝ≥0∞ :=
          (Ici ((2 * k : ℝ)⁻¹)).indicator fun r ↦ ENNReal.ofReal (r ^ (-6 : ℝ))
        have hg : Measurable g :=
          (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ici
        have hrad_c : ∫⁻ x in (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ,
              ENNReal.ofReal (‖x - xi k t β l‖ ^ (-6 : ℝ)) ≤
            ENNReal.ofReal (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) := by
          have hle1 : ∫⁻ x in (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ,
                ENNReal.ofReal (‖x - xi k t β l‖ ^ (-6 : ℝ)) ≤
              ∫⁻ x, g ‖x - xi k t β l‖ := by
            refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
            filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
            have hn : ‖x - xi k t β l‖ ∈ Ici ((2 * k : ℝ)⁻¹) := by
              simpa [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, mem_Ici] using hx
            simp only [g, indicator_of_mem hn, le_refl]
          have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * g r =
              ∫⁻ r in Ioi (0 : ℝ),
                (Ioi ((2 * k : ℝ)⁻¹)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) r +
                Set.indicator {(2 * (k : ℝ))⁻¹} (fun r ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) r := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
            rcases lt_trichotomy r ((2 * (k : ℝ))⁻¹) with hlt | heq | hgt
            · have h1 : r ∉ Ici ((2 * k : ℝ)⁻¹) := not_le.mpr hlt
              have h2 : r ∉ Ioi ((2 * k : ℝ)⁻¹) := not_lt.mpr hlt.le
              have h3 : r ∉ ({(2 * (k : ℝ))⁻¹} : Set ℝ) :=
                fun h ↦ hlt.ne (Set.mem_singleton_iff.mp h)
              dsimp only [g]; rw [indicator_of_notMem h1, indicator_of_notMem h2,
                indicator_of_notMem h3, mul_zero, add_zero]
            · subst heq
              have h1 : (2 * k : ℝ)⁻¹ ∈ Ici ((2 * k : ℝ)⁻¹) := le_rfl
              have h2 : (2 * k : ℝ)⁻¹ ∉ Ioi ((2 * k : ℝ)⁻¹) := lt_irrefl _
              have h3 : (2 * k : ℝ)⁻¹ ∈ ({(2 * (k : ℝ))⁻¹} : Set ℝ) := rfl
              dsimp only [g]; rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h3,
                zero_add, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
                ← Real.rpow_natCast _ (3 - 1), ← Real.rpow_add hr]
              norm_num
            · have h1 : r ∈ Ici ((2 * k : ℝ)⁻¹) := hgt.le
              have h2 : r ∈ Ioi ((2 * k : ℝ)⁻¹) := hgt
              have h3 : r ∉ ({(2 * (k : ℝ))⁻¹} : Set ℝ) :=
                fun h ↦ hgt.ne' (Set.mem_singleton_iff.mp h)
              dsimp only [g]; rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3,
                add_zero, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
                ← Real.rpow_natCast _ (3 - 1), ← Real.rpow_add hr]
              norm_num
          have hIoi : ∫⁻ r in Ioi (0 : ℝ),
                (Ioi ((2 * k : ℝ)⁻¹)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) r =
              ENNReal.ofReal ((2 * k : ℝ) ^ 3 / 3) := by
            rw [setLIntegral_indicator measurableSet_Ioi,
              Set.inter_eq_left.mpr fun _ (hr : _ ∈ Ioi _) ↦
                (by positivity : (0 : ℝ) < (2 * k : ℝ)⁻¹).trans hr,
              lintegral_Ioi_rpow_le (s := -4) (by norm_num) (by positivity)]
            congr 1; rw [show (-4 + 1 : ℝ) = -3 by norm_num, Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; ring
          have hsing : ∫⁻ r in Ioi (0 : ℝ),
                Set.indicator {(2 * (k : ℝ))⁻¹} (fun r ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) r = 0 := by
            rw [setLIntegral_indicator (measurableSet_singleton _)]
            exact le_antisymm
              ((lintegral_mono_set Set.inter_subset_left).trans_eq
                (setLIntegral_measure_zero _ _ (measure_singleton _)))
              zero_le
          have hsing_meas : Measurable
              (Set.indicator {(2 * (k : ℝ))⁻¹} fun r : ℝ ↦ ENNReal.ofReal (r ^ (-4 : ℝ))) :=
            ((measurable_id.pow_const _).ennreal_ofReal).indicator (measurableSet_singleton _)
          refine hle1.trans ?_
          rw [lintegral_radial_fin_ofReal 3 (by omega) (xi k t β l) g hg, hrew,
            lintegral_add_right _ hsing_meas, hIoi, hsing, add_zero, ← ENNReal.ofReal_mul hsv.le]
          ring_nf; exact le_rfl
        calc ∫⁻ x in (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ, ENNReal.ofReal (Utj k t β l x ^ (6 : ℝ))
            ≤ ENNReal.ofReal (M0 ^ 6 * deltaBeta β ^ (3 : ℝ)) *
                ∫⁻ x in (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ,
                  ENNReal.ofReal (‖x - xi k t β l‖ ^ (-6 : ℝ)) := by
              have hm_compl : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
                  ENNReal.ofReal (‖x - xi k t β l‖ ^ (-6 : ℝ)) :=
                ((continuous_id.sub continuous_const).norm.measurable.pow_const _).ennreal_ofReal
              have hcm := lintegral_const_mul
                (μ := volume.restrict (ball (xi k t β l) ((2 * k : ℝ)⁻¹))ᶜ)
                (ENNReal.ofReal (M0 ^ 6 * deltaBeta β ^ (3 : ℝ))) hm_compl
              rw [← hcm]
              exact setLIntegral_mono' measurableSet_ball.compl fun x hx ↦
                (ENNReal.ofReal_le_ofReal (hpt_l x hx)).trans_eq
                  (ENNReal.ofReal_mul (by positivity))
          _ ≤ ENNReal.ofReal (M0 ^ 6 * deltaBeta β ^ (3 : ℝ)) *
                ENNReal.ofReal (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) := by gcongr
          _ = ENNReal.ofReal
                (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      have hBout_j : Bout ⊆ Bjᶜ := fun _ hx ↦ (Set.mem_compl_iff ..).mp fun h ↦ hx (Or.inl h)
      have hBout_i : Bout ⊆ Biᶜ := fun _ hx ↦ (Set.mem_compl_iff ..).mp fun h ↦ hx (Or.inr h)
      have hBj_c : ∫⁻ x in Bout, ENNReal.ofReal (Utj k t β j x ^ (6 : ℝ)) ≤
          ENNReal.ofReal (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) :=
        (lintegral_mono_set hBout_j).trans (hout_le j)
      have hBi_c : ∫⁻ x in Bout, ENNReal.ofReal (Utj k t β i x ^ (6 : ℝ)) ≤
          ENNReal.ofReal (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) :=
        (lintegral_mono_set hBout_i).trans (hout_le i)
      calc ∫⁻ x in Bout, ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p))
          ≤ ∫⁻ x in Bout, (ENNReal.ofReal (Utj k t β j x ^ (6 : ℝ)) +
                ENNReal.ofReal (Utj k t β i x ^ (6 : ℝ))) :=
              lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hlin_pt x)).trans_eq
                (ENNReal.ofReal_add (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)
                  (Real.rpow_nonneg (Utj_nonneg ht0.le hβ i x) _))
        _ = (∫⁻ x in Bout, ENNReal.ofReal (Utj k t β j x ^ (6 : ℝ))) +
              ∫⁻ x in Bout, ENNReal.ofReal (Utj k t β i x ^ (6 : ℝ)) :=
            lintegral_add_left (((measurable_Utj k t β j).pow_const _).ennreal_ofReal)
              (fun x ↦ ENNReal.ofReal (Utj k t β i x ^ (6 : ℝ)))
        _ ≤ ENNReal.ofReal
                (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) +
              ENNReal.ofReal
                (M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)) :=
            add_le_add hBj_c hBi_c
        _ ≤ ENNReal.ofReal (C3 * Cf * f2 (deltaBeta β) k p 0) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ) +
                  M0 ^ 6 * (sphereVol 3 * (2 * k : ℝ) ^ 3 / 3) * deltaBeta β ^ (3 : ℝ)
                = C3 * deltaBeta β ^ (3 : ℝ) := by dsimp only [C3]; ring
              _ ≤ C3 * (Cf * f2 (deltaBeta β) k p 0) := by gcongr
              _ = C3 * Cf * f2 (deltaBeta β) k p 0 := by ring
    let Fpair : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (Utj k t β j x ^ p * Utj k t β i x ^ (6 - p))
    have hUnion2 : (∫⁻ x in Bj ∪ (Bi ∪ Bout), Fpair x) ≤
        (∫⁻ x in Bj, Fpair x) + ((∫⁻ x in Bi, Fpair x) + ∫⁻ x in Bout, Fpair x) :=
      (lintegral_union_le Fpair Bj (Bi ∪ Bout)).trans
        (add_le_add_right (lintegral_union_le Fpair Bi Bout) _)
    calc ∫⁻ x, Fpair x
        = ∫⁻ x in univ, Fpair x := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ x in Bj ∪ (Bi ∪ Bout), Fpair x := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in Bj, Fpair x) + ((∫⁻ x in Bi, Fpair x) + ∫⁻ x in Bout, Fpair x) := hUnion2
      _ ≤ ENNReal.ofReal (C1 * Cf * f2 (deltaBeta β) k p 0) +
            (ENNReal.ofReal (C2 * Cf * f2 (deltaBeta β) k p 0) +
              ENNReal.ofReal (C3 * Cf * f2 (deltaBeta β) k p 0)) :=
          add_le_add hBj (add_le_add hBi hBout)
      _ ≤ ENNReal.ofReal ((C1 + C2 + C3 + C_hi) * Cf * f2 (deltaBeta β) k p 0) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C_hi * Cf * f2 (deltaBeta β) k p 0 := by positivity
          linarith

end Papers.arxiv_2411_07951
