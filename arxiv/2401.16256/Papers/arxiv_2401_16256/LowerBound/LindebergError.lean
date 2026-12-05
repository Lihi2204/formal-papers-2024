module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.LowerBound.SmoothSplit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lindeberg Normal-Approximation Error Bounds (`arXiv:2401.16256`, Section 2.2)

This module formalizes the Section 2.2 third- and fourth-moment bounds showing that both Lindeberg
normal-approximation error terms in `(2.2)` are $o(1)$ in probability for Seth Hardy, *Bounds for
exponential sums with random multiplicative coefficients* (`arXiv:2401.16256`).

## Main declarations

- `Papers.arxiv_2401_16256.lindebergErr1LB`, `Papers.arxiv_2401_16256.lindebergErr2LB`:
  Lindeberg normal-approximation error functionals from `(2.2)` (`main.tex:190-191`).
- `Papers.arxiv_2401_16256.probReal_lindebergErr1LB_gt_le`,
  `Papers.arxiv_2401_16256.tendsto_probReal_lindebergErr1LB_gt_zero`:
  first Lindeberg error probability bound (`main.tex:207-212`).
- `Papers.arxiv_2401_16256.probReal_lindebergErr2LB_gt_le`,
  `Papers.arxiv_2401_16256.tendsto_probReal_lindebergErr2LB_gt_zero`:
  second Lindeberg error probability bound (`main.tex:213-218`).

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- Section 2.1 (`main.tex:189-191`) & Section 2.2 (`main.tex:206-218`): `lindebergErr1LB`,
  `lindebergErr2LB`, `probReal_lindebergErr1LB_gt_le`, `probReal_lindebergErr2LB_gt_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

private lemma aemeasurable_and_ae_le_norm_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) (S : Finset ℕ)
    (c : ℕ → ℂ) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) :
    AEMeasurable (fun ω ↦ ‖∑ n ∈ S, f n ω * c n‖) P ∧
      ∀ᵐ ω ∂P, ‖∑ n ∈ S, f n ω * c n‖ ≤ (S.card : ℝ) := by
  obtain ⟨hmeas, hbd⟩ : (∀ n, AEMeasurable (f n) P) ∧ (∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1) :=
    hf.elim (fun hr ↦ ⟨hr.aemeasurable, hr.ae_norm_le_one⟩)
      (fun hs ↦ ⟨hs.aemeasurable, hs.ae_norm_le_one⟩)
  refine ⟨continuous_norm.measurable.comp_aemeasurable
    (Finset.aemeasurable_fun_sum _ fun n _ ↦ (hmeas n).mul_const _), ?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun n _ ↦ hbd n] with ω hω
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul S _ (1 : ℝ) fun n hn ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hω n hn) (hc n hn) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)).trans_eq (by simp [nsmul_eq_mul]))

private lemma integrable_of_aemeasurable_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P) {C : ℝ}
    (hnn : ∀ ω, 0 ≤ g ω) (hbd : ∀ᵐ ω ∂P, g ω ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (hbd.mono fun ω hω ↦ by
    rwa [Real.norm_of_nonneg (hnn ω)])

private lemma probReal_gt_le_div_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    P.real {ω | t < X ω} ≤ (∫ ω, X ω ∂P) / t := by
  have hE_null : NullMeasurableSet {ω | t < X ω} P :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Ioi
  have hle : ∫ ω, ({ω | t < X ω}).indicator (fun _ ↦ t) ω ∂P ≤ ∫ ω, X ω ∂P :=
    integral_mono ((integrable_const t).indicator₀ hE_null) hX_int fun ω ↦ by
      by_cases hω : t < X ω
      · rw [Set.indicator_of_mem hω]; exact hω.le
      · rw [Set.indicator_of_notMem hω]; exact hX_nn ω
  rw [integral_indicator₀ hE_null, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul] at hle
  rwa [le_div_iff₀ ht]

/-! ### 4. Section 2.2: Lindeberg Big-Oh error bounds (`main.tex:206-218`) -/

/-- First Lindeberg error functional in `(2.2)` (`main.tex:190, 208-212`). -/
noncomputable def lindebergErr1LB (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) (η : ℝ) : ℝ :=
  (1 / ((N : ℝ) ^ (3 / 2 : ℝ) * η ^ 3)) *
    ∑ p ∈ roughPrimesLB N,
      (∑ θ ∈ S, ‖∑ m ∈ Finset.Icc 1 (N / p),
        w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖) ^ 3

theorem lindebergErr1LB_def (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) (η : ℝ) :
    lindebergErr1LB w N S η =
      (1 / ((N : ℝ) ^ (3 / 2 : ℝ) * η ^ 3)) *
        ∑ p ∈ roughPrimesLB N,
          (∑ θ ∈ S, ‖∑ m ∈ Finset.Icc 1 (N / p),
            w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖) ^ 3 := by rfl

/-- Second Lindeberg error functional in `(2.2)` (`main.tex:191, 213-217`). -/
noncomputable def lindebergErr2LB (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) (η : ℝ) : ℝ :=
  (1 / ((N : ℝ) * η ^ 2)) *
    ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
      Real.sqrt (∑ p ∈ roughPrimesLB N,
        ‖∑ m ∈ Finset.Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)‖ ^ 2 *
          ‖∑ m ∈ Finset.Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂)‖ ^ 2)

theorem lindebergErr2LB_def (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) (η : ℝ) :
    lindebergErr2LB w N S η =
      (1 / ((N : ℝ) * η ^ 2)) *
        ∑ θ₁ ∈ S, ∑ θ₂ ∈ S,
          Real.sqrt (∑ p ∈ roughPrimesLB N,
            ‖∑ m ∈ Finset.Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)‖ ^ 2 *
              ‖∑ m ∈ Finset.Icc 1 (N / p),
                w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂)‖ ^ 2) := by rfl

theorem lindebergErr1LB_mono (w : ℕ → ℂ) (N : ℕ) {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂)
    {η : ℝ} (hη : 0 < η) :
    lindebergErr1LB w N S₁ η ≤ lindebergErr1LB w N S₂ η := by
  rw [lindebergErr1LB_def, lindebergErr1LB_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _) 3) (by positivity)

theorem lindebergErr2LB_mono (w : ℕ → ℂ) (N : ℕ) {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂)
    {η : ℝ} (hη : 0 < η) :
    lindebergErr2LB w N S₁ η ≤ lindebergErr2LB w N S₂ η := by
  rw [lindebergErr2LB_def, lindebergErr2LB_def]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun θ₁ _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) (by positivity)

private lemma lindebergErr_congr {w₁ w₂ : ℕ → ℂ} {N : ℕ}
    (h : ∀ p ∈ roughPrimesLB N, ∀ m ∈ Finset.Icc 1 (N / p), w₁ m = w₂ m) (S : Finset ℝ) (η : ℝ) :
    lindebergErr1LB w₁ N S η = lindebergErr1LB w₂ N S η ∧
      lindebergErr2LB w₁ N S η = lindebergErr2LB w₂ N S η := by
  constructor
  · rw [lindebergErr1LB_def, lindebergErr1LB_def]; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun θ _ ↦ ?_; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [h p hp m hm]
  · rw [lindebergErr2LB_def, lindebergErr2LB_def]; congr 1
    refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_; congr 1
    · congr 2; exact Finset.sum_congr rfl fun m hm ↦ by rw [h p hp m hm]
    · congr 2; exact Finset.sum_congr rfl fun m hm ↦ by rw [h p hp m hm]

theorem lindebergErr1LB_eq_of_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω) :
    lindebergErr1LB (fun m ↦ f m ω) N S η =
      lindebergErr1LB (steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η :=
  (lindebergErr_congr (fun _ hp _ hm ↦ (steinhausSmoothSeq_eq_of_roughPrime hf hp hm ω).symm)
    S η).1

theorem lindebergErr1LB_eq_of_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω) :
    lindebergErr1LB (fun m ↦ f m ω) N S η =
      lindebergErr1LB (rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η :=
  (lindebergErr_congr (fun _ hp _ hm ↦ (rademacherSmoothSeq_eq_of_roughPrime hf hp hm ω).symm)
    S η).1

theorem lindebergErr2LB_eq_of_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω) :
    lindebergErr2LB (fun m ↦ f m ω) N S η =
      lindebergErr2LB (steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η :=
  (lindebergErr_congr (fun _ hp _ hm ↦ (steinhausSmoothSeq_eq_of_roughPrime hf hp hm ω).symm)
    S η).2

theorem lindebergErr2LB_eq_of_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω) :
    lindebergErr2LB (fun m ↦ f m ω) N S η =
      lindebergErr2LB (rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η :=
  (lindebergErr_congr (fun _ hp _ hm ↦ (rademacherSmoothSeq_eq_of_roughPrime hf hp hm ω).symm)
    S η).2

private lemma sum_cube_le_card_sq_mul_sum_cube {α : Type*} (S : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) :
    (∑ x ∈ S, g x) ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ x ∈ S, g x ^ 3 := by
  have hamgm : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      3 * (g x * (g y * g z)) ≤ g x ^ 3 + g y ^ 3 + g z ^ 3 := fun x hx y hy z hz ↦ by
    have hnn : 0 ≤ (g x + g y + g z) *
        ((g x - g y) ^ 2 + (g y - g z) ^ 2 + (g z - g x) ^ 2) / 2 :=
      div_nonneg (mul_nonneg (add_nonneg (add_nonneg (hg x hx) (hg y hy)) (hg z hz))
        (by positivity)) zero_le_two
    linarith [show g x ^ 3 + g y ^ 3 + g z ^ 3 - 3 * (g x * (g y * g z)) =
      (g x + g y + g z) * ((g x - g y) ^ 2 + (g y - g z) ^ 2 + (g z - g x) ^ 2) / 2 by ring]
  have htriple : 3 * (∑ x ∈ S, g x) ^ 3 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, 3 * (g x * (g y * g z)) := by
    simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum]
  have hrhs : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (g x ^ 3 + g y ^ 3 + g z ^ 3)) =
      3 * ((S.card : ℝ) ^ 2 * ∑ x ∈ S, g x ^ 3) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith [Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
    Finset.sum_le_sum fun z hz ↦ hamgm x hx y hy z hz]

private lemma roughPrimesLB_floor_bounds {N : ℕ} (hN : 4 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ ∧ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ ≤ N ∧
      (1 / 2 : ℝ) * (N : ℝ) ^ (6 / 7 : ℝ) ≤ (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ : ℝ) ∧
      roughPrimesLB N ⊆ Finset.Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) N := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h67_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ) :=
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ ≤ (4 : ℝ) ^ (6 / 7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (N : ℝ) ^ (6 / 7 : ℝ) := Real.rpow_le_rpow (by norm_num) hN4 (by norm_num)
  have h2L : 2 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ := Nat.le_floor h67_ge2
  refine ⟨by omega, Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by norm_num)).trans_eq (Real.rpow_one _)),
    by linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (6 / 7 : ℝ))], fun p hp ↦ ?_⟩
  rw [roughPrimesLB_def] at hp; rcases Finset.mem_filter.mp hp with ⟨hpI, _, hp_gt⟩
  have hfl := (Nat.floor_lt (by positivity)).mpr hp_gt
  exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hpI).2⟩

private lemma sum_roughPrimesLB_rpow_neg_three_halves_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ p ∈ roughPrimesLB N, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 / (N : ℝ) ^ (3 / 7 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hL1, hLN, hL_ge, hsub⟩ := roughPrimesLB_floor_bounds hN
  set L := ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊
  have htel : ∀ M : ℕ, L ≤ M → ∑ n ∈ Finset.Icc (L + 1) M, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt (L : ℝ) - 2 / Real.sqrt (M : ℝ) := by
    intro M hLM; induction M, hLM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hrpow_eq : (((m + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) =
          1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by positivity), one_div, Real.sqrt_eq_rpow,
          ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        set a := Real.sqrt (m : ℝ); set b := Real.sqrt ((m + 1 : ℕ) : ℝ)
        have ha2 : a ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        have hb2 : b ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (m + 1))
        have hba : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
        have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        rw [← hb2, show 2 / a - 2 / b = 2 * (b - a) / (a * b) by
          field_simp [hm_pos.ne', hm1_pos.ne'], div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (b - a) * (a * b * (a + b)) = a * b := by
          calc (b - a) * (a * b * (a + b)) = (b ^ 2 - a ^ 2) * (a * b) := by ring
            _ = a * b := by rw [hba, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left
          (show a * b * (a + b) ≤ 2 * b ^ 3 by nlinarith [hm_pos, hm1_pos, hab])
          (sub_nonneg.mpr hab)]
      linarith [hrpow_eq]
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL1)
  have h37_pos : 0 < (N : ℝ) ^ (3 / 7 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (((htel N hLN).trans (sub_le_self _ (by positivity))).trans ?_)
  rw [div_le_div_iff₀ hsqL_pos h37_pos]
  have hsq : ((N : ℝ) ^ (3 / 7 : ℝ)) ^ 2 ≤ 2 * (Real.sqrt (L : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg L), ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
      show (3 / 7 : ℝ) * ((2 : ℕ) : ℝ) = 6 / 7 by norm_num]; linarith
  nlinarith [hsqL_pos, h37_pos]

private lemma sum_roughPrimesLB_inv_sq_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ p ∈ roughPrimesLB N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (N : ℝ) ^ (6 / 7 : ℝ) := by
  obtain ⟨hL1, hLN, hL_ge, hsub⟩ := roughPrimesLB_floor_bounds hN
  set L := ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊
  have htel : ∀ M : ℕ, L ≤ M →
      ∑ n ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (L : ℝ) - 1 / (M : ℝ) := by
    intro M hLM; induction M, hLM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        nlinarith
      linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (((htel N hLN).trans (sub_le_self _ (by positivity))).trans ?_)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hL1) (by positivity)]; linarith

private lemma sum_Icc_div_zeta_three_le {N p : ℕ} (hp : p ∈ roughPrimesLB N) :
    ∑ m ∈ Finset.Icc 1 (N / p), ((ArithmeticFunction.zeta ^ 3) m : ℝ) ≤
      ((N : ℝ) / (p : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
  rw [roughPrimesLB_def] at hp; rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, _⟩
  have hNp1 : 1 ≤ N / p := Nat.div_pos (Finset.mem_Icc.mp hpI).2 hpp.pos
  refine (PaperLib.ArithmeticFunction.sum_Icc_zeta_pow_le (by decide) hNp1).trans ?_
  exact mul_le_mul Nat.cast_div_le
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hNp1)))
      (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hNp1)
        (Nat.cast_le.mpr (Nat.div_le_self N p))) 1) 2) (by positivity) (by positivity)

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) :
    ∫ ω, Real.sqrt (Y ω) ∂P ≤ Real.sqrt (∫ ω, Y ω ∂P) := by
  have hsq_int : Integrable (fun ω ↦ Real.sqrt (Y ω)) P :=
    ((integrable_const (1 : ℝ)).add hY_int).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hY_int.aemeasurable).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        change Real.sqrt (Y ω) ≤ 1 + Y ω
        nlinarith [sq_nonneg (Real.sqrt (Y ω) - 1), Real.sq_sqrt (hY_nn ω)])
  set μ : ℝ := ∫ ω, Real.sqrt (Y ω) ∂P
  have hle : ∫ ω, (2 * μ * Real.sqrt (Y ω) - μ ^ 2) ∂P ≤ ∫ ω, Y ω ∂P :=
    integral_mono (Integrable.sub (hsq_int.const_mul (2 * μ)) (integrable_const (μ ^ 2))) hY_int
      fun ω ↦ by nlinarith [sq_nonneg (Real.sqrt (Y ω) - μ), Real.sq_sqrt (hY_nn ω)]
  rw [integral_sub (hsq_int.const_mul (2 * μ)) (integrable_const (μ ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  exact (Real.le_sqrt (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (integral_nonneg hY_nn)).mpr
    (by dsimp [μ] at hle; linarith)

/-- **Section 2.2 first Big-Oh error bound** (`main.tex:207-212`):
for $N \ge 4$ and $\eta > 0$, $\mathbb{P}(\mathrm{err}_1 > 1 / \log N) \le
4 (\log N)(1 + \log N)^3 / (\eta^3 N^{3/56})$. -/
theorem probReal_lindebergErr1LB_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    {N : ℕ} (hN : 4 ≤ N) {η : ℝ} (hη : 0 < η) :
    P.real {ω | 1 / Real.log (N : ℝ) <
        lindebergErr1LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η} ≤
      4 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 /
        (η ^ 3 * (N : ℝ) ^ (3 / 56 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let A := freqSetA N
  let X : Ω → ℝ := fun ω ↦ lindebergErr1LB (fun m ↦ f m ω) N A η
  have hmb (p : ℕ) (θ : ℝ) := aemeasurable_and_ae_le_norm_sum hf (Finset.Icc 1 (N / p))
    (fun m ↦ CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))
    (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  have hterm_bd (p : ℕ) (θ : ℝ) : ∀ᵐ ω ∂P,
      ‖∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ≤
        (N : ℝ) := (hmb p θ).2.mono fun ω hω ↦
    hω.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact_mod_cast Nat.div_le_self N p)
  have hterm_int (p : ℕ) (θ : ℝ) : Integrable (fun ω ↦
      ‖∑ m ∈ Finset.Icc 1 (N / p),
        f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 3) P :=
    integrable_of_aemeasurable_ae_le ((continuous_pow 3).measurable.comp_aemeasurable (hmb p θ).1)
      (fun _ ↦ by positivity) ((hterm_bd p θ).mono fun _ hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 3)
  have hp_int (p : ℕ) : Integrable (fun ω ↦
      (∑ θ ∈ A, ‖∑ m ∈ Finset.Icc 1 (N / p),
        f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖) ^ 3) P :=
    integrable_of_aemeasurable_ae_le ((continuous_pow 3).measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun θ _ ↦ (hmb p θ).1)) (fun _ ↦ by positivity)
      (C := ((A.card : ℝ) * (N : ℝ)) ^ 3)
      (((ae_ball_iff A.countable_toSet).mpr fun θ _ ↦ hterm_bd p θ).mono fun _ hω ↦
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          ((Finset.sum_le_card_nsmul A _ (N : ℝ) hω).trans_eq (nsmul_eq_mul _ _)) 3)
  have hX_int : Integrable X P := by
    rw [show X = _ from funext fun ω ↦ lindebergErr1LB_def (fun m ↦ f m ω) N A η]
    exact (integrable_finsetSum _ fun p _ ↦ hp_int p).const_mul _
  have hm3 (p : ℕ) (hp : p ∈ roughPrimesLB N) (θ : ℝ) :
      ∫ ω, ‖∑ m ∈ Finset.Icc 1 (N / p),
          f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 3 ∂P ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (fun ω ↦ ‖∑ m ∈ Finset.Icc 1 (N / p),
        f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 3) =
      fun ω ↦ ‖∑ m ∈ Finset.Icc 1 (N / p),
        CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ) * f m ω‖ ^ (2 * (3 / 2 : ℝ)) from funext
          fun ω ↦ by rw [show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                     congr 1; congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
    have hexp := lemma_expectation hf (by norm_num : (1 : ℝ) ≤ 3 / 2) (N / p)
      (fun m ↦ CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))
    have hceil : 2 * ⌈(3 / 2 : ℝ)⌉₊ - 1 = 3 := by
      rw [(Nat.ceil_eq_iff (n := 2) (by decide)).mpr ⟨by norm_num, by norm_num⟩]
    simp_rw [hceil, CircleMethod.norm_stdExp, one_pow, mul_one, divisorTupleCount_def] at hexp
    refine hexp.trans ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_Icc_div_zeta_three_le hp) (by norm_num)).trans_eq ?_)
    have hlog1_nn : 0 ≤ 1 + Real.log (N : ℝ) := add_nonneg zero_le_one (Real.log_natCast_nonneg N)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hN_pos.le (by positivity),
      ← Real.rpow_natCast (1 + Real.log (N : ℝ)) 2, ← Real.rpow_mul hlog1_nn,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg p)]; ring
  have hp_exp (p : ℕ) (hp : p ∈ roughPrimesLB N) :
      ∫ ω, (∑ θ ∈ A, ‖∑ m ∈ Finset.Icc 1 (N / p),
          f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖) ^ 3 ∂P ≤
        (A.card : ℝ) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 *
          (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (integral_mono (hp_int p) ((integrable_finsetSum _ fun θ _ ↦ hterm_int p θ).const_mul _)
      fun ω ↦ sum_cube_le_card_sq_mul_sum_cube A _ fun _ _ ↦ norm_nonneg _).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun θ _ ↦ hterm_int p θ]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul A _ _ fun θ _ ↦ hm3 p hp θ)
      (by positivity)).trans_eq (by rw [nsmul_eq_mul]; ring)
  have hcardA_cube : (A.card : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
    have hA_le : (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      dsimp [A]; rw [card_freqSetA]; exact Nat.floor_le (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 3).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num)
  have hX_exp : ∫ ω, X ω ∂P ≤ 4 * (1 + Real.log (N : ℝ)) ^ 3 /
      (η ^ 3 * (N : ℝ) ^ (3 / 56 : ℝ)) := by
    rw [show X = _ from funext fun ω ↦ lindebergErr1LB_def (fun m ↦ f m ω) N A η,
      integral_const_mul, integral_finsetSum _ fun p _ ↦ hp_int p]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_exp) (by positivity)).trans ?_
    rw [← Finset.mul_sum]
    have hlog_nn : 0 ≤ (1 + Real.log (N : ℝ)) ^ 3 :=
      pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) 3
    have hprod_le : (A.card : ℝ) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 *
        (∑ p ∈ roughPrimesLB N, (p : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 *
          (4 / (N : ℝ) ^ (3 / 7 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcardA_cube (by positivity)) hlog_nn)
        (sum_roughPrimesLB_rpow_neg_three_halves_le hN)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq ?_
    rw [show (N : ℝ) ^ (3 / 7 : ℝ) = (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (3 / 56 : ℝ) by
      rw [← Real.rpow_add hN_pos]; norm_num]
    field_simp [(Real.rpow_pos_of_pos hN_pos (3 / 2 : ℝ)).ne', hη.ne',
      (Real.rpow_pos_of_pos hN_pos (3 / 8 : ℝ)).ne',
      (Real.rpow_pos_of_pos hN_pos (3 / 56 : ℝ)).ne']
  have hsub_ev : {ω | 1 / Real.log (N : ℝ) <
      lindebergErr1LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η} ⊆
      {ω | 1 / Real.log (N : ℝ) < X ω} := fun ω hω ↦
    hω.trans_le (lindebergErr1LB_mono _ N (tildeFreqSetA_subset f N ω) hη)
  refine (measureReal_mono hsub_ev).trans ((probReal_gt_le_div_of_integrable
    (one_div_pos.mpr hlog_pos)
    (fun ω ↦ by rw [show X ω = _ from lindebergErr1LB_def _ N A η]; positivity) hX_int).trans ?_)
  exact (div_le_div_of_nonneg_right hX_exp (by positivity)).trans_eq
    (by field_simp [hlog_pos.ne', hη.ne', (Real.rpow_pos_of_pos hN_pos (3 / 56 : ℝ)).ne'])

/-- **Section 2.2 second Big-Oh error bound** (`main.tex:213-217`):
for $N \ge 4$ and $\eta > 0$, $\mathbb{P}(\mathrm{err}_2 > 1 / \log N) \le
2 (\log N)(1 + \log N)^2 / (\eta^2 N^{5/28})$. -/
theorem probReal_lindebergErr2LB_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    {N : ℕ} (hN : 4 ≤ N) {η : ℝ} (hη : 0 < η) :
    P.real {ω | 1 / Real.log (N : ℝ) <
        lindebergErr2LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η} ≤
      2 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 /
        (η ^ 2 * (N : ℝ) ^ (5 / 28 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let A := freqSetA N
  let X : Ω → ℝ := fun ω ↦ lindebergErr2LB (fun m ↦ f m ω) N A η
  let W (p : ℕ) (θ : ℝ) (ω : Ω) : ℝ :=
    ‖∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2
  have hmb (p : ℕ) (θ : ℝ) := aemeasurable_and_ae_le_norm_sum hf (Finset.Icc 1 (N / p))
    (fun m ↦ CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))
    (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  have hW_meas (p : ℕ) (θ : ℝ) : AEMeasurable (W p θ) P :=
    (continuous_pow 2).measurable.comp_aemeasurable (hmb p θ).1
  have hW_bd (p : ℕ) (θ : ℝ) : ∀ᵐ ω ∂P, W p θ ω ≤ (N : ℝ) ^ 2 := (hmb p θ).2.mono fun _ hω ↦
    pow_le_pow_left₀ (norm_nonneg _) (hω.trans (by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact_mod_cast Nat.div_le_self N p)) 2
  have hW2_int (p : ℕ) (θ : ℝ) : Integrable (fun ω ↦ (W p θ ω) ^ 2) P :=
    integrable_of_aemeasurable_ae_le ((continuous_pow 2).measurable.comp_aemeasurable (hW_meas p θ))
      (fun _ ↦ sq_nonneg _) (C := (N : ℝ) ^ 4)
      ((hW_bd p θ).mono fun _ hω ↦ (pow_le_pow_left₀ (sq_nonneg _) hω 2).trans_eq (by ring))
  have hprod_int (p : ℕ) (θ₁ θ₂ : ℝ) : Integrable (fun ω ↦ W p θ₁ ω * W p θ₂ ω) P :=
    integrable_of_aemeasurable_ae_le ((hW_meas p θ₁).mul (hW_meas p θ₂))
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (C := (N : ℝ) ^ 4)
      ((hW_bd p θ₁).mp ((hW_bd p θ₂).mono fun _ h₂ h₁ ↦
        (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)))
  have hsum_int (θ₁ θ₂ : ℝ) :
      Integrable (fun ω ↦ ∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω) P :=
    integrable_finsetSum _ fun p _ ↦ hprod_int p θ₁ θ₂
  have hsqrt_int (θ₁ θ₂ : ℝ) :
      Integrable (fun ω ↦ Real.sqrt (∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω)) P :=
    ((integrable_const (1 : ℝ)).add (hsum_int θ₁ θ₂)).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hsum_int θ₁ θ₂).aemeasurable).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        have hnn : 0 ≤ ∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        change Real.sqrt _ ≤ 1 + ∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω
        nlinarith [sq_nonneg (Real.sqrt (∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω) - 1),
          Real.sq_sqrt hnn])
  have hX_int : Integrable X P := by
    rw [show X = _ from funext fun ω ↦ lindebergErr2LB_def (fun m ↦ f m ω) N A η]
    exact (integrable_finsetSum _ fun θ₁ _ ↦
      integrable_finsetSum _ fun θ₂ _ ↦ hsqrt_int θ₁ θ₂).const_mul _
  have hm4 (p : ℕ) (hp : p ∈ roughPrimesLB N) (θ : ℝ) :
      ∫ ω, (W p θ ω) ^ 2 ∂P ≤
        (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    rw [show (fun ω ↦ (W p θ ω) ^ 2) = fun ω ↦ ‖∑ m ∈ Finset.Icc 1 (N / p),
        CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ) * f m ω‖ ^ (2 * (2 : ℝ)) from funext fun ω ↦ by
      dsimp [W]; rw [← pow_mul, show 2 * 2 = 4 from rfl,
        show (2 : ℝ) * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1; congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
    have hexp := lemma_expectation hf (by norm_num : (1 : ℝ) ≤ 2) (N / p)
      (fun m ↦ CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))
    have hceil : 2 * ⌈(2 : ℝ)⌉₊ - 1 = 3 := by
      rw [(Nat.ceil_eq_iff (n := 2) (by decide)).mpr ⟨by norm_num, by norm_num⟩]
    simp_rw [hceil, CircleMethod.norm_stdExp, one_pow, mul_one, divisorTupleCount_def,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hexp
    exact hexp.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_Icc_div_zeta_three_le hp) 2).trans_eq (by ring))
  have hlog2_nn : 0 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
    pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) 2
  have hlog4_nn : 0 ≤ (1 + Real.log (N : ℝ)) ^ 4 :=
    pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) 4
  have hpair_exp (θ₁ θ₂ : ℝ) :
      ∫ ω, Real.sqrt (∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω) ∂P ≤
        2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (3 / 7 : ℝ) := by
    refine (integral_sqrt_le_sqrt_integral
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hsum_int θ₁ θ₂)).trans ?_
    rw [integral_finsetSum _ fun p _ ↦ hprod_int p θ₁ θ₂]
    have hp_prod (p : ℕ) (hp : p ∈ roughPrimesLB N) :
        ∫ ω, W p θ₁ ω * W p θ₂ ω ∂P ≤
          (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      have hle_am : ∫ ω, W p θ₁ ω * W p θ₂ ω ∂P ≤
          ∫ ω, (1 / 2 : ℝ) * ((W p θ₁ ω) ^ 2 + (W p θ₂ ω) ^ 2) ∂P :=
        integral_mono (hprod_int p θ₁ θ₂)
          ((Integrable.add (hW2_int p θ₁) (hW2_int p θ₂)).const_mul (1 / 2 : ℝ))
          fun ω ↦ by nlinarith [sq_nonneg (W p θ₁ ω - W p θ₂ ω)]
      refine hle_am.trans ?_
      rw [integral_const_mul, integral_add (hW2_int p θ₁) (hW2_int p θ₂)]
      linarith [hm4 p hp θ₁, hm4 p hp θ₂]
    have hsum_bd : ∑ p ∈ roughPrimesLB N, ∫ ω, W p θ₁ ω * W p θ₂ ω ∂P ≤
        (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (3 / 7 : ℝ)) ^ 2 := by
      calc ∑ p ∈ roughPrimesLB N, ∫ ω, W p θ₁ ω * W p θ₂ ω ∂P
          ≤ (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 *
              ∑ p ∈ roughPrimesLB N, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hp_prod
        _ ≤ (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * (2 / (N : ℝ) ^ (6 / 7 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_roughPrimesLB_inv_sq_le hN)
              (mul_nonneg (by positivity) hlog4_nn)
        _ ≤ (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (3 / 7 : ℝ)) ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le,
              show (3 / 7 : ℝ) * ((2 : ℕ) : ℝ) = 6 / 7 by norm_num, mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (by nlinarith [sq_nonneg ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)]) (by positivity)
    exact (Real.sqrt_le_sqrt hsum_bd).trans_eq
      (Real.sqrt_sq (div_nonneg (mul_nonneg (by positivity) hlog2_nn) (by positivity)))
  have hcardA_sq : (A.card : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hA_le : (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      dsimp [A]; rw [card_freqSetA]; exact Nat.floor_le (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num)
  have hX_exp : ∫ ω, X ω ∂P ≤ 2 * (1 + Real.log (N : ℝ)) ^ 2 /
      (η ^ 2 * (N : ℝ) ^ (5 / 28 : ℝ)) := by
    rw [show X = _ from funext fun ω ↦ lindebergErr2LB_def (fun m ↦ f m ω) N A η,
      integral_const_mul, integral_finsetSum _ fun θ₁ _ ↦
        integrable_finsetSum _ fun θ₂ _ ↦ hsqrt_int θ₁ θ₂]
    have hdouble : (∑ θ₁ ∈ A, ∫ ω, (∑ θ₂ ∈ A,
          Real.sqrt (∑ p ∈ roughPrimesLB N, W p θ₁ ω * W p θ₂ ω)) ∂P) ≤
        (A.card : ℝ) ^ 2 *
          (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (3 / 7 : ℝ)) :=
      (Finset.sum_le_card_nsmul A _ _ fun θ₁ _ ↦ by
        rw [integral_finsetSum _ fun θ₂ _ ↦ hsqrt_int θ₁ θ₂]
        exact (Finset.sum_le_card_nsmul A _ _ fun θ₂ _ ↦ hpair_exp θ₁ θ₂).trans_eq
          (nsmul_eq_mul _ _)).trans_eq (by rw [nsmul_eq_mul]; ring)
    refine (mul_le_mul_of_nonneg_left
      (hdouble.trans (mul_le_mul_of_nonneg_right hcardA_sq
        (div_nonneg (mul_nonneg (by positivity) hlog2_nn) (by positivity))))
      (by positivity)).trans_eq ?_
    rw [show (N : ℝ) ^ (3 / 7 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (5 / 28 : ℝ) by
      rw [← Real.rpow_add hN_pos]; norm_num]
    field_simp [hN_pos.ne', hη.ne', (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)).ne',
      (Real.rpow_pos_of_pos hN_pos (5 / 28 : ℝ)).ne']
  have hsub_ev : {ω | 1 / Real.log (N : ℝ) <
      lindebergErr2LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η} ⊆
      {ω | 1 / Real.log (N : ℝ) < X ω} := fun ω hω ↦
    hω.trans_le (lindebergErr2LB_mono _ N (tildeFreqSetA_subset f N ω) hη)
  refine (measureReal_mono hsub_ev).trans ((probReal_gt_le_div_of_integrable
    (one_div_pos.mpr hlog_pos)
    (fun ω ↦ by rw [show X ω = _ from lindebergErr2LB_def _ N A η]; positivity) hX_int).trans ?_)
  exact (div_le_div_of_nonneg_right hX_exp (by positivity)).trans_eq
    (by field_simp [hlog_pos.ne', hη.ne', (Real.rpow_pos_of_pos hN_pos (5 / 28 : ℝ)).ne'])

private lemma tendsto_log_pow_div_rpow_zero (d : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) ^ d / (N : ℝ) ^ α) atTop (nhds 0) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ α) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα)
    simpa only [pow_zero, Function.comp_def] using (h0.comp tendsto_natCast_atTop_atTop :
      Tendsto ((fun x : ℝ ↦ (1 : ℝ) / x ^ α) ∘ Nat.cast) atTop (nhds 0))
  · have hβ : 0 < α / (d : ℝ) := div_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ (α / (d : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hβ)
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (α / (d : ℝ))) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
    have hsum : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x ^ (α / (d : ℝ))) atTop (nhds 0) := by
      simpa only [add_div, add_zero] using h1.add h2
    have hpow : Tendsto (fun x : ℝ ↦ ((1 + Real.log x) / x ^ (α / (d : ℝ))) ^ d) atTop (nhds 0) :=
      by simpa [zero_pow hd] using hsum.pow d
    have hev : (fun x : ℝ ↦ ((1 + Real.log x) / x ^ (α / (d : ℝ))) ^ d) =ᶠ[atTop]
        fun x : ℝ ↦ (1 + Real.log x) ^ d / x ^ α := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ _) d, ← Real.rpow_mul hx.le,
        div_mul_cancel₀ α (Nat.cast_ne_zero.mpr hd)]
    exact (hpow.congr' hev).comp tendsto_natCast_atTop_atTop

theorem tendsto_probReal_lindebergErr1LB_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ P.real {ω | 1 / Real.log (N : ℝ) <
      lindebergErr1LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η}) atTop (nhds 0) := by
  have hub : Tendsto (fun N : ℕ ↦ (4 / η ^ 3) *
      ((1 + Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (3 / 56 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 3 / 56)).const_mul
      (4 / η ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub
  filter_upwards [eventually_ge_atTop 4] with N hN4
  refine (probReal_lindebergErr1LB_gt_le hf hN4 hη).trans ?_
  have hle : Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 4 := by
    nlinarith [pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) 3]
  calc 4 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 / (η ^ 3 * (N : ℝ) ^ (3 / 56 : ℝ))
      ≤ 4 * (1 + Real.log (N : ℝ)) ^ 4 / (η ^ 3 * (N : ℝ) ^ (3 / 56 : ℝ)) := by
        rw [mul_assoc 4]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
          (by positivity)
    _ = (4 / η ^ 3) * ((1 + Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (3 / 56 : ℝ)) := by ring

theorem tendsto_probReal_lindebergErr2LB_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ P.real {ω | 1 / Real.log (N : ℝ) <
      lindebergErr2LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) η}) atTop (nhds 0) := by
  have hub : Tendsto (fun N : ℕ ↦ (2 / η ^ 2) *
      ((1 + Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (5 / 28 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 5 / 28)).const_mul
      (2 / η ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub
  filter_upwards [eventually_ge_atTop 4] with N hN4
  refine (probReal_lindebergErr2LB_gt_le hf hN4 hη).trans ?_
  have hle : Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 3 := by
    nlinarith [pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) 2]
  calc 2 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (η ^ 2 * (N : ℝ) ^ (5 / 28 : ℝ))
      ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 / (η ^ 2 * (N : ℝ) ^ (5 / 28 : ℝ)) := by
        rw [mul_assoc 2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
          (by positivity)
    _ = (2 / η ^ 2) * ((1 + Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (5 / 28 : ℝ)) := by ring

end Papers.arxiv_2401_16256
