module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Monotonicity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Convergence of the Iteration Scheme (Theorem 2)

This module proves Theorem 2 (`\label{thrm-exp-conv}`) and Section 3.4 of Aoki, Giovangigli,
Golse, and Kosuge (arXiv:2404.09099):

1. Explicit inner `ζ`-integrals of `K_+(ζ, s, ε) μ(ζ, ε)` and `K_-(ζ, s, ε) μ(ζ, ε)` for both
   escaping (`ε > 0`) and trapped (`W_min < ε < 0`) energies, the algebraic cancellation for
   trapped energies, and the unified upper bound (eqs. (50)–(54)).
2. The density kernel `cK`, the inhomogeneous source term `Nterm`, the contraction factor
   `Upsilon(s)`, and the uniform contraction bound `∫_0^∞ cK(ζ, s) (τ(s)/τ(ζ)) dζ ≤ Upsilon(s)
   ≤ Lrate` (eqs. (43)–(46), (55)–(56)).
3. The weighted `L¹` recurrence for `n - n^k`, the strict base bound `∫_0^∞ n/τ < A ℓ e^{|W_min|}`,
   the weighted `L¹` identity linking `F_± - F_±^k` to `n - n^k`, and Theorem 2 (`thrm_exp_conv`).

All proofs use only standard Lean axioms.

## Main declarations

- `integral_Kplus_mul_μ_of_pos`, `integral_Kminus_mul_μ_of_pos`,
  `integral_Kplus_mul_μ_of_neg`, `integral_Kminus_mul_μ_of_neg`: inner `ζ`-integrals.
- `integral_Ksum_mul_μ_of_neg`, `integral_Ksum_mul_μ_of_pos`, `integral_Ksum_mul_μ_le`:
  trapped cancellation and unified upper bound.
- `cK`, `Nterm`, `Upsilon`, `weighted_cK_le_Upsilon`, `Upsilon_le_Lrate`, `weighted_cK_le_Lrate`:
  density integral operator and uniform contraction estimate.
- `weighted_nLim_sub_nIter_succ_le`, `weighted_nLim_lt`, `weighted_F_diff_eq_weighted_n_diff`,
  `weighted_F_diff_eq_weighted_n_diff_real`, `thrm_exp_conv`: Theorem 2.
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

/-! ### Private measurability and integrability helpers -/

private lemma measurable_indicator_of_continuousOn {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  classical
  intro U hU
  have hpre : S.indicator f ⁻¹' U =
      ((↑) : S → ℝ) '' ((S.domRestrict f) ⁻¹' U) ∪
        (Sᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff,
      Subtype.exists, domRestrict_apply, exists_and_right, exists_eq_right]
    by_cases hx : x ∈ S
    · simp [hx]
    · split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hU)
  · split_ifs
    · exact hS.compl.inter MeasurableSet.univ
    · simp

private noncomputable def W0 (P : Potential) : ℝ → ℝ := (Ioi 0).indicator P.W
private noncomputable def τ0 (R : RelaxationTime) : ℝ → ℝ := (Ici 0).indicator R.τ

private lemma measurable_W0 (P : Potential) : Measurable (W0 P) :=
  measurable_indicator_of_continuousOn measurableSet_Ioi P.continuousOn_W

private lemma measurable_τ0 (R : RelaxationTime) : Measurable (τ0 R) :=
  measurable_indicator_of_continuousOn measurableSet_Ici R.continuousOn_τ

private noncomputable def μ0 (P : Potential) (R : RelaxationTime) (s ε : ℝ) : ℝ :=
  if 0 < s then (τ0 R s * Real.sqrt (2 * (ε - W0 P s)))⁻¹ else 0

private lemma μ0_eq_μ (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    μ0 P R s ε = μ P R s ε := by
  simp only [μ0, hs, ↓reduceIte, τ0, W0, indicator_of_mem (mem_Ici.mpr hs.le),
    indicator_of_mem (mem_Ioi.mpr hs), μ_def]

private lemma measurable_μ0 (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ => μ0 P R p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((((measurable_τ0 R).comp measurable_fst).mul
      (((measurable_snd.sub ((measurable_W0 P).comp measurable_fst)).const_mul 2).sqrt)).inv)
    measurable_const

private lemma measurable_θInf_ζa (P : Potential) (R : RelaxationTime) :
    Measurable (fun ε : ℝ => if P.WMin ≤ ε then θInf P R (P.ζa ε) ε else 0) := by
  have hrew : (fun ε : ℝ => if P.WMin ≤ ε then θInf P R (P.ζa ε) ε else 0) =
      fun ε => if P.WMin ≤ ε then
        Real.exp (-(∫ s : ℝ, if P.ζa ε < s then μ0 P R s ε else 0)) else 0 := by
    ext ε
    split_ifs with hε
    · rw [θInf_def]
      congr 2
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext s; simp only [indicator_apply, mem_Ioi]
      split_ifs with hs
      · exact (μ0_eq_μ P R (lt_trans (P.ζa_pos hε) hs) ε).symm
      · rfl
    · rfl
  rw [hrew]
  have hinner : Measurable (fun ε : ℝ => ∫ s : ℝ, if P.ζa ε < s then μ0 P R s ε else 0) :=
    (Measurable.ite (measurableSet_lt (P.measurable_ζa.comp measurable_fst) measurable_snd)
      ((measurable_μ0 P R).comp (measurable_snd.prodMk measurable_fst))
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.continuous_exp.measurable.comp hinner.neg) measurable_const

private lemma integrableOn_θ_right_mul_μ_Ioi (P : Potential) (R : RelaxationTime) {ε a : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := by
  have hpos_s : ∀ s ∈ Ioi a, 0 < s ∧ P.W s < ε := fun s hs => by
    have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs
    have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
    exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩
  have hcont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := fun s hs =>
    ((hasDerivAt_θ_right P R (hpos_s s hs).1 (hpos_s s hs).2
      (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hs.le))).continuousAt.mul
      (continuousAt_μ P R (hpos_s s hs).1 (hpos_s s hs).2)).continuousWithinAt
  refine ((integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have ha_nn : 0 ≤ a := le_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le).le ha
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos_s s hs).1.le
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.le ha_nn)

private lemma integrableOn_θ_left_mul_μ_Ioo (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (ha_nn : 0 ≤ a) (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    IntegrableOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) := by
  have hcont_θ : ContinuousOn (fun s => θ P R s b ε) (Ioo a b) := by
    have := continuousOn_θ_left P R hint; rw [uIcc_of_le hab] at this
    exact this.mono Ioo_subset_Icc_self
  have hcont : ContinuousOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) :=
    hcont_θ.mul (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (le_trans ha_nn hs.1.le)
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.2.le (le_trans ha_nn hs.1.le))

private lemma integrableOn_θ_right_mul_μ_Ioo (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (ha_nn : 0 ≤ a) (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) := by
  have hcont_θ : ContinuousOn (fun s => θ P R a s ε) (Ioo a b) := by
    have := continuousOn_θ_right P R hint; rw [uIcc_of_le hab] at this
    exact this.mono Ioo_subset_Icc_self
  have hcont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) :=
    hcont_θ.mul (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (le_trans ha_nn hs.1.le)
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.1.le ha_nn)

private lemma integrableOn_indicator_subset {f : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ B) (hf : IntegrableOn f A) :
    IntegrableOn (A.indicator f) B := by
  rw [IntegrableOn, integrable_indicator_iff hA, IntegrableOn,
    Measure.restrict_restrict hA, inter_eq_self_of_subset_left hsub]
  exact hf

private lemma setIntegral_indicator_subset {f : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ B) :
    ∫ s in B, A.indicator f s = ∫ s in A, f s := by
  rw [setIntegral_indicator hA, inter_eq_self_of_subset_right hsub]

private lemma pos_in_Ioo (P : Potential) {ε a b : ℝ} (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε := fun s hs => by
  have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
  exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩

private lemma trapped_pos_in_Ioo (P : Potential) {ε a b : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (ha : P.ζa ε ≤ a) (hb : b ≤ P.ζb ε) :
    ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε := fun s hs => by
  have hs1 : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs_pos : 0 < s := lt_trans (P.ζa_pos hε_lo.le) hs1
  exact ⟨hs_pos, (P.W_lt_iff_mem_Ioo hs_pos hε_lo hε_hi).mpr ⟨hs1, lt_of_lt_of_le hs.2 hb⟩⟩

private lemma Kplus_eq_zero_of_not_W_lt (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hs : 0 < s) (hW : ¬ P.W s < ε) :
    Kplus P R ζ s ε = 0 := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · rw [Kplus_of_pos P R h1.1 h1.2]
    have hsa : ¬ P.ζa ε < s := fun h => hW ((P.W_lt_iff_ζa_lt hs h1.1.le).mpr h)
    simp [hsa]
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · rw [Kplus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
      have hmem : ¬ (P.ζa ε < s ∧ s < P.ζb ε) :=
        fun h => hW ((P.W_lt_iff_mem_Ioo hs h2.1 h2.2.1).mpr h)
      have hmem' : ¬ (P.ζa ε < s ∧ s < ζ) :=
        fun h => hmem ⟨h.1, lt_of_lt_of_le h.2 h2.2.2.2⟩
      simp [hmem, hmem']
    · simp only [Kplus_def, h1, h2, ↓reduceIte]

private lemma Kminus_eq_zero_of_not_W_lt (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hs : 0 < s) (hW : ¬ P.W s < ε) :
    Kminus P R ζ s ε = 0 := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · rw [Kminus_of_pos P R h1.1 h1.2]
    have hzs : ¬ ζ < s := fun h =>
      hW ((P.W_lt_iff_ζa_lt hs h1.1.le).mpr (lt_of_le_of_lt h1.2 h))
    simp [hzs]
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · rw [Kminus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
      have hmem : ¬ (P.ζa ε < s ∧ s < P.ζb ε) :=
        fun h => hW ((P.W_lt_iff_mem_Ioo hs h2.1 h2.2.1).mpr h)
      have hmem' : ¬ (ζ < s ∧ s < P.ζb ε) :=
        fun h => hmem ⟨lt_of_le_of_lt h2.2.2.1 h.1, h.2⟩
      simp [hmem, hmem']
    · simp only [Kminus_def, h1, h2, ↓reduceIte]

/-! ### Section 1: Inner `ζ`-integrals (Section 3.4.1, eqs. (50)–(54)) -/

private lemma Kplus_mul_μ_of_pos_int (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε : 0 < ε) (hs : P.ζa ε < s) :
    IntegrableOn (fun ζ => Kplus P R ζ s ε * μ P R ζ ε) (Ioi (P.ζa ε)) ∧
    ∫ ζ in Ioi (P.ζa ε), Kplus P R ζ s ε * μ P R ζ ε =
      ((1 - θInf P R (P.ζa ε) ε) * θ P R (P.ζa ε) s ε + (1 - θInf P R s ε)) * μ P R s ε := by
  let f1 : ℝ → ℝ := fun ζ =>
    (θ P R (P.ζa ε) ζ ε * μ P R ζ ε) * (θ P R (P.ζa ε) s ε * μ P R s ε)
  let f2 : ℝ → ℝ := (Ioi s).indicator (fun ζ => (θ P R s ζ ε * μ P R ζ ε) * μ P R s ε)
  have hcongr : EqOn (fun ζ => Kplus P R ζ s ε * μ P R ζ ε) (fun ζ => f1 ζ + f2 ζ)
      (Ioi (P.ζa ε)) := fun ζ hζ => by
    dsimp only
    rw [Kplus_of_pos P R hε (mem_Ioi.mp hζ).le]
    simp only [f1, f2, hs, true_and, ↓reduceIte, indicator_apply, mem_Ioi]
    split_ifs <;> ring
  have h1 : IntegrableOn f1 (Ioi (P.ζa ε)) :=
    (integrableOn_θ_right_mul_μ_Ioi P R hε le_rfl).mul_const _
  have h2 : IntegrableOn f2 (Ioi (P.ζa ε)) :=
    integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi hs.le)
      ((integrableOn_θ_right_mul_μ_Ioi P R hε hs.le).mul_const _)
  refine ⟨(h1.add h2).congr_fun (fun ζ hζ => (hcongr hζ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2]
  simp only [f1, f2]
  rw [setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi hs.le),
    integral_mul_const, integral_mul_const,
    integral_Ioi_θ_right_mul_μ P R hε le_rfl, integral_Ioi_θ_right_mul_μ P R hε hs.le]
  ring

private lemma Kminus_mul_μ_of_pos_int (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε : 0 < ε) (hs : P.ζa ε < s) :
    IntegrableOn (fun ζ => Kminus P R ζ s ε * μ P R ζ ε) (Ioi (P.ζa ε)) ∧
    ∫ ζ in Ioi (P.ζa ε), Kminus P R ζ s ε * μ P R ζ ε =
      (1 - θ P R (P.ζa ε) s ε) * μ P R s ε := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  let f : ℝ → ℝ := (Ioo (P.ζa ε) s).indicator (fun ζ => (θ P R ζ s ε * μ P R ζ ε) * μ P R s ε)
  have hcongr : EqOn (fun ζ => Kminus P R ζ s ε * μ P R ζ ε) f (Ioi (P.ζa ε)) := fun ζ hζ => by
    dsimp only
    have hζa : P.ζa ε < ζ := mem_Ioi.mp hζ
    rw [Kminus_of_pos P R hε hζa.le]
    simp only [f, indicator_apply, mem_Ioo, hζa, true_and]
    split_ifs <;> ring
  have h1 : IntegrableOn f (Ioi (P.ζa ε)) :=
    integrableOn_indicator_subset measurableSet_Ioo (fun _ h => h.1)
      ((integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hs.le (pos_in_Ioo P hε le_rfl)
        (intervalIntegrable_μ_of_pos P R hε le_rfl hs.le)).mul_const _)
  refine ⟨h1.congr_fun (fun ζ hζ => (hcongr hζ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  simp only [f]
  rw [setIntegral_indicator_subset measurableSet_Ioo (fun _ h => h.1), integral_mul_const,
    integral_θ_left_mul_μ P R hs.le (pos_in_Ioo P hε le_rfl)
      (intervalIntegrable_μ_of_pos P R hε le_rfl hs.le)]

/-- Inner `ζ`-integral of `K_+ μ` for escaping energies `ε > 0`, `s > ζ_a(ε)` (eq. (50a)). -/
lemma integral_Kplus_mul_μ_of_pos (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε : 0 < ε) (hs : P.ζa ε < s) :
    ∫ ζ in Ioi (P.ζa ε), Kplus P R ζ s ε * μ P R ζ ε =
      ((1 - θInf P R (P.ζa ε) ε) * θ P R (P.ζa ε) s ε + (1 - θInf P R s ε)) * μ P R s ε :=
  (Kplus_mul_μ_of_pos_int P R hε hs).2

/-- Inner `ζ`-integral of `K_- μ` for escaping energies `ε > 0`, `s > ζ_a(ε)` (eq. (50b)). -/
lemma integral_Kminus_mul_μ_of_pos (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε : 0 < ε) (hs : P.ζa ε < s) :
    ∫ ζ in Ioi (P.ζa ε), Kminus P R ζ s ε * μ P R ζ ε =
      (1 - θ P R (P.ζa ε) s ε) * μ P R s ε :=
  (Kminus_mul_μ_of_pos_int P R hε hs).2

private lemma Kplus_mul_μ_of_neg_int (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hs1 : P.ζa ε < s) (hs2 : s < P.ζb ε) :
    IntegrableOn (fun ζ => Kplus P R ζ s ε * μ P R ζ ε) (Ioo (P.ζa ε) (P.ζb ε)) ∧
    ∫ ζ in Ioo (P.ζa ε) (P.ζb ε), Kplus P R ζ s ε * μ P R ζ ε =
      ((1 - θ P R s (P.ζb ε) ε) +
        (1 - θ P R (P.ζa ε) (P.ζb ε) ε) *
          ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) / θDenom P R ε)) * μ P R s ε := by
  have ha_pos := P.ζa_pos hε_lo.le
  have hs_pos := lt_trans ha_pos hs1
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  have hsub : Ioo s (P.ζb ε) ⊆ Ioo (P.ζa ε) (P.ζb ε) := fun _ h => ⟨lt_trans hs1 h.1, h.2⟩
  let c : ℝ := ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε) / θDenom P R ε
  let f1 : ℝ → ℝ := fun ζ => (θ P R (P.ζa ε) ζ ε * μ P R ζ ε) * c
  let f2 : ℝ → ℝ := (Ioo s (P.ζb ε)).indicator (fun ζ => (θ P R s ζ ε * μ P R ζ ε) * μ P R s ε)
  have hcongr : EqOn (fun ζ => Kplus P R ζ s ε * μ P R ζ ε) (fun ζ => f1 ζ + f2 ζ)
      (Ioo (P.ζa ε) (P.ζb ε)) := fun ζ hζ => by
    dsimp only
    rw [Kplus_of_neg P R hε_lo hε_hi hζ.1.le hζ.2.le]
    simp only [f1, f2, c, hs1, hs2, true_and, ↓reduceIte, indicator_apply, mem_Ioo, hζ.2, and_true]
    split_ifs <;> ring
  have hμ1 := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
  have hμ2 := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hs1.le, hs2.le⟩ ⟨hlt.le, le_rfl⟩
  have h1 : IntegrableOn f1 (Ioo (P.ζa ε) (P.ζb ε)) :=
    (integrableOn_θ_right_mul_μ_Ioo P R ha_pos.le hlt.le
      (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl) hμ1).mul_const _
  have h2 : IntegrableOn f2 (Ioo (P.ζa ε) (P.ζb ε)) :=
    integrableOn_indicator_subset measurableSet_Ioo hsub
      ((integrableOn_θ_right_mul_μ_Ioo P R hs_pos.le hs2.le
        (trapped_pos_in_Ioo P hε_lo hε_hi hs1.le le_rfl) hμ2).mul_const _)
  refine ⟨(h1.add h2).congr_fun (fun ζ hζ => (hcongr hζ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add h1 h2]
  simp only [f1, f2, c]
  rw [setIntegral_indicator_subset measurableSet_Ioo hsub, integral_mul_const, integral_mul_const,
    integral_θ_right_mul_μ P R hlt.le (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl) hμ1,
    integral_θ_right_mul_μ P R hs2.le (trapped_pos_in_Ioo P hε_lo hε_hi hs1.le le_rfl) hμ2]
  ring

private lemma Kminus_mul_μ_of_neg_int (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hs1 : P.ζa ε < s) (hs2 : s < P.ζb ε) :
    IntegrableOn (fun ζ => Kminus P R ζ s ε * μ P R ζ ε) (Ioo (P.ζa ε) (P.ζb ε)) ∧
    ∫ ζ in Ioo (P.ζa ε) (P.ζb ε), Kminus P R ζ s ε * μ P R ζ ε =
      ((1 - θ P R (P.ζa ε) s ε) +
        (1 - θ P R (P.ζa ε) (P.ζb ε) ε) *
          ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) / θDenom P R ε)) * μ P R s ε := by
  have ha_pos := P.ζa_pos hε_lo.le
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  have hsub : Ioo (P.ζa ε) s ⊆ Ioo (P.ζa ε) (P.ζb ε) := fun _ h => ⟨h.1, lt_trans h.2 hs2⟩
  let c : ℝ := ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε) / θDenom P R ε
  let f1 : ℝ → ℝ := (Ioo (P.ζa ε) s).indicator (fun ζ => (θ P R ζ s ε * μ P R ζ ε) * μ P R s ε)
  let f2 : ℝ → ℝ := fun ζ => (θ P R ζ (P.ζb ε) ε * μ P R ζ ε) * c
  have hcongr : EqOn (fun ζ => Kminus P R ζ s ε * μ P R ζ ε) (fun ζ => f1 ζ + f2 ζ)
      (Ioo (P.ζa ε) (P.ζb ε)) := fun ζ hζ => by
    dsimp only
    rw [Kminus_of_neg P R hε_lo hε_hi hζ.1.le hζ.2.le]
    simp only [f1, f2, c, hs1, hs2, and_self, and_true, true_and, ↓reduceIte, indicator_apply,
      mem_Ioo, hζ.1]
    split_ifs <;> ring
  have hμ1 := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hs1.le, hs2.le⟩
  have hμ2 := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
  have h1 : IntegrableOn f1 (Ioo (P.ζa ε) (P.ζb ε)) :=
    integrableOn_indicator_subset measurableSet_Ioo hsub
      ((integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hs1.le
        (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl hs2.le) hμ1).mul_const _)
  have h2 : IntegrableOn f2 (Ioo (P.ζa ε) (P.ζb ε)) :=
    (integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hlt.le
      (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl) hμ2).mul_const _
  refine ⟨(h1.add h2).congr_fun (fun ζ hζ => (hcongr hζ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add h1 h2]
  simp only [f1, f2, c]
  rw [setIntegral_indicator_subset measurableSet_Ioo hsub, integral_mul_const, integral_mul_const,
    integral_θ_left_mul_μ P R hs1.le (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl hs2.le)
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hs1.le, hs2.le⟩),
    integral_θ_left_mul_μ P R hlt.le (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl)
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)]
  ring

/-- Inner `ζ`-integral of `K_+ μ` for trapped energies `W_min < ε < 0`,
`ζ_a(ε) < s < ζ_b(ε)` (eq. (51a)). -/
lemma integral_Kplus_mul_μ_of_neg (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hs1 : P.ζa ε < s) (hs2 : s < P.ζb ε) :
    ∫ ζ in Ioo (P.ζa ε) (P.ζb ε), Kplus P R ζ s ε * μ P R ζ ε =
      ((1 - θ P R s (P.ζb ε) ε) +
        (1 - θ P R (P.ζa ε) (P.ζb ε) ε) *
          ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) / θDenom P R ε)) * μ P R s ε :=
  (Kplus_mul_μ_of_neg_int P R hε_lo hε_hi hs1 hs2).2

/-- Inner `ζ`-integral of `K_- μ` for trapped energies `W_min < ε < 0`,
`ζ_a(ε) < s < ζ_b(ε)` (eq. (51b)). -/
lemma integral_Kminus_mul_μ_of_neg (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hs1 : P.ζa ε < s) (hs2 : s < P.ζb ε) :
    ∫ ζ in Ioo (P.ζa ε) (P.ζb ε), Kminus P R ζ s ε * μ P R ζ ε =
      ((1 - θ P R (P.ζa ε) s ε) +
        (1 - θ P R (P.ζa ε) (P.ζb ε) ε) *
          ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) / θDenom P R ε)) * μ P R s ε :=
  (Kminus_mul_μ_of_neg_int P R hε_lo hε_hi hs1 hs2).2

private lemma Ksum_mul_μ_ae_eq_indicator_pos (P : Potential) (R : RelaxationTime)
    {s ε : ℝ} (hε : 0 < ε) :
    (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioi (P.ζa ε)).indicator (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) := by
  have hne : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), ζ ≠ P.ζa ε :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hne] with ζ hζ
  simp only [indicator_apply, mem_Ioi]
  split_ifs with hgt
  · rfl
  · have hlt : ζ < P.ζa ε := lt_of_le_of_ne (not_lt.mp hgt) hζ
    have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.2 hlt
    have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) :=
      fun h => not_lt.mpr hε.le h.2.1
    simp [Kplus_def, Kminus_def, hnot1, hnot2]

private lemma Ksum_mul_μ_ae_eq_indicator_neg (P : Potential) (R : RelaxationTime)
    {s ε : ℝ} (hε_hi : ε < 0) :
    (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (P.ζa ε) (P.ζb ε)).indicator
        (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) := by
  have hne1 : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), ζ ≠ P.ζa ε :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hne2 : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), ζ ≠ P.ζb ε :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hne1, hne2] with ζ hζ1 hζ2
  simp only [indicator_apply, mem_Ioo]
  split_ifs with hmem
  · rfl
  · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hε_hi
    have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h =>
      hmem ⟨lt_of_le_of_ne h.2.2.1 (Ne.symm hζ1), lt_of_le_of_ne h.2.2.2 hζ2⟩
    simp [Kplus_def, Kminus_def, hnot1, hnot2]

/-- Algebraic cancellation for trapped energies `W_min < ε < 0`, `ζ_a(ε) < s < ζ_b(ε)`:
`∫_0^∞ (K_+ + K_-) μ(ζ, ε) dζ = 2 μ(s, ε)`. -/
lemma integral_Ksum_mul_μ_of_neg (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hs1 : P.ζa ε < s) (hs2 : s < P.ζb ε) :
    ∫ ζ in Ioi (0 : ℝ), (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε = 2 * μ P R s ε := by
  have ha_pos := P.ζa_pos hε_lo.le
  rw [integral_congr_ae (Ksum_mul_μ_ae_eq_indicator_neg P R hε_hi),
    setIntegral_indicator_subset measurableSet_Ioo (fun _ h => lt_trans ha_pos h.1)]
  have hrew : (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) =
      fun ζ => Kplus P R ζ s ε * μ P R ζ ε + Kminus P R ζ s ε * μ P R ζ ε := by
    ext ζ; ring
  rw [hrew, integral_add (Kplus_mul_μ_of_neg_int P R hε_lo hε_hi hs1 hs2).1
    (Kminus_mul_μ_of_neg_int P R hε_lo hε_hi hs1 hs2).1,
    integral_Kplus_mul_μ_of_neg P R hε_lo hε_hi hs1 hs2,
    integral_Kminus_mul_μ_of_neg P R hε_lo hε_hi hs1 hs2]
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  set X : ℝ := θ P R s (P.ζa ε) ε
  set Λ : ℝ := θ P R (P.ζb ε) (P.ζa ε) ε
  have hX_pos : 0 < X := θ_pos P R s (P.ζa ε) ε
  have hΛ_gt : 1 < Λ := θ_gt_one_of_neg P R hε_lo hε_hi le_rfl le_rfl hlt
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt
  have h1 : θ P R (P.ζa ε) s ε = X⁻¹ := θ_swap P R s (P.ζa ε) ε
  have h2 : θ P R (P.ζa ε) (P.ζb ε) ε = Λ⁻¹ := θ_swap P R (P.ζb ε) (P.ζa ε) ε
  have h3 : θ P R (P.ζb ε) s ε = Λ * X⁻¹ := by
    rw [← h1]
    exact (θ_mul_θ P R
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩)
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hs1.le, hs2.le⟩)).symm
  have h4 : θ P R s (P.ζb ε) ε = X * Λ⁻¹ := by
    rw [← h2]
    exact (θ_mul_θ P R
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hs1.le, hs2.le⟩ ⟨le_rfl, hlt.le⟩)
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)).symm
  have hden : θDenom P R ε = Λ - Λ⁻¹ := by rw [θDenom_def, h2]
  have hΛsq : Λ ^ 2 - 1 ≠ 0 := by nlinarith
  rw [h1, h2, h3, h4, hden]
  have halg : (1 - X * Λ⁻¹ + (1 - Λ⁻¹) * ((X * Λ⁻¹ + Λ * X⁻¹) / (Λ - Λ⁻¹))) +
      (1 - X⁻¹ + (1 - Λ⁻¹) * ((X + X⁻¹) / (Λ - Λ⁻¹))) = 2 := by
    have hden' : Λ - Λ⁻¹ = (Λ ^ 2 - 1) / Λ := by field_simp [hΛ_pos.ne']
    rw [hden']
    field_simp [hX_pos.ne', hΛ_pos.ne', hΛsq]
    ring
  linear_combination μ P R s ε * halg

/-- Escaping-energy `ζ`-integral identity (eq. (53)): for `ε > 0` and `ζ_a(ε) < s`,
`∫_0^∞ (K_+ + K_-) μ(ζ, ε) dζ = (2 - θ(ζ_a, ∞) θ(ζ_a, s) - θ(s, ∞)) μ(s, ε)`. -/
lemma integral_Ksum_mul_μ_of_pos (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hε : 0 < ε) (hs : P.ζa ε < s) :
    ∫ ζ in Ioi (0 : ℝ), (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε =
      (2 - θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε - θInf P R s ε) * μ P R s ε := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  rw [integral_congr_ae (Ksum_mul_μ_ae_eq_indicator_pos P R hε),
    setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi ha_pos.le)]
  have hrew : (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) =
      fun ζ => Kplus P R ζ s ε * μ P R ζ ε + Kminus P R ζ s ε * μ P R ζ ε := by
    ext ζ; ring
  rw [hrew, integral_add (Kplus_mul_μ_of_pos_int P R hε hs).1 (Kminus_mul_μ_of_pos_int P R hε hs).1,
    integral_Kplus_mul_μ_of_pos P R hε hs, integral_Kminus_mul_μ_of_pos P R hε hs]
  ring

private lemma integrableOn_Ksum_mul_μ (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hs : 0 < s) (hε : ε ≠ 0) :
    IntegrableOn (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) (Ioi 0) := by
  by_cases hW : P.W s < ε
  · have hrew : (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) =
        fun ζ => Kplus P R ζ s ε * μ P R ζ ε + Kminus P R ζ s ε * μ P R ζ ε := by
      ext ζ; ring
    rcases lt_or_gt_of_ne hε with hneg | hpos
    · have hε_lo : P.WMin < ε := lt_of_le_of_lt (P.WMin_le hs) hW
      have hmem := (P.W_lt_iff_mem_Ioo hs hε_lo hneg).mp hW
      have ha_pos := P.ζa_pos hε_lo.le
      have hsum : IntegrableOn (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε)
          (Ioo (P.ζa ε) (P.ζb ε)) := by
        rw [hrew]
        exact (Kplus_mul_μ_of_neg_int P R hε_lo hneg hmem.1 hmem.2).1.add
          (Kminus_mul_μ_of_neg_int P R hε_lo hneg hmem.1 hmem.2).1
      exact (integrableOn_indicator_subset measurableSet_Ioo (fun _ h => lt_trans ha_pos h.1)
        hsum).congr (Ksum_mul_μ_ae_eq_indicator_neg P R hneg).symm
    · have hsa := (P.W_lt_iff_ζa_lt hs hpos.le).mp hW
      have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hpos).le
      have hsum : IntegrableOn (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε)
          (Ioi (P.ζa ε)) := by
        rw [hrew]
        exact (Kplus_mul_μ_of_pos_int P R hpos hsa).1.add (Kminus_mul_μ_of_pos_int P R hpos hsa).1
      exact (integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi ha_pos.le)
        hsum).congr (Ksum_mul_μ_ae_eq_indicator_pos P R hpos).symm
  · have hzero : (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) = fun _ => 0 := by
      ext ζ; rw [Kplus_eq_zero_of_not_W_lt P R hs hW, Kminus_eq_zero_of_not_W_lt P R hs hW]; simp
    rw [hzero]; exact integrableOn_zero

/-- Unified upper bound (eq. (54)): for `s > 0` and `ε ≠ 0`,
`∫_0^∞ (K_+ + K_-) μ(ζ, ε) dζ ≤ 2 μ(s, ε) 1_{W(s) < ε} (1 - 1_{ε > 0} θ(ζ_a(ε), ∞; ε))`. -/
lemma integral_Ksum_mul_μ_le (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hs : 0 < s) (hε : ε ≠ 0) :
    ∫ ζ in Ioi (0 : ℝ), (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε ≤
      if P.W s < ε then
        2 * μ P R s ε * (1 - if 0 < ε then θInf P R (P.ζa ε) ε else 0)
      else 0 := by
  split_ifs with hW hpos
  · have hsa : P.ζa ε < s := (P.W_lt_iff_ζa_lt hs hpos.le).mp hW
    rw [integral_Ksum_mul_μ_of_pos P R hpos hsa]
    set L : ℝ := θInf P R (P.ζa ε) ε
    set Z : ℝ := θInf P R s ε
    have hZ_pos : 0 < Z := θInf_pos P R s ε
    have hθ : θ P R (P.ζa ε) s ε = L / Z :=
      eq_div_of_mul_eq hZ_pos.ne' (θ_mul_θInf P R hpos le_rfl hsa.le)
    have hineq : 2 - L * θ P R (P.ζa ε) s ε - Z ≤ 2 * (1 - L) := by
      rw [hθ]
      have hsq : 0 ≤ (Z - L) ^ 2 / Z := div_nonneg (sq_nonneg _) hZ_pos.le
      have hdiff : 2 * (1 - L) - (2 - L * (L / Z) - Z) = (Z - L) ^ 2 / Z := by
        field_simp [hZ_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hineq (μ_nonneg P R (ε := ε) hs.le)
    linarith
  · have hneg : ε < 0 := lt_of_le_of_ne (not_lt.mp hpos) hε
    have hε_lo : P.WMin < ε := lt_of_le_of_lt (P.WMin_le hs) hW
    have hmem := (P.W_lt_iff_mem_Ioo hs hε_lo hneg).mp hW
    rw [integral_Ksum_mul_μ_of_neg P R hε_lo hneg hmem.1 hmem.2]
    ring_nf; exact le_rfl
  · have hzero : (fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε) = fun _ => 0 := by
      ext ζ; rw [Kplus_eq_zero_of_not_W_lt P R hs hW, Kminus_eq_zero_of_not_W_lt P R hs hW]; simp
    rw [hzero, integral_zero]

/-! ### Section 2: Density kernel `cK`, source `Nterm`, and contraction bound `Υ(s) ≤ 𝓛` -/

/-- Density integral kernel `𝒦(ζ, s)` from eq. (44). -/
noncomputable def cK (P : Potential) (R : RelaxationTime) (ζ s : ℝ) : ℝ :=
  R.τ ζ * ∫ ε in Ioi (P.W ζ),
    (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε

lemma cK_def (P : Potential) (R : RelaxationTime) (ζ s : ℝ) :
    cK P R ζ s = R.τ ζ * ∫ ε in Ioi (P.W ζ),
      (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε := by
  rw [cK]

/-- Inhomogeneous source term `N(ζ)` from eq. (45). -/
noncomputable def Nterm (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  R.τ ζ * ∫ ε in Ioi (P.W ζ),
    (if 0 < ε ∧ P.ζa ε ≤ ζ then
      (θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε + θInf P R ζ ε) *
        Finf (-Real.sqrt (2 * ε)) * μ P R ζ ε
    else 0)

lemma Nterm_def (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ : ℝ) :
    Nterm P R Finf ζ = R.τ ζ * ∫ ε in Ioi (P.W ζ),
      (if 0 < ε ∧ P.ζa ε ≤ ζ then
        (θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε + θInf P R ζ ε) *
          Finf (-Real.sqrt (2 * ε)) * μ P R ζ ε
      else 0) := by
  rw [Nterm]

/-- Position-dependent contraction upper bound `Υ(s)` from eq. (55). -/
noncomputable def Upsilon (P : Potential) (R : RelaxationTime) (s : ℝ) : ℝ :=
  1 - 2 * ∫ ε in Ioi (max (P.W s) 0),
    θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε

lemma Upsilon_def (P : Potential) (R : RelaxationTime) (s : ℝ) :
    Upsilon P R s = 1 - 2 * ∫ ε in Ioi (max (P.W s) 0),
      θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε := by
  rw [Upsilon]

private lemma energyMaxwellian_mul_τ_mul_μ (P : Potential) (R : RelaxationTime)
    {s ε : ℝ} (hs : 0 < s) :
    energyMaxwellian P s ε * R.τ s * μ P R s ε =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (P.W s)) *
        (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W s))) := by
  rw [energyMaxwellian_def, μ_def, mul_inv]
  have hτ : R.τ s ≠ 0 := (R.τ_pos hs.le).ne'
  have hexp : Real.exp (-ε + P.W s) = Real.exp (P.W s) * Real.exp (-ε) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, div_eq_mul_inv]
  field_simp [hτ]

private lemma integrableOn_energyMaxwellian_mul_τ_mul_μ (P : Potential) (R : RelaxationTime)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ε => energyMaxwellian P s ε * R.τ s * μ P R s ε) (Ioi (P.W s)) := by
  have hfun : (fun ε => energyMaxwellian P s ε * R.τ s * μ P R s ε) =
      fun ε => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (P.W s)) *
        (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W s))) :=
    funext fun ε => energyMaxwellian_mul_τ_mul_μ P R hs
  rw [hfun]
  exact (integrableOn_exp_neg_div_sqrt_shift (P.W s)).const_mul _

private lemma two_mul_integral_energyMaxwellian_mul_τ_mul_μ (P : Potential) (R : RelaxationTime)
    {s : ℝ} (hs : 0 < s) :
    2 * ∫ ε in Ioi (P.W s), energyMaxwellian P s ε * R.τ s * μ P R s ε = 1 := by
  have hfun : (fun ε => energyMaxwellian P s ε * R.τ s * μ P R s ε) =
      fun ε => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (P.W s)) *
        (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W s))) :=
    funext fun ε => energyMaxwellian_mul_τ_mul_μ P R hs
  rw [hfun, integral_const_mul, integral_exp_neg_div_sqrt_shift (P.W s),
    Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (P.W s) * Real.exp (-P.W s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 2 * ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (P.W s) *
          (Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-P.W s)))
      = (2 * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi / Real.sqrt 2)) *
          (Real.exp (P.W s) * Real.exp (-P.W s)) := by ring
    _ = 1 := by rw [hexp, mul_one]; field_simp [h2_ne, hpi_ne]; linarith [hsq2]

private lemma integrableOn_θInf_mul_energyMaxwellian_mul_τ_mul_μ (P : Potential)
    (R : RelaxationTime) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun ε => θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε)
      (Ioi (max (P.W s) 0)) := by
  have hdom : IntegrableOn (fun ε => energyMaxwellian P s ε * R.τ s * μ P R s ε)
      (Ioi (max (P.W s) 0)) :=
    (integrableOn_energyMaxwellian_mul_τ_mul_μ P R hs).mono_set (Ioi_subset_Ioi (le_max_left _ _))
  have hM : Measurable (fun ε => energyMaxwellian P s ε) := by
    have h : (fun ε => energyMaxwellian P s ε) =
        fun ε => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s) :=
      funext fun ε => energyMaxwellian_def P s ε
    rw [h]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_id.neg.add measurable_const))
  have hmeas_f : Measurable (fun ε => (if P.WMin ≤ ε then θInf P R (P.ζa ε) ε else 0) *
      (energyMaxwellian P s ε * R.τ s * μ0 P R s ε)) :=
    (measurable_θInf_ζa P R).mul ((hM.mul measurable_const).mul
      ((measurable_μ0 P R).comp (measurable_const.prodMk measurable_id)))
  have hae_eq : (fun ε => (if P.WMin ≤ ε then θInf P R (P.ζa ε) ε else 0) *
      (energyMaxwellian P s ε * R.τ s * μ0 P R s ε)) =ᵐ[volume.restrict (Ioi (max (P.W s) 0))]
      (fun ε => θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    have hε_pos : 0 < ε := lt_of_le_of_lt (le_max_right _ _) hε
    have hε_lo : P.WMin ≤ ε := (lt_trans P.WMin_neg' hε_pos).le
    rw [ite_eq_left_iff.mpr (fun h => absurd hε_lo h), μ0_eq_μ P R hs ε]; ring
  refine hdom.mono' (hmeas_f.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
  have hε_pos : 0 < ε := lt_of_le_of_lt (le_max_right _ _) hε
  have hrest_nn : 0 ≤ energyMaxwellian P s ε * R.τ s * μ P R s ε :=
    mul_nonneg (mul_nonneg (energyMaxwellian_pos P s ε).le (R.τ_pos hs.le).le) (μ_nonneg P R hs.le)
  have hrew : θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε =
      θInf P R (P.ζa ε) ε * (energyMaxwellian P s ε * R.τ s * μ P R s ε) := by ring
  rw [hrew, Real.norm_of_nonneg (mul_nonneg (θInf_pos _ _ _ _).le hrest_nn)]
  exact mul_le_of_le_one_left hrest_nn (θInf_lt_one P R hε_pos le_rfl).le

private lemma Upsilon_nonneg (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) :
    0 ≤ Upsilon P R s := by
  rw [Upsilon_def]
  have hsub : Ioi (max (P.W s) 0) ⊆ Ioi (P.W s) := Ioi_subset_Ioi (le_max_left _ _)
  have hle1 : ∫ ε in Ioi (max (P.W s) 0),
        θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε ≤
      ∫ ε in Ioi (max (P.W s) 0), energyMaxwellian P s ε * R.τ s * μ P R s ε := by
    refine setIntegral_mono_on (integrableOn_θInf_mul_energyMaxwellian_mul_τ_mul_μ P R hs)
      ((integrableOn_energyMaxwellian_mul_τ_mul_μ P R hs).mono_set hsub) measurableSet_Ioi
      fun ε hε => ?_
    have hε_pos : 0 < ε := lt_of_le_of_lt (le_max_right _ _) hε
    have hrest_nn : 0 ≤ energyMaxwellian P s ε * R.τ s * μ P R s ε :=
      mul_nonneg (mul_nonneg (energyMaxwellian_pos P s ε).le (R.τ_pos hs.le).le)
        (μ_nonneg P R hs.le)
    calc θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε
        = θInf P R (P.ζa ε) ε * (energyMaxwellian P s ε * R.τ s * μ P R s ε) := by ring
      _ ≤ 1 * (energyMaxwellian P s ε * R.τ s * μ P R s ε) :=
          mul_le_mul_of_nonneg_right (θInf_lt_one P R hε_pos le_rfl).le hrest_nn
      _ = energyMaxwellian P s ε * R.τ s * μ P R s ε := one_mul _
  have hle2 : ∫ ε in Ioi (max (P.W s) 0), energyMaxwellian P s ε * R.τ s * μ P R s ε ≤
      ∫ ε in Ioi (P.W s), energyMaxwellian P s ε * R.τ s * μ P R s ε :=
    setIntegral_mono_set (integrableOn_energyMaxwellian_mul_τ_mul_μ P R hs)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ε _ =>
        mul_nonneg (mul_nonneg (energyMaxwellian_pos P s ε).le (R.τ_pos hs.le).le)
          (μ_nonneg P R hs.le))
      hsub.eventuallySubset
  linarith [two_mul_integral_energyMaxwellian_mul_τ_mul_μ P R hs]

private noncomputable def kernelTerm (P : Potential) (R : RelaxationTime) (ζ ε s : ℝ) : ℝ :=
  if 0 < ζ ∧ W0 P ζ < ε ∧ 0 < s then
    (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ0 P R ζ ε *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + W0 P s))
  else 0

private lemma measurable_kernelTerm (P : Potential) (R : RelaxationTime) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => kernelTerm P R q.1.1 q.1.2 q.2) := by
  have mζ : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
  have mε : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
  have ms : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
  have mKp := (measurable_Kplus_uncurry P R).comp (mζ.prodMk (ms.prodMk mε))
  have mKm := (measurable_Kminus_uncurry P R).comp (mζ.prodMk (ms.prodMk mε))
  have mμ := (measurable_μ0 P R).comp (mζ.prodMk mε)
  have mM : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-q.1.2 + W0 P q.2)) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      (mε.neg.add ((measurable_W0 P).comp ms)))
  have hset : MeasurableSet
      {q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ W0 P q.1.1 < q.1.2 ∧ 0 < q.2} :=
    (measurableSet_lt measurable_const mζ).inter
      ((measurableSet_lt ((measurable_W0 P).comp mζ) mε).inter
        (measurableSet_lt measurable_const ms))
  exact Measurable.ite hset (((mKp.add mKm).mul mμ).mul mM) measurable_const

private lemma lintegral_Ioi_eq_lintegral_kernelTerm (P : Potential) (R : RelaxationTime)
    {ζ s : ℝ} (hζ : 0 < ζ) (hs : 0 < s) :
    ∫⁻ ε in Ioi (P.W ζ),
        ENNReal.ofReal ((Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε *
          energyMaxwellian P s ε) =
      ∫⁻ ε : ℝ, ENNReal.ofReal (kernelTerm P R ζ ε s) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun ε => ?_
  simp only [indicator_apply, mem_Ioi, kernelTerm, W0, hζ, hs, true_and, and_true]
  split_ifs with hW
  · rw [μ0_eq_μ P R hζ ε, energyMaxwellian_def]
  · simp

private lemma lintegral_Ksum_mul_μ_mul_M_le (P : Potential) (R : RelaxationTime)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ ζ in Ioi (0 : ℝ), ∫⁻ ε in Ioi (P.W ζ),
        ENNReal.ofReal ((Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε *
          energyMaxwellian P s ε)
      ≤ ENNReal.ofReal (Upsilon P R s / R.τ s) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun ζ hζ =>
    lintegral_Ioi_eq_lintegral_kernelTerm P R (mem_Ioi.mp hζ) hs]
  have hmeas_g : Measurable (fun p : ℝ × ℝ => kernelTerm P R p.1 p.2 s) :=
    (measurable_kernelTerm P R).comp (measurable_id.prodMk measurable_const)
  have hswap : ∫⁻ ζ in Ioi (0 : ℝ), ∫⁻ ε : ℝ, ENNReal.ofReal (kernelTerm P R ζ ε s) =
      ∫⁻ ε : ℝ, ∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal (kernelTerm P R ζ ε s) :=
    lintegral_lintegral_swap (f := fun ζ ε => ENNReal.ofReal (kernelTerm P R ζ ε s))
      (ENNReal.measurable_ofReal.comp hmeas_g).aemeasurable
  rw [hswap]
  let h_rhs : ℝ → ℝ := fun ε =>
    if P.W s < ε then
      2 * μ P R s ε * (1 - if 0 < ε then θInf P R (P.ζa ε) ε else 0) * energyMaxwellian P s ε
    else 0
  have h_ae_le : ∀ᵐ ε : ℝ,
      ∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal (kernelTerm P R ζ ε s) ≤ ENNReal.ofReal (h_rhs ε) := by
    filter_upwards [ae_iff.mpr (by simp : volume {ε : ℝ | ¬ ε ≠ 0} = 0)] with ε hε
    have hae_ζ : (fun ζ => kernelTerm P R ζ ε s) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ζ => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε := by
      have hne_a : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), ζ ≠ P.ζa ε :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_b : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), ζ ≠ P.ζb ε :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_a, hne_b] with ζ hζ hζa hζb
      have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
      simp only [kernelTerm, W0, indicator_of_mem (mem_Ioi.mpr hζ_pos),
        indicator_of_mem (mem_Ioi.mpr hs), hζ_pos, hs, true_and, and_true]
      split_ifs with hW
      · rw [μ0_eq_μ P R hζ_pos ε, energyMaxwellian_def]
      · symm
        have hK0 : Kplus P R ζ s ε = 0 ∧ Kminus P R ζ s ε = 0 := by
          rcases lt_or_gt_of_ne hε with hneg | hpos
          · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hneg
            have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h =>
              hW ((P.W_lt_iff_mem_Ioo hζ_pos h.1 hneg).mpr
                ⟨lt_of_le_of_ne h.2.2.1 (Ne.symm hζa), lt_of_le_of_ne h.2.2.2 hζb⟩)
            simp [Kplus_def, Kminus_def, hnot1, hnot2]
          · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h =>
              hW ((P.W_lt_iff_ζa_lt hζ_pos hpos.le).mpr (lt_of_le_of_ne h.2 (Ne.symm hζa)))
            have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) :=
              fun h => not_lt.mpr hpos.le h.2.1
            simp [Kplus_def, Kminus_def, hnot1, hnot2]
        simp [hK0.1, hK0.2]
    rw [lintegral_congr_ae (hae_ζ.mono fun _ h => congrArg ENNReal.ofReal h)]
    have hint_ζ := (integrableOn_Ksum_mul_μ P R hs hε).mul_const (energyMaxwellian P s ε)
    have hnn_ζ : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)),
        0 ≤ (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
      exact mul_nonneg (mul_nonneg (add_nonneg (Kplus_nonneg _ _ _ _ _) (Kminus_nonneg _ _ _ _ _))
        (μ_nonneg P R (mem_Ioi.mp hζ).le)) (energyMaxwellian_pos P s ε).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ζ hnn_ζ, integral_mul_const]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := mul_le_mul_of_nonneg_right (integral_Ksum_mul_μ_le P R hs hε)
      (energyMaxwellian_pos P s ε).le
    refine hle.trans_eq ?_; simp only [h_rhs]; split_ifs <;> ring
  refine (lintegral_mono_ae h_ae_le).trans_eq ?_
  have hτ_pos : 0 < R.τ s := R.τ_pos hs.le
  have h_rhs_eq : h_rhs = (Ioi (P.W s)).indicator (fun ε =>
      (2 / R.τ s) * (energyMaxwellian P s ε * R.τ s * μ P R s ε) -
      (2 / R.τ s) * ((Ioi (max (P.W s) 0)).indicator
        (fun ε => θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε) ε)) := by
    ext ε; simp only [h_rhs, indicator_apply, mem_Ioi]
    by_cases hW : P.W s < ε
    · simp only [hW, ↓reduceIte]
      by_cases hpos : 0 < ε
      · simp only [hpos, max_lt hW hpos, ↓reduceIte]; field_simp [hτ_pos.ne']
      · have hmax : ¬ max (P.W s) 0 < ε := fun h => hpos (lt_of_le_of_lt (le_max_right _ _) h)
        simp only [hpos, hmax, ↓reduceIte, sub_zero, mul_zero]; field_simp [hτ_pos.ne']
    · simp [hW]
  have hint1 := (integrableOn_energyMaxwellian_mul_τ_mul_μ P R hs).const_mul (2 / R.τ s)
  have hint2 := (integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi (le_max_left _ _))
    (integrableOn_θInf_mul_energyMaxwellian_mul_τ_mul_μ P R hs)).const_mul (2 / R.τ s)
  have hint_rhs : Integrable h_rhs := by
    rw [h_rhs_eq]; exact (integrable_indicator_iff measurableSet_Ioi).mpr (hint1.sub hint2)
  have hnn_rhs : ∀ᵐ ε : ℝ, 0 ≤ h_rhs ε := Filter.Eventually.of_forall fun ε => by
    simp only [h_rhs]
    split_ifs with hW hpos
    · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (μ_nonneg P R hs.le))
        (by linarith [θInf_lt_one P R hpos le_rfl])) (energyMaxwellian_pos P s ε).le
    · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (μ_nonneg P R hs.le)) (by norm_num))
        (energyMaxwellian_pos P s ε).le
    · exact le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  congr 1
  rw [h_rhs_eq, integral_indicator measurableSet_Ioi, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul,
    setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi (le_max_left _ _))]
  have hhalf : ∫ ε in Ioi (P.W s), energyMaxwellian P s ε * R.τ s * μ P R s ε = 1 / 2 := by
    linarith [two_mul_integral_energyMaxwellian_mul_τ_mul_μ P R hs]
  rw [hhalf, Upsilon_def]
  field_simp [hτ_pos.ne']

/-- Weighted `cK` contraction bound by `Upsilon` (eq. (55)): for `s > 0`,
`∫_0^∞ cK(ζ, s) (τ(s) / τ(ζ)) dζ ≤ Upsilon(s)`. -/
lemma weighted_cK_le_Upsilon (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) :
    ∫ ζ in Ioi (0 : ℝ), cK P R ζ s * (R.τ s / R.τ ζ) ≤ Upsilon P R s := by
  have hτs_pos : 0 < R.τ s := R.τ_pos hs.le
  let G : ℝ → ℝ≥0∞ := fun ζ => ∫⁻ ε in Ioi (P.W ζ),
    ENNReal.ofReal ((Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε)
  have hlt_top : ∫⁻ ζ in Ioi (0 : ℝ), G ζ < ⊤ :=
    lt_of_le_of_lt (lintegral_Ksum_mul_μ_mul_M_le P R hs) ENNReal.ofReal_lt_top
  have hmeas_g : Measurable (fun p : ℝ × ℝ => kernelTerm P R p.1 p.2 s) :=
    (measurable_kernelTerm P R).comp (measurable_id.prodMk measurable_const)
  have hG_meas : AEMeasurable G (volume.restrict (Ioi (0 : ℝ))) := by
    have hGm : Measurable (fun ζ => ∫⁻ ε : ℝ, ENNReal.ofReal (kernelTerm P R ζ ε s)) :=
      (ENNReal.measurable_ofReal.comp hmeas_g).lintegral_prod_right'
    refine hGm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    exact (lintegral_Ioi_eq_lintegral_kernelTerm P R (mem_Ioi.mp hζ) hs).symm
  have hae_fin : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), G ζ < ⊤ :=
    ae_lt_top' hG_meas hlt_top.ne
  have hae_eq : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (cK P R ζ s / R.τ ζ) = G ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_fin] with ζ hζ hfin
    have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
    rw [cK_def, mul_div_cancel_left₀ _ (R.τ_pos hζ_pos.le).ne']
    have hmeas_ε : Measurable (fun ε => kernelTerm P R ζ ε s) :=
      hmeas_g.comp (measurable_const.prodMk measurable_id)
    have hae_ε : (fun ε => kernelTerm P R ζ ε s) =ᵐ[volume.restrict (Ioi (P.W ζ))]
        fun ε => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
      simp only [kernelTerm, W0, indicator_of_mem (mem_Ioi.mpr hζ_pos),
        indicator_of_mem (mem_Ioi.mpr hs), hζ_pos, hs, mem_Ioi.mp hε, and_self, ↓reduceIte,
        μ0_eq_μ P R hζ_pos ε, energyMaxwellian_def]
    have hnn_ε : ∀ ε : ℝ,
        0 ≤ (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε := fun ε =>
      mul_nonneg (mul_nonneg (add_nonneg (Kplus_nonneg _ _ _ _ _) (Kminus_nonneg _ _ _ _ _))
        (μ_nonneg P R hζ_pos.le)) (energyMaxwellian_pos P s ε).le
    have hint_ε : IntegrableOn
        (fun ε => (Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε * energyMaxwellian P s ε)
        (Ioi (P.W ζ)) := by
      refine ⟨hmeas_ε.aestronglyMeasurable.congr hae_ε, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.eNorm_eq_ofReal (hnn_ε _)]
      exact hfin
    exact ofReal_integral_eq_lintegral_ofReal hint_ε (Filter.Eventually.of_forall hnn_ε)
  have hnn_cK : ∀ᵐ ζ ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ cK P R ζ s / R.τ ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
    rw [cK_def, mul_div_cancel_left₀ _ (R.τ_pos hζ_pos.le).ne']
    exact setIntegral_nonneg measurableSet_Ioi fun ε _ =>
      mul_nonneg (mul_nonneg (add_nonneg (Kplus_nonneg _ _ _ _ _) (Kminus_nonneg _ _ _ _ _))
        (μ_nonneg P R hζ_pos.le)) (energyMaxwellian_pos P s ε).le
  have hint_cK : IntegrableOn (fun ζ => cK P R ζ s / R.τ ζ) (Ioi 0) := by
    refine ⟨(hG_meas.ennreal_toReal.congr (by
      filter_upwards [hae_eq, hnn_cK] with ζ heq hnn
      rw [← heq, ENNReal.toReal_ofReal hnn])).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    rw [lintegral_congr_ae (by
      filter_upwards [hae_eq, hnn_cK] with ζ heq hnn
      rw [Real.eNorm_eq_ofReal hnn, heq])]
    exact hlt_top
  have hle_div : ∫ ζ in Ioi (0 : ℝ), cK P R ζ s / R.τ ζ ≤ Upsilon P R s / R.τ s := by
    rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg (Upsilon_nonneg P R hs) hτs_pos.le),
      ofReal_integral_eq_lintegral_ofReal hint_cK hnn_cK, lintegral_congr_ae hae_eq]
    exact lintegral_Ksum_mul_μ_mul_M_le P R hs
  have hrew : (fun ζ => cK P R ζ s * (R.τ s / R.τ ζ)) =
      fun ζ => R.τ s * (cK P R ζ s / R.τ ζ) := by ext ζ; ring
  rw [hrew, integral_const_mul]
  calc R.τ s * ∫ ζ in Ioi (0 : ℝ), cK P R ζ s / R.τ ζ
      ≤ R.τ s * (Upsilon P R s / R.τ s) := mul_le_mul_of_nonneg_left hle_div hτs_pos.le
    _ = Upsilon P R s := mul_div_cancel₀ _ hτs_pos.ne'

/-- Uniform upper bound `Υ(s) ≤ 𝓛` for every `s > 0` (Section 3.4.2, eq. (56)). -/
lemma Upsilon_le_Lrate (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) :
    Upsilon P R s ≤ Lrate P R := by
  rw [Upsilon_def, Lrate_def]
  set a : ℝ := |P.WMin| + 1
  have hWs_ge : P.WMin ≤ P.W s := P.WMin_le hs
  have hWMin_abs : |P.WMin| = -P.WMin := abs_of_neg P.WMin_neg'
  have hmax_le : max (P.W s) 0 ≤ P.W s + a :=
    max_le (by linarith [abs_nonneg P.WMin]) (by simp only [a, hWMin_abs]; linarith)
  have hsub : Ioi (P.W s + a) ⊆ Ioi (max (P.W s) 0) := Ioi_subset_Ioi hmax_le
  have hint_main := integrableOn_θInf_mul_energyMaxwellian_mul_τ_mul_μ P R hs
  have hstep1 : ∫ ε in Ioi (P.W s + a),
        θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε ≤
      ∫ ε in Ioi (max (P.W s) 0),
        θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε :=
    setIntegral_mono_set hint_main
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ε _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (θInf_pos _ _ _ _).le (energyMaxwellian_pos P s ε).le)
          (R.τ_pos hs.le).le) (μ_nonneg P R hs.le)) hsub.eventuallySubset
  have hpre : (fun ε : ℝ => ε - P.W s) ⁻¹' Ioi a = Ioi (P.W s + a) := by
    ext ε; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp : MeasurePreserving (fun ε : ℝ => ε - P.W s) (volume : Measure ℝ) volume :=
    measurePreserving_sub_right volume (P.W s)
  have hemb : MeasurableEmbedding (fun ε : ℝ => ε - P.W s) :=
    (MeasurableEquiv.subRight (P.W s)).measurableEmbedding
  have hint_shift : IntegrableOn (fun ε => Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s))
      (Ioi (P.W s + a)) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr
      (integrableOn_exp_neg_div_sqrt_Ioi.mono_set (Ioi_subset_Ioi (by positivity)))
  have hconst_eq : ∀ ε ∈ Ioi (P.W s + a),
      2 * (energyMaxwellian P s ε * R.τ s * μ P R s ε) =
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s)) := fun ε hε => by
    have hdiff_pos : 0 < ε - P.W s := by
      have : P.W s + a < ε := mem_Ioi.mp hε; simp only [a] at this; linarith [abs_nonneg P.WMin]
    rw [energyMaxwellian_mul_τ_mul_μ P R hs, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hd_ne : Real.sqrt (ε - P.W s) ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
    have hexp : Real.exp (P.W s) * Real.exp (-ε) = Real.exp (-(ε - P.W s)) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [h2_ne, hpi_ne, hd_ne]
    linear_combination Real.exp (-(ε - P.W s)) * (-hsq2) + 2 * hexp
  have hstep2 : (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
        ∫ ε in Ioi (P.W s + a), Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s) ≤
      2 * ∫ ε in Ioi (P.W s + a),
        θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (hint_shift.const_mul _)
      ((hint_main.mono_set hsub).const_mul 2) measurableSet_Ioi fun ε hε => ?_
    have hε_gt1 : 1 < ε := by
      have : P.W s + a < ε := mem_Ioi.mp hε; simp only [a, hWMin_abs] at this; linarith
    have hsqrt_ge1 : 1 ≤ Real.sqrt ε := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_gt1.le
    have hK_le : -Kconst P R ≤ -Kconst P R / Real.sqrt ε := by
      rw [neg_div]; linarith [div_le_self (Kconst_pos P R).le hsqrt_ge1]
    have hθ_ge : Real.exp (-Kconst P R) ≤ θInf P R (P.ζa ε) ε :=
      (Real.exp_le_exp.mpr hK_le).trans (θInf_ζa_ge_exp P R (lt_trans zero_lt_one hε_gt1))
    have hrest_nn : 0 ≤ 2 * (energyMaxwellian P s ε * R.τ s * μ P R s ε) :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (energyMaxwellian_pos P s ε).le
        (R.τ_pos hs.le).le) (μ_nonneg P R hs.le))
    calc (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
            (Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s))
        = Real.exp (-Kconst P R) *
            ((Real.sqrt Real.pi)⁻¹ * (Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s))) := by
          rw [div_eq_mul_inv]; ring
      _ = Real.exp (-Kconst P R) * (2 * (energyMaxwellian P s ε * R.τ s * μ P R s ε)) := by
          rw [← hconst_eq ε hε]
      _ ≤ θInf P R (P.ζa ε) ε * (2 * (energyMaxwellian P s ε * R.τ s * μ P R s ε)) :=
          mul_le_mul_of_nonneg_right hθ_ge hrest_nn
      _ = 2 * (θInf P R (P.ζa ε) ε * energyMaxwellian P s ε * R.τ s * μ P R s ε) := by ring
  have htrans : ∫ ε in Ioi (P.W s + a), Real.exp (-(ε - P.W s)) / Real.sqrt (ε - P.W s) =
      ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb (fun u : ℝ => Real.exp (-u) / Real.sqrt u) (Ioi a)
  rw [htrans] at hstep2
  linarith

/-- Non-negativity and uniform contraction bound for the weighted density kernel (Section 3.4.2):
`0 ≤ ∫_0^∞ cK(ζ, s) (τ(s) / τ(ζ)) dζ ≤ Lrate`. -/
lemma weighted_cK_le_Lrate (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ ζ in Ioi (0 : ℝ), cK P R ζ s * (R.τ s / R.τ ζ) ∧
    ∫ ζ in Ioi (0 : ℝ), cK P R ζ s * (R.τ s / R.τ ζ) ≤ Lrate P R := by
  refine ⟨?_, (weighted_cK_le_Upsilon P R hs).trans (Upsilon_le_Lrate P R hs)⟩
  refine setIntegral_nonneg measurableSet_Ioi fun ζ hζ => ?_
  have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
  have hcK_nn : 0 ≤ cK P R ζ s := by
    rw [cK_def]
    refine mul_nonneg (R.τ_pos hζ_pos.le).le (setIntegral_nonneg measurableSet_Ioi fun ε _ => ?_)
    exact mul_nonneg (mul_nonneg (add_nonneg (Kplus_nonneg _ _ _ _ _) (Kminus_nonneg _ _ _ _ _))
      (μ_nonneg P R hζ_pos.le)) (energyMaxwellian_pos P s ε).le
  exact mul_nonneg hcK_nn (div_nonneg (R.τ_pos hs.le).le (R.τ_pos hζ_pos.le).le)

/-! ### Section 3: Weighted `L¹` recurrence and Theorem 2 (`\label{thrm-exp-conv}`) -/

private lemma integrableOn_density_bound (P : Potential) {A : ℝ}
    (Fplus Fminus : ℝ → ℝ → ℝ)
    (hFp_meas : Measurable (Function.uncurry Fplus))
    (hFm_meas : Measurable (Function.uncurry Fminus))
    (hFp_nn : ∀ ζ ε, 0 ≤ Fplus ζ ε) (hFm_nn : ∀ ζ ε, 0 ≤ Fminus ζ ε)
    (hFp_le : ∀ ζ ε, Fplus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hFm_le : ∀ ζ ε, Fminus ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ : ℝ) :
    IntegrableOn (fun ε => (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ)))
      (Ioi (P.W ζ)) := by
  set C : ℝ := 2 * A / Real.sqrt (2 * Real.pi)
  have hdom : IntegrableOn (fun ε => C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))))
      (Ioi (P.W ζ)) :=
    (integrableOn_exp_neg_div_sqrt_shift (P.W ζ)).const_mul C
  have hmeas : Measurable (fun ε => (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))) :=
    ((hFm_meas.comp (measurable_const.prodMk measurable_id)).add
      (hFp_meas.comp (measurable_const.prodMk measurable_id))).div
      (((measurable_id.sub measurable_const).const_mul 2).sqrt)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε _
  rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (hFm_nn ζ ε) (hFp_nn ζ ε)) (Real.sqrt_nonneg _))]
  have hsum : Fminus ζ ε + Fplus ζ ε ≤ C * Real.exp (-ε) := by
    have h1 := add_le_add (hFm_le ζ ε) (hFp_le ζ ε)
    have h2 : A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) +
        A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) = C * Real.exp (-ε) := by simp only [C]; ring
    linarith
  calc (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))
      ≤ (C * Real.exp (-ε)) / Real.sqrt (2 * (ε - P.W ζ)) :=
        div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)
    _ = C * (Real.exp (-ε) / Real.sqrt (2 * (ε - P.W ζ))) := mul_div_assoc _ _ _

private lemma integrableOn_div_τ_of_le (P : Potential) (R : RelaxationTime) {f : ℝ → ℝ} {A : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ζ, 0 ≤ f ζ)
    (hf_le : ∀ ζ, f ζ ≤ A * Real.exp (-P.W ζ)) :
    IntegrableOn (fun ζ => f ζ / R.τ ζ) (Ioi 0) := by
  have hdom : IntegrableOn (fun ζ => (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹) (Ioi 0) :=
    R.integrableOn_inv.const_mul _
  have hae : (fun ζ => f ζ / τ0 R ζ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ζ => f ζ / R.τ ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    simp [τ0, indicator_of_mem (mem_Ici.mpr (mem_Ioi.mp hζ).le)]
  refine hdom.mono' ((hf_meas.div (measurable_τ0 R)).aestronglyMeasurable.congr hae) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
  have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
  have hτ_pos : 0 < R.τ ζ := R.τ_pos hζ_pos.le
  rw [Real.norm_of_nonneg (div_nonneg (hf_nn ζ) hτ_pos.le), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hτ_pos.le)
  have hW : -P.W ζ ≤ |P.WMin| := by
    rw [abs_of_neg P.WMin_neg']; linarith [P.WMin_le hζ_pos]
  have hA_nn : 0 ≤ A := nonneg_of_mul_nonneg_left ((hf_nn ζ).trans (hf_le ζ)) (Real.exp_pos _)
  exact (hf_le ζ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW) hA_nn)

private lemma nIter_eq_density (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    (k : ℕ) (ζ : ℝ) :
    nIter P R Finf k ζ = densityOf P (FplusIter P R Finf k) (FminusIter P R Finf k) ζ := by
  cases k with
  | zero =>
      rw [nIter_zero, densityOf_def]
      have h0 : (fun ε => (FminusIter P R Finf 0 ζ ε + FplusIter P R Finf 0 ζ ε) /
          Real.sqrt (2 * (ε - P.W ζ))) = fun _ => 0 := by ext ε; simp
      rw [h0, integral_zero]
  | succ k =>
      rw [nIter_succ, densityOf_def, densityOf_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun ε _ => by
        rw [FminusIter_succ, FplusIter_succ]

private lemma Fsum_diff_mul_μ_eq_lintegral (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) {ζ ε : ℝ} (hζ : 0 < ζ) (hW : P.W ζ < ε) :
    ENNReal.ofReal
        (((FplusLim P R Finf ζ ε - FplusIter P R Finf (k + 1) ζ ε) +
          (FminusLim P R Finf ζ ε - FminusIter P R Finf (k + 1) ζ ε)) * μ P R ζ ε) =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (kernelTerm P R ζ ε s * (nLim P R Finf s - nIter P R Finf k s)) := by
  set Δ : ℝ → ℝ := fun s => nLim P R Finf s - nIter P R Finf k s
  have hΔ_nn : ∀ s, 0 ≤ Δ s := fun s => sub_nonneg.mpr (nIter_le_lim P R hFinf_meas hA hFinf k s)
  have hnLim_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  have hnk_abs : ∀ s > 0, |nIter P R Finf k s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nIter_nonneg P R hFinf_meas hA hFinf k s)]
    exact nIter_le_bound P R hFinf_meas hA hFinf k s
  have hFp1 := integrableOn_Kplus_mul P R (measurable_nLim P R hFinf_meas) hnLim_abs ζ ε
  have hFp2 := integrableOn_Kplus_mul P R (measurable_nIter P R hFinf_meas k) hnk_abs ζ ε
  have hFm1 := integrableOn_Kminus_mul P R (measurable_nLim P R hFinf_meas) hnLim_abs ζ ε
  have hFm2 := integrableOn_Kminus_mul P R (measurable_nIter P R hFinf_meas k) hnk_abs ζ ε
  have hFp_diff : FplusLim P R Finf ζ ε - FplusIter P R Finf (k + 1) ζ ε =
      ∫ s in Ioi (0 : ℝ),
        (Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
          Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε) := by
    rw [FplusLim_eq_step P R hFinf_meas hA hFinf ζ ε, FplusIter_succ, FplusStep_def, FplusStep_def,
      add_sub_add_left_eq_sub, integral_sub hFp1 hFp2]
  have hFm_diff : FminusLim P R Finf ζ ε - FminusIter P R Finf (k + 1) ζ ε =
      ∫ s in Ioi (0 : ℝ),
        (Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
          Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε) := by
    rw [FminusLim_eq_step P R hFinf_meas hA hFinf ζ ε, FminusIter_succ, FminusStep_def,
      FminusStep_def, add_sub_add_left_eq_sub, integral_sub hFm1 hFm2]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ),
      ((Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
          Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε) +
        (Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
          Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε)) * μ P R ζ ε =
        kernelTerm P R ζ ε s * Δ s := fun s hs => by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    simp only [kernelTerm, Δ, W0, indicator_of_mem (mem_Ioi.mpr hζ),
      indicator_of_mem (mem_Ioi.mpr hs_pos), hζ, hW, hs_pos, and_self, ↓reduceIte,
      μ0_eq_μ P R hζ ε, energyMaxwellian_def]
    ring
  have hFp_sub : IntegrableOn (fun s =>
      Kplus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
        Kplus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε) (Ioi 0) :=
    hFp1.sub hFp2
  have hFm_sub : IntegrableOn (fun s =>
      Kminus P R ζ s ε * nLim P R Finf s * energyMaxwellian P s ε -
        Kminus P R ζ s ε * nIter P R Finf k s * energyMaxwellian P s ε) (Ioi 0) :=
    hFm1.sub hFm2
  have hint_Φ : IntegrableOn (fun s => kernelTerm P R ζ ε s * Δ s) (Ioi 0) :=
    IntegrableOn.congr_fun ((hFp_sub.add hFm_sub).mul_const (μ P R ζ ε))
      (fun s hs => hcongr s hs) measurableSet_Ioi
  have hnn_Φ : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ kernelTerm P R ζ ε s * Δ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    simp only [kernelTerm, W0, indicator_of_mem (mem_Ioi.mpr hζ),
      indicator_of_mem (mem_Ioi.mpr hs_pos), hζ, hW, hs_pos, and_self, ↓reduceIte,
      μ0_eq_μ P R hζ ε]
    exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Kplus_nonneg _ _ _ _ _)
      (Kminus_nonneg _ _ _ _ _)) (μ_nonneg P R hζ.le)) (by positivity)) (hΔ_nn s)
  have hsum : ((FplusLim P R Finf ζ ε - FplusIter P R Finf (k + 1) ζ ε) +
        (FminusLim P R Finf ζ ε - FminusIter P R Finf (k + 1) ζ ε)) * μ P R ζ ε =
      ∫ s in Ioi (0 : ℝ), kernelTerm P R ζ ε s * Δ s := by
    rw [hFp_diff, hFm_diff, ← integral_add hFp_sub hFm_sub, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi hcongr
  rw [hsum, ofReal_integral_eq_lintegral_ofReal hint_Φ hnn_Φ]

/-- Weighted `L¹` one-step contraction inequality (Section 3.4.3):
`∫_0^∞ (n(ζ) - n^{k+1}(ζ)) / τ(ζ) dζ ≤ 𝓛 ∫_0^∞ (n(s) - n^k(s)) / τ(s) ds`. -/
lemma weighted_nLim_sub_nIter_succ_le (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) :
    ∫ ζ in Ioi (0 : ℝ), (nLim P R Finf ζ - nIter P R Finf (k + 1) ζ) / R.τ ζ ≤
      Lrate P R * ∫ s in Ioi (0 : ℝ), (nLim P R Finf s - nIter P R Finf k s) / R.τ s := by
  set Δ : ℝ → ℝ := fun s => nLim P R Finf s - nIter P R Finf k s
  set Δ1 : ℝ → ℝ := fun ζ => nLim P R Finf ζ - nIter P R Finf (k + 1) ζ
  have hΔ_meas : Measurable Δ :=
    (measurable_nLim P R hFinf_meas).sub (measurable_nIter P R hFinf_meas k)
  have hΔ1_meas : Measurable Δ1 :=
    (measurable_nLim P R hFinf_meas).sub (measurable_nIter P R hFinf_meas (k + 1))
  have hΔ_nn : ∀ s, 0 ≤ Δ s := fun s => sub_nonneg.mpr (nIter_le_lim P R hFinf_meas hA.le hFinf k s)
  have hΔ1_nn : ∀ ζ, 0 ≤ Δ1 ζ := fun ζ =>
    sub_nonneg.mpr (nIter_le_lim P R hFinf_meas hA.le hFinf (k + 1) ζ)
  have hint_Δ : IntegrableOn (fun s => Δ s / R.τ s) (Ioi 0) :=
    integrableOn_div_τ_of_le P R hΔ_meas hΔ_nn fun s => by
      linarith [nLim_le_bound P R hFinf_meas hA.le hFinf s,
        nIter_nonneg P R hFinf_meas hA.le hFinf k s]
  have hint_Δ1 : IntegrableOn (fun ζ => Δ1 ζ / R.τ ζ) (Ioi 0) :=
    integrableOn_div_τ_of_le P R hΔ1_meas hΔ1_nn fun ζ => by
      linarith [nLim_le_bound P R hFinf_meas hA.le hFinf ζ,
        nIter_nonneg P R hFinf_meas hA.le hFinf (k + 1) ζ]
  have hL_nn : 0 ≤ Lrate P R := (Lrate_pos_and_lt_one P R).1.le
  have hrhs_nn : 0 ≤ Lrate P R * ∫ s in Ioi (0 : ℝ), Δ s / R.τ s :=
    mul_nonneg hL_nn (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      div_nonneg (hΔ_nn s) (R.τ_pos (mem_Ioi.mp hs).le).le)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint_Δ1
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ =>
        div_nonneg (hΔ1_nn ζ) (R.τ_pos (mem_Ioi.mp hζ).le).le)]
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q => kernelTerm P R q.1.1 q.1.2 q.2 * Δ q.2
  have hΦ_meas : Measurable Φ := (measurable_kernelTerm P R).mul (hΔ_meas.comp measurable_snd)
  have hΔ1_eq : ∀ ζ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Δ1 ζ / R.τ ζ) =
        ∫⁻ ε : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Φ ((ζ, ε), s)) := fun ζ hζ => by
    have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
    have hint_lim := integrableOn_density_bound P (FplusLim P R Finf) (FminusLim P R Finf)
      (measurable_FplusLim P R hFinf_meas) (measurable_FminusLim P R hFinf_meas)
      (FplusLim_nonneg P R hFinf_meas hA.le hFinf) (FminusLim_nonneg P R hFinf_meas hA.le hFinf)
      (FplusLim_le_bound P R hFinf_meas hA.le hFinf)
      (FminusLim_le_bound P R hFinf_meas hA.le hFinf) ζ
    have hint_k1 := integrableOn_density_bound P
      (FplusIter P R Finf (k + 1)) (FminusIter P R Finf (k + 1))
      (measurable_FplusIter P R hFinf_meas (k + 1))
      (measurable_FminusIter P R hFinf_meas (k + 1))
      (FplusIter_nonneg P R hFinf_meas hA.le hFinf (k + 1))
      (FminusIter_nonneg P R hFinf_meas hA.le hFinf (k + 1))
      (FplusIter_le_bound P R hFinf_meas hA.le hFinf (k + 1))
      (FminusIter_le_bound P R hFinf_meas hA.le hFinf (k + 1)) ζ
    have hdiff_ε : Δ1 ζ / R.τ ζ = ∫ ε in Ioi (P.W ζ),
        ((FplusLim P R Finf ζ ε - FplusIter P R Finf (k + 1) ζ ε) +
          (FminusLim P R Finf ζ ε - FminusIter P R Finf (k + 1) ζ ε)) * μ P R ζ ε := by
      simp only [Δ1]
      rw [nLim_eq_density P R hFinf_meas hA.le hFinf ζ, nIter_eq_density P R Finf (k + 1) ζ,
        densityOf_def, densityOf_def, ← integral_sub hint_lim hint_k1, div_eq_inv_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ε _ => by rw [μ_def, mul_inv]; ring
    have hint_diff : IntegrableOn (fun ε =>
        ((FplusLim P R Finf ζ ε - FplusIter P R Finf (k + 1) ζ ε) +
          (FminusLim P R Finf ζ ε - FminusIter P R Finf (k + 1) ζ ε)) * μ P R ζ ε)
        (Ioi (P.W ζ)) :=
      IntegrableOn.congr_fun ((hint_lim.sub hint_k1).const_mul (R.τ ζ)⁻¹)
        (fun ε _ => by dsimp only [Pi.sub_apply]; rw [μ_def, mul_inv]; ring) measurableSet_Ioi
    rw [hdiff_ε, ofReal_integral_eq_lintegral_ofReal hint_diff
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ε _ =>
        mul_nonneg (add_nonneg
          (sub_nonneg.mpr (FplusIter_le_lim P R hFinf_meas hA.le hFinf (k + 1) ζ ε))
          (sub_nonneg.mpr (FminusIter_le_lim P R hFinf_meas hA.le hFinf (k + 1) ζ ε)))
          (μ_nonneg P R hζ_pos.le)),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ε => ?_
    simp only [indicator_apply, mem_Ioi]
    by_cases hW : P.W ζ < ε
    · simp only [hW, ↓reduceIte]
      exact Fsum_diff_mul_μ_eq_lintegral P R hFinf_meas hA.le hFinf k hζ_pos hW
    · simp only [hW, ↓reduceIte]
      symm
      refine lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (hΦ_meas.comp (measurable_const.prodMk measurable_id))) |>.mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      simp [Φ, kernelTerm, W0, indicator_of_mem (mem_Ioi.mpr hζ_pos), hW]
  rw [setLIntegral_congr_fun measurableSet_Ioi hΔ1_eq]
  have hswap1 : ∀ ζ : ℝ,
      ∫⁻ ε : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Φ ((ζ, ε), s)) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ ε : ℝ, ENNReal.ofReal (Φ ((ζ, ε), s)) := fun ζ =>
    lintegral_lintegral_swap
      (ENNReal.measurable_ofReal.comp
        (hΦ_meas.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aemeasurable
  simp_rw [hswap1]
  have hmeas_inner : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ ε : ℝ, ENNReal.ofReal (Φ ((p.1, ε), p.2))) :=
    (ENNReal.measurable_ofReal.comp
      (hΦ_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
  have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ ζ in Ioi (0 : ℝ), ∫⁻ ε : ℝ, ENNReal.ofReal (Φ ((ζ, ε), s)) ≤
        ENNReal.ofReal (Lrate P R) * ENNReal.ofReal (Δ s / R.τ s) := fun s hs => by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hfactor : ∀ ζ ∈ Ioi (0 : ℝ),
        ∫⁻ ε : ℝ, ENNReal.ofReal (Φ ((ζ, ε), s)) =
          ENNReal.ofReal (Δ s) * ∫⁻ ε in Ioi (P.W ζ),
            ENNReal.ofReal ((Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε *
              energyMaxwellian P s ε) := fun ζ hζ => by
      have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
      rw [lintegral_Ioi_eq_lintegral_kernelTerm P R hζ_pos hs_pos,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ε => ?_
      simp only [Φ]
      rw [← ENNReal.ofReal_mul (hΔ_nn s), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hfactor,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Δ s) *
          ∫⁻ ζ in Ioi (0 : ℝ), ∫⁻ ε in Ioi (P.W ζ),
            ENNReal.ofReal ((Kplus P R ζ s ε + Kminus P R ζ s ε) * μ P R ζ ε *
              energyMaxwellian P s ε)
        ≤ ENNReal.ofReal (Δ s) * ENNReal.ofReal (Upsilon P R s / R.τ s) :=
          mul_le_mul_right (lintegral_Ksum_mul_μ_mul_M_le P R hs_pos) _
      _ ≤ ENNReal.ofReal (Δ s) * ENNReal.ofReal (Lrate P R / R.τ s) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (Upsilon_le_Lrate P R hs_pos) (R.τ_pos hs_pos.le).le)) _
      _ = ENNReal.ofReal (Lrate P R) * ENNReal.ofReal (Δ s / R.τ s) := by
          rw [← ENNReal.ofReal_mul (hΔ_nn s), ← ENNReal.ofReal_mul hL_nn]; congr 1; ring
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hstep_s)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint_Δ
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        div_nonneg (hΔ_nn s) (R.τ_pos (mem_Ioi.mp hs).le).le),
    ← ENNReal.ofReal_mul hL_nn]

/-- Strict base-step weighted `L¹` bound for the limit density `n`:
`∫_0^∞ n(ζ) / τ(ζ) dζ < A ℓ exp(|W_min|)`. -/
lemma weighted_nLim_lt (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    ∫ ζ in Ioi (0 : ℝ), nLim P R Finf ζ / R.τ ζ < A * R.ℓ * Real.exp |P.WMin| := by
  have hint_n : IntegrableOn (fun ζ => nLim P R Finf ζ / R.τ ζ) (Ioi 0) :=
    integrableOn_div_τ_of_le P R (measurable_nLim P R hFinf_meas)
      (nLim_nonneg P R hFinf_meas hA.le hFinf) (nLim_le_bound P R hFinf_meas hA.le hFinf)
  have hint_top : IntegrableOn (fun ζ => (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹) (Ioi 0) :=
    R.integrableOn_inv.const_mul _
  have htop_val : ∫ ζ in Ioi (0 : ℝ), (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹ =
      A * R.ℓ * Real.exp |P.WMin| := by
    rw [integral_const_mul, ← RelaxationTime.ℓ_def]; ring
  have hdiff_nn : ∀ ζ ∈ Ioi (0 : ℝ),
      0 ≤ (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹ - nLim P R Finf ζ / R.τ ζ := fun ζ hζ => by
    have hζ_pos : 0 < ζ := mem_Ioi.mp hζ
    have hW : -P.W ζ ≤ |P.WMin| := by
      rw [abs_of_neg P.WMin_neg']; linarith [P.WMin_le hζ_pos]
    have h1 : nLim P R Finf ζ ≤ A * Real.exp |P.WMin| :=
      (nLim_le_bound P R hFinf_meas hA.le hFinf ζ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW) hA.le)
    rw [div_eq_mul_inv, sub_nonneg]
    exact mul_le_mul_of_nonneg_right h1 (R.inv_τ_pos hζ_pos.le).le
  have hdiff_pos : 0 < ∫ ζ in Ioi (0 : ℝ),
      ((A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹ - nLim P R Finf ζ / R.τ ζ) := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn) (hint_top.sub hint_n) |>.mpr ?_
    have hsub : Ioi P.ζMin ⊆ Function.support
        (fun ζ => (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹ - nLim P R Finf ζ / R.τ ζ) ∩ Ioi 0 := by
      intro ζ hζ
      have hζ_gt : P.ζMin < ζ := mem_Ioi.mp hζ
      have hζ_pos : 0 < ζ := lt_trans P.ζMin_pos hζ_gt
      have hexp_lt : Real.exp (-P.W ζ) < Real.exp |P.WMin| := by
        rw [abs_of_neg P.WMin_neg']
        exact Real.exp_lt_exp.mpr (by linarith [P.WMin_lt_of_ne hζ_pos hζ_gt.ne'])
      have hn_lt : nLim P R Finf ζ < A * Real.exp |P.WMin| :=
        lt_of_le_of_lt (nLim_le_bound P R hFinf_meas hA.le hFinf ζ)
          (mul_lt_mul_of_pos_left hexp_lt hA)
      have hpos : 0 < (A * Real.exp |P.WMin|) * (R.τ ζ)⁻¹ - nLim P R Finf ζ / R.τ ζ := by
        rw [div_eq_mul_inv, sub_pos]
        exact mul_lt_mul_of_pos_right hn_lt (R.inv_τ_pos hζ_pos.le)
      exact ⟨hpos.ne', hζ_pos⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub hint_top hint_n, htop_val] at hdiff_pos
  linarith

/-- Weighted `L¹` identity between `F_± - F_±^k` and `n - n^k` (over `ε ∈ (W(ζ), ∞)`). -/
lemma weighted_F_diff_eq_weighted_n_diff (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) :
    ∫ ζ in Ioi (0 : ℝ), ∫ ε in Ioi (P.W ζ),
        (|FplusLim P R Finf ζ ε - FplusIter P R Finf k ζ ε| +
          |FminusLim P R Finf ζ ε - FminusIter P R Finf k ζ ε|) /
          (R.τ ζ * Real.sqrt (2 * (ε - P.W ζ))) =
      ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ := by
  refine setIntegral_congr_fun measurableSet_Ioi fun ζ _ => ?_
  have hint_lim := integrableOn_density_bound P (FplusLim P R Finf) (FminusLim P R Finf)
    (measurable_FplusLim P R hFinf_meas) (measurable_FminusLim P R hFinf_meas)
    (FplusLim_nonneg P R hFinf_meas hA.le hFinf) (FminusLim_nonneg P R hFinf_meas hA.le hFinf)
    (FplusLim_le_bound P R hFinf_meas hA.le hFinf)
    (FminusLim_le_bound P R hFinf_meas hA.le hFinf) ζ
  have hint_k := integrableOn_density_bound P (FplusIter P R Finf k) (FminusIter P R Finf k)
    (measurable_FplusIter P R hFinf_meas k) (measurable_FminusIter P R hFinf_meas k)
    (FplusIter_nonneg P R hFinf_meas hA.le hFinf k)
    (FminusIter_nonneg P R hFinf_meas hA.le hFinf k)
    (FplusIter_le_bound P R hFinf_meas hA.le hFinf k)
    (FminusIter_le_bound P R hFinf_meas hA.le hFinf k) ζ
  rw [abs_of_nonneg (sub_nonneg.mpr (nIter_le_lim P R hFinf_meas hA.le hFinf k ζ)),
    nLim_eq_density P R hFinf_meas hA.le hFinf ζ, nIter_eq_density P R Finf k ζ,
    densityOf_def, densityOf_def, ← integral_sub hint_lim hint_k, div_eq_inv_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ε _ => ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (FplusIter_le_lim P R hFinf_meas hA.le hFinf k ζ ε)),
    abs_of_nonneg (sub_nonneg.mpr (FminusIter_le_lim P R hFinf_meas hA.le hFinf k ζ ε)),
    div_eq_mul_inv, mul_inv]
  ring

/-- Weighted `L¹` identity between `F_± - F_±^k` and `n - n^k` in the full-line `ε ∈ ℝ`
indicator form matching Theorem 2. -/
lemma weighted_F_diff_eq_weighted_n_diff_real (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (k : ℕ) :
    ∫ ζ in Ioi (0 : ℝ), ∫ ε : ℝ,
        (if P.W ζ < ε then
          (|FplusLim P R Finf ζ ε - FplusIter P R Finf k ζ ε| +
            |FminusLim P R Finf ζ ε - FminusIter P R Finf k ζ ε|) /
            (R.τ ζ * Real.sqrt (2 * (ε - P.W ζ)))
        else 0) =
      ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ := by
  rw [← weighted_F_diff_eq_weighted_n_diff P R hFinf_meas hA hFinf k]
  refine setIntegral_congr_fun measurableSet_Ioi fun ζ _ => ?_
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
  simp only [indicator_apply, mem_Ioi]

/-- **Theorem 2 (`thrm-exp-conv`)**: Under `0 ≤ F_∞(-√(2ε)) ≤ (A / √(2π)) exp(-ε)` with `A > 0`,
the contraction constant satisfies `0 < 𝓛 < 1`, the sequences `{n^k}` and `{F_±^k}` are
non-negative and non-decreasing in `k`, and they converge exponentially fast to their limits
`n` and `F_±` in the weighted `L¹` spaces:
- `∫_0^∞ |n(ζ) - n^k(ζ)| / τ(ζ) dζ < A ℓ e^{|W_min|} 𝓛^k → 0`,
- `∫_0^∞ ∫_{-∞}^∞ (|F_+ - F_+^k| + |F_- - F_-^k|) 1_{ε > W(ζ)} / (τ(ζ) √(2(ε - W(ζ)))) dε dζ
  < A ℓ e^{|W_min|} 𝓛^k → 0`. -/
theorem thrm_exp_conv (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    (0 < Lrate P R ∧ Lrate P R < 1) ∧
    (∀ k m, k ≤ m → ∀ ζ,
      0 ≤ nIter P R Finf k ζ ∧ nIter P R Finf k ζ ≤ nIter P R Finf m ζ ∧
      0 ≤ nLim P R Finf ζ) ∧
    (∀ k m, k ≤ m → ∀ ζ ε,
      0 ≤ FplusIter P R Finf k ζ ε ∧ FplusIter P R Finf k ζ ε ≤ FplusIter P R Finf m ζ ε ∧
      0 ≤ FplusLim P R Finf ζ ε ∧
      0 ≤ FminusIter P R Finf k ζ ε ∧ FminusIter P R Finf k ζ ε ≤ FminusIter P R Finf m ζ ε ∧
      0 ≤ FminusLim P R Finf ζ ε) ∧
    (∀ k : ℕ,
      ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ <
        A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ k) ∧
    Tendsto
      (fun k : ℕ => ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ)
      atTop (𝓝 0) ∧
    (∀ k : ℕ,
      ∫ ζ in Ioi (0 : ℝ), ∫ ε : ℝ,
        (if P.W ζ < ε then
          (|FplusLim P R Finf ζ ε - FplusIter P R Finf k ζ ε| +
            |FminusLim P R Finf ζ ε - FminusIter P R Finf k ζ ε|) /
            (R.τ ζ * Real.sqrt (2 * (ε - P.W ζ)))
        else 0) <
        A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ k) ∧
    Tendsto
      (fun k : ℕ => ∫ ζ in Ioi (0 : ℝ), ∫ ε : ℝ,
        (if P.W ζ < ε then
          (|FplusLim P R Finf ζ ε - FplusIter P R Finf k ζ ε| +
            |FminusLim P R Finf ζ ε - FminusIter P R Finf k ζ ε|) /
            (R.τ ζ * Real.sqrt (2 * (ε - P.W ζ)))
        else 0))
      atTop (𝓝 0) := by
  have hL := Lrate_pos_and_lt_one P R
  have hn_bound : ∀ k : ℕ,
      ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ <
        A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ k := by
    intro k
    have habs_eq : ∀ j : ℕ,
        ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf j ζ| / R.τ ζ =
          ∫ ζ in Ioi (0 : ℝ), (nLim P R Finf ζ - nIter P R Finf j ζ) / R.τ ζ := fun j =>
      setIntegral_congr_fun measurableSet_Ioi fun ζ _ => by
        rw [abs_of_nonneg (sub_nonneg.mpr (nIter_le_lim P R hFinf_meas hA.le hFinf j ζ))]
    rw [habs_eq k]
    induction k with
    | zero => simpa [nIter_zero] using weighted_nLim_lt P R hFinf_meas hA hFinf
    | succ k ih =>
        calc ∫ ζ in Ioi (0 : ℝ), (nLim P R Finf ζ - nIter P R Finf (k + 1) ζ) / R.τ ζ
            ≤ Lrate P R *
                ∫ s in Ioi (0 : ℝ), (nLim P R Finf s - nIter P R Finf k s) / R.τ s :=
              weighted_nLim_sub_nIter_succ_le P R hFinf_meas hA hFinf k
          _ < Lrate P R * (A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ k) :=
              mul_lt_mul_of_pos_left ih hL.1
          _ = A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ (k + 1) := by rw [pow_succ]; ring
  have hn_tendsto : Tendsto
      (fun k : ℕ => ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ)
      atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ => A * R.ℓ * Real.exp |P.WMin| * (Lrate P R) ^ k)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A * R.ℓ * Real.exp |P.WMin|)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hL.1.le hL.2)
    refine squeeze_zero (fun k => setIntegral_nonneg measurableSet_Ioi fun ζ hζ =>
      div_nonneg (abs_nonneg _) (R.τ_pos (mem_Ioi.mp hζ).le).le)
      (fun k => (hn_bound k).le) htop
  refine ⟨hL, ?_, ?_, hn_bound, hn_tendsto, ?_, ?_⟩
  · intro k m hkm ζ
    exact ⟨nIter_nonneg P R hFinf_meas hA.le hFinf k ζ,
      nIter_mono P R hFinf_meas hA.le hFinf hkm ζ,
      nLim_nonneg P R hFinf_meas hA.le hFinf ζ⟩
  · intro k m hkm ζ ε
    exact ⟨FplusIter_nonneg P R hFinf_meas hA.le hFinf k ζ ε,
      FplusIter_mono P R hFinf_meas hA.le hFinf hkm ζ ε,
      FplusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε,
      FminusIter_nonneg P R hFinf_meas hA.le hFinf k ζ ε,
      FminusIter_mono P R hFinf_meas hA.le hFinf hkm ζ ε,
      FminusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε⟩
  · intro k
    rw [weighted_F_diff_eq_weighted_n_diff_real P R hFinf_meas hA hFinf k]
    exact hn_bound k
  · have hfun : (fun k : ℕ => ∫ ζ in Ioi (0 : ℝ), ∫ ε : ℝ,
        (if P.W ζ < ε then
          (|FplusLim P R Finf ζ ε - FplusIter P R Finf k ζ ε| +
            |FminusLim P R Finf ζ ε - FminusIter P R Finf k ζ ε|) /
            (R.τ ζ * Real.sqrt (2 * (ε - P.W ζ)))
        else 0)) =
      fun k : ℕ => ∫ ζ in Ioi (0 : ℝ), |nLim P R Finf ζ - nIter P R Finf k ζ| / R.τ ζ :=
      funext fun k => weighted_F_diff_eq_weighted_n_diff_real P R hFinf_meas hA hFinf k
    rw [hfun]
    exact hn_tendsto

end Papers.arxiv_2404_09099

end
