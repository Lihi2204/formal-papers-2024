module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On global
   solutions of quasilinear second-order elliptic inequalities", arXiv:2401.07095 (v1),
   https://arxiv.org/abs/2401.07095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07095.Basic
public import Papers.arxiv_2401_07095.PreliminaryEstimates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Nonexistence of Nontrivial Global Carathéodory Elliptic Supersolutions

Under standard Lean axioms, this module formalizes Theorem 2.1 (`\label{T2.1}`, `\eqref{T2.1.1}`)
and its dyadic energy proof (`\eqref{PT2.1}`–`\eqref{PT2.6}`) from Section 2 and Section 3 of
Kon'kov–Shishkov (`arXiv:2401.07095v1`):

* For `1 < p < N`, `ε > 0`, a Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, and a
  nonlinearity `f : ℝ → ℝ` satisfying `∀ ζ ≥ 0, 0 ≤ f ζ` and `MonotoneOn f (Icc 0 ε)`, if the
  critical Keller–Osserman-type integral near zero diverges:
  `¬ IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + N * (p - 1) / (N - p))) (Ioo 0 ε) volume`
  (equivalently, `∫⁻ ζ in Ioo 0 ε, ENNReal.ofReal (f ζ / ζ ^ (1 + N * (p - 1) / (N - p))) = ⊤`),
  then every nonnegative global weak supersolution `u` of `-div A(x, ∇u) ≥ f(u)` with
  `essInfUniv u = 0` vanishes almost everywhere (`u =ᵐ[volume] 0`).

## Main declarations

* `Papers.«arxiv-2401.07095».lintegral_eq_top_iff_not_integrableOn_of_monotoneOn`: equivalence
  between non-integrability and divergence to `⊤` of the Lebesgue integral for nonnegative
  monotone nonlinearities on `(0, ε)`.
* `Papers.«arxiv-2401.07095».theorem_2_1`: Liouville nonexistence theorem (`\label{T2.1}`)
  stated as the exact complement of `theorem_2_2`'s `IntegrableOn` hypothesis.
* `Papers.«arxiv-2401.07095».theorem_2_1_lintegral`: equivalent form stated directly with
  `∫⁻ ζ in Ioo 0 ε, ... = ⊤`.

## Source correspondence

* `main.tex` (`arXiv:2401.07095v1`) Section 2 (`\label{T2.1}`,
  `\eqref{T2.1.1}`) and Section 3 (Proof of Theorem 2.1, `\eqref{PT2.1}`–`\eqref{PT2.6}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2401_07095

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Monotone Clamping, Divergence Equivalence, and Strict Positivity Near Zero -/

section MonotoneDivergence

private def clampMonotoneOn (f : ℝ → ℝ) (ε : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then f 0 else if t ≤ ε then f t else f ε

private lemma clampMonotoneOn_monotone {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc 0 ε)) :
    Monotone (clampMonotoneOn f ε) := by
  intro x y hxy
  dsimp only [clampMonotoneOn]
  split_ifs with hx0 hy0 hyε hxε hy0' hyε' hy0'' hyε''
  · exact le_rfl
  · exact hf_mono ⟨le_rfl, hε⟩ ⟨(not_le.mp hy0).le, hyε⟩ (not_le.mp hy0).le
  · exact hf_mono ⟨le_rfl, hε⟩ ⟨hε, le_rfl⟩ hε
  · linarith
  · exact hf_mono ⟨(not_le.mp hx0).le, hxε⟩ ⟨(not_le.mp hy0').le, hyε'⟩ hxy
  · exact hf_mono ⟨(not_le.mp hx0).le, hxε⟩ ⟨hε, le_rfl⟩ hxε
  · linarith
  · linarith
  · exact le_rfl

private lemma clampMonotoneOn_eqOn {ε : ℝ} {f : ℝ → ℝ} :
    EqOn (clampMonotoneOn f ε) f (Ioo 0 ε) := fun t ht ↦ by
  dsimp only [clampMonotoneOn]
  split_ifs with h1 h2
  · linarith [ht.1]
  · rfl
  · linarith [ht.2]

private lemma aestronglyMeasurable_div_rpow_of_monotoneOn {ε γ : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc 0 ε)) :
    AEStronglyMeasurable (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (volume.restrict (Ioo 0 ε)) := by
  have hcm : Measurable (clampMonotoneOn f ε) :=
    (clampMonotoneOn_monotone hε.le hf_mono).measurable
  have hdiv : Measurable (fun ζ : ℝ ↦ clampMonotoneOn f ε ζ / ζ ^ γ) :=
    hcm.div (measurable_id.pow_const γ)
  refine hdiv.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
  exact congrArg (· / ζ ^ γ) (clampMonotoneOn_eqOn hζ)

/-- For a nonnegative function `f` that is monotone on `[0, ε]` (`ε > 0`) and any real exponent `γ`,
non-integrability of `ζ ↦ f ζ / ζ ^ γ` on `(0, ε)` is equivalent to divergence of its Lebesgue
integral to `⊤`. -/
theorem lintegral_eq_top_iff_not_integrableOn_of_monotoneOn {ε γ : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε)) :
    (∫⁻ ζ in Ioo 0 ε, ENNReal.ofReal (f ζ / ζ ^ γ) ∂volume = ⊤) ↔
      ¬ IntegrableOn (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (Ioo 0 ε) volume := by
  have hm := aestronglyMeasurable_div_rpow_of_monotoneOn (γ := γ) hε hf_mono
  have hlint_eq : ∫⁻ ζ in Ioo 0 ε, ‖f ζ / ζ ^ γ‖ₑ ∂volume =
      ∫⁻ ζ in Ioo 0 ε, ENNReal.ofReal (f ζ / ζ ^ γ) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
    exact Real.eNorm_eq_ofReal (div_nonneg (hf_nonneg ζ hζ.1.le) (Real.rpow_nonneg hζ.1.le γ))
  constructor
  · intro htop hint
    have hfin : ∫⁻ ζ in Ioo 0 ε, ‖f ζ / ζ ^ γ‖ₑ ∂volume < ⊤ := hint.2
    rw [hlint_eq, htop] at hfin
    exact lt_irrefl ⊤ hfin
  · intro hnot
    by_contra hne
    refine hnot ⟨hm, ?_⟩
    rw [HasFiniteIntegral, hlint_eq]
    exact lt_top_iff_ne_top.mpr hne

private lemma pos_of_mem_Ioo_of_not_integrableOn {ε γ : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hdiv : ¬ IntegrableOn (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (Ioo 0 ε) volume)
    {ζ : ℝ} (hζ : ζ ∈ Ioo 0 ε) : 0 < f ζ := by
  by_contra hle
  push Not at hle
  have hfζ0 : f ζ = 0 := le_antisymm hle (hf_nonneg ζ hζ.1.le)
  have hleft : IntegrableOn (fun t : ℝ ↦ f t / t ^ γ) (Ioo 0 ζ) volume := by
    have hzero : EqOn (fun t : ℝ ↦ f t / t ^ γ) (fun _ ↦ 0) (Ioo 0 ζ) := fun t ht ↦ by
      have hft0 : f t = 0 := le_antisymm
        ((hf_mono ⟨ht.1.le, (ht.2.trans hζ.2).le⟩ ⟨hζ.1.le, hζ.2.le⟩ ht.2.le).trans_eq hfζ0)
        (hf_nonneg t ht.1.le)
      simp [hft0]
    exact (integrableOn_zero (s := Ioo 0 ζ) (μ := volume)).congr_fun hzero.symm measurableSet_Ioo
  have hright : IntegrableOn (fun t : ℝ ↦ f t / t ^ γ) (Ico ζ ε) volume := by
    have hfin : volume (Ico ζ ε) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
    have hsub : Ico ζ ε ⊆ Ioo 0 ε := fun t ht ↦ ⟨hζ.1.trans_le ht.1, ht.2⟩
    have hm_r : AEStronglyMeasurable (fun t : ℝ ↦ f t / t ^ γ) (volume.restrict (Ico ζ ε)) :=
      (aestronglyMeasurable_div_rpow_of_monotoneOn (γ := γ) hε hf_mono).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine (integrableOn_const (C := f ε * max (ζ ^ (-γ)) (ε ^ (-γ))) hfin).mono' hm_r ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht_pos : 0 < t := hζ.1.trans_le ht.1
    rw [Real.norm_of_nonneg (div_nonneg (hf_nonneg t ht_pos.le) (Real.rpow_nonneg ht_pos.le γ)),
      div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    have hft : f t ≤ f ε := hf_mono ⟨ht_pos.le, ht.2.le⟩ ⟨hε.le, le_rfl⟩ ht.2.le
    have hpow : t ^ (-γ) ≤ max (ζ ^ (-γ)) (ε ^ (-γ)) := by
      rcases le_or_gt (-γ) 0 with hle0 | hgt0
      · exact (Real.rpow_le_rpow_of_nonpos hζ.1 ht.1 hle0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow ht_pos.le ht.2.le hgt0.le).trans (le_max_right _ _)
    exact mul_le_mul hft hpow (Real.rpow_nonneg ht_pos.le (-γ)) (hf_nonneg ε hε.le)
  have hunion : Ioo 0 ε = Ioo 0 ζ ∪ Ico ζ ε := (Set.Ioo_union_Ico_eq_Ioo hζ.1 hζ.2.le).symm
  exact hdiv (hunion ▸ hleft.union hright)

private lemma lintegral_rpow_neg_ge_sub_div {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 1 < α) :
    (b - a) / b ^ α ≤ ∫ ζ in Ioo a b, ζ ^ (-α) ∂volume := by
  have hb : 0 < b := ha.trans_le hab
  have hcont : ContinuousOn (fun ζ : ℝ ↦ ζ ^ (-α)) (Icc a b) := fun ζ hζ ↦
    (Real.continuousAt_rpow_const ζ (-α) (Or.inl (ha.trans_le hζ.1).ne')).continuousWithinAt
  have hint_Icc : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (-α)) (Icc a b) volume :=
    hcont.integrableOn_Icc
  have hint_Ioo : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (-α)) (Ioo a b) volume :=
    hint_Icc.mono_set Ioo_subset_Icc_self
  have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hconst : (b - a) / b ^ α = ∫ _ in Ioo a b, b ^ (-α) ∂volume := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.rpow_neg hb.le, div_eq_mul_inv]
  rw [hconst]
  refine setIntegral_mono_on (integrableOn_const hfin) hint_Ioo measurableSet_Ioo fun ζ hζ ↦ ?_
  have hα0 : -α ≤ 0 := by linarith
  exact Real.rpow_le_rpow_of_nonpos (ha.trans hζ.1) hζ.2.le hα0

private lemma setIntegral_Ioo_rpow_neg_le {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 1 < α) :
    ∫ ζ in Ioo a b, ζ ^ (-α) ∂volume ≤ (α - 1)⁻¹ * a ^ (1 - α) := by
  have hb : 0 < b := ha.trans_le hab
  have hα_ne : -α ≠ -1 := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hEq : ∫ ζ in Ioo a b, ζ ^ (-α) ∂volume = ∫ ζ in a..b, ζ ^ (-α) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]
  have h0not : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; intro h0; linarith [h0.1]
  rw [hEq, integral_rpow (Or.inr ⟨hα_ne, h0not⟩)]
  have h1 : (b ^ (-α + 1) - a ^ (-α + 1)) / (-α + 1) =
      (α - 1)⁻¹ * (a ^ (1 - α) - b ^ (1 - α)) := by
    rw [show -α + 1 = 1 - α by ring, div_eq_mul_inv]
    have hden : (1 - α)⁻¹ = -(α - 1)⁻¹ := by
      rw [show 1 - α = -(α - 1) by ring, inv_neg]
    rw [hden]; ring
  rw [h1]
  have hb_nn : 0 ≤ b ^ (1 - α) := Real.rpow_nonneg hb.le (1 - α)
  nlinarith [inv_pos.mpr hα1]

private lemma finite_descent_cover {y : ℕ → ℝ} {M : ℕ} {δ : ℝ} (hyM : y M < δ) :
    Ioo δ (y 0) ⊆
      (⋃ i ∈ Finset.range M, Ioo (y (i + 1)) (y i)) ∪
        (((Finset.range (M + 1)).image y : Finset ℝ) : Set ℝ) := by
  intro ζ hζ
  by_cases hmem : ζ ∈ (((Finset.range (M + 1)).image y : Finset ℝ) : Set ℝ)
  · exact Or.inr hmem
  · refine Or.inl ?_
    have hex : ∃ k : ℕ, k ≤ M ∧ y k < ζ := ⟨M, le_rfl, hyM.trans hζ.1⟩
    classical
    let k₀ : ℕ := Nat.find hex
    have hk₀ : k₀ ≤ M ∧ y k₀ < ζ := Nat.find_spec hex
    have hk₀_ne : k₀ ≠ 0 := by
      intro h0
      have hlt : y 0 < ζ := h0 ▸ hk₀.2
      exact hlt.not_ge hζ.2.le
    obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
    have hi_lt : i < M := by omega
    have hyi_ge : ζ ≤ y i := by
      by_contra hlt
      push Not at hlt
      have hle := Nat.find_min' hex ⟨Nat.le_of_lt hi_lt, hlt⟩
      omega
    have hyi_ne : y i ≠ ζ := fun heq ↦ hmem <| by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr (by omega), heq⟩
    have hyi1_lt : y (i + 1) < ζ := by
      have h' : k₀ = i + 1 := hi_eq
      rw [← h']; exact hk₀.2
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi_lt, hyi1_lt,
      lt_of_le_of_ne hyi_ge hyi_ne.symm⟩

private lemma lintegral_scale_Ioo {μ b : ℝ} (hμ : 0 < μ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 (μ * b), g t ∂volume =
      ENNReal.ofReal μ * ∫⁻ ζ in Ioo 0 b, g (μ * ζ) ∂volume := by
  have hST : ∀ s : ℝ, s ∈ Ioo 0 b ↔ μ * s ∈ Ioo 0 (μ * b) := fun s ↦
    ⟨fun ⟨h0, h1⟩ ↦ ⟨mul_pos hμ h0, mul_lt_mul_of_pos_left h1 hμ⟩,
      fun ⟨h0, h1⟩ ↦ ⟨(mul_pos_iff_of_pos_left hμ).mp h0, (mul_lt_mul_iff_right₀ hμ).mp h1⟩⟩
  have hsub : Ioo (0 : ℝ) b ⊆ Ici 0 := fun _ h ↦ h.1.le
  have h := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hμ measurableSet_Ioo hST hsub 0
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one] at h
  rw [h, ← mul_assoc, ENNReal.ofReal_inv_of_pos hμ,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hμ).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma integrableOn_div_rpow_of_lintegral_prefix_lt_top {ε γ b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hpref : ∫⁻ t in Ioo 0 b, ENNReal.ofReal (f t / t ^ γ) ∂volume < ⊤) :
    IntegrableOn (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (Ioo 0 ε) volume := by
  set c : ℝ := min b ε
  have hc_pos : 0 < c := lt_min hb hε
  have hc_le_b : c ≤ b := min_le_left b ε
  have hc_le_ε : c ≤ ε := min_le_right b ε
  have hm_all := aestronglyMeasurable_div_rpow_of_monotoneOn (γ := γ) hε hf_mono
  have hleft : IntegrableOn (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (Ioo 0 c) volume := by
    have hsub : Ioo 0 c ⊆ Ioo 0 ε := Ioo_subset_Ioo_right hc_le_ε
    refine ⟨hm_all.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ζ in Ioo 0 c, ‖f ζ / ζ ^ γ‖ₑ ∂volume =
        ∫⁻ ζ in Ioo 0 c, ENNReal.ofReal (f ζ / ζ ^ γ) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      exact Real.eNorm_eq_ofReal (div_nonneg (hf_nonneg ζ hζ.1.le) (Real.rpow_nonneg hζ.1.le γ))
    rw [hcongr]
    exact (lintegral_mono_set (Ioo_subset_Ioo_right hc_le_b)).trans_lt hpref
  have hright : IntegrableOn (fun ζ : ℝ ↦ f ζ / ζ ^ γ) (Ico c ε) volume := by
    have hfin : volume (Ico c ε) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
    have hsub : Ico c ε ⊆ Ioo 0 ε := fun t ht ↦ ⟨hc_pos.trans_le ht.1, ht.2⟩
    refine (integrableOn_const (C := f ε * max (c ^ (-γ)) (ε ^ (-γ))) hfin).mono'
      (hm_all.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht_pos : 0 < t := hc_pos.trans_le ht.1
    rw [Real.norm_of_nonneg (div_nonneg (hf_nonneg t ht_pos.le) (Real.rpow_nonneg ht_pos.le γ)),
      div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    have hft : f t ≤ f ε := hf_mono ⟨ht_pos.le, ht.2.le⟩ ⟨hε.le, le_rfl⟩ ht.2.le
    have hpow : t ^ (-γ) ≤ max (c ^ (-γ)) (ε ^ (-γ)) := by
      rcases le_or_gt (-γ) 0 with hle0 | hgt0
      · exact (Real.rpow_le_rpow_of_nonpos hc_pos ht.1 hle0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow ht_pos.le ht.2.le hgt0.le).trans (le_max_right _ _)
    exact mul_le_mul hft hpow (Real.rpow_nonneg ht_pos.le (-γ)) (hf_nonneg ε hε.le)
  have hunion : Ioo 0 ε = Ioo 0 c ∪ Ico c ε := (Set.Ioo_union_Ico_eq_Ioo hc_pos hc_le_ε).symm
  exact hunion ▸ hleft.union hright

end MonotoneDivergence

/-! ### 2. Nonexistence Theorem (Theorem 2.1, `\label{T2.1}`) -/

section MainNonexistence

/-- For `1 < p < N`, `ε > 0`, any Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, and any
nonnegative nonlinearity `f : ℝ → ℝ` that is nondecreasing on `[0, ε]` and satisfies the critical
divergence condition
`¬ IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + N * (p - 1) / (N - p))) (Ioo 0 ε) volume`,
every nonnegative global weak supersolution `u` of `-div A(x, ∇u) ≥ f(u)` in `ℝ^[N]` with
`essInfUniv u = 0` vanishes almost everywhere (`u =ᵐ[volume] 0`). -/
theorem theorem_2_1 {N : ℕ} {p C₁ C₂ ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) (hε : 0 < ε)
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_div : ¬ IntegrableOn
      (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) (Ioo 0 ε) volume)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u) (hinf : essInfUniv u = 0) :
    u =ᵐ[volume] 0 := by
  by_contra hne
  obtain ⟨_, hC₁, hC₂, _, _⟩ := EllipticPDE.isCaratheodoryPElliptic_iff.mp hA
  obtain ⟨hu_nn, hsup⟩ := isGlobalSupersol_iff.mp hsol
  obtain ⟨hloc, hfu_loc, _⟩ := EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup
  have hN1 : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have h0 : N = 0 := Nat.lt_one_iff.mp hlt
    subst h0; simp at hpN; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hN_pos : (0 : ℝ) < (N : ℝ) := hp0.trans hpN
  set α : ℝ := (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set γ : ℝ := 1 + α
  have hγ_gt1 : 1 < γ := by dsimp only [γ]; linarith
  have hf_pos : ∀ ζ ∈ Ioo 0 ε, 0 < f ζ := fun ζ hζ ↦
    pos_of_mem_Ioo_of_not_integrableOn (γ := γ) hε hf_nonneg hf_mono hf_div hζ
  have hhom : IsGlobalHomogSupersol A p u grad_u :=
    hsol.to_homog (fun t ht ↦ hf_nonneg t ht)
  obtain ⟨hball_pos, _⟩ := ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero hpN hA hhom hne
  obtain ⟨r₀, c_vol, hr₀, hc_vol, hdens⟩ :=
    exists_r0_sublevel_ball_annulus_density hp hpN hC₁ hC₂ hε hA hhom hinf
  obtain ⟨C₀, hC₀_pos, hcor⟩ := corollary_3_2 (N := N) hp hpN hC₁ hC₂
  have hnull_Ω : NullMeasurableSet (sublevelSet ε u) volume := by
    have hm : AEMeasurable u volume := by
      have h1 := (EllipticPDE.isLocW1pOn_iff.mp hloc).1.locallyIntegrableOn.aestronglyMeasurable
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1.aemeasurable
    have heq : sublevelSet ε u = u ⁻¹' Iio ε := by rw [sublevelSet_def]; rfl
    rw [heq]
    exact hm.nullMeasurable measurableSet_Iio
  have hfu_int_ball : ∀ r > 0, IntegrableOn (fun x ↦ f (u x)) (Metric.ball (0 : ℝ^[N]) r) volume :=
    fun r _ ↦ by
      have h1 : LocallyIntegrable (fun x ↦ f (u x)) volume := by
        simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hfu_loc
      exact (h1.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  set ω : ℝ := (volume (Metric.ball (0 : ℝ^[N]) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set r : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ i * r₀
  have hr_pos : ∀ i : ℕ, 0 < r i := fun i ↦ mul_pos (pow_pos two_pos i) hr₀
  have hr_ge : ∀ i : ℕ, r₀ ≤ r i := fun i ↦ by
    dsimp only [r]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ one_le_two
    nlinarith
  have hr_succ : ∀ i : ℕ, r (i + 1) = 2 * r i := fun i ↦ by
    dsimp only [r]; rw [pow_succ']; ring
  set E : ℕ → ℝ := fun i ↦
    ∫ x in sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i), f (u x) ∂volume
  set σ : ℝ := (C₀ * ω) ^ (-(1 / (p - 1)))
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (mul_pos hC₀_pos hω_pos) _
  set y : ℕ → ℝ := fun i ↦ (E i / (r i) ^ ((N : ℝ) - p)) ^ (1 / (p - 1))
  have hm_eq : ∀ i : ℕ,
      essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) =
        essInfSet (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i)) u := fun i ↦ by
    have hdens_i := (hdens (r i) (hr_ge i)).1
    have hpos_m : volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i)) ≠ 0 := by
      intro h0
      rw [h0, ENNReal.toReal_zero] at hdens_i
      linarith [mul_pos hc_vol (pow_pos (hr_pos i) N)]
    exact essInfBall_sublevelTrunc_eq hpos_m
  have hm_in_Ioo : ∀ i : ℕ,
      essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) ∈ Ioo 0 ε := fun i ↦ by
    have hdens_i := (hdens (r i) (hr_ge i)).1
    have hpos_m : volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i)) ≠ 0 := by
      intro h0
      rw [h0, ENNReal.toReal_zero] at hdens_i
      linarith [mul_pos hc_vol (pow_pos (hr_pos i) N)]
    have hlt_ε : essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) < ε := by
      rw [hm_eq i]
      exact (essInfBall_sublevelTrunc_eq_sublevelSet hpos_m
        (ae_mono Measure.restrict_le_self hu_nn)).2
    have hpos_tr : 0 < essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) := by
      have hmb := hball_pos (r i) (hr_pos i)
      have hc_pos : 0 < min (essInfBall (0 : ℝ^[N]) (r i) u) ε := lt_min hmb hε
      have htr_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) (r i))),
          0 ≤ sublevelTrunc ε u x :=
        ae_mono Measure.restrict_le_self (sublevelTrunc_ae_nonneg_of_ae_nonneg hε.le hu_nn)
      have hae_min : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) (r i))),
          min (essInfBall (0 : ℝ^[N]) (r i) u) ε ≤ sublevelTrunc ε u x := by
        have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) (r i))),
            essInfBall (0 : ℝ^[N]) (r i) u ≤ u x :=
          (le_essInfBall_iff (hr_pos i) (ae_mono Measure.restrict_le_self hu_nn)).mp le_rfl
        filter_upwards [h1] with x hx
        rw [sublevelTrunc_apply]
        exact min_le_min hx le_rfl
      exact hc_pos.trans_le ((le_essInfBall_iff (hr_pos i) htr_nn).mpr hae_min)
    exact ⟨hpos_tr, hlt_ε⟩
  have hE_pos : ∀ i : ℕ, 0 < E i := fun i ↦ by
    set S := sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i)
    have hdens_i := (hdens (r i) (hr_ge i)).1
    have hS_pos_real : 0 < (volume S).toReal :=
      lt_of_lt_of_le (mul_pos hc_vol (pow_pos (hr_pos i) N)) hdens_i
    have hS_ne0 : volume S ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hS_pos_real; linarith
    have hS_ne_top : volume S ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hS_meas : NullMeasurableSet S volume :=
      hnull_Ω.inter measurableSet_ball.nullMeasurableSet
    set m := essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)
    have hm_ioo := hm_in_Ioo i
    have hfm_pos : 0 < f m := hf_pos m hm_ioo
    have hae_m : ∀ᵐ x ∂(volume.restrict S), m ≤ u x := by
      have hm' : m = essInfSet S u := hm_eq i
      rw [hm']
      exact (le_essInfSet_iff hS_ne0
        (nonempty_essInfSet_of_ae_nonneg (ae_mono Measure.restrict_le_self hu_nn))).mp le_rfl
    have hae_lt : ∀ᵐ x ∂(volume.restrict S), u x < ε :=
      (ae_restrict_mem₀ hS_meas).mono fun _ hx ↦ mem_sublevelSet_iff.mp hx.1
    have hlow : f m * (volume S).toReal ≤ E i := by
      have hc : f m * (volume S).toReal = ∫ _ in S, f m ∂volume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [hc]
      refine setIntegral_mono_ae_restrict (integrableOn_const hS_ne_top)
        ((hfu_int_ball (r i) (hr_pos i)).mono_set Set.inter_subset_right) ?_
      filter_upwards [hae_m, hae_lt] with x h1 h2
      exact hf_mono ⟨hm_ioo.1.le, hm_ioo.2.le⟩ ⟨hm_ioo.1.le.trans h1, h2.le⟩ h1
    exact (mul_pos hfm_pos hS_pos_real).trans_le hlow
  have hy_pos : ∀ i : ℕ, 0 < y i := fun i ↦
    Real.rpow_pos_of_pos (div_pos (hE_pos i) (Real.rpow_pos_of_pos (hr_pos i) _)) _
  have hσy_le_m : ∀ i : ℕ,
      σ * y i ≤ essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) := fun i ↦ by
    have hcor_i := hcor hε hA (fun t ht ↦ hf_nonneg t ht) hsol (hr_pos i)
    have hBr : (volume (Metric.ball (0 : ℝ^[N]) (r i))).toReal = (r i) ^ N * ω :=
      volume_real_ball_eq 0 (hr_pos i)
    rw [hBr] at hcor_i
    have hri_pos : 0 < r i := hr_pos i
    have hCω_pos : 0 < C₀ * ω := mul_pos hC₀_pos hω_pos
    have hpow_id : (r i) ^ N * (r i) ^ (-p) = (r i) ^ ((N : ℝ) - p) := by
      rw [← Real.rpow_natCast (r i) N, ← Real.rpow_add hri_pos, sub_eq_add_neg]
    have hE_le : (C₀ * ω)⁻¹ * (E i / (r i) ^ ((N : ℝ) - p)) ≤
        (essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)) ^ (p - 1) := by
      have h1 : E i ≤ (C₀ * ω) * (r i) ^ ((N : ℝ) - p) *
          (essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)) ^ (p - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hcor_i (mul_pos (pow_pos hri_pos N) hω_pos).le
        have hlhs : ((r i) ^ N * ω) * (((r i) ^ N * ω)⁻¹ * E i) = E i := by
          field_simp [(pow_pos hri_pos N).ne', hω_pos.ne']
        rw [hlhs] at hmul
        refine hmul.trans_eq ?_
        calc (r i) ^ N * ω * (C₀ * (r i) ^ (-p) *
                (essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)) ^ (p - 1))
            = (C₀ * ω) * ((r i) ^ N * (r i) ^ (-p)) *
                (essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)) ^ (p - 1) := by ring
          _ = (C₀ * ω) * (r i) ^ ((N : ℝ) - p) *
                (essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u)) ^ (p - 1) := by rw [hpow_id]
      rw [inv_mul_eq_div, div_le_iff₀ hCω_pos, div_le_iff₀ (Real.rpow_pos_of_pos hri_pos _)]
      nlinarith
    have hm_nn : 0 ≤ essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) := (hm_in_Ioo i).1.le
    have hbase_nn : 0 ≤ E i / (r i) ^ ((N : ℝ) - p) :=
      div_nonneg (hE_pos i).le (Real.rpow_nonneg hri_pos.le _)
    have hpow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hCω_pos.le) hbase_nn) hE_le
      (by positivity : 0 ≤ 1 / (p - 1))
    rw [← Real.rpow_mul hm_nn, mul_one_div_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (inv_nonneg.mpr hCω_pos.le) hbase_nn,
      Real.inv_rpow hCω_pos.le, ← Real.rpow_neg hCω_pos.le] at hpow
    exact hpow
  have hσy_lt_ε : ∀ i : ℕ, σ * y i < ε := fun i ↦ (hσy_le_m i).trans_lt (hm_in_Ioo i).2
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    have hr_top : Tendsto r atTop atTop := by
      have h2top : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ i) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      exact h2top.atTop_mul_const hr₀
    have hm_u_zero : Tendsto (fun i : ℕ ↦ essInfBall (0 : ℝ^[N]) (r i) u) atTop (𝓝 0) :=
      (tendsto_essInfBall_zero_of_essInfUniv_zero hu_nn hinf).comp hr_top
    have hσy_zero : Tendsto (fun i : ℕ ↦ σ * y i) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ mul_nonneg hσ_pos.le (hy_pos i).le) (fun i ↦ ?_) hm_u_zero
      refine (hσy_le_m i).trans ?_
      have htr_le : essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) ≤
          essInfBall (0 : ℝ^[N]) (r i) u := by
        refine (le_essInfBall_iff (hr_pos i) (ae_mono Measure.restrict_le_self hu_nn)).mpr ?_
        have htr_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) (r i))),
            0 ≤ sublevelTrunc ε u x :=
          ae_mono Measure.restrict_le_self (sublevelTrunc_ae_nonneg_of_ae_nonneg hε.le hu_nn)
        have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) (r i))),
            essInfBall (0 : ℝ^[N]) (r i) (sublevelTrunc ε u) ≤ sublevelTrunc ε u x :=
          (le_essInfBall_iff (hr_pos i) htr_nn).mp le_rfl
        filter_upwards [h1] with x hx
        exact hx.trans (sublevelTrunc_le_self ε u x)
      exact htr_le
    simpa only [inv_mul_cancel_left₀ hσ_pos.ne', mul_zero] using hσy_zero.const_mul σ⁻¹
  have hE_diff : ∀ i : ℕ,
      c_vol * (r i) ^ N * f (σ * y (i + 1)) ≤ E (i + 1) - E i := fun i ↦ by
    set S1 := sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r i)
    set S2 := sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (r (i + 1))
    set Sa := sublevelSet ε u ∩ annulus N (r i)
    have hS2_eq : S2 = S1 ∪ Sa := by
      ext x
      simp only [S1, S2, Sa, hr_succ i, Set.mem_inter_iff, Set.mem_union, annulus_def,
        Set.mem_sdiff]
      constructor
      · intro ⟨hΩ, h2⟩
        by_cases h1 : x ∈ Metric.ball (0 : ℝ^[N]) (r i)
        · exact Or.inl ⟨hΩ, h1⟩
        · exact Or.inr ⟨hΩ, h2, h1⟩
      · rintro (⟨hΩ, h1⟩ | ⟨hΩ, h2, _⟩)
        · exact ⟨hΩ, Metric.ball_subset_ball (by linarith [hr_pos i]) h1⟩
        · exact ⟨hΩ, h2⟩
    have hdisj : Disjoint S1 Sa := by
      rw [Set.disjoint_left]
      intro x hx1 hxa
      have hxa' : x ∈ Metric.ball (0 : ℝ^[N]) (2 * r i) \ Metric.ball (0 : ℝ^[N]) (r i) := by
        rw [← annulus_def]; exact hxa.2
      exact hxa'.2 hx1.2
    have hSa_meas : NullMeasurableSet Sa volume :=
      hnull_Ω.inter (measurableSet_annulus N (r i)).nullMeasurableSet
    have hann_sub : annulus N (r i) ⊆ Metric.ball (0 : ℝ^[N]) (2 * r i) := by
      rw [annulus_def]; exact Set.sdiff_subset
    have hint1 : IntegrableOn (fun x ↦ f (u x)) S1 volume :=
      (hfu_int_ball (r i) (hr_pos i)).mono_set Set.inter_subset_right
    have hinta : IntegrableOn (fun x ↦ f (u x)) Sa volume :=
      (hfu_int_ball (r (i + 1)) (hr_pos (i + 1))).mono_set
        (by rw [hr_succ i]; exact Set.inter_subset_right.trans hann_sub)
    have hE_add : E (i + 1) = E i + ∫ x in Sa, f (u x) ∂volume := by
      dsimp only [E]
      change ∫ x in S2, f (u x) ∂volume = _
      rw [hS2_eq, setIntegral_union₀ hdisj.aedisjoint hSa_meas hint1 hinta]
    have hsub_Sa_S2 : Sa ⊆ S2 := by rw [hS2_eq]; exact Set.subset_union_right
    have hS2_ne0 : volume S2 ≠ 0 := by
      intro h0
      have hd := (hdens (r (i + 1)) (hr_ge (i + 1))).1
      rw [h0, ENNReal.toReal_zero] at hd
      linarith [mul_pos hc_vol (pow_pos (hr_pos (i + 1)) N)]
    have hae_m2 : ∀ᵐ x ∂(volume.restrict Sa), σ * y (i + 1) ≤ u x := by
      have hm2 : ∀ᵐ x ∂(volume.restrict S2), essInfSet S2 u ≤ u x :=
        (le_essInfSet_iff hS2_ne0
          (nonempty_essInfSet_of_ae_nonneg (ae_mono Measure.restrict_le_self hu_nn))).mp le_rfl
      have h1 : ∀ᵐ x ∂(volume.restrict Sa), essInfSet S2 u ≤ u x :=
        ae_mono (Measure.restrict_mono hsub_Sa_S2 le_rfl) hm2
      have hle2 : σ * y (i + 1) ≤ essInfSet S2 u := by
        rw [← hm_eq (i + 1)]; exact hσy_le_m (i + 1)
      filter_upwards [h1] with x hx; exact hle2.trans hx
    have hae_lt2 : ∀ᵐ x ∂(volume.restrict Sa), u x < ε :=
      (ae_restrict_mem₀ hSa_meas).mono fun _ hx ↦ mem_sublevelSet_iff.mp hx.1
    have hSa_fin : volume Sa ≠ ⊤ :=
      ((measure_mono (Set.inter_subset_right.trans hann_sub)).trans_lt measure_ball_lt_top).ne
    have hlow_a : f (σ * y (i + 1)) * (volume Sa).toReal ≤ ∫ x in Sa, f (u x) ∂volume := by
      have hc : f (σ * y (i + 1)) * (volume Sa).toReal = ∫ _ in Sa, f (σ * y (i + 1)) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [hc]
      refine setIntegral_mono_ae_restrict (integrableOn_const hSa_fin) hinta ?_
      filter_upwards [hae_m2, hae_lt2] with x h1 h2
      exact hf_mono ⟨(mul_pos hσ_pos (hy_pos (i + 1))).le, (hσy_lt_ε (i + 1)).le⟩
        ⟨(mul_pos hσ_pos (hy_pos (i + 1))).le.trans h1, h2.le⟩ h1
    have hd_ann : c_vol * (r i) ^ N ≤ (volume Sa).toReal := (hdens (r i) (hr_ge i)).2
    have hfy_nn : 0 ≤ f (σ * y (i + 1)) :=
      hf_nonneg _ (mul_pos hσ_pos (hy_pos (i + 1))).le
    have hprod :
        c_vol * (r i) ^ N * f (σ * y (i + 1)) ≤ f (σ * y (i + 1)) * (volume Sa).toReal := by
      rw [mul_comm (f (σ * y (i + 1)))]
      exact mul_le_mul_of_nonneg_right hd_ann hfy_nn
    linarith [hprod.trans hlow_a]
  have hE_mono : ∀ i : ℕ, E i ≤ E (i + 1) := fun i ↦ by
    have h1 := hE_diff i
    have hnn : 0 ≤ c_vol * (r i) ^ N * f (σ * y (i + 1)) :=
      mul_nonneg (mul_nonneg hc_vol.le (pow_nonneg (hr_pos i).le N))
        (hf_nonneg _ (mul_pos hσ_pos (hy_pos (i + 1))).le)
    linarith
  set q : ℝ := (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))
  have hq_gt1 : 1 < q := Real.one_lt_rpow one_lt_two (div_pos hNp hp1)
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hy_ratio : ∀ i : ℕ, y i ≤ q * y (i + 1) := fun i ↦ by
    dsimp only [y]
    have hrat : E i / (r i) ^ ((N : ℝ) - p) ≤
        (2 : ℝ) ^ ((N : ℝ) - p) * (E (i + 1) / (r (i + 1)) ^ ((N : ℝ) - p)) := by
      rw [hr_succ i, Real.mul_rpow zero_le_two (hr_pos i).le]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) - p) := Real.rpow_pos_of_pos two_pos _
      have hrp : (0 : ℝ) < (r i) ^ ((N : ℝ) - p) := Real.rpow_pos_of_pos (hr_pos i) _
      have hrhs : (2 : ℝ) ^ ((N : ℝ) - p) *
          (E (i + 1) / ((2 : ℝ) ^ ((N : ℝ) - p) * (r i) ^ ((N : ℝ) - p))) =
          E (i + 1) / (r i) ^ ((N : ℝ) - p) := by
        field_simp [h2p.ne', hrp.ne']
      rw [hrhs]
      exact div_le_div_of_nonneg_right (hE_mono i) hrp.le
    have hbase_nn : 0 ≤ E (i + 1) / (r (i + 1)) ^ ((N : ℝ) - p) :=
      div_nonneg (hE_pos (i + 1)).le (Real.rpow_nonneg (hr_pos (i + 1)).le _)
    have hpow := Real.rpow_le_rpow (div_nonneg (hE_pos i).le (Real.rpow_nonneg (hr_pos i).le _))
      hrat (by positivity : 0 ≤ 1 / (p - 1))
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hbase_nn,
      ← Real.rpow_mul zero_le_two, mul_one_div] at hpow
    exact hpow
  set μ : ℝ := σ * q⁻¹
  have hμ_pos : 0 < μ := mul_pos hσ_pos (inv_pos.mpr hq_pos)
  set C_step : ℝ := (q - 1) * (2 : ℝ) ^ N / c_vol
  have hC_step_pos : 0 < C_step :=
    div_pos (mul_pos (sub_pos.mpr hq_gt1) (pow_pos two_pos N)) hc_vol
  have hstep_bound : ∀ i : ℕ,
      ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
        ENNReal.ofReal (C_step * ∫ t in Ioo (E i) (E (i + 1)),
          t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume) := fun i ↦ by
    rcases le_or_gt (y i) (y (i + 1)) with hle | hlt
    · rw [Set.Ioo_eq_empty_of_le hle, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    · have hE_exp_gt1 : 1 < (N : ℝ) / ((N : ℝ) - p) := (one_lt_div hNp).mpr (by linarith)
      have hdiff_E := hE_diff i
      have hri1_pow : (r (i + 1)) ^ N = (2 : ℝ) ^ N * (r i) ^ N := by
        rw [hr_succ i, mul_pow]
      have hpow_yE : (r (i + 1)) ^ N / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p)) =
          (y (i + 1)) ^ (-α) := by
        have h1 : (r (i + 1)) ^ N = ((r (i + 1)) ^ ((N : ℝ) - p)) ^ ((N : ℝ) / ((N : ℝ) - p)) := by
          rw [← Real.rpow_natCast (r (i + 1)) N, ← Real.rpow_mul (hr_pos (i + 1)).le,
            mul_div_cancel₀ _ hNp.ne']
        rw [h1, ← Real.div_rpow (Real.rpow_nonneg (hr_pos (i + 1)).le _) (hE_pos (i + 1)).le]
        dsimp only [y, α]
        have hbase_nn : 0 ≤ E (i + 1) / (r (i + 1)) ^ ((N : ℝ) - p) :=
          div_nonneg (hE_pos (i + 1)).le (Real.rpow_nonneg (hr_pos (i + 1)).le _)
        have hexp_eq : 1 / (p - 1) * -((N : ℝ) * (p - 1) / ((N : ℝ) - p)) =
            -((N : ℝ) / ((N : ℝ) - p)) := by field_simp [hp1.ne', hNp.ne']
        rw [← Real.rpow_mul hbase_nn, hexp_eq, Real.rpow_neg hbase_nn,
          ← Real.inv_rpow hbase_nn, inv_div]
      have hfy_bound : f (σ * y (i + 1)) / (y (i + 1)) ^ α ≤
          ((2 : ℝ) ^ N / c_vol) *
            ((E (i + 1) - E i) / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p))) := by
        have hE_ppos : 0 < (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p)) :=
          Real.rpow_pos_of_pos (hE_pos (i + 1)) _
        have hrew : f (σ * y (i + 1)) / (y (i + 1)) ^ α =
            f (σ * y (i + 1)) * ((r (i + 1)) ^ N / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p))) := by
          rw [hpow_yE, Real.rpow_neg (hy_pos (i + 1)).le, div_eq_mul_inv]
        rw [hrew, hri1_pow]
        have hc_div := div_le_div_of_nonneg_right hdiff_E hE_ppos.le
        have hmul := mul_le_mul_of_nonneg_left hc_div
          (div_nonneg (pow_nonneg zero_le_two N) hc_vol.le)
        refine le_trans ?_ hmul
        apply le_of_eq
        field_simp [hc_vol.ne', hE_ppos.ne']
      have hpt : ∀ ζ ∈ Ioo (y (i + 1)) (y i),
          ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ≤
            ENNReal.ofReal (f (σ * y (i + 1)) / (y (i + 1)) ^ γ) := fun ζ hζ ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hζ_pos : 0 < ζ := (hy_pos (i + 1)).trans hζ.1
        have hμζ_le : μ * ζ ≤ σ * y (i + 1) := by
          dsimp only [μ]
          have h1 : q⁻¹ * ζ ≤ y (i + 1) := by
            rw [inv_mul_le_iff₀ hq_pos]
            exact hζ.2.le.trans (hy_ratio i)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hσ_pos.le
        have hμζ_pos : 0 < μ * ζ := mul_pos hμ_pos hζ_pos
        have hfm : f (μ * ζ) ≤ f (σ * y (i + 1)) :=
          hf_mono ⟨hμζ_pos.le, hμζ_le.trans (hσy_lt_ε (i + 1)).le⟩
            ⟨(mul_pos hσ_pos (hy_pos (i + 1))).le, (hσy_lt_ε (i + 1)).le⟩ hμζ_le
        have hpow_le : (y (i + 1)) ^ γ ≤ ζ ^ γ :=
          Real.rpow_le_rpow (hy_pos (i + 1)).le hζ.1.le (zero_lt_one.trans hγ_gt1).le
        exact div_le_div₀ (hf_nonneg _ (mul_pos hσ_pos (hy_pos (i + 1))).le) hfm
          (Real.rpow_pos_of_pos (hy_pos (i + 1)) γ) hpow_le
      have hlint_le : ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
          ENNReal.ofReal ((y i - y (i + 1)) * (f (σ * y (i + 1)) / (y (i + 1)) ^ γ)) := by
        calc ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume
            ≤ ∫⁻ _ in Ioo (y (i + 1)) (y i),
                ENNReal.ofReal (f (σ * y (i + 1)) / (y (i + 1)) ^ γ) ∂volume :=
              lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt)
          _ = ENNReal.ofReal (f (σ * y (i + 1)) / (y (i + 1)) ^ γ) *
                volume (Ioo (y (i + 1)) (y i)) := by rw [setLIntegral_const]
          _ = ENNReal.ofReal ((y i - y (i + 1)) * (f (σ * y (i + 1)) / (y (i + 1)) ^ γ)) := by
              rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (div_nonneg
                (hf_nonneg _ (mul_pos hσ_pos (hy_pos (i + 1))).le)
                (Real.rpow_nonneg (hy_pos (i + 1)).le γ)), mul_comm]
      refine hlint_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hγ_split : (y (i + 1)) ^ γ = y (i + 1) * (y (i + 1)) ^ α := by
        dsimp only [γ]; rw [Real.rpow_add (hy_pos (i + 1)), Real.rpow_one]
      have hlen_le : (y i - y (i + 1)) / y (i + 1) ≤ q - 1 := by
        rw [div_le_iff₀ (hy_pos (i + 1))]
        linarith [hy_ratio i]
      have hint_E : (E (i + 1) - E i) / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p)) ≤
          ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume :=
        lintegral_rpow_neg_ge_sub_div (hE_pos i) (hE_mono i) hE_exp_gt1
      calc (y i - y (i + 1)) * (f (σ * y (i + 1)) / (y (i + 1)) ^ γ)
          = ((y i - y (i + 1)) / y (i + 1)) * (f (σ * y (i + 1)) / (y (i + 1)) ^ α) := by
            rw [hγ_split]; ring
        _ ≤ (q - 1) * (((2 : ℝ) ^ N / c_vol) *
              ((E (i + 1) - E i) / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p)))) :=
            mul_le_mul hlen_le hfy_bound
              (div_nonneg (hf_nonneg _ (mul_pos hσ_pos (hy_pos (i + 1))).le)
                (Real.rpow_nonneg (hy_pos (i + 1)).le α))
              (sub_nonneg.mpr hq_gt1.le)
        _ = C_step * ((E (i + 1) - E i) / (E (i + 1)) ^ ((N : ℝ) / ((N : ℝ) - p))) := by
            dsimp only [C_step]; ring
        _ ≤ C_step * ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume :=
            mul_le_mul_of_nonneg_left hint_E hC_step_pos.le
  have htele_all : ∀ K : ℕ,
      ∑ i ∈ Finset.range K,
        ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume =
        ∫ t in Ioo (E 0) (E K), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume := by
    have hE_le_mono : Monotone E := monotone_nat_of_le_succ hE_mono
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h0k : E 0 ≤ E k := hE_le_mono (Nat.zero_le k)
      have hkk1 : E k ≤ E (k + 1) := hE_mono k
      have hI : ∀ a b : ℝ, 0 < a → a ≤ b →
          ∫ t in Ioo a b, t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume =
            ∫ t in a..b, t ^ (-((N : ℝ) / ((N : ℝ) - p))) := fun a b _ hab ↦ by
        rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]
      rw [hI (E 0) (E k) (hE_pos 0) h0k, hI (E k) (E (k + 1)) (hE_pos k) hkk1,
        hI (E 0) (E (k + 1)) (hE_pos 0) (h0k.trans hkk1)]
      have hint : ∀ a b : ℝ, 0 < a → a ≤ b →
          IntervalIntegrable (fun t : ℝ ↦ t ^ (-((N : ℝ) / ((N : ℝ) - p)))) volume a b :=
        fun a b ha hab ↦ by
          have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-((N : ℝ) / ((N : ℝ) - p)))) (Icc a b) :=
            fun t ht ↦ (Real.continuousAt_rpow_const t _
              (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
          exact hcont.intervalIntegrable_of_Icc hab
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint (E 0) (E k) (hE_pos 0) h0k) (hint (E k) (E (k + 1)) (hE_pos k) hkk1)
  set B_tot : ℝ := C_step * (((N : ℝ) - p) / p) * (E 0) ^ (-(p / ((N : ℝ) - p)))
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ∫⁻ ζ in Ioo δ (y 0), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
        ENNReal.ofReal B_tot := fun δ hδ ↦ by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hy_tendsto) δ hδ
    have hyM : y M < δ := by
      have h1 := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (hy_pos M)] at h1
      exact h1
    have hcov := finite_descent_cover hyM
    have hnull_pts : volume ((((Finset.range (M + 1)).image y : Finset ℝ) : Set ℝ)) = 0 :=
      Set.Finite.measure_zero (Finset.finite_toSet _) volume
    have hmono_cov : ∫⁻ ζ in Ioo δ (y 0), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
        ∑ i ∈ Finset.range M,
          ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume := by
      calc ∫⁻ ζ in Ioo δ (y 0), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume
          ≤ ∫⁻ ζ in (⋃ i ∈ Finset.range M, Ioo (y (i + 1)) (y i)) ∪
              (((Finset.range (M + 1)).image y : Finset ℝ) : Set ℝ),
              ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume := lintegral_mono_set hcov
        _ ≤ (∫⁻ ζ in ⋃ i ∈ Finset.range M, Ioo (y (i + 1)) (y i),
              ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume) +
            (∫⁻ ζ in (((Finset.range (M + 1)).image y : Finset ℝ) : Set ℝ),
              ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume) := lintegral_union_le _ _ _
        _ = ∫⁻ ζ in ⋃ i ∈ Finset.range M, Ioo (y (i + 1)) (y i),
              ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume := by
            rw [Measure.restrict_eq_zero.mpr hnull_pts, lintegral_zero_measure, add_zero]
        _ ≤ ∑ i ∈ Finset.range M,
              ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume :=
            TauCeti.lintegral_biUnion_finset_le _ _ _
    have hsum_step : ∑ i ∈ Finset.range M,
        ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
        ENNReal.ofReal (C_step * ∑ i ∈ Finset.range M,
          ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume) := by
      have hterm_nn : ∀ i : ℕ, 0 ≤ C_step *
          ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume := fun i ↦
        mul_nonneg hC_step_pos.le (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          Real.rpow_nonneg ((hE_pos i).trans ht.1).le _)
      calc ∑ i ∈ Finset.range M,
              ∫⁻ ζ in Ioo (y (i + 1)) (y i), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume
          ≤ ∑ i ∈ Finset.range M,
              ENNReal.ofReal (C_step * ∫ t in Ioo (E i) (E (i + 1)),
                t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume) :=
            Finset.sum_le_sum fun i _ ↦ hstep_bound i
        _ = ENNReal.ofReal (∑ i ∈ Finset.range M, C_step *
              ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i).symm
        _ = ENNReal.ofReal (C_step * ∑ i ∈ Finset.range M,
              ∫ t in Ioo (E i) (E (i + 1)), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume) := by
            rw [Finset.mul_sum]
    have hEM_ge : E 0 ≤ E M := monotone_nat_of_le_succ hE_mono (Nat.zero_le M)
    have hE_exp_gt1 : 1 < (N : ℝ) / ((N : ℝ) - p) := (one_lt_div hNp).mpr (by linarith)
    have htele_bd : C_step * ∫ t in Ioo (E 0) (E M), t ^ (-((N : ℝ) / ((N : ℝ) - p))) ∂volume ≤
        B_tot := by
      have hbd := setIntegral_Ioo_rpow_neg_le (hE_pos 0) hEM_ge hE_exp_gt1
      have h1 : ((N : ℝ) / ((N : ℝ) - p) - 1)⁻¹ = ((N : ℝ) - p) / p := by
        field_simp [hNp.ne', hp0.ne']; ring
      have h2 : 1 - (N : ℝ) / ((N : ℝ) - p) = -(p / ((N : ℝ) - p)) := by
        field_simp [hNp.ne']; ring
      rw [h1, h2] at hbd
      dsimp only [B_tot]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbd hC_step_pos.le
    exact (hmono_cov.trans hsum_step).trans
      (by rw [htele_all M]; exact ENNReal.ofReal_le_ofReal htele_bd)
  have hlint_y0 : ∫⁻ ζ in Ioo 0 (y 0), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume ≤
      ENNReal.ofReal B_tot := by
    have hIoo_eq : Ioo 0 (y 0) = ⋃ k : ℕ, Ioo (y 0 / ((k : ℝ) + 2)) (y 0) := by
      ext ζ
      simp only [Set.mem_Ioo, Set.mem_iUnion]
      constructor
      · intro ⟨h0, h1⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (y 0 / ζ)
        refine ⟨k, ?_, h1⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hk' := (div_lt_iff₀ h0).mp hk
        linarith
      · rintro ⟨k, h1, h2⟩
        exact ⟨lt_trans (div_pos (hy_pos 0) (by positivity)) h1, h2⟩
    have hmono_set : Monotone (fun k : ℕ ↦ Ioo (y 0 / ((k : ℝ) + 2)) (y 0)) := fun a b hab ↦
      Ioo_subset_Ioo_left (div_le_div_of_nonneg_left (hy_pos 0).le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 2))
    rw [hIoo_eq, setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
    exact iSup_le fun k ↦ hδ_bound (y 0 / ((k : ℝ) + 2)) (div_pos (hy_pos 0) (by positivity))
  have hpref : ∫⁻ t in Ioo 0 (μ * y 0), ENNReal.ofReal (f t / t ^ γ) ∂volume < ⊤ := by
    have hscale := lintegral_scale_Ioo hμ_pos (b := y 0)
      (fun t : ℝ ↦ ENNReal.ofReal (f t / t ^ γ))
    have hcongr : ∫⁻ ζ in Ioo 0 (y 0), ENNReal.ofReal (f (μ * ζ) / (μ * ζ) ^ γ) ∂volume =
        ENNReal.ofReal (μ ^ (-γ)) *
          ∫⁻ ζ in Ioo 0 (y 0), ENNReal.ofReal (f (μ * ζ) / ζ ^ γ) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ ?_
      have hrew : f (μ * ζ) / (μ * ζ) ^ γ = μ ^ (-γ) * (f (μ * ζ) / ζ ^ γ) := by
        rw [Real.mul_rpow hμ_pos.le hζ.1.le, Real.rpow_neg hμ_pos.le]
        ring
      rw [hrew, ENNReal.ofReal_mul (Real.rpow_nonneg hμ_pos.le (-γ))]
    rw [hscale, hcongr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hlint_y0.trans_lt ENNReal.ofReal_lt_top))
  exact hf_div (integrableOn_div_rpow_of_lintegral_prefix_lt_top hε (mul_pos hμ_pos (hy_pos 0))
    hf_nonneg hf_mono hpref)

/-- Equivalent Lebesgue-integral formulation of `theorem_2_1` with explicit divergence hypothesis
`∫⁻ ζ in Ioo 0 ε, ENNReal.ofReal (f ζ / ζ ^ (1 + N * (p - 1) / (N - p))) ∂volume = ⊤`. -/
theorem theorem_2_1_lintegral {N : ℕ} {p C₁ C₂ ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_div : ∫⁻ ζ in Ioo 0 ε,
      ENNReal.ofReal (f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) ∂volume = ⊤)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u) (hinf : essInfUniv u = 0) :
    u =ᵐ[volume] 0 :=
  theorem_2_1 hp hpN hε hA hf_nonneg hf_mono
    ((lintegral_eq_top_iff_not_integrableOn_of_monotoneOn hε hf_nonneg hf_mono).mp hf_div)
    hsol hinf

end MainNonexistence

end Papers.arxiv_2401_07095

end
