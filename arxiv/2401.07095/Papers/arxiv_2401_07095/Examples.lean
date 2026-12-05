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
public import Papers.arxiv_2401_07095.Existence
public import Papers.arxiv_2401_07095.Nonexistence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Power and Critical Logarithmic Examples (Examples 2.1 and 2.2)

Under standard Lean axioms, this module formalizes the two sharp applications in Section 2 of
Kon'kov–Shishkov (`arXiv:2401.07095v1`), together with concrete intended-domain non-vacuity
witnesses:

1. **Example 2.1 (`\label{E2.1}`, `\eqref{E2.1.1}`, `\eqref{E2.1.2}`)**:
   For `1 < p < N` and any real exponent `lam : ℝ`:
   - `example_2_1_nonexistence`: when `lam ≤ N * (p - 1) / (N - p)`, every nonnegative global weak
     supersolution `u` of `-div A(x, ∇u) ≥ u ^ lam` in `ℝ^[N]` (with no `essInfUniv u = 0`
     assumption, via `IsGlobalSupersol.shift_essInfUniv`) satisfies `u =ᵐ[volume] 0`.
   - `example_2_1_existence`: when `lam > N * (p - 1) / (N - p)`, the inequality
     `-Δ_p u ≥ u ^ lam` in `ℝ^[N]` admits a global supersolution with `essInfUniv u = 0` and
     `∀ x, 0 < u x`.
2. **Example 2.2 (`\label{E2.2}`, `\eqref{E2.2.1}`, `\eqref{E2.2.2}`)**:
   For `1 < p < N`, `μ : ℝ`, and the critical logarithmic nonlinearity
   `criticalLogRHS N p μ t = if t ≤ 0 then 0 else t ^ (N(p - 1)/(N - p)) * (log (e + t⁻¹)) ^ μ`:
   - `example_2_2_nonexistence`: when `μ ≥ -1`, every nonnegative global weak supersolution `u` of
     `-div A(x, ∇u) ≥ criticalLogRHS N p μ u` in `ℝ^[N]` satisfies `u =ᵐ[volume] 0`.
   - `example_2_2_existence`: when `μ < -1`, `-Δ_p u ≥ criticalLogRHS N p μ u` in `ℝ^[N]` admits a
     global supersolution with `essInfUniv u = 0` and `∀ x, 0 < u x`.
3. **Intended-domain non-vacuity witnesses**: explicit joint instantiations at `N = 3, p = 2` for
   `theorem_2_1`, `theorem_2_2`, `example_2_1_existence`, and `example_2_2_existence`.

## Main declarations

* `Papers.«arxiv-2401.07095».example_2_1_nonexistence`,
  `Papers.«arxiv-2401.07095».example_2_1_existence`
* `Papers.«arxiv-2401.07095».criticalLogRHS`,
  `Papers.«arxiv-2401.07095».criticalLogRHS_def`,
  `Papers.«arxiv-2401.07095».criticalLogRHS_nonneg`,
  `Papers.«arxiv-2401.07095».example_2_2_nonexistence`,
  `Papers.«arxiv-2401.07095».example_2_2_existence`
* `Papers.«arxiv-2401.07095».nonvacuity_theorem_2_1_witness`,
  `Papers.«arxiv-2401.07095».nonvacuity_theorem_2_2_witness`

## Source correspondence

* `main.tex` (`arXiv:2401.07095v1`) Section 2 (`\label{E2.1}`,
  `\eqref{E2.1.1}`, `\eqref{E2.1.2}`, `\label{E2.2}`, `\eqref{E2.2.1}`, `\eqref{E2.2.2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2401_07095

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Auxiliary Helpers: Constant Supersolution Contradiction and Minorant Divergence -/

section AuxHelpers

private lemma not_isGlobalSupersol_ae_const_pos {N : ℕ} (hN : 1 ≤ N)
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u)
    {α : ℝ} (hfα : 0 < f α) (hu_eq : u =ᵐ[volume] fun _ ↦ α) : False := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨_, hsup⟩ := isGlobalSupersol_iff.mp hsol
  obtain ⟨hloc, _, htest⟩ := EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup
  have hweak := (EllipticPDE.isLocW1pOn_iff.mp hloc).1
  have hgrad0 : grad_u =ᵐ[volume] 0 := by
    have hconst_loc : EllipticPDE.IsLocW1pOn p (⊤ : Opens ℝ^[N]) (fun _ ↦ α) 0 := by
      have hp1 := (EllipticPDE.isCaratheodoryPElliptic_iff.mp hA).1
      have hcd := EllipticPDE.IsLocW1pOn.of_contDiffOn (N := N) hp1.le
        (contDiffOn_const (c := α) (s := ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])))
      have hg0 : ∇ (fun _ : ℝ^[N] ↦ α) = 0 := by ext x; simp [gradient]
      rw [hg0] at hcd
      exact hcd
    have hweak0 := (EllipticPDE.isLocW1pOn_iff.mp hconst_loc).1
    have hu_top : u =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] fun _ ↦ α := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu_eq
    have hweak_same := hweak.congr_ae hu_top
    have huniq := hweak_same.ae_eq hweak0
    have huniq' : (fun x ↦ innerSL ℝ (grad_u x)) =ᵐ[volume]
        fun x ↦ innerSL ℝ ((0 : ℝ^[N] → ℝ^[N]) x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using huniq
    filter_upwards [huniq'] with x hx
    exact (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp hx
  let b : ContDiffBump (0 : ℝ^[N]) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : tsupport (b : ℝ^[N] → ℝ) ⊆ ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]) := Set.subset_univ _
  obtain ⟨_, _, hle⟩ := htest ⟨b, b.contDiff, b.hasCompactSupport, hsupp⟩ fun _ ↦ b.nonneg
  have hA0_ae : (fun x ↦ ⟪A x (grad_u x), ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] 0 := by
    have hA0 : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])), A x 0 = 0 := by
      simpa only [Opens.coe_top] using hA.ae_zero
    have hg_top : grad_u =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hgrad0
    filter_upwards [hA0, hg_top] with x h1 h2
    dsimp only [Pi.zero_apply]
    rw [h2, Pi.zero_apply, h1, inner_zero_left]
  have hf_ae : (fun x ↦ f (u x) * (b x : ℝ))
      =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] fun x ↦ f α * (b x : ℝ) := by
    have hu_top : u =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] fun _ ↦ α := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu_eq
    filter_upwards [hu_top] with x hx
    rw [hx]
  have hR0 : ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
      ⟪A x (grad_u x), ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ ∂volume = 0 := by
    rw [integral_congr_ae hA0_ae, Pi.zero_def, integral_zero]
  have hL : ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]), f (u x) * (b x : ℝ) ∂volume =
      f α * ∫ x : ℝ^[N], (b x : ℝ) ∂volume := by
    rw [integral_congr_ae hf_ae, integral_const_mul, Opens.coe_top, setIntegral_univ]
  have hpos : 0 < f α * ∫ x : ℝ^[N], (b x : ℝ) ∂volume := mul_pos hfα b.integral_pos
  change ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]), f (u x) * (b x : ℝ) ∂volume ≤
      ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
        ⟪A x (grad_u x), ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ ∂volume at hle
  rw [hL, hR0] at hle
  exact hpos.not_ge hle

private lemma not_integrableOn_const_div_rpow {ε c γ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hγ : 1 ≤ γ) :
    ¬ IntegrableOn (fun ζ : ℝ ↦ c / ζ ^ γ) (Ioo 0 ε) volume := by
  intro hint
  have hdiv : ¬ IntegrableOn (fun ζ : ℝ ↦ ζ ^ (-γ)) (Ioo 0 ε) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hε]
    linarith
  refine hdiv ?_
  have heq : EqOn (fun ζ : ℝ ↦ c⁻¹ * (c / ζ ^ γ)) (fun ζ : ℝ ↦ ζ ^ (-γ)) (Ioo 0 ε) := by
    intro ζ hζ
    dsimp only
    rw [Real.rpow_neg hζ.1.le, div_eq_mul_inv, inv_mul_cancel_left₀ hc.ne']
  exact IntegrableOn.congr_fun (hint.const_mul c⁻¹) heq measurableSet_Ioo

private lemma locallyIntegrable_of_bounded_step {N : ℕ} {u : ℝ^[N] → ℝ}
    (hu_m : AEStronglyMeasurable u volume) {g : ℝ → ℝ} (hg_m : Measurable g)
    {M : ℝ} (hg_bd : ∀ t, |g t| ≤ M) :
    LocallyIntegrable (g ∘ u) volume := by
  have hm : AEStronglyMeasurable (g ∘ u) volume :=
    (hg_m.comp_aemeasurable hu_m.aemeasurable).aestronglyMeasurable
  rw [locallyIntegrable_iff]
  intro K hK
  refine ((locallyIntegrable_const M).integrableOn_isCompact hK).mono' hm.restrict ?_
  exact Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd (u x)

private lemma eq_zero_of_step_minorant {N : ℕ} {p C₁ C₂ c₀ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hc₀ : 0 < c₀) {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u) (hinf : essInfUniv u = 0)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_lo : ∀ t ∈ Ioc (0 : ℝ) 1, c₀ ≤ f t) :
    u =ᵐ[volume] 0 := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ 1 then c₀ else 0
  have hg_m : Measurable g :=
    measurable_const.ite measurableSet_Iic (measurable_const.ite measurableSet_Iic measurable_const)
  have hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t := fun t _ ↦ by
    dsimp only [g]; split_ifs <;> linarith
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only [g]
    split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hg_le : ∀ t ≥ 0, g t ≤ f t := fun t ht ↦ by
    dsimp only [g]
    split_ifs with ht0 ht1
    · exact hf_nn t ht
    · exact hf_lo t ⟨not_le.mp ht0, ht1⟩
    · exact hf_nn t ht
  have hu_m : AEStronglyMeasurable u volume := by
    obtain ⟨_, hsup⟩ := isGlobalSupersol_iff.mp hsol
    have hloc := (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup).1
    have h1 := (EllipticPDE.isLocW1pOn_iff.mp hloc).1.locallyIntegrableOn.aestronglyMeasurable
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1
  have hg_loc : LocallyIntegrable (g ∘ u) volume :=
    locallyIntegrable_of_bounded_step (M := c₀) hu_m hg_m fun t ↦ by
      dsimp only [g]
      split_ifs
      · simp [hc₀.le]
      · simp [abs_of_pos hc₀]
      · simp [hc₀.le]
  have hsol_g : IsGlobalSupersol A p g u grad_u := hsol.of_le_rhs hg_le hg_loc
  have hdiv_g : ¬ IntegrableOn
      (fun ζ ↦ g ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) (Ioo 0 1) volume := by
    have heq : EqOn (fun ζ ↦ g ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
        (fun ζ ↦ c₀ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) (Ioo 0 1) := fun ζ hζ ↦ by
      dsimp only [g]
      split_ifs with h1 h2
      · linarith [hζ.1]
      · rfl
      · linarith [hζ.2]
    intro hint
    have hγ1 : 1 ≤ 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p) := by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have : 0 ≤ (N : ℝ) * (p - 1) / ((N : ℝ) - p) := by positivity
      linarith
    exact not_integrableOn_const_div_rpow one_pos hc₀ hγ1
      (hint.congr_fun heq measurableSet_Ioo)
  exact theorem_2_1 hp hpN one_pos hA hg_nn hg_mono hdiv_g hsol_g hinf

private lemma essInfUniv_eq_zero_of_shift_contradiction {N : ℕ} {p C₁ C₂ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_pos : ∀ t > 0, 0 < f t)
    (hf_lo : ∀ α > 0, ∃ c₀ > 0, ∀ t ∈ Icc α (α + 1), c₀ ≤ f t)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (hsol : IsGlobalSupersol A p f u grad_u) :
    essInfUniv u = 0 := by
  have hN1 : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have h0 : N = 0 := Nat.lt_one_iff.mp hlt
    subst h0; simp at hpN; linarith
  obtain ⟨hu_nn, _⟩ := isGlobalSupersol_iff.mp hsol
  have hα_nn : 0 ≤ essInfUniv u := essInfUniv_nonneg hu_nn
  rcases hα_nn.eq_or_lt with h0 | hα_pos
  · exact h0.symm
  · exfalso
    set α : ℝ := essInfUniv u
    obtain ⟨c₀, hc₀, hlo⟩ := hf_lo α hα_pos
    obtain ⟨hsol_s, hinf_s⟩ := hsol.shift_essInfUniv
    have hzero_s : (fun x ↦ u x - α) =ᵐ[volume] 0 :=
      eq_zero_of_step_minorant hp hpN hc₀ hA hsol_s hinf_s
        (fun t ht ↦ hf_nn (t + α) (by linarith))
        (fun t ht ↦ hlo (t + α) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hu_const : u =ᵐ[volume] fun _ ↦ α := hzero_s.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx; linarith
    exact not_isGlobalSupersol_ae_const_pos hN1 hA hsol (hf_pos α hα_pos) hu_const

end AuxHelpers

/-! ### 2. Power Nonlinearity `u ^ λ` -/

section Example21

/-- For `1 < p < N`, any real exponent `lam ≤ N * (p - 1) / (N - p)`, and any Carathéodory
`p`-elliptic operator `A` on `ℝ^[N]`, every nonnegative global weak supersolution `u` of
`-div A(x, ∇u) ≥ u ^ lam` vanishes almost everywhere (`u =ᵐ[volume] 0`), without assuming
`essInfUniv u = 0`. -/
theorem example_2_1_nonexistence {N : ℕ} {p C₁ C₂ lam : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hlam : lam ≤ (N : ℝ) * (p - 1) / ((N : ℝ) - p))
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p (fun t ↦ t ^ lam) u grad_u) :
    u =ᵐ[volume] 0 := by
  have hinf : essInfUniv u = 0 := by
    refine essInfUniv_eq_zero_of_shift_contradiction hp hpN hA
      (fun t ht ↦ Real.rpow_nonneg ht lam) (fun t ht ↦ Real.rpow_pos_of_pos ht lam)
      (fun α hα ↦ ?_) hsol
    rcases le_or_gt 0 lam with hlam_nn | hlam_neg
    · refine ⟨α ^ lam, Real.rpow_pos_of_pos hα lam, fun t ht ↦
        Real.rpow_le_rpow hα.le ht.1 hlam_nn⟩
    · refine ⟨(α + 1) ^ lam, Real.rpow_pos_of_pos (by linarith) lam, fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (hα.trans_le ht.1) ht.2 hlam_neg.le⟩
  rcases le_or_gt lam 0 with hlam_nonpos | hlam_pos
  · refine eq_zero_of_step_minorant hp hpN one_pos hA hsol hinf
      (fun t ht ↦ Real.rpow_nonneg ht lam) (fun t ht ↦ ?_)
    have h1 : (1 : ℝ) ^ lam ≤ t ^ lam := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 hlam_nonpos
    simpa only [Real.one_rpow] using h1
  · have hf_mono : MonotoneOn (fun t : ℝ ↦ t ^ lam) (Icc 0 1) := fun x hx y _ hxy ↦
      Real.rpow_le_rpow hx.1 hxy hlam_pos.le
    have hf_div : ¬ IntegrableOn
        (fun ζ : ℝ ↦ ζ ^ lam / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) (Ioo 0 1) volume := by
      intro hint
      set γ : ℝ := 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)
      have heq : EqOn (fun ζ : ℝ ↦ ζ ^ lam / ζ ^ γ) (fun ζ : ℝ ↦ ζ ^ (lam - γ)) (Ioo 0 1) :=
        fun ζ hζ ↦ by dsimp only; rw [← Real.rpow_sub hζ.1]
      have h1 : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (lam - γ)) (Ioo 0 1) volume :=
        hint.congr_fun heq measurableSet_Ioo
      have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h1
      dsimp only [γ] at h2
      linarith
    exact theorem_2_1 hp hpN one_pos hA (fun t ht ↦ Real.rpow_nonneg ht lam) hf_mono hf_div hsol
      hinf

/-- For `1 < p < N` and `lam > N * (p - 1) / (N - p)`, there exists an everywhere-positive global
weak supersolution `u` of `-Δ_p u ≥ u ^ lam` in `ℝ^[N]` with `essInfUniv u = 0`. -/
theorem example_2_1_existence {N : ℕ} {p lam : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hlam : (N : ℝ) * (p - 1) / ((N : ℝ) - p) < lam) :
    ∃ u grad_u, IsGlobalPLaplaceSupersol p (fun t ↦ t ^ lam) u grad_u ∧
      essInfUniv u = 0 ∧ ∀ x : ℝ^[N], 0 < u x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hN0 : (0 : ℝ) < (N : ℝ) := (zero_lt_one.trans hp).trans hpN
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t ^ lam) (Icc 0 1) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow hx.1 hxy hlam_pos.le
  have hf_int : IntegrableOn
      (fun ζ : ℝ ↦ ζ ^ lam / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) (Ioo 0 1) volume := by
    set γ : ℝ := 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)
    have hgt : -1 < lam - γ := by dsimp only [γ]; linarith
    have hint0 : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (lam - γ)) (Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr hgt
    have heq : EqOn (fun ζ : ℝ ↦ ζ ^ (lam - γ)) (fun ζ : ℝ ↦ ζ ^ lam / ζ ^ γ) (Ioo 0 1) :=
      fun ζ hζ ↦ by dsimp only; rw [Real.rpow_sub hζ.1]
    exact hint0.congr_fun heq measurableSet_Ioo
  exact theorem_2_2 hp hpN one_pos (fun t ht ↦ Real.rpow_nonneg ht lam) hf_mono hf_int

end Example21

/-! ### 3. Critical Logarithmic Nonlinearity -/

section Example22

/-- Critical logarithmic nonlinearity taking `0` for `t ≤ 0` and
`t ^ (N * (p - 1) / (N - p)) * (log (exp 1 + t⁻¹)) ^ μ` for `t > 0`. -/
def criticalLogRHS (N : ℕ) (p μ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    t ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) * Real.log (Real.exp 1 + t⁻¹) ^ μ

/-- Definitional equality for `criticalLogRHS`. -/
theorem criticalLogRHS_def (N : ℕ) (p μ t : ℝ) :
    criticalLogRHS N p μ t =
      if t ≤ 0 then 0 else
        t ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) * Real.log (Real.exp 1 + t⁻¹) ^ μ := by rfl

/-- `criticalLogRHS` vanishes at `0`. -/
@[simp, grind =]
theorem criticalLogRHS_zero (N : ℕ) (p μ : ℝ) : criticalLogRHS N p μ 0 = 0 := by
  simp [criticalLogRHS]

/-- Pointwise formula for `criticalLogRHS` at strictly positive arguments. -/
theorem criticalLogRHS_of_pos (N : ℕ) (p μ : ℝ) {t : ℝ} (ht : 0 < t) :
    criticalLogRHS N p μ t =
      t ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) * Real.log (Real.exp 1 + t⁻¹) ^ μ := by
  simp [criticalLogRHS, ht.not_ge]

/-- `criticalLogRHS` is nonnegative everywhere. -/
theorem criticalLogRHS_nonneg (N : ℕ) (p μ t : ℝ) : 0 ≤ criticalLogRHS N p μ t := by
  dsimp only [criticalLogRHS]
  split_ifs with ht
  · exact le_rfl
  · have ht_pos : 0 < t := not_le.mp ht
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 + t⁻¹) := by
      have h1 : Real.exp 1 ≤ Real.exp 1 + t⁻¹ := by linarith [inv_pos.mpr ht_pos]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg (zero_le_one.trans hlog_ge) μ)

/-- `criticalLogRHS` is strictly positive at every strictly positive argument. -/
theorem criticalLogRHS_pos (N : ℕ) (p μ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < criticalLogRHS N p μ t := by
  rw [criticalLogRHS_of_pos N p μ ht]
  have hlog_gt : 0 < Real.log (Real.exp 1 + t⁻¹) := by
    have h1 : Real.exp 1 < Real.exp 1 + t⁻¹ := by linarith [inv_pos.mpr ht]
    have h2 : 1 < Real.log (Real.exp 1 + t⁻¹) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
    linarith
  exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hlog_gt μ)

private lemma continuousAt_log_exp_add_inv_rpow {t μ : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹) ^ μ) t := by
  have harg_pos : 0 < Real.exp 1 + t⁻¹ := add_pos (Real.exp_pos 1) (inv_pos.mpr ht)
  have hlog_pos : 0 < Real.log (Real.exp 1 + t⁻¹) := by
    have h1 : 1 < Real.log (Real.exp 1 + t⁻¹) := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right (Real.exp 1) (inv_pos.mpr ht))
    linarith
  have harg : ContinuousAt (fun s : ℝ ↦ Real.exp 1 + s⁻¹) t :=
    continuousAt_const.add (continuousAt_inv₀ ht.ne')
  have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹)) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ Real.exp 1 + s⁻¹) (g := Real.log)
      (Real.continuousAt_log harg_pos.ne') harg
  exact ContinuousAt.comp (f := fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹)) (g := fun y : ℝ ↦ y ^ μ)
    (Real.continuousAt_rpow_const _ μ (Or.inl hlog_pos.ne')) hlog

private lemma continuousAt_negLog_rpow_div_self {t μ : ℝ} (ht : 0 < t) (hneg : 0 < -Real.log t) :
    ContinuousAt (fun s : ℝ ↦ (-Real.log s) ^ μ / s) t := by
  have hneg_c : ContinuousAt (fun s : ℝ ↦ -Real.log s) t :=
    (Real.continuousAt_log ht.ne').neg
  have hrp : ContinuousAt (fun s : ℝ ↦ (-Real.log s) ^ μ) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ -Real.log s) (g := fun y : ℝ ↦ y ^ μ)
      (Real.continuousAt_rpow_const _ μ (Or.inl hneg.ne')) hneg_c
  exact hrp.div continuousAt_id ht.ne'

private lemma hasDerivAt_log_exp_add_inv_rpow {t μ : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹) ^ μ)
      (μ * Real.log (Real.exp 1 + t⁻¹) ^ (μ - 1) * (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹))) t := by
  have harg_pos : 0 < Real.exp 1 + t⁻¹ := add_pos (Real.exp_pos 1) (inv_pos.mpr ht)
  have hlog_pos : 0 < Real.log (Real.exp 1 + t⁻¹) := by
    have h1 : 1 < Real.log (Real.exp 1 + t⁻¹) := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right (Real.exp 1) (inv_pos.mpr ht))
    linarith
  have hd_arg : HasDerivAt (fun s : ℝ ↦ Real.exp 1 + s⁻¹) (-(t ^ 2)⁻¹) t := by
    have h := (hasDerivAt_const t (Real.exp 1)).add (hasDerivAt_inv ht.ne')
    rwa [zero_add] at h
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹))
      (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹)) t := hd_arg.log harg_pos.ne'
  have h := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hlog_pos.ne')).comp t hd_log
  simpa [Function.comp_def] using h

private lemma exists_eps_monotoneOn_criticalLogRHS {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (μ : ℝ) :
    ∃ ε > 0, ε ≤ Real.exp (-2) ∧ MonotoneOn (criticalLogRHS N p μ) (Icc 0 ε) := by
  set α : ℝ := (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hN0 : (0 : ℝ) < (N : ℝ) := (zero_lt_one.trans hp).trans hpN
  have hα : 0 < α := by dsimp only [α]; positivity
  set M : ℝ := max 2 (|μ| / α + 1)
  set ε : ℝ := Real.exp (-M)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le : ε ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith [le_max_left 2 (|μ| / α + 1)])
  refine ⟨ε, hε_pos, hε_le, ?_⟩
  have hmono_pos : MonotoneOn (fun t : ℝ ↦ t ^ α * Real.log (Real.exp 1 + t⁻¹) ^ μ) (Ioc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 ε) ?_ ?_ ?_
    · intro t ht
      exact ((Real.continuousAt_rpow_const t α (Or.inl ht.1.ne')).mul
        (continuousAt_log_exp_add_inv_rpow ht.1)).continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      exact (hd1.mul (hasDerivAt_log_exp_add_inv_rpow ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have harg_pos : 0 < Real.exp 1 + t⁻¹ := add_pos (Real.exp_pos 1) (inv_pos.mpr ht.1)
      have hlog_pos : 0 < Real.log (Real.exp 1 + t⁻¹) := by
        have h1 : 1 < Real.log (Real.exp 1 + t⁻¹) := by
          simpa only [Real.log_exp] using
            Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right (Real.exp 1) (inv_pos.mpr ht.1))
        linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      have hd_prod : HasDerivAt (fun s : ℝ ↦ s ^ α * Real.log (Real.exp 1 + s⁻¹) ^ μ)
          (α * t ^ (α - 1) * Real.log (Real.exp 1 + t⁻¹) ^ μ +
            t ^ α * (μ * Real.log (Real.exp 1 + t⁻¹) ^ (μ - 1) *
              (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹)))) t :=
        hd1.mul (hasDerivAt_log_exp_add_inv_rpow ht.1)
      rw [hd_prod.deriv]
      set L : ℝ := Real.log (Real.exp 1 + t⁻¹)
      have hL_ge_M : M ≤ L := by
        have h1 : Real.exp M ≤ t⁻¹ := by
          have ht_le : t ≤ Real.exp (-M) := ht.2.le
          rw [Real.exp_neg] at ht_le
          exact (le_inv_comm₀ ht.1 (Real.exp_pos M)).mp ht_le
        have h2 : Real.exp M < Real.exp 1 + t⁻¹ := by linarith [Real.exp_pos 1]
        have h3 := Real.log_lt_log (Real.exp_pos M) h2
        rw [Real.log_exp] at h3
        exact h3.le
      have hαL : |μ| ≤ α * L := by
        have hM1 : |μ| / α + 1 ≤ M := le_max_right _ _
        have h1 : |μ| / α ≤ L := by linarith
        linarith [(div_le_iff₀ hα).mp h1]
      have hden_gt : 1 < Real.exp 1 * t + 1 := by linarith [mul_pos (Real.exp_pos 1) ht.1]
      have hμ_bound : μ / (Real.exp 1 * t + 1) ≤ α * L := by
        calc μ / (Real.exp 1 * t + 1)
            ≤ |μ| / (Real.exp 1 * t + 1) :=
              div_le_div_of_nonneg_right (le_abs_self μ) (by linarith)
          _ ≤ |μ| := div_le_self (abs_nonneg μ) hden_gt.le
          _ ≤ α * L := hαL
      have hfactor : α * t ^ (α - 1) * L ^ μ +
          t ^ α * (μ * L ^ (μ - 1) * (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹))) =
          t ^ (α - 1) * L ^ (μ - 1) * (α * L - μ / (Real.exp 1 * t + 1)) := by
        have ht_rpow : t ^ α = t ^ (α - 1) * t := by
          rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
        have hL_rpow : L ^ μ = L ^ (μ - 1) * L := by
          rw [← Real.rpow_add_one hlog_pos.ne', sub_add_cancel]
        have hfrac : t * (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹)) = -(1 / (Real.exp 1 * t + 1)) := by
          have hden_ne : Real.exp 1 * t + 1 ≠ 0 := by linarith
          field_simp [ht.1.ne', harg_pos.ne', hden_ne]
        rw [ht_rpow, hL_rpow]
        calc α * t ^ (α - 1) * (L ^ (μ - 1) * L) +
              t ^ (α - 1) * t * (μ * L ^ (μ - 1) * (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹)))
            = t ^ (α - 1) * L ^ (μ - 1) *
                (α * L + μ * (t * (-(t ^ 2)⁻¹ / (Real.exp 1 + t⁻¹)))) := by ring
          _ = t ^ (α - 1) * L ^ (μ - 1) * (α * L - μ / (Real.exp 1 * t + 1)) := by
              rw [hfrac]; ring
      rw [hfactor]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hlog_pos.le _))
        (sub_nonneg.mpr hμ_bound)
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hx0 | hx_pos
  · rw [← hx0, criticalLogRHS_zero]; exact criticalLogRHS_nonneg N p μ y
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    rw [criticalLogRHS_of_pos N p μ hx_pos, criticalLogRHS_of_pos N p μ hy_pos]
    exact hmono_pos ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy

private lemma log_comparison_on_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-2)) :
    1 ≤ -Real.log t ∧ -Real.log t ≤ Real.log (Real.exp 1 + t⁻¹) ∧
      Real.log (Real.exp 1 + t⁻¹) ≤ (Real.log (Real.exp 1 + 1) + 1) * (-Real.log t) := by
  have hlogt : Real.log t ≤ -2 := by
    have h := Real.log_le_log ht0 ht1
    rwa [Real.log_exp] at h
  have hneg_ge2 : 2 ≤ -Real.log t := by linarith
  have hneg_ge1 : 1 ≤ -Real.log t := by linarith
  have ht_le1 : t ≤ 1 := ht1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlo : -Real.log t ≤ Real.log (Real.exp 1 + t⁻¹) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr ht0) (by linarith [Real.exp_pos 1])
  have hhi : Real.log (Real.exp 1 + t⁻¹) ≤ (Real.log (Real.exp 1 + 1) + 1) * (-Real.log t) := by
    have harg : Real.exp 1 + t⁻¹ ≤ (Real.exp 1 + 1) * t⁻¹ := by
      have h1 : (1 : ℝ) ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht_le1
      nlinarith [Real.exp_pos 1]
    have h1 := Real.log_le_log (add_pos (Real.exp_pos 1) (inv_pos.mpr ht0)) harg
    rw [Real.log_mul (by positivity) (inv_pos.mpr ht0).ne', Real.log_inv] at h1
    have hlogc_nn : 0 ≤ Real.log (Real.exp 1 + 1) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    nlinarith
  exact ⟨hneg_ge1, hlo, hhi⟩

private lemma integral_negLog_rpow_div_self {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (-2)) (hμ : μ ≠ -1) :
    ∫ t in a..b, (-Real.log t) ^ μ / t =
      ((-Real.log a) ^ (μ + 1) - (-Real.log b) ^ (μ + 1)) / (μ + 1) := by
  have hμ1 : μ + 1 ≠ 0 := by intro h; exact hμ (by linarith)
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -((-Real.log s) ^ (μ + 1) / (μ + 1)))
        ((-Real.log t) ^ μ / t) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hneg_pos : 0 < -Real.log t := by
      have h := (log_comparison_on_Ioo ht0 (ht.2.trans hb)).1; linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
    have hd2 : HasDerivAt (fun s : ℝ ↦ (-Real.log s) ^ (μ + 1))
        ((μ + 1) * (-Real.log t) ^ ((μ + 1) - 1) * (-t⁻¹)) t := by
      have h := (Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hneg_pos.ne')).comp t hd1
      simpa [Function.comp_def] using h
    have hd3 := (hd2.div_const (μ + 1)).neg
    convert hd3 using 1
    rw [add_sub_cancel_right]
    field_simp [hμ1, ht0.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Real.log t) ^ μ / t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hneg_pos : 0 < -Real.log t := by
      have h := (log_comparison_on_Ioo ht0 (ht.2.trans hb)).1; linarith
    exact (continuousAt_negLog_rpow_div_self ht0 hneg_pos).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  ring

private lemma integral_negLog_inv_div_self {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (-2)) :
    ∫ t in a..b, (-Real.log t) ^ (-1 : ℝ) / t =
      Real.log (-Real.log a) - Real.log (-Real.log b) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -Real.log (-Real.log s)) ((-Real.log t) ^ (-1 : ℝ) / t) t :=
    fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have ht0 : 0 < t := ha.trans_le ht.1
      have hneg_pos : 0 < -Real.log t := by
        have h := (log_comparison_on_Ioo ht0 (ht.2.trans hb)).1; linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
      have hd2 := (hd1.log hneg_pos.ne').neg
      convert hd2 using 1
      rw [Real.rpow_neg_one]
      field_simp [ht0.ne', hneg_pos.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Real.log t) ^ (-1 : ℝ) / t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hneg_pos : 0 < -Real.log t := by
      have h := (log_comparison_on_Ioo ht0 (ht.2.trans hb)).1; linarith
    exact (continuousAt_negLog_rpow_div_self ht0 hneg_pos).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  ring

/-- For `1 < p < N`, any `μ ≥ -1`, and any Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, every
nonnegative global weak supersolution `u` of `-div A(x, ∇u) ≥ criticalLogRHS N p μ u` vanishes
almost everywhere (`u =ᵐ[volume] 0`), without assuming `essInfUniv u = 0`. -/
theorem example_2_2_nonexistence {N : ℕ} {p C₁ C₂ μ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hμ : -1 ≤ μ) {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p (criticalLogRHS N p μ) u grad_u) :
    u =ᵐ[volume] 0 := by
  have hinf : essInfUniv u = 0 := by
    refine essInfUniv_eq_zero_of_shift_contradiction hp hpN hA
      (fun t _ ↦ criticalLogRHS_nonneg N p μ t) (fun t ht ↦ criticalLogRHS_pos N p μ ht)
      (fun α hα ↦ ?_) hsol
    have hcont : ContinuousOn (criticalLogRHS N p μ) (Icc α (α + 1)) := fun t ht ↦ by
      have ht0 : 0 < t := hα.trans_le ht.1
      have hca : ContinuousAt (fun s : ℝ ↦ s ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) *
          Real.log (Real.exp 1 + s⁻¹) ^ μ) t :=
        (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).mul
          (continuousAt_log_exp_add_inv_rpow ht0)
      have hev : criticalLogRHS N p μ =ᶠ[𝓝 t]
          fun s : ℝ ↦ s ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) *
            Real.log (Real.exp 1 + s⁻¹) ^ μ := by
        filter_upwards [eventually_gt_nhds ht0] with s hs
        exact criticalLogRHS_of_pos N p μ hs
      exact (hca.congr hev.symm).continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨α, left_mem_Icc.mpr (by linarith)⟩ hcont
    exact ⟨criticalLogRHS N p μ t₀, criticalLogRHS_pos N p μ (hα.trans_le ht₀_mem.1),
      fun t ht ↦ ht₀_min ht⟩
  obtain ⟨ε, hε_pos, hε_le, hmono⟩ := exists_eps_monotoneOn_criticalLogRHS hp hpN μ
  have hf_div : ¬ IntegrableOn
      (fun ζ ↦ criticalLogRHS N p μ ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume := by
    intro hint
    set C_l : ℝ := Real.log (Real.exp 1 + 1) + 1
    have hC_l_ge1 : 1 ≤ C_l := by
      have : 0 ≤ Real.log (Real.exp 1 + 1) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
      dsimp only [C_l]; linarith
    set c_low : ℝ := min 1 (C_l ^ (-1 : ℝ))
    have hc_low_pos : 0 < c_low := lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hpt : ∀ t ∈ Ioo 0 ε,
        c_low * ((-Real.log t) ^ (-1 : ℝ) / t) ≤
          criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) := fun t ht ↦ by
      have hsimp : criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) =
          Real.log (Real.exp 1 + t⁻¹) ^ μ / t := by
        rw [criticalLogRHS_of_pos N p μ ht.1, Real.rpow_add ht.1, Real.rpow_one]
        have hpos : 0 < t ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) := Real.rpow_pos_of_pos ht.1 _
        field_simp [ht.1.ne', hpos.ne']
      rw [hsimp]
      obtain ⟨hge1, hlo, hhi⟩ := log_comparison_on_Ioo ht.1 (ht.2.le.trans hε_le)
      have hL_ge1 : 1 ≤ Real.log (Real.exp 1 + t⁻¹) := hge1.trans hlo
      have hpow_ge : Real.log (Real.exp 1 + t⁻¹) ^ (-1 : ℝ) ≤
          Real.log (Real.exp 1 + t⁻¹) ^ μ :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 hμ
      have hneg_pos : 0 < -Real.log t := by linarith
      have hhi_inv : C_l ^ (-1 : ℝ) * (-Real.log t) ^ (-1 : ℝ) ≤
          Real.log (Real.exp 1 + t⁻¹) ^ (-1 : ℝ) := by
        rw [← Real.mul_rpow (by linarith) hneg_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hhi (by norm_num)
      have h1 : c_low * (-Real.log t) ^ (-1 : ℝ) ≤ Real.log (Real.exp 1 + t⁻¹) ^ μ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hneg_pos.le _)).trans
          (hhi_inv.trans hpow_ge)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 ht.1.le
    set M_int : ℝ := ∫ t in Ioo 0 ε,
      criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) ∂volume
    have hbound : ∀ a ∈ Ioo 0 ε,
        c_low * (Real.log (-Real.log a) - Real.log (-Real.log ε)) ≤ M_int := fun a ha ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ (-Real.log t) ^ (-1 : ℝ) / t) (Icc a ε) :=
        fun t ht ↦ by
          have ht0 : 0 < t := ha.1.trans_le ht.1
          have hneg_pos : 0 < -Real.log t := by
            have h := (log_comparison_on_Ioo ht0 (ht.2.trans hε_le)).1; linarith
          exact (continuousAt_negLog_rpow_div_self ht0 hneg_pos).continuousWithinAt
      have hint_a : IntegrableOn (fun t : ℝ ↦ c_low * ((-Real.log t) ^ (-1 : ℝ) / t))
          (Ioo a ε) volume :=
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul c_low
      have hsub : Ioo a ε ⊆ Ioo 0 ε := Ioo_subset_Ioo_left ha.1.le
      have h1 : c_low * (Real.log (-Real.log a) - Real.log (-Real.log ε)) =
          ∫ t in Ioo a ε, c_low * ((-Real.log t) ^ (-1 : ℝ) / t) ∂volume := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ha.2.le,
          integral_negLog_inv_div_self ha.1 ha.2.le hε_le]
      have h2 : ∫ t in Ioo a ε, c_low * ((-Real.log t) ^ (-1 : ℝ) / t) ∂volume ≤
          ∫ t in Ioo a ε,
            criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) ∂volume :=
        setIntegral_mono_on hint_a (hint.mono_set hsub) measurableSet_Ioo
          fun t ht ↦ hpt t (hsub ht)
      have h3 : ∫ t in Ioo a ε,
            criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) ∂volume ≤
          M_int :=
        setIntegral_mono_set hint (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦
          div_nonneg (criticalLogRHS_nonneg N p μ t) (Real.rpow_nonneg ht.1.le _))
          hsub.eventuallySubset
      exact h1.trans_le (h2.trans h3)
    set E₀ : ℝ := M_int / c_low + Real.log (-Real.log ε) + 1
    set K : ℝ := max (Real.exp E₀) (-Real.log ε + 1)
    set a : ℝ := Real.exp (-K)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt_ε : a < ε := by
      have hK_gt : -Real.log ε < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h1 : Real.exp (-K) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      rwa [Real.exp_log hε_pos] at h1
    have hcontra := hbound a ⟨ha_pos, ha_lt_ε⟩
    have hlog_a : -Real.log a = K := by dsimp only [a]; rw [Real.log_exp]; ring
    rw [hlog_a] at hcontra
    have hlogK : E₀ ≤ Real.log K := by
      have h1 := Real.log_le_log (Real.exp_pos E₀) (le_max_left (Real.exp E₀) (-Real.log ε + 1))
      rwa [Real.log_exp] at h1
    have hdiv_ge : M_int / c_low + 1 ≤ Real.log K - Real.log (-Real.log ε) := by
      dsimp only [E₀] at hlogK; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge hc_low_pos.le
    have hlhs : c_low * (M_int / c_low + 1) = M_int + c_low := by
      field_simp [hc_low_pos.ne']
    linarith
  exact theorem_2_1 hp hpN hε_pos hA (fun t _ ↦ criticalLogRHS_nonneg N p μ t) hmono hf_div hsol
    hinf

/-- For `1 < p < N` and `μ < -1`, there exists an everywhere-positive global weak supersolution `u`
of `-Δ_p u ≥ criticalLogRHS N p μ u` in `ℝ^[N]` with `essInfUniv u = 0`. -/
theorem example_2_2_existence {N : ℕ} {p μ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) (hμ : μ < -1) :
    ∃ u grad_u, IsGlobalPLaplaceSupersol p (criticalLogRHS N p μ) u grad_u ∧
      essInfUniv u = 0 ∧ ∀ x : ℝ^[N], 0 < u x := by
  obtain ⟨ε, hε_pos, hε_le, hmono⟩ := exists_eps_monotoneOn_criticalLogRHS hp hpN μ
  have hf_int : IntegrableOn
      (fun ζ ↦ criticalLogRHS N p μ ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume := by
    have hμ_neg : μ < 0 := by linarith
    have hμ_ne : μ ≠ -1 := hμ.ne
    have hcont_Ioo : ContinuousOn
        (fun t : ℝ ↦ criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
        (Ioo 0 ε) := fun t ht ↦ by
      have hca : ContinuousAt (fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹) ^ μ / s) t :=
        (continuousAt_log_exp_add_inv_rpow ht.1).div continuousAt_id ht.1.ne'
      have hev : (fun s : ℝ ↦ criticalLogRHS N p μ s /
          s ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.log (Real.exp 1 + s⁻¹) ^ μ / s := by
        filter_upwards [eventually_gt_nhds ht.1] with s hs
        rw [criticalLogRHS_of_pos N p μ hs, Real.rpow_add hs, Real.rpow_one]
        have hpos : 0 < s ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) := Real.rpow_pos_of_pos hs _
        field_simp [hs.ne', hpos.ne']
      exact (hca.congr hev.symm).continuousWithinAt
    have hm : AEStronglyMeasurable
        (fun ζ ↦ criticalLogRHS N p μ ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
        (volume.restrict (Ioo 0 ε)) :=
      hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ζ in Ioo 0 ε,
        ‖criticalLogRHS N p μ ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))‖ₑ ∂volume =
        ∫⁻ ζ in Ioo 0 ε,
          ENNReal.ofReal (criticalLogRHS N p μ ζ /
            ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      exact Real.eNorm_eq_ofReal (div_nonneg (criticalLogRHS_nonneg N p μ ζ)
        (Real.rpow_nonneg hζ.1.le _))
    rw [hcongr]
    set B : ℝ := (-Real.log ε) ^ (μ + 1) / (-(μ + 1))
    have hIoo_eq : Ioo 0 ε = ⋃ k : ℕ, Ioo (ε / ((k : ℝ) + 2)) ε := by
      ext ζ
      simp only [Set.mem_Ioo, Set.mem_iUnion]
      constructor
      · intro ⟨h0, h1⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (ε / ζ)
        refine ⟨k, ?_, h1⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hk' := (div_lt_iff₀ h0).mp hk
        linarith
      · rintro ⟨k, h1, h2⟩
        exact ⟨lt_trans (div_pos hε_pos (by positivity)) h1, h2⟩
    have hmono_set : Monotone (fun k : ℕ ↦ Ioo (ε / ((k : ℝ) + 2)) ε) := fun a b hab ↦
      Ioo_subset_Ioo_left (div_le_div_of_nonneg_left hε_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 2))
    rw [hIoo_eq, setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
    refine (iSup_le (a := ENNReal.ofReal B) fun k ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    set a : ℝ := ε / ((k : ℝ) + 2)
    have ha_pos : 0 < a := div_pos hε_pos (by positivity)
    have ha_lt_ε : a < ε := div_lt_self hε_pos (by linarith)
    have hcont_dom : ContinuousOn (fun t : ℝ ↦ (-Real.log t) ^ μ / t) (Icc a ε) :=
      fun t ht ↦ by
        have ht0 : 0 < t := ha_pos.trans_le ht.1
        have hneg_pos : 0 < -Real.log t := by
          have h := (log_comparison_on_Ioo ht0 (ht.2.trans hε_le)).1; linarith
        exact (continuousAt_negLog_rpow_div_self ht0 hneg_pos).continuousWithinAt
    have hint_dom : IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ μ / t) (Ioo a ε) volume :=
      hcont_dom.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpt_le : ∀ t ∈ Ioo a ε,
        ENNReal.ofReal (criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) ≤
          ENNReal.ofReal ((-Real.log t) ^ μ / t) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := ha_pos.trans ht.1
      have hsimp : criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) =
          Real.log (Real.exp 1 + t⁻¹) ^ μ / t := by
        rw [criticalLogRHS_of_pos N p μ ht0, Real.rpow_add ht0, Real.rpow_one]
        have hpos : 0 < t ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) := Real.rpow_pos_of_pos ht0 _
        field_simp [ht0.ne', hpos.ne']
      rw [hsimp]
      obtain ⟨hge1, hlo, _⟩ := log_comparison_on_Ioo ht0 (ht.2.le.trans hε_le)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by linarith) hlo hμ_neg.le) ht0.le
    calc ∫⁻ t in Ioo a ε,
            ENNReal.ofReal (criticalLogRHS N p μ t / t ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
            ∂volume
        ≤ ∫⁻ t in Ioo a ε, ENNReal.ofReal ((-Real.log t) ^ μ / t) ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt_le)
      _ = ENNReal.ofReal (∫ t in Ioo a ε, (-Real.log t) ^ μ / t ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal hint_dom ((ae_restrict_mem measurableSet_Ioo).mono
            fun t ht ↦ div_nonneg (Real.rpow_nonneg
              (by linarith [(log_comparison_on_Ioo (ha_pos.trans ht.1) (ht.2.le.trans hε_le)).1])
              μ) (ha_pos.trans ht.1).le)).symm
      _ ≤ ENNReal.ofReal B := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt_ε.le,
            integral_negLog_rpow_div_self ha_pos ha_lt_ε.le hε_le hμ_ne]
          have hneg_a : 0 ≤ (-Real.log a) ^ (μ + 1) :=
            Real.rpow_nonneg
              (by linarith [(log_comparison_on_Ioo ha_pos (ha_lt_ε.le.trans hε_le)).1]) _
          have hrew : ((-Real.log a) ^ (μ + 1) - (-Real.log ε) ^ (μ + 1)) / (μ + 1) =
              ((-Real.log ε) ^ (μ + 1) - (-Real.log a) ^ (μ + 1)) / (-(μ + 1)) := by
            field_simp [show μ + 1 ≠ 0 by linarith]; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact theorem_2_2 hp hpN hε_pos (fun t _ ↦ criticalLogRHS_nonneg N p μ t) hmono hf_int

end Example22

/-! ### 4. Intended-Domain Non-Vacuity Witnesses (`N = 3, p = 2`) -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness for `theorem_2_1` (`N = 3, p = 2`, critical
exponent `λ = 3`): the joint hypotheses of `theorem_2_1` are satisfied by the `2`-Laplace operator
on `ℝ^[3]`, `f(t) = t ^ 3`, and `u = 0`. -/
theorem nonvacuity_theorem_2_1_witness :
    EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[3]) (pLaplaceOp 3 2) 2 1 1 ∧
      (∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ ζ ^ (3 : ℝ)) ∧
      MonotoneOn (fun ζ : ℝ ↦ ζ ^ (3 : ℝ)) (Icc 0 1) ∧
      (¬ IntegrableOn
        (fun ζ : ℝ ↦ ζ ^ (3 : ℝ) / ζ ^ (1 + (3 : ℝ) * (2 - 1) / ((3 : ℝ) - 2)))
        (Ioo 0 1) volume) ∧
      IsGlobalSupersol (pLaplaceOp 3 2) 2 (fun ζ : ℝ ↦ ζ ^ (3 : ℝ)) 0 0 ∧
      essInfUniv (0 : ℝ^[3] → ℝ) = 0 := by
  have hA := isCaratheodoryPElliptic_pLaplaceOp (N := 3) Set.univ (by norm_num : (1 : ℝ) < 2)
  have hzero := isGlobalSupersol_zero hA (f := fun ζ : ℝ ↦ ζ ^ (3 : ℝ)) (by norm_num)
  refine ⟨hA, fun ζ hζ ↦ Real.rpow_nonneg hζ 3,
    fun x hx y _ hxy ↦ Real.rpow_le_rpow hx.1 hxy (by norm_num), ?_, hzero.1, hzero.2⟩
  intro hint
  have h1 : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    refine hint.congr_fun (fun ζ hζ ↦ ?_) measurableSet_Ioo
    dsimp only
    have hexp : (1 : ℝ) + (3 : ℝ) * (2 - 1) / ((3 : ℝ) - 2) = 4 := by norm_num
    rw [hexp, ← Real.rpow_sub hζ.1]
    norm_num
  have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h1
  norm_num at h2

/-- Concrete intended-domain non-vacuity witness for `theorem_2_2` and `example_2_1_existence`
(`N = 3, p = 2`, supercritical exponent `λ = 4 > 3`): there exists an everywhere-positive global
`2`-Laplace supersolution on `ℝ^[3]` solving `-Δ u ≥ u ^ 4` with `essInfUniv u = 0`. -/
theorem nonvacuity_theorem_2_2_witness :
    ∃ u grad_u, IsGlobalPLaplaceSupersol (N := 3) 2 (fun t : ℝ ↦ t ^ (4 : ℝ)) u grad_u ∧
      essInfUniv u = 0 ∧ ∀ x : ℝ^[3], 0 < u x :=
  example_2_1_existence (N := 3) (p := 2) (lam := 4) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete intended-domain non-vacuity witness for `example_2_2_existence` (`N = 3, p = 2`,
`μ = -2 < -1`): there exists an everywhere-positive global `2`-Laplace supersolution on `ℝ^[3]`
solving `-Δ u ≥ u ^ 3 * (log (e + 1 / u)) ^ (-2)` with `essInfUniv u = 0`. -/
theorem nonvacuity_example_2_2_witness :
    ∃ u grad_u, IsGlobalPLaplaceSupersol (N := 3) 2 (criticalLogRHS 3 2 (-2)) u grad_u ∧
      essInfUniv u = 0 ∧ ∀ x : ℝ^[3], 0 < u x :=
  example_2_2_existence (N := 3) (p := 2) (μ := -2) (by norm_num) (by norm_num) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2401_07095

end
