module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_17404.SarmanovBreiman

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 1 Tail Class Equivalences, Classical Breiman Theorems, and Remark 1.1

This module formalizes the remaining Section 1 results from Cui and Wang (`arXiv:2404.17404`):
- **Proposition 1.A** (`prop1_A_dominatedVarying_iff_cutoff`): equivalence of dominated tail
  variation (`IsDominatedVarying`) with the existence of a vanishing cutoff function `g`
  (`CutoffFor g U V`) for every strictly lighter-tailed CDF `U`.
- **Proposition 1.B** (`prop1_B_i_longTailed_iff`, `prop1_B_ii_subexponential_iff`):
  characterizations of long-tailed (`IsLongTailed`) and subexponential (`IsSubexponentialMeasure`)
  distributions via the auxiliary function class `ℋ_V` (`IsLongTailAuxFun`).
- **Theorem 1.A** (`thm1_A_breiman_indep`): classical Breiman's theorem for independent `(X, Y)`
  under `E[Y^{α + ε}] < ∞`.
- **Theorem 1.B** (`thm1_B_denisov_zwart_indep`): Denisov–Zwart refinement of Breiman's theorem for
  independent `(X, Y)` under `E[Y^α] < ∞`, `HasLighterTail G F`, and condition (1.3).
- **Remark 1.1** (`fgm_tendsto_atTop`, `expKernel_tendsto_atTop`,
  `exists_slowlyVarying_satisfying_107_not_103`): verification that FGM and exponential kernels
  satisfy the kernel-limit hypothesis of Theorem 1.C, and proof that condition (1.7) is strictly
  weaker than condition (1.3).

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 109–178
  (Propositions 1.A–1.B and Theorems 1.A–1.B) and lines 273–275 (Remark 1.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Propositions 1.A and 1.B -/

section TailClassCharacterizations

/-- **Proposition 1.A (Tang 2008 / Zhou–Wang–Wang 2012)**: a CDF `V` with infinite right
endpoint belongs to the dominated variation class `𝒟` (`IsDominatedVarying V`) if and only if
every strictly lighter-tailed CDF `U` admits a positive cutoff function `g` satisfying
`CutoffFor g U V` (1.1). -/
theorem prop1_A_dominatedVarying_iff_cutoff {V : ℝ → ℝ} (hV : IsCdf V)
    (hinf : HasInfiniteRightEndpoint V) :
    IsDominatedVarying V ↔
      ∀ U : ℝ → ℝ, IsCdf U → HasLighterTail U V → ∃ g : ℝ → ℝ, CutoffFor g U V :=
  ProbabilityTheory.isDominatedVarying_iff_forall_exists_cutoff hV hinf

/-- **Proposition 1.B (i) (Cline–Samorodnitsky 1994, Lemma 2.5)**: a CDF `V` belongs to the
long-tailed class `ℒ` (`IsLongTailed V`) if and only if the auxiliary function class `ℋ_V`
(`{h | IsLongTailAuxFun V h}`) is nonempty. -/
theorem prop1_B_i_longTailed_iff {V : ℝ → ℝ} (hV : IsCdf V) :
    IsLongTailed V ↔ ∃ h : ℝ → ℝ, IsLongTailAuxFun V h :=
  ProbabilityTheory.isLongTailed_iff_exists_isLongTailAuxFun hV

/-- **Proposition 1.B (ii) (Asmussen–Foss–Korshunov 2003, Proposition 1)**: a probability law `μ`
concentrated on `(0, ∞)` is subexponential (`IsSubexponentialMeasure μ`) if and only if `cdf μ` is
long-tailed and the middle convolution integral vanishes relative to `1 - cdf μ x` for every
`h ∈ ℋ_{cdf μ}`. -/
theorem prop1_B_ii_subexponential_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic (0 : ℝ)) = 0) :
    IsSubexponentialMeasure μ ↔
      IsLongTailed (cdf μ) ∧
        ∀ h : ℝ → ℝ, IsLongTailAuxFun (cdf μ) h →
          Tendsto (fun x ↦ (∫ y in Set.Ioc (h x) (x - h x), (1 - cdf μ (x - y)) ∂μ) /
            (1 - cdf μ x)) atTop (𝓝 0) :=
  ProbabilityTheory.isSubexponentialMeasure_iff_forall_isLongTailAuxFun hμ0

end TailClassCharacterizations

/-! ### 2. Classical Breiman Theorems (Theorems 1.A and 1.B) -/

section ClassicalBreiman

/-- Any independent pair `(X, Y)` forms a degenerate bivariate Sarmanov vector with `θ = 0` and
zero kernels. -/
theorem indepFun_isBivariateSarmanov_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) :
    IsBivariateSarmanov P X Y 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine ⟨hX.aemeasurable, hY.aemeasurable, measurable_const, measurable_const,
    integrable_zero _ _ _, integrable_zero _ _ _, integral_zero _ _, integral_zero _ _,
    fun _ _ _ _ ↦ by norm_num, fun x y ↦ ?_⟩
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Iic x) (Set.Iic y)
    measurableSet_Iic measurableSet_Iic
  have hpre : {ω | X ω ≤ x ∧ Y ω ≤ y} = X ⁻¹' Set.Iic x ∩ Y ⁻¹' Set.Iic y := rfl
  rw [hpre, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← map_measureReal_apply hX measurableSet_Iic, ← map_measureReal_apply hY measurableSet_Iic]
  simp only [zero_mul, add_zero, setIntegral_const, smul_eq_mul, mul_one]
  ring

/-- **Theorem 1.A (Breiman 1965 / Cline–Samorodnitsky 1994, Corollary 3.6(iii))**: if `X` and `Y`
are independent with `0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`), and `E[Y^{α + ε}] < ∞` for some
`ε > 0`, then `H ∈ R_{-α}` and `P(XY > x) ~ E[Y^α] (1 - F(x))`. -/
theorem thm1_A_breiman_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {α : ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hY_int : ∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) :
    0 < ∫ ω, (Y ω) ^ α ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hS := indepFun_isBivariateSarmanov_zero hX hY hind
  have hres := thm1_C_sarmanov hS hYpos hα hF tendsto_const_nhds (Or.inl hY_int)
  simp only [zero_mul, add_zero, one_mul] at hres
  refine ⟨hres.1, ?_, hres.2⟩
  have hF_mul : Asymptotics.IsRegularlyVarying
      (fun x ↦ (∫ ω, (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) (-α) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ mul_pos hres.1 (hinfF.one_sub_pos x),
      fun c hc ↦ ?_⟩
    simpa only [mul_div_mul_left _ _ hres.1.ne'] using hF.tendsto_div hc
  exact hF_mul.of_isEquivalent hres.2

/-- **Theorem 1.B (Denisov–Zwart 2007, Proposition 2.1)**: if `X` and `Y` are independent with
`0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`) with slowly varying `L`, `E[Y^α] < ∞`,
`HasLighterTail G F`, and `limsup_{x → ∞} sup_{1 ≤ y ≤ x} L(x/y)/L(x) < ∞`, then `H ∈ R_{-α}` and
`P(XY > x) ~ E[Y^α] (1 - F(x))`. -/
theorem thm1_B_denisov_zwart_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {α : ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hY_int : Integrable (fun ω ↦ (Y ω) ^ α) P)
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    {L : ℝ → ℝ} (hL_sv : Asymptotics.IsSlowlyVarying L) (hL_pos : ∀ x > 0, 0 < L x)
    (hFL : (fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x))
    {C : ℝ} (h103 : ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 x, L (x / y) / L x ≤ C) :
    0 < ∫ ω, (Y ω) ^ α ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨g, hg⟩ :=
    (hF.isDominatedVarying (isCdf_cdf _) hinfF).exists_cutoff (isCdf_cdf _) hLighter
  have hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) := hg
  have h107 : ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcut.2.2.1.eventually (Iic_mem_nhds zero_lt_one), h103] with x hx0 hgx hx103 y hy
    have hxy_le : x * g x ≤ x := mul_le_of_le_one_right hx0.le hgx
    exact hx103 y ⟨hy.1, hy.2.trans hxy_le⟩
  have hS := indepFun_isBivariateSarmanov_zero hX hY hind
  have hres := thm1_C_sarmanov hS hYpos hα hF tendsto_const_nhds
    (Or.inr ⟨hY_int, hLighter, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩)
  simp only [zero_mul, add_zero, one_mul] at hres
  refine ⟨hres.1, ?_, hres.2⟩
  have hF_mul : Asymptotics.IsRegularlyVarying
      (fun x ↦ (∫ ω, (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) (-α) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ mul_pos hres.1 (hinfF.one_sub_pos x),
      fun c hc ↦ ?_⟩
    simpa only [mul_div_mul_left _ _ hres.1.ne'] using hF.tendsto_div hc
  exact hF_mul.of_isEquivalent hres.2

end ClassicalBreiman

/-! ### 3. Remark 1.1 (Kernel Limits and Separation of (1.7) from (1.3)) -/

section Remark11

/-- **Remark 1.1 (Case 1 kernel limit)**: when `X` has an infinite right endpoint, the FGM kernel
`fgmKernel₁ P X x = 1 - 2 F(x)` converges to `-1` as `x → +∞`. -/
theorem fgmKernel₁_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P) :
    Tendsto (fgmKernel₁ P X) atTop (𝓝 (-1)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hlim : Tendsto (fun x ↦ 1 - 2 * cdf (P.map X) x) atTop (𝓝 (1 - 2 * 1)) :=
    tendsto_const_nhds.sub ((tendsto_cdf_atTop (P.map X)).const_mul 2)
  rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num] at hlim
  exact hlim

/-- **Remark 1.1 (Case 2 kernel limit)**: the exponential kernel `expKernel₁ P X x` converges to
`-(∫_{X ≥ 0} exp(-X) dP) / P(X ≥ 0)` as `x → +∞`. -/
theorem expKernel₁_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) :
    Tendsto (expKernel₁ P X) atTop
      (𝓝 (-((∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}))) := by
  let c₁ := (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-x) - c₁) atTop (𝓝 (0 - c₁)) :=
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).sub tendsto_const_nhds
  rw [zero_sub] at hlim
  refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  rw [expKernel₁_apply, ite_eq_left hx]

/-- **Remark 1.1 (separation of (1.7) from (1.3))**: there exist a positive slowly varying
function `L` (`L(x) = exp(-√(log(max x 1)))`) and a valid cutoff `g` for `expMeasure 1` vs
`paretoMeasure 1 1` such that `L` satisfies the cutoff ratio bound (1.7) (`L(x/y)/L(x) ≤ exp 1`
for `1 ≤ y ≤ x g(x)`), while `sup_{1 ≤ y ≤ x} L(x/y)/L(x) → +∞` so condition (1.3) fails. -/
theorem exists_slowlyVarying_satisfying_107_not_103 :
    ∃ (L g : ℝ → ℝ),
      Asymptotics.IsSlowlyVarying L ∧
      (∀ x > 0, 0 < L x) ∧
      CutoffFor g (cdf (expMeasure 1)) (cdf (paretoMeasure 1 1)) ∧
      (∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) ∧
      (∀ C : ℝ, ∀ᶠ x in atTop, ∃ y ∈ Set.Icc 1 x, C < L (x / y) / L x) := by
  let L : ℝ → ℝ := fun x ↦ Real.exp (-Real.sqrt (Real.log (max x 1)))
  have hL_pos : ∀ x : ℝ, 0 < L x := fun _ ↦ Real.exp_pos _
  have hsqrt_diff : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
      Real.sqrt (Real.log v) - Real.sqrt (Real.log u) ≤
        (Real.log v - Real.log u) / Real.sqrt (Real.log v) := by
    intro u v hu huv
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
    have hlv : 0 ≤ Real.log v := Real.log_nonneg (hu.trans huv)
    have hsq_u : 0 ≤ Real.sqrt (Real.log u) := Real.sqrt_nonneg _
    have hsq_v : 0 ≤ Real.sqrt (Real.log v) := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le (hu.trans huv) with rfl | hv1
    · have : u = 1 := le_antisymm huv hu; subst this; simp
    · have hlv_pos : 0 < Real.log v := Real.log_pos hv1
      have hsq_v_pos : 0 < Real.sqrt (Real.log v) := Real.sqrt_pos.mpr hlv_pos
      have hdiff_sq :
          (Real.sqrt (Real.log v) - Real.sqrt (Real.log u)) *
            (Real.sqrt (Real.log v) + Real.sqrt (Real.log u)) = Real.log v - Real.log u := by
        calc (Real.sqrt (Real.log v) - Real.sqrt (Real.log u)) *
              (Real.sqrt (Real.log v) + Real.sqrt (Real.log u))
            = Real.sqrt (Real.log v) ^ 2 - Real.sqrt (Real.log u) ^ 2 := by ring
          _ = Real.log v - Real.log u := by
              rw [Real.sq_sqrt hlv, Real.sq_sqrt hlu]
      rw [le_div_iff₀ hsq_v_pos, ← hdiff_sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (Real.sqrt_le_sqrt
        (Real.log_le_log (zero_lt_one.trans_le hu) huv)))
  have hL_sv : Asymptotics.IsSlowlyVarying L := by
    refine Asymptotics.isSlowlyVarying_iff.mpr
      ⟨Eventually.of_forall hL_pos, fun c hc ↦ ?_⟩
    have hdiff_zero : Tendsto (fun x : ℝ ↦
        Real.sqrt (Real.log (max (c * x) 1)) - Real.sqrt (Real.log (max x 1))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ ↦ |Real.log c| / Real.sqrt (Real.log x)) atTop (𝓝 0) := by
        have hsq_top : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
        exact tendsto_const_nhds.div_atTop hsq_top
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_gt_atTop (max (1 : ℝ) (1 / c))] with x hx
      have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
      have hx0 : 0 ≤ x := (zero_lt_one.trans hx1).le
      have hcx1 : 1 < c * x := by
        have h1 : 1 / c < x := (le_max_right _ _).trans_lt hx
        rwa [div_lt_iff₀ hc, mul_comm] at h1
      have hmax1 : max (c * x) 1 = c * x := max_eq_left hcx1.le
      have hmax2 : max x 1 = x := max_eq_left hx1.le
      rw [hmax1, hmax2, Real.norm_eq_abs, abs_le]
      rcases le_or_gt 1 c with hc1 | hc1
      · have hle_cx : x ≤ c * x := le_mul_of_one_le_left hx0 hc1
        have h1 := hsqrt_diff hx1.le hle_cx
        have hsq_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (c * x)) :=
          Real.sqrt_le_sqrt (Real.log_le_log (zero_lt_one.trans hx1) hle_cx)
        have hpos_x : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (Real.log_pos hx1)
        have h2 : (Real.log (c * x) - Real.log x) / Real.sqrt (Real.log (c * x)) ≤
            |Real.log c| / Real.sqrt (Real.log x) := by
          calc (Real.log (c * x) - Real.log x) / Real.sqrt (Real.log (c * x))
              = Real.log c / Real.sqrt (Real.log (c * x)) := by
                  rw [Real.log_mul hc.ne' (zero_lt_one.trans hx1).ne', add_sub_cancel_right]
            _ ≤ |Real.log c| / Real.sqrt (Real.log x) := by
                  rw [abs_of_nonneg (Real.log_nonneg hc1)]
                  exact div_le_div_of_nonneg_left (Real.log_nonneg hc1) hpos_x hsq_le
        refine ⟨by
          linarith [abs_nonneg (Real.log c), div_nonneg (abs_nonneg (Real.log c)) hpos_x.le],
          h1.trans h2⟩
      · have hle_x : c * x ≤ x := mul_le_of_le_one_left hx0 hc1.le
        have h1 := hsqrt_diff hcx1.le hle_x
        have hpos_x : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (Real.log_pos hx1)
        have h2 : (Real.log x - Real.log (c * x)) / Real.sqrt (Real.log x) =
            |Real.log c| / Real.sqrt (Real.log x) := by
          rw [Real.log_mul hc.ne' (zero_lt_one.trans hx1).ne', sub_add_cancel_right,
            abs_of_nonpos (Real.log_nonpos hc.le hc1.le)]
        rw [h2] at h1
        have hsq_le : Real.sqrt (Real.log (c * x)) ≤ Real.sqrt (Real.log x) :=
          Real.sqrt_le_sqrt (Real.log_le_log (zero_lt_one.trans hcx1) hle_x)
        refine ⟨by linarith, ?_⟩
        linarith [div_nonneg (abs_nonneg (Real.log c)) hpos_x.le]
    have hneg_zero : Tendsto (fun x : ℝ ↦
        -(Real.sqrt (Real.log (max (c * x) 1)) - Real.sqrt (Real.log (max x 1)))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hdiff_zero.neg
    have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg_zero
    rw [Real.exp_zero] at hexp
    refine hexp.congr fun x ↦ ?_
    dsimp only [Function.comp_apply, L]
    rw [← Real.exp_sub]; congr 1; ring
  let g : ℝ → ℝ := fun x ↦
    Real.exp (Real.sqrt (Real.log (max x (Real.exp 1))) - Real.log (max x (Real.exp 1)))
  have hg_pos : ∀ x : ℝ, 0 < g x := fun _ ↦ Real.exp_pos _
  have hcut : CutoffFor g (cdf (expMeasure 1)) (cdf (paretoMeasure 1 1)) := by
    have hg_anti : Antitone g := by
      intro a b hab
      dsimp only [g]
      rw [Real.exp_le_exp]
      let u := Real.log (max a (Real.exp 1))
      let v := Real.log (max b (Real.exp 1))
      have hu1 : 1 ≤ u := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_max_right a _)
      have huv : u ≤ v :=
        Real.log_le_log ((Real.exp_pos 1).trans_le (le_max_right a _)) (max_le_max_right _ hab)
      have hv1 : 1 ≤ v := hu1.trans huv
      have hsq_u1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
      have hsq_v1 : 1 ≤ Real.sqrt v := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv1
      have hdiff_sq :
          (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
        calc (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u)
            = Real.sqrt v ^ 2 - Real.sqrt u ^ 2 := by ring
          _ = v - u := by
              rw [Real.sq_sqrt (zero_le_one.trans hv1), Real.sq_sqrt (zero_le_one.trans hu1)]
      nlinarith
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have hsub_bot : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.log x) atTop atBot := by
        simpa using Real.tendsto_log_atTop.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
      have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * Real.log x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hsub_bot
      refine squeeze_zero' (Eventually.of_forall fun x ↦ (hg_pos x).le) ?_ hexp_zero
      filter_upwards [eventually_ge_atTop (Real.exp 4)] with x hx
      have hge1 : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
      have hlx4 : 4 ≤ Real.log x := by
        rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hx
      have hsq_le : Real.sqrt (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      dsimp only [g]; rw [max_eq_left hge1, Real.exp_le_exp]; linarith
    have heq_ge : ∀ z ≥ Real.exp 1, z * g z = Real.exp (Real.sqrt (Real.log z)) := fun z hz ↦ by
      calc z * g z
          = Real.exp (Real.log z) * Real.exp (Real.sqrt (Real.log z) - Real.log z) := by
              rw [Real.exp_log ((Real.exp_pos 1).trans_le hz)]; dsimp only [g]; rw [max_eq_left hz]
        _ = Real.exp (Real.sqrt (Real.log z)) := by rw [← Real.exp_add]; congr 1; ring
    have h1_mono : MonotoneOn (fun x ↦ x * g x) (Set.Ici (Real.exp 1)) := by
      intro a ha b hb hab
      dsimp only
      rw [heq_ge a ha, heq_ge b hb, Real.exp_le_exp]
      exact Real.sqrt_le_sqrt (Real.log_le_log ((Real.exp_pos 1).trans_le ha) hab)
    have h0_mono : MonotoneOn (fun x ↦ x * g x) (Set.Icc (0 : ℝ) (Real.exp 1)) := by
      intro a ha b hb hab
      dsimp only
      have hga : g a = 1 := by
        dsimp only [g]; rw [max_eq_right ha.2, Real.log_exp, Real.sqrt_one, sub_self, Real.exp_zero]
      have hgb : g b = 1 := by
        dsimp only [g]; rw [max_eq_right hb.2, Real.log_exp, Real.sqrt_one, sub_self, Real.exp_zero]
      rw [hga, hgb, mul_one, mul_one]; exact hab
    have hmul_mono : MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) := by
      intro a ha b hb hab
      rcases le_or_gt b (Real.exp 1) with hbe | heb
      · exact h0_mono ⟨ha, hab.trans hbe⟩ ⟨hb, hbe⟩ hab
      · rcases le_or_gt (Real.exp 1) a with hea | hae
        · exact h1_mono hea heb.le hab
        · exact (h0_mono ⟨ha, hae.le⟩ ⟨(Real.exp_pos 1).le, le_rfl⟩ hae.le).trans
            (h1_mono le_rfl heb.le heb.le)
    have hmul_lim : Tendsto (fun x ↦ x * g x) atTop atTop := by
      have hexp_top : Tendsto (fun x : ℝ ↦ Real.exp (Real.sqrt (Real.log x))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine hexp_top.congr' ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      exact (heq_ge x hx).symm
    have hexp_tail : ∀ z ≥ 0, 1 - cdf (expMeasure 1) z = Real.exp (-z) := fun z hz ↦ by
      have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one z, ite_eq_left hz]
      norm_num
    have hratio_lim : Tendsto (fun x ↦
        (1 - cdf (expMeasure 1) (x * g x)) / (1 - cdf (paretoMeasure 1 1) x)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ ↦ x * Real.exp (-Real.exp (Real.sqrt (Real.log x))))
          atTop (𝓝 0) := by
        have ht_lim : Tendsto (fun t : ℝ ↦ Real.exp (t ^ 2 - Real.exp t)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have hsub : ∀ t ≥ 4, t ^ 2 - Real.exp t ≤ -t := by
            intro t ht
            have hexp_ge : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
              have h4 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t) 4
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
                Nat.cast_one, Nat.cast_mul] at h4
              linarith
            nlinarith
          exact tendsto_atBot_mono' atTop
            ((eventually_ge_atTop (4 : ℝ)).mono fun t ht ↦ hsub t ht)
            tendsto_neg_atTop_atBot
        refine (ht_lim.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp only [Function.comp_apply]
        rw [Real.sq_sqrt (Real.log_nonneg hx), Real.exp_sub, Real.exp_log (zero_lt_one.trans_le hx),
          div_eq_mul_inv, Real.exp_neg]
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      have hxg_nn : 0 ≤ x * g x := mul_nonneg hx_pos.le (hg_pos x).le
      rw [hexp_tail (x * g x) hxg_nn, heq_ge x hx,
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one x,
        ite_eq_right (not_lt.mpr hx1), sub_sub_cancel, Real.rpow_one, one_div, div_inv_eq_mul,
        mul_comm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le)]
    exact ⟨fun x _ ↦ hg_pos x, hg_anti.antitoneOn (Set.Ici (0 : ℝ)), hg_lim, hmul_mono, hmul_lim,
      hratio_lim⟩
  refine ⟨L, g, hL_sv, fun x _ ↦ hL_pos x, hcut, ⟨Real.exp 1, ?_⟩, fun C ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx y hy
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hgx_le1 : g x ≤ 1 := by
      dsimp only [g]
      rw [max_eq_left hx, Real.exp_le_one_iff]
      have hlx1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hsq_x1 : 1 ≤ Real.sqrt (Real.log x) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlx1
      nlinarith [Real.sq_sqrt (zero_le_one.trans hlx1)]
    have hy_lex : y ≤ x := hy.2.trans (mul_le_of_le_one_right hx_pos.le hgx_le1)
    have hxy_ge : 1 ≤ x / y := (one_le_div hy_pos).mpr hy_lex
    have hlog_y_le : Real.log y ≤ Real.sqrt (Real.log x) := by
      have hy_le_exp : y ≤ Real.exp (Real.sqrt (Real.log x)) := by
        have heq : x * g x = Real.exp (Real.sqrt (Real.log x)) := by
          calc x * g x
              = Real.exp (Real.log x) * Real.exp (Real.sqrt (Real.log x) - Real.log x) := by
                  rw [Real.exp_log hx_pos]; dsimp only [g]; rw [max_eq_left hx]
            _ = Real.exp (Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; congr 1; ring
        have hy2 : y ≤ x * g x := hy.2
        rwa [heq] at hy2
      rw [← Real.log_exp (Real.sqrt (Real.log x))]
      exact Real.log_le_log hy_pos hy_le_exp
    have hlx1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
    have hsq_x1 : 1 ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlx1
    have hlog_xy_ge : (Real.sqrt (Real.log x) - 1) ^ 2 ≤ Real.log (x / y) := by
      rw [Real.log_div hx_pos.ne' hy_pos.ne']
      nlinarith [Real.sq_sqrt (zero_le_one.trans hlx1)]
    have hsq_xy_ge : Real.sqrt (Real.log x) - 1 ≤ Real.sqrt (Real.log (x / y)) := by
      rw [← Real.sqrt_sq (sub_nonneg.mpr hsq_x1)]
      exact Real.sqrt_le_sqrt hlog_xy_ge
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    dsimp only [L]
    rw [max_eq_left hxy_ge, max_eq_left hx1, ← Real.exp_sub, Real.exp_le_exp]
    linarith
  · have htop : Tendsto (fun x : ℝ ↦ Real.exp (Real.sqrt (Real.log x))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ), htop.eventually (eventually_gt_atTop C)]
      with x hx1 hxC
    refine ⟨x, ⟨hx1, le_rfl⟩, ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    rw [div_self hx_pos.ne']
    dsimp only [L]
    rw [max_self, max_eq_left hx1, Real.log_one, Real.sqrt_zero, neg_zero, Real.exp_zero,
      one_div, Real.exp_neg, inv_inv]
    exact hxC

end Remark11

end Papers.arxiv_2404_17404

end

end
