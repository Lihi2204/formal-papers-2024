module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Defs
public import PaperLib.Analysis.Asymptotics.RegularVariation

import PaperLib.Analysis.Asymptotics.Karamata

/-!
# Slowly Varying Sequences and Quantitative Discrete Karamata Bounds

This module formalizes the deterministic theory of slowly varying sequences `IsSlowlyVaryingSeq`
(`Asymptotics.IsRegularlyVaryingSeq · 0`), its equivalence with slow variation of the ceiling
interpolation `seqCeil γ`, algebraic closure properties, polynomial decay and discrete Karamata
summation asymptotics, finite-threshold quantitative discrete Karamata and dyadic polynomial-decay
bounds (with thresholds uniform in the sequence), and the logarithmic power crossing inequalities
for $c_1 x (\log x)^{1/(1+a)}$ versus $c_2 x \log x$.

## Main declarations

- `measurable_seqCeil`, `isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil`, `isSlowlyVaryingSeq_log`,
  `not_isSlowlyVaryingSeq_two_pow`: Borel measurability of `seqCeil γ`, equivalence between
  `IsSlowlyVaryingSeq γ` and `Asymptotics.IsSlowlyVarying (seqCeil γ)`, algebraic closure under
  reciprocals, squares, products, quotients, and real powers, logarithmic example, and exponential
  non-example.
- `tendsto_rpow_neg_mul_seqCeil_zero`, `tendsto_rpow_neg_mul_nat_zero`,
  `tendsto_sum_Icc_div_mul_seqCeil_one`, `tendsto_sum_Icc_div_mul_seqCeil_one_of_monotone`,
  `tendsto_sum_Icc_floor_div_mul_seqCeil_one`: polynomial decay $x^{-\alpha}\gamma(x) \to 0$
  ($\alpha > 0$) and discrete Karamata summation $\sum_{k=1}^n \gamma_k / (n \gamma_n) \to 1$
  and $\sum_{k=1}^{\lfloor x \rfloor} \gamma_k / (x \gamma(x)) \to 1$.
- `karamata_sum_Icc_bounds_of_ratio_mem_Icc`, `karamata_sum_Icc_floor_bounds_of_ratio_mem_Icc`,
  `dyadic_rpow_neg_mul_seqCeil_le`, `rpow_neg_mul_seqCeil_two_pow_mul_le`: finite-threshold
  quantitative discrete Karamata summation bounds and uniform-threshold dyadic polynomial decay
  bounds.
- `mul_log_rpow_le_mul_log_of_exp_lt`, `mul_log_le_mul_log_rpow_of_lt_exp`,
  `mul_log_rpow_le_mul_log_nat_of_exp_lt`, `mul_log_le_mul_log_rpow_nat_of_lt_exp`: logarithmic
  power crossing inequalities above and below $\exp((c_1 / c_2)^{(1+a)/a})$.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec:Tightness}` (ceiling interpolation and $\mathrm{SV}_0$, lines 296--299; reciprocal
  and inverse-square closure used in `\label{Cor:lambdaslowv}`):
  `isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil`, `IsSlowlyVaryingSeq.inv`,
  `IsSlowlyVaryingSeq.sq`, `IsSlowlyVaryingSeq.mul`, `IsSlowlyVaryingSeq.rpow_const`,
  `isSlowlyVaryingSeq_log`.
- `\label{Prop:Karamathalimit1}`,
  `\label{eq:lowerboundwithkaramataslow}` (lines 360--397):
  `tendsto_rpow_neg_mul_seqCeil_zero`, `tendsto_rpow_neg_mul_nat_zero`,
  `tendsto_sum_Icc_div_mul_seqCeil_one`, `tendsto_sum_Icc_div_mul_seqCeil_one_of_monotone`,
  `tendsto_sum_Icc_floor_div_mul_seqCeil_one`, `karamata_sum_Icc_bounds_of_ratio_mem_Icc`,
  `karamata_sum_Icc_floor_bounds_of_ratio_mem_Icc`, `rpow_neg_mul_seqCeil_two_pow_mul_le`,
  `dyadic_rpow_neg_mul_seqCeil_le`.
- `\label{sec:law1}` (crossing-threshold remark, lines 644--646):
  `mul_log_rpow_le_mul_log_of_exp_lt`, `mul_log_le_mul_log_rpow_of_lt_exp`,
  `mul_log_rpow_le_mul_log_nat_of_exp_lt`, `mul_log_le_mul_log_rpow_nat_of_lt_exp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2405_05793

open Asymptotics

/-! ### 1. Properties of Ceiling Interpolation and Slowly Varying Sequences (`SV₀`) -/

/-- On $(-\infty, 0]$, `seqCeil γ` takes the constant value $\gamma_0$. -/
theorem seqCeil_of_nonpos (γ : ℕ → ℝ) {x : ℝ} (hx : x ≤ 0) : seqCeil γ x = γ 0 := by
  rw [seqCeil_apply, Nat.ceil_eq_zero.mpr hx]

/-- Strict positivity of `seqCeil γ` on $(0, \infty)$ is equivalent to strict positivity of $\gamma$
at all positive indices $k \ge 1$. -/
theorem forall_pos_seqCeil_pos_iff {γ : ℕ → ℝ} :
    (∀ x > 0, 0 < seqCeil γ x) ↔ ∀ k ≥ 1, 0 < γ k := by
  refine ⟨fun h k hk ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [seqCeil_apply] using h (k : ℝ) (by exact_mod_cast hk)
  · rw [seqCeil_apply]; exact h ⌈x⌉₊ (Nat.ceil_pos.mpr hx)

/-- Eventual strict positivity of `seqCeil γ` at $+\infty$ is equivalent to eventual strict
positivity of the sequence $\gamma$ at $+\infty$. -/
theorem eventually_seqCeil_pos_iff {γ : ℕ → ℝ} :
    (∀ᶠ x in atTop, 0 < seqCeil γ x) ↔ ∀ᶠ n in atTop, 0 < γ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, seqCeil_apply, Nat.ceil_natCast] using
      tendsto_natCast_atTop_atTop.eventually h
  · obtain ⟨N, hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
    rw [seqCeil_apply]; exact hN ⌈x⌉₊ (by exact_mod_cast hx.trans (Nat.le_ceil x))

private lemma measurable_nat_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
  intro s _
  rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' s = ⋃ n ∈ s, (Nat.ceil : ℝ → ℕ) ⁻¹' {n} by ext x; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  rcases n with _ | k
  · rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Iic (0 : ℝ) by ext x; simp]; exact measurableSet_Iic
  · have hk : (Nat.ceil : ℝ → ℕ) ⁻¹' {k + 1} = Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_Ioc]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hlt : k < ⌈x⌉₊ := by omega
        have hle : ⌈x⌉₊ ≤ k + 1 := by omega
        exact ⟨Nat.lt_ceil.mp hlt, (Nat.ceil_le.mp hle).trans_eq (by norm_cast)⟩
      · have hlt : k < ⌈x⌉₊ := Nat.lt_ceil.mpr h1
        have hle : ⌈x⌉₊ ≤ k + 1 := Nat.ceil_le.mpr h2
        omega
    rw [hk]; exact measurableSet_Ioc

/-- For every sequence $\gamma : \mathbb{N} \to \mathbb{R}$, the ceiling interpolation
`seqCeil γ` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_seqCeil (γ : ℕ → ℝ) : Measurable (seqCeil γ) := by
  rw [seqCeil_def]; exact (Measurable.of_discrete : Measurable γ).comp measurable_nat_ceil

/-- Monotonicity of $\gamma$ on $\mathbb{N}$ implies monotonicity of `seqCeil γ` on $\mathbb{R}$. -/
theorem monotone_seqCeil {γ : ℕ → ℝ} (hγ : Monotone γ) : Monotone (seqCeil γ) :=
  fun _ _ hxy ↦ by simp only [seqCeil_apply]; exact hγ (Nat.ceil_mono hxy)

/-- Monotonicity of $\gamma$ on $\{k \in \mathbb{N} \mid 1 \le k\}$ implies monotonicity of
`seqCeil γ` on $(0, \infty)$. -/
theorem monotoneOn_seqCeil_Ioi {γ : ℕ → ℝ} (hγ : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ i ≤ γ j) :
    MonotoneOn (seqCeil γ) (Ioi 0) := by
  intro _ hx _ _ hxy
  simp only [seqCeil_apply]
  exact hγ (Nat.ceil_pos.mpr hx) (Nat.ceil_mono hxy)

/-- `seqCeil` commutes with pointwise reciprocals. -/
theorem seqCeil_inv (γ : ℕ → ℝ) : seqCeil (fun n ↦ (γ n)⁻¹) = fun x ↦ (seqCeil γ x)⁻¹ := by
  ext x; simp only [seqCeil_apply]

/-- `seqCeil` commutes with pointwise squaring. -/
theorem seqCeil_sq (γ : ℕ → ℝ) : seqCeil (fun n ↦ (γ n) ^ 2) = fun x ↦ (seqCeil γ x) ^ 2 := by
  ext x; simp only [seqCeil_apply]

/-- `seqCeil` commutes with pointwise real powers. -/
theorem seqCeil_rpow_const (γ : ℕ → ℝ) (α : ℝ) :
    seqCeil (fun n ↦ (γ n) ^ α) = fun x ↦ (seqCeil γ x) ^ α := by
  ext x; simp only [seqCeil_apply]

/-- `seqCeil` commutes with pointwise multiplication. -/
theorem seqCeil_mul (γ₁ γ₂ : ℕ → ℝ) :
    seqCeil (fun n ↦ γ₁ n * γ₂ n) = fun x ↦ seqCeil γ₁ x * seqCeil γ₂ x := by
  ext x; simp only [seqCeil_apply]

/-- `seqCeil` commutes with pointwise division. -/
theorem seqCeil_div (γ₁ γ₂ : ℕ → ℝ) :
    seqCeil (fun n ↦ γ₁ n / γ₂ n) = fun x ↦ seqCeil γ₁ x / seqCeil γ₂ x := by
  ext x; simp only [seqCeil_apply]

private lemma tendsto_floor_div_seqCeil_one {γ : ℕ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying (seqCeil γ)) :
    Tendsto (fun x : ℝ ↦ γ ⌊x⌋₊ / seqCeil γ x) atTop (𝓝 1) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div (measurable_seqCeil γ) (a := 1 / 2) (b := 1) (by norm_num))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hunif ε hε)
  refine ⟨max 2 X, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 X).trans hx
  have hx_pos : 0 < x := by linarith
  have hc_mem : (⌊x⌋₊ : ℝ) / x ∈ Icc (1 / 2 : ℝ) 1 := by
    refine ⟨?_, (div_le_one hx_pos).mpr (Nat.floor_le hx_pos.le)⟩
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hx_pos]; linarith [Nat.lt_floor_add_one x]
  have hstep := hX x ((le_max_right 2 X).trans hx) ((⌊x⌋₊ : ℝ) / x) hc_mem
  rwa [div_mul_cancel₀ _ hx_pos.ne', seqCeil_natCast, dist_comm] at hstep

/-- Equivalence between discrete slow variation `IsSlowlyVaryingSeq γ`
(`Asymptotics.IsRegularlyVaryingSeq γ 0`) and continuous slow variation of the ceiling
interpolation `Asymptotics.IsSlowlyVarying (seqCeil γ)`. -/
theorem isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil (γ : ℕ → ℝ) :
    IsSlowlyVaryingSeq γ ↔ Asymptotics.IsSlowlyVarying (seqCeil γ) := by
  refine ⟨fun hγ ↦ ?_, fun hL ↦ ?_⟩
  · have hfl : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ γ ⌊x⌋₊) :=
      Asymptotics.isRegularlyVarying_zero_iff.mp
        (Asymptotics.isRegularlyVaryingSeq_iff_isRegularlyVarying_floor.mp hγ)
    have hne : ∀ᶠ x : ℝ in atTop, γ ⌊x⌋₊ ≠ 0 :=
      (tendsto_nat_floor_atTop (α := ℝ)).eventually hγ.eventually_ne_zero
    refine hfl.of_isEquivalent ((isEquivalent_iff_tendsto_one hne).mpr ?_)
    have hsucc : Tendsto (fun x : ℝ ↦ γ (⌊x⌋₊ + 1) / γ ⌊x⌋₊) atTop (𝓝 1) :=
      hγ.tendsto_succ_div_one.comp (tendsto_nat_floor_atTop (α := ℝ))
    have hlo : Tendsto (fun x : ℝ ↦ min (1 : ℝ) (γ (⌊x⌋₊ + 1) / γ ⌊x⌋₊)) atTop (𝓝 1) := by
      simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hsucc
    have hhi : Tendsto (fun x : ℝ ↦ max (1 : ℝ) (γ (⌊x⌋₊ + 1) / γ ⌊x⌋₊)) atTop (𝓝 1) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hsucc
    have hbounds : ∀ᶠ x : ℝ in atTop,
        min (1 : ℝ) (γ (⌊x⌋₊ + 1) / γ ⌊x⌋₊) ≤ (seqCeil γ / fun y : ℝ ↦ γ ⌊y⌋₊) x ∧
          (seqCeil γ / fun y : ℝ ↦ γ ⌊y⌋₊) x ≤ max (1 : ℝ) (γ (⌊x⌋₊ + 1) / γ ⌊x⌋₊) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hne] with x hx hx0
      dsimp only [Pi.div_apply]; rw [seqCeil_apply]
      rcases eq_or_lt_of_le (Nat.floor_le hx.le) with hfl_eq | hfl_lt
      · have hceil_eq : ⌈x⌉₊ = ⌊x⌋₊ := calc
          ⌈x⌉₊ = ⌈(⌊x⌋₊ : ℝ)⌉₊ := by rw [hfl_eq]
          _ = ⌊x⌋₊ := Nat.ceil_natCast _
        rw [hceil_eq, div_self hx0]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · have hceil_eq : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
          have := Nat.lt_ceil.mpr hfl_lt
          have hle_x : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one x).le
          have := Nat.ceil_le.mpr hle_x
          omega
        rw [hceil_eq]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  · exact Asymptotics.isRegularlyVaryingSeq_iff_isRegularlyVarying_floor.mpr
      (Asymptotics.isRegularlyVarying_zero_iff.mpr (hL.of_isEquivalent
        ((isEquivalent_iff_tendsto_one hL.eventually_ne_zero).mpr
          (tendsto_floor_div_seqCeil_one hL))))

/-- Characterization of `IsSlowlyVaryingSeq γ` by eventual positivity of $\gamma_n$ and the
right-multiplied ratio limit $\lim_{x \to +\infty} \gamma(x t) / \gamma(x) = 1$ for all $t > 0$. -/
theorem isSlowlyVaryingSeq_iff_tendsto_div_mul_right {γ : ℕ → ℝ} :
    IsSlowlyVaryingSeq γ ↔
      (∀ᶠ n in atTop, 0 < γ n) ∧
        ∀ t > 0, Tendsto (fun x ↦ seqCeil γ (x * t) / seqCeil γ x) atTop (𝓝 1) := by
  rw [isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil, isSlowlyVarying_iff,
    eventually_seqCeil_pos_iff]
  exact and_congr_right' ⟨fun h t ht ↦ by simpa only [mul_comm] using h t ht,
    fun h c hc ↦ by simpa only [mul_comm] using h c hc⟩

/-- Constructor for `IsSlowlyVaryingSeq γ` from strict positivity of `seqCeil γ` on $(0, \infty)$
and the ratio limit $\lim_{x \to +\infty} \gamma(x t) / \gamma(x) = 1$ for all $t > 0$. -/
theorem isSlowlyVaryingSeq_of_pos {γ : ℕ → ℝ} (hpos : ∀ x > 0, 0 < seqCeil γ x)
    (hlim : ∀ t > 0, Tendsto (fun x ↦ seqCeil γ (x * t) / seqCeil γ x) atTop (𝓝 1)) :
    IsSlowlyVaryingSeq γ :=
  (isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil γ).mpr
    ⟨(eventually_gt_atTop (0 : ℝ)).mono hpos, fun c hc ↦ by simpa only [mul_comm] using hlim c hc⟩

/-- A slowly varying sequence is eventually strictly positive. -/
theorem IsSlowlyVaryingSeq.eventually_pos {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) :
    ∀ᶠ n in atTop, 0 < γ n :=
  Asymptotics.IsRegularlyVaryingSeq.eventually_pos hγ

/-- Reciprocal closure for slowly varying sequences: if $\gamma \in \mathrm{SV}_0$, then
$(\gamma_n^{-1})_n \in \mathrm{SV}_0$. -/
theorem IsSlowlyVaryingSeq.inv {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) :
    IsSlowlyVaryingSeq (fun n ↦ (γ n)⁻¹) := by
  simpa only [neg_zero] using Asymptotics.IsRegularlyVaryingSeq.inv hγ

/-- Product closure for slowly varying sequences. -/
theorem IsSlowlyVaryingSeq.mul {γ₁ γ₂ : ℕ → ℝ} (h₁ : IsSlowlyVaryingSeq γ₁)
    (h₂ : IsSlowlyVaryingSeq γ₂) : IsSlowlyVaryingSeq (fun n ↦ γ₁ n * γ₂ n) := by
  simpa only [add_zero] using Asymptotics.IsRegularlyVaryingSeq.mul h₁ h₂

/-- Quotient closure for slowly varying sequences. -/
theorem IsSlowlyVaryingSeq.div {γ₁ γ₂ : ℕ → ℝ} (h₁ : IsSlowlyVaryingSeq γ₁)
    (h₂ : IsSlowlyVaryingSeq γ₂) : IsSlowlyVaryingSeq (fun n ↦ γ₁ n / γ₂ n) := by
  simpa only [sub_zero] using Asymptotics.IsRegularlyVaryingSeq.div h₁ h₂

/-- Square closure for slowly varying sequences: if $\gamma \in \mathrm{SV}_0$, then
$(\gamma_n^2)_n \in \mathrm{SV}_0$. -/
theorem IsSlowlyVaryingSeq.sq {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) :
    IsSlowlyVaryingSeq (fun n ↦ (γ n) ^ 2) := by
  simpa only [pow_two] using hγ.mul hγ

/-- Real-power closure for slowly varying sequences: if $\gamma \in \mathrm{SV}_0$ and
$\alpha \in \mathbb{R}$, then $(\gamma_n^\alpha)_n \in \mathrm{SV}_0$. -/
theorem IsSlowlyVaryingSeq.rpow_const {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) (α : ℝ) :
    IsSlowlyVaryingSeq (fun n ↦ (γ n) ^ α) := by
  simpa only [mul_zero] using Asymptotics.IsRegularlyVaryingSeq.rpow_const hγ α

/-- Any positive constant sequence $(c)_n$ ($c > 0$) belongs to $\mathrm{SV}_0$. -/
theorem isSlowlyVaryingSeq_const {c : ℝ} (hc : 0 < c) : IsSlowlyVaryingSeq (fun _ ↦ c) :=
  Asymptotics.isRegularlyVaryingSeq_const hc

/-- The logarithmic sequence $n \mapsto \log n$ belongs to $\mathrm{SV}_0$. -/
theorem isSlowlyVaryingSeq_log : IsSlowlyVaryingSeq (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  Asymptotics.isRegularlyVaryingSeq_of_isRegularlyVarying Real.measurable_log
    isSlowlyVarying_log.isRegularlyVarying (Eventually.of_forall fun _ ↦ rfl)

/-- Non-tautology benchmark: the geometric sequence $n \mapsto 2^n$ is not slowly varying. -/
theorem not_isSlowlyVaryingSeq_two_pow : ¬ IsSlowlyVaryingSeq (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  intro h
  have hlim := ((isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil _).mp
    h).tendsto_rpow_neg_mul_nhds_zero (measurable_seqCeil _) zero_lt_one
  have hge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ((n : ℝ) ^ (-1 : ℝ) *
      seqCeil (fun k : ℕ ↦ (2 : ℝ) ^ k) (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [seqCeil_natCast, Real.rpow_neg_one, inv_mul_eq_div]
    exact (one_le_div (by exact_mod_cast hn)).mpr (by exact_mod_cast n.lt_two_pow_self.le)
  have h01 : (1 : ℝ) ≤ 0 := ge_of_tendsto (hlim.comp tendsto_natCast_atTop_atTop) hge
  norm_num at h01

/-! ### 2. Quantitative Finite-Threshold Discrete Karamata and Dyadic Decay Bounds -/

/-- Finite-threshold quantitative discrete Karamata summation bounds: if $\gamma : \mathbb{N} \to
\mathbb{R}$ is monotone nondecreasing and strictly positive on $\{k \ge 1\}$, and for $n > n_0$
all grid points $\lceil n j / \ell \rceil$ ($1 \le j \le \ell$) have values within $(1 \pm \delta)
\gamma_n$, then for every $n > \max(n_0, \ell)$,
$$\frac{\ell - 1}{\ell}(1 - \delta) - \frac{\ell}{n} \le
  \frac{\sum_{k=1}^n \gamma_k}{n \gamma_n} \le 1 + \delta + \frac{\ell}{n}.$$ -/
theorem karamata_sum_Icc_bounds_of_ratio_mem_Icc {γ : ℕ → ℝ}
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ i ≤ γ j)
    (hpos : ∀ k ≥ 1, 0 < γ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hratio : ∀ n > n₀, ∀ j ∈ Finset.Icc 1 ℓ,
      (1 - δ) * γ n ≤ γ ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ∧
        γ ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ≤ (1 + δ) * γ n)
    {n : ℕ} (hn : max n₀ ℓ < n) :
    ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (1 - δ) - (ℓ : ℝ) / (n : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n) ∧
      (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n) ≤ 1 + δ + (ℓ : ℝ) / (n : ℝ) := by
  have hn_gt_n₀ : n₀ < n := (le_max_left n₀ ℓ).trans_lt hn
  have hn_gt_ℓ : ℓ < n := (le_max_right n₀ ℓ).trans_lt hn
  have hn1 : 1 ≤ n := hn₀.trans hn_gt_n₀.le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hγn_pos : 0 < γ n := hpos n hn1
  have hdenom_pos : 0 < (n : ℝ) * γ n := mul_pos hn_pos hγn_pos
  refine ⟨?_, ?_⟩
  · let b₁ : ℕ := ⌈(n : ℝ) * (1 : ℝ) / (ℓ : ℝ)⌉₊
    have hb₁_le_n : b₁ ≤ n := Nat.ceil_le.mpr (by rw [mul_one, div_le_iff₀ hℓ_pos]; nlinarith)
    have hb₁_pos : 1 ≤ b₁ := Nat.ceil_pos.mpr (div_pos (by positivity) hℓ_pos)
    have h_sum_ge : ∑ k ∈ Finset.Ioc b₁ n, γ k ≤ ∑ k ∈ Finset.Icc 1 n, γ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, hk.2⟩)
        fun k hk _ ↦ (hpos k (Finset.mem_Icc.mp hk).1).le
    have h_lo_b₁ : (1 - δ) * γ n ≤ γ b₁ := by
      simpa [b₁] using (hratio n hn_gt_n₀ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩)).1
    have h_card_sum : ((n - b₁ : ℕ) : ℝ) * ((1 - δ) * γ n) ≤ ∑ k ∈ Finset.Ioc b₁ n, γ k := by
      simpa [Nat.card_Ioc, nsmul_eq_mul] using Finset.card_nsmul_le_sum (Finset.Ioc b₁ n) _ _
        fun k hk ↦ h_lo_b₁.trans (hmono hb₁_pos (Finset.mem_Ioc.mp hk).1.le)
    have hb₁_lt : (b₁ : ℝ) < (n : ℝ) / (ℓ : ℝ) + 1 := by
      simpa [b₁] using Nat.ceil_lt_add_one (div_nonneg (by positivity) hℓ_pos.le)
    have h_cnt : ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (n : ℝ) - 1 ≤ ((n - b₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hb₁_le_n]
      have h_id : (n : ℝ) - (n : ℝ) / (ℓ : ℝ) = ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (n : ℝ) := by
        field_simp [hℓ_pos.ne']
      linarith
    have h_prod_le := (mul_le_mul_of_nonneg_right h_cnt (mul_nonneg (by linarith) hγn_pos.le)).trans
      (h_card_sum.trans h_sum_ge)
    rw [le_div_iff₀ hdenom_pos]
    have h_rem : (1 - δ) * γ n ≤ (ℓ : ℝ) / (n : ℝ) * ((n : ℝ) * γ n) := by
      have h_eq : (ℓ : ℝ) / (n : ℝ) * ((n : ℝ) * γ n) = (ℓ : ℝ) * γ n := by field_simp [hn_pos.ne']
      rw [h_eq]; nlinarith
    have h_alg : (((ℓ : ℝ) - 1) / (ℓ : ℝ) * (1 - δ) - (ℓ : ℝ) / (n : ℝ)) * ((n : ℝ) * γ n) =
        (((ℓ : ℝ) - 1) / (ℓ : ℝ) * (n : ℝ) - 1) * ((1 - δ) * γ n) +
          ((1 - δ) * γ n - (ℓ : ℝ) / (n : ℝ) * ((n : ℝ) * γ n)) := by ring
    linarith
  · have h_hi_ℓ : γ n ≤ (1 + δ) * γ n := by
      have hceil_ℓ : ⌈(n : ℝ) * (ℓ : ℝ) / (ℓ : ℝ)⌉₊ = n := by
        rw [mul_div_cancel_right₀ (n : ℝ) hℓ_pos.ne', Nat.ceil_natCast]
      simpa only [hceil_ℓ] using (hratio n hn_gt_n₀ ℓ (Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩)).2
    have h_sum_le : ∑ k ∈ Finset.Icc 1 n, γ k ≤ (n : ℝ) * ((1 + δ) * γ n) := by
      simpa [Nat.card_Icc, nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Icc 1 n) _ _
        fun k hk ↦ (hmono (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).trans h_hi_ℓ
    have h_div_le : (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n) ≤ 1 + δ := by
      rw [div_le_iff₀ hdenom_pos]
      linarith [show (n : ℝ) * ((1 + δ) * γ n) = (1 + δ) * ((n : ℝ) * γ n) by ring]
    have h_rem_pos : 0 < (ℓ : ℝ) / (n : ℝ) := div_pos hℓ_pos hn_pos
    linarith [hδ0, hn_gt_ℓ]

/-- Real-parameter finite-threshold discrete Karamata summation bounds: under the same grid-ratio
hypotheses as `karamata_sum_Icc_bounds_of_ratio_mem_Icc`, for every real $x > \max(n_0, \ell)$,
$$\frac{\ell - 1}{\ell}(1 - \delta) - \frac{\ell + 1}{x} \le
  \frac{\sum_{k=1}^{\lfloor x \rfloor} \gamma_k}{x \gamma(x)} \le 1 + \delta.$$ -/
theorem karamata_sum_Icc_floor_bounds_of_ratio_mem_Icc {γ : ℕ → ℝ}
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ i ≤ γ j)
    (hpos : ∀ k ≥ 1, 0 < γ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hratio : ∀ n > n₀, ∀ j ∈ Finset.Icc 1 ℓ,
      (1 - δ) * γ n ≤ γ ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ∧
        γ ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ≤ (1 + δ) * γ n)
    (x : ℝ) (hx : (max n₀ ℓ : ℝ) < x) :
    ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (1 - δ) - ((ℓ : ℝ) + 1) / x ≤
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / (x * seqCeil γ x) ∧
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / (x * seqCeil γ x) ≤ 1 + δ := by
  let n : ℕ := ⌈x⌉₊
  have hx' : ((max n₀ ℓ : ℕ) : ℝ) < x := by simpa only [Nat.cast_max] using hx
  have hx_pos : 0 < x :=
    (show (0 : ℝ) < (max n₀ ℓ : ℕ) by exact_mod_cast hn₀.trans (le_max_left n₀ ℓ)).trans hx'
  have hn_gt : max n₀ ℓ < n := Nat.lt_ceil.mpr hx'
  have hγn_pos : 0 < γ n := hpos n (hn₀.trans ((le_max_left n₀ ℓ).trans hn_gt.le))
  have hx_le_n : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn_pos : (0 : ℝ) < n := hx_pos.trans_le hx_le_n
  have hbounds := karamata_sum_Icc_bounds_of_ratio_mem_Icc hmono hpos hℓ hδ0 hδ1 hn₀ hratio hn_gt
  have hfloor_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k :=
    Finset.sum_nonneg fun k hk ↦ (hpos k (Finset.mem_Icc.mp hk).1).le
  refine ⟨?_, ?_⟩
  · have hn_le_succ : n ≤ ⌊x⌋₊ + 1 :=
      Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
    have hfloor_le_n : ⌊x⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le hx_pos.le).trans hx_le_n
    have hsum_step : ∑ k ∈ Finset.Icc 1 n, γ k ≤ (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) + γ n := by
      rcases eq_or_lt_of_le hfloor_le_n with h_eq | h_lt
      · rw [h_eq]; linarith
      · have hn_eq : n = ⌊x⌋₊ + 1 := by omega
        rw [hn_eq, Finset.sum_Icc_succ_top (Nat.le_add_left 1 ⌊x⌋₊)]
    have hdiv_mono : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / ((n : ℝ) * γ n) ≤
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / (x * seqCeil γ x) := by
      rw [seqCeil_apply]
      exact div_le_div_of_nonneg_left hfloor_nonneg (mul_pos hx_pos hγn_pos)
        (mul_le_mul_of_nonneg_right hx_le_n hγn_pos.le)
    have hsub_div : (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n) - 1 / (n : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / ((n : ℝ) * γ n) := by
      have h1 : 1 / (n : ℝ) = γ n / ((n : ℝ) * γ n) := by field_simp [hγn_pos.ne']
      rw [h1, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hn_pos hγn_pos).le
    have hrem_le : ((ℓ : ℝ) + 1) / (n : ℝ) ≤ ((ℓ : ℝ) + 1) / x :=
      div_le_div_of_nonneg_left (by positivity) hx_pos hx_le_n
    have hrem_split : (ℓ : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((ℓ : ℝ) + 1) / (n : ℝ) := by rw [add_div]
    linarith [hbounds.1]
  · have hsum_le : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k ≤ (⌊x⌋₊ : ℝ) * γ n := by
      simpa [Nat.card_Icc, nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Icc 1 ⌊x⌋₊) _ _
        fun k hk ↦ hmono (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans
          (by exact_mod_cast (Nat.floor_le hx_pos.le).trans hx_le_n))
    have h_le_one : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / (x * seqCeil γ x) ≤ 1 := by
      rw [seqCeil_apply]
      exact (div_le_one (mul_pos hx_pos hγn_pos)).mpr
        (hsum_le.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hx_pos.le) hγn_pos.le))
    linarith [hδ0]

/-- Iterated dyadic step inequality: if `seqCeil γ (2 * x) ≤ (1 + δ) * seqCeil γ x` for all
$x > x_1$ ($x_1 > 0$, $1 + \delta > 0$), then for every $y > x_1$ and $m \in \mathbb{N}$,
$$(2^m y)^{-\alpha} \gamma(2^m y) \le \left(\frac{1 + \delta}{2^\alpha}\right)^m y^{-\alpha}
\gamma(y).$$ -/
theorem rpow_neg_mul_seqCeil_two_pow_mul_le {γ : ℕ → ℝ} (α : ℝ) {δ x₁ : ℝ} (h1δ : 0 < 1 + δ)
    (hx₁ : 0 < x₁) (h2 : ∀ x > x₁, seqCeil γ (2 * x) ≤ (1 + δ) * seqCeil γ x)
    {y : ℝ} (hy : x₁ < y) (m : ℕ) :
    ((2 : ℝ) ^ m * y) ^ (-α) * seqCeil γ ((2 : ℝ) ^ m * y) ≤
      ((1 + δ) / (2 : ℝ) ^ α) ^ m * (y ^ (-α) * seqCeil γ y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let z : ℝ := (2 : ℝ) ^ m * y
    have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have hz_gt : x₁ < z := hy.trans_le (by dsimp only [z]; nlinarith [hx₁.trans hy])
    have hz_pos : 0 < z := hx₁.trans hz_gt
    have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
    have hr_pos : 0 < (1 + δ) / (2 : ℝ) ^ α := div_pos h1δ h2α_pos
    rw [show (2 : ℝ) ^ (m + 1) * y = 2 * z by dsimp only [z]; ring]
    have hstep := mul_le_mul_of_nonneg_left (h2 z hz_gt)
      (Real.rpow_nonneg (mul_pos two_pos hz_pos).le (-α))
    have h_alg : (2 * z) ^ (-α) * ((1 + δ) * seqCeil γ z) =
        ((1 + δ) / (2 : ℝ) ^ α) * (z ^ (-α) * seqCeil γ z) := by
      rw [Real.mul_rpow two_pos.le hz_pos.le, Real.rpow_neg two_pos.le]; field_simp [h2α_pos.ne']
    rw [h_alg] at hstep
    calc (2 * z) ^ (-α) * seqCeil γ (2 * z)
        ≤ ((1 + δ) / (2 : ℝ) ^ α) * (z ^ (-α) * seqCeil γ z) := hstep
      _ ≤ ((1 + δ) / (2 : ℝ) ^ α) *
            (((1 + δ) / (2 : ℝ) ^ α) ^ m * (y ^ (-α) * seqCeil γ y)) :=
          mul_le_mul_of_nonneg_left ih hr_pos.le
      _ = ((1 + δ) / (2 : ℝ) ^ α) ^ (m + 1) * (y ^ (-α) * seqCeil γ y) := by
        rw [pow_succ', mul_assoc]

private lemma exists_two_pow_lt_and_le {u : ℝ} (hu : 1 < u) :
    ∃ m : ℕ, (2 : ℝ) ^ m < u ∧ u ≤ (2 : ℝ) ^ (m + 1) := by
  classical
  have hex : ∃ n : ℕ, u ≤ (2 : ℝ) ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop u).exists
  let n : ℕ := Nat.find hex
  have hn_spec : u ≤ (2 : ℝ) ^ n := Nat.find_spec hex
  have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hn_spec; linarith
  refine ⟨n - 1, ?_, by simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn_ne)] using hn_spec⟩
  by_contra hle; push Not at hle
  exact Nat.find_min hex (Nat.sub_lt (Nat.one_le_iff_ne_zero.mpr hn_ne) zero_lt_one) hle

/-- Uniform-threshold dyadic polynomial decay bound: given $\alpha > 0$, $\delta > 0$ with
$1 + \delta < 2^\alpha$, $x_1 \ge 1$, $M > 0$, and $\eta > 0$, there exists a threshold
$x_2 \ge x_1$ depending only on $(\alpha, \delta, x_1, M, \eta)$ — independent of the sequence
$\gamma$ — such that for every sequence $\gamma : \mathbb{N} \to \mathbb{R}$ satisfying
$\gamma(2 x) \le (1 + \delta) \gamma(x)$ for all $x > x_1$ and
$y^{-\alpha} \gamma(y) \le M$ for all $y \in (x_1, 2 x_1]$, one has
$x^{-\alpha} \gamma(x) \le \eta$ for all $x > x_2$. -/
theorem dyadic_rpow_neg_mul_seqCeil_le {α δ x₁ M η : ℝ} (hα : 0 < α) (hδ0 : 0 < δ)
    (hδ : 1 + δ < (2 : ℝ) ^ α) (hx₁ : 1 ≤ x₁) (hM : 0 < M) (hη : 0 < η) :
    ∃ x₂ ≥ x₁, ∀ (γ : ℕ → ℝ),
      (∀ x > x₁, seqCeil γ (2 * x) ≤ (1 + δ) * seqCeil γ x) →
      (∀ y ∈ Ioc x₁ (2 * x₁), y ^ (-α) * seqCeil γ y ≤ M) →
      ∀ x > x₂, x ^ (-α) * seqCeil γ x ≤ η := by
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans_le hx₁
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h2α_pos : 0 < (2 : ℝ) ^ α := zero_lt_one.trans (Real.one_lt_rpow one_lt_two hα)
  let r : ℝ := (1 + δ) / (2 : ℝ) ^ α
  have hr_pos : 0 < r := div_pos h1δ_pos h2α_pos
  have hr_lt : r < 1 := (div_lt_one h2α_pos).mpr hδ
  have hlim : Tendsto (fun m : ℕ ↦ r ^ m * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const M
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  refine ⟨(2 : ℝ) ^ m₀ * x₁, by have : (1 : ℝ) ≤ (2 : ℝ) ^ m₀ := one_le_pow₀ one_le_two; nlinarith,
    fun γ h2 hIoc x hx ↦ ?_⟩
  have hdiv_gt : (2 : ℝ) ^ m₀ < x / x₁ := (lt_div_iff₀ hx₁_pos).mpr hx
  obtain ⟨m, hm_lt, hm_le⟩ := exists_two_pow_lt_and_le
    ((one_le_pow₀ one_le_two (a := (2 : ℝ)) (n := m₀)).trans_lt hdiv_gt)
  have hm₀_le : m₀ ≤ m := by
    have := (pow_lt_pow_iff_right₀ one_lt_two).mp (hdiv_gt.trans_le hm_le); omega
  let y : ℝ := x / (2 : ℝ) ^ m
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have hy_mem : y ∈ Ioc x₁ (2 * x₁) :=
    ⟨by rw [lt_div_iff₀ h2m_pos]; linarith [(lt_div_iff₀ hx₁_pos).mp hm_lt],
    by rw [div_le_iff₀ h2m_pos]; have := (div_le_iff₀ hx₁_pos).mp hm_le
       linarith [show (2 : ℝ) ^ (m + 1) * x₁ = 2 * x₁ * (2 : ℝ) ^ m by ring]⟩
  have hstep := rpow_neg_mul_seqCeil_two_pow_mul_le α h1δ_pos hx₁_pos h2 hy_mem.1 m
  rw [mul_div_cancel₀ x h2m_pos.ne'] at hstep
  exact hstep.trans ((mul_le_mul_of_nonneg_left (hIoc y hy_mem) (pow_nonneg hr_pos.le m)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_pos.le hr_lt.le hm₀_le) hM.le).trans
      (hm₀ m₀ le_rfl).le))

/-- On $(x_1, 2 x_1]$ ($x_1 \ge 1$, $\alpha > 0$), if $\gamma$ is monotone nondecreasing and
positive on $\{k \ge 1\}$, then $y^{-\alpha} \gamma(y) \le x_1^{-\alpha} \gamma(2 x_1)$. -/
theorem rpow_neg_mul_seqCeil_le_on_Ioc_of_monotone {γ : ℕ → ℝ}
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ i ≤ γ j) (hpos : ∀ k ≥ 1, 0 < γ k)
    {α x₁ y : ℝ} (hα : 0 < α) (hx₁ : 1 ≤ x₁) (hy : y ∈ Ioc x₁ (2 * x₁)) :
    y ^ (-α) * seqCeil γ y ≤ x₁ ^ (-α) * seqCeil γ (2 * x₁) := by
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans_le hx₁
  have hy_pos : 0 < y := hx₁_pos.trans hy.1
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hx₁_pos hy.1.le (neg_nonpos.mpr hα.le))
    (monotoneOn_seqCeil_Ioi hmono hy_pos (mul_pos two_pos hx₁_pos) hy.2) ?_
    (Real.rpow_nonneg hx₁_pos.le (-α))
  rw [seqCeil_apply]; exact (hpos ⌈y⌉₊ (Nat.ceil_pos.mpr hy_pos)).le

/-! ### 3. Polynomial Decay and Discrete Karamata Summation Limits -/

/-- Polynomial decay for slowly varying sequences: if $\gamma \in \mathrm{SV}_0$ and $\alpha > 0$,
then $\lim_{x \to +\infty} x^{-\alpha} \gamma(x) = 0$. -/
theorem tendsto_rpow_neg_mul_seqCeil_zero {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ (-α) * seqCeil γ x) atTop (𝓝 0) :=
  ((isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil γ).mp hγ).tendsto_rpow_neg_mul_nhds_zero
    (measurable_seqCeil γ) hα

/-- Discrete polynomial decay for slowly varying sequences: if $\gamma \in \mathrm{SV}_0$ and
$\alpha > 0$, then $\lim_{n \to \infty} n^{-\alpha} \gamma_n = 0$. -/
theorem tendsto_rpow_neg_mul_nat_zero {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α) * γ n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, seqCeil_natCast] using
    (tendsto_rpow_neg_mul_seqCeil_zero hγ hα).comp tendsto_natCast_atTop_atTop

/-- Discrete Karamata summation limit for any slowly varying sequence $\gamma \in \mathrm{SV}_0$:
$$\lim_{n \to \infty} \frac{\sum_{k=1}^n \gamma_k}{n \gamma_n} = 1.$$ -/
theorem tendsto_sum_Icc_div_mul_seqCeil_one {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n)) atTop (𝓝 1) := by
  have heq := hγ.isEquivalent_sum_Icc (by norm_num)
  simp only [zero_add, div_one] at heq
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) * γ n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0, hγ.eventually_pos] with n hn hγn
    exact mul_ne_zero (by exact_mod_cast hn : (0 : ℝ) < n).ne' hγn.ne'
  exact (isEquivalent_iff_tendsto_one hne).mp heq

/-- Elementary monotone discrete Karamata summation limit via finite-grid Riemann bounds: if
$\gamma \in \mathrm{SV}_0$, $\gamma(x) > 0$ for all $x > 0$, and $\gamma$ is monotone nondecreasing,
then $\lim_{n \to \infty} (\sum_{k=1}^n \gamma_k) / (n \gamma_n) = 1$. -/
theorem tendsto_sum_Icc_div_mul_seqCeil_one_of_monotone {γ : ℕ → ℝ}
    (hγ : IsSlowlyVaryingSeq γ) (hpos : ∀ x > 0, 0 < seqCeil γ x) (hmono : Monotone γ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, γ k) / ((n : ℝ) * γ n)) atTop (𝓝 1) := by
  have hL := (isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil γ).mp hγ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ℓ : ℕ := max 2 (⌈4 / ε⌉₊ + 1)
  have hℓ1 : 1 ≤ ℓ := (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hℓ_gt : 4 / ε < (ℓ : ℝ) :=
    (by linarith [Nat.le_ceil (4 / ε)] : 4 / ε < (⌈4 / ε⌉₊ : ℝ) + 1).trans_le
      (by exact_mod_cast le_max_right 2 (⌈4 / ε⌉₊ + 1))
  have h_all_j : ∀ j : Finset.Icc 1 ℓ, ∀ᶠ n : ℕ in atTop,
      (1 - δ) * γ n ≤ γ ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ∧
        γ ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ≤ (1 + δ) * γ n := fun ⟨j, hj⟩ ↦ by
    have hc_pos : 0 < (j : ℝ) / (ℓ : ℝ) :=
      div_pos (by exact_mod_cast (Finset.mem_Icc.mp hj).1) hℓ_pos
    have hlim := (hL.tendsto_div_mul_right hc_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (Icc_mem_nhds (a := 1 - δ) (b := 1 + δ) (by linarith) (by linarith))]
      with n hn hmem
    have hγn_pos : 0 < γ n := forall_pos_seqCeil_pos_iff.mp hpos n hn
    simp only [Function.comp_apply, seqCeil_apply, Nat.ceil_natCast, mul_div_assoc'] at hmem
    exact ⟨(le_div_iff₀ hγn_pos).mp hmem.1, (div_le_iff₀ hγn_pos).mp hmem.2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_all.mpr h_all_j)
  let n₀ : ℕ := max 1 N₀
  have hn₀1 : 1 ≤ n₀ := le_max_left 1 N₀
  refine ⟨max (max n₀ ℓ) ⌈4 * (ℓ : ℝ) / ε⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_max : max n₀ ℓ < n :=
    (le_max_left (max n₀ ℓ) _).trans_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  have hbounds := karamata_sum_Icc_bounds_of_ratio_mem_Icc
    (fun i j _ hij ↦ hmono hij) (forall_pos_seqCeil_pos_iff.mp hpos) hℓ1 hδ0 hδ1 hn₀1
    (fun m hm j hj ↦ hN₀ m ((le_max_right 1 N₀).trans hm.le) ⟨j, hj⟩) hn_max
  have hn_gt_rem : 4 * (ℓ : ℝ) / ε < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by
      exact_mod_cast
        (le_max_right (max n₀ ℓ) _).trans_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hn))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn₀1.trans ((le_max_left n₀ ℓ).trans hn_max.le)
  have h_rem_lt : (ℓ : ℝ) / (n : ℝ) < ε / 4 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_lt_iff₀ hε).mp hn_gt_rem]
  have h_inv_ℓ : 1 / (ℓ : ℝ) < ε / 4 := by
    rw [div_lt_div_iff₀ hℓ_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_lt_iff₀ hε).mp hℓ_gt]
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have h_lo_rewrite : ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (1 - δ) = 1 - δ - (1 - δ) / (ℓ : ℝ) := by
    field_simp [hℓ_pos.ne']
  have h_1d_div : (1 - δ) / (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

/-- Real-parameter discrete Karamata summation limit: for any $\gamma \in \mathrm{SV}_0$,
$$\lim_{x \to +\infty} \frac{\sum_{k=1}^{\lfloor x \rfloor} \gamma_k}{x \gamma(x)} = 1.$$ -/
theorem tendsto_sum_Icc_floor_div_mul_seqCeil_one {γ : ℕ → ℝ} (hγ : IsSlowlyVaryingSeq γ) :
    Tendsto (fun x : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, γ k) / (x * seqCeil γ x)) atTop (𝓝 1) := by
  have hL := (isSlowlyVaryingSeq_iff_isSlowlyVarying_seqCeil γ).mp hγ
  have h_sum_lim := (tendsto_sum_Icc_div_mul_seqCeil_one hγ).comp (tendsto_nat_floor_atTop (α := ℝ))
  have h_floor_div : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
    have hlo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [one_sub_div hx.ne', div_le_div_iff_of_pos_right hx]; linarith [Nat.lt_floor_add_one x]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (div_le_one hx).mpr (Nat.floor_le hx.le)
  have hprod := (h_sum_lim.mul h_floor_div).mul (tendsto_floor_div_seqCeil_one hL)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually_pos,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually hγ.eventually_pos] with x hx hγx hγfloor
  have hx_pos : 0 < x := by linarith
  have hfloor_pos : (0 : ℝ) < ⌊x⌋₊ := by
    exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 1 ≤ ⌊x⌋₊)
  dsimp only [Function.comp_apply]
  field_simp [hx_pos.ne', hfloor_pos.ne', hγx.ne', hγfloor.ne']

/-! ### 4. Logarithmic Power Crossing Inequalities -/

private lemma mul_log_rpow_sub_mul_log {c₁ c₂ a x : ℝ} (ha : 0 < a) (hx : 1 < x) :
    c₁ * x * (Real.log x) ^ (1 / (1 + a)) - c₂ * x * Real.log x =
      x * (Real.log x) ^ (1 / (1 + a)) * (c₁ - c₂ * (Real.log x) ^ (a / (1 + a))) := by
  have h1a : 1 + a ≠ 0 := by linarith
  have hlog : (Real.log x) ^ (a / (1 + a)) * (Real.log x) ^ (1 / (1 + a)) = Real.log x := by
    rw [← Real.rpow_add (Real.log_pos hx),
      show a / (1 + a) + 1 / (1 + a) = 1 by field_simp [h1a]; ring, Real.rpow_one]
  calc c₁ * x * (Real.log x) ^ (1 / (1 + a)) - c₂ * x * Real.log x
      = c₁ * x * (Real.log x) ^ (1 / (1 + a)) -
          c₂ * x * ((Real.log x) ^ (a / (1 + a)) * (Real.log x) ^ (1 / (1 + a))) := by rw [hlog]
    _ = x * (Real.log x) ^ (1 / (1 + a)) * (c₁ - c₂ * (Real.log x) ^ (a / (1 + a))) := by ring

/-- Crossing-threshold upper bound: for $0 < c_2 < c_1$, $a > 0$, and
$x > \exp((c_1 / c_2)^{(1+a)/a})$, one has
$c_1 x (\log x)^{1/(1+a)} \le c_2 x \log x$. -/
theorem mul_log_rpow_le_mul_log_of_exp_lt (c₁ c₂ a x : ℝ) (hc₂ : 0 < c₂) (hc₁ : c₂ < c₁)
    (ha : 0 < a) (hx : Real.exp ((c₁ / c₂) ^ ((1 + a) / a)) < x) :
    c₁ * x * (Real.log x) ^ (1 / (1 + a)) ≤ c₂ * x * Real.log x := by
  have hratio_pos : 0 < c₁ / c₂ := div_pos (hc₂.trans hc₁) hc₂
  have h1a_pos : 0 < 1 + a := by linarith
  have hexp_arg_pos : 0 < (c₁ / c₂) ^ ((1 + a) / a) := Real.rpow_pos_of_pos hratio_pos _
  have hx_gt1 : 1 < x := (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr hexp_arg_pos)).trans hx
  have hlog_gt : (c₁ / c₂) ^ ((1 + a) / a) < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hrpow_le : c₁ / c₂ ≤ (Real.log x) ^ (a / (1 + a)) := by
    have h1 := Real.rpow_le_rpow hexp_arg_pos.le hlog_gt.le (div_pos ha h1a_pos).le
    have hcan : ((1 + a) / a) * (a / (1 + a)) = 1 := by field_simp [ha.ne', h1a_pos.ne']
    rwa [← Real.rpow_mul hratio_pos.le, hcan, Real.rpow_one] at h1
  have hc₁_le : c₁ ≤ c₂ * (Real.log x) ^ (a / (1 + a)) := by
    have := (div_le_iff₀ hc₂).mp hrpow_le; linarith
  have hdiff : c₁ * x * (Real.log x) ^ (1 / (1 + a)) - c₂ * x * Real.log x ≤ 0 := by
    rw [mul_log_rpow_sub_mul_log ha hx_gt1]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (zero_lt_one.trans hx_gt1).le
        (Real.rpow_nonneg (Real.log_pos hx_gt1).le (1 / (1 + a))))
      (sub_nonpos.mpr hc₁_le)
  linarith

/-- Initial-regime crossing inequality: for $0 < c_2 < c_1$, $a > 0$, and
$1 \le x \le \exp((c_1 / c_2)^{(1+a)/a})$, one has
$c_2 x \log x \le c_1 x (\log x)^{1/(1+a)}$. -/
theorem mul_log_le_mul_log_rpow_of_lt_exp (c₁ c₂ a x : ℝ) (hc₂ : 0 < c₂) (hc₁ : c₂ < c₁)
    (ha : 0 < a) (hx1 : 1 ≤ x) (hx : x ≤ Real.exp ((c₁ / c₂) ^ ((1 + a) / a))) :
    c₂ * x * Real.log x ≤ c₁ * x * (Real.log x) ^ (1 / (1 + a)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
  · rw [Real.log_one, mul_zero, Real.zero_rpow (div_ne_zero one_ne_zero (by linarith)), mul_zero]
  · have hratio_pos : 0 < c₁ / c₂ := div_pos (hc₂.trans hc₁) hc₂
    have h1a_pos : 0 < 1 + a := by linarith
    have hlog_le : Real.log x ≤ (c₁ / c₂) ^ ((1 + a) / a) := by
      simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans hx_gt1) hx
    have hrpow_le : (Real.log x) ^ (a / (1 + a)) ≤ c₁ / c₂ := by
      have h1 := Real.rpow_le_rpow (Real.log_pos hx_gt1).le hlog_le (div_pos ha h1a_pos).le
      have hcan : ((1 + a) / a) * (a / (1 + a)) = 1 := by field_simp [ha.ne', h1a_pos.ne']
      rwa [← Real.rpow_mul hratio_pos.le, hcan, Real.rpow_one] at h1
    have hc₂_le : c₂ * (Real.log x) ^ (a / (1 + a)) ≤ c₁ := by
      have := (le_div_iff₀ hc₂).mp hrpow_le; linarith
    have hdiff : 0 ≤ c₁ * x * (Real.log x) ^ (1 / (1 + a)) - c₂ * x * Real.log x := by
      rw [mul_log_rpow_sub_mul_log ha hx_gt1]
      exact mul_nonneg
        (mul_nonneg (zero_lt_one.trans hx_gt1).le
          (Real.rpow_nonneg (Real.log_pos hx_gt1).le (1 / (1 + a))))
        (sub_nonneg.mpr hc₂_le)
    linarith

/-- Natural-number crossing-threshold upper bound: for $0 < c_2 < c_1$, $a > 0$, and
$n > \exp((c_1 / c_2)^{(1+a)/a})$, one has
$c_1 n (\log n)^{1/(1+a)} \le c_2 n \log n$. -/
theorem mul_log_rpow_le_mul_log_nat_of_exp_lt (c₁ c₂ a : ℝ) (n : ℕ) (hc₂ : 0 < c₂)
    (hc₁ : c₂ < c₁) (ha : 0 < a) (hn : Real.exp ((c₁ / c₂) ^ ((1 + a) / a)) < (n : ℝ)) :
    c₁ * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / (1 + a)) ≤ c₂ * (n : ℝ) * Real.log (n : ℝ) :=
  mul_log_rpow_le_mul_log_of_exp_lt c₁ c₂ a (n : ℝ) hc₂ hc₁ ha hn

/-- Natural-number initial-regime crossing inequality: for $0 < c_2 < c_1$, $a > 0$, and
$1 \le n \le \exp((c_1 / c_2)^{(1+a)/a})$, one has
$c_2 n \log n \le c_1 n (\log n)^{1/(1+a)}$. -/
theorem mul_log_le_mul_log_rpow_nat_of_lt_exp (c₁ c₂ a : ℝ) (n : ℕ) (hc₂ : 0 < c₂)
    (hc₁ : c₂ < c₁) (ha : 0 < a) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.exp ((c₁ / c₂) ^ ((1 + a) / a))) :
    c₂ * (n : ℝ) * Real.log (n : ℝ) ≤ c₁ * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / (1 + a)) :=
  mul_log_le_mul_log_rpow_of_lt_exp c₁ c₂ a (n : ℝ) hc₂ hc₁ ha (by exact_mod_cast hn1) hn

end Papers.arxiv_2405_05793
