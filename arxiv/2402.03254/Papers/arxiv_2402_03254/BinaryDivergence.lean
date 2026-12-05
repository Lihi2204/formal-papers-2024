module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Binary Jensen–Shannon Divergence and Structural Properties

This module formalizes the binary Jensen–Shannon divergence function in bits (`hD`, using
`InformationTheory.binEntropy2`) and in nats (`hDNats`), the exact bridge to
`InformationTheory.jensenShannonDiv` on `ProbabilityTheory.bernoulliMeasure`, the four structural
properties (Pinsker quadratic lower bound, realizable-case linear lower bound, monotonicity above
the diagonal, and joint convexity), and the one-sided convex truncation `hDNatsPos`, proved in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_03254.hD`, `Papers.arxiv_2402_03254.hDNats`: binary Jensen–Shannon
  function $h_D(x, x')$ in bits (via `InformationTheory.binEntropy2`) and its natural-logarithm
  counterpart $h_{D,\mathrm{nats}}(x, x')$, with unit-conversion bridges, symmetry, boundedness on
  $[0, 1]^2$, continuity, and the exact bridge
  `half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure` to `InformationTheory.jensenShannonDiv` on
  `ProbabilityTheory.bernoulliMeasure`.
- `Papers.arxiv_2402_03254.sq_sub_le_hDNats`, `Papers.arxiv_2402_03254.sq_sub_le_hD`,
  `Papers.arxiv_2402_03254.le_hD_zero_right`,
  `Papers.arxiv_2402_03254.log_two_mul_le_hDNats_zero_right`,
  `Papers.arxiv_2402_03254.monotoneOn_hD_left`,
  `Papers.arxiv_2402_03254.monotoneOn_hDNats_left`,
  `Papers.arxiv_2402_03254.convexOn_hD`, `Papers.arxiv_2402_03254.convexOn_hDNats`: all four
  structural properties of $h_D$ and $h_{D,\mathrm{nats}}$ on $[0, 1]^2$, together with the
  one-sided convex truncation `Papers.arxiv_2402_03254.hDNatsPos` and `convexOn_hDNatsPos`.

## Source correspondence

In `main.tex` (`arXiv:2402.03254v1`):
- `\label{def:hD}` and `\label{sec:hD}` (`main.tex` lines 238–241, 588–619): `hD`, `hDNats`,
  `half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure`,
  `half_mul_hD_eq_jensenShannonDiv_bernoulliMeasure_div_log_two`.
- `\label{lem:hD}` and `\label{pr:hD}` (`main.tex` lines 243–244, 939–966): `sq_sub_le_hDNats`,
  `sq_sub_le_hD`, `le_hD_zero_right`, `log_two_mul_le_hDNats_zero_right`, `monotoneOn_hD_left`,
  `monotoneOn_hDNats_left`, `convexOn_hD`, `convexOn_hDNats`, `hDNatsPos`, `convexOn_hDNatsPos`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Finset

namespace Papers.arxiv_2402_03254

/-! ### Section 1: Binary Jensen–Shannon divergence and `bernoulliMeasure` -/

/-- Binary Jensen–Shannon divergence function in bits:
$h_D(x, x') = 2 h_b\bigl(\frac{x + x'}{2}\bigr) - h_b(x) - h_b(x')$,
using `InformationTheory.binEntropy2` for $h_b$. -/
def hD (x x' : ℝ) : ℝ :=
  2 * binEntropy2 ((x + x') / 2) - binEntropy2 x - binEntropy2 x'

/-- Definitional unfolding of `hD`. -/
lemma hD_def (x x' : ℝ) :
    hD x x' = 2 * binEntropy2 ((x + x') / 2) - binEntropy2 x - binEntropy2 x' := by rfl

/-- Natural-logarithm counterpart of the binary Jensen–Shannon function:
$h_{D,\mathrm{nats}}(x, x') = 2 h_{\mathrm{bin}}\bigl(\frac{x + x'}{2}\bigr)
- h_{\mathrm{bin}}(x) - h_{\mathrm{bin}}(x')$. -/
def hDNats (x x' : ℝ) : ℝ :=
  2 * Real.binEntropy ((x + x') / 2) - Real.binEntropy x - Real.binEntropy x'

/-- Definitional unfolding of `hDNats`. -/
lemma hDNats_def (x x' : ℝ) :
    hDNats x x' =
      2 * Real.binEntropy ((x + x') / 2) - Real.binEntropy x - Real.binEntropy x' := by rfl

/-- Unit conversion $h_{D,\mathrm{nats}}(x, x') = (\log 2)\,h_D(x, x')$. -/
theorem hDNats_eq_log_two_mul_hD (x x' : ℝ) :
    hDNats x x' = Real.log 2 * hD x x' := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [hDNats, hD, binEntropy2_def]
  field_simp [hlog2]

/-- Unit conversion $h_D(x, x') = h_{D,\mathrm{nats}}(x, x') / \log 2$. -/
theorem hD_eq_hDNats_div_log_two (x x' : ℝ) :
    hD x x' = hDNats x x' / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hDNats_eq_log_two_mul_hD, mul_div_cancel_left₀ _ hlog2]

/-- Vanishing of `hD` on the diagonal. -/
@[simp, grind =]
theorem hD_self (x : ℝ) : hD x x = 0 := by
  rw [hD, add_self_div_two]
  ring

/-- Vanishing of `hDNats` on the diagonal. -/
@[simp, grind =]
theorem hDNats_self (x : ℝ) : hDNats x x = 0 := by
  rw [hDNats, add_self_div_two]
  ring

/-- Symmetry of `hD` in its two arguments. -/
theorem hD_comm (x x' : ℝ) : hD x x' = hD x' x := by
  rw [hD, hD, add_comm x x']
  ring

/-- Symmetry of `hDNats` in its two arguments. -/
theorem hDNats_comm (x x' : ℝ) : hDNats x x' = hDNats x' x := by
  rw [hDNats, hDNats, add_comm x x']
  ring

/-- Complement symmetry $h_{D,\mathrm{nats}}(1 - x, 1 - x') = h_{D,\mathrm{nats}}(x, x')$. -/
theorem hDNats_one_sub (x x' : ℝ) : hDNats (1 - x) (1 - x') = hDNats x x' := by
  have hmid : (1 - x + (1 - x')) / 2 = 1 - (x + x') / 2 := by ring
  rw [hDNats, hmid, Real.binEntropy_one_sub, Real.binEntropy_one_sub, Real.binEntropy_one_sub,
    hDNats]

/-- Complement symmetry $h_D(1 - x, 1 - x') = h_D(x, x')$. -/
theorem hD_one_sub (x x' : ℝ) : hD (1 - x) (1 - x') = hD x x' := by
  rw [hD_eq_hDNats_div_log_two, hD_eq_hDNats_div_log_two, hDNats_one_sub]

/-- Corner value $h_D(1, 0) = 2$. -/
@[simp, grind =]
theorem hD_one_zero : hD 1 0 = 2 := by
  rw [hD, add_zero, one_div, binEntropy2_two_inv, binEntropy2_one, binEntropy2_zero]
  ring

/-- Corner value $h_D(0, 1) = 2$. -/
@[simp, grind =]
theorem hD_zero_one : hD 0 1 = 2 := by
  rw [hD_comm, hD_one_zero]

/-- Corner value $h_{D,\mathrm{nats}}(1, 0) = 2 \log 2$. -/
@[simp, grind =]
theorem hDNats_one_zero : hDNats 1 0 = 2 * Real.log 2 := by
  rw [hDNats_eq_log_two_mul_hD, hD_one_zero, mul_comm]

/-- Corner value $h_{D,\mathrm{nats}}(0, 1) = 2 \log 2$. -/
@[simp, grind =]
theorem hDNats_zero_one : hDNats 0 1 = 2 * Real.log 2 := by
  rw [hDNats_comm, hDNats_one_zero]

/-- Continuity of `hDNats` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_hDNats : Continuous (fun p : ℝ × ℝ ↦ hDNats p.1 p.2) := by
  have : (fun p : ℝ × ℝ ↦ hDNats p.1 p.2) =
      fun p : ℝ × ℝ ↦
        2 * Real.binEntropy ((p.1 + p.2) / 2) - Real.binEntropy p.1 - Real.binEntropy p.2 := rfl
  rw [this]
  fun_prop

/-- Continuity of `hD` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_hD : Continuous (fun p : ℝ × ℝ ↦ hD p.1 p.2) := by
  have : (fun p : ℝ × ℝ ↦ hD p.1 p.2) =
      fun p : ℝ × ℝ ↦ (hDNats p.1 p.2) / Real.log 2 :=
    funext fun p ↦ hD_eq_hDNats_div_log_two p.1 p.2
  rw [this]
  exact continuous_hDNats.div_const _

/-- Continuity of `hDNats` on $[0, 1] \times [0, 1]$. -/
theorem continuousOn_hDNats :
    ContinuousOn (fun p : ℝ × ℝ ↦ hDNats p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  continuous_hDNats.continuousOn

/-- Continuity of `hD` on $[0, 1] \times [0, 1]$. -/
theorem continuousOn_hD :
    ContinuousOn (fun p : ℝ × ℝ ↦ hD p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  continuous_hD.continuousOn

private lemma shannonEntropyReal_bernoulliMeasure (p : unitInterval) :
    shannonEntropyReal (bernoulliMeasure true false p) = Real.binEntropy (p : ℝ) := by
  rw [shannonEntropyReal_def, Fintype.sum_bool,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide),
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma smul_bernoulliMeasure_add {a b : ℝ≥0} (hab : a + b = 1) (p q : unitInterval) :
    a • bernoulliMeasure true false p + b • bernoulliMeasure true false q =
      bernoulliMeasure true false
        ⟨(a : ℝ) * (p : ℝ) + (b : ℝ) * (q : ℝ), by
          have hab_r : (a : ℝ) + (b : ℝ) = 1 := mod_cast hab
          have hp1 : (p : ℝ) ≤ 1 := p.2.2
          have hq1 : (q : ℝ) ≤ 1 := q.2.2
          have ha0 : (0 : ℝ) ≤ a := a.2
          have hb0 : (0 : ℝ) ≤ b := b.2
          exact ⟨add_nonneg (mul_nonneg ha0 p.2.1) (mul_nonneg hb0 q.2.1),
            by nlinarith⟩⟩ := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := mod_cast hab
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hb0 : (0 : ℝ) ≤ b := b.2
  set r : unitInterval :=
    ⟨(a : ℝ) * (p : ℝ) + (b : ℝ) * (q : ℝ),
      ⟨add_nonneg (mul_nonneg ha0 p.2.1) (mul_nonneg hb0 q.2.1),
        by nlinarith⟩⟩
  have h1 : a * unitInterval.toNNReal p + b * unitInterval.toNNReal q =
      unitInterval.toNNReal r := by
    ext
    simp [r]
  have h2 : a * unitInterval.toNNReal (unitInterval.symm p) +
      b * unitInterval.toNNReal (unitInterval.symm q) =
      unitInterval.toNNReal (unitInterval.symm r) := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      r]
    linarith
  rw [bernoulliMeasure_def, bernoulliMeasure_def, bernoulliMeasure_def, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  calc (a * unitInterval.toNNReal p) • Measure.dirac true +
        (a * unitInterval.toNNReal (unitInterval.symm p)) • Measure.dirac false +
        ((b * unitInterval.toNNReal q) • Measure.dirac true +
          (b * unitInterval.toNNReal (unitInterval.symm q)) • Measure.dirac false)
      = (a * unitInterval.toNNReal p + b * unitInterval.toNNReal q) • Measure.dirac true +
          (a * unitInterval.toNNReal (unitInterval.symm p) +
            b * unitInterval.toNNReal (unitInterval.symm q)) • Measure.dirac false := by
        rw [add_smul, add_smul]
        abel
    _ = _ := by rw [h1, h2]

/-- **Jensen–Shannon divergence representation of `hDNats`**: for $x, x' \in [0, 1]$,
$\frac{1}{2} h_{D,\mathrm{nats}}(x, x')$ equals the real-valued Jensen–Shannon divergence between
the binary Bernoulli measures with parameters $x$ and $x'$. -/
theorem half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure {x x' : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * hDNats x x' =
      (jensenShannonDiv (bernoulliMeasure true false ⟨x, hx⟩)
        (bernoulliMeasure true false ⟨x', hx'⟩)).toReal := by
  set μ := bernoulliMeasure true false ⟨x, hx⟩
  set ν := bernoulliMeasure true false ⟨x', hx'⟩
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hgap := pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv μ.toPMF ν.toPMF
  rw [μ.toPMF_toMeasure, ν.toPMF_toMeasure] at hgap
  have hmix_meas : (μ.toPMF.mix hhalf ν.toPMF).toMeasure =
      bernoulliMeasure true false
        ⟨(x + x') / 2, ⟨by linarith [hx.1, hx'.1], by linarith [hx.2, hx'.2]⟩⟩ := by
    rw [PMF.toMeasure_mix hhalf, μ.toPMF_toMeasure, ν.toPMF_toMeasure,
      smul_bernoulliMeasure_add hhalf]
    congr 1
    ext
    simp only [NNReal.coe_inv, NNReal.coe_ofNat]
    ring
  have hmix_ent : pmfShannonEntropyReal (μ.toPMF.mix hhalf ν.toPMF) =
      Real.binEntropy ((x + x') / 2) := by
    rw [← shannonEntropyReal_toMeasure, hmix_meas, shannonEntropyReal_bernoulliMeasure]
  have hμ_ent : pmfShannonEntropyReal μ.toPMF = Real.binEntropy x := by
    rw [← shannonEntropyReal_toMeasure, μ.toPMF_toMeasure, shannonEntropyReal_bernoulliMeasure]
  have hν_ent : pmfShannonEntropyReal ν.toPMF = Real.binEntropy x' := by
    rw [← shannonEntropyReal_toMeasure, ν.toPMF_toMeasure, shannonEntropyReal_bernoulliMeasure]
  rw [hmix_ent, hμ_ent, hν_ent] at hgap
  rw [← hgap, hDNats]
  ring

/-- **Jensen–Shannon divergence representation of `hD` in bits**: for $x, x' \in [0, 1]$,
$\frac{1}{2} h_D(x, x') = D_{\mathrm{JS}}(\mathrm{Ber}(x), \mathrm{Ber}(x')) / \log 2$. -/
theorem half_mul_hD_eq_jensenShannonDiv_bernoulliMeasure_div_log_two {x x' : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * hD x x' =
      (jensenShannonDiv (bernoulliMeasure true false ⟨x, hx⟩)
        (bernoulliMeasure true false ⟨x', hx'⟩)).toReal / Real.log 2 := by
  rw [hD_eq_hDNats_div_log_two, ← mul_div_assoc,
    half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hx hx']

/-- Nonnegativity of `hDNats` on $[0, 1]^2$. -/
theorem hDNats_nonneg {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    0 ≤ hDNats x x' := by
  have h := half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hx hx'
  linarith [ENNReal.toReal_nonneg (a := jensenShannonDiv
    (bernoulliMeasure true false ⟨x, hx⟩) (bernoulliMeasure true false ⟨x', hx'⟩))]

/-- Nonnegativity of `hD` on $[0, 1]^2$. -/
theorem hD_nonneg {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    0 ≤ hD x x' := by
  rw [hD_eq_hDNats_div_log_two]
  exact div_nonneg (hDNats_nonneg hx hx') (Real.log_pos one_lt_two).le

/-- Sharp upper bound $h_{D,\mathrm{nats}}(x, x') \le 2 \log 2$ on $[0, 1]^2$. -/
theorem hDNats_le_two_mul_log_two {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    hDNats x x' ≤ 2 * Real.log 2 := by
  have h := half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hx hx'
  have hle : (jensenShannonDiv (bernoulliMeasure true false ⟨x, hx⟩)
      (bernoulliMeasure true false ⟨x', hx'⟩)).toReal ≤ Real.log 2 := by
    have hjs := jensenShannonDiv_le_ofReal_log_two
      (μ := bernoulliMeasure true false ⟨x, hx⟩) (ν := bernoulliMeasure true false ⟨x', hx'⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hjs).trans_eq
      (ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le)
  linarith

/-- Sharp upper bound $h_D(x, x') \le 2$ on $[0, 1]^2$. -/
theorem hD_le_two {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    hD x x' ≤ 2 := by
  rw [hD_eq_hDNats_div_log_two, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith [hDNats_le_two_mul_log_two hx hx']

/-! ### Section 2: Structural properties of `hD` and `hDNats`, and one-sided truncation -/

private lemma two_mul_abs_sub_le_etvDist_bernoulliMeasure {x x' : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * |x - x'|) ≤
      etvDist (bernoulliMeasure true false ⟨x, hx⟩) (bernoulliMeasure true false ⟨x', hx'⟩) := by
  wlog hle : x' ≤ x generalizing x x'
  · rw [abs_sub_comm, etvDist_comm]
    exact this hx' hx (le_of_not_ge hle)
  set μ := bernoulliMeasure true false ⟨x, hx⟩
  set ν := bernoulliMeasure true false ⟨x', hx'⟩
  rw [abs_of_nonneg (sub_nonneg.2 hle), two_mul,
    ENNReal.ofReal_add (sub_nonneg.2 hle) (sub_nonneg.2 hle), etvDist_eq_iSup_sub_add_iSup_sub]
  have h1 : ENNReal.ofReal (x - x') ≤ μ {true} - ν {true} := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, ← ENNReal.ofReal_sub x hx'.1]
  have h2 : ENNReal.ofReal (x - x') ≤ ν {false} - μ {false} := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      unitInterval.coe_symm_eq, ← ENNReal.ofReal_sub _ (sub_nonneg.2 hx.2)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  exact add_le_add
    (h1.trans (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ μ A - ν A) {true}
      (measurableSet_singleton true)))
    (h2.trans (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ ν A - μ A) {false}
      (measurableSet_singleton false)))

/-- **Quadratic Pinsker lower bound for `hDNats`**: for all $x, x' \in [0, 1]$,
$(x - x')^2 \le h_{D,\mathrm{nats}}(x, x')$. -/
theorem sq_sub_le_hDNats {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    (x - x') ^ 2 ≤ hDNats x x' := by
  set μ := bernoulliMeasure true false ⟨x, hx⟩
  set ν := bernoulliMeasure true false ⟨x', hx'⟩
  have htv := two_mul_abs_sub_le_etvDist_bernoulliMeasure hx hx'
  have hpinsker : ENNReal.ofReal (4 * (x - x') ^ 2) ≤ 8 * jensenShannonDiv μ ν := by
    calc ENNReal.ofReal (4 * (x - x') ^ 2)
        = ENNReal.ofReal ((2 * |x - x'|) ^ 2) := by
          rw [mul_pow, sq_abs]
          ring_nf
      _ = ENNReal.ofReal (2 * |x - x'|) ^ 2 := by
          rw [sq, sq, ENNReal.ofReal_mul (by positivity)]
      _ ≤ etvDist μ ν ^ 2 := pow_le_pow_left' htv 2
      _ ≤ 8 * jensenShannonDiv μ ν := etvDist_sq_le_eight_mul_jensenShannonDiv
  have htop : (8 : ℝ≥0∞) * jensenShannonDiv μ ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top jensenShannonDiv_ne_top
  have htr := ENNReal.toReal_mono htop hpinsker
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    show ((8 : ℝ≥0∞).toReal) = 8 by norm_num,
    ← half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hx hx'] at htr
  linarith

/-- **Quadratic Pinsker lower bound for `hD`**: for all $x, x' \in [0, 1]$,
$(x - x')^2 \le h_D(x, x')$. -/
theorem sq_sub_le_hD {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    (x - x') ^ 2 ≤ hD x x' := by
  have hlog2_lt_one : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hnn : 0 ≤ hD x x' := hD_nonneg hx hx'
  calc (x - x') ^ 2
      ≤ hDNats x x' := sq_sub_le_hDNats hx hx'
    _ = Real.log 2 * hD x x' := hDNats_eq_log_two_mul_hD x x'
    _ ≤ 1 * hD x x' := mul_le_mul_of_nonneg_right hlog2_lt_one.le hnn
    _ = hD x x' := one_mul _

/-- **Realizable-case linear lower bound for `hDNats`**: for all $x \in [0, 1]$,
$(\log 2)\,x \le h_{D,\mathrm{nats}}(x, 0)$. -/
theorem log_two_mul_le_hDNats_zero_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log 2 * x ≤ hDNats x 0 := by
  let f : ℝ → ℝ := fun t ↦ hDNats t 0 - Real.log 2 * t
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    change ContinuousOn (fun t ↦ hDNats t 0 - Real.log 2 * t) (Icc 0 1)
    fun_prop
  have hf_diff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : t ≠ 1 := ht.2.ne
    have hmid0 : (t + 0) / 2 ≠ 0 := by linarith [ht.1]
    have hmid1 : (t + 0) / 2 ≠ 1 := by linarith [ht.2]
    have hd1 : DifferentiableAt ℝ (fun u ↦ Real.binEntropy ((u + 0) / 2)) t :=
      (Real.differentiableAt_binEntropy hmid0 hmid1).comp t (by fun_prop)
    have hd2 : DifferentiableAt ℝ Real.binEntropy t :=
      Real.differentiableAt_binEntropy ht0 ht1
    change DifferentiableWithinAt ℝ
      (fun u ↦ 2 * Real.binEntropy ((u + 0) / 2) - Real.binEntropy u -
        Real.binEntropy 0 - Real.log 2 * u) (Ioo 0 1) t
    exact (((hd1.const_mul 2).sub hd2 |>.sub (differentiableAt_const _)).sub
      (by fun_prop)).differentiableWithinAt
  have hf_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ deriv f t := by
    rw [interior_Icc]
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : t ≠ 1 := ht.2.ne
    have hmid0 : (t + 0) / 2 ≠ 0 := by linarith [ht.1]
    have hmid1 : (t + 0) / 2 ≠ 1 := by linarith [ht.2]
    have hd_mid : HasDerivAt (fun u ↦ (u + 0) / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).add_const (0 : ℝ) |>.div_const (2 : ℝ)
    have hd1 : HasDerivAt (fun u ↦ 2 * Real.binEntropy ((u + 0) / 2))
        (2 * ((Real.log (1 - (t + 0) / 2) - Real.log ((t + 0) / 2)) * (1 / 2))) t :=
      ((Real.hasDerivAt_binEntropy hmid0 hmid1).comp t hd_mid).const_mul 2
    have hd2 : HasDerivAt Real.binEntropy (Real.log (1 - t) - Real.log t) t :=
      Real.hasDerivAt_binEntropy ht0 ht1
    have hd_all : HasDerivAt f
        (2 * ((Real.log (1 - (t + 0) / 2) - Real.log ((t + 0) / 2)) * (1 / 2)) -
          (Real.log (1 - t) - Real.log t) - 0 - Real.log 2 * 1) t :=
      (((hd1.sub hd2).sub (hasDerivAt_const t (Real.binEntropy 0))).sub
        ((hasDerivAt_id t).const_mul (Real.log 2)))
    rw [hd_all.deriv]
    have hlog_half : Real.log ((t + 0) / 2) = Real.log t - Real.log 2 := by
      rw [add_zero, Real.log_div ht0 two_ne_zero]
    have hsimp : 2 * ((Real.log (1 - (t + 0) / 2) - Real.log ((t + 0) / 2)) * (1 / 2)) -
        (Real.log (1 - t) - Real.log t) - 0 - Real.log 2 * 1 =
        Real.log (1 - t / 2) - Real.log (1 - t) := by
      rw [hlog_half, add_zero]
      ring
    rw [hsimp, sub_nonneg]
    exact Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont hf_diff hf_deriv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hle := hmono h0 hx hx.1
  dsimp [f] at hle
  rw [hDNats_self, mul_zero, sub_zero] at hle
  linarith

/-- **Realizable-case linear lower bound for `hD`**: for all $x \in [0, 1]$,
$x \le h_D(x, 0)$. -/
theorem le_hD_zero_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ≤ hD x 0 := by
  rw [hD_eq_hDNats_div_log_two, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith [log_two_mul_le_hDNats_zero_right hx]

/-- **Monotonicity of `hDNats` above the diagonal**: for any $x' \in [0, 1]$,
$x \mapsto h_{D,\mathrm{nats}}(x, x')$ is monotone increasing on $[x', 1]$. -/
theorem monotoneOn_hDNats_left {x' : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun x ↦ hDNats x x') (Icc x' 1) := by
  let g : ℝ → ℝ := fun x ↦ hDNats x x'
  have hg_cont : ContinuousOn g (Icc x' 1) := by
    change ContinuousOn (fun x ↦ hDNats x x') (Icc x' 1)
    fun_prop
  have hg_diff : DifferentiableOn ℝ g (interior (Icc x' 1)) := by
    rw [interior_Icc]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx'.1, hx.1]
    have hx1 : x ≠ 1 := hx.2.ne
    have hmid0 : (x + x') / 2 ≠ 0 := by linarith [hx'.1, hx.1]
    have hmid1 : (x + x') / 2 ≠ 1 := by linarith [hx'.2, hx.2]
    have hd1 : DifferentiableAt ℝ (fun u ↦ Real.binEntropy ((u + x') / 2)) x :=
      (Real.differentiableAt_binEntropy hmid0 hmid1).comp x (by fun_prop)
    have hd2 : DifferentiableAt ℝ Real.binEntropy x :=
      Real.differentiableAt_binEntropy hx0 hx1
    exact (((hd1.const_mul 2).sub hd2).sub (differentiableAt_const _)).differentiableWithinAt
  have hg_deriv : ∀ x ∈ interior (Icc x' 1), 0 ≤ deriv g x := by
    rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := by linarith [hx'.1, hx.1]
    have hx1 : x < 1 := hx.2
    have hmid0 : 0 < (x + x') / 2 := by linarith [hx'.1, hx.1]
    have hmid1 : (x + x') / 2 < 1 := by linarith [hx'.2, hx.2]
    have hd_mid : HasDerivAt (fun u ↦ (u + x') / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).add_const x' |>.div_const (2 : ℝ)
    have hd1 : HasDerivAt (fun u ↦ 2 * Real.binEntropy ((u + x') / 2))
        (2 * ((Real.log (1 - (x + x') / 2) - Real.log ((x + x') / 2)) * (1 / 2))) x :=
      ((Real.hasDerivAt_binEntropy hmid0.ne' hmid1.ne).comp x hd_mid).const_mul 2
    have hd2 : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x :=
      Real.hasDerivAt_binEntropy hx0.ne' hx1.ne
    have hd_all : HasDerivAt g
        (2 * ((Real.log (1 - (x + x') / 2) - Real.log ((x + x') / 2)) * (1 / 2)) -
          (Real.log (1 - x) - Real.log x) - 0) x :=
      (hd1.sub hd2).sub (hasDerivAt_const x (Real.binEntropy x'))
    rw [hd_all.deriv]
    have h1 : Real.log (1 - x) ≤ Real.log (1 - (x + x') / 2) :=
      Real.log_le_log (by linarith) (by linarith [hx.1])
    have h2 : Real.log ((x + x') / 2) ≤ Real.log x :=
      Real.log_le_log hmid0 (by linarith [hx.1])
    linarith
  exact monotoneOn_of_deriv_nonneg (convex_Icc x' 1) hg_cont hg_diff hg_deriv

/-- **Monotonicity of `hD` above the diagonal**: for any $x' \in [0, 1]$,
$x \mapsto h_D(x, x')$ is monotone increasing on $[x', 1]$. -/
theorem monotoneOn_hD_left {x' : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun x ↦ hD x x') (Icc x' 1) := by
  intro u hu v hv huv
  change hD u x' ≤ hD v x'
  rw [hD_eq_hDNats_div_log_two, hD_eq_hDNats_div_log_two]
  exact div_le_div_of_nonneg_right (monotoneOn_hDNats_left hx' hu hv huv)
    (Real.log_pos one_lt_two).le

/-- **Joint convexity of `hDNats`** on $[0, 1] \times [0, 1]$. -/
theorem convexOn_hDNats :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (fun p ↦ hDNats p.1 p.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hw : a • u + b • v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ((convex_Icc 0 1).prod (convex_Icc 0 1)) hu hv ha hb hab
  set a' : ℝ≥0 := ⟨a, ha⟩
  set b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := by ext; exact hab
  set μ₁ := bernoulliMeasure true false ⟨u.1, hu.1⟩
  set μ₂ := bernoulliMeasure true false ⟨v.1, hv.1⟩
  set ν₁ := bernoulliMeasure true false ⟨u.2, hu.2⟩
  set ν₂ := bernoulliMeasure true false ⟨v.2, hv.2⟩
  have hjs := jensenShannonDiv_smul_add_smul_le_add (μ₁ := μ₁) (μ₂ := μ₂) (ν₁ := ν₁) (ν₂ := ν₂) hab'
  have hmix₁ : a' • μ₁ + b' • μ₂ = bernoulliMeasure true false ⟨(a • u + b • v).1, hw.1⟩ := by
    rw [smul_bernoulliMeasure_add hab']
    rfl
  have hmix₂ : a' • ν₁ + b' • ν₂ = bernoulliMeasure true false ⟨(a • u + b • v).2, hw.2⟩ := by
    rw [smul_bernoulliMeasure_add hab']
    rfl
  rw [hmix₁, hmix₂] at hjs
  have htop : (a' : ℝ≥0∞) * jensenShannonDiv μ₁ ν₁ + (b' : ℝ≥0∞) * jensenShannonDiv μ₂ ν₂ ≠ ∞ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top⟩
  have htr := ENNReal.toReal_mono htop hjs
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ← half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hw.1 hw.2,
    ← half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hu.1 hu.2,
    ← half_mul_hDNats_eq_jensenShannonDiv_bernoulliMeasure hv.1 hv.2] at htr
  change hDNats (a • u + b • v).1 (a • u + b • v).2 ≤
    a * hDNats u.1 u.2 + b * hDNats v.1 v.2
  change (1 / 2 : ℝ) * hDNats (a • u + b • v).1 (a • u + b • v).2 ≤
    a * ((1 / 2 : ℝ) * hDNats u.1 u.2) + b * ((1 / 2 : ℝ) * hDNats v.1 v.2) at htr
  linarith

/-- **Joint convexity of `hD`** on $[0, 1] \times [0, 1]$. -/
theorem convexOn_hD :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (fun p ↦ hD p.1 p.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h := convexOn_hDNats.2 hu hv ha hb hab
  change hD (a • u + b • v).1 (a • u + b • v).2 ≤ a * hD u.1 u.2 + b * hD v.1 v.2
  rw [hD_eq_hDNats_div_log_two, hD_eq_hDNats_div_log_two, hD_eq_hDNats_div_log_two,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

/-- One-sided convex truncation of `hDNats`: equals `hDNats x' x` when $x \le x'$ and `0`
otherwise. -/
def hDNatsPos (x' x : ℝ) : ℝ :=
  if x ≤ x' then hDNats x' x else 0

/-- Definitional unfolding of `hDNatsPos`. -/
lemma hDNatsPos_def (x' x : ℝ) :
    hDNatsPos x' x = if x ≤ x' then hDNats x' x else 0 := by rfl

/-- Above the diagonal ($x \le x'$), `hDNatsPos x' x = hDNats x' x`. -/
theorem hDNatsPos_eq_of_le {x' x : ℝ} (h : x ≤ x') :
    hDNatsPos x' x = hDNats x' x := by
  rw [hDNatsPos, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- Strictly below the diagonal ($x' < x$), `hDNatsPos x' x = 0`. -/
theorem hDNatsPos_eq_zero_of_lt {x' x : ℝ} (h : x' < x) :
    hDNatsPos x' x = 0 := by
  rw [hDNatsPos, ite_eq_right_iff]
  exact fun hle ↦ absurd h (not_lt.2 hle)

/-- Vanishing of `hDNatsPos` on the diagonal. -/
@[simp, grind =]
theorem hDNatsPos_self (x : ℝ) : hDNatsPos x x = 0 := by
  rw [hDNatsPos_eq_of_le le_rfl, hDNats_self]

/-- Nonnegativity of `hDNatsPos` on $[0, 1]^2$. -/
theorem hDNatsPos_nonneg {x' x : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ hDNatsPos x' x := by
  rw [hDNatsPos]
  split_ifs with h
  · exact hDNats_nonneg hx' hx
  · exact le_rfl

/-- Pointwise comparison `hDNatsPos x' x ≤ hDNats x' x` on $[0, 1]^2$. -/
theorem hDNatsPos_le_hDNats {x' x : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    hDNatsPos x' x ≤ hDNats x' x := by
  rw [hDNatsPos]
  split_ifs with h
  · exact le_rfl
  · exact hDNats_nonneg hx' hx

/-- Decomposition of the symmetric divergence into its two one-sided truncations:
$h_{D,\mathrm{nats}}(x', x) = \max\bigl(h_{D,\mathrm{nats}}^+(x', x),
h_{D,\mathrm{nats}}^+(x, x')\bigr)$ on $[0, 1]^2$. -/
theorem hDNats_eq_max_hDNatsPos {x' x : ℝ} (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    hDNats x' x = max (hDNatsPos x' x) (hDNatsPos x x') := by
  rcases le_or_gt x x' with hle | hlt
  · rw [hDNatsPos_eq_of_le hle]
    rcases hle.eq_or_lt with rfl | hstrict
    · simp
    · rw [hDNatsPos_eq_zero_of_lt hstrict, max_eq_left (hDNats_nonneg hx' hx)]
  · rw [hDNatsPos_eq_zero_of_lt hlt, hDNatsPos_eq_of_le hlt.le, hDNats_comm x x',
      max_eq_right (hDNats_nonneg hx' hx)]

/-- Sum identity $h_{D,\mathrm{nats}}^+(x', x) + h_{D,\mathrm{nats}}^+(x, x') =
h_{D,\mathrm{nats}}(x', x)$. -/
theorem hDNatsPos_add_symm (x' x : ℝ) :
    hDNatsPos x' x + hDNatsPos x x' = hDNats x' x := by
  rcases lt_trichotomy x x' with hlt | rfl | hgt
  · rw [hDNatsPos_eq_of_le hlt.le, hDNatsPos_eq_zero_of_lt hlt, add_zero]
  · simp
  · rw [hDNatsPos_eq_zero_of_lt hgt, hDNatsPos_eq_of_le hgt.le, zero_add, hDNats_comm]

private lemma hDNatsPos_convex_crossing {u v : ℝ × ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hu_lt : u.1 < u.2) (hv_le : v.2 ≤ v.1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hw_le : (a • u + b • v).2 ≤ (a • u + b • v).1) :
    hDNatsPos (a • u + b • v).1 (a • u + b • v).2 ≤
      a * hDNatsPos u.1 u.2 + b * hDNatsPos v.1 v.2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  have hdu : 0 < u.2 - u.1 := sub_pos.2 hu_lt
  have hdv_nn : 0 ≤ v.1 - v.2 := sub_nonneg.2 hv_le
  have hw_ineq : a * (u.2 - u.1) ≤ b * (v.1 - v.2) := by
    change a * u.2 + b * v.2 ≤ a * u.1 + b * v.1 at hw_le
    linarith
  have hdv : 0 < v.1 - v.2 := by
    by_contra hnot
    have hdv0 : v.1 - v.2 = 0 := le_antisymm (le_of_not_gt hnot) hdv_nn
    linarith [mul_pos ha_pos hdu, show b * (v.1 - v.2) = 0 by rw [hdv0, mul_zero]]
  set d := (u.2 - u.1) + (v.1 - v.2)
  have hd_pos : 0 < d := add_pos hdu hdv
  set t₀ := (u.2 - u.1) / d
  have ht₀_pos : 0 < t₀ := div_pos hdu hd_pos
  have ht₀_lt : t₀ < 1 := (div_lt_one hd_pos).2 (by dsimp [d]; linarith)
  set q : ℝ × ℝ := (1 - t₀) • u + t₀ • v
  have hq_mem : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ((convex_Icc 0 1).prod (convex_Icc 0 1)) hu hv (sub_nonneg.2 ht₀_lt.le) ht₀_pos.le (by ring)
  have hq_diag : q.1 = q.2 := by
    change (1 - t₀) * u.1 + t₀ * v.1 = (1 - t₀) * u.2 + t₀ * v.2
    dsimp [t₀, d]
    have hd_ne : u.2 - u.1 + (v.1 - v.2) ≠ 0 := hd_pos.ne'
    field_simp
    ring
  have ht₀_le_b : t₀ ≤ b := by
    rw [div_le_iff₀ hd_pos]
    dsimp [d]
    nlinarith
  set s := (b - t₀) / (1 - t₀)
  have hs_nn : 0 ≤ s := div_nonneg (sub_nonneg.2 ht₀_le_b) (sub_nonneg.2 ht₀_lt.le)
  have hs_le_one : s ≤ 1 := (div_le_one (sub_pos.2 ht₀_lt)).2 (by linarith)
  have hs_le_b : s ≤ b := by
    rw [div_le_iff₀ (sub_pos.2 ht₀_lt)]
    nlinarith [ht₀_pos, show b ≤ 1 by linarith]
  have hw_eq : a • u + b • v = (1 - s) • q + s • v := by
    have h1t : 1 - t₀ ≠ 0 := (sub_pos.2 ht₀_lt).ne'
    have hcoef1 : (1 - s) * (1 - t₀) = a := by
      dsimp [s]
      field_simp
      linarith
    have hcoef2 : (1 - s) * t₀ + s = b := by
      dsimp [s]
      field_simp
      ring
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, q]
    · linear_combination -u.1 * hcoef1 - v.1 * hcoef2
    · linear_combination -u.2 * hcoef1 - v.2 * hcoef2
  have hcvx := convexOn_hDNats.2 hq_mem hv (sub_nonneg.2 hs_le_one) hs_nn (by ring)
  rw [← hw_eq] at hcvx
  change hDNats (a • u + b • v).1 (a • u + b • v).2 ≤
    (1 - s) * hDNats q.1 q.2 + s * hDNats v.1 v.2 at hcvx
  rw [hq_diag, hDNats_self, mul_zero, zero_add] at hcvx
  rw [hDNatsPos_eq_of_le hw_le, hDNatsPos_eq_zero_of_lt hu_lt, mul_zero, zero_add,
    hDNatsPos_eq_of_le hv_le]
  exact hcvx.trans (mul_le_mul_of_nonneg_right hs_le_b (hDNats_nonneg hv.1 hv.2))

/-- **Joint convexity of the one-sided truncation `hDNatsPos`** on $[0, 1] \times [0, 1]$. -/
theorem convexOn_hDNatsPos :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (fun p ↦ hDNatsPos p.1 p.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun u hu v hv a b ha hb hab ↦ ?_⟩
  change hDNatsPos (a • u + b • v).1 (a • u + b • v).2 ≤
    a * hDNatsPos u.1 u.2 + b * hDNatsPos v.1 v.2
  by_cases hw_le : (a • u + b • v).2 ≤ (a • u + b • v).1
  · rcases le_or_gt u.2 u.1 with hu_le | hu_lt
    · rcases le_or_gt v.2 v.1 with hv_le | hv_lt
      · rw [hDNatsPos_eq_of_le hw_le, hDNatsPos_eq_of_le hu_le, hDNatsPos_eq_of_le hv_le]
        exact convexOn_hDNats.2 hu hv ha hb hab
      · have hsym := hDNatsPos_convex_crossing hv hu hv_lt hu_le hb ha (by linarith)
          (by simpa [add_comm] using hw_le)
        simpa [add_comm] using hsym
    · rcases le_or_gt v.2 v.1 with hv_le | hv_lt
      · exact hDNatsPos_convex_crossing hu hv hu_lt hv_le ha hb hab hw_le
      · exfalso
        change a * u.2 + b * v.2 ≤ a * u.1 + b * v.1 at hw_le
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp at hw_le; linarith
        · nlinarith [mul_lt_mul_of_pos_left hu_lt ha_pos]
  · rw [hDNatsPos_eq_zero_of_lt (lt_of_not_ge hw_le)]
    exact add_nonneg (mul_nonneg ha (hDNatsPos_nonneg hu.1 hu.2))
      (mul_nonneg hb (hDNatsPos_nonneg hv.1 hv.2))

end Papers.arxiv_2402_03254

end
