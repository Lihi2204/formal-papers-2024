module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Filtered Sequence Spaces and Almost-Supermartingale Summability (`arxiv-2403.04860`)

Filtered nonnegative sequence spaces `\ell_+(ℱ)`, `\ell^p_+(ℱ)`, deterministic `\ell^p_+`,
Robbins–Siegmund almost-supermartingale convergence, almost-sure summability from conditional
second-moment square-root summability, and Hilbert-space inner-product conditional expectation
vanishing from Section 4.1 and Appendix A of Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev,
*"The stochastic Ravine accelerated gradient method with general extrapolation coefficients"*
(`arXiv:2403.04860v2`).

## Main declarations

- `Papers.«arxiv-2403.04860».IsAdaptedNonnegSeq`,
  `Papers.«arxiv-2403.04860».IsAdaptedLpSummable`,
  `Papers.«arxiv-2403.04860».IsNonnegLpSummable`,
  `Papers.«arxiv-2403.04860».IsAdaptedLpSummable.two_of_one`: filtered and deterministic sequence
  predicates.
- `Papers.«arxiv-2403.04860».robbins_siegmund_ae_summable_and_tendsto`: additive Robbins–Siegmund
  almost-supermartingale convergence and dissipation summability.
- `Papers.«arxiv-2403.04860».ae_summable_of_condExp_sq_sqrt_summable`,
  `Papers.«arxiv-2403.04860».isAdaptedLpSummable_of_condExp_sq_sqrt_summable`,
  `Papers.«arxiv-2403.04860».ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable`: almost-sure
  summability from conditional second-moment square-root summability.
- `Papers.«arxiv-2403.04860».condExp_inner_eq_zero_of_condExp_eq_zero`: conditional expectation of
  `⟪e, u⟫_ℝ` vanishes almost surely when `e` is conditionally centered and `u` is
  `ℱ k`-strongly measurable in `L²`.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Definition 4.1 (`\ell_+(\mathscr{F})`, `\ell^p_+(\mathscr{F})`, `\ell^p_+`, lines 823–829):
  `Papers.«arxiv-2403.04860».IsAdaptedNonnegSeq`,
  `Papers.«arxiv-2403.04860».IsAdaptedLpSummable`,
  `Papers.«arxiv-2403.04860».IsNonnegLpSummable`.
- Convergence of nonnegative almost supermartingales (`\label{lem:RS}`, lines 1756–1762):
  `Papers.«arxiv-2403.04860».robbins_siegmund_ae_summable_and_tendsto`.
- Conditional second-moment summability lemma (`\label{lem:RSsum}`, lines 1765–1790):
  `Papers.«arxiv-2403.04860».ae_summable_of_condExp_sq_sqrt_summable`,
  `Papers.«arxiv-2403.04860».isAdaptedLpSummable_of_condExp_sq_sqrt_summable`,
  `Papers.«arxiv-2403.04860».ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

section FilteredSequences

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Filtered sequence space `\ell_+(ℱ)`: sequences `a : ℕ → Ω → ℝ` that are strongly adapted to
the filtration `ℱ` and `μ`-almost everywhere nonnegative at every index `k`. -/
def IsAdaptedNonnegSeq (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (a : ℕ → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ a ∧ ∀ k, 0 ≤ᵐ[μ] a k

/-- Definitional unfolding of `IsAdaptedNonnegSeq`. -/
theorem isAdaptedNonnegSeq_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (a : ℕ → Ω → ℝ) :
    IsAdaptedNonnegSeq ℱ μ a = (StronglyAdapted ℱ a ∧ ∀ k, 0 ≤ᵐ[μ] a k) := by
  rfl

/-- Characterization of `IsAdaptedNonnegSeq`. -/
@[simp, grind =]
theorem isAdaptedNonnegSeq_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ} :
    IsAdaptedNonnegSeq ℱ μ a ↔ StronglyAdapted ℱ a ∧ ∀ k, 0 ≤ᵐ[μ] a k := by
  rfl

/-- Strong adaptedness extracted from `IsAdaptedNonnegSeq`. -/
theorem IsAdaptedNonnegSeq.stronglyAdapted {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : IsAdaptedNonnegSeq ℱ μ a) : StronglyAdapted ℱ a :=
  ha.1

/-- Slicewise `μ`-a.e. nonnegativity extracted from `IsAdaptedNonnegSeq`. -/
theorem IsAdaptedNonnegSeq.ae_nonneg {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : IsAdaptedNonnegSeq ℱ μ a) (k : ℕ) : 0 ≤ᵐ[μ] a k :=
  ha.2 k

/-- Filtered `L^p`-summable nonnegative sequence space `\ell^p_+(ℱ)` for `p > 0`:
strongly adapted, `μ`-a.e. nonnegative processes `a` with `∑ k, a k ω ^ p < ∞` `μ`-a.e. -/
def IsAdaptedLpSummable (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (p : ℝ) (a : ℕ → Ω → ℝ) : Prop :=
  0 < p ∧ IsAdaptedNonnegSeq ℱ μ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ p)

/-- Definitional unfolding of `IsAdaptedLpSummable`. -/
theorem isAdaptedLpSummable_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (p : ℝ) (a : ℕ → Ω → ℝ) :
    IsAdaptedLpSummable ℱ μ p a =
      (0 < p ∧ IsAdaptedNonnegSeq ℱ μ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ p)) := by
  rfl

/-- Characterization of `IsAdaptedLpSummable`. -/
@[simp, grind =]
theorem isAdaptedLpSummable_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} :
    IsAdaptedLpSummable ℱ μ p a ↔
      0 < p ∧ IsAdaptedNonnegSeq ℱ μ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ p) := by
  rfl

/-- Positivity of the exponent `p` extracted from `IsAdaptedLpSummable`. -/
theorem IsAdaptedLpSummable.p_pos {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} (ha : IsAdaptedLpSummable ℱ μ p a) : 0 < p :=
  ha.1

/-- Underlying `IsAdaptedNonnegSeq` extracted from `IsAdaptedLpSummable`. -/
theorem IsAdaptedLpSummable.isAdaptedNonnegSeq {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} (ha : IsAdaptedLpSummable ℱ μ p a) : IsAdaptedNonnegSeq ℱ μ a :=
  ha.2.1

/-- Strong adaptedness extracted from `IsAdaptedLpSummable`. -/
theorem IsAdaptedLpSummable.stronglyAdapted {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} (ha : IsAdaptedLpSummable ℱ μ p a) : StronglyAdapted ℱ a :=
  ha.isAdaptedNonnegSeq.stronglyAdapted

/-- Slicewise `μ`-a.e. nonnegativity extracted from `IsAdaptedLpSummable`. -/
theorem IsAdaptedLpSummable.ae_nonneg {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} (ha : IsAdaptedLpSummable ℱ μ p a) (k : ℕ) : 0 ≤ᵐ[μ] a k :=
  ha.isAdaptedNonnegSeq.ae_nonneg k

/-- Almost-sure `p`-power summability extracted from `IsAdaptedLpSummable`. -/
theorem IsAdaptedLpSummable.ae_summable_rpow {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} (ha : IsAdaptedLpSummable ℱ μ p a) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ p) :=
  ha.2.2

/-- Characterization of `\ell^1_+(ℱ)`. -/
theorem isAdaptedLpSummable_one_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ} :
    IsAdaptedLpSummable ℱ μ 1 a ↔
      IsAdaptedNonnegSeq ℱ μ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω) := by
  simp only [isAdaptedLpSummable_iff, zero_lt_one, true_and, Real.rpow_one]

/-- Characterization of `\ell^2_+(ℱ)`. -/
theorem isAdaptedLpSummable_two_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ} :
    IsAdaptedLpSummable ℱ μ 2 a ↔
      IsAdaptedNonnegSeq ℱ μ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ 2) := by
  simp only [isAdaptedLpSummable_iff, zero_lt_two, true_and, Real.rpow_two]

/-- Almost-sure summability of `a` extracted from `IsAdaptedLpSummable ℱ μ 1 a`. -/
theorem IsAdaptedLpSummable.ae_summable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : IsAdaptedLpSummable ℱ μ 1 a) : ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω) :=
  (isAdaptedLpSummable_one_iff.mp ha).2

/-- Almost-sure square-summability of `a` extracted from `IsAdaptedLpSummable ℱ μ 2 a`. -/
theorem IsAdaptedLpSummable.ae_summable_sq {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : IsAdaptedLpSummable ℱ μ 2 a) : ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω ^ 2) :=
  (isAdaptedLpSummable_two_iff.mp ha).2

/-- Deterministic square-summability of any nonnegative summable sequence `u : ℕ → ℝ`. -/
theorem summable_sq_of_nonneg_of_summable {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hsum : Summable u) : Summable (fun k ↦ u k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (u k)) (fun k ↦ ?_)
    (hsum.mul_left (∑' j, u j))
  rw [sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hsum.le_tsum k fun j _ ↦ hu0 j) (hu0 k)

/-- Inclusion `\ell^1_+(ℱ) ⊆ \ell^2_+(ℱ)`: any almost surely summable adapted nonnegative
sequence is also almost surely square-summable. -/
theorem IsAdaptedLpSummable.two_of_one {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : IsAdaptedLpSummable ℱ μ 1 a) : IsAdaptedLpSummable ℱ μ 2 a := by
  rw [isAdaptedLpSummable_two_iff]
  refine ⟨ha.isAdaptedNonnegSeq, ?_⟩
  filter_upwards [ae_all_iff.mpr ha.isAdaptedNonnegSeq.ae_nonneg, ha.ae_summable] with ω h0 hsum
  exact summable_sq_of_nonneg_of_summable h0 hsum

/-- Deterministic nonnegative `p`-summable sequence space `\ell^p_+` for `p > 0`. -/
def IsNonnegLpSummable (p : ℝ) (a : ℕ → ℝ) : Prop :=
  0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ a k ^ p)

/-- Definitional unfolding of `IsNonnegLpSummable`. -/
theorem isNonnegLpSummable_def (p : ℝ) (a : ℕ → ℝ) :
    IsNonnegLpSummable p a = (0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ a k ^ p)) := by
  rfl

/-- Characterization of `IsNonnegLpSummable`. -/
@[simp, grind =]
theorem isNonnegLpSummable_iff {p : ℝ} {a : ℕ → ℝ} :
    IsNonnegLpSummable p a ↔ 0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ a k ^ p) := by
  rfl

/-- **Robbins–Siegmund almost-supermartingale convergence theorem** (additive form): given
`[IsFiniteMeasure μ]`, adapted nonnegative sequences `r, a` with `∀ k, Integrable (r k) μ`, and
`z ∈ \ell^1_+(ℛ)` satisfying `μ[r (k + 1) | ℛ k] - r k ≤ᵐ[μ] -a k + z k` for every `k : ℕ`,
we have `a ∈ \ell^1_+(ℛ)` and `r k ω` converges `μ`-a.e. to a finite nonnegative limit. -/
theorem robbins_siegmund_ae_summable_and_tendsto
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℛ : Filtration ℕ mΩ} {r a z : ℕ → Ω → ℝ}
    (hr : IsAdaptedNonnegSeq ℛ μ r) (hr_int : ∀ k, Integrable (r k) μ)
    (ha : IsAdaptedNonnegSeq ℛ μ a) (hz : IsAdaptedLpSummable ℛ μ 1 z)
    (hineq : ∀ k, (fun ω ↦ μ[r (k + 1) | ℛ k] ω - r k ω) ≤ᵐ[μ] fun ω ↦ -a k ω + z k ω) :
    IsAdaptedLpSummable ℛ μ 1 a ∧
      ∀ᵐ ω ∂μ, ∃ r_inf ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 r_inf) := by
  have hasm : IsAlmostSupermartingale r 0 a z ℛ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hr.stronglyAdapted, stronglyAdapted_zero ℝ ℛ, ha.stronglyAdapted,
      hz.stronglyAdapted, hr_int, hr.ae_nonneg, fun _ ↦ EventuallyLE.rfl, ha.ae_nonneg,
      hz.ae_nonneg, fun k ↦ ?_⟩
    filter_upwards [hineq k] with ω hω
    simp only [Pi.zero_apply, add_zero, one_mul]
    linarith
  obtain ⟨ha_sum, hr_lim⟩ := hasm.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ summable_zero) hz.ae_summable
  exact ⟨isAdaptedLpSummable_one_iff.mpr ⟨ha, ha_sum⟩, hr_lim⟩

private lemma condExp_le_sqrt_condExp_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℛ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_L2 : MemLp f 2 μ) (k : ℕ) :
    (μ[f | ℛ k] ≤ᵐ[μ] fun ω ↦ Real.sqrt (μ[fun ω' ↦ f ω' ^ 2 | ℛ k] ω)) ∧
      (μ[fun ω' ↦ (f ω' - μ[f | ℛ k] ω') ^ 2 | ℛ k] ≤ᵐ[μ] μ[fun ω' ↦ f ω' ^ 2 | ℛ k]) := by
  set g : Ω → ℝ := μ[f | ℛ k]
  have hg_sm : StronglyMeasurable[ℛ k] g := stronglyMeasurable_condExp
  have hg_L2 : MemLp g 2 μ := hf_L2.condExp one_le_two
  have hg_nonneg : 0 ≤ᵐ[μ] g := condExp_nonneg hf_nonneg
  have hf_int : Integrable f μ := hf_L2.integrable one_le_two
  have hfsq_int : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf_L2.integrable_norm_pow (by norm_num)
  have hgsq_int : Integrable (fun ω ↦ g ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg_L2.integrable_norm_pow (by norm_num)
  have hgf_int : Integrable (fun ω ↦ g ω * f ω) μ := hg_L2.fun_mul hf_L2 |>.integrable le_rfl
  have hpull : μ[fun ω ↦ g ω * f ω | ℛ k] =ᵐ[μ] g * μ[f | ℛ k] :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hgf_int hf_int
  have hcond_gsq : μ[fun ω ↦ g ω ^ 2 | ℛ k] = fun ω ↦ g ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℛ.le k) (hg_sm.pow 2) hgsq_int
  have hsub_eq : (fun ω ↦ (f ω - g ω) ^ 2) =
      (fun ω ↦ f ω ^ 2) - (2 : ℝ) • (fun ω ↦ g ω * f ω) + (fun ω ↦ g ω ^ 2) := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcond_expand : μ[fun ω ↦ (f ω - g ω) ^ 2 | ℛ k] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ f ω' ^ 2 | ℛ k] ω - g ω ^ 2 := by
    rw [hsub_eq]
    have hadd := condExp_add (hfsq_int.sub (hgf_int.smul (2 : ℝ))) hgsq_int (ℛ k)
    have hsub := condExp_sub hfsq_int (hgf_int.smul (2 : ℝ)) (ℛ k)
    have hsmul := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ g ω * f ω) (ℛ k)
    filter_upwards [hadd, hsub, hsmul, hpull] with ω ha hs hsm hp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      at ha hs hsm hp
    rw [ha, hs, hsm, hp, hcond_gsq]
    ring
  have hvar_nonneg : 0 ≤ᵐ[μ] μ[fun ω ↦ (f ω - g ω) ^ 2 | ℛ k] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hg_nonneg, hvar_nonneg, hcond_expand] with ω hg0 hvn hexp
    have hgsq_le : g ω ^ 2 ≤ μ[fun ω' ↦ f ω' ^ 2 | ℛ k] ω := by
      have hsub0 : 0 ≤ μ[fun ω' ↦ f ω' ^ 2 | ℛ k] ω - g ω ^ 2 := hexp ▸ hvn
      linarith
    calc g ω = Real.sqrt (g ω ^ 2) := (Real.sqrt_sq hg0).symm
      _ ≤ Real.sqrt (μ[fun ω' ↦ f ω' ^ 2 | ℛ k] ω) := Real.sqrt_le_sqrt hgsq_le
  · filter_upwards [hcond_expand] with ω hexp
    rw [hexp]
    linarith [sq_nonneg (g ω)]

/-- **Almost-sure summability from conditional second-moment square-root summability**: if
`[IsProbabilityMeasure μ]`, `ε ∈ \ell_+(ℛ)` satisfies `∀ k, MemLp (ε k) 2 μ`, and
`∀ᵐ ω ∂μ, Summable (fun k ↦ Real.sqrt (μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℛ k] ω))`, then
`∀ᵐ ω ∂μ, Summable (fun k ↦ ε k ω)`. -/
theorem ae_summable_of_condExp_sq_sqrt_summable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℛ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    (hε : IsAdaptedNonnegSeq ℛ μ ε) (hε_L2 : ∀ k, MemLp (ε k) 2 μ)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun k ↦ Real.sqrt (μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℛ k] ω))) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ ε k ω) := by
  let ζ : ℕ → Ω → ℝ := fun k ω ↦ ε (k + 1) ω - μ[ε (k + 1) | ℛ k] ω
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ range k, ζ i ω
  let r : ℕ → Ω → ℝ := fun k ω ↦ S k ω ^ 2
  let z : ℕ → Ω → ℝ := fun k ω ↦ μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℛ k] ω
  have hζ_sm : ∀ k, StronglyMeasurable[ℛ (k + 1)] (ζ k) := fun k ↦
    (hε.stronglyAdapted (k + 1)).sub (stronglyMeasurable_condExp.mono (ℛ.mono k.le_succ))
  have hζ_L2 : ∀ k, MemLp (ζ k) 2 μ := fun k ↦
    (hε_L2 (k + 1)).sub ((hε_L2 (k + 1)).condExp one_le_two)
  have hζ_int : ∀ k, Integrable (ζ k) μ := fun k ↦ (hζ_L2 k).integrable one_le_two
  have hζ_cond0 : ∀ k, μ[ζ k | ℛ k] =ᵐ[μ] 0 := fun k ↦ by
    have hsub := condExp_sub ((hε_L2 (k + 1)).integrable one_le_two)
      (integrable_condExp (m := ℛ k) (f := ε (k + 1))) (ℛ k)
    have hidem : μ[μ[ε (k + 1) | ℛ k] | ℛ k] = μ[ε (k + 1) | ℛ k] :=
      condExp_of_stronglyMeasurable (ℛ.le k) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hsub] with ω hω
    change μ[ε (k + 1) - μ[ε (k + 1) | ℛ k] | ℛ k] ω = 0
    rw [hω, Pi.sub_apply, hidem, sub_self]
  have hS_sm : ∀ k, StronglyMeasurable[ℛ k] (S k) := fun k ↦ by
    have hsum_fn : S k = ∑ i ∈ range k, ζ i := by ext ω; simp [S]
    rw [hsum_fn]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦
      (hζ_sm i).mono (ℛ.mono (Nat.succ_le_of_lt (mem_range.mp hi)))
  have hS_L2 : ∀ k, MemLp (S k) 2 μ := fun k ↦ by
    have hsum_fn : S k = ∑ i ∈ range k, ζ i := by ext ω; simp [S]
    rw [hsum_fn]
    exact memLp_finsetSum' (range k) fun i _ ↦ hζ_L2 i
  have hr_sm : ∀ k, StronglyMeasurable[ℛ k] (r k) := fun k ↦ (hS_sm k).pow 2
  have hr_int : ∀ k, Integrable (r k) μ := fun k ↦ by
    simpa only [r, Real.norm_eq_abs, sq_abs] using (hS_L2 k).integrable_norm_pow (by norm_num)
  have hz_sm : StronglyAdapted ℛ z := fun _ ↦ stronglyMeasurable_condExp
  have hz_nonneg : ∀ k, 0 ≤ᵐ[μ] z k := fun k ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hz_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ z k ω) := by
    filter_upwards [ae_all_iff.mpr hz_nonneg, hsum] with ω hz0 hsq
    have hsq_sq : (fun k ↦ Real.sqrt (z k ω) ^ 2) = fun k ↦ z k ω :=
      funext fun k ↦ Real.sq_sqrt (hz0 k)
    rw [← hsq_sq]
    exact summable_sq_of_nonneg_of_summable (fun k ↦ Real.sqrt_nonneg _) hsq
  have hineq : ∀ k, (fun ω ↦ μ[r (k + 1) | ℛ k] ω - r k ω) ≤ᵐ[μ] fun ω ↦ -(0 : ℕ → Ω → ℝ) k ω +
      z k ω := by
    intro k
    have hS_succ : S (k + 1) = fun ω ↦ S k ω + ζ k ω := by
      ext ω; simp [S, sum_range_succ]
    have hr_succ : r (k + 1) =
        ((fun ω ↦ r k ω) + (2 : ℝ) • fun ω ↦ S k ω * ζ k ω) + fun ω ↦ ζ k ω ^ 2 := by
      ext ω
      simp only [r, hS_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hSζ_int : Integrable (fun ω ↦ S k ω * ζ k ω) μ :=
      (hS_L2 k).fun_mul (hζ_L2 k) |>.integrable le_rfl
    have hζsq_int : Integrable (fun ω ↦ ζ k ω ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hζ_L2 k).integrable_norm_pow (by norm_num)
    have hpull : μ[fun ω ↦ S k ω * ζ k ω | ℛ k] =ᵐ[μ] S k * μ[ζ k | ℛ k] :=
      condExp_mul_of_stronglyMeasurable_left (hS_sm k) hSζ_int (hζ_int k)
    have hcond_r : μ[fun ω ↦ r k ω | ℛ k] = fun ω ↦ r k ω :=
      condExp_of_stronglyMeasurable (ℛ.le k) (hr_sm k) (hr_int k)
    have hadd := condExp_add ((hr_int k).add (hSζ_int.smul (2 : ℝ))) hζsq_int (ℛ k)
    have hadd1 := condExp_add (hr_int k) (hSζ_int.smul (2 : ℝ)) (ℛ k)
    have hsmul := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ S k ω * ζ k ω) (ℛ k)
    have hvar :=
      (condExp_le_sqrt_condExp_sq (ℛ := ℛ) (hε.ae_nonneg (k + 1)) (hε_L2 (k + 1)) k).2
    filter_upwards [hadd, hadd1, hsmul, hpull, hζ_cond0 k, hvar] with ω ha ha1 hsm hp h0 hv
    rw [hr_succ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul]
      at ha ha1 hsm hp h0 hv
    rw [ha, ha1, hcond_r, hsm, hp, h0, mul_zero, mul_zero, add_zero]
    change r k ω + μ[fun ω' ↦ ζ k ω' ^ 2 | ℛ k] ω - r k ω ≤ -(0 : ℝ) + z k ω
    have hv' : μ[fun ω' ↦ ζ k ω' ^ 2 | ℛ k] ω ≤ z k ω := hv
    linarith
  have hr_tendsto : ∀ᵐ ω ∂μ, ∃ r_inf ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 r_inf) :=
    (robbins_siegmund_ae_summable_and_tendsto ⟨hr_sm, fun k ↦ ae_of_all _ fun ω ↦ sq_nonneg _⟩
      hr_int ⟨stronglyAdapted_zero ℝ ℛ, fun _ ↦ EventuallyLE.rfl⟩
      (isAdaptedLpSummable_one_iff.mpr ⟨⟨hz_sm, hz_nonneg⟩, hz_sum⟩) hineq).2
  have hcs : ∀ k, μ[ε (k + 1) | ℛ k] ≤ᵐ[μ] fun ω ↦ Real.sqrt (z k ω) := fun k ↦
    (condExp_le_sqrt_condExp_sq (ℛ := ℛ) (hε.ae_nonneg (k + 1)) (hε_L2 (k + 1)) k).1
  filter_upwards [ae_all_iff.mpr hε.ae_nonneg, ae_all_iff.mpr hcs, hr_tendsto, hsum]
    with ω hε0 hcsω ⟨r_inf, _, hr_lim⟩ hsum_sqrt
  have hr_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, |S N ω| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hr_lim.bddAbove_range
    refine ⟨Real.sqrt (max M₀ 0), Real.sqrt_nonneg _, fun N ↦ ?_⟩
    have hle : S N ω ^ 2 ≤ max M₀ 0 := (hM₀ (mem_range_self N)).trans (le_max_left _ _)
    calc |S N ω| = Real.sqrt (S N ω ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (max M₀ 0) := Real.sqrt_le_sqrt hle
  obtain ⟨M, -, hM⟩ := hr_bdd
  have hshift : Summable (fun k ↦ ε (k + 1) ω) := by
    refine summable_of_sum_range_le (fun k ↦ hε0 (k + 1)) (c := M + ∑' k, Real.sqrt (z k ω))
      fun N ↦ ?_
    have hsplit : ∑ k ∈ range N, ε (k + 1) ω =
        S N ω + ∑ k ∈ range N, μ[ε (k + 1) | ℛ k] ω := by
      dsimp only [S, ζ]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ by ring
    have hsum1 : S N ω ≤ M := (le_abs_self _).trans (hM N)
    have hsum2 : ∑ k ∈ range N, μ[ε (k + 1) | ℛ k] ω ≤ ∑ k ∈ range N, Real.sqrt (z k ω) :=
      sum_le_sum fun k _ ↦ hcsω k
    have hsum3 : ∑ k ∈ range N, Real.sqrt (z k ω) ≤ ∑' k, Real.sqrt (z k ω) :=
      hsum_sqrt.sum_le_tsum (range N) fun _ _ ↦ Real.sqrt_nonneg _
    linarith
  exact (summable_nat_add_iff 1).mp hshift

/-- Filtered `\ell^1_+(ℛ)` form of `ae_summable_of_condExp_sq_sqrt_summable`. -/
theorem isAdaptedLpSummable_of_condExp_sq_sqrt_summable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℛ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    (hε : IsAdaptedNonnegSeq ℛ μ ε) (hε_L2 : ∀ k, MemLp (ε k) 2 μ)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun k ↦ Real.sqrt (μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℛ k] ω))) :
    IsAdaptedLpSummable ℛ μ 1 ε :=
  isAdaptedLpSummable_one_iff.mpr ⟨hε, ae_summable_of_condExp_sq_sqrt_summable hε hε_L2 hsum⟩

/-- Weighted normed-space summability from conditional second-moment square-root summability:
for a sequence `e : ℕ → Ω → H` with `StronglyMeasurable[ℱ (k + 1)] (e k)` and `MemLp (e k) 2 μ`,
and nonnegative deterministic weights `w : ℕ → ℝ`, if
`∑ k, w k * Real.sqrt (μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω) < ∞` `μ`-a.e., then
`∑ k, w k * ‖e k ω‖ < ∞` `μ`-a.e. -/
theorem ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable
    {H : Type*} [NormedAddCommGroup H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → H}
    (he_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (he_L2 : ∀ k, MemLp (e k) 2 μ)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun k ↦ w k * Real.sqrt (μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω))) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ w k * ‖e k ω‖) := by
  let ε : ℕ → Ω → ℝ
    | 0, _ => 0
    | k + 1, ω => w k * ‖e k ω‖
  have hε_sm : StronglyAdapted ℱ ε := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact stronglyMeasurable_const.mul (he_meas k).norm
  have hε_nn : ∀ k, 0 ≤ᵐ[μ] ε k := by
    intro k
    cases k with
    | zero => exact EventuallyLE.rfl
    | succ k => exact ae_of_all _ fun ω ↦ mul_nonneg (hw k) (norm_nonneg _)
  have hε_L2 : ∀ k, MemLp (ε k) 2 μ := by
    intro k
    cases k with
    | zero => exact MemLp.zero
    | succ k => exact (he_L2 k).norm.const_mul (w k)
  have hcond : ∀ k,
      (fun ω ↦ Real.sqrt (μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℱ k] ω)) =ᵐ[μ]
        fun ω ↦ w k * Real.sqrt (μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω) := fun k ↦ by
    have hpt : (fun ω' ↦ ε (k + 1) ω' ^ 2) = (w k ^ 2) • fun ω' ↦ ‖e k ω'‖ ^ 2 := by
      ext ω'; dsimp only [ε, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpt]
    filter_upwards [condExp_smul (w k ^ 2) (fun ω' ↦ ‖e k ω'‖ ^ 2) (ℱ k)] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul] at hω
    rw [hω, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw k)]
  have hsum' :
      ∀ᵐ ω ∂μ, Summable (fun k ↦ Real.sqrt (μ[fun ω' ↦ ε (k + 1) ω' ^ 2 | ℱ k] ω)) := by
    filter_upwards [ae_all_iff.mpr hcond, hsum] with ω hω hs
    exact hs.congr fun k ↦ (hω k).symm
  have hε_sum := ae_summable_of_condExp_sq_sqrt_summable ⟨hε_sm, hε_nn⟩ hε_L2 hsum'
  filter_upwards [hε_sum] with ω hω
  exact (summable_nat_add_iff 1).mpr hω

/-- On a real Hilbert space `H`, if `e, u : Ω → H` lie in `L²(μ)` on a finite measure space,
`u` is `m`-strongly measurable, and `μ[e | m] =ᵐ[μ] 0`, then
`μ[fun ω ↦ ⟪e ω, u ω⟫_ℝ | m] =ᵐ[μ] 0`. -/
theorem condExp_inner_eq_zero_of_condExp_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {e u : Ω → H} (he_L2 : MemLp e 2 μ) (hu_L2 : MemLp u 2 μ)
    (hu_sm : StronglyMeasurable[m] u) (he0 : μ[e | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪e ω, u ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  have hprod_int : Integrable (fun ω ↦ ‖e ω‖ * ‖u ω‖) μ :=
    (he_L2.norm.fun_mul hu_L2.norm).integrable le_rfl
  have hinner_int : Integrable (fun ω ↦ ⟪e ω, u ω⟫_ℝ) μ :=
    hprod_int.mono' (he_L2.aestronglyMeasurable.inner hu_L2.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (e ω) (u ω))
  have hpull :=
    condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (m := m) hu_sm hinner_int
      (he_L2.integrable one_le_two)
  have hfn : (fun ω ↦ (innerSL ℝ (e ω)) (u ω)) = fun ω ↦ ⟪e ω, u ω⟫_ℝ :=
    funext fun ω ↦ innerSL_apply_apply (𝕜 := ℝ) (e ω) (u ω)
  rw [hfn] at hpull
  filter_upwards [hpull, he0] with ω hω h0
  rw [hω, h0, Pi.zero_apply, map_zero, zero_apply, Pi.zero_apply]

end FilteredSequences

end Papers.arxiv_2403_04860
