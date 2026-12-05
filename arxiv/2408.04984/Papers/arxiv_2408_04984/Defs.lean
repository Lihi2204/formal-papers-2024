module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Definitions, Kinetics, Carriers, and Reduced-Model Equivalence for the Serial AM2 Model

Foundational definitions, parameter structures, growth-rate hypotheses, concrete Monod and
Haldane kinetics, Euclidean state carriers, ODE vector fields, cascade transformation, invariant
domains, and half-line `C^1` extension for the two-chemostat serial anaerobic digestion (AM2)
model (`arXiv:2408.04984v1`).

## Main declarations

* `StoichCoeffs`, `SerialOpParams`: pseudo-stoichiometric yield coefficients and serial operating
  parameters (`D`, `r`, `S₁^{in}`, `S₂^{in}`), with derived volume fractions `r₁`, `r₂` and
  dilution rates `D₁`, `D₂`.
* `IsMonoGrowth`, `IsInhibitedGrowth`: `C^1([0, ∞))` monotonic and unimodal substrate-inhibited
  growth-rate hypotheses, with monotonicity, positivity, peak, and unique inverse-branch
  existence lemmas.
* `monodGrowth`, `haldaneGrowth`, `haldanePeak`, `isMonoGrowth_monodGrowth`,
  `isInhibitedGrowth_haldaneGrowth`: Monod and Haldane kinetics together with tabulated simulation
  parameters `tabStoich`, `tabMonod06`, `tabMonod03`, `tabHaldane`, and `tabHaldanePeak`.
* `State8`, `State4`, `mkState8`, `mkState4`: canonical Euclidean state spaces
  `EuclideanSpace ℝ (Fin 8)` and `EuclideanSpace ℝ (Fin 4)` with coordinate accessors, `@[simp]`
  identities, and extensionality.
* `am2SingleField`, `am2SerialField`, `am2CascadeField`, `cascadeTransformCLE`, `am2ReducedField`:
  single-chemostat, 8D serial, 8D cascade, linear cascade conjugacy, and 4D reduced ODE vector
  fields.
* `omegaSet`, `reducedDomainM`, `projReduced`, `liftToOmega`, `liftToOmega_trajectory_iff`:
  positively invariant compact attractor `Ω ⊆ State8`, reduced domain `M ⊆ State4`, and global
  trajectory lifting.
* `c1ExtendIci`, `c1ExtendIci_eq_on`, `contDiff_c1ExtendIci`: reusable `C^1(ℝ)` extension of
  `C^1([0, ∞))` functions.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984`:

* Section `\label{SecAnalysisMod}` (`HFH-24-08-09.tex`):
  * `\label{ModelAM2}`: `am2SingleField`.
  * `\label{ModelAM2S2C}`: `am2SerialField`.
  * `\label{Hypoth1}`: `IsMonoGrowth`.
  * `\label{Hypoth2}`: `IsInhibitedGrowth`.
  * `\label{prop}` (invariant manifold $\Omega$): `omegaSet`.
* Section `\label{SecRedModel}` (`HFH-24-08-09.tex`):
  * `\label{ModelAM2SZi}`: `am2CascadeField`, `cascadeTransformCLE`,
    `cascadeTransformCLE_conjugates_am2SerialField`.
  * `\label{ModelAM2SR4}`: `am2ReducedField`.
  * `\label{M}`: `reducedDomainM`, `liftToOmega`, `liftToOmega_trajectory_iff`.
* `\label{SpeciFunc}` and `\label{TabParamVal}`: `monodGrowth`, `haldaneGrowth`, `haldanePeak`,
  `tabStoich`, `tabMonod06`, `tabMonod03`, `tabHaldane`, `tabHaldanePeak`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Set Topology

/-! ## 1. Stoichiometric Coefficients and Serial Operating Parameters -/

/-- Pseudo-stoichiometric yield coefficients `(k₁, k₂, k₃)` of the two-step AM2 anaerobic
digestion cascade, all strictly positive. -/
@[ext]
structure StoichCoeffs where
  /-- Yield coefficient `k₁ > 0` for substrate `S₁` consumption by acidogenic biomass `X₁`. -/
  k₁ : ℝ
  /-- Yield coefficient `k₂ > 0` for volatile fatty acid `S₂` production by `X₁`. -/
  k₂ : ℝ
  /-- Yield coefficient `k₃ > 0` for substrate `S₂` consumption by methanogenic biomass `X₂`. -/
  k₃ : ℝ
  /-- Strict positivity of `k₁`. -/
  k₁_pos : 0 < k₁
  /-- Strict positivity of `k₂`. -/
  k₂_pos : 0 < k₂
  /-- Strict positivity of `k₃`. -/
  k₃_pos : 0 < k₃

namespace StoichCoeffs

theorem k₁_ne_zero (sc : StoichCoeffs) : sc.k₁ ≠ 0 := sc.k₁_pos.ne'
theorem k₂_ne_zero (sc : StoichCoeffs) : sc.k₂ ≠ 0 := sc.k₂_pos.ne'
theorem k₃_ne_zero (sc : StoichCoeffs) : sc.k₃ ≠ 0 := sc.k₃_pos.ne'
theorem k₁_nonneg (sc : StoichCoeffs) : 0 ≤ sc.k₁ := sc.k₁_pos.le
theorem k₂_nonneg (sc : StoichCoeffs) : 0 ≤ sc.k₂ := sc.k₂_pos.le
theorem k₃_nonneg (sc : StoichCoeffs) : 0 ≤ sc.k₃ := sc.k₃_pos.le

end StoichCoeffs

/-- Operating parameters `(D, r, S₁^{in}, S₂^{in})` for the serial two-chemostat configuration,
with overall dilution rate `D > 0`, first-reactor volume fraction `r ∈ (0, 1)`, and inflowing
concentrations `S₁^{in}, S₂^{in} ≥ 0`. -/
@[ext]
structure SerialOpParams where
  /-- Overall dilution rate `D = Q / V > 0`. -/
  D : ℝ
  /-- First-reactor volume fraction `r ∈ (0, 1)`. -/
  r : ℝ
  /-- Inflowing concentration `S₁^{in} ≥ 0` of organic substrate `S₁`. -/
  s1In : ℝ
  /-- Inflowing concentration `S₂^{in} ≥ 0` of volatile fatty acid `S₂`. -/
  s2In : ℝ
  /-- Strict positivity of `D`. -/
  D_pos : 0 < D
  /-- Strict positivity of `r`. -/
  r_pos : 0 < r
  /-- Upper bound `r < 1`. -/
  r_lt_one : r < 1
  /-- Nonnegativity of `S₁^{in}`. -/
  s1In_nonneg : 0 ≤ s1In
  /-- Nonnegativity of `S₂^{in}`. -/
  s2In_nonneg : 0 ≤ s2In

namespace SerialOpParams

/-- Volume fraction `r₁ := r` of the first chemostat. -/
def r₁ (op : SerialOpParams) : ℝ := op.r
/-- Volume fraction `r₂ := 1 - r` of the second chemostat. -/
def r₂ (op : SerialOpParams) : ℝ := 1 - op.r
/-- Dilution rate `D₁ := D / r₁` in the first chemostat. -/
noncomputable def D₁ (op : SerialOpParams) : ℝ := op.D / op.r₁
/-- Dilution rate `D₂ := D / r₂` in the second chemostat. -/
noncomputable def D₂ (op : SerialOpParams) : ℝ := op.D / op.r₂

theorem r₁_def (op : SerialOpParams) : op.r₁ = op.r := rfl
theorem r₂_def (op : SerialOpParams) : op.r₂ = 1 - op.r := rfl
theorem D₁_def (op : SerialOpParams) : op.D₁ = op.D / op.r₁ := rfl
theorem D₂_def (op : SerialOpParams) : op.D₂ = op.D / op.r₂ := rfl

theorem D_ne_zero (op : SerialOpParams) : op.D ≠ 0 := op.D_pos.ne'
theorem r_ne_zero (op : SerialOpParams) : op.r ≠ 0 := op.r_pos.ne'
theorem r₁_pos (op : SerialOpParams) : 0 < op.r₁ := op.r_pos
theorem r₁_lt_one (op : SerialOpParams) : op.r₁ < 1 := op.r_lt_one
theorem r₁_ne_zero (op : SerialOpParams) : op.r₁ ≠ 0 := op.r₁_pos.ne'
theorem r₂_pos (op : SerialOpParams) : 0 < op.r₂ := sub_pos.mpr op.r_lt_one
theorem r₂_lt_one (op : SerialOpParams) : op.r₂ < 1 := by rw [r₂_def]; linarith [op.r_pos]
theorem r₂_ne_zero (op : SerialOpParams) : op.r₂ ≠ 0 := op.r₂_pos.ne'
theorem D₁_pos (op : SerialOpParams) : 0 < op.D₁ := div_pos op.D_pos op.r₁_pos
theorem D₁_ne_zero (op : SerialOpParams) : op.D₁ ≠ 0 := op.D₁_pos.ne'
theorem D₂_pos (op : SerialOpParams) : 0 < op.D₂ := div_pos op.D_pos op.r₂_pos
theorem D₂_ne_zero (op : SerialOpParams) : op.D₂ ≠ 0 := op.D₂_pos.ne'

@[simp] theorem r₁_add_r₂ (op : SerialOpParams) : op.r₁ + op.r₂ = 1 := by
  rw [r₁_def, r₂_def]; ring
@[simp] theorem r₂_add_r₁ (op : SerialOpParams) : op.r₂ + op.r₁ = 1 := by
  rw [r₁_def, r₂_def]; ring
@[simp] theorem one_sub_r₁ (op : SerialOpParams) : 1 - op.r₁ = op.r₂ := rfl
@[simp] theorem one_sub_r₂ (op : SerialOpParams) : 1 - op.r₂ = op.r₁ := by
  rw [r₁_def, r₂_def]; ring
@[simp] theorem D₁_mul_r₁ (op : SerialOpParams) : op.D₁ * op.r₁ = op.D :=
  div_mul_cancel₀ op.D op.r₁_ne_zero
@[simp] theorem r₁_mul_D₁ (op : SerialOpParams) : op.r₁ * op.D₁ = op.D :=
  mul_div_cancel₀ op.D op.r₁_ne_zero
@[simp] theorem D₂_mul_r₂ (op : SerialOpParams) : op.D₂ * op.r₂ = op.D :=
  div_mul_cancel₀ op.D op.r₂_ne_zero
@[simp] theorem r₂_mul_D₂ (op : SerialOpParams) : op.r₂ * op.D₂ = op.D :=
  mul_div_cancel₀ op.D op.r₂_ne_zero

/-- Characterization of `D₁ < D₂` in terms of `r`: `D₁ < D₂ ↔ 1 / 2 < r`. -/
theorem D₁_lt_D₂_iff (op : SerialOpParams) : op.D₁ < op.D₂ ↔ 1 / 2 < op.r := by
  rw [D₁_def, D₂_def, div_lt_div_iff₀ op.r₁_pos op.r₂_pos, r₁_def, r₂_def]
  constructor <;> intro h
  · have h1 : 1 - op.r < op.r := lt_of_mul_lt_mul_left h op.D_pos.le; linarith
  · exact mul_lt_mul_of_pos_left (by linarith) op.D_pos

/-- Characterization of `D₂ < D₁` in terms of `r`: `D₂ < D₁ ↔ r < 1 / 2`. -/
theorem D₂_lt_D₁_iff (op : SerialOpParams) : op.D₂ < op.D₁ ↔ op.r < 1 / 2 := by
  rw [D₁_def, D₂_def, div_lt_div_iff₀ op.r₂_pos op.r₁_pos, r₁_def, r₂_def]
  constructor <;> intro h
  · have h1 : op.r < 1 - op.r := lt_of_mul_lt_mul_left h op.D_pos.le; linarith
  · exact mul_lt_mul_of_pos_left (by linarith) op.D_pos

/-- Characterization of `D₁ = D₂` in terms of `r`: `D₁ = D₂ ↔ r = 1 / 2`. -/
theorem D₁_eq_D₂_iff (op : SerialOpParams) : op.D₁ = op.D₂ ↔ op.r = 1 / 2 := by
  rw [D₁_def, D₂_def, div_eq_div_iff op.r₁_ne_zero op.r₂_ne_zero, r₁_def, r₂_def]
  constructor <;> intro h
  · have h1 : 1 - op.r = op.r := mul_left_cancel₀ op.D_ne_zero h; linarith
  · rw [h]; ring

end SerialOpParams

/-! ## 2. Growth-Rate Hypotheses -/

/-- Hypothesis 1: `μ₁` is `C^1` on `[0, ∞)` with `μ₁ 0 = 0`,
`μ₁(s) → m₁` as `s → +∞`, and `μ₁'(s) > 0` for all `s > 0`. -/
def IsMonoGrowth (μ₁ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  ContDiffOn ℝ 1 μ₁ (Ici 0) ∧ μ₁ 0 = 0 ∧ Tendsto μ₁ atTop (𝓝 m₁) ∧ ∀ s > 0, 0 < deriv μ₁ s

theorem isMonoGrowth_def (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    IsMonoGrowth μ₁ m₁ = (ContDiffOn ℝ 1 μ₁ (Ici 0) ∧ μ₁ 0 = 0 ∧
      Tendsto μ₁ atTop (𝓝 m₁) ∧ ∀ s > 0, 0 < deriv μ₁ s) := rfl

@[grind =]
theorem isMonoGrowth_iff {μ₁ : ℝ → ℝ} {m₁ : ℝ} :
    IsMonoGrowth μ₁ m₁ ↔ ContDiffOn ℝ 1 μ₁ (Ici 0) ∧ μ₁ 0 = 0 ∧
      Tendsto μ₁ atTop (𝓝 m₁) ∧ ∀ s > 0, 0 < deriv μ₁ s := Iff.rfl

namespace IsMonoGrowth

variable {μ₁ : ℝ → ℝ} {m₁ : ℝ}

theorem contDiffOn (h : IsMonoGrowth μ₁ m₁) : ContDiffOn ℝ 1 μ₁ (Ici 0) := h.1
theorem apply_zero (h : IsMonoGrowth μ₁ m₁) : μ₁ 0 = 0 := h.2.1
theorem tendsto_atTop (h : IsMonoGrowth μ₁ m₁) : Tendsto μ₁ atTop (𝓝 m₁) := h.2.2.1
theorem deriv_pos (h : IsMonoGrowth μ₁ m₁) {s : ℝ} (hs : 0 < s) : 0 < deriv μ₁ s := h.2.2.2 s hs
theorem continuousOn (h : IsMonoGrowth μ₁ m₁) : ContinuousOn μ₁ (Ici 0) := h.contDiffOn.continuousOn

/-- Within `[0, ∞)`, `μ₁` has derivative `derivWithin μ₁ (Ici 0) 0` at `s = 0`. -/
theorem hasDerivWithinAt_zero (h : IsMonoGrowth μ₁ m₁) :
    HasDerivWithinAt μ₁ (derivWithin μ₁ (Ici 0) 0) (Ici 0) 0 :=
  (h.contDiffOn.differentiableOn one_ne_zero 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt

/-- At any `s > 0`, `μ₁` has `HasDerivAt μ₁ (deriv μ₁ s) s`. -/
theorem hasDerivAt_of_pos (h : IsMonoGrowth μ₁ m₁) {s : ℝ} (hs : 0 < s) :
    HasDerivAt μ₁ (deriv μ₁ s) s :=
  ((h.contDiffOn.differentiableOn one_ne_zero s hs.le).differentiableAt
    (Ici_mem_nhds hs)).hasDerivAt

/-- Strict monotonicity of `μ₁` on `[0, ∞)`. -/
theorem strictMonoOn (h : IsMonoGrowth μ₁ m₁) : StrictMonoOn μ₁ (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuousOn <| by
    simpa only [interior_Ici, mem_Ioi] using fun s hs ↦ h.deriv_pos hs

/-- Strict positivity `0 < μ₁ s` for `s > 0`. -/
theorem pos_of_pos (h : IsMonoGrowth μ₁ m₁) {s : ℝ} (hs : 0 < s) : 0 < μ₁ s := by
  rw [← h.apply_zero]; exact h.strictMonoOn (mem_Ici.mpr le_rfl) hs.le hs

/-- Nonnegativity `0 ≤ μ₁ s` for `s ≥ 0`. -/
theorem nonneg_of_nonneg (h : IsMonoGrowth μ₁ m₁) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ μ₁ s :=
  hs.eq_or_lt.elim (fun h0 ↦ h0 ▸ h.apply_zero.ge) (fun hp ↦ (h.pos_of_pos hp).le)

/-- Every value `μ₁ s` for `s ≥ 0` satisfies `μ₁ s < m₁`. -/
theorem lt_limit (h : IsMonoGrowth μ₁ m₁) {s : ℝ} (hs : 0 ≤ s) : μ₁ s < m₁ := by
  have hlt : μ₁ s < μ₁ (s + 1) := h.strictMonoOn hs (mem_Ici.mpr (by linarith)) (by linarith)
  have hle : μ₁ (s + 1) ≤ m₁ := le_of_tendsto_of_tendsto tendsto_const_nhds h.tendsto_atTop <|
    (eventually_ge_atTop (s + 1)).mono fun t ht ↦
      h.strictMonoOn.monotoneOn (mem_Ici.mpr (by linarith))
        (mem_Ici.mpr (hs.trans (by linarith))) ht
  exact hlt.trans_le hle

/-- Strict positivity `0 < m₁`. -/
theorem m₁_pos (h : IsMonoGrowth μ₁ m₁) : 0 < m₁ := by
  have h0 : μ₁ 0 < m₁ := h.lt_limit le_rfl; rwa [h.apply_zero] at h0

/-- For every `y ∈ [0, m₁)`, there exists a unique `s ≥ 0` such that `μ₁ s = y`. -/
theorem exists_unique_eq_of_mem_Ico (h : IsMonoGrowth μ₁ m₁) {y : ℝ} (hy0 : 0 ≤ y)
    (hym : y < m₁) : ∃! s : ℝ, 0 ≤ s ∧ μ₁ s = y := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · refine ⟨0, ⟨le_rfl, h.apply_zero⟩, fun s ⟨hs0, hseq⟩ ↦ ?_⟩
    by_contra hs_ne
    exact (h.pos_of_pos (lt_of_le_of_ne hs0 (Ne.symm hs_ne))).ne' hseq
  · obtain ⟨b, hb1, hyb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (h.tendsto_atTop (Ioi_mem_nhds hym))).exists
    have hcont : ContinuousOn μ₁ (Icc 0 b) := h.continuousOn.mono Icc_subset_Ici_self
    have hivt : y ∈ Icc (μ₁ 0) (μ₁ b) := by
      rw [h.apply_zero]; exact ⟨hy_pos.le, (mem_Ioi.mp hyb).le⟩
    obtain ⟨s, hs_mem, hseq⟩ := intermediate_value_Icc hb1.le hcont hivt
    exact ⟨s, ⟨hs_mem.1, hseq⟩, fun t ⟨ht0, hteq⟩ ↦
      h.strictMonoOn.injOn ht0 hs_mem.1 (hteq.trans hseq.symm)⟩

end IsMonoGrowth

/-- Hypothesis 2: `μ₂` is `C^1` on `[0, ∞)` with `μ₂ 0 = 0`, `μ₂(s) → 0`
as `s → +∞`, strictly increasing on `(0, s₂m)`, and strictly decreasing on `(s₂m, ∞)` for some
peak substrate concentration `s₂m > 0`. -/
def IsInhibitedGrowth (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  0 < s₂m ∧ ContDiffOn ℝ 1 μ₂ (Ici 0) ∧ μ₂ 0 = 0 ∧ Tendsto μ₂ atTop (𝓝 0) ∧
    (∀ s ∈ Ioo 0 s₂m, 0 < deriv μ₂ s) ∧ ∀ s > s₂m, deriv μ₂ s < 0

theorem isInhibitedGrowth_def (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    IsInhibitedGrowth μ₂ s₂m = (0 < s₂m ∧ ContDiffOn ℝ 1 μ₂ (Ici 0) ∧ μ₂ 0 = 0 ∧
      Tendsto μ₂ atTop (𝓝 0) ∧ (∀ s ∈ Ioo 0 s₂m, 0 < deriv μ₂ s) ∧
        ∀ s > s₂m, deriv μ₂ s < 0) := rfl

@[grind =]
theorem isInhibitedGrowth_iff {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    IsInhibitedGrowth μ₂ s₂m ↔ 0 < s₂m ∧ ContDiffOn ℝ 1 μ₂ (Ici 0) ∧ μ₂ 0 = 0 ∧
      Tendsto μ₂ atTop (𝓝 0) ∧ (∀ s ∈ Ioo 0 s₂m, 0 < deriv μ₂ s) ∧
        ∀ s > s₂m, deriv μ₂ s < 0 := Iff.rfl

namespace IsInhibitedGrowth

variable {μ₂ : ℝ → ℝ} {s₂m : ℝ}

theorem s₂m_pos (h : IsInhibitedGrowth μ₂ s₂m) : 0 < s₂m := h.1
theorem contDiffOn (h : IsInhibitedGrowth μ₂ s₂m) : ContDiffOn ℝ 1 μ₂ (Ici 0) := h.2.1
theorem apply_zero (h : IsInhibitedGrowth μ₂ s₂m) : μ₂ 0 = 0 := h.2.2.1
theorem tendsto_atTop (h : IsInhibitedGrowth μ₂ s₂m) : Tendsto μ₂ atTop (𝓝 0) := h.2.2.2.1
theorem deriv_pos_of_mem_Ioo (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : s ∈ Ioo 0 s₂m) :
    0 < deriv μ₂ s := h.2.2.2.2.1 s hs
theorem deriv_neg_of_gt (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : s₂m < s) :
    deriv μ₂ s < 0 := h.2.2.2.2.2 s hs
theorem continuousOn (h : IsInhibitedGrowth μ₂ s₂m) : ContinuousOn μ₂ (Ici 0) :=
  h.contDiffOn.continuousOn

/-- At any `s > 0`, `μ₂` has `HasDerivAt μ₂ (deriv μ₂ s) s`. -/
theorem hasDerivAt_of_pos (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt μ₂ (deriv μ₂ s) s :=
  ((h.contDiffOn.differentiableOn one_ne_zero s hs.le).differentiableAt
    (Ici_mem_nhds hs)).hasDerivAt

/-- Strict monotonicity of `μ₂` on `[0, s₂m]`. -/
theorem strictMonoOn_Icc (h : IsInhibitedGrowth μ₂ s₂m) : StrictMonoOn μ₂ (Icc 0 s₂m) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 s₂m) (h.continuousOn.mono Icc_subset_Ici_self) <| by
    simpa only [interior_Icc] using fun s hs ↦ h.deriv_pos_of_mem_Ioo hs

/-- Strict antitonicity of `μ₂` on `[s₂m, ∞)`. -/
theorem strictAntiOn_Ici (h : IsInhibitedGrowth μ₂ s₂m) : StrictAntiOn μ₂ (Ici s₂m) :=
  strictAntiOn_of_deriv_neg (convex_Ici s₂m)
    (h.continuousOn.mono (Ici_subset_Ici.mpr h.s₂m_pos.le)) <| by
      simpa only [interior_Ici, mem_Ioi] using fun s hs ↦ h.deriv_neg_of_gt hs

/-- Every value `μ₂ s` for `s ≥ 0` satisfies `μ₂ s ≤ μ₂ s₂m`. -/
theorem le_peak (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : 0 ≤ s) : μ₂ s ≤ μ₂ s₂m := by
  rcases le_total s s₂m with hle | hge
  · exact h.strictMonoOn_Icc.monotoneOn ⟨hs, hle⟩ (right_mem_Icc.mpr h.s₂m_pos.le) hle
  · exact h.strictAntiOn_Ici.antitoneOn (mem_Ici.mpr le_rfl) hge hge

/-- Every value `μ₂ s` for `s ≥ 0`, `s ≠ s₂m` satisfies `μ₂ s < μ₂ s₂m`. -/
theorem lt_peak_of_ne (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : 0 ≤ s) (hne : s ≠ s₂m) :
    μ₂ s < μ₂ s₂m := by
  rcases lt_trichotomy s s₂m with hlt | rfl | hgt
  · exact h.strictMonoOn_Icc ⟨hs, hlt.le⟩ (right_mem_Icc.mpr h.s₂m_pos.le) hlt
  · exact False.elim (hne rfl)
  · exact h.strictAntiOn_Ici (mem_Ici.mpr le_rfl) hgt.le hgt

/-- Strict positivity `0 < μ₂ s₂m` of the peak growth rate. -/
theorem peak_pos (h : IsInhibitedGrowth μ₂ s₂m) : 0 < μ₂ s₂m := by
  rw [← h.apply_zero]
  exact h.strictMonoOn_Icc (left_mem_Icc.mpr h.s₂m_pos.le)
    (right_mem_Icc.mpr h.s₂m_pos.le) h.s₂m_pos

/-- Vanishing of the derivative at the peak: `deriv μ₂ s₂m = 0`. -/
theorem deriv_peak_eq_zero (h : IsInhibitedGrowth μ₂ s₂m) : deriv μ₂ s₂m = 0 := by
  have hmax : IsLocalMax μ₂ s₂m :=
    Filter.mem_of_superset (Ioi_mem_nhds h.s₂m_pos) fun _ hs ↦ h.le_peak hs.le
  exact hmax.deriv_eq_zero

/-- Strict positivity `0 < μ₂ s` for all `s > 0`. -/
theorem pos_of_pos (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : 0 < s) : 0 < μ₂ s := by
  rcases le_or_gt s s₂m with hle | hgt
  · rw [← h.apply_zero]
    exact h.strictMonoOn_Icc (left_mem_Icc.mpr h.s₂m_pos.le) ⟨hs.le, hle⟩ hs
  · have h1 : μ₂ (s + 1) < μ₂ s :=
      h.strictAntiOn_Ici hgt.le (mem_Ici.mpr (by linarith)) (by linarith)
    have h0 : 0 ≤ μ₂ (s + 1) := le_of_tendsto_of_tendsto h.tendsto_atTop tendsto_const_nhds <|
      (eventually_ge_atTop (s + 1)).mono fun t ht ↦
        h.strictAntiOn_Ici.antitoneOn (mem_Ici.mpr (by linarith))
          (mem_Ici.mpr (by linarith [mem_Ici.mp ht])) ht
    exact h0.trans_lt h1

/-- Nonnegativity `0 ≤ μ₂ s` for all `s ≥ 0`. -/
theorem nonneg_of_nonneg (h : IsInhibitedGrowth μ₂ s₂m) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ μ₂ s :=
  hs.eq_or_lt.elim (fun h0 ↦ h0 ▸ h.apply_zero.ge) (fun hp ↦ (h.pos_of_pos hp).le)

/-- For every `y ∈ (0, μ₂ s₂m)`, `μ₂ s = y` admits a unique root in `(0, s₂m)` and a unique root
in `(s₂m, ∞)`. -/
theorem exists_unique_pair_of_mem_Ioo (h : IsInhibitedGrowth μ₂ s₂m) {y : ℝ} (hy0 : 0 < y)
    (hyp : y < μ₂ s₂m) :
    (∃! s : ℝ, s ∈ Ioo 0 s₂m ∧ μ₂ s = y) ∧ (∃! s : ℝ, s₂m < s ∧ μ₂ s = y) := by
  constructor
  · have hcont : ContinuousOn μ₂ (Icc 0 s₂m) := h.continuousOn.mono Icc_subset_Ici_self
    have hivt : y ∈ Icc (μ₂ 0) (μ₂ s₂m) := by rw [h.apply_zero]; exact ⟨hy0.le, hyp.le⟩
    obtain ⟨s, hs_mem, hseq⟩ := intermediate_value_Icc h.s₂m_pos.le hcont hivt
    have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun hs0 ↦ by
      rw [← hs0, h.apply_zero] at hseq; exact hy0.ne hseq
    have hs_lt : s < s₂m := lt_of_le_of_ne hs_mem.2 fun hsm ↦ by
      rw [hsm] at hseq; exact hyp.ne hseq.symm
    exact ⟨s, ⟨⟨hs_pos, hs_lt⟩, hseq⟩, fun t ⟨ht_mem, hteq⟩ ↦
      h.strictMonoOn_Icc.injOn ⟨ht_mem.1.le, ht_mem.2.le⟩ hs_mem (hteq.trans hseq.symm)⟩
  · obtain ⟨b, hb1, hby⟩ := ((eventually_gt_atTop s₂m).and
      (h.tendsto_atTop (Iio_mem_nhds hy0))).exists
    have hcont : ContinuousOn μ₂ (Icc s₂m b) :=
      h.continuousOn.mono fun t ht ↦ h.s₂m_pos.le.trans ht.1
    have hivt : y ∈ Icc (μ₂ b) (μ₂ s₂m) := ⟨(mem_Iio.mp hby).le, hyp.le⟩
    obtain ⟨s, hs_mem, hseq⟩ := intermediate_value_Icc' hb1.le hcont hivt
    have hs_gt : s₂m < s := lt_of_le_of_ne hs_mem.1 fun hsm ↦ by
      rw [← hsm] at hseq; exact hyp.ne hseq.symm
    exact ⟨s, ⟨hs_gt, hseq⟩, fun t ⟨ht_gt, hteq⟩ ↦
      h.strictAntiOn_Ici.injOn ht_gt.le hs_mem.1 (hteq.trans hseq.symm)⟩

end IsInhibitedGrowth

/-! ## 3. Concrete Monod and Haldane Kinetics and Tabulated Parameters -/

/-- Monod growth rate `\mu_1(s) = m_1 s / (k_{S_1} + s)`. -/
noncomputable def monodGrowth (m₁ kS₁ s : ℝ) : ℝ := m₁ * s / (kS₁ + s)
theorem monodGrowth_def (m₁ kS₁ s : ℝ) : monodGrowth m₁ kS₁ s = m₁ * s / (kS₁ + s) := rfl
@[simp] theorem monodGrowth_zero (m₁ kS₁ : ℝ) : monodGrowth m₁ kS₁ 0 = 0 := by
  simp [monodGrowth_def]

/-- Haldane growth rate `\mu_2(s) = m_2 s / (k_{S_2} + s + s^2 / k_I)`. -/
noncomputable def haldaneGrowth (m₂ kS₂ kI s : ℝ) : ℝ := m₂ * s / (kS₂ + s + s ^ 2 / kI)
theorem haldaneGrowth_def (m₂ kS₂ kI s : ℝ) :
    haldaneGrowth m₂ kS₂ kI s = m₂ * s / (kS₂ + s + s ^ 2 / kI) := rfl
@[simp] theorem haldaneGrowth_zero (m₂ kS₂ kI : ℝ) : haldaneGrowth m₂ kS₂ kI 0 = 0 := by
  simp [haldaneGrowth_def]

/-- Peak substrate concentration `s_2^m = \sqrt{k_{S_2} k_I}` of the Haldane growth rate. -/
noncomputable def haldanePeak (kS₂ kI : ℝ) : ℝ := Real.sqrt (kS₂ * kI)
theorem haldanePeak_def (kS₂ kI : ℝ) : haldanePeak kS₂ kI = Real.sqrt (kS₂ * kI) := rfl
theorem haldanePeak_pos {kS₂ kI : ℝ} (hkS₂ : 0 < kS₂) (hkI : 0 < kI) :
    0 < haldanePeak kS₂ kI := Real.sqrt_pos.mpr (mul_pos hkS₂ hkI)
theorem haldanePeak_sq {kS₂ kI : ℝ} (hkS₂ : 0 ≤ kS₂) (hkI : 0 ≤ kI) :
    haldanePeak kS₂ kI ^ 2 = kS₂ * kI := Real.sq_sqrt (mul_nonneg hkS₂ hkI)

/-- Every Monod growth function with `m₁, kS₁ > 0` satisfies `IsMonoGrowth`. -/
theorem isMonoGrowth_monodGrowth {m₁ kS₁ : ℝ} (hm₁ : 0 < m₁) (hkS₁ : 0 < kS₁) :
    IsMonoGrowth (monodGrowth m₁ kS₁) m₁ := by
  have hcont : ContDiffOn ℝ 1 (monodGrowth m₁ kS₁) (Ici 0) :=
    (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
      fun s hs ↦ by linarith [mem_Ici.mp hs]
  have hlim : Tendsto (monodGrowth m₁ kS₁) atTop (𝓝 m₁) := by
    have hdiv : Tendsto (fun s : ℝ ↦ m₁ / (kS₁ / s + 1)) atTop (𝓝 (m₁ / (0 + 1))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_add, div_one] at hdiv
    refine hdiv.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun s hs ↦ ?_)
    rw [monodGrowth_def]; field_simp [hs.ne']
  refine ⟨hcont, monodGrowth_zero m₁ kS₁, hlim, fun s hs ↦ ?_⟩
  have hden : kS₁ + s ≠ 0 := by linarith
  have hd : HasDerivAt (monodGrowth m₁ kS₁) (m₁ * kS₁ / (kS₁ + s) ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ m₁ * x) m₁ s := by
      simpa using (hasDerivAt_id' s).const_mul m₁
    refine ((h1.div ((hasDerivAt_id' s).const_add kS₁) hden).congr_deriv ?_)
    field_simp [hden]; ring
  rw [hd.deriv]; positivity

/-- Every Haldane growth function with `m₂, kS₂, kI > 0` satisfies `IsInhibitedGrowth`. -/
theorem isInhibitedGrowth_haldaneGrowth {m₂ kS₂ kI : ℝ} (hm₂ : 0 < m₂) (hkS₂ : 0 < kS₂)
    (hkI : 0 < kI) :
    IsInhibitedGrowth (haldaneGrowth m₂ kS₂ kI) (haldanePeak kS₂ kI) := by
  have hcont : ContDiffOn ℝ 1 (haldaneGrowth m₂ kS₂ kI) (Ici 0) :=
    (contDiffOn_const.mul contDiffOn_id).div
      ((contDiffOn_const.add contDiffOn_id).add ((contDiffOn_id.pow 2).div_const kI))
      fun s hs ↦ by have hs0 : 0 ≤ s := mem_Ici.mp hs; positivity
  have hlim : Tendsto (haldaneGrowth m₂ kS₂ kI) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ ↦ m₂ * kI / s) atTop (𝓝 0))
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun s hs ↦ by
        rw [haldaneGrowth_def]; positivity)
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun s hs ↦ ?_)
    rw [haldaneGrowth_def]
    calc m₂ * s / (kS₂ + s + s ^ 2 / kI)
      _ ≤ m₂ * s / (s ^ 2 / kI) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hkS₂, hs])
      _ = m₂ * kI / s := by field_simp [hs.ne', hkI.ne']
  have hderiv : ∀ s > (0 : ℝ), HasDerivAt (haldaneGrowth m₂ kS₂ kI)
      (m₂ * (kS₂ - s ^ 2 / kI) / (kS₂ + s + s ^ 2 / kI) ^ 2) s := fun s hs ↦ by
    have hden_pos : 0 < kS₂ + s + s ^ 2 / kI := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ m₂ * x) m₂ s := by
      simpa using (hasDerivAt_id' s).const_mul m₂
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / kI) ((2 * s) / kI) s := by
      simpa only [pow_one] using ((hasDerivAt_pow 2 s).div_const kI).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun x : ℝ ↦ kS₂ + x + x ^ 2 / kI) (1 + 2 * s / kI) s :=
      ((hasDerivAt_id' s).const_add kS₂).add hsq
    refine (h1.div hden_d hden_pos.ne').congr_deriv ?_
    change (m₂ * (kS₂ + s + s ^ 2 / kI) - m₂ * s * (1 + 2 * s / kI)) /
      (kS₂ + s + s ^ 2 / kI) ^ 2 = _
    field_simp [hden_pos.ne', hkI.ne']; ring
  have hsq_peak : haldanePeak kS₂ kI ^ 2 = kS₂ * kI := haldanePeak_sq hkS₂.le hkI.le
  refine ⟨haldanePeak_pos hkS₂ hkI, hcont, haldaneGrowth_zero m₂ kS₂ kI, hlim,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [(hderiv s hs.1).deriv]
    have hs_sq : s ^ 2 < kS₂ * kI :=
      (sq_lt_sq' (by linarith [hs.1, haldanePeak_pos hkS₂ hkI]) hs.2).trans_eq hsq_peak
    have hnum : 0 < kS₂ - s ^ 2 / kI := sub_pos.mpr ((div_lt_iff₀ hkI).mpr hs_sq)
    have hden : 0 < kS₂ + s + s ^ 2 / kI := by have hs0 := hs.1; positivity
    exact div_pos (mul_pos hm₂ hnum) (sq_pos_of_pos hden)
  · have hs_pos : 0 < s := (haldanePeak_pos hkS₂ hkI).trans hs
    rw [(hderiv s hs_pos).deriv]
    have hs_sq : kS₂ * kI < s ^ 2 :=
      hsq_peak.symm.trans_lt (sq_lt_sq' (by linarith [haldanePeak_pos hkS₂ hkI, hs]) hs)
    have hnum : kS₂ - s ^ 2 / kI < 0 := sub_neg.mpr ((lt_div_iff₀ hkI).mpr hs_sq)
    have hden : 0 < (kS₂ + s + s ^ 2 / kI) ^ 2 := sq_pos_of_pos (by positivity)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm₂ hnum) hden

/-- Tabulated stoichiometric coefficients (`\label{TabParamVal}`: `k₁=42.14`, `k₂=116.5`,
`k₃=268`). -/
noncomputable def tabStoich : StoichCoeffs where
  k₁ := 4214 / 100
  k₂ := 1165 / 10
  k₃ := 268
  k₁_pos := by norm_num
  k₂_pos := by norm_num
  k₃_pos := by norm_num

/-- Tabulated Monod growth rate `\mu_1` with `m₁ = 0.6`, `k_{S_1} = 7.1`. -/
noncomputable def tabMonod06 : ℝ → ℝ := monodGrowth (6 / 10) (71 / 10)
/-- Tabulated Monod growth rate `\mu_1` with `m₁ = 0.3`, `k_{S_1} = 7.1`. -/
noncomputable def tabMonod03 : ℝ → ℝ := monodGrowth (3 / 10) (71 / 10)
/-- Tabulated Haldane growth rate `\mu_2` with `m₂ = 0.74`, `k_{S_2} = 9.28`, `k_I = 256`. -/
noncomputable def tabHaldane : ℝ → ℝ := haldaneGrowth (74 / 100) (928 / 100) 256
/-- Tabulated Haldane peak `s_2^m = \sqrt{9.28 \cdot 256}`. -/
noncomputable def tabHaldanePeak : ℝ := haldanePeak (928 / 100) 256

theorem tabMonod06_def : tabMonod06 = monodGrowth (6 / 10) (71 / 10) := rfl
theorem tabMonod03_def : tabMonod03 = monodGrowth (3 / 10) (71 / 10) := rfl
theorem tabHaldane_def : tabHaldane = haldaneGrowth (74 / 100) (928 / 100) 256 := rfl
theorem tabHaldanePeak_def : tabHaldanePeak = haldanePeak (928 / 100) 256 := rfl

theorem tabMonod06_isMono : IsMonoGrowth tabMonod06 (6 / 10) :=
  isMonoGrowth_monodGrowth (by norm_num) (by norm_num)
theorem tabMonod03_isMono : IsMonoGrowth tabMonod03 (3 / 10) :=
  isMonoGrowth_monodGrowth (by norm_num) (by norm_num)
theorem tabHaldane_isInhibited : IsInhibitedGrowth tabHaldane tabHaldanePeak :=
  isInhibitedGrowth_haldaneGrowth (by norm_num) (by norm_num) (by norm_num)

/-! ## 4. Canonical Euclidean State Spaces and Coordinate API -/

/-- Canonical 8-dimensional Euclidean state space `ℝ⁸` for the serial and cascade systems. -/
abbrev State8 := EuclideanSpace ℝ (Fin 8)

/-- Canonical 4-dimensional Euclidean state space `ℝ⁴` for the single-chemostat and reduced
systems. -/
abbrev State4 := EuclideanSpace ℝ (Fin 4)

/-- Construct a vector in `State8` from its 8 real coordinates. -/
noncomputable def mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) : State8 :=
  WithLp.toLp 2 fun i : Fin 8 ↦ match i with
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
    | 4 => a₄ | 5 => a₅ | 6 => a₆ | 7 => a₇

/-- Construct a vector in `State4` from its 4 real coordinates. -/
noncomputable def mkState4 (a₀ a₁ a₂ a₃ : ℝ) : State4 :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

theorem mkState8_def (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ = WithLp.toLp 2 (fun i : Fin 8 ↦ match i with
      | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
      | 4 => a₄ | 5 => a₅ | 6 => a₆ | 7 => a₇) := rfl

theorem mkState4_def (a₀ a₁ a₂ a₃ : ℝ) :
    mkState4 a₀ a₁ a₂ a₃ = WithLp.toLp 2 (fun i : Fin 4 ↦ match i with
      | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃) := rfl

/-- First-chemostat organic substrate `S₁¹` (`ξ.ofLp 0`). -/
def s11 (ξ : State8) : ℝ := ξ.ofLp 0
/-- First-chemostat acidogenic biomass `X₁¹` (`ξ.ofLp 1`). -/
def x11 (ξ : State8) : ℝ := ξ.ofLp 1
/-- First-chemostat VFA substrate `S₂¹` (`ξ.ofLp 2`). -/
def s21 (ξ : State8) : ℝ := ξ.ofLp 2
/-- First-chemostat methanogenic biomass `X₂¹` (`ξ.ofLp 3`). -/
def x21 (ξ : State8) : ℝ := ξ.ofLp 3
/-- Second-chemostat organic substrate `S₁²` (`ξ.ofLp 4`). -/
def s12 (ξ : State8) : ℝ := ξ.ofLp 4
/-- Second-chemostat acidogenic biomass `X₁²` (`ξ.ofLp 5`). -/
def x12 (ξ : State8) : ℝ := ξ.ofLp 5
/-- Second-chemostat VFA substrate `S₂²` (`ξ.ofLp 6`). -/
def s22 (ξ : State8) : ℝ := ξ.ofLp 6
/-- Second-chemostat methanogenic biomass `X₂²` (`ξ.ofLp 7`). -/
def x22 (ξ : State8) : ℝ := ξ.ofLp 7

theorem s11_def (ξ : State8) : s11 ξ = ξ.ofLp 0 := rfl
theorem x11_def (ξ : State8) : x11 ξ = ξ.ofLp 1 := rfl
theorem s21_def (ξ : State8) : s21 ξ = ξ.ofLp 2 := rfl
theorem x21_def (ξ : State8) : x21 ξ = ξ.ofLp 3 := rfl
theorem s12_def (ξ : State8) : s12 ξ = ξ.ofLp 4 := rfl
theorem x12_def (ξ : State8) : x12 ξ = ξ.ofLp 5 := rfl
theorem s22_def (ξ : State8) : s22 ξ = ξ.ofLp 6 := rfl
theorem x22_def (ξ : State8) : x22 ξ = ξ.ofLp 7 := rfl

@[simp] theorem s11_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    s11 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₀ := rfl
@[simp] theorem x11_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    x11 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₁ := rfl
@[simp] theorem s21_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    s21 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₂ := rfl
@[simp] theorem x21_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    x21 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₃ := rfl
@[simp] theorem s12_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    s12 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₄ := rfl
@[simp] theorem x12_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    x12 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₅ := rfl
@[simp] theorem s22_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    s22 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₆ := rfl
@[simp] theorem x22_mkState8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    x22 (mkState8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = a₇ := rfl

@[simp] theorem s11_zero : s11 0 = 0 := rfl
@[simp] theorem x11_zero : x11 0 = 0 := rfl
@[simp] theorem s21_zero : s21 0 = 0 := rfl
@[simp] theorem x21_zero : x21 0 = 0 := rfl
@[simp] theorem s12_zero : s12 0 = 0 := rfl
@[simp] theorem x12_zero : x12 0 = 0 := rfl
@[simp] theorem s22_zero : s22 0 = 0 := rfl
@[simp] theorem x22_zero : x22 0 = 0 := rfl

@[simp] theorem s11_add (ξ η : State8) : s11 (ξ + η) = s11 ξ + s11 η := rfl
@[simp] theorem x11_add (ξ η : State8) : x11 (ξ + η) = x11 ξ + x11 η := rfl
@[simp] theorem s21_add (ξ η : State8) : s21 (ξ + η) = s21 ξ + s21 η := rfl
@[simp] theorem x21_add (ξ η : State8) : x21 (ξ + η) = x21 ξ + x21 η := rfl
@[simp] theorem s12_add (ξ η : State8) : s12 (ξ + η) = s12 ξ + s12 η := rfl
@[simp] theorem x12_add (ξ η : State8) : x12 (ξ + η) = x12 ξ + x12 η := rfl
@[simp] theorem s22_add (ξ η : State8) : s22 (ξ + η) = s22 ξ + s22 η := rfl
@[simp] theorem x22_add (ξ η : State8) : x22 (ξ + η) = x22 ξ + x22 η := rfl

@[simp] theorem s11_sub (ξ η : State8) : s11 (ξ - η) = s11 ξ - s11 η := rfl
@[simp] theorem x11_sub (ξ η : State8) : x11 (ξ - η) = x11 ξ - x11 η := rfl
@[simp] theorem s21_sub (ξ η : State8) : s21 (ξ - η) = s21 ξ - s21 η := rfl
@[simp] theorem x21_sub (ξ η : State8) : x21 (ξ - η) = x21 ξ - x21 η := rfl
@[simp] theorem s12_sub (ξ η : State8) : s12 (ξ - η) = s12 ξ - s12 η := rfl
@[simp] theorem x12_sub (ξ η : State8) : x12 (ξ - η) = x12 ξ - x12 η := rfl
@[simp] theorem s22_sub (ξ η : State8) : s22 (ξ - η) = s22 ξ - s22 η := rfl
@[simp] theorem x22_sub (ξ η : State8) : x22 (ξ - η) = x22 ξ - x22 η := rfl

@[simp] theorem s11_smul (c : ℝ) (ξ : State8) : s11 (c • ξ) = c * s11 ξ := rfl
@[simp] theorem x11_smul (c : ℝ) (ξ : State8) : x11 (c • ξ) = c * x11 ξ := rfl
@[simp] theorem s21_smul (c : ℝ) (ξ : State8) : s21 (c • ξ) = c * s21 ξ := rfl
@[simp] theorem x21_smul (c : ℝ) (ξ : State8) : x21 (c • ξ) = c * x21 ξ := rfl
@[simp] theorem s12_smul (c : ℝ) (ξ : State8) : s12 (c • ξ) = c * s12 ξ := rfl
@[simp] theorem x12_smul (c : ℝ) (ξ : State8) : x12 (c • ξ) = c * x12 ξ := rfl
@[simp] theorem s22_smul (c : ℝ) (ξ : State8) : s22 (c • ξ) = c * s22 ξ := rfl
@[simp] theorem x22_smul (c : ℝ) (ξ : State8) : x22 (c • ξ) = c * x22 ξ := rfl

/-- Coordinatewise extensionality for `State8`. -/
theorem state8_ext {ξ η : State8}
    (h0 : s11 ξ = s11 η) (h1 : x11 ξ = x11 η) (h2 : s21 ξ = s21 η) (h3 : x21 ξ = x21 η)
    (h4 : s12 ξ = s12 η) (h5 : x12 ξ = x12 η) (h6 : s22 ξ = s22 η) (h7 : x22 ξ = x22 η) :
    ξ = η := by
  ext i; fin_cases i <;> assumption

theorem state8_ext_iff {ξ η : State8} :
    ξ = η ↔ s11 ξ = s11 η ∧ x11 ξ = x11 η ∧ s21 ξ = s21 η ∧ x21 ξ = x21 η ∧
      s12 ξ = s12 η ∧ x12 ξ = x12 η ∧ s22 ξ = s22 η ∧ x22 ξ = x22 η :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ↦ state8_ext h0 h1 h2 h3 h4 h5 h6 h7⟩

@[simp] theorem mkState8_eta (ξ : State8) :
    mkState8 (s11 ξ) (x11 ξ) (s21 ξ) (x21 ξ) (s12 ξ) (x12 ξ) (s22 ξ) (x22 ξ) = ξ :=
  state8_ext rfl rfl rfl rfl rfl rfl rfl rfl

/-- First-chemostat acidogenic biomass `X₁¹` (`x.ofLp 0`). -/
def x11R (x : State4) : ℝ := x.ofLp 0
/-- First-chemostat methanogenic biomass `X₂¹` (`x.ofLp 1`). -/
def x21R (x : State4) : ℝ := x.ofLp 1
/-- Second-chemostat acidogenic biomass `X₁²` (`x.ofLp 2`). -/
def x12R (x : State4) : ℝ := x.ofLp 2
/-- Second-chemostat methanogenic biomass `X₂²` (`x.ofLp 3`). -/
def x22R (x : State4) : ℝ := x.ofLp 3

theorem x11R_def (x : State4) : x11R x = x.ofLp 0 := rfl
theorem x21R_def (x : State4) : x21R x = x.ofLp 1 := rfl
theorem x12R_def (x : State4) : x12R x = x.ofLp 2 := rfl
theorem x22R_def (x : State4) : x22R x = x.ofLp 3 := rfl

@[simp] theorem x11R_mkState4 (a₀ a₁ a₂ a₃ : ℝ) : x11R (mkState4 a₀ a₁ a₂ a₃) = a₀ := rfl
@[simp] theorem x21R_mkState4 (a₀ a₁ a₂ a₃ : ℝ) : x21R (mkState4 a₀ a₁ a₂ a₃) = a₁ := rfl
@[simp] theorem x12R_mkState4 (a₀ a₁ a₂ a₃ : ℝ) : x12R (mkState4 a₀ a₁ a₂ a₃) = a₂ := rfl
@[simp] theorem x22R_mkState4 (a₀ a₁ a₂ a₃ : ℝ) : x22R (mkState4 a₀ a₁ a₂ a₃) = a₃ := rfl

@[simp] theorem x11R_zero : x11R 0 = 0 := rfl
@[simp] theorem x21R_zero : x21R 0 = 0 := rfl
@[simp] theorem x12R_zero : x12R 0 = 0 := rfl
@[simp] theorem x22R_zero : x22R 0 = 0 := rfl

@[simp] theorem x11R_add (x y : State4) : x11R (x + y) = x11R x + x11R y := rfl
@[simp] theorem x21R_add (x y : State4) : x21R (x + y) = x21R x + x21R y := rfl
@[simp] theorem x12R_add (x y : State4) : x12R (x + y) = x12R x + x12R y := rfl
@[simp] theorem x22R_add (x y : State4) : x22R (x + y) = x22R x + x22R y := rfl

@[simp] theorem x11R_sub (x y : State4) : x11R (x - y) = x11R x - x11R y := rfl
@[simp] theorem x21R_sub (x y : State4) : x21R (x - y) = x21R x - x21R y := rfl
@[simp] theorem x12R_sub (x y : State4) : x12R (x - y) = x12R x - x12R y := rfl
@[simp] theorem x22R_sub (x y : State4) : x22R (x - y) = x22R x - x22R y := rfl

@[simp] theorem x11R_smul (c : ℝ) (x : State4) : x11R (c • x) = c * x11R x := rfl
@[simp] theorem x21R_smul (c : ℝ) (x : State4) : x21R (c • x) = c * x21R x := rfl
@[simp] theorem x12R_smul (c : ℝ) (x : State4) : x12R (c • x) = c * x12R x := rfl
@[simp] theorem x22R_smul (c : ℝ) (x : State4) : x22R (c • x) = c * x22R x := rfl

/-- Coordinatewise extensionality for `State4`. -/
theorem state4_ext {x y : State4} (h0 : x11R x = x11R y) (h1 : x21R x = x21R y)
    (h2 : x12R x = x12R y) (h3 : x22R x = x22R y) : x = y := by
  ext i; fin_cases i <;> assumption

theorem state4_ext_iff {x y : State4} :
    x = y ↔ x11R x = x11R y ∧ x21R x = x21R y ∧ x12R x = x12R y ∧ x22R x = x22R y :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h0, h1, h2, h3⟩ ↦ state4_ext h0 h1 h2 h3⟩

@[simp] theorem mkState4_eta (x : State4) :
    mkState4 (x11R x) (x21R x) (x12R x) (x22R x) = x :=
  state4_ext rfl rfl rfl rfl

/-! ## 5. AM2 Vector Fields, Cascade Conjugacy, Invariant Domains, and Lifting -/

/-- Single-chemostat 4D AM2 vector field in coordinates `(S₁, X₁, S₂, X₂)`. -/
noncomputable def am2SingleField (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : State4 :=
  mkState4
    (D * (s1In - x.ofLp 0) - sc.k₁ * μ₁ (x.ofLp 0) * x.ofLp 1)
    ((μ₁ (x.ofLp 0) - α * D) * x.ofLp 1)
    (D * (s2In - x.ofLp 2) + sc.k₂ * μ₁ (x.ofLp 0) * x.ofLp 1 - sc.k₃ * μ₂ (x.ofLp 2) * x.ofLp 3)
    ((μ₂ (x.ofLp 2) - α * D) * x.ofLp 3)

theorem am2SingleField_def (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    am2SingleField sc D α s1In s2In μ₁ μ₂ x =
      mkState4 (D * (s1In - x.ofLp 0) - sc.k₁ * μ₁ (x.ofLp 0) * x.ofLp 1)
        ((μ₁ (x.ofLp 0) - α * D) * x.ofLp 1)
        (D * (s2In - x.ofLp 2) + sc.k₂ * μ₁ (x.ofLp 0) * x.ofLp 1 -
          sc.k₃ * μ₂ (x.ofLp 2) * x.ofLp 3)
        ((μ₂ (x.ofLp 2) - α * D) * x.ofLp 3) := rfl

@[simp] theorem x11R_am2SingleField (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x11R (am2SingleField sc D α s1In s2In μ₁ μ₂ x) =
      D * (s1In - x.ofLp 0) - sc.k₁ * μ₁ (x.ofLp 0) * x.ofLp 1 := rfl
@[simp] theorem x21R_am2SingleField (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x21R (am2SingleField sc D α s1In s2In μ₁ μ₂ x) =
      (μ₁ (x.ofLp 0) - α * D) * x.ofLp 1 := rfl
@[simp] theorem x12R_am2SingleField (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x12R (am2SingleField sc D α s1In s2In μ₁ μ₂ x) =
      D * (s2In - x.ofLp 2) + sc.k₂ * μ₁ (x.ofLp 0) * x.ofLp 1 -
        sc.k₃ * μ₂ (x.ofLp 2) * x.ofLp 3 := rfl
@[simp] theorem x22R_am2SingleField (sc : StoichCoeffs) (D α s1In s2In : ℝ)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x22R (am2SingleField sc D α s1In s2In μ₁ μ₂ x) =
      (μ₂ (x.ofLp 2) - α * D) * x.ofLp 3 := rfl

/-- Serial two-chemostat 8D AM2 vector field in coordinates
`ξ = (S₁¹, X₁¹, S₂¹, X₂¹, S₁², X₁², S₂², X₂²)`. -/
noncomputable def am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) : State8 :=
  mkState8
    (op.D₁ * (op.s1In - s11 ξ) - sc.k₁ * μ₁ (s11 ξ) * x11 ξ)
    ((μ₁ (s11 ξ) - op.D₁) * x11 ξ)
    (op.D₁ * (op.s2In - s21 ξ) + sc.k₂ * μ₁ (s11 ξ) * x11 ξ - sc.k₃ * μ₂ (s21 ξ) * x21 ξ)
    ((μ₂ (s21 ξ) - op.D₁) * x21 ξ)
    (op.D₂ * (s11 ξ - s12 ξ) - sc.k₁ * μ₁ (s12 ξ) * x12 ξ)
    (op.D₂ * (x11 ξ - x12 ξ) + μ₁ (s12 ξ) * x12 ξ)
    (op.D₂ * (s21 ξ - s22 ξ) + sc.k₂ * μ₁ (s12 ξ) * x12 ξ - sc.k₃ * μ₂ (s22 ξ) * x22 ξ)
    (op.D₂ * (x21 ξ - x22 ξ) + μ₂ (s22 ξ) * x22 ξ)

theorem am2SerialField_def (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    am2SerialField sc op μ₁ μ₂ ξ = mkState8
      (op.D₁ * (op.s1In - s11 ξ) - sc.k₁ * μ₁ (s11 ξ) * x11 ξ) ((μ₁ (s11 ξ) - op.D₁) * x11 ξ)
      (op.D₁ * (op.s2In - s21 ξ) + sc.k₂ * μ₁ (s11 ξ) * x11 ξ - sc.k₃ * μ₂ (s21 ξ) * x21 ξ)
      ((μ₂ (s21 ξ) - op.D₁) * x21 ξ)
      (op.D₂ * (s11 ξ - s12 ξ) - sc.k₁ * μ₁ (s12 ξ) * x12 ξ)
      (op.D₂ * (x11 ξ - x12 ξ) + μ₁ (s12 ξ) * x12 ξ)
      (op.D₂ * (s21 ξ - s22 ξ) + sc.k₂ * μ₁ (s12 ξ) * x12 ξ - sc.k₃ * μ₂ (s22 ξ) * x22 ξ)
      (op.D₂ * (x21 ξ - x22 ξ) + μ₂ (s22 ξ) * x22 ξ) := rfl

@[simp] theorem s11_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    s11 (am2SerialField sc op μ₁ μ₂ ξ) =
      op.D₁ * (op.s1In - s11 ξ) - sc.k₁ * μ₁ (s11 ξ) * x11 ξ := rfl
@[simp] theorem x11_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    x11 (am2SerialField sc op μ₁ μ₂ ξ) = (μ₁ (s11 ξ) - op.D₁) * x11 ξ := rfl
@[simp] theorem s21_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    s21 (am2SerialField sc op μ₁ μ₂ ξ) =
      op.D₁ * (op.s2In - s21 ξ) + sc.k₂ * μ₁ (s11 ξ) * x11 ξ - sc.k₃ * μ₂ (s21 ξ) * x21 ξ := rfl
@[simp] theorem x21_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    x21 (am2SerialField sc op μ₁ μ₂ ξ) = (μ₂ (s21 ξ) - op.D₁) * x21 ξ := rfl
@[simp] theorem s12_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    s12 (am2SerialField sc op μ₁ μ₂ ξ) =
      op.D₂ * (s11 ξ - s12 ξ) - sc.k₁ * μ₁ (s12 ξ) * x12 ξ := rfl
@[simp] theorem x12_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    x12 (am2SerialField sc op μ₁ μ₂ ξ) = op.D₂ * (x11 ξ - x12 ξ) + μ₁ (s12 ξ) * x12 ξ := rfl
@[simp] theorem s22_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    s22 (am2SerialField sc op μ₁ μ₂ ξ) =
      op.D₂ * (s21 ξ - s22 ξ) + sc.k₂ * μ₁ (s12 ξ) * x12 ξ - sc.k₃ * μ₂ (s22 ξ) * x22 ξ := rfl
@[simp] theorem x22_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    x22 (am2SerialField sc op μ₁ μ₂ ξ) = op.D₂ * (x21 ξ - x22 ξ) + μ₂ (s22 ξ) * x22 ξ := rfl

/-- Cascade-transformed 8D AM2 vector field in coordinates
`(Z₁¹, Z₂¹, Z₁², Z₂², X₁¹, X₂¹, X₁², X₂²)`. -/
noncomputable def am2CascadeField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (η : State8) : State8 :=
  mkState8
    (op.D₁ * (op.s1In - s11 η)) (op.D₁ * (op.s2In - x11 η))
    (op.D₂ * (s11 η - s21 η)) (op.D₂ * (x11 η - x21 η))
    ((μ₁ (s11 η - sc.k₁ * s12 η) - op.D₁) * s12 η)
    ((μ₂ (x11 η + sc.k₂ * s12 η - sc.k₃ * x12 η) - op.D₁) * x12 η)
    (op.D₂ * (s12 η - s22 η) + μ₁ (s21 η - sc.k₁ * s22 η) * s22 η)
    (op.D₂ * (x12 η - x22 η) + μ₂ (x21 η + sc.k₂ * s22 η - sc.k₃ * x22 η) * x22 η)

theorem am2CascadeField_def (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (η : State8) :
    am2CascadeField sc op μ₁ μ₂ η = mkState8
      (op.D₁ * (op.s1In - s11 η)) (op.D₁ * (op.s2In - x11 η))
      (op.D₂ * (s11 η - s21 η)) (op.D₂ * (x11 η - x21 η))
      ((μ₁ (s11 η - sc.k₁ * s12 η) - op.D₁) * s12 η)
      ((μ₂ (x11 η + sc.k₂ * s12 η - sc.k₃ * x12 η) - op.D₁) * x12 η)
      (op.D₂ * (s12 η - s22 η) + μ₁ (s21 η - sc.k₁ * s22 η) * s22 η)
      (op.D₂ * (x12 η - x22 η) + μ₂ (x21 η + sc.k₂ * s22 η - sc.k₃ * x22 η) * x22 η) := rfl

/-- Continuous linear equivalence transforming `(S₁¹, X₁¹, S₂¹, X₂¹, S₁², X₁², S₂², X₂²)` to
cascade coordinates `(Z₁¹, Z₂¹, Z₁², Z₂², X₁¹, X₂¹, X₁², X₂²)` where
`Z₁ⁱ = S₁ⁱ + k₁ X₁ⁱ` and `Z₂ⁱ = S₂ⁱ + k₃ X₂ⁱ - k₂ X₁ⁱ`. -/
noncomputable def cascadeTransformCLE (sc : StoichCoeffs) : State8 ≃L[ℝ] State8 :=
  ({ toFun := fun ξ ↦ mkState8
      (s11 ξ + sc.k₁ * x11 ξ) (s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ)
      (s12 ξ + sc.k₁ * x12 ξ) (s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ)
      (x11 ξ) (x21 ξ) (x12 ξ) (x22 ξ)
     invFun := fun η ↦ mkState8
      (s11 η - sc.k₁ * s12 η) (s12 η) (x11 η + sc.k₂ * s12 η - sc.k₃ * x12 η) (x12 η)
      (s21 η - sc.k₁ * s22 η) (s22 η) (x21 η + sc.k₂ * s22 η - sc.k₃ * x22 η) (x22 η)
     map_add' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring
     map_smul' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring
     left_inv := fun _ ↦ by apply state8_ext <;> simp
     right_inv := fun _ ↦ by apply state8_ext <;> simp } :
    State8 ≃ₗ[ℝ] State8).toContinuousLinearEquiv

@[simp]
theorem cascadeTransformCLE_apply (sc : StoichCoeffs) (ξ : State8) :
    cascadeTransformCLE sc ξ = mkState8
      (s11 ξ + sc.k₁ * x11 ξ) (s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ)
      (s12 ξ + sc.k₁ * x12 ξ) (s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ)
      (x11 ξ) (x21 ξ) (x12 ξ) (x22 ξ) := rfl

@[simp]
theorem cascadeTransformCLE_symm_apply (sc : StoichCoeffs) (η : State8) :
    (cascadeTransformCLE sc).symm η = mkState8
      (s11 η - sc.k₁ * s12 η) (s12 η) (x11 η + sc.k₂ * s12 η - sc.k₃ * x12 η) (x12 η)
      (s21 η - sc.k₁ * s22 η) (s22 η) (x21 η + sc.k₂ * s22 η - sc.k₃ * x22 η) (x22 η) := rfl

/-- `cascadeTransformCLE` conjugates `am2SerialField` to `am2CascadeField`. -/
theorem cascadeTransformCLE_conjugates_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    am2CascadeField sc op μ₁ μ₂ (cascadeTransformCLE sc ξ) =
      cascadeTransformCLE sc (am2SerialField sc op μ₁ μ₂ ξ) := by
  have hs1 : s11 (cascadeTransformCLE sc ξ) - sc.k₁ * s12 (cascadeTransformCLE sc ξ) = s11 ξ := by
    simp
  have hs2 : x11 (cascadeTransformCLE sc ξ) + sc.k₂ * s12 (cascadeTransformCLE sc ξ) -
      sc.k₃ * x12 (cascadeTransformCLE sc ξ) = s21 ξ := by
    simp
  have hs3 : s21 (cascadeTransformCLE sc ξ) - sc.k₁ * s22 (cascadeTransformCLE sc ξ) = s12 ξ := by
    simp
  have hs4 : x21 (cascadeTransformCLE sc ξ) + sc.k₂ * s22 (cascadeTransformCLE sc ξ) -
      sc.k₃ * x22 (cascadeTransformCLE sc ξ) = s22 ξ := by
    simp
  rw [am2CascadeField_def, hs1, hs2, hs3, hs4]
  apply state8_ext <;> simp <;> ring

/-- Reduced 4D AM2 vector field in coordinates `(X₁¹, X₂¹, X₁², X₂²)`. -/
noncomputable def am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : State4 :=
  mkState4
    ((μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x)
    ((μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x)
    (op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x)
    (op.D₂ * (x21R x - x22R x) + μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x)

theorem am2ReducedField_def (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    am2ReducedField sc op μ₁ μ₂ x = mkState4
      ((μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x)
      ((μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x)
      (op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x)
      (op.D₂ * (x21R x - x22R x) +
        μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x) := rfl

@[simp] theorem x11R_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x11R (am2ReducedField sc op μ₁ μ₂ x) =
      (μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x := rfl
@[simp] theorem x21R_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x21R (am2ReducedField sc op μ₁ μ₂ x) =
      (μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x := rfl
@[simp] theorem x12R_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x12R (am2ReducedField sc op μ₁ μ₂ x) =
      op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x := rfl
@[simp] theorem x22R_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    x22R (am2ReducedField sc op μ₁ μ₂ x) =
      op.D₂ * (x21R x - x22R x) +
        μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x := rfl

private theorem norm_le_of_coord_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hx : ∀ i : Fin n, |x.ofLp i| ≤ C) : ‖x‖ ≤ Real.sqrt n * C := by
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, x.ofLp i ^ 2
    _ ≤ ∑ _i : Fin n, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (x.ofLp i)]
        exact sq_le_sq' (by linarith [abs_nonneg (x.ofLp i), hx i]) (hx i)
    _ = (Real.sqrt n * C) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Positively invariant attracting manifold `Ω ⊆ ℝ₊⁸` for `am2SerialField`. -/
def omegaSet (sc : StoichCoeffs) (op : SerialOpParams) : Set State8 :=
  {ξ | (∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧
    s11 ξ + sc.k₁ * x11 ξ = op.s1In ∧ s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ = op.s2In ∧
    s12 ξ + sc.k₁ * x12 ξ = op.s1In ∧ s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ = op.s2In}

theorem omegaSet_def (sc : StoichCoeffs) (op : SerialOpParams) :
    omegaSet sc op = {ξ | (∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧
      s11 ξ + sc.k₁ * x11 ξ = op.s1In ∧ s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ = op.s2In ∧
      s12 ξ + sc.k₁ * x12 ξ = op.s1In ∧ s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ = op.s2In} := rfl

@[grind =]
theorem mem_omegaSet_iff {sc : StoichCoeffs} {op : SerialOpParams} {ξ : State8} :
    ξ ∈ omegaSet sc op ↔ (∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧
      s11 ξ + sc.k₁ * x11 ξ = op.s1In ∧ s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ = op.s2In ∧
      s12 ξ + sc.k₁ * x12 ξ = op.s1In ∧ s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ = op.s2In := Iff.rfl

private theorem continuous_coord8 (i : Fin 8) : Continuous (fun ξ : State8 ↦ ξ.ofLp i) :=
  (EuclideanSpace.proj i).continuous

/-- `omegaSet sc op` is closed in `State8`. -/
theorem isClosed_omegaSet (sc : StoichCoeffs) (op : SerialOpParams) :
    IsClosed (omegaSet sc op) := by
  have hnonneg : IsClosed {ξ : State8 | ∀ i : Fin 8, 0 ≤ ξ.ofLp i} := by
    have heq : {ξ : State8 | ∀ i : Fin 8, 0 ≤ ξ.ofLp i} =
        ⋂ i : Fin 8, (fun ξ : State8 ↦ ξ.ofLp i) ⁻¹' Ici 0 := by ext ξ; simp
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_coord8 i)
  refine hnonneg.inter ((isClosed_eq ((continuous_coord8 0).add
    (continuous_const.mul (continuous_coord8 1))) continuous_const).inter
    ((isClosed_eq (((continuous_coord8 2).add (continuous_const.mul (continuous_coord8 3))).sub
      (continuous_const.mul (continuous_coord8 1))) continuous_const).inter
      ((isClosed_eq ((continuous_coord8 4).add (continuous_const.mul (continuous_coord8 5)))
        continuous_const).inter (isClosed_eq (((continuous_coord8 6).add
          (continuous_const.mul (continuous_coord8 7))).sub
            (continuous_const.mul (continuous_coord8 5))) continuous_const))))

/-- `omegaSet sc op` is compact in `State8`. -/
theorem isCompact_omegaSet (sc : StoichCoeffs) (op : SerialOpParams) :
    IsCompact (omegaSet sc op) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_omegaSet sc op) ?_
  let B1 : ℝ := op.s1In / sc.k₁
  let B2 : ℝ := op.s2In + sc.k₂ * B1
  let B : ℝ := max (max op.s1In B1) (max B2 (B2 / sc.k₃))
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (8 : ℕ) * max B 0, fun ξ hξ ↦ ?_⟩
  rcases hξ with ⟨hnn, h11, h21, h12, h22⟩
  have hnn' : ∀ i : Fin 8, 0 ≤ ξ.ofLp i := hnn
  have hs0 : 0 ≤ s11 ξ := hnn 0; have hx0 : 0 ≤ x11 ξ := hnn 1
  have hs2 : 0 ≤ s21 ξ := hnn 2; have hx3 : 0 ≤ x21 ξ := hnn 3
  have hs4 : 0 ≤ s12 ξ := hnn 4; have hx5 : 0 ≤ x12 ξ := hnn 5
  have hs6 : 0 ≤ s22 ξ := hnn 6; have hx7 : 0 ≤ x22 ξ := hnn 7
  have hs11 : s11 ξ ≤ op.s1In := by linarith [mul_nonneg sc.k₁_nonneg hx0]
  have hx11 : x11 ξ ≤ B1 := (le_div_iff₀' sc.k₁_pos).mpr (by linarith)
  have hs12 : s12 ξ ≤ op.s1In := by linarith [mul_nonneg sc.k₁_nonneg hx5]
  have hx12 : x12 ξ ≤ B1 := (le_div_iff₀' sc.k₁_pos).mpr (by linarith)
  have hkx1 : sc.k₂ * x11 ξ ≤ sc.k₂ * B1 := mul_le_mul_of_nonneg_left hx11 sc.k₂_nonneg
  have hkx2 : sc.k₂ * x12 ξ ≤ sc.k₂ * B1 := mul_le_mul_of_nonneg_left hx12 sc.k₂_nonneg
  have hs21 : s21 ξ ≤ B2 := by linarith [mul_nonneg sc.k₃_nonneg hx3]
  have hx21 : x21 ξ ≤ B2 / sc.k₃ := (le_div_iff₀' sc.k₃_pos).mpr (by linarith)
  have hs22 : s22 ξ ≤ B2 := by linarith [mul_nonneg sc.k₃_nonneg hx7]
  have hx22 : x22 ξ ≤ B2 / sc.k₃ := (le_div_iff₀' sc.k₃_pos).mpr (by linarith)
  refine norm_le_of_coord_le (le_max_right B 0) fun i ↦ ?_
  rw [abs_of_nonneg (hnn' i)]
  fin_cases i
  · exact hs11.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hx11.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hs21.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hx21.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hs12.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hx12.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hs22.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hx22.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- Domain `M ⊆ ℝ₊⁴` on which the reduced 4D system `am2ReducedField` is defined. -/
def reducedDomainM (sc : StoichCoeffs) (op : SerialOpParams) : Set State4 :=
  {x | (∀ i : Fin 4, 0 ≤ x.ofLp i) ∧ x11R x ≤ op.s1In / sc.k₁ ∧ x12R x ≤ op.s1In / sc.k₁ ∧
    x21R x ≤ (op.s2In + sc.k₂ * x11R x) / sc.k₃ ∧
    x22R x ≤ (op.s2In + sc.k₂ * x12R x) / sc.k₃}

theorem reducedDomainM_def (sc : StoichCoeffs) (op : SerialOpParams) :
    reducedDomainM sc op = {x | (∀ i : Fin 4, 0 ≤ x.ofLp i) ∧ x11R x ≤ op.s1In / sc.k₁ ∧
      x12R x ≤ op.s1In / sc.k₁ ∧ x21R x ≤ (op.s2In + sc.k₂ * x11R x) / sc.k₃ ∧
      x22R x ≤ (op.s2In + sc.k₂ * x12R x) / sc.k₃} := rfl

@[grind =]
theorem mem_reducedDomainM_iff {sc : StoichCoeffs} {op : SerialOpParams} {x : State4} :
    x ∈ reducedDomainM sc op ↔ (∀ i : Fin 4, 0 ≤ x.ofLp i) ∧ x11R x ≤ op.s1In / sc.k₁ ∧
      x12R x ≤ op.s1In / sc.k₁ ∧ x21R x ≤ (op.s2In + sc.k₂ * x11R x) / sc.k₃ ∧
      x22R x ≤ (op.s2In + sc.k₂ * x12R x) / sc.k₃ := Iff.rfl

/-- Cleared-denominator membership characterization for `reducedDomainM`. -/
theorem mem_reducedDomainM_iff' {sc : StoichCoeffs} {op : SerialOpParams} {x : State4} :
    x ∈ reducedDomainM sc op ↔ (∀ i : Fin 4, 0 ≤ x.ofLp i) ∧
      sc.k₁ * x11R x ≤ op.s1In ∧ sc.k₁ * x12R x ≤ op.s1In ∧
      sc.k₃ * x21R x ≤ op.s2In + sc.k₂ * x11R x ∧
      sc.k₃ * x22R x ≤ op.s2In + sc.k₂ * x12R x := by
  simp only [mem_reducedDomainM_iff, le_div_iff₀' sc.k₁_pos, le_div_iff₀' sc.k₃_pos]

private theorem continuous_coord4 (i : Fin 4) : Continuous (fun x : State4 ↦ x.ofLp i) :=
  (EuclideanSpace.proj i).continuous

/-- `reducedDomainM sc op` is closed in `State4`. -/
theorem isClosed_reducedDomainM (sc : StoichCoeffs) (op : SerialOpParams) :
    IsClosed (reducedDomainM sc op) := by
  have hnonneg : IsClosed {x : State4 | ∀ i : Fin 4, 0 ≤ x.ofLp i} := by
    have heq : {x : State4 | ∀ i : Fin 4, 0 ≤ x.ofLp i} =
        ⋂ i : Fin 4, (fun x : State4 ↦ x.ofLp i) ⁻¹' Ici 0 := by ext x; simp
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_coord4 i)
  refine hnonneg.inter ((isClosed_le (continuous_coord4 0) continuous_const).inter
    ((isClosed_le (continuous_coord4 2) continuous_const).inter
      ((isClosed_le (continuous_coord4 1)
        ((continuous_const.add (continuous_const.mul (continuous_coord4 0))).div_const sc.k₃)).inter
        (isClosed_le (continuous_coord4 3)
          ((continuous_const.add (continuous_const.mul (continuous_coord4 2))).div_const sc.k₃)))))

/-- `reducedDomainM sc op` is compact in `State4`. -/
theorem isCompact_reducedDomainM (sc : StoichCoeffs) (op : SerialOpParams) :
    IsCompact (reducedDomainM sc op) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_reducedDomainM sc op) ?_
  let B1 : ℝ := op.s1In / sc.k₁
  let B2 : ℝ := (op.s2In + sc.k₂ * B1) / sc.k₃
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (4 : ℕ) * max (max B1 B2) 0, fun x hx ↦ ?_⟩
  rcases hx with ⟨hnn, hx11, hx12, hx21, hx22⟩
  have h21 : x21R x ≤ B2 := hx21.trans <| div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hx11 sc.k₂_nonneg]) sc.k₃_nonneg
  have h22 : x22R x ≤ B2 := hx22.trans <| div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hx12 sc.k₂_nonneg]) sc.k₃_nonneg
  refine norm_le_of_coord_le (le_max_right (max B1 B2) 0) fun i ↦ ?_
  rw [abs_of_nonneg (hnn i)]
  fin_cases i
  · exact hx11.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact h21.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hx12.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact h22.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- `reducedDomainM sc op` is nonempty (`0 ∈ M`). -/
theorem nonempty_reducedDomainM (sc : StoichCoeffs) (op : SerialOpParams) :
    (reducedDomainM sc op).Nonempty := by
  refine ⟨0, ⟨fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩⟩
  · simp only [x11R_zero]; exact div_nonneg op.s1In_nonneg sc.k₁_nonneg
  · simp only [x12R_zero]; exact div_nonneg op.s1In_nonneg sc.k₁_nonneg
  · simp only [x21R_zero, x11R_zero, mul_zero, add_zero]
    exact div_nonneg op.s2In_nonneg sc.k₃_nonneg
  · simp only [x22R_zero, x12R_zero, mul_zero, add_zero]
    exact div_nonneg op.s2In_nonneg sc.k₃_nonneg

/-- Projection from the 8D serial state `ξ` to the 4D biomass vector `(X₁¹, X₂¹, X₁², X₂²)`. -/
noncomputable def projReduced (ξ : State8) : State4 := mkState4 (x11 ξ) (x21 ξ) (x12 ξ) (x22 ξ)
theorem projReduced_def (ξ : State8) :
    projReduced ξ = mkState4 (x11 ξ) (x21 ξ) (x12 ξ) (x22 ξ) := rfl

@[simp] theorem x11R_projReduced (ξ : State8) : x11R (projReduced ξ) = x11 ξ := rfl
@[simp] theorem x21R_projReduced (ξ : State8) : x21R (projReduced ξ) = x21 ξ := rfl
@[simp] theorem x12R_projReduced (ξ : State8) : x12R (projReduced ξ) = x12 ξ := rfl
@[simp] theorem x22R_projReduced (ξ : State8) : x22R (projReduced ξ) = x22 ξ := rfl

/-- Canonical affine lift from `(X₁¹, X₂¹, X₁², X₂²)` into `Ω` via
`S₁ⁱ = S₁^{in} - k₁ X₁ⁱ` and `S₂ⁱ = S₂^{in} + k₂ X₁ⁱ - k₃ X₂ⁱ`. -/
noncomputable def liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) : State8 :=
  mkState8 (op.s1In - sc.k₁ * x11R x) (x11R x)
    (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) (x21R x)
    (op.s1In - sc.k₁ * x12R x) (x12R x)
    (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) (x22R x)

theorem liftToOmega_def (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    liftToOmega sc op x = mkState8 (op.s1In - sc.k₁ * x11R x) (x11R x)
      (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) (x21R x)
      (op.s1In - sc.k₁ * x12R x) (x12R x)
      (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) (x22R x) := rfl

@[simp] theorem s11_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    s11 (liftToOmega sc op x) = op.s1In - sc.k₁ * x11R x := rfl
@[simp] theorem x11_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    x11 (liftToOmega sc op x) = x11R x := rfl
@[simp] theorem s21_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    s21 (liftToOmega sc op x) = op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := rfl
@[simp] theorem x21_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    x21 (liftToOmega sc op x) = x21R x := rfl
@[simp] theorem s12_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    s12 (liftToOmega sc op x) = op.s1In - sc.k₁ * x12R x := rfl
@[simp] theorem x12_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    x12 (liftToOmega sc op x) = x12R x := rfl
@[simp] theorem s22_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    s22 (liftToOmega sc op x) = op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x := rfl
@[simp] theorem x22_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    x22 (liftToOmega sc op x) = x22R x := rfl

/-- `liftToOmega sc op x` lies in `Ω` if and only if `x` lies in `M`. -/
theorem liftToOmega_mem_omegaSet_iff (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    liftToOmega sc op x ∈ omegaSet sc op ↔ x ∈ reducedDomainM sc op := by
  rw [mem_omegaSet_iff, mem_reducedDomainM_iff']
  constructor
  · rintro ⟨hnn, -⟩
    have h0 : 0 ≤ op.s1In - sc.k₁ * x11R x := hnn 0
    have h2 : 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := hnn 2
    have h4 : 0 ≤ op.s1In - sc.k₁ * x12R x := hnn 4
    have h6 : 0 ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x := hnn 6
    refine ⟨fun i ↦ ?_, by linarith, by linarith, by linarith, by linarith⟩
    fin_cases i
    · exact hnn 1
    · exact hnn 3
    · exact hnn 5
    · exact hnn 7
  · rintro ⟨hnn, h11, h12, h21, h22⟩
    refine ⟨fun i ↦ ?_, by simp, by simp, by simp, by simp⟩
    fin_cases i
    · change 0 ≤ op.s1In - sc.k₁ * x11R x; linarith
    · exact hnn 0
    · change 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x; linarith
    · exact hnn 1
    · change 0 ≤ op.s1In - sc.k₁ * x12R x; linarith
    · exact hnn 2
    · change 0 ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x; linarith
    · exact hnn 3

/-- `omegaSet sc op` is nonempty. -/
theorem nonempty_omegaSet (sc : StoichCoeffs) (op : SerialOpParams) :
    (omegaSet sc op).Nonempty :=
  let ⟨x, hx⟩ := nonempty_reducedDomainM sc op
  ⟨liftToOmega sc op x, (liftToOmega_mem_omegaSet_iff sc op x).mpr hx⟩

@[simp]
theorem projReduced_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    projReduced (liftToOmega sc op x) = x := state4_ext rfl rfl rfl rfl

/-- On `omegaSet sc op`, `liftToOmega sc op` is a right inverse to `projReduced`. -/
theorem liftToOmega_projReduced_of_mem_omegaSet {sc : StoichCoeffs} {op : SerialOpParams}
    {ξ : State8} (hξ : ξ ∈ omegaSet sc op) : liftToOmega sc op (projReduced ξ) = ξ := by
  rcases hξ with ⟨-, h11, h21, h12, h22⟩
  apply state8_ext <;> simp <;> linarith

private noncomputable def projReducedCLM : State8 →L[ℝ] State4 :=
  LinearMap.toContinuousLinearMap
    { toFun := projReduced
      map_add' := fun _ _ ↦ state4_ext rfl rfl rfl rfl
      map_smul' := fun _ _ ↦ state4_ext rfl rfl rfl rfl }

private noncomputable def liftToOmegaLinearCLM (sc : StoichCoeffs) : State4 →L[ℝ] State8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkState8 (-sc.k₁ * x11R x) (x11R x)
        (sc.k₂ * x11R x - sc.k₃ * x21R x) (x21R x) (-sc.k₁ * x12R x) (x12R x)
        (sc.k₂ * x12R x - sc.k₃ * x22R x) (x22R x)
      map_add' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring }

private theorem liftToOmega_eq_add (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    liftToOmega sc op x = liftToOmega sc op 0 + liftToOmegaLinearCLM sc x := by
  apply state8_ext <;> simp [liftToOmegaLinearCLM] <;> ring

private theorem liftToOmegaLinearCLM_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    liftToOmegaLinearCLM sc (am2ReducedField sc op μ₁ μ₂ x) =
      am2SerialField sc op μ₁ μ₂ (liftToOmega sc op x) := by
  apply state8_ext <;> simp [liftToOmegaLinearCLM] <;> ring

private theorem projReducedCLM_am2SerialField_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    projReducedCLM (am2SerialField sc op μ₁ μ₂ (liftToOmega sc op x)) =
      am2ReducedField sc op μ₁ μ₂ x := by
  apply state4_ext <;> simp [projReducedCLM]

/-- **Trajectory lifting between `M` and `Ω`**: `x` is a global forward ODE solution of the
reduced 4D system on `M` starting at `x₀` if and only if `t ↦ liftToOmega sc op (x t)` is a
global forward ODE solution of the 8D serial system on `Ω` starting at `liftToOmega sc op x₀`. -/
theorem liftToOmega_trajectory_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x₀ : State4) (x : ℝ → State4) :
    ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂) (omegaSet sc op)
      (liftToOmega sc op x₀) (fun t ↦ liftToOmega sc op (x t)) ↔
    ODE.IsGlobalForwardODESol (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) x₀ x := by
  constructor
  · rintro ⟨h0, hdom, hder⟩
    refine ⟨?_, fun t ht ↦ (liftToOmega_mem_omegaSet_iff sc op (x t)).mp (hdom t ht),
      fun t ht ↦ ?_⟩
    · have := congrArg projReduced h0; simpa only [projReduced_liftToOmega] using this
    · have hcomp := projReducedCLM.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
      have heq_fn : (projReducedCLM ∘ fun s ↦ liftToOmega sc op (x s)) = x :=
        funext fun s ↦ projReduced_liftToOmega sc op (x s)
      rw [heq_fn, projReducedCLM_am2SerialField_liftToOmega] at hcomp
      exact hcomp
  · rintro ⟨h0, hdom, hder⟩
    refine ⟨by dsimp only; rw [h0],
      fun t ht ↦ (liftToOmega_mem_omegaSet_iff sc op (x t)).mpr (hdom t ht), fun t ht ↦ ?_⟩
    have hcomp := ((liftToOmegaLinearCLM sc).hasFDerivAt.comp_hasDerivWithinAt t
      (hder t ht)).const_add (liftToOmega sc op 0)
    have heq_fn : (fun s ↦ liftToOmega sc op 0 + ((liftToOmegaLinearCLM sc) ∘ x) s) =
        fun s ↦ liftToOmega sc op (x s) := funext fun s ↦ (liftToOmega_eq_add sc op (x s)).symm
    rw [heq_fn, liftToOmegaLinearCLM_am2ReducedField] at hcomp
    exact hcomp

/-! ## 6. Reusable `C¹(ℝ)` Extension on the Half-Line `[0, ∞)` -/

/-- Tangent-line extension of `f : ℝ → ℝ` from `[0, ∞)` to `ℝ`, agreeing with `f` on `[0, ∞)`
and extending linearly with slope `derivWithin f (Set.Ici 0) 0` on `(-∞, 0)`. -/
noncomputable def c1ExtendIci (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ if 0 ≤ x then f x else f 0 + x * derivWithin f (Ici 0) 0

theorem c1ExtendIci_def (f : ℝ → ℝ) :
    c1ExtendIci f = fun x ↦ if 0 ≤ x then f x else f 0 + x * derivWithin f (Ici 0) 0 := rfl

/-- `c1ExtendIci f` agrees with `f` on `[0, ∞)`. -/
theorem c1ExtendIci_eq_on (f : ℝ → ℝ) : EqOn (c1ExtendIci f) f (Ici 0) :=
  fun _ hx ↦ ite_eq_left (mem_Ici.mp hx)

theorem c1ExtendIci_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : c1ExtendIci f x = f x :=
  ite_eq_left hx

theorem c1ExtendIci_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    c1ExtendIci f x = f 0 + x * derivWithin f (Ici 0) 0 :=
  ite_eq_right (not_le.mpr hx)

/-- If `f` is `C^1` on `[0, ∞)`, then `c1ExtendIci f` is `C^1` on all of `ℝ`. -/
theorem contDiff_c1ExtendIci {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContDiff ℝ 1 (c1ExtendIci f) := by
  have hf_pair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hf
  let d₀ : ℝ := derivWithin f (Ici 0) 0
  let lin : ℝ → ℝ := fun x ↦ f 0 + x * d₀
  have hlin_deriv : ∀ x : ℝ, HasDerivAt lin d₀ x := fun x ↦ by
    simpa only [one_mul, zero_add] using ((hasDerivAt_id' x).mul_const d₀).const_add (f 0)
  have hderiv_at : ∀ x : ℝ, HasDerivAt (c1ExtendIci f) (derivWithin f (Ici 0) (max x 0)) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [max_eq_right hx.le]
      exact (hlin_deriv x).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hx) fun _ hy ↦ c1ExtendIci_of_neg f hy)
    · rw [max_self]
      have hd_right : HasDerivWithinAt (c1ExtendIci f) d₀ (Ici 0) 0 :=
        ((hf_pair.1 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt).congr
          (fun _ hy ↦ c1ExtendIci_of_nonneg f (mem_Ici.mp hy))
          (c1ExtendIci_of_nonneg f le_rfl)
      have hd_left : HasDerivWithinAt (c1ExtendIci f) d₀ (Iic 0) 0 := by
        refine (hlin_deriv 0).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
        · rcases (mem_Iic.mp hy).eq_or_lt with rfl | hneg
          · simp [lin, c1ExtendIci_of_nonneg f le_rfl]
          · exact c1ExtendIci_of_neg f hneg
        · simp [lin, c1ExtendIci_of_nonneg f le_rfl]
      have hunion := hd_left.union hd_right
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · rw [max_eq_left hx.le]
      have hd_f : HasDerivAt f (derivWithin f (Ici 0) x) x :=
        ((hf_pair.1 x hx.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hx)
      exact hd_f.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hx) fun _ hy ↦ c1ExtendIci_of_nonneg f hy.le)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hderiv_at x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (c1ExtendIci f) = fun x ↦ derivWithin f (Ici 0) (max x 0) :=
    funext fun x ↦ (hderiv_at x).deriv
  rw [hderiv_eq]
  exact hf_pair.2.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
end Papers.arxiv_2408_04984
