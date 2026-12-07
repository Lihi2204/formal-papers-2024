/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v2), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.StoppingRenewal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Papers.arxiv_2402_15016.Algorithm

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Adaptedness, Feasibility Relations, and Fundamental Recurrence

This module develops the probabilistic measurability, filtration adaptedness, uniform pathwise
integrability, and fundamental one-step feasibility and contraction recurrences of Section 4 of the
paper for the Stochastic Moving Ball Approximation (SMBA) algorithm.

## Main declarations

- `hilbertProj_proof_irrel`: proof irrelevance of `hilbertProj` in closedness and
  convexity witnesses.
- `measurable_strictPrefixFiltration_smbaSeqX`, `measurable_strictPrefixFiltration_smbaSeqV`,
  `measurable_smbaSeqX`, `measurable_smbaSeqV`: adaptedness of `(x_k)` and `(v_k)` to
  the canonical prefix filtration `ProbabilityTheory.strictPrefixFiltration`.
- `condExp_smba_strictPrefixFiltration_ae_eq`: conditional expectation bridge integrating out the
  independent step sample `ξ_k` against the marginal law `P` over `strictPrefixFiltration`.
- `integrable_norm_smbaSeqX_sub_hilbertProj_sq`,
  `integrable_norm_smbaSeqV_sub_hilbertProj_sq`,
  `integrable_infDist_sq_smbaSeqX`, `integrable_f_smbaSeqX_sub_optVal`: automatic
  pathwise uniform boundedness and integrability under `IsBoundedSMBA`.
- `lemma_feasSMBA_of_mem`, `lemma_feasSMBA`, `lemma_feasSMBA_of_pos`:
  feasibility relation (`\label{lemma_feasSMBA}`, `\eqref{eq:lem_feasSMBA}`), both for
  `x_0 ∈ Y` (`∀ k ≥ 0`) and unconditionally (`∀ k ≥ 1`).
- `lemma_main_reccSMBA_marginal`, `lemma_main_reccSMBA`,
  `lemma_main_reccSMBA_of_pos`, `lemma_main_reccSMBA_expectation`,
  `lemma_main_reccSMBA_expectation_of_pos`: fundamental contraction recurrence
  (`\label{lemma_main_reccSMBA}`, `\eqref{eq:main_reccSMBA}`) in marginal, conditional
  expectation (`\mathbb{E}[\cdot \mid \mathcal{F}_k]`), and full expectation forms.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v2`),
Section 4:

- Lemma `\label{lemma_feasSMBA}` (`\eqref{eq:lem_feasSMBA}`):
  `lemma_feasSMBA_of_mem`, `lemma_feasSMBA`, `lemma_feasSMBA_of_pos`.
- Lemma `\label{lemma_main_reccSMBA}` (`\eqref{eq:main_reccSMBA}`):
  `lemma_main_reccSMBA_marginal`, `lemma_main_reccSMBA`,
  `lemma_main_reccSMBA_of_pos`, `lemma_main_reccSMBA_expectation`,
  `lemma_main_reccSMBA_expectation_of_pos`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Projection proof irrelevance and convexity helpers -/

section ProjectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `hilbertProj` does not depend on which closedness or convexity proofs are supplied for the
same subset `K`. -/
theorem hilbertProj_proof_irrel (K : Set E) (hne₁ hne₂ : K.Nonempty) (hcl₁ hcl₂ : IsClosed K)
    (hconv₁ hconv₂ : Convex ℝ K) (z : E) :
    hilbertProj K hne₁ hcl₁ hconv₁ z = hilbertProj K hne₂ hcl₂ hconv₂ z := by
  rw [eq_hilbertProj_iff]
  exact ⟨hilbertProj_mem K hne₁ hcl₁ hconv₁ z,
    fun y hy ↦ inner_hilbertProj_le_zero hne₁ hcl₁ hconv₁ z hy⟩

end ProjectionHelpers

/-! ### Adaptedness to `strictPrefixFiltration` and Borel measurability -/

section Measurability

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

/-- Every SMBA iterate `k ↦ x_k` is adapted to `ProbabilityTheory.strictPrefixFiltration ξ hm_ξ`. -/
theorem measurable_strictPrefixFiltration_smbaSeqX (Y : Set E) (hneY : Y.Nonempty)
    (hclY : IsClosed Y) (hconvY : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E}
    {L : Ω → ℝ} (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n))
    (k : ℕ) :
    Measurable[strictPrefixFiltration ξ hm_ξ k]
      (fun s ↦ smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) := by
  induction k with
  | zero =>
    simp only [smbaSeqX_zero]
    exact measurable_const
  | succ k ih =>
    simp only [smbaSeqX_succ]
    have hmono : strictPrefixFiltration ξ hm_ξ k ≤ strictPrefixFiltration ξ hm_ξ (k + 1) :=
      (strictPrefixFiltration ξ hm_ξ).mono (Nat.le_succ k)
    have ih' : Measurable[strictPrefixFiltration ξ hm_ξ (k + 1)]
        (fun s ↦ smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) :=
      ih.mono hmono le_rfl
    have hξk : Measurable[strictPrefixFiltration ξ hm_ξ (k + 1)] (ξ k) :=
      measurable_strictPrefixFiltration_of_lt ξ hm_ξ (Nat.lt_succ_self k)
    have hpair : Measurable[strictPrefixFiltration ξ hm_ξ (k + 1)]
        (fun s ↦ (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k, ξ k s)) :=
      ih'.prodMk hξk
    have hstep :
        Measurable (fun p : E × Ω ↦ smbaStep Y hneY hclY hconvY gf h gh L (α k) β p.2 p.1) :=
      measurable_smbaStep_uncurry Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L (α k) β
    intro t ht
    exact hpair (hstep ht)

/-- Ambient measurability of `s ↦ smbaSeqX ... (fun t ↦ ξ t s) k`. -/
theorem measurable_smbaSeqX (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n)) (k : ℕ) :
    Measurable (fun s ↦ smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) :=
  (measurable_strictPrefixFiltration_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hm_ξ
    k).mono ((strictPrefixFiltration ξ hm_ξ).le k) le_rfl

/-- Every intermediate SMBA iterate `k ↦ v_k` is adapted to
`ProbabilityTheory.strictPrefixFiltration ξ hm_ξ`. -/
theorem measurable_strictPrefixFiltration_smbaSeqV (Y : Set E) (hneY : Y.Nonempty)
    (hclY : IsClosed Y) (hconvY : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E}
    {L : Ω → ℝ} (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n)) (k : ℕ) :
    Measurable[strictPrefixFiltration ξ hm_ξ k]
      (fun s ↦ smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) := by
  have hx := measurable_strictPrefixFiltration_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β
    x₀ hm_ξ k
  exact (measurable_smbaV Y hneY hclY hconvY hm_gf (α k)).comp hx

/-- Ambient measurability of `s ↦ smbaSeqV ... (fun t ↦ ξ t s) k`. -/
theorem measurable_smbaSeqV (Y : Set E) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) {ξ : ℕ → S → Ω} (hm_ξ : ∀ n : ℕ, Measurable (ξ n)) (k : ℕ) :
    Measurable (fun s ↦ smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) :=
  (measurable_strictPrefixFiltration_smbaSeqV Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hm_ξ
    k).mono ((strictPrefixFiltration ξ hm_ξ).le k) le_rfl

omit [SecondCountableTopology E] in
/-- Measurability of `s ↦ ‖seqX s - Π_K (seqX s)‖ ^ 2`. -/
theorem measurable_norm_sub_hilbertProj_sq (K : Set E) (hneK : K.Nonempty) (hclK : IsClosed K)
    (hconvK : Convex ℝ K) {Z : S → E} (hZ : Measurable Z) :
    Measurable (fun s ↦ ‖Z s - hilbertProj K hneK hclK hconvK (Z s)‖ ^ 2) := by
  have hcont : Continuous (fun z : E ↦ ‖z - hilbertProj K hneK hclK hconvK z‖ ^ 2) :=
    ((continuous_id.sub (continuous_hilbertProj K hneK hclK hconvK)).norm).pow 2
  exact hcont.measurable.comp hZ

omit [SecondCountableTopology E] in
/-- Measurability of `s ↦ ‖Π_K (seqX s) - xStar‖ ^ 2`. -/
theorem measurable_hilbertProj_sub_const_sq (K : Set E) (hneK : K.Nonempty) (hclK : IsClosed K)
    (hconvK : Convex ℝ K) {Z : S → E} (hZ : Measurable Z) (xStar : E) :
    Measurable (fun s ↦ ‖hilbertProj K hneK hclK hconvK (Z s) - xStar‖ ^ 2) := by
  have hcont : Continuous (fun z : E ↦ ‖hilbertProj K hneK hclK hconvK z - xStar‖ ^ 2) :=
    (((continuous_hilbertProj K hneK hclK hconvK).sub continuous_const).norm).pow 2
  exact hcont.measurable.comp hZ

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- Measurability of `s ↦ ‖Z s - xStar‖ ^ 2`. -/
theorem measurable_norm_sub_const_sq {Z : S → E} (hZ : Measurable Z) (xStar : E) :
    Measurable (fun s ↦ ‖Z s - xStar‖ ^ 2) := by
  have hcont : Continuous (fun z : E ↦ ‖z - xStar‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm).pow 2
  exact hcont.measurable.comp hZ

end Measurability

/-! ### Conditional expectation bridge over `strictPrefixFiltration` -/

section CondExpBridge

variable {E Ω S : Type*} [MeasurableSpace E] [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- For any i.i.d. sequence `(ξ_k)_{k ≥ 0}` with marginal law `P` on `Ω` under `μ` on `S`, any
`strictPrefixFiltration ξ k`-measurable map `V : S → E`, and any Borel function `φ : E × Ω → ℝ`
such that `s ↦ φ (V s, ξ k s)` is `μ`-integrable, the conditional expectation given
`strictPrefixFiltration` equals `s ↦ ∫ ω, φ (V s, ω) ∂P` almost everywhere. -/
theorem condExp_smba_strictPrefixFiltration_ae_eq {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (k : ℕ) {V : S → E}
    (hV : Measurable[strictPrefixFiltration ξ hξ.measurable k] V) {φ : E × Ω → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun s ↦ φ (V s, ξ k s)) μ) :
    μ[fun s ↦ φ (V s, ξ k s) | strictPrefixFiltration ξ hξ.measurable k] =ᵐ[μ]
      fun s ↦ ∫ ω, φ (V s, ω) ∂P := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hm_le : strictPrefixFiltration ξ hξ.measurable k ≤ mS :=
    (strictPrefixFiltration ξ hξ.measurable).le k
  have hind : Indep (mΩ.comap (ξ k)) (strictPrefixFiltration ξ hξ.measurable k) μ := by
    have h1 : IndepFun (ξ k) (fun s (i : Fin k) ↦ ξ i s) μ :=
      (hξ.indepFun_prefix_shift k).symm.comp (measurable_pi_apply 0) measurable_id
    rw [strictPrefixFiltration_eq_comap_prefix]
    exact h1
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := strictPrefixFiltration ξ hξ.measurable k) hm_le hV (hξ.measurable k) hind
    hφ.stronglyMeasurable hint
  filter_upwards [hce] with s hs
  simpa only [hξ.map_eq k] using hs

end CondExpBridge

/-! ### Uniform boundedness and automatic integrability under `IsBoundedSMBA` -/

section Integrability

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

private lemma integrable_of_measurable_abs_le {μ : Measure S} [IsProbabilityMeasure μ]
    {g : S → ℝ} (hg : Measurable g) {C : ℝ} (hbd : ∀ s : S, |g s| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hbd s)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S] in
private lemma pathwise_radius_bound {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {B_f_bar B_f B_h M_h : ℝ}
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h)
    {y : E} (hy : y ∈ X) (k : ℕ) (s : S) :
    ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - y‖ ≤
      ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f := by
  have hyF : y ∈ feasibleSet Y h := hX ▸ hy
  exact norm_smbaSeqX_sub_le hneY hclY hconvY hs hh hβ0 hβ1 x₀ (fun t ↦ ξ t s) (hb s) hyF k

/-- Uniform sample-path bound and automatic `μ`-integrability for `‖x_k - x̄_k‖ ^ 2`. -/
theorem integrable_norm_smbaSeqX_sub_hilbertProj_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {XStar : Set E} (hXStar_sub : XStar ⊆ X)
    (hneXStar : XStar.Nonempty) (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (k : ℕ) :
    Integrable (fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have ⟨y, hy⟩ := hneXStar
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := measurable_norm_sub_hilbertProj_sq XStar hneXStar hclXStar hconvXStar
    (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hξ.measurable k)
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  have h1 : ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ≤ C :=
    (norm_sub_hilbertProj_le_norm_sub hneXStar hclXStar hconvXStar _ hy).trans
      (pathwise_radius_bound hX hs hh hβ0 hβ1 hb (hXStar_sub hy) k s)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Uniform sample-path bound and automatic `μ`-integrability for `‖x_k - xStar‖ ^ 2` for any
fixed `xStar ∈ X`. -/
theorem integrable_norm_smbaSeqX_sub_const_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {xStar : E} (hxStar : xStar ∈ X) (k : ℕ) :
    Integrable (fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
      xStar‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  set C : ℝ := ‖x₀ - xStar‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := measurable_norm_sub_const_sq
    (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hξ.measurable k) xStar
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (pathwise_radius_bound hX hs hh hβ0 hβ1 hb hxStar k s) 2

/-- Uniform sample-path bound and automatic `μ`-integrability for `‖Π_X(x_k) - xStar‖ ^ 2` for
any fixed `xStar ∈ X`. -/
theorem integrable_norm_hilbertProj_smbaSeqX_sub_const_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {xStar : E} (hxStar : xStar ∈ X) (k : ℕ) :
    Integrable (fun s ↦ ‖hilbertProj X hneX hclX hconvX
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  set C : ℝ := ‖x₀ - xStar‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := measurable_hilbertProj_sub_const_sq X hneX hclX hconvX
    (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hξ.measurable k) xStar
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  have h1 : ‖hilbertProj X hneX hclX hconvX
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ≤ C := by
    have hnonexp := norm_hilbertProj_sub_hilbertProj_le X hneX hclX hconvX
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) xStar
    rw [hilbertProj_eq_self hneX hclX hconvX hxStar] at hnonexp
    exact hnonexp.trans (pathwise_radius_bound hX hs hh hβ0 hβ1 hb hxStar k s)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Uniform sample-path bound and automatic `μ`-integrability for `‖v_k - v̄_k‖ ^ 2`. -/
theorem integrable_norm_smbaSeqV_sub_hilbertProj_sq {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {XStar : Set E} (hXStar_sub : XStar ⊆ X)
    (hneXStar : XStar.Nonempty) (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (k : ℕ) :
    Integrable (fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have ⟨y, hy⟩ := hneXStar
  have hyY : y ∈ Y := (hX ▸ feasibleSet_subset_left Y h) (hXStar_sub hy)
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f + |α k| * B_f
  have hm := measurable_norm_sub_hilbertProj_sq XStar hneXStar hclXStar hconvXStar
    (measurable_smbaSeqV Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hξ.measurable k)
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  have hvy : ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - y‖ ≤ C := by
    set xk := smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k
    have hnonexp := norm_hilbertProj_sub_hilbertProj_le Y hneY hclY hconvY (xk - α k • gf xk) y
    rw [hilbertProj_eq_self hneY hclY hconvY hyY] at hnonexp
    have htri : ‖(xk - α k • gf xk) - y‖ ≤ ‖xk - y‖ + |α k| * B_f := by
      have h1 : ‖(xk - y) - α k • gf xk‖ ≤ ‖xk - y‖ + ‖α k • gf xk‖ := norm_sub_le _ _
      have hgf : ‖gf xk‖ ≤ B_f := (hb s k).2.1
      have h2 : ‖α k • gf xk‖ ≤ |α k| * B_f := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hgf (abs_nonneg _)
      have heq : (xk - α k • gf xk) - y = (xk - y) - α k • gf xk := by abel
      rw [heq]
      linarith
    have hx := pathwise_radius_bound hX hs hh hβ0 hβ1 hb (hXStar_sub hy) k s
    have hveq : smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k =
        hilbertProj Y hneY hclY hconvY (xk - α k • gf xk) := by
      rw [smbaSeqV_def, smbaV_def]
    rw [hveq]
    linarith
  have h1 : ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ≤ C :=
    (norm_sub_hilbertProj_le_norm_sub hneXStar hclXStar hconvXStar _ hy).trans hvy
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Uniform sample-path bound and automatic `μ`-integrability for `Metric.infDist (x_k) X ^ 2`. -/
theorem integrable_infDist_sq_smbaSeqX {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (k : ℕ) :
    Integrable (fun s ↦ Metric.infDist
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have ⟨y, hy⟩ := hneX
  set C : ℝ := ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  have hm := (measurable_infDist_sq X).comp
    (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀ hξ.measurable k)
  refine integrable_of_measurable_abs_le hm (C := C ^ 2) fun s ↦ ?_
  have hdist : Metric.infDist
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ≤ C := by
    refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    rw [dist_eq_norm]
    exact pathwise_radius_bound hX hs hh hβ0 hβ1 hb hy k s
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2

/-- Uniform sample-path bound and automatic `μ`-integrability for `f (x_k) - optVal X f` whenever
`x_k s ∈ Y` for all `s`. -/
theorem integrable_f_smbaSeqX_sub_optVal_of_mem {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y}
    {hconvY : Convex ℝ Y} {f : E → ℝ} {gf : E → E} {μ_f : ℝ}
    (hsF : IsStrongSubgradOn Y μ_f f gf) (hneXStar : (optSet X f).Nonempty)
    {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} {α : ℕ → ℝ} {β : ℝ} {x₀ : E}
    {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S} (hξ : IsIIDSample ξ P μ)
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ}
    (hxk_mem : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y) :
    Integrable (fun s ↦
      f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - optVal X f) μ := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have ⟨xStar, hxStar⟩ := hneXStar
  have hxStarX : xStar ∈ X := optSet_subset X f hxStar
  have hxStarY : xStar ∈ Y := (hX ▸ feasibleSet_subset_left Y h) hxStarX
  have hfStar : f xStar = optVal X f := f_eq_optVal_of_mem_optSet hxStar
  set C : ℝ := ‖x₀ - xStar‖ + (∑ t ∈ Finset.range k, |α t|) * B_f
  set M : ℝ := max B_f ‖gf xStar‖ * C
  have hm : Measurable (fun s ↦
      f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - optVal X f) :=
    (hm_f.comp (measurable_smbaSeqX Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀
      hξ.measurable k)).sub measurable_const
  refine integrable_of_measurable_abs_le hm (C := M) fun s ↦ ?_
  set xk := smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k
  have hnorm : ‖xk - xStar‖ ≤ C := pathwise_radius_bound hX hs hh hβ0 hβ1 hb hxStarX k s
  have hC0 : 0 ≤ C := (norm_nonneg (xk - xStar)).trans hnorm
  have hup : f xk - optVal X f ≤ M := by
    have htan := hsF.tangent_le (hxk_mem s) hxStarY
    have hmu : 0 ≤ μ_f / 2 * ‖xStar - xk‖ ^ 2 :=
      mul_nonneg (div_nonneg hsF.nonneg zero_le_two) (sq_nonneg _)
    have hcs : -⟪gf xk, xStar - xk⟫ ≤ ‖gf xk‖ * ‖xStar - xk‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-(gf xk)) (xStar - xk)
    have hgf : ‖gf xk‖ ≤ B_f := (hb s k).2.1
    rw [norm_sub_rev] at hcs
    have hmul : ‖gf xk‖ * ‖xk - xStar‖ ≤ B_f * C :=
      mul_le_mul hgf hnorm (norm_nonneg _) ((norm_nonneg _).trans hgf)
    have hmle : B_f * C ≤ M :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hC0
    linarith
  have hlo : -M ≤ f xk - optVal X f := by
    have htan := hsF.tangent_le hxStarY (hxk_mem s)
    have hmu : 0 ≤ μ_f / 2 * ‖xk - xStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hsF.nonneg zero_le_two) (sq_nonneg _)
    have hcs : -⟪gf xStar, xk - xStar⟫ ≤ ‖gf xStar‖ * ‖xk - xStar‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-(gf xStar)) (xk - xStar)
    have hmul : ‖gf xStar‖ * ‖xk - xStar‖ ≤ ‖gf xStar‖ * C :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    have hmle : ‖gf xStar‖ * C ≤ M :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hC0
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

end Integrability

/-! ### Feasibility relation (`lemma_feasSMBA`) between `x_k` and `v_k` -/

section FeasibilityRelation

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Core feasibility relation at step `k` assuming `x_k ∈ Y`:
`(1 / 2) * dist^2(x_k, X) - α_k^2 * B_f^2 ≤ dist^2(v_k, X)`. -/
theorem lemma_feasSMBA_of_mem {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ}
    (hxk : smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k ∈ Y) :
    (1 / 2 : ℝ) * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 -
        (α k) ^ 2 * B_f ^ 2 ≤
      Metric.infDist (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 := by
  set xk := smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k
  set vk := smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k
  set px := hilbertProj X hneX hclX hconvX xk
  set pv := hilbertProj X hneX hclX hconvX vk
  have hdx : Metric.infDist xk X ^ 2 = ‖xk - px‖ ^ 2 :=
    infDist_sq_eq_norm_sub_hilbertProj_sq X hneX hclX hconvX xk
  have hdv : Metric.infDist vk X ^ 2 = ‖vk - pv‖ ^ 2 :=
    infDist_sq_eq_norm_sub_hilbertProj_sq X hneX hclX hconvX vk
  have hproj_min : ‖xk - px‖ ^ 2 ≤ ‖xk - pv‖ ^ 2 :=
    norm_sub_hilbertProj_sq_le hneX hclX hconvX xk (hilbertProj_mem X hneX hclX hconvX vk)
  have hsplit : ‖xk - pv‖ ^ 2 ≤ 2 * ‖vk - pv‖ ^ 2 + 2 * ‖xk - vk‖ ^ 2 := by
    have htri : ‖xk - pv‖ ≤ ‖xk - vk‖ + ‖vk - pv‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (xk - vk) (vk - pv)
    have hsq : ‖xk - pv‖ ^ 2 ≤ (‖xk - vk‖ + ‖vk - pv‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖xk - vk‖ - ‖vk - pv‖)]
  have hxv : ‖xk - vk‖ ^ 2 ≤ (α k) ^ 2 * B_f ^ 2 := by
    have hveq : vk = hilbertProj Y hneY hclY hconvY (xk - α k • gf xk) := rfl
    have hnonexp : ‖xk - vk‖ ≤ ‖xk - (xk - α k • gf xk)‖ := by
      rw [hveq]
      simpa only [hilbertProj_eq_self hneY hclY hconvY hxk] using
        norm_hilbertProj_sub_hilbertProj_le Y hneY hclY hconvY xk (xk - α k • gf xk)
    have hdiff : xk - (xk - α k • gf xk) = α k • gf xk := by abel
    have hgf : ‖gf xk‖ ≤ B_f := (hb k).2.1
    have hnorm : ‖xk - vk‖ ≤ |α k| * B_f := by
      calc
        ‖xk - vk‖ ≤ ‖α k • gf xk‖ := hdiff ▸ hnonexp
        _ = |α k| * ‖gf xk‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |α k| * B_f := mul_le_mul_of_nonneg_left hgf (abs_nonneg _)
    calc
      ‖xk - vk‖ ^ 2 ≤ (|α k| * B_f) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (α k) ^ 2 * B_f ^ 2 := by rw [mul_pow, sq_abs]
  rw [hdx, hdv]
  linarith

/-- Feasibility relation: under pathwise envelope bounds and `x₀ ∈ Y`,
`(1 / 2) * dist^2(x_k, X) - α_k^2 * B_f^2 ≤ dist^2(v_k, X)` for all `k : ℕ`. -/
theorem lemma_feasSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (α : ℕ → ℝ) (β : ℝ) {x₀ : E} (hx₀ : x₀ ∈ Y) (ξ : ℕ → Ω) {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (k : ℕ) :
    (1 / 2 : ℝ) * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 -
        (α k) ^ 2 * B_f ^ 2 ≤
      Metric.infDist (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 :=
  lemma_feasSMBA_of_mem hneY hclY hconvY α β x₀ ξ hb
    (smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ ξ k)

/-- Unconditional feasibility relation valid for all `k ≥ 1` without requiring `x₀ ∈ Y`. -/
theorem lemma_feasSMBA_of_pos {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 -
        (α k) ^ 2 * B_f ^ 2 ≤
      Metric.infDist (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) X ^ 2 :=
  lemma_feasSMBA_of_mem hneY hclY hconvY α β x₀ ξ hb
    (smbaSeqX_mem_of_pos Y hneY hclY hconvY gf h gh L α β x₀ ξ hk)

end FeasibilityRelation

/-! ### Fundamental SMBA recurrence (`lemma_main_reccSMBA`) -/

section MainRecurrence

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma smba_case_descent_bound {Y : Set E} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {β B_h M_h L_max : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL_max : ∀ η : Ω, L η ≤ L_max)
    {v vBar : E} (hv : v ∈ Y) (hvBar : vBar ∈ feasibleSet Y h) {η : Ω}
    (hgh_bd : ‖gh v η‖ ≤ B_h) (hh_bd : |h v η| ≤ M_h) :
    ‖smbaX Y hneY hclY hconvY h gh L β v η - vBar‖ ^ 2 ≤
      ‖v - vBar‖ ^ 2 -
        (2 * β * (1 - β) / smbaBhSq B_h M_h L_max) * (max (h v η) 0) ^ 2 := by
  set x1 := smbaX Y hneY hclY hconvY h gh L β v η
  set z := smbaZ h gh L β v η
  set Bsq := smbaBhSq B_h M_h L_max
  have hvBarY : vBar ∈ Y := feasibleSet_subset_left Y h hvBar
  have hx1_z : ‖x1 - vBar‖ ^ 2 ≤ ‖z - vBar‖ ^ 2 := by
    rw [show x1 = hilbertProj Y hneY hclY hconvY z from rfl]
    simpa only [hilbertProj_eq_self hneY hclY hconvY hvBarY] using
      norm_hilbertProj_sub_hilbertProj_sq_le Y hneY hclY hconvY z vBar
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hc_pos : 0 < 2 * β * (1 - β) := mul_pos (mul_pos two_pos hβ0) h1mb
  by_cases hvle : h v η ≤ 0
  · have hzeq : z = v := smbaZ_eq_self_of_nonpos β hvle
    have hmax : max (h v η) 0 = 0 := max_eq_right hvle
    rw [hzeq] at hx1_z
    simpa only [hmax, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] using hx1_z
  · have hvpos : 0 < h v η := not_le.mp hvle
    set g := fun w ↦ h w η
    set gg := fun w ↦ gh w η
    set p := smbaParam g gg (L η) v
    have hL : 0 < L η := hs.pos_L η
    have hp_pos : 0 < p := smbaParam_pos_of_pos (g := g) (gg := gg) hL hvpos
    have hhvBar : h vBar η ≤ 0 := mem_constraint_nonpos_of_mem_feasibleSet hvBar η
    have hsup : h v η + ⟪gh v η, vBar - v⟫ ≤ h vBar η :=
      hs.supportingHyperplane hh η hv hvBarY
    have hinn : ⟪gh v η, vBar - v⟫ ≤ -(h v η) := by linarith
    have hzsplit : z - vBar = (v - vBar) - (β * (h v η / p)) • gh v η := by
      dsimp only [z]
      rw [smbaZ_def, max_eq_left hvpos.le]
      change (v - (β * (h v η / p)) • gh v η) - vBar = _
      abel
    have hneg_inn : -⟪v - vBar, gh v η⟫ = ⟪gh v η, vBar - v⟫ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    have hterm1 :
        -2 * (β * (h v η / p) * ⟪v - vBar, gh v η⟫) ≤ -2 * β * ((h v η) ^ 2 / p) := by
      have hmul : 0 ≤ 2 * β * (h v η / p) := by positivity
      calc
        -2 * (β * (h v η / p) * ⟪v - vBar, gh v η⟫)
          = 2 * β * (h v η / p) * (-⟪v - vBar, gh v η⟫) := by ring
        _ = 2 * β * (h v η / p) * ⟪gh v η, vBar - v⟫ := by rw [hneg_inn]
        _ ≤ (2 * β * (h v η / p)) * (-(h v η)) := mul_le_mul_of_nonneg_left hinn hmul
        _ = -2 * β * ((h v η) ^ 2 / p) := by ring
    have hnorm_gg : ‖gh v η‖ ^ 2 ≤ 2 * p := by
      linarith [half_norm_sq_le_smbaParam (g := g) (gg := gg) hL hvpos]
    have hterm2 : (β * (h v η / p) * ‖gh v η‖) ^ 2 ≤ 2 * β ^ 2 * ((h v η) ^ 2 / p) := by
      have heq : (β * (h v η / p) * ‖gh v η‖) ^ 2 =
          (β ^ 2 * (h v η) ^ 2 / p ^ 2) * ‖gh v η‖ ^ 2 := by
        ring
      rw [heq]
      have hmul :
          (β ^ 2 * (h v η) ^ 2 / p ^ 2) * ‖gh v η‖ ^ 2 ≤
            (β ^ 2 * (h v η) ^ 2 / p ^ 2) * (2 * p) :=
        mul_le_mul_of_nonneg_left hnorm_gg (by positivity)
      refine hmul.trans_eq ?_
      field_simp [hp_pos.ne']
    have hz_exp : ‖z - vBar‖ ^ 2 = ‖v - vBar‖ ^ 2 -
        2 * (β * (h v η / p) * ⟪v - vBar, gh v η⟫) +
        (β * (h v η / p) * ‖gh v η‖) ^ 2 := by
      rw [hzsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hβ0.le (div_nonneg hvpos.le hp_pos.le))]
    have hp_le_Bsq : p ≤ Bsq := by
      by_cases hR : 0 < quadBallRadius g gg (L η) v
      · have hp1 := smbaParam_le_norm_sq (g := g) (gg := gg) hL hvpos hR
        have hgh_sq : ‖gh v η‖ ^ 2 ≤ B_h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgh_bd 2
        exact hp1.trans
          (hgh_sq.trans (by dsimp only [Bsq]; rw [smbaBhSq_def]; exact le_max_left _ _))
      · have hRle : quadBallRadius g gg (L η) v ≤ 0 := not_lt.mp hR
        have hp2 := smbaParam_eq_mul_of_radius_nonpos (g := g) (gg := gg) hvpos hRle
        have hh_le_M : h v η ≤ M_h := (le_abs_self _).trans hh_bd
        have hM_nn : 0 ≤ M_h := hvpos.le.trans hh_le_M
        have hmul_le : h v η * L η ≤ M_h * L_max :=
          mul_le_mul hh_le_M (hL_max η) hL.le hM_nn
        exact (hp2 ▸ hmul_le).trans
          (by dsimp only [Bsq]; rw [smbaBhSq_def]; exact le_max_right _ _)
    have hfrac : (h v η) ^ 2 / Bsq ≤ (h v η) ^ 2 / p :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp_pos hp_le_Bsq
    have hmax : (max (h v η) 0) ^ 2 = (h v η) ^ 2 := by rw [max_eq_left hvpos.le]
    have hcomb : -2 * β * ((h v η) ^ 2 / p) + 2 * β ^ 2 * ((h v η) ^ 2 / p) ≤
        -(2 * β * (1 - β) / Bsq) * (max (h v η) 0) ^ 2 := by
      have hfactor :
          -2 * β * ((h v η) ^ 2 / p) + 2 * β ^ 2 * ((h v η) ^ 2 / p) =
            -(2 * β * (1 - β) * ((h v η) ^ 2 / p)) := by ring
      have hmul : 2 * β * (1 - β) * ((h v η) ^ 2 / Bsq) ≤ 2 * β * (1 - β) * ((h v η) ^ 2 / p) :=
        mul_le_mul_of_nonneg_left hfrac hc_pos.le
      have hrew : -(2 * β * (1 - β) / Bsq) * (h v η) ^ 2 =
          -(2 * β * (1 - β) * ((h v η) ^ 2 / Bsq)) := by ring
      rw [hfactor, hmax, hrew]
      linarith
    linarith

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

/-- Pointwise marginal expectation step of the fundamental SMBA recurrence: for fixed `v ∈ Y`
satisfying the constraint envelope bounds `(B_h, M_h)`, integrating over a single draw `η ~ P` gives
`∫ η, ‖smbaX ... v η - x̄(smbaX ... v η)‖ ^ 2 ∂P ≤ ‖v - v̄‖ ^ 2 -
(2 * β * (1 - β) / (c * B_h^2)) * dist^2(v, X)`. -/
theorem lemma_main_reccSMBA_marginal {Y X : Set E} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    {β B_h M_h L_max : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {v : E} (hv : v ∈ Y)
    (hgh_bd : ∀ η : Ω, ‖gh v η‖ ≤ B_h) (hh_bd : ∀ η : Ω, |h v η| ≤ M_h) :
    ∫ η, ‖smbaX Y hneY hclY hconvY h gh L β v η -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaX Y hneY hclY hconvY h gh L β v η)‖ ^ 2 ∂P ≤
      ‖v - hilbertProj XStar hneXStar hclXStar hconvXStar v‖ ^ 2 -
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * Metric.infDist v X ^ 2 := by
  set vBar := hilbertProj XStar hneXStar hclXStar hconvXStar v
  have hvBarX : vBar ∈ X := hXStar_sub (hilbertProj_mem XStar hneXStar hclXStar hconvXStar v)
  have hvBarF : vBar ∈ feasibleSet Y h := hX ▸ hvBarX
  set Bsq := smbaBhSq B_h M_h L_max
  set κ : ℝ := 2 * β * (1 - β) / Bsq
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hκ_nn : 0 ≤ κ := div_nonneg (mul_pos (mul_pos two_pos hβ0) h1mb).le hBh_pos.le
  have hpt : ∀ η : Ω, ‖smbaX Y hneY hclY hconvY h gh L β v η -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaX Y hneY hclY hconvY h gh L β v η)‖ ^ 2 ≤
      ‖v - vBar‖ ^ 2 - κ * (max (h v η) 0) ^ 2 := fun η ↦ by
    have hopt : ‖smbaX Y hneY hclY hconvY h gh L β v η -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaX Y hneY hclY hconvY h gh L β v η)‖ ^ 2 ≤
        ‖smbaX Y hneY hclY hconvY h gh L β v η - vBar‖ ^ 2 :=
      norm_sub_hilbertProj_sq_le hneXStar hclXStar hconvXStar _
        (hilbertProj_mem XStar hneXStar hclXStar hconvXStar v)
    exact hopt.trans (smba_case_descent_bound hneY hclY hconvY hs hh hβ0 hβ1 hL_max hv
      hvBarF (hgh_bd η) (hh_bd η))
  have hm_x1 : Measurable (fun η : Ω ↦ smbaX Y hneY hclY hconvY h gh L β v η) := by
    have hmZ : Measurable (fun η : Ω ↦ smbaZ h gh L β v η) :=
      (measurable_smbaZ_uncurry hm_h hm_gh hm_L β).comp (measurable_const.prodMk measurable_id)
    exact (measurable_hilbertProj Y hneY hclY hconvY).comp hmZ
  have hm_lhs : Measurable (fun η : Ω ↦ ‖smbaX Y hneY hclY hconvY h gh L β v η -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaX Y hneY hclY hconvY h gh L β v η)‖ ^ 2) :=
    measurable_norm_sub_hilbertProj_sq XStar hneXStar hclXStar hconvXStar hm_x1
  have hint_lhs : Integrable (fun η : Ω ↦ ‖smbaX Y hneY hclY hconvY h gh L β v η -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaX Y hneY hclY hconvY h gh L β v η)‖ ^ 2) P := by
    refine Integrable.of_bound hm_lhs.aestronglyMeasurable (‖v - vBar‖ ^ 2)
      (Eventually.of_forall fun η ↦ ?_)
    have hη := hpt η
    have hnonneg : 0 ≤ κ * (max (h v η) 0) ^ 2 := mul_nonneg hκ_nn (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith
  have hint_h : Integrable (fun η : Ω ↦ (max (h v η) 0) ^ 2) P := hr.integrable hv
  have hint_rhs : Integrable (fun η : Ω ↦ ‖v - vBar‖ ^ 2 - κ * (max (h v η) 0) ^ 2) P :=
    (integrable_const _).sub (hint_h.const_mul κ)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have hrhs_eq : ∫ η, (‖v - vBar‖ ^ 2 - κ * (max (h v η) 0) ^ 2) ∂P =
      ‖v - vBar‖ ^ 2 - κ * ∫ η, (max (h v η) 0) ^ 2 ∂P := by
    rw [integral_sub (integrable_const _) (hint_h.const_mul κ), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have hc_pos : 0 < c := hr.pos_c
  have hlin : Metric.infDist v X ^ 2 / c ≤ ∫ η, (max (h v η) 0) ^ 2 ∂P := by
    rw [div_le_iff₀ hc_pos, mul_comm]
    exact hr.infDist_sq_le hv
  have hmul : κ * (Metric.infDist v X ^ 2 / c) ≤ κ * ∫ η, (max (h v η) 0) ^ 2 ∂P :=
    mul_le_mul_of_nonneg_left hlin hκ_nn
  have hcoeff : κ * (Metric.infDist v X ^ 2 / c) =
      (2 * β * (1 - β) / (c * Bsq)) * Metric.infDist v X ^ 2 := by
    dsimp only [κ]
    field_simp [hc_pos.ne', hBh_pos.ne']
  rw [hrhs_eq] at hint_mono
  linarith

variable [MeasurableSpace S]

private lemma lemma_main_reccSMBA_condExp_of_mem {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ}
    (hxk_mem : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y) :
    μ[fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 |
        strictPrefixFiltration ξ hξ.measurable k] ≤ᵐ[μ]
      fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_right
  let φ : E × Ω → ℝ := fun p ↦
    ‖smbaX Y hneY hclY hconvY h gh L β p.1 p.2 -
      hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaX Y hneY hclY hconvY h gh L β p.1 p.2)‖ ^ 2
  have hm_x : Measurable (fun p : E × Ω ↦ smbaX Y hneY hclY hconvY h gh L β p.1 p.2) := by
    have hmZ : Measurable (fun p : E × Ω ↦ smbaZ h gh L β p.1 p.2) :=
      measurable_smbaZ_uncurry hm_h hm_gh hm_L β
    exact (measurable_hilbertProj Y hneY hclY hconvY).comp hmZ
  have hm_φ : Measurable φ :=
    measurable_norm_sub_hilbertProj_sq XStar hneXStar hclXStar hconvXStar hm_x
  have hV_meas := measurable_strictPrefixFiltration_smbaSeqV Y hneY hclY hconvY hm_gf hm_h hm_gh
    hm_L α β x₀ hξ.measurable k
  have hint := integrable_norm_smbaSeqX_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar hconvXStar
    hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb (k + 1)
  have hcomp_eq : (fun s ↦ φ (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k,
      ξ k s)) =
      fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 := by
    ext s
    have hstep : smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) =
        smbaX Y hneY hclY hconvY h gh L β
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) (ξ k s) := by
      rw [smbaSeqX_succ, smbaStep_def, smbaSeqV_def]
    rw [hstep]
  have hce := condExp_smba_strictPrefixFiltration_ae_eq hξ k hV_meas hm_φ
    (by simpa only [hcomp_eq] using hint)
  rw [hcomp_eq] at hce
  filter_upwards [hce] with s hs_eq
  rw [hs_eq]
  have hmarg := lemma_main_reccSMBA_marginal hneY hclY hconvY hXStar_sub hneXStar hclXStar
    hconvXStar hm_h hm_gh hm_L hX hs hh hr hβ0 hβ1 hL_max hBh_pos (smbaSeqV_mem ..)
    (hb s k).2.2.1 (hb s k).2.2.2
  have hfeas := lemma_feasSMBA_of_mem hneY hclY hconvY α β x₀ (fun t ↦ ξ t s) (hb s) (hxk_mem s)
  have hcoeff_nn : 0 ≤ 2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max) :=
    div_nonneg (mul_pos (mul_pos two_pos hβ0) (sub_pos.mpr hβ1)).le
      (mul_pos hr.pos_c hBh_pos).le
  have hmul : (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
        ((1 / 2 : ℝ) * Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 -
          (α k) ^ 2 * B_f ^ 2) ≤
      (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
        Metric.infDist
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 :=
    mul_le_mul_of_nonneg_left hfeas hcoeff_nn
  have hhalf : (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
      ((1 / 2 : ℝ) * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 -
        (α k) ^ 2 * B_f ^ 2) =
      (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
        Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 -
      (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 := by
    ring
  dsimp only [φ] at hmarg ⊢
  linarith

/-- Conditional expectation form of the fundamental SMBA recurrence: under `x₀ ∈ Y`, smooth
convex constraints, stochastic linear regularity, envelope bounds, `0 < β < 1`, and `L ξ ≤ L_max`,
for all `k : ℕ`,
`μ[‖x_{k+1} - x̄_{k+1}‖^2 | ℱ_k] ≤ᵐ[μ] ‖v_k - v̄_k‖^2 - (β (1 - β) / (c B_h^2)) dist^2(x_k, X) +`
`(2 β (1 - β) / (c B_h^2)) α_k^2 B_f^2`. -/
theorem lemma_main_reccSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    μ[fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 |
        strictPrefixFiltration ξ hξ.measurable k] ≤ᵐ[μ]
      fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 :=
  lemma_main_reccSMBA_condExp_of_mem hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar hξ hX
    hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun t ↦ ξ t s) k

/-- Unconditional conditional-expectation form of the fundamental SMBA recurrence valid for all
`k ≥ 1` without requiring `x₀ ∈ Y`. -/
theorem lemma_main_reccSMBA_of_pos {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} (x₀ : E) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    μ[fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 |
        strictPrefixFiltration ξ hξ.measurable k] ≤ᵐ[μ]
      fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 :=
  lemma_main_reccSMBA_condExp_of_mem hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar hξ hX
    hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem_of_pos Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) hk

private lemma lemma_main_reccSMBA_expectation_of_mem {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ}
    (hxk_mem : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hce := lemma_main_reccSMBA_condExp_of_mem hneY hclY hconvY hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hxk_mem
  have hv_int := integrable_norm_smbaSeqV_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  have hd_int := integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  set κ₁ : ℝ := β * (1 - β) / (c * smbaBhSq B_h M_h L_max)
  set κ₂ : ℝ := (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2
  have hrhs_int : Integrable (fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀
      (fun t ↦ ξ t s) k - hilbertProj XStar hneXStar hclXStar hconvXStar
        (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
      κ₁ * Metric.infDist (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
      κ₂) μ :=
    (hv_int.sub (hd_int.const_mul κ₁)).add (integrable_const κ₂)
  have hint := integral_mono_ae integrable_condExp hrhs_int hce
  rw [integral_condExp ((strictPrefixFiltration ξ hξ.measurable).le k)] at hint
  have heq : ∫ s, (‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
      κ₁ * Metric.infDist (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
      κ₂) ∂μ =
      ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
      κ₁ * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ + κ₂ := by
    have h1 := integral_add (hv_int.sub (hd_int.const_mul κ₁)) (integrable_const κ₂)
    have h2 := integral_sub hv_int (hd_int.const_mul κ₁)
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
    linarith
  exact hint.trans_eq heq

/-- Full-expectation form of the fundamental SMBA recurrence under `x₀ ∈ Y`. -/
theorem lemma_main_reccSMBA_expectation {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 :=
  lemma_main_reccSMBA_expectation_of_mem hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar hξ
    hX hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun t ↦ ξ t s) k

/-- Unconditional full-expectation form of the fundamental SMBA recurrence valid for all `k ≥ 1`
without requiring `x₀ ∈ Y`. -/
theorem lemma_main_reccSMBA_expectation_of_pos {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} (x₀ : E) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj XStar hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj XStar hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 :=
  lemma_main_reccSMBA_expectation_of_mem hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar hξ
    hX hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem_of_pos Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) hk

end MainRecurrence

end Papers.arxiv_2402_15016

end
