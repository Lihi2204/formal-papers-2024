module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.OpenLoopBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Affine Cost Transformations and Affine Bellman Mismatch Functionals

Affine cost transformation `affineMDP M α₁ α₂` (for `α₁ > 0`), value and Bellman operator
scaling (`lem:alpha-beta`), DP-solvability and stability preservation, alternative one-step
lookahead assumptions (`ass:N1_alt`, `ass:N2_alt`), affine Bellman mismatch functionals
(`def:bellman_mismatch_alpha`), and constant-shift invariance lemmas.

## Main declarations

* `Papers.arxiv_2402_08813.affineMDP`: transformed MDP with cost `α₁ * c(s, a) + α₂`.
* `Papers.arxiv_2402_08813.valueFn_affineMDP`,
  `Papers.arxiv_2402_08813.policyValueFun_affineMDP`,
  `Papers.arxiv_2402_08813.isOptimalPolicy_affineMDP_iff`,
  `Papers.arxiv_2402_08813.optValueFun_affineMDP`,
  `Papers.arxiv_2402_08813.eWeightedNorm_valueFn_affineMDP_sub_opt`,
  `Papers.arxiv_2402_08813.eWeightedNorm_valueFn_affineMDP_sub_optValueFun`,
  `Papers.arxiv_2402_08813.norm_weightedSupFun_affineMDP_sub_optValueFun`,
  `Papers.arxiv_2402_08813.norm_policyValueFun_affineMDP_sub_optValueFun`:
  value scaling identities (`lem:alpha-beta` parts 1–3).
* `Papers.arxiv_2402_08813.isDPSolvable_affineMDP`,
  `Papers.arxiv_2402_08813.isPolicyStable_affineMDP_iff`,
  `Papers.arxiv_2402_08813.assmDPSolvable_affineMDP`,
  `Papers.arxiv_2402_08813.assmStability_affineMDP`: preservation of DP-solvability and
  `(κ, w)`-policy stability under affine cost transformations (`main.tex:584-586`).
* `Papers.arxiv_2402_08813.AssmN1Alt`, `Papers.arxiv_2402_08813.AssmN2Alt`,
  `Papers.arxiv_2402_08813.bellmanMismatchPairAlpha`,
  `Papers.arxiv_2402_08813.bellmanMismatchPolicyAlpha`,
  `Papers.arxiv_2402_08813.bellmanOptMismatchERealAlpha`,
  `Papers.arxiv_2402_08813.bellmanMaxMismatchAlpha`: alternative lookahead assumptions and
  affine Bellman mismatch functionals (`ass:N1_alt`, `ass:N2_alt`, `def:bellman_mismatch_alpha`).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`, Section 3.5):
* `main.tex:562-578` (`lem:alpha-beta`): `affineMDP`, `valueFn_affineMDP`,
  `isOptimalPolicy_affineMDP_iff`, `optValueFun_affineMDP`,
  `eWeightedNorm_valueFn_affineMDP_sub_opt`,
  `eWeightedNorm_valueFn_affineMDP_sub_optValueFun`,
  `norm_weightedSupFun_affineMDP_sub_optValueFun`,
  `norm_policyValueFun_affineMDP_sub_optValueFun`.
* `main.tex:584-593` (`ass:N1_alt`, `ass:N2_alt`): `isDPSolvable_affineMDP`,
  `isPolicyStable_affineMDP_iff`, `AssmN1Alt`, `AssmN2Alt`.
* `main.tex:597-626` (`def:bellman_mismatch_alpha`): `bellmanMismatchPairAlpha`,
  `bellmanMismatchPolicyAlpha`, `bellmanOptMismatchERealAlpha`, `bellmanMaxMismatchAlpha`.
* `main.tex:699`: `affineMDP_one_zero`.

## Formalization notes

None in this module (see `AffineCounterexample.lean` for an explicit infinite-action MDP
showing that `AssmOpenloop` does not generally imply `AssmN1Alt` or `AssmN2Alt` as remarked at
`main.tex:585-586`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

/-! ### 1. Affine Cost Transformation and `lem:alpha-beta` -/

section AffineMDPDef

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Affine cost transformation `M_{(α₁, α₂)}` (`main.tex:562`) keeping the kernel and discount
factor of `M` while replacing the stage cost `c(s, a)` with `α₁ * c(s, a) + α₂` (`α₁ > 0`). -/
def affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) : MDP S A where
  kernel := M.kernel
  isMarkovKernel_kernel := M.isMarkovKernel_kernel
  cost sa := α₁ * M.cost sa + α₂
  measurable_cost := (measurable_const.mul M.measurable_cost).add measurable_const
  cMin := α₁ * M.cMin + α₂
  cMin_le sa := add_le_add (mul_le_mul_of_nonneg_left (M.cMin_le sa) hα₁.le) le_rfl
  γ := M.γ
  γ_pos := M.γ_pos
  γ_lt_one := M.γ_lt_one

@[simp]
theorem affineMDP_kernel (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) :
    (affineMDP M α₁ α₂ hα₁).kernel = M.kernel :=
  by rfl

@[simp]
theorem affineMDP_cost (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (sa : S × A) :
    (affineMDP M α₁ α₂ hα₁).cost sa = α₁ * M.cost sa + α₂ :=
  by rfl

@[simp]
theorem affineMDP_cMin (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) :
    (affineMDP M α₁ α₂ hα₁).cMin = α₁ * M.cMin + α₂ :=
  by rfl

@[simp]
theorem affineMDP_γ (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) :
    (affineMDP M α₁ α₂ hα₁).γ = M.γ :=
  by rfl

@[simp]
theorem affineMDP_cMinDiv (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) :
    (affineMDP M α₁ α₂ hα₁).cMinDiv = α₁ * M.cMinDiv + α₂ / (1 - M.γ) := by
  rw [MDP.cMinDiv_def, MDP.cMinDiv_def, affineMDP_cMin, affineMDP_γ]
  ring

/-- `affineMDP M 1 0 one_pos = M` (`main.tex:699`). -/
@[simp]
theorem affineMDP_one_zero (M : MDP S A) :
    affineMDP M 1 0 one_pos = M := by
  let _ := M.kernel
  ext <;> simp

@[simp]
theorem policyNextKernel_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (π : Kernel S A) :
    policyNextKernel (affineMDP M α₁ α₂ hα₁) π = policyNextKernel M π := by
  rw [policyNextKernel_def, policyNextKernel_def, affineMDP_kernel]

@[simp]
theorem stepKernel_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (π : Kernel S A) :
    stepKernel (affineMDP M α₁ α₂ hα₁) π = stepKernel M π := by
  rw [stepKernel_def, stepKernel_def, affineMDP_kernel]

@[simp]
theorem pathMeasure_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    pathMeasure (affineMDP M α₁ α₂ hα₁) π s = pathMeasure M π s := by
  simp only [pathMeasure_def _ π s, stepKernel_affineMDP M]

theorem policyCost_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (π : Kernel S A) [IsMarkovKernel π] {s : S}
    (hc : Integrable (fun a ↦ M.cost (s, a)) (π s)) :
    policyCost (affineMDP M α₁ α₂ hα₁) π s = α₁ * policyCost M π s + α₂ := by
  rw [policyCost_def, policyCost_def]
  simp only [affineMDP_cost]
  rw [integral_add (hc.const_mul α₁) (integrable_const α₂), integral_const_mul,
    integral_const, probReal_univ, one_smul]

end AffineMDPDef

section ERealHelpers

private lemma ereal_coe_ennreal_ne_bot (r : ℝ≥0∞) : (r : EReal) ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (EReal.coe_ennreal_nonneg r)).ne'

private lemma ereal_coe_pos_mul_add {α : ℝ} (hα : 0 < α) {x y : EReal}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (α : EReal) * (x + y) = (α : EReal) * x + (α : EReal) * y := by
  induction x with
  | bot => exact absurd rfl hx
  | coe a =>
    induction y with
    | bot => exact absurd rfl hy
    | coe b =>
      rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
    | top =>
      rw [EReal.coe_add_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα),
        ← EReal.coe_mul, EReal.coe_add_top]
  | top =>
    rw [EReal.top_add_of_ne_bot hy, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα),
      EReal.top_add_of_ne_bot]
    induction y with
    | bot => exact absurd rfl hy
    | coe b => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hα)]; exact top_ne_bot

private lemma ereal_coe_pos_mul_iInf {ι : Type*} (f : ι → EReal) {α : ℝ} (hα : 0 < α) :
    (α : EReal) * (⨅ i : ι, f i) = ⨅ i : ι, (α : EReal) * f i := by
  have hmul : ∀ {x y : EReal}, x ≤ y → (α : EReal) * x ≤ (α : EReal) * y := fun h ↦
    mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hα.le)
  have hinv_cancel : ∀ x : EReal, (α : EReal) * ((α⁻¹ : ℝ) : EReal) * x = x := fun x ↦ by
    rw [← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]
  have hcancel_inv : ∀ x : EReal, ((α⁻¹ : ℝ) : EReal) * ((α : EReal) * x) = x := fun x ↦ by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul]
  refine le_antisymm (le_iInf fun i ↦ hmul (iInf_le f i)) ?_
  have hle_inv : ((α⁻¹ : ℝ) : EReal) * (⨅ i : ι, (α : EReal) * f i) ≤ ⨅ i : ι, f i := by
    refine le_iInf fun i ↦ ?_
    calc ((α⁻¹ : ℝ) : EReal) * (⨅ j : ι, (α : EReal) * f j)
        ≤ ((α⁻¹ : ℝ) : EReal) * ((α : EReal) * f i) :=
          mul_le_mul_of_nonneg_left (iInf_le _ i) (EReal.coe_nonneg.mpr (inv_nonneg.mpr hα.le))
      _ = f i := hcancel_inv (f i)
  calc ⨅ i : ι, (α : EReal) * f i
      = (α : EReal) * (((α⁻¹ : ℝ) : EReal) * (⨅ i : ι, (α : EReal) * f i)) := by
        rw [← mul_assoc, hinv_cancel]
    _ ≤ (α : EReal) * (⨅ i : ι, f i) := hmul hle_inv

private lemma ereal_add_coe_cancel (x : EReal) (r : ℝ) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private lemma ereal_iInf_add_coe {ι : Type*} (f : ι → EReal) (r : ℝ) :
    (⨅ i : ι, (f i + (r : EReal))) = (⨅ i : ι, f i) + (r : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add (iInf_le f i) le_rfl)
  have h1 : (⨅ i : ι, (f i + (r : EReal))) + ((-r : ℝ) : EReal) ≤ ⨅ i : ι, f i := by
    refine le_iInf fun i ↦ ?_
    calc (⨅ j : ι, (f j + (r : EReal))) + ((-r : ℝ) : EReal)
        ≤ (f i + (r : EReal)) + ((-r : ℝ) : EReal) := add_le_add (iInf_le _ i) le_rfl
      _ = f i := ereal_add_coe_cancel (f i) r
  calc ⨅ i : ι, (f i + (r : EReal))
      = (⨅ i : ι, (f i + (r : EReal))) + ((-r : ℝ) : EReal) + (r : EReal) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ ≤ (⨅ i : ι, f i) + (r : EReal) := add_le_add h1 le_rfl

private lemma ereal_affine_le_iff {α : ℝ} (hα : 0 < α) (c : ℝ) (x y : EReal) :
    (α : EReal) * x + (c : EReal) ≤ (α : EReal) * y + (c : EReal) ↔ x ≤ y := by
  constructor
  · intro hle
    have hsub := add_le_add hle (le_refl ((-c : ℝ) : EReal))
    rw [ereal_add_coe_cancel, ereal_add_coe_cancel] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.mpr (inv_pos.mpr hα).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul,
      ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul] at hmul
  · intro hle
    exact add_le_add (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hα.le)) le_rfl

private lemma ereal_affine_eq_iff {α : ℝ} (hα : 0 < α) (c : ℝ) (x y : EReal) :
    (α : EReal) * x + (c : EReal) = (α : EReal) * y + (c : EReal) ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((ereal_affine_le_iff hα c x y).mp h.le)
      ((ereal_affine_le_iff hα c y x).mp h.symm.le),
    fun h ↦ by rw [h]⟩

end ERealHelpers

section ShiftAndAffineAlgebra

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Constant-shift identity for `extIntegral` of a measurable function bounded below. -/
theorem extIntegral_const_add {X : Type*} [MeasurableSpace X] {v : X → ℝ} (hv : Measurable v)
    {b : ℝ} (hb : ∀ x, b ≤ v x) (c : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    extIntegral (fun x ↦ v x + c) μ = extIntegral v μ + (c : EReal) := by
  have hb' : ∀ x, b + c ≤ v x + c := fun x ↦ add_le_add (hb x) le_rfl
  rw [extIntegral_eq_coe_add_lintegral_sub (hv.add_const c) hb' μ,
    extIntegral_eq_coe_add_lintegral_sub hv hb μ]
  have hsub : (fun x ↦ ENNReal.ofReal (v x + c - (b + c))) =
      fun x ↦ ENNReal.ofReal (v x - b) := funext fun x ↦ by congr 1; ring
  rw [hsub, EReal.coe_add, add_assoc, add_comm (c : EReal) _, ← add_assoc]

/-- Positive scalar multiplication identity for `extIntegral` of a measurable function bounded
below. -/
theorem extIntegral_const_mul {X : Type*} [MeasurableSpace X] {v : X → ℝ} (hv : Measurable v)
    {b : ℝ} (hb : ∀ x, b ≤ v x) {α : ℝ} (hα : 0 < α) (μ : Measure X) [IsProbabilityMeasure μ] :
    extIntegral (fun x ↦ α * v x) μ = (α : EReal) * extIntegral v μ := by
  have hb' : ∀ x, α * b ≤ α * v x := fun x ↦ mul_le_mul_of_nonneg_left (hb x) hα.le
  rw [extIntegral_eq_coe_add_lintegral_sub (hv.const_mul α) hb' μ,
    extIntegral_eq_coe_add_lintegral_sub hv hb μ]
  have hsub : (fun x ↦ ENNReal.ofReal (α * v x - α * b)) =
      fun x ↦ ENNReal.ofReal α * ENNReal.ofReal (v x - b) := funext fun x ↦ by
    rw [← mul_sub, ENNReal.ofReal_mul hα.le]
  have hm_sub : Measurable fun x ↦ ENNReal.ofReal (v x - b) :=
    ENNReal.measurable_ofReal.comp (hv.sub measurable_const)
  rw [hsub, lintegral_const_mul _ hm_sub, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left hα.le, EReal.coe_mul,
    ereal_coe_pos_mul_add hα (EReal.coe_ne_bot b) (ereal_coe_ennreal_ne_bot _)]

/-- Constant-shift identity for `bellmanActionEReal`. -/
theorem bellmanActionEReal_add_const (M : MDP S A) {v : S → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ s', b ≤ v s') (c : ℝ) (s : S) (a : A) :
    bellmanActionEReal M (fun s' ↦ v s' + c) s a =
      bellmanActionEReal M v s a + ((M.γ * c : ℝ) : EReal) := by
  rw [bellmanActionEReal_def, bellmanActionEReal_def, extIntegral_const_add hv hb c,
    ereal_coe_pos_mul_add M.γ_pos (extIntegral_ne_bot_of_bddBelow hb _) (EReal.coe_ne_bot c),
    ← EReal.coe_mul, add_assoc]

/-- Constant-shift identity for `bellmanOpEReal`. -/
theorem bellmanOpEReal_add_const (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') (c : ℝ) (s : S) :
    bellmanOpEReal M π (fun s' ↦ v s' + c) s =
      bellmanOpEReal M π v s + ((M.γ * c : ℝ) : EReal) := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  rw [bellmanOpEReal_def, bellmanOpEReal_def, extIntegral_const_add hv hb c,
    ereal_coe_pos_mul_add M.γ_pos (extIntegral_ne_bot_of_bddBelow hb _) (EReal.coe_ne_bot c),
    ← EReal.coe_mul, add_assoc]

/-- Constant-shift identity for `bellmanOptOpEReal`. -/
theorem bellmanOptOpEReal_add_const (M : MDP S A) {v : S → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ s', b ≤ v s') (c : ℝ) (s : S) :
    bellmanOptOpEReal M (fun s' ↦ v s' + c) s =
      bellmanOptOpEReal M v s + ((M.γ * c : ℝ) : EReal) := by
  rw [bellmanOptOpEReal_def, bellmanOptOpEReal_def]
  simp_rw [bellmanActionEReal_add_const M hv hb c s]
  exact ereal_iInf_add_coe (bellmanActionEReal M v s) (M.γ * c)

/-- One-step greedy sets are invariant under adding a constant to the value function. -/
theorem greedySet_add_const (M : MDP S A) {v : S → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ s', b ≤ v s') (c : ℝ) :
    greedySet M (fun s' ↦ v s' + c) = greedySet M v := by
  ext π
  simp only [mem_greedySet_iff]
  constructor
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    have hs := h s
    rw [bellmanOpEReal_add_const M π hv hb c s, bellmanOptOpEReal_add_const M hv hb c s] at hs
    have hsub := congrArg (· + ((-(M.γ * c) : ℝ) : EReal)) hs
    simpa only [ereal_add_coe_cancel] using hsub
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    rw [bellmanOpEReal_add_const M π hv hb c s, bellmanOptOpEReal_add_const M hv hb c s, h s]

/-- Constant-shift identity for `bellmanOpReal` when `v` is integrable under `P_π(·|s)`. -/
theorem bellmanOpReal_add_const (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {v : S → ℝ} {s : S} (hv : Integrable v (policyNextKernel M π s)) (c : ℝ) :
    bellmanOpReal M π (fun s' ↦ v s' + c) s = bellmanOpReal M π v s + M.γ * c := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  rw [bellmanOpReal_def, bellmanOpReal_def, integral_add hv (integrable_const c),
    integral_const, probReal_univ, one_smul]
  ring

/-- Constant-shift identity for `bellmanOptOpReal`. -/
theorem bellmanOptOpReal_add_const (M : MDP S A) {v : S → ℝ} (hv : Measurable v) {b : ℝ}
    (hb : ∀ s', b ≤ v s') (c : ℝ) {s : S} (htop : bellmanOptOpEReal M v s ≠ ⊤) :
    bellmanOptOpReal M (fun s' ↦ v s' + c) s = bellmanOptOpReal M v s + M.γ * c := by
  have h1 := coe_bellmanOptOpReal_eq_of_ne_top M hb htop
  have htop' : bellmanOptOpEReal M (fun s' ↦ v s' + c) s ≠ ⊤ := by
    rw [bellmanOptOpEReal_add_const M hv hb c s]
    exact EReal.add_ne_top htop (EReal.coe_ne_top _)
  have h2 := coe_bellmanOptOpReal_eq_of_ne_top M (fun s' ↦ add_le_add (hb s') le_rfl) htop'
  rw [bellmanOptOpEReal_add_const M hv hb c s, ← h1, ← EReal.coe_add] at h2
  exact EReal.coe_eq_coe_iff.mp h2

private lemma affine_const_shift_id (M : MDP S A) (α₂ : ℝ) :
    (α₂ : EReal) + ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal) = ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
  rw [← EReal.coe_add]
  congr 1
  field_simp [M.one_sub_γ_pos.ne']
  ring

private lemma affine_const_shift_id' (M : MDP S A) (α₂ : ℝ) :
    ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal) + (α₂ : EReal) = ((α₂ / (1 - M.γ) : ℝ) : EReal) :=
  (add_comm _ _).trans (affine_const_shift_id M α₂)

/-- Scaling of `bellmanActionEReal` under `affineMDP M α₁ α₂` evaluated at
`α₁ * v + α₂ / (1 - γ)`. -/
theorem bellmanActionEReal_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') (s : S) (a : A) :
    bellmanActionEReal (affineMDP M α₁ α₂ hα₁)
        (fun s' ↦ α₁ * v s' + α₂ / (1 - M.γ)) s a =
      (α₁ : EReal) * bellmanActionEReal M v s a + ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
  have hmul : Measurable fun s' ↦ α₁ * v s' := hv.const_mul α₁
  have hbm : ∀ s', α₁ * b ≤ α₁ * v s' := fun s' ↦ mul_le_mul_of_nonneg_left (hb s') hα₁.le
  have hγv_bot : (M.γ : EReal) * extIntegral v (M.kernel (s, a)) ≠ ⊥ := by
    have hbot := extIntegral_ne_bot_of_bddBelow hb (M.kernel (s, a))
    induction he : extIntegral v (M.kernel (s, a)) with
    | bot => exact absurd he hbot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr M.γ_pos)]; exact top_ne_bot
  rw [bellmanActionEReal_def, bellmanActionEReal_def, affineMDP_cost, affineMDP_kernel,
    affineMDP_γ, extIntegral_const_add hmul hbm (α₂ / (1 - M.γ)),
    extIntegral_const_mul hv hb hα₁,
    ereal_coe_pos_mul_add M.γ_pos
      (by
        rw [← extIntegral_const_mul hv hb hα₁]
        exact extIntegral_ne_bot_of_bddBelow hbm _)
      (EReal.coe_ne_bot _),
    mul_left_comm (M.γ : EReal) (α₁ : EReal), ← EReal.coe_mul, EReal.coe_add]
  have hshift :
      ((α₁ * M.cost (s, a) : ℝ) : EReal) + (α₂ : EReal) +
        ((α₁ : EReal) * ((M.γ : EReal) * extIntegral v (M.kernel (s, a))) +
          ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal)) =
        (((α₁ * M.cost (s, a) : ℝ) : EReal) +
          (α₁ : EReal) * ((M.γ : EReal) * extIntegral v (M.kernel (s, a)))) +
          ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
    calc ((α₁ * M.cost (s, a) : ℝ) : EReal) + (α₂ : EReal) +
          ((α₁ : EReal) * ((M.γ : EReal) * extIntegral v (M.kernel (s, a))) +
            ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal))
        = ((α₁ * M.cost (s, a) : ℝ) : EReal) +
            ((α₁ : EReal) * ((M.γ : EReal) * extIntegral v (M.kernel (s, a)))) +
            ((α₂ : EReal) + ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal)) := by ac_rfl
      _ = _ := by rw [affine_const_shift_id M α₂]
  rw [hshift, EReal.coe_mul,
    ← ereal_coe_pos_mul_add hα₁ (EReal.coe_ne_bot _) hγv_bot]

/-- Scaling of `bellmanOpEReal` under `affineMDP M α₁ α₂` evaluated at
`α₁ * v + α₂ / (1 - γ)`. -/
theorem bellmanOpEReal_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (π : Kernel S A) [IsMarkovKernel π] {v : S → ℝ} (hv : Measurable v)
    {b : ℝ} (hb : ∀ s', b ≤ v s') (s : S) :
    bellmanOpEReal (affineMDP M α₁ α₂ hα₁) π
        (fun s' ↦ α₁ * v s' + α₂ / (1 - M.γ)) s =
      (α₁ : EReal) * bellmanOpEReal M π v s + ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hm_cost : Measurable fun a ↦ M.cost (s, a) :=
    M.measurable_cost.comp measurable_prodMk_left
  have hb_cost : ∀ a, M.cMin ≤ M.cost (s, a) := fun a ↦ M.cMin_le (s, a)
  have hc_mul : Measurable fun a ↦ α₁ * M.cost (s, a) := hm_cost.const_mul α₁
  have hbc_mul : ∀ a, α₁ * M.cMin ≤ α₁ * M.cost (s, a) :=
    fun a ↦ mul_le_mul_of_nonneg_left (hb_cost a) hα₁.le
  have hmul : Measurable fun s' ↦ α₁ * v s' := hv.const_mul α₁
  have hbm : ∀ s', α₁ * b ≤ α₁ * v s' := fun s' ↦ mul_le_mul_of_nonneg_left (hb s') hα₁.le
  have hγv_bot : (M.γ : EReal) * extIntegral v (policyNextKernel M π s) ≠ ⊥ := by
    have hbot := extIntegral_ne_bot_of_bddBelow hb (policyNextKernel M π s)
    induction he : extIntegral v (policyNextKernel M π s) with
    | bot => exact absurd he hbot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr M.γ_pos)]; exact top_ne_bot
  have hc_bot : (α₁ : EReal) * extIntegral (fun a ↦ M.cost (s, a)) (π s) ≠ ⊥ := by
    rw [← extIntegral_const_mul hm_cost hb_cost hα₁]
    exact extIntegral_ne_bot_of_bddBelow hbc_mul _
  rw [bellmanOpEReal_def, bellmanOpEReal_def, policyNextKernel_affineMDP, affineMDP_γ]
  simp only [affineMDP_cost]
  rw [extIntegral_const_add hc_mul hbc_mul α₂, extIntegral_const_mul hm_cost hb_cost hα₁,
    extIntegral_const_add hmul hbm (α₂ / (1 - M.γ)), extIntegral_const_mul hv hb hα₁,
    ereal_coe_pos_mul_add M.γ_pos
      (by
        rw [← extIntegral_const_mul hv hb hα₁]
        exact extIntegral_ne_bot_of_bddBelow hbm _)
      (EReal.coe_ne_bot _),
    mul_left_comm (M.γ : EReal) (α₁ : EReal), ← EReal.coe_mul]
  have hshift :
      (α₁ : EReal) * extIntegral (fun a ↦ M.cost (s, a)) (π s) + (α₂ : EReal) +
        ((α₁ : EReal) * ((M.γ : EReal) * extIntegral v (policyNextKernel M π s)) +
          ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal)) =
        ((α₁ : EReal) * extIntegral (fun a ↦ M.cost (s, a)) (π s) +
          (α₁ : EReal) * ((M.γ : EReal) * extIntegral v (policyNextKernel M π s))) +
          ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
    calc (α₁ : EReal) * extIntegral (fun a ↦ M.cost (s, a)) (π s) + (α₂ : EReal) +
          ((α₁ : EReal) * ((M.γ : EReal) * extIntegral v (policyNextKernel M π s)) +
            ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal))
        = (α₁ : EReal) * extIntegral (fun a ↦ M.cost (s, a)) (π s) +
            (α₁ : EReal) * ((M.γ : EReal) * extIntegral v (policyNextKernel M π s)) +
            ((α₂ : EReal) + ((M.γ * (α₂ / (1 - M.γ)) : ℝ) : EReal)) := by ac_rfl
      _ = _ := by rw [affine_const_shift_id M α₂]
  rw [hshift, ← ereal_coe_pos_mul_add hα₁ (extIntegral_ne_bot_of_bddBelow hb_cost (π s)) hγv_bot]

/-- Scaling of `bellmanOptOpEReal` under `affineMDP M α₁ α₂` evaluated at
`α₁ * v + α₂ / (1 - γ)`. -/
theorem bellmanOptOpEReal_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') (s : S) :
    bellmanOptOpEReal (affineMDP M α₁ α₂ hα₁)
        (fun s' ↦ α₁ * v s' + α₂ / (1 - M.γ)) s =
      (α₁ : EReal) * bellmanOptOpEReal M v s + ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
  rw [bellmanOptOpEReal_def, bellmanOptOpEReal_def]
  simp_rw [bellmanActionEReal_affineMDP M α₁ α₂ hα₁ hv hb s]
  rw [ereal_iInf_add_coe, ereal_coe_pos_mul_iInf _ hα₁]

/-- Real-valued scaling of `bellmanOptOpReal` under `affineMDP M α₁ α₂`. -/
theorem bellmanOptOpReal_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') {s : S}
    (htop : bellmanOptOpEReal M v s ≠ ⊤) :
    bellmanOptOpReal (affineMDP M α₁ α₂ hα₁)
        (fun s' ↦ α₁ * v s' + α₂ / (1 - M.γ)) s =
      α₁ * bellmanOptOpReal M v s + α₂ / (1 - M.γ) := by
  have h1 := coe_bellmanOptOpReal_eq_of_ne_top M hb htop
  have htop' : bellmanOptOpEReal (affineMDP M α₁ α₂ hα₁)
      (fun s' ↦ α₁ * v s' + α₂ / (1 - M.γ)) s ≠ ⊤ := by
    rw [bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hv hb s]
    refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    rw [← h1, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hb' : ∀ s', α₁ * b + α₂ / (1 - M.γ) ≤ α₁ * v s' + α₂ / (1 - M.γ) :=
    fun s' ↦ add_le_add (mul_le_mul_of_nonneg_left (hb s') hα₁.le) le_rfl
  have h2 := coe_bellmanOptOpReal_eq_of_ne_top (affineMDP M α₁ α₂ hα₁) hb' htop'
  rw [bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hv hb s, ← h1, ← EReal.coe_mul,
    ← EReal.coe_add] at h2
  exact EReal.coe_eq_coe_iff.mp h2

/-- `Lemma 6`, part 1 (`main.tex:568`):
`V^\pi_{\boldsymbol{\alpha}}(s) = \alpha_1 V^\pi(s) + \alpha_2 / (1 - \gamma)` in `EReal`,
valid for all Markov policies `π` (even when `valueFn M π s = ⊤`). -/
theorem valueFn_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    valueFn (affineMDP M α₁ α₂ hα₁) π s =
      (α₁ : EReal) * valueFn M π s + ((α₂ / (1 - M.γ) : ℝ) : EReal) := by
  rw [valueFn_def, valueFn_def, affineMDP_cMinDiv, pathMeasure_affineMDP]
  have hterm : ∀ t : ℕ,
      ENNReal.ofReal ((affineMDP M α₁ α₂ hα₁).γ ^ t) *
        ∫⁻ ω, ENNReal.ofReal ((affineMDP M α₁ α₂ hα₁).cost (ω t) -
          (affineMDP M α₁ α₂ hα₁).cMin) ∂(pathMeasure M π s) =
      ENNReal.ofReal α₁ * (ENNReal.ofReal (M.γ ^ t) *
        ∫⁻ ω, ENNReal.ofReal (M.cost (ω t) - M.cMin) ∂(pathMeasure M π s)) := fun t ↦ by
    have heq : (fun ω : ℕ → S × A ↦
          ENNReal.ofReal ((affineMDP M α₁ α₂ hα₁).cost (ω t) -
            (affineMDP M α₁ α₂ hα₁).cMin)) =
        fun ω ↦ ENNReal.ofReal α₁ * ENNReal.ofReal (M.cost (ω t) - M.cMin) := funext fun ω ↦ by
      simp only [affineMDP_cost, affineMDP_cMin]
      rw [show α₁ * M.cost (ω t) + α₂ - (α₁ * M.cMin + α₂) = α₁ * (M.cost (ω t) - M.cMin) by ring,
        ENNReal.ofReal_mul hα₁.le]
    have hm : Measurable fun ω : ℕ → S × A ↦ ENNReal.ofReal (M.cost (ω t) - M.cMin) :=
      ENNReal.measurable_ofReal.comp
        ((M.measurable_cost.comp (measurable_pi_apply t)).sub measurable_const)
    rw [affineMDP_γ, heq, lintegral_const_mul _ hm, mul_left_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hα₁.le,
    ereal_coe_pos_mul_add hα₁ (EReal.coe_ne_bot _) (ereal_coe_ennreal_ne_bot _),
    ← EReal.coe_mul, EReal.coe_add, add_assoc, add_comm ((α₂ / (1 - M.γ) : ℝ) : EReal) _,
    ← add_assoc]

/-- Pointwise-to-`WeightedSupFun` scaling identity for `policyValueFun` under `affineMDP`. -/
theorem policyValueFun_affineMDP (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π)
    (hπ_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π) :
    policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπ_α =
      α₁ • policyValueFun M hw hπ + constWeightedSupFun hw (α₂ / (1 - M.γ)) := by
  ext s
  have h1 : (policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπ_α s : EReal) =
      ((α₁ * policyValueFun M hw hπ s + α₂ / (1 - M.γ) : ℝ) : EReal) := by
    rw [← valueFn_eq_coe_policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπ_α s,
      valueFn_affineMDP M α₁ α₂ hα₁ π s, valueFn_eq_coe_policyValueFun M hw hπ s,
      ← EReal.coe_mul, ← EReal.coe_add]
  simpa [WeightedSupFun.coe_add, WeightedSupFun.coe_smul] using EReal.coe_eq_coe_iff.mp h1

/-- `Lemma 6`, part 2 (`main.tex:569`): optimality of a policy is preserved
by affine cost transformations with `α₁ > 0`. -/
theorem isOptimalPolicy_affineMDP_iff (M : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (π : Kernel S A) [IsMarkovKernel π] :
    IsOptimalPolicy (affineMDP M α₁ α₂ hα₁) π ↔ IsOptimalPolicy M π := by
  simp only [isOptimalPolicy_iff, valueFn_affineMDP,
    ereal_affine_le_iff hα₁ (α₂ / (1 - M.γ))]

/-- Preservation of `IsDPSolvable` under `affineMDP` (`main.tex:585`). -/
theorem isDPSolvable_affineMDP {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : IsDPSolvable M w) :
    IsDPSolvable (affineMDP M α₁ α₂ hα₁) w := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  let c : ℝ := α₂ / (1 - M.γ)
  let cFun : WeightedSupFun S w := constWeightedSupFun hw c
  have hcFun_eq : (cFun : S → ℝ) = fun _ ↦ c := funext (constWeightedSupFun_apply hw c)
  have hcFun_m : Measurable cFun := hcFun_eq ▸ measurable_const
  have unshift : ∀ u : WeightedSupFun S w,
      u ∈ valueSet (affineMDP M α₁ α₂ hα₁) w →
      α₁⁻¹ • (u - cFun) ∈ valueSet M w := fun u hu ↦ by
    obtain ⟨hu_m, hu_lb⟩ := mem_valueSet_iff.mp hu
    refine mem_valueSet_iff.mpr ⟨(hu_m.sub hcFun_m).const_smul α₁⁻¹, fun s ↦ ?_⟩
    have hs := hu_lb s
    rw [affineMDP_cMinDiv] at hs
    have hmul : α₁⁻¹ * (α₁ * M.cMinDiv + c - c) ≤ α₁⁻¹ * (u s - c) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs c) (inv_pos.mpr hα₁).le
    have hlhs : α₁⁻¹ * (α₁ * M.cMinDiv + c - c) = M.cMinDiv := by
      rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hα₁.ne', one_mul]
    rw [hlhs] at hmul
    simpa [WeightedSupFun.coe_smul, WeightedSupFun.coe_sub, cFun] using hmul
  have eq_shift : ∀ u : WeightedSupFun S w,
      (fun s' ↦ α₁ * (α₁⁻¹ • (u - cFun)) s' + c) = u := fun u ↦ by
    funext s'
    simp only [WeightedSupFun.coe_smul, WeightedSupFun.coe_sub, cFun, constWeightedSupFun_apply]
    field_simp [hα₁.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u hu s
    have hv := unshift u hu
    have hv_m := (mem_valueSet_iff.mp hv).1
    have hv_lb := (mem_valueSet_iff.mp hv).2
    have htop := hDP.opt_ne_top _ hv s
    have heq := bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hv_m hv_lb s
    rw [eq_shift u] at heq
    rw [heq]
    refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    have hbot := bellmanOptOpEReal_ne_bot_of_bddBelow M hv_lb s
    induction hval : bellmanOptOpEReal M (⇑(α₁⁻¹ • (u - cFun))) s with
    | bot => exact absurd hval hbot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
    | top => exact absurd hval htop
  · intro u hu
    have hv := unshift u hu
    have hv_m := (mem_valueSet_iff.mp hv).1
    have hv_lb := (mem_valueSet_iff.mp hv).2
    obtain ⟨v', hv'_mem, hv'_eq⟩ := hDP.opt_mapsTo _ hv
    obtain ⟨hv'_m, hv'_lb⟩ := mem_valueSet_iff.mp hv'_mem
    refine ⟨α₁ • v' + cFun, mem_valueSet_iff.mpr
      ⟨(hv'_m.const_smul α₁).add hcFun_m, fun s ↦ ?_⟩, fun s ↦ ?_⟩
    · rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
        affineMDP_cMinDiv]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv'_lb s) hα₁.le) le_rfl
    · have hreal := bellmanOptOpReal_affineMDP M α₁ α₂ hα₁ hv_m hv_lb (hDP.opt_ne_top _ hv s)
      rw [eq_shift u] at hreal
      rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
        hv'_eq s, ← hreal]
  · obtain ⟨Vstar, hVstar_mem, hVstar_le, ⟨πstar, hπstar_mk, hπstar_eq⟩, hVstar_bell⟩ :=
      hDP.exists_optVal
    obtain ⟨hVstar_m, hVstar_lb⟩ := mem_valueSet_iff.mp hVstar_mem
    refine ⟨α₁ • Vstar + cFun, mem_valueSet_iff.mpr
      ⟨(hVstar_m.const_smul α₁).add hcFun_m, fun s ↦ ?_⟩, ?_,
      ⟨πstar, hπstar_mk, fun s ↦ ?_⟩, fun s ↦ ?_⟩
    · rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
        affineMDP_cMinDiv]
      exact add_le_add (mul_le_mul_of_nonneg_left (hVstar_lb s) hα₁.le) le_rfl
    · intro π _ s
      rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
        EReal.coe_add, EReal.coe_mul, valueFn_affineMDP]
      exact add_le_add (mul_le_mul_of_nonneg_left (hVstar_le π s)
        (EReal.coe_nonneg.mpr hα₁.le)) le_rfl
    · rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
        EReal.coe_add, EReal.coe_mul, valueFn_affineMDP, hπstar_eq s]
    · have hfn : (⇑(α₁ • Vstar + cFun) : S → ℝ) = fun s' ↦ α₁ * Vstar s' + c := by
        funext s'; simp [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, cFun]
      rw [hfn, bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hVstar_m hVstar_lb s, hVstar_bell s]
      simp only [EReal.coe_add, EReal.coe_mul, c]

/-- `Lemma 6`, part 2 (`main.tex:570`):
`V^\star_{\boldsymbol{\alpha}} = \alpha_1 V^\star + \alpha_2 / (1 - \gamma)`. -/
theorem optValueFun_affineMDP {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : IsDPSolvable M w) :
    optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) =
      α₁ • optValueFun hDP + constWeightedSupFun hw (α₂ / (1 - M.γ)) := by
  symm
  refine eq_optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) ?_ ?_
  · intro π _ s
    rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
      EReal.coe_add, EReal.coe_mul, valueFn_affineMDP]
    exact add_le_add (mul_le_mul_of_nonneg_left (optValueFun_le_valueFn hDP π s)
      (EReal.coe_nonneg.mpr hα₁.le)) le_rfl
  · obtain ⟨πstar, hπstar_mk, hπstar_eq⟩ := exists_policy_valueFn_eq_optValueFun hDP
    refine ⟨πstar, hπstar_mk, fun s ↦ ?_⟩
    rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
      EReal.coe_add, EReal.coe_mul, valueFn_affineMDP, hπstar_eq s]

/-- `Lemma 6`, part 3 (`main.tex:571-573`):
extended-real weighted difference norm
`‖V^\pi_{\boldsymbol{\alpha}} - V^\star_{\boldsymbol{\alpha}}‖_w = \alpha_1 ‖V^\pi - V^\star‖_w`
for any Markov policy `π` and weight function `w : S → [1, ∞)`, without requiring
`(κ, w)`-policy stability. -/
theorem eWeightedNorm_valueFn_affineMDP_sub_opt {M : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {πstar : Kernel S A} [IsMarkovKernel πstar] (hopt : IsOptimalPolicy M πstar)
    (hfin : ∀ s, valueFn M πstar s ≠ ⊤)
    (π : Kernel S A) [IsMarkovKernel π] :
    ⨆ s : S, (valueFn (affineMDP M α₁ α₂ hα₁) π s -
        valueFn (affineMDP M α₁ α₂ hα₁) πstar s).toENNReal / ENNReal.ofReal (w s) =
      ENNReal.ofReal α₁ *
        ⨆ s : S, (valueFn M π s - valueFn M πstar s).toENNReal / ENNReal.ofReal (w s) := by
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun s ↦ ?_
  have hbot_star : valueFn M πstar s ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (cMinDiv_le_valueFn M πstar s))
  have hbot_pi : valueFn M π s ≠ ⊥ :=
    ne_bot_of_le_ne_bot hbot_star ((isOptimalPolicy_iff M πstar).mp hopt π s)
  set vstar : ℝ := (valueFn M πstar s).toReal
  have hvstar : valueFn M πstar s = (vstar : EReal) :=
    (EReal.coe_toReal (hfin s) hbot_star).symm
  rw [valueFn_affineMDP, valueFn_affineMDP, hvstar]
  by_cases htop : valueFn M π s = ⊤
  · rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα₁), EReal.top_add_coe,
      ← EReal.coe_mul α₁ vstar, ← EReal.coe_add, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.toENNReal_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα₁).ne']
  · set v : ℝ := (valueFn M π s).toReal
    have hv : valueFn M π s = (v : EReal) := (EReal.coe_toReal htop hbot_pi).symm
    have hws : 0 < w s := zero_lt_one.trans_le (hw s)
    rw [hv, ← EReal.coe_mul α₁ v, ← EReal.coe_add, ← EReal.coe_mul α₁ vstar, ← EReal.coe_add,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_div_of_pos hws, ← ENNReal.ofReal_div_of_pos hws,
      show (α₁ * v + α₂ / (1 - M.γ) - (α₁ * vstar + α₂ / (1 - M.γ))) / w s =
        α₁ * ((v - vstar) / w s) by ring,
      ENNReal.ofReal_mul hα₁.le]

/-- `Lemma 6`, part 3 (`main.tex:571-573`), in terms of `optValueFun`:
`‖V^\pi_{\boldsymbol{\alpha}} - V^\star_{\boldsymbol{\alpha}}‖_w = \alpha_1 ‖V^\pi - V^\star‖_w`
for any Markov policy `π` and weight function `w : S → [1, ∞)` without requiring
`(κ, w)`-policy stability. -/
theorem eWeightedNorm_valueFn_affineMDP_sub_optValueFun {M : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : IsDPSolvable M w)
    (π : Kernel S A) [IsMarkovKernel π] :
    ⨆ s : S, (valueFn (affineMDP M α₁ α₂ hα₁) π s -
        (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) s : EReal)).toENNReal /
        ENNReal.ofReal (w s) =
      ENNReal.ofReal α₁ *
        ⨆ s : S, (valueFn M π s - (optValueFun hDP s : EReal)).toENNReal /
          ENNReal.ofReal (w s) := by
  obtain ⟨πstar, hπstar_mk, hπstar_eq⟩ := exists_policy_valueFn_eq_optValueFun hDP
  have : IsMarkovKernel πstar := hπstar_mk
  have hopt : IsOptimalPolicy M πstar := (isOptimalPolicy_iff M πstar).mpr fun π' _ s ↦ by
    rw [hπstar_eq s]
    exact optValueFun_le_valueFn hDP π' s
  have hfin : ∀ s, valueFn M πstar s ≠ ⊤ := fun s ↦ by
    rw [hπstar_eq s]
    exact EReal.coe_ne_top _
  have hπstar_α_eq : ∀ s, valueFn (affineMDP M α₁ α₂ hα₁) πstar s =
      (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) s : EReal) := fun s ↦ by
    rw [valueFn_affineMDP, hπstar_eq s, optValueFun_affineMDP hw α₁ α₂ hα₁ hDP,
      WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply,
      EReal.coe_add, EReal.coe_mul]
  simp_rw [← hπstar_eq, ← hπstar_α_eq]
  exact eWeightedNorm_valueFn_affineMDP_sub_opt hw α₁ α₂ hα₁ hopt hfin π

/-- `Lemma 6`, part 3 (`main.tex:571-573`) on `WeightedSupFun`:
if `valueFn M π` and `valueFn (affineMDP M α₁ α₂ hα₁) π` are represented by `Vπ` and `Vπ_α`
in `WeightedSupFun S w`, then
`‖Vπ_α - V^\star_{\boldsymbol{\alpha}}‖_w = \alpha_1 ‖Vπ - V^\star‖_w`
without assuming `(κ, w)`-policy stability. -/
theorem norm_weightedSupFun_affineMDP_sub_optValueFun {M : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : IsDPSolvable M w)
    {π : Kernel S A} [IsMarkovKernel π]
    {Vπ Vπ_α : WeightedSupFun S w}
    (hVπ : ∀ s, valueFn M π s = (Vπ s : EReal))
    (hVπ_α : ∀ s, valueFn (affineMDP M α₁ α₂ hα₁) π s = (Vπ_α s : EReal)) :
    ‖Vπ_α - optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP)‖ =
      α₁ * ‖Vπ - optValueFun hDP‖ := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hscale : Vπ_α = α₁ • Vπ + constWeightedSupFun hw (α₂ / (1 - M.γ)) := by
    ext s
    have h1 : (Vπ_α s : EReal) = ((α₁ * Vπ s + α₂ / (1 - M.γ) : ℝ) : EReal) := by
      rw [← hVπ_α s, valueFn_affineMDP M α₁ α₂ hα₁ π s, hVπ s,
        ← EReal.coe_mul, ← EReal.coe_add]
    rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply]
    exact EReal.coe_eq_coe_iff.mp h1
  rw [hscale, optValueFun_affineMDP hw α₁ α₂ hα₁ hDP, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hα₁.le]

/-- Equivalence of `(κ, w)`-policy stability under `affineMDP M α₁ α₂` (`main.tex:585-586`). -/
theorem isPolicyStable_affineMDP_iff {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (π : Kernel S A) [IsMarkovKernel π] :
    IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π ↔ IsPolicyStable M κ w π := by
  constructor
  · intro h
    have hint_orig : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s) := fun s ↦ by
      have hc := (h.integrable_cost s).sub (integrable_const α₂)
      have heq : (fun a ↦ M.cost (s, a)) =
          fun a ↦ α₁⁻¹ * (((affineMDP M α₁ α₂ hα₁).cost (s, a)) - α₂) := funext fun a ↦ by
        simp only [affineMDP_cost]; field_simp [hα₁.ne']; ring
      rw [heq]
      exact hc.const_mul α₁⁻¹
    obtain ⟨C, hC, hbdd⟩ := h.cost_bdd
    refine ⟨h.κ_pos, by simpa only [affineMDP_γ] using h.γ_mul_κ_lt_one, hint_orig,
      ⟨α₁⁻¹ * (C + |α₂|), mul_nonneg (inv_nonneg.mpr hα₁.le) (add_nonneg hC (abs_nonneg _)),
        fun s ↦ ?_⟩,
      by simpa only [policyNextKernel_affineMDP] using h.integrable_weight,
      by simpa only [policyNextKernel_affineMDP] using h.drift⟩
    have hs := hbdd s
    rw [policyCost_affineMDP M α₁ α₂ hα₁ π (hint_orig s)] at hs
    have h1 : α₁ * |policyCost M π s| ≤ C * w s + |α₂| := by
      have htri := abs_sub (α₁ * policyCost M π s + α₂) α₂
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hα₁] at htri
      exact htri.trans (add_le_add hs le_rfl)
    have h2 : C * w s + |α₂| ≤ (C + |α₂|) * w s := by
      have ha : |α₂| ≤ |α₂| * w s := le_mul_of_one_le_right (abs_nonneg α₂) (hw s)
      linarith
    have h3 : α₁⁻¹ * (α₁ * |policyCost M π s|) ≤ α₁⁻¹ * ((C + |α₂|) * w s) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hα₁.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα₁.ne', one_mul] at h3
    simpa only [mul_assoc] using h3
  · intro h
    have hint_aff : ∀ s, Integrable (fun a ↦ (affineMDP M α₁ α₂ hα₁).cost (s, a)) (π s) :=
      fun s ↦ by
        have hsum := ((h.integrable_cost s).const_mul α₁).add (integrable_const α₂)
        exact hsum
    obtain ⟨C, hC, hbdd⟩ := h.cost_bdd
    refine ⟨h.κ_pos, by simpa only [affineMDP_γ] using h.γ_mul_κ_lt_one, hint_aff,
      ⟨α₁ * C + |α₂|, add_nonneg (mul_nonneg hα₁.le hC) (abs_nonneg _), fun s ↦ ?_⟩,
      by simpa only [policyNextKernel_affineMDP] using h.integrable_weight,
      by simpa only [policyNextKernel_affineMDP] using h.drift⟩
    rw [policyCost_affineMDP M α₁ α₂ hα₁ π (h.integrable_cost s)]
    calc |α₁ * policyCost M π s + α₂|
        ≤ α₁ * |policyCost M π s| + |α₂| := by
          simpa only [abs_mul, abs_of_pos hα₁] using abs_add_le (α₁ * policyCost M π s) α₂
      _ ≤ α₁ * (C * w s) + |α₂| * w s :=
          add_le_add (mul_le_mul_of_nonneg_left (hbdd s) hα₁.le)
            (le_mul_of_one_le_right (abs_nonneg α₂) (hw s))
      _ = (α₁ * C + |α₂|) * w s := by ring

/-- `Lemma 6`, part 3 (`main.tex:572-573`) for `(κ, w)`-stable policies:
`‖V^\pi_{\boldsymbol{\alpha}} - V^\star_{\boldsymbol{\alpha}}‖_w = \alpha_1 ‖V^\pi - V^\star‖_w`.
-/
theorem norm_policyValueFun_affineMDP_sub_optValueFun {M : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : IsDPSolvable M w)
    {κ : ℝ} {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) :
    ‖policyValueFun (affineMDP M α₁ α₂ hα₁) hw
        ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) -
        optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP)‖ =
      α₁ * ‖policyValueFun M hw hπ - optValueFun hDP‖ :=
  norm_weightedSupFun_affineMDP_sub_optValueFun hw α₁ α₂ hα₁ hDP (π := π)
    (fun s ↦ valueFn_eq_coe_policyValueFun M hw hπ s)
    (fun s ↦ valueFn_eq_coe_policyValueFun (affineMDP M α₁ α₂ hα₁) hw
      ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) s)

/-- Preservation of `policyStableSet` under `affineMDP M α₁ α₂` (`main.tex:585-586`). -/
theorem policyStableSet_affineMDP {M : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (κ : ℝ) :
    policyStableSet (affineMDP M α₁ α₂ hα₁) κ w = policyStableSet M κ w := by
  ext π
  simp only [mem_policyStableSet_iff]
  exact ⟨fun ⟨hmk, hst⟩ ↦ ⟨hmk, (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mp hst⟩,
    fun ⟨hmk, hst⟩ ↦ ⟨hmk, (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hst⟩⟩

/-- Preservation of `AssmDPSolvable` under `affineMDP` (`main.tex:585-586`). -/
theorem assmDPSolvable_affineMDP {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    AssmDPSolvable (affineMDP M α₁ α₂ hα₁) Mhat w :=
  ⟨hDP.γ_eq, isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP, hDP.hatDP⟩

/-- Invariance of the optimal greedy set `G(V^\star)` under `affineMDP`. -/
theorem greedySet_affineMDP_origOptVal {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    greedySet (affineMDP M α₁ α₂ hα₁) (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal =
      greedySet M hDP.origOptVal := by
  ext π
  simp only [mem_greedySet_iff]
  constructor
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    have hs := h s
    rw [AssmDPSolvable.origOptVal_def] at hs
    change bellmanOpEReal (affineMDP M α₁ α₂ hα₁) π
        (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) s =
      bellmanOptOpEReal (affineMDP M α₁ α₂ hα₁)
        (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) s at hs
    have hfun : (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) =
        fun s' ↦ α₁ * hDP.origOptVal s' + α₂ / (1 - M.γ) := by
      funext s'
      rw [optValueFun_affineMDP hw α₁ α₂ hα₁ hDP.origDP, hDP.origOptVal_def,
        WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply]
    have hVm : Measurable (hDP.origOptVal : S → ℝ) := (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    have hVlb : ∀ s', M.cMinDiv ≤ hDP.origOptVal s' := (mem_valueSet_iff.mp hDP.origOptVal_mem).2
    rw [hfun, bellmanOpEReal_affineMDP M α₁ α₂ hα₁ π hVm hVlb s,
      bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hVm hVlb s] at hs
    exact (ereal_affine_eq_iff hα₁ (α₂ / (1 - M.γ)) _ _).mp hs
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    rw [AssmDPSolvable.origOptVal_def]
    change bellmanOpEReal (affineMDP M α₁ α₂ hα₁) π
        (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) s =
      bellmanOptOpEReal (affineMDP M α₁ α₂ hα₁)
        (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) s
    have hfun : (optValueFun (isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP) : S → ℝ) =
        fun s' ↦ α₁ * hDP.origOptVal s' + α₂ / (1 - M.γ) := by
      funext s'
      rw [optValueFun_affineMDP hw α₁ α₂ hα₁ hDP.origDP, hDP.origOptVal_def,
        WeightedSupFun.coe_add, WeightedSupFun.coe_smul, constWeightedSupFun_apply]
    have hVm : Measurable (hDP.origOptVal : S → ℝ) := (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    have hVlb : ∀ s', M.cMinDiv ≤ hDP.origOptVal s' := (mem_valueSet_iff.mp hDP.origOptVal_mem).2
    rw [hfun, bellmanOpEReal_affineMDP M α₁ α₂ hα₁ π hVm hVlb s,
      bellmanOptOpEReal_affineMDP M α₁ α₂ hα₁ hVm hVlb s, h s]

/-- Preservation of `AssmStability` under `affineMDP` (`main.tex:585-586`). -/
theorem assmStability_affineMDP {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) :
    AssmStability (affineMDP M α₁ α₂ hα₁) Mhat κ w
      (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) := by
  refine ⟨?_, ?_⟩
  · rw [greedySet_affineMDP_origOptVal hw α₁ α₂ hα₁ hDP, policyStableSet_affineMDP hw α₁ α₂ hα₁ κ]
    exact hStab.orig_nonempty
  · have hhat_eq : (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal = hDP.hatOptVal := by
      rw [AssmDPSolvable.hatOptVal_def, AssmDPSolvable.hatOptVal_def]
    rw [hhat_eq, policyStableSet_affineMDP hw α₁ α₂ hα₁ κ]
    exact hStab.hat_nonempty

end ShiftAndAffineAlgebra

/-! ### 2. `AssmN1Alt`, `AssmN2Alt`, Affine Mismatches, and Shift Invariance -/

section AffineMismatches

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Alternative one-step lookahead stability assumption (`ass:N1_alt`, `main.tex:588-590`):
`G_{(α₁, α₂)}(\hat V^\star) ∩ Π_S(κ, w)` is nonempty. -/
def AssmN1Alt (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) : Prop :=
  (greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty

theorem assmN1Alt_iff (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) :
    AssmN1Alt M Mhat α₁ α₂ κ hα₁ w hDP ↔
      (greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty := by
  change (greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal ∩ policyStableSet M κ w).Nonempty ↔ _
  exact Iff.rfl

theorem assmN1Alt_iff_assmN1_affineMDP {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    AssmN1Alt M Mhat α₁ α₂ κ hα₁ w hDP ↔
      AssmN1 (affineMDP M α₁ α₂ hα₁) Mhat κ w (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) := by
  rw [assmN1Alt_iff, assmN1_iff, policyStableSet_affineMDP hw α₁ α₂ hα₁ κ]
  have hhat_eq : (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal = hDP.hatOptVal := by
    rw [AssmDPSolvable.hatOptVal_def, AssmDPSolvable.hatOptVal_def]
  rw [hhat_eq]

/-- Alternative one-step lookahead stability assumption (`ass:N2_alt`, `main.tex:591-593`):
`\hat G(V_{(α₁, α₂)}^\star) ∩ \hat Π_S(κ, w)` is nonempty. -/
def AssmN2Alt (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) : Prop :=
  (greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)) ∩
    policyStableSet Mhat κ w).Nonempty

/-- Equational characterization of `AssmN2Alt`. -/
theorem assmN2Alt_iff (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (w : S → ℝ)
    (hDP : AssmDPSolvable M Mhat w) :
    AssmN2Alt M Mhat α₁ α₂ κ w hDP ↔
      (greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)) ∩
        policyStableSet Mhat κ w).Nonempty := by
  change (greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)) ∩
    policyStableSet Mhat κ w).Nonempty ↔ _
  exact Iff.rfl

theorem assmN2Alt_iff_greedy_smul {M Mhat : MDP S A} (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hDP : AssmDPSolvable M Mhat w) :
    AssmN2Alt M Mhat α₁ α₂ κ w hDP ↔
      (greedySet Mhat (α₁ • hDP.origOptVal : WeightedSupFun S w) ∩
        policyStableSet Mhat κ w).Nonempty := by
  have hm : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    ((mem_valueSet_iff.mp hDP.origOptVal_mem).1).const_smul α₁
  have hlb : ∀ s', α₁ * M.cMinDiv ≤ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' := fun s' ↦
    mul_le_mul_of_nonneg_left ((mem_valueSet_iff.mp hDP.origOptVal_mem).2 s') hα₁.le
  have hfun : (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)) =
      fun s ↦ (α₁ • hDP.origOptVal : WeightedSupFun S w) s + α₂ / (1 - M.γ) := by
    funext s; simp [WeightedSupFun.coe_smul]
  rw [AssmN2Alt, hfun, greedySet_add_const Mhat hm hlb]

theorem assmN2Alt_iff_assmN2_affineMDP {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    AssmN2Alt M Mhat α₁ α₂ κ w hDP ↔
      AssmN2 (affineMDP M α₁ α₂ hα₁) Mhat κ w (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP) := by
  rw [AssmN2Alt, assmN2_iff]
  have hfun : (⇑(assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal : S → ℝ) =
      fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ) := by
    funext s
    rw [AssmDPSolvable.origOptVal_def, optValueFun_affineMDP hw α₁ α₂ hα₁ hDP.origDP,
      hDP.origOptVal_def, WeightedSupFun.coe_add, WeightedSupFun.coe_smul,
      constWeightedSupFun_apply]
  rw [hfun]

/-- Two-policy affine Bellman mismatch functional `D_{(α₁, α₂)}^{π, \hat π} v`
(`def:bellman_mismatch_alpha`, `main.tex:601-604`). -/
def bellmanMismatchPairAlpha (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) : ℝ :=
  bellmanMismatchPair (affineMDP M α₁ α₂ hα₁) Mhat hw
    ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) hπhat v hv

theorem bellmanMismatchPairAlpha_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv =
      bellmanMismatchPair (affineMDP M α₁ α₂ hα₁) Mhat hw
        ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) hπhat v hv :=
  (rfl)

/-- Single-policy affine Bellman mismatch functional `D_{(α₁, α₂)}^π v`
(`def:bellman_mismatch_alpha`, `main.tex:606-609`). -/
def bellmanMismatchPolicyAlpha (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) : ℝ :=
  bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw
    ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) hπhat v hv

theorem bellmanMismatchPolicyAlpha_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv =
      bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw
        ((isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ π).mpr hπ) hπhat v hv :=
  (rfl)

/-- Extended-real affine Bellman optimality mismatch functional `D_{(α₁, α₂)}^\star v`
(`def:bellman_mismatch_alpha`, `main.tex:611-614`). -/
def bellmanOptMismatchERealAlpha (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (w : S → ℝ) (v : S → ℝ) : ℝ≥0∞ :=
  bellmanOptMismatchEReal (affineMDP M α₁ α₂ hα₁) Mhat w v

theorem bellmanOptMismatchERealAlpha_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (w : S → ℝ) (v : S → ℝ) :
    bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w v =
      bellmanOptMismatchEReal (affineMDP M α₁ α₂ hα₁) Mhat w v :=
  (rfl)

/-- Maximal affine Bellman mismatch functional `D_{(α₁, α₂)}^{max} v` (`main.tex:620-626`). -/
def bellmanMaxMismatchAlpha (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (w : S → ℝ) (v : S → ℝ) : ℝ≥0∞ :=
  bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat w v

theorem bellmanMaxMismatchAlpha_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    (w : S → ℝ) (v : S → ℝ) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w v =
      bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat w v :=
  (rfl)

/-- Constant-shift invariance of `bellmanMismatchPair` when `Mhat.γ = M.γ`. -/
theorem bellmanMismatchPair_add_const (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hγ : Mhat.γ = M.γ) {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) {v : WeightedSupFun S w} (hv : Measurable v)
    (c : ℝ) (hvc : Measurable (v + constWeightedSupFun hw c : WeightedSupFun S w)) :
    bellmanMismatchPair M Mhat hw hπ hπhat (v + constWeightedSupFun hw c) hvc =
      bellmanMismatchPair M Mhat hw hπ hπhat v hv := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  rw [bellmanMismatchPair_def, bellmanMismatchPair_def]
  congr 1
  ext s
  rw [WeightedSupFun.coe_sub, WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply,
    bellmanOpSub_apply, bellmanOpSub_apply]
  have heq : (⇑(v + constWeightedSupFun hw c : WeightedSupFun S w) : S → ℝ) =
      fun s' ↦ v s' + c := funext fun s' ↦ by simp [WeightedSupFun.coe_add]
  have hint1 := integrable_of_measurable_weightedSupFun (hπ.integrable_weight s) hv
  have hint2 := integrable_of_measurable_weightedSupFun (hπhat.integrable_weight s) hv
  change bellmanOpReal M π (⇑(v + constWeightedSupFun hw c)) s -
      bellmanOpReal Mhat πhat (⇑(v + constWeightedSupFun hw c)) s =
    bellmanOpReal M π (⇑v) s - bellmanOpReal Mhat πhat (⇑v) s
  rw [heq, bellmanOpReal_add_const M π hint1 c, bellmanOpReal_add_const Mhat πhat hint2 c, hγ]
  ring

/-- Constant-shift invariance of `bellmanMismatchPolicy` when `Mhat.γ = M.γ`. -/
theorem bellmanMismatchPolicy_add_const (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (hγ : Mhat.γ = M.γ) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π)
    {v : WeightedSupFun S w} (hv : Measurable v) (c : ℝ)
    (hvc : Measurable (v + constWeightedSupFun hw c : WeightedSupFun S w)) :
    bellmanMismatchPolicy M Mhat hw hπ hπhat (v + constWeightedSupFun hw c) hvc =
      bellmanMismatchPolicy M Mhat hw hπ hπhat v hv := by
  rw [bellmanMismatchPolicy_eq_pair, bellmanMismatchPolicy_eq_pair]
  exact bellmanMismatchPair_add_const M Mhat hw hγ hπ hπhat hv c hvc

/-- Constant-shift invariance of `bellmanOptMismatchEReal` when `Mhat.γ = M.γ`. -/
theorem bellmanOptMismatchEReal_add_const (M Mhat : MDP S A) (w : S → ℝ) (hγ : Mhat.γ = M.γ)
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') (c : ℝ) :
    bellmanOptMismatchEReal M Mhat w (fun s' ↦ v s' + c) =
      bellmanOptMismatchEReal M Mhat w v := by
  rw [bellmanOptMismatchEReal_def, bellmanOptMismatchEReal_def]
  congr 1
  funext s
  have h1 := bellmanOptOpEReal_add_const M hv hb c s
  have h2 := bellmanOptOpEReal_add_const Mhat hv hb c s
  rw [hγ] at h2
  have h1_top : bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊤ ↔
      bellmanOptOpEReal M v s = ⊤ := by
    rw [h1, EReal.add_eq_top_iff]
    exact ⟨fun h ↦ h.elim And.left fun h ↦ absurd h.2 (EReal.coe_ne_top _),
      fun h ↦ Or.inl ⟨h, EReal.coe_ne_bot _⟩⟩
  have h1_bot : bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊥ ↔
      bellmanOptOpEReal M v s = ⊥ := by
    rw [h1, EReal.add_eq_bot_iff]
    exact ⟨fun h ↦ h.resolve_right (EReal.coe_ne_bot _), Or.inl⟩
  have h2_top : bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊤ ↔
      bellmanOptOpEReal Mhat v s = ⊤ := by
    rw [h2, EReal.add_eq_top_iff]
    exact ⟨fun h ↦ h.elim And.left fun h ↦ absurd h.2 (EReal.coe_ne_top _),
      fun h ↦ Or.inl ⟨h, EReal.coe_ne_bot _⟩⟩
  have h2_bot : bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊥ ↔
      bellmanOptOpEReal Mhat v s = ⊥ := by
    rw [h2, EReal.add_eq_bot_iff]
    exact ⟨fun h ↦ h.resolve_right (EReal.coe_ne_bot _), Or.inl⟩
  by_cases hcond : bellmanOptOpEReal M v s = ⊤ ∨ bellmanOptOpEReal M v s = ⊥ ∨
      bellmanOptOpEReal Mhat v s = ⊤ ∨ bellmanOptOpEReal Mhat v s = ⊥ ∨ w s ≤ 0
  · have hcond' : bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊥ ∨
        bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊥ ∨ w s ≤ 0 := by
      rw [h1_top, h1_bot, h2_top, h2_bot]; exact hcond
    simp [hcond, hcond']
  · have hcond' : ¬ (bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOptOpEReal M (fun s' ↦ v s' + c) s = ⊥ ∨
        bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOptOpEReal Mhat (fun s' ↦ v s' + c) s = ⊥ ∨ w s ≤ 0) := by
      rw [h1_top, h1_bot, h2_top, h2_bot]; exact hcond
    rw [ite_eq_right hcond', ite_eq_right hcond]
    push Not at hcond
    rw [bellmanOptOpReal_add_const M hv hb c hcond.1,
      bellmanOptOpReal_add_const Mhat hv hb c hcond.2.2.1, hγ]
    congr 2
    ring

/-- Constant-shift invariance of `bellmanMaxMismatch` when `Mhat.γ = M.γ`. -/
theorem bellmanMaxMismatch_add_const (M Mhat : MDP S A) (w : S → ℝ) (hγ : Mhat.γ = M.γ)
    {v : S → ℝ} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s') (c : ℝ) :
    bellmanMaxMismatch M Mhat w (fun s' ↦ v s' + c) =
      bellmanMaxMismatch M Mhat w v := by
  rw [bellmanMaxMismatch_def, bellmanMaxMismatch_def]
  refine iSup_congr fun a ↦ iSup_congr fun s ↦ ?_
  have h1 := bellmanOpEReal_add_const M (openLoopPolicy a) hv hb c s
  have h2 := bellmanOpEReal_add_const Mhat (openLoopPolicy a) hv hb c s
  rw [hγ] at h2
  have h1_top : bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ↔
      bellmanOpEReal M (openLoopPolicy a) v s = ⊤ := by
    rw [h1, EReal.add_eq_top_iff]
    exact ⟨fun h ↦ h.elim And.left fun h ↦ absurd h.2 (EReal.coe_ne_top _),
      fun h ↦ Or.inl ⟨h, EReal.coe_ne_bot _⟩⟩
  have h1_bot : bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ↔
      bellmanOpEReal M (openLoopPolicy a) v s = ⊥ := by
    rw [h1, EReal.add_eq_bot_iff]
    exact ⟨fun h ↦ h.resolve_right (EReal.coe_ne_bot _), Or.inl⟩
  have h2_top : bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ↔
      bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊤ := by
    rw [h2, EReal.add_eq_top_iff]
    exact ⟨fun h ↦ h.elim And.left fun h ↦ absurd h.2 (EReal.coe_ne_top _),
      fun h ↦ Or.inl ⟨h, EReal.coe_ne_bot _⟩⟩
  have h2_bot : bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ↔
      bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊥ := by
    rw [h2, EReal.add_eq_bot_iff]
    exact ⟨fun h ↦ h.resolve_right (EReal.coe_ne_bot _), Or.inl⟩
  by_cases hcond : bellmanOpEReal M (openLoopPolicy a) v s = ⊤ ∨
      bellmanOpEReal M (openLoopPolicy a) v s = ⊥ ∨
      bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊤ ∨
      bellmanOpEReal Mhat (openLoopPolicy a) v s = ⊥ ∨ w s ≤ 0
  · have hcond' : bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ∨ w s ≤ 0 := by
      rw [h1_top, h1_bot, h2_top, h2_bot]; exact hcond
    simp [hcond, hcond']
  · have hcond' : ¬ (bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOpEReal M (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊤ ∨
        bellmanOpEReal Mhat (openLoopPolicy a) (fun s' ↦ v s' + c) s = ⊥ ∨ w s ≤ 0) := by
      rw [h1_top, h1_bot, h2_top, h2_bot]; exact hcond
    rw [ite_eq_right hcond', ite_eq_right hcond]
    push Not at hcond
    have hbot1 : extIntegral v (M.kernel (s, a)) ≠ ⊤ := by
      intro ht
      apply hcond.1
      rw [bellmanOpEReal_def, policyNextKernel_openLoopPolicy, ht,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr M.γ_pos),
        EReal.add_top_of_ne_bot (extIntegral_ne_bot_of_bddBelow (fun b ↦ M.cMin_le (s, b)) _)]
    have hbot2 : extIntegral v (Mhat.kernel (s, a)) ≠ ⊤ := by
      intro ht
      apply hcond.2.2.1
      rw [bellmanOpEReal_def, policyNextKernel_openLoopPolicy, ht,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr Mhat.γ_pos),
        EReal.add_top_of_ne_bot (extIntegral_ne_bot_of_bddBelow (fun b ↦ Mhat.cMin_le (s, b)) _)]
    have hint1 : Integrable v (policyNextKernel M (openLoopPolicy a) s) := by
      rw [policyNextKernel_openLoopPolicy]
      exact (extIntegral_ne_top_iff_integrable hv hb).mp hbot1
    have hint2 : Integrable v (policyNextKernel Mhat (openLoopPolicy a) s) := by
      rw [policyNextKernel_openLoopPolicy]
      exact (extIntegral_ne_top_iff_integrable hv hb).mp hbot2
    rw [bellmanOpReal_add_const M (openLoopPolicy a) hint1 c,
      bellmanOpReal_add_const Mhat (openLoopPolicy a) hint2 c, hγ]
    congr 2
    ring

end AffineMismatches

end Papers.arxiv_2402_08813

end
