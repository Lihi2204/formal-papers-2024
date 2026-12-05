module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Verleijsdonk, Collin Drent, Stella
   Kapodistria, Willem van Jaarsveld, "Maintenance Optimization for Asset Networks with Unknown
   Degradation Parameters", arXiv:2410.18246, https://arxiv.org/abs/2410.18246. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18246.UnderlyingMDP

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Underlying Full-Information Multi-Asset Maintenance MDP: Bellman Optimality and Policies

This module establishes the discounted Bellman optimality theory and infinite-horizon trajectory
optimality for the full-information ($\mathbf{L}_2$) multi-asset condition-based maintenance MDP
defined in `Papers.arxiv-2410.18246.UnderlyingMDP`:

* Bounded measurable kernel integration (`abs_integral_kernel_le`, `measurable_integral_kernel`)
  and the closed subspace `MeasurableBoundedSet Φ` inside `AssetBoundedFun Φ`.
* Discounted Bellman operator (`mdpActionValue`, `mdpBellmanRaw`, `mdpBellmanOp`), contraction
  property (`dist_mdpBellmanOp_le`), unique fixed point (`mdpOptimalValue`, `mdpOptimalQ`), value
  iteration convergence (`tendsto_valueIteration_mdpOptimalValue`), and canonical Borel-measurable
  greedy optimal action selector (`mdpOptimalAction`, `measurable_mdpOptimalAction`).
* Infinite-horizon trajectory optimality (`MDPPolicy`, `IsAdmissibleMDPPolicy`,
  `stationaryMDPPolicy`, `mdpTrajMeasure`, `mdpFiniteHorizonCost`, `mdpDiscountedCost`,
  `mdpOptimalPolicy`, `mdpOptimalValue_le_mdpDiscountedCost`,
  `mdpDiscountedCost_mdpOptimalPolicy_eq`, `isLeast_mdpDiscountedCost`) over all admissible
  nonstationary randomized policies via Ionescu-Tulcea trajectory measures.

## Main declarations

* `Papers.arxiv_2410_18246.AssetBoundedFun`, `Papers.arxiv_2410_18246.MeasurableBoundedSet`:
  supremum-norm space of bounded functions on `AssetState Φ` and closed subspace of
  Borel-measurable functions.
* `Papers.arxiv_2410_18246.mdpActionValue`, `Papers.arxiv_2410_18246.mdpBellmanRaw`,
  `Papers.arxiv_2410_18246.mdpBellmanOp`, `Papers.arxiv_2410_18246.dist_mdpBellmanOp_le`: raw
  and bundled discounted Bellman optimality operators and `γ`-contraction estimate.
* `Papers.arxiv_2410_18246.mdpOptimalValue`, `Papers.arxiv_2410_18246.mdpOptimalQ`,
  `Papers.arxiv_2410_18246.mdpOptimalValue_eq_bellman`,
  `Papers.arxiv_2410_18246.tendsto_valueIteration_mdpOptimalValue`,
  `Papers.arxiv_2410_18246.mdpOptimalAction`,
  `Papers.arxiv_2410_18246.measurable_mdpOptimalAction`: Bellman fixed point, value iteration
  convergence, and measurable greedy optimal selector.
* `Papers.arxiv_2410_18246.MDPPolicy`, `Papers.arxiv_2410_18246.IsAdmissibleMDPPolicy`,
  `Papers.arxiv_2410_18246.mdpTrajMeasure`, `Papers.arxiv_2410_18246.mdpDiscountedCost`,
  `Papers.arxiv_2410_18246.mdpOptimalPolicy`,
  `Papers.arxiv_2410_18246.isLeast_mdpDiscountedCost`: Ionescu-Tulcea trajectory objective and
  global optimality over all admissible policies.

## Source correspondence

* `3_model_formulation.tex` (`\label{eq:objectiveMDP}`, lines
  60–64): `MDPPolicy`, `IsAdmissibleMDPPolicy`, `stationaryMDPPolicy`, `mdpTrajMeasure`,
  `mdpFiniteHorizonCost`, `mdpDiscountedCost`.
* `appendix.tex` (`\label{app:proofs}`, lines 40–58):
  `mdpOptimalValue`, `mdpOptimalQ`, `mdpOptimalAction`,
  `tendsto_valueIteration_mdpOptimalValue`, `mdpOptimalPolicy`, `isLeast_mdpDiscountedCost`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_18246

/-! ### Bounded Measurable Kernel Integration and Bellman Contraction -/

section BellmanContraction

private lemma integrable_of_measurable_of_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hb y)

/-- Integration of a uniformly bounded function against a Markov kernel preserves the uniform
bound `|∫ y, f y ∂κ x| ≤ C`. -/
theorem abs_integral_kernel_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : β → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : α) : |∫ y, f y ∂κ x| ≤ C := by
  have hint := integrable_of_measurable_of_abs_le (κ x) hf hb
  calc |∫ y, f y ∂κ x| ≤ ∫ y, |f y| ∂κ x := abs_integral_le_integral_abs
    _ ≤ ∫ _, C ∂κ x := integral_mono hint.abs (integrable_const C) hb
    _ = C := by simp

/-- Integration of a uniformly bounded Borel-measurable function against a Markov kernel is
Borel measurable. -/
theorem measurable_integral_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : β → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) : Measurable (fun x : α ↦ ∫ y, f y ∂κ x) := by
  have hmeas_nonneg : ∀ g : β → ℝ, Measurable g → (∀ y, 0 ≤ g y) →
      ∀ B, (∀ y, g y ≤ B) → Measurable (fun x : α ↦ ∫ y, g y ∂κ x) := fun g hg hg0 B hgb ↦ by
    have heq : (fun x : α ↦ ∫ y, g y ∂κ x) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (g y) ∂κ x).toReal := funext fun x ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0)
        (integrable_of_measurable_of_abs_le (κ x) hg fun y ↦ by
          rw [abs_of_nonneg (hg0 y)]; exact hgb y).aestronglyMeasurable
    rw [heq]; exact ENNReal.measurable_toReal.comp
      (Measurable.lintegral_kernel (ENNReal.measurable_ofReal.comp hg))
  have hb_pos : ∀ y, max (f y) 0 ≤ max C 0 := fun y ↦
    max_le ((le_abs_self (f y)).trans ((hb y).trans (le_max_left _ _))) (le_max_right _ _)
  have hb_neg : ∀ y, max (-f y) 0 ≤ max C 0 := fun y ↦
    max_le ((neg_le_abs (f y)).trans ((hb y).trans (le_max_left _ _))) (le_max_right _ _)
  have hsplit : (fun x : α ↦ ∫ y, f y ∂κ x) =
      fun x ↦ (∫ y, max (f y) 0 ∂κ x) - ∫ y, max (-f y) 0 ∂κ x := funext fun x ↦ by
    have hp := integrable_of_measurable_of_abs_le (κ x) (hf.max measurable_const)
      (C := max C 0) fun y ↦ by rw [abs_of_nonneg (le_max_right _ _)]; exact hb_pos y
    have hn := integrable_of_measurable_of_abs_le (κ x) (hf.neg.max measurable_const)
      (C := max C 0) fun y ↦ by rw [abs_of_nonneg (le_max_right _ _)]; exact hb_neg y
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans (integral_sub hp hn)
    rcases le_total (f y) 0 with hr | hr <;> simp [hr]
  rw [hsplit]
  exact (hmeas_nonneg _ (hf.max measurable_const) (fun _ ↦ le_max_right _ _) _ hb_pos).sub
    (hmeas_nonneg _ (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) _ hb_neg)

/-- Weight-`1` supremum-norm space on `AssetState Φ`. -/
abbrev AssetBoundedFun {M : ℕ} (Φ : Fin M → Set ℝ) : Type :=
  WeightedSupFun (AssetState Φ) (fun _ ↦ (1 : ℝ))

/-- The unit weight `fun _ : AssetState Φ ↦ (1 : ℝ)` is strictly positive everywhere. -/
scoped instance instIsPosWeightUnit {M : ℕ} (Φ : Fin M → Set ℝ) :
    IsPosWeight (fun _ : AssetState Φ ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_lt_one⟩

/-- Subset of Borel-measurable bounded functions in `AssetBoundedFun Φ`. -/
def MeasurableBoundedSet {M : ℕ} (Φ : Fin M → Set ℝ) : Set (AssetBoundedFun Φ) :=
  {f | Measurable (f : AssetState Φ → ℝ)}

/-- Equational unfolding of `MeasurableBoundedSet`. -/
theorem measurableBoundedSet_def {M : ℕ} (Φ : Fin M → Set ℝ) :
    MeasurableBoundedSet Φ = {f : AssetBoundedFun Φ | Measurable (f : AssetState Φ → ℝ)} := by rfl

@[simp, grind =]
theorem mem_measurableBoundedSet_iff {M : ℕ} {Φ : Fin M → Set ℝ} {f : AssetBoundedFun Φ} :
    f ∈ MeasurableBoundedSet Φ ↔ Measurable (f : AssetState Φ → ℝ) := by rfl

/-- The zero function belongs to `MeasurableBoundedSet Φ`. -/
theorem zero_mem_measurableBoundedSet {M : ℕ} (Φ : Fin M → Set ℝ) :
    (0 : AssetBoundedFun Φ) ∈ MeasurableBoundedSet Φ := by
  rw [mem_measurableBoundedSet_iff]
  change Measurable (fun _ : AssetState Φ ↦ (0 : ℝ)); exact measurable_const

/-- `MeasurableBoundedSet Φ` is nonempty. -/
theorem measurableBoundedSet_nonempty {M : ℕ} (Φ : Fin M → Set ℝ) :
    (MeasurableBoundedSet Φ).Nonempty := ⟨0, zero_mem_measurableBoundedSet Φ⟩

/-- `MeasurableBoundedSet Φ` is closed in `AssetBoundedFun Φ`. -/
theorem isClosed_measurableBoundedSet {M : ℕ} (Φ : Fin M → Set ℝ) :
    IsClosed (MeasurableBoundedSet Φ) := by
  rw [← isSeqClosed_iff_isClosed]; intro u f hu hlim; rw [mem_measurableBoundedSet_iff]
  exact measurable_of_tendsto_metrizable hu
    (tendsto_pi_nhds.mpr fun h ↦ WeightedSupFun.tendsto_apply_of_tendsto hlim h)

private lemma exists_mem_eq_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : ∃ a ∈ s, s.inf' hs f = f a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, rfl⟩
  | cons a s has hs ih =>
    obtain ⟨b, hb, hinf⟩ := ih; rw [Finset.inf'_cons hs, hinf]
    cases le_total (f a) (f b) with
    | inl hle => exact ⟨a, Finset.mem_cons_self a s, min_eq_left hle⟩
    | inr hle => exact ⟨b, Finset.mem_cons_of_mem hb, min_eq_right hle⟩

private lemma abs_finset_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) {ε : ℝ} (hfg : ∀ a ∈ s, |f a - g a| ≤ ε) :
    |s.inf' hs f - s.inf' hs g| ≤ ε := by
  have aux : ∀ p q : α → ℝ, (∀ a ∈ s, p a - q a ≤ ε) → s.inf' hs p - s.inf' hs q ≤ ε :=
    fun p q hpq ↦ by
      have : s.inf' hs p - ε ≤ s.inf' hs q :=
        Finset.le_inf' hs _ fun a ha ↦ by linarith [Finset.inf'_le p ha, hpq a ha]
      linarith
  exact abs_le.mpr ⟨by linarith [aux g f fun a ha ↦ by linarith [(abs_le.mp (hfg a ha)).1]],
    aux f g fun a ha ↦ (abs_le.mp (hfg a ha)).2⟩

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have hfun : (fun x ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has)
        (fun i ↦ f i x)) = fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.inf'_cons hs (fun i ↦ f i x)
    rw [hfun]; exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section BellmanDefs

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- One-epoch action value `Q(h, a) = C(h, a) + γ * ∫ h', v(h') ∂mdpStepKernel ν Λ priorPhi a h`. -/
noncomputable def mdpActionValue (v : AssetState Φ → ℝ) (h : AssetState Φ) (a : Fin M → Bool) : ℝ :=
  maintenanceCost ξ cPM cCM cST h a + γ * ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a h

/-- Equational unfolding of `mdpActionValue`. -/
theorem mdpActionValue_def (v : AssetState Φ → ℝ) (h : AssetState Φ) (a : Fin M → Bool) :
    mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a =
      maintenanceCost ξ cPM cCM cST h a + γ * ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a h := by rfl

@[simp, grind =]
theorem mdpActionValue_apply (v : AssetState Φ → ℝ) (h : AssetState Φ) (a : Fin M → Bool) :
    mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a =
      maintenanceCost ξ cPM cCM cST h a + γ * ∫ h', v h' ∂mdpStepKernel ν Λ priorPhi a h := by rfl

/-- Raw Bellman optimality operator on `AssetState Φ → ℝ`. -/
noncomputable def mdpBellmanRaw (v : AssetState Φ → ℝ) (h : AssetState Φ) : ℝ :=
  (networkActionFinset ξ h).inf' (networkActionFinset_nonempty ξ h)
    (fun a ↦ mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a)

/-- Equational unfolding of `mdpBellmanRaw`. -/
theorem mdpBellmanRaw_def (v : AssetState Φ → ℝ) (h : AssetState Φ) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h =
      (networkActionFinset ξ h).inf' (networkActionFinset_nonempty ξ h)
        (fun a ↦ mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a) := by rfl

@[simp, grind =]
theorem mdpBellmanRaw_apply (v : AssetState Φ → ℝ) (h : AssetState Φ) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h =
      (networkActionFinset ξ h).inf' (networkActionFinset_nonempty ξ h)
        (fun a ↦ mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a) := by rfl

private lemma measurable_mdpActionValue {v : AssetState Φ → ℝ} (hv : Measurable v)
    {C : ℝ} (hb : ∀ h, |v h| ≤ C) (a : Fin M → Bool) :
    Measurable (fun h ↦ mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a) :=
  (measurable_maintenanceCost ξ cPM cCM cST a).add
    (measurable_const.mul (measurable_integral_kernel (mdpStepKernel ν Λ priorPhi a) hv hb))

/-- `mdpBellmanRaw` preserves Borel measurability on uniformly bounded measurable functions. -/
theorem measurable_mdpBellmanRaw {v : AssetState Φ → ℝ} (hv : Measurable v)
    {C : ℝ} (hb : ∀ h, |v h| ≤ C) :
    Measurable (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v) := by
  classical
  let B : ℝ := (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|) + |γ| * C
  have hB : ∀ h a, |mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a| ≤ B := fun h a ↦
    (abs_add_le _ _).trans (add_le_add (abs_maintenanceCost_le ξ cPM cCM cST h a) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (abs_integral_kernel_le (mdpStepKernel ν Λ priorPhi a) hv hb h) (abs_nonneg γ)))
  have heq : mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v =
      fun h ↦ Finset.univ.inf' ⟨fun _ ↦ true, Finset.mem_univ _⟩
        (fun a ↦ @ite ℝ (a ∈ networkActionSet ξ h) (Classical.propDecidable _)
          (mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a) (B + 1)) := by
    funext h; rw [mdpBellmanRaw_apply]; refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun a _ ↦ ?_; by_cases ha : a ∈ networkActionSet ξ h
      · simp only [ha, ↓reduceIte]
        exact Finset.inf'_le _ (mem_networkActionFinset_iff.mpr (mem_networkActionSet_iff.mp ha))
      · simp only [ha, ↓reduceIte]
        have hinf := Finset.inf'_le (fun a ↦ mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a)
          (true_mem_networkActionFinset ξ h)
        linarith [(abs_le.mp (hB h (fun _ ↦ true))).2]
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have ha' : a ∈ networkActionSet ξ h :=
        mem_networkActionSet_iff.mpr (mem_networkActionFinset_iff.mp ha)
      exact (Finset.inf'_le _ (Finset.mem_univ a)).trans_eq (by simp [ha'])
  rw [heq]; refine measurable_finset_inf' ⟨fun _ ↦ true, Finset.mem_univ _⟩ fun a _ ↦ ?_
  convert Measurable.ite (measurableSet_networkActionSet ξ a)
    (measurable_mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi hv hb a) measurable_const

/-- Uniform boundedness of `mdpBellmanRaw v` whenever `v` is uniformly bounded and measurable. -/
theorem abs_mdpBellmanRaw_le {v : AssetState Φ → ℝ} (hv : Measurable v)
    {C : ℝ} (hb : ∀ h, |v h| ≤ C) (h : AssetState Φ) :
    |mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h| ≤
      (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|) + |γ| * C := by
  rw [mdpBellmanRaw_apply]
  have hbnd : ∀ a ∈ networkActionFinset ξ h,
      |mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi v h a| ≤
        (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|) + |γ| * C := fun a _ ↦
    (abs_add_le _ _).trans (add_le_add (abs_maintenanceCost_le ξ cPM cCM cST h a) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (abs_integral_kernel_le (mdpStepKernel ν Λ priorPhi a) hv hb h) (abs_nonneg γ)))
  have h1 := Finset.le_inf' (networkActionFinset_nonempty ξ h) _
    fun a ha ↦ (abs_le.mp (hbnd a ha)).1
  obtain ⟨a₀, ha₀⟩ := networkActionFinset_nonempty ξ h
  exact abs_le.mpr ⟨h1, (Finset.inf'_le _ ha₀).trans (abs_le.mp (hbnd a₀ ha₀)).2⟩

/-- Pointwise monotonicity of `mdpBellmanRaw` when `0 ≤ γ`. -/
theorem mdpBellmanRaw_mono {ξ cPM cCM : Fin M → ℝ} {cST γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v₁ v₂ : AssetState Φ → ℝ} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    {C₁ C₂ : ℝ} (hb₁ : ∀ h, |v₁ h| ≤ C₁) (hb₂ : ∀ h, |v₂ h| ≤ C₂)
    (hle : ∀ h, v₁ h ≤ v₂ h) (h : AssetState Φ) :
    mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v₁ h ≤
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v₂ h :=
  Finset.le_inf' (networkActionFinset_nonempty ξ h) _ fun a ha ↦
    (Finset.inf'_le _ ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
      (integrable_of_measurable_of_abs_le (mdpStepKernel ν Λ priorPhi a h) hv₁ hb₁)
      (integrable_of_measurable_of_abs_le (mdpStepKernel ν Λ priorPhi a h) hv₂ hb₂) hle) hγ₀))

/-- Pointwise contraction estimate `|mdpBellmanRaw v₁ h - mdpBellmanRaw v₂ h| ≤ |γ| * ε`. -/
theorem abs_mdpBellmanRaw_sub_le {v₁ v₂ : AssetState Φ → ℝ}
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    {C₁ C₂ ε : ℝ} (hb₁ : ∀ h, |v₁ h| ≤ C₁) (hb₂ : ∀ h, |v₂ h| ≤ C₂)
    (hdiff : ∀ h, |v₁ h - v₂ h| ≤ ε) (h : AssetState Φ) :
    |mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v₁ h -
        mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v₂ h| ≤ |γ| * ε := by
  refine abs_finset_inf'_sub_inf'_le _ _ _ _ fun a _ ↦ ?_
  have hsub :
      (maintenanceCost ξ cPM cCM cST h a + γ * ∫ h', v₁ h' ∂mdpStepKernel ν Λ priorPhi a h) -
        (maintenanceCost ξ cPM cCM cST h a + γ * ∫ h', v₂ h' ∂mdpStepKernel ν Λ priorPhi a h) =
      γ * ∫ h', (v₁ h' - v₂ h') ∂mdpStepKernel ν Λ priorPhi a h := by
    rw [integral_sub
      (integrable_of_measurable_of_abs_le (mdpStepKernel ν Λ priorPhi a h) hv₁ hb₁)
      (integrable_of_measurable_of_abs_le (mdpStepKernel ν Λ priorPhi a h) hv₂ hb₂)]
    ring
  rw [mdpActionValue_apply, mdpActionValue_apply, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_kernel_le (mdpStepKernel ν Λ priorPhi a) (hv₁.sub hv₂) hdiff h) (abs_nonneg γ)

/-- Bundled Bellman optimality operator on `AssetBoundedFun Φ`. -/
noncomputable def mdpBellmanOp (v : AssetBoundedFun Φ) : AssetBoundedFun Φ :=
  @dite (AssetBoundedFun Φ) (v ∈ MeasurableBoundedSet Φ) (Classical.propDecidable _)
    (fun hv ↦ WeightedSupFun.ofFun (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v)
      (C := (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|) + |γ| * ‖v‖)
      (add_nonneg (add_nonneg (abs_nonneg cST)
          (Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (abs_nonneg _)))
        (mul_nonneg (abs_nonneg γ) (norm_nonneg v)))
      (fun h ↦ by
        rw [mul_one]; exact abs_mdpBellmanRaw_le ξ cPM cCM cST γ ν Λ priorPhi hv
          (fun h' ↦ by simpa only [mul_one] using WeightedSupFun.abs_apply_le_norm_mul v h') h))
    (fun _ ↦ 0)

/-- Equational unfolding of `mdpBellmanOp` on `MeasurableBoundedSet Φ`. -/
theorem mdpBellmanOp_def {v : AssetBoundedFun Φ} (hv : v ∈ MeasurableBoundedSet Φ) :
    (mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi v : AssetState Φ → ℝ) =
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v := by
  ext h; simp only [mdpBellmanOp]; rw [dite_eq_left hv]; rfl

@[simp, grind =]
theorem mdpBellmanOp_apply {v : AssetBoundedFun Φ} (hv : v ∈ MeasurableBoundedSet Φ)
    (h : AssetState Φ) :
    mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi v h =
      mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h := by
  simp only [mdpBellmanOp]; rw [dite_eq_left hv]; rfl

/-- `mdpBellmanOp` preserves `MeasurableBoundedSet Φ`. -/
theorem mapsTo_mdpBellmanOp :
    MapsTo (mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)
      (MeasurableBoundedSet Φ) (MeasurableBoundedSet Φ) := by
  intro v hv; rw [mem_measurableBoundedSet_iff, mdpBellmanOp_def ξ cPM cCM cST γ ν Λ priorPhi hv]
  exact measurable_mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi hv
    fun h ↦ by simpa only [mul_one] using WeightedSupFun.abs_apply_le_norm_mul v h

/-- `mdpBellmanOp` is a `γ`-contraction on `MeasurableBoundedSet Φ` for `0 ≤ γ`. -/
theorem dist_mdpBellmanOp_le {ξ cPM cCM : Fin M → ℝ} {cST γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v₁ v₂ : AssetBoundedFun Φ}
    (hv₁ : v₁ ∈ MeasurableBoundedSet Φ) (hv₂ : v₂ ∈ MeasurableBoundedSet Φ) :
    dist (mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi v₁)
        (mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi v₂) ≤ γ * dist v₁ v₂ := by
  rw [WeightedSupFun.dist_le_iff (mul_nonneg hγ₀ dist_nonneg)]; intro h
  rw [mdpBellmanOp_apply ξ cPM cCM cST γ ν Λ priorPhi hv₁,
    mdpBellmanOp_apply ξ cPM cCM cST γ ν Λ priorPhi hv₂, mul_one]
  simpa only [abs_of_nonneg hγ₀] using abs_mdpBellmanRaw_sub_le ξ cPM cCM cST γ ν Λ priorPhi
    hv₁ hv₂
    (fun h' ↦ by simpa only [mul_one] using WeightedSupFun.abs_apply_le_norm_mul v₁ h')
    (fun h' ↦ by simpa only [mul_one] using WeightedSupFun.abs_apply_le_norm_mul v₂ h')
    (fun h' ↦ by simpa only [mul_one] using WeightedSupFun.abs_sub_le_dist_mul v₁ v₂ h') h

end BellmanDefs

section BellmanOpt

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Canonical bounded measurable fixed point of `mdpBellmanOp` in `MeasurableBoundedSet Φ`. -/
noncomputable def mdpOptimalValueFun : AssetBoundedFun Φ :=
  closedContractingFixedPoint (measurableBoundedSet_nonempty Φ) (isClosed_measurableBoundedSet Φ)
    (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi) hγ₀ hγ₁
    (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂)

/-- Optimal infinite-horizon discounted value function `V*` of the underlying MDP. -/
noncomputable def mdpOptimalValue : AssetState Φ → ℝ :=
  mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi

/-- Equational unfolding of `mdpOptimalValue`. -/
theorem mdpOptimalValue_def :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi =
      mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi := by rfl

/-- Optimal state-action `Q`-value `Q*(h, a)`. -/
noncomputable def mdpOptimalQ (h : AssetState Φ) (a : Fin M → Bool) : ℝ :=
  mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi
    (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h a

/-- Equational unfolding of `mdpOptimalQ`. -/
theorem mdpOptimalQ_def (h : AssetState Φ) (a : Fin M → Bool) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a =
      mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi
        (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h a := by rfl

@[simp, grind =] theorem mdpOptimalQ_apply (h : AssetState Φ) (a : Fin M → Bool) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a =
      maintenanceCost ξ cPM cCM cST h a +
        γ * ∫ h', mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h'
          ∂mdpStepKernel ν Λ priorPhi a h := by rfl

/-- `mdpOptimalValue` is Borel measurable on `AssetState Φ`. -/
@[fun_prop] theorem measurable_mdpOptimalValue :
    Measurable (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) :=
  closedContractingFixedPoint_mem (measurableBoundedSet_nonempty Φ)
    (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi) hγ₀ hγ₁
    (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂)

/-- Uniform boundedness of `mdpOptimalValue`. -/
theorem exists_abs_mdpOptimalValue_le :
    ∃ B ≥ 0, ∀ h, |mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h| ≤ B := by
  refine ⟨‖mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi‖, norm_nonneg _, fun h ↦ ?_⟩
  rw [mdpOptimalValue_def]; simpa only [mul_one] using
    WeightedSupFun.abs_apply_le_norm_mul (mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h

/-- For each fixed joint action `a`, `h ↦ mdpOptimalQ ... h a` is Borel measurable. -/
@[fun_prop] theorem measurable_mdpOptimalQ (a : Fin M → Bool) :
    Measurable (fun h ↦ mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a) := by
  obtain ⟨B, _, hB⟩ := exists_abs_mdpOptimalValue_le ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  exact measurable_mdpActionValue ξ cPM cCM cST γ ν Λ priorPhi
    (measurable_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) hB a

/-- Exact Bellman optimality equation: `mdpOptimalValue` is a fixed point of `mdpBellmanRaw`. -/
theorem mdpOptimalValue_eq_bellman (h : AssetState Φ) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h =
      (networkActionFinset ξ h).inf' (networkActionFinset_nonempty ξ h)
        (fun a ↦ mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a) := by
  have hmem := closedContractingFixedPoint_mem (measurableBoundedSet_nonempty Φ)
    (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi) hγ₀ hγ₁
    (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂)
  have hfix := closedContractingFixedPoint_isFixedPt (measurableBoundedSet_nonempty Φ)
    (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi) hγ₀ hγ₁
    (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂)
  have hev := DFunLike.congr_fun hfix h
  rw [mdpBellmanOp_apply ξ cPM cCM cST γ ν Λ priorPhi hmem h] at hev; exact hev.symm

/-- `mdpOptimalValue ... h` is the least element of
`{mdpOptimalQ ... h a | a ∈ networkActionSet ξ h}`. -/
theorem isLeast_mdpOptimalQ (h : AssetState Φ) :
    IsLeast ((fun a ↦ mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a) '' networkActionSet ξ h)
      (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) := by
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ := exists_mem_eq_finset_inf'
    (networkActionFinset ξ h) (networkActionFinset_nonempty ξ h)
    (fun a ↦ mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a)
  refine ⟨⟨aStar, mem_networkActionSet_iff.mpr (mem_networkActionFinset_iff.mp haStar_mem), by
      rw [mdpOptimalValue_eq_bellman, haStar_eq]⟩,
    by rintro _ ⟨a, ha, rfl⟩; rw [mdpOptimalValue_eq_bellman]
       exact Finset.inf'_le _ (mem_networkActionFinset_iff.mpr (mem_networkActionSet_iff.mp ha))⟩

/-- Pointwise optimality inequality: `mdpOptimalValue ... h ≤ mdpOptimalQ ... h a`. -/
theorem mdpOptimalValue_le_mdpOptimalQ {h : AssetState Φ} {a : Fin M → Bool}
    (ha : a ∈ networkActionSet ξ h) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h ≤
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a :=
  (isLeast_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h).2 ⟨a, ha, rfl⟩

/-- Uniqueness of bounded measurable solutions to the Bellman optimality equation. -/
theorem eq_mdpOptimalValue_of_bellman_fixedPt {v : AssetState Φ → ℝ} (hv_meas : Measurable v)
    {C : ℝ} (hv_bdd : ∀ h, |v h| ≤ C)
    (hfix : ∀ h, mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi v h = v h) :
    v = mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi := by
  let vFun : AssetBoundedFun Φ := WeightedSupFun.ofFun v (abs_nonneg C) fun h ↦ by
    rw [mul_one]; exact (hv_bdd h).trans (le_abs_self C)
  have hOp_fix : mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi vFun = vFun := by
    ext h; rw [mdpBellmanOp_apply ξ cPM cCM cST γ ν Λ priorPhi hv_meas h]; exact hfix h
  exact congrArg (fun f : AssetBoundedFun Φ ↦ (f : AssetState Φ → ℝ))
    (closedContractingFixedPoint_unique (measurableBoundedSet_nonempty Φ)
      (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)
      hγ₀ hγ₁ (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂)
      hv_meas hOp_fix)

private lemma iterate_mdpBellmanOp_apply {ξ cPM cCM : Fin M → ℝ} {cST γ : ℝ}
    {ν : ∀ m, Kernel (Φ m) ℝ} [∀ m, IsMarkovKernel (ν m)]
    {Λ : Fin M → Measure ℝ≥0} [∀ m, IsProbabilityMeasure (Λ m)]
    {priorPhi : ∀ m, Measure (Φ m)} [∀ m, IsProbabilityMeasure (priorPhi m)]
    {v₀ : AssetBoundedFun Φ} (hv₀ : v₀ ∈ MeasurableBoundedSet Φ) (n : ℕ) :
    ((mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)^[n] v₀ : AssetState Φ → ℝ) =
      (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] v₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn_mem := (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi).iterate n hv₀
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext h; rw [mdpBellmanOp_apply ξ cPM cCM cST γ ν Λ priorPhi hn_mem h, ih]

/-- Value iteration uniform contraction error bound and pointwise convergence from any bounded
Borel-measurable initial function `v₀`. -/
theorem tendsto_valueIteration_mdpOptimalValue {v₀ : AssetState Φ → ℝ} (hv₀_meas : Measurable v₀)
    {C : ℝ} (hv₀_bdd : ∀ h, |v₀ h| ≤ C) :
    ∃ D ≥ 0, (∀ n h,
        |(mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] v₀ h -
            mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h| ≤ γ ^ n * D) ∧
      ∀ h, Tendsto (fun n ↦ (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] v₀ h)
        atTop (𝓝 (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)) := by
  let vFun : AssetBoundedFun Φ := WeightedSupFun.ofFun v₀ (abs_nonneg C) fun h ↦ by
    rw [mul_one]; exact (hv₀_bdd h).trans (le_abs_self C)
  have hv_mem : vFun ∈ MeasurableBoundedSet Φ := hv₀_meas
  refine ⟨dist vFun (mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi), dist_nonneg,
    fun n h ↦ ?_, fun h ↦ ?_⟩
  · have hdist := dist_iterate_closedContractingFixedPoint_le (measurableBoundedSet_nonempty Φ)
      (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)
      hγ₀ hγ₁ (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂) hv_mem n
    have hpt := WeightedSupFun.abs_sub_le_dist_mul
      ((mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)^[n] vFun)
      (mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h
    rw [mul_one] at hpt
    have heq := iterate_mdpBellmanOp_apply hv_mem n (ξ := ξ) (cPM := cPM) (cCM := cCM)
      (cST := cST) (γ := γ) (ν := ν) (Λ := Λ) (priorPhi := priorPhi)
    change |((mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)^[n] vFun) h -
        mdpOptimalValueFun ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h| ≤ _ at hpt
    rw [heq] at hpt; exact hpt.trans hdist
  · have htend := tendsto_iterate_closedContractingFixedPoint (measurableBoundedSet_nonempty Φ)
      (isClosed_measurableBoundedSet Φ) (mapsTo_mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)
      hγ₀ hγ₁ (fun _ hv₁ _ hv₂ ↦ dist_mdpBellmanOp_le ν Λ priorPhi hγ₀ hv₁ hv₂) hv_mem
    have hpt := WeightedSupFun.tendsto_apply_of_tendsto htend h
    have heq : (fun n ↦ ((mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)^[n] vFun) h) =
        fun n ↦ (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] v₀ h := funext fun n ↦
      congrFun (iterate_mdpBellmanOp_apply hv_mem n (ξ := ξ) (cPM := cPM) (cCM := cCM)
        (cST := cST) (γ := γ) (ν := ν) (Λ := Λ) (priorPhi := priorPhi)) h
    change Tendsto (fun n ↦ ((mdpBellmanOp ξ cPM cCM cST γ ν Λ priorPhi)^[n] vFun) h) atTop
      (𝓝 (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)) at hpt
    rwa [heq] at hpt

/-- Zero-initialized value iteration converges pointwise to `mdpOptimalValue`. -/
theorem tendsto_valueIteration_zero_mdpOptimalValue (h : AssetState Φ) :
    Tendsto (fun n ↦ (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 h)
      atTop (𝓝 (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)) :=
  (tendsto_valueIteration_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    (v₀ := 0) measurable_const (C := 0) (fun _ ↦ by simp)).choose_spec.2.2 h

/-- When `0 ≤ cST`, `0 ≤ cPM`, and `0 ≤ cCM`, `mdpOptimalValue` is pointwise nonnegative. -/
theorem mdpOptimalValue_nonneg (hcST : 0 ≤ cST) (hcPM : ∀ m, 0 ≤ cPM m)
    (hcCM : ∀ m, 0 ≤ cCM m) (h : AssetState Φ) :
    0 ≤ mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h := by
  have hiter_nn : ∀ n h', 0 ≤ (mdpBellmanRaw ξ cPM cCM cST γ ν Λ priorPhi)^[n] 0 h' := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h'; rw [Function.iterate_succ_apply', mdpBellmanRaw_apply]
      refine Finset.le_inf' _ _ fun a _ ↦ ?_; rw [mdpActionValue_apply]
      exact add_nonneg (maintenanceCost_nonneg hcST hcPM hcCM h' a)
        (mul_nonneg hγ₀ (integral_nonneg ih))
  exact ge_of_tendsto (tendsto_valueIteration_zero_mdpOptimalValue
    ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) (Eventually.of_forall fun n ↦ hiter_nn n h)

end BellmanOpt

section OptimalSelector

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Boolean decision indicator that joint action `a` is feasible and attains `mdpOptimalValue`. -/
noncomputable def isOptimalActionBool {M : ℕ} {Φ : Fin M → Set ℝ}
    (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
    (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
    (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]
    (h : AssetState Φ) (a : Fin M → Bool) : Bool :=
  @decide (a ∈ networkActionSet ξ h ∧
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a =
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)
    (Classical.propDecidable _)

private lemma isOptimalActionBool_eq_true_iff (h : AssetState Φ) (a : Fin M → Bool) :
    isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a = true ↔
      a ∈ networkActionSet ξ h ∧
        mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a =
          mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Canonical deterministic selection of a Borel-measurable greedy optimal joint action. -/
noncomputable def mdpOptimalAction (h : AssetState Φ) : Fin M → Bool :=
  (List.ofFn (Fintype.equivFin (Fin M → Bool)).symm |>.find?
    (isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h)).getD (fun _ ↦ true)

private lemma find?_eq_some_of_exists {α : Type*} (l : List α) (p : α → Bool)
    (hex : ∃ a ∈ l, p a = true) : ∃ b ∈ l, l.find? p = some b ∧ p b = true := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := hex; simp at ha
  | cons x xs ih =>
    by_cases hpx : p x = true
    · exact ⟨x, List.mem_cons_self, by simp [List.find?, hpx], hpx⟩
    · obtain ⟨a, ha, hpa⟩ := hex
      have hex' : ∃ a ∈ xs, p a = true := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd hpa hpx
        · exact ⟨a, hm, hpa⟩
      obtain ⟨b, hb, hf, hpb⟩ := ih hex'
      exact ⟨b, List.mem_cons_of_mem _ hb, by simp [List.find?, hpx, hf], hpb⟩

private lemma mdpOptimalAction_spec (h : AssetState Φ) :
    mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h ∈ networkActionSet ξ h ∧
      mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h
          (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) =
        mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h := by
  obtain ⟨⟨a₀, ha₀, ha₀_eq⟩, _⟩ := isLeast_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h
  have hex : ∃ a ∈ List.ofFn (Fintype.equivFin (Fin M → Bool)).symm,
      isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a = true :=
    ⟨a₀, List.mem_ofFn.mpr ⟨Fintype.equivFin (Fin M → Bool) a₀,
      (Fintype.equivFin (Fin M → Bool)).symm_apply_apply a₀⟩,
      (isOptimalActionBool_eq_true_iff ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a₀).mpr
        ⟨ha₀, ha₀_eq⟩⟩
  obtain ⟨b, _, hfind, hpb⟩ := find?_eq_some_of_exists _ _ hex
  have hact : mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h = b := by
    unfold mdpOptimalAction; rw [hfind]; rfl
  rw [hact]
  exact (isOptimalActionBool_eq_true_iff ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h b).mp hpb

/-- Feasibility of the canonical greedy action `mdpOptimalAction`. -/
theorem mdpOptimalAction_mem_networkActionSet (h : AssetState Φ) :
    mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h ∈ networkActionSet ξ h :=
  (mdpOptimalAction_spec ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h).1

/-- Bellman attainment of the canonical greedy action `mdpOptimalAction`. -/
theorem mdpOptimalQ_mdpOptimalAction (h : AssetState Φ) :
    mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h
        (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) =
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h :=
  (mdpOptimalAction_spec ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h).2

private lemma measurableSet_find?_eq_some {α β : Type*} [MeasurableSpace α]
    (l : List β) (p : β → α → Bool) (hp : ∀ b ∈ l, MeasurableSet {x : α | p b x = true})
    (b₀ : β) : MeasurableSet {x : α | l.find? (fun b ↦ p b x) = some b₀} := by
  classical
  induction l with
  | nil => simp [MeasurableSet.empty]
  | cons y ys ih =>
    by_cases hyb : y = b₀
    · subst hyb
      have heq : {x : α | (y :: ys).find? (fun b ↦ p b x) = some y} =
          {x : α | p y x = true} ∪
            ({x : α | p y x = true}ᶜ ∩ {x : α | ys.find? (fun b ↦ p b x) = some y}) := by
        ext x; simp only [List.find?, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq]; cases p y x <;> simp
      rw [heq]; exact (hp y List.mem_cons_self).union
        ((hp y List.mem_cons_self).compl.inter (ih fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)))
    · have heq : {x : α | (y :: ys).find? (fun b ↦ p b x) = some b₀} =
          {x : α | p y x = true}ᶜ ∩ {x : α | ys.find? (fun b ↦ p b x) = some b₀} := by
        ext x; simp only [List.find?, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        cases p y x <;> simp [hyb]
      rw [heq]; exact (hp y List.mem_cons_self).compl.inter
        (ih fun b hb ↦ hp b (List.mem_cons_of_mem _ hb))

/-- Borel measurability of the canonical greedy optimal action selector `mdpOptimalAction`. -/
@[fun_prop] theorem measurable_mdpOptimalAction :
    Measurable (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun a₀ _ ↦ ?_
  have hpre : mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi ⁻¹' {a₀} =
      {h : AssetState Φ |
        (List.ofFn (Fintype.equivFin (Fin M → Bool)).symm).find?
          (isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h) = some a₀} := by
    ext h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    obtain ⟨⟨a₁, ha₁, ha₁_eq⟩, _⟩ := isLeast_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h
    have hex : ∃ a ∈ List.ofFn (Fintype.equivFin (Fin M → Bool)).symm,
        isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a = true :=
      ⟨a₁, List.mem_ofFn.mpr ⟨Fintype.equivFin (Fin M → Bool) a₁,
        (Fintype.equivFin (Fin M → Bool)).symm_apply_apply a₁⟩,
        (isOptimalActionBool_eq_true_iff ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a₁).mpr
          ⟨ha₁, ha₁_eq⟩⟩
    obtain ⟨b, _, hfind, _⟩ := find?_eq_some_of_exists _ _ hex
    have hact : mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h = b := by
      unfold mdpOptimalAction; rw [hfind]; rfl
    rw [hact, hfind]; simp [eq_comm]
  rw [hpre]; refine measurableSet_find?_eq_some _
    (fun a h ↦ isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a) (fun a _ ↦ ?_) a₀
  have hset : {h : AssetState Φ |
        isOptimalActionBool ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a = true} =
      {h : AssetState Φ | a ∈ networkActionSet ξ h} ∩
        {h : AssetState Φ | mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h a =
          mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h} := by
    ext h; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isOptimalActionBool_eq_true_iff]
  rw [hset]; exact (measurableSet_networkActionSet ξ a).inter
    ((measurable_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi a).stronglyMeasurable
      |>.measurableSet_eq_fun
      (measurable_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi).stronglyMeasurable)

end OptimalSelector

end BellmanContraction

/-! ### Infinite-Horizon Trajectory Objective and Policy Optimality -/

section TrajectoryOptimality

section PolicyDefs

variable {M : ℕ} {Φ : Fin M → Set ℝ}

/-- Nonstationary randomized policy: at each epoch `t : ℕ`, specifies a kernel from
`AssetState Φ` to joint actions `Fin M → Bool`. -/
abbrev MDPPolicy (M : ℕ) (Φ : Fin M → Set ℝ) : Type :=
  ℕ → Kernel (AssetState Φ) (Fin M → Bool)

/-- Admissibility of a policy `π`: every decision rule `π t` is a Markov kernel assigning zero
probability outside `networkActionSet ξ h`. -/
def IsAdmissibleMDPPolicy (ξ : Fin M → ℝ) (π : MDPPolicy M Φ) : Prop :=
  (∀ t, IsMarkovKernel (π t)) ∧ ∀ t h, π t h (networkActionSet ξ h)ᶜ = 0

/-- Equational unfolding of `IsAdmissibleMDPPolicy`. -/
theorem isAdmissibleMDPPolicy_def (ξ : Fin M → ℝ) (π : MDPPolicy M Φ) :
    IsAdmissibleMDPPolicy ξ π =
      ((∀ t, IsMarkovKernel (π t)) ∧ ∀ t h, π t h (networkActionSet ξ h)ᶜ = 0) := by rfl

@[simp, grind =] theorem isAdmissibleMDPPolicy_iff {ξ : Fin M → ℝ} {π : MDPPolicy M Φ} :
    IsAdmissibleMDPPolicy ξ π ↔
      ((∀ t, IsMarkovKernel (π t)) ∧ ∀ t h, π t h (networkActionSet ξ h)ᶜ = 0) := by rfl

/-- Every epoch decision rule of an admissible policy is a Markov kernel. -/
theorem IsAdmissibleMDPPolicy.isMarkovKernel {ξ : Fin M → ℝ} {π : MDPPolicy M Φ}
    (hπ : IsAdmissibleMDPPolicy ξ π) (t : ℕ) : IsMarkovKernel (π t) :=
  (isAdmissibleMDPPolicy_iff.mp hπ).1 t

/-- Every epoch decision rule of an admissible policy puts zero mass on infeasible actions. -/
theorem IsAdmissibleMDPPolicy.ae_feasible {ξ : Fin M → ℝ} {π : MDPPolicy M Φ}
    (hπ : IsAdmissibleMDPPolicy ξ π) (t : ℕ) (h : AssetState Φ) :
    π t h (networkActionSet ξ h)ᶜ = 0 :=
  (isAdmissibleMDPPolicy_iff.mp hπ).2 t h

/-- Stationary deterministic policy induced by a Borel-measurable selector `d`. -/
noncomputable def stationaryMDPPolicy (d : AssetState Φ → (Fin M → Bool))
    (hd : Measurable d) : MDPPolicy M Φ := fun _ ↦ Kernel.deterministic d hd

/-- Equational unfolding of `stationaryMDPPolicy`. -/
theorem stationaryMDPPolicy_def (d : AssetState Φ → (Fin M → Bool)) (hd : Measurable d)
    (t : ℕ) : stationaryMDPPolicy d hd t = Kernel.deterministic d hd := by rfl

@[simp, grind =] theorem stationaryMDPPolicy_apply (d : AssetState Φ → (Fin M → Bool))
    (hd : Measurable d) (t : ℕ) (h : AssetState Φ) :
    stationaryMDPPolicy d hd t h = Measure.dirac (d h) := by rfl

/-- A stationary deterministic policy is admissible whenever `d h ∈ networkActionSet ξ h`. -/
theorem isAdmissibleMDPPolicy_stationary {ξ : Fin M → ℝ}
    {d : AssetState Φ → (Fin M → Bool)} (hd : Measurable d)
    (hmem : ∀ h, d h ∈ networkActionSet ξ h) :
    IsAdmissibleMDPPolicy ξ (stationaryMDPPolicy d hd) := by
  refine ⟨fun _ ↦ inferInstanceAs (IsMarkovKernel (Kernel.deterministic d hd)), fun _ h ↦ ?_⟩
  rw [stationaryMDPPolicy_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp [hmem h]

end PolicyDefs

section TrajMeasure

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Step transition kernel on `AssetState Φ × (Fin M → Bool)` for Ionescu-Tulcea trajectory
construction under policy `π` at epoch `t + 1`. -/
noncomputable def mdpTrajStepKernel (π : MDPPolicy M Φ) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, AssetState Φ × (Fin M → Bool))
      (AssetState Φ × (Fin M → Bool)) :=
  ((Kernel.id ×ₖ π (t + 1)) ∘ₖ mdpTransitionKernel ν Λ priorPhi).comap
    (fun hist : Π _ : Finset.Iic t, AssetState Φ × (Fin M → Bool) ↦
      hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t))

/-- `mdpTrajStepKernel` is a Markov kernel whenever `π (t + 1)` is a Markov kernel. -/
instance instIsMarkovKernelMdpTrajStepKernel (π : MDPPolicy M Φ) (t : ℕ)
    [IsMarkovKernel (π (t + 1))] : IsMarkovKernel (mdpTrajStepKernel ν Λ priorPhi π t) := by
  unfold mdpTrajStepKernel
  exact inferInstanceAs (IsMarkovKernel
    (((Kernel.id ×ₖ π (t + 1)) ∘ₖ mdpTransitionKernel ν Λ priorPhi).comap _ _))

/-- Ionescu-Tulcea trajectory probability measure induced by `h₀` and `π`. -/
noncomputable def mdpTrajMeasure (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) : Measure (ℕ → AssetState Φ × (Fin M → Bool)) :=
  let _ : ∀ t, IsMarkovKernel (π t) := hπ
  Kernel.trajMeasure ((Measure.dirac h₀) ⊗ₘ π 0) (mdpTrajStepKernel ν Λ priorPhi π)

/-- `mdpTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMdpTrajMeasure (π : MDPPolicy M Φ)
    (hπ : ∀ t, IsMarkovKernel (π t)) (h₀ : AssetState Φ) :
    IsProbabilityMeasure (mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
  let _ : ∀ t, IsMarkovKernel (π t) := hπ; unfold mdpTrajMeasure; infer_instance

/-- Finite-horizon expected discounted cost over epochs `t = 0, ..., T`. -/
noncomputable def mdpFiniteHorizonCost (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
    (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t)) (T : ℕ) (h₀ : AssetState Φ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.range (T + 1),
      γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
    ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀

/-- Infinite-horizon expected discounted cost
`J(π)(h₀) = ∑' t, E_π[γ^t C(h(t), a(t)) | h(0) = h₀]`. -/
noncomputable def mdpDiscountedCost (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
    (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t)) (h₀ : AssetState Φ) : ℝ :=
  ∑' t : ℕ, ∫ ω, γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
    ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀

private lemma integrable_traj_cost_term (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
    (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t)) (h₀ : AssetState Φ) (t : ℕ) :
    Integrable (fun ω : ℕ → AssetState Φ × (Fin M → Bool) ↦
        γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2)
      (mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
  let C₀ : ℝ := |cST| + ∑ m : Fin M, max |cPM m| |cCM m|
  have hmeas : Measurable (fun ω : ℕ → AssetState Φ × (Fin M → Bool) ↦
      γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2) :=
    measurable_const.mul
      ((measurable_maintenanceCost_uncurry ξ cPM cCM cST).comp (measurable_pi_apply t))
  refine integrable_of_measurable_of_abs_le _ hmeas (C := |γ| ^ t * C₀) fun ω ↦ ?_
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_maintenanceCost_le ξ cPM cCM cST _ _)
    (pow_nonneg (abs_nonneg γ) t)

private lemma mdpFiniteHorizonCost_eq_sum_integral (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ)
    (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t)) (T : ℕ) (h₀ : AssetState Φ) :
    mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ =
      ∑ t ∈ Finset.range (T + 1),
        ∫ ω, γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
          ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ :=
  integral_finsetSum _ fun t _ ↦
    integrable_traj_cost_term ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ t

/-- Convergence of the finite-horizon expected discounted costs as `T → ∞`. -/
theorem tendsto_mdpFiniteHorizonCost (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) :
    Tendsto (fun T ↦ mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀)
      atTop (𝓝 (mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀)) := by
  let _ : ∀ t, IsMarkovKernel (π t) := hπ
  let C₀ : ℝ := |cST| + ∑ m : Fin M, max |cPM m| |cCM m|
  have hsum : Summable fun t : ℕ ↦
      ∫ ω, γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
        ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
    refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C₀).of_norm_bounded fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have hint := integrable_traj_cost_term ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ t
    calc |∫ ω, γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
          ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀|
        ≤ ∫ ω, |γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2|
            ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _, γ ^ t * C₀ ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ :=
          integral_mono hint.abs (integrable_const _) fun ω ↦ by
            rw [abs_mul, abs_pow, abs_of_nonneg hγ₀]
            exact mul_le_mul_of_nonneg_left (abs_maintenanceCost_le ξ cPM cCM cST _ _)
              (pow_nonneg hγ₀ t)
      _ = γ ^ t * C₀ := by simp
  simp_rw [mdpFiniteHorizonCost_eq_sum_integral]
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- `mdpDiscountedCost` equals the trajectory expectation of the discounted infinite sum. -/
theorem mdpDiscountedCost_eq_integral_tsum (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) :
    mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ =
      ∫ ω, ∑' t : ℕ, γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
        ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
  let _ : ∀ t, IsMarkovKernel (π t) := hπ
  let C₀ : ℝ := |cST| + ∑ m : Fin M, max |cPM m| |cCM m|
  have hF_int := integrable_traj_cost_term ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀
  have hF_sum : Summable fun t : ℕ ↦
      ∫ ω, ‖γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2‖
        ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
    refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C₀).of_nonneg_of_le
      (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun t ↦ ?_
    calc ∫ ω, ‖γ ^ t * maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2‖
          ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀
        ≤ ∫ _, γ ^ t * C₀ ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ :=
          integral_mono (hF_int t).norm (integrable_const _) fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀]
            exact mul_le_mul_of_nonneg_left (abs_maintenanceCost_le ξ cPM cCM cST _ _)
              (pow_nonneg hγ₀ t)
      _ = γ ^ t * C₀ := by simp
  rw [mdpDiscountedCost, integral_tsum_of_summable_integral_norm hF_int hF_sum]

private lemma mdpTrajMeasure_eval_zero (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) {g : AssetState Φ × (Fin M → Bool) → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ p, |g p| ≤ C) :
    ∫ ω, g (ω 0) ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ = ∫ a, g (h₀, a) ∂(π 0 h₀) := by
  let _ : ∀ t, IsMarkovKernel (π t) := hπ
  let X : ℕ → Type _ := fun _ ↦ AssetState Φ × (Fin M → Bool)
  let μ₀ : Measure (X 0) := (Measure.dirac h₀) ⊗ₘ π 0
  let κ := mdpTrajStepKernel ν Λ priorPhi π
  let e : (Π i : Finset.Iic 0, X i.1) ≃ᵐ X 0 := MeasurableEquiv.piUnique _
  have h0 : (Kernel.trajMeasure μ₀ κ).map (Preorder.frestrictLe 0) = μ₀.map e.symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hproj : (fun ω : ℕ → AssetState Φ × (Fin M → Bool) ↦ ω 0) = e ∘ Preorder.frestrictLe 0 := rfl
  have hmp : (mdpTrajMeasure ν Λ priorPhi π hπ h₀).map (fun ω ↦ ω 0) = μ₀ := by
    rw [mdpTrajMeasure]; change (Kernel.trajMeasure μ₀ κ).map (fun ω ↦ ω 0) = μ₀
    rw [hproj, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0), h0,
      Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm,
      Measure.map_id]
  have hint_g : Integrable g μ₀ := integrable_of_measurable_of_abs_le _ hg hb
  rw [← integral_map (measurable_pi_apply 0).aemeasurable (hmp ▸ hint_g).aestronglyMeasurable,
    hmp, Measure.integral_compProd hint_g, integral_dirac]

private lemma mdpTrajMeasure_eval_succ (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) (t : ℕ) {g : AssetState Φ × (Fin M → Bool) → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ p, |g p| ≤ C) :
    ∫ ω, g (ω (t + 1)) ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ =
      ∫ ω, ∫ h', ∫ a', g (h', a') ∂(π (t + 1) h') ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1
        ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
  let _ : ∀ k, IsMarkovKernel (π k) := hπ
  let X : ℕ → Type _ := fun _ ↦ AssetState Φ × (Fin M → Bool)
  let μ₀ : Measure (X 0) := (Measure.dirac h₀) ⊗ₘ π 0
  let κ := mdpTrajStepKernel ν Λ priorPhi π
  have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := μ₀) (κ := κ) (a := t)
  change ((mdpTrajMeasure ν Λ priorPhi π hπ h₀).map (Preorder.frestrictLe t)) ⊗ₘ κ t =
    (mdpTrajMeasure ν Λ priorPhi π hπ h₀).map
      (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) at hjoint
  have hint_snd : Integrable (fun p : (Π i : Finset.Iic t, X i) × X (t + 1) ↦ g p.2)
      (((mdpTrajMeasure ν Λ priorPhi π hπ h₀).map (Preorder.frestrictLe t)) ⊗ₘ κ t) :=
    integrable_of_measurable_of_abs_le _ (hg.comp measurable_snd) fun p ↦ hb p.2
  have hm_pair : Measurable (fun ω : ℕ → AssetState Φ × (Fin M → Bool) ↦
      (Preorder.frestrictLe t ω, ω (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hint_map : Integrable (fun q : (Π i : Finset.Iic t, X i) × X (t + 1) ↦ g q.2)
      ((mdpTrajMeasure ν Λ priorPhi π hπ h₀).map
        (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)))) := by rwa [← hjoint]
  rw [show ∫ ω, g (ω (t + 1)) ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ =
        ∫ q, g q.2 ∂((mdpTrajMeasure ν Λ priorPhi π hπ h₀).map
          (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)))) from
      (integral_map hm_pair.aemeasurable hint_map.aestronglyMeasurable).symm,
    ← hjoint, Measure.integral_compProd hint_snd,
    integral_map (Preorder.measurable_frestrictLe t).aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [κ, mdpTrajStepKernel, Kernel.comap_apply, Preorder.frestrictLe_apply]
    rw [Kernel.comp_apply, mdpTransitionKernel_apply, ← Measure.compProd_eq_comp_prod]
    exact Measure.integral_compProd (integrable_of_measurable_of_abs_le _ hg hb)
  · exact (measurable_integral_kernel (κ t) hg hb).aestronglyMeasurable

private lemma mdpTrajMeasure_ae_of_sec_zero (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) (t : ℕ) {bad : Set (AssetState Φ × (Fin M → Bool))}
    (hbad_meas : MeasurableSet bad) (hbad_zero : ∀ s h', π s h' {a' | (h', a') ∈ bad} = 0) :
    ∀ᵐ ω ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀, ω t ∉ bad := by
  let _ : ∀ k, IsMarkovKernel (π k) := hπ
  have hind_meas : Measurable (bad.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator hbad_meas
  have hind_bdd : ∀ p, |bad.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 :=
    fun p ↦ by by_cases hp : p ∈ bad <;> simp [hp]
  have hsec_zero : ∀ s h', ∫ a', bad.indicator (fun _ ↦ (1 : ℝ)) (h', a') ∂(π s h') = 0 :=
    fun s h' ↦ by
      have hsec : (fun a' ↦ bad.indicator (fun _ ↦ (1 : ℝ)) (h', a')) =
          ({a' | (h', a') ∈ bad}).indicator (fun _ ↦ (1 : ℝ)) := by
        funext a'; by_cases ha' : (h', a') ∈ bad
        · simp [Set.indicator_of_mem, ha']
        · simp [Set.indicator_of_notMem, ha']
      rw [hsec, integral_indicator MeasurableSet.of_discrete, setIntegral_const, Measure.real_def,
        hbad_zero s h']; simp
  have hzero : ∫ ω, bad.indicator (fun _ ↦ (1 : ℝ)) (ω t)
      ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ = 0 := by
    cases t with
    | zero => rw [mdpTrajMeasure_eval_zero ν Λ priorPhi π hπ h₀ hind_meas hind_bdd, hsec_zero 0 h₀]
    | succ t =>
      rw [mdpTrajMeasure_eval_succ ν Λ priorPhi π hπ h₀ t hind_meas hind_bdd]
      simp [hsec_zero (t + 1)]
  have hint := integrable_of_measurable_of_abs_le (mdpTrajMeasure ν Λ priorPhi π hπ h₀)
    (hind_meas.comp (measurable_pi_apply t)) (C := 1) fun ω ↦ hind_bdd (ω t)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint).mp hzero
  filter_upwards [hae] with ω hω hmem; simp [Set.indicator_of_mem hmem] at hω

end TrajMeasure

section GlobalOptimality

variable {M : ℕ} {Φ : Fin M → Set ℝ}
variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Canonical optimal stationary deterministic policy induced by `mdpOptimalAction`. -/
noncomputable def mdpOptimalPolicy : MDPPolicy M Φ :=
  stationaryMDPPolicy (mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi)
    (measurable_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi)

/-- `mdpOptimalPolicy` is admissible. -/
theorem isAdmissibleMDPPolicy_mdpOptimalPolicy :
    IsAdmissibleMDPPolicy ξ (mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) :=
  isAdmissibleMDPPolicy_stationary _
    (mdpOptimalAction_mem_networkActionSet ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi)

private lemma mdp_scaled_bellman_bound (π : MDPPolicy M Φ) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : AssetState Φ) (s : ℝ)
    (hQ : ∀ t, ∀ᵐ ω ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀,
      s * mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi (ω t).1 ≤
        s * (maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2 +
          γ * ∫ h', mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h'
            ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1)) :
    s * mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      s * mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ := by
  let _ : ∀ k, IsMarkovKernel (π k) := hπ
  let Vstar := mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  have hV_meas := measurable_mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  obtain ⟨B, _, hB⟩ := exists_abs_mdpOptimalValue_le ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  let C₀ : ℝ := |cST| + ∑ m : Fin M, max |cPM m| |cCM m|
  have hint_V : ∀ k, Integrable (fun ω ↦ Vstar (ω k).1) (mdpTrajMeasure ν Λ priorPhi π hπ h₀) :=
    fun k ↦ integrable_of_measurable_of_abs_le _
      (hV_meas.comp (measurable_fst.comp (measurable_pi_apply k))) fun ω ↦ hB (ω k).1
  have hint_C : ∀ k, Integrable (fun ω ↦ maintenanceCost ξ cPM cCM cST (ω k).1 (ω k).2)
      (mdpTrajMeasure ν Λ priorPhi π hπ h₀) := fun k ↦ integrable_of_measurable_of_abs_le _
    ((measurable_maintenanceCost_uncurry ξ cPM cCM cST).comp (measurable_pi_apply k))
    (C := C₀) fun ω ↦ abs_maintenanceCost_le ξ cPM cCM cST _ _
  have hstep : ∀ t,
      s * ∫ ω, Vstar (ω t).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ ≤
        s * (∫ ω, maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
              ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ +
            γ * ∫ ω, Vstar (ω (t + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
    intro t
    have hint_next : Integrable
        (fun ω ↦ ∫ h', Vstar h' ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1)
        (mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
      have hm : Measurable (fun ω : ℕ → AssetState Φ × (Fin M → Bool) ↦
          ∫ h', Vstar h' ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1) := by
        simpa only [Function.comp_def, mdpTransitionKernel_apply] using
          (measurable_integral_kernel (mdpTransitionKernel ν Λ priorPhi) hV_meas hB).comp
            (measurable_pi_apply t)
      exact integrable_of_measurable_of_abs_le _ hm (C := B) fun ω ↦
        abs_integral_kernel_le (mdpStepKernel ν Λ priorPhi (ω t).2) hV_meas hB (ω t).1
    have hnext_eq :
        ∫ ω, Vstar (ω (t + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ =
          ∫ ω, ∫ h', Vstar h' ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1
            ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
      rw [mdpTrajMeasure_eval_succ ν Λ priorPhi π hπ h₀ t
        (g := fun p : AssetState Φ × (Fin M → Bool) ↦ Vstar p.1)
        (hV_meas.comp measurable_fst) (fun p ↦ hB p.1)]
      simp [integral_const]
    have hmono := integral_mono_ae ((hint_V t).const_mul s)
      ((hint_C t).add (hint_next.const_mul γ) |>.const_mul s) (hQ t)
    rw [integral_const_mul, integral_const_mul] at hmono
    change s * ∫ ω, Vstar (ω t).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ ≤
        s * ∫ ω, maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2 +
            γ * ∫ h', Vstar h' ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1
          ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ at hmono
    have hrhs : ∫ ω, (maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2 +
          γ * ∫ h', Vstar h' ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1)
          ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ =
        (∫ ω, maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2
            ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ +
          γ * ∫ ω, Vstar (ω (t + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
      rw [integral_add (hint_C t) (hint_next.const_mul γ), integral_const_mul, hnext_eq]
    rwa [hrhs] at hmono
  have h0_eq : ∫ ω, Vstar (ω 0).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ = Vstar h₀ := by
    simpa using mdpTrajMeasure_eval_zero ν Λ priorPhi π hπ h₀
      (g := fun p : AssetState Φ × (Fin M → Bool) ↦ Vstar p.1)
      (hV_meas.comp measurable_fst) fun p ↦ hB p.1
  have hfinite : ∀ T : ℕ, s * Vstar h₀ ≤
      s * (mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
        γ ^ (T + 1) * ∫ ω, Vstar (ω (T + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by
    intro T; induction T with
    | zero =>
      have hs := hstep 0; rw [h0_eq] at hs
      have hfh : mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ 0 h₀ =
          ∫ ω, maintenanceCost ξ cPM cCM cST (ω 0).1 (ω 0).2
            ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by simp [mdpFiniteHorizonCost]
      simpa only [hfh, zero_add, pow_one] using hs
    | succ T ih =>
      have hmul := mul_le_mul_of_nonneg_left (hstep (T + 1)) (pow_nonneg hγ₀ (T + 1))
      have hfh_succ :
          mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ (T + 1) h₀ =
            mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
              γ ^ (T + 1) * ∫ ω, maintenanceCost ξ cPM cCM cST (ω (T + 1)).1 (ω (T + 1)).2
                ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ := by
        rw [mdpFiniteHorizonCost_eq_sum_integral, mdpFiniteHorizonCost_eq_sum_integral,
          Finset.sum_range_succ, ← integral_const_mul]
      rw [hfh_succ]
      calc s * Vstar h₀ ≤ s * (mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
            γ ^ (T + 1) * ∫ ω, Vstar (ω (T + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := ih
        _ = s * mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
            γ ^ (T + 1) * (s * ∫ ω, Vstar (ω (T + 1)).1
              ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by ring
        _ ≤ s * mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
            γ ^ (T + 1) * (s * (∫ ω, maintenanceCost ξ cPM cCM cST (ω (T + 1)).1 (ω (T + 1)).2
                ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ +
              γ * ∫ ω, Vstar (ω (T + 2)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀)) :=
            add_le_add le_rfl hmul
        _ = s * ((mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST γ π hπ T h₀ +
              γ ^ (T + 1) * ∫ ω, maintenanceCost ξ cPM cCM cST (ω (T + 1)).1 (ω (T + 1)).2
                ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) +
            γ ^ (T + 1 + 1) * ∫ ω, Vstar (ω (T + 2)).1
              ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀) := by rw [pow_succ]; ring
  have htail : Tendsto
      (fun T ↦ γ ^ (T + 1) * ∫ ω, Vstar (ω (T + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℕ ↦ γ ^ (T + 1) * B) atTop (𝓝 0) := by
      simpa [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).comp
        (tendsto_add_atTop_nat 1)).mul_const B
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) hpow)
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ (T + 1))
    calc |∫ ω, Vstar (ω (T + 1)).1 ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀|
        ≤ ∫ ω, |Vstar (ω (T + 1)).1| ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀ :=
          integral_mono (hint_V (T + 1)).abs (integrable_const B) fun ω ↦ hB (ω (T + 1)).1
      _ = B := by simp
  have hlim := ((tendsto_mdpFiniteHorizonCost ν Λ priorPhi ξ cPM cCM cST hγ₀ hγ₁ π hπ h₀).add
    htail).const_mul s
  simpa only [add_zero] using ge_of_tendsto hlim (Eventually.of_forall hfinite)

/-- Trajectory lower bound for ALL admissible nonstationary randomized policies `π`. -/
theorem mdpOptimalValue_le_mdpDiscountedCost {π : MDPPolicy M Φ}
    (hπ_adm : IsAdmissibleMDPPolicy ξ π) (h₀ : AssetState Φ) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ_adm.isMarkovKernel h₀ := by
  let _ : ∀ k, IsMarkovKernel (π k) := hπ_adm.isMarkovKernel
  let bad : Set (AssetState Φ × (Fin M → Bool)) := {p | p.2 ∉ networkActionSet ξ p.1}
  have hbad_meas : MeasurableSet bad := by
    have heq : bad = ⋃ a : Fin M → Bool, {h : AssetState Φ | a ∉ networkActionSet ξ h} ×ˢ {a} := by
      ext ⟨h, a⟩; simp [bad]
    rw [heq]; exact MeasurableSet.iUnion fun a ↦
      (measurableSet_networkActionSet ξ a).compl.prod (measurableSet_singleton a)
  have hbad_zero : ∀ s h', π s h' {a' | (h', a') ∈ bad} = 0 := fun s h' ↦ by
    have hsec : {a' | (h', a') ∈ bad} = (networkActionSet ξ h')ᶜ := by ext a'; simp [bad]
    rw [hsec]; exact hπ_adm.ae_feasible s h'
  simpa only [one_mul] using mdp_scaled_bellman_bound ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    π hπ_adm.isMarkovKernel h₀ 1 fun t ↦ by
      filter_upwards [mdpTrajMeasure_ae_of_sec_zero ν Λ priorPhi π hπ_adm.isMarkovKernel h₀ t
        hbad_meas hbad_zero] with ω hω
      have ha_mem : (ω t).2 ∈ networkActionSet ξ (ω t).1 := by simpa [bad] using hω
      simpa only [one_mul, mdpOptimalQ_apply] using
        mdpOptimalValue_le_mdpOptimalQ ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi ha_mem

/-- Exact attainment: `mdpOptimalPolicy` achieves `mdpDiscountedCost = mdpOptimalValue`. -/
theorem mdpDiscountedCost_mdpOptimalPolicy_eq (h₀ : AssetState Φ) :
    mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ
        (mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi)
        (isAdmissibleMDPPolicy_mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi).isMarkovKernel
        h₀ =
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ := by
  let π := mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  let hπ :=
    (isAdmissibleMDPPolicy_mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi).isMarkovKernel
  let _ : ∀ k, IsMarkovKernel (π k) := hπ
  let d := mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  have hd_meas := measurable_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
  let bad : Set (AssetState Φ × (Fin M → Bool)) := {p | p.2 ≠ d p.1}
  have hbad_meas : MeasurableSet bad := by
    have heq : bad = ⋃ a : Fin M → Bool, (d ⁻¹' {a})ᶜ ×ˢ {a} := by
      ext ⟨h, a⟩; simp [bad, eq_comm]
    rw [heq]; exact MeasurableSet.iUnion fun a ↦
      (hd_meas (measurableSet_singleton a)).compl.prod (measurableSet_singleton a)
  have hbad_zero : ∀ s h', π s h' {a' | (h', a') ∈ bad} = 0 := fun s h' ↦ by
    have hsec : {a' | (h', a') ∈ bad} = ({d h'}ᶜ : Set (Fin M → Bool)) := by ext a'; simp [bad]
    rw [hsec]; change (Measure.dirac (d h')) ({d h'}ᶜ) = 0
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
  have hae_eq : ∀ t, ∀ᵐ ω ∂mdpTrajMeasure ν Λ priorPhi π hπ h₀,
      mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi (ω t).1 =
        maintenanceCost ξ cPM cCM cST (ω t).1 (ω t).2 +
          γ * ∫ h', mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h'
            ∂mdpStepKernel ν Λ priorPhi (ω t).2 (ω t).1 := fun t ↦ by
    filter_upwards [mdpTrajMeasure_ae_of_sec_zero ν Λ priorPhi π hπ h₀ t
      hbad_meas hbad_zero] with ω hω
    have hact : (ω t).2 = d (ω t).1 := by simpa [bad] using hω
    rw [hact]; exact (mdpOptimalQ_mdpOptimalAction ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi (ω t).1).symm
  have hle : mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ :=
    mdpOptimalValue_le_mdpDiscountedCost ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
      (isAdmissibleMDPPolicy_mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi) h₀
  have hge : (-1 : ℝ) * mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      (-1 : ℝ) * mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ h₀ :=
    mdp_scaled_bellman_bound ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi π hπ h₀ (-1) fun t ↦ by
      filter_upwards [hae_eq t] with ω hω; rw [hω]
  linarith

/-- Global trajectory optimality: `mdpOptimalValue ... h₀` is the least infinite-horizon
expected discounted cost over all admissible nonstationary randomized policies, attained by
`mdpOptimalPolicy`. -/
theorem isLeast_mdpDiscountedCost (h₀ : AssetState Φ) :
    IsLeast
      {J : ℝ | ∃ (π : MDPPolicy M Φ) (hπ : IsAdmissibleMDPPolicy ξ π),
        J = mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ π hπ.isMarkovKernel h₀}
      (mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀) := by
  refine ⟨⟨mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi,
      isAdmissibleMDPPolicy_mdpOptimalPolicy ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi,
      (mdpDiscountedCost_mdpOptimalPolicy_eq ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀).symm⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact mdpOptimalValue_le_mdpDiscountedCost ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi hπ h₀

end GlobalOptimality

end TrajectoryOptimality

end Papers.arxiv_2410_18246
