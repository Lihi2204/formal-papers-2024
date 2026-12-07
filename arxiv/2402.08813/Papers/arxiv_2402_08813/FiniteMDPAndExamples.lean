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

public import Papers.arxiv_2402_08813.AffineBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Binomial

/-!
# Finite-State DP Solvability, Inventory Management Examples, and Stability Witnesses

Finite-state and finite-action dynamic programming solvability (`main.tex:251`), the inventory
management case study (`sec:inventory`, `eq:IM-bound-w`), initial-state dependent weight families
(`sec:weight`, `eq:Vw-bound`, `eq:W`), generalized affine cost-transformation inventory bounds
(`eq:alpha_beta_IM-bound-w`), strict policy-vs-model stability separation (`rem:pi-better`,
`sec:pi_better`), and a joint non-vacuity witness for all standing model-approximation assumptions.

## Main declarations

* `Papers.arxiv_2402_08813.exists_detPolicy_mem_greedySet_of_finite`,
  `Papers.arxiv_2402_08813.isPolicyStable_of_finite_const_one`,
  `Papers.arxiv_2402_08813.isPolicyStable_of_finite_of_drift`,
  `Papers.arxiv_2402_08813.isDPSolvable_of_finite`: greedy deterministic policies, finite
  policy stability, and DP solvability for arbitrary finite-state, finite-action MDPs.
* `Papers.arxiv_2402_08813.InventoryState`, `Papers.arxiv_2402_08813.InventoryParams`,
  `Papers.arxiv_2402_08813.clipInt`, `Papers.arxiv_2402_08813.inventoryKernel`,
  `Papers.arxiv_2402_08813.inventoryCost`, `Papers.arxiv_2402_08813.inventoryMDP`,
  `Papers.arxiv_2402_08813.invOrigParams`, `Papers.arxiv_2402_08813.invHatParams`,
  `Papers.arxiv_2402_08813.invWeight`, `Papers.arxiv_2402_08813.inv_assmDPSolvable`,
  `Papers.arxiv_2402_08813.eq_IM_bound_w`: inventory management model, concrete §4.1 parameters,
  DP solvability, and pointwise weighted-norm sandwich (`eq:IM-bound-w`).
* `Papers.arxiv_2402_08813.optValueFun_apply_eq_of_isDPSolvable`,
  `Papers.arxiv_2402_08813.policyValueFun_apply_eq_of_isPolicyStable`,
  `Papers.arxiv_2402_08813.eq_Vw_bound`, `Papers.arxiv_2402_08813.invWeightFamily`:
  weight-independence of optimal and policy values, state-dependent weight-family sandwich
  (`eq:Vw-bound`), and the Section 4.2 weight family (`eq:W`).
* `Papers.arxiv_2402_08813.eq_alpha_beta_IM_bound_w`,
  `Papers.arxiv_2402_08813.bellmanMismatchPolicyAlpha_one_zero`,
  `Papers.arxiv_2402_08813.bellmanOptMismatchERealAlpha_one_zero`: generalized
  cost-transformation sandwich (`eq:alpha_beta_IM-bound-w`) and specialization at `(1, 0)`.
* `Papers.arxiv_2402_08813.gapWeight`, `Papers.arxiv_2402_08813.gapMDP`,
  `Papers.arxiv_2402_08813.gapPolicy`,
  `Papers.arxiv_2402_08813.minPolicyKappa_gapPolicy_lt_minModelKappa`,
  `Papers.arxiv_2402_08813.not_isModelStable_gapMDP`,
  `Papers.arxiv_2402_08813.rem_pi_better_witness`: explicit 2-state, 2-action MDP witnessing
  strict separation `minPolicyKappa < minModelKappa` and policy stability without model stability.
* `Papers.arxiv_2402_08813.nvWeight`, `Papers.arxiv_2402_08813.nvOrigMDP`,
  `Papers.arxiv_2402_08813.nvHatMDP`, `Papers.arxiv_2402_08813.nv_assmDPSolvable`,
  `Papers.arxiv_2402_08813.joint_nonvacuity_witness`: explicit non-trivial 2-state, 2-action MDP
  pair satisfying all seven standing assumptions simultaneously.

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`):
* `main.tex:251, 727`: `isDPSolvable_of_finite`.
* `main.tex:709-780` (`sec:inventory`, `eq:IM-bound-w`): `InventoryState`, `InventoryParams`,
  `inventoryMDP`, `invOrigParams`, `invHatParams`, `invWeight`, `inv_assmDPSolvable`,
  `eq_IM_bound_w`.
* `main.tex:781-803` (`sec:weight`, `eq:Vw-bound`, `eq:W`):
  `optValueFun_apply_eq_of_isDPSolvable`, `policyValueFun_apply_eq_of_isPolicyStable`,
  `eq_Vw_bound`, `invWeightFamily`.
* `main.tex:820-837` (`eq:alpha_beta_IM-bound-w`): `eq_alpha_beta_IM_bound_w`,
  `bellmanMismatchPolicyAlpha_one_zero`, `bellmanOptMismatchERealAlpha_one_zero`.
* `main.tex:293-304, 987-1011` (`rem:pi-better`, `sec:pi_better`):
  `minPolicyKappa_gapPolicy_lt_minModelKappa`, `not_isModelStable_gapMDP`, `rem_pi_better_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2402_08813

/-! ### 1. Finite-State and Finite-Action DP Solvability -/

section FiniteMDP

private lemma finite_abs_bound {S : Type*} [Finite S] (f : S → ℝ) :
    ∃ C ≥ 0, ∀ s, |f s| ≤ C := by
  let _ := Fintype.ofFinite S
  refine ⟨∑ s : S, |f s|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun s ↦ ?_⟩
  exact Finset.single_le_sum (f := fun x ↦ |f x|) (fun x _ ↦ abs_nonneg _) (Finset.mem_univ s)

private lemma integrable_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (f : S → ℝ) (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, _, hC⟩ := finite_abs_bound f
  exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (ae_of_all _ fun s ↦ by simpa only [Real.norm_eq_abs] using hC s)

private def finiteWeightedSupFun {S : Type*} [Finite S] {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : S → ℝ) : WeightedSupFun S w :=
  let _ := Fintype.ofFinite S
  let C := ∑ s : S, |f s|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  weightedSupFunOf f hC fun s ↦ by
    have h1 : |f s| ≤ C :=
      Finset.single_le_sum (f := fun x ↦ |f x|) (fun x _ ↦ abs_nonneg _) (Finset.mem_univ s)
    exact h1.trans (le_mul_of_one_le_right hC (hw s))

@[simp]
private lemma finiteWeightedSupFun_apply {S : Type*} [Finite S] {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (f : S → ℝ) (s : S) :
    finiteWeightedSupFun hw f s = f s := by
  simp [finiteWeightedSupFun]

private def bellmanActionReal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.cost (s, a) + M.γ * ∫ s', v s' ∂(M.kernel (s, a))

private lemma bellmanActionEReal_eq_coe_real_of_finite {S A : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionEReal M v s a = (bellmanActionReal M v s a : EReal) := by
  have : IsMarkovKernel M.kernel := M.isMarkovKernel_kernel
  have hint := integrable_of_finite v (M.kernel (s, a))
  rw [bellmanActionEReal_def, bellmanActionReal, extIntegral_eq_coe_integral hint,
    ← EReal.coe_mul, ← EReal.coe_add]

private lemma iInf_ereal_coe_eq_finset_inf' {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (⨅ a : A, (f a : EReal)) = ((Finset.univ.inf' Finset.univ_nonempty f : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr
    (Finset.inf'_le f (Finset.mem_univ a)))
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [ha₀]
  exact iInf_le (fun a ↦ (f a : EReal)) a₀

private lemma abs_finset_inf'_sub_le {A : Type*} {t : Finset A} (ht : t.Nonempty)
    {f g : A → ℝ} {B : ℝ} (hB : ∀ a ∈ t, |f a - g a| ≤ B) :
    |t.inf' ht f - t.inf' ht g| ≤ B := by
  have one_dir : ∀ u v : A → ℝ, (∀ a ∈ t, |u a - v a| ≤ B) →
      t.inf' ht u - t.inf' ht v ≤ B := fun u v huv ↦ by
    have hle : t.inf' ht u - B ≤ t.inf' ht v := Finset.le_inf' ht v fun a ha ↦ by
      have h1 : t.inf' ht u ≤ u a := Finset.inf'_le u ha
      have h2 : u a - v a ≤ B := (le_abs_self _).trans (huv a ha)
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [one_dir g f fun a ha ↦ by rw [abs_sub_comm]; exact hB a ha],
    one_dir f g hB⟩

private lemma bellmanOptOpEReal_eq_coe_inf'_of_finite {S A : Type*} [Finite S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) (v : S → ℝ) (s : S) :
    bellmanOptOpEReal M v s =
      ((Finset.univ.inf' Finset.univ_nonempty (bellmanActionReal M v s) : ℝ) : EReal) := by
  rw [bellmanOptOpEReal_def]
  simp_rw [bellmanActionEReal_eq_coe_real_of_finite]
  exact iInf_ereal_coe_eq_finset_inf' (bellmanActionReal M v s)

private lemma bellmanOptOpReal_eq_inf'_of_finite {S A : Type*} [Finite S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) (v : S → ℝ) (s : S) :
    bellmanOptOpReal M v s = Finset.univ.inf' Finset.univ_nonempty (bellmanActionReal M v s) := by
  rw [bellmanOptOpReal_def, bellmanOptOpEReal_eq_coe_inf'_of_finite, EReal.toReal_coe]

/-- In any finite-state, finite-action MDP with nonempty action space, every real-valued function
`v : S → ℝ` admits a deterministic one-step greedy policy `detPolicy d hd ∈ greedySet M v`. -/
theorem exists_detPolicy_mem_greedySet_of_finite {S A : Type*} [Finite S] [Finite A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) (v : S → ℝ) :
    ∃ (d : S → A) (hd : Measurable d), detPolicy d hd ∈ greedySet M v := by
  let _ := Fintype.ofFinite A
  have hex : ∀ s : S, ∃ a ∈ (Finset.univ : Finset A),
      Finset.univ.inf' Finset.univ_nonempty (bellmanActionReal M v s) =
        bellmanActionReal M v s a :=
    fun s ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty (bellmanActionReal M v s)
  choose d hd_prop using hex
  have hd_m : Measurable d := measurable_of_countable d
  refine ⟨d, hd_m, mem_greedySet_iff.mpr ⟨inferInstance, fun s ↦ ?_⟩⟩
  rw [bellmanOptOpEReal_eq_coe_inf'_of_finite, (hd_prop s).2,
    ← bellmanActionEReal_eq_coe_real_of_finite, bellmanActionEReal_def, bellmanOpEReal_def,
    policyNextKernel_detPolicy, detPolicy_apply]
  have hint_c : Integrable (fun a ↦ M.cost (s, a)) (Measure.dirac (d s)) :=
    integrable_dirac' (M.measurable_cost.comp measurable_prodMk_left).stronglyMeasurable
      eNorm_lt_top
  rw [extIntegral_eq_coe_integral hint_c,
    integral_dirac' (fun a ↦ M.cost (s, a)) (d s)
      (M.measurable_cost.comp measurable_prodMk_left).stronglyMeasurable]

/-- In any finite-state, finite-action MDP, every Markov policy is `(1, fun _ ↦ 1)`-stable. -/
theorem isPolicyStable_of_finite_const_one {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] (M : MDP S A) (π : Kernel S A)
    [IsMarkovKernel π] :
    IsPolicyStable M 1 (fun _ ↦ 1) π := by
  obtain ⟨C, hC, hcost⟩ := finite_abs_bound M.cost
  have hint : ∀ s, Integrable (fun a ↦ M.cost (s, a)) (π s) := fun s ↦
    Integrable.of_bound
      (M.measurable_cost.comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using hcost (s, a))
  refine (isPolicyStable_const_one_iff M π).mpr ⟨hint, C, hC, fun s ↦ ?_⟩
  rw [policyCost_def]
  calc |∫ a, M.cost (s, a) ∂(π s)|
      ≤ ∫ a, |M.cost (s, a)| ∂(π s) := abs_integral_le_integral_abs
    _ ≤ ∫ _, C ∂(π s) := integral_mono (hint s).abs (integrable_const C) fun a ↦ hcost (s, a)
    _ = C := by simp

/-- In any finite-state, finite-action MDP, if `0 < κ`, `M.γ * κ < 1`, and the one-step expected
weight drift `∫ w(s') P(ds'|s, a) ≤ κ * w(s)` holds for every state-action pair `(s, a)`, then
every Markov policy `π` is `(κ, w)`-stable. -/
theorem isPolicyStable_of_finite_of_drift {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) {κ : ℝ} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (hκ : 0 < κ)
    (hγκ : M.γ * κ < 1) (hdrift : ∀ s a, ∫ s', w s' ∂(M.kernel (s, a)) ≤ κ * w s)
    (π : Kernel S A) [IsMarkovKernel π] :
    IsPolicyStable M κ w π := by
  have hw_m : Measurable w := measurable_of_countable w
  have hw_nn : ∀ s', 0 ≤ w s' := fun s' ↦ zero_le_one.trans (hw s')
  have h1 := isPolicyStable_of_finite_const_one M π
  obtain ⟨C, hC, hcost_bd⟩ := h1.cost_bdd
  have hP_mk : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hcost_w : ∀ s, |policyCost M π s| ≤ C * w s := fun s ↦ by
    simpa only [mul_one] using (hcost_bd s).trans (mul_le_mul_of_nonneg_left (hw s) hC)
  have hw_int : ∀ s, Integrable w (policyNextKernel M π s) := fun s ↦
    integrable_of_finite w (policyNextKernel M π s)
  have hw_ofReal : Measurable fun s' ↦ ENNReal.ofReal (w s') :=
    ENNReal.measurable_ofReal.comp hw_m
  have hdrift_pi : ∀ s, ∫ s', w s' ∂(policyNextKernel M π s) ≤ κ * w s := fun s ↦ by
    have : IsMarkovKernel M.kernel := M.isMarkovKernel_kernel
    have hlint : ∫⁻ s', ENNReal.ofReal (w s') ∂(policyNextKernel M π s) ≤
        ENNReal.ofReal (κ * w s) := by
      rw [lintegral_policyNextKernel M π hw_ofReal s]
      calc ∫⁻ a, ∫⁻ s', ENNReal.ofReal (w s') ∂(M.kernel (s, a)) ∂(π s)
          ≤ ∫⁻ _, ENNReal.ofReal (κ * w s) ∂(π s) := by
            refine lintegral_mono fun a ↦ ?_
            have hint_a := integrable_of_finite w (M.kernel (s, a))
            rw [← ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ hw_nn)]
            exact ENNReal.ofReal_le_ofReal (hdrift s a)
        _ = ENNReal.ofReal (κ * w s) := by simp
    have hint_eq := (ofReal_integral_eq_lintegral_ofReal (hw_int s) (ae_of_all _ hw_nn)).symm
    rw [hint_eq] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (hw_nn s))).mp hlint
  exact ⟨hκ, hγκ, h1.integrable_cost, ⟨C, hC, hcost_w⟩, hw_int, hdrift_pi⟩

private lemma cMin_add_γ_mul_cMinDiv {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) : M.cMin + M.γ * M.cMinDiv = M.cMinDiv := by
  have h1γ : 1 - M.γ ≠ 0 := M.one_sub_γ_pos.ne'
  rw [MDP.cMinDiv_def]
  field_simp [h1γ]
  ring

private noncomputable def finiteBellmanOptFun {S A : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (v : WeightedSupFun S (fun _ ↦ 1)) : WeightedSupFun S (fun _ ↦ 1) :=
  finiteWeightedSupFun (fun _ ↦ le_rfl) (bellmanOptOpReal M v)

private lemma finiteBellmanOptFun_apply {S A : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (v : WeightedSupFun S (fun _ ↦ 1)) (s : S) :
    finiteBellmanOptFun M v s = bellmanOptOpReal M v s := by
  simp [finiteBellmanOptFun]

private lemma finiteBellmanOptFun_mapsTo {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) :
    Set.MapsTo (finiteBellmanOptFun M)
      (valueSet M (fun _ ↦ 1)) (valueSet M (fun _ ↦ 1)) := by
  let _ := Fintype.ofFinite A
  intro v hv
  refine mem_valueSet_iff.mpr ⟨measurable_of_countable _, fun s ↦ ?_⟩
  rw [finiteBellmanOptFun_apply, ← EReal.coe_le_coe_iff,
    bellmanOptOpReal_eq_inf'_of_finite, ← bellmanOptOpEReal_eq_coe_inf'_of_finite,
    ← cMin_add_γ_mul_cMinDiv M]
  exact coe_le_bellmanOptOpEReal M (mem_valueSet_iff.mp hv).2 s

private lemma dist_finiteBellmanOptFun_le {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) [IsPosWeight (fun _ : S ↦ (1 : ℝ))]
    (v₁ v₂ : WeightedSupFun S (fun _ ↦ 1)) :
    dist (finiteBellmanOptFun M v₁) (finiteBellmanOptFun M v₂) ≤ M.γ * dist v₁ v₂ := by
  let _ := Fintype.ofFinite A
  rw [dist_eq_norm, dist_eq_norm]
  refine (WeightedSupFun.norm_le_iff (mul_nonneg M.γ_nonneg (norm_nonneg _))).mpr fun s ↦ ?_
  rw [WeightedSupFun.coe_sub, finiteBellmanOptFun_apply, finiteBellmanOptFun_apply,
    bellmanOptOpReal_eq_inf'_of_finite, bellmanOptOpReal_eq_inf'_of_finite, mul_one]
  refine abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦ ?_
  have : IsMarkovKernel M.kernel := M.isMarkovKernel_kernel
  have hint₁ := integrable_of_finite (v₁ : S → ℝ) (M.kernel (s, a))
  have hint₂ := integrable_of_finite (v₂ : S → ℝ) (M.kernel (s, a))
  rw [bellmanActionReal, bellmanActionReal]
  have hsub : M.cost (s, a) + M.γ * ∫ s', v₁ s' ∂(M.kernel (s, a)) -
      (M.cost (s, a) + M.γ * ∫ s', v₂ s' ∂(M.kernel (s, a))) =
      M.γ * ∫ s', (v₁ s' - v₂ s') ∂(M.kernel (s, a)) := by
    rw [integral_sub hint₁ hint₂]; ring
  rw [hsub, abs_mul, abs_of_nonneg M.γ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
  calc |∫ s', (v₁ s' - v₂ s') ∂(M.kernel (s, a))|
      ≤ ∫ s', |v₁ s' - v₂ s'| ∂(M.kernel (s, a)) := abs_integral_le_integral_abs
    _ ≤ ∫ _, ‖v₁ - v₂‖ ∂(M.kernel (s, a)) := by
        refine integral_mono (hint₁.sub hint₂).abs (integrable_const _) fun s' ↦ ?_
        simpa [WeightedSupFun.coe_sub, mul_one] using
          WeightedSupFun.abs_apply_le_norm_mul (v₁ - v₂) s'
    _ = ‖v₁ - v₂‖ := by simp [integral_const, probReal_univ]

/-- Any finite-state, finite-action MDP with nonempty action space is DP-solvable with respect to
any weight function `w : S → ℝ` satisfying `1 ≤ w s` pointwise (`main.tex:251`, `727`). -/
theorem isDPSolvable_of_finite {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    (M : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) :
    IsDPSolvable M w := by
  let _ := Fintype.ofFinite A
  have : IsPosWeight (fun _ : S ↦ (1 : ℝ)) := isPosWeight_of_one_le (fun _ ↦ le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro v _ s
    rw [bellmanOptOpEReal_eq_coe_inf'_of_finite]
    exact EReal.coe_ne_top _
  · intro v hv
    refine ⟨finiteWeightedSupFun hw (bellmanOptOpReal M v),
      mem_valueSet_iff.mpr ⟨measurable_of_countable _, fun s ↦ ?_⟩,
      fun s ↦ finiteWeightedSupFun_apply hw _ s⟩
    rw [finiteWeightedSupFun_apply, ← EReal.coe_le_coe_iff,
      bellmanOptOpReal_eq_inf'_of_finite, ← bellmanOptOpEReal_eq_coe_inf'_of_finite,
      ← cMin_add_γ_mul_cMinDiv M]
    exact coe_le_bellmanOptOpEReal M (mem_valueSet_iff.mp hv).2 s
  · let hne := valueSet_nonempty M (fun _ ↦ le_rfl)
    let hcl : IsClosed (valueSet M (fun _ ↦ 1)) := isClosed_valueSet M
    let hmap := finiteBellmanOptFun_mapsTo M
    let hcontr : ∀ z₁ ∈ valueSet M (fun _ ↦ 1), ∀ z₂ ∈ valueSet M (fun _ ↦ 1),
        dist (finiteBellmanOptFun M z₁) (finiteBellmanOptFun M z₂) ≤ M.γ * dist z₁ z₂ :=
      fun z₁ _ z₂ _ ↦ dist_finiteBellmanOptFun_le M z₁ z₂
    set V₁ : WeightedSupFun S (fun _ ↦ 1) :=
      closedContractingFixedPoint hne hcl hmap M.γ_nonneg M.γ_lt_one hcontr
    have hV₁_mem : V₁ ∈ valueSet M (fun _ ↦ 1) :=
      closedContractingFixedPoint_mem hne hcl hmap M.γ_nonneg M.γ_lt_one hcontr
    have hV₁_fix : finiteBellmanOptFun M V₁ = V₁ :=
      closedContractingFixedPoint_isFixedPt hne hcl hmap M.γ_nonneg M.γ_lt_one hcontr
    have hV₁_bell : ∀ s, bellmanOptOpReal M V₁ s = V₁ s := fun s ↦ by
      rw [← finiteBellmanOptFun_apply M V₁ s, hV₁_fix]
    obtain ⟨C₁, hC₁, hb₁⟩ := V₁.bdd
    let Vstar : WeightedSupFun S w :=
      weightedSupFunOf (V₁ : S → ℝ) hC₁ fun s ↦
        (hb₁ s).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw s) hC₁)
    have hVstar_coe : (Vstar : S → ℝ) = (V₁ : S → ℝ) :=
      funext fun s ↦ weightedSupFunOf_apply _ _ _ s
    refine ⟨Vstar, mem_valueSet_iff.mpr ⟨measurable_of_countable _, ?_⟩, ?_, ?_, ?_⟩
    · intro s
      rw [hVstar_coe]
      exact (mem_valueSet_iff.mp hV₁_mem).2 s
    · intro π _ s
      have hπ_st := isPolicyStable_of_finite_const_one M π
      rw [valueFn_eq_coe_policyValueFun M (fun _ ↦ le_rfl) hπ_st s, hVstar_coe,
        EReal.coe_le_coe_iff]
      let _ := Fintype.ofFinite S
      have : Nonempty S := ⟨s⟩
      have hP_mk : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
      let d : S → ℝ := fun s' ↦ V₁ s' - policyValueFun M (fun _ ↦ le_rfl) hπ_st s'
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
      set m : ℝ := Finset.univ.sup' Finset.univ_nonempty d
      have hm_ge : ∀ s', d s' ≤ m := fun s' ↦ Finset.le_sup' d (Finset.mem_univ s')
      have hle_s₀ : V₁ s₀ ≤ bellmanOpReal M π V₁ s₀ := by
        rw [← hV₁_bell s₀]
        exact bellmanOptOpReal_le_bellmanOpReal M π (measurable_of_countable _)
          (mem_valueSet_iff.mp hV₁_mem).2 (hπ_st.integrable_cost s₀) (integrable_of_finite _ _)
      have hfix_s₀ : policyValueFun M (fun _ ↦ le_rfl) hπ_st s₀ =
          bellmanOpReal M π (policyValueFun M (fun _ ↦ le_rfl) hπ_st) s₀ :=
        (bellmanOpReal_policyValueFun M (fun _ ↦ le_rfl) hπ_st s₀).symm
      have hcontr_m : m ≤ M.γ * m := by
        have hint₁ := integrable_of_finite (V₁ : S → ℝ) (policyNextKernel M π s₀)
        have hint₂ := integrable_of_finite (policyValueFun M (fun _ ↦ le_rfl) hπ_st : S → ℝ)
          (policyNextKernel M π s₀)
        calc m = d s₀ := hs₀
          _ = V₁ s₀ - policyValueFun M (fun _ ↦ le_rfl) hπ_st s₀ := (rfl)
          _ ≤ bellmanOpReal M π V₁ s₀ -
              bellmanOpReal M π (policyValueFun M (fun _ ↦ le_rfl) hπ_st) s₀ := by
              linarith
          _ = M.γ * (∫ s', V₁ s' ∂(policyNextKernel M π s₀) -
              ∫ s', policyValueFun M (fun _ ↦ le_rfl) hπ_st s'
                ∂(policyNextKernel M π s₀)) := by
              rw [bellmanOpReal_def, bellmanOpReal_def]
              ring
          _ = M.γ * ∫ s', d s' ∂(policyNextKernel M π s₀) := by
              rw [integral_sub hint₁ hint₂]
          _ ≤ M.γ * ∫ _, m ∂(policyNextKernel M π s₀) :=
              mul_le_mul_of_nonneg_left
                (integral_mono (hint₁.sub hint₂) (integrable_const m) hm_ge) M.γ_nonneg
          _ = M.γ * m := by simp [integral_const, probReal_univ]
      have hm_le_zero : m ≤ 0 := by nlinarith [M.one_sub_γ_pos]
      have hds : d s ≤ 0 := (hm_ge s).trans hm_le_zero
      linarith
    · obtain ⟨d, hd, hgr⟩ := exists_detPolicy_mem_greedySet_of_finite M (V₁ : S → ℝ)
      have hπ_st := isPolicyStable_of_finite_const_one M (detPolicy d hd)
      have hP_mk : IsMarkovKernel (policyNextKernel M (detPolicy d hd)) :=
        isMarkovKernel_policyNextKernel M (detPolicy d hd)
      have hfix : ∀ s, bellmanOpReal M (detPolicy d hd) V₁ s = V₁ s := fun s ↦ by
        have hg := (mem_greedySet_iff.mp hgr).2 s
        rw [bellmanOpEReal_eq_coe_real M (detPolicy d hd) (hπ_st.integrable_cost s)
          (integrable_of_finite _ _), bellmanOptOpEReal_eq_coe_inf'_of_finite,
          EReal.coe_eq_coe_iff] at hg
        rw [hg, ← bellmanOptOpReal_eq_inf'_of_finite, hV₁_bell s]
      have hVeq := eq_policyValueFun_of_bellmanOpReal M (fun _ ↦ le_rfl) hπ_st
        (measurable_of_countable _) hfix
      refine ⟨detPolicy d hd, inferInstance, fun s ↦ ?_⟩
      rw [valueFn_eq_coe_policyValueFun M (fun _ ↦ le_rfl) hπ_st s, ← hVeq, hVstar_coe]
    · intro s
      rw [hVstar_coe, bellmanOptOpEReal_eq_coe_inf'_of_finite,
        ← bellmanOptOpReal_eq_inf'_of_finite, hV₁_bell s]

end FiniteMDP

/-! ### 2. Section 4.1 Inventory Management Model -/

section InventoryModel

/-- Finite state space `{-Smax, ..., Smax} ⊆ ℤ` for the inventory management MDP
(`main.tex:710`). -/
abbrev InventoryState (Smax : ℕ) : Type :=
  Set.Icc (-(Smax : ℤ)) (Smax : ℤ)

/-- `InventoryState Smax` is always nonempty (containing `0`). -/
theorem inventoryState_nonempty (Smax : ℕ) : Nonempty (InventoryState Smax) :=
  ⟨⟨0, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩

/-- Parameters `(γ, n, q, c_h, c_s, p)` for the inventory management MDP with inventory cap
`Smax` (`main.tex:710-718`). -/
@[ext]
structure InventoryParams (Smax : ℕ) where
  /-- Discount factor `γ ∈ (0, 1)`. -/
  γ : ℝ
  /-- Positivity of `γ`. -/
  hγ0 : 0 < γ
  /-- Strict upper bound `γ < 1`. -/
  hγ1 : γ < 1
  /-- Binomial demand trial count `n`. -/
  n : ℕ
  /-- Binomial demand success probability `q ∈ [0, 1]`. -/
  q : ℝ≥0
  /-- Upper bound `q ≤ 1`. -/
  hq : q ≤ 1
  /-- Per-unit holding cost `c_h`. -/
  ch : ℝ
  /-- Per-unit shortage cost `c_s`. -/
  cs : ℝ
  /-- Per-unit procurement cost `p`. -/
  p : ℝ

/-- Clipping map `[x]_{-Smax}^{Smax}` sending `x : ℤ` into `InventoryState Smax`
(`main.tex:712-713`). -/
def clipInt (Smax : ℕ) (x : ℤ) : InventoryState Smax :=
  ⟨max (-(Smax : ℤ)) (min (Smax : ℤ) x),
    ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩⟩

/-- Underlying integer value of `clipInt Smax x`. -/
@[simp]
theorem clipInt_val (Smax : ℕ) (x : ℤ) :
    (clipInt Smax x : ℤ) = max (-(Smax : ℤ)) (min (Smax : ℤ) x) :=
  (rfl)

/-- Transition kernel of the inventory management MDP driven by i.i.d. `Binomial(n, q)` demand
(`main.tex:712-714`). -/
def inventoryKernel {Smax : ℕ} (P : InventoryParams Smax) :
    Kernel (InventoryState Smax × Fin (Smax + 1)) (InventoryState Smax) :=
  ⟨fun sa ↦ (ProbabilityTheory.binomial P.n ⟨(P.q : ℝ), P.q.2, P.hq⟩).map
      (fun d : ℕ ↦ clipInt Smax (sa.1.1 + (sa.2 : ℤ) - (d : ℤ))),
    measurable_of_countable _⟩

/-- `inventoryKernel P` is a Markov kernel. -/
theorem isMarkovKernel_inventoryKernel {Smax : ℕ} (P : InventoryParams Smax) :
    IsMarkovKernel (inventoryKernel P) := by
  refine ⟨fun sa ↦ ⟨?_⟩⟩
  change ((ProbabilityTheory.binomial P.n ⟨(P.q : ℝ), P.q.2, P.hq⟩).map
    (fun d : ℕ ↦ clipInt Smax (sa.1.1 + (sa.2 : ℤ) - (d : ℤ)))) Set.univ = 1
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- Per-step cost `c(s, a) = p * a + c_h * s * 1_{s ≥ 0} - c_s * s * 1_{s < 0}` of the inventory
management MDP (`main.tex:716`). -/
def inventoryCost {Smax : ℕ} (P : InventoryParams Smax)
    (sa : InventoryState Smax × Fin (Smax + 1)) : ℝ :=
  P.p * (sa.2 : ℝ) + (if 0 ≤ sa.1.1 then P.ch * (sa.1.1 : ℝ) else -P.cs * (sa.1.1 : ℝ))

/-- Definitional expansion of `inventoryCost`. -/
theorem inventoryCost_def {Smax : ℕ} (P : InventoryParams Smax)
    (sa : InventoryState Smax × Fin (Smax + 1)) :
    inventoryCost P sa =
      P.p * (sa.2 : ℝ) + (if 0 ≤ sa.1.1 then P.ch * (sa.1.1 : ℝ) else -P.cs * (sa.1.1 : ℝ)) :=
  by rfl

/-- The inventory management MDP constructed from `InventoryParams Smax` (`main.tex:710-718`). -/
def inventoryMDP {Smax : ℕ} (P : InventoryParams Smax) :
    MDP (InventoryState Smax) (Fin (Smax + 1)) :=
  let _ : Nonempty (InventoryState Smax) := inventoryState_nonempty Smax
  { kernel := inventoryKernel P
    isMarkovKernel_kernel := isMarkovKernel_inventoryKernel P
    cost := inventoryCost P
    measurable_cost := measurable_of_countable _
    cMin := (Finset.univ : Finset (InventoryState Smax × Fin (Smax + 1))).inf'
      Finset.univ_nonempty (inventoryCost P)
    cMin_le := fun sa ↦ Finset.inf'_le (inventoryCost P) (Finset.mem_univ sa)
    γ := P.γ
    γ_pos := P.hγ0
    γ_lt_one := P.hγ1 }

/-- Transition kernel of `inventoryMDP P`. -/
@[simp]
theorem inventoryMDP_kernel {Smax : ℕ} (P : InventoryParams Smax) :
    (inventoryMDP P).kernel = inventoryKernel P :=
  by rfl

/-- Per-step cost of `inventoryMDP P`. -/
@[simp]
theorem inventoryMDP_cost {Smax : ℕ} (P : InventoryParams Smax) :
    (inventoryMDP P).cost = inventoryCost P :=
  by rfl

/-- Discount factor of `inventoryMDP P`. -/
@[simp]
theorem inventoryMDP_γ {Smax : ℕ} (P : InventoryParams Smax) :
    (inventoryMDP P).γ = P.γ :=
  by rfl

/-- True inventory model parameters `(500, 0.75, 10, 0.4, 4.0, 2, 5)` from Section 4.1
(`main.tex:723`). -/
def invOrigParams : InventoryParams 500 where
  γ := 3 / 4
  hγ0 := by norm_num
  hγ1 := by norm_num
  n := 10
  q := (2 / 5 : ℝ≥0)
  hq := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  ch := 4
  cs := 2
  p := 5

/-- Approximate inventory model parameters `(500, 0.75, 10, 0.5, 3.8, 2, 5)` from Section 4.1
(`main.tex:724`). -/
def invHatParams : InventoryParams 500 where
  γ := 3 / 4
  hγ0 := by norm_num
  hγ1 := by norm_num
  n := 10
  q := (1 / 2 : ℝ≥0)
  hq := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  ch := 19 / 5
  cs := 2
  p := 5

/-- Cost-shaped weight function `w(s) = 1 + ℓ * (c_h * s * 1_{s ≥ 0} - c_s * s * 1_{s < 0})`
(`main.tex:727`, `798-800`). -/
def invWeight (ℓ ch cs : ℝ) {Smax : ℕ} (s : InventoryState Smax) : ℝ :=
  1 + ℓ * (if 0 ≤ s.1 then ch * (s.1 : ℝ) else -cs * (s.1 : ℝ))

/-- Definitional expansion of `invWeight`. -/
theorem invWeight_def (ℓ ch cs : ℝ) {Smax : ℕ} (s : InventoryState Smax) :
    invWeight ℓ ch cs s = 1 + ℓ * (if 0 ≤ s.1 then ch * (s.1 : ℝ) else -cs * (s.1 : ℝ)) :=
  (rfl)

/-- Whenever `0 ≤ ℓ`, `0 ≤ ch`, and `0 ≤ cs`, the weight `invWeight ℓ ch cs` satisfies `1 ≤ w s`
everywhere. -/
theorem one_le_invWeight {ℓ ch cs : ℝ} (hℓ : 0 ≤ ℓ) (hch : 0 ≤ ch) (hcs : 0 ≤ cs)
    {Smax : ℕ} (s : InventoryState Smax) :
    1 ≤ invWeight ℓ ch cs s := by
  rw [invWeight_def]
  have hterm : 0 ≤ if 0 ≤ s.1 then ch * (s.1 : ℝ) else -cs * (s.1 : ℝ) := by
    split_ifs with hs
    · have hs' : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hs
      exact mul_nonneg hch hs'
    · have hs' : (s.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hs
      nlinarith
  linarith [mul_nonneg hℓ hterm]

/-- The Section 4.1 inventory models `(invOrigParams, invHatParams)` satisfy `AssmDPSolvable`
with the weight `w(s) = 1 + 1.5e-2 * (3.8 * s * 1_{s ≥ 0} - 2 * s * 1_{s < 0})`
(`main.tex:727`). -/
theorem inv_assmDPSolvable :
    AssmDPSolvable (inventoryMDP invOrigParams) (inventoryMDP invHatParams)
      (invWeight (3 / 200) (19 / 5) 2) := by
  have hγ : (inventoryMDP invHatParams).γ = (inventoryMDP invOrigParams).γ := by
    rw [inventoryMDP_γ, inventoryMDP_γ]
    rfl
  exact ⟨hγ, isDPSolvable_of_finite (inventoryMDP invOrigParams)
      (one_le_invWeight (by norm_num) (by norm_num) (by norm_num)),
    isDPSolvable_of_finite (inventoryMDP invHatParams)
      (one_le_invWeight (by norm_num) (by norm_num) (by norm_num))⟩

/-- Section 4.1 weighted-norm sandwich (`eq:IM-bound-w`, `main.tex:730-741`): under
`AssmDPSolvable`, `AssmStability`, and `AssmN1`,
`V^{\hat π^\star}(s) - (1 / (1 - γ κ)) (D^{\hat π^\star} \hat V^\star + D^\star \hat V^\star) w(s)
≤ V^\star(s) ≤ V^{\hat π^\star}(s)`. -/
theorem eq_IM_bound_w {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN1 : AssmN1 M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) (s : S) :
    policyValueFun M hw hπhat_stM s -
        ((1 / (1 - M.γ * κ)) *
          (bellmanMismatchPolicy M Mhat hw hπhat_stM hπhat_stH hDP.hatOptVal
              (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
            (bellmanOptMismatchEReal M Mhat w hDP.hatOptVal).toReal)) * w s ≤
      hDP.origOptVal s ∧
      hDP.origOptVal s ≤ policyValueFun M hw hπhat_stM s := by
  have hb := thm_bound_part2 hw hDP hStab hN1 hπhat_gr hπhat_stM hπhat_stH
  rw [AssmDPSolvable.origOptVal_def] at hb ⊢
  exact policyValueFun_sub_le_optValueFun_le hw hDP.origDP hπhat_stM hb s

end InventoryModel

/-! ### 3. Section 4.2 Initial-State Dependent Weight Family -/

section WeightFamily

/-- Weight-independence of `optValueFun`: any two `IsDPSolvable` proofs on different weights
yield the same optimal value at every state `s`. -/
theorem optValueFun_apply_eq_of_isDPSolvable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : MDP S A} {w₁ w₂ : S → ℝ} (hDP₁ : IsDPSolvable M w₁) (hDP₂ : IsDPSolvable M w₂)
    (s : S) :
    optValueFun hDP₁ s = optValueFun hDP₂ s := by
  obtain ⟨π₁, _, hπ₁⟩ := exists_policy_valueFn_eq_optValueFun hDP₁
  obtain ⟨π₂, _, hπ₂⟩ := exists_policy_valueFn_eq_optValueFun hDP₂
  have h12 : (optValueFun hDP₁ s : EReal) ≤ (optValueFun hDP₂ s : EReal) :=
    (optValueFun_le_valueFn hDP₁ π₂ s).trans_eq (hπ₂ s)
  have h21 : (optValueFun hDP₂ s : EReal) ≤ (optValueFun hDP₁ s : EReal) :=
    (optValueFun_le_valueFn hDP₂ π₁ s).trans_eq (hπ₁ s)
  exact (EReal.coe_le_coe_iff.mp h12).antisymm (EReal.coe_le_coe_iff.mp h21)

/-- Weight-independence of `policyValueFun`: any two `IsPolicyStable` proofs on different weights
and drift parameters yield the same policy value at every state `s`. -/
theorem policyValueFun_apply_eq_of_isPolicyStable {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {M : MDP S A} {w₁ w₂ : S → ℝ} (hw₁ : ∀ s, 1 ≤ w₁ s)
    (hw₂ : ∀ s, 1 ≤ w₂ s) {κ₁ κ₂ : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ₁ : IsPolicyStable M κ₁ w₁ π) (hπ₂ : IsPolicyStable M κ₂ w₂ π) (s : S) :
    policyValueFun M hw₁ hπ₁ s = policyValueFun M hw₂ hπ₂ s := by
  have h1 : (policyValueFun M hw₁ hπ₁ s : EReal) = valueFn M π s :=
    (valueFn_eq_coe_policyValueFun M hw₁ hπ₁ s).symm
  have h2 : valueFn M π s = (policyValueFun M hw₂ hπ₂ s : EReal) :=
    valueFn_eq_coe_policyValueFun M hw₂ hπ₂ s
  exact EReal.coe_eq_coe_iff.mp (h1.trans h2)

/-- Section 4.2 initial-state dependent weight-family bound (`eq:Vw-bound`, `main.tex:783-790`):
for any nonempty family `W` of weights `w ≥ 1` on which `M` and `Mhat` are DP-solvable and
`πhatstar` is `(κ w, w)`-stable in `M`,
`V^{\hat π^\star}(s) - inf_{w ∈ W} { ‖V^{\hat π^\star} - V^\star‖_w w(s) } ≤ V^\star(s) ≤
V^{\hat π^\star}(s)`. -/
theorem eq_Vw_bound {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M Mhat : MDP S A} {W : Set (S → ℝ)} (hW : W.Nonempty)
    {w₀ : S → ℝ} (hw₀ : ∀ s, 1 ≤ w₀ s) {κ₀ : ℝ} (hDP₀ : AssmDPSolvable M Mhat w₀)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat₀ : IsPolicyStable M κ₀ w₀ πhatstar)
    (hw_ge : ∀ {w}, w ∈ W → ∀ s, 1 ≤ w s)
    (κ_w : (S → ℝ) → ℝ)
    (hDP_w : ∀ {w}, w ∈ W → AssmDPSolvable M Mhat w)
    (hπhat_w : ∀ {w}, w ∈ W → IsPolicyStable M (κ_w w) w πhatstar)
    (s : S) :
    policyValueFun M hw₀ hπhat₀ s -
        (⨅ w : W, ‖policyValueFun M (hw_ge w.2) (hπhat_w w.2) -
          (hDP_w w.2).origOptVal‖ * w.1 s) ≤
      hDP₀.origOptVal s ∧
      hDP₀.origOptVal s ≤ policyValueFun M hw₀ hπhat₀ s := by
  refine ⟨?_, ?_⟩
  · have : Nonempty W := hW.to_subtype
    have hbdd : BddBelow (Set.range fun w : W ↦
        ‖policyValueFun M (hw_ge w.2) (hπhat_w w.2) - (hDP_w w.2).origOptVal‖ * w.1 s) := by
      refine ⟨0, Set.forall_mem_range.mpr fun w ↦ ?_⟩
      have : IsPosWeight w.1 := isPosWeight_of_one_le (hw_ge w.2)
      exact mul_nonneg (norm_nonneg _) (zero_le_one.trans (hw_ge w.2 s))
    have h_le : policyValueFun M hw₀ hπhat₀ s - hDP₀.origOptVal s ≤
        ⨅ w : W, ‖policyValueFun M (hw_ge w.2) (hπhat_w w.2) -
          (hDP_w w.2).origOptVal‖ * w.1 s := by
      refine le_ciInf fun w ↦ ?_
      have h_pol : policyValueFun M hw₀ hπhat₀ s =
          policyValueFun M (hw_ge w.2) (hπhat_w w.2) s :=
        policyValueFun_apply_eq_of_isPolicyStable hw₀ (hw_ge w.2) hπhat₀ (hπhat_w w.2) s
      have h_opt : hDP₀.origOptVal s = (hDP_w w.2).origOptVal s := by
        rw [AssmDPSolvable.origOptVal_def, AssmDPSolvable.origOptVal_def]
        exact optValueFun_apply_eq_of_isDPSolvable hDP₀.origDP (hDP_w w.2).origDP s
      rw [h_pol, h_opt, AssmDPSolvable.origOptVal_def]
      exact policyValueFun_sub_optValueFun_le_norm_mul (hw_ge w.2) (hDP_w w.2).origDP
        (hπhat_w w.2) s
    linarith
  · rw [AssmDPSolvable.origOptVal_def]
    exact optValueFun_le_policyValueFun hw₀ hDP₀.origDP hπhat₀ s

/-- Section 4.2 finite family of inventory weight functions (`eq:W`, `main.tex:798`):
`W = { 1 + ℓ * c̄(s) : ℓ ∈ {0, 0.5e-2, 1e-2, 1.5e-2, 2e-2, 2.5e-2} }` with
`c̄(s) = 3.8 * s * 1_{s ≥ 0} - 2 * s * 1_{s < 0}`. -/
def invWeightFamily {Smax : ℕ} : Set (InventoryState Smax → ℝ) :=
  (fun ℓ ↦ invWeight ℓ (19 / 5) 2) '' {0, 1 / 200, 1 / 100, 3 / 200, 1 / 50, 1 / 40}

/-- `invWeightFamily` is nonempty. -/
theorem invWeightFamily_nonempty {Smax : ℕ} : (invWeightFamily (Smax := Smax)).Nonempty :=
  ⟨invWeight 0 (19 / 5) 2, 0, Or.inl rfl, rfl⟩

/-- Every weight `w ∈ invWeightFamily` satisfies `1 ≤ w s` for all states `s`. -/
theorem one_le_of_mem_invWeightFamily {Smax : ℕ} {w : InventoryState Smax → ℝ}
    (hw : w ∈ invWeightFamily) (s : InventoryState Smax) :
    1 ≤ w s := by
  rcases hw with ⟨ℓ, hℓ, rfl⟩
  have hℓ_nn : 0 ≤ ℓ := by
    rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact one_le_invWeight hℓ_nn (by norm_num) (by norm_num) s

/-- The `ℓ = 0` member of `invWeightFamily` is the constant unit weight `s ↦ 1`
(`main.tex:801`). -/
theorem const_one_mem_invWeightFamily {Smax : ℕ} :
    (fun _ : InventoryState Smax ↦ (1 : ℝ)) ∈ invWeightFamily := by
  refine ⟨0, Or.inl rfl, funext fun s ↦ ?_⟩
  simp [invWeight_def]

/-- The Section 4.1 weight `invWeight (3 / 200) (19 / 5) 2` belongs to `invWeightFamily`. -/
theorem invWeight_mem_invWeightFamily {Smax : ℕ} :
    invWeight (3 / 200) (19 / 5) 2 ∈ invWeightFamily (Smax := Smax) :=
  ⟨3 / 200, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩

/-- Every `w ∈ invWeightFamily` satisfies `AssmDPSolvable` for `(invOrigParams, invHatParams)`. -/
theorem invWeightFamily_assmDPSolvable {w : InventoryState 500 → ℝ}
    (hw : w ∈ invWeightFamily) :
    AssmDPSolvable (inventoryMDP invOrigParams) (inventoryMDP invHatParams) w := by
  have hγ : (inventoryMDP invHatParams).γ = (inventoryMDP invOrigParams).γ := by
    rw [inventoryMDP_γ, inventoryMDP_γ]
    rfl
  exact ⟨hγ,
    isDPSolvable_of_finite (inventoryMDP invOrigParams) (one_le_of_mem_invWeightFamily hw),
    isDPSolvable_of_finite (inventoryMDP invHatParams) (one_le_of_mem_invWeightFamily hw)⟩

end WeightFamily

/-! ### 4. Section 4.3 Generalized Cost-Transformation Inventory Bound -/

section GeneralizedInventoryBound

/-- Section 4.3 generalized weighted-norm sandwich (`eq:alpha_beta_IM-bound-w`,
`main.tex:823-834`): under `AssmDPSolvable`, `AssmStability`, and `AssmN1Alt`,
`V^{\hat π^\star}(s) - (1 / (α₁ (1 - γ κ))) (D_{\boldsymbol{α}}^{\hat π^\star} \hat V^\star +
D_{\boldsymbol{α}}^\star \hat V^\star) w(s) ≤ V^\star(s) ≤ V^{\hat π^\star}(s)`. -/
theorem eq_alpha_beta_IM_bound_w {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hN1 : AssmN1Alt M Mhat α₁ α₂ κ hα₁ w hDP) {πhatstar : Kernel S A}
    [IsMarkovKernel πhatstar] (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) (s : S) :
    policyValueFun M hw hπhat_stM s -
        ((1 / (α₁ * (1 - M.γ * κ))) *
          (bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπhat_stM hπhat_stH hDP.hatOptVal
              (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
            (bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal)) * w s ≤
      hDP.origOptVal s ∧
      hDP.origOptVal s ≤ policyValueFun M hw hπhat_stM s := by
  have hb := thm_alpha_beta_part2 hw α₁ α₂ hα₁ hDP hStab hN1 hπhat_gr hπhat_stM hπhat_stH
  rw [AssmDPSolvable.origOptVal_def] at hb ⊢
  exact policyValueFun_sub_le_optValueFun_le hw hDP.origDP hπhat_stM hb s

/-- At `(α₁, α₂) = (1, 0)`, the affine single-policy Bellman mismatch functional reduces to
`bellmanMismatchPolicy` (`main.tex:699`, `835-836`). -/
theorem bellmanMismatchPolicyAlpha_one_zero {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w π) (v : WeightedSupFun S w) (hv : Measurable v) :
    bellmanMismatchPolicyAlpha M Mhat 1 0 one_pos hw hπ hπhat v hv =
      bellmanMismatchPolicy M Mhat hw hπ hπhat v hv := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  rw [bellmanMismatchPolicyAlpha_def, bellmanMismatchPolicy_def, bellmanMismatchPolicy_def]
  congr 1
  ext s
  simp only [WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpReal_def]
  rw [policyCost_affineMDP M 1 0 one_pos π (hπ.integrable_cost s), policyNextKernel_affineMDP,
    affineMDP_γ, one_mul, add_zero]

/-- At `(α₁, α₂) = (1, 0)`, the affine Bellman optimality mismatch functional reduces to
`bellmanOptMismatchEReal` (`main.tex:699`, `835-836`). -/
theorem bellmanOptMismatchERealAlpha_one_zero {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] (M Mhat : MDP S A) (w v : S → ℝ) :
    bellmanOptMismatchERealAlpha M Mhat 1 0 one_pos w v = bellmanOptMismatchEReal M Mhat w v := by
  rw [bellmanOptMismatchERealAlpha_def, affineMDP_one_zero]

end GeneralizedInventoryBound

/-! ### 5. Policy Stability vs. Model Stability (`rem:pi-better`) and Joint Non-Vacuity Witness -/

section SeparationAndNonVacuity

private lemma bool_integral_eq_sum (f : Bool → ℝ) (μ : Measure Bool) [IsFiniteMeasure μ] :
    ∫ s : Bool, f s ∂μ = (μ {false}).toReal * f false + (μ {true}).toReal * f true := by
  have hsplit : μ = μ {false} • Measure.dirac false + μ {true} • Measure.dirac true := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b <;>
      simp [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h1 : Integrable f (μ {false} • Measure.dirac false) := by
    have : IsFiniteMeasure (μ {false} • Measure.dirac false) := ⟨by simp⟩
    exact integrable_of_finite f _
  have h2 : Integrable f (μ {true} • Measure.dirac true) := by
    have : IsFiniteMeasure (μ {true} • Measure.dirac true) := ⟨by simp⟩
    exact integrable_of_finite f _
  nth_rw 1 [hsplit]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ false (measurable_of_countable _).stronglyMeasurable,
    integral_dirac' _ true (measurable_of_countable _).stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]

private lemma bool_iSup_eq_max {α : Type*} [CompleteLinearOrder α] (f : Bool → α) :
    (⨆ b : Bool, f b) = max (f false) (f true) := by
  refine le_antisymm (iSup_le fun b ↦ by cases b <;> simp) ?_
  exact max_le (le_iSup f false) (le_iSup f true)

private lemma bool_iSup2_eq_max {α : Type*} [CompleteLinearOrder α] (f : Bool → Bool → α) :
    (⨆ (s : Bool) (a : Bool), f s a) =
      max (max (f false false) (f false true)) (max (f true false) (f true true)) := by
  simp_rw [bool_iSup_eq_max]

/-- Weight `w(false) = 1`, `w(true) = 10` for the strict separation example (`rem:pi-better`,
`sec:pi_better`). -/
def gapWeight (b : Bool) : ℝ :=
  if b then 10 else 1

/-- Definitional expansion of `gapWeight`. -/
theorem gapWeight_def (b : Bool) : gapWeight b = if b then 10 else 1 :=
  (rfl)

/-- `1 ≤ gapWeight b` for all `b : Bool`. -/
theorem one_le_gapWeight (b : Bool) : 1 ≤ gapWeight b := by
  cases b <;> simp [gapWeight_def]

/-- Two-state, two-action MDP witnessing strict separation `minPolicyKappa < minModelKappa`:
action `false` moves deterministically to `false` with cost `0`, while action `true` moves
deterministically to `true` with cost `1`, and `γ = 1 / 2`. -/
def gapMDP : MDP Bool Bool where
  kernel := Kernel.deterministic Prod.snd measurable_snd
  isMarkovKernel_kernel := inferInstance
  cost sa := if sa.2 then 1 else 0
  measurable_cost := measurable_of_countable _
  cMin := 0
  cMin_le sa := by cases sa.2 <;> norm_num
  γ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num

/-- Transition kernel of `gapMDP`. -/
@[simp]
theorem gapMDP_kernel : gapMDP.kernel = Kernel.deterministic Prod.snd measurable_snd :=
  (rfl)

/-- Per-step cost of `gapMDP`. -/
@[simp]
theorem gapMDP_cost (sa : Bool × Bool) : gapMDP.cost sa = if sa.2 then 1 else 0 :=
  (rfl)

/-- Discount factor of `gapMDP`. -/
theorem gapMDP_γ : gapMDP.γ = 1 / 2 :=
  (rfl)

/-- Cost lower bound of `gapMDP`. -/
@[simp]
theorem gapMDP_cMin : gapMDP.cMin = 0 :=
  (rfl)

/-- The open-loop policy selecting action `false` in every state of `gapMDP`. -/
def gapPolicy : Kernel Bool Bool :=
  openLoopPolicy false

/-- Definitional expansion of `gapPolicy`. -/
theorem gapPolicy_def : gapPolicy = openLoopPolicy false :=
  (rfl)

/-- `gapPolicy` is a Markov kernel. -/
scoped instance instIsMarkovKernelGapPolicy : IsMarkovKernel gapPolicy := by
  rw [gapPolicy_def]
  infer_instance

/-- `gapMDP` is DP-solvable with respect to `gapWeight`. -/
theorem gapMDP_isDPSolvable : IsDPSolvable gapMDP gapWeight :=
  isDPSolvable_of_finite gapMDP one_le_gapWeight

/-- `gapPolicy` is `(1, gapWeight)`-stable for `gapMDP`. -/
theorem isPolicyStable_gapPolicy : IsPolicyStable gapMDP 1 gapWeight gapPolicy := by
  have h1 := isPolicyStable_of_finite_const_one gapMDP gapPolicy
  obtain ⟨C, hC, hcost⟩ := h1.cost_bdd
  have hcost_w : ∀ s, |policyCost gapMDP gapPolicy s| ≤ C * gapWeight s := fun s ↦ by
    have hs := (hcost s).trans (mul_le_mul_of_nonneg_left (one_le_gapWeight s) hC)
    simpa only [mul_one] using hs
  have hP_mk : IsMarkovKernel (policyNextKernel gapMDP gapPolicy) :=
    isMarkovKernel_policyNextKernel gapMDP gapPolicy
  refine ⟨one_pos, by rw [gapMDP_γ]; norm_num, h1.integrable_cost, ⟨C, hC, hcost_w⟩,
    fun s ↦ integrable_of_finite _ _, fun s ↦ ?_⟩
  rw [gapPolicy_def, policyNextKernel_openLoopPolicy, gapMDP_kernel,
    Kernel.deterministic_apply measurable_snd,
    integral_dirac' _ false (measurable_of_countable _).stronglyMeasurable]
  cases s <;> norm_num [gapWeight_def]

/-- `gapPolicy` is optimal for `gapMDP`. -/
theorem isOptimalPolicy_gapPolicy : IsOptimalPolicy gapMDP gapPolicy := by
  have hst := isPolicyStable_gapPolicy
  have hV_eq : ∀ s : Bool, policyValueFun gapMDP one_le_gapWeight hst s = 0 := by
    have hzero : (0 : WeightedSupFun Bool gapWeight) =
        policyValueFun gapMDP one_le_gapWeight hst := by
      refine eq_policyValueFun_of_bellmanOpReal gapMDP one_le_gapWeight hst
        (measurable_of_countable _) fun s ↦ ?_
      rw [bellmanOpReal_def, gapPolicy_def, policyCost_openLoopPolicy,
        policyNextKernel_openLoopPolicy, gapMDP_cost, gapMDP_kernel,
        Kernel.deterministic_apply measurable_snd,
        integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
      simp
    intro s
    rw [← hzero, WeightedSupFun.coe_zero]
  rw [isOptimalPolicy_iff]
  intro π' _ s
  have hpi : valueFn gapMDP gapPolicy s = (0 : EReal) := by
    rw [valueFn_eq_coe_policyValueFun gapMDP one_le_gapWeight hst s, hV_eq s, EReal.coe_zero]
  have h0 : (gapMDP.cMinDiv : EReal) = 0 := by
    rw [MDP.cMinDiv_def, gapMDP_cMin, zero_div, EReal.coe_zero]
  rw [hpi, ← h0]
  exact cMinDiv_le_valueFn gapMDP π' s

/-- For `gapPolicy`, the smallest policy drift constant is `minPolicyKappa = 1`. -/
theorem minPolicyKappa_gapPolicy :
    minPolicyKappa gapMDP gapWeight gapPolicy = 1 := by
  rw [minPolicyKappa_def, bool_iSup_eq_max]
  have hnext : ∀ s : Bool, policyNextKernel gapMDP gapPolicy s = Measure.dirac false := fun s ↦ by
    rw [gapPolicy_def, policyNextKernel_openLoopPolicy, gapMDP_kernel,
      Kernel.deterministic_apply measurable_snd]
  have hf :
      (∫⁻ s', ENNReal.ofReal (gapWeight s') ∂(policyNextKernel gapMDP gapPolicy false)) /
          ENNReal.ofReal (gapWeight false) =
        1 := by
    rw [hnext false, lintegral_dirac' false (measurable_of_countable _),
      ← ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le (one_le_gapWeight false))]
    norm_num [gapWeight_def]
  have ht :
      (∫⁻ s', ENNReal.ofReal (gapWeight s') ∂(policyNextKernel gapMDP gapPolicy true)) /
          ENNReal.ofReal (gapWeight true) =
        ENNReal.ofReal (1 / 10) := by
    rw [hnext true, lintegral_dirac' false (measurable_of_countable _),
      ← ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le (one_le_gapWeight true))]
    norm_num [gapWeight_def]
  rw [hf, ht]
  have h10 : ENNReal.ofReal (1 / 10 : ℝ) ≤ (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [max_eq_left h10]

/-- For `gapMDP` and `gapWeight`, the smallest model drift constant is `minModelKappa = 10`. -/
theorem minModelKappa_gapMDP :
    minModelKappa gapMDP gapWeight = 10 := by
  rw [minModelKappa_def, bool_iSup2_eq_max]
  have hk : ∀ s a : Bool,
      (∫⁻ s', ENNReal.ofReal (gapWeight s') ∂(gapMDP.kernel (s, a))) /
          ENNReal.ofReal (gapWeight s) =
        ENNReal.ofReal (gapWeight a / gapWeight s) := fun s a ↦ by
    rw [gapMDP_kernel, Kernel.deterministic_apply measurable_snd,
      lintegral_dirac' a (measurable_of_countable _),
      ← ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le (one_le_gapWeight s))]
  simp_rw [hk]
  have h00 : ENNReal.ofReal (gapWeight false / gapWeight false) = 1 := by
    norm_num [gapWeight_def]
  have h01 : ENNReal.ofReal (gapWeight true / gapWeight false) = 10 := by
    norm_num [gapWeight_def]
  have h10 : ENNReal.ofReal (gapWeight false / gapWeight true) = ENNReal.ofReal (1 / 10) := by
    norm_num [gapWeight_def]
  have h11 : ENNReal.ofReal (gapWeight true / gapWeight true) = 1 := by
    norm_num [gapWeight_def]
  rw [h00, h01, h10, h11]
  have ha : ENNReal.ofReal (1 / 10 : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hb : (1 : ℝ≥0∞) ≤ 10 := by norm_num
  rw [max_eq_right hb, max_eq_right ha, max_eq_left hb]

/-- Strict separation `minPolicyKappa < minModelKappa` (`rem:pi-better`, `eq:kappa-bound`,
`eq:bar-kappa-bound`, `main.tex:293-304`). -/
theorem minPolicyKappa_gapPolicy_lt_minModelKappa :
    minPolicyKappa gapMDP gapWeight gapPolicy < minModelKappa gapMDP gapWeight := by
  rw [minPolicyKappa_gapPolicy, minModelKappa_gapMDP]
  norm_num

/-- For `gapMDP`, `gapWeight`, and `gapPolicy`, no `κ̄` can make `gapMDP` `(κ̄, gapWeight)`
model-stable (`rem:pi-better`, `sec:pi_better`). -/
theorem not_isModelStable_gapMDP (κBar : ℝ) :
    ¬ IsModelStable gapMDP κBar gapWeight := by
  intro hM
  have hlt : κBar < 2 := by
    have h1 := hM.γ_mul_κBar_lt_one
    rw [gapMDP_γ] at h1
    linarith
  have hdrift := hM.drift false true
  rw [gapMDP_kernel, Kernel.deterministic_apply measurable_snd,
    integral_dirac' _ true (measurable_of_countable _).stronglyMeasurable,
    gapWeight_def, gapWeight_def] at hdrift
  norm_num at hdrift
  linarith

/-- Combined `rem:pi-better` witness: `gapPolicy` is optimal and `(1, gapWeight)`-stable with
`γ * κ_w(π^\star) < 1`, while `κ_w(π^\star) < κ̄_w` strictly and `gapMDP` is not `(κ̄, gapWeight)`
model-stable for any `κ̄`. -/
theorem rem_pi_better_witness :
    IsDPSolvable gapMDP gapWeight ∧
      IsOptimalPolicy gapMDP gapPolicy ∧
      IsPolicyStable gapMDP 1 gapWeight gapPolicy ∧
      minPolicyKappa gapMDP gapWeight gapPolicy < minModelKappa gapMDP gapWeight ∧
      gapMDP.γ * (minPolicyKappa gapMDP gapWeight gapPolicy).toReal < 1 ∧
      ∀ κBar : ℝ, ¬ IsModelStable gapMDP κBar gapWeight := by
  refine ⟨gapMDP_isDPSolvable, isOptimalPolicy_gapPolicy, isPolicyStable_gapPolicy,
    minPolicyKappa_gapPolicy_lt_minModelKappa, ?_, not_isModelStable_gapMDP⟩
  rw [minPolicyKappa_gapPolicy, gapMDP_γ]
  norm_num

/-- Non-constant weight `w(false) = 1`, `w(true) = 2` for the joint non-vacuity witness. -/
def nvWeight (b : Bool) : ℝ :=
  if b then 2 else 1

/-- Definitional expansion of `nvWeight`. -/
theorem nvWeight_def (b : Bool) : nvWeight b = if b then 2 else 1 :=
  (rfl)

/-- `1 ≤ nvWeight b` for all `b : Bool`. -/
theorem one_le_nvWeight (b : Bool) : 1 ≤ nvWeight b := by
  cases b <;> simp [nvWeight_def]

private def boolPairMeasure (p : ℝ) : Bool × Bool → Measure Bool
  | (_, false) => Measure.dirac false
  | (_, true) => ENNReal.ofReal (1 - p) • Measure.dirac false +
      ENNReal.ofReal p • Measure.dirac true

private lemma isProbabilityMeasure_boolPairMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (sa : Bool × Bool) :
    IsProbabilityMeasure (boolPairMeasure p sa) := by
  refine ⟨?_⟩
  rcases sa with ⟨s, a⟩
  cases a
  · simp [boolPairMeasure]
  · simp only [boolPairMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

private def boolPairKernel (p : ℝ) : Kernel (Bool × Bool) Bool :=
  ⟨boolPairMeasure p, measurable_of_countable _⟩

private lemma isMarkovKernel_boolPairKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (boolPairKernel p) :=
  ⟨fun sa ↦ isProbabilityMeasure_boolPairMeasure hp0 hp1 sa⟩

private lemma boolPairKernel_true_singleton (p : ℝ) (s b : Bool) :
    ((boolPairKernel p) (s, true)) {b} =
      if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  change (ENNReal.ofReal (1 - p) • Measure.dirac false +
      ENNReal.ofReal p • Measure.dirac true) {b} = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases b <;> simp

private lemma integral_nvWeight_boolPairKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s a : Bool) :
    ∫ s', nvWeight s' ∂((boolPairKernel p) (s, a)) = if a then 1 + p else 1 := by
  have : IsMarkovKernel (boolPairKernel p) := isMarkovKernel_boolPairKernel hp0 hp1
  rw [bool_integral_eq_sum]
  cases a
  · change (Measure.dirac false {false}).toReal * nvWeight false +
        (Measure.dirac false {true}).toReal * nvWeight true = 1
    simp [nvWeight_def]
  · rw [boolPairKernel_true_singleton p s false, boolPairKernel_true_singleton p s true]
    simp only [Bool.false_eq_true, ↓reduceIte, nvWeight_def]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
    ring

/-- Original 2-state, 2-action MDP in the joint non-vacuity witness (`γ = 1/2`, `p = 1/2`). -/
def nvOrigMDP : MDP Bool Bool where
  kernel := boolPairKernel (1 / 2)
  isMarkovKernel_kernel := isMarkovKernel_boolPairKernel (by norm_num) (by norm_num)
  cost sa := if sa.1 then (if sa.2 then 1 else 3) else (if sa.2 then 2 else 0)
  measurable_cost := measurable_of_countable _
  cMin := 0
  cMin_le sa := by cases sa.1 <;> cases sa.2 <;> norm_num
  γ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num

/-- Approximate 2-state, 2-action MDP in the joint non-vacuity witness (`γ = 1/2`, `p̂ = 1/4`). -/
def nvHatMDP : MDP Bool Bool where
  kernel := boolPairKernel (1 / 4)
  isMarkovKernel_kernel := isMarkovKernel_boolPairKernel (by norm_num) (by norm_num)
  cost sa := if sa.1 then (if sa.2 then 2 else 4) else (if sa.2 then 1 else 1)
  measurable_cost := measurable_of_countable _
  cMin := 1
  cMin_le sa := by cases sa.1 <;> cases sa.2 <;> norm_num
  γ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num

private lemma nvOrigMDP_γ : nvOrigMDP.γ = 1 / 2 := (rfl)

private lemma nvHatMDP_γ : nvHatMDP.γ = 1 / 2 := (rfl)

/-- `AssmDPSolvable` for the non-trivial finite witness `(nvOrigMDP, nvHatMDP, nvWeight)`. -/
theorem nv_assmDPSolvable : AssmDPSolvable nvOrigMDP nvHatMDP nvWeight :=
  ⟨rfl, isDPSolvable_of_finite nvOrigMDP one_le_nvWeight,
    isDPSolvable_of_finite nvHatMDP one_le_nvWeight⟩

private lemma nvOrig_drift (s a : Bool) :
    ∫ s', nvWeight s' ∂(nvOrigMDP.kernel (s, a)) ≤ (3 / 2 : ℝ) * nvWeight s := by
  change ∫ s', nvWeight s' ∂((boolPairKernel (1 / 2)) (s, a)) ≤ (3 / 2 : ℝ) * nvWeight s
  rw [integral_nvWeight_boolPairKernel (by norm_num) (by norm_num)]
  cases s <;> cases a <;> norm_num [nvWeight_def]

private lemma nvHat_drift (s a : Bool) :
    ∫ s', nvWeight s' ∂(nvHatMDP.kernel (s, a)) ≤ (3 / 2 : ℝ) * nvWeight s := by
  change ∫ s', nvWeight s' ∂((boolPairKernel (1 / 4)) (s, a)) ≤ (3 / 2 : ℝ) * nvWeight s
  rw [integral_nvWeight_boolPairKernel (by norm_num) (by norm_num)]
  cases s <;> cases a <;> norm_num [nvWeight_def]

/-- Joint non-vacuity witness: the non-trivial 2-state, 2-action pair `(nvOrigMDP, nvHatMDP)` with
non-constant weight `nvWeight`, `κ = 3/2`, `γ = 1/2`, and `(α₁, α₂) = (1/2, 1)` satisfies
`c ≠ ĉ`, `P ≠ P̂`, `w false ≠ w true`, `AssmDPSolvable`, `AssmStability`, `AssmN1`, `AssmN2`,
`AssmOpenloop`, `AssmN1Alt`, and `AssmN2Alt` simultaneously. -/
theorem joint_nonvacuity_witness :
    nvOrigMDP.cost ≠ nvHatMDP.cost ∧
      nvOrigMDP.kernel ≠ nvHatMDP.kernel ∧
      nvWeight false ≠ nvWeight true ∧
      AssmStability nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable ∧
      AssmN1 nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable ∧
      AssmN2 nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable ∧
      AssmOpenloop nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable ∧
      AssmN1Alt nvOrigMDP nvHatMDP (1 / 2) 1 (3 / 2) one_half_pos nvWeight nv_assmDPSolvable ∧
      AssmN2Alt nvOrigMDP nvHatMDP (1 / 2) 1 (3 / 2) nvWeight nv_assmDPSolvable := by
  have hcost_ne : nvOrigMDP.cost ≠ nvHatMDP.cost := by
    intro h
    have h0 : nvOrigMDP.cost (false, false) = nvHatMDP.cost (false, false) := congrFun h _
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have hkern_ne : nvOrigMDP.kernel ≠ nvHatMDP.kernel := by
    intro h
    have h0 : (nvOrigMDP.kernel (false, true)) {true} =
        (nvHatMDP.kernel (false, true)) {true} :=
      congrArg (fun k : Kernel (Bool × Bool) Bool ↦ (k (false, true)) {true}) h
    change ((boolPairKernel (1 / 2)) (false, true)) {true} =
        ((boolPairKernel (1 / 4)) (false, true)) {true} at h0
    rw [boolPairKernel_true_singleton, boolPairKernel_true_singleton] at h0
    have h1 := congrArg ENNReal.toReal h0
    simp only [↓reduceIte] at h1
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h1
    norm_num at h1
  have hw_ne : nvWeight false ≠ nvWeight true := by norm_num [nvWeight_def]
  have hM_all : ∀ (π : Kernel Bool Bool) [IsMarkovKernel π],
      IsPolicyStable nvOrigMDP (3 / 2) nvWeight π := fun π _ ↦
    isPolicyStable_of_finite_of_drift nvOrigMDP one_le_nvWeight (by norm_num)
      (by rw [nvOrigMDP_γ]; norm_num) nvOrig_drift π
  have hH_all : ∀ (π : Kernel Bool Bool) [IsMarkovKernel π],
      IsPolicyStable nvHatMDP (3 / 2) nvWeight π := fun π _ ↦
    isPolicyStable_of_finite_of_drift nvHatMDP one_le_nvWeight (by norm_num)
      (by rw [nvHatMDP_γ]; norm_num) nvHat_drift π
  have h_open : AssmOpenloop nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable := by
    obtain ⟨d1, hd1, hgr1⟩ :=
      exists_detPolicy_mem_greedySet_of_finite nvOrigMDP (nv_assmDPSolvable.hatOptVal : Bool → ℝ)
    obtain ⟨d2, hd2, hgr2⟩ :=
      exists_detPolicy_mem_greedySet_of_finite nvHatMDP (nv_assmDPSolvable.origOptVal : Bool → ℝ)
    exact ⟨by norm_num, by rw [nvOrigMDP_γ]; norm_num, fun a ↦ hM_all (openLoopPolicy a),
      fun a ↦ hH_all (openLoopPolicy a), ⟨detPolicy d1 hd1, hgr1⟩, ⟨detPolicy d2 hd2, hgr2⟩⟩
  have h_stab : AssmStability nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable := by
    obtain ⟨d1, hd1, hgr1⟩ := exists_detPolicy_mem_greedySet_of_finite nvOrigMDP
      (nv_assmDPSolvable.origOptVal : Bool → ℝ)
    obtain ⟨d2, hd2, hgr2⟩ := exists_detPolicy_mem_greedySet_of_finite nvHatMDP
      (nv_assmDPSolvable.hatOptVal : Bool → ℝ)
    exact ⟨⟨detPolicy d1 hd1, hgr1, mem_policyStableSet_iff.mpr ⟨inferInstance, hM_all _⟩⟩,
      ⟨detPolicy d2 hd2, ⟨hgr2, mem_policyStableSet_iff.mpr ⟨inferInstance, hM_all _⟩⟩,
        mem_policyStableSet_iff.mpr ⟨inferInstance, hH_all _⟩⟩⟩
  have h_N1 : AssmN1 nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable :=
    assmOpenloop_implies_assmN1 one_le_nvWeight (measurable_of_countable _)
      nv_assmDPSolvable h_open
  have h_N2 : AssmN2 nvOrigMDP nvHatMDP (3 / 2) nvWeight nv_assmDPSolvable :=
    assmOpenloop_implies_assmN2 one_le_nvWeight (measurable_of_countable _)
      nv_assmDPSolvable h_open
  have h_N1Alt :
      AssmN1Alt nvOrigMDP nvHatMDP (1 / 2) 1 (3 / 2) one_half_pos nvWeight nv_assmDPSolvable := by
    obtain ⟨d, hd, hgr⟩ := exists_detPolicy_mem_greedySet_of_finite
      (affineMDP nvOrigMDP (1 / 2) 1 one_half_pos) (nv_assmDPSolvable.hatOptVal : Bool → ℝ)
    exact (assmN1Alt_iff _ _ _ _ _ _ _ _).mpr
      ⟨detPolicy d hd, hgr, mem_policyStableSet_iff.mpr ⟨inferInstance, hM_all _⟩⟩
  have h_N2Alt :
      AssmN2Alt nvOrigMDP nvHatMDP (1 / 2) 1 (3 / 2) nvWeight nv_assmDPSolvable := by
    obtain ⟨d, hd, hgr⟩ := exists_detPolicy_mem_greedySet_of_finite nvHatMDP
      (fun s ↦ (1 / 2 : ℝ) * nv_assmDPSolvable.origOptVal s + 1 / (1 - nvOrigMDP.γ))
    exact (assmN2Alt_iff _ _ _ _ _ _ _).mpr
      ⟨detPolicy d hd, hgr, mem_policyStableSet_iff.mpr ⟨inferInstance, hH_all _⟩⟩
  exact ⟨hcost_ne, hkern_ne, hw_ne, h_stab, h_N1, h_N2, h_open, h_N1Alt, h_N2Alt⟩

end SeparationAndNonVacuity

end Papers.arxiv_2402_08813

end
