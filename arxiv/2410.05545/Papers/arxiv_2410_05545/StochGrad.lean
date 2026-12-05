module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_05545.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count

/-!
# Stochastic Gradient Independence, Integrability, and Uniform Iterate Sampling

Probabilistic infrastructure on genuine probability spaces `(Ω, ℙ)` (`IsProbabilityMeasure ℙ`)
for Assumptions 2–3 and the uniformly sampled iterate `ŵ_T` in Theorems 1–4 of
`arXiv:2410.05545v1`.

## Main declarations
- `DependsOnlyOn`, `pastIndices`: causal dependence of iterates on strictly earlier mini-batch
  draws `ξ_{t',k'}^j`, yielding `IndepFun` against fresh draws from `iIndepFun`.
- `memLp_gradient_comp_of_hasLipschitzGrad`, `integrable_comp_of_hasLipschitzGrad`: `L²` and `L¹`
  closure under `L`-smooth objectives (`TauCeti.HasLipschitzGrad`) and their gradients.
- `integral_inner_stochGrad_sub_eq_zero`, `integral_norm_sq_weighted_stochGrad_sub_le`:
  Fubini–independence unbiasedness orthogonality and client-weighted variance bound `S σ²`.
- Shared `MemLp 2` and Bochner-integral combination helpers for federated convergence proofs.
- `uniformPairMeasure`, `integral_prod_uniformPairMeasure`: genuine uniform probability measure
  on `Fin T × Fin E` modeling `ŵ_T` in Theorems 2 and 4.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Finset

/-! ### 1. `MemLp 2` and `Integrable` Closure Lemmas -/

section L2Closure

variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}

theorem memLp_two_of_integrable_norm_sq {X : Ω → EuclideanSpace ℝ (Fin D)}
    (hX : AEStronglyMeasurable X ℙ) (hint : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    MemLp X 2 ℙ :=
  (memLp_two_iff_integrable_sq_norm hX).mpr hint

theorem integrable_norm_sq_of_memLp_two {X : Ω → EuclideanSpace ℝ (Fin D)}
    (hX : MemLp X 2 ℙ) : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ :=
  (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX

theorem integrable_inner_of_memLp_two {U V : Ω → EuclideanSpace ℝ (Fin D)}
    (hU : MemLp U 2 ℙ) (hV : MemLp V 2 ℙ) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫) ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪U ω, V ω⟫) ℙ :=
    hU.aestronglyMeasurable.inner hV.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ ‖U ω‖ * ‖V ω‖) ℙ := hU.norm.integrable_mul hV.norm
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (U ω) (V ω)

theorem memLp_two_finsetSum [IsProbabilityMeasure ℙ] {ι : Type*} (s : Finset ι)
    {X : ι → Ω → EuclideanSpace ℝ (Fin D)} (hX : ∀ i ∈ s, MemLp (X i) 2 ℙ) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact memLp_const (0 : EuclideanSpace ℝ (Fin D))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hX a (mem_insert_self a s)).add (ih fun i hi ↦ hX i (mem_insert_of_mem hi))

theorem memLp_gradient_comp_of_hasLipschitzGrad [IsProbabilityMeasure ℙ]
    {L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {W : Ω → EuclideanSpace ℝ (Fin D)} (hW : MemLp W 2 ℙ) :
    MemLp (fun ω ↦ gradient f (W ω)) 2 ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ gradient f (W ω)) ℙ :=
    hf.continuous_grad.comp_aestronglyMeasurable hW.aestronglyMeasurable
  have hbound : ∀ ω, ‖gradient f (W ω)‖ ≤ ‖gradient f 0‖ + L * ‖W ω‖ := fun ω ↦ by
    have h1 := hf.lipschitz (W ω) 0
    simp only [sub_zero] at h1
    have h2 : ‖gradient f (W ω)‖ - ‖gradient f 0‖ ≤ ‖gradient f (W ω) - gradient f 0‖ :=
      norm_sub_norm_le _ _
    linarith
  have hdom : MemLp (fun ω ↦ ‖gradient f 0‖ + L * ‖W ω‖) 2 ℙ :=
    (memLp_const ‖gradient f 0‖).add (hW.norm.const_mul L)
  exact hdom.mono' hmeas (Filter.Eventually.of_forall hbound)

theorem integrable_comp_of_hasLipschitzGrad [IsProbabilityMeasure ℙ]
    {L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {W : Ω → EuclideanSpace ℝ (Fin D)} (hW : MemLp W 2 ℙ) :
    Integrable (fun ω ↦ f (W ω)) ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (W ω)) ℙ :=
    hf.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
  have hdom : Integrable
      (fun ω ↦ |f 0| + ‖gradient f 0‖ * ‖W ω‖ + (L / 2) * ‖W ω‖ ^ 2) ℙ := by
    have h1 : Integrable (fun _ : Ω ↦ |f 0|) ℙ := integrable_const _
    have h2 : Integrable (fun ω ↦ ‖gradient f 0‖ * ‖W ω‖) ℙ :=
      (hW.integrable one_le_two).norm.const_mul _
    have h3 : Integrable (fun ω ↦ (L / 2) * ‖W ω‖ ^ 2) ℙ :=
      (integrable_norm_sq_of_memLp_two hW).const_mul _
    exact (h1.add h2).add h3
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have habs := hf.abs_sub_sub_inner_le 0 (W ω)
  simp only [sub_zero] at habs
  have hcs : |⟪gradient f 0, W ω⟫| ≤ ‖gradient f 0‖ * ‖W ω‖ := abs_real_inner_le_norm _ _
  rw [Real.norm_eq_abs]
  have htri : |f (W ω)| - |f 0| - |⟪gradient f 0, W ω⟫| ≤
      |f (W ω) - f 0 - ⟪gradient f 0, W ω⟫| := by
    have h1 : |f (W ω)| ≤ |f (W ω) - f 0 - ⟪gradient f 0, W ω⟫| +
        |f 0 + ⟪gradient f 0, W ω⟫| := by
      simpa [sub_eq_add_neg, add_assoc] using
        abs_add_le (f (W ω) - f 0 - ⟪gradient f 0, W ω⟫) (f 0 + ⟪gradient f 0, W ω⟫)
    have h2 : |f 0 + ⟪gradient f 0, W ω⟫| ≤ |f 0| + |⟪gradient f 0, W ω⟫| :=
      abs_add_le _ _
    linarith
  linarith

end L2Closure

/-! ### 2. Causal Dependence and Independence from `iIndepFun` -/

section CausalDependence

variable {C : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]

/-- Strictly earlier `(round, localStep, client)` indices before step `(t, k)` with `E` local
steps per round. -/
def pastIndices (C E t k : ℕ) : Finset (ℕ × ℕ × Fin C) :=
  (Finset.range t ×ˢ (Finset.range E ×ˢ Finset.univ)) ∪
    ({t} ×ˢ (Finset.range k ×ˢ Finset.univ))

theorem mem_pastIndices {E t k t' k' : ℕ} {j : Fin C} :
    (t', k', j) ∈ pastIndices C E t k ↔ (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) := by
  simp only [pastIndices, mem_union, mem_product, mem_range, mem_singleton, mem_univ, and_true]

theorem notMem_pastIndices_self (C E t k : ℕ) (i : Fin C) :
    (t, k, i) ∉ pastIndices C E t k := by
  simp [mem_pastIndices]

theorem pastIndices_subset_succ_step (C E t k : ℕ) :
    pastIndices C E t k ⊆ pastIndices C E t (k + 1) := by
  intro idx hidx
  rcases idx with ⟨t', k', j⟩
  rw [mem_pastIndices] at hidx ⊢
  rcases hidx with h | ⟨rfl, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hk⟩

theorem pastIndices_subset_succ_round (C E t k : ℕ) (hk : k ≤ E) :
    pastIndices C E t k ⊆ pastIndices C E (t + 1) 0 := by
  intro idx hidx
  rcases idx with ⟨t', k', j⟩
  rw [mem_pastIndices] at hidx ⊢
  rcases hidx with ⟨ht', hk'⟩ | ⟨rfl, hk'⟩
  · exact Or.inl ⟨Nat.lt_succ_of_lt ht', hk'⟩
  · exact Or.inl ⟨Nat.lt_succ_self t', lt_of_lt_of_le hk' hk⟩

theorem pastIndices_mono_round (C E t₁ t₂ k : ℕ) (ht : t₁ ≤ t₂) :
    pastIndices C E t₁ 0 ⊆ pastIndices C E t₂ k := by
  intro idx hidx
  rcases idx with ⟨t', k', j⟩
  rw [mem_pastIndices] at hidx ⊢
  rcases hidx with ⟨ht', hk'⟩ | ⟨_, hk'⟩
  · exact Or.inl ⟨lt_of_lt_of_le ht' ht, hk'⟩
  · exact absurd hk' (Nat.not_lt_zero _)

/-- `X : Ω → α` depends measurably only on the mini-batch draws `ξ` at indices in `S`. -/
def DependsOnlyOn (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (S : Finset (ℕ × ℕ × Fin C))
    {α : Type*} [MeasurableSpace α] (X : Ω → α) : Prop :=
  ∃ Φ : (S → Ξ) → α, Measurable Φ ∧
    ∀ ω, X ω = Φ (fun idx ↦ ξ idx.1.1 idx.1.2.1 idx.1.2.2 ω)

theorem DependsOnlyOn.measurable [MeasurableSpace Ω] {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hξ : ∀ t k i, Measurable (ξ t k i)) (hX : DependsOnlyOn ξ S X) :
    Measurable X := by
  rcases hX with ⟨Φ, hΦ, hEq⟩
  have hfun : X = fun ω ↦ Φ (fun idx : S ↦ ξ idx.1.1 idx.1.2.1 idx.1.2.2 ω) := funext hEq
  rw [hfun]
  exact hΦ.comp (Measurable.of_eval fun idx ↦ hξ idx.1.1 idx.1.2.1 idx.1.2.2)

theorem DependsOnlyOn.mono {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S T : Finset (ℕ × ℕ × Fin C)} {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hST : S ⊆ T) (hX : DependsOnlyOn ξ S X) : DependsOnlyOn ξ T X := by
  rcases hX with ⟨Φ, hΦ, hEq⟩
  refine ⟨fun f ↦ Φ (fun idx ↦ f ⟨idx.1, hST idx.2⟩),
    hΦ.comp (Measurable.of_eval fun idx ↦ measurable_pi_apply _), hEq⟩

theorem dependsOnlyOn_const (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (S : Finset (ℕ × ℕ × Fin C))
    {α : Type*} [MeasurableSpace α] (c : α) :
    DependsOnlyOn ξ S (fun _ : Ω ↦ c) :=
  ⟨fun _ ↦ c, measurable_const, fun _ ↦ rfl⟩

theorem dependsOnlyOn_coord (ξ : ℕ → ℕ → Fin C → Ω → Ξ) {S : Finset (ℕ × ℕ × Fin C)}
    {t k : ℕ} {i : Fin C} (hmem : (t, k, i) ∈ S) :
    DependsOnlyOn ξ S (ξ t k i) :=
  ⟨fun f ↦ f ⟨(t, k, i), hmem⟩, measurable_pi_apply _, fun _ ↦ rfl⟩

theorem DependsOnlyOn.comp {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {φ : α → β} (hφ : Measurable φ) (hX : DependsOnlyOn ξ S X) :
    DependsOnlyOn ξ S (fun ω ↦ φ (X ω)) := by
  rcases hX with ⟨Φ, hΦ, hEq⟩
  exact ⟨φ ∘ Φ, hφ.comp hΦ, fun ω ↦ by simp [hEq ω]⟩

theorem DependsOnlyOn.prodMk {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hX : DependsOnlyOn ξ S X) (hY : DependsOnlyOn ξ S Y) :
    DependsOnlyOn ξ S (fun ω ↦ (X ω, Y ω)) := by
  rcases hX with ⟨Φ₁, hΦ₁, hEq₁⟩
  rcases hY with ⟨Φ₂, hΦ₂, hEq₂⟩
  exact ⟨fun f ↦ (Φ₁ f, Φ₂ f), hΦ₁.prodMk hΦ₂, fun ω ↦ by simp [hEq₁ ω, hEq₂ ω]⟩

theorem DependsOnlyOn.pi {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {ι : Type*} {α : Type*} [MeasurableSpace α]
    {X : ι → Ω → α} (hX : ∀ i, DependsOnlyOn ξ S (X i)) :
    DependsOnlyOn ξ S (fun ω i ↦ X i ω) := by
  choose Φ hΦ hEq using hX
  exact ⟨fun f i ↦ Φ i f, Measurable.of_eval fun i ↦ hΦ i, fun ω ↦ funext fun i ↦ hEq i ω⟩

theorem DependsOnlyOn.add {D : ℕ} {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {X Y : Ω → EuclideanSpace ℝ (Fin D)}
    (hX : DependsOnlyOn ξ S X) (hY : DependsOnlyOn ξ S Y) :
    DependsOnlyOn ξ S (fun ω ↦ X ω + Y ω) := by
  rcases hX with ⟨Φ₁, hΦ₁, hEq₁⟩
  rcases hY with ⟨Φ₂, hΦ₂, hEq₂⟩
  exact ⟨fun f ↦ Φ₁ f + Φ₂ f, hΦ₁.add hΦ₂, fun ω ↦ by simp [hEq₁ ω, hEq₂ ω]⟩

theorem DependsOnlyOn.sub {D : ℕ} {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {X Y : Ω → EuclideanSpace ℝ (Fin D)}
    (hX : DependsOnlyOn ξ S X) (hY : DependsOnlyOn ξ S Y) :
    DependsOnlyOn ξ S (fun ω ↦ X ω - Y ω) := by
  rcases hX with ⟨Φ₁, hΦ₁, hEq₁⟩
  rcases hY with ⟨Φ₂, hΦ₂, hEq₂⟩
  exact ⟨fun f ↦ Φ₁ f - Φ₂ f, hΦ₁.sub hΦ₂, fun ω ↦ by simp [hEq₁ ω, hEq₂ ω]⟩

theorem DependsOnlyOn.const_smul {D : ℕ} {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    {S : Finset (ℕ × ℕ × Fin C)} {X : Ω → EuclideanSpace ℝ (Fin D)}
    (c : ℝ) (hX : DependsOnlyOn ξ S X) :
    DependsOnlyOn ξ S (fun ω ↦ c • X ω) := by
  rcases hX with ⟨Φ, hΦ, hEq⟩
  exact ⟨fun f ↦ c • Φ f, hΦ.const_smul c, fun ω ↦ by simp [hEq ω]⟩

theorem DependsOnlyOn.finsetSum {D : ℕ} {ι : Type*} (s : Finset ι)
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} {S : Finset (ℕ × ℕ × Fin C)}
    {X : ι → Ω → EuclideanSpace ℝ (Fin D)}
    (hX : ∀ i ∈ s, DependsOnlyOn ξ S (X i)) :
    DependsOnlyOn ξ S (fun ω ↦ ∑ i ∈ s, X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using dependsOnlyOn_const ξ S (0 : EuclideanSpace ℝ (Fin D))
  | insert a s ha ih =>
    have haX := hX a (Finset.mem_insert_self a s)
    have hsX := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hsum := haX.add hsX
    simpa [Finset.sum_insert ha] using hsum

theorem DependsOnlyOn.indepFun_of_notMem [MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    (hξ_meas : ∀ t k i, Measurable (ξ t k i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    {S : Finset (ℕ × ℕ × Fin C)} {t k : ℕ} {i : Fin C} (hnot : (t, k, i) ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α} (hX : DependsOnlyOn ξ S X) :
    IndepFun X (ξ t k i) ℙ := by
  rcases hX with ⟨Φ, hΦ, hEq⟩
  have hdisj : Disjoint S {(t, k, i)} := Finset.disjoint_singleton_right.mpr hnot
  have hfin := hξ_indep.indepFun_finset S {(t, k, i)} hdisj
    (fun idx ↦ hξ_meas idx.1 idx.2.1 idx.2.2)
  have hcomp := hfin.comp hΦ (measurable_pi_apply ⟨(t, k, i), Finset.mem_singleton_self _⟩)
  have hXeq : Φ ∘ (fun ω (idx : S) ↦ ξ idx.1.1 idx.1.2.1 idx.1.2.2 ω) = X :=
    funext fun ω ↦ (hEq ω).symm
  have hYeq :
      (fun f : ({(t, k, i)} : Finset (ℕ × ℕ × Fin C)) → Ξ ↦
          f ⟨(t, k, i), Finset.mem_singleton_self _⟩) ∘
        (fun ω (idx : ({(t, k, i)} : Finset (ℕ × ℕ × Fin C))) ↦
          ξ idx.1.1 idx.1.2.1 idx.1.2.2 ω) = ξ t k i := rfl
  rwa [hXeq, hYeq] at hcomp

end CausalDependence

/-! ### 3. Fubini–Independence Unbiasedness, Variance Bounds, and Integral Helpers -/

section StochGradIntegrals

variable {D C : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Fubini disintegration of `∫ ω, φ (X ω, Y ω) ∂ℙ` for independent measurable `X, Y`. -/
theorem integral_comp_indepFun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y ℙ) {φ : α × β → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) ℙ) :
    ∫ ω, φ (X ω, Y ω) ∂ℙ = ∫ x, (∫ ω, φ (x, Y ω) ∂ℙ) ∂(ℙ.map X) := by
  have hmap : ℙ.map (fun ω ↦ (X ω, Y ω)) = (ℙ.map X).prod (ℙ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hint_prod : Integrable φ ((ℙ.map X).prod (ℙ.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable hXY.aemeasurable).mpr hφ_int
  have h1 : ∫ ω, φ (X ω, Y ω) ∂ℙ = ∫ p, φ p ∂(ℙ.map (fun ω ↦ (X ω, Y ω))) :=
    (integral_map hXY.aemeasurable hφ_meas.aestronglyMeasurable).symm
  rw [h1, hmap, integral_prod φ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact integral_map hY.aemeasurable
    (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- Zero inner product in expectation between any independent `L²` vector `U` and a fresh
conditionally unbiased stochastic gradient error `g(W, Y) - ∇ f(W)`. -/
theorem integral_inner_stochGrad_sub_eq_zero {L : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {g : EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : Measurable (Function.uncurry g))
    {U W : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → Ξ}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hY_meas : Measurable Y)
    (hindep : IndepFun (fun ω ↦ (U ω, W ω)) Y ℙ)
    (hU_L2 : MemLp U 2 ℙ) (hW_L2 : MemLp W 2 ℙ)
    (hg_L2 : Integrable (fun ω ↦ ‖g (W ω) (Y ω)‖ ^ 2) ℙ)
    (h_unbiased : ∀ w, ∫ ω, g w (Y ω) ∂ℙ = gradient f w)
    (h_int_g : ∀ w, Integrable (fun ω ↦ g w (Y ω)) ℙ) :
    ∫ ω, ⟪U ω, g (W ω) (Y ω) - gradient f (W ω)⟫ ∂ℙ = 0 := by
  let φ : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × Ξ → ℝ :=
    fun p ↦ ⟪p.1.1, g p.1.2 p.2 - gradient f p.1.2⟫
  have hgrad_meas : Measurable (gradient f) := hf.continuous_grad.measurable
  have hφ_meas : Measurable φ :=
    continuous_inner.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
          (hgrad_meas.comp (measurable_snd.comp measurable_fst))))
  have hgW_meas : Measurable (fun ω ↦ g (W ω) (Y ω)) := hg_meas.comp (hW_meas.prodMk hY_meas)
  have hgW_L2 : MemLp (fun ω ↦ g (W ω) (Y ω)) 2 ℙ :=
    memLp_two_of_integrable_norm_sq hgW_meas.aestronglyMeasurable hg_L2
  have hgradW_L2 : MemLp (fun ω ↦ gradient f (W ω)) 2 ℙ :=
    memLp_gradient_comp_of_hasLipschitzGrad hf hW_L2
  have hφ_int : Integrable (fun ω ↦ φ ((U ω, W ω), Y ω)) ℙ :=
    integrable_inner_of_memLp_two hU_L2 (hgW_L2.sub hgradW_L2)
  have hdis := integral_comp_indepFun (hU_meas.prodMk hW_meas) hY_meas hindep hφ_meas hφ_int
  change ∫ ω, φ ((U ω, W ω), Y ω) ∂ℙ = 0
  rw [hdis]
  have hzero : ∀ uw : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D),
      ∫ ω, φ (uw, Y ω) ∂ℙ = 0 := fun ⟨u, w⟩ ↦ by
    dsimp only [φ]
    have hint_sub : Integrable (fun ω ↦ g w (Y ω) - gradient f w) ℙ :=
      (h_int_g w).sub (integrable_const _)
    have hpull :
        ∫ ω, ⟪u, g w (Y ω) - gradient f w⟫ ∂ℙ =
          ⟪u, ∫ ω, (g w (Y ω) - gradient f w) ∂ℙ⟫ :=
      (innerSL ℝ u).integral_comp_comm hint_sub
    rw [hpull, integral_sub (h_int_g w) (integrable_const _), h_unbiased w, integral_const,
      probReal_univ, one_smul, sub_self, inner_zero_right]
  simp [hzero]

/-- Conditional variance bound integrated over random iterate `W`:
`∫ ω, ‖g (W ω) (Y ω) - ∇ f (W ω)‖² ∂ℙ ≤ σ²`. -/
theorem integral_norm_sq_stochGrad_sub_le {L σ : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {g : EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : Measurable (Function.uncurry g))
    {W : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → Ξ}
    (hW_meas : Measurable W) (hY_meas : Measurable Y)
    (hindep : IndepFun W Y ℙ) (hW_L2 : MemLp W 2 ℙ)
    (hg_L2 : Integrable (fun ω ↦ ‖g (W ω) (Y ω)‖ ^ 2) ℙ)
    (h_var : ∀ w, ∫ ω, ‖g w (Y ω) - gradient f w‖ ^ 2 ∂ℙ ≤ σ ^ 2) :
    ∫ ω, ‖g (W ω) (Y ω) - gradient f (W ω)‖ ^ 2 ∂ℙ ≤ σ ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin D) × Ξ → ℝ := fun p ↦ ‖g p.1 p.2 - gradient f p.1‖ ^ 2
  have hgrad_meas : Measurable (gradient f) := hf.continuous_grad.measurable
  have hφ_meas : Measurable φ :=
    ((hg_meas.sub (hgrad_meas.comp measurable_fst)).norm).pow_const 2
  have hgW_meas : Measurable (fun ω ↦ g (W ω) (Y ω)) := hg_meas.comp (hW_meas.prodMk hY_meas)
  have hgW_L2 : MemLp (fun ω ↦ g (W ω) (Y ω)) 2 ℙ :=
    memLp_two_of_integrable_norm_sq hgW_meas.aestronglyMeasurable hg_L2
  have hgradW_L2 : MemLp (fun ω ↦ gradient f (W ω)) 2 ℙ :=
    memLp_gradient_comp_of_hasLipschitzGrad hf hW_L2
  have hφ_int : Integrable (fun ω ↦ φ (W ω, Y ω)) ℙ :=
    integrable_norm_sq_of_memLp_two (hgW_L2.sub hgradW_L2)
  have hdis := integral_comp_indepFun hW_meas hY_meas hindep hφ_meas hφ_int
  have hmap : ℙ.map (fun ω ↦ (W ω, Y ω)) = (ℙ.map W).prod (ℙ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable hY_meas.aemeasurable).mp hindep
  have hint_prod : Integrable φ ((ℙ.map W).prod (ℙ.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hW_meas.prodMk hY_meas).aemeasurable).mpr hφ_int
  have hint_outer : Integrable (fun w ↦ ∫ ω, φ (w, Y ω) ∂ℙ) (ℙ.map W) := by
    have h := hint_prod.integral_prod_left
    refine h.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    exact integral_map hY_meas.aemeasurable
      (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have : IsProbabilityMeasure (ℙ.map W) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  change ∫ ω, φ (W ω, Y ω) ∂ℙ ≤ σ ^ 2
  rw [hdis]
  calc
    ∫ w, (∫ ω, φ (w, Y ω) ∂ℙ) ∂(ℙ.map W)
        ≤ ∫ _w, σ ^ 2 ∂(ℙ.map W) :=
          integral_mono hint_outer (integrable_const _) fun w ↦ h_var w
    _ = σ ^ 2 := by simp

/-- Client-weighted stochastic gradient variance bound (used in Lemmas A.3, A.4, B.3, B.4):
`𝔼 ‖∑ i, p_i (g_i(W_i, ξ_{t,k}^i) - ∇ f_i(W_i))‖² ≤ (∑ i, p_i²) σ²`. -/
theorem integral_norm_sq_weighted_stochGrad_sub_le {L σ : ℝ}
    {p : Fin C → ℝ} {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ}
    (hξ_meas : ∀ t k i, Measurable (ξ t k i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    {S : Finset (ℕ × ℕ × Fin C)} {t k : ℕ}
    (hnot : ∀ i : Fin C, (t, k, i) ∉ S)
    {W : Fin C → Ω → EuclideanSpace ℝ (Fin D)}
    (hW_dep : ∀ i, DependsOnlyOn ξ S (W i))
    (hW_L2 : ∀ i, MemLp (W i) 2 ℙ)
    (hg_L2 : ∀ i, Integrable (fun ω ↦ ‖g i (W i ω) (ξ t k i ω)‖ ^ 2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2) :
    ∫ ω, ‖∑ i : Fin C, p i • (g i (W i ω) (ξ t k i ω) - gradient (f i) (W i ω))‖ ^ 2 ∂ℙ ≤
      weightSqSum p * σ ^ 2 := by
  let e : Fin C → Ω → EuclideanSpace ℝ (Fin D) :=
    fun i ω ↦ g i (W i ω) (ξ t k i ω) - gradient (f i) (W i ω)
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ (hW_dep i).measurable hξ_meas
  have he_L2 : ∀ i, MemLp (e i) 2 ℙ := fun i ↦ by
    have hg_m : Measurable (fun ω ↦ g i (W i ω) (ξ t k i ω)) :=
      (hg_meas i).comp ((hW_meas i).prodMk (hξ_meas t k i))
    exact (memLp_two_of_integrable_norm_sq hg_m.aestronglyMeasurable (hg_L2 i)).sub
      (memLp_gradient_comp_of_hasLipschitzGrad (hf i) (hW_L2 i))
  have hexp : ∀ ω, ‖∑ i : Fin C, p i • e i ω‖ ^ 2 =
      ∑ i : Fin C, ∑ j : Fin C, p i * p j * ⟪e i ω, e j ω⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hint_pair : ∀ i j : Fin C,
      Integrable (fun ω ↦ p i * p j * ⟪e i ω, e j ω⟫) ℙ := fun i j ↦
    (integrable_inner_of_memLp_two (he_L2 i) (he_L2 j)).const_mul _
  have hrew :
      ∫ ω, ‖∑ i : Fin C, p i • e i ω‖ ^ 2 ∂ℙ =
        ∑ i : Fin C, ∑ j : Fin C, p i * p j * ∫ ω, ⟪e i ω, e j ω⟫ ∂ℙ := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair i j]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_pair i j]
    refine sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hcross : ∀ i j : Fin C, i ≠ j → ∫ ω, ⟪e i ω, e j ω⟫ ∂ℙ = 0 := fun i j hij ↦ by
    have hgrad_i : Measurable (gradient (f i)) := (hf i).continuous_grad.measurable
    have he_i_dep : DependsOnlyOn ξ (insert (t, k, i) S) (e i) := by
      have hWi : DependsOnlyOn ξ (insert (t, k, i) S) (W i) :=
        (hW_dep i).mono (Finset.subset_insert _ _)
      have hξi : DependsOnlyOn ξ (insert (t, k, i) S) (ξ t k i) :=
        dependsOnlyOn_coord ξ (Finset.mem_insert_self _ _)
      have hgi : DependsOnlyOn ξ (insert (t, k, i) S) (fun ω ↦ g i (W i ω) (ξ t k i ω)) :=
        (hWi.prodMk hξi).comp (hg_meas i)
      have hfi : DependsOnlyOn ξ (insert (t, k, i) S) (fun ω ↦ gradient (f i) (W i ω)) :=
        hWi.comp hgrad_i
      exact hgi.sub hfi
    have hWj_dep : DependsOnlyOn ξ (insert (t, k, i) S) (W j) :=
      (hW_dep j).mono (Finset.subset_insert _ _)
    have hnot_j : (t, k, j) ∉ insert (t, k, i) S := by
      simp [Finset.mem_insert, Ne.symm hij, hnot j]
    have hind : IndepFun (fun ω ↦ (e i ω, W j ω)) (ξ t k j) ℙ :=
      (he_i_dep.prodMk hWj_dep).indepFun_of_notMem hξ_meas hξ_indep hnot_j
    exact integral_inner_stochGrad_sub_eq_zero (hf j) (hg_meas j)
      (he_i_dep.measurable hξ_meas) (hW_meas j) (hξ_meas t k j) hind
      (he_L2 i) (hW_L2 j) (hg_L2 j) (h_unbiased j) (h_int_g j)
  have hdiag : ∀ i : Fin C, ∫ ω, ⟪e i ω, e i ω⟫ ∂ℙ ≤ σ ^ 2 := fun i ↦ by
    simp_rw [real_inner_self_eq_norm_sq]
    have hind : IndepFun (W i) (ξ t k i) ℙ :=
      (hW_dep i).indepFun_of_notMem hξ_meas hξ_indep (hnot i)
    exact integral_norm_sq_stochGrad_sub_le (hf i) (hg_meas i)
      (hW_meas i) (hξ_meas t k i) hind (hW_L2 i) (hg_L2 i) (h_var i)
  rw [hrew, weightSqSum_def, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_eq_single i]
  · rw [← sq]
    exact mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
  · intro j _ hji
    rw [hcross i j (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (mem_univ i) hi

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
theorem integral_weighted_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) ℙ)
    {B : ℝ} (hB : ∀ i ∈ s, ∫ ω, X i ω ∂ℙ ≤ B) :
    ∫ ω, ∑ i ∈ s, p i * X i ω ∂ℙ ≤ B := by
  rw [integral_finsetSum _ fun i hi ↦ (hX i hi).const_mul (p i)]
  have hle : ∑ i ∈ s, ∫ ω, p i * X i ω ∂ℙ ≤ ∑ i ∈ s, p i * B :=
    Finset.sum_le_sum fun i hi ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB i hi) (hp i hi)
  exact hle.trans_eq (by rw [← Finset.sum_mul, hsum, one_mul])

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
theorem integral_norm_sq_weighted_add_le (a b : ℝ)
    {X Y : Ω → EuclideanSpace ℝ (Fin D)} (hX : MemLp X 2 ℙ) (hY : MemLp Y 2 ℙ) :
    ∫ ω, ‖a • X ω + b • Y ω‖ ^ 2 ∂ℙ ≤
      2 * a ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂ℙ + 2 * b ^ 2 * ∫ ω, ‖Y ω‖ ^ 2 ∂ℙ := by
  have h1 := (integrable_norm_sq_of_memLp_two hX).const_mul (2 * a ^ 2)
  have h2 := (integrable_norm_sq_of_memLp_two hY).const_mul (2 * b ^ 2)
  have hm := integral_mono
    (integrable_norm_sq_of_memLp_two ((hX.const_smul a).add (hY.const_smul b))) (h1.add h2)
    fun ω ↦ by
      simpa [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using
        norm_add_sq_le_two_mul_add (a • X ω) (b • Y ω)
  simp only [Pi.add_apply, Pi.smul_apply] at hm
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hm
  exact hm

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
theorem integral_norm_sq_sub_le_two_add {X Y Z : Ω → EuclideanSpace ℝ (Fin D)}
    (hX : MemLp X 2 ℙ) (hY : MemLp Y 2 ℙ) (hZ : MemLp Z 2 ℙ) :
    ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂ℙ ≤
      2 * ∫ ω, ‖X ω - Z ω‖ ^ 2 ∂ℙ + 2 * ∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂ℙ := by
  simp_rw [fun ω ↦ show X ω - Y ω = (1 : ℝ) • (X ω - Z ω) + (-1 : ℝ) • (Y ω - Z ω) by
    simp only [one_smul, neg_smul, sub_eq_add_neg]; abel]
  have hadd := integral_norm_sq_weighted_add_le (1 : ℝ) (-1 : ℝ) (hX.sub hZ) (hY.sub hZ)
  simp only [Pi.sub_apply] at hadd
  linarith only [hadd]

omit [MeasurableSpace Ξ] in
theorem integral_convex_sum_norm_sq_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {X : ι → Ω → EuclideanSpace ℝ (Fin D)} (hX : ∀ i ∈ s, MemLp (X i) 2 ℙ)
    {B : ℝ} (hB : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂ℙ ≤ B) :
    ∫ ω, ‖∑ i ∈ s, p i • X i ω‖ ^ 2 ∂ℙ ≤ B := by
  have hint_t : ∀ i ∈ s, Integrable (fun ω ↦ p i * ‖X i ω‖ ^ 2) ℙ := fun i hi ↦
    (integrable_norm_sq_of_memLp_two (hX i hi)).const_mul (p i)
  have hm := integral_mono
    (integrable_norm_sq_of_memLp_two (memLp_two_finsetSum s fun i hi ↦ (hX i hi).const_smul (p i)))
    (integrable_finsetSum s hint_t) fun ω ↦ norm_sq_convex_sum_le s p _ hp hsum
  rw [integral_finsetSum _ hint_t] at hm
  have hsum_le : ∑ i ∈ s, ∫ ω, p i * ‖X i ω‖ ^ 2 ∂ℙ ≤ ∑ i ∈ s, p i * B :=
    Finset.sum_le_sum fun i hi ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB i hi) (hp i hi)
  exact hm.trans (hsum_le.trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]))

omit [MeasurableSpace Ξ] in
theorem integral_sc_step_combine {a b c0 d1 d2 γ : ℝ} {next u cr e dk d0 div dev : Ω → ℝ}
    (h_u : Integrable u ℙ) (h_cr : Integrable cr ℙ) (h_e : Integrable e ℙ)
    (h_dk : Integrable dk ℙ) (h_d0 : Integrable d0 ℙ) (h_div : Integrable div ℙ)
    (h_dev : Integrable dev ℙ) (hcross : ∫ ω, cr ω ∂ℙ = 0)
    (hsq : ∀ ω, next ω = u ω - 2 * γ * cr ω + γ ^ 2 * e ω)
    (hu : ∀ ω, u ω ≤ a * dk ω + b * d0 ω + c0 + d1 * div ω + d2 * dev ω) :
    ∫ ω, next ω ∂ℙ ≤ a * ∫ ω, dk ω ∂ℙ + b * ∫ ω, d0 ω ∂ℙ + c0 +
      d1 * ∫ ω, div ω ∂ℙ + d2 * ∫ ω, dev ω ∂ℙ + γ ^ 2 * ∫ ω, e ω ∂ℙ := by
  have h1 : Integrable (fun ω ↦ u ω - 2 * γ * cr ω) ℙ := h_u.sub (h_cr.const_mul _)
  have h_eq : ∫ ω, next ω ∂ℙ = (∫ ω, u ω ∂ℙ) + γ ^ 2 * ∫ ω, e ω ∂ℙ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_add h1 (h_e.const_mul _),
      integral_sub h_u (h_cr.const_mul _), integral_const_mul, hcross, mul_zero, sub_zero,
      integral_const_mul]
  have i1 : Integrable (fun ω ↦ a * dk ω + b * d0 ω) ℙ :=
    (h_dk.const_mul _).add (h_d0.const_mul _)
  have i2 : Integrable (fun ω ↦ a * dk ω + b * d0 ω + c0) ℙ := i1.add (integrable_const _)
  have i3 : Integrable (fun ω ↦ a * dk ω + b * d0 ω + c0 + d1 * div ω) ℙ :=
    i2.add (h_div.const_mul _)
  have i4 : Integrable (fun ω ↦ a * dk ω + b * d0 ω + c0 + d1 * div ω + d2 * dev ω) ℙ :=
    i3.add (h_dev.const_mul _)
  have h_u_le := integral_mono h_u i4 hu
  rw [integral_add i3 (h_dev.const_mul _), integral_add i2 (h_div.const_mul _),
    integral_add i1 (integrable_const _), integral_add (h_dk.const_mul _) (h_d0.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul] at h_u_le
  linarith

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
theorem integral_nonconvex_step_combine {γ d_coeff c : ℝ} {fk fsucc x y z cr e : Ω → ℝ}
    (h_fk : Integrable fk ℙ) (h_fsucc : Integrable fsucc ℙ) (h_x : Integrable x ℙ)
    (h_y : Integrable y ℙ) (h_z : Integrable z ℙ) (h_cr : Integrable cr ℙ)
    (h_e : Integrable e ℙ) (hcross : ∫ ω, cr ω ∂ℙ = 0)
    (hpt : ∀ ω, fsucc ω - fk ω ≤ γ * ((-d_coeff) * x ω + y ω + z ω) - cr ω + c * e ω) :
    (γ * d_coeff) * ∫ ω, x ω ∂ℙ ≤ (∫ ω, fk ω ∂ℙ - ∫ ω, fsucc ω ∂ℙ) +
      γ * (∫ ω, y ω ∂ℙ + ∫ ω, z ω ∂ℙ) + c * ∫ ω, e ω ∂ℙ := by
  have hs : Integrable (fun ω ↦ fsucc ω - fk ω) ℙ := h_fsucc.sub h_fk
  have i1 : Integrable (fun ω ↦ (-d_coeff) * x ω + y ω) ℙ := (h_x.const_mul _).add h_y
  have i2 : Integrable (fun ω ↦ (-d_coeff) * x ω + y ω + z ω) ℙ := i1.add h_z
  have i3 : Integrable (fun ω ↦ γ * ((-d_coeff) * x ω + y ω + z ω)) ℙ := i2.const_mul _
  have i4 : Integrable (fun ω ↦ γ * ((-d_coeff) * x ω + y ω + z ω) - cr ω) ℙ := i3.sub h_cr
  have i5 : Integrable (fun ω ↦ γ * ((-d_coeff) * x ω + y ω + z ω) - cr ω + c * e ω) ℙ :=
    i4.add (h_e.const_mul _)
  have hm := integral_mono hs i5 hpt
  rw [integral_sub h_fsucc h_fk, integral_add i4 (h_e.const_mul _), integral_sub i3 h_cr,
    integral_const_mul, integral_add i1 h_z, integral_add (h_x.const_mul _) h_y,
    integral_const_mul, integral_const_mul, hcross, sub_zero] at hm
  linarith

end StochGradIntegrals

/-! ### 4. Uniform Random Sampling of `(t, k) ∈ Fin T × Fin E` (Theorems 2 & 4) -/

section UniformSampling

/-- Uniform probability measure on `Fin T × Fin E` modeling the uniform random draw of
`ŵ_T ∈ {w̄_{t,k} | 0 ≤ t < T, 0 ≤ k < E}` in Theorems 2 and 4. -/
noncomputable def uniformPairMeasure (T E : ℕ) : Measure (Fin T × Fin E) :=
  ((T * E : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformPairMeasure_def (T E : ℕ) :
    uniformPairMeasure T E = ((T * E : ℕ) : ℝ≥0∞)⁻¹ • Measure.count := by rfl

theorem isProbabilityMeasure_uniformPairMeasure {T E : ℕ} (hT : 0 < T) (hE : 0 < E) :
    IsProbabilityMeasure (uniformPairMeasure T E) := by
  constructor
  have hpos : 0 < T * E := Nat.mul_pos hT hE
  have hne0 : ((T * E : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hneTop : ((T * E : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard : (ENat.card (Fin T × Fin E) : ℝ≥0∞) = ((T * E : ℕ) : ℝ≥0∞) := by
    rw [ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  simp only [uniformPairMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_univ, hcard]
  exact ENNReal.inv_mul_cancel hne0 hneTop

/-- Expectation of a function of the uniformly sampled iterate `ŵ_T` on the product probability
space `(Ω × (Fin T × Fin E), ℙ.prod (uniformPairMeasure T E))` equals the double average
`(1 / (T E)) ∑_{t=0}^{T-1} ∑_{k=0}^{E-1} 𝔼[F(t, k)]` (`analysis_fedprox.tex` Eq. 385). -/
theorem integral_prod_uniformPairMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {T E : ℕ} (hT : 0 < T) (hE : 0 < E)
    (F : Fin T → Fin E → Ω → ℝ) (hF : ∀ t k, Integrable (F t k) ℙ) :
    ∫ z : Ω × (Fin T × Fin E), F z.2.1 z.2.2 z.1 ∂(ℙ.prod (uniformPairMeasure T E)) =
      (1 / ((T : ℝ) * (E : ℝ))) * ∑ t : Fin T, ∑ k : Fin E, ∫ ω, F t k ω ∂ℙ := by
  have : IsProbabilityMeasure (uniformPairMeasure T E) :=
    isProbabilityMeasure_uniformPairMeasure hT hE
  let ind : (Fin T × Fin E) → (Fin T × Fin E) → ℝ :=
    fun p q ↦ if q = p then 1 else 0
  have hdecomp : ∀ z : Ω × (Fin T × Fin E),
      F z.2.1 z.2.2 z.1 = ∑ p : Fin T × Fin E, F p.1 p.2 z.1 * ind p z.2 := fun z ↦ by
    rw [Finset.sum_eq_single z.2]
    · simp [ind]
    · intro p _ hp; simp [ind, Ne.symm hp]
    · intro hz; exact absurd (Finset.mem_univ z.2) hz
  have hint_ind : ∀ p : Fin T × Fin E,
      Integrable (ind p) (uniformPairMeasure T E) := fun _ ↦ Integrable.of_finite
  have hint_term : ∀ p : Fin T × Fin E,
      Integrable (fun z : Ω × (Fin T × Fin E) ↦ F p.1 p.2 z.1 * ind p z.2)
        (ℙ.prod (uniformPairMeasure T E)) := fun p ↦
    (hF p.1 p.2).mul_prod (hint_ind p)
  have hterm_int : ∀ p : Fin T × Fin E,
      ∫ q : Fin T × Fin E, ind p q ∂(uniformPairMeasure T E) = 1 / ((T : ℝ) * (E : ℝ)) := by
    intro p
    have hind_eq : ind p = Set.indicator {p} (1 : (Fin T × Fin E) → ℝ) := by
      ext q; simp [ind, Set.indicator]
    rw [hind_eq, integral_indicator_one (MeasurableSet.singleton p)]
    simp only [Measure.real, uniformPairMeasure_def, FunLike.coe_smul, Pi.smul_apply,
      Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, Nat.cast_mul, one_div]
  simp_rw [hdecomp]
  rw [integral_finsetSum _ fun p _ ↦ hint_term p]
  have hprod_sum :
      ∑ p : Fin T × Fin E,
          ∫ z : Ω × (Fin T × Fin E), F p.1 p.2 z.1 * ind p z.2
            ∂(ℙ.prod (uniformPairMeasure T E)) =
        ∑ p : Fin T × Fin E, (∫ ω, F p.1 p.2 ω ∂ℙ) * (1 / ((T : ℝ) * (E : ℝ))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_prod_mul (F p.1 p.2) (ind p), hterm_int p]
  rw [hprod_sum, ← Finset.sum_mul, mul_comm, Fintype.sum_prod_type]

end UniformSampling

end Papers.arxiv_2410_05545
