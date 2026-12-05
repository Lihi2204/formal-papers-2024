module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_15107.BlackBoxModels
public import Papers.arxiv_2405_15107.MixtureCoupling

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Seed-Region and Black-Box-Model Perturbation Lemmas

Formalization of the seed-region-avoiding perturbation lemma (`\label{lem:Btrain}`, Section 5.3 and
Appendix D) and the training-and-evaluation feature-avoiding perturbation lemma
(`\label{lem:X_eval}`, Appendix G) from Yuetian Luo and Rina Foygel Barber, *Is Algorithmic
Stability Testable? A Unified Framework under Computational Constraints* (`arXiv:2405.15107v1`):
1. `seedRegionAlg`, `lem_Btrain`, and `lem_Btrain_cond`: seed-region-avoiding power upper bounds on
   $\mathcal{E}_R$ for randomized algorithms under training budget $B_{\mathrm{train}}$.
2. `lem_X_eval`: training-and-evaluation feature-avoiding power upper bound on
   $\widetilde{\mathcal{E}}_x$ for black-box tests with black-box models under budgets
   $(B_{\mathrm{train}}, B_{\mathrm{eval}})$.

## Main declarations

- `seedRegionAlg`, `lem_Btrain`, `lem_Btrain_cond`.
- `lem_X_eval`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 5.3 (`\label{lem:Btrain}`, line 519) and Appendix D (lines 738–770): `seedRegionAlg`,
  `lem_Btrain`, `lem_Btrain_cond`.
- Appendix G (`\label{lem:X_eval}`, lines 897–954): `lem_X_eval`.

## Formalization Notes

In Appendix D (`\label{lem:Btrain}`, lines 750–766), `seedRegionAlg` preserves
`Algorithm.IsSymmetric` rather than `Algorithm.IsCouplingSymmetric`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

private lemma nnreal_smul_prod_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs, ENNReal.smul_def, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_apply, smul_eq_mul,
    lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs,
    ENNReal.coe_mul, mul_assoc]

private lemma measure_prod_restrict_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] {E : Set α} (hE : MeasurableSet E) :
    (μ.prod ν).restrict (E ×ˢ Set.univ) = (μ.restrict E).prod ν := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.prod_apply (hs.inter (hE.prod MeasurableSet.univ)),
    Measure.prod_apply hs, ← lintegral_indicator hE]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = Prod.mk x ⁻¹' s := by
      ext y; simp [hx]
    rw [hpre, Set.indicator_of_mem hx]
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = ∅ := by
      ext y; simp [hx]
    rw [hpre, measure_empty, Set.indicator_of_notMem hx]

private lemma pi_eval_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) (i : Fin n) {s : Set α} (hs : μ s = 0) :
    (Measure.pi (fun _ : Fin n ↦ μ)) {w : Fin n → α | w i ∈ s} = 0 := by
  have heq : {w : Fin n → α | w i ∈ s} =
      Set.univ.pi (Function.update (fun _ : Fin n ↦ Set.univ) i s) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i
    · subst hji; simpa using h
    · simp [hji]
  rw [heq, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, hs]

private theorem le_mul_inv_pow_of_forall_lt {lhs α r₀ : ℝ} {m : ℕ} (hr₀ : 0 < r₀)
    (h : ∀ t : ℝ, 0 < t → t < r₀ → lhs ≤ α * (t ^ m)⁻¹) :
    lhs ≤ α * (r₀ ^ m)⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ α * (t ^ m)⁻¹
  have hg_cont : ContinuousAt g r₀ :=
    continuousAt_const.mul ((continuous_pow m).continuousAt.inv₀ (pow_ne_zero m hr₀.ne'))
  let u : ℕ → ℝ := fun k ↦ r₀ * (1 - 1 / ((k : ℝ) + 2))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds r₀) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hshift := (Filter.tendsto_add_atTop_iff_nat 1).2 h1
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
    have h3 : Filter.Tendsto (fun k : ℕ ↦ r₀ * (1 - 1 / ((k : ℝ) + 2))) Filter.atTop
        (nhds (r₀ * (1 - 0))) :=
      (tendsto_const_nhds.sub h2).const_mul r₀
    have h4 : r₀ * (1 - 0) = r₀ := by ring
    rwa [h4] at h3
  have hu_bound : ∀ k : ℕ, lhs ≤ g (u k) := by
    intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact h (u k) (mul_pos hr₀ (sub_pos.mpr hfrac_lt))
      (mul_lt_of_lt_one_right hr₀ (sub_lt_self 1 hfrac_pos))
  exact ge_of_tendsto' (hg_cont.tendsto.comp hu_tendsto) hu_bound

section ModelPerturbation

/-- Seed-region adversarial override algorithm $\mathcal{A}'$, replacing $\mathcal{A}$ by
$\mathcal{A}_1$ on training datasets of size $n$ whenever the random seed satisfies $\xi \in R$. -/
noncomputable def seedRegionAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) {R : Set (Set.Icc (0 : ℝ) 1)} (hR : MeasurableSet R) :
    Algorithm X Y :=
  overrideAlg A (adversarialBaseAlg A ε)
    (fun m _ ξ _ ↦ m = n ∧ ξ ∈ R)
    (fun m ↦ by
      by_cases hmn : m = n
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | m = n ∧ p.2.1 ∈ R} =
            (fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦ p.2.1) ⁻¹' R := by
          ext p; simp [hmn]
        rw [heq]; exact (measurable_fst.comp measurable_snd) hR
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | m = n ∧ p.2.1 ∈ R} = ∅ := by
          ext p; simp [hmn]
        rw [heq]; exact MeasurableSet.empty)

/-- Seed-region perturbation bound: if $R \subseteq [0, 1]$ is measurable
and $\mathrm{Leb}(R) + \int_{R^c} f(\xi)\,d\xi > \delta$, then
$\mathbb{P}_P\{\hat{T} = 1; \mathcal{E}_R\} \le \alpha$. -/
theorem lem_Btrain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ}
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α)
    {R : Set (Set.Icc (0 : ℝ) 1)} (hR : MeasurableSet R)
    (hδ : δ < unitUniform.real R + ∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform)
    {N_ℓ N_u : ℕ} :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidSeed T A n ω R} ≤ α := by
  classical
  let A' : Algorithm X Y := seedRegionAlg A ε n hR
  have hA'_sym : A'.IsSymmetric := by
    dsimp only [A', seedRegionAlg]
    exact overrideAlg_isSymmetric hstab.1 (adversarialBaseAlg_isSymmetric A ε) _
      fun _ _ _ _ _ ↦ Iff.rfl
  let μD := Measure.pi (fun _ : Fin (n + 1) ↦ P)
  have hμD : IsProbabilityMeasure μD :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (n + 1) ↦ P)))
  let S : Set ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) := {ω | ε < predDiff A hn ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (measurable_predDiff A hn)
  have hS'_eq : {ω | ε < predDiff A' hn ω} = (Set.univ ×ˢ R) ∪ ((Set.univ ×ˢ Rᶜ) ∩ S) := by
    ext ⟨D, ξ⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_compl_iff]
    have h2 : A'.run (n - 1) (trainPrefixPred hn D) ξ =
        A.run (n - 1) (trainPrefixPred hn D) ξ := by
      funext x; exact overrideAlg_run_of_neg _ _ _ _ (fun h ↦ by have h1 := h.1; omega)
    by_cases hξ : ξ ∈ R
    · simp only [hξ, true_or, iff_true]
      have h1 : A'.run n (trainPrefixN n D) ξ =
          (adversarialBaseAlg A ε).run n (trainPrefixN n D) ξ := by
        funext x; exact overrideAlg_run_of_pos _ _ _ _ ⟨rfl, hξ⟩
      rw [predDiff_def, congrFun h1 _]
      exact adversarialBaseAlg_predDiff_gt_eps A ε hn (congrFun h2 _)
    · simp only [hξ, false_or, not_false_eq_true, true_and]
      have h1 : A'.run n (trainPrefixN n D) ξ = A.run n (trainPrefixN n D) ξ := by
        funext x; exact overrideAlg_run_of_neg _ _ _ _ (fun h ↦ hξ h.2)
      rw [predDiff_def, predDiff_def, congrFun h1 _, congrFun h2 _]
  have hdisj : Disjoint (Set.univ ×ˢ R) ((Set.univ ×ˢ Rᶜ) ∩ S) := by
    rw [Set.disjoint_left]; rintro ⟨D, ξ⟩ ⟨_, hξ⟩ ⟨⟨_, hξc⟩, _⟩; exact hξc hξ
  have hpart1 : (μD.prod unitUniform) (Set.univ ×ˢ R) = unitUniform R := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hpart2 : (μD.prod unitUniform) ((Set.univ ×ˢ Rᶜ) ∩ S) =
      ∫⁻ ξ in Rᶜ, ENNReal.ofReal (condInstabilityProb A P hn ε ξ) ∂unitUniform := by
    rw [Measure.prod_apply_symm ((MeasurableSet.univ.prod hR.compl).inter hS_meas),
      ← lintegral_indicator hR.compl]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases hξ : ξ ∈ Rᶜ
    · have hpre : (fun D ↦ (D, ξ)) ⁻¹' ((Set.univ ×ˢ Rᶜ) ∩ S) =
          {D | ε < predDiff A hn (D, ξ)} := by
        ext D; simp [S, hξ]
      rw [hpre, Set.indicator_of_mem hξ, condInstabilityProb_def, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top μD _)]
    · have hpre : (fun D ↦ (D, ξ)) ⁻¹' ((Set.univ ×ˢ Rᶜ) ∩ S) = ∅ := by ext D; simp [hξ]
      rw [hpre, measure_empty, Set.indicator_of_notMem hξ]
  have hint_eq :
      (∫⁻ ξ in Rᶜ, ENNReal.ofReal (condInstabilityProb A P hn ε ξ) ∂unitUniform).toReal =
        ∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ξ ↦ (condInstabilityProb_mem_Icc A P hn ε ξ).1)
      (measurable_condInstabilityProb A P hn ε).aestronglyMeasurable]
  have hinstab : instabilityProb A' P hn ε =
      unitUniform.real R + ∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform := by
    rw [instabilityProb_def, stabMeasure_def, Measure.real_def, hS'_eq,
      measure_union hdisj ((MeasurableSet.univ.prod hR.compl).inter hS_meas)]
    change ((μD.prod unitUniform) (Set.univ ×ˢ R) +
      (μD.prod unitUniform) ((Set.univ ×ˢ Rᶜ) ∩ S)).toReal = _
    rw [hpart1, hpart2, ENNReal.toReal_add (measure_ne_top unitUniform R)
        (ne_top_of_le_ne_top (measure_ne_top (μD.prod unitUniform) S)
          (by rw [← hpart2]; exact measure_mono Set.inter_subset_right)),
      Measure.real_def, hint_eq]
  have hnot_stab : ¬ IsAlgStable A' P hn ε δ := by
    rw [isAlgStable_iff, not_and_or, not_le, hinstab]; exact Or.inr hδ
  have hER_sub : {ω : TestSample X Y N_ℓ N_u | T.output A ω = true ∧ eventAvoidSeed T A n ω R} ⊆
      {ω | T.output A' ω = true} := by
    intro ω ⟨hout, havoid⟩
    have hcongr := (T.output_congr_of_agree (A := A) (A' := A') (ω := ω) fun r hr D ξ hq _ ↦ by
      funext x; exact overrideAlg_run_of_neg _ _ _ _
        (fun h ↦ havoid r hr D ξ hq h.1 h.2)).2.2
    simp only [Set.mem_ofPred_eq] at hout ⊢
    rw [hcongr, hout]
  calc (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidSeed T A n ω R}
      ≤ testPower T A' P N_ℓ N_u := by rw [testPower_def]; exact measureReal_mono hER_sub
    _ ≤ α := hT P A' hA'_sym hnot_stab N_ℓ N_u

/-- Conditional-expectation form of `lem_Btrain` matching
$\mathrm{Leb}(R) + (1 - \mathrm{Leb}(R)) \mathbb{E}[f(\xi) \mid \xi \notin R] > \delta$. -/
theorem lem_Btrain_cond {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ}
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α)
    {R : Set (Set.Icc (0 : ℝ) 1)} (hR : MeasurableSet R)
    (hR_lt : unitUniform.real R < 1)
    (hδ : δ < unitUniform.real R + (1 - unitUniform.real R) *
      ((∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform) / unitUniform.real Rᶜ))
    {N_ℓ N_u : ℕ} :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidSeed T A n ω R} ≤ α := by
  have hcompl : unitUniform.real Rᶜ = 1 - unitUniform.real R := probReal_compl_eq_one_sub hR
  have hpos : 0 < unitUniform.real Rᶜ := by linarith
  have hrew : (1 - unitUniform.real R) *
      ((∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform) / unitUniform.real Rᶜ) =
      ∫ ξ in Rᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform := by
    rw [← hcompl, mul_div_cancel₀ _ hpos.ne']
  rw [hrew] at hδ
  exact lem_Btrain T hn hstab hT hR hδ

private noncomputable def avoidEvalAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] (A : Algorithm X Y) (ε : ℝ) (n : ℕ) (x₀ : X) : Algorithm X Y :=
  overrideAlg A (adversarialBaseAlg A ε)
    (fun m D _ x' ↦ m = n ∧ ((∃ i : Fin m, (D i).1 = x₀) ∨ x' = x₀))
    (fun m ↦ by
      by_cases hmn : m = n
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
            m = n ∧ ((∃ i : Fin m, (p.1 i).1 = x₀) ∨ p.2.2 = x₀)} =
            (⋃ i : Fin m, (fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦ (p.1 i).1) ⁻¹' {x₀}) ∪
              ((fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦ p.2.2) ⁻¹' {x₀}) := by
          ext p; simp [hmn]
        rw [heq]
        exact (MeasurableSet.iUnion fun i ↦
          (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
            (measurableSet_singleton x₀)).union
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton x₀))
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
            m = n ∧ ((∃ i : Fin m, (p.1 i).1 = x₀) ∨ p.2.2 = x₀)} = ∅ := by
          ext p; simp [hmn]
        rw [heq]; exact MeasurableSet.empty)

private theorem avoidEvalAlg_isSymmetric {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {A : Algorithm X Y} (hA : A.IsSymmetric)
    (ε : ℝ) (n : ℕ) (x₀ : X) : (avoidEvalAlg A ε n x₀).IsSymmetric := by
  refine overrideAlg_isSymmetric hA (adversarialBaseAlg_isSymmetric A ε) _ ?_
  intro m D σ ξ x'
  simp only [Function.comp_apply, and_congr_right_iff]
  intro _
  exact or_congr_left ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

/-- **Training-and-evaluation feature-avoiding perturbation lemma**:
in the black-box-model setting, for any valid `BlackBoxModelTest` $\hat{T}$,
$(\epsilon, \delta)$-stable $(\mathcal{A}, P, n)$, and $x \in \mathcal{X}$,
$\mathbb{P}_P\{\hat{T} = 1; \widetilde{\mathcal{E}}_x\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{(N_\ell + N_u) / (n + 1)}$. -/
theorem lem_X_eval {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train B_eval : ℝ}
    (T : BlackBoxModelTest X Y B_train B_eval)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsModelAssumpFreeValid T n hn ε δ α)
    {N_ℓ N_u : ℕ} (x : X) :
    (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true ∧ eventAvoidXEval T A ω x} ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^
        (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
  classical
  let δ_star := instabilityProb A P hn ε
  have hδ_star_le : δ_star ≤ δ := hstab.2
  have h1_sub_δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1_sub_star : 0 < 1 - δ_star := by linarith
  have hratio_pos : 0 < (1 - δ) / (1 - δ_star) := div_pos h1_sub_δ h1_sub_star
  have hratio_le : (1 - δ) / (1 - δ_star) ≤ 1 := (div_le_one h1_sub_star).mpr (by linarith)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let r₀ : ℝ := ((1 - δ) / (1 - δ_star)) ^ (1 / ((n : ℝ) + 1))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
  have hr₀_le : r₀ ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le (by positivity)
  let A' : Algorithm X Y := avoidEvalAlg A ε n x
  have hA'_sym : A'.IsSymmetric := avoidEvalAlg_isSymmetric hstab.1 ε n x
  let Q : Measure (X × Y) := (Measure.dirac x).prod (P.map Prod.snd)
  have hQ : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure ((Measure.dirac x).prod (P.map Prod.snd)))
  have hQ_null : Q (Prod.fst ⁻¹' ({x}ᶜ : Set X)) = 0 := by
    have hpre : Prod.fst ⁻¹' ({x}ᶜ : Set X) = ({x}ᶜ : Set X) ×ˢ (Set.univ : Set Y) := by
      ext p; simp
    rw [hpre, Measure.prod_prod]; simp
  let E_x : Set (TestSample X Y N_ℓ N_u) := {ω | T.output A ω = true ∧ eventAvoidXEval T A ω x}
  have hEx_sub : E_x ⊆ {ω | T.output A' ω = true} := by
    rintro ω ⟨hout, havoidD, havoidU⟩
    have hcongr := (T.output_congr_of_agree (A := A) (A' := A') (ω := ω)
      fun r hr D U ξ hqD hqU _ _ j ↦ by
        exact overrideAlg_run_of_neg _ _ _ _ fun ⟨hmn, hor⟩ ↦
          hor.elim (fun ⟨i, hi⟩ ↦ havoidD r hr D ξ hqD i hi)
            (fun hj ↦ havoidU r hr U hqU j hj)).2.2.2
    simp only [Set.mem_ofPred_eq] at hout ⊢
    rw [hcongr, hout]
  have hbound_t : ∀ t : ℝ, 0 < t → t < r₀ →
      (testMeasure P N_ℓ N_u).real E_x ≤ α * (t ^ (N_ℓ + N_u))⁻¹ := by
    intro t ht0 htr
    let c := 1 - t
    have hc0 : 0 ≤ c := by linarith [htr.trans_le hr₀_le]
    have hc1 : c < 1 := by linarith
    have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0, hc1.le⟩
    have h1c : 1 - c = t := by ring
    let P' := mixtureMeasure c Q P
    have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_mixtureMeasure hc Q P
    have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
      isProbabilityMeasure_coupledMixtureMeasure hc Q P
    let μ_coup := Measure.pi (fun _ : Fin (n + 1) ↦ coupledMixtureMeasure c Q P)
    let sndFn : (Fin (n + 1) → Bool × (X × Y)) → (Fin (n + 1) → X × Y) := fun w i ↦ (w i).2
    have hsnd_meas : Measurable sndFn :=
      Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    let Good : Set (Fin (n + 1) → Bool × (X × Y)) :=
      {w | ∃ j : Fin (n + 1), (w j).1 = true ∧ (w j).2.1 = x}
    have hGood_meas : MeasurableSet Good := by
      have heq : Good = ⋃ j : Fin (n + 1),
          ((fun w : Fin (n + 1) → Bool × (X × Y) ↦ (w j).1) ⁻¹' {true}) ∩
          ((fun w : Fin (n + 1) → Bool × (X × Y) ↦ (w j).2.1) ⁻¹' {x}) := by
        ext w; simp [Good]
      rw [heq]
      exact MeasurableSet.iUnion fun j ↦
        ((measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton true)).inter
          ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))
            (measurableSet_singleton x))
    have hGood_sub : Good ⊆ {w : Fin (n + 1) → Bool × (X × Y) | ∃ j, (w j).1 = true} := by
      rintro w ⟨j, hj, _⟩; exact ⟨j, hj⟩
    have hGood_null : μ_coup ({w | ∃ j, (w j).1 = true} \ Good) = 0 := by
      let Bad := ⋃ j : Fin (n + 1),
        {w : Fin (n + 1) → Bool × (X × Y) |
          w j ∈ ({true} : Set Bool) ×ˢ (Prod.fst ⁻¹' ({x}ᶜ : Set X))}
      have hsub_bad : ({w | ∃ j, (w j).1 = true} \ Good) ⊆ Bad := by
        rintro w ⟨⟨j, hj⟩, hnot⟩
        simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨j, hj, fun hx ↦ hnot ⟨j, hj, hx⟩⟩
      refine measure_mono_null hsub_bad ?_
      rw [measure_iUnion_null_iff]; intro j
      refine pi_eval_null (coupledMixtureMeasure c Q P) (n + 1) j ?_
      rw [coupledMixtureMeasure_apply_true_prod, hQ_null, mul_zero]
    have hGood_val : μ_coup Good = ENNReal.ofReal (1 - (1 - c) ^ (n + 1)) := by
      have heq : {w | ∃ j, (w j).1 = true} = Good ∪ ({w | ∃ j, (w j).1 = true} \ Good) :=
        (Set.union_sdiff_cancel hGood_sub).symm
      have hle1 : μ_coup {w | ∃ j, (w j).1 = true} ≤ μ_coup Good := by
        calc μ_coup {w | ∃ j, (w j).1 = true}
            = μ_coup (Good ∪ ({w | ∃ j, (w j).1 = true} \ Good)) := by rw [← heq]
          _ ≤ μ_coup Good + μ_coup ({w | ∃ j, (w j).1 = true} \ Good) := measure_union_le _ _
          _ = μ_coup Good := by rw [hGood_null, add_zero]
      exact (le_antisymm (measure_mono hGood_sub) hle1).trans
        (pi_coupledMixtureMeasure_anyTrue hc Q P (n + 1))
    let E_false : Set (Fin (n + 1) → Bool × (X × Y)) := {w | ∀ j, (w j).1 = false}
    have hE_false_meas : MeasurableSet E_false := by
      have heq : E_false = ⋂ j : Fin (n + 1),
          (fun w : Fin (n + 1) → Bool × (X × Y) ↦ (w j).1) ⁻¹' {false} := by
        ext w; simp [E_false]
      rw [heq]; exact MeasurableSet.iInter fun j ↦
        (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton false)
    let S : Set ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) := {ω | ε < predDiff A hn ω}
    let S' : Set ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) := {ω | ε < predDiff A' hn ω}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (measurable_predDiff A hn)
    have hS'_meas : MeasurableSet S' :=
      measurableSet_lt measurable_const (measurable_predDiff A' hn)
    let W₁ := Good ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))
    let W₂ := (E_false ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) ∩ (Prod.map sndFn id ⁻¹' S)
    have hW₂_meas : MeasurableSet W₂ :=
      (hE_false_meas.prod MeasurableSet.univ).inter ((hsnd_meas.prodMap measurable_id) hS_meas)
    have hdisj : Disjoint W₁ W₂ := by
      rw [Set.disjoint_left]; rintro ⟨w, ξ⟩ hw₁ ⟨hw₂, _⟩
      obtain ⟨j, hj⟩ := hGood_sub hw₁.1
      have hf := hw₂.1 j; rw [hj] at hf; cases hf
    have htrig : ∀ (D : Fin (n + 1) → X × Y) (ξ : Set.Icc (0 : ℝ) 1),
        ((∃ i : Fin n, (trainPrefixN n D i).1 = x) ∨ (D (Fin.last n)).1 = x) →
          ε < predDiff A' hn (D, ξ) := by
      intro D ξ hor
      have h1 : A'.run n (trainPrefixN n D) ξ (D (Fin.last n)).1 =
          (adversarialBaseAlg A ε).run n (trainPrefixN n D) ξ (D (Fin.last n)).1 :=
        overrideAlg_run_of_pos _ _ _ _ ⟨rfl, hor⟩
      have h2 : A'.run (n - 1) (trainPrefixPred hn D) ξ (D (Fin.last n)).1 =
          A.run (n - 1) (trainPrefixPred hn D) ξ (D (Fin.last n)).1 :=
        overrideAlg_run_of_neg _ _ _ _ (fun h ↦ by have := h.1; omega)
      rw [predDiff_def, h1]
      exact adversarialBaseAlg_predDiff_gt_eps A ε hn h2
    have hsub : W₁ ∪ W₂ ⊆ Prod.map sndFn id ⁻¹' S' := by
      rintro ⟨w, ξ⟩ (⟨⟨j, _, hjx⟩, _⟩ | ⟨_, hw₂⟩)
      · refine htrig (sndFn w) ξ ?_
        by_cases hj : j = Fin.last n
        · subst hj; exact Or.inr (by simpa [sndFn] using hjx)
        · have hjlt : j.1 < n := by have := j.2; have : j.1 ≠ n := fun h ↦ hj (Fin.ext h); omega
          exact Or.inl ⟨⟨j.1, hjlt⟩, by simpa [sndFn, trainPrefixN_def] using hjx⟩
      · by_cases hor : (∃ i : Fin n, (trainPrefixN n (sndFn w) i).1 = x) ∨
            (sndFn w (Fin.last n)).1 = x
        · exact htrig (sndFn w) ξ hor
        · have h1 : A'.run n (trainPrefixN n (sndFn w)) ξ (sndFn w (Fin.last n)).1 =
              A.run n (trainPrefixN n (sndFn w)) ξ (sndFn w (Fin.last n)).1 :=
            overrideAlg_run_of_neg _ _ _ _ (fun h ↦ hor h.2)
          have h2 : A'.run (n - 1) (trainPrefixPred hn (sndFn w)) ξ (sndFn w (Fin.last n)).1 =
              A.run (n - 1) (trainPrefixPred hn (sndFn w)) ξ (sndFn w (Fin.last n)).1 :=
            overrideAlg_run_of_neg _ _ _ _ (fun h ↦ by have := h.1; omega)
          simp only [Set.mem_preimage, Prod.map_apply, id_eq, S', S, Set.mem_ofPred_eq,
            predDiff_def, h1, h2] at hw₂ ⊢
          exact hw₂
    have hW₁_val : (μ_coup.prod unitUniform) W₁ = ENNReal.ofReal (1 - (1 - c) ^ (n + 1)) := by
      rw [Measure.prod_prod, hGood_val, measure_univ, mul_one]
    have hW₂_val : (μ_coup.prod unitUniform) W₂ =
        ENNReal.ofReal ((1 - c) ^ (n + 1)) * stabMeasure P n S := by
      have hW₂_eq : W₂ = (Prod.map sndFn id ⁻¹' S) ∩ (E_false ×ˢ Set.univ) := Set.inter_comm _ _
      rw [hW₂_eq, ← Measure.restrict_apply ((hsnd_meas.prodMap measurable_id) hS_meas),
        measure_prod_restrict_univ μ_coup unitUniform hE_false_meas,
        ← Measure.map_apply (hsnd_meas.prodMap measurable_id) hS_meas,
        ← Measure.map_prod_map _ _ hsnd_meas measurable_id, Measure.map_id,
        pi_coupledMixtureMeasure_restrict_allFalse_map_snd hc Q P (n + 1)]
      let q : ℝ≥0 := ⟨(1 - c) ^ (n + 1), pow_nonneg (sub_nonneg.mpr hc.2) (n + 1)⟩
      have hq : ENNReal.ofReal ((1 - c) ^ (n + 1)) = (q : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
      have hsmul := nnreal_smul_prod_smul q 1 (Measure.pi (fun _ : Fin (n + 1) ↦ P)) unitUniform
      rw [mul_one, one_smul] at hsmul
      rw [hq, ← ENNReal.smul_def, hsmul, ENNReal.smul_def, smul_apply, smul_eq_mul, stabMeasure_def]
    have hmap_stab : (μ_coup.prod unitUniform).map (Prod.map sndFn id) = stabMeasure P' n := by
      rw [← Measure.map_prod_map _ _ hsnd_meas measurable_id, Measure.map_id,
        pi_coupledMixtureMeasure_map_snd hc Q P (n + 1), stabMeasure_def]
    have htot : ENNReal.ofReal (1 - (1 - c) ^ (n + 1)) +
        ENNReal.ofReal ((1 - c) ^ (n + 1)) * stabMeasure P n S ≤ stabMeasure P' n S' := by
      calc ENNReal.ofReal (1 - (1 - c) ^ (n + 1)) +
            ENNReal.ofReal ((1 - c) ^ (n + 1)) * stabMeasure P n S
          = (μ_coup.prod unitUniform) W₁ + (μ_coup.prod unitUniform) W₂ := by
              rw [hW₁_val, hW₂_val]
        _ = (μ_coup.prod unitUniform) (W₁ ∪ W₂) := (measure_union hdisj hW₂_meas).symm
        _ ≤ (μ_coup.prod unitUniform) (Prod.map sndFn id ⁻¹' S') := measure_mono hsub
        _ = stabMeasure P' n S' := by
              rw [← Measure.map_apply (hsnd_meas.prodMap measurable_id) hS'_meas, hmap_stab]
    have htr_le := ENNReal.toReal_mono (measure_ne_top (stabMeasure P' n) S') htot
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hc.2) (n + 1)),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hc.2)
        (sub_le_self 1 hc.1))),
      ← Measure.real_def, ← Measure.real_def, ← instabilityProb_def, ← instabilityProb_def,
      h1c] at htr_le
    have htn1_lt : t ^ (n + 1) < (1 - δ) / (1 - δ_star) := by
      have hrpow : t ^ (n + 1) < r₀ ^ ((n : ℝ) + 1) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [← Real.rpow_natCast, hcast]
        exact Real.rpow_lt_rpow ht0.le htr hn1_pos
      have hr₀_pow : r₀ ^ ((n : ℝ) + 1) = (1 - δ) / (1 - δ_star) := by
        dsimp only [r₀]
        rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hn1_pos.ne', Real.rpow_one]
      rwa [hr₀_pow] at hrpow
    have hgap : δ < (1 - t ^ (n + 1)) + t ^ (n + 1) * δ_star := by
      have hmul := (lt_div_iff₀ h1_sub_star).mp htn1_lt
      linarith
    have hnot_stab : ¬ IsAlgStable A' P' hn ε δ := by
      rw [isAlgStable_iff, not_and_or, not_le]
      exact Or.inr (lt_of_lt_of_le hgap htr_le)
    have hpow_le : modelTestPower T A' P' N_ℓ N_u ≤ α := hT P' A' hA'_sym hnot_stab N_ℓ N_u
    have hmix_le : modelTestPower T A' P N_ℓ N_u ≤
        (t ^ (N_ℓ + N_u))⁻¹ * modelTestPower T A' P' N_ℓ N_u := by
      have h := testPower_le_inv_pow_mul_testPower_mixture T.toBlackBoxTest A' hc0 hc1 Q P N_ℓ N_u
      rwa [toBlackBoxTest_testPower_eq, toBlackBoxTest_testPower_eq, h1c] at h
    calc (testMeasure P N_ℓ N_u).real E_x
        ≤ modelTestPower T A' P N_ℓ N_u := by
            rw [modelTestPower_def]; exact measureReal_mono hEx_sub
      _ ≤ (t ^ (N_ℓ + N_u))⁻¹ * modelTestPower T A' P' N_ℓ N_u := hmix_le
      _ ≤ (t ^ (N_ℓ + N_u))⁻¹ * α :=
          mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (pow_nonneg ht0.le _))
      _ = α * (t ^ (N_ℓ + N_u))⁻¹ := mul_comm _ _
  have hlim := le_mul_inv_pow_of_forall_lt hr₀_pos hbound_t
  have hr₀_eq : (r₀ ^ (N_ℓ + N_u))⁻¹ =
      ((1 - δ_star) / (1 - δ)) ^ (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
    dsimp only [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
      ← Real.inv_rpow hratio_pos.le, inv_div]
    ring_nf
  rwa [hr₀_eq] at hlim

end ModelPerturbation

end Papers.arxiv_2405_15107
