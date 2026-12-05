module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04351.Learning

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Augmented Exploration Markov Chain and Invariant Measure

Formalizes the augmented state-window-action Markov chain $(X_t, I_t^N, U_t)$ and its exact
stationary invariant probability measure $\Pi^*$ under `QLearningExplorationAssump` (`Section 7`,
`Refined_Window_L.tex`, `L1291–1337`) under standard Lean axioms:

- `AugState`, `augExplorationKernel`: Markov kernel of the augmented process $(X_t, I_t^N, U_t)$
  driven by the POMDP transition/observation kernels and exploration distribution $\sigma$.
- `prependInfoWindow`, `tailInfoWindow`, `windowStepOp`, `windowWeight`: unnormalized window path
  measure operator, marginalization across prepended history (`windowStepOp_prepend`,
  `sum_windowStepOp`), and factorization into `windowWeight` times `windowBelief`
  (`windowStepOp_eq_smul_windowBelief`).
- `augInvariantMeasure`, `augExplorationKernel_invariant`, `sliceObsProb`,
  `integral_sliceObsProb_augInvariantMeasure`: exact invariant probability measure $\Pi^*$ assigning
  strictly positive mass to every $(I, u)$ slice and matching `approxWindowObsProb` in slice
  averages.

## Main declarations

- `Papers.arxiv_2409_04351.AugState`, `Papers.arxiv_2409_04351.augExplorationKernel`.
- `Papers.arxiv_2409_04351.prependInfoWindow`, `Papers.arxiv_2409_04351.tailInfoWindow`,
  `Papers.arxiv_2409_04351.windowStepOp`, `Papers.arxiv_2409_04351.windowWeight`.
- `Papers.arxiv_2409_04351.augInvariantMeasure`,
  `Papers.arxiv_2409_04351.augExplorationKernel_invariant`,
  `Papers.arxiv_2409_04351.sliceObsProb`,
  `Papers.arxiv_2409_04351.integral_sliceObsProb_augInvariantMeasure`.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equation `\label{Q_l_alg_finite}` (`L1307–1313`) and Assumption `\label{Q_assumption_finite}`
  (`L1319–1337`): `AugState`, `augExplorationKernel`, `augInvariantMeasure`,
  `augExplorationKernel_invariant`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2409_04351

/-! ### Augmented Exploration Markov Chain -/

/-- Augmented state $(X_t, I_t^N, U_t) \in \mathbb{X} \times (\mathbb{Y}^{N+1} \times
\mathbb{U}^N) \times \mathbb{U}$ tracking the hidden state, sliding information window, and
selected exploration action. -/
abbrev AugState (X Y U : Type*) (N : ℕ) := X × InfoWindow Y U N × U

section AugKernel

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

private lemma measurable_shiftInfoWindow {N : ℕ} :
    Measurable fun p : InfoWindow Y U N × U × Y ↦
      shiftInfoWindow p.1 p.2.1 p.2.2 := by
  change Measurable fun p : InfoWindow Y U N × U × Y ↦
    ((fun i : Fin (N + 1) ↦
        if h : i.val < N then p.1.1 ⟨i.val + 1, Nat.succ_lt_succ h⟩ else p.2.2),
     (fun j : Fin N ↦
        if h : j.val + 1 < N then p.1.2 ⟨j.val + 1, h⟩ else p.2.1))
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact measurable_snd.comp measurable_snd
  · refine measurable_pi_iff.mpr fun j ↦ ?_
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact measurable_fst.comp measurable_snd

private noncomputable def augStateObsKernel (m : POMDPModel X Y U) (N : ℕ) :
    Kernel (AugState X Y U N) (X × Y) :=
  (m.transKernel.comap (fun s : AugState X Y U N ↦ (s.1, s.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) ⊗ₖ
    (m.obsKernel.comap Prod.snd measurable_snd)

private instance instIsMarkovKernelAugStateObsKernel (m : POMDPModel X Y U) (N : ℕ) :
    IsMarkovKernel (augStateObsKernel m N) := by
  unfold augStateObsKernel
  infer_instance

private noncomputable def augStepMap (Y U : Type*) {X : Type*} (N : ℕ) :
    AugState X Y U N × (X × Y) × U → AugState X Y U N :=
  fun p ↦ (p.2.1.1, shiftInfoWindow p.1.2.1 p.1.2.2 p.2.1.2, p.2.2)

private lemma measurable_augStepMap {N : ℕ} :
    Measurable (augStepMap Y U (X := X) N) := by
  refine (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk ?_
  have hm_shift : Measurable fun p : AugState X Y U N × (X × Y) × U ↦
      shiftInfoWindow p.1.2.1 p.1.2.2 p.2.1.2 :=
    measurable_shiftInfoWindow.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  exact hm_shift.prodMk (measurable_snd.comp measurable_snd)

/-- Markov transition kernel of the augmented exploration chain $(X_t, I_t^N, U_t)$:
given $(x, I, u)$, draws $x' \sim \mathcal{T}(\cdot \mid x, u)$, $y' \sim Q(\cdot \mid x')$,
$u' \sim \sigma$, and updates $I' = \mathrm{shiftInfoWindow}\ I\ u\ y'$. -/
noncomputable def augExplorationKernel [Fintype U] (m : POMDPModel X Y U)
    (σ : U → ℝ) (N : ℕ) : Kernel (AugState X Y U N) (AugState X Y U N) :=
  (Kernel.id ×ₖ
    (augStateObsKernel m N ×ₖ
      Kernel.const (AugState X Y U N) (explorationActionMeasure σ))).map
    (augStepMap Y U N)

private lemma augExplorationKernel_def [Fintype U] (m : POMDPModel X Y U) (σ : U → ℝ)
    (N : ℕ) :
    augExplorationKernel m σ N =
      (Kernel.id ×ₖ
        (augStateObsKernel m N ×ₖ
          Kernel.const (AugState X Y U N) (explorationActionMeasure σ))).map
        (augStepMap Y U N) := by
  unfold augExplorationKernel
  rfl

lemma isMarkovKernel_augExplorationKernel [Fintype U] (m : POMDPModel X Y U) {σ : U → ℝ}
    (hσ₀ : ∀ u : U, 0 ≤ σ u) (hσ₁ : ∑ u : U, σ u = 1) (N : ℕ) :
    IsMarkovKernel (augExplorationKernel m σ N) := by
  have : IsProbabilityMeasure (explorationActionMeasure σ) :=
    isProbabilityMeasure_explorationActionMeasure hσ₀ hσ₁
  rw [augExplorationKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_augStepMap

private lemma augExplorationKernel_lintegral_aux [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ)
    (x : X) (I : InfoWindow Y U N) (u : U) {f : AugState X Y U N → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ s', f s' ∂(augExplorationKernel m σ N (x, I, u)) =
      ∫⁻ x', ∑ y' : Y, m.obsKernel x' {y'} *
        ∑ u' : U, ENNReal.ofReal (σ u') * f (x', shiftInfoWindow I u y', u')
        ∂(actionKernel m u x) := by
  have : IsFiniteMeasure (explorationActionMeasure σ) :=
    isFiniteMeasure_explorationActionMeasure σ
  have hdir_meas : Measurable fun x₁ : AugState X Y U N ↦
      ∫⁻ y : (X × Y) × U, f (augStepMap Y U N (x₁, y))
        ∂((augStateObsKernel m N ×ₖ
          Kernel.const (AugState X Y U N) (explorationActionMeasure σ)) (x, I, u)) :=
    (hf.comp measurable_augStepMap).lintegral_prod_right'
  rw [augExplorationKernel_def, Kernel.map_apply _ measurable_augStepMap,
    lintegral_map hf measurable_augStepMap, Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod (fun p ↦ f (augStepMap Y U N p))
      (hf.comp measurable_augStepMap).aemeasurable,
    lintegral_dirac' _ hdir_meas, Kernel.prod_apply, Kernel.const_apply]
  have hf' : Measurable fun p : (X × Y) × U ↦ f (augStepMap Y U N ((x, I, u), p)) :=
    (hf.comp measurable_augStepMap).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hf'.aemeasurable]
  have hobs_int : ∀ xy : X × Y,
      (∫⁻ u' : U, f (augStepMap Y U N ((x, I, u), (xy, u')))
          ∂(explorationActionMeasure σ)) =
        ∑ u' : U, ENNReal.ofReal (σ u') * f (xy.1, shiftInfoWindow I u xy.2, u') := by
    intro xy
    rw [explorationActionMeasure_def, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hm : Measurable fun v : U ↦ f (augStepMap Y U N ((x, I, u), (xy, v))) :=
      hf'.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_smul_measure, lintegral_dirac' u' hm, smul_eq_mul]
    rfl
  simp_rw [hobs_int]
  have hmeas_sum : Measurable fun xy : X × Y ↦
      ∑ u' : U, ENNReal.ofReal (σ u') * f (xy.1, shiftInfoWindow I u xy.2, u') :=
    Finset.measurable_sum Finset.univ fun u' _ ↦
      measurable_const.mul (hf.comp (measurable_fst.prodMk
        ((measurable_shiftInfoWindow.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).prodMk
          measurable_const)))
  rw [augStateObsKernel, Kernel.lintegral_compProd _ _ _ hmeas_sum, Kernel.comap_apply,
    ← actionKernel_apply]
  refine lintegral_congr fun x' ↦ ?_
  rw [Kernel.comap_apply, lintegral_fintype]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [mul_comm]

theorem augExplorationKernel_lintegral [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ) (s : AugState X Y U N)
    {f : AugState X Y U N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s', f s' ∂(augExplorationKernel m σ N s) =
      ∫⁻ x', ∑ y' : Y, m.obsKernel x' {y'} *
        ∑ u' : U, ENNReal.ofReal (σ u') * f (x', shiftInfoWindow s.2.1 s.2.2 y', u')
        ∂(actionKernel m s.2.2 s.1) :=
  augExplorationKernel_lintegral_aux m σ N s.1 s.2.1 s.2.2 hf

theorem augExplorationKernel_apply [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ) (s : AugState X Y U N)
    {B : Set (AugState X Y U N)} (hB : MeasurableSet B) :
    augExplorationKernel m σ N s B =
      ∫⁻ x', ∑ y' : Y, m.obsKernel x' {y'} *
        ∑ u' : U, ENNReal.ofReal (σ u') *
          B.indicator 1 (x', shiftInfoWindow s.2.1 s.2.2 y', u')
        ∂(actionKernel m s.2.2 s.1) := by
  rw [← lintegral_indicator_one hB]
  exact augExplorationKernel_lintegral m σ N s (measurable_const.indicator hB)

private lemma augExplorationKernel_apply_prod_singleton [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] [DecidableEq Y] [DecidableEq U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ)
    (x : X) (I J : InfoWindow Y U N) (u v : U) {A : Set X} (hA : MeasurableSet A) :
    augExplorationKernel m σ N (x, I, u) (A ×ˢ {(J, v)}) =
      ENNReal.ofReal (σ v) * ∫⁻ x' in A,
        (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
        ∂(actionKernel m u x) := by
  have hS : MeasurableSet (A ×ˢ ({(J, v)} : Set (InfoWindow Y U N × U))) :=
    hA.prod (measurableSet_singleton (J, v))
  have hm_sum : Measurable fun x' : X ↦
      ∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0 := by
    refine Finset.measurable_sum Finset.univ fun y' _ ↦ ?_
    split_ifs
    · exact m.obsKernel.measurable_coe (measurableSet_singleton y')
    · exact measurable_const
  rw [augExplorationKernel_apply m σ N (x, I, u) hS]
  dsimp only
  have hcongr : (fun x' : X ↦ ∑ y' : Y, m.obsKernel x' {y'} * ∑ u' : U, ENNReal.ofReal (σ u') *
      (A ×ˢ ({(J, v)} : Set (InfoWindow Y U N × U))).indicator 1
        (x', shiftInfoWindow I u y', u')) =
      fun x' : X ↦ ENNReal.ofReal (σ v) *
        A.indicator (fun z ↦ ∑ y' : Y, if shiftInfoWindow I u y' = J then
          m.obsKernel z {y'} else 0) x' := by
    ext x'
    by_cases hx' : x' ∈ A
    · simp only [Set.indicator_of_mem hx']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      by_cases hy : shiftInfoWindow I u y' = J
      · simp only [hy, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · have hmem : (x', J, v) ∈ A ×ˢ ({(J, v)} : Set (InfoWindow Y U N × U)) :=
            ⟨hx', by simp⟩
          simp [Set.indicator_of_mem hmem, mul_comm]
        · intro u' _ hu'; simp [hu']
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · simp [hy]
    · simp [hx']
  rw [hcongr, lintegral_const_mul _ (hm_sum.indicator hA), lintegral_indicator hA]

lemma augExplorationKernel_map_fst [Finite Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) {σ : U → ℝ} (hσ₀ : ∀ u, 0 ≤ σ u) (hσ₁ : ∑ u, σ u = 1)
    (N : ℕ) (s : AugState X Y U N) :
    (augExplorationKernel m σ N s).map Prod.fst = actionKernel m s.2.2 s.1 := by
  have := Fintype.ofFinite Y
  ext A hA
  rw [Measure.map_apply measurable_fst hA, augExplorationKernel_apply m σ N s
    (measurable_fst hA)]
  have hsum_u : ∑ u' : U, ENNReal.ofReal (σ u') = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u' _ ↦ hσ₀ u'), hσ₁, ENNReal.ofReal_one]
  have hcongr : (fun x' : X ↦ ∑ y' : Y, m.obsKernel x' {y'} * ∑ u' : U, ENNReal.ofReal (σ u') *
      (Prod.fst ⁻¹' A).indicator 1 (x', shiftInfoWindow s.2.1 s.2.2 y', u')) =
      A.indicator 1 := by
    ext x'
    by_cases hx' : x' ∈ A
    · have hobs : ∑ y' : Y, m.obsKernel x' {y'} = 1 := by
        have huniv : (⋃ y' ∈ (Finset.univ : Finset Y), ({y'} : Set Y)) = Set.univ := by
          ext y; simp
        rw [← measure_biUnion_finset (fun y _ y' _ hy ↦ disjoint_singleton.mpr hy)
          (fun y _ ↦ measurableSet_singleton y), huniv, measure_univ]
      simp [hx', hsum_u, hobs]
    · simp [hx']
  rw [hcongr, lintegral_indicator_one hA]

lemma augExplorationKernel_map_stateAct [Finite Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U) (σ : U → ℝ)
    (N : ℕ) (s : AugState X Y U N) :
    (augExplorationKernel m σ N s).map (fun s' ↦ (s'.1, s'.2.2)) =
      (actionKernel m s.2.2 s.1).prod (explorationActionMeasure σ) := by
  classical
  have := Fintype.ofFinite Y
  have : IsFiniteMeasure (explorationActionMeasure σ) :=
    isFiniteMeasure_explorationActionMeasure σ
  refine (Measure.prod_eq fun A T hA hT ↦ ?_).symm
  let proj : AugState X Y U N → X × U := fun s' ↦ (s'.1, s'.2.2)
  have hmap_meas : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hmap_meas (hA.prod hT),
    augExplorationKernel_apply m σ N s ((hA.prod hT).preimage hmap_meas)]
  have hsum_obs : ∀ x' : X, ∑ y' : Y, m.obsKernel x' {y'} = 1 := fun x' ↦ by
    have huniv : (⋃ y' ∈ (Finset.univ : Finset Y), ({y'} : Set Y)) = Set.univ := by
      ext y; simp
    rw [← measure_biUnion_finset (fun y _ y' _ hy ↦ disjoint_singleton.mpr hy)
      (fun y _ ↦ measurableSet_singleton y), huniv, measure_univ]
  have hT_meas : explorationActionMeasure σ T = ∑ u' : U, if u' ∈ T then ENNReal.ofReal (σ u')
      else 0 := by
    rw [explorationActionMeasure_def, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    by_cases hu' : u' ∈ T <;> simp [hu']
  have hcongr : (fun x' : X ↦ ∑ y' : Y, m.obsKernel x' {y'} * ∑ u' : U, ENNReal.ofReal (σ u') *
      (proj ⁻¹' (A ×ˢ T)).indicator 1 (x', shiftInfoWindow s.2.1 s.2.2 y', u')) =
      fun x' : X ↦ A.indicator (fun _ ↦ explorationActionMeasure σ T) x' := by
    ext x'
    by_cases hx' : x' ∈ A
    · simp only [Set.indicator_of_mem hx', hT_meas]
      have hinner : ∀ y' : Y, (∑ u' : U, ENNReal.ofReal (σ u') *
          (proj ⁻¹' (A ×ˢ T)).indicator 1 (x', shiftInfoWindow s.2.1 s.2.2 y', u')) =
          ∑ u' : U, if u' ∈ T then ENNReal.ofReal (σ u') else 0 := fun y' ↦ by
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        by_cases hu' : u' ∈ T
        · have hmem : (x', shiftInfoWindow s.2.1 s.2.2 y', u') ∈ proj ⁻¹' (A ×ˢ T) := ⟨hx', hu'⟩
          simp [Set.indicator_of_mem hmem, hu']
        · have hnmem : (x', shiftInfoWindow s.2.1 s.2.2 y', u') ∉ proj ⁻¹' (A ×ˢ T) := by
            simp [proj, hu']
          simp [Set.indicator_of_notMem hnmem, hu']
      simp_rw [hinner, ← Finset.sum_mul, hsum_obs x', one_mul]
    · simp [proj, hx']
  rw [hcongr, lintegral_indicator_const hA, mul_comm]

end AugKernel

/-! ### Window Prepending, Exact Invariant Measure, and Slice Marginal Identities -/

section InvariantMeasure

variable {X Y U : Type*}

/-- Prepends initial observation `y₀` and action `u₀` to a length-`k` window to form a
length-`(k + 1)` window. -/
def prependInfoWindow {k : ℕ} (y₀ : Y) (u₀ : U) (I : InfoWindow Y U k) :
    InfoWindow Y U (k + 1) :=
  (Fin.cons y₀ I.1, Fin.cons u₀ I.2)

/-- Drops the oldest observation and action from a length-`(k + 1)` window. -/
def tailInfoWindow {k : ℕ} (I : InfoWindow Y U (k + 1)) : InfoWindow Y U k :=
  (Fin.tail I.1, Fin.tail I.2)

@[simp] lemma tailInfoWindow_prependInfoWindow {k : ℕ} (y₀ : Y) (u₀ : U)
    (I : InfoWindow Y U k) :
    tailInfoWindow (prependInfoWindow y₀ u₀ I) = I :=
  Prod.ext (funext fun i ↦ @Fin.cons_succ _ (fun _ ↦ Y) y₀ I.1 i)
    (funext fun j ↦ @Fin.cons_succ _ (fun _ ↦ U) u₀ I.2 j)

@[simp] lemma prependInfoWindow_tailInfoWindow {k : ℕ} (I : InfoWindow Y U (k + 1)) :
    prependInfoWindow (I.1 0) (I.2 0) (tailInfoWindow I) = I :=
  Prod.ext (Fin.cons_self_tail I.1) (Fin.cons_self_tail I.2)

private def prependInfoWindowEquiv (Y U : Type*) (k : ℕ) :
    (Y × U × InfoWindow Y U k) ≃ InfoWindow Y U (k + 1) where
  toFun p := prependInfoWindow p.1 p.2.1 p.2.2
  invFun I := (I.1 0, I.2 0, tailInfoWindow I)
  left_inv p := by
    rcases p with ⟨y₀, u₀, I⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact tailInfoWindow_prependInfoWindow y₀ u₀ I
  right_inv I := prependInfoWindow_tailInfoWindow I

private lemma initInfoWindow_prependInfoWindow_zero (y₀ : Y) (u₀ : U) (I : InfoWindow Y U 0) :
    initInfoWindow (prependInfoWindow y₀ u₀ I) = (fun _ ↦ y₀, Fin.elim0) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ Fin.elim0 j)
  rw [Fin.fin_one_eq_zero i]
  rfl

private lemma initInfoWindow_fst {k : ℕ} (I : InfoWindow Y U (k + 1)) (i : Fin (k + 1)) :
    (initInfoWindow I).1 i = I.1 i.castSucc := rfl

private lemma initInfoWindow_snd {k : ℕ} (I : InfoWindow Y U (k + 1)) (j : Fin k) :
    (initInfoWindow I).2 j = I.2 j.castSucc := rfl

private lemma shiftInfoWindow_fst {k : ℕ} (I : InfoWindow Y U k) (u : U) (y' : Y)
    (i : Fin (k + 1)) :
    (shiftInfoWindow I u y').1 i =
      if h : i.val < k then I.1 ⟨i.val + 1, Nat.succ_lt_succ h⟩ else y' := rfl

private lemma shiftInfoWindow_snd {k : ℕ} (I : InfoWindow Y U k) (u : U) (y' : Y)
    (j : Fin k) :
    (shiftInfoWindow I u y').2 j =
      if h : j.val + 1 < k then I.2 ⟨j.val + 1, h⟩ else u := rfl

private lemma initInfoWindow_prependInfoWindow_succ {k : ℕ} (y₀ : Y) (u₀ : U)
    (I : InfoWindow Y U (k + 1)) :
    initInfoWindow (prependInfoWindow y₀ u₀ I) =
      prependInfoWindow y₀ u₀ (initInfoWindow I) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · refine Fin.cases rfl (fun i' ↦ ?_) i
    rw [initInfoWindow_fst]
    dsimp only [prependInfoWindow]
    rw [Fin.castSucc_succ, @Fin.cons_succ (k + 2) (fun _ ↦ Y),
      @Fin.cons_succ (k + 1) (fun _ ↦ Y), initInfoWindow_fst]
  · refine Fin.cases rfl (fun j' ↦ ?_) j
    rw [initInfoWindow_snd]
    dsimp only [prependInfoWindow]
    rw [Fin.castSucc_succ, @Fin.cons_succ (k + 1) (fun _ ↦ U),
      @Fin.cons_succ k (fun _ ↦ U), initInfoWindow_snd]

private lemma prependInfoWindow_act_last_zero (y₀ : Y) (u₀ : U) (I : InfoWindow Y U 0) :
    (prependInfoWindow y₀ u₀ I).2 (Fin.last 0) = u₀ := rfl

private lemma prependInfoWindow_obs_last_zero (y₀ : Y) (u₀ : U) (I : InfoWindow Y U 0) :
    (prependInfoWindow y₀ u₀ I).1 (Fin.last 1) = I.1 0 := rfl

private lemma prependInfoWindow_act_last_succ {k : ℕ} (y₀ : Y) (u₀ : U)
    (I : InfoWindow Y U (k + 1)) :
    (prependInfoWindow y₀ u₀ I).2 (Fin.last (k + 1)) = I.2 (Fin.last k) := by
  have hs : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
  dsimp only [prependInfoWindow]
  rw [← hs]
  exact @Fin.cons_succ (k + 1) (fun _ ↦ U) u₀ I.2 (Fin.last k)

private lemma prependInfoWindow_obs_last_succ {k : ℕ} (y₀ : Y) (u₀ : U)
    (I : InfoWindow Y U (k + 1)) :
    (prependInfoWindow y₀ u₀ I).1 (Fin.last (k + 2)) = I.1 (Fin.last (k + 1)) := by
  have hs : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.ext rfl
  dsimp only [prependInfoWindow]
  rw [← hs]
  exact @Fin.cons_succ (k + 2) (fun _ ↦ Y) y₀ I.1 (Fin.last (k + 1))

private lemma shiftInfoWindow_eq_iff_zero (I J : InfoWindow Y U 0) (u : U) (y' : Y) :
    shiftInfoWindow I u y' = J ↔ y' = J.1 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun W : InfoWindow Y U 0 ↦ W.1 0) h
    rw [shiftInfoWindow_fst] at h0
    simpa using h0
  · intro hy
    subst hy
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ Fin.elim0 j)
    rw [Fin.fin_one_eq_zero i, shiftInfoWindow_fst]
    simp

private lemma shiftInfoWindow_eq_iff_succ {k : ℕ} (I J : InfoWindow Y U (k + 1)) (u : U)
    (y' : Y) :
    shiftInfoWindow I u y' = J ↔
      tailInfoWindow I = initInfoWindow J ∧
        u = J.2 (Fin.last k) ∧ y' = J.1 (Fin.last (k + 1)) := by
  constructor
  · intro h
    subst h
    refine ⟨Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_),
      (shiftInfoWindow_act_last I u y').symm, (shiftInfoWindow_obs_last I u y').symm⟩
    · dsimp only [tailInfoWindow, Fin.tail]
      rw [initInfoWindow_fst, shiftInfoWindow_fst]
      rw [dite_eq_left (by simpa using i.isLt)]
      rfl
    · dsimp only [tailInfoWindow, Fin.tail]
      rw [initInfoWindow_snd, shiftInfoWindow_snd]
      rw [dite_eq_left (by simp)]
      rfl
  · rintro ⟨htail, hu, hy⟩
    subst hu hy
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · refine Fin.lastCases ?_ (fun i' : Fin (k + 1) ↦ ?_) i
      · exact shiftInfoWindow_obs_last I _ _
      · rw [shiftInfoWindow_fst]
        rw [dite_eq_left (by simpa using i'.isLt)]
        exact congrArg (fun W : InfoWindow Y U k ↦ W.1 i') htail
    · refine Fin.lastCases ?_ (fun j' : Fin k ↦ ?_) j
      · exact shiftInfoWindow_act_last I _ _
      · rw [shiftInfoWindow_snd]
        rw [dite_eq_left (by simp)]
        exact congrArg (fun W : InfoWindow Y U k ↦ W.2 j') htail

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Unnormalized conditional state measure
$\mu \mapsto \mathbb{P}_\sigma^\mu(X_k \in \cdot, I_k^k = I)$ along an observation-action
window `I` under stationary exploration weights `σ`. -/
noncomputable def windowStepOp [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (σ : U → ℝ) (μ : Measure X) :
    ∀ k : ℕ, InfoWindow Y U k → Measure X
  | 0, I => μ.withDensity (fun x ↦ m.obsKernel x {I.1 0})
  | k + 1, I =>
      ENNReal.ofReal (σ (I.2 (Fin.last k))) •
        ((actionKernel m (I.2 (Fin.last k)) ∘ₘ
          windowStepOp m σ μ k (initInfoWindow I)).withDensity
            (fun x ↦ m.obsKernel x {I.1 (Fin.last (k + 1))}))

lemma windowStepOp_zero [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (σ : U → ℝ) (μ : Measure X) (I : InfoWindow Y U 0) :
    windowStepOp m σ μ 0 I = μ.withDensity (fun x ↦ m.obsKernel x {I.1 0}) := by
  conv_lhs => unfold windowStepOp

lemma windowStepOp_succ [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (σ : U → ℝ) (μ : Measure X) {k : ℕ}
    (I : InfoWindow Y U (k + 1)) :
    windowStepOp m σ μ (k + 1) I =
      ENNReal.ofReal (σ (I.2 (Fin.last k))) •
        ((actionKernel m (I.2 (Fin.last k)) ∘ₘ
          windowStepOp m σ μ k (initInfoWindow I)).withDensity
            (fun x ↦ m.obsKernel x {I.1 (Fin.last (k + 1))})) := by
  conv_lhs => unfold windowStepOp

private lemma withDensity_finsetSum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∑ i ∈ s, μ i).withDensity f = ∑ i ∈ s, (μ i).withDensity f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, withDensity_add_measure, ih]

private lemma bind_finsetSum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) (κ : Kernel α β) :
    κ ∘ₘ (∑ i ∈ s, μ i) = ∑ i ∈ s, κ ∘ₘ μ i := by
  classical
  ext A hA
  rw [Measure.bind_apply hA κ.measurable.aemeasurable, FunLike.coe_sum, Finset.sum_apply,
    lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.bind_apply hA κ.measurable.aemeasurable).symm

private lemma sum_windowStepOp_zero [Fintype Y] [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (σ : U → ℝ) (μ : Measure X) :
    ∑ I : InfoWindow Y U 0, windowStepOp m σ μ 0 I = μ := by
  let e : InfoWindow Y U 0 ≃ Y :=
    { toFun := fun I ↦ I.1 0
      invFun := fun y₀ ↦ (fun _ ↦ y₀, Fin.elim0)
      left_inv := fun I ↦ Prod.ext (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])
        (funext fun j ↦ Fin.elim0 j)
      right_inv := fun _ ↦ rfl }
  have hbij : ∑ I : InfoWindow Y U 0, windowStepOp m σ μ 0 I =
      ∑ y₀ : Y, μ.withDensity (fun x ↦ m.obsKernel x {y₀}) :=
    Fintype.sum_equiv e
      (fun I ↦ windowStepOp m σ μ 0 I) (fun y₀ ↦ μ.withDensity (fun x ↦ m.obsKernel x {y₀}))
      fun I ↦ by rw [windowStepOp_zero]; rfl
  rw [hbij]
  ext A hA
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  rw [← lintegral_finsetSum _ fun y₀ _ ↦
    (m.obsKernel.measurable_coe (measurableSet_singleton y₀)).indicator hA]
  have hsum1 : (fun x : X ↦ ∑ y₀ : Y, A.indicator (fun z ↦ m.obsKernel z {y₀}) x) =
      A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Pi.one_apply]
      have huniv : (⋃ b ∈ (Finset.univ : Finset Y), ({b} : Set Y)) = Set.univ := by
        ext y; simp
      rw [← measure_biUnion_finset (fun y _ y' _ hy ↦ disjoint_singleton.mpr hy)
        (fun y _ ↦ measurableSet_singleton y), huniv, measure_univ]
    · simp [hx]
  rw [hsum1, lintegral_indicator_one hA]

private lemma sum_smul_actionKernel_eq_explorationStep [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (z : BeliefSpace X) :
    ∑ u : U, ENNReal.ofReal (σ u) • (actionKernel m u ∘ₘ (z : Measure X)) =
      explorationStep m σ z := by
  rw [explorationStep_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [beliefStep_coe]

/-- Marginalizing the prepended observation and action at the oldest end of a window recovers
the preceding `windowStepOp` measure whenever `z` is invariant under `explorationStep m σ`. -/
theorem windowStepOp_prepend [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) {σ : U → ℝ} {z : BeliefSpace X}
    (hz : explorationStep m σ z = (z : Measure X)) :
    ∀ (k : ℕ) (I : InfoWindow Y U k),
      ∑ y₀ : Y, ∑ u₀ : U,
        windowStepOp m σ (z : Measure X) (k + 1) (prependInfoWindow y₀ u₀ I) =
          windowStepOp m σ (z : Measure X) k I
  | 0, I => by
      have hterm : ∀ (y₀ : Y) (u₀ : U),
          windowStepOp m σ (z : Measure X) 1 (prependInfoWindow y₀ u₀ I) =
            (ENNReal.ofReal (σ u₀) • (actionKernel m u₀ ∘ₘ
              windowStepOp m σ (z : Measure X) 0 (fun _ ↦ y₀, Fin.elim0))).withDensity
              (fun x ↦ m.obsKernel x {I.1 0}) := fun y₀ u₀ ↦ by
        rw [windowStepOp_succ, prependInfoWindow_act_last_zero, prependInfoWindow_obs_last_zero,
          initInfoWindow_prependInfoWindow_zero, withDensity_smul_measure]
      simp_rw [hterm, ← withDensity_finsetSum_measure]
      rw [Finset.sum_comm]
      have hinner : ∀ u₀ : U,
          ∑ y₀ : Y, ENNReal.ofReal (σ u₀) • (actionKernel m u₀ ∘ₘ
            windowStepOp m σ (z : Measure X) 0 (fun _ ↦ y₀, Fin.elim0)) =
            ENNReal.ofReal (σ u₀) • (actionKernel m u₀ ∘ₘ (z : Measure X)) := fun u₀ ↦ by
        rw [← Finset.smul_sum, ← bind_finsetSum_measure]
        let e : InfoWindow Y U 0 ≃ Y :=
          { toFun := fun J ↦ J.1 0
            invFun := fun y₀ ↦ (fun _ ↦ y₀, Fin.elim0)
            left_inv := fun J ↦ Prod.ext (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])
              (funext fun j ↦ Fin.elim0 j)
            right_inv := fun _ ↦ rfl }
        have hsum_y : ∑ y₀ : Y,
            windowStepOp m σ (z : Measure X) 0 (fun _ ↦ y₀, Fin.elim0) = (z : Measure X) := by
          have h0 : ∑ J : InfoWindow Y U 0, windowStepOp m σ (z : Measure X) 0 J =
              (z : Measure X) := by
            convert sum_windowStepOp_zero m σ (z : Measure X)
          conv_rhs => rw [← h0]
          exact (Fintype.sum_equiv e
            (fun J ↦ windowStepOp m σ (z : Measure X) 0 J)
            (fun y₀ ↦ windowStepOp m σ (z : Measure X) 0 (fun _ ↦ y₀, Fin.elim0))
            fun J ↦ by rw [windowStepOp_zero]; rfl).symm
        rw [hsum_y]
      simp_rw [hinner, sum_smul_actionKernel_eq_explorationStep, hz, windowStepOp_zero]
  | k + 1, I => by
      have hterm : ∀ (y₀ : Y) (u₀ : U),
          windowStepOp m σ (z : Measure X) (k + 2) (prependInfoWindow y₀ u₀ I) =
            ENNReal.ofReal (σ (I.2 (Fin.last k))) •
              ((actionKernel m (I.2 (Fin.last k)) ∘ₘ
                windowStepOp m σ (z : Measure X) (k + 1)
                  (prependInfoWindow y₀ u₀ (initInfoWindow I))).withDensity
                (fun x ↦ m.obsKernel x {I.1 (Fin.last (k + 1))})) := fun y₀ u₀ ↦ by
        rw [windowStepOp_succ, prependInfoWindow_act_last_succ, prependInfoWindow_obs_last_succ,
          initInfoWindow_prependInfoWindow_succ]
      simp_rw [hterm, ← Finset.smul_sum, ← withDensity_finsetSum_measure, ← bind_finsetSum_measure,
        windowStepOp_prepend m hz k (initInfoWindow I), windowStepOp_succ]

theorem sum_windowStepOp [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) {σ : U → ℝ} {z : BeliefSpace X}
    (hz : explorationStep m σ z = (z : Measure X)) :
    ∀ N : ℕ, ∑ I : InfoWindow Y U N, windowStepOp m σ (z : Measure X) N I = (z : Measure X)
  | 0 => by convert sum_windowStepOp_zero m σ (z : Measure X)
  | N + 1 => by
      have heq : (∑ I : InfoWindow Y U (N + 1), windowStepOp m σ (z : Measure X) (N + 1) I) =
          ∑ p : Y × U × InfoWindow Y U N,
            windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow p.1 p.2.1 p.2.2) :=
        (Fintype.sum_equiv (prependInfoWindowEquiv Y U N)
          (fun p ↦ windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow p.1 p.2.1 p.2.2))
          (fun I ↦ windowStepOp m σ (z : Measure X) (N + 1) I) fun _ ↦ rfl).symm
      have hprod : (∑ p : Y × U × InfoWindow Y U N,
            windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow p.1 p.2.1 p.2.2)) =
          ∑ y₀ : Y, ∑ u₀ : U, ∑ I : InfoWindow Y U N,
            windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow y₀ u₀ I) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y₀ _ ↦ Fintype.sum_prod_type _
      have hcomm : (∑ y₀ : Y, ∑ u₀ : U, ∑ I : InfoWindow Y U N,
            windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow y₀ u₀ I)) =
          ∑ I : InfoWindow Y U N, ∑ y₀ : Y, ∑ u₀ : U,
            windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow y₀ u₀ I) := by
        have hinner : ∀ y₀ : Y, (∑ u₀ : U, ∑ I : InfoWindow Y U N,
              windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow y₀ u₀ I)) =
            ∑ I : InfoWindow Y U N, ∑ u₀ : U,
              windowStepOp m σ (z : Measure X) (N + 1) (prependInfoWindow y₀ u₀ I) :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [heq, hprod, hcomm]
      simp_rw [windowStepOp_prepend m hz N]
      exact sum_windowStepOp m hz N

lemma initObsProb_pos_of_obs_pos [MeasurableSingletonClass Y] (m : POMDPModel X Y U)
    (hobs : ∀ (x : X) (y : Y), 0 < obsLikelihood m y x)
    (z : BeliefSpace X) (y : Y) : 0 < initObsProb m z y := by
  rw [initObsProb_def, measureEval_apply,
    integral_pos_iff_support_of_nonneg (obsLikelihood_nonneg m y) (integrable_obsLikelihood m z y)]
  have hsupp : Function.support (obsLikelihood m y) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hobs x y).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

lemma obsProb_pos_of_obs_pos [MeasurableSingletonClass Y] (m : POMDPModel X Y U)
    (hobs : ∀ (x : X) (y : Y), 0 < obsLikelihood m y x)
    (z : BeliefSpace X) (u : U) (y : Y) : 0 < obsProb m z u y :=
  initObsProb_pos_of_obs_pos m hobs (beliefStep m z u) y

/-- Joint observation-action scalar weight $w_N(z, \sigma, I) > 0$ decomposing
`windowStepOp` as `ENNReal.ofReal (windowWeight ...) • (windowBelief m z I : Measure X)`. -/
noncomputable def windowWeight [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (σ : U → ℝ) :
    ∀ k : ℕ, InfoWindow Y U k → ℝ
  | 0, I => initObsProb m z (I.1 0)
  | k + 1, I =>
      σ (I.2 (Fin.last k)) * windowWeight m z σ k (initInfoWindow I) *
        obsProb m (windowBelief m z (initInfoWindow I))
          (I.2 (Fin.last k)) (I.1 (Fin.last (k + 1)))

lemma windowWeight_pos [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) {σ : U → ℝ}
    (hσ : ∀ u : U, 0 < σ u) (hobs : ∀ (x : X) (y : Y), 0 < obsLikelihood m y x) :
    ∀ (k : ℕ) (I : InfoWindow Y U k), 0 < windowWeight m z σ k I
  | 0, I => initObsProb_pos_of_obs_pos m hobs z (I.1 0)
  | k + 1, I => by
      dsimp only [windowWeight]
      exact mul_pos (mul_pos (hσ _) (windowWeight_pos m z hσ hobs k (initInfoWindow I)))
        (obsProb_pos_of_obs_pos m hobs _ _ _)

private lemma withDensity_obsKernel_eq_smul_bayesFilter0 [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (y : Y) (hpos : 0 < initObsProb m z y) :
    (z : Measure X).withDensity (fun x ↦ m.obsKernel x {y}) =
      ENNReal.ofReal (initObsProb m z y) • ((bayesFilter0 m z y : BeliefSpace X) : Measure X) := by
  rw [bayesFilter0_coe_of_pos hpos, boltzmannGibbs_of_pos hpos, ← initObsProb_def, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_smul]
  congr 1
  ext x
  rw [obsLikelihood_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Under strict observation positivity, `windowStepOp m σ z k I` is strictly proportional to the
normalized posterior belief `windowBelief m z I` with positive factor `windowWeight m z σ k I`. -/
theorem windowStepOp_eq_smul_windowBelief [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) {σ : U → ℝ}
    (hσ : ∀ u : U, 0 < σ u) (hobs : ∀ (x : X) (y : Y), 0 < obsLikelihood m y x) :
    ∀ (k : ℕ) (I : InfoWindow Y U k),
      windowStepOp m σ (z : Measure X) k I =
        ENNReal.ofReal (windowWeight m z σ k I) •
          ((windowBelief m z I : BeliefSpace X) : Measure X)
  | 0, I => by
      rw [windowStepOp_zero, windowBelief_zero, windowWeight]
      exact withDensity_obsKernel_eq_smul_bayesFilter0 m z (I.1 0)
        (initObsProb_pos_of_obs_pos m hobs z (I.1 0))
  | k + 1, I => by
      have ih := windowStepOp_eq_smul_windowBelief m z hσ hobs k (initInfoWindow I)
      have hw_nn : 0 ≤ windowWeight m z σ k (initInfoWindow I) :=
        (windowWeight_pos m z hσ hobs k (initInfoWindow I)).le
      have hσ_nn : 0 ≤ σ (I.2 (Fin.last k)) := (hσ _).le
      have hobs_pos : 0 < obsProb m (windowBelief m z (initInfoWindow I))
          (I.2 (Fin.last k)) (I.1 (Fin.last (k + 1))) :=
        obsProb_pos_of_obs_pos m hobs _ _ _
      rw [windowStepOp_succ, ih,
        Measure.bind_smul _ _ (actionKernel m (I.2 (Fin.last k))).measurable.aemeasurable,
        ← beliefStep_coe, withDensity_smul_measure,
        withDensity_obsKernel_eq_smul_bayesFilter0 m
          (beliefStep m (windowBelief m z (initInfoWindow I)) (I.2 (Fin.last k)))
          (I.1 (Fin.last (k + 1))) hobs_pos,
        ← bayesFilter_def, ← windowBelief_succ, smul_smul, smul_smul]
      congr 1
      rw [← ENNReal.ofReal_mul hσ_nn, ← ENNReal.ofReal_mul (mul_nonneg hσ_nn hw_nn)]
      congr 1

/-- Stationary invariant probability measure $\Pi^*$ on `AugState X Y U N` of the exploration
augmented Markov chain under `QLearningExplorationAssump`. -/
noncomputable def augInvariantMeasure [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    Measure (AugState X Y U N) :=
  ∑ p : InfoWindow Y U N × U,
    (ENNReal.ofReal (h.sigma p.2) •
      windowStepOp m h.sigma (h.invariantMeasure : Measure X) N p.1).map (fun x ↦ (x, p))

lemma augInvariantMeasure_def [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    augInvariantMeasure m h N =
      ∑ p : InfoWindow Y U N × U,
        (ENNReal.ofReal (h.sigma p.2) •
          windowStepOp m h.sigma (h.invariantMeasure : Measure X) N p.1).map (fun x ↦ (x, p)) := by
  unfold augInvariantMeasure
  rfl

private lemma measurable_prodMk_const_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (b : β) : Measurable (fun a : α ↦ (a, b)) :=
  measurable_id.prodMk measurable_const

lemma augInvariantMeasure_map_fst [Fintype Y] [MeasurableSingletonClass Y] [Fintype U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    (augInvariantMeasure m h N).map Prod.fst = (h.invariantMeasure : Measure X) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, augInvariantMeasure_def, FunLike.coe_sum,
    Finset.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ (I : InfoWindow Y U N) (u : U),
      ((ENNReal.ofReal (h.sigma u) •
          windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I).map (fun x ↦ (x, (I, u))))
        (Prod.fst ⁻¹' A) =
        ENNReal.ofReal (h.sigma u) *
          windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I A := fun I u ↦ by
    rw [Measure.map_apply (measurable_prodMk_const_right (I, u)) (measurable_fst hA)]
    rfl
  simp_rw [hterm, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ (h.sigma_pos u).le), h.sum_sigma,
    ENNReal.ofReal_one, one_mul]
  have hsum_op := congrArg (· A) (sum_windowStepOp m h.invariantMeasure_spec N)
  rw [FunLike.coe_sum, Finset.sum_apply] at hsum_op
  exact hsum_op

lemma isProbabilityMeasure_augInvariantMeasure [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    IsProbabilityMeasure (augInvariantMeasure m h N) where
  measure_univ := by
    have hfst := congrArg (· Set.univ) (augInvariantMeasure_map_fst m h N)
    have huniv : (h.invariantMeasure : Measure X) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, huniv] at hfst
    exact hfst

lemma augInvariantMeasure_map_stateAct [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    (augInvariantMeasure m h N).map (fun s ↦ (s.1, s.2.2)) =
      (h.invariantMeasure : Measure X).prod (explorationActionMeasure h.sigma) := by
  classical
  have : IsProbabilityMeasure (augInvariantMeasure m h N) :=
    isProbabilityMeasure_augInvariantMeasure m h N
  have : IsFiniteMeasure (explorationActionMeasure h.sigma) :=
    isFiniteMeasure_explorationActionMeasure h.sigma
  let proj : AugState X Y U N → X × U := fun s ↦ (s.1, s.2.2)
  have hmap_meas : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine (Measure.prod_eq fun A T hA hT ↦ ?_).symm
  rw [Measure.map_apply hmap_meas (hA.prod hT), augInvariantMeasure_def, FunLike.coe_sum,
    Finset.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ (I : InfoWindow Y U N) (u : U),
      ((ENNReal.ofReal (h.sigma u) •
          windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I).map (fun x ↦ (x, (I, u))))
        (proj ⁻¹' (A ×ˢ T)) =
        (if u ∈ T then ENNReal.ofReal (h.sigma u) else 0) *
          windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I A := fun I u ↦ by
    rw [Measure.map_apply (measurable_prodMk_const_right (I, u))
      ((hA.prod hT).preimage hmap_meas)]
    by_cases hu : u ∈ T
    · simp only [hu, ↓reduceIte]
      have hpre : (fun x : X ↦ (x, (I, u))) ⁻¹' (proj ⁻¹' (A ×ˢ T)) = A := by
        ext x; simp [proj, hu]
      rw [hpre, smul_apply, smul_eq_mul]
    · simp only [hu, ↓reduceIte, zero_mul]
      have hpre : (fun x : X ↦ (x, (I, u))) ⁻¹' (proj ⁻¹' (A ×ˢ T)) = ∅ := by
        ext x; simp [proj, hu]
      rw [hpre, measure_empty]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum_op := congrArg (· A) (sum_windowStepOp m h.invariantMeasure_spec N)
  rw [FunLike.coe_sum, Finset.sum_apply] at hsum_op
  rw [hsum_op, ← Finset.sum_mul, mul_comm]
  congr 1
  rw [explorationActionMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ T <;> simp [hu]

lemma augInvariantMeasure_slice_apply [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ)
    {A : Set X} (hA : MeasurableSet A) (I : InfoWindow Y U N) (u : U) :
    augInvariantMeasure m h N (A ×ˢ {(I, u)}) =
      ENNReal.ofReal (h.sigma u) *
        windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I A := by
  rw [augInvariantMeasure_def, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single (I, u)]
  · rw [Measure.map_apply (measurable_prodMk_const_right (I, u))
      (hA.prod (measurableSet_singleton (I, u)))]
    have hpre : (fun x : X ↦ (x, (I, u))) ⁻¹' (A ×ˢ ({(I, u)} : Set _)) = A := by
      ext x; simp
    rw [hpre, smul_apply, smul_eq_mul]
  · intro p _ hp
    rw [Measure.map_apply (measurable_prodMk_const_right p)
      (hA.prod (measurableSet_singleton (I, u)))]
    have hpre : (fun x : X ↦ (x, p)) ⁻¹' (A ×ˢ ({(I, u)} : Set _)) = ∅ := by
      ext x; simp [hp]
    rw [hpre, measure_empty]
  · intro hmem; exact absurd (Finset.mem_univ (I, u)) hmem

lemma augInvariantMeasure_slice_pos [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ)
    (I : InfoWindow Y U N) (u : U) :
    0 < augInvariantMeasure m h N (Set.univ ×ˢ {(I, u)}) := by
  rw [augInvariantMeasure_slice_apply m h N .univ I u,
    windowStepOp_eq_smul_windowBelief m h.invariantMeasure h.sigma_pos h.obs_pos,
    smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (h.sigma_pos u)).ne'
    (ENNReal.ofReal_pos.mpr
      (windowWeight_pos m h.invariantMeasure h.sigma_pos h.obs_pos N I)).ne'

private lemma measure_ext_fst_singleton {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure (X × α)}
    (h : ∀ (A : Set X) (a : α), MeasurableSet A → μ (A ×ˢ {a}) = ν (A ×ˢ {a})) :
    μ = ν := by
  classical
  ext S hS
  have hdecomp : S = ⋃ a : α, ((fun x : X ↦ (x, a)) ⁻¹' S) ×ˢ {a} := by
    ext ⟨x, a⟩
    simp
  have hdisj : Pairwise fun a b : α ↦
      Disjoint (((fun x : X ↦ (x, a)) ⁻¹' S) ×ˢ {a})
        (((fun x : X ↦ (x, b)) ⁻¹' S) ×ˢ {b}) := by
    intro a b hab
    rw [Set.disjoint_iff]
    rintro ⟨x, c⟩ ⟨⟨_, hc₁⟩, ⟨_, hc₂⟩⟩
    exact hab (hc₁.symm.trans hc₂)
  have hmeas : ∀ a : α, MeasurableSet (((fun x : X ↦ (x, a)) ⁻¹' S) ×ˢ ({a} : Set α)) :=
    fun a ↦ (hS.preimage (measurable_prodMk_const_right a)).prod (measurableSet_singleton a)
  rw [hdecomp, measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
  refine tsum_congr fun a ↦ h _ a (hS.preimage (measurable_prodMk_const_right a))

private lemma augInvariantMeasure_lintegral [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ)
    {f : AugState X Y U N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂(augInvariantMeasure m h N) =
      ∑ I : InfoWindow Y U N, ∑ u : U, ENNReal.ofReal (h.sigma u) *
        ∫⁻ x, f (x, (I, u)) ∂(windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I) := by
  rw [augInvariantMeasure_def, lintegral_finsetSum_measure, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [lintegral_map hf (measurable_prodMk_const_right (I, u)), lintegral_smul_measure]
  rfl

/-- Exact invariance of `augInvariantMeasure` under `augExplorationKernel`. -/
theorem augExplorationKernel_invariant [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    (augExplorationKernel m h.sigma N).Invariant (augInvariantMeasure m h N) := by
  classical
  let _ := Classical.decEq Y
  let _ := Classical.decEq U
  rw [ProbabilityTheory.Kernel.Invariant]
  refine measure_ext_fst_singleton fun A p hA ↦ ?_
  rcases p with ⟨J, v⟩
  rw [Measure.bind_apply (hA.prod (measurableSet_singleton (J, v)))
    (augExplorationKernel m h.sigma N).measurable.aemeasurable,
    augInvariantMeasure_lintegral m h N
      ((augExplorationKernel m h.sigma N).measurable_coe
        (hA.prod (measurableSet_singleton (J, v)))),
    augInvariantMeasure_slice_apply m h N hA J v]
  simp_rw [augExplorationKernel_apply_prod_singleton m h.sigma N _ _ J _ v hA]
  have hbind : ∀ (I : InfoWindow Y U N) (u : U),
      (∫⁻ x, ENNReal.ofReal (h.sigma v) * ∫⁻ x' in A,
          (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
          ∂(actionKernel m u x)
        ∂(windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I)) =
      ENNReal.ofReal (h.sigma v) * ∫⁻ x' in A,
          (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
          ∂(actionKernel m u ∘ₘ windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I) := by
    intro I u
    have hg : Measurable fun x' : X ↦
        ∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0 :=
      Finset.measurable_sum Finset.univ fun y' _ ↦ by
        split_ifs
        · exact m.obsKernel.measurable_coe (measurableSet_singleton y')
        · exact measurable_const
    simp_rw [← lintegral_indicator hA]
    rw [lintegral_const_mul _ ((hg.indicator hA).lintegral_kernel (κ := actionKernel m u)),
      ← Measure.lintegral_bind (actionKernel m u).measurable.aemeasurable
        (hg.indicator hA).aemeasurable]
  simp_rw [hbind]
  rw [show (∑ I : InfoWindow Y U N, ∑ u : U,
        ENNReal.ofReal (h.sigma u) * (ENNReal.ofReal (h.sigma v) *
          ∫⁻ x' in A, (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
            ∂(actionKernel m u ∘ₘ
              windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I))) =
      ENNReal.ofReal (h.sigma v) * ∑ I : InfoWindow Y U N, ∑ u : U,
        ENNReal.ofReal (h.sigma u) * ∫⁻ x' in A,
          (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
            ∂(actionKernel m u ∘ₘ
              windowStepOp m h.sigma (h.invariantMeasure : Measure X) N I) by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring]
  congr 1
  cases N with
  | zero =>
      have hsum_y : ∀ (I : InfoWindow Y U 0) (u : U) (x' : X),
          (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0) =
            m.obsKernel x' {J.1 0} := fun I u x' ↦ by
        rw [Finset.sum_eq_single (J.1 0)]
        · simp [(shiftInfoWindow_eq_iff_zero I J u (J.1 0)).mpr rfl]
        · intro y' _ hy'
          simp [shiftInfoWindow_eq_iff_zero, hy']
        · intro hmem; exact absurd (Finset.mem_univ (J.1 0)) hmem
      simp_rw [hsum_y, ← lintegral_indicator hA]
      have hcomm : (∑ I : InfoWindow Y U 0, ∑ u : U,
            ENNReal.ofReal (h.sigma u) * ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {J.1 0}) x'
              ∂(actionKernel m u ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) 0 I)) =
          ∑ u : U, ENNReal.ofReal (h.sigma u) *
            ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {J.1 0}) x'
              ∂(actionKernel m u ∘ₘ (h.invariantMeasure : Measure X)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [← lintegral_finsetSum_measure, ← bind_finsetSum_measure,
          sum_windowStepOp m h.invariantMeasure_spec 0]
      rw [hcomm]
      have hsm : (∑ u : U, ENNReal.ofReal (h.sigma u) *
            ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {J.1 0}) x'
              ∂(actionKernel m u ∘ₘ (h.invariantMeasure : Measure X))) =
          ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {J.1 0}) x'
            ∂(h.invariantMeasure : Measure X) := by
        have hstep := h.invariantMeasure_spec
        rw [← sum_smul_actionKernel_eq_explorationStep] at hstep
        conv_rhs => rw [← hstep]
        rw [lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
      rw [hsm, lintegral_indicator hA, windowStepOp_zero, withDensity_apply _ hA]
  | succ k =>
      let uLast := J.2 (Fin.last k)
      let yLast := J.1 (Fin.last (k + 1))
      have hbij := Fintype.sum_equiv (prependInfoWindowEquiv Y U k)
        (fun p ↦ ∑ u : U, ENNReal.ofReal (h.sigma u) * ∫⁻ x' in A,
          (∑ y' : Y, if shiftInfoWindow (prependInfoWindow p.1 p.2.1 p.2.2) u y' = J then
            m.obsKernel x' {y'} else 0)
            ∂(actionKernel m u ∘ₘ
              windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                (prependInfoWindow p.1 p.2.1 p.2.2)))
        (fun I ↦ ∑ u : U, ENNReal.ofReal (h.sigma u) * ∫⁻ x' in A,
          (∑ y' : Y, if shiftInfoWindow I u y' = J then m.obsKernel x' {y'} else 0)
            ∂(actionKernel m u ∘ₘ
              windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1) I))
        fun _ ↦ rfl
      have hprod : (∑ p : Y × U × InfoWindow Y U k, ∑ u : U, ENNReal.ofReal (h.sigma u) *
            ∫⁻ x' in A,
              (∑ y' : Y, if shiftInfoWindow (prependInfoWindow p.1 p.2.1 p.2.2) u y' = J then
                m.obsKernel x' {y'} else 0)
              ∂(actionKernel m u ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                  (prependInfoWindow p.1 p.2.1 p.2.2))) =
          ∑ y₀ : Y, ∑ u₀ : U, ∑ I' : InfoWindow Y U k, ∑ u : U, ENNReal.ofReal (h.sigma u) *
            ∫⁻ x' in A,
              (∑ y' : Y, if shiftInfoWindow (prependInfoWindow y₀ u₀ I') u y' = J then
                m.obsKernel x' {y'} else 0)
              ∂(actionKernel m u ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                  (prependInfoWindow y₀ u₀ I')) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y₀ _ ↦ Fintype.sum_prod_type _
      rw [← hbij, hprod]
      have hterm : ∀ (y₀ : Y) (u₀ : U) (I' : InfoWindow Y U k),
          (∑ u : U, ENNReal.ofReal (h.sigma u) * ∫⁻ x' in A,
            (∑ y' : Y, if shiftInfoWindow (prependInfoWindow y₀ u₀ I') u y' = J then
              m.obsKernel x' {y'} else 0)
              ∂(actionKernel m u ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                  (prependInfoWindow y₀ u₀ I'))) =
            if I' = initInfoWindow J then
              ENNReal.ofReal (h.sigma uLast) * ∫⁻ x' in A, m.obsKernel x' {yLast}
                ∂(actionKernel m uLast ∘ₘ
                  windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                    (prependInfoWindow y₀ u₀ I'))
            else 0 := by
        intro y₀ u₀ I'
        by_cases hI' : I' = initInfoWindow J
        · simp only [hI', ↓reduceIte]
          rw [Finset.sum_eq_single uLast]
          · congr 1
            refine setLIntegral_congr_fun hA fun x' _ ↦ ?_
            rw [Finset.sum_eq_single yLast]
            · simp [shiftInfoWindow_eq_iff_succ, uLast, yLast]
            · intro y' _ hy'; simp [shiftInfoWindow_eq_iff_succ, yLast, hy']
            · intro hmem; exact absurd (Finset.mem_univ yLast) hmem
          · intro u _ hu
            have h0 : ∀ x' : X, (∑ y' : Y,
                if shiftInfoWindow (prependInfoWindow y₀ u₀ (initInfoWindow J)) u y' = J then
                  m.obsKernel x' {y'} else 0) = 0 := fun x' ↦
              Finset.sum_eq_zero fun y' _ ↦ by
                simp [shiftInfoWindow_eq_iff_succ, uLast, hu]
            simp [h0]
          · intro hmem; exact absurd (Finset.mem_univ uLast) hmem
        · simp only [hI', ↓reduceIte]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have h0 : ∀ x' : X, (∑ y' : Y,
              if shiftInfoWindow (prependInfoWindow y₀ u₀ I') u y' = J then
                m.obsKernel x' {y'} else 0) = 0 := fun x' ↦
            Finset.sum_eq_zero fun y' _ ↦ by
              simp [shiftInfoWindow_eq_iff_succ, hI']
          simp [h0]
      simp_rw [hterm]
      have hcomm : (∑ y₀ : Y, ∑ u₀ : U, ∑ I' : InfoWindow Y U k,
            if I' = initInfoWindow J then
              ENNReal.ofReal (h.sigma uLast) * ∫⁻ x' in A, m.obsKernel x' {yLast}
                ∂(actionKernel m uLast ∘ₘ
                  windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                    (prependInfoWindow y₀ u₀ I'))
            else 0) =
          ∑ I' : InfoWindow Y U k,
            if I' = initInfoWindow J then
              ENNReal.ofReal (h.sigma uLast) * ∑ y₀ : Y, ∑ u₀ : U,
                ∫⁻ x' in A, m.obsKernel x' {yLast}
                  ∂(actionKernel m uLast ∘ₘ
                    windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                      (prependInfoWindow y₀ u₀ I'))
            else 0 := by
        have h1 : ∀ y₀ : Y, (∑ u₀ : U, ∑ I' : InfoWindow Y U k,
              if I' = initInfoWindow J then
                ENNReal.ofReal (h.sigma uLast) * ∫⁻ x' in A, m.obsKernel x' {yLast}
                  ∂(actionKernel m uLast ∘ₘ
                    windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                      (prependInfoWindow y₀ u₀ I'))
              else 0) =
            ∑ I' : InfoWindow Y U k, ∑ u₀ : U,
              if I' = initInfoWindow J then
                ENNReal.ofReal (h.sigma uLast) * ∫⁻ x' in A, m.obsKernel x' {yLast}
                  ∂(actionKernel m uLast ∘ₘ
                    windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                      (prependInfoWindow y₀ u₀ I'))
              else 0 := fun _ ↦ Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I' _ ↦ ?_
        by_cases hI' : I' = initInfoWindow J
        · simp only [hI', ↓reduceIte, Finset.mul_sum]
        · simp [hI']
      rw [hcomm, Finset.sum_eq_single (initInfoWindow J)]
      · simp only [↓reduceIte]
        have hcollapse : (∑ y₀ : Y, ∑ u₀ : U, ∫⁻ x' in A, m.obsKernel x' {yLast}
              ∂(actionKernel m uLast ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                  (prependInfoWindow y₀ u₀ (initInfoWindow J)))) =
            ∫⁻ x' in A, m.obsKernel x' {yLast}
              ∂(actionKernel m uLast ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) k (initInfoWindow J)) := by
          simp_rw [← lintegral_indicator hA]
          have hsum_u₀ : ∀ y₀ : Y,
              (∑ u₀ : U, ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {yLast}) x'
                ∂(actionKernel m uLast ∘ₘ
                  windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                    (prependInfoWindow y₀ u₀ (initInfoWindow J)))) =
              ∫⁻ x', A.indicator (fun z ↦ m.obsKernel z {yLast}) x'
                ∂(∑ u₀ : U, actionKernel m uLast ∘ₘ
                  windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                    (prependInfoWindow y₀ u₀ (initInfoWindow J))) := fun y₀ ↦ by
            rw [lintegral_finsetSum_measure]
          simp_rw [hsum_u₀]
          rw [← lintegral_finsetSum_measure]
          have hflat : (∑ y₀ : Y, ∑ u₀ : U,
              actionKernel m uLast ∘ₘ
                windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                  (prependInfoWindow y₀ u₀ (initInfoWindow J))) =
              actionKernel m uLast ∘ₘ
                (∑ y₀ : Y, ∑ u₀ : U,
                  windowStepOp m h.sigma (h.invariantMeasure : Measure X) (k + 1)
                    (prependInfoWindow y₀ u₀ (initInfoWindow J))) := by
            simp_rw [bind_finsetSum_measure]
          rw [hflat, windowStepOp_prepend m h.invariantMeasure_spec k (initInfoWindow J)]
        rw [hcollapse, windowStepOp_succ, smul_apply, withDensity_apply _ hA, smul_eq_mul]
      · intro I' _ hI'; simp [hI']
      · intro hmem; exact absurd (Finset.mem_univ (initInfoWindow J)) hmem

/-- Slice observation-probability observable on `AugState X Y U N` equal to
`obsProb m (pointBelief s.1) u y'` on `s.2 = (I, u)` and `0` elsewhere. -/
noncomputable def sliceObsProb (m : POMDPModel X Y U) {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) (s : AugState X Y U N) : ℝ := by
  classical
  exact if s.2 = (I, u) then obsProb m (pointBelief s.1) u y' else 0

lemma sliceObsProb_of_eq (m : POMDPModel X Y U) {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) {s : AugState X Y U N}
    (hs : s.2 = (I, u)) :
    sliceObsProb m I u y' s = obsProb m (pointBelief s.1) u y' := by
  unfold sliceObsProb; simp [hs]

lemma sliceObsProb_of_ne (m : POMDPModel X Y U) {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) {s : AugState X Y U N}
    (hs : s.2 ≠ (I, u)) :
    sliceObsProb m I u y' s = 0 := by
  unfold sliceObsProb; simp [hs]

private lemma measurable_obsProb_pointBelief_local [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (u : U) (y' : Y) :
    Measurable fun x : X ↦ obsProb m (pointBelief x) u y' := by
  have heq : (fun x : X ↦ obsProb m (pointBelief x) u y') =
      fun x : X ↦ (∫⁻ x', m.obsKernel x' {y'} ∂(actionKernel m u x)).toReal := by
    ext x
    rw [obsProb_def, initObsProb_def, measureEval_apply, beliefStep_coe, pointBelief_coe,
      Measure.dirac_bind (actionKernel m u).measurable]
    have hnn : ∀ x', 0 ≤ obsLikelihood m y' x' := fun x' ↦ obsLikelihood_nonneg m y' x'
    have hsm : AEStronglyMeasurable (obsLikelihood m y') (actionKernel m u x) :=
      (measurable_obsLikelihood m y').aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hsm]
    congr 1
    refine lintegral_congr fun x' ↦ ?_
    rw [obsLikelihood_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ((Kernel.measurable_coe m.obsKernel (measurableSet_singleton y')).lintegral_kernel
    (κ := actionKernel m u)).ennreal_toReal

lemma integrable_sliceObsProb [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (I : InfoWindow Y U N) (u : U) (y' : Y) :
    Integrable (sliceObsProb m I u y') (augInvariantMeasure m h N) := by
  classical
  have : IsProbabilityMeasure (augInvariantMeasure m h N) :=
    isProbabilityMeasure_augInvariantMeasure m h N
  have hmeas : Measurable (sliceObsProb m I u y') := by
    have hset : MeasurableSet ((Set.univ : Set X) ×ˢ ({(I, u)} : Set (InfoWindow Y U N × U))) :=
      MeasurableSet.univ.prod (measurableSet_singleton (I, u))
    have heq : sliceObsProb m I u y' =
        (Set.univ ×ˢ ({(I, u)} : Set _)).indicator
          (fun s : AugState X Y U N ↦ obsProb m (pointBelief s.1) u y') := by
      ext s
      by_cases hs : s.2 = (I, u) <;> simp [sliceObsProb, hs]
    rw [heq]
    exact ((measurable_obsProb_pointBelief_local m u y').comp measurable_fst).indicator hset
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hs : s.2 = (I, u)
  · simp only [sliceObsProb, hs, ↓reduceIte, abs_of_nonneg (obsProb_nonneg m _ u y')]
    exact (Finset.single_le_sum (fun v _ ↦ obsProb_nonneg m _ u v)
      (Finset.mem_univ y')).trans_eq (sum_obsProb m _ u)
  · simp [sliceObsProb, hs]

private lemma integral_obsProb_pointBelief [MeasurableSingletonClass Y]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U) (y' : Y) :
    ∫ x, obsProb m (pointBelief x) u y' ∂(z : Measure X) = obsProb m z u y' := by
  have hpt : ∀ x : X, obsProb m (pointBelief x) u y' =
      ∫ x', obsLikelihood m y' x' ∂(actionKernel m u x) := fun x ↦ by
    rw [obsProb_def, initObsProb_def, measureEval_apply, beliefStep_coe, pointBelief_coe,
      Measure.dirac_bind (actionKernel m u).measurable]
  simp_rw [hpt]
  rw [← Measure.integral_bind (actionKernel m u).measurable.aemeasurable
    (integrable_obsLikelihood m (beliefStep m z u) y'), ← beliefStep_coe,
    ← measureEval_apply, ← initObsProb_def, ← obsProb_def]

/-- Under `augInvariantMeasure`, the slice integral of `obsProb (pointBelief x) u y'` over
`s.2 = (I, u)` equals the slice mass times `approxWindowObsProb m h.invariantMeasure I u y'`. -/
theorem integral_sliceObsProb_augInvariantMeasure [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (I : InfoWindow Y U N) (u : U) (y' : Y) :
    ∫ s, sliceObsProb m I u y' s ∂(augInvariantMeasure m h N) =
      (augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) *
        approxWindowObsProb m h.invariantMeasure I u y' := by
  classical
  have hmeas_int : Measurable (sliceObsProb m I u y') := by
    have hset : MeasurableSet ((Set.univ : Set X) ×ˢ ({(I, u)} : Set _)) :=
      MeasurableSet.univ.prod (measurableSet_singleton (I, u))
    have heq : sliceObsProb m I u y' =
        (Set.univ ×ˢ ({(I, u)} : Set _)).indicator
          (fun s : AugState X Y U N ↦ obsProb m (pointBelief s.1) u y') := by
      ext s
      by_cases hs : s.2 = (I, u) <;> simp [sliceObsProb, hs]
    rw [heq]
    exact ((measurable_obsProb_pointBelief_local m u y').comp measurable_fst).indicator hset
  have hnn : ∀ s, 0 ≤ sliceObsProb m I u y' s := fun s ↦ by
    dsimp only [sliceObsProb]
    split_ifs
    · exact obsProb_nonneg m _ u y'
    · exact le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas_int.aestronglyMeasurable,
    augInvariantMeasure_lintegral m h N hmeas_int.ennreal_ofReal, Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single u]
    · have hw_pos := windowWeight_pos m h.invariantMeasure h.sigma_pos h.obs_pos N I
      have hσ_pos := h.sigma_pos u
      have hw := windowStepOp_eq_smul_windowBelief m h.invariantMeasure h.sigma_pos h.obs_pos N I
      rw [hw, lintegral_smul_measure]
      have hslice_real :
          (augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) =
            h.sigma u * windowWeight m h.invariantMeasure h.sigma N I := by
        rw [measureReal_def, augInvariantMeasure_slice_apply m h N .univ I u, hw, smul_apply,
          measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hσ_pos.le,
          ENNReal.toReal_ofReal (mul_nonneg hσ_pos.le hw_pos.le)]
      rw [hslice_real, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hσ_pos.le, ENNReal.toReal_ofReal hw_pos.le]
      have hsub : (∫⁻ x, ENNReal.ofReal (sliceObsProb m I u y' (x, (I, u)))
            ∂((windowBelief m h.invariantMeasure I : BeliefSpace X) : Measure X)).toReal =
          approxWindowObsProb m h.invariantMeasure I u y' := by
        have heq_f : (fun x : X ↦ sliceObsProb m I u y' (x, (I, u))) =
            fun x ↦ obsProb m (pointBelief x) u y' := by
          ext x; dsimp only [sliceObsProb]; simp
        rw [show (fun x : X ↦ ENNReal.ofReal (sliceObsProb m I u y' (x, (I, u)))) =
            fun x ↦ ENNReal.ofReal (obsProb m (pointBelief x) u y') from
          funext fun x ↦ congrArg ENNReal.ofReal (congrFun heq_f x)]
        have hint : Integrable (fun x ↦ obsProb m (pointBelief x) u y')
            ((windowBelief m h.invariantMeasure I : BeliefSpace X) : Measure X) :=
          Integrable.of_bound (measurable_obsProb_pointBelief_local m u y').aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (obsProb_nonneg m _ u y')]
              exact (Finset.single_le_sum (fun v _ ↦ obsProb_nonneg m _ u v)
                (Finset.mem_univ y')).trans_eq (sum_obsProb m _ u))
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ obsProb_nonneg m _ u y'),
          integral_obsProb_pointBelief,
          ENNReal.toReal_ofReal (obsProb_nonneg m _ u y')]
        rfl
      rw [hsub, mul_assoc]
    · intro u' _ hu'
      have h0 : ∀ x : X, ENNReal.ofReal (sliceObsProb m I u y' (x, (I, u'))) = 0 := fun x ↦ by
        simp [sliceObsProb, hu']
      simp [h0]
    · intro hmem; exact absurd (Finset.mem_univ u) hmem
  · intro I' _ hI'
    refine Finset.sum_eq_zero fun u' _ ↦ ?_
    have h0 : ∀ x : X, ENNReal.ofReal (sliceObsProb m I u y' (x, (I', u'))) = 0 := fun x ↦ by
      simp [sliceObsProb, hI']
    simp [h0]
  · intro hmem; exact absurd (Finset.mem_univ I) hmem

end InvariantMeasure

end Papers.arxiv_2409_04351
