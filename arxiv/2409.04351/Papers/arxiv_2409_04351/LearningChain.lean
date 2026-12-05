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

public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2409_04351.AugExplorationChain
public import Papers.arxiv_2409_04351.LearningContraction
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.BorelCantelli.Conditional
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Positive Harris Recurrence and Trajectory-Level Finite-Window Q-Learning Convergence

Formalizes the Section 7 positive Harris recurrence and trajectory-level almost-sure Q-learning
convergence argument (`Refined_Window_L.tex`, `L1291–1369`, quoting Kara & Yüksel 2021
Assumption 4.1 / Theorem 4 / Corollary 1) under standard Lean axioms, building on the augmented
exploration kernel and invariant measure in `AugExplorationChain.lean` and the stochastic-
approximation engine in `LearningContraction.lean`:

- `augExplorationKernel_isHarrisRecurrent`: positive Harris recurrence of `augExplorationKernel`
  with respect to `augInvariantMeasure`, proved from `QLearningExplorationAssump`.
- `tendsto_finiteWindowQLearning_markov_ae`: almost-sure visit-infinitely-often property and
  trajectory-level convergence of finite-window Q-learning to `approxOptimalQ` along sample paths
  of `augExplorationKernel`.
- `qTableGreedyPolicy`, `eventually_qLearning_isQGreedyPolicy_markov_ae`,
  `eventually_qLearning_greedy_loss_le_wasserstein_markov_ae`, and
  `eventually_qLearning_greedy_loss_le_hilbert_markov_ae`: eventual Q-greediness of greedy
  policies and almost-sure eventual satisfaction of the Wasserstein and Hilbert near-optimality
  bounds.

## Main declarations

- `Papers.arxiv_2409_04351.augExplorationKernel_isHarrisRecurrent`.
- `Papers.arxiv_2409_04351.tendsto_finiteWindowQLearning_markov_ae`.
- `Papers.arxiv_2409_04351.qTableGreedyPolicy`,
  `Papers.arxiv_2409_04351.qTableGreedyPolicy_le`,
  `Papers.arxiv_2409_04351.eventually_qLearning_isQGreedyPolicy_markov_ae`,
  `Papers.arxiv_2409_04351.eventually_qLearning_greedy_loss_le_wasserstein_markov_ae`,
  `Papers.arxiv_2409_04351.eventually_qLearning_greedy_loss_le_hilbert_markov_ae`,
  `Papers.arxiv_2409_04351.exists_mixingKernelAssumption_and_qLearningExplorationAssump`.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Assumption `\label{Q_assumption_finite}` (`L1319–1337`): `augExplorationKernel_isHarrisRecurrent`.
- Theorem `L1338–1363` and Remark `L1364–1369`: `tendsto_finiteWindowQLearning_markov_ae`,
  `eventually_qLearning_isQGreedyPolicy_markov_ae`,
  `eventually_qLearning_greedy_loss_le_wasserstein_markov_ae`,
  `eventually_qLearning_greedy_loss_le_hilbert_markov_ae`.

## Source notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Topology TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

/-! ### Positive Harris Recurrence of `augExplorationKernel` -/

section WindowTailEq

variable {Y U : Type*}

private def WindowTailEq (Y U : Type*) (N k : ℕ) (I₁ I₂ : InfoWindow Y U N) : Prop :=
  (∀ i : Fin (N + 1), N + 1 ≤ i.val + k → I₁.1 i = I₂.1 i) ∧
    (∀ j : Fin N, N + 1 ≤ j.val + k → I₁.2 j = I₂.2 j)

private lemma windowTailEq_zero (N : ℕ) (I₁ I₂ : InfoWindow Y U N) :
    WindowTailEq Y U N 0 I₁ I₂ :=
  ⟨fun _ hi ↦ absurd hi (by omega), fun _ hj ↦ absurd hj (by omega)⟩

private lemma shiftInfoWindow_fst {k : ℕ} (I : InfoWindow Y U k) (u : U) (y' : Y)
    (i : Fin (k + 1)) :
    (shiftInfoWindow I u y').1 i =
      if h : i.val < k then I.1 ⟨i.val + 1, Nat.succ_lt_succ h⟩ else y' := rfl

private lemma shiftInfoWindow_snd {k : ℕ} (I : InfoWindow Y U k) (u : U) (y' : Y)
    (j : Fin k) :
    (shiftInfoWindow I u y').2 j =
      if h : j.val + 1 < k then I.2 ⟨j.val + 1, h⟩ else u := rfl

private lemma windowTailEq_shift {N k : ℕ} {I₁ I₂ : InfoWindow Y U N}
    (h : WindowTailEq Y U N k I₁ I₂) (u : U) (y' : Y) :
    WindowTailEq Y U N (k + 1) (shiftInfoWindow I₁ u y') (shiftInfoWindow I₂ u y') := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [shiftInfoWindow_fst, shiftInfoWindow_fst]
    split_ifs with hi'
    · exact h.1 ⟨i.val + 1, Nat.succ_lt_succ hi'⟩ (by dsimp; omega)
    · rfl
  · rw [shiftInfoWindow_snd, shiftInfoWindow_snd]
    split_ifs with hj'
    · exact h.2 ⟨j.val + 1, hj'⟩ (by dsimp; omega)
    · rfl

private lemma eq_of_windowTailEq_succ {N : ℕ} {I₁ I₂ : InfoWindow Y U N}
    (h : WindowTailEq Y U N (N + 1) I₁ I₂) : I₁ = I₂ :=
  Prod.ext (funext fun i ↦ h.1 i (by omega)) (funext fun j ↦ h.2 j (by omega))

end WindowTailEq

section HarrisRecurrence

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

private lemma augExplorationKernel_pow_lintegral_tailEq [Finite Y] [MeasurableSingletonClass Y]
    [Fintype U] (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ) :
    ∀ (k m₀ : ℕ) (x : X) (I₁ I₂ : InfoWindow Y U N) (u : U)
      {f : AugState X Y U N → ℝ≥0∞}, Measurable f →
      WindowTailEq Y U N m₀ I₁ I₂ →
      (∀ x' u' J₁ J₂, WindowTailEq Y U N (m₀ + k) J₁ J₂ →
        f (x', J₁, u') = f (x', J₂, u')) →
      ∫⁻ s', f s' ∂((augExplorationKernel m σ N ^ k) (x, I₁, u)) =
        ∫⁻ s', f s' ∂((augExplorationKernel m σ N ^ k) (x, I₂, u))
  | 0, m₀, x, I₁, I₂, u, f, _, htail, hf_eq => by
      rw [pow_zero]
      change (∫⁻ s', f s' ∂(Kernel.id (x, I₁, u))) = ∫⁻ s', f s' ∂(Kernel.id (x, I₂, u))
      rw [Kernel.id_apply, Kernel.id_apply, lintegral_dirac' _ ‹Measurable f›,
        lintegral_dirac' _ ‹Measurable f›]
      exact hf_eq x u I₁ I₂ (by simpa using htail)
  | k + 1, m₀, x, I₁, I₂, u, f, hf, htail, hf_eq => by
      have := Fintype.ofFinite Y
      have hpow : augExplorationKernel m σ N ^ (k + 1) =
          (augExplorationKernel m σ N ^ k) ∘ₖ augExplorationKernel m σ N := by
        rw [Kernel.pow_add, pow_one]
      rw [hpow, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_comp _ _ _ hf,
        augExplorationKernel_lintegral m σ N (x, I₁, u)
          (hf.lintegral_kernel (κ := augExplorationKernel m σ N ^ k)),
        augExplorationKernel_lintegral m σ N (x, I₂, u)
          (hf.lintegral_kernel (κ := augExplorationKernel m σ N ^ k))]
      refine lintegral_congr fun x' ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      congr 1
      refine augExplorationKernel_pow_lintegral_tailEq m σ N k (m₀ + 1) x'
        (shiftInfoWindow I₁ u y') (shiftInfoWindow I₂ u y') u' hf (windowTailEq_shift htail u y')
        fun x'' u'' J₁ J₂ hJ ↦ hf_eq x'' u'' J₁ J₂ (by
          rwa [show m₀ + (k + 1) = m₀ + 1 + k by omega])

private lemma augExplorationKernel_pow_succ_indep_window [Finite Y]
    [MeasurableSingletonClass Y] [Fintype U] (m : POMDPModel X Y U) (σ : U → ℝ) (N : ℕ)
    (x : X) (I₁ I₂ : InfoWindow Y U N) (u : U) :
    (augExplorationKernel m σ N ^ (N + 1)) (x, I₁, u) =
      (augExplorationKernel m σ N ^ (N + 1)) (x, I₂, u) := by
  ext B hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  refine augExplorationKernel_pow_lintegral_tailEq m σ N (N + 1) 0 x I₁ I₂ u
    (measurable_const.indicator hB) (windowTailEq_zero N I₁ I₂) fun x' u' J₁ J₂ hJ ↦ ?_
  rw [zero_add] at hJ
  rw [eq_of_windowTailEq_succ hJ]

private lemma map_shift_fst_markovChainLaw [Finite Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (s₀ : AugState X Y U N) :
    let _ := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
    let _ := isMarkovKernel_explorationKernel_of_assump h
    (markovChainLaw (Measure.dirac s₀) (augExplorationKernel m h.sigma N)).map
        (fun ω k ↦ (ω (k + 1)).1) =
      markovChainLaw (actionKernel m s₀.2.2 s₀.1) (explorationKernel m h.sigma) := by
  classical
  have := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
  have := isMarkovKernel_explorationKernel_of_assump h
  set K_aug := augExplorationKernel m h.sigma N
  set K_x := explorationKernel m h.sigma
  set P := markovChainLaw (Measure.dirac s₀) K_aug
  let proj : (ℕ → AugState X Y U N) → (ℕ → X) := fun ω k ↦ (ω (k + 1)).1
  have hproj : Measurable proj := by fun_prop
  refine Measure.eq_markovChainLaw (actionKernel m s₀.2.2 s₀.1) K_x ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hproj]
    have hmap1 : P.map (fun ω : ℕ → AugState X Y U N ↦ (ω 1).1) =
        (P.map (fun ω : ℕ → AugState X Y U N ↦ ω 1)).map Prod.fst :=
      (Measure.map_map measurable_fst (measurable_pi_apply 1)).symm
    change P.map (fun ω ↦ (ω 1).1) = actionKernel m s₀.2.2 s₀.1
    rw [hmap1, Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind K_aug.measurable,
      augExplorationKernel_map_fst m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N s₀]
  · refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    have hpre_w : Measurable fun (w : ℕ → X) (i : Fin (n + 1)) ↦ w i.1 := by fun_prop
    have hpre_pair : Measurable fun w : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ w i.1), w (n + 1)) :=
      hpre_w.prodMk (measurable_pi_apply (n + 1))
    have hH_meas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ AugState X Y U N) (n + 1)]
        ((fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦ (ω (i.val + 1)).1) ⁻¹' A) := by
      rw [Filtration.piLE_eq_comap_prefix]
      refine ⟨(fun (w : Fin (n + 2) → AugState X Y U N) (i : Fin (n + 1)) ↦ (w i.succ).1) ⁻¹' A,
        hA.preimage (by fun_prop), ?_⟩
      ext ω; rfl
    have hlhs_eq :
        (P.map proj).map (fun w : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ w i.1), w (n + 1))) (A ×ˢ C) =
          P (((fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦ (ω (i.val + 1)).1) ⁻¹' A) ∩
            (fun ω ↦ ω (n + 2)) ⁻¹' (Prod.fst ⁻¹' C)) := by
      rw [Measure.map_map hpre_pair hproj, Measure.map_apply (hpre_pair.comp hproj) (hA.prod hC)]
      rfl
    rw [hlhs_eq, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s₀) K_aug (n + 1)
      hH_meas (measurable_fst hC)]
    have hK_fst : ∀ s : AugState X Y U N, K_aug s (Prod.fst ⁻¹' C) = actionKernel m s.2.2 s.1 C :=
      fun s ↦ by
        rw [← Measure.map_apply measurable_fst hC,
          augExplorationKernel_map_fst m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N s]
    simp_rw [hK_fst]
    let g : (Fin (n + 1) → AugState X Y U N) → X → ℝ≥0∞ := fun pref x' ↦
      if (fun i : Fin (n + 1) ↦
          if hi : i.val < n then (pref ⟨i.val + 1, Nat.succ_lt_succ hi⟩).1 else x') ∈ A
      then 1 else 0
    have hg_meas : Measurable (Function.uncurry g) := by
      let mapfn : (Fin (n + 1) → AugState X Y U N) × X → Fin (n + 1) → X := fun q i ↦
        if hi : i.val < n then (q.1 ⟨i.val + 1, Nat.succ_lt_succ hi⟩).1 else q.2
      have hmap : Measurable mapfn := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        dsimp only [mapfn]
        split_ifs
        · exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)
        · exact measurable_snd
      exact Measurable.ite (hA.preimage hmap) measurable_const measurable_const
    have hpre_aug : Measurable fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦ ω i.1 := by
      fun_prop
    have hpair_aug : Measurable fun ω : ℕ → AugState X Y U N ↦
        ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)) :=
      hpre_aug.prodMk (measurable_pi_apply (n + 1))
    have hG_lhs :
        (∫⁻ ω in (fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦
            (ω (i.val + 1)).1) ⁻¹' A, actionKernel m (ω (n + 1)).2.2 (ω (n + 1)).1 C ∂P) =
          ∫⁻ q : (Fin (n + 1) → AugState X Y U N) × AugState X Y U N,
            g q.1 q.2.1 * actionKernel m q.2.2.2 q.2.1 C ∂(P.map (fun ω ↦
              ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))) := by
      have hset_meas : MeasurableSet
          ((fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦ (ω (i.val + 1)).1) ⁻¹' A) :=
        hA.preimage (by fun_prop)
      rw [lintegral_map _ hpair_aug]
      · rw [← lintegral_indicator hset_meas]
        refine lintegral_congr fun ω ↦ ?_
        have hmem_iff : (fun i : Fin (n + 1) ↦ (ω (i.val + 1)).1) ∈ A ↔
            (fun i : Fin (n + 1) ↦ if hi : i.val < n then
              (ω (i.val + 1)).1 else (ω (n + 1)).1) ∈ A := by
          have hfn : (fun i : Fin (n + 1) ↦ (ω (i.val + 1)).1) =
              fun i : Fin (n + 1) ↦ if hi : i.val < n then
                (ω (i.val + 1)).1 else (ω (n + 1)).1 := by
            ext i; split_ifs with hi
            · rfl
            · have hi' : i.val = n := by omega
              rw [hi']
          rw [hfn]
        by_cases hω : (fun i : Fin (n + 1) ↦ (ω (i.val + 1)).1) ∈ A
        · have hω' := hmem_iff.mp hω
          have hω_mem : ω ∈ (fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦
              (ω (i.val + 1)).1) ⁻¹' A := hω
          rw [Set.indicator_of_mem hω_mem]
          dsimp only [g]
          split_ifs
          exact (one_mul _).symm
        · have hω' : ¬ (fun i : Fin (n + 1) ↦ if hi : i.val < n then
              (ω (i.val + 1)).1 else (ω (n + 1)).1) ∈ A :=
            fun h' ↦ hω (hmem_iff.mpr h')
          have hω_nmem : ω ∉ (fun (ω : ℕ → AugState X Y U N) (i : Fin (n + 1)) ↦
              (ω (i.val + 1)).1) ⁻¹' A := hω
          rw [Set.indicator_of_notMem hω_nmem]
          dsimp only [g]
          split_ifs
          exact (zero_mul _).symm
      · exact (hg_meas.comp (measurable_fst.prodMk
            (measurable_fst.comp measurable_snd))).mul
          ((m.transKernel.measurable_coe hC).comp
            ((measurable_fst.comp measurable_snd).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hG_rhs :
        ((P.map proj).map (fun w (i : Fin (n + 1)) ↦ w i.1) ⊗ₘ
            K_x.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n))
              (measurable_pi_apply _)) (A ×ˢ C) =
          ∫⁻ q : (Fin (n + 1) → AugState X Y U N) × AugState X Y U N,
            g q.1 q.2.1 * K_x q.2.1 C ∂(P.map (fun ω ↦
              ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))) := by
      let m1 : (ℕ → X) → (Fin (n + 1) → X) := fun w i ↦ w i.1
      have hm1 : Measurable m1 := by fun_prop
      rw [Measure.compProd_apply_prod hA hC, Measure.map_map hm1 hproj,
        setLIntegral_map hA (Kernel.measurable_coe _ hC) (hm1.comp hproj),
        ← lintegral_indicator (hA.preimage (hm1.comp hproj))]
      have hind_eq : (∫⁻ ω, ((m1 ∘ proj) ⁻¹' A).indicator
            (fun ω ↦ (K_x.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n))
              (measurable_pi_apply _)) ((m1 ∘ proj) ω) C) ω ∂P) =
          ∫⁻ ω, g (fun i : Fin (n + 1) ↦ ω i.1) (ω (n + 1)).1 * K_x (ω (n + 1)).1 C ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        have hmem_iff : m1 (proj ω) ∈ A ↔
            (fun i : Fin (n + 1) ↦ if hi : i.val < n then
              (ω (i.val + 1)).1 else (ω (n + 1)).1) ∈ A := by
          have hfn : m1 (proj ω) = fun i : Fin (n + 1) ↦ if hi : i.val < n then
              (ω (i.val + 1)).1 else (ω (n + 1)).1 := by
            ext i; dsimp only [m1, proj]; split_ifs with hi
            · rfl
            · have hi' : i.val = n := by omega
              rw [hi']
          rw [hfn]
        by_cases hω : m1 (proj ω) ∈ A
        · have hω' := hmem_iff.mp hω
          have hmem' : ω ∈ (m1 ∘ proj) ⁻¹' A := hω
          rw [Set.indicator_of_mem hmem', Kernel.comap_apply]
          change K_x (m1 (proj ω) (Fin.last n)) C = _
          have hlast : m1 (proj ω) (Fin.last n) = (ω (n + 1)).1 := by
            simp [m1, proj]
          rw [hlast]
          dsimp only [g]
          split_ifs
          exact (one_mul _).symm
        · have hω' : ¬ (fun i : Fin (n + 1) ↦ if hi : i.val < n then
              (ω (i.val + 1)).1 else (ω (n + 1)).1) ∈ A :=
            fun h' ↦ hω (hmem_iff.mpr h')
          have hnmem' : ω ∉ (m1 ∘ proj) ⁻¹' A := hω
          rw [Set.indicator_of_notMem hnmem']
          dsimp only [g]
          split_ifs
          exact (zero_mul _).symm
      rw [hind_eq, lintegral_map _ hpair_aug]
      exact (hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((K_x.measurable_coe hC).comp (measurable_fst.comp measurable_snd))
    rw [hG_lhs, hG_rhs,
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac s₀) K_aug n,
      Measure.lintegral_compProd, Measure.lintegral_compProd]
    · refine lintegral_congr fun pref ↦ ?_
      rw [Kernel.comap_apply]
      have hact_map : (K_aug (pref (Fin.last n))).map (fun s' ↦ (s'.1, s'.2.2)) =
          (actionKernel m (pref (Fin.last n)).2.2 (pref (Fin.last n)).1).prod
            (explorationActionMeasure h.sigma) :=
        augExplorationKernel_map_stateAct m h.sigma N _
      have hsu : Measurable fun s' : AugState X Y U N ↦ (s'.1, s'.2.2) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have hleft_int : (∫⁻ s', g pref s'.1 * actionKernel m s'.2.2 s'.1 C
            ∂(K_aug (pref (Fin.last n)))) =
          ∫⁻ p : X × U, g pref p.1 * actionKernel m p.2 p.1 C
            ∂((actionKernel m (pref (Fin.last n)).2.2 (pref (Fin.last n)).1).prod
              (explorationActionMeasure h.sigma)) := by
        rw [← hact_map, lintegral_map _ hsu]
        exact (hg_meas.comp (measurable_const.prodMk measurable_fst)).mul
          ((m.transKernel.measurable_coe hC).comp (measurable_fst.prodMk measurable_snd))
      have hright_int : (∫⁻ s', g pref s'.1 * K_x s'.1 C ∂(K_aug (pref (Fin.last n)))) =
          ∫⁻ x' : X, g pref x' * K_x x' C
            ∂(actionKernel m (pref (Fin.last n)).2.2 (pref (Fin.last n)).1) := by
        rw [← augExplorationKernel_map_fst m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
            (pref (Fin.last n)), lintegral_map _ measurable_fst]
        exact (hg_meas.comp (measurable_const.prodMk measurable_id)).mul (K_x.measurable_coe hC)
      rw [hleft_int, hright_int]
      have hprod_meas : Measurable fun p : X × U ↦ g pref p.1 * actionKernel m p.2 p.1 C :=
        (hg_meas.comp (measurable_const.prodMk measurable_fst)).mul
          ((m.transKernel.measurable_coe hC).comp (measurable_fst.prodMk measurable_snd))
      have : IsFiniteMeasure (explorationActionMeasure h.sigma) :=
        isFiniteMeasure_explorationActionMeasure h.sigma
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      refine lintegral_congr fun x' ↦ ?_
      dsimp only
      have hm_u : Measurable fun v : U ↦ actionKernel m v x' C :=
        (m.transKernel.measurable_coe hC).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm_u]
      congr 1
      dsimp only [K_x]
      rw [explorationActionMeasure_def, lintegral_finsetSum_measure,
        explorationKernel_apply m h.sigma x' hC]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac' u' hm_u, smul_eq_mul]
    · exact (hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((K_x.measurable_coe hC).comp (measurable_fst.comp measurable_snd))
    · exact (hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((m.transKernel.measurable_coe hC).comp
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma ae_frequently_state_mem_of_pos [Finite Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (s₀ : AugState X Y U N)
    {G_X : Set X} (hG_meas : MeasurableSet G_X)
    (hG_pos : 0 < (h.invariantMeasure : Measure X) G_X) :
    let _ := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s₀) (augExplorationKernel m h.sigma N),
      ∃ᶠ t in atTop, (ω t).1 ∈ G_X := by
  have := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
  have := isMarkovKernel_explorationKernel_of_assump h
  have hfreq_set : MeasurableSet {w : ℕ → X | ∃ᶠ n in atTop, w n ∈ G_X} := by
    rw [show {w : ℕ → X | ∃ᶠ n in atTop, w n ∈ G_X} =
        ⋂ M : ℕ, ⋃ n ≥ M, (fun w : ℕ → X ↦ w n) ⁻¹' G_X by
      ext w; simp [Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hG_meas.preimage (measurable_pi_apply n)
  have hx_one : markovChainLaw (actionKernel m s₀.2.2 s₀.1) (explorationKernel m h.sigma)
      {w : ℕ → X | ∃ᶠ n in atTop, w n ∈ G_X} = 1 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hfreq_set (explorationKernel m h.sigma).markovChainKernel.aemeasurable]
    simp_rw [Kernel.markovChainKernel_apply,
      (Kernel.isHarrisRecurrent_iff.mp h.harrisRecurrent) _ hG_meas hG_pos, lintegral_const,
      measure_univ, mul_one]
  rw [← map_shift_fst_markovChainLaw m h N s₀,
    Measure.map_apply (by fun_prop : Measurable fun (ω : ℕ → AugState X Y U N) k ↦ (ω (k + 1)).1)
      hfreq_set] at hx_one
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s₀) (augExplorationKernel m h.sigma N),
      ∃ᶠ n in atTop, (ω (n + 1)).1 ∈ G_X :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (hfreq_set.preimage (by fun_prop))).mpr hx_one)
  refine hae.mono fun ω hω ↦ ?_
  rw [Filter.frequently_atTop] at hω ⊢
  intro M
  obtain ⟨n, _, hn⟩ := hω M
  exact ⟨n + 1, by omega, hn⟩

private noncomputable def stateAndNextWindowFiltration (N : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → AugState X Y U N)) where
  seq k := MeasurableSpace.comap
    (fun ω : ℕ → AugState X Y U N ↦
      ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1))
    inferInstance
  mono' i j hij := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine Measurable.comap_le ?_
      let f : (Fin (j + 1) → AugState X Y U N) × X × InfoWindow Y U N →
          (Fin (i + 1) → AugState X Y U N) × X × InfoWindow Y U N :=
        fun q ↦
          ((fun m : Fin (i + 1) ↦ q.1 ⟨m.val, by omega⟩),
            (q.1 ⟨i + 1, by omega⟩).1, (q.1 ⟨i + 1, by omega⟩).2.1)
      have hf : Measurable f := by
        refine (measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply _).comp measurable_fst).prodMk ?_
        exact (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
          (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)))
      exact hf.comp (comap_measurable _)
  le' k := Measurable.comap_le (by fun_prop)

private lemma ae_frequently_state_and_action_mem [Finite Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (s₀ : AugState X Y U N)
    {G_X : Set X} (hG_meas : MeasurableSet G_X)
    (hG_pos : 0 < (h.invariantMeasure : Measure X) G_X) (u_good : U) :
    let _ := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s₀) (augExplorationKernel m h.sigma N),
      ∃ᶠ k in atTop, (ω k).1 ∈ G_X ∧ (ω k).2.2 = u_good := by
  classical
  have := Fintype.ofFinite Y
  have := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
  set K_aug := augExplorationKernel m h.sigma N
  set P := markovChainLaw (Measure.dirac s₀) K_aug
  let 𝒢 := stateAndNextWindowFiltration (X := X) (Y := Y) (U := U) N
  let s : ℕ → Set (ℕ → AugState X Y U N) := fun k ↦ {ω | (ω k).1 ∈ G_X ∧ (ω k).2.2 = u_good}
  have hs_meas : ∀ k : ℕ, MeasurableSet[𝒢 k] (s k) := fun k ↦ by
    change MeasurableSet[MeasurableSpace.comap
      (fun ω : ℕ → AugState X Y U N ↦
        ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1)) inferInstance] (s k)
    refine ⟨((fun q : Fin (k + 1) → AugState X Y U N ↦ (q (Fin.last k)).1) ⁻¹' G_X ∩
        (fun q ↦ (q (Fin.last k)).2.2) ⁻¹' {u_good}) ×ˢ Set.univ,
      ((hG_meas.preimage (measurable_fst.comp (measurable_pi_apply _))).inter
        ((measurableSet_singleton u_good).preimage
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))))).prod .univ, ?_⟩
    ext ω
    simp [s]
  have hcond_eq : ∀ k : ℕ,
      condEventProb 𝒢 P s k =ᵐ[P] fun ω ↦ if (ω (k + 1)).1 ∈ G_X then h.sigma u_good else 0 := by
    intro k
    let φ : (ℕ → AugState X Y U N) → ℝ := fun ω ↦ if (ω (k + 1)).1 ∈ G_X then h.sigma u_good else 0
    have hφ_set : MeasurableSet[𝒢 k] {ω : ℕ → AugState X Y U N | (ω (k + 1)).1 ∈ G_X} := by
      refine ⟨Set.univ ×ˢ (G_X ×ˢ Set.univ),
        MeasurableSet.univ.prod (hG_meas.prod MeasurableSet.univ), ?_⟩
      ext ω; simp
    have hφ_meas : StronglyMeasurable[𝒢 k] φ := by
      have heq : φ = {ω : ℕ → AugState X Y U N | (ω (k + 1)).1 ∈ G_X}.indicator
          (fun _ ↦ h.sigma u_good) := by
        ext ω; by_cases hω : (ω (k + 1)).1 ∈ G_X <;> simp [φ, hω]
      rw [heq]
      exact stronglyMeasurable_const.indicator hφ_set
    have hind_int : Integrable ((s (k + 1)).indicator (1 : (ℕ → AugState X Y U N) → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (𝒢.le (k + 1) _ (hs_meas (k + 1)))
    have hφ_int : Integrable φ P :=
      Integrable.of_bound (hφ_meas.mono (𝒢.le k)).aestronglyMeasurable |h.sigma u_good|
        (ae_of_all _ fun ω ↦ by
          dsimp only [φ]
          split_ifs <;> simp)
    rw [condEventProb_def]
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le k) hind_int
      (fun E _ _ ↦ hφ_int.integrableOn) ?_ hφ_meas.aestronglyMeasurable).symm
    intro E hE _
    change MeasurableSet[MeasurableSpace.comap
      (fun ω : ℕ → AugState X Y U N ↦
        ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1)) inferInstance] E at hE
    obtain ⟨D, hD, rfl⟩ := hE
    have hs1_meas : MeasurableSet (s (k + 1)) := 𝒢.le (k + 1) _ (hs_meas (k + 1))
    let Φ_k : (ℕ → AugState X Y U N) →
        (Fin (k + 1) → AugState X Y U N) × X × InfoWindow Y U N :=
      fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1)
    have hΦ_meas : Measurable Φ_k := by fun_prop
    have hpre_meas : MeasurableSet (Φ_k ⁻¹' D) := hD.preimage hΦ_meas
    have hrhs_nn : ∀ ω, 0 ≤ (Φ_k ⁻¹' D).indicator φ ω := fun ω ↦
      Set.indicator_apply_nonneg fun _ ↦ by
        dsimp only [φ]; split_ifs
        · exact (h.sigma_pos u_good).le
        · exact le_rfl
    have hset_L : ∫ ω in Φ_k ⁻¹' D, (s (k + 1)).indicator (1 : (ℕ → AugState X Y U N) → ℝ) ω ∂P =
        (P ((Φ_k ⁻¹' D) ∩ s (k + 1))).toReal := by
      rw [← integral_indicator hpre_meas, Set.indicator_indicator, Set.inter_comm]
      exact integral_indicator_one (hs1_meas.inter hpre_meas)
    have hset_R : ∫ ω in Φ_k ⁻¹' D, φ ω ∂P =
        (∫⁻ ω in Φ_k ⁻¹' D, ENNReal.ofReal (φ ω) ∂P).toReal := by
      rw [← integral_indicator hpre_meas,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hrhs_nn)
          ((hφ_meas.mono (𝒢.le k)).indicator hpre_meas).aestronglyMeasurable,
        ← lintegral_indicator hpre_meas]
      congr 2
      ext ω
      by_cases hω : ω ∈ Φ_k ⁻¹' D <;> simp [hω]
    rw [hset_L, hset_R]
    congr 1
    let g_L : (Fin (k + 1) → AugState X Y U N) × AugState X Y U N → ℝ≥0∞ :=
      fun q ↦ if (q.1, q.2.1, q.2.2.1) ∈ D ∧ q.2.1 ∈ G_X ∧ q.2.2.2 = u_good then 1 else 0
    let g_R : (Fin (k + 1) → AugState X Y U N) × AugState X Y U N → ℝ≥0∞ :=
      fun q ↦ if (q.1, q.2.1, q.2.2.1) ∈ D then
        (if q.2.1 ∈ G_X then ENNReal.ofReal (h.sigma u_good) else 0) else 0
    have hgL_meas : Measurable g_L := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact ((hD.preimage (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).inter
        ((hG_meas.preimage (measurable_fst.comp measurable_snd)).inter
          ((measurableSet_singleton u_good).preimage
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hgR_meas : Measurable g_R := by
      refine Measurable.ite (hD.preimage (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
        (Measurable.ite (hG_meas.preimage (measurable_fst.comp measurable_snd))
          measurable_const measurable_const) measurable_const
    have hpre_aug : Measurable fun (ω : ℕ → AugState X Y U N) (i : Fin (k + 1)) ↦ ω i.1 := by
      fun_prop
    have hpair_aug : Measurable fun ω : ℕ → AugState X Y U N ↦
        ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1)) :=
      hpre_aug.prodMk (measurable_pi_apply (k + 1))
    have hL_rew : P ((Φ_k ⁻¹' D) ∩ s (k + 1)) =
        ∫⁻ q, g_L q ∂(P.map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) := by
      rw [lintegral_map hgL_meas hpair_aug, ← lintegral_indicator_one (hpre_meas.inter hs1_meas)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : (ω ∈ Φ_k ⁻¹' D) ∧ (ω ∈ s (k + 1))
      · have hmem : ω ∈ (Φ_k ⁻¹' D) ∩ s (k + 1) := hω
        rcases hω with ⟨hωD, hωX, hωu⟩
        have hD' : ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1) ∈ D := hωD
        rw [Set.indicator_of_mem hmem]
        simp [g_L, hD', hωX, hωu]
      · have hnmem : ω ∉ (Φ_k ⁻¹' D) ∩ s (k + 1) := hω
        rw [Set.indicator_of_notMem hnmem]
        dsimp only [g_L]
        split_ifs with hcond
        · exact absurd ⟨hcond.1, hcond.2.1, hcond.2.2⟩ hω
        · rfl
    have hR_rew : (∫⁻ ω in Φ_k ⁻¹' D, ENNReal.ofReal (φ ω) ∂P) =
        ∫⁻ q, g_R q ∂(P.map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) := by
      rw [lintegral_map hgR_meas hpair_aug, ← lintegral_indicator hpre_meas]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ Φ_k ⁻¹' D
      · simp only [Set.indicator_of_mem hω, g_R, Φ_k, φ]
        change ENNReal.ofReal (if (ω (k + 1)).1 ∈ G_X then h.sigma u_good else 0) =
          if (fun i : Fin (k + 1) ↦ ω i.1, (ω (k + 1)).1, (ω (k + 1)).2.1) ∈ D then
            if (ω (k + 1)).1 ∈ G_X then ENNReal.ofReal (h.sigma u_good) else 0
          else 0
        have hω' : ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1) ∈ D := hω
        simp only [hω', ↓reduceIte]
        split_ifs <;> simp
      · have hω' : ¬ ((fun i : Fin (k + 1) ↦ ω i.1), (ω (k + 1)).1, (ω (k + 1)).2.1) ∈ D := hω
        simp [hω, g_R, Φ_k, hω']
    rw [hL_rew, hR_rew, markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac s₀) K_aug k,
      Measure.lintegral_compProd hgL_meas, Measure.lintegral_compProd hgR_meas]
    refine lintegral_congr fun pref ↦ ?_
    rw [Kernel.comap_apply]
    set sLast := pref (Fin.last k)
    have hstep_L : (∫⁻ s', g_L (pref, s') ∂(K_aug sLast)) =
        ∫⁻ x', ∑ y' : Y, m.obsKernel x' {y'} * ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_L (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u'))
          ∂(actionKernel m sLast.2.2 sLast.1) :=
      augExplorationKernel_lintegral m h.sigma N sLast
        (hgL_meas.comp (measurable_const.prodMk measurable_id))
    have hstep_R : (∫⁻ s', g_R (pref, s') ∂(K_aug sLast)) =
        ∫⁻ x', ∑ y' : Y, m.obsKernel x' {y'} * ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_R (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u'))
          ∂(actionKernel m sLast.2.2 sLast.1) :=
      augExplorationKernel_lintegral m h.sigma N sLast
        (hgR_meas.comp (measurable_const.prodMk measurable_id))
    rw [hstep_L, hstep_R]
    refine lintegral_congr fun x' ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    congr 1
    have hσ_sum : ∑ u' : U, ENNReal.ofReal (h.sigma u') = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u' _ ↦ (h.sigma_pos u').le), h.sum_sigma,
        ENNReal.ofReal_one]
    by_cases hDxy : (pref, x', shiftInfoWindow sLast.2.1 sLast.2.2 y') ∈ D ∧ x' ∈ G_X
    · have hL_u : ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_L (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u')) =
          ENNReal.ofReal (h.sigma u_good) := by
        rw [Finset.sum_eq_single u_good]
        · simp [g_L, hDxy]
        · intro u' _ hu'; simp [g_L, hu']
        · intro hmem; exact absurd (Finset.mem_univ u_good) hmem
      have hR_u : ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_R (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u')) =
          ENNReal.ofReal (h.sigma u_good) := by
        simp only [g_R, hDxy, ↓reduceIte]
        rw [← Finset.sum_mul, hσ_sum, one_mul]
      rw [hL_u, hR_u]
    · have hL_u : ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_L (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u')) = 0 :=
        Finset.sum_eq_zero fun u' _ ↦ by
          have hcond : ¬ ((pref, x', shiftInfoWindow sLast.2.1 sLast.2.2 y') ∈ D ∧
              x' ∈ G_X ∧ u' = u_good) :=
            fun ⟨h1, h2, _⟩ ↦ hDxy ⟨h1, h2⟩
          simp [g_L, hcond]
      have hR_u : ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          g_R (pref, (x', shiftInfoWindow sLast.2.1 sLast.2.2 y', u')) = 0 :=
        Finset.sum_eq_zero fun u' _ ↦ by
          by_cases h1 : (pref, x', shiftInfoWindow sLast.2.1 sLast.2.2 y') ∈ D
          · have h2 : x' ∉ G_X := fun hx' ↦ hDxy ⟨h1, hx'⟩
            simp [g_R, h1, h2]
          · simp [g_R, h1]
      rw [hL_u, hR_u]
  have hfreq_state := ae_frequently_state_mem_of_pos m h N s₀ hG_meas hG_pos
  have hbc := MeasureTheory.ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := P) hs_meas
  filter_upwards [hfreq_state, hbc, ae_all_iff.mpr hcond_eq] with ω hω_state hω_bc hω_cond
  have hnsum : ¬ Summable (fun k ↦ condEventProb 𝒢 P s k ω) := by
    intro hsum
    have htend : Tendsto (fun k ↦ condEventProb 𝒢 P s k ω) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend (h.sigma u_good / 2)
      (half_pos (h.sigma_pos u_good)))
    obtain ⟨t, ht_ge, ht_mem⟩ := (Filter.frequently_atTop.mp hω_state) (M + 1)
    have hdist := hM (t - 1) (by omega)
    rw [Real.dist_eq, sub_zero, hω_cond (t - 1),
      show t - 1 + 1 = t by omega] at hdist
    simp only [ht_mem, ↓reduceIte, abs_of_pos (h.sigma_pos u_good)] at hdist
    linarith [h.sigma_pos u_good]
  exact (Filter.frequently_atTop.mpr fun M ↦ by
    obtain ⟨k, hk_ge, hk_mem⟩ :=
      (Filter.frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp (hω_bc.mpr hnsum))) M
    exact ⟨k, hk_ge, hk_mem⟩)

private def subseqFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (M r : ℕ) : Filtration ℕ mΩ where
  seq j := ℱ (M * j + r)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right (Nat.mul_le_mul_left M hij) r)
  le' j := ℱ.le (M * j + r)

private lemma frequently_exists_mod_of_frequently {p : ℕ → Prop} (h : ∃ᶠ k in atTop, p k)
    (M : ℕ) (hM : 0 < M) :
    ∃ r : Fin M, ∃ᶠ j in atTop, p (M * j + r.val) := by
  by_contra hno
  push Not at hno
  have hbd : ∀ r : Fin M, ∃ J_r : ℕ, ∀ j ≥ J_r, ¬ p (M * j + r.val) := fun r ↦
    Filter.eventually_atTop.mp (hno r)
  choose J hJ using hbd
  let Jmax : ℕ := Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ J
  obtain ⟨k, hk_ge, hpk⟩ := (Filter.frequently_atTop.mp h) (M * (Jmax + 1))
  let r : Fin M := ⟨k % M, Nat.mod_lt k hM⟩
  let j : ℕ := k / M
  have hdiv : M * j + r.val = k := Nat.div_add_mod k M
  have hj_ge : J r ≤ j := by
    have hle : M * J r < M * (Jmax + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Finset.le_sup' J (Finset.mem_univ r))) hM
    have hr : r.val < M := r.isLt
    have h2 : M * J r < M * (j + 1) := by
      have hmul : M * j + M = M * (j + 1) := by ring
      omega
    have h3 : J r < j + 1 := Nat.lt_of_mul_lt_mul_left h2
    omega
  exact hJ r j hj_ge (by rw [hdiv]; exact hpk)

/-- Positive Harris recurrence of the augmented exploration chain `augExplorationKernel m h.sigma N`
with respect to `augInvariantMeasure m h N`. -/
theorem augExplorationKernel_isHarrisRecurrent [Fintype Y] [MeasurableSingletonClass Y]
    [Fintype U] [MeasurableSingletonClass U]
    (m : POMDPModel X Y U) (h : QLearningExplorationAssump m) (N : ℕ) :
    let _ := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
    (augExplorationKernel m h.sigma N).IsHarrisRecurrent (augInvariantMeasure m h N) := by
  classical
  have := isMarkovKernel_augExplorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma N
  have := isProbabilityMeasure_augInvariantMeasure m h N
  rw [ProbabilityTheory.Kernel.isHarrisRecurrent_iff]
  intro s₀ B hB hB_pos
  set K_aug := augExplorationKernel m h.sigma N
  set piStar := augInvariantMeasure m h N
  have hdecomp : B = ⋃ p : InfoWindow Y U N × U,
      ((fun x : X ↦ (x, p)) ⁻¹' B) ×ˢ {p} := by
    ext ⟨x, p⟩; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun p : InfoWindow Y U N × U ↦
      ((fun x : X ↦ (x, p)) ⁻¹' B) ×ˢ {p}) := by
    intro p₁ p₂ hp
    rw [Function.onFun, Set.disjoint_iff]
    rintro ⟨x, q⟩ ⟨⟨_, hq₁⟩, ⟨_, hq₂⟩⟩
    exact hp (hq₁.symm.trans hq₂)
  have hmeas_piece : ∀ p : InfoWindow Y U N × U,
      MeasurableSet (((fun x : X ↦ (x, p)) ⁻¹' B) ×ˢ ({p} : Set (InfoWindow Y U N × U))) :=
    fun p ↦ (hB.preimage (measurable_id.prodMk measurable_const)).prod (measurableSet_singleton p)
  rw [hdecomp, measure_iUnion hdisj hmeas_piece, tsum_fintype] at hB_pos
  have hex_p : ∃ pStar : InfoWindow Y U N × U,
      0 < piStar (((fun x : X ↦ (x, pStar)) ⁻¹' B) ×ˢ {pStar}) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ p, piStar (((fun x : X ↦ (x, p)) ⁻¹' B) ×ˢ {p}) = 0 := fun p ↦
      le_antisymm (hnone p) bot_le
    simp only [hzero, Finset.sum_const_zero, lt_self_iff_false] at hB_pos
  obtain ⟨⟨IStar, uStar⟩, hslice_pos⟩ := hex_p
  set A : Set X := (fun x : X ↦ (x, (IStar, uStar))) ⁻¹' B
  have hA_meas : MeasurableSet A :=
    hB.preimage (measurable_id.prodMk measurable_const)
  have hAB : A ×ˢ {(IStar, uStar)} ⊆ B := by
    rintro ⟨x, p⟩ hxp
    obtain ⟨hxA, hp⟩ := Set.mem_prod.mp hxp
    rw [Set.mem_singleton_iff] at hp
    dsimp only at hxA hp
    rw [hp]
    exact hxA
  have hAS_meas : MeasurableSet (A ×ˢ ({(IStar, uStar)} : Set (InfoWindow Y U N × U))) :=
    hA_meas.prod (measurableSet_singleton (IStar, uStar))
  let I_arb : InfoWindow Y U N := (IStar.1, IStar.2)
  let φ : X × U → ℝ := fun xu ↦
    ((K_aug ^ (N + 1)) (xu.1, I_arb, xu.2) (A ×ˢ {(IStar, uStar)})).toReal
  have hφ_eq : ∀ s : AugState X Y U N,
      ((K_aug ^ (N + 1)) s (A ×ˢ {(IStar, uStar)})).toReal = φ (s.1, s.2.2) := fun s ↦ by
    dsimp only [φ]
    rw [augExplorationKernel_pow_succ_indep_window m h.sigma N s.1 s.2.1 I_arb s.2.2]
  have hφ_meas : Measurable φ :=
    (((K_aug ^ (N + 1)).measurable_coe hAS_meas).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_toReal
  have hφ_nn : ∀ xu, 0 ≤ φ xu := fun _ ↦ ENNReal.toReal_nonneg
  have hφ_le1 : ∀ xu, φ xu ≤ 1 := fun xu ↦
    ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hint_pos : 0 < ∫ p : X × U, φ p
      ∂((h.invariantMeasure : Measure X).prod (explorationActionMeasure h.sigma)) := by
    have : IsFiniteMeasure (explorationActionMeasure h.sigma) :=
      isFiniteMeasure_explorationActionMeasure h.sigma
    have hmap := augInvariantMeasure_map_stateAct m h N
    rw [← hmap, integral_map (by fun_prop) hφ_meas.aestronglyMeasurable]
    have hrew : (fun s : AugState X Y U N ↦ φ (s.1, s.2.2)) =
        fun s ↦ ((K_aug ^ (N + 1)) s (A ×ˢ {(IStar, uStar)})).toReal :=
      funext fun s ↦ (hφ_eq s).symm
    rw [hrew, integral_toReal ((K_aug ^ (N + 1)).measurable_coe hAS_meas).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    have hinv := (augExplorationKernel_invariant m h N).pow_comp (N + 1)
    have hl : (∫⁻ s, (K_aug ^ (N + 1)) s (A ×ˢ {(IStar, uStar)}) ∂piStar) =
        piStar (A ×ˢ {(IStar, uStar)}) := by
      rw [← Measure.bind_apply hAS_meas (K_aug ^ (N + 1)).measurable.aemeasurable, hinv]
    rw [hl]
    exact ENNReal.toReal_pos hslice_pos.ne' (measure_ne_top _ _)
  have hint_sum : (∫ p : X × U, φ p ∂((h.invariantMeasure : Measure X).prod
        (explorationActionMeasure h.sigma))) =
      ∑ u : U, h.sigma u * ∫ x, φ (x, u) ∂(h.invariantMeasure : Measure X) := by
    have : IsFiniteMeasure (explorationActionMeasure h.sigma) :=
      isFiniteMeasure_explorationActionMeasure h.sigma
    have hφ_int : Integrable φ ((h.invariantMeasure : Measure X).prod
        (explorationActionMeasure h.sigma)) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn p)]; exact hφ_le1 p)
    rw [integral_prod_symm _ hφ_int, integral_fintype hφ_int.integral_prod_right]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hreal_u : (explorationActionMeasure h.sigma).real {u} = h.sigma u := by
      rw [measureReal_def, explorationActionMeasure_def, FunLike.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single u]
      · simp [ENNReal.toReal_ofReal (h.sigma_pos u).le]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hmem; exact absurd (Finset.mem_univ u) hmem
    rw [smul_eq_mul, hreal_u]
  rw [hint_sum] at hint_pos
  have hex_u : ∃ u_good : U,
      0 < h.sigma u_good * ∫ x, φ (x, u_good) ∂(h.invariantMeasure : Measure X) := by
    by_contra hnone
    push Not at hnone
    have hle0 : (∑ u : U, h.sigma u * ∫ x, φ (x, u) ∂(h.invariantMeasure : Measure X)) ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ hnone u
    exact not_le_of_gt hint_pos hle0
  obtain ⟨u_good, hu_good_pos⟩ := hex_u
  have hxu_int_pos : 0 < ∫ x, φ (x, u_good) ∂(h.invariantMeasure : Measure X) := by
    by_contra hle0
    rw [not_lt] at hle0
    have hprod_le : h.sigma u_good * ∫ x, φ (x, u_good) ∂(h.invariantMeasure : Measure X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (h.sigma_pos u_good).le hle0
    exact not_le_of_gt hu_good_pos hprod_le
  have hex_n : ∃ n : ℕ,
      0 < (h.invariantMeasure : Measure X) {x | 1 / ((n : ℝ) + 1) ≤ φ (x, u_good)} := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ n : ℕ,
        (h.invariantMeasure : Measure X) {x | 1 / ((n : ℝ) + 1) ≤ φ (x, u_good)} = 0 :=
      fun n ↦ le_antisymm (hnone n) bot_le
    have hunion : {x : X | 0 < φ (x, u_good)} ⊆
        ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ φ (x, u_good)} := by
      intro x hx
      have hx' : 0 < φ (x, u_good) := hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
      exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    have hpos_null : (h.invariantMeasure : Measure X) {x | 0 < φ (x, u_good)} = 0 :=
      measure_mono_null hunion (measure_iUnion_null hzero)
    have hae0 : (fun x ↦ φ (x, u_good)) =ᵐ[(h.invariantMeasure : Measure X)] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x : X | ¬ φ (x, u_good) = 0} ⊆ {x | 0 < φ (x, u_good)} := fun x hx ↦
        lt_of_le_of_ne (hφ_nn (x, u_good)) (Ne.symm hx)
      exact measure_mono_null hsub hpos_null
    have hint0 : ∫ x, φ (x, u_good) ∂(h.invariantMeasure : Measure X) = 0 := by
      rw [integral_congr_ae hae0]; simp
    linarith
  obtain ⟨n_δ, hn_δ_pos⟩ := hex_n
  set δ : ℝ := 1 / ((n_δ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set G_X : Set X := {x | δ ≤ φ (x, u_good)}
  have hG_meas : MeasurableSet G_X :=
    measurableSet_le measurable_const (hφ_meas.comp (measurable_id.prodMk measurable_const))
  set P := markovChainLaw (Measure.dirac s₀) K_aug
  let M : ℕ := N + 1
  have hM : 0 < M := Nat.succ_pos N
  let S_N : Set (ℕ → AugState X Y U N) := {ω | ω M ∈ A ×ˢ {(IStar, uStar)}}
  have hSN_meas : MeasurableSet S_N := hAS_meas.preimage (measurable_pi_apply M)
  have hmod_ae : ∀ r : Fin M, ∀ᵐ ω ∂P,
      (∃ᶠ j in atTop, (ω (M * j + r.val)).1 ∈ G_X ∧ (ω (M * j + r.val)).2.2 = u_good) →
      ∃ᶠ j in atTop, ω (M * j + r.val) ∈ A ×ˢ {(IStar, uStar)} := by
    intro r
    let ℱ_r := subseqFiltration (Filtration.piLE (X := fun _ : ℕ ↦ AugState X Y U N)) M r.val
    let E_r : ℕ → Set (ℕ → AugState X Y U N) := fun j ↦
      {ω | ω (M * j + r.val) ∈ A ×ˢ {(IStar, uStar)}}
    have hEr_meas : ∀ j, MeasurableSet[ℱ_r j] (E_r j) := fun j ↦ by
      change MeasurableSet[Filtration.piLE (M * j + r.val)]
        ((fun ω : ℕ → AugState X Y U N ↦ ω (M * j + r.val)) ⁻¹' (A ×ˢ {(IStar, uStar)}))
      exact hAS_meas.preimage (Filtration.adapted_piLE (M * j + r.val))
    have hcond_r : ∀ j, condEventProb ℱ_r P E_r j =ᵐ[P] fun ω ↦
        φ ((ω (M * j + r.val)).1, (ω (M * j + r.val)).2.2) := fun j ↦ by
      have hidx : M * (j + 1) + r.val = (M * j + r.val) + M := by ring
      have hshift_eq : E_r (j + 1) = (shift (AugState X Y U N))^[M * j + r.val] ⁻¹' S_N := by
        ext ω
        simp only [E_r, S_N, Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, hidx,
          Nat.add_comm (M * j + r.val) M]
      have hce := Measure.condExp_indicator_shift_iterate_markovChainLaw (Measure.dirac s₀) K_aug
        (M * j + r.val) hSN_meas
      have hcond_eq' : condEventProb ℱ_r P E_r j =ᵐ[P] fun ω ↦
          (markovChainLaw (Measure.dirac (ω (M * j + r.val))) K_aug).real S_N := by
        simpa only [condEventProb_def, ℱ_r, subseqFiltration, hshift_eq] using hce
      refine hcond_eq'.mono fun ω hω ↦ ?_
      dsimp only at hω ⊢
      rw [hω, measureReal_def]
      dsimp only [S_N]
      change ((markovChainLaw (Measure.dirac (ω (M * j + r.val))) K_aug)
          ((fun ω' : ℕ → AugState X Y U N ↦ ω' M) ⁻¹' (A ×ˢ {(IStar, uStar)}))).toReal = _
      rw [← Measure.map_apply (measurable_pi_apply M) hAS_meas, Measure.markovChainLaw_map_eval,
        Measure.dirac_bind (K_aug ^ M).measurable]
      exact hφ_eq (ω (M * j + r.val))
    have hbc := MeasureTheory.ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := P) hEr_meas
    filter_upwards [hbc, ae_all_iff.mpr hcond_r] with ω hω_bc hω_cond hfreq_j
    have hnsum : ¬ Summable (fun j ↦ condEventProb ℱ_r P E_r j ω) := by
      intro hsum
      have htend := hsum.tendsto_atTop_zero
      obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ_pos)
      obtain ⟨j, hj_ge, hj_X, hj_u⟩ := (Filter.frequently_atTop.mp hfreq_j) J₀
      have hdist := hJ₀ j hj_ge
      rw [Real.dist_eq, sub_zero, hω_cond j, hj_u, abs_of_nonneg (hφ_nn _)] at hdist
      have hge : δ ≤ φ ((ω (M * j + r.val)).1, u_good) := hj_X
      linarith
    exact mem_limsup_iff_frequently_mem.mp (hω_bc.mpr hnsum)
  have hae_all : ∀ᵐ ω ∂P, ∃ᶠ t in atTop, ω t ∈ B := by
    have hxu := ae_frequently_state_and_action_mem m h N s₀ hG_meas hn_δ_pos u_good
    filter_upwards [hxu, ae_all_iff.mpr hmod_ae] with ω hω_xu hω_r
    obtain ⟨r, hr⟩ := frequently_exists_mod_of_frequently hω_xu M hM
    have hvisit := hω_r r hr
    rw [Filter.frequently_atTop] at hvisit ⊢
    intro T₀
    obtain ⟨j, hj_ge, hj_mem⟩ := hvisit T₀
    refine ⟨M * j + r.val, ?_, hAB hj_mem⟩
    have : j ≤ M * j := Nat.le_mul_of_pos_left j hM
    omega
  exact (prob_compl_eq_zero_iff (by
    rw [show {ω : ℕ → AugState X Y U N | ∃ᶠ t in atTop, ω t ∈ B} =
        ⋂ T₀ : ℕ, ⋃ t ≥ T₀, (fun ω : ℕ → AugState X Y U N ↦ ω t) ⁻¹' B by
      ext ω; simp [Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun t ↦
      MeasurableSet.iUnion fun _ ↦ hB.preimage (measurable_pi_apply t))).mp
    (ae_iff.mp hae_all)

end HarrisRecurrence

/-! ### Trajectory-Level Section 7 Q-Learning Convergence and Near-Optimality -/

section TrajectoryQLearning

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
variable [Fintype Y] [MeasurableSingletonClass Y] [Nonempty Y]
variable [Fintype U] [MeasurableSingletonClass U] [Nonempty U]

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass U] [Nonempty U] in
private lemma condExp_trajYNext_eq [Finite Y] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (ν : Measure (AugState X Y U N))
    [IsProbabilityMeasure ν] (k : ℕ) (I : InfoWindow Y U N) (u : U) (y' : Y) :
    let _ := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      (ω k).2.1 = I → (ω k).2.2 = u →
        MeasureTheory.condExp (Filtration.piLE k)
            (markovChainLaw ν (augExplorationKernel m h.sigma N))
            (((fun ω' : ℕ → AugState X Y U N ↦ ((ω' (k + 1)).2.1).1 (Fin.last N)) ⁻¹'
                {y'}).indicator (fun _ ↦ (1 : ℝ))) ω =
          obsProb m (pointBelief (ω k).1) u y' := by
  have := Fintype.ofFinite Y
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
  set K_aug := augExplorationKernel m h.sigma N
  let S : Set (ℕ → AugState X Y U N) := {ω'' | ((ω'' 1).2.1).1 (Fin.last N) = y'}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton y').preimage
      ((measurable_pi_apply (Fin.last N)).comp
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 1)))))
  have hpre_eq : ((fun ω' : ℕ → AugState X Y U N ↦ ((ω' (k + 1)).2.1).1 (Fin.last N)) ⁻¹' {y'}) =
      (shift (AugState X Y U N))^[k] ⁻¹' S := by
    ext ω'
    simp [S, shift_iterate_apply, Nat.add_comm k 1]
  rw [hpre_eq]
  have hce := Measure.condExp_indicator_shift_iterate_markovChainLaw ν K_aug k hS_meas
  refine hce.mono fun ω hω _ hu ↦ ?_
  have hω' : MeasureTheory.condExp (Filtration.piLE k)
      (markovChainLaw ν (augExplorationKernel m h.sigma N))
      (((shift (AugState X Y U N))^[k] ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) ω =
      (markovChainLaw (Measure.dirac (ω k)) K_aug).real S := hω
  rw [hω', measureReal_def]
  dsimp only [S]
  change ((markovChainLaw (Measure.dirac (ω k)) K_aug)
      ((fun ω'' : ℕ → AugState X Y U N ↦ ω'' 1) ⁻¹'
        ((fun s' : AugState X Y U N ↦ (s'.2.1).1 (Fin.last N)) ⁻¹' {y'}))).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply 1)
      ((measurableSet_singleton y').preimage
        ((measurable_pi_apply (Fin.last N)).comp (measurable_fst.comp (measurable_fst.comp
          measurable_snd)))),
    Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind K_aug.measurable]
  have hset_meas : MeasurableSet {s' : AugState X Y U N | (s'.2.1).1 (Fin.last N) = y'} :=
    (measurableSet_singleton y').preimage
      ((measurable_pi_apply (Fin.last N)).comp (measurable_fst.comp (measurable_fst.comp
        measurable_snd)))
  dsimp only [K_aug]
  change ((augExplorationKernel m h.sigma N (ω k))
      {s' : AugState X Y U N | (s'.2.1).1 (Fin.last N) = y'}).toReal = _
  rw [augExplorationKernel_apply m h.sigma N (ω k) hset_meas]
  have hsum_u : ∑ u' : U, ENNReal.ofReal (h.sigma u') = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u' _ ↦ (h.sigma_pos u').le), h.sum_sigma,
      ENNReal.ofReal_one]
  have hcongr : (fun x' : X ↦ ∑ y'' : Y, m.obsKernel x' {y''} *
        ∑ u' : U, ENNReal.ofReal (h.sigma u') *
          ({s' : AugState X Y U N | (s'.2.1).1 (Fin.last N) = y'}.indicator 1)
            (x', shiftInfoWindow (ω k).2.1 (ω k).2.2 y'', u')) =
      fun x' ↦ m.obsKernel x' {y'} := by
    ext x'
    rw [Finset.sum_eq_single y']
    · simp [shiftInfoWindow_obs_last, hsum_u]
    · intro y'' _ hy''
      simp [shiftInfoWindow_obs_last, hy'']
    · intro hmem; exact absurd (Finset.mem_univ y') hmem
  rw [hcongr, hu]
  have hobs : obsProb m (pointBelief (ω k).1) u y' =
      (∫⁻ x', m.obsKernel x' {y'} ∂(actionKernel m u (ω k).1)).toReal := by
    rw [obsProb_def, initObsProb_def, measureEval_apply, beliefStep_coe, pointBelief_coe,
      Measure.dirac_bind (actionKernel m u).measurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x' ↦ obsLikelihood_nonneg m y' x')
        (measurable_obsLikelihood m y').aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x' ↦ ?_
    rw [obsLikelihood_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hobs.symm

private lemma sum_range_nth_indicator_eq {p : ℕ → Prop} [DecidablePred p]
    (hp_inf : (Set.ofPred p).Infinite) (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (Nat.nth p n), if p k then f k else 0) =
      ∑ j ∈ Finset.range n, f (Nat.nth p j) := by
  have heq : ∑ k ∈ Finset.range (Nat.nth p n), (if p k then f k else 0) =
      ∑ k ∈ (Finset.range (Nat.nth p n)).filter p, f k := by
    rw [Finset.sum_filter]
  rw [heq]
  refine Finset.sum_bij (fun k _ ↦ Nat.count p k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hcnt ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_range]
    exact (Nat.nth_strictMono hp_inf).lt_iff_lt.mp (by rw [Nat.nth_count hk.2]; exact hk.1)
  · rw [Finset.mem_filter] at hk₁ hk₂
    rw [← Nat.nth_count hk₁.2, ← Nat.nth_count hk₂.2, hcnt]
  · rw [Finset.mem_range] at hj
    refine ⟨Nat.nth p j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Nat.nth_strictMono hp_inf) hj), Nat.nth_mem_of_infinite hp_inf j⟩, ?_⟩
    exact Nat.count_nth_of_infinite hp_inf j
  · rw [Finset.mem_filter] at hk
    rw [Nat.nth_count hk.2]

private lemma tendsto_nth_div_succ_of_cesaro_pos {p : ℕ → Prop} [DecidablePred p]
    (hp_inf : (Set.ofPred p).Infinite) {c : ℝ} (hc : 0 < c)
    (hces : Tendsto (fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, if p k then (1 : ℝ) else 0) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (Nat.nth p n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 c⁻¹) := by
  let e : ℕ → ℕ := Nat.nth p
  have he_top : Tendsto e atTop atTop := (Nat.nth_strictMono hp_inf).tendsto_atTop
  have hsub := hces.comp he_top
  have hsimp : (fun n : ℕ ↦ (e n : ℝ)⁻¹ * ∑ k ∈ Finset.range (e n), if p k then (1 : ℝ) else 0) =
      fun n : ℕ ↦ (n : ℝ) / (e n : ℝ) := by
    ext n
    rw [sum_range_nth_indicator_eq hp_inf (fun _ ↦ (1 : ℝ)) n, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, mul_comm, ← div_eq_mul_inv]
  change Tendsto (fun n : ℕ ↦
      (e n : ℝ)⁻¹ * ∑ k ∈ Finset.range (e n), if p k then (1 : ℝ) else 0) atTop (𝓝 c) at hsub
  rw [hsimp] at hsub
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hmul := hsub.mul hrat
  rw [mul_one] at hmul
  have hrec : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (e n : ℝ)) atTop (𝓝 c) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hinv := hrec.inv₀ hc.ne'
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [inv_div]

omit [Fintype Y] [Nonempty Y] [Nonempty U] in
private lemma ae_visit_infinite_and_cesaro_obsProb [Finite Y] (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) (N : ℕ) (ν : Measure (AugState X Y U N))
    [IsProbabilityMeasure ν] :
    let _ := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      (∀ I u, {k : ℕ | (ω k).2.1 = I ∧ (ω k).2.2 = u}.Infinite) ∧
      (∀ I u y', Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n,
          (obsProb m (pointBelief (ω (Nat.nth (fun k ↦ (ω k).2.1 = I ∧ (ω k).2.2 = u) j)).1)
              u y' -
            approxWindowObsProb m h.invariantMeasure I u y')) / ((n : ℝ) + 1)) atTop (𝓝 0)) := by
  classical
  have := Fintype.ofFinite Y
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
  have := isProbabilityMeasure_augInvariantMeasure m h N
  have hinv := augExplorationKernel_invariant m h N
  have hharris := augExplorationKernel_isHarrisRecurrent m h N
  let visitFn : InfoWindow Y U N → U → AugState X Y U N → ℝ :=
    fun I u s ↦ if s.2 = (I, u) then 1 else 0
  have hvisit_int : ∀ I u, Integrable (visitFn I u) (augInvariantMeasure m h N) := fun I u ↦ by
    have hset : MeasurableSet ((Set.univ : Set X) ×ˢ ({(I, u)} : Set (InfoWindow Y U N × U))) :=
      MeasurableSet.univ.prod (measurableSet_singleton (I, u))
    have heq : visitFn I u =
        (Set.univ ×ˢ ({(I, u)} : Set _)).indicator (1 : AugState X Y U N → ℝ) := by
      ext s; by_cases hs : s.2 = (I, u) <;> simp [visitFn, hs]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hset
  have hvisit_integral : ∀ I u,
      ∫ s, visitFn I u s ∂(augInvariantMeasure m h N) =
        (augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) := fun I u ↦ by
    have heq : visitFn I u =
        (Set.univ ×ˢ ({(I, u)} : Set _)).indicator (1 : AugState X Y U N → ℝ) := by
      ext s; by_cases hs : s.2 = (I, u) <;> simp [visitFn, hs]
    rw [heq, integral_indicator_one (MeasurableSet.univ.prod (measurableSet_singleton (I, u)))]
  have hvisit_ae : ∀ I u, ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, visitFn I u (ω k))
        atTop (𝓝 ((augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}))) := fun I u ↦ by
    have hces := hharris.ae_tendsto_cesaro hinv (hvisit_int I u) ν
    rwa [hvisit_integral I u] at hces
  have hobs_ae : ∀ I u y', ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, sliceObsProb m I u y' (ω k))
        atTop (𝓝 ((augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) *
          approxWindowObsProb m h.invariantMeasure I u y')) := fun I u y' ↦ by
    have hces := hharris.ae_tendsto_cesaro hinv (integrable_sliceObsProb m h N I u y') ν
    rwa [integral_sliceObsProb_augInvariantMeasure m h N I u y'] at hces
  filter_upwards [ae_all_iff.mpr fun p : InfoWindow Y U N × U ↦ hvisit_ae p.1 p.2,
    ae_all_iff.mpr fun p : InfoWindow Y U N × U × Y ↦ hobs_ae p.1 p.2.1 p.2.2]
    with ω hω_vis hω_obs
  have hc_pos : ∀ I u,
      0 < (augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) := fun I u ↦
    ENNReal.toReal_pos (augInvariantMeasure_slice_pos m h N I u).ne' (measure_ne_top _ _)
  have hinf : ∀ I u, {k : ℕ | (ω k).2.1 = I ∧ (ω k).2.2 = u}.Infinite := by
    intro I u
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨K, hK⟩ := hfin.bddAbove
    have hbd : ∀ M : ℕ, (∑ k ∈ Finset.range M, visitFn I u (ω k)) ≤ (K : ℝ) + 1 := fun M ↦ by
      have hsub : ∑ k ∈ Finset.range M, visitFn I u (ω k) ≤
          ∑ k ∈ Finset.range (K + 1), (1 : ℝ) := by
        calc
          ∑ k ∈ Finset.range M, visitFn I u (ω k)
              = ∑ k ∈ (Finset.range M).filter (fun k ↦ (ω k).2 = (I, u)), (1 : ℝ) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ _ ∈ Finset.range (K + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ zero_le_one)
                rw [Finset.mem_filter] at hk
                rw [Finset.mem_range]
                have hmem : k ∈ {k | (ω k).2.1 = I ∧ (ω k).2.2 = u} := Prod.ext_iff.mp hk.2
                exact Nat.lt_succ_of_le (hK hmem)
      simpa using hsub
    have htend0 : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, visitFn I u (ω k))
        atTop (𝓝 0) :=
      squeeze_zero (fun M ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
          (Finset.sum_nonneg fun k _ ↦ by dsimp only [visitFn]; split_ifs <;> norm_num))
        (fun M ↦ mul_le_mul_of_nonneg_left (hbd M) (inv_nonneg.mpr (Nat.cast_nonneg M)))
        (by simpa using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ((K : ℝ) + 1))
    have heq := tendsto_nhds_unique (hω_vis (I, u)) htend0
    exact (hc_pos I u).ne' heq
  refine ⟨hinf, fun I u y' ↦ ?_⟩
  let p : ℕ → Prop := fun k ↦ (ω k).2.1 = I ∧ (ω k).2.2 = u
  have hp_inf : (Set.ofPred p).Infinite := hinf I u
  have hvis_iff : ∀ k, (ω k).2 = (I, u) ↔ p k := fun k ↦ Prod.ext_iff
  have hvis_ces : Tendsto (fun M : ℕ ↦
      (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, if p k then (1 : ℝ) else 0)
      atTop (𝓝 ((augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}))) := by
    refine (hω_vis (I, u)).congr fun M ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [visitFn]; simp [hvis_iff]
  have hnth_lim := tendsto_nth_div_succ_of_cesaro_pos hp_inf (hc_pos I u) hvis_ces
  have hobs_sub : Tendsto (fun n : ℕ ↦
      (Nat.nth p n : ℝ)⁻¹ * ∑ k ∈ Finset.range (Nat.nth p n), sliceObsProb m I u y' (ω k))
      atTop (𝓝 ((augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) *
        approxWindowObsProb m h.invariantMeasure I u y')) :=
    (hω_obs (I, u, y')).comp (Nat.nth_strictMono hp_inf).tendsto_atTop
  have hprod := hobs_sub.mul hnth_lim
  have hlim_eq : (augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}) *
      approxWindowObsProb m h.invariantMeasure I u y' *
      ((augInvariantMeasure m h N).real (Set.univ ×ˢ {(I, u)}))⁻¹ =
      approxWindowObsProb m h.invariantMeasure I u y' := by
    field_simp [(hc_pos I u).ne']
  rw [hlim_eq] at hprod
  have hces_main : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range n,
        obsProb m (pointBelief (ω (Nat.nth p j)).1) u y') / ((n : ℝ) + 1))
      atTop (𝓝 (approxWindowObsProb m h.invariantMeasure I u y')) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_le : n ≤ Nat.nth p n := (Nat.nth_strictMono hp_inf).id_le n
    have he_ne : (Nat.nth p n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_eq : (∑ k ∈ Finset.range (Nat.nth p n), sliceObsProb m I u y' (ω k)) =
        ∑ j ∈ Finset.range n, obsProb m (pointBelief (ω (Nat.nth p j)).1) u y' := by
      have hcongr : (∑ k ∈ Finset.range (Nat.nth p n), sliceObsProb m I u y' (ω k)) =
          ∑ k ∈ Finset.range (Nat.nth p n),
            if p k then obsProb m (pointBelief (ω k).1) u y' else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : p k
          · have hk' : (ω k).2 = (I, u) := (hvis_iff k).mpr hk
            rw [sliceObsProb_of_eq m I u y' hk']
            split_ifs; rfl
          · have hk' : (ω k).2 ≠ (I, u) := mt (hvis_iff k).mp hk
            rw [sliceObsProb_of_ne m I u y' hk']
            split_ifs; rfl
      rw [hcongr]
      exact sum_range_nth_indicator_eq hp_inf
        (fun k ↦ obsProb m (pointBelief (ω k).1) u y') n
    rw [hsum_eq]
    field_simp [he_ne]
  have hconst_ces : Tendsto (fun n : ℕ ↦
      (∑ _ ∈ Finset.range n, approxWindowObsProb m h.invariantMeasure I u y') / ((n : ℝ) + 1))
      atTop (𝓝 (approxWindowObsProb m h.invariantMeasure I u y')) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
        approxWindowObsProb m h.invariantMeasure I u y')
        atTop (𝓝 (1 * approxWindowObsProb m h.invariantMeasure I u y')) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [one_mul] at hratio
    refine hratio.congr fun n ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hdiff := hces_main.sub hconst_ces
  rw [sub_self] at hdiff
  refine hdiff.congr fun n ↦ ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]

/-- Almost-sure convergence of finite-window Q-learning (`Section 7`, `L1344–1346`):
for any initial probability measure `ν` on `AugState X Y U N` under `QLearningExplorationAssump`,
almost every sample path of `augExplorationKernel m h.sigma N` visits every `(I, u)` infinitely
often and satisfies $\lim_{t \to \infty} Q_t(I, u) = Q^*(I, u)$ for every `(I, u)`. -/
theorem tendsto_finiteWindowQLearning_markov_ae (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (ν : Measure (AugState X Y U N)) [IsProbabilityMeasure ν] :
    let _ := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N), ∀ I u,
      Tendsto (fun t ↦ finiteWindowQIter m h.invariantMeasure β Q₀
        (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2) (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last N))
        t I u) atTop (𝓝 (approxOptimalQ m h.invariantMeasure β N I u)) := by
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ AugState X Y U N)
  have hX_meas : ∀ k, Measurable[ℱ k] (fun ω : ℕ → AugState X Y U N ↦ (ω k).1) := fun k ↦
    measurable_fst.comp (Filtration.adapted_piLE k)
  have hI_meas : ∀ k I, MeasurableSet[ℱ k] {ω : ℕ → AugState X Y U N | (ω k).2.1 = I} :=
    fun k I ↦ (measurableSet_singleton I).preimage
      (measurable_fst.comp (measurable_snd.comp (Filtration.adapted_piLE k)))
  have hU_meas : ∀ k u, MeasurableSet[ℱ k] {ω : ℕ → AugState X Y U N | (ω k).2.2 = u} :=
    fun k u ↦ (measurableSet_singleton u).preimage
      (measurable_snd.comp (measurable_snd.comp (Filtration.adapted_piLE k)))
  have hY_meas : ∀ k y',
      MeasurableSet[ℱ (k + 1)]
        {ω : ℕ → AugState X Y U N | ((ω (k + 1)).2.1).1 (Fin.last N) = y'} :=
    fun k y' ↦ (measurableSet_singleton y').preimage
      ((measurable_pi_apply (Fin.last N)).comp
        (measurable_fst.comp (measurable_fst.comp
          (measurable_snd.comp (Filtration.adapted_piLE (k + 1))))))
  have hconv := tendsto_finiteWindowQLearning_ae
    (μ := markovChainLaw ν (augExplorationKernel m h.sigma N)) (ℱ := ℱ)
    m h.invariantMeasure hβ₀ hβ₁ hbound Q₀ hX_meas hI_meas hU_meas hY_meas
    (fun k I u y' ↦ condExp_trajYNext_eq m h N ν k I u y')
  filter_upwards [hconv, ae_visit_infinite_and_cesaro_obsProb m h N ν]
    with ω hω_conv ⟨hω_inf, hω_ces⟩
  exact hω_conv hω_inf hω_ces

/-- Almost sure eventual Q-greediness of greedy policies derived from the trajectory Q-iterates
under `augExplorationKernel`: for `P`-almost every trajectory `ω`, every greedy selector `π ω t`
satisfies `IsQGreedyPolicy m h.invariantMeasure β N (π ω t)` for all sufficiently large `t`. -/
theorem eventually_qLearning_isQGreedyPolicy_markov_ae (m : POMDPModel X Y U)
    (h : QLearningExplorationAssump m) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (ν : Measure (AugState X Y U N)) [IsProbabilityMeasure ν]
    (π : (ℕ → AugState X Y U N) → ℕ → InfoWindow Y U N → U)
    (hπ : ∀ ω t I u,
      finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last N)) t I (π ω t I) ≤
        finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last N)) t I u) :
    let _ := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      ∀ᶠ t in atTop, IsQGreedyPolicy m h.invariantMeasure β N (π ω t) := by
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
  filter_upwards [tendsto_finiteWindowQLearning_markov_ae m h hβ₀ hβ₁ hbound Q₀ ν] with ω hω
  exact eventually_isQGreedyPolicy_of_tendsto m h.invariantMeasure hβ₀ hβ₁ N hω (hπ ω)

/-- Almost-sure eventual Wasserstein geometric near-optimality bound (`Section 7`, `L1347–1369`)
for greedy policies derived from trajectory Q-learning under `MainAssumption` and
`QLearningExplorationAssump`. -/
theorem eventually_qLearning_greedy_loss_le_wasserstein_markov_ae
    [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {m : POMDPModel X Y U} (ha : MainAssumption m) (h : QLearningExplorationAssump m)
    (z₀ : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ}
    (Q₀ : InfoWindow Y U N → U → ℝ) (ν : Measure (AugState X Y U N)) [IsProbabilityMeasure ν]
    (π : (ℕ → AugState X Y U N) → ℕ → InfoWindow Y U N → U)
    (hπ : ∀ ω t I u,
      finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last N)) t I (π ω t I) ≤
        finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last N)) t I u)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    let _ := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma N),
      ∀ᶠ t in atTop,
        initWindowExpectation m z₀ γ N (fun I₀ ↦
          |extStationaryPolicyValue m (π ω t) β ha.costBound (z₀, I₀) -
            extOptimalValue m β ha.costBound (z₀, I₀)|) ≤
          (2 * ((ha.costLip : ℝ) * (1 - β) + (ha.alpha : ℝ) * β * ha.costBound) / (1 - β) ^ 2) *
            (stateDiam X *
              ((ha.alpha : ℝ) * (stateDiam X / 2) *
                (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N) := by
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma N
  filter_upwards [eventually_qLearning_isQGreedyPolicy_markov_ae m h hβ₀ hβ₁
      ha.cost_bounded Q₀ ν π hπ] with ω hω
  exact hω.mono fun t ht ↦
    qGreedyPolicy_loss_le_wasserstein_geometric ha z₀ h.invariantMeasure hβ₀ hβ₁ N ht γ

/-- Almost-sure eventual Hilbert projective geometric near-optimality bound
(`Section 7`, `L1347–1369`) for greedy policies derived from trajectory Q-learning under
`MixingKernelAssumption` and `QLearningExplorationAssump`. -/
theorem eventually_qLearning_greedy_loss_le_hilbert_markov_ae
    {m : POMDPModel X Y U} (hm : MixingKernelAssumption m) (h : QLearningExplorationAssump m)
    (z₀ : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ}
    (Q₀ : InfoWindow Y U (N + 1) → U → ℝ)
    (ν : Measure (AugState X Y U (N + 1))) [IsProbabilityMeasure ν]
    (π : (ℕ → AugState X Y U (N + 1)) → ℕ → InfoWindow Y U (N + 1) → U)
    (hπ : ∀ ω t I u,
      finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last (N + 1))) t I (π ω t I) ≤
        finiteWindowQIter m h.invariantMeasure β Q₀ (fun k ↦ (ω k).2.1) (fun k ↦ (ω k).2.2)
          (fun k ↦ ((ω (k + 1)).2.1).1 (Fin.last (N + 1))) t I u)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    let _ :=
      isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma (N + 1)
    ∀ᵐ ω ∂markovChainLaw ν (augExplorationKernel m h.sigma (N + 1)),
      ∀ᶠ t in atTop,
        initWindowExpectation m z₀ γ (N + 1) (fun I₀ ↦
          |extStationaryPolicyValue m (π ω t) β C (z₀, I₀) -
            extOptimalValue m β C (z₀, I₀)|) ≤
          (2 * C / (1 - β) ^ 2) *
            ((supHilbertContractionRate hm) ^ N * ((2 / Real.log 3) * hilbertInitDiameter hm)) := by
  have := isMarkovKernel_augExplorationKernel m (fun v ↦ (h.sigma_pos v).le) h.sum_sigma (N + 1)
  filter_upwards [eventually_qLearning_isQGreedyPolicy_markov_ae m h hβ₀ hβ₁
      hbound Q₀ ν π hπ] with ω hω
  exact hω.mono fun t ht ↦
    qGreedyPolicy_loss_le_hilbert_geometric m hm z₀ h.invariantMeasure hβ₀ hβ₁ hbound N ht γ

end TrajectoryQLearning

section GreedySelector

variable {Y U : Type*} [Fintype U] [Nonempty U]

/-- Canonical Q-greedy policy extracted from a finite-window Q-table `Q : InfoWindow Y U N → U → ℝ`
selecting a minimizer in `argmin_u Q(I, u)`. -/
noncomputable def qTableGreedyPolicy {N : ℕ} (Q : InfoWindow Y U N → U → ℝ) :
    InfoWindow Y U N → U :=
  fun I ↦ Classical.choose (Finset.exists_min_image Finset.univ (fun u ↦ Q I u)
    Finset.univ_nonempty)

lemma qTableGreedyPolicy_le {N : ℕ} (Q : InfoWindow Y U N → U → ℝ)
    (I : InfoWindow Y U N) (u : U) :
    Q I (qTableGreedyPolicy Q I) ≤ Q I u :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun v ↦ Q I v)
    Finset.univ_nonempty)).2 u (Finset.mem_univ u)

end GreedySelector

section NonVacuityWitness

private noncomputable def symmetricBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_symmetricBoolMeasure :
    IsProbabilityMeasure symmetricBoolMeasure where
  measure_univ := by
    simp only [symmetricBoolMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← two_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private noncomputable def mixingQWitnessPomdp : POMDPModel Bool Bool Bool where
  transKernel := Kernel.const (Bool × Bool) symmetricBoolMeasure
  isMarkovKernel_trans :=
    have : IsProbabilityMeasure symmetricBoolMeasure := isProbabilityMeasure_symmetricBoolMeasure
    inferInstance
  obsKernel := Kernel.const Bool symmetricBoolMeasure
  isMarkovKernel_obs :=
    have : IsProbabilityMeasure symmetricBoolMeasure := isProbabilityMeasure_symmetricBoolMeasure
    inferInstance
  cost x u := if x = u then 0 else 1
  measurable_cost := measurable_of_finite _

/-- Joint non-vacuity witness showing that `MainAssumption`, `MixingKernelAssumption`, and
`QLearningExplorationAssump` hold simultaneously on a non-degenerate POMDP over `Bool`. -/
theorem exists_mixingKernelAssumption_and_qLearningExplorationAssump :
    let _ : MeasurableSpace Bool := ⊤
    let _ : MetricSpace Bool := {
      dist x y := if x = y then 0 else 1
      dist_self x := by simp
      dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle x y z := by cases x <;> cases y <;> cases z <;> simp
      eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h }
    ∃ m : POMDPModel Bool Bool Bool,
      Nonempty (MainAssumption m) ∧ Nonempty (MixingKernelAssumption m) ∧
        Nonempty (QLearningExplorationAssump m) := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MetricSpace Bool := {
    dist x y := if x = y then 0 else 1
    dist_self x := by simp
    dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
    dist_triangle x y z := by cases x <;> cases y <;> cases z <;> simp
    eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h }
  let m := mixingQWitnessPomdp
  have hsymm_prob : IsProbabilityMeasure symmetricBoolMeasure :=
    isProbabilityMeasure_symmetricBoolMeasure
  have hsymm_fin : IsFiniteMeasure symmetricBoolMeasure := inferInstance
  have hsymm_ne : symmetricBoolMeasure ≠ 0 := IsProbabilityMeasure.ne_zero _
  let zStar : BeliefSpace Bool := ⟨symmetricBoolMeasure, hsymm_prob⟩
  refine ⟨m, ⟨{
    alpha := 0
    trans_tv_lipschitz := fun x x' u ↦ by
      have hact : actionKernel m u x = actionKernel m u x' := rfl
      rw [hact, tvDist_self]; positivity
    costLip := 1
    cost_lipschitz := fun x x' u ↦ by
      cases x <;> cases x' <;> cases u <;> simp [m, mixingQWitnessPomdp, dist]
    costBound := 1
    costBound_nonneg := zero_le_one
    cost_bounded := fun x u ↦ by cases x <;> cases u <;> simp [m, mixingQWitnessPomdp] }⟩,
    ⟨{
      obsEps := 1 / 2
      obsEps_pos := by norm_num
      obsEps_le_one := by norm_num
      obs_lower := fun _ y ↦ by
        change (1 / 2 : ℝ) ≤ symmetricBoolMeasure.real {y}
        cases y <;> simp [symmetricBoolMeasure, Measure.real]
      transMixingEps := fun _ ↦ 1
      transMixingMeas := fun _ ↦ symmetricBoolMeasure
      trans_mixing := fun u ↦ by
        rw [isProjectiveMixingKernel_iff]
        refine ⟨one_pos, le_rfl, hsymm_fin, hsymm_ne, fun x A _ ↦ ?_⟩
        simp only [actionKernel_apply, m, mixingQWitnessPomdp, Kernel.const_apply,
          ENNReal.ofReal_one, inv_one, one_mul, le_refl, and_self] }⟩,
    ⟨{
      sigma := fun _ ↦ 1 / 2
      sigma_pos := fun _ ↦ by norm_num
      sum_sigma := by simp
      invariantMeasure := zStar
      invariantMeasure_spec := by
        ext A hA
        have hstep : ∀ u : Bool,
            ((beliefStep m zStar u : BeliefSpace Bool) : Measure Bool) A =
              symmetricBoolMeasure A := fun u ↦ by
          rw [beliefStep_coe, Measure.bind_apply hA (actionKernel m u).measurable.aemeasurable]
          simp only [actionKernel_apply, m, mixingQWitnessPomdp, Kernel.const_apply,
            lintegral_const, IsProbabilityMeasure.measure_univ, mul_one]
        rw [explorationStep_def, Fintype.sum_bool, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, hstep true, hstep false, ← add_mul,
          show ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 from by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num,
          one_mul]
        rfl
      harrisRecurrent := by
        have _ : IsMarkovKernel (explorationKernel m (fun _ : Bool ↦ (1 / 2 : ℝ))) :=
          isMarkovKernel_explorationKernel m (fun _ ↦ by norm_num) (by simp)
        have hker : explorationKernel m (fun _ : Bool ↦ (1 / 2 : ℝ)) =
            Kernel.const Bool symmetricBoolMeasure := by
          ext x A hA
          rw [explorationKernel_apply m _ x hA, Fintype.sum_bool, Kernel.const_apply]
          simp only [actionKernel_apply, m, mixingQWitnessPomdp, Kernel.const_apply]
          rw [← add_mul, show ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 from by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num, one_mul]
        have hinv : (explorationKernel m (fun _ : Bool ↦ (1 / 2 : ℝ))).Invariant
            (zStar : Measure Bool) := by
          rw [ProbabilityTheory.Kernel.Invariant, hker]
          ext A hA
          rw [Measure.bind_apply hA
            (Kernel.const Bool symmetricBoolMeasure).measurable.aemeasurable]
          simp only [Kernel.const_apply, lintegral_const, IsProbabilityMeasure.measure_univ,
            mul_one]
          rfl
        have hdoeb : IsDoeblinMinorized
            (explorationKernel m (fun _ : Bool ↦ (1 / 2 : ℝ))) 1 (zStar : Measure Bool) := by
          rw [hker]; exact ProbabilityTheory.isDoeblinMinorized_const _
        exact ProbabilityTheory.Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv fun x ↦ by
          have hcomp := hdoeb.tendsto_tvDist_pow_comp_invariant one_pos (μ := Measure.dirac x) hinv
          refine hcomp.congr fun n ↦ ?_
          change tvDist (((explorationKernel m fun _ : Bool ↦ (1 / 2 : ℝ)) ^ n) ∘ₘ
              Measure.dirac x) (zStar : Measure Bool) =
            tvDist (((explorationKernel m fun _ : Bool ↦ (1 / 2 : ℝ)) ^ n) x)
              (zStar : Measure Bool)
          rw [Measure.dirac_bind
            (explorationKernel m (fun _ : Bool ↦ (1 / 2 : ℝ)) ^ n).measurable x]
      obs_pos := fun _ y ↦ by
        change 0 < symmetricBoolMeasure.real {y}
        cases y <;> simp [symmetricBoolMeasure, Measure.real] }⟩⟩

end NonVacuityWitness

end Papers.arxiv_2409_04351
