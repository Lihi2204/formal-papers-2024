module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "The (n,k) game with
   heterogeneous agents", arXiv:2409.09364, https://arxiv.org/abs/2409.09364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09364.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Process.HittingTime

/-!
# Asynchronous Random-Follower Dynamics in the $(n, k)$ Game

This module formalizes the asynchronous random-follower results of Hsin-Lun Li,
*"The $(n, k)$ game with heterogeneous agents"* (`arXiv:2409.09364`), proved under standard Lean
axioms:

1. **Almost-sure finite-time decision with consentors (Unlabelled Lemma, lines 141–147)**:
   in the asynchronous $(n, k)$ game with $n_r$ rejectors, $n_c$ consentors, and $n - n_r - n_c$
   random followers, if $1 \leq n_c < k \leq n - n_r$, a decision is almost surely made in finite
   time.
2. **One-step drift and supermartingale property (Lemma `lemma:supermartingale`, lines 151–163)**:
   in the asynchronous $(n, k)$ game with $n_r$ rejectors and $n - n_r$ random followers
   ($2 \leq n$), the opinion count process $Z_t = \sum_{i \in [n]} x_i(t)$ satisfies
   $$\mathbb{E}[Z_{t+1} - Z_t] = -\frac{n_r \mathbb{E}[Z_t]}{n(n - 1)}$$
   and forms a supermartingale with respect to the canonical filtration (and a martingale when
   $n_r = 0$).
3. **Decision probability upper bound without consentors (Theorem `Thm:random follower`,
   lines 99–101 and 165–173)**: under the same hypotheses with $1 \leq k \leq n - n_r$, the
   probability of reaching a decision in finite time is at most $(n - n_r) / (2k)$.

## Main declarations

- `Papers.arxiv_2409_09364.IsConsistentOpinion`: invariant configuration predicate requiring all
  rejectors to hold `false` and all consentors to hold `true`.
- `Papers.arxiv_2409_09364.absorbedAsyncPMF` / `absorbedAsyncKernel`: absorbed transition law
  freezing trajectories upon entering a designated target set.
- `Papers.arxiv_2409_09364.ae_decidedInFiniteTime_of_one_le_consentor`: almost-sure finite-time
  decision when $1 \leq n_c < k \leq n - n_r$ (Unlabelled Lemma, lines 141–147).
- `Papers.arxiv_2409_09364.integral_opinionSum_succ_sub_eq`: exact one-step expected change of
  $Z_t$ (Lemma `lemma:supermartingale`, line 154).
- `Papers.arxiv_2409_09364.supermartingale_opinionSum`: supermartingale property of
  $(Z_t)_{t \geq 0}$ (Lemma `lemma:supermartingale`, line 156).
- `Papers.arxiv_2409_09364.martingale_opinionSum_of_roleCount_rejector_eq_zero`: martingale
  property of $(Z_t)_{t \geq 0}$ when $n_r = 0$ (line 163).
- `Papers.arxiv_2409_09364.prob_decidedInFiniteTime_le_randomFollower`: upper bound
  $(n - n_r) / (2k)$ on the finite-time decision probability (Theorem `Thm:random follower`,
  lines 99–101).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_09364

open Filter MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

public section

/-! ### Invariant Subspace and Absorbed Transition Kernel -/

/-- A configuration `x : Fin n → Bool` is consistent with `roles` if every rejector holds `false`
and every consentor holds `true`. -/
@[expose] def IsConsistentOpinion {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) : Prop :=
  (∀ i : Fin n, roles i = .rejector → x i = false) ∧
    (∀ i : Fin n, roles i = .consentor → x i = true)

theorem isConsistentOpinion_def {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) :
    IsConsistentOpinion roles x =
      ((∀ i : Fin n, roles i = .rejector → x i = false) ∧
        (∀ i : Fin n, roles i = .consentor → x i = true)) :=
  rfl

@[simp]
theorem isConsistentOpinion_iff {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) :
    IsConsistentOpinion roles x ↔
      (∀ i : Fin n, roles i = .rejector → x i = false) ∧
        (∀ i : Fin n, roles i = .consentor → x i = true) :=
  Iff.rfl

private lemma integral_pmf_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) :
    (∫ x : α, f x ∂p.toMeasure) = ∑ x : α, (p x).toReal * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), smul_eq_mul]

private lemma isConsistentOpinion_of_initOpinionPMF_ne_zero {n : ℕ} (roles : Fin n → AgentRole)
    {x : Fin n → Bool} (hx : initOpinionPMF roles x ≠ 0) :
    IsConsistentOpinion roles x := by
  rw [initOpinionPMF_apply, Finset.prod_ne_zero_iff] at hx
  refine ⟨fun i hr ↦ ?_, fun i hc ↦ ?_⟩
  · have hi := hx i (Finset.mem_univ i)
    rw [hr, initAgentPMF_rejector] at hi
    cases hxi : x i
    · rfl
    · simp [hxi] at hi
  · have hi := hx i (Finset.mem_univ i)
    rw [hc, initAgentPMF_consentor] at hi
    cases hxi : x i
    · simp [hxi] at hi
    · rfl

private lemma isConsistentOpinion_update_of_asyncStepPMF_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) {x y : Fin n → Bool} (hx : IsConsistentOpinion roles x)
    (hy : asyncStepPMF hn roles x y ≠ 0) :
    IsConsistentOpinion roles y := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [asyncStepPMF_def, PMF.bind_apply, tsum_fintype] at hy
  have hex_i : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      PMF.uniformFintype (Fin n) i *
        ((agentUpdatePMF hn (roles i) x i).map (Function.update x i)) y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (Finset.sum_eq_zero h)
  obtain ⟨i, _, hi⟩ := hex_i
  have hupd : ((agentUpdatePMF hn (roles i) x i).map (Function.update x i)) y ≠ 0 :=
    right_ne_zero_of_mul hi
  rw [PMF.map_apply, tsum_fintype] at hupd
  have hex_b : ∃ b : Bool, y = Function.update x i b ∧ agentUpdatePMF hn (roles i) x i b ≠ 0 := by
    by_contra h
    push Not at h
    refine hupd (Finset.sum_eq_zero fun b _ ↦ ?_)
    split_ifs with hyb
    · exact h b hyb
    · rfl
  obtain ⟨b, hy_eq, hb⟩ := hex_b
  subst hy_eq
  refine ⟨fun j hjr ↦ ?_, fun j hjc ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      rw [hjr, agentUpdatePMF_rejector] at hb
      cases b
      · rfl
      · simp at hb
    · rw [Function.update_of_ne hji]
      exact hx.1 j hjr
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      rw [hjc, agentUpdatePMF_consentor] at hb
      cases b
      · simp at hb
      · rfl
    · rw [Function.update_of_ne hji]
      exact hx.2 j hjc

private lemma asyncStepPMF_update_pos_of_randomFollower {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) (x : Fin n → Bool) {i j : Fin n}
    (hri : roles i = .randomFollower) (hij : j ≠ i) :
    0 < asyncStepPMF hn roles x (Function.update x i (x j)) := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : (Finset.univ.erase i).Nonempty := erase_nonempty_of_two_le hn i
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have h_unif_i : (0 : ℝ≥0∞) < PMF.uniformFintype (Fin n) i := by
    rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.inv_pos]
    exact ENNReal.natCast_ne_top n
  have h_unif_j : (0 : ℝ≥0∞) < PMF.uniformOfFinset (Finset.univ.erase i) hne j := by
    rw [PMF.uniformOfFinset_def, PMF.ofFinset_apply,
      Set.indicator_of_mem (Finset.mem_coe.mpr hj_mem), ENNReal.inv_pos]
    exact ENNReal.natCast_ne_top _
  have h_upd : (0 : ℝ≥0∞) < agentUpdatePMF hn (roles i) x i (x j) := by
    rw [hri, agentUpdatePMF_randomFollower, PMF.map_apply]
    refine lt_of_lt_of_le ?_ (le_tsum _ j)
    simpa [PMF.pure_apply] using h_unif_j
  rw [asyncStepPMF_def, PMF.bind_apply]
  refine lt_of_lt_of_le ?_ (le_tsum _ i)
  refine ENNReal.mul_pos h_unif_i.ne' ?_
  rw [PMF.map_apply]
  refine (lt_of_lt_of_le ?_ (le_tsum _ (x j))).ne'
  simpa [PMF.pure_apply] using h_upd

/-- Modified transition PMF that absorbs immediately upon entering `stopSet` and follows
`asyncStepPMF` elsewhere. -/
noncomputable def absorbedAsyncPMF {n : ℕ} (hn : 2 ≤ n) (stopSet : Set (Fin n → Bool))
    (roles : Fin n → AgentRole) (x : Fin n → Bool) : PMF (Fin n → Bool) := by
  classical
  exact if x ∈ stopSet then PMF.pure x else asyncStepPMF hn roles x

/-- Absorbed Markov transition kernel induced by `absorbedAsyncPMF`. -/
noncomputable def absorbedAsyncKernel {n : ℕ} (hn : 2 ≤ n) (stopSet : Set (Fin n → Bool))
    (roles : Fin n → AgentRole) : Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofPMF (absorbedAsyncPMF hn stopSet roles)

instance {n : ℕ} (hn : 2 ≤ n) (stopSet : Set (Fin n → Bool)) (roles : Fin n → AgentRole) :
    IsMarkovKernel (absorbedAsyncKernel hn stopSet roles) := by
  unfold absorbedAsyncKernel
  infer_instance

private lemma absorbedAsyncKernel_isAbsorbingState_of_mem {n : ℕ} (hn : 2 ≤ n)
    (stopSet : Set (Fin n → Bool)) (roles : Fin n → AgentRole) {x : Fin n → Bool}
    (hx : x ∈ stopSet) :
    (absorbedAsyncKernel hn stopSet roles).IsAbsorbingState x := by
  classical
  rw [Kernel.isAbsorbingState_iff]
  simp [absorbedAsyncKernel, absorbedAsyncPMF, hx, Kernel.ofPMF_apply, PMF.toMeasure_pure]

private lemma absorbedAsyncKernel_eq_asyncKernel_of_notMem {n : ℕ} (hn : 2 ≤ n)
    (stopSet : Set (Fin n → Bool)) (roles : Fin n → AgentRole) {x : Fin n → Bool}
    (hx : x ∉ stopSet) :
    absorbedAsyncKernel hn stopSet roles x = asyncKernel hn roles x := by
  classical
  rw [asyncKernel_def]
  simp [absorbedAsyncKernel, absorbedAsyncPMF, hx, Kernel.ofPMF_apply]

/-! ### Path-Law Coupling Before Exiting a Region -/

private lemma markovChainLaw_cylinder_eq_of_eqOn {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ κ' : Kernel S S) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {U : Set S} (heq : Set.EqOn κ κ' U) :
    ∀ (N : ℕ) (w : Fin (N + 1) → S), (∀ i : Fin N, w i.castSucc ∈ U) →
      markovChainLaw ν κ {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i} =
        markovChainLaw ν κ' {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i}
  | 0, w, _ => by
    have hset : {ω : ℕ → S | ∀ i : Fin 1, ω i = w i} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' {w 0} := by
      ext ω
      simp [Fin.forall_fin_one]
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (w 0)),
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (w 0)),
      markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  | N + 1, w, hwU => by
    let w' : Fin (N + 1) → S := fun i ↦ w i.castSucc
    let B : Set (ℕ → S) := {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w' i}
    have hsplit : {ω : ℕ → S | ∀ i : Fin (N + 2), ω i = w i} =
        B ∩ (fun ω : ℕ → S ↦ ω (N + 1)) ⁻¹' {w (Fin.last (N + 1))} := by
      ext ω
      simp only [B, w', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Fin.forall_fin_succ']
      tauto
    have hB_meas : MeasurableSet[Filtration.piLE N] B := by
      rw [Filtration.piLE_eq_comap_prefix]
      refine ⟨{w'}, measurableSet_singleton w', ?_⟩
      ext ω
      simp only [B, w', Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    have hB_eq : markovChainLaw ν κ B = markovChainLaw ν κ' B :=
      markovChainLaw_cylinder_eq_of_eqOn ν κ κ' heq N w' fun i ↦ hwU i.castSucc
    have hlast_mem : w (Fin.last N).castSucc ∈ U := hwU (Fin.last N)
    have hκ_last : κ (w (Fin.last N).castSucc) {w (Fin.last (N + 1))} =
        κ' (w (Fin.last N).castSucc) {w (Fin.last (N + 1))} := by
      rw [heq hlast_mem]
    have hconst (η : Kernel S S) [IsMarkovKernel η] :
        (∫⁻ ω in B, η (ω N) {w (Fin.last (N + 1))} ∂markovChainLaw ν η) =
          η (w (Fin.last N).castSucc) {w (Fin.last (N + 1))} * markovChainLaw ν η B := by
      have hcongr : Set.EqOn (fun ω : ℕ → S ↦ η (ω N) {w (Fin.last (N + 1))})
          (fun _ ↦ η (w (Fin.last N).castSucc) {w (Fin.last (N + 1))}) B := by
        intro ω hω
        have hωN : ω N = w (Fin.last N).castSucc := hω (Fin.last N)
        simp [hωN]
      rw [setLIntegral_congr_fun (Filtration.le Filtration.piLE N _ hB_meas) hcongr,
        setLIntegral_const]
    rw [hsplit,
      Measure.markovChainLaw_inter_preimage_eval_succ ν κ N hB_meas
        (measurableSet_singleton _),
      Measure.markovChainLaw_inter_preimage_eval_succ ν κ' N hB_meas
        (measurableSet_singleton _),
      hconst κ, hconst κ', hκ_last, hB_eq]

private lemma markovChainLaw_le_hittingAfter_eq_of_eqOn {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ κ' : Kernel S S) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {A : Set S} (heq : Set.EqOn κ κ' Aᶜ) (N : ℕ) :
    markovChainLaw ν κ {ω : ℕ → S | ∀ t ≤ N, ω t ∉ A} =
      markovChainLaw ν κ' {ω : ℕ → S | ∀ t ≤ N, ω t ∉ A} := by
  classical
  let _ := Fintype.ofFinite S
  let W : Finset (Fin (N + 1) → S) :=
    Finset.univ.filter fun w : Fin (N + 1) → S ↦ ∀ i : Fin (N + 1), w i ∉ A
  have hunion : {ω : ℕ → S | ∀ t ≤ N, ω t ∉ A} =
      ⋃ w ∈ W, {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i} := by
    ext ω
    simp only [W, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      refine ⟨fun i : Fin (N + 1) ↦ ω i, fun i ↦ hω i.1 (Nat.lt_succ_iff.mp i.2), fun _ ↦ rfl⟩
    · rintro ⟨w, hwA, hωw⟩ t ht
      rw [hωw ⟨t, Nat.lt_succ_of_le ht⟩]
      exact hwA ⟨t, Nat.lt_succ_of_le ht⟩
  have hdisj : (W : Set (Fin (N + 1) → S)).PairwiseDisjoint
      (fun w : Fin (N + 1) → S ↦ {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i}) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    funext i
    rw [← h₁ i, ← h₂ i]
  have hmeas (w : Fin (N + 1) → S) :
      MeasurableSet {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i} := by
    have heqSet : {ω : ℕ → S | ∀ i : Fin (N + 1), ω i = w i} =
        ⋂ i : Fin (N + 1), (fun ω : ℕ → S ↦ ω i) ⁻¹' {w i} := by
      ext ω
      simp
    rw [heqSet]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply (i : ℕ)) (measurableSet_singleton (w i))
  rw [hunion, measure_biUnion_finset hdisj (fun w _ ↦ hmeas w),
    measure_biUnion_finset hdisj (fun w _ ↦ hmeas w)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwA : ∀ i : Fin (N + 1), w i ∉ A := (Finset.mem_filter.mp hw).2
  exact markovChainLaw_cylinder_eq_of_eqOn ν κ κ' heq N w fun i ↦ hwA i.castSucc

private lemma ae_exists_mem_of_eqOn {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ κ' : Kernel S S) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {A : Set S} (heq : Set.EqOn κ κ' Aᶜ)
    (hae' : ∀ᵐ ω ∂markovChainLaw ν κ', ∃ N : ℕ, ω N ∈ A) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∃ N : ℕ, ω N ∈ A := by
  let μ := markovChainLaw ν κ
  let μ' := markovChainLaw ν κ'
  have hset : {ω : ℕ → S | ¬∃ N : ℕ, ω N ∈ A} = ⋂ N : ℕ, (fun ω : ℕ → S ↦ ω N) ⁻¹' Aᶜ := by
    ext ω
    simp
  have hpre (N : ℕ) :
      (⋂ t ≤ N, (fun ω : ℕ → S ↦ ω t) ⁻¹' Aᶜ) = {ω : ℕ → S | ∀ t ≤ N, ω t ∉ A} := by
    ext ω
    simp
  have hmeas (N : ℕ) : NullMeasurableSet ((fun ω : ℕ → S ↦ ω N) ⁻¹' Aᶜ) μ :=
    ((measurable_pi_apply N) (Set.toFinite Aᶜ).measurableSet).nullMeasurableSet
  have hmeas' (N : ℕ) : NullMeasurableSet ((fun ω : ℕ → S ↦ ω N) ⁻¹' Aᶜ) μ' :=
    ((measurable_pi_apply N) (Set.toFinite Aᶜ).measurableSet).nullMeasurableSet
  rw [ae_iff, hset,
    measure_iInter_eq_iInf_measure_iInter_le hmeas ⟨0, measure_ne_top μ _⟩]
  have h_inf :
      (⨅ N : ℕ, μ (⋂ t ≤ N, (fun ω : ℕ → S ↦ ω t) ⁻¹' Aᶜ)) =
        ⨅ N : ℕ, μ' (⋂ t ≤ N, (fun ω : ℕ → S ↦ ω t) ⁻¹' Aᶜ) := by
    congr 1
    ext N
    rw [hpre, markovChainLaw_le_hittingAfter_eq_of_eqOn ν κ κ' heq, ← hpre]
  rw [h_inf, ← measure_iInter_eq_iInf_measure_iInter_le hmeas' ⟨0, measure_ne_top μ' _⟩, ← hset]
  exact ae_iff.mp hae'

private lemma ae_forall_isConsistentOpinion {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles),
      ∀ t : ℕ, IsConsistentOpinion roles (ω t) := by
  let ν := (initOpinionPMF roles).toMeasure
  let κ := asyncKernel hn roles
  let μ := markovChainLaw ν κ
  have hstep (t : ℕ) :
      ∀ᵐ ω ∂μ, IsConsistentOpinion roles (ω t) → IsConsistentOpinion roles (ω (t + 1)) := by
    have hpair : μ.map (fun ω ↦ (ω t, ω (t + 1))) = (μ.map fun ω ↦ ω t) ⊗ₘ κ :=
      markovChainLaw_map_pair_succ ν κ t
    let B : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      {p | IsConsistentOpinion roles p.1 ∧ ¬IsConsistentOpinion roles p.2}
    have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
    have hzero : μ ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
        hB_meas, hpair, Measure.compProd_apply hB_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : IsConsistentOpinion roles x
      · have hsec : Prod.mk x ⁻¹' B = {y | ¬IsConsistentOpinion roles y} := by
          ext y
          simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
        rw [hsec, show κ x = asyncKernel hn roles x from rfl, asyncKernel_apply,
          PMF.toMeasure_apply_fintype]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy_cons : IsConsistentOpinion roles y
        · simp only [Set.mem_ofPred_eq, Set.indicator_apply_eq_zero]
          intro hnot
          exact absurd hy_cons hnot
        · have hy_zero : asyncStepPMF hn roles x y = 0 := by
            by_contra hne
            exact hy_cons (isConsistentOpinion_update_of_asyncStepPMF_ne_zero hn roles hx hne)
          simp [hy_zero]
      · have hsec : Prod.mk x ⁻¹' B = ∅ := by
          ext y
          simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          exact fun h ↦ absurd h hx
        rw [hsec, measure_empty]
        rfl
    rw [ae_iff]
    have hcompl : {ω : ℕ → Fin n → Bool |
        ¬(IsConsistentOpinion roles (ω t) → IsConsistentOpinion roles (ω (t + 1)))} =
        (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      tauto
    rw [hcompl]
    exact hzero
  have hzero_t : ∀ᵐ ω ∂μ, IsConsistentOpinion roles (ω 0) := by
    have hset0 : {ω : ℕ → Fin n → Bool | ¬IsConsistentOpinion roles (ω 0)} =
        (fun ω : ℕ → Fin n → Bool ↦ ω 0) ⁻¹' {x | ¬IsConsistentOpinion roles x} := rfl
    rw [ae_iff, hset0, ← Measure.map_apply (measurable_pi_apply 0)
      (Set.toFinite {x | ¬IsConsistentOpinion roles x}).measurableSet,
      markovChainLaw_map_eval_zero, PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx_cons : IsConsistentOpinion roles x
    · simp only [Set.mem_ofPred_eq, Set.indicator_apply_eq_zero]
      intro hnot
      exact absurd hx_cons hnot
    · have hx_zero : initOpinionPMF roles x = 0 := by
        by_contra hne
        exact hx_cons (isConsistentOpinion_of_initOpinionPMF_ne_zero roles hne)
      simp [hx_zero]
  filter_upwards [hzero_t, ae_all_iff.mpr hstep] with ω h0 hs t
  induction t with
  | zero => exact h0
  | succ t ih => exact hs t ih

/-! ### Unlabelled Lemma (lines 141–147): Almost-Sure Decision with Consentors -/

private lemma exists_false_randomFollower_of_not_decided {n k : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .randomFollower)
    (hk2 : k ≤ n - roleCount roles .rejector)
    {x : Fin n → Bool} (hx : IsConsistentOpinion roles x) (hnodec : ¬decided k x) :
    ∃ i : Fin n, roles i = .randomFollower ∧ x i = false := by
  by_contra hnot
  push Not at hnot
  have hsub : (Finset.univ.filter fun i : Fin n ↦ roles i ≠ .rejector) ⊆
      Finset.univ.filter fun i : Fin n ↦ x i = true := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hroles i with hjr | hjc | hjrf
    · exact absurd hjr hi
    · exact hx.2 i hjc
    · exact Bool.eq_true_of_not_eq_false (hnot i hjrf)
  have hpart : roleCount roles .rejector +
      (Finset.univ.filter fun i : Fin n ↦ roles i ≠ .rejector).card = n := by
    rw [roleCount_def, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum : (∑ i : Fin n, ((if roles i = .rejector then 1 else 0) +
        if roles i ≠ .rejector then 1 else 0)) = ∑ _i : Fin n, 1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : roles i = .rejector <;> simp [h]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hle : n - roleCount roles .rejector ≤ opinionCount x := by
    rw [opinionCount_def]
    calc n - roleCount roles .rejector
        = (Finset.univ.filter fun i : Fin n ↦ roles i ≠ .rejector).card := by omega
      _ ≤ (Finset.univ.filter fun i : Fin n ↦ x i = true).card := Finset.card_le_card hsub
  exact hnodec (le_trans hk2 hle)

private lemma opinionCount_update_false_to_true {n : ℕ} (x : Fin n → Bool) {i : Fin n}
    (hxi : x i = false) :
    opinionCount (Function.update x i true) = opinionCount x + 1 := by
  have hsum := opinionSum_update x i true
  simp only [opinionSum_eq_natCast, opinionVal_true, hxi, opinionVal_false, sub_zero] at hsum
  exact_mod_cast hsum

private lemma absorbedAsyncKernel_consentor_isAbsorbingChain {n k : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .randomFollower)
    (hnc : 1 ≤ roleCount roles .consentor)
    (hk2 : k ≤ n - roleCount roles .rejector) :
    (absorbedAsyncKernel hn
      {x | decided k x ∨ ¬IsConsistentOpinion roles x} roles).IsAbsorbingChain := by
  let stopSet : Set (Fin n → Bool) := {x | decided k x ∨ ¬IsConsistentOpinion roles x}
  let κ := absorbedAsyncKernel hn stopSet roles
  have hc_nonempty : (Finset.univ.filter fun i : Fin n ↦ roles i = .consentor).Nonempty := by
    rw [← Finset.card_pos, ← roleCount_def]
    exact hnc
  obtain ⟨ic, hic_mem⟩ := hc_nonempty
  have hic : roles ic = .consentor := (Finset.mem_filter.mp hic_mem).2
  have hreach_aux : ∀ d : ℕ, ∀ x : Fin n → Bool,
      IsConsistentOpinion roles x → k - opinionCount x ≤ d →
      ∃ y : Fin n → Bool, κ.IsAbsorbingState y ∧ κ.Reaches x y := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      have hdec : decided k x := by
        rw [decided_iff]
        omega
      exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles (Or.inl hdec),
        Kernel.Reaches.refl x⟩
    | succ d ih =>
      intro x hx hd
      by_cases hdec : decided k x
      · exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles (Or.inl hdec),
          Kernel.Reaches.refl x⟩
      · obtain ⟨irf, hirf, hxirf⟩ :=
          exists_false_randomFollower_of_not_decided roles hroles hk2 hx hdec
        have hne_ic : ic ≠ irf := by
          intro h
          rw [h, hirf] at hic
          cases hic
        let x' := Function.update x irf true
        have hx'_eq : x' = Function.update x irf (x ic) := by
          simp [x', hx.2 ic hic]
        have hpos : 0 < κ x {x'} := by
          have hnot_stop : x ∉ stopSet := by
            rintro (h1 | h2)
            · exact hdec h1
            · exact h2 hx
          rw [show κ x = absorbedAsyncKernel hn stopSet roles x from rfl,
            absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopSet roles hnot_stop,
            asyncKernel_def, Kernel.ofPMF_apply_singleton, hx'_eq]
          exact asyncStepPMF_update_pos_of_randomFollower hn roles x hirf hne_ic
        have hx' : IsConsistentOpinion roles x' := by
          refine ⟨fun j hjr ↦ ?_, fun j hjc ↦ ?_⟩
          · have hne : j ≠ irf := fun h ↦ by rw [h, hirf] at hjr; cases hjr
            simpa [x', Function.update_of_ne hne] using hx.1 j hjr
          · have hne : j ≠ irf := fun h ↦ by rw [h, hirf] at hjc; cases hjc
            simpa [x', Function.update_of_ne hne] using hx.2 j hjc
        have hcnt : opinionCount x' = opinionCount x + 1 :=
          opinionCount_update_false_to_true x hxirf
        have hlt : opinionCount x < k := by
          rw [decided_iff] at hdec
          omega
        obtain ⟨y, hy_abs, hy_reach⟩ := ih x' hx' (by omega)
        exact ⟨y, hy_abs, (Kernel.reaches_of_pos hpos).trans hy_reach⟩
  intro x
  by_cases hx : IsConsistentOpinion roles x
  · exact hreach_aux (k - opinionCount x) x hx le_rfl
  · exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles (Or.inr hx),
      Kernel.Reaches.refl x⟩

/-- **Unlabelled Lemma (lines 141–147 of `arXiv:2409.09364`)**: in the asynchronous $(n, k)$ game
with $n_r$ rejectors, $n_c$ consentors, and $n - n_r - n_c$ random followers, if
$1 \leq n_c < k \leq n - n_r$, then a decision is almost surely made in finite time. -/
theorem ae_decidedInFiniteTime_of_one_le_consentor {n k : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .randomFollower)
    (hnc : 1 ≤ roleCount roles .consentor)
    (hk1 : roleCount roles .consentor < k)
    (hk2 : k ≤ n - roleCount roles .rejector) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel (by omega) roles),
      decidedInFiniteTime k ω := by
  have hn : 2 ≤ n := by omega
  let ν := (initOpinionPMF roles).toMeasure
  let κ := asyncKernel hn roles
  let μ := markovChainLaw ν κ
  let stopSet : Set (Fin n → Bool) := {x | decided k x ∨ ¬IsConsistentOpinion roles x}
  let κ_abs := absorbedAsyncKernel hn stopSet roles
  let μ_abs := markovChainLaw ν κ_abs
  have habs_chain : κ_abs.IsAbsorbingChain :=
    absorbedAsyncKernel_consentor_isAbsorbingChain hn roles hroles hnc hk2
  have hae_stop_abs : ∀ᵐ ω ∂μ_abs, ∃ N : ℕ, ω N ∈ stopSet := by
    filter_upwards [Kernel.ae_eventually_isAbsorbingState_of_isAbsorbingChain habs_chain ν] with
      ω ⟨N, hN, _⟩
    refine ⟨N, ?_⟩
    by_contra hnot_stop
    have hnot_dec : ¬decided k (ω N) := fun h ↦ hnot_stop (Or.inl h)
    have hcons : IsConsistentOpinion roles (ω N) := by
      by_contra h
      exact hnot_stop (Or.inr h)
    obtain ⟨irf, hirf, hxirf⟩ :=
      exists_false_randomFollower_of_not_decided roles hroles hk2 hcons hnot_dec
    have hc_nonempty : (Finset.univ.filter fun i : Fin n ↦ roles i = .consentor).Nonempty := by
      rw [← Finset.card_pos, ← roleCount_def]
      exact hnc
    obtain ⟨ic, hic_mem⟩ := hc_nonempty
    have hic : roles ic = .consentor := (Finset.mem_filter.mp hic_mem).2
    have hne : ic ≠ irf := fun h ↦ by rw [h, hirf] at hic; cases hic
    let y := Function.update (ω N) irf (ω N ic)
    have hy_ne : y ≠ ω N := by
      intro hy
      have h1 := congrFun hy irf
      simp [y, hxirf, hcons.2 ic hic] at h1
    have hpos : 0 < κ_abs (ω N) {y} := by
      rw [show κ_abs (ω N) = absorbedAsyncKernel hn stopSet roles (ω N) from rfl,
        absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopSet roles hnot_stop,
        asyncKernel_def, Kernel.ofPMF_apply_singleton]
      exact asyncStepPMF_update_pos_of_randomFollower hn roles (ω N) hirf hne
    rw [Kernel.isAbsorbingState_iff] at hN
    rw [hN, Measure.dirac_apply' (ω N) (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy_ne.symm)] at hpos
    simp at hpos
  have h_hit_stop : ∀ᵐ ω ∂μ, ∃ N : ℕ, ω N ∈ stopSet :=
    ae_exists_mem_of_eqOn ν κ κ_abs
      (fun x hx ↦ (absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopSet roles hx).symm)
      hae_stop_abs
  filter_upwards [ae_forall_isConsistentOpinion hn roles, h_hit_stop] with ω hcons ⟨N, hN⟩
  rcases hN with hdec | hncons
  · exact ⟨N, hdec⟩
  · exact absurd (hcons N) hncons

/-! ### Lemma `lemma:supermartingale` (lines 151–163): One-Step Drift and Supermartingale -/

private lemma integral_asyncStepPMF_opinionSum {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower)
    {x : Fin n → Bool} (hx : ∀ i : Fin n, roles i = .rejector → x i = false) :
    (∑ y : Fin n → Bool, (asyncStepPMF hn roles x y).toReal * opinionSum y) =
      opinionSum x -
        (roleCount roles .rejector : ℝ) * opinionSum x / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [asyncStepPMF_sum_mul]
  have hstep_i (i : Fin n) :
      (∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal *
        opinionSum (Function.update x i b)) =
        opinionSum x - opinionVal (x i) +
          if roles i = .rejector then 0
          else (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1) := by
    simp_rw [opinionSum_update]
    have hprob_sum : (∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal) = 1 := by
      have hts := (agentUpdatePMF hn (roles i) x i).tsum_coe
      rw [tsum_bool] at hts
      rw [Fintype.sum_bool, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        add_comm, hts, ENNReal.toReal_one]
    have hlin :
        (∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal *
          (opinionSum x + opinionVal b - opinionVal (x i))) =
          opinionSum x - opinionVal (x i) +
            ∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal * opinionVal b := by
      have h1 : (∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal *
          (opinionSum x + opinionVal b - opinionVal (x i))) =
          (∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal) *
            (opinionSum x - opinionVal (x i)) +
          ∑ b : Bool, (agentUpdatePMF hn (roles i) x i b).toReal * opinionVal b := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [h1, hprob_sum, one_mul]
    rw [hlin]
    congr 1
    rcases hroles i with hri | hri
    · rw [hri, agentUpdatePMF_rejector]
      simp [PMF.pure_apply]
    · simp only [hri, reduceCtorEq, ↓reduceIte]
      have hne : (Finset.univ.erase i).Nonempty := erase_nonempty_of_two_le hn i
      have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      have h_exp_rf :
          (∑ b : Bool, (agentUpdatePMF hn .randomFollower x i b).toReal * opinionVal b) =
            ∑ j ∈ Finset.univ.erase i,
              (PMF.uniformOfFinset (Finset.univ.erase i) hne j).toReal * opinionVal (x j) := by
        simp only [agentUpdatePMF_randomFollower, PMF.map_apply, tsum_fintype,
          Fintype.sum_bool, opinionVal_true, opinionVal_false, mul_one, mul_zero, add_zero]
        rw [ENNReal.toReal_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        · rw [← zero_add (∑ j ∈ Finset.univ.erase i,
            ((PMF.uniformOfFinset (Finset.univ.erase i) hne) j).toReal * opinionVal (x j))]
          congr 1
          · have hnot : i ∉ Finset.univ.erase i := Finset.notMem_erase i Finset.univ
            have h0 : PMF.uniformOfFinset (Finset.univ.erase i)
                (erase_nonempty_of_two_le hn i) i = 0 := by
              rw [PMF.uniformOfFinset_def, PMF.ofFinset_apply,
                Set.indicator_of_notMem (Finset.mem_coe.not.mpr hnot)]
            split_ifs <;> simp [h0]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            cases hxj : x j <;> simp
        · intro j _
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top
      rw [h_exp_rf]
      have hunif_val (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
          (PMF.uniformOfFinset (Finset.univ.erase i) hne j).toReal = ((n : ℝ) - 1)⁻¹ := by
        rw [PMF.uniformOfFinset_def, PMF.ofFinset_apply,
          Set.indicator_of_mem (Finset.mem_coe.mpr hj), ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hcard_erase]
      have hsum_erase : (∑ j ∈ Finset.univ.erase i, opinionVal (x j)) =
          opinionSum x - opinionVal (x i) := by
        rw [opinionSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        ring
      calc ∑ j ∈ Finset.univ.erase i,
              (PMF.uniformOfFinset (Finset.univ.erase i) hne j).toReal * opinionVal (x j)
          = ∑ j ∈ Finset.univ.erase i, ((n : ℝ) - 1)⁻¹ * opinionVal (x j) :=
              Finset.sum_congr rfl fun j hj ↦ by rw [hunif_val j hj]
        _ = ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, opinionVal (x j) := by
              rw [← Finset.mul_sum]
        _ = (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1) := by
              rw [hsum_erase, div_eq_inv_mul]
  simp_rw [hstep_i]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum_val : (∑ i : Fin n, opinionVal (x i)) = opinionSum x := rfl
  have hsum_rej_val :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ roles i = .rejector), opinionVal (x i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [hx i (Finset.mem_filter.mp hi).2]
  have hsum_nonrej_val :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector), opinionVal (x i)) =
        opinionSum x := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ roles i = .rejector) (fun i ↦ opinionVal (x i))
    rw [hsum_rej_val, zero_add] at hsplit
    exact hsplit
  have hcard_nonrej :
      ((Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).card : ℝ) =
        (n : ℝ) - (roleCount roles .rejector : ℝ) := by
    have htot : roleCount roles .rejector +
        (Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).card = n := by
      rw [roleCount_def, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have hsum : (∑ i : Fin n, ((if roles i = .rejector then 1 else 0) +
          if ¬roles i = .rejector then 1 else 0)) = ∑ _i : Fin n, 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : roles i = .rejector <;> simp [h]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hnr_le : roleCount roles .rejector ≤ n := by omega
    have hsub : ((Finset.univ.filter fun i : Fin n ↦ ¬roles i = .rejector).card : ℝ) =
        ((n - roleCount roles .rejector : ℕ) : ℝ) := by
      congr 1; omega
    rw [hsub, Nat.cast_sub hnr_le]
  have hsum_ite :
      (∑ i : Fin n, if roles i = .rejector then (0 : ℝ)
        else (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1)) =
        ((n : ℝ) - (roleCount roles .rejector : ℝ) - 1) * opinionSum x / ((n : ℝ) - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ roles i = .rejector)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ roles i = .rejector),
        if roles i = .rejector then (0 : ℝ)
        else (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector),
        if roles i = .rejector then (0 : ℝ)
        else (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬roles i = .rejector),
          (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    rw [h1, zero_add, h2]
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_nonrej, ← Finset.sum_div,
      hsum_nonrej_val]
    field_simp [hn1_ne]
  have hsum_all :
      (∑ i : Fin n,
        (opinionSum x - opinionVal (x i) +
          if roles i = .rejector then 0
          else (opinionSum x - opinionVal (x i)) / ((n : ℝ) - 1))) =
        (n : ℝ) * opinionSum x -
          (roleCount roles .rejector : ℝ) * opinionSum x / ((n : ℝ) - 1) := by
    simp_rw [sub_add_eq_add_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_val, hsum_ite]
    field_simp [hn1_ne]
    ring
  rw [hsum_all]
  field_simp [hn_ne, hn1_ne]

private lemma measurable_opinionSum {n : ℕ} : Measurable (opinionSum (n := n)) :=
  measurable_of_countable _

private lemma integrable_opinionSum_eval {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (t : ℕ) :
    Integrable
      (fun ω : ℕ → Fin n → Bool ↦ opinionSum (ω t))
      (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) := by
  refine Integrable.of_bound
    (measurable_opinionSum.comp (measurable_pi_apply t)).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (opinionSum_nonneg (ω t))]
  exact opinionSum_le (ω t)

private lemma condExp_opinionSum_succ_ae {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower) (t : ℕ) :
    (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles))[
      fun ω : ℕ → Fin n → Bool ↦ opinionSum (ω (t + 1)) | Filtration.piLE t] =ᵐ[
      markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)]
      fun ω : ℕ → Fin n → Bool ↦
        opinionSum (ω t) -
          (roleCount roles .rejector : ℝ) * opinionSum (ω t) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let ν := (initOpinionPMF roles).toMeasure
  let κ := asyncKernel hn roles
  let μ := markovChainLaw ν κ
  have hmc : IsMarkovChain Filtration.piLE (fun s (ω : ℕ → Fin n → Bool) ↦ ω s) κ μ :=
    isMarkovChain_markovChainLaw ν κ
  have hb : ∃ C : ℝ, ∀ x : Fin n → Bool, ‖opinionSum x‖ ≤ C :=
    ⟨(n : ℝ), fun x ↦ by
      rw [Real.norm_of_nonneg (opinionSum_nonneg x)]
      exact opinionSum_le x⟩
  have hcond := hmc.condExp_add t 1 measurable_opinionSum hb
  rw [pow_one] at hcond
  filter_upwards [hcond, ae_forall_isConsistentOpinion hn roles] with ω hω hcons
  rw [hω, show κ (ω t) = asyncKernel hn roles (ω t) from rfl, asyncKernel_apply,
    integral_pmf_toMeasure]
  exact integral_asyncStepPMF_opinionSum hn roles hroles (hcons t).1

/-- **One-step expected opinion change (Lemma `lemma:supermartingale`, line 154)**: in the
asynchronous $(n, k)$ game with $n_r$ rejectors and $n - n_r$ random followers ($2 \leq n$),
$$\mathbb{E}[Z_{t+1} - Z_t] = -\frac{n_r \mathbb{E}[Z_t]}{n(n - 1)}.$$ -/
theorem integral_opinionSum_succ_sub_eq {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower) (t : ℕ) :
    (∫ ω : ℕ → Fin n → Bool, (opinionSum (ω (t + 1)) - opinionSum (ω t))
      ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) =
      -(roleCount roles .rejector : ℝ) *
        (∫ ω : ℕ → Fin n → Bool, opinionSum (ω t)
          ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hint1 : Integrable (fun ω : ℕ → Fin n → Bool ↦ opinionSum (ω (t + 1))) μ :=
    integrable_opinionSum_eval hn roles (t + 1)
  have hint0 : Integrable (fun ω : ℕ → Fin n → Bool ↦ opinionSum (ω t)) μ :=
    integrable_opinionSum_eval hn roles t
  have hcond_int : (∫ ω, opinionSum (ω (t + 1)) ∂μ) =
      ∫ ω, (μ[fun ω' ↦ opinionSum (ω' (t + 1)) | Filtration.piLE t]) ω ∂μ :=
    (integral_condExp (Filtration.le Filtration.piLE t)).symm
  rw [integral_sub hint1 hint0, hcond_int,
    integral_congr_ae (condExp_opinionSum_succ_ae hn roles hroles t)]
  have hint_drift : Integrable (fun ω : ℕ → Fin n → Bool ↦
      (roleCount roles .rejector : ℝ) * opinionSum (ω t) / ((n : ℝ) * ((n : ℝ) - 1))) μ := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hint0.const_mul ((roleCount roles .rejector : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
  rw [integral_sub hint0 hint_drift]
  have hmul : (∫ ω : ℕ → Fin n → Bool,
      (roleCount roles .rejector : ℝ) * opinionSum (ω t) / ((n : ℝ) * ((n : ℝ) - 1)) ∂μ) =
      (roleCount roles .rejector : ℝ) * (∫ ω, opinionSum (ω t) ∂μ) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hpt : (fun ω : ℕ → Fin n → Bool ↦
        (roleCount roles .rejector : ℝ) * opinionSum (ω t) / ((n : ℝ) * ((n : ℝ) - 1))) =
        fun ω ↦ ((roleCount roles .rejector : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          opinionSum (ω t) := by
      ext ω; ring
    rw [hpt, integral_const_mul]
    ring
  rw [hmul]
  ring

/-- **Supermartingale property (Lemma `lemma:supermartingale`, line 156)**: in the asynchronous
$(n, k)$ game with $n_r$ rejectors and $n - n_r$ random followers ($2 \leq n$), the opinion sum
process $(Z_t)_{t \geq 0}$ is a supermartingale with respect to the canonical filtration. -/
theorem supermartingale_opinionSum {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower) :
    Supermartingale
      (fun (t : ℕ) (ω : ℕ → Fin n → Bool) ↦ opinionSum (ω t))
      Filtration.piLE
      (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hadp : StronglyAdapted Filtration.piLE
      (fun (t : ℕ) (ω : ℕ → Fin n → Bool) ↦ opinionSum (ω t)) := fun t ↦
    measurable_opinionSum.stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin n → Bool) t)
  refine supermartingale_nat hadp (integrable_opinionSum_eval hn roles) fun t ↦ ?_
  filter_upwards [condExp_opinionSum_succ_ae hn roles hroles t] with ω hω
  rw [hω]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum_nonneg : 0 ≤ (roleCount roles .rejector : ℝ) * opinionSum (ω t) :=
    mul_nonneg (Nat.cast_nonneg _) (opinionSum_nonneg (ω t))
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hdrift_nonneg : 0 ≤
      (roleCount roles .rejector : ℝ) * opinionSum (ω t) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg hnum_nonneg hden_pos.le
  linarith

/-- **Martingale property without rejectors (`arXiv:2409.09364`, line 163)**: when all agents are
random followers ($n_r = 0$), $(Z_t)_{t \geq 0}$ is a martingale. -/
theorem martingale_opinionSum_of_roleCount_rejector_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower)
    (hnr : roleCount roles .rejector = 0) :
    Martingale
      (fun (t : ℕ) (ω : ℕ → Fin n → Bool) ↦ opinionSum (ω t))
      Filtration.piLE
      (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hadp : StronglyAdapted Filtration.piLE
      (fun (t : ℕ) (ω : ℕ → Fin n → Bool) ↦ opinionSum (ω t)) := fun t ↦
    measurable_opinionSum.stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin n → Bool) t)
  refine martingale_nat hadp (integrable_opinionSum_eval hn roles) fun t ↦ ?_
  filter_upwards [condExp_opinionSum_succ_ae hn roles hroles t] with ω hω
  rw [hω, hnr]
  norm_num

/-! ### Theorem `Thm:random follower` (lines 99–101 and 165–173): Decision Probability Bound -/

private lemma opinionCount_update_true_to_false {n : ℕ} (x : Fin n → Bool) {i : Fin n}
    (hxi : x i = true) :
    opinionCount (Function.update x i false) = opinionCount x - 1 := by
  have hsum := opinionSum_update x i false
  simp only [opinionSum_eq_natCast, opinionVal_false, hxi, opinionVal_true] at hsum
  have hpos : 1 ≤ opinionCount x := by
    rw [opinionCount_def, Finset.one_le_card]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
  have hnat : opinionCount (Function.update x i false) + 1 = opinionCount x := by
    exact_mod_cast (by linarith : (opinionCount (Function.update x i false) : ℝ) + 1 =
      (opinionCount x : ℝ))
  omega

private lemma absorbedAsyncKernel_noConsentor_isAbsorbingChain {n k : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower)
    (hk2 : k ≤ n - roleCount roles .rejector) :
    (absorbedAsyncKernel hn {x | decided k x ∨ opinionCount x = 0 ∨
      ¬IsConsistentOpinion roles x} roles).IsAbsorbingChain := by
  let stopSet : Set (Fin n → Bool) :=
    {x | decided k x ∨ opinionCount x = 0 ∨ ¬IsConsistentOpinion roles x}
  let κ := absorbedAsyncKernel hn stopSet roles
  have hreach_aux : ∀ m : ℕ, ∀ x : Fin n → Bool,
      IsConsistentOpinion roles x → opinionCount x ≤ m →
      ∃ y : Fin n → Bool, κ.IsAbsorbingState y ∧ κ.Reaches x y := by
    intro m
    induction m with
    | zero =>
      intro x hx hm
      have h0 : opinionCount x = 0 := Nat.eq_zero_of_le_zero hm
      exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles (Or.inr (Or.inl h0)),
        Kernel.Reaches.refl x⟩
    | succ m ih =>
      intro x hx hm
      by_cases hstop : x ∈ stopSet
      · exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles hstop,
          Kernel.Reaches.refl x⟩
      · have hnot_dec : ¬decided k x := fun h ↦ hstop (Or.inl h)
        have hne_zero : opinionCount x ≠ 0 := fun h ↦ hstop (Or.inr (Or.inl h))
        have h1_nonempty : (Finset.univ.filter fun i : Fin n ↦ x i = true).Nonempty := by
          rw [← Finset.card_pos, ← opinionCount_def]
          exact Nat.pos_of_ne_zero hne_zero
        obtain ⟨i₁, hi₁_mem⟩ := h1_nonempty
        have hxi₁ : x i₁ = true := (Finset.mem_filter.mp hi₁_mem).2
        have hri₁ : roles i₁ = .randomFollower := by
          rcases hroles i₁ with hr | hrf
          · exfalso
            have := hx.1 i₁ hr
            simp [hxi₁] at this
          · exact hrf
        have hlt_n : opinionCount x < n := by
          rw [decided_iff] at hnot_dec
          omega
        have h0_exists : ∃ i₀ : Fin n, x i₀ = false := by
          by_contra hnot
          push Not at hnot
          have hall : (Finset.univ.filter fun i : Fin n ↦ x i = true) = Finset.univ := by
            ext i
            simp [Bool.eq_true_of_not_eq_false (hnot i)]
          rw [opinionCount_def, hall, Finset.card_univ, Fintype.card_fin] at hlt_n
          omega
        obtain ⟨i₀, hxi₀⟩ := h0_exists
        have hne_i : i₀ ≠ i₁ := by
          intro h
          rw [h, hxi₁] at hxi₀
          cases hxi₀
        let x' := Function.update x i₁ false
        have hx'_eq : x' = Function.update x i₁ (x i₀) := by
          simp [x', hxi₀]
        have hpos : 0 < κ x {x'} := by
          rw [show κ x = absorbedAsyncKernel hn stopSet roles x from rfl,
            absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopSet roles hstop,
            asyncKernel_def, Kernel.ofPMF_apply_singleton, hx'_eq]
          exact asyncStepPMF_update_pos_of_randomFollower hn roles x hri₁ hne_i
        have hx' : IsConsistentOpinion roles x' := by
          refine ⟨fun j hjr ↦ ?_, fun j hjc ↦ ?_⟩
          · have hne : j ≠ i₁ := fun h ↦ by rw [h, hri₁] at hjr; cases hjr
            simpa [x', Function.update_of_ne hne] using hx.1 j hjr
          · rcases hroles j with hjr | hjrf
            · rw [hjr] at hjc; cases hjc
            · rw [hjrf] at hjc; cases hjc
        have hcnt : opinionCount x' = opinionCount x - 1 :=
          opinionCount_update_true_to_false x hxi₁
        obtain ⟨y, hy_abs, hy_reach⟩ := ih x' hx' (by omega)
        exact ⟨y, hy_abs, (Kernel.reaches_of_pos hpos).trans hy_reach⟩
  intro x
  by_cases hx : IsConsistentOpinion roles x
  · exact hreach_aux (opinionCount x) x hx le_rfl
  · exact ⟨x, absorbedAsyncKernel_isAbsorbingState_of_mem hn stopSet roles (Or.inr (Or.inr hx)),
      Kernel.Reaches.refl x⟩

private lemma ae_zero_closed_noConsentor {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles),
      ∀ t s : ℕ, t ≤ s → opinionCount (ω t) = 0 → opinionCount (ω s) = 0 := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ν := (initOpinionPMF roles).toMeasure
  let κ := asyncKernel hn roles
  let μ := markovChainLaw ν κ
  have hstep (t : ℕ) :
      ∀ᵐ ω ∂μ, opinionCount (ω t) = 0 → opinionCount (ω (t + 1)) = 0 := by
    have hpair : μ.map (fun ω ↦ (ω t, ω (t + 1))) = (μ.map fun ω ↦ ω t) ⊗ₘ κ :=
      markovChainLaw_map_pair_succ ν κ t
    let B : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      {p | opinionCount p.1 = 0 ∧ opinionCount p.2 ≠ 0}
    have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
    have hzero : μ ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
        hB_meas, hpair, Measure.compProd_apply hB_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx0 : opinionCount x = 0
      · have hall_false : ∀ j : Fin n, x j = false := by
          intro j
          by_contra hne
          have hmem : j ∈ Finset.univ.filter fun i : Fin n ↦ x i = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Bool.eq_true_of_not_eq_false hne⟩
          have hpos : 0 < opinionCount x := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        have hsec : Prod.mk x ⁻¹' B = {y | opinionCount y ≠ 0} := by
          ext y
          simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx0, h⟩⟩
        rw [hsec, show κ x = asyncKernel hn roles x from rfl, asyncKernel_apply,
          PMF.toMeasure_apply_fintype]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy0 : opinionCount y = 0
        · simp [hy0]
        · have hy_zero : asyncStepPMF hn roles x y = 0 := by
            by_contra hne
            rw [asyncStepPMF_def, PMF.bind_apply, tsum_fintype] at hne
            have hex_i : ∃ i ∈ (Finset.univ : Finset (Fin n)),
                PMF.uniformFintype (Fin n) i *
                  ((agentUpdatePMF hn (roles i) x i).map (Function.update x i)) y ≠ 0 := by
              by_contra h
              push Not at h
              exact hne (Finset.sum_eq_zero h)
            obtain ⟨i, _, hi⟩ := hex_i
            have hupd : ((agentUpdatePMF hn (roles i) x i).map (Function.update x i)) y ≠ 0 :=
              right_ne_zero_of_mul hi
            rw [PMF.map_apply, tsum_fintype] at hupd
            have hex_b : ∃ b : Bool,
                y = Function.update x i b ∧ agentUpdatePMF hn (roles i) x i b ≠ 0 := by
              by_contra h
              push Not at h
              refine hupd (Finset.sum_eq_zero fun b _ ↦ ?_)
              split_ifs with hyb
              · exact h b hyb
              · rfl
            obtain ⟨b, hyb, hb⟩ := hex_b
            have hb_false : b = false := by
              rcases hroles i with hri | hri
              · rw [hri, agentUpdatePMF_rejector] at hb
                cases b
                · rfl
                · simp at hb
              · rw [hri, agentUpdatePMF_randomFollower, PMF.map_apply, tsum_fintype] at hb
                have hex_j : ∃ j : Fin n, b = x j := by
                  by_contra h
                  push Not at h
                  refine hb (Finset.sum_eq_zero fun j _ ↦ ?_)
                  split_ifs with hbx
                  · exact absurd hbx (h j)
                  · rfl
                obtain ⟨j, hbx⟩ := hex_j
                rw [hbx, hall_false j]
            have hy_eq : y = Function.update x i false := by
              rw [hyb, hb_false]
            have hy_all_false : ∀ j : Fin n, y j = false := by
              intro j
              rw [hy_eq]
              by_cases hji : j = i
              · subst hji; simp
              · rw [Function.update_of_ne hji, hall_false j]
            have hy_cnt0 : opinionCount y = 0 := by
              rw [opinionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _
              simp [hy_all_false j]
            exact hy0 hy_cnt0
          simp [hy_zero]
      · have hsec : Prod.mk x ⁻¹' B = ∅ := by
          ext y
          simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          exact fun h ↦ absurd h hx0
        rw [hsec]
        simp
    rw [ae_iff]
    have hcompl : {ω : ℕ → Fin n → Bool |
        ¬(opinionCount (ω t) = 0 → opinionCount (ω (t + 1)) = 0)} =
        (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      tauto
    rw [hcompl]
    exact hzero
  filter_upwards [ae_all_iff.mpr hstep] with ω hs t s hts ht
  induction s, hts using Nat.le_induction with
  | base => exact ht
  | succ s _ ih => exact hs s ih

/-- **Theorem `Thm:random follower` (lines 99–101 and 165–173 of `arXiv:2409.09364`)**: in the
asynchronous $(n, k)$ game consisting of $n_r$ rejectors and $n - n_r$ random followers
($2 \leq n$), for any threshold $1 \leq k \leq n - n_r$, the probability of a decision being
made in finite time is at most $(n - n_r) / (2k)$. -/
theorem prob_decidedInFiniteTime_le_randomFollower {n k : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n, roles i = .rejector ∨ roles i = .randomFollower)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - roleCount roles .rejector) :
    (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)).real
      {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} ≤
      ((n - roleCount roles .rejector : ℕ) : ℝ) / (2 * (k : ℝ)) := by
  let ν := (initOpinionPMF roles).toMeasure
  let κ := asyncKernel hn roles
  let μ := markovChainLaw ν κ
  let Z : ℕ → (ℕ → Fin n → Bool) → ℝ := fun t ω ↦ opinionSum (ω t)
  let A_stop : Set (Fin n → Bool) := {x | decided k x ∨ opinionCount x = 0}
  let τ : (ℕ → Fin n → Bool) → ℕ∞ := hittingAfter (fun t ω ↦ ω t) A_stop 0
  have hA_meas : MeasurableSet A_stop := (Set.toFinite A_stop).measurableSet
  have hτ : IsStoppingTime Filtration.piLE τ :=
    Adapted.isStoppingTime_hittingAfter Filtration.adapted_piLE hA_meas
  have hZ_super : Supermartingale Z Filtration.piLE μ :=
    supermartingale_opinionSum hn roles hroles
  let stopAll : Set (Fin n → Bool) :=
    {x | decided k x ∨ opinionCount x = 0 ∨ ¬IsConsistentOpinion roles x}
  let κ_abs := absorbedAsyncKernel hn stopAll roles
  let μ_abs := markovChainLaw ν κ_abs
  have habs_chain : κ_abs.IsAbsorbingChain :=
    absorbedAsyncKernel_noConsentor_isAbsorbingChain hn roles hroles hk2
  have hae_stopAll : ∀ᵐ ω ∂μ_abs, ∃ N : ℕ, ω N ∈ stopAll := by
    filter_upwards [Kernel.ae_eventually_isAbsorbingState_of_isAbsorbingChain habs_chain ν] with
      ω ⟨N, hN, _⟩
    refine ⟨N, ?_⟩
    by_contra hnot_stop
    have hnot_dec : ¬decided k (ω N) := fun h ↦ hnot_stop (Or.inl h)
    have hne0 : opinionCount (ω N) ≠ 0 := fun h ↦ hnot_stop (Or.inr (Or.inl h))
    have hcons : IsConsistentOpinion roles (ω N) := by
      by_contra h; exact hnot_stop (Or.inr (Or.inr h))
    have h1_nonempty : (Finset.univ.filter fun i : Fin n ↦ ω N i = true).Nonempty := by
      rw [← Finset.card_pos, ← opinionCount_def]
      exact Nat.pos_of_ne_zero hne0
    obtain ⟨i₁, hi₁_mem⟩ := h1_nonempty
    have hxi₁ : ω N i₁ = true := (Finset.mem_filter.mp hi₁_mem).2
    have hri₁ : roles i₁ = .randomFollower := by
      rcases hroles i₁ with hr | hrf
      · exfalso; have := hcons.1 i₁ hr; simp [hxi₁] at this
      · exact hrf
    have hlt_n : opinionCount (ω N) < n := by
      rw [decided_iff] at hnot_dec
      omega
    have h0_exists : ∃ i₀ : Fin n, ω N i₀ = false := by
      by_contra hnot
      push Not at hnot
      have hall : (Finset.univ.filter fun i : Fin n ↦ ω N i = true) = Finset.univ := by
        ext i; simp [Bool.eq_true_of_not_eq_false (hnot i)]
      rw [opinionCount_def, hall, Finset.card_univ, Fintype.card_fin] at hlt_n
      omega
    obtain ⟨i₀, hxi₀⟩ := h0_exists
    have hne_i : i₀ ≠ i₁ := fun h ↦ by rw [h, hxi₁] at hxi₀; cases hxi₀
    let y := Function.update (ω N) i₁ (ω N i₀)
    have hy_ne : y ≠ ω N := by
      intro hy
      have h1 := congrFun hy i₁
      dsimp only [y] at h1
      rw [Function.update_self, hxi₀, hxi₁] at h1
      cases h1
    have hpos : 0 < κ_abs (ω N) {y} := by
      rw [show κ_abs (ω N) = absorbedAsyncKernel hn stopAll roles (ω N) from rfl,
        absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopAll roles hnot_stop,
        asyncKernel_def, Kernel.ofPMF_apply_singleton]
      exact asyncStepPMF_update_pos_of_randomFollower hn roles (ω N) hri₁ hne_i
    rw [Kernel.isAbsorbingState_iff] at hN
    rw [hN, Measure.dirac_apply' (ω N) (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy_ne.symm)] at hpos
    simp at hpos
  have h_hit_stopAll : ∀ᵐ ω ∂μ, ∃ N : ℕ, ω N ∈ stopAll :=
    ae_exists_mem_of_eqOn ν κ κ_abs
      (fun x hx ↦ (absorbedAsyncKernel_eq_asyncKernel_of_notMem hn stopAll roles hx).symm)
      hae_stopAll
  have hτ_ne_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
    filter_upwards [ae_forall_isConsistentOpinion hn roles, h_hit_stopAll] with ω hcons ⟨N, hN⟩
    have hmemA : ω N ∈ A_stop := by
      rcases hN with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd (hcons N) h3
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_of_mem (Nat.zero_le N) hmemA)
  let Z_trunc : ℕ → (ℕ → Fin n → Bool) → ℝ :=
    fun m ω ↦ stoppedValue Z (fun ω' ↦ (minStoppingTime τ m ω' : ℕ∞)) ω
  have hZ_trunc_le (m : ℕ) :
      (∫ ω, Z_trunc m ω ∂μ) ≤ ((n - roleCount roles .rejector : ℕ) : ℝ) / 2 := by
    have host := hZ_super.integral_stoppedValue_min_le hτ m
    have hZ0 : (∫ ω, Z 0 ω ∂μ) = ((n - roleCount roles .rejector : ℕ) : ℝ) / 2 := by
      have hmap : ∫ ω : ℕ → Fin n → Bool, opinionSum (ω 0) ∂μ =
          ∫ x : Fin n → Bool, opinionSum x ∂ν := by
        rw [← integral_map (measurable_pi_apply 0).aemeasurable
          measurable_opinionSum.aestronglyMeasurable, markovChainLaw_map_eval_zero]
      rw [show Z 0 = fun ω ↦ opinionSum (ω 0) from rfl, hmap, integral_pmf_toMeasure]
      exact initOpinionPMF_expected_opinionSum roles hroles
    exact host.trans_eq hZ0
  have hZ_trunc_meas (m : ℕ) : AEStronglyMeasurable (Z_trunc m) μ :=
    (hZ_super.integrable_stoppedValue_minStoppingTime hτ m).aestronglyMeasurable
  have hZ_trunc_bound (m : ℕ) : ∀ᵐ ω ∂μ, ‖Z_trunc m ω‖ ≤ (n : ℝ) := by
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [Z_trunc, stoppedValue_minStoppingTime]
    rw [Real.norm_of_nonneg (opinionSum_nonneg _)]
    exact opinionSum_le _
  have hZ_trunc_tendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ Z_trunc m ω) atTop (𝓝 (stoppedValue Z τ ω)) := by
    filter_upwards [hτ_ne_top] with ω hω
    lift τ ω to ℕ using hω with t₀ ht₀
    refine tendsto_atTop_of_eventually_const (i₀ := t₀) fun m hm ↦ ?_
    have hmin : minStoppingTime τ m ω = t₀ := by
      rw [minStoppingTime_of_le (by rw [← ht₀]; exact ENat.natCast_le_natCast.mpr hm), ← ht₀]
      rfl
    dsimp only [Z_trunc]
    rw [stoppedValue_minStoppingTime, hmin]
    simp [stoppedValue, ← ht₀]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ)) hZ_trunc_meas
    (integrable_const (n : ℝ)) hZ_trunc_bound hZ_trunc_tendsto
  have hZτ_int : Integrable (stoppedValue Z τ) μ :=
    Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop hZ_trunc_meas hZ_trunc_tendsto)
      (n : ℝ) (Eventually.of_forall fun ω ↦ by
        dsimp only [stoppedValue]
        rw [Real.norm_of_nonneg (opinionSum_nonneg _)]
        exact opinionSum_le _)
  have hZτ_le : (∫ ω, stoppedValue Z τ ω ∂μ) ≤ ((n - roleCount roles .rejector : ℕ) : ℝ) / 2 :=
    le_of_tendsto' hdct hZ_trunc_le
  have hdec_sub :
      {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} ≤ᵐ[μ]
        {ω : ℕ → Fin n → Bool | (k : ℝ) ≤ stoppedValue Z τ ω} := by
    filter_upwards [hτ_ne_top, ae_zero_closed_noConsentor hn roles hroles] with ω hω hzero ⟨s, hs⟩
    have hmem_s : ω s ∈ A_stop := Or.inl hs
    have hhit_mem : ω (τ ω).untopA ∈ A_stop := hittingAfter_mem_set_of_ne_top hω
    have hle_s : (τ ω).untopA ≤ s := by
      have h1 : τ ω ≤ (s : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le s) hmem_s
      lift τ ω to ℕ using hω with t₀ ht₀
      exact WithTop.coe_le_coe.mp h1
    have hdec_hit : decided k (ω (τ ω).untopA) := by
      rcases hhit_mem with hdec | h0
      · exact hdec
      · exfalso
        have hs0 := hzero (τ ω).untopA s hle_s h0
        rw [decided_iff, hs0] at hs
        omega
    have hst_eq : stoppedValue Z τ ω = opinionSum (ω (τ ω).untopA) := by
      lift τ ω to ℕ using hω with t₀ ht₀
      simp [stoppedValue, ← ht₀, Z]
    change (k : ℝ) ≤ stoppedValue Z τ ω
    rw [hst_eq, opinionSum_eq_natCast]
    exact Nat.cast_le.mpr hdec_hit
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ opinionSum_nonneg _) hZτ_int (k : ℝ)
  have hmeas_le : μ.real {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} ≤
      μ.real {ω : ℕ → Fin n → Bool | (k : ℝ) ≤ stoppedValue Z τ ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hdec_sub)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_le : (k : ℝ) * μ.real {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} ≤
      ((n - roleCount roles .rejector : ℕ) : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_left hmeas_le hk_pos.le).trans (hmarkov.trans hZτ_le)
  rw [le_div_iff₀ (by positivity)]
  linarith

end

end Papers.arxiv_2409_09364
