module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.ClusterConsensus
public import Papers.arxiv_2409_01593.ClusterMergeFinal
public import Papers.arxiv_2409_01593.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Bounded Topology Switching

Formalization of Lemma `robust` (`\label{robust}`, Appendix D `\label{proof_robust}`) and
Lemma `robust2` (`\label{robust2}`, Appendix E `\label{proof_robust2}`) from
`main.tex`:
1. Prefix-suffix independence and measurability on the product sample space $(\Omega, \mathbb{P})$
   (`dwMeasure_prefix_and_shift`, `dwMeasure_prefix_lower`, `measurableSet_switchCount_le`).
2. Uniform lower bound on the probability that the topology switching count $\xi_{X(t)}$ is at
   most a parameter-dependent constant $T \in \mathbb{Z}^+$ (`robust_at_state`, `robust`).
3. Almost-sure finiteness $\mathbb{P}(\xi_{X(0)} < \infty) = 1$ via hitting-time decomposition and
   geometric tail decay (`robust2`).

## Main declarations

* `Papers.arxiv_2409_01593.robust_at_state`: uniform lower bound $\delta \in (0, 1)$ on
  $\mathbb{P}(\xi_{X} \le T)$ for all states $X \in \mathbb{R}^{n \times d}$ at time $0$.
* `Papers.arxiv_2409_01593.robust`: Lemma `robust`, uniform lower bound
  $\mathbb{P}(\xi_{X(t)} \le T) \ge \delta$ across all $t \ge 0$ and
  $X(0) \in \mathbb{R}^{n \times d}$.
* `Papers.arxiv_2409_01593.robust2`: Lemma `robust2`, almost-sure finiteness
  $\mathbb{P}(\xi_{X(0)} < \infty) = 1$ for every initial configuration $X(0)$.

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section III.A `\label{robust}`–
`\label{robust2}`, Appendix D `\label{proof_robust}`, Appendix E `\label{proof_robust2}`):
* Lemma `\label{robust}` and equations `(\ref{robust_1})`–`(\ref{robust_11})`:
  `robust_at_state`, `robust`.
* Lemma `\label{robust2}` and equations `(\ref{nrobust_1})`–`(\ref{nrobust_3})`: `robust2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01593

/-! ### 1. Prefix-suffix product decomposition and finite-prefix projections -/

/-- Extract the finite prefix `(ω 0, ..., ω (k - 1))` of a sample path. -/
private def takePrefix {n : ℕ} (k : ℕ) (ω : SampleSpace n) : Fin k → AgentPair n :=
  fun i ↦ ω i.1

/-- Shift a sample path by `k` steps: `m ↦ ω (k + m)`. -/
private def shiftSample {n : ℕ} (k : ℕ) (ω : SampleSpace n) : SampleSpace n :=
  fun m ↦ ω (k + m)

private lemma measurable_takePrefix (n k : ℕ) : Measurable (takePrefix (n := n) k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma measurable_shiftSample (n k : ℕ) : Measurable (shiftSample (n := n) k) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (k + m)

private lemma measurableSet_preimage_takePrefix {n k : ℕ} (S : Set (Fin k → AgentPair n)) :
    MeasurableSet {ω : SampleSpace n | takePrefix k ω ∈ S} :=
  (measurable_takePrefix n k) (Set.toFinite S).measurableSet

/-- Cylinder event fixing the first `k` interaction pairs to `u : Fin k → AgentPair n`. -/
private def prefixCylinder {n k : ℕ} (u : Fin k → AgentPair n) : Set (SampleSpace n) :=
  {ω : SampleSpace n | takePrefix k ω = u}

private lemma measurableSet_prefixCylinder {n k : ℕ} (u : Fin k → AgentPair n) :
    MeasurableSet (prefixCylinder u) :=
  (measurable_takePrefix n k) (measurableSet_singleton u)

private lemma prefixCylinder_eq_pi {n k : ℕ} (u : Fin k → AgentPair n) :
    prefixCylinder u =
      Set.pi (((Finset.univ : Finset (Fin k)).image Fin.val : Finset ℕ) : Set ℕ)
        (fun t ↦ if h : t < k then ({u ⟨t, h⟩} : Set (AgentPair n)) else Set.univ) := by
  ext ω
  simp only [prefixCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Set.mem_range]
  constructor
  · intro hu t ⟨i, hi⟩
    subst hi
    simp [i.2, ← hu, takePrefix]
  · intro h
    funext i
    have hi := h i.1 ⟨i, rfl⟩
    simp only [i.2, ↓reduceDIte, Set.mem_singleton_iff] at hi
    exact hi

private lemma dwMeasure_prefixCylinder {n k : ℕ} (hn : 2 ≤ n) (u : Fin k → AgentPair n) :
    dwMeasure n hn (prefixCylinder u) = ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) ^ k := by
  rw [prefixCylinder_eq_pi, dwMeasure_def, Measure.infinitePi_pi]
  · have hinj : Set.InjOn Fin.val ((Finset.univ : Finset (Fin k)) : Set (Fin k)) :=
      fun a _ b _ h ↦ Fin.ext h
    rw [Finset.prod_image hinj]
    simp [uniformPairMeasure_singleton]
  · intro t _
    split_ifs <;> simp

/-- Exact independence between a fixed finite prefix `u : Fin k → AgentPair n` and any measurable
event `B` on the shifted tail sample space. -/
private lemma dwMeasure_prefix_and_shift {n k : ℕ} (hn : 2 ≤ n)
    (u : Fin k → AgentPair n) {B : Set (SampleSpace n)} (hB : MeasurableSet B) :
    dwMeasure n hn (prefixCylinder u ∩ shiftSample k ⁻¹' B) =
      dwMeasure n hn (prefixCylinder u) * dwMeasure n hn B := by
  set p : ℝ≥0∞ := dwMeasure n hn (prefixCylinder u)
  have hp_eq : p = ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) ^ k :=
    dwMeasure_prefixCylinder hn u
  have hcard_pos : 0 < Fintype.card (AgentPair n) :=
    Fintype.card_pos_iff.mpr (nonempty_agentPair hn)
  have hcard_ne_zero : (Fintype.card (AgentPair n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_ne_top : (Fintype.card (AgentPair n) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hp_ne_zero : p ≠ 0 := by
    rw [hp_eq]
    exact pow_ne_zero k (ENNReal.inv_ne_zero.mpr hcard_ne_top)
  have hp_ne_top : p ≠ ⊤ := by
    rw [hp_eq]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hcard_ne_zero)
  let μ_u : Measure (SampleSpace n) :=
    p⁻¹ • ((dwMeasure n hn).restrict (prefixCylinder u)).map (shiftSample k)
  have hμ_u_apply : ∀ {S : Set (SampleSpace n)}, MeasurableSet S →
      μ_u S = p⁻¹ * dwMeasure n hn (prefixCylinder u ∩ shiftSample k ⁻¹' S) := by
    intro S hS
    simp only [μ_u, smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_shiftSample n k) hS,
      Measure.restrict_apply ((measurable_shiftSample n k) hS), Set.inter_comm]
  have hμ_u_univ : μ_u Set.univ = 1 := by
    rw [hμ_u_apply MeasurableSet.univ, Set.preimage_univ, Set.inter_univ]
    exact ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top
  have : IsProbabilityMeasure μ_u := ⟨hμ_u_univ⟩
  have hμ_u_eq : μ_u = dwMeasure n hn := by
    rw [dwMeasure_def]
    refine Measure.eq_infinitePi _ fun I g hg ↦ ?_
    rw [hμ_u_apply (MeasurableSet.pi I.countable_toSet fun m _ ↦ hg m)]
    let T₁ : Finset ℕ := (Finset.univ : Finset (Fin k)).image Fin.val
    let T₂ : Finset ℕ := I.image (fun m ↦ k + m)
    let h : ℕ → Set (AgentPair n) := fun t ↦
      if ht : t < k then {u ⟨t, ht⟩} else g (t - k)
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_image.mp ht₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨m, _, hm⟩
      omega
    have hinter_eq :
        prefixCylinder u ∩ shiftSample k ⁻¹' (Set.pi (I : Set ℕ) g) =
          Set.pi ((T₁ ∪ T₂ : Finset ℕ) : Set ℕ) h := by
      ext ω
      simp only [Set.mem_inter_iff, prefixCylinder_eq_pi, Set.mem_preimage, shiftSample,
        Set.mem_pi, Finset.coe_union, Set.mem_union, Finset.mem_coe, T₁, T₂, Finset.mem_image,
        Finset.mem_univ, true_and, h]
      constructor
      · rintro ⟨h1, h2⟩ t (⟨i, rfl⟩ | ⟨m, hmI, rfl⟩)
        · simpa [i.2] using h1 i.1 ⟨i, rfl⟩
        · have hk : ¬ k + m < k := by omega
          simpa [hk] using h2 m hmI
      · intro hall
        refine ⟨fun t ⟨i, hi⟩ ↦ ?_, fun m hmI ↦ ?_⟩
        · subst hi
          simpa [i.2] using hall i.1 (Or.inl ⟨i, rfl⟩)
        · have hk : ¬ k + m < k := by omega
          simpa [hk] using hall (k + m) (Or.inr ⟨m, hmI, rfl⟩)
    rw [hinter_eq, dwMeasure_def, Measure.infinitePi_pi _ (fun t _ ↦ by
      dsimp only [h]; split_ifs <;> simp [hg])]
    rw [Finset.prod_union hdisj]
    have hprod₁ : ∏ t ∈ T₁, uniformPairMeasure n hn (h t) = p := by
      rw [hp_eq]
      have hinj : Set.InjOn Fin.val ((Finset.univ : Finset (Fin k)) : Set (Fin k)) :=
        fun a _ b _ h' ↦ Fin.ext h'
      rw [Finset.prod_image hinj]
      simp [h, uniformPairMeasure_singleton]
    have hprod₂ : ∏ t ∈ T₂, uniformPairMeasure n hn (h t) =
        ∏ m ∈ I, uniformPairMeasure n hn (g m) := by
      have hinj : Set.InjOn (fun m ↦ k + m) (I : Set ℕ) :=
        fun a _ b _ h' ↦ Nat.add_left_cancel h'
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hk : ¬ k + m < k := by omega
      simp [h, hk]
    rw [hprod₁, hprod₂, ← mul_assoc, ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top, one_mul]
  calc dwMeasure n hn (prefixCylinder u ∩ shiftSample k ⁻¹' B)
      = p * (p⁻¹ * dwMeasure n hn (prefixCylinder u ∩ shiftSample k ⁻¹' B)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hp_ne_zero hp_ne_top, one_mul]
    _ = p * μ_u B := by rw [hμ_u_apply hB]
    _ = dwMeasure n hn (prefixCylinder u) * dwMeasure n hn B := by rw [hμ_u_eq]

/-- Summing `dwMeasure_prefix_and_shift` over a finite set of prefixes `P_pre`. -/
private lemma dwMeasure_prefix_filter_and_shift {n k : ℕ} (hn : 2 ≤ n)
    (P_pre : (Fin k → AgentPair n) → Prop) [DecidablePred P_pre]
    (G : (Fin k → AgentPair n) → Set (SampleSpace n))
    (hG : ∀ u, P_pre u → MeasurableSet (G u)) :
    dwMeasure n hn
        {ω : SampleSpace n | P_pre (takePrefix k ω) ∧ shiftSample k ω ∈ G (takePrefix k ω)} =
      ∑ u ∈ Finset.univ.filter P_pre,
        dwMeasure n hn (prefixCylinder u) * dwMeasure n hn (G u) := by
  have heq :
      {ω : SampleSpace n | P_pre (takePrefix k ω) ∧ shiftSample k ω ∈ G (takePrefix k ω)} =
        ⋃ u ∈ Finset.univ.filter P_pre, (prefixCylinder u ∩ shiftSample k ⁻¹' G u) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, prefixCylinder, Set.mem_preimage]
    exact ⟨fun ⟨hP, hGω⟩ ↦ ⟨takePrefix k ω, hP, rfl, hGω⟩,
      fun ⟨u, hP, hu, hGω⟩ ↦ ⟨hu ▸ hP, hu ▸ hGω⟩⟩
  rw [heq, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact dwMeasure_prefix_and_shift hn u (hG u (Finset.mem_filter.mp hu).2)
  · intro u₁ _ u₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  · intro u hu
    exact (measurableSet_prefixCylinder u).inter
      ((measurable_shiftSample n k) (hG u (Finset.mem_filter.mp hu).2))

/-- Lower-bound Fubini helper on prefix-determined events. -/
private lemma dwMeasure_prefix_lower {n k : ℕ} (hn : 2 ≤ n)
    (P_pre : (Fin k → AgentPair n) → Prop)
    (G : (Fin k → AgentPair n) → Set (SampleSpace n))
    (hG : ∀ u, P_pre u → MeasurableSet (G u))
    {c : ℝ≥0∞} (hc : ∀ u, P_pre u → c ≤ dwMeasure n hn (G u)) :
    dwMeasure n hn {ω : SampleSpace n | P_pre (takePrefix k ω)} * c ≤
      dwMeasure n hn
        {ω : SampleSpace n | P_pre (takePrefix k ω) ∧ shiftSample k ω ∈ G (takePrefix k ω)} := by
  classical
  have hpre_eq : {ω : SampleSpace n | P_pre (takePrefix k ω)} =
      ⋃ u ∈ Finset.univ.filter P_pre, prefixCylinder u := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      prefixCylinder]
    exact ⟨fun h ↦ ⟨takePrefix k ω, h, rfl⟩, fun ⟨u, h, hu⟩ ↦ hu ▸ h⟩
  have hpre_meas : dwMeasure n hn {ω : SampleSpace n | P_pre (takePrefix k ω)} =
      ∑ u ∈ Finset.univ.filter P_pre, dwMeasure n hn (prefixCylinder u) := by
    rw [hpre_eq, measure_biUnion_finset]
    · intro u₁ _ u₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    · intro u _
      exact measurableSet_prefixCylinder u
  rw [hpre_meas, Finset.sum_mul, dwMeasure_prefix_filter_and_shift hn P_pre G hG]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  exact mul_le_mul_of_nonneg_left (hc u (Finset.mem_filter.mp hu).2) (zero_le)

/-- Restrict a finite prefix `u : Fin m → AgentPair n` to an earlier length `s ≤ m`. -/
private def restrictPrefix {n m : ℕ} (s : ℕ) (hs : s ≤ m) (u : Fin m → AgentPair n) :
    Fin s → AgentPair n :=
  fun i ↦ u ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩

/-- Deterministic trajectory determined by a finite prefix `u : Fin k → AgentPair n`. -/
private noncomputable def trajAtPrefix {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d)
    (k : ℕ) (u : Fin k → AgentPair n) : OpinionState n d :=
  if h0 : k = 0 then X₀
  else
    dwControlTraj r μ
      (fun s ↦ if h : s < k then u ⟨s, h⟩ else u ⟨0, Nat.pos_of_ne_zero h0⟩) X₀ k

private lemma dwTraj_eq_trajAtPrefix {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d)
    (k : ℕ) (ω : SampleSpace n) :
    dwTraj r μ X₀ ω k = trajAtPrefix r μ X₀ k (takePrefix k ω) := by
  dsimp only [trajAtPrefix]
  split_ifs with h0
  · subst h0; rfl
  · rw [dwTraj_def]
    have hcongr : ∀ t ≤ k,
        dwControlTraj r μ ω X₀ t =
          dwControlTraj r μ
            (fun s ↦ if h : s < k then takePrefix k ω ⟨s, h⟩
              else takePrefix k ω ⟨0, Nat.pos_of_ne_zero h0⟩)
            X₀ t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [dwControlTraj_succ, dwControlTraj_succ, ih (Nat.le_of_succ_le ht)]
        have htk : t < k := Nat.lt_of_succ_le ht
        simp [htk, takePrefix]
    exact hcongr k le_rfl

/-! ### 2. Prefix switch count and additive decomposition -/

/-- Number of topology switches occurring in the prefix `[0, t)`. -/
private noncomputable def prefixSwitches {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if commEdges r (traj (s + 1)) ≠ commEdges r (traj s) then 1 else 0

@[simp]
private lemma prefixSwitches_zero {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d) :
    prefixSwitches r traj 0 = 0 := by
  simp [prefixSwitches]

private lemma prefixSwitches_succ {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d)
    (t : ℕ) :
    prefixSwitches r traj (t + 1) =
      prefixSwitches r traj t +
        if commEdges r (traj (t + 1)) ≠ commEdges r (traj t) then 1 else 0 := by
  simp [prefixSwitches, Finset.sum_range_succ]

private lemma prefixSwitches_mono {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    prefixSwitches r traj t₁ ≤ prefixSwitches r traj t₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc, prefixSwitches_succ]
    exact ih.trans (Nat.le_add_right _ _)

private lemma prefixSwitches_le_self {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d)
    (t : ℕ) :
    prefixSwitches r traj t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prefixSwitches_succ]
    split_ifs <;> omega

private lemma prefixSwitches_succ_le {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d)
    (t : ℕ) :
    prefixSwitches r traj (t + 1) ≤ prefixSwitches r traj t + 1 := by
  rw [prefixSwitches_succ]
  split_ifs <;> omega

/-- Number of topology switches in `[0, t)` computed directly from a finite prefix `u`. -/
private noncomputable def prefixSwitchesOfPrefix {n d : ℕ} (r μ : Fin n → ℝ)
    (X₀ : OpinionState n d) (m : ℕ) (u : Fin m → AgentPair n) (t : ℕ) (ht : t ≤ m) : ℕ :=
  ∑ s ∈ (Finset.range t).attach,
    have hs : s.1 < m := Nat.lt_of_lt_of_le (Finset.mem_range.mp s.2) ht
    if commEdges r (trajAtPrefix r μ X₀ (s.1 + 1) (restrictPrefix (s.1 + 1) hs u)) ≠
        commEdges r (trajAtPrefix r μ X₀ s.1 (restrictPrefix s.1 (Nat.le_of_lt hs) u)) then
      1
    else 0

private lemma prefixSwitches_dwTraj_eq {n d : ℕ} (r μ : Fin n → ℝ)
    (X₀ : OpinionState n d) (m : ℕ) (ω : SampleSpace n) (t : ℕ) (ht : t ≤ m) :
    prefixSwitches r (dwTraj r μ X₀ ω) t =
      prefixSwitchesOfPrefix r μ X₀ m (takePrefix m ω) t ht := by
  unfold prefixSwitches prefixSwitchesOfPrefix
  rw [← Finset.sum_attach (Finset.range t)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [dwTraj_eq_trajAtPrefix r μ X₀ (s.1 + 1) ω, dwTraj_eq_trajAtPrefix r μ X₀ s.1 ω]
  rfl

private lemma ennreal_tsum_nat_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' s : ℕ, f s) = f 0 + ∑' s : ℕ, f (s + 1) := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  apply le_antisymm
  · refine iSup_le fun S ↦ ?_
    let S' : Finset ℕ := (S.erase 0).image (fun s ↦ s - 1)
    have hsub : S ⊆ insert 0 (S'.image (fun s ↦ s + 1)) := by
      intro s hs
      cases s with
      | zero => exact Finset.mem_insert_self 0 _
      | succ s =>
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, ?_, rfl⟩)
        exact Finset.mem_image.mpr ⟨s + 1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero s, hs⟩, rfl⟩
    have hnot0 : (0 : ℕ) ∉ S'.image (fun s ↦ s + 1) := by simp
    calc ∑ s ∈ S, f s
        ≤ ∑ s ∈ insert 0 (S'.image (fun s ↦ s + 1)), f s := Finset.sum_le_sum_of_subset hsub
      _ = f 0 + ∑ s ∈ S'.image (fun s ↦ s + 1), f s := Finset.sum_insert hnot0
      _ = f 0 + ∑ s ∈ S', f (s + 1) := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
      _ ≤ f 0 + ⨆ T : Finset ℕ, ∑ s ∈ T, f (s + 1) :=
          add_le_add_right (le_iSup (fun T : Finset ℕ ↦ ∑ s ∈ T, f (s + 1)) S') _
  · rw [ENNReal.add_iSup]
    refine iSup_le fun S' ↦ ?_
    let S : Finset ℕ := insert 0 (S'.image (fun s ↦ s + 1))
    have hnot0 : (0 : ℕ) ∉ S'.image (fun s ↦ s + 1) := by simp
    calc f 0 + ∑ s ∈ S', f (s + 1)
        = ∑ s ∈ S, f s := by
          dsimp only [S]
          rw [Finset.sum_insert hnot0, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
      _ ≤ ⨆ T : Finset ℕ, ∑ s ∈ T, f s := le_iSup (fun T : Finset ℕ ↦ ∑ s ∈ T, f s) S

private lemma switchCount_zero_eq_prefix_add {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) (t : ℕ) :
    switchCount r traj 0 =
      ((prefixSwitches r traj t : ℕ) : ℝ≥0∞) + switchCount r (fun s ↦ traj (t + s)) 0 := by
  induction t with
  | zero => simp [switchCount_def]
  | succ t ih =>
    rw [ih, prefixSwitches_succ, Nat.cast_add, add_assoc]
    congr 1
    rw [switchCount_def, ennreal_tsum_nat_zero_add]
    simp only [zero_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    refine tsum_congr fun s ↦ ?_
    have h1 : t + (s + 1 + 1) = t + 1 + (s + 1) := by omega
    have h2 : t + (s + 1) = t + 1 + s := by omega
    rw [h1, h2]
    simp only [zero_add]

private lemma switchCount_le_of_prefixSwitches_le {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) {M : ℕ} (h : ∀ t : ℕ, prefixSwitches r traj t ≤ M) :
    switchCount r traj 0 ≤ (M : ℝ≥0∞) := by
  rw [switchCount_def, tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  by_cases hS : S.Nonempty
  · set N : ℕ := S.sup' hS id + 1
    have hsub : S ⊆ Finset.range N := fun s hs ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup' id hs))
    calc ∑ s ∈ S, (if commEdges r (traj (0 + s + 1)) ≠ commEdges r (traj (0 + s)) then
            (1 : ℝ≥0∞) else 0)
        ≤ ∑ s ∈ Finset.range N,
            (if commEdges r (traj (s + 1)) ≠ commEdges r (traj s) then (1 : ℝ≥0∞) else 0) := by
          simpa [zero_add] using Finset.sum_le_sum_of_subset hsub
      _ = ((prefixSwitches r traj N : ℕ) : ℝ≥0∞) := by
          simp [prefixSwitches, Nat.cast_sum]
      _ ≤ (M : ℝ≥0∞) := Nat.cast_le.mpr (h N)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

private lemma switchCount_zero_le_iff_forall_prefix {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) (M : ℕ) :
    switchCount r traj 0 ≤ (M : ℝ≥0∞) ↔ ∀ N : ℕ, prefixSwitches r traj N ≤ M := by
  refine ⟨fun hle N ↦ ?_, switchCount_le_of_prefixSwitches_le r traj⟩
  have h1 : ((prefixSwitches r traj N : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    rw [switchCount_zero_eq_prefix_add r traj N] at hle
    exact le_self_add.trans hle
  exact Nat.cast_le.mp h1

private lemma measurableSet_switchCount_le {n d : ℕ} (r μ : Fin n → ℝ)
    (X₀ : OpinionState n d) (M : ℕ) :
    MeasurableSet {ω : SampleSpace n | switchCount r (dwTraj r μ X₀ ω) 0 ≤ (M : ℝ≥0∞)} := by
  have heq :
      {ω : SampleSpace n | switchCount r (dwTraj r μ X₀ ω) 0 ≤ (M : ℝ≥0∞)} =
        ⋂ N : ℕ, {ω : SampleSpace n |
          prefixSwitchesOfPrefix r μ X₀ N (takePrefix N ω) N le_rfl ≤ M} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, switchCount_zero_le_iff_forall_prefix]
    refine forall_congr' fun N ↦ ?_
    rw [prefixSwitches_dwTraj_eq r μ X₀ N ω N le_rfl]
  rw [heq]
  exact MeasurableSet.iInter fun N ↦
    measurableSet_preimage_takePrefix {u | prefixSwitchesOfPrefix r μ X₀ N u N le_rfl ≤ M}

/-! ### 3. Isolated $\varepsilon$-cluster partitions and Lemma `robust` -/

/-- A partition `P` of `Fin n` into pairwise disjoint $\varepsilon$-clusters at state `X`. -/
private def IsEpsPartition {n d : ℕ} (P : Finset (Finset (Fin n))) (X : OpinionState n d)
    (ε : ℝ) : Prop :=
  (∀ C ∈ P, IsEpsCluster X C ε) ∧
  (∀ i : Fin n, ∃ C ∈ P, i ∈ C) ∧
  (P : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Existence of a directed influence edge between two distinct clusters of `P`. -/
private def HasInterEdge {n d : ℕ} (r : Fin n → ℝ) (P : Finset (Finset (Fin n)))
    (X : OpinionState n d) : Prop :=
  ∃ C₁ ∈ P, ∃ C₂ ∈ P, C₁ ≠ C₂ ∧ HasEdgeBetween r X C₁ C₂

private lemma epsThreshold_lt_half_r {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ} (hε_le : ε ≤ epsThreshold r μ)
    (i : Fin n) :
    ε < r i / 2 := by
  have h1 : ε ≤ μ i * r i / 2 := hε_le.trans (epsThreshold_le_part2 r μ i)
  have h2 : μ i * r i < 1 * r i := mul_lt_mul_of_pos_right (hμ i).2 (hr i)
  linarith

private lemma isolated_of_not_hasInterEdge {n d : ℕ} {r : Fin n → ℝ} {X : OpinionState n d}
    {P : Finset (Finset (Fin n))} {ε : ℝ} (hP : IsEpsPartition P X ε)
    (hno : ¬ HasInterEdge r P X) {C : Finset (Fin n)} (hC : C ∈ P) :
    ¬ HasEdgeBetween r X C (Finset.univ \ C) := by
  rintro ⟨i, hi, j, hj, hedge⟩
  rw [Finset.mem_sdiff] at hj
  obtain ⟨C₂, hC₂, hjC₂⟩ := hP.2.1 j
  have hne : C ≠ C₂ := fun heq ↦ hj.2 (heq ▸ hjC₂)
  exact hno ⟨C, hC, C₂, hC₂, hne, i, hi, j, hjC₂, hedge⟩

private lemma commEdges_eq_of_not_hasInterEdge {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ} (hε_le : ε ≤ epsThreshold r μ)
    {X : OpinionState n d} {P : Finset (Finset (Fin n))}
    (hP : IsEpsPartition P X ε) (hno : ¬ HasInterEdge r P X) :
    commEdges r X = {p : Fin n × Fin n | ∃ C ∈ P, p.1 ∈ C ∧ p.2 ∈ C} := by
  ext ⟨a, b⟩
  simp only [mem_commEdges_iff, Set.mem_ofPred_eq]
  constructor
  · intro hle
    obtain ⟨C₁, hC₁, ha⟩ := hP.2.1 a
    obtain ⟨C₂, hC₂, hb⟩ := hP.2.1 b
    by_cases hCeq : C₁ = C₂
    · subst hCeq; exact ⟨C₁, hC₁, ha, hb⟩
    · exact absurd ⟨C₁, hC₁, C₂, hC₂, hCeq, a, ha, b, hb, Or.inl hle⟩ hno
  · rintro ⟨C, hC, ha, hb⟩
    have hεb : ε < r b / 2 := epsThreshold_lt_half_r hr hμ hε_le b
    have hrb : 0 < r b := hr b
    exact ((dist_le_clusterDiam X ha hb).trans (hP.1 C hC).2).trans (by linarith)

private lemma dwStep_partition_of_not_hasInterEdge {n d : ℕ} {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) (e : AgentPair n) {X : OpinionState n d}
    {P : Finset (Finset (Fin n))} {ε : ℝ} (hP : IsEpsPartition P X ε)
    (hno : ¬ HasInterEdge r P X) :
    IsEpsPartition P (dwStep r μ e X) ε := by
  refine ⟨fun C hC ↦ ?_, hP.2.1, hP.2.2⟩
  refine ⟨(hP.1 C hC).1, ?_⟩
  exact (dwStep_diam_le_of_isolated hμ e (isolated_of_not_hasInterEdge hP hno hC)).trans
    (hP.1 C hC).2

/-- Induction on cluster count `k ≥ 1`: starting from any `ε`-cluster partition `P` of size at
most `k`, the switching count is at most `(k - 1) * (mergeTimeBound r μ ε + 1)` with probability
at least `|A| ^ (- (k - 1) * mergeTimeBound r μ ε)`. -/
private lemma prob_switchCount_le_of_partition {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ) :
    have : NeZero n := ⟨by omega⟩
    let ε := epsThreshold r μ
    let B := mergeTimeBound r μ ε
    ∀ (k : ℕ), 1 ≤ k → ∀ (X : OpinionState n d) (P : Finset (Finset (Fin n))),
      IsEpsPartition P X ε → P.card ≤ k →
      ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) ^ ((k - 1) * B) ≤
        dwMeasure n hn {ω : SampleSpace n |
          switchCount r (dwTraj r μ X ω) 0 ≤ (((k - 1) * (B + 1) : ℕ) : ℝ≥0∞)} := by
  intro _ ε B k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ X P hP hcard
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, zero_mul, pow_zero, Nat.cast_zero,
        nonpos_iff_eq_zero]
      have hno_all : ∀ (s : ℕ) (ω : SampleSpace n),
          IsEpsPartition P (dwTraj r μ X ω s) ε ∧ ¬ HasInterEdge r P (dwTraj r μ X ω s) := by
        intro s ω
        have hno_at : ∀ Y : OpinionState n d, ¬ HasInterEdge r P Y := by
          intro Y ⟨C₁, hC₁, C₂, hC₂, hne, _⟩
          have hpair : ({C₁, C₂} : Finset (Finset (Fin n))) ⊆ P :=
            Finset.insert_subset hC₁ (Finset.singleton_subset_iff.mpr hC₂)
          have h2 : 2 ≤ P.card :=
            (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hpair)
          omega
        induction s with
        | zero => exact ⟨hP, hno_at X⟩
        | succ s ihs =>
          exact ⟨dwStep_partition_of_not_hasInterEdge hμ (ω s) ihs.1 ihs.2,
            hno_at (dwTraj r μ X ω (s + 1))⟩
      have huniv : {ω : SampleSpace n | switchCount r (dwTraj r μ X ω) 0 = 0} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [switchCount_def, tsum_eq_zero_iff]
        intro s
        have heq1 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
          (hno_all (0 + s + 1) ω).1 (hno_all (0 + s + 1) ω).2
        have heq2 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
          (hno_all (0 + s) ω).1 (hno_all (0 + s) ω).2
        rw [heq1, heq2]
        simp
      rw [huniv, measure_univ]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set p : ℝ≥0∞ := (Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹
      have hcard_pos : 0 < Fintype.card (AgentPair n) :=
        Fintype.card_pos_iff.mpr (nonempty_agentPair hn)
      have hp_le_one : p ≤ 1 :=
        ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr hcard_pos)
      let Good : Set (SampleSpace n) :=
        {ω : SampleSpace n |
          switchCount r (dwTraj r μ X ω) 0 ≤ (((k + 1 - 1) * (B + 1) : ℕ) : ℝ≥0∞)}
      have hGood_meas : MeasurableSet Good :=
        measurableSet_switchCount_le r μ X ((k + 1 - 1) * (B + 1))
      let E_no : Set (SampleSpace n) :=
        {ω : SampleSpace n | ∀ s : ℕ, ¬ HasInterEdge r P (dwTraj r μ X ω s)}
      let E_hit : ℕ → Set (SampleSpace n) := fun m ↦
        {ω : SampleSpace n |
          HasInterEdge r P (dwTraj r μ X ω m) ∧
            ∀ s < m, ¬ HasInterEdge r P (dwTraj r μ X ω s)}
      have hE_hit_meas : ∀ m : ℕ, MeasurableSet (E_hit m) := by
        intro m
        have heq : E_hit m =
            {ω : SampleSpace n |
              HasInterEdge r P (trajAtPrefix r μ X m (takePrefix m ω)) ∧
                ∀ s ∈ (Finset.range m).attach, ¬ HasInterEdge r P
                  (trajAtPrefix r μ X s.1
                    (restrictPrefix s.1 (Nat.le_of_lt (Finset.mem_range.mp s.2))
                      (takePrefix m ω)))} := by
          ext ω
          simp only [E_hit, Set.mem_ofPred_eq, Finset.mem_attach, true_implies, Subtype.forall,
            Finset.mem_range]
          rw [dwTraj_eq_trajAtPrefix r μ X m ω]
          refine and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ ?_
          rw [dwTraj_eq_trajAtPrefix r μ X s ω]
          rfl
        rw [heq]
        exact measurableSet_preimage_takePrefix
          {u | HasInterEdge r P (trajAtPrefix r μ X m u) ∧
            ∀ s ∈ (Finset.range m).attach, ¬ HasInterEdge r P
              (trajAtPrefix r μ X s.1
                (restrictPrefix s.1 (Nat.le_of_lt (Finset.mem_range.mp s.2)) u))}
      have hE_no_meas : MeasurableSet E_no := by
        have heq : E_no = (⋃ m : ℕ, E_hit m)ᶜ := by
          ext ω
          simp only [E_no, E_hit, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          constructor
          · intro hall m ⟨hm, _⟩; exact hall m hm
          · intro hno m hm
            classical
            have hex : ∃ s : ℕ, HasInterEdge r P (dwTraj r μ X ω s) := ⟨m, hm⟩
            exact hno (Nat.find hex) ⟨Nat.find_spec hex, fun s hs ↦ Nat.find_min hex hs⟩
        rw [heq]
        exact (MeasurableSet.iUnion hE_hit_meas).compl
      have hE_hit_disj : Pairwise fun m₁ m₂ ↦ Disjoint (E_hit m₁) (E_hit m₂) := by
        intro m₁ m₂ hne
        exact Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h2.2 m₁ hlt h1.1
          · exact h1.2 m₂ hgt h2.1
      have hE_no_disj : ∀ m : ℕ, Disjoint E_no (E_hit m) := fun m ↦
        Set.disjoint_left.mpr fun ω hno hhit ↦ hno m hhit.1
      have hE_no_sub : E_no ⊆ Good := by
        intro ω hω
        have hpart : ∀ s : ℕ, IsEpsPartition P (dwTraj r μ X ω s) ε := by
          intro s
          induction s with
          | zero => exact hP
          | succ s ihs => exact dwStep_partition_of_not_hasInterEdge hμ (ω s) ihs (hω s)
        have hzero : switchCount r (dwTraj r μ X ω) 0 = 0 := by
          rw [switchCount_def, tsum_eq_zero_iff]
          intro s
          have heq1 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
            (hpart (0 + s + 1)) (hω (0 + s + 1))
          have heq2 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
            (hpart (0 + s)) (hω (0 + s))
          rw [heq1, heq2]
          simp
        simp [Good, hzero]
      have hslice : ∀ m : ℕ,
          dwMeasure n hn (E_hit m) * (p ^ ((k + 1 - 1) * B)) ≤
            dwMeasure n hn (E_hit m ∩ Good) := by
        intro m
        classical
        let P_hit : (Fin m → AgentPair n) → Prop := fun u ↦
          HasInterEdge r P (trajAtPrefix r μ X m u) ∧
            ∀ s ∈ (Finset.range m).attach, ¬ HasInterEdge r P
              (trajAtPrefix r μ X s.1
                (restrictPrefix s.1 (Nat.le_of_lt (Finset.mem_range.mp s.2)) u))
        have hE_hit_eq : E_hit m = {ω : SampleSpace n | P_hit (takePrefix m ω)} := by
          ext ω
          simp only [E_hit, P_hit, Set.mem_ofPred_eq, Finset.mem_attach, true_implies,
            Subtype.forall, Finset.mem_range]
          rw [dwTraj_eq_trajAtPrefix r μ X m ω]
          refine and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ ?_
          rw [dwTraj_eq_trajAtPrefix r μ X s ω]
          rfl
        have hpart_at_m : ∀ u, P_hit u → IsEpsPartition P (trajAtPrefix r μ X m u) ε := by
          intro u hu
          have h0n : 0 < n := by omega
          have h1n : 1 < n := by omega
          let e_def : AgentPair n := ⟨(⟨0, h0n⟩, ⟨1, h1n⟩), by simp [Fin.lt_def]⟩
          let ω₀ : SampleSpace n := fun s ↦ if h : s < m then u ⟨s, h⟩ else e_def
          have htraj : ∀ (s : ℕ) (hs : s ≤ m),
              dwTraj r μ X ω₀ s = trajAtPrefix r μ X s (restrictPrefix s hs u) := by
            intro s hs
            rw [dwTraj_eq_trajAtPrefix]
            congr 1
            funext i
            have hi : i.1 < m := Nat.lt_of_lt_of_le i.2 hs
            simp [takePrefix, restrictPrefix, ω₀, hi]
          have hstep_part : ∀ s ≤ m, IsEpsPartition P (dwTraj r μ X ω₀ s) ε := by
            intro s hs
            induction s with
            | zero => exact hP
            | succ s ihs =>
              have hsm : s < m := Nat.lt_of_succ_le hs
              have hno_s : ¬ HasInterEdge r P (dwTraj r μ X ω₀ s) := by
                rw [htraj s (Nat.le_of_succ_le hs)]
                exact hu.2 ⟨s, Finset.mem_range.mpr hsm⟩ (Finset.mem_attach _ _)
              exact dwStep_partition_of_not_hasInterEdge hμ (ω₀ s)
                (ihs (Nat.le_of_succ_le hs)) hno_s
          have hm_eq := htraj m le_rfl
          have hu_eq : restrictPrefix m le_rfl u = u := by funext i; rfl
          rw [hu_eq] at hm_eq
          rw [← hm_eq]
          exact hstep_part m le_rfl
        have hex_merge : ∀ u, P_hit u →
            ∃ (tStar : ℕ) (u_merge : ℕ → AgentPair n) (P' : Finset (Finset (Fin n))),
              tStar ≤ B ∧
              IsEpsPartition P'
                (dwControlTraj r μ u_merge (trajAtPrefix r μ X m u) tStar) ε ∧
              P'.card ≤ k := by
          intro u hu
          obtain ⟨C₁, hC₁, C₂, hC₂, hne, hedge⟩ := hu.1
          have hPu := hpart_at_m u hu
          have hdisj : Disjoint C₁ C₂ := hPu.2.2 hC₁ hC₂ hne
          have hC₁_cl := hPu.1 C₁ hC₁
          have hC₂_cl := hPu.1 C₂ hC₂
          obtain ⟨tStar, u_merge, htStar, hmerged, hout⟩ :=
            merge_eps_clusters hr hμ (epsThreshold_pos hr hμ) le_rfl
              hdisj hC₁_cl hC₂_cl hedge
          set X_u := trajAtPrefix r μ X m u
          set Y := dwControlTraj r μ u_merge X_u tStar
          set P' := insert (C₁ ∪ C₂) ((P.erase C₁).erase C₂)
          refine ⟨tStar, u_merge, P', htStar, ?_, ?_⟩
          · refine ⟨fun C hC ↦ ?_, fun i ↦ ?_, ?_⟩
            · simp only [P', Finset.mem_insert, Finset.mem_erase] at hC
              rcases hC with rfl | ⟨hne₂, hne₁, hCP⟩
              · exact hmerged
              · refine ⟨(hPu.1 C hCP).1, ?_⟩
                have hdisj₁ : Disjoint C C₁ := hPu.2.2 hCP hC₁ hne₁
                have hdisj₂ : Disjoint C C₂ := hPu.2.2 hCP hC₂ hne₂
                have hagree : ∀ a ∈ C, Y a = X_u a := fun a ha ↦ hout a (by
                  simp only [Finset.mem_union, not_or]
                  exact ⟨Finset.disjoint_left.mp hdisj₁ ha, Finset.disjoint_left.mp hdisj₂ ha⟩)
                have hdiam_eq : clusterDiam Y C = clusterDiam X_u C := by
                  simp only [clusterDiam_def]
                  split_ifs with hneC
                  · apply le_antisymm
                    · refine Finset.sup'_le _ _ fun q hq ↦ ?_
                      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
                      rw [hagree q.1 hq1, hagree q.2 hq2]
                      exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖X_u p.1 - X_u p.2‖) hq
                    · refine Finset.sup'_le _ _ fun q hq ↦ ?_
                      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
                      rw [← hagree q.1 hq1, ← hagree q.2 hq2]
                      exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖Y p.1 - Y p.2‖) hq
                  · rfl
                rw [hdiam_eq]
                exact (hPu.1 C hCP).2
            · obtain ⟨C, hCP, hiC⟩ := hPu.2.1 i
              by_cases h1 : C = C₁
              · subst h1; exact ⟨C ∪ C₂, Finset.mem_insert_self _ _, Finset.mem_union_left C₂ hiC⟩
              · by_cases h2 : C = C₂
                · subst h2
                  exact ⟨C₁ ∪ C, Finset.mem_insert_self _ _, Finset.mem_union_right C₁ hiC⟩
                · exact ⟨C, Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hCP⟩⟩), hiC⟩
            · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
              refine ⟨fun A hA B hB hAB ↦ ?_, fun C hC _ ↦ ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_erase] at hA hB
                exact hPu.2.2 hA.2.2 hB.2.2 hAB
              · simp only [Finset.mem_coe, Finset.mem_erase] at hC
                exact Finset.disjoint_union_left.mpr
                  ⟨hPu.2.2 hC₁ hC.2.2 hC.2.1.symm, hPu.2.2 hC₂ hC.2.2 hC.1.symm⟩
          · have hnot_mem : C₁ ∪ C₂ ∉ (P.erase C₁).erase C₂ := by
              intro hmem
              simp only [Finset.mem_erase] at hmem
              obtain ⟨x, hx⟩ := hC₁_cl.1
              exact Finset.disjoint_left.mp (hPu.2.2 hmem.2.2 hC₁ hmem.2.1)
                (Finset.mem_union_left C₂ hx) hx
            have hc1 : (P.erase C₁).card = P.card - 1 := Finset.card_erase_of_mem hC₁
            have hC₂_er : C₂ ∈ P.erase C₁ := Finset.mem_erase.mpr ⟨hne.symm, hC₂⟩
            have hc2 : ((P.erase C₁).erase C₂).card = (P.erase C₁).card - 1 :=
              Finset.card_erase_of_mem hC₂_er
            have h2 : 2 ≤ P.card :=
              (Finset.card_pair hne).symm.trans_le
                (Finset.card_le_card
                  (Finset.insert_subset hC₁ (Finset.singleton_subset_iff.mpr hC₂)))
            dsimp only [P']
            rw [Finset.card_insert_of_notMem hnot_mem, hc2, hc1]
            omega
        let G : (Fin m → AgentPair n) → Set (SampleSpace n) := fun u ↦
          if hu : P_hit u then
            let tStar := (hex_merge u hu).choose
            let u_merge := (hex_merge u hu).choose_spec.choose
            let Y := dwControlTraj r μ u_merge (trajAtPrefix r μ X m u) tStar
            {ω' : SampleSpace n |
              takePrefix tStar ω' = (fun i : Fin tStar ↦ u_merge i.1) ∧
                switchCount r (dwTraj r μ Y (shiftSample tStar ω')) 0 ≤
                  (((k - 1) * (B + 1) : ℕ) : ℝ≥0∞)}
          else Set.univ
        have hG_meas : ∀ u, P_hit u → MeasurableSet (G u) := by
          intro u hu
          simp only [G, hu, ↓reduceDIte]
          set tStar := (hex_merge u hu).choose
          set u_merge := (hex_merge u hu).choose_spec.choose
          set Y := dwControlTraj r μ u_merge (trajAtPrefix r μ X m u) tStar
          exact (measurableSet_prefixCylinder (fun i : Fin tStar ↦ u_merge i.1)).inter
            ((measurable_shiftSample n tStar)
              (measurableSet_switchCount_le r μ Y ((k - 1) * (B + 1))))
        have hG_bound : ∀ u, P_hit u → p ^ ((k + 1 - 1) * B) ≤ dwMeasure n hn (G u) := by
          intro u hu
          simp only [G, hu, ↓reduceDIte]
          set tStar := (hex_merge u hu).choose
          set u_merge := (hex_merge u hu).choose_spec.choose
          set P' := (hex_merge u hu).choose_spec.choose_spec.choose
          have hspec := (hex_merge u hu).choose_spec.choose_spec.choose_spec
          set Y := dwControlTraj r μ u_merge (trajAtPrefix r μ X m u) tStar
          have hih := ih hk1 Y P' hspec.2.1 hspec.2.2
          let u_pre : Fin tStar → AgentPair n := fun i ↦ u_merge i.1
          let G' : (Fin tStar → AgentPair n) → Set (SampleSpace n) := fun _ ↦
            {ω'' : SampleSpace n |
              switchCount r (dwTraj r μ Y ω'') 0 ≤ (((k - 1) * (B + 1) : ℕ) : ℝ≥0∞)}
          have hG'_meas : ∀ v, v = u_pre → MeasurableSet (G' v) := fun _ _ ↦
            measurableSet_switchCount_le r μ Y ((k - 1) * (B + 1))
          have hlow' := dwMeasure_prefix_lower hn (fun v ↦ v = u_pre) G' hG'_meas (fun _ _ ↦ hih)
          have hpre_val :
              dwMeasure n hn {ω' : SampleSpace n | takePrefix tStar ω' = u_pre} = p ^ tStar :=
            dwMeasure_prefixCylinder hn u_pre
          have hp_pow : p ^ B ≤ p ^ tStar := pow_le_pow_of_le_one (zero_le) hp_le_one hspec.1
          have hpow_eq : p ^ ((k + 1 - 1) * B) = p ^ B * p ^ ((k - 1) * B) := by
            have hk_eq : (k + 1 - 1) * B = B + (k - 1) * B := by
              have hk_sub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
              calc (k + 1 - 1) * B = k * B := by simp
                _ = ((k - 1) + 1) * B := by rw [hk_sub]
                _ = B + (k - 1) * B := by ring
            rw [hk_eq, pow_add]
          calc p ^ ((k + 1 - 1) * B)
              = p ^ B * p ^ ((k - 1) * B) := hpow_eq
            _ ≤ p ^ tStar * p ^ ((k - 1) * B) := mul_le_mul_of_nonneg_right hp_pow (zero_le)
            _ = dwMeasure n hn {ω' : SampleSpace n | takePrefix tStar ω' = u_pre} *
                  p ^ ((k - 1) * B) := by rw [hpre_val]
            _ ≤ dwMeasure n hn
                  {ω' : SampleSpace n |
                    takePrefix tStar ω' = u_pre ∧ shiftSample tStar ω' ∈ G' u_pre} :=
                hlow'
        have hsub :
            {ω : SampleSpace n | P_hit (takePrefix m ω) ∧ shiftSample m ω ∈ G (takePrefix m ω)} ⊆
              E_hit m ∩ Good := by
          intro ω ⟨hu, hshift⟩
          have hhit : ω ∈ E_hit m := by rw [hE_hit_eq]; exact hu
          refine ⟨hhit, ?_⟩
          simp only [G, hu, ↓reduceDIte, Set.mem_ofPred_eq] at hshift
          set tStar := (hex_merge (takePrefix m ω) hu).choose
          set u_merge := (hex_merge (takePrefix m ω) hu).choose_spec.choose
          have hspec := (hex_merge (takePrefix m ω) hu).choose_spec.choose_spec.choose_spec
          set Y := dwControlTraj r μ u_merge (trajAtPrefix r μ X m (takePrefix m ω)) tStar
          have hpref1 : prefixSwitches r (dwTraj r μ X ω) m ≤ 1 := by
            cases m with
            | zero => simp
            | succ m' =>
              have hpart_le : ∀ s ≤ m' + 1, IsEpsPartition P (dwTraj r μ X ω s) ε := by
                intro s hs
                induction s with
                | zero => exact hP
                | succ s ihs =>
                  have hsm : s < m' + 1 := Nat.lt_of_succ_le hs
                  exact dwStep_partition_of_not_hasInterEdge hμ (ω s)
                    (ihs (Nat.le_of_succ_le hs)) (hhit.2 s hsm)
              have h0 : prefixSwitches r (dwTraj r μ X ω) m' = 0 := by
                unfold prefixSwitches
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                have hsm' : s < m' := Finset.mem_range.mp hs
                have hno_s := hhit.2 s (by omega)
                have hno_s1 := hhit.2 (s + 1) (by omega)
                have heq1 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
                  (hpart_le (s + 1) (by omega)) hno_s1
                have heq2 := commEdges_eq_of_not_hasInterEdge hr hμ le_rfl
                  (hpart_le s (by omega)) hno_s
                rw [heq1, heq2]
                simp
              have h1 := prefixSwitches_succ_le r (dwTraj r μ X ω) m'
              omega
          have htraj_m : dwTraj r μ X ω m = trajAtPrefix r μ X m (takePrefix m ω) :=
            dwTraj_eq_trajAtPrefix r μ X m ω
          have htraj_mt : dwTraj r μ X ω (m + tStar) = Y := by
            rw [dwTraj_add, htraj_m, dwTraj_def]
            have hcongr : ∀ s ≤ tStar,
                dwControlTraj r μ (fun j ↦ ω (m + j)) (trajAtPrefix r μ X m (takePrefix m ω)) s =
                  dwControlTraj r μ u_merge (trajAtPrefix r μ X m (takePrefix m ω)) s := by
              intro s hs
              induction s with
              | zero => rfl
              | succ s ihs =>
                rw [dwControlTraj_succ, dwControlTraj_succ, ihs (Nat.le_of_succ_le hs)]
                have hst : s < tStar := Nat.lt_of_succ_le hs
                have hωs : ω (m + s) = u_merge s := congrFun hshift.1 ⟨s, hst⟩
                rw [hωs]
            exact hcongr tStar le_rfl
          have hsplit1 := switchCount_zero_eq_prefix_add r (dwTraj r μ X ω) m
          have hsplit2 := switchCount_zero_eq_prefix_add r (fun s ↦ dwTraj r μ X ω (m + s)) tStar
          have hshift_final :
              (fun s ↦ dwTraj r μ X ω (m + (tStar + s))) =
                dwTraj r μ Y (shiftSample tStar (shiftSample m ω)) := by
            funext s
            rw [← Nat.add_assoc, dwTraj_add, htraj_mt]
            congr 1
            funext j
            dsimp only [shiftSample]
            rw [Nat.add_assoc]
          rw [hshift_final] at hsplit2
          rw [hsplit2, ← add_assoc] at hsplit1
          have hpref2 :
              ((prefixSwitches r (fun s ↦ dwTraj r μ X ω (m + s)) tStar : ℕ) : ℝ≥0∞) ≤
                (B : ℝ≥0∞) :=
            Nat.cast_le.mpr ((prefixSwitches_le_self _ _ _).trans hspec.1)
          have hbound_nat : 1 + B + (k - 1) * (B + 1) = (k + 1 - 1) * (B + 1) := by
            have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
            calc 1 + B + (k - 1) * (B + 1)
                = ((k - 1) + 1) * (B + 1) := by ring
              _ = k * (B + 1) := by rw [hk_eq]
              _ = (k + 1 - 1) * (B + 1) := by simp
          simp only [Good, Set.mem_ofPred_eq]
          calc switchCount r (dwTraj r μ X ω) 0
              = ((prefixSwitches r (dwTraj r μ X ω) m : ℕ) : ℝ≥0∞) +
                  ((prefixSwitches r (fun s ↦ dwTraj r μ X ω (m + s)) tStar : ℕ) : ℝ≥0∞) +
                  switchCount r (dwTraj r μ Y (shiftSample tStar (shiftSample m ω))) 0 := hsplit1
            _ ≤ (1 : ℝ≥0∞) + (B : ℝ≥0∞) + (((k - 1) * (B + 1) : ℕ) : ℝ≥0∞) :=
                add_le_add (add_le_add (by exact_mod_cast hpref1) hpref2) hshift.2
            _ = (((1 + B + (k - 1) * (B + 1) : ℕ)) : ℝ≥0∞) := by simp [Nat.cast_add]
            _ = (((k + 1 - 1) * (B + 1) : ℕ) : ℝ≥0∞) := by rw [hbound_nat]
        calc dwMeasure n hn (E_hit m) * p ^ ((k + 1 - 1) * B)
            = dwMeasure n hn {ω : SampleSpace n | P_hit (takePrefix m ω)} *
                p ^ ((k + 1 - 1) * B) := by rw [hE_hit_eq]
          _ ≤ dwMeasure n hn
                {ω : SampleSpace n |
                  P_hit (takePrefix m ω) ∧ shiftSample m ω ∈ G (takePrefix m ω)} :=
              dwMeasure_prefix_lower hn P_hit G hG_meas hG_bound
          _ ≤ dwMeasure n hn (E_hit m ∩ Good) := measure_mono hsub
      have huniv_eq : (Set.univ : Set (SampleSpace n)) = E_no ∪ ⋃ m : ℕ, E_hit m := by
        ext ω
        simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, E_no, E_hit, Set.mem_ofPred_eq,
          true_iff]
        by_cases hall : ∀ s : ℕ, ¬ HasInterEdge r P (dwTraj r μ X ω s)
        · exact Or.inl hall
        · push Not at hall
          classical
          exact Or.inr ⟨Nat.find hall, Nat.find_spec hall, fun s hs ↦ Nat.find_min hall hs⟩
      have htot : (1 : ℝ≥0∞) = dwMeasure n hn E_no + ∑' m : ℕ, dwMeasure n hn (E_hit m) := by
        rw [← measure_univ (μ := dwMeasure n hn), huniv_eq,
          measure_union (Set.disjoint_iUnion_right.mpr hE_no_disj)
            (MeasurableSet.iUnion hE_hit_meas),
          measure_iUnion hE_hit_disj hE_hit_meas]
      have hGood_union : E_no ∪ ⋃ m : ℕ, (E_hit m ∩ Good) ⊆ Good :=
        Set.union_subset hE_no_sub (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      have hGood_disj₁ : Disjoint E_no (⋃ m : ℕ, (E_hit m ∩ Good)) :=
        Set.disjoint_iUnion_right.mpr fun m ↦ (hE_no_disj m).mono_right Set.inter_subset_left
      have hGood_disj₂ : Pairwise fun m₁ m₂ ↦ Disjoint (E_hit m₁ ∩ Good) (E_hit m₂ ∩ Good) :=
        fun m₁ m₂ hne ↦ (hE_hit_disj hne).mono Set.inter_subset_left Set.inter_subset_left
      have hpow_le_one : p ^ ((k + 1 - 1) * B) ≤ 1 := pow_le_one₀ (zero_le) hp_le_one
      calc p ^ ((k + 1 - 1) * B)
          = 1 * p ^ ((k + 1 - 1) * B) := (one_mul _).symm
        _ = (dwMeasure n hn E_no + ∑' m : ℕ, dwMeasure n hn (E_hit m)) *
              p ^ ((k + 1 - 1) * B) := by rw [htot]
        _ = dwMeasure n hn E_no * p ^ ((k + 1 - 1) * B) +
              ∑' m : ℕ, dwMeasure n hn (E_hit m) * p ^ ((k + 1 - 1) * B) := by
            rw [add_mul, ENNReal.tsum_mul_right]
        _ ≤ dwMeasure n hn E_no + ∑' m : ℕ, dwMeasure n hn (E_hit m ∩ Good) :=
            add_le_add (mul_le_of_le_one_right (zero_le) hpow_le_one)
              (tsum_le_tsum hslice)
        _ = dwMeasure n hn (E_no ∪ ⋃ m : ℕ, (E_hit m ∩ Good)) := by
            rw [measure_union hGood_disj₁
                (MeasurableSet.iUnion fun m ↦ (hE_hit_meas m).inter hGood_meas),
              measure_iUnion hGood_disj₂ fun m ↦ (hE_hit_meas m).inter hGood_meas]
        _ ≤ dwMeasure n hn Good := measure_mono hGood_union

/-- **Lemma `robust` at time $t = 0$**: there exist constants $T \in \mathbb{Z}^+$ and
$\delta \in (0, 1)$ depending only on $(n, r, \mu)$ such that $\mathbb{P}(\xi_X \le T) \ge \delta$
for every state $X \in \mathbb{R}^{n \times d}$. -/
theorem robust_at_state {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ) :
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ 0 < δ ∧ δ < 1 ∧
      ∀ X : OpinionState n d,
        ENNReal.ofReal δ ≤
          dwMeasure n hn {ω : SampleSpace n |
            switchCount r (dwTraj r μ X ω) 0 ≤ (T : ℝ≥0∞)} := by
  have : NeZero n := ⟨by omega⟩
  let ε : ℝ := epsThreshold r μ
  let B : ℕ := mergeTimeBound r μ ε
  let T : ℕ := (n - 1) * (B + 1)
  have hT_pos : 0 < T := Nat.mul_pos (by omega) (by omega)
  let c : ℝ := Fintype.card (AgentPair n)
  let δ : ℝ := (1 / 2) * (c⁻¹) ^ ((n - 1) * B)
  have hcard_pos : 0 < Fintype.card (AgentPair n) :=
    Fintype.card_pos_iff.mpr (nonempty_agentPair hn)
  have hc_pos : 0 < c := Nat.cast_pos.mpr hcard_pos
  have hc_ge_one : 1 ≤ c := Nat.one_le_cast.mpr hcard_pos
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    have hpow_le : (c⁻¹) ^ ((n - 1) * B) ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr hc_pos.le) (inv_le_one_of_one_le₀ hc_ge_one)
    dsimp only [δ]
    linarith
  refine ⟨T, δ, hT_pos, hδ_pos, hδ_lt_one, fun X ↦ ?_⟩
  let P₀ : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n)))
  have hP₀ : IsEpsPartition P₀ X ε := by
    refine ⟨fun C hC ↦ ?_, fun i ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
      exact ⟨Finset.singleton_nonempty i, by simpa [ε] using (epsThreshold_pos hr hμ).le⟩
    · exact ⟨{i}, Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_singleton_self i⟩
    · intro A hA B hB hAB
      rcases Finset.mem_coe.mp hA |> Finset.mem_image.mp with ⟨a, _, rfl⟩
      rcases Finset.mem_coe.mp hB |> Finset.mem_image.mp with ⟨b, _, rfl⟩
      exact Finset.disjoint_left.mpr fun x hxa hxb ↦
        hAB (by
          simp only [id_eq, Finset.mem_singleton] at hxa hxb
          rw [← hxa, ← hxb])
  have hP₀_card : P₀.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hprob := prob_switchCount_le_of_partition hn hr hμ n (by omega) X P₀ hP₀ hP₀_card
  have hδ_le_enn : ENNReal.ofReal δ ≤ ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) ^ ((n - 1) * B) := by
    have hδ_le_real : δ ≤ (c⁻¹) ^ ((n - 1) * B) := by
      have hpow_nonneg : 0 ≤ (c⁻¹) ^ ((n - 1) * B) := pow_nonneg (inv_nonneg.mpr hc_pos.le) _
      dsimp only [δ]
      linarith
    calc ENNReal.ofReal δ ≤ ENNReal.ofReal ((c⁻¹) ^ ((n - 1) * B)) :=
          ENNReal.ofReal_le_ofReal hδ_le_real
      _ = (ENNReal.ofReal (c⁻¹)) ^ ((n - 1) * B) :=
          ENNReal.ofReal_pow (inv_nonneg.mpr hc_pos.le) _
      _ = ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) ^ ((n - 1) * B) := by
          rw [ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_natCast]
  exact hδ_le_enn.trans hprob

/-- **Lemma `robust`** (`\label{robust}`, Appendix D `\label{proof_robust}`):
there exist constants $T \in \mathbb{Z}^+$ and $\delta \in (0, 1)$ depending only on $(n, r, \mu)$
such that for any time $t \ge 0$ and initial state $X(0) \in \mathbb{R}^{n \times d}$,
$\mathbb{P}(\xi_{X(t)} \le T) \ge \delta$. -/
theorem robust {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ) :
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (t : ℕ) (X₀ : OpinionState n d),
        ENNReal.ofReal δ ≤
          dwMeasure n hn {ω : SampleSpace n |
            switchCount r (dwTraj r μ X₀ ω) t ≤ (T : ℝ≥0∞)} := by
  obtain ⟨T, δ, hT, hδ0, hδ1, hat⟩ := robust_at_state (d := d) hn hr hμ
  refine ⟨T, δ, hT, hδ0, hδ1, fun t X₀ ↦ ?_⟩
  let G : (Fin t → AgentPair n) → Set (SampleSpace n) := fun u ↦
    {ω' : SampleSpace n |
      switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ t u) ω') 0 ≤ (T : ℝ≥0∞)}
  have hG_meas : ∀ u, True → MeasurableSet (G u) := fun u _ ↦
    measurableSet_switchCount_le r μ (trajAtPrefix r μ X₀ t u) T
  have hlow := dwMeasure_prefix_lower hn (fun _ : Fin t → AgentPair n ↦ True) G hG_meas
    (fun u _ ↦ hat (trajAtPrefix r μ X₀ t u))
  have huniv : dwMeasure n hn {ω : SampleSpace n | True} = 1 := measure_univ
  rw [huniv, one_mul] at hlow
  have heq :
      {ω : SampleSpace n | True ∧ shiftSample t ω ∈ G (takePrefix t ω)} =
        {ω : SampleSpace n | switchCount r (dwTraj r μ X₀ ω) t ≤ (T : ℝ≥0∞)} := by
    ext ω
    simp only [G, true_and, Set.mem_ofPred_eq]
    have hshift_eq :
        switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ t (takePrefix t ω)) (shiftSample t ω)) 0 =
          switchCount r (dwTraj r μ X₀ ω) t := by
      rw [switchCount_def, switchCount_def]
      refine tsum_congr fun s ↦ ?_
      simp only [zero_add]
      have h1 : dwTraj r μ (trajAtPrefix r μ X₀ t (takePrefix t ω)) (shiftSample t ω) (s + 1) =
          dwTraj r μ X₀ ω (t + (s + 1)) := by
        rw [dwTraj_add r μ X₀ ω t (s + 1)]
        congr 1
        exact (dwTraj_eq_trajAtPrefix r μ X₀ t ω).symm
      have h2 : dwTraj r μ (trajAtPrefix r μ X₀ t (takePrefix t ω)) (shiftSample t ω) s =
          dwTraj r μ X₀ ω (t + s) := by
        rw [dwTraj_add r μ X₀ ω t s]
        congr 1
        exact (dwTraj_eq_trajAtPrefix r μ X₀ t ω).symm
      have h1' : t + (s + 1) = t + s + 1 := by omega
      rw [h1, h2, h1']
    rw [hshift_eq]
  rw [← heq]
  exact hlow

/-! ### 4. Hitting-time decomposition and Lemma `robust2` -/

/-- `m` is the first time at which the cumulative switch count reaches `target`. -/
private noncomputable def IsFirstSwitchHit {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) (target : ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ prefixSwitches r traj m = target ∧ prefixSwitches r traj (m - 1) < target

private lemma isFirstSwitchHit_unique {n d : ℕ} {r : Fin n → ℝ} {traj : ℕ → OpinionState n d}
    {target m₁ m₂ : ℕ} (h1 : IsFirstSwitchHit r traj target m₁)
    (h2 : IsFirstSwitchHit r traj target m₂) :
    m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m₁ ≤ m₂ - 1 := by omega
    have hlt' := (prefixSwitches_mono r traj hle).trans_lt h2.2.2
    rw [h1.2.1] at hlt'
    omega
  · have hle : m₂ ≤ m₁ - 1 := by omega
    have hlt' := (prefixSwitches_mono r traj hle).trans_lt h1.2.2
    rw [h2.2.1] at hlt'
    omega

private lemma le_switchCount_iff_exists_firstSwitchHit {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) {target : ℕ} (htarget : 1 ≤ target) :
    ((target : ℕ) : ℝ≥0∞) ≤ switchCount r traj 0 ↔
      ∃ m : ℕ, IsFirstSwitchHit r traj target m := by
  constructor
  · intro hle
    have hex : ∃ N : ℕ, target ≤ prefixSwitches r traj N := by
      by_contra hnot
      push Not at hnot
      have hbound : switchCount r traj 0 ≤ ((target - 1 : ℕ) : ℝ≥0∞) :=
        switchCount_le_of_prefixSwitches_le r traj fun N ↦ Nat.le_pred_of_lt (hnot N)
      have hlt : ((target - 1 : ℕ) : ℝ≥0∞) < ((target : ℕ) : ℝ≥0∞) :=
        Nat.cast_lt.mpr (by omega)
      exact not_lt_of_ge (hle.trans hbound) hlt
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : target ≤ prefixSwitches r traj m := Nat.find_spec hex
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      have h0 : prefixSwitches r traj 0 = 0 := prefixSwitches_zero r traj
      rw [hm0, h0] at hm_spec
      omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne_zero
    have hm_prev : prefixSwitches r traj (m - 1) < target :=
      not_le.mp (Nat.find_min hex (by omega))
    have hm_succ : prefixSwitches r traj m ≤ prefixSwitches r traj (m - 1) + 1 := by
      have heq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [heq]
      exact prefixSwitches_succ_le r traj (m - 1)
    exact ⟨m, hm1, by omega, hm_prev⟩
  · rintro ⟨m, _, hmeq, _⟩
    rw [switchCount_zero_eq_prefix_add r traj m, hmeq]
    exact le_self_add

private lemma lt_switchCount_iff_succ_le {n d : ℕ} (r : Fin n → ℝ)
    (traj : ℕ → OpinionState n d) (k : ℕ) :
    ((k : ℕ) : ℝ≥0∞) < switchCount r traj 0 ↔
      ((k + 1 : ℕ) : ℝ≥0∞) ≤ switchCount r traj 0 := by
  constructor
  · intro hlt
    rw [le_switchCount_iff_exists_firstSwitchHit r traj (by omega)]
    have hex : ∃ N : ℕ, k + 1 ≤ prefixSwitches r traj N := by
      by_contra hnot
      push Not at hnot
      have hbound : switchCount r traj 0 ≤ ((k : ℕ) : ℝ≥0∞) :=
        switchCount_le_of_prefixSwitches_le r traj fun N ↦ Nat.lt_succ_iff.mp (hnot N)
      exact not_lt_of_ge hbound hlt
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : k + 1 ≤ prefixSwitches r traj m := Nat.find_spec hex
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      have h0 : prefixSwitches r traj 0 = 0 := prefixSwitches_zero r traj
      rw [hm0, h0] at hm_spec
      omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne_zero
    have hm_prev : prefixSwitches r traj (m - 1) < k + 1 :=
      not_le.mp (Nat.find_min hex (by omega))
    have hm_succ : prefixSwitches r traj m ≤ prefixSwitches r traj (m - 1) + 1 := by
      have heq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [heq]
      exact prefixSwitches_succ_le r traj (m - 1)
    exact ⟨m, hm1, by omega, hm_prev⟩
  · intro hle
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hle

/-- Predicate on a finite prefix `u : Fin m → AgentPair n` equivalent to `IsFirstSwitchHit`
at time `m`. -/
private noncomputable def PrefixFirstSwitchHit {n d : ℕ} (r μ : Fin n → ℝ)
    (X₀ : OpinionState n d) (target m : ℕ) (u : Fin m → AgentPair n) : Prop :=
  1 ≤ m ∧
    prefixSwitchesOfPrefix r μ X₀ m u m le_rfl = target ∧
    prefixSwitchesOfPrefix r μ X₀ m u (m - 1) (Nat.sub_le m 1) < target

private lemma isFirstSwitchHit_dwTraj_iff {n d : ℕ} (r μ : Fin n → ℝ)
    (X₀ : OpinionState n d) (target m : ℕ) (ω : SampleSpace n) :
    IsFirstSwitchHit r (dwTraj r μ X₀ ω) target m ↔
      PrefixFirstSwitchHit r μ X₀ target m (takePrefix m ω) := by
  simp only [IsFirstSwitchHit, PrefixFirstSwitchHit,
    prefixSwitches_dwTraj_eq r μ X₀ m ω m le_rfl,
    prefixSwitches_dwTraj_eq r μ X₀ m ω (m - 1) (Nat.sub_le m 1)]

/-- **Lemma `robust2`** (`\label{robust2}`, Appendix E `\label{proof_robust2}`):
for any initial state $X(0) \in \mathbb{R}^{n \times d}$, $\mathbb{P}(\xi_{X(0)} < \infty) = 1$. -/
theorem robust2 {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    (X₀ : OpinionState n d) :
    ∀ᵐ ω ∂dwMeasure n hn, switchCount r (dwTraj r μ X₀ ω) 0 < ⊤ := by
  classical
  obtain ⟨T, δ, _, hδ0, hδ1, hat⟩ := robust_at_state (d := d) hn hr hμ
  let T' : ℕ := T + 1
  let A : ℕ → Set (SampleSpace n) := fun k ↦
    {ω : SampleSpace n | ((k * T' : ℕ) : ℝ≥0∞) < switchCount r (dwTraj r μ X₀ ω) 0}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := by
    intro k
    have heq : A k =
        {ω : SampleSpace n | switchCount r (dwTraj r μ X₀ ω) 0 ≤ ((k * T' : ℕ) : ℝ≥0∞)}ᶜ := by
      ext ω
      simp [A]
    rw [heq]
    exact (measurableSet_switchCount_le r μ X₀ (k * T')).compl
  have hstep : ∀ k : ℕ,
      dwMeasure n hn (A (k + 1)) ≤ ENNReal.ofReal (1 - δ) * dwMeasure n hn (A k) := by
    intro k
    let target : ℕ := k * T' + 1
    let H : ℕ → Set (SampleSpace n) := fun m ↦
      {ω : SampleSpace n | IsFirstSwitchHit r (dwTraj r μ X₀ ω) target m}
    have hH_meas : ∀ m : ℕ, MeasurableSet (H m) := by
      intro m
      have heq :
          H m = {ω : SampleSpace n | PrefixFirstSwitchHit r μ X₀ target m (takePrefix m ω)} := by
        ext ω
        exact isFirstSwitchHit_dwTraj_iff r μ X₀ target m ω
      rw [heq]
      exact measurableSet_preimage_takePrefix {u | PrefixFirstSwitchHit r μ X₀ target m u}
    have hH_disj : Pairwise fun m₁ m₂ ↦ Disjoint (H m₁) (H m₂) := by
      intro m₁ m₂ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (isFirstSwitchHit_unique h1 h2)
    have hAk_union : A k = ⋃ m : ℕ, H m := by
      ext ω
      simp only [A, H, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact (lt_switchCount_iff_succ_le r (dwTraj r μ X₀ ω) (k * T')).trans
        (le_switchCount_iff_exists_firstSwitchHit r (dwTraj r μ X₀ ω) (by omega))
    have hAk1_sub : A (k + 1) ⊆ A k := by
      intro ω hω
      simp only [A, Set.mem_ofPred_eq] at hω ⊢
      have hle : ((k * T' : ℕ) : ℝ≥0∞) ≤ (((k + 1) * T' : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right T' (Nat.le_succ k))
      exact hle.trans_lt hω
    have hAk1_union : A (k + 1) = ⋃ m : ℕ, (H m ∩ A (k + 1)) := by
      rw [← Set.iUnion_inter, ← hAk_union, Set.inter_eq_right.mpr hAk1_sub]
    have hAk1_disj : Pairwise fun m₁ m₂ ↦ Disjoint (H m₁ ∩ A (k + 1)) (H m₂ ∩ A (k + 1)) :=
      fun m₁ m₂ hne ↦ (hH_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hslice : ∀ m : ℕ,
        dwMeasure n hn (H m ∩ A (k + 1)) ≤ ENNReal.ofReal (1 - δ) * dwMeasure n hn (H m) := by
      intro m
      let G : (Fin m → AgentPair n) → Set (SampleSpace n) := fun u ↦
        {ω' : SampleSpace n |
          ¬ (switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ m u) ω') 0 ≤ (T : ℝ≥0∞))}
      have hG_meas : ∀ u, PrefixFirstSwitchHit r μ X₀ target m u → MeasurableSet (G u) :=
        fun u _ ↦ (measurableSet_switchCount_le r μ (trajAtPrefix r μ X₀ m u) T).compl
      have hG_bound : ∀ u, PrefixFirstSwitchHit r μ X₀ target m u →
          dwMeasure n hn (G u) ≤ ENNReal.ofReal (1 - δ) := by
        intro u _
        let S : Set (SampleSpace n) :=
          {ω' : SampleSpace n |
            switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ m u) ω') 0 ≤ (T : ℝ≥0∞)}
        have hS_meas : MeasurableSet S :=
          measurableSet_switchCount_le r μ (trajAtPrefix r μ X₀ m u) T
        have hG_eq_compl : G u = Sᶜ := rfl
        rw [hG_eq_compl, prob_compl_eq_one_sub hS_meas, ENNReal.ofReal_sub 1 hδ0.le,
          ENNReal.ofReal_one]
        exact tsub_le_tsub_left (hat (trajAtPrefix r μ X₀ m u)) 1
      have hinter_eq :
          H m ∩ A (k + 1) =
            {ω : SampleSpace n |
              PrefixFirstSwitchHit r μ X₀ target m (takePrefix m ω) ∧
                shiftSample m ω ∈ G (takePrefix m ω)} := by
        ext ω
        simp only [Set.mem_inter_iff, H, A, G, Set.mem_ofPred_eq]
        rw [isFirstSwitchHit_dwTraj_iff r μ X₀ target m ω]
        refine and_congr_right fun hhit ↦ ?_
        have hhit' : IsFirstSwitchHit r (dwTraj r μ X₀ ω) target m :=
          (isFirstSwitchHit_dwTraj_iff r μ X₀ target m ω).mpr hhit
        have hsplit := switchCount_zero_eq_prefix_add r (dwTraj r μ X₀ ω) m
        have hshift_traj :
            (fun s ↦ dwTraj r μ X₀ ω (m + s)) =
              dwTraj r μ (trajAtPrefix r μ X₀ m (takePrefix m ω)) (shiftSample m ω) := by
          funext s
          rw [dwTraj_add]
          congr 1
          exact dwTraj_eq_trajAtPrefix r μ X₀ m ω
        rw [hshift_traj, hhit'.2.1] at hsplit
        rw [lt_switchCount_iff_succ_le r (dwTraj r μ X₀ ω) ((k + 1) * T'), hsplit]
        have htarget_add : (k + 1) * T' + 1 = target + (T + 1) := by
          dsimp only [target, T']
          ring
        rw [htarget_add, Nat.cast_add]
        constructor
        · intro hle hleT
          have hsum_le :
              ((target : ℕ) : ℝ≥0∞) +
                switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ m (takePrefix m ω))
                  (shiftSample m ω)) 0 ≤
                  ((target : ℕ) : ℝ≥0∞) + (T : ℝ≥0∞) :=
            add_le_add_right hleT _
          have hlt : ((target : ℕ) : ℝ≥0∞) + (T : ℝ≥0∞) <
              ((target : ℕ) : ℝ≥0∞) + ((T + 1 : ℕ) : ℝ≥0∞) := by
            rw [← Nat.cast_add, ← Nat.cast_add]
            exact Nat.cast_lt.mpr (by omega)
          exact not_lt_of_ge (hle.trans hsum_le) hlt
        · intro hnot
          push Not at hnot
          have hsucc : ((T + 1 : ℕ) : ℝ≥0∞) ≤
              switchCount r (dwTraj r μ (trajAtPrefix r μ X₀ m (takePrefix m ω))
                (shiftSample m ω)) 0 := by
            rw [← lt_switchCount_iff_succ_le]
            exact hnot
          exact add_le_add_right hsucc _
      have hHm_eq :
          H m = {ω : SampleSpace n | PrefixFirstSwitchHit r μ X₀ target m (takePrefix m ω)} := by
        ext ω
        exact isFirstSwitchHit_dwTraj_iff r μ X₀ target m ω
      have hHm_sum : dwMeasure n hn (H m) =
          ∑ u ∈ Finset.univ.filter (PrefixFirstSwitchHit r μ X₀ target m),
            dwMeasure n hn (prefixCylinder u) := by
        rw [hHm_eq]
        have heq_u :
            {ω : SampleSpace n | PrefixFirstSwitchHit r μ X₀ target m (takePrefix m ω)} =
              ⋃ u ∈ Finset.univ.filter (PrefixFirstSwitchHit r μ X₀ target m),
                prefixCylinder u := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, prefixCylinder]
          exact ⟨fun h ↦ ⟨takePrefix m ω, h, rfl⟩, fun ⟨u, h, hu⟩ ↦ hu ▸ h⟩
        rw [heq_u, measure_biUnion_finset]
        · intro u₁ _ u₂ _ hne
          exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        · intro u _
          exact measurableSet_prefixCylinder u
      rw [hinter_eq,
        dwMeasure_prefix_filter_and_shift hn (PrefixFirstSwitchHit r μ X₀ target m) G hG_meas,
        hHm_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [mul_comm (ENNReal.ofReal (1 - δ))]
      exact mul_le_mul_of_nonneg_left (hG_bound u (Finset.mem_filter.mp hu).2) (zero_le)
    rw [hAk1_union, measure_iUnion hAk1_disj (fun m ↦ (hH_meas m).inter (hA_meas (k + 1))),
      hAk_union, measure_iUnion hH_disj hH_meas, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hslice
  have hgeom : ∀ k : ℕ, dwMeasure n hn (A k) ≤ (ENNReal.ofReal (1 - δ)) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact prob_le_one
    | succ k ih =>
      calc dwMeasure n hn (A (k + 1))
          ≤ ENNReal.ofReal (1 - δ) * dwMeasure n hn (A k) := hstep k
        _ ≤ ENNReal.ofReal (1 - δ) * (ENNReal.ofReal (1 - δ)) ^ k :=
            mul_le_mul_of_nonneg_left ih (zero_le)
        _ = (ENNReal.ofReal (1 - δ)) ^ (k + 1) := by rw [pow_succ']
  have htop_sub : ∀ k : ℕ,
      {ω : SampleSpace n | ¬ (switchCount r (dwTraj r μ X₀ ω) 0 < ⊤)} ⊆ A k := by
    intro k ω hω
    simp only [not_lt, top_le_iff, A, Set.mem_ofPred_eq] at hω ⊢
    rw [hω]
    exact ENNReal.natCast_lt_top (k * T')
  have htop_le : ∀ k : ℕ,
      dwMeasure n hn {ω : SampleSpace n | ¬ (switchCount r (dwTraj r μ X₀ ω) 0 < ⊤)} ≤
        (ENNReal.ofReal (1 - δ)) ^ k := fun k ↦
    (measure_mono (htop_sub k)).trans (hgeom k)
  have hq_lt_one : ENNReal.ofReal (1 - δ) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (1 - δ)) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one
  have hzero :
      dwMeasure n hn {ω : SampleSpace n | ¬ (switchCount r (dwTraj r μ X₀ ω) 0 < ⊤)} = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' htend htop_le)
  exact ae_iff.mpr hzero

end Papers.arxiv_2409_01593
