module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.Topologies
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Topological Characterization of Terminating Consensus

Continuity of terminating global decision maps (`lem:cont:unif:consensus`,
`lem:cont:nonunif:consensus`) and clopen-partition characterizations of uniform and non-uniform
terminating consensus (`thm:char:unif`, `thm:char:nonunif`), including the sharp locally
observable obedience repair for the uniform converse (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set
open scoped Topology

namespace SystemModel

section PartitionAlg

variable {P C V : Type*}

private def genDecides (M : SystemModel P C V) (K : P → C → Set M.admissible)
    (part : V → Set M.admissible) (p : P) (C' : C) (v : V) : Prop :=
  ∃ γ ∈ M.admissible, ∃ t₁ t₂ : ℕ, t₁ ≤ t₂ ∧ M.indist p C' (γ t₂) ∧
    (K p (γ t₁)).Nonempty ∧ K p (γ t₁) ⊆ part v

private lemma genDecides_congr {M : SystemModel P C V} {K : P → C → Set M.admissible}
    {part : V → Set M.admissible} {p : P} {C₁ C₂ : C} (h : M.indist p C₁ C₂) (v : V) :
    genDecides M K part p C₁ v ↔ genDecides M K part p C₂ v :=
  ⟨fun ⟨γ, hγ, t₁, t₂, ht, h₁, hne, hsub⟩ ↦
      ⟨γ, hγ, t₁, t₂, ht, M.indist_trans (M.indist_symm h) h₁, hne, hsub⟩,
   fun ⟨γ, hγ, t₁, t₂, ht, h₂, hne, hsub⟩ ↦
      ⟨γ, hγ, t₁, t₂, ht, M.indist_trans h h₂, hne, hsub⟩⟩

private lemma genDecides_unique {M : SystemModel P C V} {K : P → C → Set M.admissible}
    (hK_congr : ∀ {p C₁ C₂}, M.indist p C₁ C₂ → K p C₁ = K p C₂)
    (hK_anti : ∀ {γ}, γ ∈ M.admissible → ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → K p (γ t₂) ⊆ K p (γ t₁))
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part)) {p : P} {C' : C}
    {v w : V} (hv : genDecides M K part p C' v) (hw : genDecides M K part p C' w) : v = w := by
  obtain ⟨γ, hγ, t₁, t₂, ht, hCγ, hne₁, hsub₁⟩ := hv
  obtain ⟨γ', hγ', t'₁, t'₂, ht', hCγ', hne₂, hsub₂⟩ := hw
  obtain ⟨s, _, h1s⟩ := M.historyRecall γ hγ γ' hγ' p t'₂ ht
    (M.indist_trans (M.indist_symm hCγ) hCγ')
  rcases le_or_gt s t'₁ with hst | hts
  · have hsub' : K p (γ' t'₁) ⊆ part v :=
      (hK_anti hγ' p hst).trans (by rw [← hK_congr h1s]; exact hsub₁)
    obtain ⟨δ, hδ⟩ := hne₂
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne)) (hsub' hδ) (hsub₂ hδ)
  · obtain ⟨r, hr, h2r⟩ := M.historyRecall γ' hγ' γ hγ p t₁ hts.le (M.indist_symm h1s)
    have hsub' : K p (γ t₁) ⊆ part w :=
      (hK_anti hγ p hr).trans (by rw [← hK_congr h2r]; exact hsub₂)
    obtain ⟨δ, hδ⟩ := hne₁
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne)) (hsub₁ hδ) (hsub' hδ)

private noncomputable def genAlg (M : SystemModel P C V) (K : P → C → Set M.admissible)
    (part : V → Set M.admissible) (p : P) (C' : C) : Option V := by
  classical
  exact if h : ∃ v : V, genDecides M K part p C' v then some (Classical.choose h) else none

private lemma genAlg_eq_some_iff {M : SystemModel P C V} {K : P → C → Set M.admissible}
    (hK_congr : ∀ {p C₁ C₂}, M.indist p C₁ C₂ → K p C₁ = K p C₂)
    (hK_anti : ∀ {γ}, γ ∈ M.admissible → ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → K p (γ t₂) ⊆ K p (γ t₁))
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part)) {p : P} {C' : C}
    {v : V} : genAlg M K part p C' = some v ↔ genDecides M K part p C' v := by
  classical
  rw [genAlg]
  split_ifs with hex
  · refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
    · cases h; exact Classical.choose_spec hex
    · exact congrArg some
        (genDecides_unique hK_congr hK_anti hdisj (Classical.choose_spec hex) hv)
  · exact ⟨fun h ↦ (by cases h), fun hv ↦ False.elim (hex ⟨v, hv⟩)⟩

private lemma genAlg_isTerminatingAlg {M : SystemModel P C V} {K : P → C → Set M.admissible}
    (hK_congr : ∀ {p C₁ C₂}, M.indist p C₁ C₂ → K p C₁ = K p C₂)
    (hK_anti : ∀ {γ}, γ ∈ M.admissible → ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → K p (γ t₂) ⊆ K p (γ t₁))
    {part : V → Set M.admissible} (hdisj : Pairwise (Disjoint on part)) :
    M.IsTerminatingAlg (genAlg M K part) := by
  refine ⟨fun p C₁ C₂ h ↦ ?_, fun γ hγ p t₁ t₂ ht v hv ↦ ?_⟩
  · classical
    simp only [genAlg]
    have heqv : (∃ v, genDecides M K part p C₁ v) ↔ ∃ v, genDecides M K part p C₂ v :=
      exists_congr fun v ↦ genDecides_congr h v
    split_ifs with h₁ h₂ h₂
    · exact congrArg some (genDecides_unique hK_congr hK_anti hdisj
        ((genDecides_congr h _).mp (Classical.choose_spec h₁)) (Classical.choose_spec h₂))
    · exact False.elim (h₂ (heqv.mp h₁))
    · exact False.elim (h₁ (heqv.mpr h₂))
    · rfl
  · rw [genAlg_eq_some_iff hK_congr hK_anti hdisj] at hv ⊢
    obtain ⟨γ₀, hγ₀, s₁, s₂, hs, h12, hne, hsub⟩ := hv
    obtain ⟨t₀, ht₀, h0⟩ := M.historyRecall γ₀ hγ₀ γ hγ p t₁ hs (M.indist_symm h12)
    refine ⟨γ, hγ, t₀, t₂, ht₀.trans ht, M.indist_refl p (γ t₂), ?_, ?_⟩
    · rwa [← hK_congr h0]
    · rwa [← hK_congr h0]

end PartitionAlg

section UniformCharacterization

variable {P C V : Type*} (M : SystemModel P C V)

/-- Continuity of the global decision function of a uniform terminating consensus algorithm
with respect to `unifTopology` (`lem:cont:unif:consensus`). -/
theorem continuous_termGlobalDecision_unif [Finite P] [Nonempty P] [TopologicalSpace V]
    {Δ : P → C → Option V} (hΔ : M.SolvesUnifTerminating Δ) :
    @Continuous M.admissible V M.unifTopology _
      (M.termGlobalDecision Δ hΔ.solvesNonUnifTerminating) := by
  classical
  let f := M.termGlobalDecision Δ hΔ.solvesNonUnifTerminating
  refine (@continuous_def M.admissible V M.unifTopology _ f).mpr fun s _ ↦ ?_
  rw [unifTopology_def, Metric.isOpen_weakMetricTopology_iff]
  intro γ hγ
  let F : Finset P := (Set.toFinite (M.obExec γ.1)).toFinset
  let t₀ : P → ℕ := fun p ↦ if hp : p ∈ M.obExec γ.1 then
    Classical.choose (M.termGlobalDecision_eventually_eq Δ hΔ.solvesNonUnifTerminating hp) else 0
  let T₁ := F.sup t₀
  have hT₁ : ∀ p ∈ M.obExec γ.1, Δ p (γ.1 T₁) = some (f γ) := fun p hp ↦ by
    have hspec := Classical.choose_spec
      (M.termGlobalDecision_eventually_eq Δ hΔ.solvesNonUnifTerminating hp)
    have hle : t₀ p ≤ T₁ := Finset.le_sup ((Set.Finite.mem_toFinset _).mpr hp)
    simp only [t₀, hp, ↓reduceDIte] at hle
    exact hspec T₁ hle
  let G : Finset P := (Set.toFinite {q : P | q ∉ M.obExec γ.1}).toFinset
  let tq : P → ℕ := fun q ↦ if hq : q ∉ M.obExec γ.1 then
    Classical.choose (not_forall.mp ((M.mem_obExec_iff).not.mp hq)) else 0
  let T₂ := G.sup tq
  have hT₂ : ∀ q : P, q ∉ M.obExec γ.1 → q ∉ M.ob (γ.1 T₂) := fun q hq hmem ↦ by
    have hnot := Classical.choose_spec (not_forall.mp ((M.mem_obExec_iff).not.mp hq))
    have hle : tq q ≤ T₂ := Finset.le_sup ((Set.Finite.mem_toFinset _).mpr hq)
    simp only [tq, hq] at hle
    exact hnot (M.ob_anti γ.1 γ.2 hle hmem)
  let T := max T₁ T₂
  refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun δ hδ ↦ ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall] at hδ
  obtain ⟨q, hq⟩ := M.unifDist_lt_iff.mp hδ
  obtain ⟨hind, hqγ, _⟩ := (M.viewDist_lt_inv_two_pow_iff q γ.1 δ.1 T).mp hq T le_rfl
  have hqob : q ∈ M.obExec γ.1 := by
    by_contra hnot
    exact hT₂ q hnot (M.ob_anti γ.1 γ.2 (le_max_right T₁ T₂) hqγ)
  have hdecδ : Δ q (δ.1 T) = some (f γ) := by
    rw [← hΔ.isAlg.eq_of_indist hind]
    exact hΔ.isAlg.irrevocable γ.1 γ.2 q (le_max_left T₁ T₂) (f γ) (hT₁ q hqob)
  have hfδ : f δ = f γ := hΔ.termGlobalDecision_eq_of_eq_some q hdecδ
  change δ ∈ f ⁻¹' s
  simpa only [Set.mem_preimage, hfδ] using hγ

/-- Forward direction of `thm:char:unif`: uniform terminating consensus induces a
`unifTopology`-clopen partition preserving `v`-valence. -/
theorem clopen_partition_of_solvesUnifTerminating [Finite P] [Nonempty P]
    {Δ : P → C → Option V} (hΔ : M.SolvesUnifTerminating Δ) :
    ∃ part : V → Set M.admissible,
      (∀ v, @IsClopen M.admissible M.unifTopology (part v)) ∧
      Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
      (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) := by
  let _inst : TopologicalSpace V := ⊥
  have _disc : DiscreteTopology V := ⟨rfl⟩
  let f := M.termGlobalDecision Δ hΔ.solvesNonUnifTerminating
  have hcont : @Continuous M.admissible V M.unifTopology _ f :=
    M.continuous_termGlobalDecision_unif hΔ
  refine ⟨fun v ↦ f ⁻¹' {v},
    fun v ↦ @IsClopen.preimage M.admissible V M.unifTopology _ {v}
      (@isClopen_discrete V _ _ {v}) f hcont,
    fun v w hvw ↦ Set.disjoint_left.mpr fun γ h₁ h₂ ↦ hvw (h₁.symm.trans h₂),
    Set.eq_univ_iff_forall.mpr fun γ ↦ Set.mem_iUnion.mpr ⟨f γ, rfl⟩,
    fun v γ hv ↦ M.termGlobalDecision_eq_of_isValent hΔ.solvesNonUnifTerminating hv⟩

private def compatExecs (M : SystemModel P C V) (p : P) (C' : C) : Set M.admissible :=
  {δ : M.admissible | ∃ s : ℕ, p ∈ M.ob (δ.1 s) ∧ M.indist p C' (δ.1 s)}

private lemma compatExecs_congr {M : SystemModel P C V} {p : P} {C₁ C₂ : C}
    (h : M.indist p C₁ C₂) : compatExecs M p C₁ = compatExecs M p C₂ := by
  ext δ; simp only [compatExecs, Set.mem_ofPred_eq]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦
    ⟨fun h₁ ↦ M.indist_trans (M.indist_symm h) h₁, fun h₂ ↦ M.indist_trans h h₂⟩

private lemma compatExecs_antitone {M : SystemModel P C V} {γ : ℕ → C} (hγ : γ ∈ M.admissible)
    (p : P) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : compatExecs M p (γ t₂) ⊆ compatExecs M p (γ t₁) := by
  intro δ ⟨s, hp, hind⟩
  obtain ⟨s', hs', hind'⟩ := M.historyRecall γ hγ δ.1 δ.2 p s ht hind
  exact ⟨s', M.ob_anti δ.1 δ.2 hs' hp, hind'⟩

/-- Backward direction of `thm:char:unif` under locally observable obedience (`hob`): a clopen
partition in `unifTopology` preserving `v`-valence yields a uniform terminating consensus
algorithm. -/
theorem solvesUnifTerminating_of_partition_clopen
    (hob : ∀ ⦃γ δ : ℕ → C⦄, γ ∈ M.admissible → δ ∈ M.admissible → ∀ p t s,
      M.indist p (γ t) (δ s) → p ∈ M.ob (δ s) → p ∈ M.ob (γ t))
    {part : V → Set M.admissible} (hcl : ∀ v, @IsClopen M.admissible M.unifTopology (part v))
    (hdisj : Pairwise (Disjoint on part)) (hcov : (⋃ v, part v) = Set.univ)
    (hval : ∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :
    ∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ := by
  let Δ := genAlg M (compatExecs M) part
  have halg : M.IsTerminatingAlg Δ :=
    genAlg_isTerminatingAlg (compatExecs_congr (M := M)) (compatExecs_antitone (M := M)) hdisj
  have hmem_of_dec : ∀ {γ : M.admissible} {p : P} {t : ℕ} {v : V},
      Δ p (γ.1 t) = some v → γ ∈ part v := fun {γ p t v} hv ↦ by
    rw [genAlg_eq_some_iff (compatExecs_congr (M := M)) (compatExecs_antitone (M := M)) hdisj] at hv
    obtain ⟨γ₀, hγ₀, s₁, s₂, hs, h12, ⟨δ, s, hpδ, hδ⟩, hsub⟩ := hv
    obtain ⟨t₀, ht₀, h0⟩ := M.historyRecall γ₀ hγ₀ γ.1 γ.2 p t hs (M.indist_symm h12)
    have hpγ : p ∈ M.ob (γ.1 t₀) :=
      hob γ.2 δ.2 p t₀ s (M.indist_trans (M.indist_symm h0) hδ) hpδ
    exact hsub (by rw [compatExecs_congr h0]; exact ⟨t₀, hpγ, M.indist_refl p (γ.1 t₀)⟩)
  refine ⟨Δ, halg, ?_, ?_, ?_⟩
  · intro γ hγ p hp
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (⟨γ, hγ⟩ : M.admissible))
    have hopen : @IsOpen M.admissible M.unifTopology (part v) := (hcl v).2
    rw [unifTopology_def] at hopen
    obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hopen) ⟨γ, hγ⟩ hv
    obtain ⟨l, hl⟩ := exists_inv_two_pow_lt hr
    obtain ⟨L, hL⟩ := M.exists_weakClock_ge hγ hp l
    refine ⟨L, v, (genAlg_eq_some_iff (compatExecs_congr (M := M))
      (compatExecs_antitone (M := M)) hdisj).mpr ⟨γ, hγ, L, L, le_rfl,
      M.indist_refl p (γ L), ⟨⟨γ, hγ⟩, L, (M.mem_obExec_iff.mp hp) L, M.indist_refl p (γ L)⟩,
      fun δ ⟨s, hpδ, hind⟩ ↦ hball ?_⟩⟩
    rw [QuasiUniformity.mem_forwardOpenBall]
    refine lt_trans (lt_of_le_of_lt (M.unifDist_le_viewDist p γ δ.1) ?_) hl
    refine (M.viewDist_lt_inv_two_pow_iff p γ δ.1 l).mpr fun k hk ↦ ?_
    have hk_wc : k ≤ M.weakClock p (γ L) := hk.trans (hL L le_rfl)
    have hls : l ≤ s := (hL L le_rfl).trans (M.weakClock_le δ.1 δ.2 p (γ L) s hind)
    exact ⟨M.fullInfoRecall γ hγ δ.1 δ.2 p L s hind k hk_wc,
      (M.mem_obExec_iff.mp hp) k, M.ob_anti δ.1 δ.2 (hk.trans hls) hpδ⟩
  · intro γ hγ p q t₁ t₂ v₁ v₂ hv₁ hv₂
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne))
      (hmem_of_dec (γ := ⟨γ, hγ⟩) hv₁) (hmem_of_dec (γ := ⟨γ, hγ⟩) hv₂)
  · intro γ v hv p hp t w hw
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne))
      (hmem_of_dec (γ := ⟨γ, hv.admissible⟩) hw) (hval v ⟨γ, hv.admissible⟩ hv)

/-- Topological characterization of uniform terminating consensus under locally observable
obedience. -/
theorem solvesUnifTerminating_iff_partition_clopen [Finite P] [Nonempty P]
    (hob : ∀ ⦃γ δ : ℕ → C⦄, γ ∈ M.admissible → δ ∈ M.admissible → ∀ p t s,
      M.indist p (γ t) (δ s) → p ∈ M.ob (δ s) → p ∈ M.ob (γ t)) :
    (∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ) ↔
      ∃ part : V → Set M.admissible,
        (∀ v, @IsClopen M.admissible M.unifTopology (part v)) ∧
        Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
        (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :=
  ⟨fun ⟨_, hΔ⟩ ↦ M.clopen_partition_of_solvesUnifTerminating hΔ,
    fun ⟨_, hcl, hdisj, hcov, hval⟩ ↦
      M.solvesUnifTerminating_of_partition_clopen hob hcl hdisj hcov hval⟩

/-- Topological characterization of uniform terminating consensus when every process is obedient
throughout every admissible execution. -/
theorem solvesUnifTerminating_iff_partition_clopen_of_forall_obExec [Finite P] [Nonempty P]
    (hob : ∀ γ ∈ M.admissible, ∀ p : P, p ∈ M.obExec γ) :
    (∃ Δ : P → C → Option V, M.SolvesUnifTerminating Δ) ↔
      ∃ part : V → Set M.admissible,
        (∀ v, @IsClopen M.admissible M.unifTopology (part v)) ∧
        Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
        (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :=
  M.solvesUnifTerminating_iff_partition_clopen fun γ _ hγ _ p t _ _ _ ↦
    M.obExec_subset_ob γ t (hob γ hγ p)

end UniformCharacterization

section NonUniformCharacterization

variable {P C V : Type*} (M : SystemModel P C V)

/-- Continuity of the global decision function of a non-uniform terminating consensus algorithm
with respect to `nonunifTopology` (`lem:cont:nonunif:consensus`). -/
theorem continuous_termGlobalDecision_nonunif [Finite P] [TopologicalSpace V]
    {Δ : P → C → Option V} (hΔ : M.SolvesNonUnifTerminating Δ) :
    @Continuous M.admissible V M.nonunifTopology _ (M.termGlobalDecision Δ hΔ) := by
  classical
  let f := M.termGlobalDecision Δ hΔ
  refine (@continuous_def M.admissible V M.nonunifTopology _ f).mpr fun s _ ↦ ?_
  rw [nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
  intro γ hγ
  let F : Finset P := (Set.toFinite (M.obExec γ.1)).toFinset
  let t₀ : P → ℕ := fun p ↦ if hp : p ∈ M.obExec γ.1 then
    Classical.choose (M.termGlobalDecision_eventually_eq Δ hΔ hp) else 0
  let T := F.sup t₀
  have hT : ∀ p ∈ M.obExec γ.1, Δ p (γ.1 T) = some (f γ) := fun p hp ↦ by
    have hspec := Classical.choose_spec (M.termGlobalDecision_eventually_eq Δ hΔ hp)
    have hle : t₀ p ≤ T := Finset.le_sup ((Set.Finite.mem_toFinset _).mpr hp)
    simp only [t₀, hp, ↓reduceDIte] at hle
    exact hspec T hle
  have hpow1 : (2 : ℝ) ^ (-(T : ℤ)) ≤ 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(T : ℤ) ≤ 0)).trans_eq (zpow_zero 2)
  refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun δ hδ ↦ ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall] at hδ
  obtain ⟨p, ⟨hpγ, hpδ⟩, hpdist⟩ := (M.nonunifDist_lt_iff hpow1).mp hδ
  obtain ⟨hind, _, _⟩ := (M.viewDist_lt_inv_two_pow_iff p γ.1 δ.1 T).mp hpdist T le_rfl
  have hdecδ : Δ p (δ.1 T) = some (f γ) := by rw [← hΔ.isAlg.eq_of_indist hind, hT p hpγ]
  have hfδ : f δ = f γ := M.termGlobalDecision_eq_of_eq_some hΔ hpδ hdecδ
  change δ ∈ f ⁻¹' s
  simpa only [Set.mem_preimage, hfδ] using hγ

private def obCompatExecs (M : SystemModel P C V) (p : P) (C' : C) : Set M.admissible :=
  {δ : M.admissible | p ∈ M.obExec δ.1 ∧ ∃ s : ℕ, M.indist p C' (δ.1 s)}

private lemma obCompatExecs_congr {M : SystemModel P C V} {p : P} {C₁ C₂ : C}
    (h : M.indist p C₁ C₂) : obCompatExecs M p C₁ = obCompatExecs M p C₂ := by
  ext δ; simp only [obCompatExecs, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ exists_congr fun s ↦
    ⟨fun h₁ ↦ M.indist_trans (M.indist_symm h) h₁, fun h₂ ↦ M.indist_trans h h₂⟩

private lemma obCompatExecs_antitone {M : SystemModel P C V} {γ : ℕ → C} (hγ : γ ∈ M.admissible)
    (p : P) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    obCompatExecs M p (γ t₂) ⊆ obCompatExecs M p (γ t₁) := by
  intro δ ⟨hp, s, hind⟩
  obtain ⟨s', _, hind'⟩ := M.historyRecall γ hγ δ.1 δ.2 p s ht hind
  exact ⟨hp, s', hind'⟩

/-- Topological characterization of non-uniform terminating consensus (`thm:char:nonunif`):
solvability is equivalent to the existence of a `nonunifTopology`-clopen partition of
`M.admissible` preserving `v`-valence. -/
theorem solvesNonUnifTerminating_iff_partition_clopen [Finite P] :
    (∃ Δ : P → C → Option V, M.SolvesNonUnifTerminating Δ) ↔
      ∃ part : V → Set M.admissible,
        (∀ v, @IsClopen M.admissible M.nonunifTopology (part v)) ∧
        Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
        (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    let _inst : TopologicalSpace V := ⊥
    have _disc : DiscreteTopology V := ⟨rfl⟩
    let f := M.termGlobalDecision Δ hΔ
    have hcont : @Continuous M.admissible V M.nonunifTopology _ f :=
      M.continuous_termGlobalDecision_nonunif hΔ
    refine ⟨fun v ↦ f ⁻¹' {v},
      fun v ↦ @IsClopen.preimage M.admissible V M.nonunifTopology _ {v}
        (@isClopen_discrete V _ _ {v}) f hcont,
      fun v w hvw ↦ Set.disjoint_left.mpr fun γ h₁ h₂ ↦ hvw (h₁.symm.trans h₂),
      Set.eq_univ_iff_forall.mpr fun γ ↦ Set.mem_iUnion.mpr ⟨f γ, rfl⟩,
      fun v γ hv ↦ M.termGlobalDecision_eq_of_isValent hΔ hv⟩
  · rintro ⟨part, hcl, hdisj, hcov, hval⟩
    let Δ := genAlg M (obCompatExecs M) part
    have halg : M.IsTerminatingAlg Δ :=
      genAlg_isTerminatingAlg (obCompatExecs_congr (M := M)) (obCompatExecs_antitone (M := M)) hdisj
    have hmem_of_dec : ∀ {γ : M.admissible} {p : P} {t : ℕ} {v : V},
        p ∈ M.obExec γ.1 → Δ p (γ.1 t) = some v → γ ∈ part v := fun {γ p t v} hpγ hv ↦ by
      rw [genAlg_eq_some_iff (obCompatExecs_congr (M := M))
        (obCompatExecs_antitone (M := M)) hdisj] at hv
      obtain ⟨γ₀, hγ₀, s₁, s₂, hs, h12, _, hsub⟩ := hv
      obtain ⟨t₀, _, h0⟩ := M.historyRecall γ₀ hγ₀ γ.1 γ.2 p t hs (M.indist_symm h12)
      exact hsub (by rw [obCompatExecs_congr h0]; exact ⟨hpγ, t₀, M.indist_refl p (γ.1 t₀)⟩)
    refine ⟨Δ, halg, ?_, ?_, ?_⟩
    · intro γ hγ p hp
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (⟨γ, hγ⟩ : M.admissible))
      have hopen : @IsOpen M.admissible M.nonunifTopology (part v) := (hcl v).2
      rw [nonunifTopology_def] at hopen
      obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hopen) ⟨γ, hγ⟩ hv
      obtain ⟨l, hl⟩ := exists_inv_two_pow_lt hr
      obtain ⟨L, hL⟩ := M.exists_weakClock_ge hγ hp l
      refine ⟨L, v, (genAlg_eq_some_iff (obCompatExecs_congr (M := M))
        (obCompatExecs_antitone (M := M)) hdisj).mpr ⟨γ, hγ, L, L, le_rfl,
        M.indist_refl p (γ L), ⟨⟨γ, hγ⟩, hp, L, M.indist_refl p (γ L)⟩,
        fun δ ⟨hpδ, s, hind⟩ ↦ hball ?_⟩⟩
      rw [QuasiUniformity.mem_forwardOpenBall]
      refine lt_trans (lt_of_le_of_lt (M.nonunifDist_le_viewDist ⟨hp, hpδ⟩) ?_) hl
      refine (M.viewDist_lt_inv_two_pow_iff p γ δ.1 l).mpr fun k hk ↦ ?_
      exact ⟨M.fullInfoRecall γ hγ δ.1 δ.2 p L s hind k (hk.trans (hL L le_rfl)),
        M.obExec_subset_ob _ k hp, M.obExec_subset_ob _ k hpδ⟩
    · intro γ hγ p hp q hq t₁ t₂ v₁ v₂ hv₁ hv₂
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj hne))
        (hmem_of_dec (γ := ⟨γ, hγ⟩) hp hv₁) (hmem_of_dec (γ := ⟨γ, hγ⟩) hq hv₂)
    · intro γ v hv p hp t w hw
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj hne))
        (hmem_of_dec (γ := ⟨γ, hv.admissible⟩) hp hw) (hval v ⟨γ, hv.admissible⟩ hv)

end NonUniformCharacterization

end SystemModel

end Papers.arxiv_2411_07106
