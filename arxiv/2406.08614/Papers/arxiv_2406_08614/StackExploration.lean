module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.Percolation.AdaptiveDeferred
public import Papers.arxiv_2406_08614.Defs
public import Papers.arxiv_2406_08614.StackCones
public import Papers.arxiv_2406_08614.StackSymmetry
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.QuasiTransitiveSharpness
import PaperLib.Probability.Percolation.SubcriticalDecay
/-!
# Adaptive Dynamic Cluster Explorations for the Stack Model (`arxiv-2406.08614`, Section 4)
Formalization of the sequential edge-boundary exploration processes `ℰ_{n_k}`, `ℰ_{n_{-k}}`,
and hitting times `T^+`, `T^-`
via `AdaptiveDeferred` and vertical reflection symmetry.
## Main declarations
- `ae_exists_stackDownCone_disconn_of_infinite`: almost sure finiteness `T^+ < ∞` of the upward
  adaptive exploration sequence.
- `ae_exists_stackUpCone_disconn_of_infinite`: almost sure finiteness `T^- < ∞` of the downward
  adaptive exploration sequence.
- `inhomBondTheta_eq_zero_of_ae_finite_reinforced`: reduction of `θ^R(p, q) = 0` to almost-sure
  finiteness of the reinforced edges reachable from `(o, 0)`.
- `not_inhomBondMeasure_fail_le_paper`: counterexample to the uncomplemented exploration failure
  bound `\label{eq:T+}` (`main.tex` lines 789–796).
## Source correspondence
- `main.tex` (lines 733–810): `\label{eq:T+}`, `\label{eq:T-}`
  (`ae_exists_stackDownCone_disconn_of_infinite`,
  `ae_exists_stackUpCone_disconn_of_infinite`, `inhomBondTheta_eq_zero_of_ae_finite_reinforced`).
## Formalization Notes
- Lines 789–796: claims
  `ℙ_{p,q}^Λ(T^+ > m) = ∏_{k=1}^m ℙ_{p,q}^Λ(ℰ_{n_k} failed) ≤ ((1/2)(1 - q)^{c(G, l₀)})^m ≤ 2^{-m}`,
  confusing Proposition 2's success lower bound `δ = (1 / 2) * (1 - q) ^ c(G, l₀)` with the
  failure-probability upper bound `1 - δ`. Refuted at `m = 1` on `hasse ℤ` in
  `not_inhomBondMeasure_fail_le_paper`; sharp repair `ae_exists_stackDownCone_disconn_of_infinite`
  proves `(1 - δ) ^ m → 0`.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
section StackExploration
private lemma exists_stack_cone_cross_no_edgeIn {V : Type*} (G : SimpleGraph V) (o : V)
    {ψ : ℝ → ℝ} {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) {Λ : ℤ → ℕ+} {k : ℤ}
    {ω : (G □ hasse ℤ).edgeSet → Bool}
    (hcross : ∃ u ∈ stackDownCone G o ψ L l₀ Λ k, ∃ w ∈ stackUpCone G o ψ L l₀ Λ k,
      ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w) :
    ∃ (u : V × ℤ) (w : V × ℤ) (p : ((G □ hasse ℤ).bondOpenGraph ω).Walk u w),
      u ∈ stackDownCone G o ψ L l₀ Λ k ∧ w ∈ stackUpCone G o ψ L l₀ Λ k ∧
      ∀ e ∈ p.edges, ¬ (∀ y ∈ e, y ∈ stackDownCone G o ψ L l₀ Λ k) := by
  obtain ⟨u₀, hu₀, w, hw, ⟨p₀⟩⟩ := hcross
  have hw_not : w ∉ stackDownCone G o ψ L l₀ Λ k :=
    Set.disjoint_left.mp (disjoint_stackUpCone_stackDownCone G o ψ L hl₀ Λ k) hw
  obtain ⟨u, p, hu, _, hno⟩ := walk_suffix_no_edgeIn ((G □ hasse ℤ).bondOpenGraph ω)
    (stackDownCone G o ψ L l₀ Λ k) p₀ hu₀ hw_not
  exact ⟨u, w, p, hu, hw, hno⟩
private lemma stack_cones_cross_iff_exists_prefix {V : Type*} (G : SimpleGraph V) (o : V)
    {ψ : ℝ → ℝ} {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) (Λ : ℤ → ℕ+) (k : ℤ)
    (enc : Encodable (G □ hasse ℤ).edgeSet) (ω : (G □ hasse ℤ).edgeSet → Bool) :
    (∃ u ∈ stackDownCone G o ψ L l₀ Λ k, ∃ w ∈ stackUpCone G o ψ L l₀ Λ k,
      ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w) ↔
    ∃ N : ℕ, ∃ (u : V × ℤ) (w : V × ℤ) (p : ((G □ hasse ℤ).bondOpenGraph ω).Walk u w),
      u ∈ stackDownCone G o ψ L l₀ Λ k ∧ w ∈ stackUpCone G o ψ L l₀ Λ k ∧
      ∀ a ∈ p.edges, ∃ ha : a ∈ (G □ hasse ℤ).edgeSet,
        @Encodable.encode _ enc ⟨a, ha⟩ ≤ N ∧
          ¬ edgeInRegion (stackDownCone G o ψ L l₀ Λ k) ⟨a, ha⟩ := by
  constructor
  · intro hcross
    obtain ⟨u, w, p, hu, hw, hno⟩ := exists_stack_cone_cross_no_edgeIn G o hl₀ hcross
    let f_enc : ((G □ hasse ℤ).bondOpenGraph ω).Dart → ℕ := fun d ↦
      @Encodable.encode _ enc ⟨d.edge, (G □ hasse ℤ).mem_edgeSet.mpr d.adj.1⟩
    let N : ℕ := p.darts.foldr (fun d m ↦ max (f_enc d) m) 0
    have hfold : ∀ (l : List ((G □ hasse ℤ).bondOpenGraph ω).Dart)
        (d : ((G □ hasse ℤ).bondOpenGraph ω).Dart), d ∈ l →
        f_enc d ≤ l.foldr (fun d' m ↦ max (f_enc d') m) 0 := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons d₀ tl ih =>
        intro d h; rcases List.mem_cons.mp h with rfl | htl
        · exact le_max_left _ _
        · exact (ih d htl).trans (le_max_right _ _)
    have hleN : ∀ a ∈ p.edges, ∃ ha : a ∈ (G □ hasse ℤ).edgeSet,
        @Encodable.encode _ enc ⟨a, ha⟩ ≤ N := by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (show a ∈ List.map Dart.edge p.darts from ha)
      exact ⟨(G □ hasse ℤ).mem_edgeSet.mpr d.adj.1, hfold p.darts d hd⟩
    refine ⟨N, u, w, p, hu, hw, fun a ha ↦ ?_⟩
    obtain ⟨haG, hle⟩ := hleN a ha
    exact ⟨haG, hle, hno a ha⟩
  · rintro ⟨_, u, w, p, hu, hw, _⟩
    exact ⟨u, hu, w, hw, ⟨p⟩⟩
private noncomputable def conePrefixFinset {V : Type*} (G : SimpleGraph V) (o : V)
    (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ)
    (enc : Encodable (G □ hasse ℤ).edgeSet) (N : ℕ) : Finset (G □ hasse ℤ).edgeSet := by
  classical
  let _ := enc
  exact ((Finset.range (N + 1)).filterMap (Encodable.decode₂ (G □ hasse ℤ).edgeSet)
    fun a a' b ha hb ↦
      (Encodable.decode₂_eq_some.mp (Option.mem_def.mp ha)).symm.trans
        (Encodable.decode₂_eq_some.mp (Option.mem_def.mp hb))).filter
    fun e ↦ ¬ edgeInRegion (stackDownCone G o ψ L l₀ Λ k) e
private lemma mem_conePrefixFinset {V : Type*} {G : SimpleGraph V} {o : V}
    {ψ : ℝ → ℝ} {L l₀ : ℕ} {Λ : ℤ → ℕ+} {k : ℤ}
    {enc : Encodable (G □ hasse ℤ).edgeSet} {N : ℕ} {e : (G □ hasse ℤ).edgeSet} :
    e ∈ conePrefixFinset G o ψ L l₀ Λ k enc N ↔
      @Encodable.encode _ enc e ≤ N ∧ ¬ edgeInRegion (stackDownCone G o ψ L l₀ Λ k) e := by
  classical
  let _ := enc
  unfold conePrefixFinset
  rw [Finset.mem_filter, Finset.mem_filterMap]
  simp only [Finset.mem_range, Encodable.decode₂_eq_some]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, hnot⟩; exact ⟨Nat.lt_succ_iff.mp hn, hnot⟩
  · rintro ⟨hle, hnot⟩; exact ⟨⟨Encodable.encode e, Nat.lt_succ_of_le hle, rfl⟩, hnot⟩
private noncomputable def coneCrossTruncEvent {V : Type*} (G : SimpleGraph V) (o : V)
    (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ)
    (enc : Encodable (G □ hasse ℤ).edgeSet) (N : ℕ) :
    Set (∀ _ : conePrefixFinset G o ψ L l₀ Λ k enc N, Bool) :=
  {η | ∃ (u : V × ℤ) (w : V × ℤ),
    u ∈ stackDownCone G o ψ L l₀ Λ k ∧ w ∈ stackUpCone G o ψ L l₀ Λ k ∧
    ∃ (p : (G □ hasse ℤ).Walk u w), ∀ a ∈ p.edges,
      ∃ (ha : a ∈ (G □ hasse ℤ).edgeSet)
        (hmem : ⟨a, ha⟩ ∈ conePrefixFinset G o ψ L l₀ Λ k enc N),
        η ⟨⟨a, ha⟩, hmem⟩ = true}
private lemma coneCrossTruncEvent_preimage_eq {V : Type*} (G : SimpleGraph V) (o : V)
    (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ)
    (enc : Encodable (G □ hasse ℤ).edgeSet) (N : ℕ) :
    (fun (ω : (G □ hasse ℤ).edgeSet → Bool)
        (e : conePrefixFinset G o ψ L l₀ Λ k enc N) ↦ ω e.1) ⁻¹'
      coneCrossTruncEvent G o ψ L l₀ Λ k enc N =
    {ω | ∃ (u : V × ℤ) (w : V × ℤ) (p : ((G □ hasse ℤ).bondOpenGraph ω).Walk u w),
      u ∈ stackDownCone G o ψ L l₀ Λ k ∧ w ∈ stackUpCone G o ψ L l₀ Λ k ∧
      ∀ a ∈ p.edges, ∃ ha : a ∈ (G □ hasse ℤ).edgeSet,
        @Encodable.encode _ enc ⟨a, ha⟩ ≤ N ∧
          ¬ edgeInRegion (stackDownCone G o ψ L l₀ Λ k) ⟨a, ha⟩} := by
  ext ω; simp only [Set.mem_preimage, coneCrossTruncEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, w, hu, hw, p, hp⟩
    refine ⟨u, w, p.transfer ((G □ hasse ℤ).bondOpenGraph ω) fun a ha ↦ ?_, hu, hw, fun a ha ↦ ?_⟩
    · obtain ⟨haG, _, htrue⟩ := hp a ha
      rw [bondOpenGraph_edgeSet]; exact ⟨haG, htrue⟩
    · rw [Walk.edges_transfer] at ha
      obtain ⟨haG, hmem, _⟩ := hp a ha; exact ⟨haG, mem_conePrefixFinset.mp hmem⟩
  · rintro ⟨u, w, p, hu, hw, hp⟩
    refine ⟨u, w, hu, hw, p.mapLe ((G □ hasse ℤ).bondOpenGraph_le ω), fun a ha ↦ ?_⟩
    rw [Walk.edges_mapLe_eq_edges] at ha
    obtain ⟨haG, hle, hnot⟩ := hp a ha
    have hopen := p.edges_subset_edgeSet ha; rw [bondOpenGraph_edgeSet] at hopen
    exact ⟨haG, mem_conePrefixFinset.mpr ⟨hle, hnot⟩, hopen.2⟩
private lemma measurableSet_coneCrossTruncEvent {V : Type*} (G : SimpleGraph V) (o : V)
    (ψ : ℝ → ℝ) (L l₀ : ℕ) (Λ : ℤ → ℕ+) (k : ℤ)
    (enc : Encodable (G □ hasse ℤ).edgeSet) (N : ℕ) :
    MeasurableSet (coneCrossTruncEvent G o ψ L l₀ Λ k enc N) :=
  Set.Countable.measurableSet (Set.to_countable _)
private noncomputable def stackExploreState {V : Type*} (G : SimpleGraph V) (o : V)
    [G.LocallyFinite] (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    (L : ℕ) {l₀ : ℕ} (hl₀ : 1 ≤ l₀) (Λ : ℤ → ℕ+) {good : ℕ → Prop}
    (hinf : ∀ M : ℕ, ∃ k ≥ M, good k)
    (enc : Encodable (G □ hasse ℤ).edgeSet) :
    ℕ → ((G □ hasse ℤ).edgeSet → Bool) → (Finset (G □ hasse ℤ).edgeSet × Bool)
  | 0, _ => (∅, true)
  | m + 1, ω => by
    classical
    let prev := stackExploreState G o hconn hψ_tend L hl₀ Λ hinf enc m ω
    let K := (exists_cone_contains_finset_endpoints G o hconn hψ_tend L l₀ Λ 0 prev.1).choose
    let k := (hinf (max K.toNat l₀)).choose
    let crossEv := {ω' : (G □ hasse ℤ).edgeSet → Bool |
      ∃ u ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ), ∃ w ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
        ((G □ hasse ℤ).bondOpenGraph ω').Reachable u w}
    let crossTrunc (N : ℕ) :=
      (fun (ω' : (G □ hasse ℤ).edgeSet → Bool)
          (e : conePrefixFinset G o ψ L l₀ Λ (k : ℤ) enc N) ↦ ω' e.1) ⁻¹'
        coneCrossTruncEvent G o ψ L l₀ Λ (k : ℤ) enc N
    exact if prev.2 then
      if h : ω ∈ crossEv then
        let N := Nat.find (show ∃ N, ω ∈ crossTrunc N by
          obtain ⟨N, u, w, p, hu, hw, hp⟩ :=
            (stack_cones_cross_iff_exists_prefix G o hl₀ Λ (k : ℤ) enc ω).mp h
          refine ⟨N, ?_⟩
          dsimp only [crossTrunc]
          rw [coneCrossTruncEvent_preimage_eq G o ψ L l₀ Λ (k : ℤ) enc N]
          exact ⟨u, w, p, hu, hw, hp⟩)
        (prev.1 ∪ conePrefixFinset G o ψ L l₀ Λ (k : ℤ) enc N, true)
      else (prev.1, false)
    else (prev.1, false)
private noncomputable def stackExploreNext {V : Type*} (G : SimpleGraph V) (o : V)
    (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    (L l₀ : ℕ) (Λ : ℤ → ℕ+) {good : ℕ → Prop}
    (hinf : ∀ M : ℕ, ∃ k ≥ M, good k)
    (Rprev : Finset (G □ hasse ℤ).edgeSet) : ℕ := by
  classical
  let K := (exists_cone_contains_finset_endpoints G o hconn hψ_tend L l₀ Λ 0 Rprev).choose
  exact (hinf (max K.toNat l₀)).choose
private lemma stackExploreNext_spec {V : Type*} (G : SimpleGraph V) (o : V)
    (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    (L l₀ : ℕ) (Λ : ℤ → ℕ+) {good : ℕ → Prop} (hinf : ∀ M : ℕ, ∃ k ≥ M, good k)
    (Rprev : Finset (G □ hasse ℤ).edgeSet) :
    good (stackExploreNext G o hconn hψ_tend L l₀ Λ hinf Rprev) ∧
      l₀ ≤ stackExploreNext G o hconn hψ_tend L l₀ Λ hinf Rprev ∧
      ∀ e ∈ Rprev, edgeInRegion
        (stackDownCone G o ψ L l₀ Λ (stackExploreNext G o hconn hψ_tend L l₀ Λ hinf Rprev : ℤ))
        e := by
  classical
  dsimp only [stackExploreNext]
  let K := (exists_cone_contains_finset_endpoints G o hconn hψ_tend L l₀ Λ 0 Rprev).choose
  have hK := (exists_cone_contains_finset_endpoints G o hconn hψ_tend L l₀ Λ 0 Rprev).choose_spec
  have hk_spec := (hinf (max K.toNat l₀)).choose_spec
  refine ⟨hk_spec.2, (le_max_right K.toNat l₀).trans hk_spec.1, hK.2 _ ?_⟩
  have hK0 : 0 ≤ K := hK.1
  have hle : K.toNat ≤ (hinf (max K.toNat l₀)).choose := (le_max_left K.toNat l₀).trans hk_spec.1
  omega
private lemma measurableSet_sup_comap_reveal {Ω I : Type*}
    [Countable I]
    {mΩ ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    (Z : I → Ω → Bool) (hZ : ∀ i, @Measurable Ω Bool mΩ _ (Z i))
    (D : Ω → Finset I) (hD : ∀ d : Finset I, MeasurableSet[ℱ] {ω | D ω = d})
    (reveal : Ω → ∀ _ : I, Option Bool)
    (hrev : ∀ ω i, reveal ω i = @ite (Option Bool) (i ∈ D ω) (Classical.propDecidable _)
      (some (Z i ω)) none) :
    (ℱ ⊔ MeasurableSpace.comap reveal
      (@MeasurableSpace.pi I (fun _ ↦ Option Bool) (fun _ ↦ ⊤)) ≤ mΩ) ∧
      (∀ d : Finset I, ∀ A' : Set Ω,
        MeasurableSet[ℱ ⊔ MeasurableSpace.comap reveal
          (@MeasurableSpace.pi I (fun _ ↦ Option Bool) (fun _ ↦ ⊤))] A' →
        ∃ A'' : Set Ω, MeasurableSet[ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'' ∧
          A' ∩ {ω | D ω = d} = A'' ∩ {ω | D ω = d}) := by
  classical
  let _ : MeasurableSpace (Option Bool) := ⊤
  let mPi : MeasurableSpace (∀ _ : I, Option Bool) := MeasurableSpace.pi
  have hrev_meas : @Measurable Ω (∀ _ : I, Option Bool) mΩ mPi reveal := by
    let : MeasurableSpace Ω := mΩ
    rw [measurable_pi_iff]; intro i
    have hfun : (fun ω ↦ reveal ω i) =
        fun ω ↦ @ite (Option Bool) (i ∈ D ω) (Classical.propDecidable _) (some (Z i ω)) none :=
      funext fun ω ↦ hrev ω i
    rw [hfun]
    refine Measurable.ite ?_ ?_ ?_
    · rw [show {ω : Ω | i ∈ D ω} = ⋃ (d : Finset I) (_ : i ∈ d), {ω | D ω = d} by ext ω; simp]
      exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun _ ↦ hℱ _ (hD d)
    · exact Measurable.comp (Measurable.of_discrete (f := Option.some)) (hZ i)
    · exact measurable_const
  refine ⟨sup_le hℱ hrev_meas.comap_le, fun d A' hA' ↦ ?_⟩
  let g_d : Ω → ∀ _ : I, Option Bool := fun ω i ↦ if i ∈ d then some (Z i ω) else none
  let ℳ : MeasurableSpace Ω := ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I)
  have hg_meas : @Measurable Ω (∀ _ : I, Option Bool) ℳ mPi g_d := by
    let : MeasurableSpace Ω := ℳ
    rw [measurable_pi_iff]; intro i
    by_cases hi : i ∈ d
    · simp only [g_d, hi, ↓reduceIte]
      have hZi : @Measurable Ω Bool ℳ _ (Z i) :=
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := (d : Set I)) hi).mono
          le_sup_right le_rfl
      exact (Measurable.of_discrete (f := Option.some)).comp hZi
    · simp only [g_d, hi, ↓reduceIte]; exact measurable_const
  let 𝒢 : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦ ∃ A'' : Set Ω, MeasurableSet[ℳ] A'' ∧
        A ∩ {ω | D ω = d} = A'' ∩ {ω | D ω = d}
      measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
      measurableSet_compl := fun s ⟨s'', hs'', heq⟩ ↦ ⟨s''ᶜ, hs''.compl, by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hns, hd⟩
          have h1 := congrArg (fun S : Set Ω ↦ ω ∈ S) heq
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hd, and_true] at h1
          exact ⟨fun h ↦ hns (h1.mpr h), hd⟩
        · rintro ⟨hns'', hd⟩
          have h1 := congrArg (fun S : Set Ω ↦ ω ∈ S) heq
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hd, and_true] at h1
          exact ⟨fun h ↦ hns'' (h1.mp h), hd⟩⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose f'' hf''_m hf''_eq using hf
        refine ⟨⋃ n, f'' n, MeasurableSet.iUnion hf''_m, ?_⟩
        rw [Set.iUnion_inter, Set.iUnion_inter]
        exact Set.iUnion_congr hf''_eq }
  have hle : ℱ ⊔ MeasurableSpace.comap reveal mPi ≤ 𝒢 := by
    refine sup_le (fun A hA ↦ ⟨A, (le_sup_left : ℱ ≤ ℳ) _ hA, rfl⟩) ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨g_d ⁻¹' U, hg_meas hU, ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr_left fun hd ↦ ?_
    have hrev_eq : reveal ω = g_d ω := by
      funext i; rw [hrev]; dsimp only [g_d]; simp [hd]
    rw [hrev_eq]
  exact hle A' hA'
private def stackExploreR {Ω E : Type*} (D : ℕ → ℕ → Ω → Finset E) :
    ℕ → ℕ → Ω → Set E
  | 0, 0, _ => ∅
  | m + 1, 0, ω => ⋃ n : ℕ, stackExploreR D m n ω
  | m, n + 1, ω => stackExploreR D m n ω ∪ (D m n ω : Set E)
private def stackExploreFiltration {Ω E : Type*}
    (reveal : ℕ → ℕ → Ω → ∀ _ : E, Option Bool) : ℕ → ℕ → MeasurableSpace Ω
  | 0, 0 => ⊥
  | m + 1, 0 => ⨆ n : ℕ, stackExploreFiltration reveal m n
  | m, n + 1 =>
    stackExploreFiltration reveal m n ⊔
      MeasurableSpace.comap (reveal m n)
        (@MeasurableSpace.pi E (fun _ ↦ Option Bool) (fun _ ↦ ⊤))
private lemma measurableSet_stackExplore_cross {E : Type*} [DecidableEq E]
    (Z : E → (E → Bool) → Bool) (st : ℕ → (E → Bool) → Finset E × Bool) (next : Finset E → ℕ)
    (prefixSet : ℕ → ℕ → Finset E) (crossTrunc : ℕ → ℕ → Set (E → Bool))
    (D : ℕ → ℕ → (E → Bool) → Finset E) (reveal : ℕ → ℕ → (E → Bool) → ∀ _ : E, Option Bool)
    (ℱ : ℕ → ℕ → MeasurableSpace (E → Bool))
    (hℱ_mono : ∀ m, Monotone (ℱ m))
    (hℱ_succ : ∀ m n, ℱ m (n + 1) =
      ℱ m n ⊔ MeasurableSpace.comap (reveal m n)
        (@MeasurableSpace.pi E (fun _ ↦ Option Bool) (fun _ ↦ ⊤)))
    (hD_def : ∀ m n ω, (st m ω).2 = true → (∀ j < n, ω ∉ crossTrunc (next (st m ω).1) j) →
      D m n ω = if n = 0 then prefixSet (next (st m ω).1) 0 \ (st m ω).1
        else prefixSet (next (st m ω).1) n \
          (prefixSet (next (st m ω).1) (n - 1) ∪ (st m ω).1))
    (hrev_def : ∀ m n ω e, reveal m n ω e = if e ∈ D m n ω then some (Z e ω) else none)
    (hZ_eq : ∀ e (ω : E → Bool), Z e ω = ω e)
    (hnext_disj : ∀ r₀ : Finset E, ∀ n : ℕ, Disjoint (prefixSet (next r₀) n) r₀)
    (m k : ℕ) (r₀ : Finset E) (S_ev : Set (prefixSet (next r₀) k → Bool))
    (hcross_k : crossTrunc (next r₀) k =
      (fun (ω : E → Bool) (e : prefixSet (next r₀) k) ↦ ω e.1) ⁻¹' S_ev)
    (hm_Sn : MeasurableSet[ℱ m k]
      ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range k, (crossTrunc (next r₀) j)ᶜ)) :
    MeasurableSet[ℱ m (k + 1)]
      ((st m ⁻¹' {(r₀, true)}) ∩
        (⋂ j ∈ Finset.range k, (crossTrunc (next r₀) j)ᶜ) ∩
        crossTrunc (next r₀) k) := by
  classical
  let _ : MeasurableSpace (Option Bool) := ⊤
  let recB : (E → Bool) → E → Bool := fun ω e ↦
    decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true)
  have hrecB_e_meas : ∀ e : E, @Measurable (E → Bool) Bool (ℱ m (k + 1)) ⊤ (fun ω ↦ recB ω e) := by
    intro e
    have htrue_meas : MeasurableSet[ℱ m (k + 1)]
        {ω | decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) = true} := by
      rw [show {ω | decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) = true} =
          ⋃ i ∈ Finset.range (k + 1), {ω | reveal m i ω e = some true} by ext ω; simp]
      refine Finset.measurableSet_biUnion _ fun i hi ↦ ?_
      have hle : ℱ m (i + 1) ≤ ℱ m (k + 1) :=
        hℱ_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      refine hle _ ?_
      rw [hℱ_succ m i]
      have hsup : MeasurableSpace.comap (reveal m i)
          (@MeasurableSpace.pi E (fun _ ↦ Option Bool) (fun _ ↦ ⊤)) ≤
          ℱ m i ⊔ MeasurableSpace.comap (reveal m i)
            (@MeasurableSpace.pi E (fun _ ↦ Option Bool) (fun _ ↦ ⊤)) := le_sup_right
      have hm_e : MeasurableSet[MeasurableSpace.comap (reveal m i)
          (@MeasurableSpace.pi E (fun _ ↦ Option Bool) (fun _ ↦ ⊤))]
          {ω | reveal m i ω e = some true} :=
        ⟨(fun f : ∀ _ : E, Option Bool ↦ f e) ⁻¹' {some true},
          @measurable_pi_apply E (fun _ ↦ Option Bool) (fun _ ↦ ⊤) e
            {some true} (measurableSet_singleton (some true)), rfl⟩
      exact hsup _ hm_e
    intro t _
    by_cases ht0 : false ∈ t <;> by_cases ht1 : true ∈ t
    · rw [show (fun ω ↦ recB ω e) ⁻¹' t = Set.univ by
        ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        cases h : recB ω e with | false => exact ht0 | true => exact ht1]
      exact @MeasurableSet.univ _ (ℱ m (k + 1))
    · rw [show (fun ω ↦ recB ω e) ⁻¹' t =
          {ω | decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) = true}ᶜ by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]; dsimp [recB]
        cases h : decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) with
        | false => simp only [Bool.false_eq_true, not_false_eq_true, iff_true]; exact ht0
        | true => simp only [not_true_eq_false, iff_false]; exact ht1]
      exact htrue_meas.compl
    · rw [show (fun ω ↦ recB ω e) ⁻¹' t =
          {ω | decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) = true} by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; dsimp [recB]
        cases h : decide (∃ i ∈ Finset.range (k + 1), reveal m i ω e = some true) with
        | false => simp only [Bool.false_eq_true, iff_false]; exact ht0
        | true => simp only [iff_true]; exact ht1]
      exact htrue_meas
    · rw [show (fun ω ↦ recB ω e) ⁻¹' t = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        cases h : recB ω e with | false => exact ht0 | true => exact ht1]
      exact @MeasurableSet.empty _ (ℱ m (k + 1))
  let evN : Set (E → Bool) := (st m ⁻¹' {(r₀, true)}) ∩
    (⋂ j ∈ Finset.range k, (crossTrunc (next r₀) j)ᶜ) ∩
    ((fun ω (e : prefixSet (next r₀) k) ↦ recB ω e.1) ⁻¹' S_ev)
  have hf_meas : @Measurable (E → Bool) (prefixSet (next r₀) k → Bool)
      (ℱ m (k + 1)) MeasurableSpace.pi (fun ω e ↦ recB ω e.1) :=
    (@measurable_pi_iff _ _ _ (ℱ m (k + 1)) _ _).mpr fun e ↦ hrecB_e_meas e.1
  have hmS : MeasurableSet S_ev := Set.Countable.measurableSet (Set.to_countable _)
  have hevN_meas : MeasurableSet[ℱ m (k + 1)] evN :=
    (hℱ_mono m (Nat.le_succ k) _ hm_Sn).inter (hf_meas hmS)
  have heq_evN : (st m ⁻¹' {(r₀, true)}) ∩
      (⋂ j ∈ Finset.range k, (crossTrunc (next r₀) j)ᶜ) ∩
      crossTrunc (next r₀) k = evN := by
    rw [hcross_k]
    ext ω; simp only [evN, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    refine and_congr_right fun ⟨hst, hno⟩ ↦ ?_
    have hrf : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
    have htf : (st m ω).2 = true := (Prod.ext_iff.mp hst).2
    refine iff_of_eq (congrArg (· ∈ S_ev) ?_)
    funext ⟨e, he⟩
    have he_notin : e ∉ r₀ := Finset.disjoint_left.mp (hnext_disj r₀ k) he
    have hex_i : ∃ i : ℕ, i ≤ k ∧ e ∈ prefixSet (next r₀) i := ⟨k, le_rfl, he⟩
    let i₀ := Nat.find hex_i
    have hi₀_le : i₀ ≤ k := (Nat.find_spec hex_i).1
    have hi₀_mem : e ∈ prefixSet (next r₀) i₀ := (Nat.find_spec hex_i).2
    have hi₀_min : ∀ j < i₀, e ∉ prefixSet (next r₀) j := fun j hj hmem ↦
      Nat.find_min hex_i hj ⟨hj.le.trans hi₀_le, hmem⟩
    have heD : e ∈ D m i₀ ω := by
      have hno_i : ∀ j < i₀, ω ∉ crossTrunc (next r₀) j := fun j hj ↦
        hno j (lt_of_lt_of_le hj hi₀_le)
      rw [hD_def m i₀ ω htf (fun j hj ↦ hrf ▸ hno_i j hj), hrf]
      cases hi₀ : i₀ with
      | zero =>
        rw [hi₀] at hi₀_mem
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.mem_sdiff]
        exact ⟨hi₀_mem, he_notin⟩
      | succ j =>
        rw [hi₀] at hi₀_mem
        have hj_not : e ∉ prefixSet (next r₀) j := hi₀_min j (by omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), Nat.add_sub_cancel,
          Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hi₀_mem, not_or.mpr ⟨hj_not, he_notin⟩⟩
    have hiff : recB ω e = true ↔ ω e = true := by
      simp only [recB, decide_eq_true_eq, Finset.mem_range]
      constructor
      · rintro ⟨i, _, hi⟩; by_cases hmem : e ∈ D m i ω
        · rw [hrev_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hZ_eq] at hi
          exact Option.some.inj hi
        · rw [hrev_def, ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hi; cases hi
      · intro hωe; refine ⟨i₀, by omega, ?_⟩
        rw [hrev_def, ite_eq_left_iff.mpr fun h ↦ absurd heD h, hZ_eq, hωe]
    cases hrec : recB ω e <;> cases hωe : ω e <;> simp_all
  rwa [heq_evN]
/-- Almost sure existence of a disconnecting downwards cone exploration `T^+ < ∞` via
`AdaptiveDeferred`. -/
theorem ae_exists_stackDownCone_disconn_of_infinite {V : Type*} (G : SimpleGraph V) (o : V)
    [G.LocallyFinite] (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) (Λ : ℤ → ℕ+) (R_amb : Set (V × ℤ)) {good : ℕ → Prop}
    (hinf : ∀ M : ℕ, ∃ k ≥ M, good k)
    {p q : unitInterval} {δ : ℝ} (hδ_pos : 0 < δ)
    (hdisconn : ∀ k : ℕ, good k →
      δ ≤ (inhomBondMeasure (G □ hasse ℤ) R_amb p q).real
        {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
          ∃ w ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}) :
    ∀ᵐ ω ∂(inhomBondMeasure (G □ hasse ℤ) R_amb p q),
      ∃ k : ℕ, l₀ ≤ k ∧ good k ∧
        ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
          ∃ w ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w := by
  classical
  let _ : MeasurableSpace (Option Bool) := ⊤
  have _ : Countable V := hconn.countable_of_locallyFinite
  have _ : Countable (G □ hasse ℤ).edgeSet := inferInstance
  let enc : Encodable (G □ hasse ℤ).edgeSet := Encodable.ofCountable _
  let Ω := (G □ hasse ℤ).edgeSet → Bool
  let E := (G □ hasse ℤ).edgeSet
  let P : Measure Ω := inhomBondMeasure (G □ hasse ℤ) R_amb p q
  let Z : E → Ω → Bool := fun e ω ↦ ω e
  let ν : E → Measure Bool :=
    fun e ↦ bernoulliMeasure true false (inhomBondProfile (G □ hasse ℤ) R_amb p q e)
  have hZ : ∀ e, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hZ_indep : iIndepFun Z P := iIndepFun_eval_bernoulliProdMeasure _
  have hZ_law : ∀ e, P.map (Z e) = ν e := fun e ↦ map_eval_bernoulliProdMeasure _ e
  let next := stackExploreNext G o hconn hψ_tend L l₀ Λ hinf
  let nextSpec := stackExploreNext_spec G o hconn hψ_tend L l₀ Λ hinf
  let crossEv : ℕ → Set Ω := fun k ↦
    {ω | ∃ u ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ), ∃ w ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
      ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}
  have hm_cross : ∀ k : ℕ, MeasurableSet (crossEv k) := fun k ↦ by
    rw [show crossEv k = ⋃ (u : V × ℤ) (_ : u ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ))
        (w : V × ℤ) (_ : w ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ)),
        (G □ hasse ℤ).bondConnEvent u w by
      ext ω; dsimp only [crossEv]
      simp only [bondConnEvent_def, Set.mem_iUnion, exists_prop]; exact Iff.rfl]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        (G □ hasse ℤ).measurableSet_bondConnEvent _ _
  let prefixSet : ℕ → ℕ → Finset E := fun k N ↦ conePrefixFinset G o ψ L l₀ Λ (k : ℤ) enc N
  have hprefixSet_mono : ∀ k, Monotone (prefixSet k) := fun k N₁ N₂ hN e he ↦ by
    rw [mem_conePrefixFinset] at he ⊢; exact ⟨he.1.trans hN, he.2⟩
  let crossTrunc : ℕ → ℕ → Set Ω := fun k N ↦
    (fun (ω : Ω) (e : prefixSet k N) ↦ ω e.1) ⁻¹'
      coneCrossTruncEvent G o ψ L l₀ Λ (k : ℤ) enc N
  have hcross_eq_iUnion : ∀ k : ℕ, crossEv k = ⋃ N : ℕ, crossTrunc k N := fun k ↦ by
    ext ω; refine (stack_cones_cross_iff_exists_prefix G o hl₀ Λ (k : ℤ) enc ω).trans ?_
    simp only [crossTrunc, prefixSet, Set.mem_iUnion]
    exact exists_congr fun N ↦ (coneCrossTruncEvent_preimage_eq G o ψ L l₀ Λ (k : ℤ) enc N).symm ▸
      Iff.rfl
  have hm_trunc : ∀ k N : ℕ, MeasurableSet (crossTrunc k N) := fun k N ↦
    (measurableSet_coneCrossTruncEvent G o ψ L l₀ Λ (k : ℤ) enc N).preimage
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)
  have htrunc_sub_cross : ∀ k N : ℕ, crossTrunc k N ⊆ crossEv k := fun k N ω hω ↦
    (hcross_eq_iUnion k).symm ▸ Set.mem_iUnion.mpr ⟨N, hω⟩
  let st := stackExploreState G o hconn hψ_tend L hl₀ Λ hinf enc
  let Fail : ℕ → Set Ω := fun m ↦ {ω | (st m ω).2 = true}
  let Rfin : ℕ → Ω → Finset E := fun m ω ↦ (st m ω).1
  let D : ℕ → ℕ → Ω → Finset E := fun m n ω ↦
    if (st m ω).2 = true ∧ ∀ j < n, ω ∉ crossTrunc (next (Rfin m ω)) j then
      if n = 0 then prefixSet (next (Rfin m ω)) 0 \ Rfin m ω
      else prefixSet (next (Rfin m ω)) n \ (prefixSet (next (Rfin m ω)) (n - 1) ∪ Rfin m ω)
    else ∅
  let R : ℕ → ℕ → Ω → Set E := stackExploreR D
  let reveal : ℕ → ℕ → Ω → ∀ _ : E, Option Bool := fun m n ω e ↦
    if e ∈ D m n ω then some (Z e ω) else none
  let ℱ : ℕ → ℕ → MeasurableSpace Ω := stackExploreFiltration reveal
  have hR_step : ∀ m n ω, R m (n + 1) ω = R m n ω ∪ (D m n ω : Set E) := fun _ _ _ ↦ by
    simp [R, stackExploreR]
  have hR_phase : ∀ m ω, R (m + 1) 0 ω = ⋃ n : ℕ, R m n ω := fun _ _ ↦ by
    simp [R, stackExploreR]
  have hℱ_mono : ∀ m, Monotone (ℱ m) := fun m ↦ monotone_nat_of_le_succ fun n ↦ by
    simp only [ℱ, stackExploreFiltration]; exact le_sup_left
  have hℱ_phase : ∀ m, ℱ (m + 1) 0 = ⨆ n, ℱ m n := fun _ ↦ by
    simp [ℱ, stackExploreFiltration]
  -- Inner phase step: given phase-start measurability and R m 0 = Rfin m on Fail m,
  -- prove the n-indexed invariants and deduce phase (m + 1) properties!
  have h_phase_step : ∀ m : ℕ,
      (∀ ω, (st m ω).2 = true → R m 0 ω = (Rfin m ω : Set E)) →
      (∀ p₀ : Finset E × Bool, MeasurableSet[ℱ m 0] (st m ⁻¹' {p₀})) →
      ℱ m 0 ≤ MeasurableSpace.pi →
      (∀ F : Finset E, MeasurableSet[ℱ m 0] {ω | Disjoint (F : Set E) (R m 0 ω)}) →
      (∀ n : ℕ, ℱ m n ≤ MeasurableSpace.pi ∧
        (∀ d : Finset E, MeasurableSet[ℱ m n] {ω | D m n ω = d}) ∧
        (∀ d : Finset E, ∀ A' : Set Ω, MeasurableSet[ℱ m (n + 1)] A' →
          ∃ A'' : Set Ω, MeasurableSet[ℱ m n ⊔ TauCeti.Probability.blockSigma Z (d : Set E)] A'' ∧
            A' ∩ {ω | D m n ω = d} = A'' ∩ {ω | D m n ω = d}) ∧
        (∀ ω, Disjoint (D m n ω : Set E) (R m n ω)) ∧
        (∀ F : Finset E, MeasurableSet[ℱ m n] {ω | Disjoint (F : Set E) (R m n ω)}) ∧
        (∀ r₀ : Finset E, MeasurableSet[ℱ m (n + 1)]
          ((st m ⁻¹' {(r₀, true)}) ∩
            (⋂ j ∈ Finset.range n, (crossTrunc (next r₀) j)ᶜ) ∩
            crossTrunc (next r₀) n)) ∧
        (∀ r₀ : Finset E, MeasurableSet[ℱ m (n + 1)]
          ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ)) ∧
        (∀ ω, (st m ω).2 = true → (∀ j < n, ω ∉ crossTrunc (next (Rfin m ω)) j) →
          R m (n + 1) ω = (Rfin m ω : Set E) ∪
            (if ω ∉ crossTrunc (next (Rfin m ω)) n then (prefixSet (next (Rfin m ω)) n : Set E)
             else (prefixSet (next (Rfin m ω)) n : Set E)) )) := by
    intro m hRm_eq hm_st hm0_le hRm0_disj n
    induction n with
    | zero =>
      have hD0 : ∀ d : Finset E, MeasurableSet[ℱ m 0] {ω | D m 0 ω = d} := fun d ↦ by
        let S₀ : Set (Finset E × Bool) :=
            {p₀ | (if p₀.2 = true then prefixSet (next p₀.1) 0 \ p₀.1 else ∅) = d}
        have heq : {ω : Ω | D m 0 ω = d} = ⋃ p₀ ∈ S₀, (st m ⁻¹' {p₀}) := by
          ext ω; simp only [S₀, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, D, Rfin, not_lt_zero, IsEmpty.forall_iff, forall_const,
            and_true, ↓reduceIte]
          exact ⟨fun h ↦ ⟨st m ω, h, rfl⟩, fun ⟨p₀, hp₀, heq'⟩ ↦ by rwa [heq']⟩
        rw [heq]; exact MeasurableSet.iUnion fun p₀ ↦ MeasurableSet.iUnion fun _ ↦ hm_st p₀
      have hstep0 := measurableSet_sup_comap_reveal hm0_le Z hZ (D m 0) hD0 (reveal m 0)
        (fun _ _ ↦ by dsimp [reveal]; split_ifs <;> rfl)
      have hdisj0 : ∀ ω, Disjoint (D m 0 ω : Set E) (R m 0 ω) := fun ω ↦ by
        by_cases hf : (st m ω).2 = true
        · rw [hRm_eq ω hf, Finset.disjoint_coe]
          simp only [D, hf, not_lt_zero, IsEmpty.forall_iff, forall_const, and_true, ↓reduceIte]
          exact disjoint_sdiff_self_left
        · simp [D, hf]
      have hR0_union : ∀ ω, (st m ω).2 = true → (∀ j < 0, ω ∉ crossTrunc (next (Rfin m ω)) j) →
          R m 1 ω = (Rfin m ω : Set E) ∪
            (if ω ∉ crossTrunc (next (Rfin m ω)) 0 then (prefixSet (next (Rfin m ω)) 0 : Set E)
             else (prefixSet (next (Rfin m ω)) 0 : Set E)) := fun ω hf _ ↦ by
        rw [ite_self, hR_step, hRm_eq ω hf]
        simp only [D, hf, Rfin, not_lt_zero, IsEmpty.forall_iff, forall_const, and_self,
          ↓reduceIte]
        rw [← Finset.coe_union, Finset.union_sdiff_self_eq_union, Finset.union_comm,
          Finset.coe_union]
        exact Set.union_comm _ _
      have hcross0 : ∀ r₀ : Finset E, MeasurableSet[ℱ m 1]
          ((st m ⁻¹' {(r₀, true)}) ∩ (⋂ j ∈ Finset.range 0, (crossTrunc (next r₀) j)ᶜ) ∩
            crossTrunc (next r₀) 0) := fun r₀ ↦
        measurableSet_stackExplore_cross Z st next prefixSet crossTrunc D reveal ℱ
          hℱ_mono (fun _ _ ↦ by simp only [ℱ, stackExploreFiltration])
          (fun _ _ _ h1 h2 ↦ by
            dsimp only [D, Rfin]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h])
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun r₀ n ↦ Finset.disjoint_left.mpr fun e he hmem ↦
            (mem_conePrefixFinset.mp he).2 ((nextSpec r₀).2.2 e hmem))
          m 0 r₀
          (coneCrossTruncEvent G o ψ L l₀ Λ (next r₀ : ℤ) enc 0) rfl
          (by
            rw [show (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range 0, (crossTrunc (next r₀) j)ᶜ =
                st m ⁻¹' {(r₀, true)} by simp]
            exact hm_st (r₀, true))
      have hS1 : ∀ r₀ : Finset E, MeasurableSet[ℱ m 1]
          ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range 1, (crossTrunc (next r₀) j)ᶜ) := fun r₀ ↦ by
        rw [show (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range 1, (crossTrunc (next r₀) j)ᶜ =
            (st m ⁻¹' {(r₀, true)}) \
              ((st m ⁻¹' {(r₀, true)}) ∩ (⋂ j ∈ Finset.range 0, (crossTrunc (next r₀) j)ᶜ) ∩
                crossTrunc (next r₀) 0) by ext ω; simp]
        exact (hℱ_mono m (Nat.zero_le 1) _ (hm_st (r₀, true))).diff (hcross0 r₀)
      have hstep0' : ∀ (d : Finset E) (A' : Set Ω), MeasurableSet[ℱ m (0 + 1)] A' →
          ∃ A'' : Set Ω, MeasurableSet[ℱ m 0 ⊔ TauCeti.Probability.blockSigma Z (d : Set E)] A'' ∧
            A' ∩ {ω | D m 0 ω = d} = A'' ∩ {ω | D m 0 ω = d} :=
        fun d A' hA' ↦ hstep0.2 d A' (by convert hA'; simp only [ℱ, stackExploreFiltration])
      exact ⟨hm0_le, hD0, hstep0', hdisj0, hRm0_disj, hcross0, hS1, hR0_union⟩
    | succ n ihn =>
      rcases ihn with ⟨hm_n_le, hDn_meas, _, hDn_disj, hRn_disj, _, hSn1_meas, hRn1_eq⟩
      have hD_succ : ∀ d : Finset E, MeasurableSet[ℱ m (n + 1)] {ω | D m (n + 1) ω = d} :=
          fun d ↦ by
        let cOf (r₀ : Finset E) : Finset E :=
          prefixSet (next r₀) (n + 1) \ (prefixSet (next r₀) n ∪ r₀)
        have heq_d : {ω : Ω | D m (n + 1) ω = d} =
            if d = ∅ then
              (⋃ (r₀ : Finset E) (_ : cOf r₀ = ∅),
                (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ) ∪
              (⋃ (r₀ : Finset E),
                (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ)ᶜ ∩
                  (⋃ (r₀ : Finset E), st m ⁻¹' {(r₀, true)}) ∪
              (⋃ (r₀ : Finset E), st m ⁻¹' {(r₀, false)})
            else
              ⋃ (r₀ : Finset E) (_ : cOf r₀ = d),
                (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ :=
                    by
          ext ω
          by_cases hd : d = ∅
          · subst hd
            simp only [↓reduceIte, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
              Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
              Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
            constructor
            · intro h
              by_cases ht : (st m ω).2 = true
              · by_cases hno : ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j
                · left; left; refine ⟨(st m ω).1, ?_, Prod.ext rfl ht, hno⟩
                  dsimp only [D, Rfin] at h
                  rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨ht, hno⟩ h',
                    ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n),
                    Nat.add_sub_cancel] at h
                  exact h
                · left; right; refine ⟨?_, (st m ω).1, Prod.ext rfl ht⟩
                  rintro ⟨r₀, hst, hno'⟩
                  have h1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
                  exact hno fun j hj ↦ h1 ▸ hno' j hj
              · right; exact ⟨(st m ω).1, Prod.ext rfl (Bool.eq_false_iff.mpr ht)⟩
            · rintro ((⟨r₀, hcr0, hst, hno⟩ | ⟨hnot_all, r₀, hst⟩) | ⟨r₀, hst⟩)
              · have h1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
                have h2 : (st m ω).2 = true := (Prod.ext_iff.mp hst).2
                have hcond : (st m ω).2 = true ∧
                    ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j :=
                  ⟨h2, fun j hj ↦ h1 ▸ hno j hj⟩
                dsimp only [D, Rfin]
                rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcond h',
                  ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n),
                  Nat.add_sub_cancel, h1]
                exact hcr0
              · have h1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
                have h2 : (st m ω).2 = true := (Prod.ext_iff.mp hst).2
                have hnot : ¬ ((st m ω).2 = true ∧
                    ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j) :=
                  fun h ↦ hnot_all ⟨r₀, hst, fun j hj ↦ h1 ▸ h.2 j hj⟩
                dsimp only [D, Rfin]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot]
              · have h2 : (st m ω).2 = false := (Prod.ext_iff.mp hst).2
                have hnot : ¬ ((st m ω).2 = true ∧
                    ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j) :=
                  fun h ↦ Bool.noConfusion (h2.symm.trans h.1)
                dsimp only [D, Rfin]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot]
          · simp only [hd, ↓reduceIte, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range,
              exists_prop, Set.mem_ofPred_eq]
            constructor
            · intro h
              have hcond : (st m ω).2 = true ∧ ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j := by
                by_contra hn; dsimp only [D, Rfin] at h
                rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hn] at h; exact hd h.symm
              dsimp only [D, Rfin] at h
              rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcond h',
                ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n),
                Nat.add_sub_cancel] at h
              exact ⟨(st m ω).1, h, Prod.ext rfl hcond.1, hcond.2⟩
            · rintro ⟨r₀, hcr, hst, hno⟩
              have h1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
              have h2 : (st m ω).2 = true := (Prod.ext_iff.mp hst).2
              have hcond : (st m ω).2 = true ∧
                  ∀ j < n + 1, ω ∉ crossTrunc (next (st m ω).1) j :=
                ⟨h2, fun j hj ↦ h1 ▸ hno j hj⟩
              dsimp only [D, Rfin]
              rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcond h',
                ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n),
                Nat.add_sub_cancel, h1]
              exact hcr
        rw [heq_d]
        have hm_S : ∀ r₀, MeasurableSet[ℱ m (n + 1)]
            ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ) :=
          hSn1_meas
        split_ifs
        · refine ((MeasurableSet.iUnion fun r₀ ↦ MeasurableSet.iUnion fun _ ↦ hm_S r₀).union
            ((MeasurableSet.iUnion fun r₀ ↦ hm_S r₀).compl.inter
              (MeasurableSet.iUnion fun r₀ ↦
                hℱ_mono m (Nat.zero_le (n + 1)) _ (hm_st (r₀, true))))).union
            (MeasurableSet.iUnion fun r₀ ↦ hℱ_mono m (Nat.zero_le (n + 1)) _ (hm_st (r₀, false)))
        · exact MeasurableSet.iUnion fun r₀ ↦ MeasurableSet.iUnion fun _ ↦ hm_S r₀
      have hstep_succ :=
          measurableSet_sup_comap_reveal hm_n_le Z hZ (D m n) hDn_meas (reveal m n)
            (fun _ _ ↦ by dsimp [reveal]; split_ifs <;> rfl)
      have h_le_succ : ℱ m (n + 1) ≤ MeasurableSpace.pi := by
        simp only [ℱ, stackExploreFiltration] at hstep_succ ⊢; exact hstep_succ.1
      have hstep_n1 := measurableSet_sup_comap_reveal h_le_succ Z hZ (D m (n + 1)) hD_succ
        (reveal m (n + 1)) (fun _ _ ↦ by dsimp [reveal]; split_ifs <;> rfl)
      have hdisj_succ : ∀ ω, Disjoint (D m (n + 1) ω : Set E) (R m (n + 1) ω) := fun ω ↦ by
        by_cases hcond : (st m ω).2 = true ∧ ∀ j < n + 1, ω ∉ crossTrunc (next (Rfin m ω)) j
        · have hprev : ∀ j < n, ω ∉ crossTrunc (next (Rfin m ω)) j := fun j hj ↦
            hcond.2 j (Nat.lt_succ_of_lt hj)
          have hR_eq := hRn1_eq ω hcond.1 hprev
          rw [ite_self] at hR_eq
          rw [hR_eq]
          have hD_val : D m (n + 1) ω =
              prefixSet (next (Rfin m ω)) (n + 1) \ (prefixSet (next (Rfin m ω)) n ∪ Rfin m ω) := by
            dsimp only [D]
            rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcond h',
              ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n), Nat.add_sub_cancel]
          rw [hD_val, Finset.coe_sdiff, Finset.coe_union, Set.disjoint_union_right]
          exact ⟨disjoint_sdiff_self_left.mono_right Set.subset_union_right,
            disjoint_sdiff_self_left.mono_right Set.subset_union_left⟩
        · have hD_empty : D m (n + 1) ω = ∅ := by
            dsimp only [D]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
          simp [hD_empty]
      have hR_disj_succ : ∀ F : Finset E,
          MeasurableSet[ℱ m (n + 1)] {ω | Disjoint (F : Set E) (R m (n + 1) ω)} := fun F ↦ by
        rw [show {ω : Ω | Disjoint (F : Set E) (R m (n + 1) ω)} =
            {ω | Disjoint (F : Set E) (R m n ω)} ∩
              ⋃ (d : Finset E) (_ : Disjoint F d), {ω | D m n ω = d} by
          ext ω; simp only [hR_step, Set.disjoint_union_right, Set.mem_inter_iff, Set.mem_iUnion,
            exists_prop, Finset.disjoint_coe, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, D m n ω, h2, rfl⟩, fun ⟨h1, d, hd, heq⟩ ↦ ⟨h1, heq ▸ hd⟩⟩]
        exact (hℱ_mono m (Nat.le_succ n) _ (hRn_disj F)).inter (MeasurableSet.iUnion fun d ↦
          MeasurableSet.iUnion fun _ ↦ hℱ_mono m (Nat.le_succ n) _ (hDn_meas d))
      have hR_succ2 : ∀ ω, (st m ω).2 = true → (∀ j < n + 1, ω ∉ crossTrunc (next (Rfin m ω)) j) →
          R m (n + 2) ω = (Rfin m ω : Set E) ∪
            (if ω ∉ crossTrunc (next (Rfin m ω)) (n + 1)
             then (prefixSet (next (Rfin m ω)) (n + 1) : Set E)
             else (prefixSet (next (Rfin m ω)) (n + 1) : Set E)) := fun ω hf hno ↦ by
        rw [ite_self, hR_step]
        have hR_prev := hRn1_eq ω hf fun j hj ↦ hno j (Nat.lt_succ_of_lt hj)
        rw [ite_self] at hR_prev
        rw [hR_prev]
        have hD_eq : D m (n + 1) ω =
            prefixSet (next (Rfin m ω)) (n + 1) \ (prefixSet (next (Rfin m ω)) n ∪ Rfin m ω) := by
          dsimp only [D]
          rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hf, hno⟩ h',
            ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n), Nat.add_sub_cancel]
        rw [hD_eq]
        have hsub := hprefixSet_mono (next (Rfin m ω)) (Nat.le_succ n)
        ext e; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union]
        tauto
      have hcross_succ : ∀ r₀ : Finset E, MeasurableSet[ℱ m (n + 2)]
          ((st m ⁻¹' {(r₀, true)}) ∩
            (⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ) ∩
            crossTrunc (next r₀) (n + 1)) := fun r₀ ↦
        measurableSet_stackExplore_cross Z st next prefixSet crossTrunc D reveal ℱ
          hℱ_mono (fun _ _ ↦ by simp only [ℱ, stackExploreFiltration])
          (fun _ _ _ h1 h2 ↦ by
            dsimp only [D, Rfin]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h])
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun r₀ k' ↦ Finset.disjoint_left.mpr fun e he hmem ↦
            (mem_conePrefixFinset.mp he).2 ((nextSpec r₀).2.2 e hmem))
          m (n + 1) r₀
          (coneCrossTruncEvent G o ψ L l₀ Λ (next r₀ : ℤ) enc (n + 1)) rfl
          (hSn1_meas r₀)
      have hSn2 : ∀ r₀ : Finset E, MeasurableSet[ℱ m (n + 2)]
          ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 2), (crossTrunc (next r₀) j)ᶜ) :=
        fun r₀ ↦ by
        rw [show (st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 2), (crossTrunc (next r₀) j)ᶜ =
            ((st m ⁻¹' {(r₀, true)}) ∩ ⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ) \
              ((st m ⁻¹' {(r₀, true)}) ∩
                (⋂ j ∈ Finset.range (n + 1), (crossTrunc (next r₀) j)ᶜ) ∩
                crossTrunc (next r₀) (n + 1)) by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_compl_iff,
            Finset.mem_range]; constructor
          · intro ⟨h1, h2⟩; refine ⟨⟨h1, fun j hj ↦ h2 j (Nat.lt_succ_of_lt hj)⟩, fun ⟨_, h3⟩ ↦
              h2 (n + 1) (Nat.lt_succ_self _) h3⟩
          · intro ⟨⟨h1, h2⟩, hnot⟩; refine ⟨h1, fun j hj ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h2 j hlt
            · exact fun h3 ↦ hnot ⟨⟨h1, h2⟩, h3⟩]
        exact (hℱ_mono m (Nat.le_succ (n + 1)) _ (hSn1_meas r₀)).diff (hcross_succ r₀)
      have hstep_n1' : ∀ (d : Finset E) (A' : Set Ω), MeasurableSet[ℱ m (n + 1 + 1)] A' →
          ∃ A'' : Set Ω,
            MeasurableSet[ℱ m (n + 1) ⊔ TauCeti.Probability.blockSigma Z (d : Set E)] A'' ∧
            A' ∩ {ω | D m (n + 1) ω = d} = A'' ∩ {ω | D m (n + 1) ω = d} :=
        fun d A' hA' ↦ hstep_n1.2 d A' (by convert hA'; simp only [ℱ, stackExploreFiltration])
      exact ⟨h_le_succ, hD_succ, hstep_n1', hdisj_succ, hR_disj_succ, hcross_succ, hSn2, hR_succ2⟩
  have h_phase_all : ∀ m : ℕ,
      (∀ ω, (st m ω).2 = true → R m 0 ω = (Rfin m ω : Set E)) ∧
      (∀ p₀ : Finset E × Bool, MeasurableSet[ℱ m 0] (st m ⁻¹' {p₀})) ∧
      ℱ m 0 ≤ MeasurableSpace.pi ∧
      (∀ F : Finset E, MeasurableSet[ℱ m 0] {ω | Disjoint (F : Set E) (R m 0 ω)}) ∧
      (∀ n : ℕ, ℱ m n ≤ MeasurableSpace.pi ∧
        (∀ d : Finset E, MeasurableSet[ℱ m n] {ω | D m n ω = d}) ∧
        (∀ d : Finset E, ∀ A' : Set Ω, MeasurableSet[ℱ m (n + 1)] A' →
          ∃ A'' : Set Ω, MeasurableSet[ℱ m n ⊔ TauCeti.Probability.blockSigma Z (d : Set E)] A'' ∧
            A' ∩ {ω | D m n ω = d} = A'' ∩ {ω | D m n ω = d}) ∧
        (∀ ω, Disjoint (D m n ω : Set E) (R m n ω)) ∧
        (∀ F : Finset E, MeasurableSet[ℱ m n] {ω | Disjoint (F : Set E) (R m n ω)})) := by
    intro m; induction m with
    | zero =>
      have h0_eq : ∀ ω, (st 0 ω).2 = true → R 0 0 ω = (Rfin 0 ω : Set E) := fun _ _ ↦ by
        simp [R, stackExploreR, Rfin, st, stackExploreState]
      have h0_st : ∀ p₀ : Finset E × Bool, MeasurableSet[ℱ 0 0] (st 0 ⁻¹' {p₀}) := fun p₀ ↦ by
        by_cases hmem : (∅, true) ∈ ({p₀} : Set _)
        · rw [show st 0 ⁻¹' {p₀} = Set.univ by ext; simp [st, stackExploreState, hmem]]
          exact @MeasurableSet.univ _ (ℱ 0 0)
        · rw [show st 0 ⁻¹' {p₀} = ∅ by ext; simp [st, stackExploreState, hmem]]
          exact @MeasurableSet.empty _ (ℱ 0 0)
      have h0_disj : ∀ F : Finset E, MeasurableSet[ℱ 0 0] {ω | Disjoint (F : Set E) (R 0 0 ω)} :=
        fun F ↦ by
          rw [show {ω : Ω | Disjoint (F : Set E) (R 0 0 ω)} = Set.univ by
            ext; simp [R, stackExploreR]]
          exact MeasurableSet.univ
      have h0_le : ℱ 0 0 ≤ MeasurableSpace.pi := by simp [ℱ, stackExploreFiltration]
      have hinner := h_phase_step 0 h0_eq h0_st h0_le h0_disj
      exact ⟨h0_eq, h0_st, h0_le, h0_disj, fun n ↦
        ⟨(hinner n).1, (hinner n).2.1, (hinner n).2.2.1, (hinner n).2.2.2.1, (hinner n).2.2.2.2.1⟩⟩
    | succ m ihm =>
      rcases ihm with ⟨hm_eq, hm_st, hm0_le, hm_disj, hm_inner⟩
      have hinner := h_phase_step m hm_eq hm_st hm0_le hm_disj
      have hm1_le : ℱ (m + 1) 0 ≤ MeasurableSpace.pi := by
        rw [hℱ_phase]; exact iSup_le fun n ↦ (hm_inner n).1
      have hm1_eq : ∀ ω, (st (m + 1) ω).2 = true → R (m + 1) 0 ω = (Rfin (m + 1) ω : Set E) := by
        intro ω htrue
        have hst_succ : st (m + 1) ω =
            if (st m ω).2 then
              if h : ω ∈ crossEv (next (st m ω).1) then
                ((st m ω).1 ∪ prefixSet (next (st m ω).1)
                  (Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ h))), true)
              else ((st m ω).1, false)
            else ((st m ω).1, false) := rfl
        rw [hst_succ] at htrue
        have hm_true : (st m ω).2 = true := by
          by_contra hnt; simp [hnt] at htrue
        simp only [hm_true, ↓reduceIte] at htrue
        have hcr : ω ∈ crossEv (next (st m ω).1) := by
          by_contra hncr; simp [hncr] at htrue
        let N := Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion (next (st m ω).1)).symm ▸ hcr))
        have hN_spec : ω ∈ crossTrunc (next (st m ω).1) N :=
          Nat.find_spec (Set.mem_iUnion.mp ((hcross_eq_iUnion (next (st m ω).1)).symm ▸ hcr))
        have hN_min : ∀ j < N, ω ∉ crossTrunc (next (st m ω).1) j := fun j hj ↦
          Nat.find_min (Set.mem_iUnion.mp ((hcross_eq_iUnion (next (st m ω).1)).symm ▸ hcr)) hj
        have hRfin_succ : Rfin (m + 1) ω = Rfin m ω ∪ prefixSet (next (Rfin m ω)) N := by
          simp only [Rfin]; rw [hst_succ]; simp [hm_true, hcr, N]
        rw [hR_phase, hRfin_succ]
        have hRN1 := (hinner N).2.2.2.2.2.2.2 ω hm_true hN_min
        rw [ite_self] at hRN1
        have h_all_le : ∀ n : ℕ, R m n ω ⊆ (Rfin m ω
            ∪ prefixSet (next (Rfin m ω)) N : Finset E) := by
          intro n; induction n with
          | zero => rw [hm_eq ω hm_true]; exact Finset.coe_subset.mpr Finset.subset_union_left
          | succ n ih =>
            rw [hR_step]; refine Set.union_subset ih ?_
            by_cases hn : n ≤ N
            · by_cases hn0 : n = 0
              · subst hn0; simp only [D, hm_true, not_lt_zero, IsEmpty.forall_iff, forall_const,
                  and_self, ↓reduceIte, Finset.coe_sdiff]
                exact Set.sdiff_subset.trans (Finset.coe_subset.mpr
                  ((hprefixSet_mono (next (Rfin m ω)) hn).trans Finset.subset_union_right))
              · simp only [D, hm_true, true_and]; split_ifs with hno
                · rw [Finset.coe_sdiff]
                  exact Set.sdiff_subset.trans (Finset.coe_subset.mpr
                    ((hprefixSet_mono (next (Rfin m ω)) hn).trans Finset.subset_union_right))
                · simp
            · have hlt : N < n := by omega
              have hD_empty : D m n ω = ∅ := by
                dsimp only [D]; exact ite_eq_right_iff.mpr fun h ↦ absurd hN_spec (h.2 N hlt)
              simp [hD_empty]
        refine Set.Subset.antisymm (Set.iUnion_subset h_all_le) ?_
        rw [Finset.coe_union, ← hRN1]
        exact Set.subset_iUnion (fun n ↦ R m n ω) (N + 1)
      have hm1_st : ∀ p₀ : Finset E × Bool, MeasurableSet[ℱ (m + 1) 0] (st (m + 1) ⁻¹' {p₀}) := by
        rintro ⟨r, b⟩
        have hpre_sing : st (m + 1) ⁻¹' {(r, b)} =
            if b = true then
              ⋃ (r₀ : Finset E) (N : ℕ) (_ : r₀ ∪ prefixSet (next r₀) N = r),
                (st m ⁻¹' {(r₀, true)}) ∩
                  (⋂ j ∈ Finset.range N, (crossTrunc (next r₀) j)ᶜ) ∩
                  crossTrunc (next r₀) N
            else
              (⋃ r₀ : Finset E, (if r₀ = r then st m ⁻¹' {(r₀, false)} else ∅)) ∪
              ((st m ⁻¹' {(r, true)}) ∩ (⋂ N : ℕ, (crossTrunc (next r) N)ᶜ)) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          have hst_succ : st (m + 1) ω =
              if (st m ω).2 then
                if h : ω ∈ crossEv (next (st m ω).1) then
                  ((st m ω).1 ∪ prefixSet (next (st m ω).1)
                    (Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ h))), true)
                else ((st m ω).1, false)
              else ((st m ω).1, false) := rfl
          rw [hst_succ]
          by_cases hb : b = true
          · subst hb; simp only [↓reduceIte, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range,
              exists_prop, Prod.ext_iff]
            constructor
            · intro ⟨hr, hb'⟩
              by_cases hprev : (st m ω).2 = true
              · simp only [hprev, ↓reduceIte] at hr hb'
                split_ifs at hr hb' with hcr
                let N := Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion (next (st m ω).1)).symm
                    ▸ hcr))
                exact ⟨(st m ω).1, N, hr, ⟨⟨rfl, hprev⟩, fun j hj ↦
                  Nat.find_min (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ hcr)) hj⟩,
                  Nat.find_spec (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ hcr))⟩
              · simp [hprev] at hb'
            · rintro ⟨r₀, N, hr_eq, ⟨hst_eq, hno⟩, hN_mem⟩
              have hst1 : (st m ω).1 = r₀ := hst_eq.1
              have hst2 : (st m ω).2 = true := hst_eq.2
              have hcr : ω ∈ crossEv (next (st m ω).1) := by
                rw [hst1]; exact htrunc_sub_cross (next r₀) N hN_mem
              simp only [hst2, ↓reduceIte, hcr, ↓reduceDIte]
              have hfind : Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ hcr)) = N :=
                (Nat.find_eq_iff _).mpr ⟨by simpa [hst1] using hN_mem,
                  fun j hj hmem ↦ hno j hj (by simpa [hst1] using hmem)⟩
              rw [hfind, hst1, hr_eq]; exact ⟨rfl, trivial⟩
          · have hbf : b = false := Bool.eq_false_iff.mpr hb
            subst hbf; simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union, Set.mem_iUnion,
              Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
              Set.mem_compl_iff]
            constructor
            · intro h
              by_cases hprev : (st m ω).2 = true
              · simp only [hprev, ↓reduceIte] at h
                split_ifs at h with hcr
                · simp at h
                · have h1 : (st m ω).1 = r := (Prod.mk.inj h).1
                  right; refine ⟨Prod.ext h1 hprev, fun N hN ↦ ?_⟩
                  apply hcr; rw [h1]; exact htrunc_sub_cross (next r) N hN
              · left; refine ⟨(st m ω).1, ?_⟩
                rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht hprev] at h
                simp [(Prod.mk.inj h).1, Prod.ext_iff, Bool.eq_false_iff.mpr hprev]
            · rintro (⟨r₀, hr₀⟩ | ⟨htrue, hno⟩)
              · split_ifs at hr₀ with hrr
                · subst hrr; have hst1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hr₀).1
                  have hst2 : (st m ω).2 = false := (Prod.ext_iff.mp hr₀).2
                  simp [hst1, hst2]
                · simp at hr₀
              · have hst1 : (st m ω).1 = r := (Prod.ext_iff.mp htrue).1
                have hst2 : (st m ω).2 = true := (Prod.ext_iff.mp htrue).2
                have hncr : ω ∉ crossEv (next (st m ω).1) := fun hcr ↦ by
                  rw [hst1, hcross_eq_iUnion] at hcr
                  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hcr; exact hno N hN
                simp only [hst1, hst2, ↓reduceIte]
                exact dite_eq_right_iff.mpr fun hcr ↦ absurd hcr (hst1 ▸ hncr)
        rw [hpre_sing, hℱ_phase]; split_ifs
        · refine MeasurableSet.iUnion fun r₀ ↦ MeasurableSet.iUnion fun N ↦
            MeasurableSet.iUnion fun _ ↦ ?_
          exact le_iSup (ℱ m) (N + 1) _ ((hinner N).2.2.2.2.2.1 r₀)
        · refine (MeasurableSet.iUnion fun r₀ ↦ ?_).union ?_
          · split_ifs
            · exact le_iSup (ℱ m) 0 _ (hm_st (r₀, false))
            · exact @MeasurableSet.empty _ (⨆ n, ℱ m n)
          · rw [show (st m ⁻¹' {(r, true)}) ∩ (⋂ N : ℕ, (crossTrunc (next r) N)ᶜ) =
                ⋂ N : ℕ, ((st m ⁻¹' {(r, true)}) ∩ ⋂ j ∈ Finset.range (N + 1),
                  (crossTrunc (next r) j)ᶜ) by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
                Finset.mem_range]
              exact ⟨fun ⟨h1, h2⟩ N ↦ ⟨h1, fun j _ ↦ h2 j⟩, fun h ↦ ⟨(h 0).1, fun N ↦
                  (h N).2 N (Nat.lt_succ_self N)⟩⟩]
            exact MeasurableSet.iInter fun N ↦ le_iSup (ℱ m) (N + 1) _ ((hinner N).2.2.2.2.2.2.1 r)
      have hm1_disj : ∀ F : Finset E,
          MeasurableSet[ℱ (m + 1) 0] {ω | Disjoint (F : Set E) (R (m + 1) 0 ω)} := fun F ↦ by
        rw [show {ω : Ω | Disjoint (F : Set E) (R (m + 1) 0 ω)} =
            ⋂ n : ℕ, {ω | Disjoint (F : Set E) (R m n ω)} by
          ext ω; simp [hR_phase, Set.disjoint_iUnion_right]]
        rw [hℱ_phase]
        exact MeasurableSet.iInter fun n ↦ le_iSup (ℱ m) n _ ((hm_inner n).2.2.2.2 F)
      have hinner_next := h_phase_step (m + 1) hm1_eq hm1_st hm1_le hm1_disj
      exact ⟨hm1_eq, hm1_st, hm1_le, hm1_disj, fun n ↦
        ⟨(hinner_next n).1, (hinner_next n).2.1, (hinner_next n).2.2.1,
         (hinner_next n).2.2.2.1, (hinner_next n).2.2.2.2.1⟩⟩
  have hUnused_all := unusedCoordProductLaw_phase_limit (P := P) (Z := Z) (μ := ν)
    hZ (fun m n ↦ (h_phase_all m).2.2.2.2 n |>.1) hℱ_mono hℱ_phase
    (fun m n F ↦ (h_phase_all m).2.2.2.2 n |>.2.2.2.2 F)
    hR_step hR_phase (fun m n d ↦ (h_phase_all m).2.2.2.2 n |>.2.1 d)
    (fun m n ω ↦ (h_phase_all m).2.2.2.2 n |>.2.2.2.1 ω)
    (fun m n d A' hA' ↦ (h_phase_all m).2.2.2.2 n |>.2.2.1 d A' hA')
    (by
      have hℱ0 : ℱ 0 0 = ⊥ := by simp [ℱ, stackExploreFiltration]
      have hR0 : R 0 0 = fun _ ↦ ∅ := by ext ω; simp [R, stackExploreR]
      rw [hℱ0, hR0]
      exact unusedCoordProductLaw_initial hZ hZ_indep hZ_law (indep_bot_left _))
  -- Now prove P (Fail m) ≤ (1 - δ) ^ m by induction on m!
  have hFail_meas : ∀ m : ℕ, MeasurableSet (Fail m) := fun m ↦ by
    rw [show Fail m = ⋃ r₀ : Finset E, st m ⁻¹' {(r₀, true)} by
      ext ω; simp [Fail, Prod.ext_iff]]
    exact MeasurableSet.iUnion fun r₀ ↦ (h_phase_all m).2.2.1 _ ((h_phase_all m).2.1 (r₀, true))
  have hFail_bound : ∀ m : ℕ, P.real (Fail m) ≤ (1 - δ) ^ m := by
    intro m; induction m with
    | zero =>
      rw [show Fail 0
          = Set.univ by ext ω; simp [Fail, st, stackExploreState], probReal_univ, pow_zero]
    | succ m ih =>
      have h_eq_part : Fail (m + 1)
          = ⋃ r₀ : Finset E, (st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀) := by
        ext ω; simp only [Fail, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        have hst_succ : st (m + 1) ω =
            if (st m ω).2 then
              if h : ω ∈ crossEv (next (st m ω).1) then
                ((st m ω).1 ∪ prefixSet (next (st m ω).1)
                  (Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ h))), true)
              else ((st m ω).1, false)
            else ((st m ω).1, false) := rfl
        rw [hst_succ]
        constructor
        · intro h
          have hm_t : (st m ω).2 = true := by by_contra hnt; simp [hnt] at h
          simp only [hm_t, ↓reduceIte] at h
          have hcr : ω ∈ crossEv (next (st m ω).1) := by by_contra hncr; simp [hncr] at h
          exact ⟨(st m ω).1, Prod.ext rfl hm_t, hcr⟩
        · rintro ⟨r₀, hst, hcr⟩
          have h1 : (st m ω).1 = r₀ := (Prod.ext_iff.mp hst).1
          have h2 : (st m ω).2 = true := (Prod.ext_iff.mp hst).2
          simp [h1, h2, hcr]
      have hpair_disj : Pairwise (fun r₁ r₂ : Finset E ↦
          Disjoint ((st m ⁻¹' {(r₁, true)}) ∩ crossEv (next r₁))
            ((st m ⁻¹' {(r₂, true)}) ∩ crossEv (next r₂))) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
        exact hne ((Prod.ext_iff.mp (h1.symm.trans h2)).1)
      have hpiece_eq : ∀ r₀ : Finset E,
          P.real ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀)) =
            P.real (st m ⁻¹' {(r₀, true)}) * P.real (crossEv (next r₀)) := fun r₀ ↦ by
        let A : Set Ω := st m ⁻¹' {(r₀, true)}
        have hA_meas : MeasurableSet[ℱ m 0] A := (h_phase_all m).2.1 (r₀, true)
        have hmA : MeasurableSet A := (h_phase_all m).2.2.1 _ hA_meas
        have htrunc_eq : ∀ N : ℕ, P (A ∩ crossTrunc (next r₀) N) =
            P A * P (crossTrunc (next r₀) N) := fun N ↦ by
          let F : Finset E := prefixSet (next r₀) N
          have hA_disj : A ⊆ {ω | Disjoint (F : Set E) (R m 0 ω)} := fun ω hω ↦ by
            have htf : (st m ω).2 = true := (Prod.ext_iff.mp hω).2
            have hrf : Rfin m ω = r₀ := (Prod.ext_iff.mp hω).1
            change Disjoint (F : Set E) (R m 0 ω)
            rw [(h_phase_all m).1 ω htf, hrf, Set.disjoint_left]
            intro e heF her₀
            exact (mem_conePrefixFinset.mp heF).2 ((nextSpec r₀).2.2 e her₀)
          have h_inter_eq : A ∩ {ω | Disjoint (F : Set E) (R m 0 ω)} = A :=
            Set.inter_eq_left.mpr hA_disj
          let S_ev : Set (F → Bool) := coneCrossTruncEvent G o ψ L l₀ Λ (next r₀ : ℤ) enc N
          have hmS : MeasurableSet S_ev := measurableSet_coneCrossTruncEvent _ _ _ _ _ _ _ _ _
          have hpre_eq : {ω : Ω | (fun e : F ↦ Z e ω) ∈ S_ev} = crossTrunc (next r₀) N := rfl
          have h1 := (hUnused_all.1 m 0).measure_inter_restrict_eq hZ hA_meas F hmS
          rw [h_inter_eq, hpre_eq] at h1
          have h2 : (Measure.pi fun e : F ↦ ν e) S_ev = P (crossTrunc (next r₀) N) := by
            have hA_univ :=
                (hUnused_all.1 0 0).measure_inter_restrict_eq hZ MeasurableSet.univ F hmS
            have hdisj_u : {ω : Ω | Disjoint (F : Set E) (R 0 0 ω)} = Set.univ := by
              ext; simp [R, stackExploreR]
            rw [hdisj_u, Set.univ_inter, Set.univ_inter, measure_univ, one_mul, hpre_eq] at hA_univ
            exact hA_univ.symm
          rw [h1, h2]
        have hmono_tr : Monotone (crossTrunc (next r₀)) := fun N₁ N₂ hN ω hω ↦ by
          dsimp only [crossTrunc] at hω ⊢
          rw [coneCrossTruncEvent_preimage_eq] at hω ⊢
          rcases hω with ⟨u, w, p, hu, hw, hp⟩
          exact ⟨u, w, p, hu, hw, fun a ha ↦
            let ⟨haG, hle, hnot⟩ := hp a ha; ⟨haG, hle.trans hN, hnot⟩⟩
        have htendL : Tendsto (fun N : ℕ ↦ P (A ∩ crossTrunc (next r₀) N)) atTop
            (nhds (P (A ∩ crossEv (next r₀)))) := by
          rw [hcross_eq_iUnion, Set.inter_iUnion]
          exact tendsto_measure_iUnion_atTop fun N₁ N₂ hN ↦
            Set.inter_subset_inter_right A (hmono_tr hN)
        have htendR : Tendsto (fun N : ℕ ↦ P A * P (crossTrunc (next r₀) N)) atTop
            (nhds (P A * P (crossEv (next r₀)))) := by
          rw [hcross_eq_iUnion]
          exact ENNReal.Tendsto.const_mul
            (tendsto_measure_iUnion_atTop hmono_tr) (Or.inr (measure_ne_top P A))
        simp_rw [htrunc_eq] at htendL
        have hP_eq : P (A ∩ crossEv (next r₀)) = P A * P (crossEv (next r₀)) :=
          tendsto_nhds_unique htendL htendR
        rw [measureReal_def, measureReal_def, measureReal_def, hP_eq, ENNReal.toReal_mul]
      have hpiece_le : ∀ r₀ : Finset E,
          P.real ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀)) ≤
            (1 - δ) * P.real (st m ⁻¹' {(r₀, true)}) := fun r₀ ↦ by
        rw [hpiece_eq r₀, mul_comm]
        have hdis := hdisconn (next r₀) (nextSpec r₀).1
        have hc := probReal_compl_eq_one_sub (μ := P) (hm_cross (next r₀))
        have hcompl_eq : (crossEv (next r₀))ᶜ =
            {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ (next r₀ : ℤ),
              ∃ w ∈ stackDownCone G o ψ L l₀ Λ (next r₀ : ℤ),
              ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
          ext ω; simp only [Set.mem_compl_iff, crossEv, Set.mem_ofPred_eq]
          exact not_congr
            ⟨fun ⟨u, hu, w, hw, hr⟩ ↦ ⟨w, hw, u, hu, hr.symm⟩,
             fun ⟨u, hu, w, hw, hr⟩ ↦ ⟨w, hw, u, hu, hr.symm⟩⟩
        have hcross_le : P.real (crossEv (next r₀)) ≤ 1 - δ := by
          rw [← hcompl_eq] at hdis; linarith
        exact mul_le_mul_of_nonneg_right hcross_le measureReal_nonneg
      have hFail_eq_m : Fail m = ⋃ r₀ : Finset E, st m ⁻¹' {(r₀, true)} := by
        ext ω; simp [Fail, Prod.ext_iff]
      have hpair_m : Pairwise (fun r₁ r₂ : Finset E ↦
          Disjoint (st m ⁻¹' {(r₁, true)}) (st m ⁻¹' {(r₂, true)})) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne ((Prod.ext_iff.mp (h1.symm.trans h2)).1)
      have hP_succ : P (Fail (m + 1)) =
          ∑' r₀ : Finset E, P ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀)) := by
        rw [h_eq_part]
        exact measure_iUnion hpair_disj fun r₀ ↦
          ((h_phase_all m).2.2.1 _ ((h_phase_all m).2.1 (r₀, true))).inter (hm_cross (next r₀))
      have hP_m : P (Fail m) = ∑' r₀ : Finset E, P (st m ⁻¹' {(r₀, true)}) := by
        rw [hFail_eq_m]
        exact measure_iUnion hpair_m fun r₀ ↦
          (h_phase_all m).2.2.1 _ ((h_phase_all m).2.1 (r₀, true))
      have hsum_m : Summable (fun r₀ : Finset E ↦ P.real (st m ⁻¹' {(r₀, true)})) :=
        (tsum_measure_ne_top_iff_summable_measureReal _).mp
          (hP_m ▸ measure_ne_top P (Fail m))
      have hsum_succ : Summable
          (fun r₀ : Finset E ↦ P.real ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀))) :=
        (tsum_measure_ne_top_iff_summable_measureReal _).mp
          (hP_succ ▸ measure_ne_top P (Fail (m + 1)))
      have hReal_succ : P.real (Fail (m + 1)) =
          ∑' r₀ : Finset E, P.real ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀)) := by
        rw [measureReal_def, hP_succ, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]; rfl
      have hReal_m : P.real (Fail m) = ∑' r₀ : Finset E, P.real (st m ⁻¹' {(r₀, true)}) := by
        rw [measureReal_def, hP_m, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]; rfl
      calc P.real (Fail (m + 1))
          = ∑' r₀ : Finset E, P.real ((st m ⁻¹' {(r₀, true)}) ∩ crossEv (next r₀)) := hReal_succ
        _ ≤ ∑' r₀ : Finset E, (1 - δ) * P.real (st m ⁻¹' {(r₀, true)}) :=
            Summable.tsum_le_tsum hpiece_le hsum_succ (hsum_m.mul_left _)
        _ = (1 - δ) * P.real (Fail m) := by rw [tsum_mul_left, ← hReal_m]
        _ ≤ (1 - δ) * (1 - δ) ^ m := mul_le_mul_of_nonneg_left ih (by
            have h1 : δ ≤ 1 := by
              have h0 := hinf 0; obtain ⟨k, _, hk⟩ := h0
              exact (hdisconn k hk).trans measureReal_le_one
            linarith)
        _ = (1 - δ) ^ (m + 1) := (pow_succ' (1 - δ) m).symm
  -- Now deduce P (⋂ m, Fail m) = 0 and conclude!
  have h_all_le : P.real (⋂ m : ℕ, Fail m) = 0 := by
    have h1_lt : 1 - δ < 1 := by linarith
    have h0_le : 0 ≤ 1 - δ := by
      have h0 := hinf 0; obtain ⟨k, _, hk⟩ := h0
      linarith [(hdisconn k hk).trans measureReal_le_one]
    have htend0 : Tendsto (fun m : ℕ ↦ (1 - δ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h0_le h1_lt
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (Eventually.of_forall fun m ↦ (measureReal_mono (Set.iInter_subset Fail m)).trans
        (hFail_bound m))) measureReal_nonneg
  have hP_iInter : P (⋂ m : ℕ, Fail m) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp h_all_le
  have hae_not_Fail : ∀ᵐ ω ∂P, ∃ m : ℕ, ω ∉ Fail m := by
    rw [ae_iff]
    have heq : {ω : Ω | ¬ ∃ m : ℕ, ω ∉ Fail m} = ⋂ m : ℕ, Fail m := by ext; simp
    rwa [heq]
  filter_upwards [hae_not_Fail] with ω ⟨m, hm⟩
  induction m with
  | zero => exact False.elim (hm rfl)
  | succ m ih =>
    by_cases hm_fail : ω ∈ Fail m
    · refine ⟨next (Rfin m ω), (nextSpec (Rfin m ω)).2.1, (nextSpec (Rfin m ω)).1, ?_⟩
      intro ⟨u, hu, w, hw, hr⟩
      apply hm
      have hcr : ω ∈ crossEv (next (Rfin m ω)) := ⟨w, hw, u, hu, hr.symm⟩
      change (st (m + 1) ω).2 = true
      have hst_succ : st (m + 1) ω =
          if (st m ω).2 then
            if h : ω ∈ crossEv (next (st m ω).1) then
              ((st m ω).1 ∪ prefixSet (next (st m ω).1)
                (Nat.find (Set.mem_iUnion.mp ((hcross_eq_iUnion _).symm ▸ h))), true)
            else ((st m ω).1, false)
          else ((st m ω).1, false) := rfl
      rw [hst_succ]; change (st m ω).2 = true at hm_fail
      simp only [hm_fail, ↓reduceIte]
      split_ifs with hcr'
      · rfl
      · exact absurd hcr hcr'
    · exact ih hm_fail
/-- Almost sure existence of a disconnecting upwards cone exploration `T^- < ∞` via vertical
reflection symmetry. -/
theorem ae_exists_stackUpCone_disconn_of_infinite {V : Type*} (G : SimpleGraph V) (o : V)
    [G.LocallyFinite] (hconn : G.Connected) {ψ : ℝ → ℝ} (hψ_tend : Tendsto ψ atTop atTop)
    {L l₀ : ℕ} (hl₀ : 1 ≤ l₀) (Λ : ℤ → ℕ+) (R_amb : Set (V × ℤ)) {good : ℕ → Prop}
    (hinf : ∀ M : ℕ, ∃ k ≥ M, good k)
    {p q : unitInterval} {δ : ℝ} (hδ_pos : 0 < δ)
    (hdisconn : ∀ k : ℕ, good k →
      δ ≤ (inhomBondMeasure (G □ hasse ℤ) R_amb p q).real
        {ω | ¬ ∃ u ∈ stackDownCone G o ψ L l₀ Λ (-(k : ℤ)),
          ∃ w ∈ stackUpCone G o ψ L l₀ Λ (-(k : ℤ)),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}) :
    ∀ᵐ ω ∂(inhomBondMeasure (G □ hasse ℤ) R_amb p q),
      ∃ k : ℕ, l₀ ≤ k ∧ good k ∧
        ¬ ∃ u ∈ stackDownCone G o ψ L l₀ Λ (-(k : ℤ)),
          ∃ w ∈ stackUpCone G o ψ L l₀ Λ (-(k : ℤ)),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  let φ := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (verticalReflectIso G).mapEdgeSet
  let R' := verticalReflectIso G '' R_amb
  have hmap := inhomBondMeasure_map_iso (verticalReflectIso G) R_amb p q
  let isoOpen : ∀ ω : (G □ hasse ℤ).edgeSet → Bool,
      (G □ hasse ℤ).bondOpenGraph ω ≃g (G □ hasse ℤ).bondOpenGraph (φ ω) := fun ω ↦
    { toEquiv := (verticalReflectIso G).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [RelIso.coe_fn_toEquiv, bondOpenGraph_adj, (verticalReflectIso G).map_rel_iff]
        refine exists_congr fun hab ↦ ?_
        have he : (verticalReflectIso G).mapEdgeSet ⟨s(a, b), (G □ hasse ℤ).mem_edgeSet.mpr hab⟩ =
            ⟨s(verticalReflectIso G a, verticalReflectIso G b),
              (G □ hasse ℤ).mem_edgeSet.mpr ((verticalReflectIso G).map_rel_iff.mpr hab)⟩ := by
          ext1; simp
        dsimp only [φ]
        rw [← he, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] }
  have hdisconn' : ∀ k : ℕ, good k →
      δ ≤ (inhomBondMeasure (G □ hasse ℤ) R' p q).real
        {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ),
          ∃ w ∈ stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := fun k hk ↦ by
    refine (hdisconn k hk).trans_eq ?_
    rw [← hmap, map_measureReal_apply φ.measurable]
    · congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not]
      constructor
      · rintro ⟨u, hu, w, hw, hr⟩
        refine ⟨verticalReflectIso G u, ?_, verticalReflectIso G w, ?_,
          (isoOpen ω).reachable_iff.mpr hr⟩
        · have : verticalReflectIso G u ∈
              verticalReflectIso G '' stackDownCone G o ψ L l₀ Λ (-(k : ℤ)) := ⟨u, hu, rfl⟩
          simpa using this
        · have : verticalReflectIso G w ∈
              verticalReflectIso G '' stackUpCone G o ψ L l₀ Λ (-(k : ℤ)) := ⟨w, hw, rfl⟩
          simpa using this
      · rintro ⟨u', hu', w', hw', hr'⟩
        have hu'' : u' ∈ verticalReflectIso G '' stackDownCone G o ψ L l₀ Λ (-(k : ℤ)) := by
          simpa using hu'
        have hw'' : w' ∈ verticalReflectIso G '' stackUpCone G o ψ L l₀ Λ (-(k : ℤ)) := by
          simpa using hw'
        obtain ⟨u, hu, rfl⟩ := hu''; obtain ⟨w, hw, rfl⟩ := hw''
        exact ⟨u, hu, w, hw, (isoOpen ω).reachable_iff.mp hr'⟩
    · rw [show {ω : (G □ hasse ℤ).edgeSet → Bool |
          ¬ ∃ u ∈ stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ),
          ∃ w ∈ stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ),
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} =
          (⋃ (u : V × ℤ) (_ : u ∈ stackUpCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ))
            (w : V × ℤ) (_ : w ∈ stackDownCone G o ψ L l₀ (stackEnvReflect Λ) (k : ℤ)),
            (G □ hasse ℤ).bondConnEvent u w)ᶜ by ext; simp [bondConnEvent_def]]
      exact (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
          (G □ hasse ℤ).measurableSet_bondConnEvent _ _).compl
  have hae' := ae_exists_stackDownCone_disconn_of_infinite G o hconn hψ_tend hl₀
    (stackEnvReflect Λ) R' hinf hδ_pos hdisconn'
  rw [← hmap] at hae'
  filter_upwards [ae_of_ae_map φ.measurable.aemeasurable hae'] with ω ⟨k, hk, hgood, hdis⟩
  refine ⟨k, hk, hgood, fun ⟨u, hu, w, hw, hr⟩ ↦ hdis ?_⟩
  refine ⟨verticalReflectIso G u, ?_, verticalReflectIso G w, ?_, (isoOpen ω).reachable_iff.mpr hr⟩
  · have : verticalReflectIso G u ∈
        verticalReflectIso G '' stackDownCone G o ψ L l₀ Λ (-(k : ℤ)) := ⟨u, hu, rfl⟩
    simpa using this
  · have : verticalReflectIso G w ∈
        verticalReflectIso G '' stackUpCone G o ψ L l₀ Λ (-(k : ℤ)) := ⟨w, hw, rfl⟩
    simpa using this
/-- Counterexample to the uncomplemented exploration failure bound in `\label{eq:T+}`
(`main.tex` lines 789–796): on `G = hasse ℤ`, `o = 0`, `μ = Geom(1/2)`, `p = 1/4 < p_c(ℤ²)`,
`q = 4/5`, `φ(x) = ψ(x) = max x 0`, `L = 1`, `l₀ = 1`, `Λ ≡ 1 ∈ A_k`, all standing,
Proposition 2, and Lemma 3 hypotheses hold, yet at `k = 1` the exploration failure probability
satisfies `ℙ_{p,q}^Λ(W_1^+ ↔ W_1^-) ≥ q^2 = 16/25 > 1/2 ≥ ((1/2)(1 - q)^{c(ℤ, 1)})^1`. -/
theorem not_inhomBondMeasure_fail_le_paper :
    ¬ ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (_ : G.Connected)
      (_ : G.IsQuasiTransitive) (o : V) (μ : Measure ℕ+) [IsProbabilityMeasure μ]
      {p q : unitInterval} (_ : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (_ : (q : ℝ) < 1)
      {c : ℝ} (_ : 0 < c)
      (_ : ∀ x y : V × ℤ,
        (G □ hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((G □ hasse ℤ).dist x y : ℝ)))
      {φ ψ : ℝ → ℝ} (_ : Monotone φ) (_ : ∀ r, 0 ≤ φ r) (_ : Tendsto φ atTop atTop)
      (_ : Integrable (fun k : ℕ+ ↦ φ (k : ℝ)) μ) (_ : Monotone ψ)
      (_ : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y → ((m : ℝ) ≤ ψ y ↔ φ (m : ℝ) ≤ y))
      {L l₀ : ℕ} (_ : L = stackMinCutoff μ φ) (_ : 1 ≤ l₀)
      (_ : 0 < μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀})
      (_ : Summable (fun m : ℕ ↦
        ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
          Real.exp (-c * ((m + 1 : ℕ) : ℝ))))
      (Λ : ℤ → ℕ+) (k : ℕ), Λ ∈ stackGoodEvent ψ L l₀ (k : ℤ) → 1 ≤ k →
      (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
          {ω | ∃ u ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
            ∃ w ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ),
            ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤
        ((1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀) ^ 1 := by
  intro hall
  let pt : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  let μ : Measure ℕ+ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]; simp_rw [pow_succ']
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
  have hdeg : ∀ x : ℤ × ℤ, (hasse ℤ □ hasse ℤ).degree x ≤ 4 := fun x ↦ by
    let S : Finset (ℤ × ℤ) := {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}
    have hsub : (hasse ℤ □ hasse ℤ).neighborFinset x ⊆ S := by
      intro y hy
      rw [mem_neighborFinset, boxProd_adj, adj_hasse_int_iff, adj_hasse_int_iff] at hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases hy with ⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩ <;> omega
    have hScard : S.card ≤ 4 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [← (hasse ℤ □ hasse ℤ).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hScard
  have hpc_ge : (1 : ℝ) / 3 ≤ (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) := by
    have h := SimpleGraph.one_div_sub_one_le_bondCritProb_of_locallyFinite
      (hasse ℤ □ hasse ℤ) hdeg (by norm_num : 2 ≤ 4) (0, 0)
    norm_num at h; exact h
  have hp_lt : (p : ℝ) < (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) :=
    lt_of_lt_of_le (by norm_num [p]) hpc_ge
  have hconn_prod : (hasse ℤ □ hasse ℤ).Connected :=
    connected_hasse_int.boxProd connected_hasse_int
  have hqt_prod : (hasse ℤ □ hasse ℤ).IsQuasiTransitive :=
    isQuasiTransitive_hasse_int.boxProd isQuasiTransitive_hasse_int
  obtain ⟨c, hc, hdecay⟩ := exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive
    (hasse ℤ □ hasse ℤ) hconn_prod hqt_prod (0, 0) hp_lt
  let φ : ℝ → ℝ := fun r ↦ max r 0
  let ψ : ℝ → ℝ := fun y ↦ max y 0
  have hφ_mono : Monotone φ := fun _ _ h ↦ max_le_max_right 0 h
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r ↦ le_max_right r 0
  have hφ_tend : Tendsto φ atTop atTop := tendsto_atTop_mono (fun r ↦ le_max_left r 0) tendsto_id
  have hφ_int : Integrable (fun k : ℕ+ ↦ φ (k : ℝ)) μ := by
    refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ k : ℕ+, ‖φ (k : ℝ)‖ₑ
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) =
        ((n + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul, mul_comm]
      have hφ_eq : φ ((pt n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := max_eq_left (Nat.cast_nonneg _)
      rw [hφ_eq, Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hreal_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
        (hs.mul_right (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ']; ring
      have h2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
        summable_geometric_two.comp_injective Nat.succ_injective
      exact (h1.add h2).congr fun n ↦ by push_cast; ring
    have hne := hreal_sum.tsum_ofReal_ne_top
    rw [lt_top_iff_ne_top]; convert hne using 1; refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity)]
    norm_cast; simp
  have hψ_mono : Monotone ψ := fun _ _ h ↦ max_le_max_right 0 h
  have hφψ : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y → ((m : ℝ) ≤ ψ y ↔ φ (m : ℝ) ≤ y) := fun m y hy ↦ by
    dsimp only [φ, ψ]; rw [max_eq_left hy, max_eq_left (Nat.cast_nonneg _)]
  have hpt0_pos : 0 < μ {pt 0} := by
    rw [Measure.sum_apply _ (MeasurableSet.singleton (pt 0))]
    have h0 : ((2 : ℝ≥0∞)⁻¹ ^ 1) • Measure.dirac (pt 0) {pt 0} ≤
        ∑' n : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) {pt 0} :=
      le_tsum (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) {pt 0}) 0
    have hpos0 : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹ ^ 1) • Measure.dirac (pt 0) {pt 0} := by
      simp [smul_eq_mul]
    exact hpos0.trans_le h0
  have h1_pos : 0 < μ.real {1} := by
    have hpt0_1 : pt 0 = 1 := rfl
    rw [← hpt0_1, measureReal_def]
    exact ENNReal.toReal_pos hpt0_pos.ne' (measure_ne_top μ _)
  have hL_eq : stackMinCutoff μ φ = 1 := by
    rw [stackMinCutoff_def]
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨1, ?_⟩ fun l hl ↦ ?_)
    · refine h1_pos.trans_le (measureReal_mono fun k hk ↦ ?_)
      rw [Set.mem_singleton_iff.mp hk]; simp [φ]
    · refine h1_pos.trans_le (measureReal_mono fun k hk ↦ ?_)
      rw [Set.mem_singleton_iff.mp hk]; simp [φ]
    · by_contra! hl0
      have hl_zero : l = 0 := Nat.lt_one_iff.mp hl0
      subst hl_zero
      have hemp : {k : ℕ+ | φ (k : ℝ) ≤ ((0 : ℕ) : ℝ)} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
        exact lt_of_lt_of_le (by norm_num) (hk1.trans (le_max_left _ _))
      change 0 < μ.real {k : ℕ+ | φ (k : ℝ) ≤ ((0 : ℕ) : ℝ)} at hl
      rw [hemp, measureReal_empty] at hl; exact lt_irrefl 0 hl
  have hl₀_pos : 0 < μ.real {m : ℕ+ | 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * 1} :=
    h1_pos.trans_le (measureReal_mono fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk]; simp)
  let L : ℕ := stackMinCutoff μ φ
  have hball_le : ∀ n : ℕ, ((hasse ℤ).metricBall 0 n).ncard ≤ 2 * n + 1 := fun n ↦ by
    have hsub : (hasse ℤ).metricBall 0 n ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) := by
      intro z hz; rw [mem_metricBall_iff, ← (connected_hasse_int 0 z).coe_dist_eq_edist,
        dist_hasse_int, Nat.cast_le] at hz
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    calc ((hasse ℤ).metricBall 0 n).ncard
        ≤ ((Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Set.ncard_coe_finset _
      _ = 2 * n + 1 := by simp [Int.card_Icc]; omega
  have hsum : Summable (fun m : ℕ ↦
      ((realMetricBall (hasse ℤ) 0 (ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)))).ncard : ℝ) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
    have hnorm : ‖Real.exp (-c)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    have hs1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_right (Real.exp (-c))
    have hs0 := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_right (Real.exp (-c))
    have hdom : Summable (fun m : ℕ ↦
        (2 * (m : ℝ) + 5) * Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
      refine ((hs1.mul_left 2).add (hs0.mul_left 5)).congr fun m ↦ ?_
      have hexp : Real.exp (-c * ((m + 1 : ℕ) : ℝ)) = Real.exp (-c) ^ m * Real.exp (-c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; exact congrArg Real.exp (by push_cast; ring)
      rw [hexp]; simp only [pow_one]; ring
    refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hpsi : ψ (((m + 1 : ℕ) : ℝ) + (L : ℝ)) = ((m + 2 : ℕ) : ℝ) := by
      dsimp only [L, ψ]; rw [hL_eq, max_eq_left (by positivity)]; push_cast; ring
    rw [hpsi, realMetricBall_natCast]
    have hcard : (((hasse ℤ).metricBall 0 (m + 2)).ncard : ℝ) ≤ 2 * (m : ℝ) + 5 := by
      exact_mod_cast (hball_le (m + 2)).trans (by omega)
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  let Λ : ℤ → ℕ+ := fun _ ↦ 1
  have hΛ : Λ ∈ stackGoodEvent ψ L 1 ((1 : ℕ) : ℤ) := by
    refine ⟨le_rfl, by simp [Λ], fun j hj ↦ ⟨?_, ?_⟩⟩ <;>
      · dsimp only [Λ, ψ]; simp only [PNat.val_ofNat, Nat.cast_one]
        rw [max_eq_left (by positivity)]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) L]
  have h_ineq := hall (hasse ℤ) connected_hasse_int isQuasiTransitive_hasse_int 0 μ (q := q)
    hp_lt (by norm_num [q]) hc hdecay hφ_mono hφ_nn hφ_tend hφ_int hψ_mono hφψ rfl le_rfl hl₀_pos
    hsum Λ 1 hΛ le_rfl
  have hZ1 : stackCenter Λ 1 = 2 := by
    rw [stackCenter_pos Λ (by decide : (0 : ℤ) < 1)]; simp [Λ]
  have hadj32 : (hasse ℤ □ hasse ℤ).Adj ((0 : ℤ), (3 : ℤ)) ((0 : ℤ), (2 : ℤ)) :=
    boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inr rfl))
  have hadj21 : (hasse ℤ □ hasse ℤ).Adj ((0 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ)) :=
    boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inr rfl))
  let e₂ : (hasse ℤ □ hasse ℤ).edgeSet :=
    ⟨s((0, 3), (0, 2)), (hasse ℤ □ hasse ℤ).mem_edgeSet.mpr hadj32⟩
  let e₁ : (hasse ℤ □ hasse ℤ).edgeSet :=
    ⟨s((0, 2), (0, 1)), (hasse ℤ □ hasse ℤ).mem_edgeSet.mpr hadj21⟩
  have hne : e₁ ≠ e₂ := fun h ↦ by
    have hval := congrArg Subtype.val h
    simp only [e₁, e₂, Sym2.eq_iff, Prod.mk.injEq] at hval; omega
  have hmem : ∀ z : ℤ, 1 ≤ z → z ≤ 3 → (0, z) ∈ stackRegion (hasse ℤ) 0 Λ := fun z hz1 hz3 ↦ by
    rw [mem_stackRegion]; exact ⟨1, by
      rw [mem_stackBox, hZ1]; simp only [Λ, PNat.val_ofNat, Nat.cast_one]
      exact ⟨(hasse ℤ).self_mem_metricBall 0 _, by omega, by omega⟩⟩
  have he₂_mem : edgeInRegion (stackRegion (hasse ℤ) 0 Λ) e₂ := fun _ hu ↦ by
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> exact hmem _ (by omega) (by omega)
  have he₁_mem : edgeInRegion (stackRegion (hasse ℤ) 0 Λ) e₁ := fun _ hu ↦ by
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> exact hmem _ (by omega) (by omega)
  let S : Set (hasse ℤ □ hasse ℤ).edgeSet := {e₁, e₂}
  have : Finite S := ((Set.finite_singleton e₂).insert e₁).to_subtype
  classical let _ : Fintype S := Fintype.ofFinite S
  have hpre : {ω : (hasse ℤ □ hasse ℤ).edgeSet → Bool | ω e₁ = true ∧ ω e₂ = true} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Set.domRestrict_apply]
    exact ⟨fun h ⟨x, hx⟩ ↦ (Set.mem_insert_iff.mp hx).elim
        (fun hx1 ↦ hx1 ▸ h.1) (fun hx2 ↦ (Set.mem_singleton_iff.mp hx2) ▸ h.2),
      fun h ↦ ⟨h ⟨e₁, Set.mem_insert _ _⟩, h ⟨e₂, Set.mem_insert_of_mem _ rfl⟩⟩⟩
  have hprob_open : (inhomBondMeasure (hasse ℤ □ hasse ℤ) (stackRegion (hasse ℤ) 0 Λ) p q).real
      {ω | ω e₁ = true ∧ ω e₂ = true} = 16 / 25 := by
    rw [hpre, ← map_measureReal_apply (Set.measurable_restrict S) (measurableSet_singleton _),
      inhomBondMeasure_def, map_domRestrict_bernoulliProdMeasure,
      bernoulliProdMeasure_real_singleton]; simp only [↓reduceIte]
    have hterm : ∀ i : S,
        (inhomBondProfile (hasse ℤ □ hasse ℤ) (stackRegion (hasse ℤ) 0 Λ) p q i.1 : ℝ) =
        (q : ℝ) := fun ⟨x, hx⟩ ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | h2
      · rw [inhomBondProfile_of_mem _ he₁_mem]
      · rcases Set.mem_singleton_iff.mp h2 with rfl; rw [inhomBondProfile_of_mem _ he₂_mem]
    have hcard : Fintype.card S = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_pair hne]
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ, hcard]
    norm_num [q]
  have hu3 : ((0 : ℤ), (3 : ℤ)) ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ) :=
    (mem_stackUpCone (hasse ℤ) 0).mpr
      ⟨0, self_mem_realMetricBall (hasse ℤ) 0 (by dsimp [ψ]; positivity),
        by simp only [Nat.cast_one, hZ1]; omega⟩
  have hw1 : ((0 : ℤ), (1 : ℤ)) ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ) :=
    (mem_stackDownCone (hasse ℤ) 0).mpr
      ⟨0, self_mem_realMetricBall (hasse ℤ) 0 (by dsimp [ψ]; positivity),
        by simp only [Nat.cast_one, hZ1]; omega⟩
  have hsub : {ω : (hasse ℤ □ hasse ℤ).edgeSet → Bool | ω e₁ = true ∧ ω e₂ = true} ⊆
      {ω | ∃ u ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ),
        ∃ w ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ),
        ((hasse ℤ □ hasse ℤ).bondOpenGraph ω).Reachable u w} := fun ω hω ↦
    ⟨(0, 3), hu3, (0, 1), hw1,
      ⟨Walk.cons ⟨hadj32, hω.2⟩ (Walk.cons ⟨hadj21, hω.1⟩ .nil)⟩⟩
  have hLHS : (16 : ℝ) / 25 ≤
      (inhomBondMeasure (hasse ℤ □ hasse ℤ) (stackRegion (hasse ℤ) 0 Λ) p q).real
        {ω | ∃ u ∈ stackUpCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ),
          ∃ w ∈ stackDownCone (hasse ℤ) 0 ψ L 1 Λ ((1 : ℕ) : ℤ),
          ((hasse ℤ □ hasse ℤ).bondOpenGraph ω).Reachable u w} :=
    hprob_open ▸ measureReal_mono hsub
  have hRHS : ((1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount (hasse ℤ) 0 1) ^ 1 ≤ 1 / 2 := by
    rw [pow_one]
    have hpow : (1 - (q : ℝ)) ^ stackBoxEdgeCount (hasse ℤ) 0 1 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr q.2.2) (sub_le_self 1 q.2.1)
    exact mul_le_of_le_one_right (by norm_num) hpow
  have hcontra := hLHS.trans (h_ineq.trans hRHS)
  norm_num at hcontra
end StackExploration
end Papers.arxiv_2406_08614
