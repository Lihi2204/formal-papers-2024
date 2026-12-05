module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07705.Defs
public import Papers.arxiv_2405_07705.BasicRelations
public import Papers.arxiv_2405_07705.MissCharacterization
public import Papers.arxiv_2405_07705.GapCoincidence
public import Papers.arxiv_2405_07705.BornologicalCoincidence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Special Bornologies, Closed-Ball Criteria, and Erratum Repair

This module formalizes the remainder of Section 6 (Corollaries 6.11–6.16, Lemma 6.12,
Proposition 6.13, and the `s(X)^+ = ℱ(X)^+` remark) together with the completion of Remark 5.8
and joint non-vacuity witnesses for Yogesh Agarwal and Varun Jindal's *Set Convergences via
bornology* (`arXiv:2405.07705v1`), under standard Lean axioms:

- **Corollary 6.11**: coincidence of upper Attouch–Wets convergence with metric-bornology
  convergence $\mathcal{B}_d(X)^+$, and of upper Hausdorff convergence with $\mathcal{P}_0(X)^+$.
- **Lemma 6.12 & Remark 5.8 completion**: coincidence of $\tau_{\mathcal{S}, d}^+$ and
  $\mathsf{G}_{\mathcal{S}, d}^+$ with the upper Wijsman topology $\tau_{W_d}^+$ whenever
  $\mathcal{S} \subseteq \mathcal{T}\mathcal{B}_d(X)$, including $\mathcal{K}(X)$ and
  $\mathcal{T}\mathcal{B}_d(X)$.
- **Proposition 6.13**: for $\mathcal{S} \subseteq \mathcal{T}\mathcal{B}_d(X)$, every proper
  closed ball belongs to $\mathcal{S}$ if and only if the variable-radius enlargement criterion
  holds.
- **Corollary 6.14**: $\tau_{W_d}^+ = \mathcal{K}(X)^+$ iff every proper closed ball is compact.
- **Corollary 6.15 (statement disproof + sharp repair)**: the literal source statement
  ("either each closed ball is finite or $(X, d)$ is bounded") fails on the bounded interval
  `Set.Icc (0 : ℝ) 1` (`cor6_15_literal_disproof`); the sharp necessary and sufficient condition
  is that every *proper* closed ball is finite (`cor6_15_iff_proper_closedBall_finite`), reducing
  to all closed balls being finite when $(X, d)$ is unbounded (`cor6_15_of_unbounded`).
- **Corollary 6.16**: $\mathcal{T}\mathcal{B}_d(X)^+$ ensures $\tau_{W_d}^+$ iff every proper
  closed ball is totally bounded.
- **Non-vacuity**: concrete witnesses on `ℝ`, `Set.range (Int.cast : ℤ → ℝ)`, and
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `tendsto_upperAttouchWets_iff_isUpperFilterLim`, `tendsto_upperHausdorff_iff_isUpperFilterLim`
- `tendsto_upperDistTopology_iff_upperWijsman_of_le_totallyBounded`,
  `upperDistTopology_eq_upperWijsman_of_le_totallyBounded`,
  `upperDistTopology_relCompact_eq_upperGapTopology`,
  `upperDistTopology_totallyBounded_eq_upperGapTopology`
- `proper_closedBall_isBounded_iff_funEnlargement`
- `tendsto_upperWijsman_iff_isUpperFilterLim_relCompact_iff_proper_closedBall_compact`
- `isUpperBornConv_singletons_iff_cofinite`, `cor6_15_literal_disproof`,
  `cor6_15_iff_proper_closedBall_finite`, `cor6_15_of_unbounded`
- `tendsto_upperWijsman_of_isUpperFilterLim_totallyBounded`,
  `cor6_16_iff_proper_closedBall_totallyBounded`
- `proper_closedBall_isCompact_real`, `not_proper_closedBall_finite_real`,
  `intSubspace_unbounded_nonAlmostConvex_finite_balls`, `euclidean2_coincidence_witnesses`
(all in `namespace Papers.«arxiv-2405.07705»`).

## Source correspondence

- `Set_Convergences_via_bornology_YV.tex` (`arXiv:2405.07705v1`):
  - Remark (`L478–486`, completion): `upperDistTopology_relCompact_eq_upperGapTopology`,
    `upperDistTopology_totallyBounded_eq_upperGapTopology`.
  - Corollary 6.11 (`L712–725`): `tendsto_upperAttouchWets_iff_isUpperFilterLim`,
    `tendsto_upperAttouchWets_iff_isUpperBornConv`,
    `tendsto_upperHausdorff_iff_isUpperFilterLim`, `tendsto_upperHausdorff_iff_isUpperBornConv`.
  - Lemma 6.12 (`\label{upper S topology diff bornology}`, `L733–739`):
    `tendsto_upperDistTopology_iff_upperWijsman_of_le_totallyBounded`,
    `upperDistTopology_eq_upperWijsman_of_le_totallyBounded`.
  - Proposition 6.13 (`\label{closedballresult}`, `L740–751`):
    `proper_closedBall_isBounded_iff_funEnlargement`,
    `proper_closedBall_isBounded_iff_dichotomy`.
  - Corollary 6.14 (`\label{compactsetbornology}`, `L753–765`):
    `tendsto_upperWijsman_iff_isUpperFilterLim_relCompact_iff_proper_closedBall_compact`,
    `tendsto_upperWijsman_iff_isUpperFilterLim_relCompact_of_proper_closedBall_compact`.
  - Remark (`L768`, citing Lechicki–Levi–Spakowski 2004 Cor. 3.3):
    `isUpperBornConv_singletons_iff_cofinite`.
  - Corollary 6.15 (`L770–776`): `cor6_15_literal_disproof`, `cor6_15_iff_proper_closedBall_finite`,
    `cor6_15_eq_iff_proper_closedBall_finite`, `cor6_15_of_unbounded`.
  - Corollary 6.16 (`\label{totallyboundedbornology}`, `L798–809`):
    `tendsto_upperWijsman_of_isUpperFilterLim_totallyBounded`,
    `cor6_16_iff_proper_closedBall_totallyBounded`,
    `cor6_16_eq_iff_proper_closedBall_totallyBounded`.

## Formalization notes

In `Set_Convergences_via_bornology_YV.tex` (`L770–776`, Corollary 6.15), the statement claims
that $\mathcal{F}(X)^+$-convergence ensures $\tau_{W_d}^+$-convergence iff either every closed
ball is finite or $(X, d)$ is bounded. On `Set.Icc (0 : ℝ) 1`, the space is bounded yet
`{1 / (n + 2)}` $\mathcal{F}(X)^+$-converges to `{1}` without $\tau_{W_d}^+$-converging
(`cor6_15_literal_disproof`). The sharp repair (`cor6_15_iff_proper_closedBall_finite`)
replaces `(ii)` with requiring every proper closed ball `Metric.closedBall x r ≠ Set.univ` to be
finite. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07705

open Filter Set TopologicalSpace
open scoped Topology

universe u

/-! ### Part 1: Corollary 6.11 — Upper Attouch–Wets and Upper Hausdorff Specializations -/

section Corollary611

/-- On `NonemptyCloseds X`, convergence in `NonemptyCloseds.upperAttouchWets X` coincides with
upper bornological convergence for the metric bornology `inferInstance` along any filter `L`. -/
theorem tendsto_upperAttouchWets_iff_isUpperFilterLim {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets X) A) ↔
      Bornology.IsUpperFilterLim (inferInstance : Bornology X) L
        (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  have hset : {S : Set X | S.Nonempty ∧ Bornology.IsBounded S} =
      nonemptySets (inferInstance : Bornology X) := by ext S; exact mem_nonemptySets.symm
  rw [NonemptyCloseds.upperAttouchWets_def, hset]
  refine tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy fun S hS f g hf _ hinf ↦ ?_
  have hSne : S.Nonempty := nonempty_of_mem_nonemptySets hS
  rcases isBounded_or_eq_univ_funEnlargement (isBounded_of_mem_nonemptySets hS) f with
    hfbd | hfuniv
  · exact Or.inl (mem_nonemptySets.mpr ⟨nonempty_funEnlargement hSne fun x _ ↦ hf x, hfbd⟩)
  · obtain ⟨r, hr0, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
    have hfg : funEnlargement S f ⊆ funEnlargement S g :=
      funEnlargement_mono_fun fun x hx ↦ by linarith [hrgf x hx]
    exact Or.inr (Set.eq_univ_of_univ_subset (hfuniv ▸ hfg))

/-- Filter-level equivalence between `NonemptyCloseds.upperAttouchWets X` and
`IsUpperBornConv (boundedNonemptySets X)`. -/
theorem tendsto_upperAttouchWets_iff_isUpperBornConv {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets X) A) ↔
      IsUpperBornConv (boundedNonemptySets X) L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  rw [boundedNonemptySets_def]
  exact tendsto_upperAttouchWets_iff_isUpperFilterLim.trans isUpperBornConv_nonemptySets_iff.symm

/-- On `NonemptyCloseds X`, convergence in `NonemptyCloseds.upperHausdorff X` coincides with
upper bornological convergence for the indiscrete bornology `⊤` along any filter `L`. -/
theorem tendsto_upperHausdorff_iff_isUpperFilterLim {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperHausdorff X) A) ↔
      Bornology.IsUpperFilterLim (⊤ : Bornology X) L
        (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  have hset : {S : Set X | S.Nonempty} = nonemptySets (⊤ : Bornology X) := by
    ext S; simp [mem_nonemptySets]
  rw [← NonemptyCloseds.upperHausdorffDist_eq_upperHausdorff,
    NonemptyCloseds.upperHausdorffDist_def, hset]
  refine tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy fun S hS f _ hf _ _ ↦ ?_
  exact Or.inl (mem_nonemptySets.mpr
    ⟨nonempty_funEnlargement (nonempty_of_mem_nonemptySets hS) fun x _ ↦ hf x,
      Bornology.isBounded_top _⟩)

/-- Filter-level equivalence between `NonemptyCloseds.upperHausdorff X` and
`IsUpperBornConv (univNonemptySets X)`. -/
theorem tendsto_upperHausdorff_iff_isUpperBornConv {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperHausdorff X) A) ↔
      IsUpperBornConv (univNonemptySets X) L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  rw [univNonemptySets_def]
  exact tendsto_upperHausdorff_iff_isUpperFilterLim.trans isUpperBornConv_nonemptySets_iff.symm

end Corollary611

/-! ### Part 2: Lemma 6.12 and Completion of Remark 5.8 -/

section TotallyBoundedSubbornologies

/-- Whenever `b ≤ Bornology.totallyBounded X`, filter convergence in
`NonemptyCloseds.upperDistTopology (nonemptySets b)` coincides with convergence in
`NonemptyCloseds.upperWijsman X`. -/
theorem tendsto_upperDistTopology_iff_upperWijsman_of_le_totallyBounded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : b ≤ Bornology.totallyBounded X) {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Tendsto A_ L (@nhds _ (NonemptyCloseds.upperWijsman X) A) := by
  constructor
  · intro h
    refine h.mono_right (nhds_mono ?_)
    rw [NonemptyCloseds.upperWijsman_def, ← finiteNonemptySets_eq, finiteNonemptySets_def]
    exact NonemptyCloseds.upperDistTopology_anti (nonemptySets_mono bot_le)
  · intro h
    rw [NonemptyCloseds.tendsto_upperDistTopology_iff]
    intro S hS ε hε
    have hStb : TotallyBounded S :=
      Bornology.isBounded_totallyBounded_iff.mp (hb (isBounded_of_mem_nonemptySets hS))
    obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hStb (ε / 4) (by positivity)
    have ht_ev : ∀ y : htfin.toFinset, ∀ᶠ i in L,
        Metric.infDist (y : X) (A : Set X) - Metric.infDist (y : X) (A_ i : Set X) < ε / 4 :=
      fun y ↦ NonemptyCloseds.tendsto_upperWijsman_iff.mp h (y : X) (ε / 4) (by positivity)
    refine (Filter.eventually_all.mpr ht_ev).mono fun i hi x hxS ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hxS)
    have hxy_lt : dist x y < ε / 4 := Metric.mem_ball.mp hxy
    have h1 : Metric.infDist x (A : Set X) ≤ Metric.infDist y (A : Set X) + dist x y :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist y (A_ i : Set X) ≤ Metric.infDist x (A_ i : Set X) + dist y x :=
      Metric.infDist_le_infDist_add_dist
    have h3 := hi ⟨y, htfin.mem_toFinset.mpr hy⟩
    rw [dist_comm y x] at h2
    linarith

/-- Whenever `b ≤ Bornology.totallyBounded X`,
`NonemptyCloseds.upperDistTopology (nonemptySets b) = NonemptyCloseds.upperWijsman X`. -/
theorem upperDistTopology_eq_upperWijsman_of_le_totallyBounded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : b ≤ Bornology.totallyBounded X) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) = NonemptyCloseds.upperWijsman X := by
  refine le_antisymm ?_ ?_
  · rw [NonemptyCloseds.upperWijsman_def, ← finiteNonemptySets_eq, finiteNonemptySets_def]
    exact NonemptyCloseds.upperDistTopology_anti (nonemptySets_mono bot_le)
  · rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_iff_mem_nhds _ (NonemptyCloseds.upperWijsman X)]
    intro A hAU
    exact ((tendsto_upperDistTopology_iff_upperWijsman_of_le_totallyBounded hb).mpr
      (@tendsto_id _ (@nhds _ (NonemptyCloseds.upperWijsman X) A)))
      (@IsOpen.mem_nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) _ _ hU hAU)

/-- On `NonemptyCloseds X`, `upperDistTopology (relCompactNonemptySets X)` equals
`NonemptyCloseds.upperWijsman X`. -/
theorem upperDistTopology_relCompact_eq_upperWijsman (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperDistTopology (relCompactNonemptySets X) =
      NonemptyCloseds.upperWijsman X := by
  rw [relCompactNonemptySets_def]
  exact upperDistTopology_eq_upperWijsman_of_le_totallyBounded
    (Bornology.relativelyCompact_le_totallyBounded X)

/-- On `NonemptyCloseds X`, `upperDistTopology (totallyBoundedNonemptySets X)` equals
`NonemptyCloseds.upperWijsman X`. -/
theorem upperDistTopology_totallyBounded_eq_upperWijsman (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperDistTopology (totallyBoundedNonemptySets X) =
      NonemptyCloseds.upperWijsman X := by
  rw [totallyBoundedNonemptySets_def]
  exact upperDistTopology_eq_upperWijsman_of_le_totallyBounded le_rfl

/-- Whenever `b ≤ Bornology.totallyBounded X`, the upper gap topology
`NonemptyCloseds.upperGapTopology (nonemptySets b)` also coincides with
`NonemptyCloseds.upperWijsman X`. -/
theorem upperGapTopology_eq_upperWijsman_of_le_totallyBounded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : b ≤ Bornology.totallyBounded X) :
    NonemptyCloseds.upperGapTopology (nonemptySets b) = NonemptyCloseds.upperWijsman X := by
  refine le_antisymm ?_ ?_
  · rw [← upperGapTopology_finiteNonemptySets_eq_upperWijsman X, finiteNonemptySets_def]
    exact NonemptyCloseds.upperGapTopology_anti (nonemptySets_mono bot_le)
  · rw [← upperDistTopology_eq_upperWijsman_of_le_totallyBounded hb]
    exact upperDistTopology_le_upperGapTopology_closeds b

/-- For any `b ≤ Bornology.totallyBounded X`, `NonemptyCloseds.upperDistTopology (nonemptySets b)`
coincides with `NonemptyCloseds.upperGapTopology (nonemptySets b)`. -/
theorem upperDistTopology_eq_upperGapTopology_of_le_totallyBounded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : b ≤ Bornology.totallyBounded X) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) =
      NonemptyCloseds.upperGapTopology (nonemptySets b) := by
  rw [upperDistTopology_eq_upperWijsman_of_le_totallyBounded hb,
    upperGapTopology_eq_upperWijsman_of_le_totallyBounded hb]

/-- On `NonemptyCloseds X`, `upperDistTopology (relCompactNonemptySets X)` equals
`upperGapTopology (relCompactNonemptySets X)`. -/
theorem upperDistTopology_relCompact_eq_upperGapTopology (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperDistTopology (relCompactNonemptySets X) =
      NonemptyCloseds.upperGapTopology (relCompactNonemptySets X) := by
  rw [relCompactNonemptySets_def]
  exact upperDistTopology_eq_upperGapTopology_of_le_totallyBounded
    (Bornology.relativelyCompact_le_totallyBounded X)

/-- On `NonemptyCloseds X`, `upperDistTopology (totallyBoundedNonemptySets X)` equals
`upperGapTopology (totallyBoundedNonemptySets X)`. -/
theorem upperDistTopology_totallyBounded_eq_upperGapTopology (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperDistTopology (totallyBoundedNonemptySets X) =
      NonemptyCloseds.upperGapTopology (totallyBoundedNonemptySets X) := by
  rw [totallyBoundedNonemptySets_def]
  exact upperDistTopology_eq_upperGapTopology_of_le_totallyBounded le_rfl

end TotallyBoundedSubbornologies

/-! ### Part 3: Proposition 6.13 and Corollary 6.14 -/

section ProperClosedBalls

private lemma exists_finite_subset_ball_cover_of_totallyBounded {X : Type*}
    [PseudoMetricSpace X] {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    ∃ t : Set X, t ⊆ S ∧ t.Finite ∧ S ⊆ ⋃ y ∈ t, Metric.ball y r := by
  obtain ⟨t, htS, htfin, hcov⟩ :=
    (EMetric.totallyBounded_iff'.mp hS) (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  refine ⟨t, htS, htfin, fun x hx ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hxy
  exact Set.mem_iUnion₂.mpr ⟨y, hyt, Metric.mem_ball.mpr hxy⟩

private lemma isBounded_biUnion_finset {X ι : Type*} {b : Bornology X}
    (s : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ s, @Bornology.IsBounded X b (f i)) :
    @Bornology.IsBounded X b (⋃ i ∈ s, f i) := by
  classical
  let _ := b
  induction s using Finset.induction_on with
  | empty => simp [Bornology.isBounded_empty]
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- If `b ≤ Bornology.totallyBounded X` on a metric space `X`, then every proper closed ball is
`b`-bounded if and only if every variable-radius enlargement `funEnlargement S f` stays in
`nonemptySets b` whenever `funEnlargement S g ≠ Set.univ` with
`0 < sInf ((fun x ↦ g x - f x) '' S)`. -/
theorem proper_closedBall_isBounded_iff_funEnlargement {X : Type*} [MetricSpace X]
    {b : Bornology X} (hb : b ≤ Bornology.totallyBounded X) :
    (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        @Bornology.IsBounded X b (Metric.closedBall x r)) ↔
      (∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) → funEnlargement S g ≠ Set.univ →
        funEnlargement S f ∈ nonemptySets b) := by
  classical
  constructor
  · intro hballs S hS f g hf hg hinf hguniv
    have htop := upperDistTopology_eq_upperGapTopology_of_le_totallyBounded hb
    have hinc : Metric.IsStrictlyIncluded (nonemptySets b)
        (funEnlargement S f) (funEnlargement S g) :=
      ((upperDistTopology_eq_upperGapTopology_iff b).mp htop S hS f g hf hg hinf).resolve_right
        hguniv
    obtain ⟨n, S', α, ε, hS', hαε, hsub_f, hsub_g⟩ := Metric.isStrictlyIncluded_iff.mp hinc
    let _ := b
    have hbd_each : ∀ i : Fin (n + 1),
        @Bornology.IsBounded X b (Metric.thickening (α i) (S' i)) := by
      intro i
      let r : ℝ := (ε i - α i) / 2
      have hr : 0 < r := half_pos (sub_pos.mpr (hαε i).2)
      have hStb : TotallyBounded (S' i) :=
        Bornology.isBounded_totallyBounded_iff.mp (hb (isBounded_of_mem_nonemptySets (hS' i)))
      obtain ⟨t, htS, htfin, hcov⟩ := exists_finite_subset_ball_cover_of_totallyBounded hStb hr
      have hsub_cb : Metric.thickening (α i) (S' i) ⊆
          ⋃ y ∈ htfin.toFinset, Metric.closedBall y (α i + r) := by
        intro z hz
        obtain ⟨s, hs, hzs⟩ := Metric.mem_thickening_iff.mp hz
        obtain ⟨y, hyt, hsy⟩ := Set.mem_iUnion₂.mp (hcov hs)
        refine Set.mem_iUnion₂.mpr ⟨y, htfin.mem_toFinset.mpr hyt, Metric.mem_closedBall.mpr ?_⟩
        exact le_trans (dist_triangle z s y) (add_le_add hzs.le (Metric.mem_ball.mp hsy).le)
      refine Bornology.IsBounded.subset ?_ hsub_cb
      refine isBounded_biUnion_finset htfin.toFinset _ fun y hy ↦ hballs y (α i + r) ?_
      intro huniv
      apply hguniv
      refine Set.eq_univ_of_univ_subset (huniv ▸ Set.Subset.trans (fun w hw ↦ ?_) hsub_g)
      refine Set.mem_iUnion.mpr ⟨i, Metric.mem_thickening_iff.mpr
        ⟨y, htS (htfin.mem_toFinset.mp hy), ?_⟩⟩
      exact (Metric.mem_closedBall.mp hw).trans_lt (by dsimp [r]; linarith [(hαε i).2])
    have hbd_union : @Bornology.IsBounded X b (⋃ i, Metric.thickening (α i) (S' i)) :=
      Bornology.isBounded_iUnion.mpr hbd_each
    exact mem_nonemptySets.mpr
      ⟨nonempty_funEnlargement (nonempty_of_mem_nonemptySets hS) fun x _ ↦ hf x,
        hbd_union.subset hsub_f⟩
  · intro hfun x r hne
    rcases le_or_gt r 0 with hrle | hrpos
    · have hsub : Metric.closedBall x r ⊆ ({x} : Set X) := fun y hy ↦
        Set.mem_singleton_iff.mpr (dist_le_zero.mp ((Metric.mem_closedBall.mp hy).trans hrle))
      let _ := b
      exact (Bornology.isBounded_singleton (x := x)).subset hsub
    · obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hne
      have hry : r < dist y x := not_le.mp (fun hle ↦ hy (Metric.mem_closedBall.mpr hle))
      let δ : ℝ := (dist y x - r) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hS : ({x} : Set X) ∈ nonemptySets b := singleton_mem_nonemptySets b x
      have hinf : 0 < sInf ((fun _ : X ↦ (r + 3 * δ) - (r + 2 * δ)) '' {x}) :=
        (pos_sInf_sub_iff (Set.singleton_nonempty x)).mpr ⟨δ, hδ, fun _ _ ↦ by linarith⟩
      have hguniv : funEnlargement ({x} : Set X) (fun _ ↦ r + 3 * δ) ≠ Set.univ := by
        intro huniv
        have hy_mem : y ∈ funEnlargement ({x} : Set X) (fun _ ↦ r + 3 * δ) :=
          huniv ▸ Set.mem_univ y
        obtain ⟨z, hzx, hyz⟩ := mem_funEnlargement_iff.mp hy_mem
        rw [Set.mem_singleton_iff.mp hzx] at hyz
        dsimp [δ] at hyz; linarith
      have hmem := hfun {x} hS (fun _ ↦ r + 2 * δ) (fun _ ↦ r + 3 * δ)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) hinf hguniv
      rw [funEnlargement_const, Metric.thickening_singleton] at hmem
      exact (isBounded_of_mem_nonemptySets hmem).subset
        (Metric.closedBall_subset_ball (by linarith))

/-- Dichotomy form of the proper-closed-ball criterion for variable-radius enlargements when
`b ≤ Bornology.totallyBounded X`. -/
theorem proper_closedBall_isBounded_iff_dichotomy {X : Type*} [MetricSpace X]
    {b : Bornology X} (hb : b ≤ Bornology.totallyBounded X) :
    (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        @Bornology.IsBounded X b (Metric.closedBall x r)) ↔
      (∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) →
        funEnlargement S f ∈ nonemptySets b ∨ funEnlargement S g = Set.univ) := by
  rw [proper_closedBall_isBounded_iff_funEnlargement hb]
  exact ⟨fun h S hS f g hf hg hinf ↦ by
      by_cases hgu : funEnlargement S g = Set.univ
      · exact Or.inr hgu
      · exact Or.inl (h S hS f g hf hg hinf hgu),
    fun h S hS f g hf hg hinf hgu ↦ (h S hS f g hf hg hinf).resolve_right hgu⟩

private lemma isCompact_closedBall_iff_isBounded_relCompact {X : Type*} [MetricSpace X]
    (x : X) (r : ℝ) :
    @Bornology.IsBounded X (Bornology.relativelyCompact X) (Metric.closedBall x r) ↔
      IsCompact (Metric.closedBall x r) := by
  rw [Bornology.relativelyCompact.isBounded_iff, Metric.isClosed_closedBall.closure_eq]

/-- On a metric space `X`, upper Wijsman convergence on `NonemptyCloseds X` coincides with upper
relatively compact bornological convergence (`Bornology.relativelyCompact X`) if and only if
every proper closed ball in `X` is compact. -/
theorem tendsto_upperWijsman_iff_isUpperFilterLim_relCompact_iff_proper_closedBall_compact
    {X : Type u} [MetricSpace X] :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
        Bornology.IsUpperFilterLim (Bornology.relativelyCompact X) atTop
          (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
      (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        IsCompact (Metric.closedBall x r)) := by
  have htop := upperDistTopology_relCompact_eq_upperWijsman X
  rw [relCompactNonemptySets_def] at htop
  have heq :
      (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
        Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
          Bornology.IsUpperFilterLim (Bornology.relativelyCompact X) atTop
            (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
        (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology
              (nonemptySets (Bornology.relativelyCompact X))) A) ↔
            Bornology.IsUpperFilterLim (Bornology.relativelyCompact X) atTop
              (fun i ↦ (A_ i : Set X)) (A : Set X)) :=
    ⟨fun h _ _ _ _ A_ A ↦ by rw [htop]; exact h A_ A,
     fun h _ _ _ _ A_ A ↦ by rw [← htop]; exact h A_ A⟩
  rw [heq, upperDistTopology_eq_isUpperFilterLim_iff,
    ← proper_closedBall_isBounded_iff_dichotomy (Bornology.relativelyCompact_le_totallyBounded X)]
  exact ⟨fun h x r hne ↦ (isCompact_closedBall_iff_isBounded_relCompact x r).mp (h x r hne),
    fun h x r hne ↦ (isCompact_closedBall_iff_isBounded_relCompact x r).mpr (h x r hne)⟩

/-- When every proper closed ball in `X` is compact, upper Wijsman convergence coincides with
upper relatively compact bornological convergence along any filter `L`. -/
theorem tendsto_upperWijsman_iff_isUpperFilterLim_relCompact_of_proper_closedBall_compact
    {X : Type*} [MetricSpace X]
    (hcomp : ∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
      IsCompact (Metric.closedBall x r))
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
      Bornology.IsUpperFilterLim (Bornology.relativelyCompact X) L
        (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  have htop := upperDistTopology_relCompact_eq_upperWijsman X
  rw [relCompactNonemptySets_def] at htop
  rw [← htop]
  refine tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy ?_
  rw [← proper_closedBall_isBounded_iff_dichotomy (Bornology.relativelyCompact_le_totallyBounded X)]
  intro x r hne
  exact (isCompact_closedBall_iff_isBounded_relCompact x r).mpr (hcomp x r hne)

end ProperClosedBalls

/-! ### Part 4: Remark `s(X)^+ = ℱ(X)^+` and Corollary 6.15 (Disproof + Sharp Repair) -/

section FiniteBornology

/-- Upper bornological convergence for the family of singletons coincides with upper bornological
convergence for all finite sets `⊥` (cf. Lechicki–Levi–Spakowski 2004, Cor. 3.3). -/
theorem isUpperBornConv_singletons_iff_cofinite {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {L : Filter ι} {A_ : ι → Set X} {A : Set X} :
    IsUpperBornConv {S : Set X | ∃ x : X, S = {x}} L A_ A ↔
      Bornology.IsUpperFilterLim (⊥ : Bornology X) L A_ A := by
  rw [← isUpperBornConv_nonemptySets_iff, ← finiteNonemptySets_def]
  constructor
  · intro h
    rw [isUpperBornConv_iff]
    intro S hS ε hε
    obtain ⟨_, hSfin⟩ := finiteNonemptySets_eq X ▸ hS
    have hpt : ∀ x : hSfin.toFinset,
        ∀ᶠ i in L, A_ i ∩ {(x : X)} ⊆ Metric.thickening ε A :=
      fun x ↦ isUpperBornConv_iff.mp h {(x : X)} ⟨(x : X), rfl⟩ ε hε
    refine (Filter.eventually_all.mpr hpt).mono fun i hi z ⟨hzA, hzS⟩ ↦ ?_
    exact hi ⟨z, hSfin.mem_toFinset.mpr hzS⟩ ⟨hzA, rfl⟩
  · intro h
    refine h.mono_family fun _ ⟨x, hx⟩ ↦ ?_
    rw [finiteNonemptySets_def]
    exact hx ▸ singleton_mem_nonemptySets ⊥ x

private def unitIntervalPt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨t, h0, h1⟩

private lemma unitIntervalInv_injective :
    Function.Injective (fun n : ℕ ↦
      unitIntervalPt (1 / ((n : ℝ) + 2)) (by positivity)
        (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]))) := by
  intro m n hmn
  have hval : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congr_arg Subtype.val hmn
  rw [one_div, one_div, inv_inj] at hval
  exact Nat.cast_injective (add_right_cancel hval)

/-- Counterexample on `X := Set.Icc (0 : ℝ) 1`: `(X, d)` is bounded while upper finite-set
bornological convergence does not ensure upper Wijsman convergence (witnessed by
`A_ n = {1 / (n + 2)}` converging to `A = {1}` in `Bornology.IsUpperFilterLim ⊥` but failing to
converge in `NonemptyCloseds.upperWijsman`). -/
theorem cor6_15_literal_disproof :
    ((∀ (x : Set.Icc (0 : ℝ) 1) (r : ℝ), (Metric.closedBall x r).Finite) ∨
        Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1))) ∧
      ¬ (∀ (A_ : ℕ → NonemptyCloseds (Set.Icc (0 : ℝ) 1))
          (A : NonemptyCloseds (Set.Icc (0 : ℝ) 1)),
          Bornology.IsUpperFilterLim (⊥ : Bornology (Set.Icc (0 : ℝ) 1)) atTop
            (fun i ↦ (A_ i : Set (Set.Icc (0 : ℝ) 1))) (A : Set (Set.Icc (0 : ℝ) 1)) →
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman (Set.Icc (0 : ℝ) 1)) A)) := by
  let x₀ : Set.Icc (0 : ℝ) 1 := unitIntervalPt 0 le_rfl zero_le_one
  let x₁ : Set.Icc (0 : ℝ) 1 := unitIntervalPt 1 zero_le_one le_rfl
  let seqPt : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    unitIntervalPt (1 / ((n : ℝ) + 2)) (by positivity)
      (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]))
  refine ⟨Or.inr ?_, fun h ↦ ?_⟩
  · refine (Metric.isBounded_iff_subset_ball x₀).mpr ⟨2, fun y _ ↦ Metric.mem_ball.mpr ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [x₀, unitIntervalPt]
    rw [sub_zero, abs_of_nonneg y.2.1]
    linarith [y.2.2]
  · let A_ : ℕ → NonemptyCloseds (Set.Icc (0 : ℝ) 1) := fun n ↦ NonemptyCloseds.singleton (seqPt n)
    let A : NonemptyCloseds (Set.Icc (0 : ℝ) 1) := NonemptyCloseds.singleton x₁
    have hborn : Bornology.IsUpperFilterLim (⊥ : Bornology (Set.Icc (0 : ℝ) 1)) atTop
        (fun i ↦ (A_ i : Set (Set.Icc (0 : ℝ) 1))) (A : Set (Set.Icc (0 : ℝ) 1)) := by
      intro S hS ε _
      obtain ⟨M, hM⟩ := ((Bornology.isBounded_bot_iff.mp hS).preimage
        unitIntervalInv_injective.injOn).bddAbove
      refine eventually_atTop.mpr ⟨M + 1, fun n hn z hz ↦ ?_⟩
      change z ∈ (NonemptyCloseds.singleton (seqPt n) : Set (Set.Icc (0 : ℝ) 1)) ∩ S at hz
      rw [NonemptyCloseds.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff] at hz
      rcases hz with ⟨rfl, hzS⟩
      have := hM hzS
      omega
    have htend := h A_ A hborn
    rw [NonemptyCloseds.tendsto_upperWijsman_iff] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend x₀ (1 / 2) (by norm_num))
    let n : ℕ := max N 1
    have hlt := hN n (le_max_left N 1)
    have h1 : Metric.infDist x₀ (A : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
      simp [A, NonemptyCloseds.coe_singleton, Metric.infDist_singleton, Subtype.dist_eq,
        Real.dist_eq, x₀, x₁, unitIntervalPt]
    have hinv : Metric.infDist x₀ (A_ n : Set (Set.Icc (0 : ℝ) 1)) = 1 / ((n : ℝ) + 2) := by
      rw [show (A_ n : Set (Set.Icc (0 : ℝ) 1)) = {seqPt n} from NonemptyCloseds.coe_singleton _,
        Metric.infDist_singleton, Subtype.dist_eq, Real.dist_eq]
      dsimp [x₀, seqPt, unitIntervalPt]
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have hn1 : 1 ≤ n := le_max_right N 1
        exact_mod_cast (by omega : 3 ≤ n + 2))
    rw [h1, hinv] at hlt
    linarith

/-- On any metric space `X`, `NonemptyCloseds.upperWijsman X` net convergence coincides with
`Bornology.IsUpperFilterLim ⊥` iff every proper closed ball in `X` is finite. -/
theorem cor6_15_eq_iff_proper_closedBall_finite {X : Type u} [MetricSpace X] :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
        Bornology.IsUpperFilterLim (⊥ : Bornology X) atTop
          (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
      (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        (Metric.closedBall x r).Finite) := by
  have htop := upperDistTopology_eq_upperWijsman_of_le_totallyBounded
    (bot_le : (⊥ : Bornology X) ≤ Bornology.totallyBounded X)
  have heq :
      (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
        Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
          Bornology.IsUpperFilterLim (⊥ : Bornology X) atTop
            (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
        (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets ⊥)) A) ↔
            Bornology.IsUpperFilterLim (⊥ : Bornology X) atTop
              (fun i ↦ (A_ i : Set X)) (A : Set X)) :=
    ⟨fun h _ _ _ _ A_ A ↦ by rw [htop]; exact h A_ A,
     fun h _ _ _ _ A_ A ↦ by rw [← htop]; exact h A_ A⟩
  rw [heq, upperDistTopology_eq_isUpperFilterLim_iff,
    ← proper_closedBall_isBounded_iff_dichotomy (bot_le : (⊥ : Bornology X) ≤ _)]
  exact ⟨fun h x r hne ↦ Bornology.isBounded_bot_iff.mp (h x r hne),
    fun h x r hne ↦ Bornology.isBounded_bot_iff.mpr (h x r hne)⟩

/-- On any metric space `X`, upper finite-set bornological convergence
(`Bornology.IsUpperFilterLim ⊥`) ensures upper Wijsman convergence on `NonemptyCloseds X` iff every
proper closed ball in `X` is finite. -/
theorem cor6_15_iff_proper_closedBall_finite {X : Type u} [MetricSpace X] :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Bornology.IsUpperFilterLim (⊥ : Bornology X) atTop (fun i ↦ (A_ i : Set X)) (A : Set X) →
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A)) ↔
      (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        (Metric.closedBall x r).Finite) := by
  rw [← cor6_15_eq_iff_proper_closedBall_finite]
  have htop := upperDistTopology_eq_upperWijsman_of_le_totallyBounded
    (bot_le : (⊥ : Bornology X) ≤ Bornology.totallyBounded X)
  refine ⟨fun h ι _ _ _ A_ A ↦ ⟨fun hw ↦ ?_, h A_ A⟩, fun h ι _ _ _ A_ A ↦ (h A_ A).mpr⟩
  rw [← htop] at hw
  exact isUpperFilterLim_of_tendsto_upperDistTopology_closeds hw

/-- When every proper closed ball in `X` is finite, `Bornology.IsUpperFilterLim ⊥` implies
`NonemptyCloseds.upperWijsman X` convergence along any filter `L`. -/
theorem cor6_15_of_proper_closedBall_finite {X : Type*} [MetricSpace X]
    (hfin : ∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
      (Metric.closedBall x r).Finite)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (hborn : Bornology.IsUpperFilterLim (⊥ : Bornology X) L
      (fun i ↦ (A_ i : Set X)) (A : Set X)) :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperWijsman X) A) := by
  have htop := upperDistTopology_eq_upperWijsman_of_le_totallyBounded
    (bot_le : (⊥ : Bornology X) ≤ Bornology.totallyBounded X)
  rw [← htop]
  refine (tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy ?_).mpr hborn
  rw [← proper_closedBall_isBounded_iff_dichotomy (bot_le : (⊥ : Bornology X) ≤ _)]
  intro x r hne
  exact Bornology.isBounded_bot_iff.mpr (hfin x r hne)

/-- When `(X, d)` is unbounded, every closed ball is proper, so upper finite-set bornological
convergence ensures upper Wijsman convergence iff every closed ball is finite. -/
theorem cor6_15_of_unbounded {X : Type u} [MetricSpace X]
    (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X)) :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Bornology.IsUpperFilterLim (⊥ : Bornology X) atTop (fun i ↦ (A_ i : Set X)) (A : Set X) →
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A)) ↔
      (∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite) := by
  rw [cor6_15_iff_proper_closedBall_finite]
  exact ⟨fun h x r ↦ h x r fun huniv ↦ hunbdd (huniv ▸ Metric.isBounded_closedBall),
    fun h x r _ ↦ h x r⟩

end FiniteBornology

/-! ### Part 5: Corollary 6.16 — Totally Bounded Bornology -/

section TotallyBoundedBornology

/-- Direct filter-level sufficiency: if every proper closed ball in `X` is totally bounded, then
`Bornology.IsUpperFilterLim (Bornology.totallyBounded X)` implies convergence in
`NonemptyCloseds.upperWijsman X` along any filter `L`. -/
theorem tendsto_upperWijsman_of_isUpperFilterLim_totallyBounded
    {X : Type*} [PseudoMetricSpace X]
    (htb : ∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
      TotallyBounded (Metric.closedBall x r))
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (hborn : Bornology.IsUpperFilterLim (Bornology.totallyBounded X) L
      (fun i ↦ (A_ i : Set X)) (A : Set X)) :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperWijsman X) A) := by
  rw [tendsto_upperWijsman_iff_disjoint_ball]
  intro x α ε hα hαε hdisj
  let S : Set X := Metric.closedBall x α
  have hS_ne : S.Nonempty := ⟨x, Metric.mem_closedBall_self hα.le⟩
  have hS_ne_univ : S ≠ Set.univ := by
    intro huniv
    obtain ⟨a, haA⟩ := A.nonempty
    have haS : a ∈ S := huniv ▸ Set.mem_univ a
    have ha_dist : dist a x ≤ α := Metric.mem_closedBall.mp haS
    exact Set.disjoint_left.mp hdisj haA (Metric.mem_ball.mpr (ha_dist.trans_lt hαε))
  have hS_mem : S ∈ nonemptySets (Bornology.totallyBounded X) :=
    mem_nonemptySets.mpr ⟨hS_ne, Bornology.isBounded_totallyBounded_iff.mpr (htb x α hS_ne_univ)⟩
  have hdisj_thick : Disjoint (A : Set X) (Metric.thickening ((ε - α) / 2) S) := by
    refine Set.disjoint_left.mpr fun a haA ha_thick ↦ ?_
    obtain ⟨s, hs, has⟩ := Metric.mem_thickening_iff.mp ha_thick
    have hsx : dist s x ≤ α := Metric.mem_closedBall.mp hs
    exact Set.disjoint_left.mp hdisj haA
      (Metric.mem_ball.mpr ((dist_triangle a s x).trans_lt (by linarith)))
  refine (isUpperFilterLim_closeds_iff_disjoint_thickening.mp hborn S hS_mem ((ε - α) / 2)
    (by linarith) hdisj_thick).mono fun i hi ↦ ?_
  exact hi.mono_right Metric.ball_subset_closedBall

/-- On any metric space `X`, `NonemptyCloseds.upperWijsman X` net convergence coincides with
`Bornology.IsUpperFilterLim (Bornology.totallyBounded X)` iff every proper closed ball in `X`
is totally bounded. -/
theorem cor6_16_eq_iff_proper_closedBall_totallyBounded {X : Type u} [MetricSpace X] :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
        Bornology.IsUpperFilterLim (Bornology.totallyBounded X) atTop
          (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
      (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        TotallyBounded (Metric.closedBall x r)) := by
  have htop := upperDistTopology_totallyBounded_eq_upperWijsman X
  rw [totallyBoundedNonemptySets_def] at htop
  have heq :
      (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
        Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A) ↔
          Bornology.IsUpperFilterLim (Bornology.totallyBounded X) atTop
            (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
        (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology
              (nonemptySets (Bornology.totallyBounded X))) A) ↔
            Bornology.IsUpperFilterLim (Bornology.totallyBounded X) atTop
              (fun i ↦ (A_ i : Set X)) (A : Set X)) :=
    ⟨fun h _ _ _ _ A_ A ↦ by rw [htop]; exact h A_ A,
     fun h _ _ _ _ A_ A ↦ by rw [← htop]; exact h A_ A⟩
  rw [heq, upperDistTopology_eq_isUpperFilterLim_iff,
    ← proper_closedBall_isBounded_iff_dichotomy (le_rfl : Bornology.totallyBounded X ≤ _)]
  exact ⟨fun h x r hne ↦ Bornology.isBounded_totallyBounded_iff.mp (h x r hne),
    fun h x r hne ↦ Bornology.isBounded_totallyBounded_iff.mpr (h x r hne)⟩

/-- On any metric space `X`, upper totally bounded bornological convergence ensures upper
Wijsman convergence on `NonemptyCloseds X` iff every proper closed ball in `X` is totally
bounded. -/
theorem cor6_16_iff_proper_closedBall_totallyBounded {X : Type u} [MetricSpace X] :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Bornology.IsUpperFilterLim (Bornology.totallyBounded X) atTop
        (fun i ↦ (A_ i : Set X)) (A : Set X) →
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperWijsman X) A)) ↔
      (∀ (x : X) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        TotallyBounded (Metric.closedBall x r)) := by
  rw [← cor6_16_eq_iff_proper_closedBall_totallyBounded]
  refine ⟨fun h ι _ _ _ A_ A ↦ ⟨?_, h A_ A⟩, fun h ι _ _ _ A_ A ↦ (h A_ A).mpr⟩
  intro hwijs
  rw [← upperDistTopology_totallyBounded_eq_upperWijsman X,
    totallyBoundedNonemptySets_def] at hwijs
  exact isUpperFilterLim_of_tendsto_upperDistTopology_closeds hwijs

end TotallyBoundedBornology

/-! ### Part 6: Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- On `ℝ`, every closed ball is compact (hence proper closed balls are compact), while `ℝ` is
unbounded. -/
theorem proper_closedBall_isCompact_real :
    (∀ (x : ℝ) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
        IsCompact (Metric.closedBall x r)) ∧
      ¬ Bornology.IsBounded (Set.univ : Set ℝ) :=
  ⟨fun x r _ ↦ isCompact_closedBall x r, fun hbd ↦ by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hbd
    have hmem : r + 1 ∈ Metric.ball (0 : ℝ) r := hr (Set.mem_univ _)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    linarith [le_abs_self (r + 1)]⟩

/-- On `ℝ`, `Metric.closedBall 0 1` is proper and infinite, so proper closed balls fail to be
finite on `ℝ`. -/
theorem not_proper_closedBall_finite_real :
    ¬ (∀ (x : ℝ) (r : ℝ), Metric.closedBall x r ≠ Set.univ →
      (Metric.closedBall x r).Finite) := by
  intro h
  have hne : Metric.closedBall (0 : ℝ) 1 ≠ Set.univ := fun huniv ↦ by
    have h2 : (2 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := huniv ▸ Set.mem_univ (2 : ℝ)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at h2
    norm_num at h2
  have hfin := h 0 1 hne
  rw [Real.closedBall_zero_eq_Icc] at hfin
  exact Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1) hfin

/-- Subspace of integers inside `ℝ`: an unbounded, non-almost-convex metric space in which
every closed ball is finite. -/
theorem intSubspace_unbounded_nonAlmostConvex_finite_balls :
    ¬ Bornology.IsBounded (Set.univ : Set ↥(Set.range (Int.cast : ℤ → ℝ))) ∧
      ¬ Metric.IsAlmostConvex ↥(Set.range (Int.cast : ℤ → ℝ)) ∧
      (∀ (x : ↥(Set.range (Int.cast : ℤ → ℝ))) (r : ℝ), (Metric.closedBall x r).Finite) := by
  let Z := ↥(Set.range (Int.cast : ℤ → ℝ))
  let z₀ : Z := ⟨(0 : ℝ), 0, Int.cast_zero⟩
  refine ⟨fun hbd ↦ ?_, fun hac ↦ ?_, fun x r ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball z₀).mp hbd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let zN : Z := ⟨(N : ℝ), N, rfl⟩
    have hzN : zN ∈ Metric.ball z₀ R := hR (Set.mem_univ zN)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show z₀.1 = 0 from rfl, sub_zero,
      show zN.1 = (N : ℝ) from rfl, abs_of_nonneg (Nat.cast_nonneg N)] at hzN
    linarith
  · have heq := (Metric.isAlmostConvex_iff.mp hac)
      {z₀} ⟨z₀, rfl⟩ (3 / 4) (3 / 4) (by norm_num) (by norm_num)
    let z₁ : Z := ⟨(1 : ℝ), 1, Int.cast_one⟩
    have hz₁_mem : z₁ ∈ Metric.thickening (3 / 4 + 3 / 4) ({z₀} : Set Z) := by
      refine Metric.mem_thickening_iff.mpr ⟨z₀, rfl, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, show z₁.1 = 1 from rfl, show z₀.1 = 0 from rfl,
        sub_zero, abs_one]
      norm_num
    rw [← heq] at hz₁_mem
    obtain ⟨w, hw, hz₁w⟩ := Metric.mem_thickening_iff.mp hz₁_mem
    obtain ⟨_, rfl, hw0⟩ := Metric.mem_thickening_iff.mp hw
    obtain ⟨k, hk⟩ := w.2
    have hkw : |(k : ℝ)| < 3 / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq, show z₀.1 = 0 from rfl, ← hk, sub_zero] at hw0
      exact hw0
    have hk0 : k = 0 := by
      have h1 := abs_lt.mp hkw
      have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      have : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    have hw_eq : w = z₀ := Subtype.ext (by rw [← hk, hk0, Int.cast_zero])
    rw [hw_eq, Subtype.dist_eq, Real.dist_eq, show z₁.1 = 1 from rfl,
      show z₀.1 = 0 from rfl, sub_zero, abs_one] at hz₁w
    norm_num at hz₁w
  · obtain ⟨k, hk⟩ := x.2
    let lo : ℤ := ⌊x.1 - r⌋
    let hi : ℤ := ⌈x.1 + r⌉
    have hsub : Subtype.val '' Metric.closedBall x r ⊆
        Int.cast '' (Finset.Icc lo hi : Set ℤ) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨m, hm⟩ := y.2
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] at hy
      have hbd := abs_le.mp hy
      have hlo : lo ≤ m := Int.floor_le_iff.mpr (by rw [hm]; linarith)
      have hhi : m ≤ hi := Int.le_ceil_iff.mpr (by rw [hm]; linarith)
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩), hm⟩
    exact ((Finset.finite_toSet _).image Int.cast |>.subset hsub).of_finite_image
      Subtype.coe_injective.injOn

/-- Joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`: almost convex, unbounded,
every closed ball is compact and totally bounded, while closed balls of radius `1` are infinite. -/
theorem euclidean2_coincidence_witnesses :
    Metric.IsAlmostConvex (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), IsCompact (Metric.closedBall x r)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), TotallyBounded (Metric.closedBall x r)) ∧
      ¬ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Finite := by
  refine ⟨normedSpace_isAlmostConvex _, fun hbd ↦ ?_,
    fun x r ↦ isCompact_closedBall x r, fun x r ↦ (isCompact_closedBall x r).totallyBounded,
    fun hfin ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp hbd
    let p : EuclideanSpace ℝ (Fin 2) := !₂[R + 1, 0]
    have hp := Metric.mem_ball.mp (hR (Set.mem_univ p))
    have h0 : |p 0 - 0| ≤ dist p (0 : EuclideanSpace ℝ (Fin 2)) := by
      simpa [Real.dist_eq] using PiLp.dist_apply_le p 0 0
    have hp0 : p 0 = R + 1 := rfl
    rw [hp0, sub_zero] at h0
    linarith [le_abs_self (R + 1)]
  · let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 0]
    have hinj : Set.InjOn f (Set.Icc (0 : ℝ) 1) := fun s _ t _ hst ↦ by
      have h0 : (f s) 0 = (f t) 0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hst
      simpa [f] using h0
    have himg : f '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have : ‖f t 0‖ ^ 2 + ‖f t 1‖ ^ 2 = t ^ 2 := by simp [f]
      rw [this]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    exact Set.Icc_infinite zero_lt_one (Set.Finite.of_finite_image (hfin.subset himg) hinj)

end NonVacuity

end Papers.arxiv_2405_07705
