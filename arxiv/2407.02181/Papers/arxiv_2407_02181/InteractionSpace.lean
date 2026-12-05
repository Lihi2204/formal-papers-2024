module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Interaction Spaces and Global Trajectory Spaces

This module formalizes interaction spaces, cause-effect cascades, global trajectory spaces up to
time `t`, global stochastic realizations `(X, T, N)`, and population interaction families from
Paolo Giordano, *A mathematical definition of complex adaptive system as interaction space*
(`arXiv:2407.02181v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02181.InteractionSpace`: an interaction space on entity type `E` and
  interaction type `I` over time horizon `[tst, tend]`, carrying agents, propagators, patients,
  resource spaces, and proper entity value spaces.
- `Papers.arxiv_2407_02181.InteractionSpace.IsDirectCause`: causal cascade relation between
  interactions.
- `Papers.arxiv_2407_02181.InteractionSpace.GlobalTrajectorySpace`: global trajectory space
  `\bar{M}_{\mathcal{P}, J}` combining entity/goods paths, occurrence-time paths, and
  neighborhood paths up to time `t ∈ [tst, tend]`.
- `Papers.arxiv_2407_02181.InteractionSpace.StochasticRealization`: global probability space
  realization `(X, T, N)` inducing activation and goods processes and sample trajectories.
- `Papers.arxiv_2407_02181.InteractionSpace.IsPopulationInteractionFamily`: family of
  interactions of a population `\mathcal{P}` having at least one agent in `\mathcal{P}`.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 2:
  `InteractionSpace`, `InteractionSpace.IsDirectCause`,
  `InteractionSpace.GlobalTrajectorySpace`, `InteractionSpace.StochasticRealization`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 3:
  `InteractionSpace.IsPopulationInteractionFamily`,
  `InteractionSpace.StochasticRealization.sampleTrajectory`,
  `InteractionSpace.GlobalTrajectorySpace.GoodsCarrier`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02181

open MeasureTheory

/-- An interaction space over interacting entities `E` and interactions `I` on the time horizon
`[tst, tend]`, assigning to each interaction its agent set, propagator, patient, and resource
type, and to each entity its proper value space. -/
structure InteractionSpace (E I : Type*) where
  /-- Initial time of the interaction horizon. -/
  tst : ℝ
  /-- Final time of the interaction horizon. -/
  tend : ℝ
  /-- The time horizon `[tst, tend]` is nonempty. -/
  tst_le_tend : tst ≤ tend
  /-- Set of agent entities initiating interaction `i`. -/
  agents : I → Set E
  /-- Propagator entity carrying goods in interaction `i`. -/
  propagator : I → E
  /-- Patient entity acted upon by interaction `i`. -/
  patient : I → E
  /-- Resource carrier `R_i` from which interaction `i` extracts goods. -/
  Resource : I → Type*
  /-- Proper value space `S_e` of entity `e`. -/
  ProperSpace : E → Type*

namespace InteractionSpace

variable {E I : Type*} (IS : InteractionSpace E I)

/-- The closed time horizon `[tst, tend]` of an interaction space. -/
@[expose]
def timeInterval : Set ℝ := Set.Icc IS.tst IS.tend

lemma timeInterval_def : IS.timeInterval = Set.Icc IS.tst IS.tend := by rfl

@[simp]
lemma mem_timeInterval_iff {t : ℝ} : t ∈ IS.timeInterval ↔ IS.tst ≤ t ∧ t ≤ IS.tend := by rfl

/-- The initial time `tst` belongs to `IS.timeInterval`. -/
@[expose]
def startTime : IS.timeInterval := ⟨IS.tst, le_rfl, IS.tst_le_tend⟩

@[simp]
lemma coe_startTime : (IS.startTime : ℝ) = IS.tst := by rfl

/-- The final time `tend` belongs to `IS.timeInterval`. -/
@[expose]
def endTime : IS.timeInterval := ⟨IS.tend, IS.tst_le_tend, le_rfl⟩

@[simp]
lemma coe_endTime : (IS.endTime : ℝ) = IS.tend := by rfl

/-- The closed time horizon `[tst, tend]` is nonempty, witnessed by `IS.startTime`. -/
instance instNonemptyTimeInterval : Nonempty IS.timeInterval := ⟨IS.startTime⟩

/-- The truncated time interval `[tst, t]` up to `t ∈ [tst, tend]`. -/
@[expose]
def upToInterval (t : IS.timeInterval) : Set ℝ := Set.Icc IS.tst t.1

lemma upToInterval_def (t : IS.timeInterval) : IS.upToInterval t = Set.Icc IS.tst t.1 := by rfl

@[simp]
lemma mem_upToInterval_iff {t : IS.timeInterval} {τ : ℝ} :
    τ ∈ IS.upToInterval t ↔ IS.tst ≤ τ ∧ τ ≤ t.1 := by rfl

/-- Inclusion of `[tst, t]` into `[tst, tend]`. -/
@[expose]
def upToIncl {t : IS.timeInterval} (τ : IS.upToInterval t) : IS.timeInterval :=
  ⟨τ.1, τ.2.1, τ.2.2.trans t.2.2⟩

@[simp]
lemma coe_upToIncl {t : IS.timeInterval} (τ : IS.upToInterval t) :
    (IS.upToIncl τ : ℝ) = τ.1 := by rfl

/-- Full value space `\bar{S}_e` of an entity `e ∈ E`, combining activation values in `[0, 1]`
for all interactions, extracted goods in `R_i`, and proper values in `S_e`. -/
abbrev EntityValueSpace (e : E) : Type _ :=
  (I → Set.Icc (0 : ℝ) 1) × (∀ i : I, IS.Resource i) × IS.ProperSpace e

/-- Causal cascade relation between interactions: `i` is a direct cause of `j` relative to a
temporal precedence relation `prec` if `i` precedes `j` and the patient of `i` is an agent of
`j`. -/
def IsDirectCause (prec : I → I → Prop) (i j : I) : Prop :=
  prec i j ∧ IS.patient i ∈ IS.agents j

lemma isDirectCause_def (prec : I → I → Prop) (i j : I) :
    IS.IsDirectCause prec i j ↔ prec i j ∧ IS.patient i ∈ IS.agents j := by rfl

@[simp]
lemma isDirectCause_iff {prec : I → I → Prop} {i j : I} :
    IS.IsDirectCause prec i j ↔ prec i j ∧ IS.patient i ∈ IS.agents j := by rfl

/-- Transitive two-step cause-effect cascade: if `i` is a direct cause of `j` and `j` is a
direct cause of `k` under a transitive temporal precedence relation `prec`, then `i` temporally
precedes `k` via the intermediate agent `IS.patient i ∈ IS.agents j`. -/
theorem isDirectCause_cascade {prec : I → I → Prop} (htrans : IsTrans I prec) {i j k : I}
    (hij : IS.IsDirectCause prec i j) (hjk : IS.IsDirectCause prec j k) :
    prec i k ∧ IS.patient i ∈ IS.agents j ∧ IS.patient j ∈ IS.agents k :=
  ⟨htrans.trans i j k hij.1 hjk.1, hij.2, hjk.2⟩

/-- Space of entity and extracted-goods trajectories on `[tst, t]` for population `P ⊆ E` and
interaction family `J ⊆ I`. Including `(∀ i : J, IS.Resource i.1)` alongside `(∀ e : P, ...)`
allows propagators of `i ∈ J` to lie outside `P`. -/
abbrev PopulationPathAt (P : Set E) (J : Set I) (t : IS.timeInterval) : Type _ :=
  IS.upToInterval t → (∀ e : P, IS.EntityValueSpace e.1) × (∀ i : J, IS.Resource i.1)

/-- Space of occurrence-time trajectories `(t_j^s, t_j^a, t_j^o)` on `J × [tst, t]`. -/
abbrev OccurrenceTimePathAt (J : Set I) (t : IS.timeInterval) : Type _ :=
  J × IS.upToInterval t → IS.timeInterval × IS.timeInterval × IS.timeInterval

/-- Space of neighborhood trajectories `\mathcal{N}_j` on `J × [tst, t]`. -/
abbrev NeighborhoodPathAt (J : Set I) (t : IS.timeInterval) : Type _ :=
  J × IS.upToInterval t → Set E

/-- Goods trajectory `(\gamma_{x, i})_{i ∈ J}` extracted from a population trajectory `x` up to
time `t`. -/
@[expose]
def extractGoodsAt {P : Set E} {J : Set I} {t : IS.timeInterval}
    (x : IS.PopulationPathAt P J t) : ∀ i : J, IS.upToInterval t → IS.Resource i.1 :=
  fun i τ ↦ (x τ).2 i

lemma extractGoodsAt_def {P : Set E} {J : Set I} {t : IS.timeInterval}
    (x : IS.PopulationPathAt P J t) :
    IS.extractGoodsAt x = fun i τ ↦ (x τ).2 i := by rfl

@[simp]
lemma extractGoodsAt_apply {P : Set E} {J : Set I} {t : IS.timeInterval}
    (x : IS.PopulationPathAt P J t) (i : J) (τ : IS.upToInterval t) :
    IS.extractGoodsAt x i τ = (x τ).2 i := by rfl

/-- Global trajectory space `\bar{M}_{P, J}` of population `P ⊆ E` and interactions `J ⊆ I`,
specified at each time `t ∈ [tst, tend]` by admissible subsets of entity/goods paths,
occurrence-time paths, and neighborhood paths. -/
structure GlobalTrajectorySpace (P : Set E) (J : Set I) where
  /-- Admissible entity/goods trajectories `\bar{M}_{P, t}^{\mathrm{s}}` up to time `t`. -/
  entityPaths : ∀ t : IS.timeInterval, Set (IS.PopulationPathAt P J t)
  /-- Admissible occurrence-time trajectories `M_{J, t}^{\mathrm{t}}` up to time `t`. -/
  timePaths : ∀ t : IS.timeInterval, Set (IS.OccurrenceTimePathAt J t)
  /-- Admissible neighborhood trajectories `M_{J, t}^{\mathrm{n}}` up to time `t`. -/
  neighPaths : ∀ t : IS.timeInterval, Set (IS.NeighborhoodPathAt J t)

namespace GlobalTrajectorySpace

variable {IS} {P : Set E} {J : Set I} (M : IS.GlobalTrajectorySpace P J)

/-- Time-`t` slice `\bar{M}_{P, J, t} = \bar{M}_{P, t}^{\mathrm{s}} × M_{J, t}^{\mathrm{t}} ×
M_{J, t}^{\mathrm{n}}` of the global trajectory space. -/
@[expose]
def sliceAt (t : IS.timeInterval) :
    Set (IS.PopulationPathAt P J t × IS.OccurrenceTimePathAt J t ×
      IS.NeighborhoodPathAt J t) :=
  M.entityPaths t ×ˢ (M.timePaths t ×ˢ M.neighPaths t)

lemma sliceAt_def (t : IS.timeInterval) :
    M.sliceAt t = M.entityPaths t ×ˢ (M.timePaths t ×ˢ M.neighPaths t) := by rfl

@[simp]
lemma mem_sliceAt_iff {t : IS.timeInterval}
    {y : IS.PopulationPathAt P J t × IS.OccurrenceTimePathAt J t ×
      IS.NeighborhoodPathAt J t} :
    y ∈ M.sliceAt t ↔
      y.1 ∈ M.entityPaths t ∧ y.2.1 ∈ M.timePaths t ∧ y.2.2 ∈ M.neighPaths t := by rfl

/-- Disjoint union `\bar{M}_{P, J} = \bigsqcup_{t ∈ [tst, tend]} \bar{M}_{P, J, t}` of global
trajectories across all times `t ∈ [tst, tend]`. -/
abbrev Carrier : Type _ := Σ t : IS.timeInterval, ↥(M.sliceAt t)

/-- Set `R_{P, t}` of goods trajectories extracted from admissible entity trajectories at time
`t`. -/
@[expose]
def goodsSliceAt (t : IS.timeInterval) :
    Set (∀ i : J, IS.upToInterval t → IS.Resource i.1) :=
  IS.extractGoodsAt '' M.entityPaths t

lemma goodsSliceAt_def (t : IS.timeInterval) :
    M.goodsSliceAt t = IS.extractGoodsAt '' M.entityPaths t := by rfl

lemma mem_goodsSliceAt_iff {t : IS.timeInterval}
    {γ : ∀ i : J, IS.upToInterval t → IS.Resource i.1} :
    γ ∈ M.goodsSliceAt t ↔ ∃ x ∈ M.entityPaths t, IS.extractGoodsAt x = γ := by rfl

/-- Disjoint union `R_P = \bigsqcup_{t ∈ [tst, tend]} R_{P, t}` of admissible goods trajectories
across `[tst, tend]`. -/
abbrev GoodsCarrier : Type _ := Σ t : IS.timeInterval, ↥(M.goodsSliceAt t)

/-- Canonical projection sending a global trajectory `\bar{y} = (x, \bar{t}, N) ∈ \bar{M}_{P, J}`
to its included goods trajectory `(\gamma_{x, i})_{i ∈ J} ∈ R_P`. -/
@[expose]
def goodsOf (y : M.Carrier) : M.GoodsCarrier :=
  ⟨y.1, ⟨IS.extractGoodsAt y.2.1.1, y.2.1.1, y.2.2.1, rfl⟩⟩

lemma goodsOf_def (y : M.Carrier) :
    M.goodsOf y = ⟨y.1, ⟨IS.extractGoodsAt y.2.1.1, y.2.1.1, y.2.2.1, rfl⟩⟩ := by rfl

@[simp]
lemma goodsOf_fst (y : M.Carrier) : (M.goodsOf y).1 = y.1 := by rfl

@[simp]
lemma goodsOf_val (y : M.Carrier) :
    (M.goodsOf y).2.1 = IS.extractGoodsAt y.2.1.1 := by rfl

/-- Entity value `x(τ)_e ∈ \bar{S}_e` of a global trajectory `y ∈ \bar{M}_{P, J}` at time
`τ ∈ [tst, y.1]` and entity `e ∈ P`. -/
def entityValueAt (y : M.Carrier) (τ : IS.upToInterval y.1) (e : P) : IS.EntityValueSpace e.1 :=
  (y.2.1.1 τ).1 e

@[simp]
lemma entityValueAt_mk {t : IS.timeInterval}
    (y : ↥(M.sliceAt t)) (τ : IS.upToInterval t) (e : P) :
    M.entityValueAt ⟨t, y⟩ τ e = (y.1.1 τ).1 e := by rfl

end GlobalTrajectorySpace

/-- Global stochastic realization `(P^{\mathrm{g}}, X, T, N)` of an interaction space on a
measurable sample space `Ω`. -/
structure StochasticRealization (Ω : Type*) [MeasurableSpace Ω] where
  /-- Global probability measure `P^{\mathrm{g}}` on `Ω`. -/
  prob : ProbabilityMeasure Ω
  /-- Random entity value map `X : Ω → [tst, tend] → ∀ e : E, \bar{S}_e`. -/
  entityMap : Ω → IS.timeInterval → ∀ e : E, IS.EntityValueSpace e
  /-- Random occurrence-time process `T : Ω → I → [tst, tend] → [tst, tend]^3`. -/
  occTimes : Ω → I → IS.timeInterval → IS.timeInterval × IS.timeInterval × IS.timeInterval
  /-- Random neighborhood process `N : Ω → I → [tst, tend] → Set E`. -/
  neighborhood : Ω → I → IS.timeInterval → Set E

namespace StochasticRealization

variable {IS} {Ω : Type*} [MeasurableSpace Ω] (proc : IS.StochasticRealization Ω)

/-- Activation process `\mathrm{AC}_i^e(\omega)(t) ∈ [0, 1]` extracted from `X(\omega)(t)_e`. -/
def activationProcess (ω : Ω) (i : I) (e : E) (t : IS.timeInterval) : Set.Icc (0 : ℝ) 1 :=
  (proc.entityMap ω t e).1 i

lemma activationProcess_def (ω : Ω) (i : I) (e : E) (t : IS.timeInterval) :
    proc.activationProcess ω i e t = (proc.entityMap ω t e).1 i := by rfl

@[simp]
lemma activationProcess_apply (ω : Ω) (i : I) (e : E) (t : IS.timeInterval) :
    proc.activationProcess ω i e t = (proc.entityMap ω t e).1 i := by rfl

/-- Goods process `\Gamma_i(\omega)(t) ∈ R_i` extracted from the propagator of `i`. -/
def goodsProcess (ω : Ω) (i : I) (t : IS.timeInterval) : IS.Resource i :=
  (proc.entityMap ω t (IS.propagator i)).2.1 i

lemma goodsProcess_def (ω : Ω) (i : I) (t : IS.timeInterval) :
    proc.goodsProcess ω i t = (proc.entityMap ω t (IS.propagator i)).2.1 i := by rfl

@[simp]
lemma goodsProcess_apply (ω : Ω) (i : I) (t : IS.timeInterval) :
    proc.goodsProcess ω i t = (proc.entityMap ω t (IS.propagator i)).2.1 i := by rfl

/-- Restriction `(X_e(\omega)|_{[tst, t]})_{e ∈ P}` paired with
`(\Gamma_i(\omega)|_{[tst, t]})_{i ∈ J}`. -/
def restrictEntityPath (P : Set E) (J : Set I) (ω : Ω) (t : IS.timeInterval) :
    IS.PopulationPathAt P J t :=
  fun τ ↦ (fun e ↦ proc.entityMap ω (IS.upToIncl τ) e.1,
    fun i ↦ proc.goodsProcess ω i.1 (IS.upToIncl τ))

@[simp]
lemma restrictEntityPath_apply (P : Set E) (J : Set I) (ω : Ω) (t : IS.timeInterval)
    (τ : IS.upToInterval t) :
    proc.restrictEntityPath P J ω t τ =
      (fun (e : P) ↦ proc.entityMap ω (IS.upToIncl τ) e.1,
        fun (i : J) ↦ proc.goodsProcess ω i.1 (IS.upToIncl τ)) := by rfl

/-- Restriction `(T_i(\omega)|_{[tst, t]})_{i ∈ J}` of occurrence times up to `t`. -/
def restrictTimePath (J : Set I) (ω : Ω) (t : IS.timeInterval) :
    IS.OccurrenceTimePathAt J t :=
  fun p ↦ proc.occTimes ω p.1.1 (IS.upToIncl p.2)

/-- Restriction `(N_i(\omega)|_{[tst, t]})_{i ∈ J}` of neighborhoods up to `t`. -/
def restrictNeighPath (J : Set I) (ω : Ω) (t : IS.timeInterval) :
    IS.NeighborhoodPathAt J t :=
  fun p ↦ proc.neighborhood ω p.1.1 (IS.upToIncl p.2)

@[simp]
lemma extractGoodsAt_restrictEntityPath (P : Set E) (J : Set I) (ω : Ω) (t : IS.timeInterval) :
    IS.extractGoodsAt (proc.restrictEntityPath P J ω t) =
      fun (i : J) (τ : IS.upToInterval t) ↦ proc.goodsProcess ω i.1 (IS.upToIncl τ) := by rfl

/-- Standing compatibility condition requiring all sample restrictions up to `t` to lie in the
chosen global trajectory space `M`. -/
@[expose]
def AdmitsTrajectorySpace {P : Set E} {J : Set I} (M : IS.GlobalTrajectorySpace P J) : Prop :=
  ∀ ω : Ω, ∀ t : IS.timeInterval,
    proc.restrictEntityPath P J ω t ∈ M.entityPaths t ∧
      proc.restrictTimePath J ω t ∈ M.timePaths t ∧
      proc.restrictNeighPath J ω t ∈ M.neighPaths t

lemma admitsTrajectorySpace_def {P : Set E} {J : Set I} (M : IS.GlobalTrajectorySpace P J) :
    proc.AdmitsTrajectorySpace M ↔
      ∀ ω : Ω, ∀ t : IS.timeInterval,
        proc.restrictEntityPath P J ω t ∈ M.entityPaths t ∧
          proc.restrictTimePath J ω t ∈ M.timePaths t ∧
          proc.restrictNeighPath J ω t ∈ M.neighPaths t := by rfl

/-- Sample trajectory `Y_P(\omega)|_{[tst, t]} ∈ \bar{M}_{P, J}` at sample `ω` and time `t`. -/
@[expose]
def sampleTrajectory {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval) : M.Carrier :=
  ⟨t, ⟨(proc.restrictEntityPath P J ω t, proc.restrictTimePath J ω t,
    proc.restrictNeighPath J ω t), hM ω t⟩⟩

@[simp]
lemma sampleTrajectory_fst {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval) :
    (proc.sampleTrajectory hM ω t).1 = t := by rfl

@[simp]
lemma entityValueAt_sampleTrajectory {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval)
    (τ : IS.upToInterval (proc.sampleTrajectory hM ω t).1) (e : P) :
    M.entityValueAt (proc.sampleTrajectory hM ω t) τ e =
      proc.entityMap ω ⟨τ.1, τ.2.1, τ.2.2.trans t.2.2⟩ e.1 := by
  rfl

/-- Sample goods trajectory `(\Gamma_i(\omega)|_{[tst, t]})_{i ∈ J} ∈ R_P` at `ω` and `t`. -/
@[expose]
def sampleGoods {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval) : M.GoodsCarrier :=
  M.goodsOf (proc.sampleTrajectory hM ω t)

@[simp]
lemma goodsOf_sampleTrajectory {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval) :
    M.goodsOf (proc.sampleTrajectory hM ω t) = proc.sampleGoods hM ω t := by rfl

@[simp]
lemma sampleGoods_fst {P : Set E} {J : Set I} {M : IS.GlobalTrajectorySpace P J}
    (hM : proc.AdmitsTrajectorySpace M) (ω : Ω) (t : IS.timeInterval) :
    (proc.sampleGoods hM ω t).1 = t := by rfl

end StochasticRealization

/-- A subset `I_P ⊆ I` is a family of interactions of population `P ⊆ E` if every interaction
`i ∈ I_P` has at least one agent belonging to `P`. -/
def IsPopulationInteractionFamily (P : Set E) (I_P : Set I) : Prop :=
  ∀ i ∈ I_P, (IS.agents i ∩ P).Nonempty

lemma isPopulationInteractionFamily_def (P : Set E) (I_P : Set I) :
    IS.IsPopulationInteractionFamily P I_P ↔ ∀ i ∈ I_P, (IS.agents i ∩ P).Nonempty := by rfl

@[simp]
lemma isPopulationInteractionFamily_iff {P : Set E} {I_P : Set I} :
    IS.IsPopulationInteractionFamily P I_P ↔ ∀ i ∈ I_P, ∃ a, a ∈ IS.agents i ∧ a ∈ P := by
  simp [IsPopulationInteractionFamily, Set.Nonempty]

end InteractionSpace

end Papers.arxiv_2407_02181
