module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Rooted Regular Trees, i.i.d. Configuration Laws, and the Absolute Majority Process

This module formalizes the tree carrier, state space, infinite-product configuration measures,
weak-convergence theory, and stochastic process specification for social learning with the
absolute majority update rule on rooted regular trees (`arXiv:2405.12418v1`, under standard Lean
axioms):

1. **Rooted $m$-regular tree (`treeRoot`, `treeChild`, `treeChildren`, `rootedRegularTree`,
   `isTree_rootedRegularTree`)**: vertices of $\mathbb{T}_m$ are finite words `List (Fin m)` rooted
   at `[]`, with $m$ children `v ++ [i]` (`i : Fin m`) per vertex and simple-graph tree structure
   `(rootedRegularTree m).IsTree`.
2. **Technology states and Tychonoff configuration space (`TechState`)**: the two-state alphabet
   `{B, R}` equipped with discrete topology, discrete Borel measurable space, and equivalences with
   `Bool`, inducing compact Hausdorff Borel product structure on `List (Fin m) → TechState`.
3. **Product i.i.d. laws and weak convergence (`techBernoulli`, `iidTreeMeasure`, `iidTreeLaw`,
   `continuous_iidTreeLaw`, `tendsto_iidTreeLaw_iff`)**: Bernoulli single-site laws, infinite
   product laws on $\mathbb{T}_m$, finite-cylinder marginal formulas, i.i.d. pushforward
   characterization, Stone-Weierstrass continuity of `π ↦ iidTreeLaw m π`, and the two-way
   characterization of distributional convergence of `iidTreeLaw m (π_seq t)`.
4. **Absolute majority update step and process specification (`techStateSuccessCount`,
   `absMajorityStep`, `IsAbsMajorityProcess`, `exists_isAbsMajorityProcess`, `processProbB`,
   `processJointLaw`)**: tie-breaking absolute majority update rule, stochastic process axioms on
   an arbitrary probability space, canonical existence for all parameters `(m, pB, pR, π₀)`, and
   root marginal probability and joint configuration law observables.

## Main declarations

- `treeRoot`, `treeChild`, `treeChildren`, `rootedRegularTree`, `isTree_rootedRegularTree`
- `TechState`, `TechState.equivBool`, `TechState.measurableEquivBool`, `TechState.homeomorphBool`
- `techBernoulli`, `iidTreeMeasure`, `iidTreeLaw`, `iidTreeMeasure_real_cylinder`,
  `iidTreeMeasure_real_cylinder_eq_pow`, `map_eq_iidTreeMeasure_of_iIndepFun`
- `continuous_iidTreeLaw`, `tendsto_eval_eq_B_of_tendsto_probabilityMeasure`,
  `iidTreeLaw_injective`, `tendsto_iidTreeLaw_iff`
- `techStateSuccessCount`, `absMajorityStep`, `IsAbsMajorityProcess`,
  `exists_isAbsMajorityProcess`, `processProbB`, `processJointLaw`

## Source correspondence

Corresponds to `Fourth_draft.tex` (`arXiv:2405.12418v1`):
- `subsec:overview` (Section 1.1, line 84): `treeRoot`, `treeChild`, `treeChildren`,
  `rootedRegularTree`, `isTree_rootedRegularTree`, `TechState`.
- `subsec:abs_maj`, `abs_maj_rule`, `initial` (Section 1.2, lines 97–115):
  `techStateSuccessCount`, `absMajorityStep`, `IsAbsMajorityProcess`,
  `exists_isAbsMajorityProcess`, `processProbB`, `processJointLaw`.
- `thm:main_general`, `gen:2`, `time_t`, `limit_pi`, `subsec:part_1_general`,
  `subsec:part_2_general`, `lem:1_eq_1` (Sections 1.3, 2.1, and 2.2, lines 119–131, 241–262):
  `techBernoulli`, `iidTreeMeasure`, `iidTreeLaw`, `map_eval_iidTreeMeasure`,
  `iidTreeMeasure_real_cylinder`, `iidTreeMeasure_real_cylinder_eq_pow`,
  `map_eq_iidTreeMeasure_of_iIndepFun`, `continuous_iidTreeLaw`,
  `tendsto_eval_eq_B_of_tendsto_probabilityMeasure`, `iidTreeLaw_injective`,
  `tendsto_iidTreeLaw_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open MeasureTheory Filter BoundedContinuousFunction ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Rooted $m$-regular tree $\mathbb{T}_m$ -/

section Tree

/-- The root vertex `[]` of the rooted $m$-regular tree $\mathbb{T}_m$ with vertex type
`List (Fin m)`. -/
def treeRoot (m : ℕ) : List (Fin m) := []

lemma treeRoot_def (m : ℕ) : treeRoot m = [] := rfl

@[simp, grind =]
lemma treeRoot_eq (m : ℕ) : treeRoot m = [] := rfl

/-- The `i`-th child `v ++ [i]` of vertex `v` in the rooted $m$-regular tree $\mathbb{T}_m$. -/
def treeChild {m : ℕ} (v : List (Fin m)) (i : Fin m) : List (Fin m) := v ++ [i]

lemma treeChild_def {m : ℕ} (v : List (Fin m)) (i : Fin m) : treeChild v i = v ++ [i] := rfl

@[simp, grind =]
lemma length_treeChild {m : ℕ} (v : List (Fin m)) (i : Fin m) :
    (treeChild v i).length = v.length + 1 := by
  simp [treeChild_def]

@[simp, grind =]
lemma dropLast_treeChild {m : ℕ} (v : List (Fin m)) (i : Fin m) :
    (treeChild v i).dropLast = v := by
  simp [treeChild_def]

@[simp, grind =]
lemma treeChild_eq_treeChild_iff {m : ℕ} {u v : List (Fin m)} {i j : Fin m} :
    treeChild u i = treeChild v j ↔ u = v ∧ i = j := by
  constructor
  · intro h
    have hu : u = v := by simpa [dropLast_treeChild] using congrArg List.dropLast h
    subst hu
    simpa [treeChild_def] using h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Fixing a parent vertex `v`, the child map `treeChild v : Fin m → List (Fin m)` is injective. -/
theorem treeChild_injective {m : ℕ} (v : List (Fin m)) :
    Function.Injective (treeChild v) :=
  fun _ _ h ↦ (treeChild_eq_treeChild_iff.mp h).2

/-- The uncurried child map `(v, i) ↦ treeChild v i` is jointly injective in both parent and child
index. -/
theorem uncurry_treeChild_injective (m : ℕ) :
    Function.Injective (Function.uncurry (treeChild (m := m))) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  obtain ⟨rfl, rfl⟩ := treeChild_eq_treeChild_iff.mp h
  rfl

@[simp]
lemma treeChild_ne_nil {m : ℕ} (v : List (Fin m)) (i : Fin m) :
    treeChild v i ≠ [] := by
  simp [treeChild_def]

/-- No child vertex equals the root of $\mathbb{T}_m$. -/
theorem treeChild_ne_root {m : ℕ} (v : List (Fin m)) (i : Fin m) :
    treeChild v i ≠ treeRoot m := by
  simp

/-- The finite set of all $m$ children of vertex `v` in $\mathbb{T}_m$. -/
def treeChildren {m : ℕ} (v : List (Fin m)) : Finset (List (Fin m)) :=
  Finset.univ.image (treeChild v)

lemma treeChildren_def {m : ℕ} (v : List (Fin m)) :
    treeChildren v = Finset.univ.image (treeChild v) := rfl

@[simp, grind =]
lemma mem_treeChildren_iff {m : ℕ} {v w : List (Fin m)} :
    w ∈ treeChildren v ↔ ∃ i : Fin m, w = treeChild v i := by
  simp [treeChildren_def, eq_comm]

lemma treeChild_mem_treeChildren {m : ℕ} (v : List (Fin m)) (i : Fin m) :
    treeChild v i ∈ treeChildren v :=
  mem_treeChildren_iff.mpr ⟨i, rfl⟩

@[simp, grind =]
lemma card_treeChildren {m : ℕ} (v : List (Fin m)) :
    (treeChildren v).card = m := by
  rw [treeChildren_def, Finset.card_image_of_injective _ (treeChild_injective v),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct vertices in $\mathbb{T}_m$ have disjoint child sets. -/
theorem disjoint_treeChildren_of_ne {m : ℕ} {u v : List (Fin m)} (h : u ≠ v) :
    Disjoint (treeChildren u) (treeChildren v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases mem_treeChildren_iff.mp hwu with ⟨i, rfl⟩
  rcases mem_treeChildren_iff.mp hwv with ⟨j, hj⟩
  exact h (treeChild_eq_treeChild_iff.mp hj).1

/-- The undirected simple graph underlying the infinite rooted $m$-regular tree $\mathbb{T}_m$, in
which two words in `List (Fin m)` are adjacent if and only if one is a child of the other. -/
def rootedRegularTree (m : ℕ) : SimpleGraph (List (Fin m)) where
  Adj u w := (∃ i : Fin m, w = treeChild u i) ∨ (∃ i : Fin m, u = treeChild w i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    · have hlen := congrArg List.length hi
      simp at hlen⟩

@[simp, grind =]
lemma adj_rootedRegularTree_iff {m : ℕ} {u w : List (Fin m)} :
    (rootedRegularTree m).Adj u w ↔
      (∃ i : Fin m, w = treeChild u i) ∨ (∃ i : Fin m, u = treeChild w i) :=
  Iff.rfl

private lemma dropLast_eq_of_adj_of_length_le {m : ℕ} {w u : List (Fin m)}
    (hadj : (rootedRegularTree m).Adj w u) (hlen : u.length ≤ w.length) :
    u = w.dropLast := by
  rcases adj_rootedRegularTree_iff.mp hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp at hlen
  · simp

private lemma reachable_root_rootedRegularTree {m : ℕ} (v : List (Fin m)) :
    (rootedRegularTree m).Reachable [] v := by
  induction v using List.reverseRecOn with
  | nil => exact SimpleGraph.Reachable.refl []
  | append_singleton u i ih =>
    exact ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨i, rfl⟩))

private lemma first_mem_edges_of_adj_max {m : ℕ} {w u₁ : List (Fin m)}
    (h₁ : (rootedRegularTree m).Adj w u₁) (q : (rootedRegularTree m).Walk u₁ w)
    (hmax : ∀ x ∈ w :: q.support, x.length ≤ w.length) :
    s(w, u₁) ∈ q.edges := by
  have hrev_mem : ∀ x ∈ q.reverse.support, x ∈ w :: q.support := fun x hx ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact List.mem_cons_of_mem w hx
  generalize hqr : q.reverse = qr at hrev_mem
  cases qr with
  | nil => exact absurd rfl h₁.ne
  | @cons _ u₂ _ h₂ r =>
    have hu₁ : u₁ = w.dropLast :=
      dropLast_eq_of_adj_of_length_le h₁ (hmax u₁ (List.mem_cons_of_mem w q.start_mem_support))
    have hu₂ : u₂ = w.dropLast :=
      dropLast_eq_of_adj_of_length_le h₂
        (hmax u₂ (hrev_mem u₂ (List.mem_cons_of_mem w r.start_mem_support)))
    have hedge : s(w, u₂) ∈ q.reverse.edges := by simp [hqr]
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, ← hu₁.trans hu₂.symm] at hedge
    exact hedge

/-- For every branching factor `m : ℕ`, `rootedRegularTree m` is a tree (connected and acyclic). -/
theorem isTree_rootedRegularTree (m : ℕ) : (rootedRegularTree m).IsTree where
  connected :=
    (rootedRegularTree m).connected_iff_exists_forall_reachable.mpr
      ⟨[], reachable_root_rootedRegularTree⟩
  isAcyclic := by
    intro v₀ p hp
    classical
    obtain ⟨w, hw_fin, hw_max⟩ :=
      Finset.exists_max_image p.support.toFinset List.length
        ⟨v₀, List.mem_toFinset.mpr p.start_mem_support⟩
    have hw : w ∈ p.support := List.mem_toFinset.mp hw_fin
    let c : (rootedRegularTree m).Walk w w := p.rotate w hw
    have hc : c.IsCycle := hp.rotate hw
    have hc_max : ∀ x ∈ c.support, x.length ≤ w.length := fun x hx ↦
      hw_max x (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff p w hw).mp hx))
    cases h_eq : c with
    | nil => exact hc.ne_nil h_eq
    | @cons _ u₁ _ h₁ q =>
      rw [h_eq] at hc hc_max
      exact (List.nodup_cons.mp hc.edges_nodup).1 (first_mem_edges_of_adj_max h₁ q hc_max)

end Tree

/-! ### 2. Technology states `{B, R}` and Tychonoff configuration space -/

/-- The two available technology states (colours) `B` and `R` adopted by agents on
$\mathbb{T}_m$. -/
inductive TechState : Type
  /-- Technology state `B`. -/
  | B
  /-- Technology state `R`. -/
  | R
  deriving DecidableEq

/-- Default technology state `B`. -/
instance instInhabitedTechState : Inhabited TechState := ⟨.B⟩

/-- Enumeration of `TechState` by `{.B, .R}`. -/
instance instFintypeTechState : Fintype TechState where
  elems := {.B, .R}
  complete s := by cases s <;> simp

@[simp, grind =]
lemma card_techState : Fintype.card TechState = 2 := rfl

/-- Discrete topology on `TechState`. -/
instance instTopologicalSpaceTechState : TopologicalSpace TechState := ⊥

/-- `TechState` carries the discrete topology. -/
instance instDiscreteTopologyTechState : DiscreteTopology TechState := ⟨rfl⟩

/-- `TechState` is a compact space. -/
instance instCompactSpaceTechState : CompactSpace TechState := inferInstance

/-- `TechState` is a Hausdorff (`T2`) space. -/
instance instT2SpaceTechState : T2Space TechState := inferInstance

/-- `TechState` is second-countable. -/
instance instSecondCountableTopologyTechState : SecondCountableTopology TechState := inferInstance

/-- Discrete measurable space on `TechState`. -/
instance instMeasurableSpaceTechState : MeasurableSpace TechState := ⊤

/-- Every subset of `TechState` is measurable. -/
instance instDiscreteMeasurableSpaceTechState : DiscreteMeasurableSpace TechState :=
  ⟨fun _ ↦ trivial⟩

/-- The discrete measurable structure on `TechState` coincides with its Borel $\sigma$-algebra. -/
instance instBorelSpaceTechState : BorelSpace TechState := inferInstance

/-- Singletons in `TechState` are measurable. -/
instance instMeasurableSingletonClassTechState : MeasurableSingletonClass TechState :=
  inferInstance

/-- Encode `TechState` as `Bool` (`B ↦ true`, `R ↦ false`). -/
def TechState.toBool : TechState → Bool
  | .B => true
  | .R => false

lemma TechState.toBool_def (s : TechState) :
    s.toBool = match s with | .B => true | .R => false := rfl

@[simp, grind =] lemma TechState.toBool_B : TechState.B.toBool = true := rfl
@[simp, grind =] lemma TechState.toBool_R : TechState.R.toBool = false := rfl

/-- Decode `Bool` into `TechState` (`true ↦ B`, `false ↦ R`). -/
def TechState.ofBool : Bool → TechState
  | true => .B
  | false => .R

lemma TechState.ofBool_def (b : Bool) :
    TechState.ofBool b = match b with | true => .B | false => .R := rfl

@[simp, grind =] lemma TechState.ofBool_true : TechState.ofBool true = .B := rfl
@[simp, grind =] lemma TechState.ofBool_false : TechState.ofBool false = .R := rfl

@[simp, grind =] lemma TechState.ofBool_toBool (s : TechState) : TechState.ofBool s.toBool = s := by
  cases s <;> rfl

@[simp, grind =] lemma TechState.toBool_ofBool (b : Bool) : (TechState.ofBool b).toBool = b := by
  cases b <;> rfl

/-- Canonical bijection between `TechState` and `Bool` (`B ↔ true`, `R ↔ false`). -/
def TechState.equivBool : TechState ≃ Bool where
  toFun := TechState.toBool
  invFun := TechState.ofBool
  left_inv := TechState.ofBool_toBool
  right_inv := TechState.toBool_ofBool

lemma TechState.equivBool_def :
    TechState.equivBool = ⟨TechState.toBool, TechState.ofBool,
      TechState.ofBool_toBool, TechState.toBool_ofBool⟩ := rfl

@[simp, grind =]
lemma TechState.equivBool_apply (s : TechState) : TechState.equivBool s = s.toBool := rfl

@[simp, grind =]
lemma TechState.equivBool_symm_apply (b : Bool) :
    TechState.equivBool.symm b = TechState.ofBool b := rfl

/-- Canonical measurable equivalence between `TechState` and `Bool`. -/
def TechState.measurableEquivBool : TechState ≃ᵐ Bool where
  toEquiv := TechState.equivBool
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

lemma TechState.measurableEquivBool_def :
    TechState.measurableEquivBool =
      ⟨TechState.equivBool, Measurable.of_discrete, Measurable.of_discrete⟩ := rfl

@[simp, grind =]
lemma TechState.measurableEquivBool_apply (s : TechState) :
    TechState.measurableEquivBool s = s.toBool := rfl

@[simp, grind =]
lemma TechState.measurableEquivBool_symm_apply (b : Bool) :
    TechState.measurableEquivBool.symm b = TechState.ofBool b := rfl

/-- Canonical homeomorphism between discrete `TechState` and `Bool`. -/
def TechState.homeomorphBool : TechState ≃ₜ Bool where
  toEquiv := TechState.equivBool
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

lemma TechState.homeomorphBool_def :
    TechState.homeomorphBool =
      ⟨TechState.equivBool, continuous_of_discreteTopology, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
lemma TechState.homeomorphBool_apply (s : TechState) :
    TechState.homeomorphBool s = s.toBool := rfl

@[simp, grind =]
lemma TechState.homeomorphBool_symm_apply (b : Bool) :
    TechState.homeomorphBool.symm b = TechState.ofBool b := rfl

/-- Every technology state equals either `B` or `R`. -/
theorem TechState.eq_B_or_eq_R (s : TechState) : s = .B ∨ s = .R := by cases s <;> simp

@[simp] lemma TechState.ne_B_iff {s : TechState} : s ≠ .B ↔ s = .R := by cases s <;> simp
@[simp] lemma TechState.ne_R_iff {s : TechState} : s ≠ .R ↔ s = .B := by cases s <;> simp

/-- For every branching factor `m : ℕ`, the product $\sigma$-algebra on the configuration space
`List (Fin m) → TechState` coincides with the Borel $\sigma$-algebra of its Tychonoff product
topology. -/
theorem borel_pi_techState (m : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (List (Fin m) → TechState)) =
      borel (List (Fin m) → TechState) :=
  (Pi.borelSpace (ι := List (Fin m)) (X := fun _ ↦ TechState)).measurable_eq

/-! ### 3. Product i.i.d. law `iidTreeLaw` and distributional convergence -/

section ProductLaw

/-- Single-site Bernoulli probability measure on `TechState` assigning probability `π` to `B` and
`1 - π` to `R`. -/
noncomputable def techBernoulli (π : unitInterval) : Measure TechState :=
  (bernoulliMeasure true false π).map TechState.equivBool.symm

lemma techBernoulli_def (π : unitInterval) :
    techBernoulli π = (bernoulliMeasure true false π).map TechState.equivBool.symm := rfl

/-- `techBernoulli π` coincides with `bernoulliMeasure TechState.B TechState.R π`. -/
theorem techBernoulli_eq_bernoulliMeasure (π : unitInterval) :
    techBernoulli π = bernoulliMeasure TechState.B TechState.R π := by
  simp [techBernoulli_def]

/-- `techBernoulli π` is a probability measure on `TechState`. -/
instance instIsProbabilityMeasureTechBernoulli (π : unitInterval) :
    IsProbabilityMeasure (techBernoulli π) := by
  rw [techBernoulli_eq_bernoulliMeasure]
  infer_instance

@[grind =]
lemma techBernoulli_real_singleton (π : unitInterval) (s : TechState) :
    (techBernoulli π).real {s} = if s = .B then (π : ℝ) else 1 - (π : ℝ) := by
  rw [techBernoulli_eq_bernoulliMeasure]
  cases s <;> simp

@[simp, grind =]
lemma techBernoulli_real_singleton_B (π : unitInterval) :
    (techBernoulli π).real {.B} = (π : ℝ) :=
  techBernoulli_real_singleton π .B

@[simp, grind =]
lemma techBernoulli_real_singleton_R (π : unitInterval) :
    (techBernoulli π).real {.R} = 1 - (π : ℝ) :=
  techBernoulli_real_singleton π .R

@[simp]
lemma techBernoulli_real_singleton_ite (π : unitInterval) (p : Prop) [Decidable p]
    (s₁ s₂ : TechState) :
    (techBernoulli π).real {if p then s₁ else s₂} =
      if p then (techBernoulli π).real {s₁} else (techBernoulli π).real {s₂} := by
  split_ifs <;> rfl

/-- Any probability measure on `TechState` assigning mass `π` to `{.B}` equals
`techBernoulli π`. -/
theorem eq_techBernoulli_of_real_singleton_B {μ : Measure TechState} [IsProbabilityMeasure μ]
    {π : unitInterval} (hB : μ.real {.B} = (π : ℝ)) :
    μ = techBernoulli π := by
  rw [techBernoulli_eq_bernoulliMeasure]
  have hB_enn : μ {.B} = (unitInterval.toNNReal π : ℝ≥0∞) := by
    rw [← ofReal_measureReal, hB, ENNReal.ofReal_eq_coe_nnreal π.2.1]; rfl
  have hR : μ.real {.R} = 1 - (π : ℝ) := by
    have hcompl : ({.B} : Set TechState)ᶜ = {.R} := by ext s; cases s <;> simp
    have hsum := probReal_add_probReal_compl (μ := μ) (measurableSet_singleton .B)
    rw [hcompl, hB] at hsum; linarith
  have hR_enn : μ {.R} = (unitInterval.toNNReal (unitInterval.symm π) : ℝ≥0∞) := by
    have h1 : 0 ≤ 1 - (π : ℝ) := unitInterval.one_sub_nonneg π
    rw [← ofReal_measureReal, hR, ENNReal.ofReal_eq_coe_nnreal h1]; rfl
  refine eq_bernoulliMeasure (fun s _ hb hr ↦ ?_) (fun s _ hb hr ↦ ?_)
    (fun s _ hb hr ↦ ?_) (fun s _ hb hr ↦ ?_)
  · have hs : s = Set.univ := by ext z; cases z <;> simp [hb, hr]
    simp [hs]
  · have hs : s = {.B} := by ext z; cases z <;> simp [hb, hr]
    simpa [hs] using hB_enn
  · have hs : s = {.R} := by ext z; cases z <;> simp [hb, hr]
    simpa [hs] using hR_enn
  · have hs : s = ∅ := by ext z; cases z <;> simp [hb, hr]
    simp [hs]

/-- Infinite product measure on the configuration space `List (Fin m) → TechState` under which
vertices independently take state `B` with probability `π` and `R` with probability `1 - π`. -/
noncomputable def iidTreeMeasure (m : ℕ) (π : unitInterval) :
    Measure (List (Fin m) → TechState) :=
  Measure.infinitePi (fun _ ↦ techBernoulli π)

lemma iidTreeMeasure_def (m : ℕ) (π : unitInterval) :
    iidTreeMeasure m π = Measure.infinitePi (fun _ ↦ techBernoulli π) := rfl

/-- `iidTreeMeasure m π` is a probability measure. -/
instance instIsProbabilityMeasureIidTreeMeasure (m : ℕ) (π : unitInterval) :
    IsProbabilityMeasure (iidTreeMeasure m π) := by
  rw [iidTreeMeasure_def]; infer_instance

/-- Bundled `ProbabilityMeasure` of the i.i.d. configuration law on $\mathbb{T}_m$ with parameter
`π : unitInterval`. -/
noncomputable def iidTreeLaw (m : ℕ) (π : unitInterval) :
    ProbabilityMeasure (List (Fin m) → TechState) :=
  ⟨iidTreeMeasure m π, inferInstance⟩

lemma iidTreeLaw_def (m : ℕ) (π : unitInterval) :
    iidTreeLaw m π = ⟨iidTreeMeasure m π, inferInstance⟩ := rfl

@[simp, grind =]
lemma coe_iidTreeLaw (m : ℕ) (π : unitInterval) :
    ((iidTreeLaw m π : ProbabilityMeasure (List (Fin m) → TechState)) :
      Measure (List (Fin m) → TechState)) = iidTreeMeasure m π := rfl

/-- Coordinate evaluations on `List (Fin m) → TechState` are mutually independent under
`iidTreeMeasure m π`. -/
theorem iIndepFun_eval_iidTreeMeasure (m : ℕ) (π : unitInterval) :
    iIndepFun (fun (v : List (Fin m)) (η : List (Fin m) → TechState) ↦ η v)
      (iidTreeMeasure m π) := by
  rw [iidTreeMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ s ↦ s) (fun _ ↦ measurable_id)

/-- Single-vertex marginal of `iidTreeMeasure m π` at any vertex `v` is `techBernoulli π`. -/
theorem map_eval_iidTreeMeasure (m : ℕ) (π : unitInterval) (v : List (Fin m)) :
    (iidTreeMeasure m π).map (fun η ↦ η v) = techBernoulli π := by
  rw [iidTreeMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ ↦ techBernoulli π) v

/-- Restricting `iidTreeMeasure m π` to any finite vertex subset `S` yields the finite product
measure `Measure.pi (fun _ : S ↦ techBernoulli π)`. -/
theorem map_restrict_iidTreeMeasure (m : ℕ) (π : unitInterval) (S : Finset (List (Fin m))) :
    (iidTreeMeasure m π).map S.restrict = Measure.pi (fun _ : S ↦ techBernoulli π) := by
  rw [iidTreeMeasure_def]
  exact Measure.infinitePi_map_restrict (fun _ ↦ techBernoulli π)

lemma iidTreeMeasure_real_eval_eq (m : ℕ) (π : unitInterval) (v : List (Fin m)) (s : TechState) :
    (iidTreeMeasure m π).real {η | η v = s} = if s = .B then (π : ℝ) else 1 - (π : ℝ) := by
  have hpre : {η : List (Fin m) → TechState | η v = s} = (fun η ↦ η v) ⁻¹' {s} := rfl
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply v) (measurableSet_singleton s),
    map_eval_iidTreeMeasure, techBernoulli_real_singleton]

@[simp]
lemma iidTreeMeasure_real_eval_eq_B (m : ℕ) (π : unitInterval) (v : List (Fin m)) :
    (iidTreeMeasure m π).real {η | η v = .B} = (π : ℝ) := by
  simpa using iidTreeMeasure_real_eval_eq m π v .B

@[simp]
lemma iidTreeMeasure_real_eval_eq_R (m : ℕ) (π : unitInterval) (v : List (Fin m)) :
    (iidTreeMeasure m π).real {η | η v = .R} = 1 - (π : ℝ) := by
  simpa using iidTreeMeasure_real_eval_eq m π v .R

/-- Finite-cylinder product formula for `iidTreeMeasure m π`: for any finite subset `S` of vertices
and prescribed states `η₀ : S → TechState`, the probability of `{η | ∀ v : S, η v = η₀ v}` is the
product of the single-site weights over `v : S`. -/
theorem iidTreeMeasure_real_cylinder (m : ℕ) (π : unitInterval)
    (S : Finset (List (Fin m))) (η₀ : S → TechState) :
    (iidTreeMeasure m π).real {η | ∀ v : S, η v = η₀ v} =
      ∏ v : S, (if η₀ v = .B then (π : ℝ) else 1 - (π : ℝ)) := by
  have hset : {η : List (Fin m) → TechState | ∀ v : S, η v = η₀ v} =
      S.restrict ⁻¹' ({η₀} : Set (S → TechState)) := by
    ext η; simp [Set.mem_singleton_iff, funext_iff]
  have hmeas_sing : MeasurableSet ({η₀} : Set (S → TechState)) := measurableSet_singleton η₀
  rw [hset, ← map_measureReal_apply (Finset.measurable_restrict S) hmeas_sing,
    map_restrict_iidTreeMeasure]
  have hpi : (Measure.pi (fun _ : S ↦ techBernoulli π)) {η₀} =
      ∏ v : S, techBernoulli π {η₀ v} := by
    rw [← Set.univ_pi_singleton η₀, Measure.pi_pi]
  rw [measureReal_def, hpi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← measureReal_def, techBernoulli_real_singleton]

/-- Power form of the finite-cylinder marginal formula for `iidTreeMeasure m π`: if `k` vertices in
`S` are assigned `B` by `η₀` and the remaining `S.card - k` vertices are assigned `R`, the cylinder
probability equals `π ^ k * (1 - π) ^ (S.card - k)`. -/
theorem iidTreeMeasure_real_cylinder_eq_pow (m : ℕ) (π : unitInterval)
    (S : Finset (List (Fin m))) (η₀ : S → TechState) :
    (iidTreeMeasure m π).real {η | ∀ v : S, η v = η₀ v} =
      (π : ℝ) ^ (Finset.univ.filter (fun v : S ↦ η₀ v = .B)).card *
        (1 - (π : ℝ)) ^
          (S.card - (Finset.univ.filter (fun v : S ↦ η₀ v = .B)).card) := by
  rw [iidTreeMeasure_real_cylinder, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have hcard :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (p := fun v : S ↦ η₀ v = .B)
  have huniv : (Finset.univ : Finset S).card = S.card := Fintype.card_coe S
  omega

/-- If a family `C : List (Fin m) → Ω → TechState` of measurable random variables on a probability
space `(Ω, P)` is mutually independent and satisfies `P(C v = B) = π` at every vertex `v`, then its
joint configuration law equals `iidTreeMeasure m π`. -/
theorem map_eq_iidTreeMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} {π : unitInterval}
    {C : List (Fin m) → Ω → TechState} (hC : ∀ v, Measurable (C v)) (hindep : iIndepFun C P)
    (hprob : ∀ v, P.real {ω | C v ω = .B} = (π : ℝ)) :
    P.map (fun ω v ↦ C v ω) = iidTreeMeasure m π := by
  rw [hindep.map_fun_eq_infinitePi_map hC, iidTreeMeasure_def]
  congr 1; ext1 v
  refine eq_techBernoulli_of_real_singleton_B ?_
  rw [map_measureReal_apply (hC v) (measurableSet_singleton .B)]
  exact hprob v

end ProductLaw

/-! ### 3b. Weak convergence and Stone-Weierstrass continuity of `iidTreeLaw` -/

section WeakConvergence

/-- Subalgebra of continuous real-valued functions on `List (Fin m) → TechState` that depend on
only finitely many tree coordinates. -/
private noncomputable def cylinderSubalgebra (m : ℕ) :
    Subalgebra ℝ C(List (Fin m) → TechState, ℝ) where
  carrier := {g | ∃ (S : Finset (List (Fin m))) (g₀ : (S → TechState) → ℝ),
    ∀ η, g η = g₀ (S.restrict η)}
  algebraMap_mem' r := ⟨∅, fun _ ↦ r, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨S₁, g₁, hg₁⟩ ⟨S₂, g₂, hg₂⟩
    classical
    refine ⟨S₁ ∪ S₂, fun z ↦
      g₁ (fun v ↦ z ⟨v.1, Finset.mem_union_left S₂ v.2⟩) +
        g₂ (fun v ↦ z ⟨v.1, Finset.mem_union_right S₁ v.2⟩), fun η ↦ ?_⟩
    change f₁ η + f₂ η = _; rw [hg₁ η, hg₂ η]; rfl
  mul_mem' := by
    rintro f₁ f₂ ⟨S₁, g₁, hg₁⟩ ⟨S₂, g₂, hg₂⟩
    classical
    refine ⟨S₁ ∪ S₂, fun z ↦
      g₁ (fun v ↦ z ⟨v.1, Finset.mem_union_left S₂ v.2⟩) *
        g₂ (fun v ↦ z ⟨v.1, Finset.mem_union_right S₁ v.2⟩), fun η ↦ ?_⟩
    change f₁ η * f₂ η = _; rw [hg₁ η, hg₂ η]; rfl

private lemma separatesPoints_cylinderSubalgebra (m : ℕ) :
    (cylinderSubalgebra m).SeparatesPoints := by
  intro η₁ η₂ hne
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
  have hstep : Continuous (fun s : TechState ↦ if s = .B then (1 : ℝ) else 0) :=
    continuous_of_discreteTopology
  let f : C(List (Fin m) → TechState, ℝ) :=
    ⟨fun η ↦ if η v = .B then 1 else 0, hstep.comp (continuous_apply v)⟩
  have hf_mem : f ∈ cylinderSubalgebra m :=
    ⟨{v}, fun z ↦ if z ⟨v, Finset.mem_singleton_self v⟩ = .B then 1 else 0, fun _ ↦ rfl⟩
  refine ⟨f, ⟨f, hf_mem, rfl⟩, ?_⟩
  change (if η₁ v = .B then (1 : ℝ) else 0) ≠ (if η₂ v = .B then (1 : ℝ) else 0)
  cases h₁ : η₁ v <;> cases h₂ : η₂ v
  · exact absurd (h₁.trans h₂.symm) hv
  · norm_num
  · norm_num
  · exact absurd (h₁.trans h₂.symm) hv

private lemma continuous_finset_prod_weight {S : Type*} (t : Finset S) (z : S → TechState) :
    Continuous (fun π : unitInterval ↦
      ∏ v ∈ t, if z v = .B then (π : ℝ) else 1 - (π : ℝ)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    refine Continuous.mul ?_ ih
    by_cases hv : z a = .B
    · simp only [hv, ↓reduceIte]; exact continuous_subtype_val
    · simp only [hv, ↓reduceIte]; exact continuous_const.sub continuous_subtype_val

private lemma continuous_finset_sum_fun {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_integral_iidTreeMeasure_of_mem_cylinderSubalgebra {m : ℕ}
    {g : C(List (Fin m) → TechState, ℝ)} (hg : g ∈ cylinderSubalgebra m) :
    Continuous (fun π : unitInterval ↦ ∫ η, g η ∂iidTreeMeasure m π) := by
  rcases hg with ⟨S, g₀, hg₀⟩
  have heq : (fun π : unitInterval ↦ ∫ η, g η ∂iidTreeMeasure m π) =
      fun π : unitInterval ↦ ∑ z : S → TechState,
        (∏ v : S, if z v = .B then (π : ℝ) else 1 - (π : ℝ)) * g₀ z := by
    ext π
    have hfun : (fun η ↦ g η) = fun η ↦ g₀ (S.restrict η) := funext hg₀
    rw [hfun, iidTreeMeasure_def,
      integral_restrict_infinitePi _ (measurable_of_finite g₀).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h1 : (Measure.pi (fun _ : S ↦ techBernoulli π)) {z} =
        ∏ v : S, techBernoulli π {z v} := by
      rw [← Set.univ_pi_singleton z, Measure.pi_pi]
    rw [smul_eq_mul, measureReal_def, h1, ENNReal.toReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ techBernoulli_real_singleton π (z v)
  rw [heq]
  exact continuous_finset_sum_fun Finset.univ fun z _ ↦
    (continuous_finset_prod_weight Finset.univ z).mul continuous_const

/-- The map `π ↦ iidTreeLaw m π` from `unitInterval` to `ProbabilityMeasure (List (Fin m) →
TechState)` is continuous with respect to the topology of weak convergence of probability
measures. -/
theorem continuous_iidTreeLaw (m : ℕ) : Continuous (iidTreeLaw m) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  rw [Metric.continuous_iff]
  intro π₀ ε hε
  obtain ⟨g, hg_norm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (cylinderSubalgebra m) (separatesPoints_cylinderSubalgebra m) f (ε / 3) (by linarith)
  let gMap : C(List (Fin m) → TechState, ℝ) := g.1
  have hcont_g : Continuous (fun π : unitInterval ↦ ∫ η, gMap η ∂iidTreeMeasure m π) :=
    continuous_integral_iidTreeMeasure_of_mem_cylinderSubalgebra g.2
  obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuous_iff.mp hcont_g π₀ (ε / 3) (by linarith)
  have happrox : ∀ π : unitInterval,
      |(∫ η, gMap η ∂iidTreeMeasure m π) - ∫ η, f η ∂iidTreeMeasure m π| ≤ ‖gMap - f‖ := by
    intro π
    have hint_g : Integrable gMap (iidTreeMeasure m π) :=
      gMap.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace gMap)
    have hint_f : Integrable f (iidTreeMeasure m π) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    rw [← integral_sub hint_g hint_f]
    calc
      |∫ η, (gMap η - f η) ∂iidTreeMeasure m π|
          ≤ ∫ η, |gMap η - f η| ∂iidTreeMeasure m π := abs_integral_le_integral_abs
      _ ≤ ∫ _, ‖gMap - f‖ ∂iidTreeMeasure m π :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun η ↦ ContinuousMap.norm_coe_le_norm (gMap - f) η)
      _ = ‖gMap - f‖ := by simp
  refine ⟨δ, hδ, fun π hπ ↦ ?_⟩
  simp only [coe_iidTreeLaw, Real.dist_eq] at hδ_close ⊢
  let Ig_π := ∫ η, gMap η ∂iidTreeMeasure m π
  let Ig_₀ := ∫ η, gMap η ∂iidTreeMeasure m π₀
  let If_π := ∫ η, f η ∂iidTreeMeasure m π
  let If_₀ := ∫ η, f η ∂iidTreeMeasure m π₀
  have h1 : |Ig_π - If_π| ≤ ‖gMap - f‖ := happrox π
  have h2 : |Ig_₀ - If_₀| ≤ ‖gMap - f‖ := happrox π₀
  have h3 : |Ig_π - Ig_₀| < ε / 3 := hδ_close π hπ
  have htri : |If_π - If_₀| ≤ |If_π - Ig_π| + |Ig_π - Ig_₀| + |Ig_₀ - If_₀| := by
    calc
      |If_π - If_₀| = |(If_π - Ig_π) + (Ig_π - Ig_₀) + (Ig_₀ - If_₀)| := by ring_nf
      _ ≤ |If_π - Ig_π| + |Ig_π - Ig_₀| + |Ig_₀ - If_₀| := abs_add_three _ _ _
  have hsym : |If_π - Ig_π| = |Ig_π - If_π| := abs_sub_comm _ _
  change |If_π - If_₀| < ε
  change ‖gMap - f‖ < ε / 3 at hg_norm
  linarith

private lemma tendsto_real_clopen_of_tendsto_probabilityMeasure {m : ℕ}
    {μ : ℕ → ProbabilityMeasure (List (Fin m) → TechState)}
    {μ_lim : ProbabilityMeasure (List (Fin m) → TechState)}
    (hμ : Tendsto μ atTop (𝓝 μ_lim)) {E : Set (List (Fin m) → TechState)}
    (hE : IsClopen E) :
    Tendsto (fun t ↦ (μ t : Measure (List (Fin m) → TechState)).real E) atTop
      (𝓝 ((μ_lim : Measure (List (Fin m) → TechState)).real E)) := by
  have hcont : Continuous (E.indicator (1 : (List (Fin m) → TechState) → ℝ)) := by
    classical
    have heq : E.indicator (1 : (List (Fin m) → TechState) → ℝ) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ E.boolIndicator := by
      ext η
      by_cases hη : η ∈ E <;> simp [Set.boolIndicator, hη]
    rw [heq]
    exact continuous_of_discreteTopology.comp ((continuous_boolIndicator_iff_isClopen E).mpr hE)
  let indB : BoundedContinuousFunction (List (Fin m) → TechState) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨E.indicator 1, hcont⟩
  have hint : ∀ ν : ProbabilityMeasure (List (Fin m) → TechState),
      ∫ η, indB η ∂(ν : Measure (List (Fin m) → TechState)) =
        (ν : Measure (List (Fin m) → TechState)).real E :=
    fun _ ↦ integral_indicator_one hE.isOpen.measurableSet
  simpa only [hint] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ indB

/-- Weak convergence of probability measures `μ t → μ_lim` on `List (Fin m) → TechState` implies
convergence of the single-vertex state-`B` probabilities `(μ t).real {η | η v = .B}` at every
vertex `v`. -/
theorem tendsto_eval_eq_B_of_tendsto_probabilityMeasure {m : ℕ}
    {μ : ℕ → ProbabilityMeasure (List (Fin m) → TechState)}
    {μ_lim : ProbabilityMeasure (List (Fin m) → TechState)}
    (hμ : Tendsto μ atTop (𝓝 μ_lim)) (v : List (Fin m)) :
    Tendsto (fun t ↦ (μ t : Measure (List (Fin m) → TechState)).real {η | η v = .B}) atTop
      (𝓝 ((μ_lim : Measure (List (Fin m) → TechState)).real {η | η v = .B})) :=
  tendsto_real_clopen_of_tendsto_probabilityMeasure hμ
    ((isClopen_discrete ({.B} : Set TechState)).preimage (continuous_apply v))

/-- The parameter-to-law map `iidTreeLaw m : unitInterval → ProbabilityMeasure (List (Fin m) →
TechState)` is injective for every `m : ℕ`. -/
theorem iidTreeLaw_injective (m : ℕ) : Function.Injective (iidTreeLaw m) := by
  intro π₁ π₂ h
  have hm : iidTreeMeasure m π₁ = iidTreeMeasure m π₂ := congrArg Subtype.val h
  ext
  simpa using congrArg (fun μ : Measure (List (Fin m) → TechState) ↦
    μ.real {η | η (treeRoot m) = .B}) hm

/-- Sharp equivalence for distributional convergence of i.i.d. laws on $\mathbb{T}_m$: a sequence
`iidTreeLaw m (π_seq t)` converges weakly to `ν` as `t → ∞` if and only if there exists
`π : unitInterval` such that `π_seq t → π` in `ℝ` and `ν = iidTreeLaw m π`. -/
theorem tendsto_iidTreeLaw_iff (m : ℕ) (π_seq : ℕ → unitInterval)
    (ν : ProbabilityMeasure (List (Fin m) → TechState)) :
    Tendsto (fun t ↦ iidTreeLaw m (π_seq t)) atTop (𝓝 ν) ↔
      ∃ π : unitInterval,
        Tendsto (fun t ↦ (π_seq t : ℝ)) atTop (𝓝 (π : ℝ)) ∧ ν = iidTreeLaw m π := by
  constructor
  · intro h
    let p_lim : ℝ := (ν : Measure (List (Fin m) → TechState)).real {η | η (treeRoot m) = .B}
    let π : unitInterval := ⟨p_lim, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    have hπ_real : Tendsto (fun t ↦ (π_seq t : ℝ)) atTop (𝓝 (π : ℝ)) := by
      simpa [π, p_lim] using tendsto_eval_eq_B_of_tendsto_probabilityMeasure h (treeRoot m)
    have hπ : Tendsto π_seq atTop (𝓝 π) := tendsto_subtype_rng.mpr hπ_real
    have hlaw : Tendsto (fun t ↦ iidTreeLaw m (π_seq t)) atTop (𝓝 (iidTreeLaw m π)) :=
      ((continuous_iidTreeLaw m).tendsto π).comp hπ
    refine ⟨π, hπ_real, ProbabilityMeasure.toMeasure_injective ?_⟩
    rw [coe_iidTreeLaw, iidTreeMeasure_def]
    refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
    have hclopen : IsClopen (Set.pi (s : Set (List (Fin m))) t) := by
      rw [Set.pi_def]
      exact isClopen_biInter_finset fun v _ ↦
        (isClopen_discrete (t v)).preimage (continuous_apply v)
    have hreal_eq : (ν : Measure (List (Fin m) → TechState)).real (Set.pi s t) =
        (iidTreeMeasure m π).real (Set.pi s t) :=
      tendsto_nhds_unique (tendsto_real_clopen_of_tendsto_probabilityMeasure h hclopen)
        (tendsto_real_clopen_of_tendsto_probabilityMeasure hlaw hclopen)
    have henn_eq : (ν : Measure (List (Fin m) → TechState)) (Set.pi s t) =
        iidTreeMeasure m π (Set.pi s t) := by
      rw [← ofReal_measureReal, ← ofReal_measureReal (μ := iidTreeMeasure m π), hreal_eq]
    rw [henn_eq, iidTreeMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  · rintro ⟨π, hπ_real, rfl⟩
    exact ((continuous_iidTreeLaw m).tendsto π).comp (tendsto_subtype_rng.mpr hπ_real)

end WeakConvergence

/-! ### 4. Absolute majority update step and stochastic process specification -/

section Process

/-- Number of successful experiments among the $m$ children whose current technology state is `s`,
given child state tuple `c : Fin m → TechState` and child experiment outcomes `x : Fin m → ℕ`. -/
def techStateSuccessCount {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ) (s : TechState) : ℕ :=
  ∑ i : Fin m, if c i = s then x i else 0

lemma techStateSuccessCount_def {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ) (s : TechState) :
    techStateSuccessCount c x s = ∑ i : Fin m, if c i = s then x i else 0 := rfl

@[simp, grind =] lemma techStateSuccessCount_zero {m : ℕ} (c : Fin m → TechState) (s : TechState) :
    techStateSuccessCount c 0 s = 0 := by simp [techStateSuccessCount_def]

@[simp, grind =]
lemma techStateSuccessCount_const_zero {m : ℕ} (c : Fin m → TechState) (s : TechState) :
    techStateSuccessCount c (fun _ ↦ 0) s = 0 := by simp [techStateSuccessCount_def]

@[simp, grind =]
lemma techStateSuccessCount_empty (c : Fin 0 → TechState) (x : Fin 0 → ℕ) (s : TechState) :
    techStateSuccessCount c x s = 0 := by simp [techStateSuccessCount_def]

@[simp]
lemma techStateSuccessCount_const_state {m : ℕ} (s₀ : TechState) (x : Fin m → ℕ) (s : TechState) :
    techStateSuccessCount (fun _ ↦ s₀) x s = if s₀ = s then ∑ i : Fin m, x i else 0 := by
  by_cases h : s₀ = s <;> simp [techStateSuccessCount_def, h]

lemma techStateSuccessCount_eq_sum_filter {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ)
    (s : TechState) :
    techStateSuccessCount c x s = ∑ i ∈ Finset.univ.filter (fun i ↦ c i = s), x i := by
  rw [techStateSuccessCount_def, Finset.sum_filter]

lemma techStateSuccessCount_B_add_R {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ) :
    techStateSuccessCount c x .B + techStateSuccessCount c x .R = ∑ i : Fin m, x i := by
  rw [techStateSuccessCount_def, techStateSuccessCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases c i <;> simp

/-- Deterministic step function implementing one epoch of the absolute majority update rule:
given child states `c : Fin m → TechState`, child experiment outcomes `x : Fin m → ℕ`, and tie-break
indicator `y : ℕ`, returns `B` when `B`-successes strictly exceed `R`-successes or when they are
equal and `y = 1`, and returns `R` otherwise. -/
def absMajorityStep {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ) (y : ℕ) : TechState :=
  if techStateSuccessCount c x .R < techStateSuccessCount c x .B then .B
  else if techStateSuccessCount c x .B = techStateSuccessCount c x .R ∧ y = 1 then .B
  else .R

lemma absMajorityStep_def {m : ℕ} (c : Fin m → TechState) (x : Fin m → ℕ) (y : ℕ) :
    absMajorityStep c x y =
      if techStateSuccessCount c x .R < techStateSuccessCount c x .B then .B
      else if techStateSuccessCount c x .B = techStateSuccessCount c x .R ∧ y = 1 then .B
      else .R := rfl

@[simp, grind =]
lemma absMajorityStep_eq_B_iff {m : ℕ} {c : Fin m → TechState} {x : Fin m → ℕ} {y : ℕ} :
    absMajorityStep c x y = .B ↔
      techStateSuccessCount c x .R < techStateSuccessCount c x .B ∨
        (techStateSuccessCount c x .B = techStateSuccessCount c x .R ∧ y = 1) := by
  rw [absMajorityStep_def]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · simp [h₁, h₂]

@[simp, grind =]
lemma absMajorityStep_eq_R_iff {m : ℕ} {c : Fin m → TechState} {x : Fin m → ℕ} {y : ℕ} :
    absMajorityStep c x y = .R ↔
      techStateSuccessCount c x .B < techStateSuccessCount c x .R ∨
        (techStateSuccessCount c x .B = techStateSuccessCount c x .R ∧ y ≠ 1) := by
  rw [← TechState.ne_B_iff, ne_eq, absMajorityStep_eq_B_iff]
  omega

lemma measurable_techStateSuccessCount {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {c : Fin m → Ω → TechState} {x : Fin m → Ω → ℕ}
    (hc : ∀ i, Measurable (c i)) (hx : ∀ i, Measurable (x i)) (s : TechState) :
    Measurable (fun ω ↦ techStateSuccessCount (fun i ↦ c i ω) (fun i ↦ x i ω) s) := by
  simp only [techStateSuccessCount_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (hc i) measurable_const) (hx i) measurable_const

/-- `absMajorityStep` is measurable on the product space `(Fin m → TechState) × (Fin m → ℕ) × ℕ`. -/
theorem measurable_absMajorityStep {m : ℕ} :
    Measurable (fun p : (Fin m → TechState) × (Fin m → ℕ) × ℕ ↦
      absMajorityStep p.1 p.2.1 p.2.2) := by
  have hc : ∀ i : Fin m, Measurable (fun p : (Fin m → TechState) × (Fin m → ℕ) × ℕ ↦ p.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hx : ∀ i : Fin m, Measurable (fun p : (Fin m → TechState) × (Fin m → ℕ) × ℕ ↦ p.2.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hy : Measurable (fun p : (Fin m → TechState) × (Fin m → ℕ) × ℕ ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hB := measurable_techStateSuccessCount hc hx .B
  have hR := measurable_techStateSuccessCount hc hx .R
  simp only [absMajorityStep_def]
  refine Measurable.ite (measurableSet_lt hR hB) measurable_const
    (Measurable.ite ((measurableSet_eq_fun hB hR).inter (measurableSet_eq_fun hy measurable_const))
      measurable_const measurable_const)

lemma measurable_absMajorityStep_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {c : Fin m → Ω → TechState} {x : Fin m → Ω → ℕ} {y : Ω → ℕ}
    (hc : ∀ i, Measurable (c i)) (hx : ∀ i, Measurable (x i)) (hy : Measurable y) :
    Measurable (fun ω ↦ absMajorityStep (fun i ↦ c i ω) (fun i ↦ x i ω) (y ω)) :=
  measurable_absMajorityStep.comp
    ((Measurable.of_eval hc).prodMk ((Measurable.of_eval hx).prodMk hy))

/-- Stochastic specification of the social learning process on the rooted $m$-regular tree
$\mathbb{T}_m$ under the absolute majority update policy with success probabilities `pB`, `pR` and
initial state-`B` probability `π₀`. -/
structure IsAbsMajorityProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (pB pR π₀ : unitInterval)
    (C : ℕ → List (Fin m) → Ω → TechState) (X Y : ℕ → List (Fin m) → Ω → ℕ) : Prop where
  /-- Each state random variable `C t v` is measurable. -/
  measurable_C : ∀ t v, Measurable (C t v)
  /-- Each experiment-outcome random variable `X t v` is measurable. -/
  measurable_X : ∀ t v, Measurable (X t v)
  /-- Each fair-coin tie-breaker random variable `Y t v` is measurable. -/
  measurable_Y : ∀ t v, Measurable (Y t v)
  /-- Experiment outcomes `X t v` take values in `{0, 1}`. -/
  X_mem_zero_one : ∀ t v ω, X t v ω = 0 ∨ X t v ω = 1
  /-- Tie-breaker outcomes `Y t v` take values in `{0, 1}`. -/
  Y_mem_zero_one : ∀ t v ω, Y t v ω = 0 ∨ Y t v ω = 1
  /-- Initial states `{C 0 v}` across all vertices of $\mathbb{T}_m$ are mutually independent. -/
  indep_init : iIndepFun (C 0) P
  /-- At time `0`, each vertex adopts technology `B` with probability `π₀`. -/
  prob_init_B : ∀ v, P.real {ω | C 0 v ω = .B} = (π₀ : ℝ)
  /-- At each epoch `t`, tie-breakers `{Y t v}` across all vertices are mutually independent. -/
  indep_Y : ∀ t, iIndepFun (Y t) P
  /-- Each tie-breaker `Y t v` equals `1` with probability `1 / 2`. -/
  prob_Y_one : ∀ t v, P.real {ω | Y t v ω = 1} = 1 / 2
  /-- At each epoch `t`, tie-breakers `Y t` are independent of the state history up to `t`. -/
  indep_Y_history : ∀ t, IndepFun (fun ω (su : Fin (t + 1) × List (Fin m)) ↦ C su.1 su.2 ω)
    (fun ω v ↦ Y t v ω) P
  /-- At each epoch `t`, the tie-breaker family `Y t` is independent of `(C t, X t)`. -/
  indep_Y_epoch : ∀ t, IndepFun (fun ω v ↦ (C t v ω, X t v ω)) (fun ω v ↦ Y t v ω) P
  /-- Conditioned on `C t` on any finite vertex set `F`, the experiment indicators `X t` on `F` are
  independent Bernoulli variables with parameter `pB` on `B`-vertices and `pR` on `R`-vertices. -/
  cond_bernoulli_X : ∀ (t : ℕ) (F : Finset (List (Fin m))) (c : F → TechState) (x : F → Bool),
    P.real {ω | (∀ v : F, C t v ω = c v) ∧ (∀ v : F, X t v ω = (x v).toNat)} =
      P.real {ω | ∀ v : F, C t v ω = c v} *
        ∏ v : F,
          (if x v then (if c v = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if c v = .B then (pB : ℝ) else (pR : ℝ)))
  /-- State evolution from epoch `t` to `t + 1` obeys the absolute majority rule across children. -/
  update_step : ∀ t v ω, C (t + 1) v ω =
    absMajorityStep (fun i ↦ C t (treeChild v i) ω) (fun i ↦ X t (treeChild v i) ω) (Y t v ω)

/-- Probability `P(C t (treeRoot m) = B)` that the root agent holds technology `B` at epoch `t`. -/
noncomputable def processProbB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (C : ℕ → List (Fin m) → Ω → TechState) (t : ℕ) : ℝ :=
  P.real {ω | C t (treeRoot m) ω = .B}

lemma processProbB_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (C : ℕ → List (Fin m) → Ω → TechState) (t : ℕ) :
    processProbB P C t = P.real {ω | C t (treeRoot m) ω = .B} := rfl

/-- `processProbB P C t` is always nonnegative. -/
theorem processProbB_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (C : ℕ → List (Fin m) → Ω → TechState) (t : ℕ) :
    0 ≤ processProbB P C t :=
  measureReal_nonneg

/-- Under any probability measure `P`, `processProbB P C t ≤ 1`. -/
theorem processProbB_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState) (t : ℕ) :
    processProbB P C t ≤ 1 :=
  measureReal_le_one

lemma processProbB_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState) (t : ℕ) :
    processProbB P C t ∈ Set.Icc 0 1 :=
  ⟨processProbB_nonneg P C t, processProbB_le_one P C t⟩

lemma IsAbsMajorityProcess.processProbB_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {pB pR π₀ : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (h : IsAbsMajorityProcess P m pB pR π₀ C X Y) :
    processProbB P C 0 = (π₀ : ℝ) :=
  h.prob_init_B (treeRoot m)

/-- Joint configuration law `ν_t` of `(C t v)_{v ∈ V(𝕋_m)}` as a `ProbabilityMeasure` on
`List (Fin m) → TechState`. -/
noncomputable def processJointLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState)
    (hC : ∀ t v, Measurable (C t v)) (t : ℕ) :
    ProbabilityMeasure (List (Fin m) → TechState) :=
  ⟨P.map (fun ω v ↦ C t v ω),
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (hC t)).aemeasurable).mpr
      inferInstance⟩

lemma processJointLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState)
    (hC : ∀ t v, Measurable (C t v)) (t : ℕ) :
    processJointLaw P C hC t =
      ⟨P.map (fun ω v ↦ C t v ω),
        (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (hC t)).aemeasurable).mpr
          inferInstance⟩ := rfl

lemma coe_processJointLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState)
    (hC : ∀ t v, Measurable (C t v)) (t : ℕ) :
    ((processJointLaw P C hC t : ProbabilityMeasure (List (Fin m) → TechState)) :
      Measure (List (Fin m) → TechState)) = P.map (fun ω v ↦ C t v ω) := rfl

@[simp]
lemma processJointLaw_apply_eval_eq_B {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState)
    (hC : ∀ t v, Measurable (C t v)) (t : ℕ) (v : List (Fin m)) :
    ((processJointLaw P C hC t {η | η v = TechState.B} : NNReal) : ℝ) =
      P.real {ω | C t v ω = TechState.B} := by
  have hmeas_set : MeasurableSet {η : List (Fin m) → TechState | η v = TechState.B} :=
    measurableSet_eq_fun (measurable_pi_apply v) measurable_const
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, coe_processJointLaw,
    map_measureReal_apply (Measurable.of_eval (hC t)) hmeas_set]
  rfl

lemma processJointLaw_real_eval_eq_B {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (C : ℕ → List (Fin m) → Ω → TechState)
    (hC : ∀ t v, Measurable (C t v)) (t : ℕ) (v : List (Fin m)) :
    (processJointLaw P C hC t : Measure (List (Fin m) → TechState)).real
        {η | η v = TechState.B} =
      P.real {ω | C t v ω = TechState.B} := by
  simp

lemma IsAbsMajorityProcess.processJointLaw_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {pB pR π₀ : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (h : IsAbsMajorityProcess P m pB pR π₀ C X Y) :
    processJointLaw P C h.measurable_C 0 = iidTreeLaw m π₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_processJointLaw, coe_iidTreeLaw]
  exact map_eq_iidTreeMeasure_of_iIndepFun P (h.measurable_C 0) h.indep_init h.prob_init_B

/-! ### 4b. Canonical probability space realizing `IsAbsMajorityProcess` -/

private abbrev CanonicalSample (m : ℕ) : Type :=
  (List (Fin m) → TechState) ×
    (ℕ → (List (Fin m) → Bool × Bool) × (List (Fin m) → Bool))

private noncomputable def halfUnitInterval : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def canonicalUMeasure (m : ℕ) (pB pR : unitInterval) :
    Measure (List (Fin m) → Bool × Bool) :=
  Measure.infinitePi (fun _ : List (Fin m) ↦
    (bernoulliMeasure true false pB).prod (bernoulliMeasure true false pR))

private instance instIsProbCanonicalUMeasure (m : ℕ) (pB pR : unitInterval) :
    IsProbabilityMeasure (canonicalUMeasure m pB pR) := by unfold canonicalUMeasure; infer_instance

private noncomputable def canonicalYMeasure (m : ℕ) : Measure (List (Fin m) → Bool) :=
  Measure.infinitePi (fun _ : List (Fin m) ↦ bernoulliMeasure true false halfUnitInterval)

private instance instIsProbCanonicalYMeasure (m : ℕ) :
    IsProbabilityMeasure (canonicalYMeasure m) := by unfold canonicalYMeasure; infer_instance

private noncomputable def canonicalEpochMeasure (m : ℕ) (pB pR : unitInterval) :
    Measure ((List (Fin m) → Bool × Bool) × (List (Fin m) → Bool)) :=
  (canonicalUMeasure m pB pR).prod (canonicalYMeasure m)

private instance instIsProbCanonicalEpochMeasure (m : ℕ) (pB pR : unitInterval) :
    IsProbabilityMeasure (canonicalEpochMeasure m pB pR) := by
  unfold canonicalEpochMeasure; infer_instance

private noncomputable def canonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) :
    Measure (CanonicalSample m) :=
  (iidTreeMeasure m π₀).prod (Measure.infinitePi (fun _ : ℕ ↦ canonicalEpochMeasure m pB pR))

private instance instIsProbCanonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) :
    IsProbabilityMeasure (canonicalMeasure m pB pR π₀) := by unfold canonicalMeasure; infer_instance

private lemma measure_prod_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    ((μ.prod ν).prod ξ) =
      (μ.prod (ν.prod ξ)).map (fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) := by
  have heq : (fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) = ⇑MeasurableEquiv.prodAssoc.symm := rfl
  rw [heq, ← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := ξ),
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]
  simp

private def canonicalC (m : ℕ) : ℕ → List (Fin m) → CanonicalSample m → TechState
  | 0, v, ω => ω.1 v
  | t + 1, v, ω =>
    let xChild : Fin m → ℕ := fun i ↦
      (if canonicalC m t (treeChild v i) ω = .B then ((ω.2 t).1 (treeChild v i)).1
        else ((ω.2 t).1 (treeChild v i)).2).toNat
    absMajorityStep (fun i ↦ canonicalC m t (treeChild v i) ω) xChild ((ω.2 t).2 v).toNat

private def canonicalX (m : ℕ) (t : ℕ) (v : List (Fin m)) (ω : CanonicalSample m) : ℕ :=
  (if canonicalC m t v ω = .B then ((ω.2 t).1 v).1 else ((ω.2 t).1 v).2).toNat

private def canonicalY (m : ℕ) (t : ℕ) (v : List (Fin m)) (ω : CanonicalSample m) : ℕ :=
  ((ω.2 t).2 v).toNat

private lemma measurable_canonicalC (m : ℕ) : ∀ t v, Measurable (canonicalC m t v)
  | 0, v => (measurable_pi_apply v).comp measurable_fst
  | t + 1, v => by
    have hc : ∀ i : Fin m, Measurable (canonicalC m t (treeChild v i)) :=
      fun i ↦ measurable_canonicalC m t (treeChild v i)
    have hx : ∀ i : Fin m, Measurable (fun ω : CanonicalSample m ↦
        (if canonicalC m t (treeChild v i) ω = .B then ((ω.2 t).1 (treeChild v i)).1
          else ((ω.2 t).1 (treeChild v i)).2).toNat) := fun i ↦ by
      have hpair : Measurable (fun ω : CanonicalSample m ↦ (ω.2 t).1 (treeChild v i)) :=
        (measurable_pi_apply (treeChild v i)).comp
          (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
      exact (Measurable.of_discrete (f := Bool.toNat)).comp
        (Measurable.ite (measurableSet_eq_fun (hc i) measurable_const)
          (measurable_fst.comp hpair) (measurable_snd.comp hpair))
    have hy : Measurable (fun ω : CanonicalSample m ↦ ((ω.2 t).2 v).toNat) :=
      (Measurable.of_discrete (f := Bool.toNat)).comp
        ((measurable_pi_apply v).comp
          (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))
    exact measurable_absMajorityStep_comp hc hx hy

private lemma canonicalC_congr_lt {m : ℕ} :
    ∀ {s : ℕ} (v : List (Fin m)) {ω₁ ω₂ : CanonicalSample m},
      ω₁.1 = ω₂.1 → (∀ k < s, ω₁.2 k = ω₂.2 k) → canonicalC m s v ω₁ = canonicalC m s v ω₂
  | 0, v, _, _, h₁, _ => congrFun h₁ v
  | s + 1, v, ω₁, ω₂, h₁, h₂ => by
    have hchild : ∀ i : Fin m,
        canonicalC m s (treeChild v i) ω₁ = canonicalC m s (treeChild v i) ω₂ :=
      fun i ↦ canonicalC_congr_lt (treeChild v i) h₁ (fun k hk ↦ h₂ k (Nat.lt_succ_of_lt hk))
    have hs : ω₁.2 s = ω₂.2 s := h₂ s (Nat.lt_succ_self s)
    simp only [canonicalC, hchild, hs]

private noncomputable def canonicalCFactor (m : ℕ) (t : ℕ) (s : Fin (t + 1)) (v : List (Fin m))
    (p : (List (Fin m) → TechState) ×
      (Finset.range t → (List (Fin m) → Bool × Bool) × (List (Fin m) → Bool))) : TechState :=
  canonicalC m s.1 v
    (p.1, fun k ↦ if hk : k ∈ Finset.range t then p.2 ⟨k, hk⟩
      else (fun _ ↦ (false, false), fun _ ↦ false))

private lemma canonicalCFactor_spec (m : ℕ) (t : ℕ) (s : Fin (t + 1)) (v : List (Fin m))
    (ω : CanonicalSample m) :
    canonicalCFactor m t s v (ω.1, (Finset.range t).restrict ω.2) = canonicalC m s.1 v ω := by
  refine canonicalC_congr_lt v rfl fun k hk ↦ ?_
  have hkt : k ∈ Finset.range t :=
    Finset.mem_range.mpr (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp s.2))
  simp [hkt]

private lemma measurable_canonicalCFactor (m : ℕ) (t : ℕ) (s : Fin (t + 1)) (v : List (Fin m)) :
    Measurable (canonicalCFactor m t s v) := by
  refine (measurable_canonicalC m s.1 v).comp (measurable_fst.prodMk ?_)
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k ∈ Finset.range t
  · simp only [hk, ↓reduceDIte]
    exact (measurable_pi_apply (⟨k, hk⟩ : Finset.range t)).comp measurable_snd
  · simp only [hk, ↓reduceDIte]
    exact measurable_const

private lemma map_epoch_canonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    (canonicalMeasure m pB pR π₀).map (fun ω : CanonicalSample m ↦ ω.2 t) =
      canonicalEpochMeasure m pB pR := by
  have hs : (fun ω : CanonicalSample m ↦ ω.2 t) = (fun z ↦ z t) ∘ Prod.snd := rfl
  rw [canonicalMeasure, hs, ← Measure.map_map (measurable_pi_apply t) measurable_snd,
    (measurePreserving_snd (μ := iidTreeMeasure m π₀)).map_eq, Measure.infinitePi_map_eval]

private lemma map_U_canonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    (canonicalMeasure m pB pR π₀).map (fun ω : CanonicalSample m ↦ (ω.2 t).1) =
      canonicalUMeasure m pB pR := by
  have hs : (fun ω : CanonicalSample m ↦ (ω.2 t).1) = Prod.fst ∘ (fun ω ↦ ω.2 t) := rfl
  rw [hs, ← Measure.map_map measurable_fst (by fun_prop), map_epoch_canonicalMeasure,
    canonicalEpochMeasure, (measurePreserving_fst (ν := canonicalYMeasure m)).map_eq]

private lemma map_Y_canonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    (canonicalMeasure m pB pR π₀).map (fun ω : CanonicalSample m ↦ (ω.2 t).2) =
      canonicalYMeasure m := by
  have hs : (fun ω : CanonicalSample m ↦ (ω.2 t).2) = Prod.snd ∘ (fun ω ↦ ω.2 t) := rfl
  rw [hs, ← Measure.map_map measurable_snd (by fun_prop), map_epoch_canonicalMeasure,
    canonicalEpochMeasure, (measurePreserving_snd (μ := canonicalUMeasure m pB pR)).map_eq]

private lemma indepFun_prefix_epoch (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    IndepFun
      (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2))
      (fun ω : CanonicalSample m ↦ ω.2 t)
      (canonicalMeasure m pB pR π₀) := by
  let μs : ℕ → Measure ((List (Fin m) → Bool × Bool) × (List (Fin m) → Bool)) :=
    fun _ ↦ canonicalEpochMeasure m pB pR
  let Q := Measure.infinitePi μs
  have hQ : Q.map (fun z ↦ ((Finset.range t).restrict z, z t)) =
      (Measure.pi (fun i : Finset.range t ↦ μs i)).prod (μs t) := by
    have hind : iIndepFun (fun (k : ℕ) z ↦ z k) Q :=
      iIndepFun_infinitePi (P := μs) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
    have hind_sets :=
      hind.indepFun_finset (Finset.range t) {t} hdisj (fun k ↦ measurable_pi_apply k)
    have hind_pair : IndepFun (Finset.range t).restrict (fun z ↦ z t) Q :=
      hind_sets.comp measurable_id (measurable_pi_apply (⟨t, by simp⟩ : ({t} : Finset ℕ)))
    have hmp := (indepFun_iff_map_prod_eq_prod_map_map
      (Finset.measurable_restrict _).aemeasurable (measurable_pi_apply t).aemeasurable).mp hind_pair
    rwa [Measure.infinitePi_map_restrict, Measure.infinitePi_map_eval] at hmp
  have hmap :
      (canonicalMeasure m pB pR π₀).map
        (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), ω.2 t)) =
      ((iidTreeMeasure m π₀).prod (Measure.pi (fun i : Finset.range t ↦ μs i))).prod (μs t) := by
    have hdecomp :
        (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), ω.2 t)) =
        (fun p : (List (Fin m) → TechState) × (_ × _) ↦ ((p.1, p.2.1), p.2.2)) ∘
          Prod.map id (fun z ↦ ((Finset.range t).restrict z, z t)) := rfl
    rw [canonicalMeasure, hdecomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map (iidTreeMeasure m π₀) Q measurable_id (by fun_prop),
      Measure.map_id, hQ, ← measure_prod_assoc]
  have hm₁ : Measurable (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) := by
    fun_prop
  have hm₂ : Measurable (fun ω : CanonicalSample m ↦ ω.2 t) := by fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable, hmap]
  have hfst : (canonicalMeasure m pB pR π₀).map
      (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) =
      (iidTreeMeasure m π₀).prod (Measure.pi (fun i : Finset.range t ↦ μs i)) := by
    let pairFn := fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), ω.2 t)
    have hf : (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) =
        Prod.fst ∘ pairFn := rfl
    rw [hf, ← Measure.map_map measurable_fst (by fun_prop), hmap,
      (measurePreserving_fst (ν := μs t)).map_eq]
  rw [hfst, map_epoch_canonicalMeasure]

private lemma indepFun_prefix_U_and_Y (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    IndepFun
      (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1))
      (fun ω : CanonicalSample m ↦ (ω.2 t).2)
      (canonicalMeasure m pB pR π₀) := by
  let μPre := (iidTreeMeasure m π₀).prod
    (Measure.pi (fun _ : Finset.range t ↦ canonicalEpochMeasure m pB pR))
  let Q := Measure.infinitePi (fun _ : ℕ ↦ canonicalEpochMeasure m pB pR)
  have hbase := indepFun_prefix_epoch m pB pR π₀ t
  have hm_pre : Measurable (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) := by
    fun_prop
  have hm_ep : Measurable (fun ω : CanonicalSample m ↦ ω.2 t) := by fun_prop
  have hmap_pair :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_pre.aemeasurable hm_ep.aemeasurable).mp hbase
  have hmap_pre : (canonicalMeasure m pB pR π₀).map
      (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) = μPre := by
    have hf : (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) =
        Prod.map id (Finset.range t).restrict := rfl
    rw [canonicalMeasure, hf,
      ← Measure.map_prod_map (iidTreeMeasure m π₀) Q measurable_id (by fun_prop),
      Measure.map_id, Measure.infinitePi_map_restrict]
  rw [hmap_pre, map_epoch_canonicalMeasure] at hmap_pair
  have hm₁ : Measurable (fun ω : CanonicalSample m ↦
      ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1)) := by fun_prop
  have hm₂ : Measurable (fun ω : CanonicalSample m ↦ (ω.2 t).2) := by fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable]
  let fullFn := fun ω : CanonicalSample m ↦
    (((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1), (ω.2 t).2)
  have hassoc : fullFn =
      (fun q : _ × (_ × _) ↦ ((q.1, q.2.1), q.2.2)) ∘
        (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), ω.2 t)) := rfl
  have hjoint : (canonicalMeasure m pB pR π₀).map fullFn =
      (μPre.prod (canonicalUMeasure m pB pR)).prod (canonicalYMeasure m) := by
    rw [hassoc, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_pair, canonicalEpochMeasure,
      ← measure_prod_assoc]
  rw [hjoint]
  have hleft : (canonicalMeasure m pB pR π₀).map
      (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1)) =
      μPre.prod (canonicalUMeasure m pB pR) := by
    have hl : (fun ω : CanonicalSample m ↦ ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1)) =
        Prod.fst ∘ fullFn := rfl
    rw [hl, ← Measure.map_map measurable_fst (by fun_prop), hjoint,
      (measurePreserving_fst (ν := canonicalYMeasure m)).map_eq]
  rw [hleft, map_Y_canonicalMeasure]

private lemma map_Yv_canonicalMeasure (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ)
    (v : List (Fin m)) :
    (canonicalMeasure m pB pR π₀).map (fun ω : CanonicalSample m ↦ (ω.2 t).2 v) =
      bernoulliMeasure true false halfUnitInterval := by
  have hs : (fun ω : CanonicalSample m ↦ (ω.2 t).2 v) =
      (fun y : List (Fin m) → Bool ↦ y v) ∘ (fun ω : CanonicalSample m ↦ (ω.2 t).2) := rfl
  rw [hs, ← Measure.map_map (measurable_pi_apply v) (by fun_prop), map_Y_canonicalMeasure,
    canonicalYMeasure, Measure.infinitePi_map_eval]

private lemma indep_Y_epoch_canonical (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ) :
    IndepFun (fun ω : CanonicalSample m ↦ fun v ↦ (canonicalC m t v ω, canonicalX m t v ω))
      (fun ω v ↦ canonicalY m t v ω) (canonicalMeasure m pB pR π₀) := by
  have hbase := indepFun_prefix_U_and_Y m pB pR π₀ t
  let tLast : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let PreType := (List (Fin m) → TechState) ×
    (Finset.range t → (List (Fin m) → Bool × Bool) × (List (Fin m) → Bool))
  let φ : (PreType × (List (Fin m) → Bool × Bool)) → (List (Fin m) → TechState × ℕ) :=
    fun p v ↦
      let cv := canonicalCFactor m t tLast v p.1
      (cv, (if cv = .B then (p.2 v).1 else (p.2 v).2).toNat)
  let ψ : (List (Fin m) → Bool) → (List (Fin m) → ℕ) := fun y v ↦ (y v).toNat
  have hφ : Measurable φ := by
    refine Measurable.of_eval fun v ↦ ?_
    have hcv : Measurable (fun p : PreType × (List (Fin m) → Bool × Bool) ↦
        canonicalCFactor m t tLast v p.1) :=
      (measurable_canonicalCFactor m t tLast v).comp measurable_fst
    have hpv : Measurable (fun p : PreType × (List (Fin m) → Bool × Bool) ↦ p.2 v) :=
      (measurable_pi_apply v).comp measurable_snd
    refine hcv.prodMk ((Measurable.of_discrete (f := Bool.toNat)).comp ?_)
    exact Measurable.ite (measurableSet_eq_fun hcv measurable_const)
      (measurable_fst.comp hpv) (measurable_snd.comp hpv)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun v ↦
      (Measurable.of_discrete (f := Bool.toNat)).comp (measurable_pi_apply v)
  have hcomp := hbase.comp hφ hψ
  have heq₁ : (φ ∘ fun ω : CanonicalSample m ↦
      ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1)) =
      fun ω v ↦ (canonicalC m t v ω, canonicalX m t v ω) := by
    ext ω v
    · exact canonicalCFactor_spec m t tLast v ω
    · simp [φ, tLast, canonicalX, canonicalCFactor_spec m t tLast v ω]
  rw [heq₁] at hcomp; exact hcomp

private lemma cond_bernoulli_X_canonical (m : ℕ) (pB pR π₀ : unitInterval) (t : ℕ)
    (F : Finset (List (Fin m))) (c : F → TechState) (x : F → Bool) :
    (canonicalMeasure m pB pR π₀).real
        {ω | (∀ v : F, canonicalC m t v ω = c v) ∧
          (∀ v : F, canonicalX m t v ω = (x v).toNat)} =
      (canonicalMeasure m pB pR π₀).real {ω | ∀ v : F, canonicalC m t v ω = c v} *
        ∏ v : F,
          (if x v then (if c v = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if c v = .B then (pB : ℝ) else (pR : ℝ))) := by
  have hind_pre_U : IndepFun
      (fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2))
      (fun ω : CanonicalSample m ↦ (ω.2 t).1) (canonicalMeasure m pB pR π₀) :=
    (indepFun_prefix_epoch m pB pR π₀ t).comp measurable_id measurable_fst
  let tLast : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let φC : (List (Fin m) → TechState) ×
      (Finset.range t → (List (Fin m) → Bool × Bool) × (List (Fin m) → Bool)) →
      (F → TechState) := fun p v ↦ canonicalCFactor m t tLast v.1 p
  let ψU : (List (Fin m) → Bool × Bool) → (F → Bool) :=
    fun u v ↦ if c v = .B then (u v.1).1 else (u v.1).2
  have hφC : Measurable φC :=
    Measurable.of_eval fun v ↦ measurable_canonicalCFactor m t tLast v.1
  have hψU : Measurable ψU := by
    refine Measurable.of_eval fun v ↦ ?_
    by_cases hv : c v = .B <;> simp only [ψU, hv, ↓reduceIte]
    · exact measurable_fst.comp (measurable_pi_apply v.1)
    · exact measurable_snd.comp (measurable_pi_apply v.1)
  have hind_CU := hind_pre_U.comp hφC hψU
  have hset_eq :
      {ω : CanonicalSample m |
        (∀ v : F, canonicalC m t v ω = c v) ∧
          (∀ v : F, canonicalX m t v ω = (x v).toNat)} =
      ((φC ∘ fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) ⁻¹' {c}) ∩
        ((ψU ∘ fun ω : CanonicalSample m ↦ (ω.2 t).1) ⁻¹' {x}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
      Set.mem_singleton_iff, funext_iff, φC, ψU, tLast, canonicalCFactor_spec]
    refine ⟨fun ⟨hc_eq, hx_eq⟩ ↦ ⟨hc_eq, fun v ↦ ?_⟩,
      fun ⟨hc_eq, hx_eq⟩ ↦ ⟨hc_eq, fun v ↦ ?_⟩⟩
    · have hxv := hx_eq v
      simp only [canonicalX, hc_eq v] at hxv
      cases hval : (if c v = .B then ((ω.2 t).1 v.1).1 else ((ω.2 t).1 v.1).2) <;>
        cases hxval : x v <;> simp_all
    · simp only [canonicalX, hc_eq v, hx_eq v]
  have hset_C :
      {ω : CanonicalSample m | ∀ v : F, canonicalC m t v ω = c v} =
      (φC ∘ fun ω : CanonicalSample m ↦ (ω.1, (Finset.range t).restrict ω.2)) ⁻¹' {c} := by
    ext ω; simp [funext_iff, φC, tLast, canonicalCFactor_spec]
  rw [hset_eq, hset_C, measureReal_def,
    hind_CU.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton c)
      (measurableSet_singleton x),
    ENNReal.toReal_mul, ← measureReal_def]
  congr 1
  rw [← measureReal_def, ← map_measureReal_apply (by fun_prop) (measurableSet_singleton x),
    ← Measure.map_map hψU (by fun_prop), map_U_canonicalMeasure]
  let sel : (F → Bool × Bool) → (F → Bool) :=
    fun z v ↦ (if c v = .B then Prod.fst else Prod.snd) (z v)
  have hψU_fact : ψU = sel ∘ F.restrict := by
    ext u v; by_cases hv : c v = .B <;> simp [ψU, sel, hv]
  rw [hψU_fact, ← Measure.map_map (measurable_of_finite sel) (Finset.measurable_restrict F),
    canonicalUMeasure, Measure.infinitePi_map_restrict]
  have hpi_sel :
      (Measure.pi (fun _ : F ↦
        (bernoulliMeasure true false pB).prod (bernoulliMeasure true false pR))).map sel =
      Measure.pi (fun v : F ↦ bernoulliMeasure true false (if c v = .B then pB else pR)) := by
    have hsel_eq : sel = fun z v ↦ (if c v = .B then Prod.fst else Prod.snd) (z v) := rfl
    rw [hsel_eq, Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    congr 1; ext1 v
    by_cases hv : c v = .B <;>
      simp [hv, (measurePreserving_fst (ν := bernoulliMeasure true false pR)).map_eq,
        (measurePreserving_snd (μ := bernoulliMeasure true false pB)).map_eq]
  rw [hpi_sel]
  have hsing : (Measure.pi (fun v : F ↦
      bernoulliMeasure true false (if c v = .B then pB else pR))) {x} =
      ∏ v : F, bernoulliMeasure true false (if c v = .B then pB else pR) {x v} := by
    rw [← Set.univ_pi_singleton x, Measure.pi_pi]
  rw [measureReal_def, hsing, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← measureReal_def]
  cases x v <;> by_cases hv : c v = .B <;> simp [hv]

private lemma isAbsMajorityProcess_canonical (m : ℕ) (pB pR π₀ : unitInterval) :
    IsAbsMajorityProcess (canonicalMeasure m pB pR π₀) m pB pR π₀
      (canonicalC m) (canonicalX m) (canonicalY m) where
  measurable_C := measurable_canonicalC m
  measurable_X t v :=
    (Measurable.of_discrete (f := Bool.toNat)).comp
      (Measurable.ite (measurableSet_eq_fun (measurable_canonicalC m t v) measurable_const)
        (measurable_fst.comp ((measurable_pi_apply v).comp
          (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))))
        (measurable_snd.comp ((measurable_pi_apply v).comp
          (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)))))
  measurable_Y t v :=
    (Measurable.of_discrete (f := Bool.toNat)).comp
      ((measurable_pi_apply v).comp
        (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))
  X_mem_zero_one t v ω := by
    unfold canonicalX
    cases (if canonicalC m t v ω = .B then ((ω.2 t).1 v).1 else ((ω.2 t).1 v).2) <;> simp
  Y_mem_zero_one t v ω := by unfold canonicalY; cases ((ω.2 t).2 v) <;> simp
  indep_init := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := canonicalC m 0)
      (fun v ↦ (measurable_pi_apply v).comp measurable_fst)).mpr ?_
    have hfst : (canonicalMeasure m pB pR π₀).map Prod.fst = iidTreeMeasure m π₀ := by
      unfold canonicalMeasure; exact (measurePreserving_fst (μ := iidTreeMeasure m π₀)).map_eq
    change (canonicalMeasure m pB pR π₀).map Prod.fst = _
    rw [hfst, iidTreeMeasure_def]; congr 1; ext1 v
    change _ = ((canonicalMeasure m pB pR π₀).map ((fun η : List (Fin m) → TechState ↦ η v) ∘
      Prod.fst))
    rw [← Measure.map_map (measurable_pi_apply v) measurable_fst, hfst, map_eval_iidTreeMeasure]
  prob_init_B v := by
    have hfst : (canonicalMeasure m pB pR π₀).map Prod.fst = iidTreeMeasure m π₀ := by
      unfold canonicalMeasure; exact (measurePreserving_fst (μ := iidTreeMeasure m π₀)).map_eq
    have hm_ev : MeasurableSet {η : List (Fin m) → TechState | η v = TechState.B} :=
      measurableSet_eq_fun (measurable_pi_apply v) measurable_const
    change (canonicalMeasure m pB pR π₀).real
      (Prod.fst ⁻¹' {η : List (Fin m) → TechState | η v = TechState.B}) = _
    rw [← map_measureReal_apply measurable_fst hm_ev, hfst, iidTreeMeasure_real_eval_eq_B]
  indep_Y t := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := canonicalY m t) (fun v ↦
      (Measurable.of_discrete (f := Bool.toNat)).comp ((measurable_pi_apply v).comp
        (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd))))).mpr ?_
    change (canonicalMeasure m pB pR π₀).map ((fun (y : List (Fin m) → Bool) v ↦ (y v).toNat) ∘
      (fun ω : CanonicalSample m ↦ (ω.2 t).2)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_Y_canonicalMeasure,
      canonicalYMeasure, Measure.infinitePi_map_pi _ (fun _ ↦ Measurable.of_discrete)]
    congr 1; ext1 v
    change _ = (canonicalMeasure m pB pR π₀).map
      (Bool.toNat ∘ (fun ω : CanonicalSample m ↦ (ω.2 t).2 v))
    rw [← Measure.map_map Measurable.of_discrete (by fun_prop), map_Yv_canonicalMeasure]
  prob_Y_one t v := by
    have hpre : {ω : CanonicalSample m | canonicalY m t v ω = 1} =
        (fun ω : CanonicalSample m ↦ (ω.2 t).2 v) ⁻¹' {true} := by
      ext ω; unfold canonicalY; cases ((ω.2 t).2 v) <;> simp
    rw [hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_singleton true),
      map_Yv_canonicalMeasure]
    simp [halfUnitInterval]
  indep_Y_history t := by
    have hbase := indepFun_prefix_U_and_Y m pB pR π₀ t
    let φ : ((List (Fin m) → TechState) ×
        (Finset.range t → (List (Fin m) → Bool × Bool) × (List (Fin m) → Bool))) ×
        (List (Fin m) → Bool × Bool) → (Fin (t + 1) × List (Fin m) → TechState) :=
      fun p su ↦ canonicalCFactor m t su.1 su.2 p.1
    let ψ : (List (Fin m) → Bool) → (List (Fin m) → ℕ) := fun y v ↦ (y v).toNat
    have hφ : Measurable φ :=
      Measurable.of_eval fun su ↦
        (measurable_canonicalCFactor m t su.1 su.2).comp measurable_fst
    have hψ : Measurable ψ :=
      Measurable.of_eval fun v ↦
        (Measurable.of_discrete (f := Bool.toNat)).comp (measurable_pi_apply v)
    have hcomp := hbase.comp hφ hψ
    have heq₁ : (φ ∘ fun ω : CanonicalSample m ↦
        ((ω.1, (Finset.range t).restrict ω.2), (ω.2 t).1)) =
        fun ω su ↦ canonicalC m su.1 su.2 ω := by
      ext ω su; exact canonicalCFactor_spec m t su.1 su.2 ω
    rw [heq₁] at hcomp; exact hcomp
  indep_Y_epoch t := indep_Y_epoch_canonical m pB pR π₀ t
  cond_bernoulli_X t F c x := cond_bernoulli_X_canonical m pB pR π₀ t F c x
  update_step t v ω := rfl

/-- For every branching factor `m : ℕ` and every parameter triple `(pB, pR, π₀)` in the unit
interval, there exists a probability space `(Ω, P)` and measurable processes `(C, X, Y)` satisfying
`IsAbsMajorityProcess P m pB pR π₀ C X Y`. -/
theorem exists_isAbsMajorityProcess (m : ℕ) (pB pR π₀ : unitInterval) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (hP : @IsProbabilityMeasure Ω mΩ P)
      (C : ℕ → List (Fin m) → Ω → TechState) (X Y : ℕ → List (Fin m) → Ω → ℕ),
      @IsAbsMajorityProcess Ω mΩ P hP m pB pR π₀ C X Y :=
  ⟨CanonicalSample m, inferInstance, canonicalMeasure m pB pR π₀, inferInstance,
    canonicalC m, canonicalX m, canonicalY m, isAbsMajorityProcess_canonical m pB pR π₀⟩

end Process

end Papers.arxiv_2405_12418
