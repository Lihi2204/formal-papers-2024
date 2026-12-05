module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_11779.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Home Spaces, Home States, and Liveness

This module formalizes Section 5 ("Home spaces and home states") of Gerard Memmi,
*"Home Spaces and Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:697-831`), built over `Cslib.LTS` and `PetriNet`.

## Main results

- Basic characterizations of home spaces (`main.tex:716-724`):
  `isHomeSpace_iff_subset_backReachability`, `inter_reachabilitySet_nonempty_of_isHomeSpace`,
  `isHomeSpace_of_isWellStructured`, `isWellStructured_of_reachabilitySet_eq_univ`.
- Closure properties (`main.tex:740-743`, Property `\label{prop: inter-home}`):
  `isHomeSpace_superset`, `isHomeSpace_subset_init`, `isHomeSpace_union`, plus the 8-state
  counterexample for intersections (`main.tex:744-754`, Figure 1): `fig1LTS` and
  `exists_homeSpace_inter_not_homeSpace`.
- Sinks and sink SCCs (`main.tex:757-760`): `sink_mem_of_isHomeSpace`,
  `sinkSCC_inter_nonempty_of_isHomeSpace`.
- Home state TFAE (`main.tex:764-773`, Property `\label{home-state}`): `isHomeState_tfae`,
  together with `no_sink_of_isHomeState_of_not_isSink`, `no_sink_of_isHomeState_of_nontrivial`,
  and the 1-state sink counterexample `exists_isHomeState_and_isSink` clarifying the
  parenthetical "(then there is no sink)" on `main.tex:769`.
- Liveness and home spaces (`main.tex:782-799`, Property `\label{prop: home-state-liveness}`):
  `isLiveTransition_iff_dom_isHomeSpace`, `im_isHomeSpace_of_dom_isHomeSpace`,
  `isLiveTransition_of_enabled_of_isHomeState`,
  `isLiveTransition_iff_appearsInLRG_of_isHomeState`.
- Semiflow home spaces (`main.tex:807-813`, Property `\label{prop: inter-home-spaces}`):
  `semiflowHomeSpace_smul`, `semiflowHomeSpace_inter_subset_linearComb`,
  `semiflowHomeSpace_isHomeSpace`, `semiflowHomeSpace_inter_isHomeSpace`.
-/

public section

namespace Papers.arxiv_2403_11779

universe u v

section HomeSpaceBasics

variable {State : Type u} {Label : Type v}

/-- Backward-reachability characterization of `Init`-home spaces (`main.tex:716`):
`HS` is an `Init`-home space iff `Init` is nonempty and `RS(M, Init) ⊆ RS⁻¹(M, HS)`. -/
theorem isHomeSpace_iff_subset_backReachability {lts : Cslib.LTS State Label}
    {init hs : Set State} :
    IsHomeSpace lts init hs ↔
      init.Nonempty ∧ ReachabilitySet lts init ⊆ BackReachabilitySet lts hs := by
  simp only [isHomeSpace_iff, Set.subset_def, mem_backReachabilitySet_iff]

/-- Any `Init`-home space intersects `RS(M, Init)` (`main.tex:718`). -/
theorem inter_reachabilitySet_nonempty_of_isHomeSpace {lts : Cslib.LTS State Label}
    {init hs : Set State} (h : IsHomeSpace lts init hs) :
    (hs ∩ ReachabilitySet lts init).Nonempty := by
  rw [isHomeSpace_iff] at h
  rcases h.1 with ⟨a, ha⟩
  have haRS : a ∈ ReachabilitySet lts init := subset_reachabilitySet lts init ha
  rcases h.2 a haRS with ⟨x, hx, hax⟩
  exact ⟨x, hx, reachabilitySet_closed_of_canReach haRS hax⟩

/-- Every well-structured home space is an `Init`-home space for every nonempty `Init`
(`main.tex:720-723`). -/
theorem isHomeSpace_of_isWellStructured {lts : Cslib.LTS State Label}
    {init hs : Set State} (hws : IsWellStructuredHomeSpace lts hs) (hinit : init.Nonempty) :
    IsHomeSpace lts init hs := by
  rw [isHomeSpace_iff]
  rw [isWellStructuredHomeSpace_iff] at hws
  exact ⟨hinit, fun q _ => hws q⟩

/-- If `RS(M, A) = Q` and `HS` is an `A`-home space, then `HS` is a well-structured home space
(`main.tex:724`). -/
theorem isWellStructured_of_reachabilitySet_eq_univ {lts : Cslib.LTS State Label}
    {A hs : Set State} (huniv : ReachabilitySet lts A = Set.univ) (hhs : IsHomeSpace lts A hs) :
    IsWellStructuredHomeSpace lts hs := by
  rw [isWellStructuredHomeSpace_iff]
  rw [isHomeSpace_iff] at hhs
  intro q
  exact hhs.2 q (by rw [huniv]; exact Set.mem_univ q)

/-- Home-space refinement lemma: if `HS₁` is an `Init`-home space and every state in `HS₁`
can reach a state in `HS₂`, then `HS₂` is also an `Init`-home space. -/
theorem isHomeSpace_of_refinement {lts : Cslib.LTS State Label} {init hs₁ hs₂ : Set State}
    (h₁ : IsHomeSpace lts init hs₁) (href : ∀ q ∈ hs₁, ∃ h ∈ hs₂, lts.CanReach q h) :
    IsHomeSpace lts init hs₂ := by
  rw [isHomeSpace_iff] at h₁ ⊢
  refine ⟨h₁.1, fun q hq => ?_⟩
  rcases h₁.2 q hq with ⟨x, hx, hqx⟩
  rcases href x hx with ⟨y, hy, hxy⟩
  exact ⟨y, hy, canReach_trans hqx hxy⟩

/-- Property `\label{prop: inter-home}` (`main.tex:740-743`), part 1:
any superset of an `A`-home space is an `A`-home space. -/
theorem isHomeSpace_superset {lts : Cslib.LTS State Label} {A hs₁ hs₂ : Set State}
    (h₁ : IsHomeSpace lts A hs₁) (hsub : hs₁ ⊆ hs₂) : IsHomeSpace lts A hs₂ := by
  rw [isHomeSpace_iff] at h₁ ⊢
  exact ⟨h₁.1, fun q hq =>
    let ⟨h, hh, hqh⟩ := h₁.2 q hq
    ⟨h, hsub hh, hqh⟩⟩

/-- Property `\label{prop: inter-home}` (`main.tex:740-743`), part 2:
any `A`-home space is a `B`-home space for every nonempty subset `B ⊆ A`. -/
theorem isHomeSpace_subset_init {lts : Cslib.LTS State Label} {A B hs : Set State}
    (hA : IsHomeSpace lts A hs) (hBA : B ⊆ A) (hB : B.Nonempty) : IsHomeSpace lts B hs := by
  rw [isHomeSpace_iff] at hA ⊢
  exact ⟨hB, fun q hq => hA.2 q (reachabilitySet_mono hBA hq)⟩

/-- Property `\label{prop: inter-home}` (`main.tex:740-743`), part 3:
if `HS₁` is an `A₁`-home space and `HS₂` is an `A₂`-home space, then `HS₁ ∪ HS₂` is an
`(A₁ ∪ A₂)`-home space. -/
theorem isHomeSpace_union {lts : Cslib.LTS State Label} {A₁ A₂ hs₁ hs₂ : Set State}
    (h₁ : IsHomeSpace lts A₁ hs₁) (h₂ : IsHomeSpace lts A₂ hs₂) :
    IsHomeSpace lts (A₁ ∪ A₂) (hs₁ ∪ hs₂) := by
  rw [isHomeSpace_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1.mono Set.subset_union_left, fun q hq => ?_⟩
  rw [reachabilitySet_union] at hq
  rcases hq with hq₁ | hq₂
  · rcases h₁.2 q hq₁ with ⟨h, hh, hqh⟩
    exact ⟨h, Or.inl hh, hqh⟩
  · rcases h₂.2 q hq₂ with ⟨h, hh, hqh⟩
    exact ⟨h, Or.inr hh, hqh⟩

end HomeSpaceBasics

/-! ### Figure 1 Counterexample: Intersection of Home Spaces (`main.tex:744-754`) -/

section Fig1Counterexample

/-- Concrete 8-state LTS modeling Figure 1 (`main.tex:744-754`), with state space
`Q = {q₀, ..., q₇}` represented by `Fin 8`, having sink SCCs `{q₁}` and `{q₃, q₄, q₅}`
reachable from `q₀`, and `q₆ → q₇ → q₄`. -/
def fig1LTS : Cslib.LTS (Fin 8) Unit where
  Tr s _ s' :=
    (s = 0 ∧ (s' = 1 ∨ s' = 2 ∨ s' = 6)) ∨
    (s = 1 ∧ s' = 1) ∨
    (s = 2 ∧ s' = 3) ∨
    (s = 3 ∧ s' = 4) ∨
    (s = 4 ∧ s' = 5) ∨
    (s = 5 ∧ s' = 3) ∨
    (s = 6 ∧ s' = 7) ∨
    (s = 7 ∧ s' = 4)

/-- `HS₁ = {q₁, q₃, q₄}` from Figure 1 (`main.tex:750`). -/
def fig1HS₁ : Set (Fin 8) := {1, 3, 4}

/-- `HS₂ = {q₁, q₅}` from Figure 1 (`main.tex:750`). -/
def fig1HS₂ : Set (Fin 8) := {1, 5}

/-- `HS₃ = {q₁, q₃, q₅}` from Figure 1 (`main.tex:750`). -/
def fig1HS₃ : Set (Fin 8) := {1, 3, 5}

/-- `HS₄ = {q₁, q₄, q₇}` from Figure 1 (`main.tex:751`). -/
def fig1HS₄ : Set (Fin 8) := {1, 4, 7}

private theorem fig1_canReach_1_of_eq_1 {s : Fin 8} (h : fig1LTS.CanReach 1 s) : s = 1 := by
  rcases h with ⟨μs, hm⟩
  have hinv : fig1LTS.TrInv (fun x : Fin 8 => x = 1) := by
    rintro s₁ _ s₂ htr rfl
    rcases htr with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩
    · omega
    · exact h1
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  exact Cslib.LTS.mtrInv_of_trInv hinv 1 μs s hm rfl

private theorem fig1_cycle_closed {s : Fin 8} (h : fig1LTS.CanReach 3 s) :
    s = 3 ∨ s = 4 ∨ s = 5 := by
  rcases h with ⟨μs, hm⟩
  have hinv : fig1LTS.TrInv (fun x : Fin 8 => x = 3 ∨ x = 4 ∨ x = 5) := by
    intro s₁ _ s₂ htr hs₁
    rcases hs₁ with rfl | rfl | rfl
    · rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
        ⟨h0, _⟩ | ⟨h0, _⟩
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inl h1)
      · omega
      · omega
      · omega
      · omega
    · rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ |
        ⟨h0, _⟩ | ⟨h0, _⟩
      · omega
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inr h1)
      · omega
      · omega
      · omega
    · rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ |
        ⟨h0, _⟩ | ⟨h0, _⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl h1
      · omega
      · omega
  exact Cslib.LTS.mtrInv_of_trInv hinv 3 μs s hm (Or.inl rfl)

private theorem fig1_step_23 : fig1LTS.Tr 2 () 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
private theorem fig1_step_34 : fig1LTS.Tr 3 () 4 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
private theorem fig1_step_45 : fig1LTS.Tr 4 () 5 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
private theorem fig1_step_53 : fig1LTS.Tr 5 () 3 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
private theorem fig1_step_67 : fig1LTS.Tr 6 () 7 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
private theorem fig1_step_74 : fig1LTS.Tr 7 () 4 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
private theorem fig1_step_01 : fig1LTS.Tr 0 () 1 := Or.inl ⟨rfl, Or.inl rfl⟩
private theorem fig1_step_02 : fig1LTS.Tr 0 () 2 := Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩

private theorem fig1_reach_3_or_1 (q : Fin 8) :
    fig1LTS.CanReach q 1 ∨ fig1LTS.CanReach q 3 := by
  fin_cases q
  · exact Or.inl (canReach_of_tr fig1_step_01)
  · exact Or.inl (Cslib.LTS.CanReach.refl fig1LTS 1)
  · exact Or.inr (canReach_of_tr fig1_step_23)
  · exact Or.inr (Cslib.LTS.CanReach.refl fig1LTS 3)
  · exact Or.inr (canReach_stepL fig1_step_45 (canReach_of_tr fig1_step_53))
  · exact Or.inr (canReach_of_tr fig1_step_53)
  · exact Or.inr (canReach_stepL fig1_step_67 (canReach_stepL fig1_step_74
      (canReach_stepL fig1_step_45 (canReach_of_tr fig1_step_53))))
  · exact Or.inr (canReach_stepL fig1_step_74
      (canReach_stepL fig1_step_45 (canReach_of_tr fig1_step_53)))

private theorem fig1_canReach_3_4 : fig1LTS.CanReach 3 4 := canReach_of_tr fig1_step_34
private theorem fig1_canReach_3_5 : fig1LTS.CanReach 3 5 :=
  canReach_stepL fig1_step_34 (canReach_of_tr fig1_step_45)

/-- In Figure 1 (`main.tex:750`), `HS₁ = {q₁, q₃, q₄}` is a `{q₀}`-home space. -/
theorem fig1_hs₁_isHomeSpace : IsHomeSpace fig1LTS {0} fig1HS₁ := by
  rw [isHomeSpace_singleton_iff]
  intro q _
  rcases fig1_reach_3_or_1 q with h1 | h3
  · exact ⟨1, by simp [fig1HS₁], h1⟩
  · exact ⟨3, by simp [fig1HS₁], h3⟩

/-- In Figure 1 (`main.tex:750`), `HS₂ = {q₁, q₅}` is a `{q₀}`-home space. -/
theorem fig1_hs₂_isHomeSpace : IsHomeSpace fig1LTS {0} fig1HS₂ := by
  rw [isHomeSpace_singleton_iff]
  intro q _
  rcases fig1_reach_3_or_1 q with h1 | h3
  · exact ⟨1, by simp [fig1HS₂], h1⟩
  · exact ⟨5, by simp [fig1HS₂], canReach_trans h3 fig1_canReach_3_5⟩

/-- In Figure 1 (`main.tex:750`), `HS₃ = {q₁, q₃, q₅}` is a `{q₀}`-home space. -/
theorem fig1_hs₃_isHomeSpace : IsHomeSpace fig1LTS {0} fig1HS₃ :=
  isHomeSpace_superset fig1_hs₂_isHomeSpace fun x hx => by
    simp only [fig1HS₂, fig1HS₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-- In Figure 1 (`main.tex:745`), `HS₁ ∩ HS₃ = {q₁, q₃}` is a `{q₀}`-home space. -/
theorem fig1_hs₁_inter_hs₃_isHomeSpace : IsHomeSpace fig1LTS {0} (fig1HS₁ ∩ fig1HS₃) := by
  rw [isHomeSpace_singleton_iff]
  intro q _
  rcases fig1_reach_3_or_1 q with h1 | h3
  · exact ⟨1, by simp [fig1HS₁, fig1HS₃], h1⟩
  · exact ⟨3, by simp [fig1HS₁, fig1HS₃], h3⟩

/-- In Figure 1 (`main.tex:745`), `HS₁ ∩ HS₂ = {q₁}` is not a `{q₀}`-home space. -/
theorem fig1_hs₁_inter_hs₂_not_isHomeSpace : ¬ IsHomeSpace fig1LTS {0} (fig1HS₁ ∩ fig1HS₂) := by
  rw [isHomeSpace_singleton_iff]
  intro hall
  have h03 : fig1LTS.CanReach 0 3 := canReach_stepL fig1_step_02 (canReach_of_tr fig1_step_23)
  rcases hall 3 h03 with ⟨h, ⟨hh1, hh2⟩, h3h⟩
  have h1 : h = 1 := by
    simp only [fig1HS₁, fig1HS₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hh1 hh2
    omega
  subst h1
  have hcyc := fig1_cycle_closed h3h
  rcases hcyc with h | h | h <;> exact absurd h (by decide)

/-- In Figure 1 (`main.tex:745`), `q₁` is a home state. -/
theorem fig1_q1_isHomeState : IsHomeState fig1LTS 1 := by
  rw [isHomeState_iff]
  intro q hq
  rw [fig1_canReach_1_of_eq_1 hq]
  exact Cslib.LTS.CanReach.refl fig1LTS 1

/-- In Figure 1 (`main.tex:751`), `HS₄ = {q₁, q₄, q₇}` is both a `{q₀}`-home space and a
`{q₆}`-home space. -/
theorem fig1_hs₄_isHomeSpace :
    IsHomeSpace fig1LTS {0} fig1HS₄ ∧ IsHomeSpace fig1LTS {6} fig1HS₄ := by
  have hws : IsWellStructuredHomeSpace fig1LTS fig1HS₄ := by
    rw [isWellStructuredHomeSpace_iff]
    intro q
    rcases fig1_reach_3_or_1 q with h1 | h3
    · exact ⟨1, by simp [fig1HS₄], h1⟩
    · exact ⟨4, by simp [fig1HS₄], canReach_trans h3 fig1_canReach_3_4⟩
  exact ⟨isHomeSpace_of_isWellStructured hws (Set.singleton_nonempty 0),
    isHomeSpace_of_isWellStructured hws (Set.singleton_nonempty 6)⟩

/-- The intersection of two `Init`-home spaces is not necessarily an `Init`-home space
(`main.tex:744-745`). -/
theorem exists_homeSpace_inter_not_homeSpace :
    ∃ (State Label : Type) (lts : Cslib.LTS State Label) (q₀ : State) (hs₁ hs₂ : Set State),
      IsHomeSpace lts {q₀} hs₁ ∧ IsHomeSpace lts {q₀} hs₂ ∧
        ¬ IsHomeSpace lts {q₀} (hs₁ ∩ hs₂) :=
  ⟨Fin 8, Unit, fig1LTS, 0, fig1HS₁, fig1HS₂,
    fig1_hs₁_isHomeSpace, fig1_hs₂_isHomeSpace, fig1_hs₁_inter_hs₂_not_isHomeSpace⟩

end Fig1Counterexample

/-! ### Sinks, Sink SCCs, and Home State Characterizations (`main.tex:756-773`) -/

section SinksAndHomeStates

variable {State : Type u} {Label : Type v}

/-- Property (`main.tex:757-758`): if a sink `qf` lies in `RG(M, Init)`, then `qf` belongs to
every `Init`-home space. -/
theorem sink_mem_of_isHomeSpace {lts : Cslib.LTS State Label} {init hs : Set State} {qf : State}
    (hhs : IsHomeSpace lts init hs) (hqf : qf ∈ ReachabilitySet lts init)
    (hsink : IsSink lts qf) : qf ∈ hs := by
  rw [isHomeSpace_iff] at hhs
  rcases hhs.2 qf hqf with ⟨h, hh, hqfh⟩
  rw [← eq_of_isSink_of_canReach hsink hqfh]
  exact hh

/-- A reachable sink forms a singleton sink SCC. -/
theorem isSinkSCC_singleton_of_isSink {lts : Cslib.LTS State Label} {init : Set State} {qf : State}
    (hqf : qf ∈ ReachabilitySet lts init) (hsink : IsSink lts qf) :
    IsSinkSCC lts init {qf} := by
  rw [isSinkSCC_iff, isSCC_iff]
  refine ⟨⟨Set.singleton_nonempty qf, Set.singleton_subset_iff.mpr hqf, qf, rfl, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, mutuallyReachable_iff]
    constructor
    · rintro rfl
      exact ⟨hqf, Cslib.LTS.CanReach.refl lts v, Cslib.LTS.CanReach.refl lts v⟩
    · rintro ⟨_, hqfv, _⟩
      exact eq_of_isSink_of_canReach hsink hqfv
  · rintro u hu μ v htr
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact False.elim (hsink μ v htr)

/-- Property (`main.tex:759-760`, including footnote 5 for finite or infinite reachability graphs):
every `Init`-home space contains at least one element of every sink SCC of `RG(M, Init)`. -/
theorem sinkSCC_inter_nonempty_of_isHomeSpace {lts : Cslib.LTS State Label} {init hs C : Set State}
    (hhs : IsHomeSpace lts init hs) (hC : IsSinkSCC lts init C) : (hs ∩ C).Nonempty := by
  rw [isHomeSpace_iff] at hhs
  have hC' := (isSinkSCC_iff.mp hC).1
  rw [isSCC_iff] at hC'
  rcases hC'.1 with ⟨u, hu⟩
  rcases hhs.2 u (hC'.2.1 hu) with ⟨h, hh, huh⟩
  exact ⟨h, hh, isSinkSCC_closed_of_canReach hC hu huh⟩

/-- Property `\label{home-state}` (`main.tex:764-773`): for a model `M` with single initial state
`q₀`, the following are equivalent:
(i) `q₀` is a home state,
(ii) every reachable state is a home state,
(iii) the reachability graph `RG(M, {q₀})` is strongly connected. -/
theorem isHomeState_tfae (lts : Cslib.LTS State Label) (q₀ : State) :
    List.TFAE
      [ IsHomeState lts q₀,
        ∀ q ∈ ReachabilitySet lts {q₀}, IsHomeState lts q,
        IsStronglyConnectedOn lts (ReachabilitySet lts {q₀}) ] := by
  tfae_have 1 → 3 := by
    intro h0
    rw [isStronglyConnectedOn_iff]
    intro u hu v hv
    rw [isHomeState_iff] at h0
    rw [mem_reachabilitySet_singleton_iff] at hu hv
    exact canReach_trans (h0 u hu) hv
  tfae_have 3 → 2 := by
    intro hsc s hs
    rw [isStronglyConnectedOn_iff] at hsc
    rw [isHomeState_iff]
    intro q hsq
    have hq : q ∈ ReachabilitySet lts {q₀} := reachabilitySet_closed_of_canReach hs hsq
    exact hsc q hq s hs
  tfae_have 2 → 1 := by
    intro hall
    exact hall q₀ (subset_reachabilitySet lts {q₀} rfl)
  tfae_finish

/-- Equivalence between strong connectivity on `ReachabilitySet lts {q₀}` and strong connectivity
of the induced `Cslib.LTS.generatedBy q₀` reachability graph. -/
theorem isStronglyConnectedOn_iff_generatedBy (lts : Cslib.LTS State Label) (q₀ : State) :
    IsStronglyConnectedOn lts (ReachabilitySet lts {q₀}) ↔
      ∀ u v : { s : State // lts.CanReach q₀ s }, (lts.generatedBy q₀).CanReach u v := by
  rw [isStronglyConnectedOn_iff]
  constructor
  · intro hsc u v
    exact (canReach_generatedBy_iff u v).mpr
      (hsc u.1 (mem_reachabilitySet_singleton_iff.mpr u.2)
        v.1 (mem_reachabilitySet_singleton_iff.mpr v.2))
  · intro hgen u hu v hv
    rw [mem_reachabilitySet_singleton_iff] at hu hv
    exact (canReach_generatedBy_iff ⟨u, hu⟩ ⟨v, hv⟩).mp (hgen ⟨u, hu⟩ ⟨v, hv⟩)

/-- Sharp repair of the parenthetical "(then there is no sink)" in Property `\label{home-state}`
(`main.tex:769`): if `q₀` is a home state and `q₀` itself is not a sink, then no reachable state
is a sink. -/
theorem no_sink_of_isHomeState_of_not_isSink {lts : Cslib.LTS State Label} {q₀ : State}
    (hhome : IsHomeState lts q₀) (hnot : ¬ IsSink lts q₀) :
    ∀ q ∈ ReachabilitySet lts {q₀}, ¬ IsSink lts q := by
  intro q hq hsink
  rw [isHomeState_iff] at hhome
  rw [mem_reachabilitySet_singleton_iff] at hq
  have hqq₀ : lts.CanReach q q₀ := hhome q hq
  have heq : q₀ = q := eq_of_isSink_of_canReach hsink hqq₀
  exact hnot (heq ▸ hsink)

/-- Sharp repair of the parenthetical "(then there is no sink)" in Property `\label{home-state}`
(`main.tex:769`): if `q₀` is a home state and `RS(M, {q₀})` has at least two states, then no
reachable state is a sink. -/
theorem no_sink_of_isHomeState_of_nontrivial {lts : Cslib.LTS State Label} {q₀ : State}
    (hhome : IsHomeState lts q₀) (hnt : (ReachabilitySet lts {q₀}).Nontrivial) :
    ∀ q ∈ ReachabilitySet lts {q₀}, ¬ IsSink lts q := by
  apply no_sink_of_isHomeState_of_not_isSink hhome
  intro hsink
  rcases hnt with ⟨a, ha, b, hb, hab⟩
  rw [mem_reachabilitySet_singleton_iff] at ha hb
  have ha' : a = q₀ := eq_of_isSink_of_canReach hsink ha
  have hb' : b = q₀ := eq_of_isSink_of_canReach hsink hb
  exact hab (ha'.trans hb'.symm)

/-- Counterexample showing that the unrestricted parenthetical "(then there is no sink)" in
Property `\label{home-state}` (`main.tex:769`) fails on a 1-state Petri net with no transitions:
the initial marking is a home state yet is itself a sink. -/
theorem exists_isHomeState_and_isSink :
    ∃ (pn : PetriNet (Fin 1) Empty) (q₀ : Fin 1 → ℕ),
      IsHomeState pn.toLTS q₀ ∧ q₀ ∈ ReachabilitySet pn.toLTS {q₀} ∧ IsSink pn.toLTS q₀ := by
  let pn : PetriNet (Fin 1) Empty := ⟨fun _ t => t.elim, fun _ t => t.elim⟩
  let q₀ : Fin 1 → ℕ := fun _ => 0
  have hsink : IsSink pn.toLTS q₀ := fun t _ _ => t.elim
  refine ⟨pn, q₀, ?_, subset_reachabilitySet pn.toLTS {q₀} rfl, hsink⟩
  rw [isHomeState_iff]
  intro q hq
  rw [eq_of_isSink_of_canReach hsink hq]
  exact Cslib.LTS.CanReach.refl pn.toLTS q₀

end SinksAndHomeStates

/-! ### Home Spaces, Semiflows, and Liveness (`main.tex:775-821`) -/

section LivenessAndSemiflowHomeSpaces

variable {State : Type u} {Label : Type v}

/-- Property (`main.tex:782-783`): a transition `t` is live iff `Dom(t)` is a home space. -/
theorem isLiveTransition_iff_dom_isHomeSpace {lts : Cslib.LTS State Label} {init : Set State}
    {t : Label} :
    IsLiveTransition lts init t ↔ IsHomeSpace lts init (TransDom lts t) := by
  rw [isLiveTransition_iff, isHomeSpace_iff]
  constructor
  · rintro ⟨hinit, hlive⟩
    refine ⟨hinit, fun q hq => ?_⟩
    rcases hlive q hq with ⟨q₁, q₂, hqq₁, htr⟩
    exact ⟨q₁, mem_transDom_iff.mpr ⟨q₂, htr⟩, hqq₁⟩
  · rintro ⟨hinit, hhs⟩
    refine ⟨hinit, fun q hq => ?_⟩
    rcases hhs q hq with ⟨q₁, hq₁, hqq₁⟩
    rcases mem_transDom_iff.mp hq₁ with ⟨q₂, htr⟩
    exact ⟨q₁, q₂, hqq₁, htr⟩

/-- Property (`main.tex:785`): if `Dom(t)` is an `Init`-home space, then `Im(t)` is also an
`Init`-home space. -/
theorem im_isHomeSpace_of_dom_isHomeSpace {lts : Cslib.LTS State Label} {init : Set State}
    {t : Label} (hdom : IsHomeSpace lts init (TransDom lts t)) :
    IsHomeSpace lts init (TransIm lts t) := by
  refine isHomeSpace_of_refinement hdom fun q hq => ?_
  rcases mem_transDom_iff.mp hq with ⟨q', htr⟩
  exact ⟨q', mem_transIm_iff.mpr ⟨q, htr⟩, canReach_of_tr htr⟩

/-- Property `\label{prop: home-state-liveness}` (`main.tex:790-799`), general part:
if `q₀` is a home state, then a transition `t` is live iff it appears as a label in
`LRG(M, q₀)`. -/
theorem isLiveTransition_iff_appearsInLRG_of_isHomeState {lts : Cslib.LTS State Label}
    {q₀ : State} {t : Label} (hhome : IsHomeState lts q₀) :
    IsLiveTransition lts {q₀} t ↔ AppearsInLRG lts q₀ t := by
  rw [isLiveTransition_iff, appearsInLRG_iff]
  constructor
  · rintro ⟨_, hlive⟩
    rcases hlive q₀ (subset_reachabilitySet lts {q₀} rfl) with ⟨q₁, q₂, hq₀q₁, htr⟩
    exact ⟨q₁, mem_reachabilitySet_singleton_iff.mpr hq₀q₁, q₂, htr⟩
  · rintro ⟨q₁, hq₁, q₂, htr⟩
    refine ⟨Set.singleton_nonempty q₀, fun q hq => ?_⟩
    rw [isHomeState_iff] at hhome
    rw [mem_reachabilitySet_singleton_iff] at hq hq₁
    exact ⟨q₁, q₂, canReach_trans (hhome q hq) hq₁, htr⟩

/-- Property `\label{prop: home-state-liveness}` (`main.tex:794`):
if `q₀` is a home state, then any transition enabled at `q₀` is live. -/
theorem isLiveTransition_of_enabled_of_isHomeState {lts : Cslib.LTS State Label}
    {q₀ : State} {t : Label} (hhome : IsHomeState lts q₀) (hen : lts.HasOutLabel q₀ t) :
    IsLiveTransition lts {q₀} t := by
  rw [isLiveTransition_iff_appearsInLRG_of_isHomeState hhome, appearsInLRG_iff]
  rcases hen with ⟨q₂, htr⟩
  exact ⟨q₀, subset_reachabilitySet lts {q₀} rfl, q₂, htr⟩

variable {P : Type u} {T : Type v} [Fintype P]

/-- Property `\label{prop: inter-home-spaces}` (`main.tex:807-810`), part 1:
for any rational vector `f` (in particular `f ∈ ℱ`) and nonzero `α ∈ ℚ`,
`HS(α f, q₀) = HS(f, q₀)`. -/
theorem semiflowHomeSpace_smul (f : P → ℚ) (q₀ : P → ℕ) {α : ℚ} (hα : α ≠ 0) :
    semiflowHomeSpace (α • f) q₀ = semiflowHomeSpace f q₀ := by
  ext q
  simp only [mem_semiflowHomeSpace_iff, smul_dotProduct, smul_eq_mul]
  exact mul_right_inj' hα

/-- Property `\label{prop: inter-home-spaces}` (`main.tex:812`), part 2:
for any `f, g` and `α, β ∈ ℚ`, `HS(f, q₀) ∩ HS(g, q₀) ⊆ HS(α f + β g, q₀)`. -/
theorem semiflowHomeSpace_inter_subset_linearComb (f g : P → ℚ) (q₀ : P → ℕ) (α β : ℚ) :
    semiflowHomeSpace f q₀ ∩ semiflowHomeSpace g q₀ ⊆
      semiflowHomeSpace (α • f + β • g) q₀ := by
  rintro q ⟨hf, hg⟩
  simp only [mem_semiflowHomeSpace_iff, add_dotProduct, smul_dotProduct, smul_eq_mul] at hf hg ⊢
  rw [hf, hg]

/-- For any integer semiflow `f ∈ ℱ`, `HS(f, q₀)` is a `{q₀}`-home space (`main.tex:805`). -/
theorem semiflowHomeSpace_isHomeSpace {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) (q₀ : P → ℕ) :
    IsHomeSpace pn.toLTS {q₀} (semiflowHomeSpace (fun p => (f p : ℚ)) q₀) := by
  rw [isHomeSpace_singleton_iff]
  intro q hq
  refine ⟨q, ?_, Cslib.LTS.CanReach.refl pn.toLTS q⟩
  rw [mem_semiflowHomeSpace_int_iff]
  exact hf.dotProduct_eq (mem_reachabilitySet_singleton_iff.mpr hq)

/-- Property `\label{prop: inter-home-spaces}` (`main.tex:812`), part 3:
for any two integer semiflows `f, g ∈ ℱ`, `HS(f, q₀) ∩ HS(g, q₀)` is a `{q₀}`-home space. -/
theorem semiflowHomeSpace_inter_isHomeSpace {pn : PetriNet P T} {f g : P → ℤ}
    (hf : pn.IsSemiflow f) (hg : pn.IsSemiflow g) (q₀ : P → ℕ) :
    IsHomeSpace pn.toLTS {q₀}
      (semiflowHomeSpace (fun p => (f p : ℚ)) q₀ ∩
        semiflowHomeSpace (fun p => (g p : ℚ)) q₀) := by
  rw [isHomeSpace_singleton_iff]
  intro q hq
  have hq' : q ∈ ReachabilitySet pn.toLTS {q₀} := mem_reachabilitySet_singleton_iff.mpr hq
  refine ⟨q, ⟨?_, ?_⟩, Cslib.LTS.CanReach.refl pn.toLTS q⟩
  · exact mem_semiflowHomeSpace_int_iff.mpr (hf.dotProduct_eq hq')
  · exact mem_semiflowHomeSpace_int_iff.mpr (hg.dotProduct_eq hq')

end LivenessAndSemiflowHomeSpaces

end Papers.arxiv_2403_11779
