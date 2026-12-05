module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 1", arXiv:2405.12551, https://arxiv.org/abs/2405.12551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2405_12551.DependencyTrace
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# IEP Partitions `s = [ax, th, ud]`, Proof Networks, and Action 1–3 Transitions

Formalizes the partition states and transition dynamics from Sections 2, 3, 4, and 5 of
G. Pantelis, *"RA: A machine based rational agent, Part 1"* (`arXiv:2405.12551`):

- Three-way partitions `s = [ax, th, ud]` of known IEPs (`IEPPartition`, Section 2,
  `paper.md:66-71`; Section 3, `paper.md:82-86`), complete vs. incomplete partitions
  (`IEPPartition.IsComplete`, `IEPPartition.IsIncomplete`), and exact finite state-space
  cardinality `3 ^ U.card` (and `2 ^ U.card` for complete partitions; `card_partitions_on`,
  `card_complete_partitions_on`, `paper.md:86`).
- Proof partitions (`ProofPartition`) equipping `s = [ax, th, ud]` with theorem connection lists
  `tcl[k]` obeying the invariants of `paper.md:90, 132, 138-140` (empty `tcl` for `ax` and `ud`;
  unproved IEPs belong to `ax` iff employed in at least one theorem proof).
- Axiom grounding (`exists_normal_dep_of_tcl_ne_nil`, `exists_axiom_dep_of_all_th_nonempty`)
  via `Cslib.Foundations.Relation.Termination.to_normalizing`, and semantic soundness propagation
  under proof independence (`sound_of_independent`).
- Exact Action 1–3 state transitions (`paper.md:71, 90, 124, 132, 136, 159`):
  - Action 1 (`addConjecture`): inserting a new conjecture into `ud` preserves independence.
  - Action 3 (`recordProof`): recording a proof updates `tcl[k]`, promotes used underivables to
    `ax`, relabels axioms as theorems (`paper.md:159`), and preserves global independence iff the
    new proof of `k` is independent (`isIndependentPartition_recordProof_iff`).
  - Action 2 (`discardInvalid`): discarding an invalid conjecture and all theorems transitively
    depending on it (`paper.md:124`) leaves surviving proofs closed, never promotes invalidated
    theorems into `ax` (`discardInvalid_ax_subset`), preserves acyclicity, and restores theorem
    soundness (`sound_discardInvalid`).
-/

public section

namespace Papers.arxiv_2405_12551

open Cslib.Algorithms.Lean.DFS

/-! ## IEP role classification and 3-way partitions `s = [ax, th, ud]` -/

/-- Classification of a known IEP in the partition `s = [ax, th, ud]` (Section 2,
`paper.md:66-71`). -/
inductive IEPRole where
  /-- Axiom (`ax`): unproved IEP employed in the proof of at least one theorem. -/
  | ax : IEPRole
  /-- Theorem (`th`): IEP with a known proof. -/
  | th : IEPRole
  /-- Underivable (`ud`): IEP with no known proof and not employed as an axiom. -/
  | ud : IEPRole
  deriving DecidableEq, Repr

/-- Explicit equivalence between `IEPRole` and `Fin 3`. -/
def iepRoleEquivFin3 : IEPRole ≃ Fin 3 where
  toFun
    | .ax => 0
    | .th => 1
    | .ud => 2
  invFun
    | ⟨0, _⟩ => .ax
    | ⟨1, _⟩ => .th
    | ⟨2, _⟩ => .ud
  left_inv r := by cases r <;> rfl
  right_inv i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

instance instFintypeIEPRole : Fintype IEPRole :=
  Fintype.ofEquiv (Fin 3) iepRoleEquivFin3.symm

/-- There are exactly 3 roles (`ax`, `th`, `ud`) in an IEP partition. -/
theorem card_iepRole : Fintype.card IEPRole = 3 := by
  change Fintype.card IEPRole = Fintype.card (Fin 3)
  exact Fintype.card_congr iepRoleEquivFin3

/-- A three-way partition `s = [ax, th, ud]` of the finite set `known` of known IEPs
(Section 2, `paper.md:66-71`; Section 3, `paper.md:82-86`). -/
@[ext]
structure IEPPartition (ι : Type*) [DecidableEq ι] where
  /-- All currently known IEP labels. -/
  known : Finset ι
  /-- Axiom labels `ax`. -/
  ax : Finset ι
  /-- Theorem labels `th`. -/
  th : Finset ι
  /-- Underivable labels `ud`. -/
  ud : Finset ι
  /-- `ax` and `th` are disjoint. -/
  disjoint_ax_th : Disjoint ax th
  /-- `ax` and `ud` are disjoint. -/
  disjoint_ax_ud : Disjoint ax ud
  /-- `th` and `ud` are disjoint. -/
  disjoint_th_ud : Disjoint th ud
  /-- `ax ∪ th ∪ ud` equals the full set of known IEPs. -/
  union_eq_known : ax ∪ th ∪ ud = known

section PartitionBasics

variable {ι : Type*} [DecidableEq ι]

/-- An application partition is complete when `ud` is empty (Section 3, `paper.md:86`). -/
def IEPPartition.IsComplete (p : IEPPartition ι) : Prop :=
  p.ud = ∅

/-- Characterization of `IEPPartition.IsComplete`. -/
theorem IEPPartition.isComplete_iff (p : IEPPartition ι) :
    p.IsComplete ↔ p.ud = ∅ :=
  Iff.rfl

/-- An application partition is incomplete when `ud` is nonempty (Section 3, `paper.md:86`). -/
def IEPPartition.IsIncomplete (p : IEPPartition ι) : Prop :=
  p.ud.Nonempty

/-- A partition is incomplete iff it is not complete (Section 3, `paper.md:86`). -/
theorem IEPPartition.isIncomplete_iff_not_isComplete (p : IEPPartition ι) :
    p.IsIncomplete ↔ ¬ p.IsComplete :=
  Finset.nonempty_iff_ne_empty

/-- Every axiom belongs to `known`. -/
theorem IEPPartition.ax_subset_known (p : IEPPartition ι) : p.ax ⊆ p.known := by
  rw [← p.union_eq_known]
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

/-- Every theorem belongs to `known`. -/
theorem IEPPartition.th_subset_known (p : IEPPartition ι) : p.th ⊆ p.known := by
  rw [← p.union_eq_known]
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)

/-- Every underivable belongs to `known`. -/
theorem IEPPartition.ud_subset_known (p : IEPPartition ι) : p.ud ⊆ p.known := by
  rw [← p.union_eq_known]
  intro x hx
  exact Finset.mem_union_right _ hx

/-- Every known IEP belongs to at least one of `ax`, `th`, or `ud`. -/
theorem IEPPartition.mem_known_iff (p : IEPPartition ι) {x : ι} :
    x ∈ p.known ↔ x ∈ p.ax ∨ x ∈ p.th ∨ x ∈ p.ud := by
  rw [← p.union_eq_known]
  simp only [Finset.mem_union, or_assoc]

/-- Bijection between 3-way partitions of a fixed finite IEP pool `U` and role assignments
`U → IEPRole`. -/
def IEPPartition.roleEquiv (U : Finset ι) :
    { p : IEPPartition ι // p.known = U } ≃ (U → IEPRole) where
  toFun p x :=
    if x.val ∈ p.val.ax then .ax
    else if x.val ∈ p.val.th then .th
    else .ud
  invFun f :=
    ⟨{ known := U
       ax := U.filter fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ = .ax else False
       th := U.filter fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ = .th else False
       ud := U.filter fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ = .ud else False
       disjoint_ax_th := by
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_filter] at hx1 hx2
         have h1 : f ⟨x, hx1.1⟩ = .ax := by simpa [hx1.1] using hx1.2
         have h2 : f ⟨x, hx1.1⟩ = .th := by simpa [hx1.1] using hx2.2
         exact absurd (h1.symm.trans h2) (by decide)
       disjoint_ax_ud := by
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_filter] at hx1 hx2
         have h1 : f ⟨x, hx1.1⟩ = .ax := by simpa [hx1.1] using hx1.2
         have h2 : f ⟨x, hx1.1⟩ = .ud := by simpa [hx1.1] using hx2.2
         exact absurd (h1.symm.trans h2) (by decide)
       disjoint_th_ud := by
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_filter] at hx1 hx2
         have h1 : f ⟨x, hx1.1⟩ = .th := by simpa [hx1.1] using hx1.2
         have h2 : f ⟨x, hx1.1⟩ = .ud := by simpa [hx1.1] using hx2.2
         exact absurd (h1.symm.trans h2) (by decide)
       union_eq_known := by
         ext x
         simp only [Finset.mem_union, Finset.mem_filter]
         constructor
         · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
         · intro hx
           cases hf : f ⟨x, hx⟩ with
           | ax => exact Or.inl (Or.inl ⟨hx, by simp [hx, hf]⟩)
           | th => exact Or.inl (Or.inr ⟨hx, by simp [hx, hf]⟩)
           | ud => exact Or.inr ⟨hx, by simp [hx, hf]⟩ }, rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    apply Subtype.ext
    ext x
    · rw [hp]
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hcond⟩
        simp only [hxU, ↓reduceDIte] at hcond
        by_cases hax : x ∈ p.ax
        · exact hax
        · by_cases hth : x ∈ p.th
          · simp [hax, hth] at hcond
          · simp [hax, hth] at hcond
      · intro hax
        have hxU : x ∈ U := hp ▸ p.ax_subset_known hax
        exact ⟨hxU, by simp [hxU, hax]⟩
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hcond⟩
        simp only [hxU, ↓reduceDIte] at hcond
        by_cases hax : x ∈ p.ax
        · simp [hax] at hcond
        · by_cases hth : x ∈ p.th
          · exact hth
          · simp [hax, hth] at hcond
      · intro hth
        have hxU : x ∈ U := hp ▸ p.th_subset_known hth
        have hnotax : x ∉ p.ax := Finset.disjoint_right.1 p.disjoint_ax_th hth
        exact ⟨hxU, by simp [hxU, hnotax, hth]⟩
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hcond⟩
        simp only [hxU, ↓reduceDIte] at hcond
        by_cases hax : x ∈ p.ax
        · simp [hax] at hcond
        · by_cases hth : x ∈ p.th
          · simp [hax, hth] at hcond
          · rcases (p.mem_known_iff.1 (hp.symm ▸ hxU)) with h1 | h2 | h3
            · exact absurd h1 hax
            · exact absurd h2 hth
            · exact h3
      · intro hud
        have hxU : x ∈ U := hp ▸ p.ud_subset_known hud
        have hnotax : x ∉ p.ax := Finset.disjoint_right.1 p.disjoint_ax_ud hud
        have hnotth : x ∉ p.th := Finset.disjoint_right.1 p.disjoint_th_ud hud
        exact ⟨hxU, by simp [hxU, hnotax, hnotth]⟩
  right_inv := by
    intro f
    funext ⟨x, hx⟩
    dsimp only
    cases hf : f ⟨x, hx⟩ with
    | ax => simp [Finset.mem_filter, hx, hf]
    | th => simp [Finset.mem_filter, hx, hf]
    | ud => simp [Finset.mem_filter, hx, hf]

/-- Finiteness of the set of 3-way IEP partitions over a finite pool `U` (Section 3,
`paper.md:86`). -/
@[instance_reducible]
def fintypePartitionsOn (U : Finset ι) : Fintype { p : IEPPartition ι // p.known = U } :=
  Fintype.ofEquiv (U → IEPRole) (IEPPartition.roleEquiv U).symm

/-- **Finite State-Space Cardinality** (Section 3, `paper.md:86`): a finite pool `U` of IEPs
admits finitely many distinct 3-way partitions `s = [ax, th, ud]`, namely `3 ^ U.card`. -/
theorem card_partitions_on (U : Finset ι) :
    @Fintype.card { p : IEPPartition ι // p.known = U } (fintypePartitionsOn U) = 3 ^ U.card := by
  let _ : Fintype { p : IEPPartition ι // p.known = U } := fintypePartitionsOn U
  rw [Fintype.card_congr (IEPPartition.roleEquiv U), Fintype.card_fun, card_iepRole,
    Fintype.card_coe]

/-- Bijection between complete (`ud = ∅`) partitions of `U` and boolean indicators `U → Bool`
(`true` for `ax`, `false` for `th`). -/
def IEPPartition.completeEquiv (U : Finset ι) :
    { p : IEPPartition ι // p.known = U ∧ p.IsComplete } ≃ (U → Bool) where
  toFun p x := decide (x.val ∈ p.val.ax)
  invFun f :=
    ⟨{ known := U
       ax := U.filter fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ = true else False
       th := U.filter fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ = false else False
       ud := ∅
       disjoint_ax_th := by
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_filter] at hx1 hx2
         have h1 : f ⟨x, hx1.1⟩ = true := by simpa [hx1.1] using hx1.2
         have h2 : f ⟨x, hx1.1⟩ = false := by simpa [hx1.1] using hx2.2
         exact Bool.noConfusion (h1.symm.trans h2)
       disjoint_ax_ud := Finset.disjoint_empty_right _
       disjoint_th_ud := Finset.disjoint_empty_right _
       union_eq_known := by
         ext x
         simp only [Finset.union_empty, Finset.mem_union, Finset.mem_filter]
         constructor
         · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
         · intro hx
           cases hf : f ⟨x, hx⟩ with
           | true => exact Or.inl ⟨hx, by simp [hx, hf]⟩
           | false => exact Or.inr ⟨hx, by simp [hx, hf]⟩ }, rfl, by simp [IEPPartition.IsComplete]⟩
  left_inv := by
    rintro ⟨p, hp, hcomp⟩
    apply Subtype.ext
    ext x
    · dsimp only
      rw [hp]
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hcond⟩
        simpa [hxU] using hcond
      · intro hax
        have hxU : x ∈ U := hp ▸ p.ax_subset_known hax
        exact ⟨hxU, by simp [hxU, hax]⟩
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxU, hcond⟩
        have hnotax : x ∉ p.ax := by simpa [hxU] using hcond
        rcases (p.mem_known_iff.1 (hp.symm ▸ hxU)) with h1 | h2 | h3
        · exact absurd h1 hnotax
        · exact h2
        · rw [IEPPartition.IsComplete] at hcomp
          rw [hcomp] at h3
          exact absurd h3 (Finset.notMem_empty x)
      · intro hth
        have hxU : x ∈ U := hp ▸ p.th_subset_known hth
        have hnotax : x ∉ p.ax := Finset.disjoint_right.1 p.disjoint_ax_th hth
        exact ⟨hxU, by simp [hxU, hnotax]⟩
    · rw [IEPPartition.IsComplete] at hcomp
      simp [hcomp]
  right_inv := by
    intro f
    funext ⟨x, hx⟩
    simp [Finset.mem_filter, hx]

/-- Finiteness of the set of complete (`ud = ∅`) partitions over a finite pool `U`. -/
@[instance_reducible]
def fintypeCompletePartitionsOn (U : Finset ι) :
    Fintype { p : IEPPartition ι // p.known = U ∧ p.IsComplete } :=
  Fintype.ofEquiv (U → Bool) (IEPPartition.completeEquiv U).symm

/-- Exact cardinality of complete (`ud = ∅`) partitions of a finite IEP pool `U`: `2 ^ U.card`. -/
theorem card_complete_partitions_on (U : Finset ι) :
    @Fintype.card { p : IEPPartition ι // p.known = U ∧ p.IsComplete }
      (fintypeCompletePartitionsOn U) = 2 ^ U.card := by
  let _ : Fintype { p : IEPPartition ι // p.known = U ∧ p.IsComplete } :=
    fintypeCompletePartitionsOn U
  rw [Fintype.card_congr (IEPPartition.completeEquiv U), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

end PartitionBasics

/-! ## Proof partitions equipped with theorem connection lists `tcl` (Sections 2–5) -/

/-- A full RA proof partition combining `s = [ax, th, ud]` with theorem connection lists `tcl`
obeying the invariants of Sections 3 and 5 (`paper.md:90, 132, 138-140`). -/
@[ext]
structure ProofPartition (ι : Type*) [DecidableEq ι] extends IEPPartition ι where
  /-- Theorem connection list `tcl[k]` of IEPs explicitly employed in the proof of `k`. -/
  tcl : ι → List ι
  /-- Every entry of `tcl[k]` is a known IEP (`paper.md:138`). -/
  tcl_subset_known : ∀ k, ∀ j ∈ tcl k, j ∈ known
  /-- Non-theorems (including all elements of `ax` and `ud`) have empty connection lists
  (`paper.md:140`). -/
  tcl_eq_nil_of_not_th : ∀ k, k ∉ th → tcl k = []
  /-- Every theorem connection list is duplicate-free. -/
  tcl_nodup : ∀ k, (tcl k).Nodup
  /-- An unproved known IEP is classified as an axiom iff it is employed in the proof of at
  least one theorem (`paper.md:90, 132`). -/
  mem_ax_iff_used : ∀ k ∈ known, k ∉ th → (k ∈ ax ↔ ∃ t ∈ th, k ∈ tcl t)

section ProofPartitionTheory

variable {ι : Type*} [DecidableEq ι]

/-- Elements of `ax` have empty theorem connection lists (Section 5, `paper.md:140`). -/
theorem ProofPartition.tcl_eq_nil_of_mem_ax (s : ProofPartition ι) {k : ι} (hk : k ∈ s.ax) :
    s.tcl k = [] :=
  s.tcl_eq_nil_of_not_th k (Finset.disjoint_left.1 s.disjoint_ax_th hk)

/-- Elements of `ud` have empty theorem connection lists (Section 5, `paper.md:140`). -/
theorem ProofPartition.tcl_eq_nil_of_mem_ud (s : ProofPartition ι) {k : ι} (hk : k ∈ s.ud) :
    s.tcl k = [] :=
  s.tcl_eq_nil_of_not_th k (Finset.disjoint_right.1 s.disjoint_th_ud hk)

/-- Every direct dependency appearing in `s.tcl k` belongs to `s.ax ∪ s.th` (never `s.ud`). -/
theorem ProofPartition.mem_ax_or_th_of_mem_tcl (s : ProofPartition ι) {k j : ι}
    (hj : j ∈ s.tcl k) : j ∈ s.ax ∨ j ∈ s.th := by
  have hk_th : k ∈ s.th := by
    by_contra hnot
    rw [s.tcl_eq_nil_of_not_th k hnot] at hj
    exact List.not_mem_nil hj
  by_cases hjth : j ∈ s.th
  · exact Or.inr hjth
  · left
    exact (s.mem_ax_iff_used j (s.tcl_subset_known k j hj) hjth).2 ⟨k, hk_th, hj⟩

/-- Every transitive dependency traced from `k` belongs to `s.ax ∪ s.th`. -/
theorem ProofPartition.mem_ax_or_th_of_transGen (s : ProofPartition ι) {k y : ι}
    (h : Relation.TransGen (Edge s.tcl) k y) : y ∈ s.ax ∨ y ∈ s.th := by
  cases h with
  | single hky => exact s.mem_ax_or_th_of_mem_tcl hky
  | tail _ hzy => exact s.mem_ax_or_th_of_mem_tcl hzy

/-- A proof partition is globally independent when every IEP's proof is independent according to
Section 5 (`paper.md:157`). -/
def ProofPartition.IsIndependentPartition [Fintype ι] (s : ProofPartition ι) : Prop :=
  ∀ k, IsIndependent s.tcl k

/-- Global independence of a `ProofPartition` is equivalent to acyclicity of `Edge s.tcl`. -/
theorem ProofPartition.isIndependentPartition_iff_acyclic [Fintype ι] (s : ProofPartition ι) :
    s.IsIndependentPartition ↔ Relation.Acyclic (Edge s.tcl) :=
  forall_isIndependent_iff_acyclic s.tcl

/-- **Normal-Dependency Grounding Theorem**: In an independent finite proof partition, every
theorem with nonempty connection list `tcl[t] ≠ []` transitively depends on at least one normal
element `b ∈ ax ∪ th` with `tcl[b] = []` (proved via `Cslib`'s `Terminating.to_normalizing`). -/
theorem ProofPartition.exists_normal_dep_of_tcl_ne_nil [Fintype ι] (s : ProofPartition ι)
    (hind : s.IsIndependentPartition) {t : ι} (hne : s.tcl t ≠ []) :
    ∃ b ∈ traceDeps s.tcl t,
      Relation.Normal (Edge s.tcl) b ∧ (b ∈ s.ax ∨ b ∈ s.th) := by
  obtain ⟨u, hu⟩ : ∃ u, u ∈ s.tcl t := List.exists_mem_of_ne_nil (s.tcl t) hne
  have hterm : Relation.Terminating (Edge s.tcl) :=
    (forall_isIndependent_iff_terminating s.tcl).1 hind
  obtain ⟨b, hub, hnorm⟩ := hterm.to_normalizing u
  have htb : Relation.TransGen (Edge s.tcl) t b := Relation.TransGen.head' hu hub
  exact ⟨b, (mem_traceDeps_iff s.tcl t b).2 htb, hnorm, s.mem_ax_or_th_of_transGen htb⟩

/-- **Axiom Grounding Theorem**: In an independent finite proof partition where every theorem
employs at least one IEP (`∀ u ∈ s.th, s.tcl u ≠ []`), every theorem transitively depends on at
least one axiom in `s.ax`. -/
theorem ProofPartition.exists_axiom_dep_of_all_th_nonempty [Fintype ι] (s : ProofPartition ι)
    (hind : s.IsIndependentPartition) (hnonempty : ∀ u ∈ s.th, s.tcl u ≠ [])
    {t : ι} (ht : t ∈ s.th) :
    ∃ a ∈ s.ax, a ∈ traceDeps s.tcl t := by
  obtain ⟨b, hb_dep, hnorm, hb_ax_th⟩ :=
    s.exists_normal_dep_of_tcl_ne_nil hind (hnonempty t ht)
  rcases hb_ax_th with hb_ax | hb_th
  · exact ⟨b, hb_ax, hb_dep⟩
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil (s.tcl b) (hnonempty b hb_th)
    exact absurd ⟨w, hw⟩ hnorm

/-- **Soundness Propagation Theorem** (Sections 4 & 5): In an independent finite proof partition,
if every axiom is sound and every theorem's proof rule is locally sound, then every theorem in
`s.th` is sound. -/
theorem ProofPartition.sound_of_independent [Fintype ι] (s : ProofPartition ι)
    (hind : s.IsIndependentPartition) (Sound : ι → Prop)
    (hax : ∀ a ∈ s.ax, Sound a)
    (hstep : ∀ t ∈ s.th, (∀ j ∈ s.tcl t, Sound j) → Sound t) :
    ∀ t ∈ s.th, Sound t := by
  have hterm : Relation.Terminating (Edge s.tcl) :=
    (forall_isIndependent_iff_terminating s.tcl).1 hind
  have hall : ∀ x, (x ∈ s.ax ∨ x ∈ s.th) → Sound x := by
    intro x
    refine WellFounded.induction (C := fun x ↦ (x ∈ s.ax ∨ x ∈ s.th) → Sound x) hterm x ?_
    intro u ih hu
    rcases hu with hu_ax | hu_th
    · exact hax u hu_ax
    · refine hstep u hu_th fun j hj ↦ ih j hj (s.mem_ax_or_th_of_mem_tcl hj)
  exact fun t ht ↦ hall t (Or.inr ht)

/-! ## Action 1: Introducing a new conjecture (`paper.md:71, 90`) -/

/-- Action 1: add a newly conjectured IEP `c ∉ s.known` to `ud` with empty connection list. -/
def ProofPartition.addConjecture (s : ProofPartition ι) (c : ι) (hc : c ∉ s.known) :
    ProofPartition ι where
  known := insert c s.known
  ax := s.ax
  th := s.th
  ud := insert c s.ud
  disjoint_ax_th := s.disjoint_ax_th
  disjoint_ax_ud := Finset.disjoint_insert_right.2
    ⟨fun h ↦ hc (s.ax_subset_known h), s.disjoint_ax_ud⟩
  disjoint_th_ud := Finset.disjoint_insert_right.2
    ⟨fun h ↦ hc (s.th_subset_known h), s.disjoint_th_ud⟩
  union_eq_known := by
    rw [Finset.union_insert, s.union_eq_known]
  tcl := s.tcl
  tcl_subset_known := fun k j hj ↦ Finset.mem_insert_of_mem (s.tcl_subset_known k j hj)
  tcl_eq_nil_of_not_th := s.tcl_eq_nil_of_not_th
  tcl_nodup := s.tcl_nodup
  mem_ax_iff_used := by
    intro k hk hkth
    rcases Finset.mem_insert.1 hk with rfl | hkold
    · constructor
      · intro hcax
        exact absurd (s.ax_subset_known hcax) hc
      · rintro ⟨t, _, hct⟩
        exact absurd (s.tcl_subset_known t k hct) hc
    · exact s.mem_ax_iff_used k hkold hkth

/-- Introducing a new conjecture preserves global proof independence. -/
theorem ProofPartition.isIndependentPartition_addConjecture [Fintype ι] (s : ProofPartition ι)
    (c : ι) (hc : c ∉ s.known) (hind : s.IsIndependentPartition) :
    (s.addConjecture c hc).IsIndependentPartition :=
  hind

/-! ## Action 3: Recording a proof, axiom promotion, and axiom-to-theorem relabeling -/

/-- Action 3 (`paper.md:71, 90, 132, 136, 159`): record a proof of known IEP `k` with theorem
connection list `L`, placing `k` in `th` (relabeling `k` from `ud` or `ax` to `th`) and
reclassifying unproved known IEPs into `ax` (employed by some theorem) vs. `ud` (unemployed). -/
def ProofPartition.recordProof (s : ProofPartition ι) (k : ι) (hk : k ∈ s.known)
    (L : List ι) (hL_nd : L.Nodup) (hL_sub : ∀ y ∈ L, y ∈ s.known) :
    ProofPartition ι :=
  let th' := insert k s.th
  let tcl' := Function.update s.tcl k L
  let unproved := s.known \ th'
  { known := s.known
    ax := unproved.filter fun x ↦ ∃ t ∈ th', x ∈ tcl' t
    th := th'
    ud := unproved.filter fun x ↦ ¬ ∃ t ∈ th', x ∈ tcl' t
    disjoint_ax_th := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx1).1).2 hx2
    disjoint_ax_ud := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.1 hx2).2 (Finset.mem_filter.1 hx1).2
    disjoint_th_ud := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx2).1).2 hx1
    union_eq_known := by
      ext x
      simp only [unproved, th', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((⟨⟨hx, _⟩, _⟩ | hxth) | ⟨⟨hx, _⟩, _⟩)
        · exact hx
        · rcases Finset.mem_insert.1 hxth with rfl | hxold
          · exact hk
          · exact s.th_subset_known hxold
        · exact hx
      · intro hx
        by_cases hxth : x ∈ insert k s.th
        · exact Or.inl (Or.inr hxth)
        · by_cases hused : ∃ t ∈ insert k s.th, x ∈ tcl' t
          · exact Or.inl (Or.inl ⟨⟨hx, hxth⟩, hused⟩)
          · exact Or.inr ⟨⟨hx, hxth⟩, hused⟩
    tcl := tcl'
    tcl_subset_known := by
      intro u j hj
      by_cases huk : u = k
      · subst huk
        have hjL : j ∈ L := by simpa [tcl'] using hj
        exact hL_sub j hjL
      · have hj' : j ∈ s.tcl u := by simpa [tcl', Function.update_of_ne huk] using hj
        exact s.tcl_subset_known u j hj'
    tcl_eq_nil_of_not_th := by
      intro u hu
      have huk : u ≠ k := fun h ↦ hu (h ▸ Finset.mem_insert_self k s.th)
      have huth : u ∉ s.th := fun h ↦ hu (Finset.mem_insert_of_mem h)
      simp [tcl', Function.update_of_ne huk, s.tcl_eq_nil_of_not_th u huth]
    tcl_nodup := by
      intro u
      by_cases huk : u = k
      · subst huk
        simpa [tcl'] using hL_nd
      · simpa [tcl', Function.update_of_ne huk] using s.tcl_nodup u
    mem_ax_iff_used := by
      intro x hx hxth
      simp only [unproved, th', Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hx, hxth⟩, h⟩⟩ }

/-- After `recordProof`, the proved IEP `k` belongs to `th` and not to `ax` (axiom-to-theorem
relabeling, Section 5, `paper.md:159`). -/
theorem ProofPartition.mem_th_and_not_ax_recordProof (s : ProofPartition ι) (k : ι)
    (hk : k ∈ s.known) (L : List ι) (hL_nd : L.Nodup) (hL_sub : ∀ y ∈ L, y ∈ s.known) :
    let s' := s.recordProof k hk L hL_nd hL_sub
    k ∈ s'.th ∧ k ∉ s'.ax := by
  dsimp only [ProofPartition.recordProof]
  refine ⟨Finset.mem_insert_self k s.th, ?_⟩
  simp

/-- Any underivable `u ∈ s.ud` (distinct from `k`) explicitly employed in `L` is promoted to
`ax` (Section 3, `paper.md:90`; Section 5, `paper.md:132`). -/
theorem ProofPartition.mem_ax_recordProof_of_mem_ud (s : ProofPartition ι) (k : ι)
    (hk : k ∈ s.known) (L : List ι) (hL_nd : L.Nodup) (hL_sub : ∀ y ∈ L, y ∈ s.known)
    {u : ι} (hu : u ∈ s.ud) (huk : u ≠ k) (huL : u ∈ L) :
    u ∈ (s.recordProof k hk L hL_nd hL_sub).ax := by
  dsimp only [ProofPartition.recordProof]
  refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨s.ud_subset_known hu, ?_⟩, ?_⟩
  · intro hmem
    rcases Finset.mem_insert.1 hmem with rfl | hth
    · exact huk rfl
    · exact Finset.disjoint_right.1 s.disjoint_th_ud hu hth
  · exact ⟨k, Finset.mem_insert_self k s.th, by simpa using huL⟩

/-- **Acyclicity Preservation for Action 3** (Section 5, `paper.md:132, 136, 159`): starting from
an independent proof partition `s`, recording a proof `L` for `k` yields an independent proof
partition iff the new proof of `k` is independent (equivalently, no `y ∈ L` equals `k` or
transitively depends on `k`). -/
theorem ProofPartition.isIndependentPartition_recordProof_iff [Fintype ι] (s : ProofPartition ι)
    (hind : s.IsIndependentPartition) (k : ι) (hk : k ∈ s.known)
    (L : List ι) (hL_nd : L.Nodup) (hL_sub : ∀ y ∈ L, y ∈ s.known) :
    (s.recordProof k hk L hL_nd hL_sub).IsIndependentPartition ↔
      ∀ y ∈ L, y ≠ k ∧ k ∉ traceDeps s.tcl y := by
  rw [isIndependentPartition_iff_acyclic]
  have hacyc : Relation.Acyclic (Edge s.tcl) := (isIndependentPartition_iff_acyclic s).1 hind
  exact acyclic_update_iff_forall hacyc k L

/-- Relabeling an axiom `k ∈ s.ax` as a theorem via a proof `L` using no underivables strictly
reduces the axiom set (`s'.ax ⊂ s.ax` and `s'.ax.card < s.ax.card`, Section 5, `paper.md:159`). -/
theorem ProofPartition.ax_ssubset_recordProof_of_relabel_axiom (s : ProofPartition ι) {k : ι}
    (hk_ax : k ∈ s.ax) (L : List ι) (hL_nd : L.Nodup) (hL_sub : ∀ y ∈ L, y ∈ s.known)
    (hL_no_ud : ∀ y ∈ L, y ∉ s.ud) :
    let s' := s.recordProof k (s.ax_subset_known hk_ax) L hL_nd hL_sub
    s'.ax ⊂ s.ax ∧ s'.ax.card < s.ax.card := by
  have hk_known : k ∈ s.known := s.ax_subset_known hk_ax
  set s' := s.recordProof k hk_known L hL_nd hL_sub
  have hsub : s'.ax ⊆ s.ax := by
    intro x hx
    dsimp only [s', ProofPartition.recordProof] at hx
    obtain ⟨hxsdiff, t, ht, hxt⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxk, hxnotth⟩ := Finset.mem_sdiff.1 hxsdiff
    have hxnotoldth : x ∉ s.th := fun h ↦ hxnotth (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 ht with rfl | htold
    · have hxL : x ∈ L := by simpa using hxt
      rcases s.mem_known_iff.1 hxk with hxax | hxth | hxud
      · exact hxax
      · exact absurd hxth hxnotoldth
      · exact absurd hxud (hL_no_ud x hxL)
    · by_cases htk : t = k
      · subst htk
        have hxL : x ∈ L := by simpa using hxt
        rcases s.mem_known_iff.1 hxk with hxax | hxth | hxud
        · exact hxax
        · exact absurd hxth hxnotoldth
        · exact absurd hxud (hL_no_ud x hxL)
      · have hxt' : x ∈ s.tcl t := by simpa [Function.update_of_ne htk] using hxt
        exact (s.mem_ax_iff_used x hxk hxnotoldth).2 ⟨t, htold, hxt'⟩
  have hssub : s'.ax ⊂ s.ax := Finset.ssubset_iff_subset_ne.2
    ⟨hsub, fun heq ↦ (s.mem_th_and_not_ax_recordProof k hk_known L hL_nd hL_sub).2 (heq ▸ hk_ax)⟩
  exact ⟨hssub, Finset.card_lt_card hssub⟩

/-! ## Action 2: Discarding an invalid conjecture and all dependent theorem proofs (Section 4) -/

/-- Action 2 (`paper.md:71, 124`): discard an invalid conjecture `bad` from `known` together with
the proofs of all theorems in `th` that transitively depend on `bad`, keeping all other theorem
proofs intact and reclassifying remaining unproved IEPs into `ax` vs. `ud`. -/
def ProofPartition.discardInvalid [Fintype ι] (s : ProofPartition ι) (bad : ι) :
    ProofPartition ι :=
  let known' := s.known.erase bad
  let th' := (s.th.erase bad).filter fun t ↦ bad ∉ traceDeps s.tcl t
  let tcl' : ι → List ι := fun x ↦ if x ∈ th' then s.tcl x else []
  let unproved := known' \ th'
  { known := known'
    ax := unproved.filter fun x ↦ ∃ t ∈ th', x ∈ tcl' t
    th := th'
    ud := unproved.filter fun x ↦ ¬ ∃ t ∈ th', x ∈ tcl' t
    disjoint_ax_th := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx1).1).2 hx2
    disjoint_ax_ud := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.1 hx2).2 (Finset.mem_filter.1 hx1).2
    disjoint_th_ud := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx2).1).2 hx1
    union_eq_known := by
      ext x
      simp only [unproved, th', known', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_erase]
      constructor
      · rintro ((⟨⟨⟨hne, hxk⟩, _⟩, _⟩ | ⟨⟨hne, hxth⟩, _⟩) | ⟨⟨⟨hne, hxk⟩, _⟩, _⟩)
        · exact ⟨hne, hxk⟩
        · exact ⟨hne, s.th_subset_known hxth⟩
        · exact ⟨hne, hxk⟩
      · rintro ⟨hne, hxk⟩
        by_cases hxth' : (x ≠ bad ∧ x ∈ s.th) ∧ bad ∉ traceDeps s.tcl x
        · exact Or.inl (Or.inr hxth')
        · by_cases hused : ∃ t, ((t ≠ bad ∧ t ∈ s.th) ∧ bad ∉ traceDeps s.tcl t) ∧ x ∈ tcl' t
          · exact Or.inl (Or.inl ⟨⟨⟨hne, hxk⟩, hxth'⟩, hused⟩)
          · exact Or.inr ⟨⟨⟨hne, hxk⟩, hxth'⟩, hused⟩
    tcl := tcl'
    tcl_subset_known := by
      intro u j hj
      dsimp only [tcl'] at hj
      split_ifs at hj with hu
      · obtain ⟨_, hnotbad⟩ := Finset.mem_filter.1 hu
        have hj_known : j ∈ s.known := s.tcl_subset_known u j hj
        have hj_ne : j ≠ bad := by
          rintro rfl
          exact hnotbad ((mem_traceDeps_iff s.tcl u j).2 (.single hj))
        exact Finset.mem_erase.2 ⟨hj_ne, hj_known⟩
      · exact absurd hj (List.not_mem_nil)
    tcl_eq_nil_of_not_th := by
      intro u hu
      simp [tcl', hu]
    tcl_nodup := by
      intro u
      dsimp only [tcl']
      split_ifs
      · exact s.tcl_nodup u
      · exact List.nodup_nil
    mem_ax_iff_used := by
      intro x hx hxth
      simp only [unproved, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hx, hxth⟩, h⟩⟩ }

/-- `known` after `discardInvalid bad` equals `s.known.erase bad`. -/
@[simp]
theorem ProofPartition.known_discardInvalid [Fintype ι] (s : ProofPartition ι) (bad : ι) :
    (s.discardInvalid bad).known = s.known.erase bad := by
  rfl

/-- `th` after `discardInvalid bad` consists of theorems in `s.th.erase bad` not transitively
depending on `bad`. -/
theorem ProofPartition.mem_th_discardInvalid_iff [Fintype ι] (s : ProofPartition ι)
    (bad t : ι) :
    t ∈ (s.discardInvalid bad).th ↔ t ≠ bad ∧ t ∈ s.th ∧ bad ∉ traceDeps s.tcl t := by
  simp [ProofPartition.discardInvalid, and_assoc]

/-- Every direct dependency of a surviving theorem after `discardInvalid` either survives in
`th'` or was already a surviving axiom in `s.ax.erase bad`. -/
theorem ProofPartition.discardInvalid_ax_subset [Fintype ι] (s : ProofPartition ι) (bad : ι) :
    (s.discardInvalid bad).ax ⊆ s.ax.erase bad := by
  intro x hx
  dsimp only [ProofPartition.discardInvalid] at hx
  obtain ⟨hxsdiff, t, ht, hxt⟩ := Finset.mem_filter.1 hx
  obtain ⟨hx_er, hx_not_th'⟩ := Finset.mem_sdiff.1 hxsdiff
  obtain ⟨hx_ne, hx_known⟩ := Finset.mem_erase.1 hx_er
  have hxt_old : x ∈ s.tcl t := by simpa [ht] using hxt
  obtain ⟨ht_er, ht_notbad⟩ := Finset.mem_filter.1 ht
  have ht_th : t ∈ s.th := (Finset.mem_erase.1 ht_er).2
  have hx_not_th : x ∉ s.th := by
    intro hx_th
    apply hx_not_th'
    refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hx_ne, hx_th⟩, ?_⟩
    intro hx_bad
    have htx : Relation.TransGen (Edge s.tcl) t x := .single hxt_old
    have hxbad : Relation.TransGen (Edge s.tcl) x bad := (mem_traceDeps_iff s.tcl x bad).1 hx_bad
    exact ht_notbad ((mem_traceDeps_iff s.tcl t bad).2 (htx.trans hxbad))
  exact Finset.mem_erase.2 ⟨hx_ne, (s.mem_ax_iff_used x hx_known hx_not_th).2 ⟨t, ht_th, hxt_old⟩⟩

/-- No theorem surviving `discardInvalid bad` transitively depends on `bad`, and every surviving
theorem retains its exact original connection list (Section 4, `paper.md:124`). -/
theorem ProofPartition.discardInvalid_no_dep_on_bad [Fintype ι] (s : ProofPartition ι) (bad : ι)
    {t : ι} (ht : t ∈ (s.discardInvalid bad).th) :
    let s' := s.discardInvalid bad
    s'.tcl t = s.tcl t ∧ bad ∉ traceDeps s'.tcl t := by
  dsimp only [ProofPartition.discardInvalid] at ht ⊢
  refine ⟨by simp [ht], ?_⟩
  intro hdep
  have hsub : ∀ u v, Edge (fun x ↦ if x ∈ (s.th.erase bad).filter
      (fun t ↦ bad ∉ traceDeps s.tcl t) then s.tcl x else []) u v → Edge s.tcl u v := by
    intro u v huv
    change v ∈ (if u ∈ (s.th.erase bad).filter (fun t ↦ bad ∉ traceDeps s.tcl t)
      then s.tcl u else []) at huv
    split_ifs at huv
    · exact huv
    · exact absurd huv List.not_mem_nil
  have htrans := Relation.TransGen.mono hsub _ _ ((mem_traceDeps_iff _ t bad).1 hdep)
  exact (Finset.mem_filter.1 ht).2 ((mem_traceDeps_iff s.tcl t bad).2 htrans)

/-- Discarding an invalid conjecture preserves global proof independence. -/
theorem ProofPartition.isIndependentPartition_discardInvalid [Fintype ι] (s : ProofPartition ι)
    (bad : ι) (hind : s.IsIndependentPartition) :
    (s.discardInvalid bad).IsIndependentPartition := by
  rw [isIndependentPartition_iff_acyclic] at hind ⊢
  have hsub : ∀ u v, Edge (s.discardInvalid bad).tcl u v → Edge s.tcl u v := by
    intro u v huv
    change v ∈ (if u ∈ (s.th.erase bad).filter (fun t ↦ bad ∉ traceDeps s.tcl t)
      then s.tcl u else []) at huv
    split_ifs at huv
    · exact huv
    · exact absurd huv List.not_mem_nil
  exact ⟨fun x hx ↦ hind.irrefl x (Relation.TransGen.mono hsub _ _ hx)⟩

/-- **Soundness Restoration after Action 2** (Section 4, `paper.md:124`): if `s` is independent,
every axiom other than `bad` is sound, and every theorem proof rule is locally sound, then after
discarding `bad` and all theorems transitively depending on it, every surviving theorem is
sound. -/
theorem ProofPartition.sound_discardInvalid [Fintype ι] (s : ProofPartition ι) (bad : ι)
    (hind : s.IsIndependentPartition) (Sound : ι → Prop)
    (hax : ∀ a ∈ s.ax, a ≠ bad → Sound a)
    (hstep : ∀ t ∈ s.th, (∀ j ∈ s.tcl t, Sound j) → Sound t) :
    ∀ t ∈ (s.discardInvalid bad).th, Sound t := by
  have hind' := s.isIndependentPartition_discardInvalid bad hind
  refine (s.discardInvalid bad).sound_of_independent hind' Sound ?_ ?_
  · intro a ha
    have ha' := s.discardInvalid_ax_subset bad ha
    obtain ⟨hne, ha_old⟩ := Finset.mem_erase.1 ha'
    exact hax a ha_old hne
  · intro t ht hdeps
    have ht_old : t ∈ s.th := (Finset.mem_erase.1 (Finset.mem_filter.1 ht).1).2
    have htcl_eq : (s.discardInvalid bad).tcl t = s.tcl t :=
      (s.discardInvalid_no_dep_on_bad bad ht).1
    exact hstep t ht_old (fun j hj ↦ hdeps j (htcl_eq.symm ▸ hj))

end ProofPartitionTheory

end Papers.arxiv_2405_12551
