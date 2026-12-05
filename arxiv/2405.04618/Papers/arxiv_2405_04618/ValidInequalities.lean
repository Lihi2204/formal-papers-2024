module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.Defs
public import Papers.arxiv_2405_04618.ForestStructure
public import Papers.arxiv_2405_04618.DecompositionAndCuts
public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.Digraph.Components
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valid Inequalities, Forest Characterization, and Errata Counterexamples (Section 3.2.2--3.3)

Formalizes Section 3.2.2 (`\label{Prop:inequality}`, Eq. (16)--(18)) and Section 3.3
(`\label{sec:implementation}`, Eq. (19)--(20) and the $n_d$-component forest characterization,
`template.tex:315--373`) of Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini,
*Underground Freight Transportation for Package Delivery in Urban Environments*
(`arXiv:2405.04618`).

## Main declarations

- `Papers.arxiv_2405_04618.UFTInstance.totalDemandCap_of_isFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.twoCycleCut_of_isFeasible`: Master Program total demand
  bound Eq. (20) (`\eqref{eq:mp-10}`) and two-cycle elimination Eq. (19) (`\eqref{eq:mp-9}`).
- `Papers.arxiv_2405_04618.UFTInstance.depotCapacityCutSet`,
  `Papers.arxiv_2405_04618.UFTInstance.depotCapacityCrossingCount`,
  `Papers.arxiv_2405_04618.UFTInstance.proposition_four_depotCapacityVI`,
  `Papers.arxiv_2405_04618.UFTInstance.depotCapacityVI_rhs_identity`,
  `Papers.arxiv_2405_04618.UFTInstance.depotCapacityVI_rhs_ge`: Proposition 4
  (`\label{Prop:inequality}`, Depot Capacity Valid Inequality Eq. (16)--(17),
  `\eqref{capacityCut}`--`\eqref{ref2}`).
- `Papers.arxiv_2405_04618.UFTInstance.depotConnectivityVI_of_isFeasible`: Depot Connectivity
  Valid Inequality Eq. (18) (`\eqref{eq:cut-connectivity-depots}`).
- `Papers.arxiv_2405_04618.UFTInstance.isForest_of_mp_numDepots_components`: $n_d$-component
  forest and unique-depot characterization (`template.tex:360`).
- `Papers.arxiv_2405_04618.twoDepotBenchmarkUFT_mpCutOptimal`: non-vacuity benchmark on
  `twoDepotBenchmarkUFT`.
- `Papers.arxiv_2405_04618.not_satisfiesCapacityCuts_of_maxLoad_neg`,
  `Papers.arxiv_2405_04618.singleHeavyMicrohub_refutes_literal_capacityCut`,
  `Papers.arxiv_2405_04618.negDemandChain_refutes_capacityCut_and_depotVI`: Case-1 errata
  counterexamples for literal Eq. (14) and negative-demand Eq. (14)/Eq. (16).

## Source correspondence

- `template.tex` Section 3.2.2 (`\label{Prop:inequality}`,
  Eq. \eqref{capacityCut}--\eqref{eq:cut-connectivity-depots}) and Section 3.3
  (`\label{sec:implementation}`, Eq. \eqref{eq:mp-9}--\eqref{eq:mp-10}, `template.tex:360`).

## Formalization Notes

Literal Eq. (14) (`\eqref{eq:cut-capacity}`, `template.tex:306`) cannot hold on any Master Program
solution when `I.maxLoad < 0` or `∃ i, I.maxLoad < I.demand i`; additionally, Eq. (14) and
Proposition 4 Eq. (16) (`\eqref{capacityCut}`, `template.tex:321--330`) fail on feasible MIP
solutions when negative demands are permitted (`∃ i, I.demand i < 0`). Both Case-1 errata are
witnessed below under standard Lean axioms; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset

section LocalHelpers

private lemma exists_closed_subset_of_transGen {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (u v : α) (h : Relation.TransGen R u v) :
    ∃ S : Finset α, v ∈ S ∧ ∀ w ∈ S, ∃ z ∈ insert u S, R z w := by
  induction h with
  | @single b huv =>
    refine ⟨{b}, mem_singleton_self b, fun w hw ↦ ?_⟩
    rw [mem_singleton.mp hw]; exact ⟨u, mem_insert_self u {b}, huv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨S₀, hbS₀, hclosed⟩ := ih
    refine ⟨insert c S₀, mem_insert_self c S₀, fun w hw ↦ ?_⟩
    rcases mem_insert.mp hw with rfl | hwS₀
    · exact ⟨b, mem_insert_of_mem (mem_insert_of_mem hbS₀), hbc⟩
    · obtain ⟨z, hz, hzw⟩ := hclosed w hwS₀
      rcases mem_insert.mp hz with hzu | hzS₀
      · exact ⟨u, mem_insert_self u _, hzu ▸ hzw⟩
      · exact ⟨z, mem_insert_of_mem (mem_insert_of_mem hzS₀), hzw⟩

private lemma sum_x_filter_eq_card {α : Type*} (A : Finset α) (x : α → ℝ)
    (hx : ∀ e ∈ A, x e = 0 ∨ x e = 1) (P : α → Prop) [DecidablePred P]
    [DecidablePred fun e ↦ P e ∧ x e = 1] :
    (∑ e ∈ A with P e, x e) = ((A.filter fun e ↦ P e ∧ x e = 1).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases hx e he with h0 | h1 <;> split_ifs <;> simp_all

end LocalHelpers

section ValidInequalities

namespace UFTInstance

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H}
  {s : UFTSolution M H} {m : MPSolution M H}

private lemma f_eq_zero_of_depot_y_zero (hs : I.IsFeasible s) {h : H}
    (hy : s.y (Node.depot h) = 0) {e : Node M H × Node M H} (he : e ∈ I.arcs)
    (he1 : e.1 = Node.depot h) (i : M) : s.f i e = 0 := by
  classical
  have hdeg : (∑ e' ∈ I.arcs with e'.1 = Node.depot h, s.x e') = s.y (Node.depot h) := by
    rw [isFeasible_def, depotOutDegree_def] at hs; exact hs.2.2.2.1 h
  have hle : s.x e ≤ ∑ e' ∈ I.arcs with e'.1 = Node.depot h, s.x e' :=
    Finset.single_le_sum (fun e' he' ↦ hs.x_nonneg (Finset.mem_filter.mp he').1)
      (Finset.mem_filter.mpr ⟨he, he1⟩)
  have := hs.x_nonneg he; have := hs.f_nonneg he i; have := hs.f_le_x he i; linarith

/-- **Total demand upper bound Eq. (20) (`\eqref{eq:mp-10}`)**: the total demand served by any
feasible solution `s` is at most $P_{\max} n_d$. -/
theorem totalDemandCap_of_isFeasible (hs : I.IsFeasible s) :
    ∑ i : M, I.demand i * s.y (Node.microhub i) ≤ I.maxLoad * (I.numDepots : ℝ) := by
  classical
  have h_sum_eq : (∑ i : M, I.demand i * s.y (Node.microhub i)) =
      ∑ h : H, ∑ i : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand i * s.f i e := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
    rw [← sum_depot_outflow_eq_y hs i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.mul_sum ..
  have h_depot_le : ∀ h : H,
      (∑ i : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand i * s.f i e) ≤
        I.maxLoad * s.y (Node.depot h) := fun h ↦ by
    rcases hs.y_mem_zero_one (Node.depot h) with hy0 | hy1
    · rw [hy0, mul_zero]; refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
      refine Finset.sum_eq_zero fun e he ↦ ?_; rw [Finset.mem_filter] at he
      simp [f_eq_zero_of_depot_y_zero hs hy0 he.1 he.2 i]
    · rw [hy1, mul_one, isFeasible_def, depotLoadCapacity_def] at *; exact hs.2.2.2.2.2.2.1 h
  rw [h_sum_eq]
  refine (Finset.sum_le_sum fun h _ ↦ h_depot_le h).trans_eq ?_
  rw [← Finset.mul_sum, show (∑ h : H, s.y (Node.depot h)) = (I.numDepots : ℝ) from by
    rw [isFeasible_def, exactDepotCount_def] at hs; exact hs.2.2.2.2.1]

/-- **Two-cycle elimination inequality Eq. (19) (`\eqref{eq:mp-9}`)**: no pair of antiparallel
candidate arcs can both be selected in a feasible solution. -/
theorem twoCycleCut_of_isFeasible (hs : I.IsFeasible s) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) (hrev : (e.2, e.1) ∈ I.arcs) : s.x e + s.x (e.2, e.1) ≤ 1 := by
  rcases hs.x_mem_zero_one he with hx1 | hx1
  · linarith [hs.x_le_one hrev]
  · rcases hs.x_mem_zero_one hrev with hx2 | hx2
    · linarith
    · exfalso
      have hd1 : (I.toDigraph s).Adj e.1 e.2 := (toDigraph_adj I s e.1 e.2).mpr ⟨he, hx1⟩
      have hd2 : (I.toDigraph s).Adj e.2 e.1 := (toDigraph_adj I s e.2 e.1).mpr ⟨hrev, hx2⟩
      exact no_directed_cycle_of_isFeasible hs e.1 ((Relation.TransGen.single hd1).tail hd2)

/-- Right-hand side algebraic identity of Proposition 4 (`\eqref{ref2}`). -/
theorem depotCapacityVI_rhs_identity (z Pmax : ℝ) (n_d : ℕ) :
    (1 - z) * Pmax + z * (n_d : ℝ) * Pmax = (1 + z * ((n_d : ℝ) - 1)) * Pmax := by
  ring

/-- Right-hand side non-binding lower bound of Proposition 4 (`\eqref{ref2}`): when `1 ≤ z`,
`1 ≤ n_d`, and `0 ≤ Pmax`, `(n_d : ℝ) * Pmax ≤ (1 + z * ((n_d : ℝ) - 1)) * Pmax`. -/
theorem depotCapacityVI_rhs_ge {z Pmax : ℝ} {n_d : ℕ} (hz : 1 ≤ z) (hnd : 1 ≤ n_d)
    (hP : 0 ≤ Pmax) : (n_d : ℝ) * Pmax ≤ (1 + z * ((n_d : ℝ) - 1)) * Pmax := by
  have hnd' : (1 : ℝ) ≤ (n_d : ℝ) := by exact_mod_cast hnd
  have hdiff : 0 ≤ ((1 + z * ((n_d : ℝ) - 1)) - (n_d : ℝ)) * Pmax := by
    rw [show (1 + z * ((n_d : ℝ) - 1)) - (n_d : ℝ) = (z - 1) * ((n_d : ℝ) - 1) by ring]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hP
  linarith

/-- Combined node subset $\hat{\mathcal{C}} = \hat{\mathcal{M}} \cup \{\hat{h}\}$ appearing in
Proposition 4 Eq. (16) (`\eqref{capacityCut}`). -/
noncomputable def depotCapacityCutSet {M' H' : Type*} (Mhat : Finset M') (hhat : H') :
    Finset (Node M' H') := by
  classical
  exact Mhat.image Node.microhub ∪ {Node.depot hhat}

/-- Definitional unfolding of `UFTInstance.depotCapacityCutSet`. -/
lemma depotCapacityCutSet_def {M' H' : Type*} (Mhat : Finset M') (hhat : H') :
    depotCapacityCutSet Mhat hhat = by
      classical
      exact Mhat.image Node.microhub ∪ {Node.depot hhat} := by
  unfold depotCapacityCutSet; rfl

/-- Membership characterization for microhubs in `depotCapacityCutSet`. -/
@[simp]
lemma mem_depotCapacityCutSet_microhub {M' H' : Type*} (Mhat : Finset M') (hhat : H')
    (j : M') : (Node.microhub j : Node M' H') ∈ depotCapacityCutSet Mhat hhat ↔ j ∈ Mhat := by
  classical
  rw [depotCapacityCutSet_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro (⟨i, hi, hij⟩ | hEq)
    · exact Sum.inl.inj hij ▸ hi
    · exact absurd hEq Sum.inl_ne_inr
  · intro hj
    exact Or.inl ⟨j, hj, rfl⟩

/-- Membership characterization for depots in `depotCapacityCutSet`. -/
@[simp]
lemma mem_depotCapacityCutSet_depot {M' H' : Type*} (Mhat : Finset M') (hhat h : H') :
    (Node.depot h : Node M' H') ∈ depotCapacityCutSet Mhat hhat ↔ h = hhat := by
  classical
  rw [depotCapacityCutSet_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro (⟨i, _, hi⟩ | hEq)
    · exact absurd hi Sum.inl_ne_inr
    · exact Sum.inr.inj hEq
  · intro heq
    exact Or.inr (congrArg Node.depot heq)

/-- Number of selected arcs entering `depotCapacityCutSet Mhat hhat` from outside, denoted
$z = \sum_{(i,j) \in \mathcal{A}': i \notin \hat{\mathcal{C}}, j \in \hat{\mathcal{C}}} x_{ij}$
in Eq. (16) (`\eqref{capacityCut}`) and Eq. (17) (`\eqref{ref2}`). -/
noncomputable def depotCapacityCrossingCount {M' H' : Type*} (I' : UFTInstance M' H')
    (s' : UFTSolution M' H') (Mhat : Finset M') (hhat : H') : ℝ := by
  classical
  exact ∑ e ∈ I'.arcs with
      e.1 ∉ depotCapacityCutSet Mhat hhat ∧ e.2 ∈ depotCapacityCutSet Mhat hhat,
    s'.x e

/-- Definitional unfolding of `UFTInstance.depotCapacityCrossingCount`. -/
lemma depotCapacityCrossingCount_def {M' H' : Type*} (I' : UFTInstance M' H')
    (s' : UFTSolution M' H') (Mhat : Finset M') (hhat : H') :
    I'.depotCapacityCrossingCount s' Mhat hhat = by
      classical
      exact ∑ e ∈ I'.arcs with
          e.1 ∉ depotCapacityCutSet Mhat hhat ∧ e.2 ∈ depotCapacityCutSet Mhat hhat,
        s'.x e := by
  unfold depotCapacityCrossingCount; rfl

private lemma sum_chat_arcs_eq {M' H' : Type*} (I' : UFTInstance M' H')
    (s' : UFTSolution M' H') (Mhat : Finset M') (hhat : H') : by
    classical
    exact
      (∑ e ∈ I'.arcs with
          e.1 ∈ depotCapacityCutSet Mhat hhat ∧ e.2 ∈ depotCapacityCutSet Mhat hhat,
          s'.x e * (match e.2 with | Sum.inl j => I'.demand j | Sum.inr _ => 0)) =
        ∑ j ∈ Mhat, ∑ e ∈ I'.arcs with
            e.1 ∈ depotCapacityCutSet Mhat hhat ∧ e.2 = Node.microhub j,
          s'.x e * I'.demand j := by
  classical
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨j, hj⟩ := (I'.arcs_valid e he).2
  by_cases hjM : j ∈ Mhat
  · rw [Finset.sum_eq_single_of_mem j hjM]
    · simp [hj, hjM]
    · intro i _ hij
      have hne : e.2 ≠ Node.microhub i := fun h ↦ hij (Sum.inl.inj (hj.symm.trans h)).symm
      simp [hne]
  · have h2C : e.2 ∉ depotCapacityCutSet Mhat hhat := by simp [hj, hjM]
    split_ifs with h12
    · exact absurd h12.2 h2C
    · exact (Finset.sum_eq_zero fun i hi ↦ by
        have hne : e.2 ≠ Node.microhub i := fun h ↦ hjM (Sum.inl.inj (hj.symm.trans h) ▸ hi)
        simp [hne]).symm

/-- **Proposition 4 (`\label{Prop:inequality}`, Eq. (16) `\eqref{capacityCut}`)**:
for any microhub subset `Mhat`, any depot `hhat`, and any feasible $n_d$-UFT solution `s` on an
instance with nonnegative demands `0 ≤ I.demand i` (see `README.md#formalization-notes` for why
nonnegativity is
needed), the Depot Capacity Valid Inequality holds (strictly generalizing Proposition 4 by not
requiring `Mhat` to exceed `I.maxLoad`, and deriving `0 ≤ I.maxLoad` from `DepotLoadCapacity`
at `hhat`). -/
theorem proposition_four_depotCapacityVI (hs : I.IsFeasible s)
    (hDem : ∀ i : M, 0 ≤ I.demand i) (Mhat : Finset M) (hhat : H) : by
    classical
    exact
      (∑ e ∈ I.arcs with
          e.1 ∈ depotCapacityCutSet Mhat hhat ∧ e.2 ∈ depotCapacityCutSet Mhat hhat,
          s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0)) ≤
        (1 - I.depotCapacityCrossingCount s Mhat hhat) * I.maxLoad +
          (I.numDepots : ℝ) * I.maxLoad * I.depotCapacityCrossingCount s Mhat hhat := by
  classical
  have hLoad : 0 ≤ I.maxLoad := by
    have hcap := hs
    rw [isFeasible_def, depotLoadCapacity_def] at hcap
    have h0 : 0 ≤ ∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot hhat, I.demand v * s.f v e :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e he ↦
        mul_nonneg (hDem v) (hs.f_nonneg (Finset.mem_filter.mp he).1 v)
    exact h0.trans (hcap.2.2.2.2.2.2.1 hhat)
  let Chat : Finset (Node M H) := depotCapacityCutSet Mhat hhat
  let z : ℝ := I.depotCapacityCrossingCount s Mhat hhat
  suffices hgoal :
      (∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 ∈ Chat,
          s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0)) ≤
        (1 - z) * I.maxLoad + (I.numDepots : ℝ) * I.maxLoad * z by
    refine le_trans (le_of_eq ?_) hgoal
    exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  let A_cross := I.arcs.filter fun e ↦ (e.1 ∉ Chat ∧ e.2 ∈ Chat) ∧ s.x e = 1
  have hz_card : z = (A_cross.card : ℝ) := by
    dsimp [z]; rw [depotCapacityCrossingCount_def]
    simpa [Chat, A_cross] using sum_x_filter_eq_card I.arcs s.x (fun e he ↦ hs.x_mem_zero_one he)
      (fun e ↦ e.1 ∉ Chat ∧ e.2 ∈ Chat)
  have hsum_chat' :
      (∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 ∈ Chat,
          s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0)) =
        ∑ j ∈ Mhat, ∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 = Node.microhub j,
          s.x e * I.demand j := by
    calc (∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 ∈ Chat,
            s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0))
        = ∑ e ∈ I.arcs with e.1 ∈ depotCapacityCutSet Mhat hhat ∧
            e.2 ∈ depotCapacityCutSet Mhat hhat,
            s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0) :=
          Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
      _ = ∑ j ∈ Mhat, ∑ e ∈ I.arcs with e.1 ∈ depotCapacityCutSet Mhat hhat ∧
            e.2 = Node.microhub j, s.x e * I.demand j := sum_chat_arcs_eq I s Mhat hhat
      _ = ∑ j ∈ Mhat, ∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 = Node.microhub j,
            s.x e * I.demand j :=
          Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  by_cases hz0 : A_cross.card = 0
  · have hz_eq0 : z = 0 := by rw [hz_card, hz0, Nat.cast_zero]
    rw [hz_eq0, sub_zero, one_mul, mul_zero, add_zero]
    rw [hsum_chat']
    let M_act : Finset M := Mhat.filter fun j ↦
      ∃ e ∈ I.arcs, e.1 ∈ Chat ∧ e.2 = Node.microhub j ∧ s.x e = 1
    have hLHS_eq :
        (∑ j ∈ Mhat, ∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 = Node.microhub j,
            s.x e * I.demand j) = ∑ j ∈ M_act, I.demand j := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · obtain ⟨e₀, he₀, he₀1, he₀2, hx₀⟩ := hj
        refine (Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) (fun hm ↦
          absurd (Finset.mem_filter.mpr ⟨he₀, he₀1, he₀2⟩) hm)).trans (by simp [hx₀])
        rw [Finset.mem_filter] at he
        rcases hs.x_mem_zero_one he.1 with h0 | h1
        · simp [h0]
        · exact absurd
            (eq_of_x_eq_one_of_snd_eq hs he.1 he₀ h1 hx₀ (he.2.2.trans he₀2.symm)) hne
      · refine Finset.sum_eq_zero fun e he ↦ ?_; rw [Finset.mem_filter] at he
        rcases hs.x_mem_zero_one he.1 with h0 | h1
        · simp [h0]
        · exact absurd ⟨e, he.1, he.2.1, he.2.2, h1⟩ hj
    rw [hLHS_eq]
    have hChat_closed : ∀ {u v : Node M H},
        Relation.ReflTransGen (I.toDigraph s).Adj u v → v ∈ Chat → u ∈ Chat := by
      intro u v huv hv; induction huv with
      | refl => exact hv
      | @tail w z _ hwz ih =>
        have hwz' := (toDigraph_adj I s w z).mp hwz
        by_cases hw : w ∈ Chat
        · exact ih hw
        · have : 0 < A_cross.card :=
            Finset.card_pos.mpr ⟨(w, z), Finset.mem_filter.mpr ⟨hwz'.1, ⟨hw, hv⟩, hwz'.2⟩⟩
          omega
    have hs_mp := isMPFeasible_toMPSolution_of_isFeasible hs
    have hForest : Digraph.IsOutForest (I.toDigraph (s.toMPSolution.withFlow (fun _ _ ↦ 0))) := by
      rw [toDigraph_withFlow_zero_eq]; exact isOutForest_of_isFeasible hs
    have hReach : ∀ j ∈ M_act, s.y (Node.microhub j) = 1 ∧
        Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot hhat) (Node.microhub j) := by
      intro j hj; obtain ⟨_, e₀, he₀, _, he₀2, hx₀⟩ := Finset.mem_filter.mp hj
      have hyj : s.y (Node.microhub j) = 1 := he₀2 ▸ y_eq_one_of_x_eq_one hs he₀ hx₀
      obtain ⟨h₀, _, hr₀⟩ := mp_depot_root_of_y_eq_one hs_mp hForest (by simpa using hyj)
      have hr₀' : Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub j) :=
        by rwa [toDigraph_withFlow_zero_eq] at hr₀
      have h₀Chat := hChat_closed hr₀' ((mem_depotCapacityCutSet_microhub Mhat hhat j).mpr
        (Finset.mem_filter.mp hj).1)
      have hh₀ : h₀ = hhat := (mem_depotCapacityCutSet_depot Mhat hhat h₀).mp h₀Chat
      exact ⟨hyj, hh₀ ▸ hr₀'⟩
    exact sum_demand_le_maxLoad_of_reachable_from_depot hs hDem hhat M_act hReach
  · have hz_ge1 : 1 ≤ z := by rw [hz_card]; exact_mod_cast (Nat.pos_of_ne_zero hz0)
    have hnd_pos : 1 ≤ I.numDepots := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz0)
      have he' := Finset.mem_filter.mp he
      have hForest :
          Digraph.IsOutForest (I.toDigraph (s.toMPSolution.withFlow (fun _ _ ↦ 0))) := by
        rw [toDigraph_withFlow_zero_eq]; exact isOutForest_of_isFeasible hs
      obtain ⟨h₀, hyh₀, -⟩ := mp_depot_root_of_y_eq_one
        (isMPFeasible_toMPSolution_of_isFeasible hs) hForest
        (by simpa using y_eq_one_of_x_eq_one hs he'.1 he'.2.2)
      have hsum_pos : (1 : ℝ) ≤ ∑ h : H, s.y (Node.depot h) :=
        (by simpa using hyh₀.symm : (1 : ℝ) = s.y (Node.depot h₀)).trans_le
          (Finset.single_le_sum (fun h _ ↦ hs.y_nonneg (Node.depot h)) (Finset.mem_univ h₀))
      rw [isFeasible_def, exactDepotCount_def] at hs
      exact_mod_cast (show (1 : ℝ) ≤ (I.numDepots : ℝ) by linarith [hs.2.2.2.2.1])
    have hLHS_le :
        (∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 ∈ Chat,
            s.x e * (match e.2 with | Sum.inl j => I.demand j | Sum.inr _ => 0)) ≤
          ∑ j : M, I.demand j * s.y (Node.microhub j) := by
      rw [hsum_chat']
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun j _ _ ↦ mul_nonneg (hDem j) (hs.y_nonneg (Node.microhub j)))
      rw [← Finset.sum_mul, mul_comm]
      have hle_deg : (∑ e ∈ I.arcs with e.1 ∈ Chat ∧ e.2 = Node.microhub j, s.x e) ≤
          ∑ e ∈ I.arcs with e.2 = Node.microhub j, s.x e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ ↦
          hs.x_nonneg (Finset.mem_filter.mp he).1
        intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.2⟩
      rw [isFeasible_def, microhubInDegree_def] at hs
      exact mul_le_mul_of_nonneg_left (hle_deg.trans_eq (hs.2.2.2.2.2.1 j)) (hDem j)
    linarith [totalDemandCap_of_isFeasible hs, depotCapacityVI_rhs_ge hz_ge1 hnd_pos hLoad,
      depotCapacityVI_rhs_identity z I.maxLoad I.numDepots]

/-- **Depot Connectivity Valid Inequality Eq. (18) (`\eqref{eq:cut-connectivity-depots}`)**:
for any node subset `C` containing $n_d$ depots `H₀` and any microhub `k` outside `C`, the
selected arcs leaving `C` bound $y_k + \sum_{h \in H_0} y_h - n_d$ from above. -/
theorem depotConnectivityVI_of_isFeasible (hs : I.IsFeasible s)
    (C : Finset (Node M H)) (H₀ : Finset H) (hH₀_card : H₀.card = I.numDepots)
    (hH₀_sub : ∀ h ∈ H₀, Node.depot h ∈ C) (k : M) (hk : Node.microhub k ∉ C) : by
    classical
    exact s.y (Node.microhub k) + (∑ h ∈ H₀, s.y (Node.depot h)) - (I.numDepots : ℝ) ≤
      ∑ e ∈ I.arcs with e.1 ∈ C ∧ e.2 ∉ C, s.x e := by
  classical
  suffices hgoal :
      s.y (Node.microhub k) + (∑ h ∈ H₀, s.y (Node.depot h)) - (I.numDepots : ℝ) ≤
        ∑ e ∈ I.arcs with e.1 ∈ C ∧ e.2 ∉ C, s.x e by
    refine hgoal.trans_eq ?_
    exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  have hRHS_nonneg : 0 ≤ ∑ e ∈ I.arcs with e.1 ∈ C ∧ e.2 ∉ C, s.x e :=
    Finset.sum_nonneg fun e he ↦ hs.x_nonneg (Finset.mem_filter.mp he).1
  have hH₀_le : (∑ h ∈ H₀, s.y (Node.depot h)) ≤ (I.numDepots : ℝ) :=
    (Finset.sum_le_sum fun h _ ↦ hs.y_le_one (Node.depot h)).trans_eq (by simp [hH₀_card])
  by_cases hyk : s.y (Node.microhub k) = 1
  · by_cases hAll : ∀ h ∈ H₀, s.y (Node.depot h) = 1
    · have hH₀_sum : (∑ h ∈ H₀, s.y (Node.depot h)) = (I.numDepots : ℝ) :=
        (Finset.sum_congr rfl fun h hh ↦ hAll h hh).trans (by simp [hH₀_card])
      have h_other_zero : ∀ h : H, h ∉ H₀ → s.y (Node.depot h) = 0 := fun h hh ↦ by
        have hcnt : (∑ h' : H, s.y (Node.depot h')) = (I.numDepots : ℝ) := by
          rw [isFeasible_def, exactDepotCount_def] at hs; exact hs.2.2.2.2.1
        have hle := Finset.single_le_sum (fun h' _ ↦ hs.y_nonneg (Node.depot h'))
          (show h ∈ Finset.univ \ H₀ from Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩)
        have hsplit := Finset.sum_sdiff (Finset.subset_univ H₀)
          (f := fun h' ↦ s.y (Node.depot h'))
        linarith [hs.y_nonneg (Node.depot h)]
      let S : Finset (Node M H) :=
        Finset.univ.filter fun x ↦ x ∉ C ∧ ∃ j : M, x = Node.microhub j
      have hS : ∀ x ∈ S, ∃ j : M, x = Node.microhub j := fun x hx ↦
        (Finset.mem_filter.mp hx).2.2
      have hkS : Node.microhub k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, k, rfl⟩
      have hcut := sum_flow_net_in_subset hs S hS k
      simp only [hkS, ↓reduceIte, hyk] at hcut
      have hcut' :
          (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f k e) -
            (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f k e) = 1 := by convert hcut
      have h_out_nonneg : 0 ≤ ∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f k e :=
        Finset.sum_nonneg fun e he ↦ hs.f_nonneg (Finset.mem_filter.mp he).1 k
      have h_in_le :
          (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f k e) ≤
            ∑ e ∈ I.arcs with e.1 ∈ C ∧ e.2 ∉ C, s.x e := by
        have h_filt :
            (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f k e) =
              ∑ e ∈ I.arcs with (e.1 ∉ S ∧ e.2 ∈ S) ∧ e.1 ∈ C, s.f k e := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          by_cases hcond : e.1 ∉ S ∧ e.2 ∈ S
          · by_cases he1C : e.1 ∈ C
            · simp [hcond, he1C]
            · cases h1 : e.1 with
              | inl u =>
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ he1C, u, rfl⟩)
                  (h1 ▸ hcond.1)
              | inr h =>
                have hyh := h_other_zero h fun hh₀ ↦ he1C (h1 ▸ hH₀_sub h hh₀)
                simp [hcond, f_eq_zero_of_depot_y_zero hs hyh he h1 k]
          · simp [hcond]
        rw [h_filt]
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ ↦
          hs.f_nonneg (Finset.mem_filter.mp he).1 k).trans
            (Finset.sum_le_sum fun e he ↦ hs.f_le_x (Finset.mem_filter.mp he).1 k)
        intro e he; rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.2, fun h2C ↦ (Finset.mem_filter.mp he.2.1.2).2.1 h2C⟩
      linarith
    · push Not at hAll; obtain ⟨h₀, hh₀, hy₀_ne⟩ := hAll
      have hy₀ := (hs.y_mem_zero_one (Node.depot h₀)).resolve_right hy₀_ne
      have hsum_le : (∑ h ∈ H₀, s.y (Node.depot h)) ≤ (I.numDepots : ℝ) - 1 := by
        rw [← Finset.add_sum_erase H₀ (fun h ↦ s.y (Node.depot h)) hh₀, hy₀, zero_add]
        have hpos : 1 ≤ I.numDepots := hH₀_card ▸ Finset.card_pos.mpr ⟨h₀, hh₀⟩
        have hcast : ((H₀.erase h₀).card : ℝ) = (I.numDepots : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hh₀, hH₀_card, Nat.cast_sub hpos, Nat.cast_one]
        refine (Finset.sum_le_sum (s := H₀.erase h₀) fun h _ ↦
          hs.y_le_one (Node.depot h)).trans_eq (by simp [hcast])
      linarith [hs.y_le_one (Node.microhub k)]
  · have hyk0 := (hs.y_mem_zero_one (Node.microhub k)).resolve_right hyk; linarith

/-- **Component-count forest characterization (`template.tex:360`)**: if a Master Program
feasible solution `m` induces an active simple graph on `{v : Node M H | m.y v = 1}` with
exactly `I.numDepots` connected components, then the selected network is an undirected forest
and a directed out-forest, and every component contains a unique open depot. -/
theorem isForest_of_mp_numDepots_components
    [Fintype
      ((I.toSimpleGraph (m.withFlow 0)).induce {v : Node M H | m.y v = 1}).ConnectedComponent]
    (hm : I.IsMPFeasible m)
    (hComp : Fintype.card
      ((I.toSimpleGraph (m.withFlow 0)).induce {v : Node M H | m.y v = 1}).ConnectedComponent =
      I.numDepots) :
    (I.toSimpleGraph (m.withFlow 0)).IsAcyclic ∧
    Digraph.IsOutForest (I.toDigraph (m.withFlow 0)) ∧
    ∀ C : ((I.toSimpleGraph (m.withFlow 0)).induce
        {v : Node M H | m.y v = 1}).ConnectedComponent,
      ∃! h : H, ∃ hy : m.y (Node.depot h) = 1,
        (⟨Node.depot h, hy⟩ : {v : Node M H | m.y v = 1}) ∈ C := by
  classical
  let s₀ := m.withFlow 0; let G := I.toSimpleGraph s₀; let D := I.toDigraph s₀
  have hD_adj : ∀ a b, D.Adj a b ↔ (a, b) ∈ I.arcs ∧ m.x (a, b) = 1 := fun a b ↦ by
    simp [D, s₀, toDigraph_adj]
  have hG_adj : ∀ a b, G.Adj a b ↔
      a ≠ b ∧ (((a, b) ∈ I.arcs ∧ m.x (a, b) = 1) ∨ ((b, a) ∈ I.arcs ∧ m.x (b, a) = 1)) :=
    fun a b ↦ by simp [G, s₀, toSimpleGraph_adj]
  have hG_iso : G = D.toSimpleGraphInclusive := by
    ext u v
    simp [G, D, toSimpleGraph_adj, toDigraph_adj, Digraph.toSimpleGraphInclusive]
  let V_act : Finset (Node M H) := Finset.univ.filter fun v ↦ m.y v = 1
  let G_act : SimpleGraph {v : Node M H | m.y v = 1} := G.induce {v : Node M H | m.y v = 1}
  let A_act : Finset (Node M H × Node M H) := I.arcs.filter fun e ↦ m.x e = 1
  have hV_card : Nat.card {v : Node M H | m.y v = 1} = V_act.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe V_act]
    exact Fintype.card_congr ⟨fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
      fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_y : (∑ v : Node M H, m.y v) = (V_act.card : ℝ) := by
    simpa [V_act] using sum_x_filter_eq_card Finset.univ m.y (fun v _ ↦ hm.y_mem_zero_one v)
      (fun _ ↦ True)
  have hsum_x : (∑ e ∈ I.arcs, m.x e) = (A_act.card : ℝ) := by
    simpa [A_act] using sum_x_filter_eq_card I.arcs m.x (fun e he ↦ hm.x_mem_zero_one he)
      (fun _ ↦ True)
  have harc_cnt : A_act.card + I.numDepots = V_act.card := by
    have harc := hm; rw [isMPFeasible_def, arcNodeCount_def] at harc
    exact_mod_cast (by linarith [harc.2.2.2.2.2.1] : (A_act.card : ℝ) + I.numDepots = V_act.card)
  let ψ : ↥A_act → G_act.edgeSet := fun ⟨e, he⟩ ↦ by
    have he' := Finset.mem_filter.mp he
    have hy := mp_y_eq_one_of_x_eq_one hm he'.1 he'.2
    refine ⟨s(⟨e.1, hy.1⟩, ⟨e.2, hy.2⟩), ?_⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, hG_adj]
    exact ⟨(I.arcs_valid e he'.1).1, Or.inl ⟨he'.1, he'.2⟩⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, hG_adj] at he
    rcases he.2 with ⟨hadj, hx⟩ | ⟨hadj, hx⟩
    · exact ⟨⟨(u.1, v.1), Finset.mem_filter.mpr ⟨hadj, hx⟩⟩, Subtype.ext rfl⟩
    · exact ⟨⟨(v.1, u.1), Finset.mem_filter.mpr ⟨hadj, hx⟩⟩, Subtype.ext Sym2.eq_swap⟩
  let _ : Fintype G_act.edgeSet := (Set.toFinite _).fintype
  have hepic_le : G_act.edgeSet.ncard ≤ A_act.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe A_act]
    exact Fintype.card_le_of_surjective ψ hψ_surj
  have hcomp_bound : ∀ c : G_act.ConnectedComponent,
      c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 := fun c ↦ by
    simpa only [SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_coe_set_eq] using
      c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hsum_comp_supp : (∑ c : G_act.ConnectedComponent, c.supp.ncard) = V_act.card := by
    rw [G_act.sum_connectedComponent_ncard_supp, hV_card]
  have h_sum_ub : (∑ c : G_act.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1)) =
      G_act.edgeSet.ncard + I.numDepots := by
    rw [Finset.sum_add_distrib, G_act.sum_connectedComponent_ncard_edgeSet,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hComp]
  have h_edge_eq : G_act.edgeSet.ncard = A_act.card := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hcomp_bound c
    omega
  have h_each_tree : ∀ c : G_act.ConnectedComponent, c.toSimpleGraph.IsTree := by
    have h_eq_all := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      fun c _ ↦ hcomp_bound c).mp (by omega)
    intro c
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph, by
      simpa only [SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_coe_set_eq] using
        (h_eq_all c (Finset.mem_univ c)).symm⟩
  have hGact_acyc : G_act.IsAcyclic := fun v p hp ↦ by
    let c := G_act.connectedComponentMk v
    have hmem : ∀ w ∈ p.support, w ∈ c.supp := fun w hw ↦ (c.mem_supp_iff w).mpr
      (SimpleGraph.ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hw)).symm
    have hmap : ((p.induce c.supp hmem).map
        (SimpleGraph.Embedding.induce c.supp).toHom).IsCycle := by
      rw [SimpleGraph.Walk.map_induce]; exact hp
    exact (h_each_tree c).isAcyclic _ hmap.of_map
  have hG_acyc : G.IsAcyclic := fun v p hp ↦ by
    have hmem : ∀ w ∈ p.support, m.y w = 1 := fun w hw ↦ by
      obtain ⟨z, _, hadj⟩ := SimpleGraph.adj_of_mem_walk_support p hp.not_nil hw
      rw [hG_adj] at hadj
      rcases hadj.2 with ⟨he, hx⟩ | ⟨he, hx⟩
      · exact (mp_y_eq_one_of_x_eq_one hm he hx).1
      · exact (mp_y_eq_one_of_x_eq_one hm he hx).2
    have hmap : ((p.induce {w : Node M H | m.y w = 1} hmem).map
        (SimpleGraph.Embedding.induce {w : Node M H | m.y w = 1}).toHom).IsCycle := by
      rw [SimpleGraph.Walk.map_induce]; exact hp
    exact hGact_acyc _ hmap.of_map
  have hD_oriented : D.IsOriented := by
    have hcard_eq : Fintype.card ↥A_act = Fintype.card G_act.edgeSet := by
      rw [Fintype.card_coe, ← h_edge_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hψ_inj := ((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, hcard_eq⟩).1
    rw [Digraph.isOriented_iff]; intro u v huv hvu; rw [hD_adj] at huv hvu
    have heq := @hψ_inj ⟨(u, v), Finset.mem_filter.mpr huv⟩ ⟨(v, u), Finset.mem_filter.mpr hvu⟩
      (Subtype.ext Sym2.eq_swap)
    exact (I.arcs_valid (u, v) huv.1).1 (congrArg Prod.fst (congrArg Subtype.val heq))
  have hD_forest : Digraph.IsOutForest D := by
    refine ⟨fun u₀ hcyc ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    · obtain ⟨S, hu₀S, hclosed⟩ := exists_closed_subset_of_transGen u₀ u₀ hcyc
      have hclosed' : ∀ w ∈ S, ∃ z ∈ S, D.Adj z w := fun w hw ↦
        let ⟨z, hz, hzw⟩ := hclosed w hw; ⟨z, Finset.insert_eq_of_mem hu₀S ▸ hz, hzw⟩
      let G_S : SimpleGraph ↥S := D.toSimpleGraphInclusive.induce (S : Set (Node M H))
      have hGi : D.toSimpleGraphInclusive.IsAcyclic := by rw [← hG_iso]; exact hG_acyc
      have hGS_acyc : G_S.IsAcyclic := hGi.embedding (SimpleGraph.Embedding.induce _)
      have : Nonempty ↥S := ⟨⟨u₀, hu₀S⟩⟩
      have hle_S := hGS_acyc.ncard_edgeSet_add_one_le_card
      let θ : ↥S → G_S.edgeSet := fun w ↦
        let hz := (hclosed' w.1 w.2).choose_spec
        ⟨s(⟨_, hz.1⟩, w), by
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj]
          exact ⟨hD_oriented.isLoopless.ne_of_adj hz.2, Or.inl hz.2⟩⟩
      have hθ_inj : Function.Injective θ := fun w₁ w₂ hEq ↦ by
        have h_sym := congrArg Subtype.val hEq; dsimp [θ] at h_sym; rw [Sym2.eq_iff] at h_sym
        rcases h_sym with ⟨_, hb⟩ | ⟨ha, hb⟩
        · exact hb
        · exfalso
          have ha' : (hclosed' w₁.1 w₁.2).choose = w₂.1 := congrArg Subtype.val ha
          have hb' : w₁.1 = (hclosed' w₂.1 w₂.2).choose := congrArg Subtype.val hb
          have hz₁ := (hclosed' w₁.1 w₁.2).choose_spec.2
          have hz₂ := (hclosed' w₂.1 w₂.2).choose_spec.2
          rw [ha'] at hz₁; rw [← hb'] at hz₂; exact hD_oriented.not_adj_symm hz₁ hz₂
      let _ : Fintype G_S.edgeSet := (Set.toFinite _).fintype
      have hS_le : S.card ≤ G_S.edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe S]
        exact Fintype.card_le_of_injective θ hθ_inj
      have hcard_S : Nat.card ↥S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      omega
    · rw [hD_adj] at h₁ h₂
      exact congrArg Prod.fst (mp_eq_of_snd_eq hm h₁.1 h₂.1 h₁.2 h₂.2 rfl)
  refine ⟨hG_acyc, hD_forest, fun C ↦ ?_⟩
  obtain ⟨v, hvC⟩ := C.exists_rep
  obtain ⟨h, hyh, hrh⟩ := mp_depot_root_of_y_eq_one hm hD_forest v.2
  have hsupp_walk : ∀ {a b : Node M H}, Relation.ReflTransGen D.Adj a b →
      ∀ ha : m.y a = 1, ∃ hb : m.y b = 1, G_act.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab ha; induction hab with
    | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @tail x y _ hxy ih =>
      rw [hD_adj] at hxy; have hy_y : m.y y = 1 := (mp_y_eq_one_of_x_eq_one hm hxy.1 hxy.2).2
      obtain ⟨hx_y, hrx⟩ := ih
      have hadj : G_act.Adj ⟨x, hx_y⟩ ⟨y, hy_y⟩ := by
        rw [SimpleGraph.induce_adj, hG_adj]; exact ⟨(I.arcs_valid (x, y) hxy.1).1, Or.inl hxy⟩
      exact ⟨hy_y, hrx.trans hadj.reachable⟩
  obtain ⟨hv', hreach⟩ := hsupp_walk hrh hyh
  have hmem_C : (⟨Node.depot h, hyh⟩ : {x : Node M H | m.y x = 1}) ∈ C := by
    change G_act.connectedComponentMk ⟨Node.depot h, hyh⟩ = C
    rw [← hvC]; exact SimpleGraph.ConnectedComponent.sound hreach
  refine ⟨h, ⟨hyh, hmem_C⟩, fun h' ⟨hyh', hmem_C'⟩ ↦ ?_⟩
  have hreach_act := C.reachable_of_mem_supp hmem_C' hmem_C
  have hwcc : D.toWCC (Node.depot h') = D.toWCC (Node.depot h) := by
    rw [Digraph.toWCC_eq_iff_reachable, ← hG_iso]
    exact hreach_act.map (SimpleGraph.Embedding.induce _).toHom
  exact Sum.inr.inj (hD_forest.eq_of_isSource_of_toWCC_eq
    (mp_depot_isSource I m h') (mp_depot_isSource I m h) hwcc)

end UFTInstance

end ValidInequalities

/-- Non-vacuity benchmark check: `twoDepotBenchmarkUFT` admits a cut-augmented Master Program
optimal solution attaining objective value `450`. -/
theorem twoDepotBenchmarkUFT_mpCutOptimal :
    ∃ m : MPSolution (Fin 3) (Fin 2),
      twoDepotBenchmarkUFT.IsMPCutOptimal m ∧ twoDepotBenchmarkUFT.mpObjective m = 450 := by
  obtain ⟨s, hs, hobj⟩ := twoDepotBenchmarkUFT_exists_isOptimal
  refine ⟨s.toMPSolution, ?_, (UFTInstance.mpObjective_toMPSolution _ s).trans hobj⟩
  exact (UFTInstance.isMPCutOptimal_iff_exists_isOptimal twoDepotBenchmarkUFT_maxLoad_nonneg
    twoDepotBenchmarkUFT_demand_nonneg twoDepotBenchmarkUFT_demand_le_maxLoad).mpr
    ⟨s.f, by simpa using hs⟩

section ErrataCounterexamples

/-- Literal Eq. (14) (`\eqref{eq:cut-capacity}`) fails for every `MPSolution` whenever
`I.maxLoad < 0` (at `Mhat = ∅`, requiring `0 ≤ -2`). -/
theorem not_satisfiesCapacityCuts_of_maxLoad_neg {M H : Type*} (I : UFTInstance M H)
    (m : MPSolution M H) (hneg : I.maxLoad < 0) : ¬ I.SatisfiesCapacityCuts m := by
  classical
  rw [UFTInstance.satisfiesCapacityCuts_def]
  intro hCap
  have h0 := hCap ∅ (by simpa using hneg)
  have hsum0 : (∑ e ∈ I.arcs with (∃ i ∈ (∅ : Finset M), e.1 = Node.microhub i) ∧
      (∃ j ∈ (∅ : Finset M), e.2 = Node.microhub j), m.x e) = 0 := by simp
  have h0' : (0 : ℝ) ≤ ((∅ : Finset M).card : ℝ) - 2 := by convert h0; exact hsum0.symm
  norm_num at h0'

/-- Two-microhub, one-depot counterexample (`P = [10, 3]`, `P_max = 5`, `n_d = 1`, single arc
`(depot 0, microhub 1)`) showing that literal Eq. (14) can be unsatisfiable on a feasible
instance with strictly positive demands. -/
def singleHeavyMicrohubInstance : UFTInstance (Fin 2) (Fin 1) where
  arcs := {(Node.depot 0, Node.microhub 1)}
  arcs_valid := by
    intro e he; simp only [mem_singleton] at he; subst he
    exact ⟨by decide, 1, rfl⟩
  numDepots := 1
  demand := fun i ↦ match i with | 0 => 10 | 1 => 3
  maxLoad := 5
  distBudget := 1
  dist := fun _ ↦ 1

/-- Optimal feasible MIP solution on `singleHeavyMicrohubInstance`, serving microhub `1` while
leaving oversized microhub `0` closed. -/
def singleHeavyMicrohubSolution : UFTSolution (Fin 2) (Fin 1) where
  y := fun v ↦ match v with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr _ => 1
  x := fun e ↦ if e = (Node.depot 0, Node.microhub 1) then 1 else 0
  f := fun v e ↦ if v = 1 ∧ e = (Node.depot 0, Node.microhub 1) then 1 else 0

/-- **Case-1 Eq. (14) counterexample**: on `singleHeavyMicrohubInstance`, `0 ≤ maxLoad` and
all demands are strictly positive, `singleHeavyMicrohubSolution` is MIP-optimal (`objective = 3`),
yet **no** `MPSolution` satisfies literal Eq. (14) (`Mhat = {0}` forces `0 ≤ -1`), whereas
`SatisfiesRepairedCapacityCuts` holds and certifies optimality of
`singleHeavyMicrohubSolution.toMPSolution`. -/
theorem singleHeavyMicrohub_refutes_literal_capacityCut :
    0 ≤ singleHeavyMicrohubInstance.maxLoad ∧
    (∀ i : Fin 2, 0 < singleHeavyMicrohubInstance.demand i) ∧
    singleHeavyMicrohubInstance.IsOptimal singleHeavyMicrohubSolution ∧
    (∀ m : MPSolution (Fin 2) (Fin 1),
      ¬ singleHeavyMicrohubInstance.SatisfiesCapacityCuts m) ∧
    singleHeavyMicrohubInstance.IsMPRepairedCutOptimal
      singleHeavyMicrohubSolution.toMPSolution := by
  have hLoad : 0 ≤ singleHeavyMicrohubInstance.maxLoad := by
    dsimp [singleHeavyMicrohubInstance]; norm_num
  have hDemPos : ∀ i : Fin 2, 0 < singleHeavyMicrohubInstance.demand i := fun i ↦ by
    fin_cases i <;> dsimp [singleHeavyMicrohubInstance] <;> norm_num
  have hOpt : singleHeavyMicrohubInstance.IsOptimal singleHeavyMicrohubSolution := by
    rw [UFTInstance.isOptimal_def]
    refine ⟨?_, ?_⟩
    · rw [UFTInstance.isFeasible_def, UFTInstance.flowConservationAtTarget_def,
        UFTInstance.flowConservationAtOther_def, UFTInstance.withinDistBudget_def,
        UFTInstance.depotOutDegree_def, UFTInstance.exactDepotCount_def,
        UFTInstance.microhubInDegree_def, UFTInstance.depotLoadCapacity_def,
        UFTInstance.flowBounds_def, UFTInstance.binaryNodeVars_def, UFTInstance.binaryArcVars_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; fin_cases v <;>
          simp [Finset.filter_singleton, singleHeavyMicrohubInstance, singleHeavyMicrohubSolution]
      · intro i v hiv; fin_cases i <;> fin_cases v <;> simp at hiv <;>
          simp [Finset.filter_singleton, singleHeavyMicrohubInstance, singleHeavyMicrohubSolution]
      · norm_num [Finset.sum_singleton, singleHeavyMicrohubInstance, singleHeavyMicrohubSolution]
      · intro h; fin_cases h
        simp [Finset.filter_singleton, singleHeavyMicrohubInstance, singleHeavyMicrohubSolution]
      · norm_num [singleHeavyMicrohubInstance, singleHeavyMicrohubSolution, Fin.sum_univ_succ]
      · intro j; fin_cases j <;>
          simp [Finset.filter_singleton, singleHeavyMicrohubInstance, singleHeavyMicrohubSolution]
      · intro h; fin_cases h
        norm_num [Finset.sum_filter, Finset.sum_singleton,
          singleHeavyMicrohubInstance, singleHeavyMicrohubSolution, Fin.sum_univ_succ]
      · intro e he v
        simp only [singleHeavyMicrohubInstance, mem_singleton] at he
        subst he; fin_cases v <;> simp [singleHeavyMicrohubSolution]
      · intro i; fin_cases i <;> simp [singleHeavyMicrohubSolution]
      · intro e he
        simp only [singleHeavyMicrohubInstance, mem_singleton] at he
        exact Or.inr (by simp [singleHeavyMicrohubSolution, he])
    · intro s' hs'
      have hdeg0 : s'.y (Node.microhub 0) = 0 := by
        have hms := hs'; rw [UFTInstance.isFeasible_def, UFTInstance.microhubInDegree_def] at hms
        have h0 := hms.2.2.2.2.2.1 0
        dsimp [singleHeavyMicrohubInstance] at h0
        rw [Finset.sum_filter, Finset.sum_singleton] at h0
        simp at h0
        exact h0.symm
      have hy1 : s'.y (Node.microhub 1) ≤ 1 := hs'.y_le_one _
      simp only [UFTInstance.objective_def, singleHeavyMicrohubInstance,
        singleHeavyMicrohubSolution, Fin.sum_univ_succ, Fin.sum_univ_zero]
      rw [hdeg0]
      norm_num; linarith
  have hNoLit : ∀ m : MPSolution (Fin 2) (Fin 1),
      ¬ singleHeavyMicrohubInstance.SatisfiesCapacityCuts m := by
    classical
    intro m hCap
    rw [UFTInstance.satisfiesCapacityCuts_def] at hCap
    have h1 := hCap {0} (by dsimp [singleHeavyMicrohubInstance]; norm_num)
    have hsum : (∑ e ∈ singleHeavyMicrohubInstance.arcs with
        (∃ i ∈ ({0} : Finset (Fin 2)), e.1 = Node.microhub i) ∧
        (∃ j ∈ ({0} : Finset (Fin 2)), e.2 = Node.microhub j), m.x e) = 0 := by
      rw [Finset.sum_filter]
      simp [singleHeavyMicrohubInstance, Sum.inr_ne_inl]
    have hcongr :
        (∑ e ∈ singleHeavyMicrohubInstance.arcs with
            (∃ i ∈ ({0} : Finset (Fin 2)), e.1 = Node.microhub i) ∧
            (∃ j ∈ ({0} : Finset (Fin 2)), e.2 = Node.microhub j), m.x e) =
          ∑ e ∈ singleHeavyMicrohubInstance.arcs with
            (∃ i ∈ ({0} : Finset (Fin 2)), e.1 = Node.microhub i) ∧
            (∃ j ∈ ({0} : Finset (Fin 2)), e.2 = Node.microhub j), m.x e :=
      Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
    have h1' : (0 : ℝ) ≤ (({0} : Finset (Fin 2)).card : ℝ) - 2 := by
      rw [← hsum, ← hcongr]; exact h1
    norm_num at h1'
  have hRepOpt : singleHeavyMicrohubInstance.IsMPRepairedCutOptimal
      singleHeavyMicrohubSolution.toMPSolution :=
    (UFTInstance.isMPRepairedCutOptimal_iff_exists_isOptimal hLoad
      (fun i ↦ (hDemPos i).le)).mpr ⟨singleHeavyMicrohubSolution.f, by simpa using hOpt⟩
  exact ⟨hLoad, hDemPos, hOpt, hNoLit, hRepOpt⟩

/-- Three-microhub, one-depot chain counterexample (`P = [5, 5, -3]`, `P_max = 7`, `n_d = 1`,
chain `depot 0 -> 0 -> 1 -> 2`) showing that negative demands break both Eq. (14) and
Proposition 4 Eq. (16) (`\eqref{capacityCut}`) on feasible MIP solutions, even when
`0 ≤ maxLoad` and `∀ i, demand i ≤ maxLoad`. -/
def negDemandChainInstance : UFTInstance (Fin 3) (Fin 1) where
  arcs :=
    {(Node.depot 0, Node.microhub 0),
     (Node.microhub 0, Node.microhub 1),
     (Node.microhub 1, Node.microhub 2)}
  arcs_valid := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by decide, 0, rfl⟩
    · exact ⟨by decide, 1, rfl⟩
    · exact ⟨by decide, 2, rfl⟩
  numDepots := 1
  demand := fun i ↦ match i with | 0 => 5 | 1 => 5 | 2 => -3
  maxLoad := 7
  distBudget := 3
  dist := fun _ ↦ 1

/-- Feasible MIP solution routing unit flow along the chain `depot 0 -> 0 -> 1 -> 2` in
`negDemandChainInstance`. -/
def negDemandChainSolution : UFTSolution (Fin 3) (Fin 1) where
  y := fun _ ↦ 1
  x := fun e ↦ if e ∈ negDemandChainInstance.arcs then 1 else 0
  f := fun v e ↦
    match v with
    | 0 => if e = (Node.depot 0, Node.microhub 0) then 1 else 0
    | 1 => if e = (Node.depot 0, Node.microhub 0) ∨
        e = (Node.microhub 0, Node.microhub 1) then 1 else 0
    | 2 => if e ∈ negDemandChainInstance.arcs then 1 else 0

/-- **Negative-demand counterexample for Eq. (14) and Proposition 4 Eq. (16)**:
`negDemandChainInstance` satisfies `0 ≤ maxLoad` and `∀ i, demand i ≤ maxLoad`, and
`negDemandChainSolution` is MIP-feasible, yet for `Mhat = {0, 1}` and `hhat = 0`,
`∑ i ∈ Mhat, demand i = 10 > 7 = maxLoad`, refuting `SatisfiesCapacityCuts`,
`SatisfiesRepairedCapacityCuts`, and Proposition 4 Eq. (16) (`10 > 7` at `z = 0`). -/
theorem negDemandChain_refutes_capacityCut_and_depotVI :
    0 ≤ negDemandChainInstance.maxLoad ∧
    (∀ i : Fin 3, negDemandChainInstance.demand i ≤ negDemandChainInstance.maxLoad) ∧
    negDemandChainInstance.IsFeasible negDemandChainSolution ∧
    ¬ negDemandChainInstance.SatisfiesCapacityCuts negDemandChainSolution.toMPSolution ∧
    ¬ negDemandChainInstance.SatisfiesRepairedCapacityCuts
        negDemandChainSolution.toMPSolution ∧
    negDemandChainInstance.maxLoad <
      (∑ i ∈ ({0, 1} : Finset (Fin 3)), negDemandChainInstance.demand i) ∧
    ((1 - negDemandChainInstance.depotCapacityCrossingCount
        negDemandChainSolution {0, 1} 0) * negDemandChainInstance.maxLoad +
      (negDemandChainInstance.numDepots : ℝ) * negDemandChainInstance.maxLoad *
        negDemandChainInstance.depotCapacityCrossingCount
          negDemandChainSolution {0, 1} 0 <
      ∑ e ∈ negDemandChainInstance.arcs with
        e.1 ∈ UFTInstance.depotCapacityCutSet ({0, 1} : Finset (Fin 3)) (0 : Fin 1) ∧
        e.2 ∈ UFTInstance.depotCapacityCutSet ({0, 1} : Finset (Fin 3)) (0 : Fin 1),
        negDemandChainSolution.x e *
          (match e.2 with
           | Sum.inl j => negDemandChainInstance.demand j
           | Sum.inr _ => 0)) := by
  classical
  have hLoad : 0 ≤ negDemandChainInstance.maxLoad := by
    dsimp [negDemandChainInstance]; norm_num
  have hDemLe : ∀ i : Fin 3, negDemandChainInstance.demand i ≤ negDemandChainInstance.maxLoad :=
    fun i ↦ by fin_cases i <;> dsimp [negDemandChainInstance] <;> norm_num
  have hFeas : negDemandChainInstance.IsFeasible negDemandChainSolution := by
    rw [UFTInstance.isFeasible_def, UFTInstance.flowConservationAtTarget_def,
      UFTInstance.flowConservationAtOther_def, UFTInstance.withinDistBudget_def,
      UFTInstance.depotOutDegree_def, UFTInstance.exactDepotCount_def,
      UFTInstance.microhubInDegree_def, UFTInstance.depotLoadCapacity_def,
      UFTInstance.flowBounds_def, UFTInstance.binaryNodeVars_def, UFTInstance.binaryArcVars_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          negDemandChainInstance, negDemandChainSolution]
    · intro i v hiv; fin_cases i <;> fin_cases v <;> simp at hiv <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          negDemandChainInstance, negDemandChainSolution]
    · dsimp [negDemandChainInstance, negDemandChainSolution]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    · intro h; fin_cases h
      simp [Finset.filter_insert, Finset.filter_singleton,
        negDemandChainInstance, negDemandChainSolution]
    · norm_num [negDemandChainInstance, negDemandChainSolution, Fin.sum_univ_succ]
    · intro j; fin_cases j <;>
        simp [Finset.filter_insert, Finset.filter_singleton,
          negDemandChainInstance, negDemandChainSolution]
    · intro h; fin_cases h
      norm_num [Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton,
        negDemandChainInstance, negDemandChainSolution, Fin.sum_univ_succ]
    · intro e he v
      simp only [negDemandChainInstance, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> fin_cases v <;>
        simp [negDemandChainInstance, negDemandChainSolution]
    · intro i; exact Or.inr rfl
    · intro e he; exact Or.inr (by dsimp [negDemandChainSolution]; exact ite_eq_left he)
  have hExceed : negDemandChainInstance.maxLoad <
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), negDemandChainInstance.demand i := by
    norm_num [Finset.sum_insert, Finset.sum_singleton, negDemandChainInstance]
  have hNoLit : ¬ negDemandChainInstance.SatisfiesCapacityCuts
      negDemandChainSolution.toMPSolution := by
    intro hCap
    rw [UFTInstance.satisfiesCapacityCuts_def] at hCap
    have h1 := hCap {0, 1} hExceed
    rw [Finset.sum_filter] at h1
    dsimp [negDemandChainInstance, negDemandChainSolution] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
    simp [Sum.inr_ne_inl] at h1
    norm_num at h1
  have hNoRep : ¬ negDemandChainInstance.SatisfiesRepairedCapacityCuts
      negDemandChainSolution.toMPSolution := by
    intro hCap
    rw [UFTInstance.satisfiesRepairedCapacityCuts_def] at hCap
    have h2 := hCap.2.2 {0, 1} (by norm_num) hExceed
    rw [Finset.sum_filter] at h2
    dsimp [negDemandChainInstance, negDemandChainSolution] at h2
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h2
    simp [Sum.inr_ne_inl] at h2
    norm_num at h2
  have hz0 : negDemandChainInstance.depotCapacityCrossingCount
      negDemandChainSolution {0, 1} 0 = 0 := by
    rw [UFTInstance.depotCapacityCrossingCount_def, Finset.sum_filter]
    dsimp [negDemandChainInstance, negDemandChainSolution]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  refine ⟨hLoad, hDemLe, hFeas, hNoLit, hNoRep, hExceed, ?_⟩
  rw [hz0]
  have hLHS :
      (∑ e ∈ negDemandChainInstance.arcs with
          e.1 ∈ UFTInstance.depotCapacityCutSet ({0, 1} : Finset (Fin 3)) (0 : Fin 1) ∧
          e.2 ∈ UFTInstance.depotCapacityCutSet ({0, 1} : Finset (Fin 3)) (0 : Fin 1),
          negDemandChainSolution.x e *
            (match e.2 with
             | Sum.inl j => negDemandChainInstance.demand j
             | Sum.inr _ => 0)) = 10 := by
    rw [Finset.sum_filter]
    dsimp [negDemandChainInstance, negDemandChainSolution]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [UFTInstance.mem_depotCapacityCutSet_depot,
      UFTInstance.mem_depotCapacityCutSet_microhub, mem_insert, mem_singleton, true_or, or_true,
      and_self, ↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, and_false, add_zero, one_mul]
    norm_num
  rw [hLHS]
  dsimp [negDemandChainInstance]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2405_04618
