module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.AdjacencyIrreducibility

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Concrete Buffered Network Witnesses

This module constructs concrete finite and infinite `BufferedNetwork` instances validating the
standing hypotheses of `Papers.«arxiv-2404.14090».BufferedNetwork` and separating key graph and
spectral properties:

1. `twoVertexBufferedNetwork`: a finite strongly connected two-vertex network (`Fin 2`, `0 ↔ 1`)
   buffered at `{0}`, witnessing `IsIrreducibleOperator adjOp`.
2. `bilateralPathBufferedNetwork`: an infinite shift network on `ℤ` (`n → n + 1`), witnessing
   `¬ IsIrreducibleOperator adjOp`.
3. `recurrentRayBufferedNetwork`: an infinite strongly connected network on `ℕ` (`0 → 1`, `n → 0`
   with weight `2 / 3`, `n → n + 1` with weight `1 / 3` for `n ≥ 1`), admitting an explicit
   nonzero `ℓ¹(E)` fixed vector of `adjOp` (`exists_fixedPoint_recurrentRayBufferedNetwork`) and a
   unique normalized strictly positive generator
   (`exists_unique_pos_fixedPoint_recurrentRayBufferedNetwork`).

## Main declarations

- `Papers.«arxiv-2404.14090».twoVertexBufferedNetwork`
- `Papers.«arxiv-2404.14090».isStronglyConnected_twoVertexBufferedNetwork`
- `Papers.«arxiv-2404.14090».isIrreducibleOperator_twoVertexBufferedNetwork`
- `Papers.«arxiv-2404.14090».bilateralPathBufferedNetwork`
- `Papers.«arxiv-2404.14090».not_isStronglyConnected_bilateralPathBufferedNetwork`
- `Papers.«arxiv-2404.14090».not_isIrreducibleOperator_bilateralPathBufferedNetwork`
- `Papers.«arxiv-2404.14090».recurrentRayBufferedNetwork`
- `Papers.«arxiv-2404.14090».isStronglyConnected_recurrentRayBufferedNetwork`
- `Papers.«arxiv-2404.14090».exists_fixedPoint_recurrentRayBufferedNetwork`
- `Papers.«arxiv-2404.14090».exists_unique_pos_fixedPoint_recurrentRayBufferedNetwork`

## Source correspondence

- Section 2 (`\label{section:a-model-for-a-buffered-transport-problem-on-a-graph}`) and Section 5
  (Remark / Proposition 5.1, Proposition 5.3) of Dobrick–Martin (`arXiv:2404.14090`): joint
  satisfiability of the standing model assumptions on finite and infinite graphs and existence of
  positive fixed points of `𝔹` in `ℓ¹(E)` on infinite strongly connected networks.
-/

public section

namespace Papers.arxiv_2404_14090

open Filter MeasureTheory Relation Set
open scoped ENNReal

private instance instIsFiniteMeasureUnitIooConcrete :
    IsFiniteMeasure (volume.restrict
      ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private noncomputable def unitConstOneVel :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1 :=
  TauCeti.W1p.const 1

private lemma velRep_unitConstOneVel (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one unitConstOneVel x = 1 := by
  rw [unitConstOneVel, TauCeti.W1p.intervalRepresentativeL_const]; rfl

private lemma norm_unitConstOneVel_le_one : ‖unitConstOneVel‖ ≤ 1 := by
  refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient unitConstOneVel).trans ?_
  rw [unitConstOneVel, TauCeti.W1p.value_const, TauCeti.W1p.gradient_const, norm_zero, add_zero]
  refine (MeasureTheory.Lp.norm_const_le 1
    (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ))
    (1 : ℝ)).trans_eq ?_
  simp [Measure.real, Real.volume_Ioo]

private noncomputable def ofFixedPointFreeEquiv {V : Type*} [Nonempty V] [Countable V]
    [DecidableEq V] (σ : V ≃ V) (hσ : ∀ v : V, σ v ≠ v) (B : Set V) (hB : B.Nonempty) :
    BufferedNetwork V where
  graph := ⟨fun u v ↦ v = σ u⟩
  loopless v hv := hσ v hv.symm
  locallyFiniteOut u := by
    have heq : (⟨fun a b : V ↦ b = σ a⟩ : Digraph V).outNeighborSet u = {σ u} := by ext; rfl
    exact heq ▸ Set.finite_singleton (σ u)
  hasIncoming v := ⟨σ.symm v, (σ.apply_symm_apply v).symm⟩
  hasOutgoing u := ⟨σ u, rfl⟩
  buffered := B
  buffered_nonempty := hB
  weight v e := if v = e.1.1 then 1 else 0
  weight_eq_zero_of_ne_tail v e h := ite_eq_right_iff.mpr fun heq ↦ (h heq).elim
  weight_pos_of_eq_tail _ := by simp
  weight_le_one _ _ := by split_ifs <;> norm_num
  tsum_weight_eq_one v := by
    let ev : ↥(⟨fun a b : V ↦ b = σ a⟩ : Digraph V).arcSet := ⟨(v, σ v), rfl⟩
    rw [tsum_eq_single ev]
    · simp [ev]
    · rintro ⟨⟨a, b⟩, hab⟩ hev
      refine ite_eq_right_iff.mpr fun hva ↦ False.elim (hev ?_)
      change b = σ a at hab
      subst hva hab; rfl
  vel _ := unitConstOneVel
  cMin := 1
  cMax := 1
  w11Bound := 1
  cMin_pos := zero_lt_one
  cMin_le_vel _ x := by rw [velRep_unitConstOneVel]
  vel_le_cMax _ x := by rw [velRep_unitConstOneVel]
  norm_vel_le _ := norm_unitConstOneVel_le_one
  rate _ := 1
  rate_pos _ := zero_lt_one

/-- Concrete finite strongly connected buffered network on `Fin 2` (2-cycle `0 ↔ 1`, buffered at
vertex `0`, unbuffered at vertex `1`, unit velocity and release rate). -/
noncomputable def twoVertexBufferedNetwork : BufferedNetwork (Fin 2) :=
  ofFixedPointFreeEquiv (Equiv.addRight 1) (by intro v; fin_cases v <;> decide) {0} ⟨0, rfl⟩

@[simp]
theorem twoVertexBufferedNetwork_adj (u v : Fin 2) :
    twoVertexBufferedNetwork.graph.Adj u v ↔ v = u + 1 := Iff.rfl

/-- `twoVertexBufferedNetwork` has buffered set `{0}`. -/
@[simp]
theorem twoVertexBufferedNetwork_buffered :
    twoVertexBufferedNetwork.buffered = {0} := by
  simp only [twoVertexBufferedNetwork, ofFixedPointFreeEquiv]

/-- `twoVertexBufferedNetwork` has a strongly connected underlying graph. -/
theorem isStronglyConnected_twoVertexBufferedNetwork :
    twoVertexBufferedNetwork.graph.IsStronglyConnected := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single (by simp)
  · exact .single (by simp)
  · exact .refl

/-- The adjacency operator of `twoVertexBufferedNetwork` is irreducible. -/
theorem isIrreducibleOperator_twoVertexBufferedNetwork :
    IsIrreducibleOperator twoVertexBufferedNetwork.adjOp :=
  (twoVertexBufferedNetwork.isStronglyConnected_iff_isIrreducible_adjOp).mp
    isStronglyConnected_twoVertexBufferedNetwork

/-- Concrete infinite buffered network on `ℤ` with directed shift edges `n → n + 1` and buffers at
every vertex (`B = ℤ`). -/
noncomputable def bilateralPathBufferedNetwork : BufferedNetwork ℤ :=
  ofFixedPointFreeEquiv (Equiv.addRight 1) (fun n hn ↦ by change n + 1 = n at hn; omega)
    Set.univ ⟨0, trivial⟩

@[simp]
theorem bilateralPathBufferedNetwork_adj (u v : ℤ) :
    bilateralPathBufferedNetwork.graph.Adj u v ↔ v = u + 1 := Iff.rfl

@[simp]
theorem bilateralPathBufferedNetwork_buffered :
    bilateralPathBufferedNetwork.buffered = Set.univ := by
  simp only [bilateralPathBufferedNetwork, ofFixedPointFreeEquiv]

@[simp]
theorem bilateralPathBufferedNetwork_rate (v : bilateralPathBufferedNetwork.Buf) :
    bilateralPathBufferedNetwork.rate v = 1 := by
  simp only [bilateralPathBufferedNetwork, ofFixedPointFreeEquiv]

@[simp]
theorem bilateralPathBufferedNetwork_cMin : bilateralPathBufferedNetwork.cMin = 1 := by
  simp only [bilateralPathBufferedNetwork, ofFixedPointFreeEquiv]

@[simp]
theorem bilateralPathBufferedNetwork_cMax : bilateralPathBufferedNetwork.cMax = 1 := by
  simp only [bilateralPathBufferedNetwork, ofFixedPointFreeEquiv]

@[simp]
theorem bilateralPathBufferedNetwork_w11Bound : bilateralPathBufferedNetwork.w11Bound = 1 := by
  simp only [bilateralPathBufferedNetwork, ofFixedPointFreeEquiv]

/-- Constant velocity `1` on every edge of `bilateralPathBufferedNetwork`. -/
@[simp]
theorem bilateralPathBufferedNetwork_velRep (e : bilateralPathBufferedNetwork.Edge)
    (x : Icc (0 : ℝ) 1) : bilateralPathBufferedNetwork.velRep e x = 1 := by
  change TauCeti.W1p.intervalRepresentativeL zero_lt_one
    (bilateralPathBufferedNetwork.vel e) x = 1
  rw [show bilateralPathBufferedNetwork.vel e = unitConstOneVel from rfl, velRep_unitConstOneVel]

/-- `bilateralPathBufferedNetwork` is not strongly connected (`1` cannot reach `0`), providing a
non-irreducible separator witness for `IsIrreducibleOperator`. -/
theorem not_isStronglyConnected_bilateralPathBufferedNetwork :
    ¬ bilateralPathBufferedNetwork.graph.IsStronglyConnected := by
  intro hconn
  have hmono : ∀ {a b : ℤ}, ReflTransGen bilateralPathBufferedNetwork.graph.Adj a b → a ≤ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @tail c d _ hcd ih =>
      rw [bilateralPathBufferedNetwork_adj] at hcd
      omega
  have h10 := hmono (hconn 1 0)
  omega

/-- The adjacency operator of `bilateralPathBufferedNetwork` is not irreducible. -/
theorem not_isIrreducibleOperator_bilateralPathBufferedNetwork :
    ¬ IsIrreducibleOperator bilateralPathBufferedNetwork.adjOp :=
  mt (bilateralPathBufferedNetwork.isStronglyConnected_iff_isIrreducible_adjOp).mpr
    not_isStronglyConnected_bilateralPathBufferedNetwork

private def recurrentRayDigraph : Digraph ℕ where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u ≠ 0 ∧ (v = 0 ∨ v = u + 1))

private noncomputable def recurrentRayWeight (v : ℕ) (e : ↥recurrentRayDigraph.arcSet) : ℝ :=
  if v = e.1.1 then (if v = 0 then 1 else if e.1.2 = 0 then 2 / 3 else 1 / 3) else 0

/-- Concrete infinite strongly connected buffered network on `ℕ` with arcs `0 → 1` (weight `1`),
`n → 0` (weight `2 / 3`), and `n → n + 1` (weight `1 / 3`) for `n ≥ 1`, buffered at all vertices
with prescribed release rates `k : ℕ → ℝ`. -/
noncomputable def recurrentRayBufferedNetwork (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    BufferedNetwork ℕ where
  graph := recurrentRayDigraph
  loopless v hv := by rcases hv with ⟨rfl, _⟩ | ⟨_, _ | _⟩ <;> omega
  locallyFiniteOut v := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (Set.finite_singleton 1).subset fun w hw ↦ by
        rcases hw with ⟨_, rfl⟩ | ⟨h0, _⟩
        · rfl
        · exact (h0 rfl).elim
    · exact ({0, v + 1} : Set ℕ).toFinite.subset fun w hw ↦ by
        rcases hw with ⟨h0, _⟩ | ⟨_, h⟩
        · exact (hv h0).elim
        · exact h
  hasIncoming v := by
    rcases v with _ | m
    · exact ⟨1, Or.inr ⟨Nat.one_ne_zero, Or.inl rfl⟩⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨m, Or.inr ⟨hm, Or.inr rfl⟩⟩
  hasOutgoing v := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨hv, Or.inl rfl⟩⟩
  buffered := Set.univ
  buffered_nonempty := ⟨0, trivial⟩
  weight := recurrentRayWeight
  weight_eq_zero_of_ne_tail v e h := by
    dsimp [recurrentRayWeight]; exact ite_eq_right_iff.mpr fun heq ↦ (h heq).elim
  weight_pos_of_eq_tail e := by
    dsimp [recurrentRayWeight]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    split_ifs <;> norm_num
  weight_le_one _ _ := by dsimp [recurrentRayWeight]; split_ifs <;> norm_num
  tsum_weight_eq_one v := by
    classical
    rcases eq_or_ne v 0 with rfl | hv
    · let e01 : ↥recurrentRayDigraph.arcSet := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
      rw [tsum_eq_single e01]
      · simp [recurrentRayWeight, e01]
      · rintro ⟨⟨u, w⟩, huw⟩ hne
        dsimp [recurrentRayWeight]
        refine ite_eq_right_iff.mpr fun (hu0 : 0 = u) ↦ False.elim (hne ?_)
        rcases huw with ⟨_, hw⟩ | ⟨h0, _⟩
        · exact Subtype.ext (Prod.ext hu0.symm hw)
        · exact (h0 hu0.symm).elim
    · let ev0 : ↥recurrentRayDigraph.arcSet := ⟨(v, 0), Or.inr ⟨hv, Or.inl rfl⟩⟩
      let evs : ↥recurrentRayDigraph.arcSet := ⟨(v, v + 1), Or.inr ⟨hv, Or.inr rfl⟩⟩
      have hdistinct : ev0 ≠ evs := fun h ↦ by
        have h1 : (0 : ℕ) = v + 1 := congrArg (fun e : ↥recurrentRayDigraph.arcSet ↦ e.1.2) h
        omega
      rw [tsum_eq_sum (s := ({ev0, evs} : Finset ↥recurrentRayDigraph.arcSet))]
      · rw [Finset.sum_pair hdistinct]; simp [recurrentRayWeight, ev0, evs, hv]; norm_num
      · rintro ⟨⟨u, w⟩, huw⟩ hnotmem
        dsimp [recurrentRayWeight]
        refine ite_eq_right_iff.mpr fun (hvu : v = u) ↦ False.elim (hnotmem ?_)
        have hmem : (⟨(u, w), huw⟩ : ↥recurrentRayDigraph.arcSet) = ev0 ∨
            (⟨(u, w), huw⟩ : ↥recurrentRayDigraph.arcSet) = evs := by
          rcases huw with ⟨hu0, _⟩ | ⟨_, hw0 | hwu⟩
          · exact (hv (hvu.trans hu0)).elim
          · exact .inl (Subtype.ext (Prod.ext hvu.symm hw0))
          · exact .inr (Subtype.ext (Prod.ext hvu.symm (hwu.trans (congrArg (· + 1) hvu.symm))))
        rcases hmem with h | h <;> rw [h]
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  vel _ := unitConstOneVel
  cMin := 1
  cMax := 1
  w11Bound := 1
  cMin_pos := zero_lt_one
  cMin_le_vel _ x := by rw [velRep_unitConstOneVel]
  vel_le_cMax _ x := by rw [velRep_unitConstOneVel]
  norm_vel_le _ := norm_unitConstOneVel_le_one
  rate v := k v.1
  rate_pos v := hk v.1

@[simp]
theorem recurrentRayBufferedNetwork_adj (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) (u v : ℕ) :
    (recurrentRayBufferedNetwork k hk).graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u ≠ 0 ∧ (v = 0 ∨ v = u + 1)) := Iff.rfl

@[simp]
theorem recurrentRayBufferedNetwork_buffered (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    (recurrentRayBufferedNetwork k hk).buffered = Set.univ := by
  simp only [recurrentRayBufferedNetwork]

@[simp]
theorem recurrentRayBufferedNetwork_rate (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n)
    (v : (recurrentRayBufferedNetwork k hk).Buf) :
    (recurrentRayBufferedNetwork k hk).rate v = k v.1 := by
  simp only [recurrentRayBufferedNetwork]

@[simp]
theorem recurrentRayBufferedNetwork_velRep (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n)
    (e : (recurrentRayBufferedNetwork k hk).Edge) (x : Icc (0 : ℝ) 1) :
    (recurrentRayBufferedNetwork k hk).velRep e x = 1 := by
  change TauCeti.W1p.intervalRepresentativeL zero_lt_one
    ((recurrentRayBufferedNetwork k hk).vel e) x = 1
  rw [show (recurrentRayBufferedNetwork k hk).vel e = unitConstOneVel from rfl,
    velRep_unitConstOneVel]

@[simp]
theorem recurrentRayBufferedNetwork_cMin (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    (recurrentRayBufferedNetwork k hk).cMin = 1 := by
  simp only [recurrentRayBufferedNetwork]

@[simp]
theorem recurrentRayBufferedNetwork_cMax (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    (recurrentRayBufferedNetwork k hk).cMax = 1 := by
  simp only [recurrentRayBufferedNetwork]

@[simp]
theorem recurrentRayBufferedNetwork_w11Bound (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    (recurrentRayBufferedNetwork k hk).w11Bound = 1 := by
  simp only [recurrentRayBufferedNetwork]

theorem recurrentRayBufferedNetwork_weight (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n)
    (v : ℕ) (e : (recurrentRayBufferedNetwork k hk).Edge) :
    (recurrentRayBufferedNetwork k hk).weight v e =
      if v = e.1.1 then (if v = 0 then 1 else if e.1.2 = 0 then 2 / 3 else 1 / 3) else 0 := by
  simp only [recurrentRayBufferedNetwork, recurrentRayWeight]

/-- `recurrentRayBufferedNetwork k hk` is strongly connected for every positive rate sequence `k`.
-/
theorem isStronglyConnected_recurrentRayBufferedNetwork (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    (recurrentRayBufferedNetwork k hk).graph.IsStronglyConnected := by
  have h0_to : ∀ n : ℕ, ReflTransGen (recurrentRayBufferedNetwork k hk).graph.Adj 0 n := fun n ↦ by
    induction n with
    | zero => exact .refl
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact .single ((recurrentRayBufferedNetwork_adj k hk 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact ih.tail
          ((recurrentRayBufferedNetwork_adj k hk m (m + 1)).mpr (Or.inr ⟨hm, Or.inr rfl⟩))
  have hto_0 : ∀ u : ℕ, ReflTransGen (recurrentRayBufferedNetwork k hk).graph.Adj u 0 := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · exact .refl
    · exact .single ((recurrentRayBufferedNetwork_adj k hk u 0).mpr (Or.inr ⟨hu, Or.inl rfl⟩))
  intro u v
  exact (hto_0 u).trans (h0_to v)

private def recurrentRayEdgeEquiv : Unit ⊕ (ℕ × Bool) ≃ ↥recurrentRayDigraph.arcSet where
  toFun
    | Sum.inl () => ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
    | Sum.inr (m, false) => ⟨(m + 1, 0), Or.inr ⟨Nat.succ_ne_zero m, Or.inl rfl⟩⟩
    | Sum.inr (m, true) => ⟨(m + 1, m + 2), Or.inr ⟨Nat.succ_ne_zero m, Or.inr rfl⟩⟩
  invFun e := if e.1.1 = 0 then Sum.inl () else Sum.inr (e.1.1 - 1, decide (e.1.2 ≠ 0))
  left_inv
    | Sum.inl () => rfl
    | Sum.inr (_, false) => by simp
    | Sum.inr (_, true) => by simp
  right_inv := by
    rintro ⟨⟨u, w⟩, huw⟩
    rcases eq_or_ne u 0 with rfl | hu
    · rcases huw with ⟨_, hw⟩ | ⟨h0, _⟩
      · exact Subtype.ext (Prod.ext rfl hw.symm)
      · exact (h0 rfl).elim
    · have huw' := huw
      rcases huw' with ⟨hu0, _⟩ | ⟨_, hw0 | hwu⟩
      · exact (hu hu0).elim
      · have hw0' : w = 0 := hw0
        subst hw0'
        have hinv : (if u = 0 then Sum.inl () else Sum.inr (u - 1, decide ((0 : ℕ) ≠ 0))) =
            Sum.inr (u - 1, false) := by
          rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]; rfl
        change (match if u = 0 then Sum.inl () else Sum.inr (u - 1, decide ((0 : ℕ) ≠ 0)) with
            | Sum.inl () => (⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩ : ↥recurrentRayDigraph.arcSet)
            | Sum.inr (m, false) => ⟨(m + 1, 0), Or.inr ⟨Nat.succ_ne_zero m, Or.inl rfl⟩⟩
            | Sum.inr (m, true) => ⟨(m + 1, m + 2), Or.inr ⟨Nat.succ_ne_zero m, Or.inr rfl⟩⟩) =
          ⟨(u, 0), huw⟩
        rw [hinv]
        exact Subtype.ext (Prod.ext (by dsimp; omega) rfl)
      · have hwu' : w = u + 1 := hwu
        subst hwu'
        have hinv : (if u = 0 then Sum.inl () else Sum.inr (u - 1, decide (u + 1 ≠ 0))) =
            Sum.inr (u - 1, true) := by
          rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
          simp
        change (match if u = 0 then Sum.inl () else Sum.inr (u - 1, decide (u + 1 ≠ 0)) with
            | Sum.inl () => (⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩ : ↥recurrentRayDigraph.arcSet)
            | Sum.inr (m, false) => ⟨(m + 1, 0), Or.inr ⟨Nat.succ_ne_zero m, Or.inl rfl⟩⟩
            | Sum.inr (m, true) => ⟨(m + 1, m + 2), Or.inr ⟨Nat.succ_ne_zero m, Or.inr rfl⟩⟩) =
          ⟨(u, u + 1), huw⟩
        rw [hinv]
        exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

private noncomputable def recurrentRayFixedRaw (e : ↥recurrentRayDigraph.arcSet) : ℝ :=
  if e.1.1 = 0 then 1
  else if e.1.2 = 0 then 2 * (1 / 3 : ℝ) ^ e.1.1
  else (1 / 3 : ℝ) ^ e.1.1

private lemma recurrentRayFixedRaw_inr_true (m : ℕ) :
    recurrentRayFixedRaw (recurrentRayEdgeEquiv (Sum.inr (m, true))) = (1 / 3 : ℝ) ^ (m + 1) := by
  dsimp [recurrentRayFixedRaw, recurrentRayEdgeEquiv]

private lemma recurrentRayFixedRaw_inr_false (m : ℕ) :
    recurrentRayFixedRaw (recurrentRayEdgeEquiv (Sum.inr (m, false))) =
      2 * (1 / 3 : ℝ) ^ (m + 1) := by
  dsimp [recurrentRayFixedRaw, recurrentRayEdgeEquiv]

private lemma summable_recurrentRayFixedRaw :
    Summable (fun e : ↥recurrentRayDigraph.arcSet ↦ ‖recurrentRayFixedRaw e‖) := by
  rw [← recurrentRayEdgeEquiv.summable_iff]
  have hgeom : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hprod : Summable (fun p : ℕ × Bool ↦
      ‖recurrentRayFixedRaw (recurrentRayEdgeEquiv (Sum.inr p))‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ hasSum_fintype _ |>.summable, ?_⟩
    have hsum_bool : (fun m : ℕ ↦ ∑' b : Bool,
        ‖recurrentRayFixedRaw (recurrentRayEdgeEquiv (Sum.inr (m, b)))‖) =
        fun m : ℕ ↦ 3 * (1 / 3 : ℝ) ^ (m + 1) := by
      ext m
      rw [tsum_fintype, Fintype.univ_bool,
        Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
      have hp : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
      have hp2 : 0 ≤ 2 * (1 / 3 : ℝ) ^ (m + 1) := by positivity
      rw [recurrentRayFixedRaw_inr_true, recurrentRayFixedRaw_inr_false,
        Real.norm_of_nonneg hp, Real.norm_of_nonneg hp2]
      ring
    rw [hsum_bool]
    exact hgeom.mul_left 3
  exact Summable.sum _ (hasSum_fintype _ |>.summable) hprod

/-- Explicit nonzero `ℓ¹(E)` fixed point of `adjOp` on `recurrentRayBufferedNetwork k hk` with
coordinates `α_{(0, 1)} = 1`, `α_{(n, 0)} = 2 · 3^{-n}`, and `α_{(n, n + 1)} = 3^{-n}` (`n ≥ 1`),
confirming `1 ∈ σ_p(𝔹)` on an infinite strongly connected network. -/
theorem exists_fixedPoint_recurrentRayBufferedNetwork (k : ℕ → ℝ) (hk : ∀ n : ℕ, 0 < k n) :
    ∃ w : (recurrentRayBufferedNetwork k hk).EdgeL1,
      w ≠ 0 ∧ (recurrentRayBufferedNetwork k hk).adjOp w = w := by
  let net := recurrentRayBufferedNetwork k hk
  let raw : net.Edge → ℝ := fun e ↦ recurrentRayFixedRaw ⟨e.1, e.2⟩
  have hsum_raw : Summable (fun e : net.Edge ↦ ‖raw e‖) := summable_recurrentRayFixedRaw
  let w : net.EdgeL1 := ⟨raw, by
    change Memℓp raw 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa using hsum_raw⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    let e01 : net.Edge :=
      ⟨(0, 1), (recurrentRayBufferedNetwork_adj k hk 0 1).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    have hval : raw e01 = 0 := congrArg (fun f : net.EdgeL1 ↦ f e01) h0
    dsimp [raw, recurrentRayFixedRaw, e01] at hval
    norm_num at hval
  refine ⟨w, hw_ne, ?_⟩
  ext ⟨⟨u, v⟩, huv⟩
  rw [BufferedNetwork.adjOp_apply]
  have huv' := (recurrentRayBufferedNetwork_adj k hk u v).mp huv
  have hraw_eq : ∀ x : net.Edge, w x = raw x := fun _ ↦ rfl
  simp_rw [hraw_eq]
  rcases eq_or_ne u 0 with rfl | hu
  · rcases huv' with ⟨_, rfl⟩ | ⟨h0, _⟩
    · let eEquiv : Unit ⊕ (ℕ × Bool) ≃ net.Edge := recurrentRayEdgeEquiv
      rw [← eEquiv.tsum_eq]
      let f : Unit ⊕ (ℕ × Bool) → ℝ := fun o ↦
        net.adjMatrix ⟨(0, 1), huv⟩ (eEquiv o) * raw (eEquiv o)
      have hf_sum : Summable f :=
        (net.summable_adjMatrix_mul w ⟨(0, 1), huv⟩).comp_injective eEquiv.injective
      have hf_inl : f (Sum.inl ()) = 0 := by
        dsimp [f]
        rw [BufferedNetwork.adjMatrix_eq_weight_head, recurrentRayBufferedNetwork_weight]
        simp [eEquiv, recurrentRayEdgeEquiv]
      have hf_true : ∀ m : ℕ, f (Sum.inr (m, true)) = 0 := fun m ↦ by
        dsimp [f]
        rw [BufferedNetwork.adjMatrix_eq_weight_head, recurrentRayBufferedNetwork_weight]
        simp [eEquiv, recurrentRayEdgeEquiv]
      have hf_false : ∀ m : ℕ, f (Sum.inr (m, false)) = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := fun m ↦ by
        dsimp [f]
        have hw : net.weight (net.head (eEquiv (Sum.inr (m, false)))) ⟨(0, 1), huv⟩ = 1 := by
          rw [recurrentRayBufferedNetwork_weight]; rfl
        have hr : raw (eEquiv (Sum.inr (m, false))) = 2 * (1 / 3 : ℝ) ^ (m + 1) :=
          recurrentRayFixedRaw_inr_false m
        rw [BufferedNetwork.adjMatrix_eq_weight_head, hw, one_mul, hr, pow_succ]
        ring
      have hprod_hasSum : HasSum (fun p : ℕ × Bool ↦ f (Sum.inr p)) 1 := by
        have hgeom : HasSum (fun m : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ m) 1 := by
          convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
            (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (2 / 3 : ℝ) using 1
          norm_num
        have hsum_inr : Summable (fun p : ℕ × Bool ↦ f (Sum.inr p)) :=
          hf_sum.comp_injective Sum.inr_injective
        refine hsum_inr.hasSum_iff.mpr ?_
        rw [hsum_inr.tsum_prod]
        simp_rw [tsum_fintype, Fintype.univ_bool,
          Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
          Finset.sum_singleton, hf_false, hf_true, zero_add]
        exact hgeom.tsum_eq
      have hinl_hasSum : HasSum (fun x : Unit ↦ f (Sum.inl x)) 0 := by
        simp [hf_inl]
      have htot : HasSum f (0 + 1) := HasSum.sum hinl_hasSum hprod_hasSum
      rw [zero_add] at htot
      change (∑' x : Unit ⊕ (ℕ × Bool), f x) = raw ⟨(0, 1), huv⟩
      rw [htot.tsum_eq]
      dsimp [raw, recurrentRayFixedRaw]
    · exact (h0 rfl).elim
  · rcases eq_or_ne u 1 with rfl | hu1
    · let e01 : net.Edge :=
        ⟨(0, 1), (recurrentRayBufferedNetwork_adj k hk 0 1).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [tsum_eq_single e01]
      · rcases huv' with ⟨h10, _⟩ | ⟨_, rfl | rfl⟩
        · exact (Nat.one_ne_zero h10).elim
        · rw [BufferedNetwork.adjMatrix_eq_weight_head, recurrentRayBufferedNetwork_weight]
          dsimp [e01, raw, recurrentRayFixedRaw]
          norm_num
        · rw [BufferedNetwork.adjMatrix_eq_weight_head, recurrentRayBufferedNetwork_weight]
          dsimp [e01, raw, recurrentRayFixedRaw]
          norm_num
      · rintro ⟨⟨a, b⟩, hab⟩ hne
        rw [BufferedNetwork.adjMatrix_eq_weight_head]
        refine mul_eq_zero_of_left
          (net.weight_eq_zero_of_ne_tail b ⟨(1, v), huv⟩ fun (hb : b = 1) ↦ ?_) _
        have hab' := (recurrentRayBufferedNetwork_adj k hk a b).mp hab
        rcases hab' with ⟨rfl, _⟩ | ⟨ha0, h01 | _⟩
        · exact hne (Subtype.ext (Prod.ext rfl hb))
        · exact Nat.one_ne_zero (hb ▸ h01)
        · exact ha0 (by omega)
    · let ep : net.Edge :=
        ⟨(u - 1, u), (recurrentRayBufferedNetwork_adj k hk (u - 1) u).mpr
          (Or.inr ⟨by omega, Or.inr (by omega)⟩)⟩
      rw [tsum_eq_single ep]
      · have hsub : u - 1 ≠ 0 := by omega
        have heq_u : (u - 1) + 1 = u := by omega
        have hraw_ep : raw ep = (1 / 3 : ℝ) ^ (u - 1) := by
          dsimp [raw, recurrentRayFixedRaw, ep]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hsub h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
        have hhead : net.head ep = u := rfl
        rcases huv' with ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩
        · exact (hu rfl).elim
        · have hw : net.weight u ⟨(u, 0), huv⟩ = 2 / 3 := by
            rw [recurrentRayBufferedNetwork_weight]
            dsimp
            rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
            exact ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
          have hrhs : raw ⟨(u, 0), huv⟩ = 2 * (1 / 3 : ℝ) ^ u := by
            dsimp [raw, recurrentRayFixedRaw]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
          rw [BufferedNetwork.adjMatrix_eq_weight_head, hhead, hw, hraw_ep, hrhs]
          conv_rhs => rw [← heq_u, pow_succ]
          ring
        · have hw : net.weight u ⟨(u, u + 1), huv⟩ = 1 / 3 := by
            rw [recurrentRayBufferedNetwork_weight]
            dsimp
            rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
            exact ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
          have hrhs : raw ⟨(u, u + 1), huv⟩ = (1 / 3 : ℝ) ^ u := by
            dsimp [raw, recurrentRayFixedRaw]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
          rw [BufferedNetwork.adjMatrix_eq_weight_head, hhead, hw, hraw_ep, hrhs]
          conv_rhs => rw [← heq_u, pow_succ]
          ring
      · rintro ⟨⟨a, b⟩, hab⟩ hne
        rw [BufferedNetwork.adjMatrix_eq_weight_head]
        refine mul_eq_zero_of_left
          (net.weight_eq_zero_of_ne_tail b ⟨(u, v), huv⟩ fun (hb : b = u) ↦ ?_) _
        have hab' := (recurrentRayBufferedNetwork_adj k hk a b).mp hab
        rcases hab' with ⟨rfl, hb1⟩ | ⟨_, h0 | hab_eq⟩
        · exact hu1 (hb.symm.trans hb1)
        · exact hu (hb.symm.trans h0)
        · have ha : a = u - 1 := by omega
          exact hne (Subtype.ext (Prod.ext ha hb))

/-- Strictly positive normalized fixed-space generator on `recurrentRayBufferedNetwork k hk`,
instantiating `fixedSpace_adjOp_dim_one_and_pos` on an infinite strongly connected network. -/
theorem exists_unique_pos_fixedPoint_recurrentRayBufferedNetwork (k : ℕ → ℝ)
    (hk : ∀ n : ℕ, 0 < k n) :
    ∃ w₀ : (recurrentRayBufferedNetwork k hk).EdgeL1,
      (∀ e, 0 < w₀ e) ∧ ‖w₀‖ = 1 ∧ (recurrentRayBufferedNetwork k hk).adjOp w₀ = w₀ ∧
      ∀ x, (recurrentRayBufferedNetwork k hk).adjOp x = x ↔ ∃ c : ℝ, x = c • w₀ :=
  (recurrentRayBufferedNetwork k hk).fixedSpace_adjOp_dim_one_and_pos
    (isStronglyConnected_recurrentRayBufferedNetwork k hk)
    (exists_fixedPoint_recurrentRayBufferedNetwork k hk)

end Papers.arxiv_2404_14090

end
