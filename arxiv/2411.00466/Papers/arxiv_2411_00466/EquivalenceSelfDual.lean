module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v2, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.IsoBounds
public import Papers.arxiv_2411_00466.SelfDualStructure
public import PaperLib.Combinatorics.Enumerative.PartialPartition
public import Mathlib.Data.Rat.Floor

import all Papers.arxiv_2411_00466.ActionsSemirigidity
import PaperLib.GroupTheory.GroupAction.CosetOrbitBound
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Self-Dual Enumeration, Equivalence Bounds, and Tables 4–5

Formalization of the second half of Section 8 (`Semirigid_rev1.tex`, lines 904–1039) from
Igor Dolinka, D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of
nilpotent semigroups of index three* (`arXiv:2411.00466v2`), under standard Lean axioms.

## Main declarations

- **Definition `\label{combin}` & Lemma `\label{seq}`**: `selfDualOrthogonal_even_card_parts`,
  `card_selfDualOrthogonal_eq`, `selfDualOrthogonalCount_eq_diagonally_scaled`,
  `selfDualOrthogonalCount_base_and_vanishing`, `selfDualOrthogonalCount_recurrence`.
- **Proposition `\label{pitau}` & Erratum Witness**: `fPiTau`, `fPiTau_def`,
  `fPiTau_eq_sum_range_j`, `card_blockFixed_sq_piTauAct_eq`, `card_semirigid_piTauAct_le`,
  `fPiTau_le_card_piTauAct`, `pitau_erratum_counterexample`.
- **Theorem `\label{thm:sd}`**: `IsSelfDualOrbit`, `isSelfDualOrbit_mk`,
  `isSelfDualClass_iff_isSelfDualOrbit`, `ThreeNilpSemigroup.tBarSD_eq_sum`,
  `ThreeNilpSemigroup.sBarSD_eq_sum`, `card_selfDual_pOrbits_mul_factorial`,
  `card_semirigid_selfDual_pOrbits_mul_factorial`, `sdUpperBound`, `sdUpperBound_def`,
  `sBarSD_le_sdUpperBound`, `sdUpperBound_le_tBarSD`, `sBarSD_le_floor_sdUpperBound`,
  `ceil_sdUpperBound_le_tBarSD`.
- **Theorem `\label{equiv}`**: `equivUpperBound`, `equivUpperBound_def`,
  `equivUpperBound_eq_sum`, `sBarBar_le_equivUpperBound`, `equivUpperBound_le_tBarBar`,
  `sBarBar_le_floor_equivUpperBound`, `ceil_equivUpperBound_le_tBarBar`.
- **Fast evaluation, Tables 4–5 (`n = 3..10`), and Examples `\label{ex1-final}`–`\label{ex8}`**:
  `listEta`, `listZeta`, `stirlingFastGuard`, `listFPiTau`, `sdUpperBoundNum`,
  `table4_concrete_values`, `table5_concrete_values`, `table5_erratum_witness`,
  `ex1_final_orderFour`, `ex7_orderFive`, `ex7_sBarSD_lt_fifty`, `ex8_orderSix`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

/-! ### 1. Self-Dual Matching-Orthogonal Partitions (`\label{combin}`, `\label{seq}`) -/

section CombinAndSeq

/-- Every self-dual matching-orthogonal partition of `α × Bool` has an even number of blocks. -/
theorem selfDualOrthogonal_even_card_parts {α : Type*} [Fintype α] [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal) :
    Even #P.parts :=
  hP.even_card_parts

/-- Odd block counts of self-dual matching-orthogonal partitions vanish. -/
theorem card_selfDualOrthogonal_odd_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : Odd m) :
    #{P : Finpartition (Finset.univ : Finset (α × Bool)) |
        P.IsSelfDualOrthogonal ∧ #P.parts = m} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hP
  exact (Nat.not_even_iff_odd.2 hm) (hP.2 ▸ hP.1.even_card_parts)

/-- **Definition `\label{combin}` & Lemma `\label{seq}` (partition count)**: The number of
self-dual matching-orthogonal partitions of `α × Bool` with `2 * q` blocks equals
`Nat.selfDualOrthogonalCount (Fintype.card α) q = 2 ^ (|α| - q) * S(|α|, q)`. -/
theorem card_selfDualOrthogonal_eq {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) :
    #{P : Finpartition (Finset.univ : Finset (α × Bool)) |
        P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q} =
      Nat.selfDualOrthogonalCount (Fintype.card α) q ∧
      #{P : Finpartition (Finset.univ : Finset (α × Bool)) |
          P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q} =
        2 ^ (Fintype.card α - q) * (Fintype.card α).stirlingSecond q := by
  have hcard := Finpartition.card_filter_isSelfDualOrthogonal_card_parts_eq (α := α) q
  rw [hcard, Nat.selfDualOrthogonalCount_eq]
  exact ⟨rfl, rfl⟩

/-- **Lemma (`\label{seq}`)**: Closed form `a_{p, q} = 2 ^ (p - q) * S(p, q)` for OEIS A075497. -/
theorem selfDualOrthogonalCount_eq_diagonally_scaled (p q : ℕ) :
    Nat.selfDualOrthogonalCount p q = 2 ^ (p - q) * p.stirlingSecond q :=
  Nat.selfDualOrthogonalCount_eq p q

/-- Initial values and upper-triangular vanishing for `Nat.selfDualOrthogonalCount`. -/
theorem selfDualOrthogonalCount_base_and_vanishing :
    Nat.selfDualOrthogonalCount 0 0 = 1 ∧
      (∀ q : ℕ, Nat.selfDualOrthogonalCount 0 (q + 1) = 0) ∧
      (∀ p : ℕ, Nat.selfDualOrthogonalCount (p + 1) 0 = 0) ∧
      (∀ p q : ℕ, p < q → Nat.selfDualOrthogonalCount p q = 0) :=
  ⟨Nat.selfDualOrthogonalCount_zero_zero, Nat.selfDualOrthogonalCount_zero_succ,
    Nat.selfDualOrthogonalCount_succ_zero, fun p q hpq ↦ by
      rw [Nat.selfDualOrthogonalCount_eq, Nat.stirlingSecond_eq_zero_of_lt hpq, mul_zero]⟩

/-- **Lemma (`\label{seq}`, recurrence)**: `a_{p+1, q+1} = 2 * (q + 1) * a_{p, q+1} + a_{p, q}`. -/
theorem selfDualOrthogonalCount_recurrence (p q : ℕ) :
    Nat.selfDualOrthogonalCount (p + 1) (q + 1) =
      2 * (q + 1) * Nat.selfDualOrthogonalCount p (q + 1) +
        Nat.selfDualOrthogonalCount p q :=
  Nat.selfDualOrthogonalCount_succ_succ p q

end CombinAndSeq

/-! ### 2. Fixed-Point Bounds for `piTauAct` (`\label{pitau}`) and Erratum Witness -/

section PropositionPiTau

/-- Exact combinatorial formula `F(πτ)` counting `π ^ 2`-block-fixed, `piTauAct π`-fixed partial
partitions of `X × X` of rank `k` (`Semirigid_rev1.tex`, Proposition `\label{pitau}`). -/
@[expose] def fPiTau {r : ℕ} (p : Nat.Partition r) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (p.zeta + 1), p.zeta.choose j *
    ∑ t ∈ Finset.range (min j (k / 2) + 1),
      Nat.selfDualOrthogonalCount j t *
        (p.zeta + p.eta - j + 1).stirlingSecond (k + 1 - 2 * t)

/-- Definitional unfolding of `fPiTau`. -/
theorem fPiTau_def {r : ℕ} (p : Nat.Partition r) (k : ℕ) :
    fPiTau p k =
      ∑ j ∈ Finset.range (p.zeta + 1), p.zeta.choose j *
        ∑ t ∈ Finset.range (min j (k / 2) + 1),
          Nat.selfDualOrthogonalCount j t *
            (p.zeta + p.eta - j + 1).stirlingSecond (k + 1 - 2 * t) := rfl

/-- Extending the inner summation range in `fPiTau` from `min j (k / 2) + 1` to `j + 1` leaves
the value unchanged, since terms with `2 * t > k` satisfy `k + 1 - 2 * t = 0` and
`(p.zeta + p.eta - j + 1).stirlingSecond 0 = 0`. -/
theorem fPiTau_eq_sum_range_j {r : ℕ} (p : Nat.Partition r) (k : ℕ) :
    fPiTau p k =
      ∑ j ∈ Finset.range (p.zeta + 1), p.zeta.choose j *
        ∑ t ∈ Finset.range (j + 1),
          Nat.selfDualOrthogonalCount j t *
            (p.zeta + p.eta - j + 1).stirlingSecond (k + 1 - 2 * t) := by
  rw [fPiTau_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (p.zeta.choose j * ·) ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left j (k / 2))))
    fun t ht htnot ↦ ?_
  rw [Finset.mem_range, not_lt] at htnot
  have htj : t ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hk := Nat.div_add_mod k 2
  have hm := Nat.mod_lt k two_pos
  have hzero : k + 1 - 2 * t = 0 := by omega
  rw [hzero, Nat.stirlingSecond_succ_zero, mul_zero]

/-- **Proposition (`\label{pitau}`, exact block-fixed count)**: The number of `π ^ 2`-block-fixed
and `piTauAct π`-fixed partial partitions of `X × X` of rank `k` equals `fPiTau π.partition k`. -/
theorem card_blockFixed_sq_piTauAct_eq {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P ∧ #P.parts = k} =
      fPiTau π.partition k := by
  let AP := Quotient (associatePairSetoid π)
  let T := {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
    P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P}
  let C := Σ S_Q : Finset AP,
    {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) // Q.IsSelfDualOrthogonal} ×
      PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q))
  let D := Σ (S_Q : Finset AP) (t : Finset.range (min #S_Q (k / 2) + 1)),
    {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) //
        Q.IsSelfDualOrthogonal ∧ #Q.parts = 2 * t.1} ×
      {R : PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)) //
        #R.parts = k - 2 * t.1}
  have e₁ : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
      P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P ∧ #P.parts = k} ≃
      {P : T // #P.1.parts = k} :=
    ⟨fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.1⟩, P.2.2.2⟩,
     fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2, P.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e₂ : {P : T // #P.1.parts = k} ≃ {x : C // #x.2.1.1.parts + #x.2.2.parts = k} :=
    Equiv.subtypeEquiv (thmC_equiv π) fun P ↦ by
      rw [card_parts_thmC_equiv π P]
  let fromD : D → {x : C // #x.2.1.1.parts + #x.2.2.parts = k} := fun d ↦
    ⟨⟨d.1, ⟨d.2.2.1.1, d.2.2.1.2.1⟩, d.2.2.2.1⟩, by
      have ht : d.2.1.1 ≤ k / 2 := by
        have := Finset.mem_range.1 d.2.1.2; omega
      have hQ : #d.2.2.1.1.parts = 2 * d.2.1.1 := d.2.2.1.2.2
      have hR : #d.2.2.2.1.parts = k - 2 * d.2.1.1 := d.2.2.2.2
      change #d.2.2.1.1.parts + #d.2.2.2.1.parts = k
      omega⟩
  have hfromD_bij : Function.Bijective fromD := by
    refine ⟨?_, ?_⟩
    · rintro ⟨S₁, t₁, Q₁, R₁⟩ ⟨S₂, t₂, Q₂, R₂⟩ heq
      have hS : S₁ = S₂ := congrArg (fun z ↦ z.1.1) heq
      subst hS
      have hp : ((⟨Q₁.1, Q₁.2.1⟩, R₁.1) :
          {Q : Finpartition (Finset.univ : Finset (S₁ × Bool)) // Q.IsSelfDualOrthogonal} ×
            PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S₁))) =
          (⟨Q₂.1, Q₂.2.1⟩, R₂.1) :=
        eq_of_heq (Sigma.ext_iff.1 (congrArg Subtype.val heq)).2
      have hQ1 : Q₁.1 = Q₂.1 := congrArg (fun p ↦ p.1.1) hp
      have hR1 : R₁.1 = R₂.1 := congrArg (fun p ↦ p.2) hp
      have ht : t₁ = t₂ := Subtype.ext (by
        have h := congrArg
          (fun Q : Finpartition (Finset.univ : Finset (S₁ × Bool)) ↦ #Q.parts) hQ1
        rw [Q₁.2.2, Q₂.2.2] at h; omega)
      subst ht
      obtain rfl : Q₁ = Q₂ := Subtype.ext hQ1
      obtain rfl : R₁ = R₂ := Subtype.ext hR1
      rfl
    · rintro ⟨⟨S_Q, ⟨Q, hQ⟩, R⟩, hsum⟩
      dsimp only at hsum
      have hQle : #Q.parts ≤ 2 * #S_Q := by
        simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
          mul_comm] using Q.card_parts_le_card
      obtain ⟨m, hm⟩ := hQ.even_card_parts
      have hdiv : #Q.parts / 2 ≤ min #S_Q (k / 2) := by omega
      have ht1 : #Q.parts = 2 * (#Q.parts / 2) := by omega
      have ht2 : #R.parts = k - 2 * (#Q.parts / 2) := by omega
      exact ⟨⟨S_Q, ⟨#Q.parts / 2, Finset.mem_range.2 (by omega)⟩,
        ⟨Q, hQ, ht1⟩, ⟨R, ht2⟩⟩, rfl⟩
  let e₃ := Equiv.ofBijective fromD hfromD_bij
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr e₁, Nat.card_congr e₂,
    ← Nat.card_congr e₃, Nat.card_sigma]
  simp_rw [Nat.card_sigma, Nat.card_prod]
  have hterm : ∀ (S_Q : Finset AP) (t : Finset.range (min #S_Q (k / 2) + 1)),
      Nat.card {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) //
          Q.IsSelfDualOrthogonal ∧ #Q.parts = 2 * t.1} *
        Nat.card {R : PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)) //
          #R.parts = k - 2 * t.1} =
      Nat.selfDualOrthogonalCount #S_Q t.1 *
        (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t.1) := by
    intro S_Q t
    have hS : #S_Q ≤ π.partition.zeta := by
      simpa [← card_associatePairs_eq_zeta π] using S_Q.card_le_univ
    have ht : t.1 ≤ k / 2 := by
      have := Finset.mem_range.1 t.2; omega
    have hQcard : Nat.card {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) //
        Q.IsSelfDualOrthogonal ∧ #Q.parts = 2 * t.1} = Nat.selfDualOrthogonalCount #S_Q t.1 := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
        (card_selfDualOrthogonal_eq (α := S_Q) t.1).1, Fintype.card_coe]
    have hRcard : Nat.card
        {R : PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)) //
          #R.parts = k - 2 * t.1} =
        (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t.1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
        PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, card_collapsedCycles_eq,
        show π.partition.eta + (π.partition.zeta - #S_Q) + 1 =
          π.partition.zeta + π.partition.eta - #S_Q + 1 by omega,
        show k - 2 * t.1 + 1 = k + 1 - 2 * t.1 by omega]
    rw [hQcard, hRcard]
  simp_rw [hterm]
  have hinner : ∀ S_Q : Finset AP,
      (∑ t : Finset.range (min #S_Q (k / 2) + 1),
        Nat.selfDualOrthogonalCount #S_Q t.1 *
          (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t.1)) =
      ∑ t ∈ Finset.range (min #S_Q (k / 2) + 1),
        Nat.selfDualOrthogonalCount #S_Q t *
          (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t) :=
    fun S_Q ↦ Finset.sum_coe_sort (Finset.range (min #S_Q (k / 2) + 1))
      fun t ↦ Nat.selfDualOrthogonalCount #S_Q t *
        (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t)
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset AP)))
    (t := Finset.range (π.partition.zeta + 1)) (g := Finset.card)
    (fun S_Q _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by
      simpa [← card_associatePairs_eq_zeta π] using S_Q.card_le_univ)))]
  rw [fPiTau_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (∑ S_Q ∈ (Finset.univ : Finset (Finset AP)).filter (fun S_Q ↦ #S_Q = j),
      ∑ t ∈ Finset.range (min #S_Q (k / 2) + 1),
        Nat.selfDualOrthogonalCount #S_Q t *
          (π.partition.zeta + π.partition.eta - #S_Q + 1).stirlingSecond (k + 1 - 2 * t)) =
      #{S_Q : Finset AP | #S_Q = j} *
        ∑ t ∈ Finset.range (min j (k / 2) + 1),
          Nat.selfDualOrthogonalCount j t *
            (π.partition.zeta + π.partition.eta - j + 1).stirlingSecond (k + 1 - 2 * t) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun S_Q hSQ ↦ by rw [(Finset.mem_filter.1 hSQ).2]
  rw [hconst]
  congr 1
  have hpow : (Finset.univ : Finset (Finset AP)).filter (fun S_Q ↦ #S_Q = j) =
      (Finset.univ : Finset AP).powersetCard j := by
    ext S_Q; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, card_associatePairs_eq_zeta]

/-- **Proposition (`\label{pitau}`, semirigid upper bound)**: `fPiTau π.partition k` is an upper
bound for the number of semirigid rank-`k` partial partitions fixed by `piTauAct π`. -/
theorem card_semirigid_piTauAct_le {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = k} ≤ fPiTau π.partition k := by
  rw [← card_blockFixed_sq_piTauAct_eq π k]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact ⟨hP.1.isBlockFixed_sq_of_piTauAct hP.2.1, hP.2.1, hP.2.2⟩

/-- **Proposition (`\label{pitau}`, lower bound on all fixed points)**: `fPiTau π.partition k` is
at most the total number of rank-`k` partial partitions fixed by `piTauAct π`. -/
theorem fPiTau_le_card_piTauAct {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    fPiTau π.partition k ≤
      #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        piTauAct π P = P ∧ #P.parts = k} := by
  rw [← card_blockFixed_sq_piTauAct_eq π k]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact ⟨hP.2.1, hP.2.2⟩

/-- Diagonal rank-`2` partial partition `{{(0, 0)}, {(1, 1)}}` of `Fin 2 × Fin 2`. -/
@[expose] def diagPartition : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) where
  parts := {{((0 : Fin 2), (0 : Fin 2))}, {((1 : Fin 2), (1 : Fin 2))}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun A hA B hB hne ↦ by
    change A ∈ ({({(0, 0)} : Finset (Fin 2 × Fin 2)), {(1, 1)}} : Finset _) at hA
    change B ∈ ({({(0, 0)} : Finset (Fin 2 × Fin 2)), {(1, 1)}} : Finset _) at hB
    rcases Finset.mem_insert.1 hA with rfl | hA2 <;>
      rcases Finset.mem_insert.1 hB with rfl | hB2
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hB2]; decide
    · rw [Finset.mem_singleton.1 hA2]; decide
    · exact absurd ((Finset.mem_singleton.1 hA2).trans (Finset.mem_singleton.1 hB2).symm) hne
  sup_le := Finset.subset_univ _
  bot_notMem := by decide

private lemma perm_finTwo_cases_local (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; ext x; fin_cases x <;> simp [h0, h1]
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma cAction_finTwo_sq_eq_one (π : Equiv.Perm (Fin 2)) :
    cAction (Fin 2) (π ^ 2) = 1 := by
  rcases perm_finTwo_cases_local π with rfl | rfl
  · simp
  · rw [sq, Equiv.swap_mul_self, map_one]

private lemma finTwo_one_partition_parts :
    (1 : Equiv.Perm (Fin 2)).partition.parts = ([1, 1] : List ℕ) := by
  rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
    Finset.card_empty, Fintype.card_fin, Nat.sub_zero, zero_add]
  rfl

private lemma finTwo_swap_partition_parts :
    (Equiv.swap (0 : Fin 2) 1).partition.parts = ([2] : List ℕ) := by
  have hcyc : Equiv.Perm.IsCycle (Equiv.swap (0 : Fin 2) 1) := Equiv.Perm.isCycle_swap (by decide)
  rw [Equiv.Perm.parts_partition, hcyc.cycleType,
    Equiv.Perm.support_swap (by decide : (0 : Fin 2) ≠ 1),
    Finset.card_pair (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin, Nat.sub_self,
    Multiset.replicate_zero, add_zero]
  rfl

private lemma ex2Partition_piTau_props :
    #ex2Partition.parts = 2 ∧ ¬ IsSemirigidPart ex2Partition ∧
      piTauAct (1 : Equiv.Perm (Fin 2)) ex2Partition = ex2Partition ∧
      piTauAct (Equiv.swap (0 : Fin 2) 1) ex2Partition = ex2Partition := by
  have hcard : #ex2Partition.parts = 2 := by decide
  have h01 : ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ ex2Partition.parts :=
    Finset.mem_insert_self _ _
  have h10 : ({((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ ex2Partition.parts :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hstab : cAction (Fin 2) (Equiv.swap 0 1) • ex2Partition = ex2Partition := by
    rw [cAction_smul_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h10
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h01
  have hnbf : ¬ ex2Partition.IsBlockFixed (cAction (Fin 2) (Equiv.swap 0 1)) := fun h ↦
    absurd (h _ h01) (by decide)
  have hnot : ¬ IsSemirigidPart ex2Partition := fun h ↦ hnbf (h _ hstab)
  have h1 : piTauAct (1 : Equiv.Perm (Fin 2)) ex2Partition = ex2Partition := by
    rw [piTauAct_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h10
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h01
  have hsw : piTauAct (Equiv.swap (0 : Fin 2) 1) ex2Partition = ex2Partition := by
    rw [piTauAct_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h01
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h10
  exact ⟨hcard, hnot, h1, hsw⟩

private lemma diagPartition_piTau_props :
    #diagPartition.parts = 2 ∧ ¬ IsSemirigidPart diagPartition ∧
      piTauAct (1 : Equiv.Perm (Fin 2)) diagPartition = diagPartition ∧
      piTauAct (Equiv.swap (0 : Fin 2) 1) diagPartition = diagPartition := by
  have hcard : #diagPartition.parts = 2 := by decide
  have h00 : ({((0 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ diagPartition.parts :=
    Finset.mem_insert_self _ _
  have h11 : ({((1 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ diagPartition.parts :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hstab : cAction (Fin 2) (Equiv.swap 0 1) • diagPartition = diagPartition := by
    rw [cAction_smul_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h11
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h00
  have hnbf : ¬ diagPartition.IsBlockFixed (cAction (Fin 2) (Equiv.swap 0 1)) := fun h ↦
    absurd (h _ h00) (by decide)
  have hnot : ¬ IsSemirigidPart diagPartition := fun h ↦ hnbf (h _ hstab)
  have h1 : piTauAct (1 : Equiv.Perm (Fin 2)) diagPartition = diagPartition := by
    rw [piTauAct_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h00
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h11
  have hsw : piTauAct (Equiv.swap (0 : Fin 2) 1) diagPartition = diagPartition := by
    rw [piTauAct_eq_self_iff]; intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB2
    · rw [Finset.image_singleton]; exact h11
    · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h00
  exact ⟨hcard, hnot, h1, hsw⟩

private lemma ex2Partition_ne_diagPartition : ex2Partition ≠ diagPartition := fun h ↦ by
  have hmem : ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ diagPartition.parts := by
    rw [← h]; exact Finset.mem_insert_self _ _
  exact absurd hmem (by decide)

private lemma filter_piTauOne_rankTwo_not_semirigid :
    (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
        piTauAct 1 P = P ∧ #P.parts = 2 ∧ ¬ IsSemirigidPart P) =
      {ex2Partition, diagPartition} := by
  let cSwap := cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)
  have hB_cases : ∀ B : Finset (Fin 2 × Fin 2),
      B ≠ ∅ → Disjoint B (B.image cSwap) →
      (B.image Prod.swap = B ∨ B.image Prod.swap = B.image cSwap) →
      B = {((0 : Fin 2), (1 : Fin 2))} ∨ B = {((1 : Fin 2), (0 : Fin 2))} ∨
        B = {((0 : Fin 2), (0 : Fin 2))} ∨ B = {((1 : Fin 2), (1 : Fin 2))} := by
    intro B hne hd htw
    have hc00 : cSwap (0, 0) = (1, 1) := by rw [cAction_apply]; decide
    have hc11 : cSwap (1, 1) = (0, 0) := by rw [cAction_apply]; decide
    have hc01 : cSwap (0, 1) = (1, 0) := by rw [cAction_apply]; decide
    have hc10 : cSwap (1, 0) = (0, 1) := by rw [cAction_apply]; decide
    have hnd : ∀ p ∈ B, cSwap p ∉ B := fun p hp hcB ↦
      Finset.disjoint_left.1 hd hcB (Finset.mem_image_of_mem cSwap hp)
    have hno_mix : ∀ p ∈ B, Prod.swap p = p → ∀ q ∈ B, Prod.swap q ≠ cSwap q := by
      intro p hp hpsw q hq hqeq
      have hsw : B.image Prod.swap = B := htw.resolve_right fun heq ↦
        Finset.disjoint_left.1 hd hp (heq ▸ Finset.mem_image.2 ⟨p, hp, hpsw⟩)
      exact Finset.disjoint_left.1 hd (hsw ▸ Finset.mem_image_of_mem Prod.swap hq)
        (hqeq ▸ Finset.mem_image_of_mem cSwap hq)
    have h00_01 : ((0 : Fin 2), (0 : Fin 2)) ∈ B → ((0 : Fin 2), (1 : Fin 2)) ∉ B :=
      fun h00 h01 ↦ hno_mix (0, 0) h00 rfl (0, 1) h01 (by rw [hc01]; rfl)
    have h00_10 : ((0 : Fin 2), (0 : Fin 2)) ∈ B → ((1 : Fin 2), (0 : Fin 2)) ∉ B :=
      fun h00 h10 ↦ hno_mix (0, 0) h00 rfl (1, 0) h10 (by rw [hc10]; rfl)
    have h11_01 : ((1 : Fin 2), (1 : Fin 2)) ∈ B → ((0 : Fin 2), (1 : Fin 2)) ∉ B :=
      fun h11 h01 ↦ hno_mix (1, 1) h11 rfl (0, 1) h01 (by rw [hc01]; rfl)
    have h11_10 : ((1 : Fin 2), (1 : Fin 2)) ∈ B → ((1 : Fin 2), (0 : Fin 2)) ∉ B :=
      fun h11 h10 ↦ hno_mix (1, 1) h11 rfl (1, 0) h10 (by rw [hc10]; rfl)
    have fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    have singleton_of_three : ∀ a b c d : Fin 2 × Fin 2, a ∈ B → b ∉ B → c ∉ B → d ∉ B →
        ({a, b, c, d} : Finset (Fin 2 × Fin 2)) = Finset.univ → B = {a} := by
      intro a b c d ha hb hc hd hu
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun p hp ↦ ?_⟩
      have hmem : p = a ∨ p = b ∨ p = c ∨ p = d := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using
          (hu ▸ Finset.mem_univ p : p ∈ ({a, b, c, d} : Finset (Fin 2 × Fin 2)))
      rcases hmem with rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
    · exact Or.inr <| Or.inr <| Or.inl <| singleton_of_three (0, 0) (0, 1) (1, 0) (1, 1)
        hxy (h00_01 hxy) (h00_10 hxy) (hc00 ▸ hnd (0, 0) hxy) (by decide)
    · exact Or.inl <| singleton_of_three (0, 1) (0, 0) (1, 1) (1, 0)
        hxy (fun h ↦ h00_01 h hxy) (fun h ↦ h11_01 h hxy) (hc01 ▸ hnd (0, 1) hxy) (by decide)
    · exact Or.inr <| Or.inl <| singleton_of_three (1, 0) (0, 0) (1, 1) (0, 1)
        hxy (fun h ↦ h00_10 h hxy) (fun h ↦ h11_10 h hxy) (hc10 ▸ hnd (1, 0) hxy) (by decide)
    · exact Or.inr <| Or.inr <| Or.inr <| singleton_of_three (1, 1) (0, 1) (1, 0) (0, 0)
        hxy (h11_01 hxy) (h11_10 hxy) (hc11 ▸ hnd (1, 1) hxy) (by decide)
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hFix, hcard, hnot⟩
    have hstab : cSwap • P = P := by
      by_contra hne
      apply hnot
      intro π hπ
      rcases perm_finTwo_cases_local π with rfl | rfl
      · rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P
      · exact absurd hπ hne
    have hnbf : ¬ P.IsBlockFixed cSwap := fun h ↦ by
      apply hnot; intro π _
      rcases perm_finTwo_cases_local π with rfl | rfl
      · rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P
      · exact h
    rw [PartialFinpartition.isBlockFixed_iff] at hnbf
    push Not at hnbf
    obtain ⟨B, hBP, hBne⟩ := hnbf
    have hBcP : B.image cSwap ∈ P.parts := by
      rw [← hstab, PartialFinpartition.smul_parts]; exact Finset.mem_image_of_mem _ hBP
    have hPeq : P.parts = {B, B.image cSwap} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨hBP,
        Finset.singleton_subset_iff.2 hBcP⟩) ?_).symm
      rw [Finset.card_pair hBne.symm, hcard]
    have htw : B.image Prod.swap ∈ P.parts := by
      have h1 := (piTauAct_eq_self_iff 1 P).1 hFix B hBP
      have himg : B.image (piTauPerm (1 : Equiv.Perm (Fin 2))) = B.image Prod.swap :=
        Finset.image_congr fun p _ ↦ by rw [piTauPerm_apply]; rfl
      rwa [himg] at h1
    rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at htw
    rcases hB_cases B (P.ne_empty hBP) (P.disjoint hBP hBcP hBne.symm) htw with
        rfl | rfl | rfl | rfl
    · exact Or.inl (PartialFinpartition.parts_injective (by rw [hPeq]; decide))
    · exact Or.inl (PartialFinpartition.parts_injective (by rw [hPeq]; decide))
    · exact Or.inr (PartialFinpartition.parts_injective (by rw [hPeq]; decide))
    · exact Or.inr (PartialFinpartition.parts_injective (by rw [hPeq]; decide))
  · rintro (rfl | rfl)
    · exact ⟨ex2Partition_piTau_props.2.2.1, ex2Partition_piTau_props.1,
        ex2Partition_piTau_props.2.1⟩
    · exact ⟨diagPartition_piTau_props.2.2.1, diagPartition_piTau_props.1,
        diagPartition_piTau_props.2.1⟩

/-- **Erratum witness for Proposition `\label{pitau}` (`Semirigid_rev1.tex`, lines 920–928)**:
For `n = 5, r = 2, k = 2` and `π = 1 : Equiv.Perm (Fin 2)`, `fPiTau (1).partition 2 = 7`, whereas
the actual number of semirigid rank-`2` partial partitions fixed by `piTauAct 1` is `5 < 7`:
precisely `ex2Partition` (`{{(0, 1)}, {(1, 0)}}`) and `diagPartition` (`{{(0, 0)}, {(1, 1)}}`)
are fixed by `piTauAct 1` yet fail `IsSemirigidPart` (stabilized by `Equiv.swap 0 1`). -/
theorem pitau_erratum_counterexample :
    fPiTau (1 : Equiv.Perm (Fin 2)).partition 2 = 7 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ piTauAct 1 P = P ∧ #P.parts = 2} = 5 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ piTauAct 1 P = P ∧ #P.parts = 2} <
        fPiTau (1 : Equiv.Perm (Fin 2)).partition 2 ∧
      (piTauAct 1 ex2Partition = ex2Partition ∧ #ex2Partition.parts = 2 ∧
        ¬ IsSemirigidPart ex2Partition) ∧
      (piTauAct 1 diagPartition = diagPartition ∧ #diagPartition.parts = 2 ∧
        ¬ IsSemirigidPart diagPartition) := by
  have heta : (1 : Equiv.Perm (Fin 2)).partition.eta = 2 := by
    rw [Nat.Partition.eta_def, finTwo_one_partition_parts]; decide
  have hzeta : (1 : Equiv.Perm (Fin 2)).partition.zeta = 1 := by
    rw [Nat.Partition.zeta_def, finTwo_one_partition_parts]; decide
  have hf : fPiTau (1 : Equiv.Perm (Fin 2)).partition 2 = 7 := by
    simp only [fPiTau_def, heta, hzeta, Nat.selfDualOrthogonalCount_eq]; decide
  have htot : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      piTauAct 1 P = P ∧ #P.parts = 2} = 7 := by
    rw [← hf, ← card_blockFixed_sq_piTauAct_eq (1 : Equiv.Perm (Fin 2)) 2]
    refine Finset.card_bij (fun P _ ↦ P) (fun P hP ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [cAction_finTwo_sq_eq_one]
        exact PartialFinpartition.isBlockFixed_one P, (Finset.mem_filter.1 hP).2⟩)
      (fun _ _ _ _ h ↦ h) fun P hP ↦ ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hP).2.2⟩, rfl⟩
  have hsp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
      piTauAct 1 P = P ∧ #P.parts = 2)) (p := IsSemirigidPart)
  simp only [Finset.filter_filter] at hsp
  have h1 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      (piTauAct 1 P = P ∧ #P.parts = 2) ∧ IsSemirigidPart P} =
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        IsSemirigidPart P ∧ piTauAct 1 P = P ∧ #P.parts = 2} :=
    Finset.card_bij (fun P _ ↦ P) (fun P hP ↦ by
        have h := (Finset.mem_filter.1 hP).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2, h.1⟩)
      (fun _ _ _ _ h ↦ h) fun P hP ↦ by
        have h := (Finset.mem_filter.1 hP).2
        exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2, h.1⟩, rfl⟩
  have h2 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      (piTauAct 1 P = P ∧ #P.parts = 2) ∧ ¬ IsSemirigidPart P} = 2 := by
    rw [← Finset.card_pair ex2Partition_ne_diagPartition]
    refine Finset.card_bij (fun P _ ↦ P) (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ h) fun P hP ↦ ?_
    · have h := (Finset.mem_filter.1 hP).2
      rw [← filter_piTauOne_rankTwo_not_semirigid]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.1, h.1.2, h.2⟩
    · rw [← filter_piTauOne_rankTwo_not_semirigid] at hP
      have h := (Finset.mem_filter.1 hP).2
      exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  rw [h1, h2, htot] at hsp
  refine ⟨hf, by omega, by omega,
    ⟨ex2Partition_piTau_props.2.2.1, ex2Partition_piTau_props.1, ex2Partition_piTau_props.2.1⟩,
    ⟨diagPartition_piTau_props.2.2.1, diagPartition_piTau_props.1,
      diagPartition_piTau_props.2.1⟩⟩

end PropositionPiTau

/-! ### 3. Self-Dual Orbit Counting and Theorem `\label{thm:sd}` -/

section TheoremSD

/-- Orbit-level self-duality predicate on `Quotient (pOrbitSetoid X k)`. -/
def IsSelfDualOrbit {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (q : Quotient (pOrbitSetoid X k)) : Prop :=
  Quotient.liftOn q (fun P ↦ ∃ π : Equiv.Perm X, piTauAct π P.1 = P.1) fun P₁ P₂ ⟨σ, hσ⟩ ↦
    propext ⟨fun ⟨π, hπ⟩ ↦ ⟨σ * π * σ⁻¹, by
        rw [← hσ]; exact (piTauAct_conj_smul_eq_self_iff σ π P₁.1).2 hπ⟩,
      fun ⟨π, hπ⟩ ↦ ⟨σ⁻¹ * π * σ, by
        have h1 : cAction X σ⁻¹ • P₂.1 = P₁.1 := by
          rw [← hσ, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        rw [← h1]
        simpa [inv_inv] using (piTauAct_conj_smul_eq_self_iff σ⁻¹ π P₂.1).2 hπ⟩⟩

/-- Definitional unfolding of `IsSelfDualOrbit` on a quotient representative. -/
theorem isSelfDualOrbit_def {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}) :
    IsSelfDualOrbit (Quotient.mk (pOrbitSetoid X k) P) =
      (∃ π : Equiv.Perm X, piTauAct π P.1 = P.1) := by
  unfold IsSelfDualOrbit; rfl

/-- Orbit-level self-duality on `Quotient.mk (pOrbitSetoid X k) P` holds iff `twistPartition P.1`
and `P.1` lie in the same `cAction` orbit. -/
@[simp]
theorem isSelfDualOrbit_mk {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}) :
    IsSelfDualOrbit (Quotient.mk (pOrbitSetoid X k) P) ↔
      ∃ π : Equiv.Perm X, piTauAct π P.1 = P.1 := by
  unfold IsSelfDualOrbit; rfl

/-- An isomorphism class `c : ThreeNilpSemigroup.IsoClass n` is self-dual iff its corresponding
p-action orbit `(isoClass_equiv_pOrbits n c).2` is self-dual. -/
theorem isSelfDualClass_iff_isSelfDualOrbit {n : ℕ}
    (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    Semigroup.ThreeNilpSemigroup.IsSelfDualClass c ↔
      IsSelfDualOrbit (isoClass_equiv_pOrbits n c).2 := by
  induction c using Semigroup.ThreeNilpSemigroup.isoClass_inductionOn with | _ S =>
  let d := threeNilpSemigroupEquiv n S
  let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
  let P' := mapPartition eX d.2.2.1.1
  have hrhs : IsSelfDualOrbit (isoClass_equiv_pOrbits n (Semigroup.ThreeNilpSemigroup.isoMk S)).2 ↔
      Nonempty ((presentationSemigroup P')ᵐᵒᵖ ≃* presentationSemigroup P') := by
    rw [isoClass_equiv_pOrbits_mk]
    change IsSelfDualOrbit (Quotient.mk (pOrbitSetoid (Fin #d.1.1) (n - #d.1.1 - 1))
      ⟨P', (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2⟩) ↔ _
    rw [isSelfDualOrbit_mk]
    simp_rw [piTauAct_def]
    exact (isSelfDual_presentationSemigroup_iff P').symm
  refine (Semigroup.ThreeNilpSemigroup.isSelfDualClass_mk_iff).trans (Iff.trans ?_ hrhs.symm)
  let mS : Mul (Fin n) := S.1.toMul
  let mDual : Mul (Fin n) := (ThreeNilpSemigroup.dual S).1.toMul
  let mOpp : Mul (Fin n)ᵐᵒᵖ := (@MulOpposite.instSemigroup (Fin n) S.1).toMul
  let mD : Mul (presentationSemigroup d.2.2.1.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let mP' : Mul (presentationSemigroup P') := ThreeNilpExt.instSemigroupWithZero.toMul
  let mP'Opp : Mul (presentationSemigroup P')ᵐᵒᵖ :=
    (@MulOpposite.instSemigroup (presentationSemigroup P')
      ThreeNilpExt.instSemigroupWithZero.toSemigroup).toMul
  let φ : @MulEquiv (Fin n) (presentationSemigroup P') mS mP' :=
    meTrans mS mD mP' (threeNilpSemigroupEquiv_mulEquiv_presentation S)
      (presentationSemigroupMapEquiv eX d.2.2.1.1)
  let eDualOpp : @MulEquiv (Fin n) (Fin n)ᵐᵒᵖ mDual mOpp :=
    @MulEquiv.mk (Fin n) (Fin n)ᵐᵒᵖ mDual mOpp MulOpposite.opEquiv fun a b ↦ by
      change MulOpposite.op (@Mul.mul (Fin n) mDual a b) =
        @Mul.mul (Fin n)ᵐᵒᵖ mOpp (MulOpposite.op a) (MulOpposite.op b)
      rw [ThreeNilpSemigroup.dual_mul]; rfl
  let eOpp : @MulEquiv (Fin n)ᵐᵒᵖ (presentationSemigroup P')ᵐᵒᵖ mOpp mP'Opp :=
    @MulEquiv.mk (Fin n)ᵐᵒᵖ (presentationSemigroup P')ᵐᵒᵖ mOpp mP'Opp
      ((MulOpposite.opEquiv.symm.trans
        (@MulEquiv.toEquiv (Fin n) (presentationSemigroup P') mS mP' φ)).trans
        MulOpposite.opEquiv) fun u v ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective u
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective v
        exact congrArg MulOpposite.op
          (@MulEquiv.map_mul' (Fin n) (presentationSemigroup P') mS mP' φ b a)
  let ψ : @MulEquiv (Fin n) (presentationSemigroup P')ᵐᵒᵖ mDual mP'Opp :=
    meTrans mDual mOpp mP'Opp eDualOpp eOpp
  constructor
  · rintro ⟨e⟩
    exact ⟨meTrans mP'Opp mS mP'
      (meTrans mP'Opp mDual mS (meSymm mDual mP'Opp ψ) e) φ⟩
  · rintro ⟨e⟩
    exact ⟨meTrans mDual mP'Opp mS ψ
      (meTrans mP'Opp mP' mS e (meSymm mS mP' φ))⟩

/-- Rank-stratified sum formula for `ThreeNilpSemigroup.tBarSD n`. -/
theorem ThreeNilpSemigroup.tBarSD_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.tBarSD n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // IsSelfDualOrbit q} :=
  (Semigroup.ThreeNilpSemigroup.tBarSD_def n).trans
    (card_isoClass_subtype_eq_sum n _ (fun _ q ↦ IsSelfDualOrbit q)
      isSelfDualClass_iff_isSelfDualOrbit)

/-- Rank-stratified sum formula for `ThreeNilpSemigroup.sBarSD n`. -/
theorem ThreeNilpSemigroup.sBarSD_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.sBarSD n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSemirigidOrbit q ∧ IsSelfDualOrbit q} :=
  (Semigroup.ThreeNilpSemigroup.sBarSD_def n).trans
    (card_isoClass_subtype_eq_sum n _ (fun _ q ↦ IsSemirigidOrbit q ∧ IsSelfDualOrbit q)
      fun c ↦ and_congr (isSemirigidClass_iff_isSemirigidOrbit c)
        (isSelfDualClass_iff_isSelfDualOrbit c))

private lemma prodComm_smul_eq_twist {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Equiv.prodComm X X • P = twistPartition P := by
  refine PartialFinpartition.ext_parts fun B ↦ ?_
  rw [PartialFinpartition.smul_parts, twistPartition_parts]; rfl

private lemma cAction_comm_prodComm {X : Type*} (π : Equiv.Perm X) :
    cAction X π * Equiv.prodComm X X = Equiv.prodComm X X * cAction X π := by
  ext ⟨x, y⟩ <;> rfl

private lemma cAction_injective (X : Type*) : Function.Injective (cAction X) :=
  fun _ _ h ↦ Equiv.Perm.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun h (x, x))

private lemma card_selfDual_pOrbits_sub_mul_factorial (r k : ℕ)
    (Q : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) → Prop)
    [DecidablePred Q]
    (hQc : ∀ π : Equiv.Perm (Fin r), ∀ P, Q (cAction (Fin r) π • P) ↔ Q P)
    (hQtw : ∀ P, Q (twistPartition P) ↔ Q P) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        (Quotient.liftOn q (fun P ↦ Q P.1) fun P₁ P₂ ⟨π, hπ⟩ ↦
          propext (by rw [← hπ, hQc])) ∧ IsSelfDualOrbit q} * r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          Q P ∧ piTauAct π P = P ∧ #P.parts = k} := by
  classical
  let X := Fin r
  let Part := PartialFinpartition (Finset.univ : Finset (X × X))
  let G : Subgroup (Equiv.Perm (X × X)) :=
    Subgroup.closure (insert (Equiv.prodComm X X) ((cAction X).range : Set (Equiv.Perm (X × X))))
  let α := {P : Part // Q P ∧ #P.parts = k}
  have hGQ : ∀ γ ∈ G, ∀ P : Part, Q (γ • P) ↔ Q P := fun γ hγ ↦ by
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.1 hx with rfl | ⟨π, rfl⟩
      · intro P; rw [prodComm_smul_eq_twist]; exact hQtw P
      · intro P; exact hQc π P
    | one => intro P; simp
    | mul x y _ _ hx hy => intro P; rw [mul_smul, hx, hy]
    | inv x _ hx => intro P; rw [← hx (x⁻¹ • P), smul_inv_smul]
  let instMA : MulAction G α :=
    { smul := fun γ P ↦ ⟨γ.1 • P.1, (hGQ γ.1 γ.2 P.1).2 P.2.1,
        (PartialFinpartition.card_smul_parts γ.1 P.1).trans P.2.2⟩
      one_smul := fun P ↦ Subtype.ext (one_smul _ P.1)
      mul_smul := fun γ₁ γ₂ P ↦ Subtype.ext (mul_smul γ₁.1 γ₂.1 P.1) }
  let L : Subgroup G := (cAction X).range.comap G.subtype
  let g : G := ⟨Equiv.prodComm X X, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  have hgg : g * g = 1 := Subtype.ext (by ext ⟨_, _⟩ <;> rfl)
  have hginv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hgg
  have hg_norm : g ∈ Subgroup.normalizer (L : Set G) :=
    Subgroup.mem_normalizer_iff.2 fun l ↦ by
      have hcomm : ∀ x ∈ L, g * x * g⁻¹ = x := fun x hx ↦ Subtype.ext <| by
        obtain ⟨π, hπ⟩ := MonoidHom.mem_range.1 (Subgroup.mem_comap.1 hx)
        change cAction X π = x.1 at hπ
        change Equiv.prodComm X X * x.1 * (Equiv.prodComm X X)⁻¹ = x.1
        rw [← hπ, ← cAction_comm_prodComm π, mul_assoc, mul_inv_cancel, mul_one]
      refine ⟨fun hl ↦ ?_, fun hgl ↦ ?_⟩
      · rwa [hcomm l hl]
      · have hback : g * (g * l * g⁻¹) * g⁻¹ = l := by
          rw [hginv]; simp only [mul_assoc, hgg, mul_one]; rw [← mul_assoc, hgg, one_mul]
        rwa [← hback, hcomm _ hgl]
  have hcG : ∀ π : Equiv.Perm X, cAction X π ∈ G := fun π ↦
    Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨π, rfl⟩)
  let eL : Equiv.Perm X ≃* L :=
    { toFun := fun π ↦ ⟨⟨cAction X π, hcG π⟩, ⟨π, rfl⟩⟩
      invFun := fun l ↦ l.2.choose
      left_inv := fun π ↦ cAction_injective X <| by
        simpa using ((⟨π, rfl⟩ : cAction X π ∈ (cAction X).range).choose_spec)
      right_inv := fun l ↦ Subtype.ext (Subtype.ext l.2.choose_spec)
      map_mul' := fun π₁ π₂ ↦ Subtype.ext (Subtype.ext (map_mul (cAction X) π₁ π₂)) }
  have hburn := @MulAction.sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup
    G α _ instMA L g _ _ hg_norm
  have hLcard : Nat.card L = r ! := by
    rw [← Nat.card_congr eL.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  let Qorb : Quotient (pOrbitSetoid X k) → Prop := fun q ↦
    Quotient.liftOn q (fun P ↦ Q P.1) fun P₁ P₂ ⟨π, hπ⟩ ↦ propext (by rw [← hπ, hQc])
  let toOrb : ↥(Quotient.mk (MulAction.orbitRel L α) '' MulAction.cosetFixedSet L g) →
      {q : Quotient (pOrbitSetoid X k) // Qorb q ∧ IsSelfDualOrbit q} := fun ω ↦
    let P : α := Quotient.out ω.1
    ⟨Quotient.mk (pOrbitSetoid X k) ⟨P.1, P.2.2⟩, P.2.1, by
      have hcos : P ∈ MulAction.cosetFixedSet L g := by
        obtain ⟨P₀, hP₀, hmk⟩ := ω.2
        have hrel : MulAction.orbitRel L α P₀ P :=
          Quotient.exact (hmk.trans (Quotient.out_eq ω.1).symm)
        exact (MulAction.mem_cosetFixedSet_iff_of_orbitRel hg_norm hrel).1 hP₀
      obtain ⟨l, hl, hlfix⟩ := MulAction.mem_cosetFixedSet_iff.1 hcos
      obtain ⟨π, hπ⟩ := MonoidHom.mem_range.1 (Subgroup.mem_comap.1 hl)
      change cAction X π = l.1 at hπ
      refine ⟨π, ?_⟩
      have heq : ((l : G).1 * g.1) • P.1 = P.1 := congrArg Subtype.val hlfix
      change (l.1 * Equiv.prodComm X X) • P.1 = P.1 at heq
      rw [piTauAct_def]
      rwa [← hπ, mul_smul, prodComm_smul_eq_twist] at heq⟩
  have eOrb :
      ↥(Quotient.mk (MulAction.orbitRel L α) '' MulAction.cosetFixedSet L g) ≃
        {q : Quotient (pOrbitSetoid X k) // Qorb q ∧ IsSelfDualOrbit q} := by
    refine Equiv.ofBijective toOrb ⟨?_, ?_⟩
    · intro ω₁ ω₂ heq
      apply Subtype.ext
      rw [← Quotient.out_eq ω₁.1, ← Quotient.out_eq ω₂.1]
      apply Quotient.sound
      obtain ⟨π, hπ⟩ := Quotient.exact (congrArg Subtype.val heq)
      refine ⟨eL π⁻¹, Subtype.ext ?_⟩
      change cAction X π⁻¹ • (Quotient.out ω₂.1).1 = (Quotient.out ω₁.1).1
      change cAction X π • (Quotient.out ω₁.1).1 = (Quotient.out ω₂.1).1 at hπ
      rw [← hπ, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    · rintro ⟨q, hQq, hSD⟩
      induction q using Quotient.inductionOn with | h P =>
      obtain ⟨π, hπ⟩ := hSD
      let Pα : α := ⟨P.1, hQq, P.2⟩
      have hPcos : Pα ∈ MulAction.cosetFixedSet L g :=
        MulAction.mem_cosetFixedSet_iff.2 ⟨eL π, (eL π).2, Subtype.ext <| by
          change (cAction X π * Equiv.prodComm X X) • P.1 = P.1
          rw [mul_smul, prodComm_smul_eq_twist]; exact hπ⟩
      refine ⟨⟨Quotient.mk (MulAction.orbitRel L α) Pα, Pα, hPcos, rfl⟩, Subtype.ext ?_⟩
      symm; apply Quotient.sound
      obtain ⟨l, hPout⟩ := Quotient.exact (Quotient.out_eq
        (Quotient.mk (MulAction.orbitRel L α) Pα))
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.1 (Subgroup.mem_comap.1 l.2)
      change cAction X σ = l.1.1 at hσ
      exact ⟨σ, by
        have hval := congrArg Subtype.val hPout
        change l.1.1 • Pα.1 = (Quotient.out (Quotient.mk (MulAction.orbitRel L α) Pα)).1 at hval
        rwa [← hσ] at hval⟩
  have hsum : (∑ l : L, Nat.card (MulAction.fixedBy α ((l : G) * g))) =
      ∑ π : Equiv.Perm X, #{P : Part | Q P ∧ piTauAct π P = P ∧ #P.parts = k} := by
    rw [← Equiv.sum_comp eL.toEquiv]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have heqFix : MulAction.fixedBy α ((eL.toEquiv π : G) * g) ≃
        {P : Part // Q P ∧ piTauAct π P = P ∧ #P.parts = k} :=
      { toFun := fun P ↦ ⟨P.1.1, P.1.2.1, by
          have h := congrArg Subtype.val (MulAction.mem_fixedBy.1 P.2)
          change (cAction X π * Equiv.prodComm X X) • P.1.1 = P.1.1 at h
          rw [piTauAct_def]; rwa [mul_smul, prodComm_smul_eq_twist] at h, P.1.2.2⟩
        invFun := fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.2⟩, MulAction.mem_fixedBy.2 <| Subtype.ext <| by
          change (cAction X π * Equiv.prodComm X X) • P.1 = P.1
          rw [mul_smul, prodComm_smul_eq_twist]; exact P.2.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqFix, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Nat.card_congr eOrb, ← hLcard, ← hburn, hsum]

/-- Coset-Burnside identity for all self-dual `pOrbitSetoid` orbits. -/
theorem card_selfDual_pOrbits_mul_factorial (r k : ℕ) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // IsSelfDualOrbit q} * r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          piTauAct π P = P ∧ #P.parts = k} := by
  have h := card_selfDual_pOrbits_sub_mul_factorial r k (fun _ ↦ True)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  rw [show Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        (Quotient.liftOn q (fun _ ↦ True) _) ∧ IsSelfDualOrbit q} =
      Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // IsSelfDualOrbit q} from by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
    induction q using Quotient.inductionOn with | h _ => simp] at h
  simpa only [true_and] using h

/-- Coset-Burnside identity for semirigid self-dual `pOrbitSetoid` orbits. -/
theorem card_semirigid_selfDual_pOrbits_mul_factorial (r k : ℕ) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        IsSemirigidOrbit q ∧ IsSelfDualOrbit q} * r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = k} := by
  have h := card_selfDual_pOrbits_sub_mul_factorial r k IsSemirigidPart
    isSemirigidPart_smul isSemirigidPart_twistPartition_iff
  rwa [show Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        (Quotient.liftOn q (fun P ↦ IsSemirigidPart P.1) _) ∧ IsSelfDualOrbit q} =
      Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        IsSemirigidOrbit q ∧ IsSelfDualOrbit q} from by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
    induction q using Quotient.inductionOn with | h _ => simp] at h

/-- The rational bounding sum of **Theorem `\label{thm:sd}`**:
`∑ r ∈ Finset.Icc 1 (n - 2), ∑ p : Nat.Partition r, (fPiTau p (n - r - 1) : ℚ) / (p.weight : ℚ)`. -/
@[expose] def sdUpperBound (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (n - 2),
    ∑ p : Nat.Partition r, (fPiTau p (n - r - 1) : ℚ) / (p.weight : ℚ)

/-- Definitional unfolding of `sdUpperBound`. -/
theorem sdUpperBound_def (n : ℕ) :
    sdUpperBound n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        ∑ p : Nat.Partition r, (fPiTau p (n - r - 1) : ℚ) / (p.weight : ℚ) := rfl

private lemma inner_sdUpperBound_eq_perm_avg (n r : ℕ) :
    (∑ p : Nat.Partition r, (fPiTau p (n - r - 1) : ℚ) / (p.weight : ℚ)) =
      (∑ π : Equiv.Perm (Fin r), (fPiTau π.partition (n - r - 1) : ℚ)) / (r ! : ℚ) := by
  rw [← sum_perm_partition_div_factorial
    (fun p : Nat.Partition r ↦ (fPiTau p (n - r - 1) : ℚ))]
  rfl

private lemma card_semirigid_selfDual_pOrbits_le (n r : ℕ) :
    (Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
        IsSemirigidOrbit q ∧ IsSelfDualOrbit q} : ℚ) ≤
      ∑ p : Nat.Partition r, (fPiTau p (n - r - 1) : ℚ) / (p.weight : ℚ) := by
  rw [inner_sdUpperBound_eq_perm_avg]
  have hfac : (0 : ℚ) < (r ! : ℚ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  rw [le_div_iff₀ hfac]
  have hq :
      (Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSemirigidOrbit q ∧ IsSelfDualOrbit q} : ℚ) * (r ! : ℚ) =
        ∑ π : Equiv.Perm (Fin r),
          (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
            IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = n - r - 1} : ℚ) := by
    exact_mod_cast card_semirigid_selfDual_pOrbits_mul_factorial r (n - r - 1)
  rw [hq]
  exact Finset.sum_le_sum fun π _ ↦
    Nat.cast_le.2 (card_semirigid_piTauAct_le π (n - r - 1))

/-- **Theorem (`\label{thm:sd}`, upper bound)**: The number `ThreeNilpSemigroup.sBarSD n` of
self-dual semirigid isomorphism classes of order `n` is bounded above by `sdUpperBound n`. -/
theorem sBarSD_le_sdUpperBound (n : ℕ) :
    (ThreeNilpSemigroup.sBarSD n : ℚ) ≤ sdUpperBound n := by
  rw [ThreeNilpSemigroup.sBarSD_eq_sum, Nat.cast_sum, sdUpperBound_def]
  exact Finset.sum_le_sum fun r _ ↦ card_semirigid_selfDual_pOrbits_le n r

/-- **Theorem (`\label{thm:sd}`, lower bound)**: `sdUpperBound n` is bounded above by the total
number `ThreeNilpSemigroup.tBarSD n` of self-dual isomorphism classes of order `n`. -/
theorem sdUpperBound_le_tBarSD (n : ℕ) :
    sdUpperBound n ≤ (ThreeNilpSemigroup.tBarSD n : ℚ) := by
  rw [ThreeNilpSemigroup.tBarSD_eq_sum, Nat.cast_sum, sdUpperBound_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [inner_sdUpperBound_eq_perm_avg]
  have hfac : (0 : ℚ) < (r ! : ℚ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  rw [div_le_iff₀ hfac]
  have hq :
      (Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSelfDualOrbit q} : ℚ) * (r ! : ℚ) =
        ∑ π : Equiv.Perm (Fin r),
          (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
            piTauAct π P = P ∧ #P.parts = n - r - 1} : ℚ) := by
    exact_mod_cast card_selfDual_pOrbits_mul_factorial r (n - r - 1)
  rw [hq]
  exact Finset.sum_le_sum fun π _ ↦
    Nat.cast_le.2 (fPiTau_le_card_piTauAct π (n - r - 1))

/-- Refined integer floor upper bound `sBarSD n ≤ Nat.floor (sdUpperBound n)`. -/
theorem sBarSD_le_floor_sdUpperBound (n : ℕ) :
    ThreeNilpSemigroup.sBarSD n ≤ Nat.floor (sdUpperBound n) :=
  Nat.le_floor (sBarSD_le_sdUpperBound n)

/-- Refined integer ceiling lower bound `Nat.ceil (sdUpperBound n) ≤ tBarSD n`. -/
theorem ceil_sdUpperBound_le_tBarSD (n : ℕ) :
    Nat.ceil (sdUpperBound n) ≤ ThreeNilpSemigroup.tBarSD n :=
  Nat.ceil_le.2 (sdUpperBound_le_tBarSD n)

end TheoremSD

/-! ### 4. Equivalence-Class Bounds (`\label{equiv}`) -/

section TheoremEquiv

/-- The rational bounding sum `(countUpperBound n + sdUpperBound n) / 2` of
**Theorem `\label{equiv}`**. -/
@[expose] def equivUpperBound (n : ℕ) : ℚ := (countUpperBound n + sdUpperBound n) / 2

/-- Definitional unfolding of `equivUpperBound`. -/
theorem equivUpperBound_def (n : ℕ) :
    equivUpperBound n = (countUpperBound n + sdUpperBound n) / 2 := rfl

/-- Single-sum form of `equivUpperBound n` matching the displayed formula of
**Theorem `\label{equiv}`** (`Semirigid_rev1.tex`, lines 988–997). -/
theorem equivUpperBound_eq_sum (n : ℕ) :
    equivUpperBound n =
      ∑ r ∈ Finset.Icc 1 (n - 2), ∑ p : Nat.Partition r,
        (((p.beta + 1).stirlingSecond (n - r) : ℚ) + (fPiTau p (n - r - 1) : ℚ)) /
          (2 * (p.weight : ℚ)) := by
  rw [equivUpperBound_def, countUpperBound_def, sdUpperBound_def, ← Finset.sum_add_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- **Theorem (`\label{equiv}`, upper bound)**: The number `ThreeNilpSemigroup.sBarBar n` of
non-equivalent semirigid $3$-nilpotent semigroups of order `n` is bounded above by
`equivUpperBound n`. -/
theorem sBarBar_le_equivUpperBound (n : ℕ) :
    (ThreeNilpSemigroup.sBarBar n : ℚ) ≤ equivUpperBound n := by
  have h2 : (2 : ℚ) * (ThreeNilpSemigroup.sBarBar n : ℚ) =
      (ThreeNilpSemigroup.sBar n : ℚ) + (ThreeNilpSemigroup.sBarSD n : ℚ) := by
    exact_mod_cast two_mul_sBarBar_eq n
  have hs1 := sBar_le_countUpperBound n
  have hs2 := sBarSD_le_sdUpperBound n
  rw [equivUpperBound_def]; linarith

/-- **Theorem (`\label{equiv}`, lower bound)**: `equivUpperBound n` is bounded above by the
total number `ThreeNilpSemigroup.tBarBar n` of equivalence classes of $3$-nilpotent semigroups of
order `n`. -/
theorem equivUpperBound_le_tBarBar (n : ℕ) :
    equivUpperBound n ≤ (ThreeNilpSemigroup.tBarBar n : ℚ) := by
  have h2 : (2 : ℚ) * (ThreeNilpSemigroup.tBarBar n : ℚ) =
      (ThreeNilpSemigroup.tBar n : ℚ) + (ThreeNilpSemigroup.tBarSD n : ℚ) := by
    exact_mod_cast two_mul_tBarBar_eq n
  have ht1 := countUpperBound_le_tBar n
  have ht2 := sdUpperBound_le_tBarSD n
  rw [equivUpperBound_def]; linarith

/-- Refined integer floor upper bound `sBarBar n ≤ Nat.floor (equivUpperBound n)`. -/
theorem sBarBar_le_floor_equivUpperBound (n : ℕ) :
    ThreeNilpSemigroup.sBarBar n ≤ Nat.floor (equivUpperBound n) :=
  Nat.le_floor (sBarBar_le_equivUpperBound n)

/-- Refined integer ceiling lower bound `Nat.ceil (equivUpperBound n) ≤ tBarBar n`. -/
theorem ceil_equivUpperBound_le_tBarBar (n : ℕ) :
    Nat.ceil (equivUpperBound n) ≤ ThreeNilpSemigroup.tBarBar n :=
  Nat.ceil_le.2 (equivUpperBound_le_tBarBar n)

end TheoremEquiv

/-! ### 5. Fast Computable Evaluation, Tables 4–5, and Examples -/

section FastEvalTablesAndExamples

/-- Computable list-level `η` invariant (`Nat.Partition.eta`). -/
@[expose] def listEta (l : List ℕ) : ℕ :=
  (l.map fun a ↦ if a % 4 = 2 then 2 else if a % 2 = 0 then 0 else 1).sum

/-- Computable list-level `ζ` invariant (`Nat.Partition.zeta`). -/
@[expose] def listZeta (l : List ℕ) : ℕ :=
  (l.map fun a ↦ if a % 4 = 0 then a else if a % 4 = 2 then a - 1 else (a - 1) / 2).sum +
    ((l.map fun a ↦
        (l.map fun b ↦ (if a % 2 = 0 ∨ b % 2 = 0 then 2 else 1) * Nat.gcd a b).sum).sum -
      (l.map fun a ↦ (if a % 2 = 0 then 2 else 1) * a).sum) / 2

/-- Guarded fast computation of `m.stirlingSecond k` avoiding alternating sums on trivial
boundary cases (`m < k`, `k = 0`, `k = 1`, `m = k`). -/
@[expose] def stirlingFastGuard (m k : ℕ) : ℕ :=
  if m < k then 0
  else if k = 0 then (if m = 0 then 1 else 0)
  else if k = 1 then 1
  else if m = k then 1
  else stirlingSecondFast m k

/-- Computable list-level evaluation of `fPiTau`. -/
@[expose] def listFPiTau (l : List ℕ) (k : ℕ) : ℕ :=
  let z := listZeta l
  let e := listEta l
  ((List.range (z + 1)).map fun j ↦ z.choose j *
    ((List.range (min j (k / 2) + 1)).map fun t ↦
      2 ^ (j - t) * stirlingFastGuard j t *
        stirlingFastGuard (z + e - j + 1) (k + 1 - 2 * t)).sum).sum

/-- Exact integer numerator `(n - 2)! * sdUpperBound n`. -/
@[expose] def sdUpperBoundNum (n : ℕ) : ℕ :=
  ((List.range (n - 2)).map fun i ↦
    ((enumPartitionLists (i + 1)).map fun l ↦
      ((n - 2)! / listWeight l) * listFPiTau l (n - (i + 1) - 1)).sum).sum

/-- Agreement between `Nat.Partition.eta` and `listEta` along `(l : Multiset ℕ) = p.parts`. -/
theorem eta_eq_listEta_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.eta = listEta l := by
  rw [Nat.Partition.eta_def, ← hl, Multiset.map_coe, Multiset.sum_coe, listEta]
  simp only [Nat.even_iff]

/-- Agreement between `Nat.Partition.zeta` and `listZeta` along `(l : Multiset ℕ) = p.parts`. -/
theorem zeta_eq_listZeta_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.zeta = listZeta l := by
  rw [Nat.Partition.zeta_def, ← hl, listZeta]
  simp only [Multiset.map_coe, Multiset.sum_coe, Nat.even_iff, or_self, Nat.gcd_self]

/-- Exact equality `m.stirlingSecond k = stirlingFastGuard m k`. -/
theorem stirlingSecond_eq_stirlingFastGuard (m k : ℕ) :
    m.stirlingSecond k = stirlingFastGuard m k := by
  dsimp [stirlingFastGuard]
  split_ifs with hlt hk0 hm0 hk1 heq
  · exact Nat.stirlingSecond_eq_zero_of_lt hlt
  · subst hk0 hm0; exact Nat.stirlingSecond_zero
  · subst hk0; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact Nat.stirlingSecond_succ_zero m'
  · subst hk1; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact Nat.stirlingSecond_one_right m'
  · subst heq; exact Nat.stirlingSecond_self m
  · exact stirlingSecond_eq_of_alternating_sum m k

private lemma sum_finset_range_eq_list_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

/-- Agreement between `fPiTau p k` and `listFPiTau l k` along `(l : Multiset ℕ) = p.parts`. -/
theorem fPiTau_eq_listFPiTau_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) (k : ℕ) :
    fPiTau p k = listFPiTau l k := by
  rw [fPiTau_def, listFPiTau, eta_eq_listEta_of_coe p l hl, zeta_eq_listZeta_of_coe p l hl]
  rw [sum_finset_range_eq_list_sum]
  refine congrArg List.sum (List.map_congr_left fun j _ ↦
    congrArg (fun s ↦ (listZeta l).choose j * s) ?_)
  rw [sum_finset_range_eq_list_sum]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  rw [Nat.selfDualOrthogonalCount_eq, stirlingSecond_eq_stirlingFastGuard j t,
    stirlingSecond_eq_stirlingFastGuard, mul_assoc]

/-- Exact numerator-factorial expression `sdUpperBound n = (sdUpperBoundNum n : ℚ) / (n - 2)!`. -/
theorem sdUpperBound_eq_num_div_factorial (n : ℕ) :
    sdUpperBound n = (sdUpperBoundNum n : ℚ) / ((n - 2)! : ℚ) := by
  refine (eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).2 ?_
  have hIcc : Finset.Icc 1 (n - 2) = ((List.range (n - 2)).map (· + 1)).toFinset := by
    ext r; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [sdUpperBound_def, Finset.sum_mul, hIcc,
    List.sum_toFinset _ (List.nodup_range.map fun _ _ h ↦ by omega), sdUpperBoundNum,
    List.map_map, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Finset.sum_mul]
  simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using
    sum_partition_eq_enumPartitionLists_sum (i + 1)
      (fun p ↦ (fPiTau p (n - (i + 1) - 1) : ℚ) / (p.weight : ℚ) * ((n - 2)! : ℚ))
      (fun l ↦ ((((n - 2)! / listWeight l) * listFPiTau l (n - (i + 1) - 1) : ℕ) : ℚ))
      fun p l hl ↦ by
        have hmul : (((n - 2)! / p.weight : ℕ) : ℚ) * (p.weight : ℚ) = ((n - 2)! : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (p.weight_dvd_factorial.trans
            (Nat.factorial_dvd_factorial (by have := List.mem_range.1 hi; omega)))
        rw [fPiTau_eq_listFPiTau_of_coe p l hl, ← weight_eq_listWeight_of_coe p l hl,
          ← hmul, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.2 p.weight_pos.ne']

private lemma sdUpperBound_eval_and_floor {n a b k : ℕ} (hb : 0 < b)
    (hnum : sdUpperBoundNum n * b = (n - 2)! * a) (hlo : k * b ≤ a) (hhi : a < (k + 1) * b) :
    sdUpperBound n = (a : ℚ) / (b : ℚ) ∧ Nat.floor (sdUpperBound n) = k := by
  have hb0 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  have heq : sdUpperBound n = (a : ℚ) / (b : ℚ) := by
    rw [sdUpperBound_eq_num_div_factorial,
      div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hb0.ne']
    exact_mod_cast hnum.trans (mul_comm _ _)
  exact ⟨heq, heq ▸ (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).2
    ⟨(le_div_iff₀ hb0).2 (by exact_mod_cast hlo), (div_lt_iff₀ hb0).2 (by exact_mod_cast hhi)⟩⟩

private lemma sdUpperBound_eval_nat {n a : ℕ} (hnum : sdUpperBoundNum n = (n - 2)! * a) :
    sdUpperBound n = (a : ℚ) ∧ Nat.floor (sdUpperBound n) = a := by
  simpa using sdUpperBound_eval_and_floor (n := n) (a := a) (b := 1) (k := a) (by decide)
    (by simpa using hnum) (by omega) (by omega)

private lemma equivUpperBound_eval_and_floor {n a b k : ℕ} (hb : 0 < b)
    (heq : equivUpperBound n = (a : ℚ) / (b : ℚ)) (hlo : k * b ≤ a) (hhi : a < (k + 1) * b) :
    equivUpperBound n = (a : ℚ) / (b : ℚ) ∧ Nat.floor (equivUpperBound n) = k := by
  have hb0 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  exact ⟨heq, heq ▸ (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).2
    ⟨(le_div_iff₀ hb0).2 (by exact_mod_cast hlo), (div_lt_iff₀ hb0).2 (by exact_mod_cast hhi)⟩⟩

private lemma equivUpperBound_eval_nat {n a : ℕ} (heq : equivUpperBound n = (a : ℚ)) :
    equivUpperBound n = (a : ℚ) ∧ Nat.floor (equivUpperBound n) = a :=
  ⟨heq, heq ▸ Nat.floor_natCast a⟩

private lemma nat_ceil_div_eq {q : ℚ} {a b c : ℕ} (hb : 0 < b) (heq : q = (a : ℚ) / (b : ℚ))
    (hlo : (c - 1) * b < a) (hhi : a ≤ c * b) : Nat.ceil q = c := by
  have hb0 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [zero_mul, Nat.le_zero] at hhi
    subst hhi
    simp at hlo
  rw [heq]
  refine (Nat.ceil_eq_iff hc).2 ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hb0]; exact_mod_cast hlo
  · rw [div_le_iff₀ hb0]; exact_mod_cast hhi

/-- **Table 4 (`Semirigid_rev1.tex`, lines 943–968)**: Exact rational values of `sdUpperBound n`
and rounded-down integer bounds `b_n = Nat.floor (sdUpperBound n)` for `n = 3, …, 10`. -/
theorem table4_concrete_values :
    (sdUpperBound 3 = 1 ∧ Nat.floor (sdUpperBound 3) = 1) ∧
    (sdUpperBound 4 = 7 ∧ Nat.floor (sdUpperBound 4) = 7) ∧
    (sdUpperBound 5 = 50 ∧ Nat.floor (sdUpperBound 5) = 50) ∧
    (sdUpperBound 6 = 649 ∧ Nat.floor (sdUpperBound 6) = 649) ∧
    (sdUpperBound 7 = 58810 / 3 ∧ Nat.floor (sdUpperBound 7) = 19603) ∧
    (sdUpperBound 8 = 5553733 / 3 ∧ Nat.floor (sdUpperBound 8) = 1851244) ∧
    (sdUpperBound 9 = 1818292213 / 3 ∧ Nat.floor (sdUpperBound 9) = 606097404) ∧
    (sdUpperBound 10 = 1217754236967 / 2 ∧
      Nat.floor (sdUpperBound 10) = 608877118483) :=
  ⟨sdUpperBound_eval_nat (by decide), sdUpperBound_eval_nat (by decide),
    sdUpperBound_eval_nat (by decide), sdUpperBound_eval_nat (by decide),
    sdUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    sdUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    sdUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    sdUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide)⟩

/-- **Table 5 (`Semirigid_rev1.tex`, lines 1004–1023)**: Exact rational values of
`equivUpperBound n` and integer floor bounds `Nat.floor (equivUpperBound n)` for `n = 3, …, 10`,
with ceiling values for `n = 7, 10`. -/
theorem table5_concrete_values :
    (equivUpperBound 3 = 1 ∧ Nat.floor (equivUpperBound 3) = 1) ∧
    (equivUpperBound 4 = 8 ∧ Nat.floor (equivUpperBound 4) = 8) ∧
    (equivUpperBound 5 = 83 ∧ Nat.floor (equivUpperBound 5) = 83) ∧
    (equivUpperBound 6 = 5299 / 2 ∧ Nat.floor (equivUpperBound 6) = 2649) ∧
    (equivUpperBound 7 = 7313843 / 12 ∧ Nat.floor (equivUpperBound 7) = 609486 ∧
      Nat.ceil (equivUpperBound 7) = 609487) ∧
    (equivUpperBound 8 = 5494992817 / 3 ∧ Nat.floor (equivUpperBound 8) = 1831664272) ∧
    (equivUpperBound 9 = 1271189630397101 / 24 ∧
      Nat.floor (equivUpperBound 9) = 52966234599879) ∧
    (equivUpperBound 10 = 298014770211753684521 / 24 ∧
      Nat.floor (equivUpperBound 10) = 12417282092156403521 ∧
      Nat.ceil (equivUpperBound 10) = 12417282092156403522) := by
  have h3 : equivUpperBound 3 = 1 := by
    rw [equivUpperBound_def, table3_concrete_values.1.1, table4_concrete_values.1.1]; norm_num
  have h4 : equivUpperBound 4 = 8 := by
    rw [equivUpperBound_def, table3_concrete_values.2.1.1, table4_concrete_values.2.1.1]; norm_num
  have h5 : equivUpperBound 5 = 83 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.1.1, table4_concrete_values.2.2.1.1]
    norm_num
  have h6 : equivUpperBound 6 = 5299 / 2 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.2.1.1, table4_concrete_values.2.2.2.1.1]
    norm_num
  have h7 : equivUpperBound 7 = 7313843 / 12 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.2.2.1.1,
      table4_concrete_values.2.2.2.2.1.1]; norm_num
  have h8 : equivUpperBound 8 = 5494992817 / 3 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.2.2.2.1.1,
      table4_concrete_values.2.2.2.2.2.1.1]; norm_num
  have h9 : equivUpperBound 9 = 1271189630397101 / 24 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.2.2.2.2.1.1,
      table4_concrete_values.2.2.2.2.2.2.1.1]; norm_num
  have h10 : equivUpperBound 10 = 298014770211753684521 / 24 := by
    rw [equivUpperBound_def, table3_concrete_values.2.2.2.2.2.2.2.1,
      table4_concrete_values.2.2.2.2.2.2.2.1]; norm_num
  have r7 := equivUpperBound_eval_and_floor (k := 609486) (by decide) h7 (by decide) (by decide)
  have r10 := equivUpperBound_eval_and_floor (k := 12417282092156403521)
    (by decide) h10 (by decide) (by decide)
  refine ⟨equivUpperBound_eval_nat h3, equivUpperBound_eval_nat h4, equivUpperBound_eval_nat h5,
    equivUpperBound_eval_and_floor (by decide) h6 (by decide) (by decide),
    ⟨r7.1, r7.2, nat_ceil_div_eq (by decide) h7 (by decide) (by decide)⟩,
    equivUpperBound_eval_and_floor (by decide) h8 (by decide) (by decide),
    equivUpperBound_eval_and_floor (by decide) h9 (by decide) (by decide),
    ⟨r10.1, r10.2, nat_ceil_div_eq (by decide) h10 (by decide) (by decide)⟩⟩

/-- **Table 5 erratum witness (`Semirigid_rev1.tex`, lines 1013–1017)**:
At `n = 7`, Table 5 prints `609 487 = Nat.ceil (equivUpperBound 7)` rather than
`Nat.floor (equivUpperBound 7) = 609486` (whereas `n = 6` prints `Nat.floor (5299 / 2) = 2649`);
at `n = 10`, Table 5's printed value `12 417 282 092 156 404 233` matches neither
`Nat.floor (equivUpperBound 10) = 12417282092156403521` nor
`Nat.ceil (equivUpperBound 10) = 12417282092156403522`. -/
theorem table5_erratum_witness :
    Nat.floor (equivUpperBound 7) = 609486 ∧
      Nat.ceil (equivUpperBound 7) = 609487 ∧
      Nat.floor (equivUpperBound 10) = 12417282092156403521 ∧
      Nat.ceil (equivUpperBound 10) = 12417282092156403522 ∧
      (12417282092156404233 : ℚ) ≠ equivUpperBound 10 ∧
      Nat.ceil (equivUpperBound 10) ≠ 12417282092156404233 := by
  have h7 := table5_concrete_values.2.2.2.2.1
  have h10 := table5_concrete_values.2.2.2.2.2.2.2
  refine ⟨h7.2.1, h7.2.2, h10.2.1, h10.2.2, ?_, ?_⟩
  · rw [h10.1]; norm_num
  · rw [h10.2.2]; decide

private lemma sum_fPiTau_div_weight_eq_nat (r k num : ℕ)
    (h : ((enumPartitionLists r).map fun l ↦ (r ! / listWeight l) * listFPiTau l k).sum =
      r ! * num) :
    (∑ p : Nat.Partition r, (fPiTau p k : ℚ) / (p.weight : ℚ)) = (num : ℚ) := by
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  refine mul_right_cancel₀ hfac ?_
  rw [Finset.sum_mul, sum_partition_eq_enumPartitionLists_sum r
    (fun p ↦ (fPiTau p k : ℚ) / (p.weight : ℚ) * (r ! : ℚ))
    (fun l ↦ (((r ! / listWeight l) * listFPiTau l k : ℕ) : ℚ)) fun p l hl ↦ by
      have hmul : ((r ! / p.weight : ℕ) : ℚ) * (p.weight : ℚ) = (r ! : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel p.weight_dvd_factorial
      rw [fPiTau_eq_listFPiTau_of_coe p l hl, ← weight_eq_listWeight_of_coe p l hl,
        ← hmul, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.2 p.weight_pos.ne']]
  rw [show ((enumPartitionLists r).map fun l ↦ ((r ! / listWeight l * listFPiTau l k : ℕ) : ℚ)) =
      (((enumPartitionLists r).map fun l ↦ r ! / listWeight l * listFPiTau l k).map Nat.cast)
      by simp [List.map_map],
    ← Nat.cast_list_sum, h, Nat.cast_mul, mul_comm]

/-- **Example 1 (`\label{ex1-final}`, lines 1025–1028)**: At `n = 4` (`r = 2, k = 1`), both
`1^2` and `2^1` satisfy `η = 2, ζ = 1, w = 2` and `fPiTau p 1 = 7`, giving contributions
`7 / 2 + 7 / 2 = 7 = sdUpperBound 4 = sBarSD 4 = tBarSD 4` and `equivUpperBound 4 = 8`. -/
theorem ex1_final_orderFour :
    (oneTwoPartition 2 0).eta = 2 ∧ (oneTwoPartition 2 0).zeta = 1 ∧
    (oneTwoPartition 0 1).eta = 2 ∧ (oneTwoPartition 0 1).zeta = 1 ∧
    (fPiTau (oneTwoPartition 2 0) 1 : ℚ) / ((oneTwoPartition 2 0).weight : ℚ) = 7 / 2 ∧
    (fPiTau (oneTwoPartition 0 1) 1 : ℚ) / ((oneTwoPartition 0 1).weight : ℚ) = 7 / 2 ∧
    sdUpperBound 4 = 7 ∧ ThreeNilpSemigroup.sBarSD 4 = 7 ∧
    ThreeNilpSemigroup.tBarSD 4 = 7 ∧ equivUpperBound 4 = 8 := by
  have hp12 : ([1, 1] : Multiset ℕ) = (oneTwoPartition 2 0).parts := by
    rw [oneTwoPartition_parts]; decide
  have hp21 : ([2] : Multiset ℕ) = (oneTwoPartition 0 1).parts := by
    rw [oneTwoPartition_parts]; decide
  have h12e : (oneTwoPartition 2 0).eta = 2 := by
    rw [eta_eq_listEta_of_coe _ [1, 1] hp12]; decide
  have h12z : (oneTwoPartition 2 0).zeta = 1 := by
    rw [zeta_eq_listZeta_of_coe _ [1, 1] hp12]; decide
  have h21e : (oneTwoPartition 0 1).eta = 2 := by
    rw [eta_eq_listEta_of_coe _ [2] hp21]; decide
  have h21z : (oneTwoPartition 0 1).zeta = 1 := by
    rw [zeta_eq_listZeta_of_coe _ [2] hp21]; decide
  have hf12 :
      (fPiTau (oneTwoPartition 2 0) 1 : ℚ) / ((oneTwoPartition 2 0).weight : ℚ) = 7 / 2 := by
    rw [fPiTau_eq_listFPiTau_of_coe _ [1, 1] hp12, show listFPiTau [1, 1] 1 = 7 by decide,
      weight_one_two_type]
    norm_num [Nat.factorial]
  have hf21 :
      (fPiTau (oneTwoPartition 0 1) 1 : ℚ) / ((oneTwoPartition 0 1).weight : ℚ) = 7 / 2 := by
    rw [fPiTau_eq_listFPiTau_of_coe _ [2] hp21, show listFPiTau [2] 1 = 7 by decide,
      weight_one_two_type]
    norm_num [Nat.factorial]
  have hsSD : ThreeNilpSemigroup.sBarSD 4 = 7 := by
    have hall : ∀ c : ThreeNilpSemigroup.IsoClass 4, ThreeNilpSemigroup.IsSemirigidClass c := by
      have hinj : Function.Injective (Subtype.val :
          {c : ThreeNilpSemigroup.IsoClass 4 // ThreeNilpSemigroup.IsSemirigidClass c} →
            ThreeNilpSemigroup.IsoClass 4) := Subtype.val_injective
      have hcard : Nat.card {c : ThreeNilpSemigroup.IsoClass 4 //
          ThreeNilpSemigroup.IsSemirigidClass c} = Nat.card (ThreeNilpSemigroup.IsoClass 4) := by
        rw [← ThreeNilpSemigroup.sBar_def, ← ThreeNilpSemigroup.tBar_def,
          ex1_orderFour_semirigidity.2.2.2.2.2.2.1, ex1_orderFour_semirigidity.2.2.2.2.2.2.2]
      exact fun c ↦ let ⟨u, hu⟩ := ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩).2 c
        hu ▸ u.2
    have e : {c : ThreeNilpSemigroup.IsoClass 4 //
        ThreeNilpSemigroup.IsSemirigidClass c ∧ ThreeNilpSemigroup.IsSelfDualClass c} ≃
        {c : ThreeNilpSemigroup.IsoClass 4 // ThreeNilpSemigroup.IsSelfDualClass c} :=
      ⟨fun u ↦ ⟨u.1, u.2.2⟩, fun v ↦ ⟨v.1, hall v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [ThreeNilpSemigroup.sBarSD_def, Nat.card_congr e, ← ThreeNilpSemigroup.tBarSD_def,
      ex1_orderFour_counts.2.1]
  exact ⟨h12e, h12z, h21e, h21z, hf12, hf21, table4_concrete_values.2.1.1, hsSD,
    ex1_orderFour_counts.2.1, table5_concrete_values.2.1.1⟩

/-- **Example 7 (`\label{ex7}`, lines 1030–1034)**: At `n = 5`, `r = 2` contributes `7`, `r = 3`
contributes `21 / 2 + 63 / 2 + 1 = 43` (partitions `1^3`, `1^1 2^1`, `3^1`), totaling
`sdUpperBound 5 = 50` and `equivUpperBound 5 = 83`, with `sBarSD 5 ≤ 50 ≤ tBarSD 5`. -/
theorem ex7_orderFive :
    (∑ p : Nat.Partition 2, (fPiTau p 2 : ℚ) / (p.weight : ℚ)) = 7 ∧
    (fPiTau (oneTwoPartition 3 0) 1 : ℚ) / ((oneTwoPartition 3 0).weight : ℚ) = 21 / 2 ∧
    (fPiTau (oneTwoPartition 1 1) 1 : ℚ) / ((oneTwoPartition 1 1).weight : ℚ) = 63 / 2 ∧
    (fPiTau (Nat.Partition.indiscrete 3) 1 : ℚ) /
      ((Nat.Partition.indiscrete 3).weight : ℚ) = 1 ∧
    (∑ p : Nat.Partition 3, (fPiTau p 1 : ℚ) / (p.weight : ℚ)) = 43 ∧
    sdUpperBound 5 = 50 ∧ equivUpperBound 5 = 83 ∧
    ThreeNilpSemigroup.sBarSD 5 ≤ 50 ∧ 50 ≤ ThreeNilpSemigroup.tBarSD 5 := by
  have hr2 : (∑ p : Nat.Partition 2, (fPiTau p 2 : ℚ) / (p.weight : ℚ)) = 7 :=
    sum_fPiTau_div_weight_eq_nat 2 2 7 (by decide)
  have hp30 : ([1, 1, 1] : Multiset ℕ) = (oneTwoPartition 3 0).parts := by
    rw [oneTwoPartition_parts]; decide
  have hp11 : ([2, 1] : Multiset ℕ) = (oneTwoPartition 1 1).parts := by
    rw [oneTwoPartition_parts]; decide
  have hf30 : (fPiTau (oneTwoPartition 3 0) 1 : ℚ) / ((oneTwoPartition 3 0).weight : ℚ) =
      21 / 2 := by
    rw [fPiTau_eq_listFPiTau_of_coe _ [1, 1, 1] hp30, show listFPiTau [1, 1, 1] 1 = 63 by decide,
      weight_one_two_type]
    norm_num [Nat.factorial]
  have hf11 : (fPiTau (oneTwoPartition 1 1) 1 : ℚ) / ((oneTwoPartition 1 1).weight : ℚ) =
      63 / 2 := by
    rw [fPiTau_eq_listFPiTau_of_coe _ [2, 1] hp11, show listFPiTau [2, 1] 1 = 63 by decide,
      weight_one_two_type]
    norm_num [Nat.factorial]
  have hf3 : (fPiTau (Nat.Partition.indiscrete 3) 1 : ℚ) /
      ((Nat.Partition.indiscrete 3).weight : ℚ) = 1 := by
    rw [fPiTau_eq_listFPiTau_of_coe _ [3] (by simp), show listFPiTau [3] 1 = 3 by decide,
      weight_eq_listWeight_of_coe _ [3] (by simp), show listWeight [3] = 3 by decide]
    norm_num
  have hr3 : (∑ p : Nat.Partition 3, (fPiTau p 1 : ℚ) / (p.weight : ℚ)) = 43 :=
    sum_fPiTau_div_weight_eq_nat 3 1 43 (by decide)
  have hsle : ThreeNilpSemigroup.sBarSD 5 ≤ 50 := by
    simpa [table4_concrete_values.2.2.1.2] using sBarSD_le_floor_sdUpperBound 5
  have hlet : 50 ≤ ThreeNilpSemigroup.tBarSD 5 := by
    have hq := table4_concrete_values.2.2.1.1 ▸ sdUpperBound_le_tBarSD 5
    exact_mod_cast hq
  exact ⟨hr2, hf30, hf11, hf3, hr3, table4_concrete_values.2.2.1.1,
    table5_concrete_values.2.2.1.1, hsle, hlet⟩

private lemma ex7_r2_perm_le (π : Equiv.Perm (Fin 2)) :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 2} ≤ 5 := by
    have hf7 : fPiTau π.partition 2 = 7 := by
      rcases perm_finTwo_cases_local π with rfl | rfl
      · have heta : (1 : Equiv.Perm (Fin 2)).partition.eta = 2 := by
          rw [Nat.Partition.eta_def, finTwo_one_partition_parts]; decide
        have hzeta : (1 : Equiv.Perm (Fin 2)).partition.zeta = 1 := by
          rw [Nat.Partition.zeta_def, finTwo_one_partition_parts]; decide
        simp only [fPiTau_def, heta, hzeta, Nat.selfDualOrthogonalCount_eq]; decide
      · have heta : (Equiv.swap (0 : Fin 2) 1).partition.eta = 2 := by
          rw [Nat.Partition.eta_def, finTwo_swap_partition_parts]; decide
        have hzeta : (Equiv.swap (0 : Fin 2) 1).partition.zeta = 1 := by
          rw [Nat.Partition.zeta_def, finTwo_swap_partition_parts]; decide
        simp only [fPiTau_def, heta, hzeta, Nat.selfDualOrthogonalCount_eq]; decide
    have htot : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        piTauAct π P = P ∧ #P.parts = 2} = 7 := by
      rw [← hf7, ← card_blockFixed_sq_piTauAct_eq π 2]
      refine Finset.card_bij (fun P _ ↦ P) (fun P hP ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [cAction_finTwo_sq_eq_one]
          exact PartialFinpartition.isBlockFixed_one P, (Finset.mem_filter.1 hP).2⟩)
        (fun _ _ _ _ h ↦ h) fun P hP ↦ ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hP).2.2⟩, rfl⟩
    have hfix1 : piTauAct π ex2Partition = ex2Partition := by
      rcases perm_finTwo_cases_local π with rfl | rfl
      · exact ex2Partition_piTau_props.2.2.1
      · exact ex2Partition_piTau_props.2.2.2
    have hfix2 : piTauAct π diagPartition = diagPartition := by
      rcases perm_finTwo_cases_local π with rfl | rfl
      · exact diagPartition_piTau_props.2.2.1
      · exact diagPartition_piTau_props.2.2.2
    have hpair : 2 ≤ #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        (piTauAct π P = P ∧ #P.parts = 2) ∧ ¬ IsSemirigidPart P} := by
      calc 2 = #({ex2Partition, diagPartition} :
            Finset (PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)))) :=
          (Finset.card_pair ex2Partition_ne_diagPartition).symm
        _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨?_,
          Finset.singleton_subset_iff.2 ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hfix1, ex2Partition_piTau_props.1⟩, ex2Partition_piTau_props.2.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hfix2, diagPartition_piTau_props.1⟩, diagPartition_piTau_props.2.1⟩
    have hsp := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun
        P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
          piTauAct π P = P ∧ #P.parts = 2) (p := IsSemirigidPart)
    simp only [Finset.filter_filter] at hsp
    have h1 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        (piTauAct π P = P ∧ #P.parts = 2) ∧ IsSemirigidPart P} =
        #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 2} :=
      Finset.card_bij (fun P _ ↦ P) (fun _ hP ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hP).2.2, (Finset.mem_filter.1 hP).2.1⟩)
        (fun _ _ _ _ h ↦ h) fun P hP ↦ ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hP).2.2, (Finset.mem_filter.1 hP).2.1⟩, rfl⟩
    rw [htot, h1] at hsp; omega

private lemma ex7_r2_bound :
    Nat.card {q : Quotient (pOrbitSetoid (Fin 2) (5 - 2 - 1)) //
      IsSemirigidOrbit q ∧ IsSelfDualOrbit q} ≤ 5 := by
  have hburn := card_semirigid_selfDual_pOrbits_mul_factorial 2 (5 - 2 - 1)
  have h5 (π : Equiv.Perm (Fin 2)) :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 5 - 2 - 1} ≤ 5 := by
    calc #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 5 - 2 - 1}
        = #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
            IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 2} :=
          Finset.card_bij (fun P _ ↦ P) (fun _ hP ↦ let h := (Finset.mem_filter.1 hP).2
              Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, h.2.1, by omega⟩) (fun _ _ _ _ h ↦ h)
            fun P hP ↦ let h := (Finset.mem_filter.1 hP).2
              ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, h.2.1, by omega⟩, rfl⟩
      _ ≤ 5 := ex7_r2_perm_le π
  have hle : (∑ π : Equiv.Perm (Fin 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 5 - 2 - 1}) ≤ 10 := by
    calc (∑ π : Equiv.Perm (Fin 2),
          #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
            IsSemirigidPart P ∧ piTauAct π P = P ∧ #P.parts = 5 - 2 - 1})
        ≤ ∑ _π : Equiv.Perm (Fin 2), 5 := Finset.sum_le_sum fun π _ ↦ h5 π
      _ = 10 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
          decide
  have hmul : Nat.card {q : Quotient (pOrbitSetoid (Fin 2) (5 - 2 - 1)) //
      IsSemirigidOrbit q ∧ IsSelfDualOrbit q} * 2 ! ≤ 10 := hburn.symm ▸ hle
  rw [show 2 ! = 2 from by decide] at hmul
  omega

/-- **Example 7 erratum witness (`Semirigid_rev1.tex`, line 1033 & Table 4)**:
For `n = 5`, `ThreeNilpSemigroup.sBarSD 5 ≤ 48` (strictly `< 50`), refuting line 1033's claim of
`50` self-dual semirigid classes: at `r = 2, k = 2`, both `ex2Partition` (`{{(0, 1)}, {(1, 0)}}`)
and `diagPartition` (`{{(0, 0)}, {(1, 1)}}`) are fixed by both `piTauAct 1` and
`piTauAct (Equiv.swap 0 1)` while failing `IsSemirigidPart`, deducting `2` from the `r = 2` bound
`7` (`5 + 43 = 48 < 50`). -/
theorem ex7_sBarSD_lt_fifty :
    ThreeNilpSemigroup.sBarSD 5 ≤ 48 ∧ ThreeNilpSemigroup.sBarSD 5 < 50 := by
  have hr1 : Nat.card {q : Quotient (pOrbitSetoid (Fin 1) (5 - 1 - 1)) //
      IsSemirigidOrbit q ∧ IsSelfDualOrbit q} = 0 := by
    have hempty : IsEmpty {q : Quotient (pOrbitSetoid (Fin 1) (5 - 1 - 1)) //
        IsSemirigidOrbit q ∧ IsSelfDualOrbit q} := ⟨fun q ↦ by
      obtain ⟨P, hk⟩ := Quotient.exists_rep q.1
      have hle := P.1.card_parts_le_card
      have hc : #(Finset.univ : Finset (Fin 1 × Fin 1)) = 1 := by decide
      have := P.2; omega⟩
    exact Nat.card_of_isEmpty
  have hr2 := ex7_r2_bound
  have hr3 : Nat.card {q : Quotient (pOrbitSetoid (Fin 3) (5 - 3 - 1)) //
      IsSemirigidOrbit q ∧ IsSelfDualOrbit q} ≤ 43 := by
    have hq : (Nat.card {q : Quotient (pOrbitSetoid (Fin 3) (5 - 3 - 1)) //
        IsSemirigidOrbit q ∧ IsSelfDualOrbit q} : ℚ) ≤ 43 := by
      calc (Nat.card {q : Quotient (pOrbitSetoid (Fin 3) (5 - 3 - 1)) //
            IsSemirigidOrbit q ∧ IsSelfDualOrbit q} : ℚ)
          ≤ ∑ p : Nat.Partition 3, (fPiTau p (5 - 3 - 1) : ℚ) / (p.weight : ℚ) :=
            card_semirigid_selfDual_pOrbits_le 5 3
        _ = ∑ p : Nat.Partition 3, (fPiTau p 1 : ℚ) / (p.weight : ℚ) := by
            simp only [show 5 - 3 - 1 = 1 by decide]
        _ = 43 := ex7_orderFive.2.2.2.2.1
    exact_mod_cast hq
  rw [ThreeNilpSemigroup.sBarSD_eq_sum 5, show Finset.Icc 1 (5 - 2) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-- **Example 8 (`\label{ex8}`, lines 1036–1038)**: At `n = 6`, the ranks `r ∈ {2, 3, 4}`
contribute `4`, `210`, and `435` respectively to `sdUpperBound 6 = 649`, and
`equivUpperBound 6 = 5299 / 2` with `Nat.floor (equivUpperBound 6) = 2649`. -/
theorem ex8_orderSix :
    (∑ p : Nat.Partition 2, (fPiTau p 3 : ℚ) / (p.weight : ℚ)) = 4 ∧
    (∑ p : Nat.Partition 3, (fPiTau p 2 : ℚ) / (p.weight : ℚ)) = 210 ∧
    (∑ p : Nat.Partition 4, (fPiTau p 1 : ℚ) / (p.weight : ℚ)) = 435 ∧
    (4 : ℚ) + 210 + 435 = 649 ∧ sdUpperBound 6 = 649 ∧
    equivUpperBound 6 = 5299 / 2 ∧ Nat.floor (equivUpperBound 6) = 2649 :=
  ⟨sum_fPiTau_div_weight_eq_nat 2 3 4 (by decide),
    sum_fPiTau_div_weight_eq_nat 3 2 210 (by decide),
    sum_fPiTau_div_weight_eq_nat 4 1 435 (by decide),
    by norm_num, table4_concrete_values.2.2.2.1.1,
    table5_concrete_values.2.2.2.1.1, table5_concrete_values.2.2.2.1.2⟩

end FastEvalTablesAndExamples

end Papers.arxiv_2411_00466

end
