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

public import Papers.arxiv_2411_00466.ActionsSemirigidity
public import Papers.arxiv_2411_00466.OrderEnumeration
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Basic
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Stabilized

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Orbit Counting, Stabilized Partial Partitions, and Friezes

Formalization of Section 5 (`Semirigid_rev1.tex`, lines 467–572) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`), under standard Lean axioms.

## Main declarations

- **Burnside orbit counting & Corollary `\label{tn/n!}`**: `card_pOrbits_mul_card_perm`,
  `card_pOrbits_mul_factorial`, `tBar_eq_sum_div_factorial`, `t_div_factorial_eq_sum`,
  `tBar_ge_sum_div_factorial`, `t_div_factorial_le_tBar`.
- **Friezes & characterization (`\label{simple}`, `\label{nchoice}`, `\label{char}`)**:
  `frieze_simple`, `frieze_nchoice`, `stabilizedEquivFriezeData_bridge`,
  `stabilizedEquivFriezeData_bridge_def`, `stabilized_char_exists`, `card_stabilized_eq`,
  `card_stabilized_rank_eq`, `isAdmissibleModuli_rank_one_eq_one`.
- **Proposition `\label{the list}` (i)–(iv)**: `card_stabilized_cAction_eq`,
  `card_stabilized_cAction_rank_eq`, `card_actSemirigid_eq`, `card_actSemirigid_eq_bell`,
  `card_actSemirigid_rank_eq`, `card_actSemirigid_rank_eq_stirlingSecond`,
  `card_semirigid_stabilized_le`, `card_semirigid_stabilized_le_bell`,
  `card_semirigid_rank_stabilized_le`, `card_semirigid_rank_stabilized_le_stirlingSecond`.
- **Example 3 (`\label{ex3}`)**: `ex3_orderFour_equality`, `ex3Partition₁`,
  `ex3Partition₁_parts`, `ex3Partition₂`, `ex3Partition₂_parts`, `ex3_orderFive_friezes`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

/-! ### 1. Orbit-Counting Formula and Lower Bound `t_n / n! ≤ \bar{t}_n` (`\label{tn/n!}`) -/

section OrbitCountingAndLowerBound

/-- Burnside's orbit-counting formula for the p-action of `Equiv.Perm X` on rank-`k` partial
partitions of `X × X`. -/
theorem card_pOrbits_mul_card_perm (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    Nat.card (Quotient (pOrbitSetoid X k)) * (Fintype.card X)! =
      ∑ π : Equiv.Perm X,
        #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
          cAction X π • P = P ∧ #P.parts = k} := by
  classical
  let instMA : MulAction (Equiv.Perm X) (PartialFinpartition (Finset.univ : Finset (X × X))) :=
    MulAction.compHom (PartialFinpartition (Finset.univ : Finset (X × X))) (cAction X)
  let S : SubMulAction (Equiv.Perm X) (PartialFinpartition (Finset.univ : Finset (X × X))) :=
    { carrier := {P | #P.parts = k}
      smul_mem' := fun π P hP ↦ (smul_cAction_card_parts π P).trans hP }
  have hburn :
      (∑ π : Equiv.Perm X, Nat.card (MulAction.fixedBy (↥S) π)) =
        Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm X) (↥S)) *
          Nat.card (Equiv.Perm X) := by
    simpa only [Fintype.card_eq_nat_card] using
      MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm X) (↥S)
  let eQuot : Quotient (pOrbitSetoid X k) ≃ MulAction.orbitRel.Quotient (Equiv.Perm X) (↥S) :=
    Quotient.congr
      { toFun := fun P ↦ ⟨P.1, P.2⟩
        invFun := fun P ↦ ⟨P.1, P.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      fun P₁ P₂ ↦ by
        simp only [pOrbitSetoid_rel_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨π, hπ⟩
          refine ⟨π⁻¹, Subtype.ext ?_⟩
          change cAction X π⁻¹ • P₂.1 = P₁.1
          rw [← hπ, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        · rintro ⟨π, hπ⟩
          refine ⟨π⁻¹, ?_⟩
          have h' : cAction X π • P₂.1 = P₁.1 := congrArg Subtype.val hπ
          rw [← h', ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hfix : ∀ π : Equiv.Perm X,
      Nat.card (MulAction.fixedBy (↥S) π) =
        #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
          cAction X π • P = P ∧ #P.parts = k} := fun π ↦ by
    let e : MulAction.fixedBy (↥S) π ≃
        {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
          cAction X π • P = P ∧ #P.parts = k} :=
      { toFun := fun P ↦ ⟨P.1.1, congrArg Subtype.val (MulAction.mem_fixedBy.1 P.2), P.1.2⟩
        invFun := fun P ↦ ⟨⟨P.1, P.2.2⟩, MulAction.mem_fixedBy.2 (Subtype.ext P.2.1)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hperm : Nat.card (Equiv.Perm X) = (Fintype.card X)! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [Nat.card_congr eQuot, ← hperm, ← hburn]
  exact Finset.sum_congr rfl fun π _ ↦ hfix π

/-- Burnside's orbit-counting formula specialized to `Fin r`: the number of p-action orbits on
rank-`k` partial partitions of `Fin r × Fin r` multiplied by `r !` equals the sum over
`π : Equiv.Perm (Fin r)` of fixed rank-`k` partial partitions. -/
theorem card_pOrbits_mul_factorial (r k : ℕ) :
    Nat.card (Quotient (pOrbitSetoid (Fin r) k)) * r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = k} := by
  simpa [Fintype.card_fin] using card_pOrbits_mul_card_perm (Fin r) k

/-- Orbit-counting expression for `ThreeNilpSemigroup.tBar n` over `ℚ`. -/
theorem tBar_eq_sum_div_factorial (n : ℕ) :
    (ThreeNilpSemigroup.tBar n : ℚ) =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        (∑ π : Equiv.Perm (Fin r),
          (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
            cAction (Fin r) π • P = P ∧ #P.parts = n - r - 1} : ℚ)) / (r ! : ℚ) := by
  rw [ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hburn :
      (Nat.card (Quotient (pOrbitSetoid (Fin r) (n - r - 1))) : ℚ) * (r ! : ℚ) =
        ∑ π : Equiv.Perm (Fin r),
          (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
            cAction (Fin r) π • P = P ∧ #P.parts = n - r - 1} : ℚ) := by
    exact_mod_cast card_pOrbits_mul_factorial r (n - r - 1)
  rw [← hburn, mul_div_cancel_right₀ _ hfac]

/-- **Corollary (`\label{tn/n!}`, identity)**: `(ThreeNilpSemigroup.t n : ℚ) / (n ! : ℚ)` equals
`∑ r ∈ Finset.Icc 1 (n - 2), ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) / (r ! : ℚ)`. -/
theorem t_div_factorial_eq_sum (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℚ) / (n ! : ℚ) =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) / (r ! : ℚ) := by
  rw [threeNilpSemigroup_card_eq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := by have := (Finset.mem_Icc.1 hr).2; omega
  have hdvd : r ! * (n ! / r !) = n ! := Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hrle)
  have hq : (r ! : ℚ) * ((n ! / r ! : ℕ) : ℚ) = (n ! : ℚ) := by exact_mod_cast hdvd
  have hn0 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [Nat.cast_mul, mul_assoc, div_eq_mul_inv]
  congr 1
  calc ((n ! / r ! : ℕ) : ℚ) * (n ! : ℚ)⁻¹
      = ((n ! / r ! : ℕ) : ℚ) * ((r ! : ℚ) * ((n ! / r ! : ℕ) : ℚ))⁻¹ := by rw [hq]
    _ = (r ! : ℚ)⁻¹ := by
        have hnz : ((n ! / r ! : ℕ) : ℚ) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hq
          exact hn0 hq.symm
        rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hnz, mul_one]

/-- **Corollary (`\label{tn/n!}`, lower bound)**: the sum
`∑ r ∈ Finset.Icc 1 (n - 2), ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) / (r ! : ℚ)` is a lower
bound for `ThreeNilpSemigroup.tBar n`. -/
theorem tBar_ge_sum_div_factorial (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n - 2),
        ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) / (r ! : ℚ)) ≤
      (ThreeNilpSemigroup.tBar n : ℚ) := by
  rw [ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr1 := (Finset.mem_Icc.1 hr).1
  have hr2 := (Finset.mem_Icc.1 hr).2
  have hfilt :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) 1 • P = P ∧ #P.parts = n - r - 1} =
        (r ^ 2 + 1).stirlingSecond (n - r) := by
    have heq :
        (Finset.univ.filter fun
            P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) ↦
            cAction (Fin r) 1 • P = P ∧ #P.parts = n - r - 1) =
          Finset.univ.filter fun P ↦ #P.parts = n - r - 1 := by
      ext P; simp [map_one, one_smul]
    rw [heq, PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← sq, show n - r - 1 + 1 = n - r by omega]
  have hle_nat :
      (r ^ 2 + 1).stirlingSecond (n - r) ≤
        Nat.card (Quotient (pOrbitSetoid (Fin r) (n - r - 1))) * r ! := by
    rw [← hfilt, card_pOrbits_mul_factorial]
    exact Finset.single_le_sum
      (f := fun π : Equiv.Perm (Fin r) ↦
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = n - r - 1})
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Equiv.Perm (Fin r)))
  have hle_rat :
      ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) ≤
        (Nat.card (Quotient (pOrbitSetoid (Fin r) (n - r - 1))) : ℚ) * (r ! : ℚ) := by
    exact_mod_cast hle_nat
  have hpos : (0 : ℚ) < (r ! : ℚ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  exact (div_le_iff₀ hpos).2 hle_rat

/-- **Corollary (`\label{tn/n!}`)**: `(ThreeNilpSemigroup.t n : ℚ) / (n ! : ℚ) ≤ tBar n`. -/
theorem t_div_factorial_le_tBar (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℚ) / (n ! : ℚ) ≤ (ThreeNilpSemigroup.tBar n : ℚ) :=
  (t_div_factorial_eq_sum n).le.trans (tBar_ge_sum_div_factorial n)

end OrbitCountingAndLowerBound

/-! ### 2. Friezes and Characterization of Stabilized Partitions -/

section FriezesAndCharacterization

/-- **Lemma (`\label{simple}`)**: Given a nonempty set `G` of cycles of `π : Equiv.Perm Y`, a
positive common divisor `d` of their cycle lengths, and a cross-section `E`, the frieze
`Equiv.Perm.frieze π G hG d hd hdiv E hE` is a partition of `G.biUnion (cycleFinset π)` into `d`
blocks whose embedding into `PartialFinpartition Finset.univ` is stabilized by `π`; moreover, `π`
fixes its blocks individually iff `d = 1`. -/
theorem frieze_simple {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y)
    (G : Finset (Equiv.Perm.CycleQuotient π)) (hG : G.Nonempty) (d : ℕ) (hd : 0 < d)
    (hdiv : ∀ Γ ∈ G, d ∣ Equiv.Perm.cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (Equiv.Perm.SameCycle.setoid π) (E Γ) = Γ.1) :
    let F := Equiv.Perm.frieze π G hG d hd hdiv E hE
    let P := F.toPartialFinpartition.ofLE (Finset.subset_univ _)
    #F.parts = d ∧
      Equiv.Perm.IsFriezeOf π G d F ∧
      π • P = P ∧
      (P.IsBlockFixed π ↔ d = 1) ∧
      (F.toPartialFinpartition.IsBlockFixed π ↔ d = 1) := by
  refine ⟨Equiv.Perm.frieze_card_parts π G hG d hd hdiv E hE,
    ⟨hG, hd, hdiv, E, hE, rfl⟩,
    Equiv.Perm.frieze_stabilized π G hG d hd hdiv E hE, ?_,
    Equiv.Perm.frieze_isBlockFixed_iff π G hG d hd hdiv E hE⟩
  have his :
      ((Equiv.Perm.frieze π G hG d hd hdiv E hE).toPartialFinpartition.ofLE
          (Finset.subset_univ _)).IsBlockFixed π ↔
        (Equiv.Perm.frieze π G hG d hd hdiv E hE).toPartialFinpartition.IsBlockFixed π := by
    simp [PartialFinpartition.isBlockFixed_iff]
  exact his.trans (Equiv.Perm.frieze_isBlockFixed_iff π G hG d hd hdiv E hE)

/-- **Lemma (`\label{nchoice}`)**: The number of distinct friezes on a nonempty set `G` of
`π`-cycles with common divisor modulus `d` equals `d ^ (G.card - 1)`. -/
theorem frieze_nchoice {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y)
    (G : Finset (Equiv.Perm.CycleQuotient π)) (hG : G.Nonempty) {d : ℕ} (hd : 0 < d)
    (hdiv : ∀ Γ ∈ G, d ∣ Equiv.Perm.cycleLen π Γ) :
    #{F : Finpartition (G.biUnion (Equiv.Perm.cycleFinset π)) |
        Equiv.Perm.IsFriezeOf π G d F} = d ^ (G.card - 1) :=
  Equiv.Perm.card_filter_isFriezeOf hG hd hdiv

/-- **Lemma (`\label{char}`, equivalence form)**: Canonical bijection between `π`-stabilized
partial partitions of `Finset.univ : Finset Y` and triples `(G, d, F)` consisting of a partial
partition `G` of the cycles of `π`, an admissible modulus assignment `d`, and a choice of frieze
`F B` of modulus `d B` for each `B ∈ G.parts`. -/
@[expose] noncomputable def stabilizedEquivFriezeData_bridge {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : Equiv.Perm Y) :
    {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P} ≃
      Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
        (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ //
          PartialFinpartition.IsAdmissibleModuli π G d}),
        (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
          Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}) :=
  PartialFinpartition.stabilizedEquivFriezeData π

/-- Definitional unfolding of `stabilizedEquivFriezeData_bridge`. -/
theorem stabilizedEquivFriezeData_bridge_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : Equiv.Perm Y) :
    stabilizedEquivFriezeData_bridge π = PartialFinpartition.stabilizedEquivFriezeData π := rfl

/-- **Lemma (`\label{char}`, existential characterization)**: Every `π`-stabilized partial
partition `P` on `Y` is uniquely realized by a cycle-quotient partial partition `G`, admissible
moduli `d`, and component friezes `F`. -/
theorem stabilized_char_exists {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y)
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P) :
    ∃ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ //
        PartialFinpartition.IsAdmissibleModuli π G d})
      (F : ∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}),
      (⟨P, hP⟩ : {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P}) =
        (PartialFinpartition.stabilizedEquivFriezeData π).symm ⟨G, d, F⟩ := by
  let x := PartialFinpartition.stabilizedEquivFriezeData π ⟨P, hP⟩
  exact ⟨x.1, x.2.1, x.2.2, ((PartialFinpartition.stabilizedEquivFriezeData π).symm_apply_apply
    ⟨P, hP⟩).symm⟩

/-- Exact enumeration of all `π`-stabilized partial partitions on `Y` via cycle-quotient partial
partitions and admissible frieze moduli. -/
theorem card_stabilized_eq {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | π • P = P} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)),
        ∑ d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ //
            PartialFinpartition.IsAdmissibleModuli π G d},
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) :=
  PartialFinpartition.card_filter_smul_eq π

/-- Exact rank-`k` enumeration of `π`-stabilized partial partitions on `Y` with `#P.parts = k`. -/
theorem card_stabilized_rank_eq {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y)
    (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | π • P = P ∧ #P.parts = k} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)),
        ∑ d ∈ (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli π G d}).filter
            (fun d ↦ ∑ B ∈ G.parts, d.1 B = k),
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) :=
  PartialFinpartition.card_filter_smul_eq_and_card_parts_eq π k

/-- If admissible moduli `d` for `G` satisfy `∑ B ∈ G.parts, d B = 1`, then necessarily
`#G.parts = 1` and `d B = 1` on the unique block `B ∈ G.parts`. -/
theorem isAdmissibleModuli_rank_one_eq_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : Equiv.Perm Y)
    {G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))}
    {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ}
    (hd : PartialFinpartition.IsAdmissibleModuli π G d)
    (hsum : ∑ B ∈ G.parts, d B = 1) :
    #G.parts = 1 ∧ ∀ B ∈ G.parts, d B = 1 := by
  have hpos : ∀ B ∈ G.parts, 1 ≤ d B := fun B hB ↦ (hd.1 B hB).1
  have hle : #G.parts ≤ 1 := by
    calc #G.parts = ∑ _ ∈ G.parts, 1 := by simp
      _ ≤ ∑ B ∈ G.parts, d B := Finset.sum_le_sum hpos
      _ = 1 := hsum
  have hne : G.parts.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  have hcard : #G.parts = 1 := Nat.le_antisymm hle (Finset.card_pos.2 hne)
  refine ⟨hcard, fun B hB ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.1 hcard
  rw [hB₀, Finset.mem_singleton] at hB
  rw [hB₀, Finset.sum_singleton] at hsum
  rw [hB, hsum]

end FriezesAndCharacterization

/-! ### 3. Proposition `\label{the list}` (i)–(iv) for the Cartesian Action -/

section PropositionTheList

/-- **Proposition (`\label{the list}`(i))**: The number of partial partitions of `X × X` fixed by
`π : Equiv.Perm X` under the p-action equals the frieze sum over partial partitions `G` of the
c-cycles of `cAction X π` and admissible moduli `d`. -/
theorem card_stabilized_cAction_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | cAction X π • P = P} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π))),
        ∑ d : {d : Finset (Equiv.Perm.CycleQuotient (cAction X π)) → ℕ //
            PartialFinpartition.IsAdmissibleModuli (cAction X π) G d},
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) :=
  PartialFinpartition.card_filter_smul_eq (cAction X π)

/-- **Proposition (`\label{the list}`(i), fixed rank `k`)**: The number of rank-`k` partial
partitions of `X × X` fixed by `π : Equiv.Perm X` equals the frieze sum restricted to admissible
moduli satisfying `∑ B ∈ G.parts, d B = k`. -/
theorem card_stabilized_cAction_rank_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        cAction X π • P = P ∧ #P.parts = k} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π))),
        ∑ d ∈ (Finset.univ : Finset
            {d // PartialFinpartition.IsAdmissibleModuli (cAction X π) G d}).filter
            (fun d ↦ ∑ B ∈ G.parts, d.1 B = k),
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) :=
  PartialFinpartition.card_filter_smul_eq_and_card_parts_eq (cAction X π) k

/-- **Proposition (`\label{the list}`(ii))**: The number of partial partitions of `X × X` on
which `π` acts semirigidly (`IsActSemirigid π P`) equals the number of partial partitions of the
c-cycles of `cAction X π`. -/
theorem card_actSemirigid_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | IsActSemirigid π P} =
      Fintype.card
        (PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π)))) := by
  have hfilt :
      (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (X × X)) ↦
          IsActSemirigid π P) =
        Finset.univ.filter fun P ↦ P.IsBlockFixed (cAction X π) :=
    Finset.filter_congr fun P _ ↦ by rw [isActSemirigid_def]
  rw [hfilt, PartialFinpartition.card_filter_isBlockFixed, PartialFinpartition.card_eq_bell,
    Finset.card_univ, Equiv.Perm.card_cycleQuotient]

/-- Bell-number form of Proposition `\label{the list}`(ii): the number of partial partitions of
`X × X` on which `π` acts semirigidly equals `(π.partition.beta + 1).bell`. -/
theorem card_actSemirigid_eq_bell {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | IsActSemirigid π P} =
      (π.partition.beta + 1).bell := by
  rw [card_actSemirigid_eq, PartialFinpartition.card_eq_bell, Finset.card_univ,
    Equiv.Perm.card_cycleQuotient, cAction_def, Equiv.Perm.orbitCount_prodCongr_self]

/-- **Proposition (`\label{the list}`(ii), fixed rank `k`)**: The number of rank-`k` partial
partitions of `X × X` on which `π` acts semirigidly equals the number of rank-`k` partial
partitions of the c-cycles of `cAction X π`. -/
theorem card_actSemirigid_rank_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsActSemirigid π P ∧ #P.parts = k} =
      #{G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π))) |
        #G.parts = k} := by
  have hfilt :
      (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (X × X)) ↦
          IsActSemirigid π P ∧ #P.parts = k) =
        Finset.univ.filter fun P ↦ P.IsBlockFixed (cAction X π) ∧ #P.parts = k :=
    Finset.filter_congr fun P _ ↦ by rw [isActSemirigid_def]
  rw [hfilt, PartialFinpartition.card_filter_isBlockFixed_card_parts_eq,
    PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Equiv.Perm.card_cycleQuotient]

/-- Stirling-number form of Proposition `\label{the list}`(ii) at rank `k`. -/
theorem card_actSemirigid_rank_eq_stirlingSecond {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsActSemirigid π P ∧ #P.parts = k} =
      (π.partition.beta + 1).stirlingSecond (k + 1) := by
  rw [card_actSemirigid_rank_eq, PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ,
    Equiv.Perm.card_cycleQuotient, cAction_def, Equiv.Perm.orbitCount_prodCongr_self]

/-- **Proposition (`\label{the list}`(iii))**: The number of semirigid partial partitions of
`X × X` fixed by `π` is bounded above by the number of partial partitions of the c-cycles of
`cAction X π`. -/
theorem card_semirigid_stabilized_le {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ cAction X π • P = P} ≤
      Fintype.card
        (PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π)))) := by
  rw [← card_actSemirigid_eq]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact isActSemirigid_of_isSemirigidPart hP.1 hP.2

/-- Bell-number form of Proposition `\label{the list}`(iii). -/
theorem card_semirigid_stabilized_le_bell {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ cAction X π • P = P} ≤
      (π.partition.beta + 1).bell := by
  rw [← card_actSemirigid_eq_bell]
  exact card_actSemirigid_eq π ▸ card_semirigid_stabilized_le π

/-- **Proposition (`\label{the list}`(iv))**: The number of semirigid partial partitions of rank
`k` of `X × X` fixed by `π` is bounded above by the number of rank-`k` partial partitions of the
c-cycles of `cAction X π`. -/
theorem card_semirigid_rank_stabilized_le {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ cAction X π • P = P ∧ #P.parts = k} ≤
      #{G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction X π))) |
        #G.parts = k} := by
  rw [← card_actSemirigid_rank_eq]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact ⟨isActSemirigid_of_isSemirigidPart hP.1 hP.2.1, hP.2.2⟩

/-- Stirling-number form of Proposition `\label{the list}`(iv). -/
theorem card_semirigid_rank_stabilized_le_stirlingSecond {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ cAction X π • P = P ∧ #P.parts = k} ≤
      (π.partition.beta + 1).stirlingSecond (k + 1) := by
  rw [← card_actSemirigid_rank_eq_stirlingSecond]
  exact card_actSemirigid_rank_eq π k ▸ card_semirigid_rank_stabilized_le π k

end PropositionTheList

/-! ### 4. Example 3 (`\label{ex3}`): Equality at `k = 1` and Two Friezes at `k = 2` -/

section Example3

private lemma isSemirigidPart_of_card_parts_eq_one
    {P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))} (hP : #P.parts = 1) :
    IsSemirigidPart P := by
  obtain ⟨i, rfl⟩ := (mem_range_ex1Partition_iff P).1 hP
  by_cases hi : i ∈ ({4, 9, 14} : Finset (Fin 15))
  · exact (ex1_orderFour_semirigidity.1 i hi).2.2.2.1
  · exact (ex1_orderFour_semirigidity.2.1 i hi).1.isSemirigidPart

private lemma isActSemirigid_iff_smul_of_card_parts_eq_one (π : Equiv.Perm (Fin 2))
    {P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))} (hP : #P.parts = 1) :
    IsActSemirigid π P ↔ cAction (Fin 2) π • P = P := by
  refine ⟨fun h ↦ h.smul_eq, fun h ↦ ?_⟩
  obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hP
  rw [isActSemirigid_iff]
  intro A hA
  rw [hB, Finset.mem_singleton] at hA
  rw [hA]
  have himg : B.image (cAction (Fin 2) π) ∈ P.parts :=
    (cAction_smul_eq_self_iff π P).1 h B (hB ▸ Finset.mem_singleton_self B)
  rwa [hB, Finset.mem_singleton] at himg

private lemma perm_finTwo_cases' (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; ext x; fin_cases x <;> simp [h0, h1]
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma beta_swap_finTwo : (Equiv.swap (0 : Fin 2) 1).partition.beta = 2 := by
  have hparts : (Equiv.swap (0 : Fin 2) 1).partition.parts = {2} := by
    rw [Equiv.Perm.parts_partition_swap (by decide), Fintype.card_fin]; rfl
  rw [Nat.Partition.beta_eq_sum, hparts]; decide

/-- **Example 3 (`\label{ex3}`, order `n = 4`, `r = 2`, `k = 1`)**: Every rank-`1` partial
partition of `Fin 2 × Fin 2` is semirigid and block-fixed whenever stabilized by `π`. Consequently,
for every `π : Equiv.Perm (Fin 2)`, equality holds in the rank-`1` bound of Proposition
`\label{the list}`(iv) (evaluating to `15` for `π = 1` and `3` for `π = Equiv.swap 0 1`); moreover,
for `π = Equiv.swap 0 1`, equality holds in Proposition `\label{the list}`(iii) across all ranks
(evaluating to `5`). -/
theorem ex3_orderFour_equality :
    (∀ (P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))), #P.parts = 1 →
      IsSemirigidPart P ∧ ∀ π : Equiv.Perm (Fin 2),
        (cAction (Fin 2) π • P = P ↔ IsActSemirigid π P)) ∧
      (∀ π : Equiv.Perm (Fin 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
            IsSemirigidPart P ∧ cAction (Fin 2) π • P = P ∧ #P.parts = 1} =
          #{G : PartialFinpartition (Finset.univ : Finset
              (Equiv.Perm.CycleQuotient (cAction (Fin 2) π))) | #G.parts = 1} ∧
        #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
            cAction (Fin 2) π • P = P ∧ #P.parts = 1} =
          #{G : PartialFinpartition (Finset.univ : Finset
              (Equiv.Perm.CycleQuotient (cAction (Fin 2) π))) | #G.parts = 1}) ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) 1 • P = P ∧ #P.parts = 1} = 15 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P ∧ #P.parts = 1} = 3 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P} =
        Fintype.card (PartialFinpartition (Finset.univ : Finset
          (Equiv.Perm.CycleQuotient (cAction (Fin 2) (Equiv.swap 0 1))))) ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P} = 5 := by
  have h1 : ∀ (P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))), #P.parts = 1 →
      IsSemirigidPart P ∧ ∀ π : Equiv.Perm (Fin 2),
        (cAction (Fin 2) π • P = P ↔ IsActSemirigid π P) := fun P hP ↦
    ⟨isSemirigidPart_of_card_parts_eq_one hP,
      fun π ↦ (isActSemirigid_iff_smul_of_card_parts_eq_one π hP).symm⟩
  have h2 : ∀ π : Equiv.Perm (Fin 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) π • P = P ∧ #P.parts = 1} =
        #{G : PartialFinpartition (Finset.univ : Finset
            (Equiv.Perm.CycleQuotient (cAction (Fin 2) π))) | #G.parts = 1} ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          cAction (Fin 2) π • P = P ∧ #P.parts = 1} =
        #{G : PartialFinpartition (Finset.univ : Finset
            (Equiv.Perm.CycleQuotient (cAction (Fin 2) π))) | #G.parts = 1} := by
    intro π
    have heqA :
        (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
            IsSemirigidPart P ∧ cAction (Fin 2) π • P = P ∧ #P.parts = 1) =
          Finset.univ.filter fun P ↦ IsActSemirigid π P ∧ #P.parts = 1 := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨isActSemirigid_of_isSemirigidPart h.1 h.2.1, h.2.2⟩,
        fun h ↦ ⟨isSemirigidPart_of_card_parts_eq_one h.2, h.1.smul_eq, h.2⟩⟩
    have heqB :
        (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
            cAction (Fin 2) π • P = P ∧ #P.parts = 1) =
          Finset.univ.filter fun P ↦ IsActSemirigid π P ∧ #P.parts = 1 := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨(isActSemirigid_iff_smul_of_card_parts_eq_one π h.2).2 h.1, h.2⟩,
        fun h ↦ ⟨h.1.smul_eq, h.2⟩⟩
    rw [heqA, heqB, card_actSemirigid_rank_eq]
    exact ⟨rfl, rfl⟩
  have h15 :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) 1 • P = P ∧ #P.parts = 1} = 15 := by
    have heq :
        (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
            IsSemirigidPart P ∧ cAction (Fin 2) 1 • P = P ∧ #P.parts = 1) =
          Finset.univ.filter fun P ↦ #P.parts = 1 := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_one, one_smul]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSemirigidPart_of_card_parts_eq_one h, h⟩⟩
    rw [heq, card_rankOne_finTwo_eq_fifteen]
  have h3 :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P ∧ #P.parts = 1} = 3 := by
    rw [(h2 (Equiv.swap 0 1)).1, ← card_actSemirigid_rank_eq,
      card_actSemirigid_rank_eq_stirlingSecond, beta_swap_finTwo]
    decide
  have h5eq :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P} =
        Fintype.card (PartialFinpartition (Finset.univ : Finset
          (Equiv.Perm.CycleQuotient (cAction (Fin 2) (Equiv.swap 0 1))))) := by
    have heq :
        (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
            IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P) =
          Finset.univ.filter fun P ↦ IsActSemirigid (Equiv.swap 0 1) P := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ isActSemirigid_of_isSemirigidPart h.1 h.2, fun h ↦ ⟨fun σ _ ↦ ?_, h.smul_eq⟩⟩
      rcases perm_finTwo_cases' σ with rfl | rfl
      · rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P
      · exact h
    rw [heq, card_actSemirigid_eq]
  have h5val :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsSemirigidPart P ∧ cAction (Fin 2) (Equiv.swap 0 1) • P = P} = 5 := by
    rw [h5eq, ← card_actSemirigid_eq, card_actSemirigid_eq_bell, beta_swap_finTwo,
      Nat.bell_eq_sum_stirlingSecond]
    decide
  exact ⟨h1, h2, h15, h3, h5eq, h5val⟩

/-- First non-block-fixed frieze partition in Example 3 (`\label{ex3}`, `n = 5`, `r = 2`,
`k = 2`), coming from cross-section `{(0, 0), (0, 1)}`: blocks `{{(0, 0), (0, 1)}, {(1, 1),
(1, 0)}}`. -/
@[expose] def ex3Partition₁ : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) where
  parts :=
    { {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))},
      {((1 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} }
  supIndep := by decide
  sup_le := Finset.subset_univ _
  bot_notMem := by decide

/-- Block listing of `ex3Partition₁`. -/
@[simp, grind =]
theorem ex3Partition₁_parts :
    ex3Partition₁.parts =
      { {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))},
        {((1 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} } := rfl

/-- Second non-block-fixed frieze partition in Example 3 (`\label{ex3}`, `n = 5`, `r = 2`,
`k = 2`), coming from cross-section `{(0, 0), (1, 0)}`: blocks `{{(0, 0), (1, 0)}, {(1, 1),
(0, 1)}}`. -/
@[expose] def ex3Partition₂ : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) where
  parts :=
    { {((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))},
      {((1 : Fin 2), (1 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} }
  supIndep := by decide
  sup_le := Finset.subset_univ _
  bot_notMem := by decide

/-- Block listing of `ex3Partition₂`. -/
@[simp, grind =]
theorem ex3Partition₂_parts :
    ex3Partition₂.parts =
      { {((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))},
        {((1 : Fin 2), (1 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} } := rfl

private lemma ex3_cAction_swap_apply (p : Fin 2 × Fin 2) :
    cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1) p = (Equiv.swap 0 1 p.1, Equiv.swap 0 1 p.2) := rfl

private lemma ex3_cycleQuotient_cases
    (Γ : Equiv.Perm.CycleQuotient (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1))) :
    Γ = Quotient.mk _ ((0 : Fin 2), (0 : Fin 2)) ∨
      Γ = Quotient.mk _ ((0 : Fin 2), (1 : Fin 2)) := by
  induction Γ using Quotient.inductionOn with | h p =>
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · left; rfl
  · right; rfl
  · right; exact Quotient.sound ⟨1, by decide⟩
  · left; exact Quotient.sound ⟨1, by decide⟩

private lemma ex3_cycleQuotient_ne :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)))
        ((0 : Fin 2), (0 : Fin 2))) ≠
      Quotient.mk _ ((0 : Fin 2), (1 : Fin 2)) := by
  let cπ := cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)
  intro h
  obtain ⟨k, hk⟩ := (Quotient.exact h).exists_nat_pow_eq
  have hinv : ∀ m : ℕ, ((cπ ^ m) ((0 : Fin 2), (0 : Fin 2))).1 =
      ((cπ ^ m) ((0 : Fin 2), (0 : Fin 2))).2 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ex3_cAction_swap_apply, ih]
  have h01 := hinv k
  rw [hk] at h01
  exact absurd h01 (by decide)

private lemma ex3_cycleLen_eq_two
    (Γ : Equiv.Perm.CycleQuotient (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1))) :
    Equiv.Perm.cycleLen (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)) Γ = 2 := by
  let cπ := cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)
  let Γ₁ := Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) ((0 : Fin 2), (0 : Fin 2))
  let Γ₂ := Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) ((0 : Fin 2), (1 : Fin 2))
  have hne := ex3_cycleQuotient_ne
  have h11 : cπ.SameCycle ((1 : Fin 2), (1 : Fin 2)) (0, 0) :=
    ⟨(1 : ℤ), by decide⟩
  have h10 : cπ.SameCycle ((1 : Fin 2), (0 : Fin 2)) (0, 1) :=
    ⟨(1 : ℤ), by decide⟩
  have hc1 : Equiv.Perm.cycleFinset cπ Γ₁ = {((0 : Fin 2), (0 : Fin 2)), (1, 1)} := by
    ext ⟨a, b⟩
    rw [Equiv.Perm.mem_cycleFinset]
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h.symm hne, by decide⟩
    · exact ⟨fun h ↦ absurd (h.symm.trans (Quotient.sound h10)) hne, by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ Quotient.sound h11⟩
  have hc2 : Equiv.Perm.cycleFinset cπ Γ₂ = {((0 : Fin 2), (1 : Fin 2)), (1, 0)} := by
    ext ⟨a, b⟩
    rw [Equiv.Perm.mem_cycleFinset]
    fin_cases a <;> fin_cases b
    · exact ⟨fun h ↦ absurd h hne, by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ Quotient.sound h10⟩
    · exact ⟨fun h ↦ absurd ((Quotient.sound h11).symm.trans h) hne, by decide⟩
  rcases ex3_cycleQuotient_cases Γ with rfl | rfl
  · rw [Equiv.Perm.cycleLen_def, hc1]; decide
  · rw [Equiv.Perm.cycleLen_def, hc2]; decide

private lemma ex3_friezeBlock_eq
    (E : ↥(Finset.univ : Finset (Equiv.Perm.CycleQuotient
        (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)))) → Fin 2 × Fin 2)
    (i : ℕ) :
    Equiv.Perm.friezeBlock (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)) Finset.univ 2 E i =
      {(cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1) ^ i)
          (E ⟨Quotient.mk _ ((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩),
        (cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1) ^ i)
          (E ⟨Quotient.mk _ ((0 : Fin 2), (1 : Fin 2)), Finset.mem_univ _⟩)} := by
  let cπ := cAction (Fin 2) (Equiv.swap (0 : Fin 2) 1)
  let Γ₁ : Equiv.Perm.CycleQuotient cπ := Quotient.mk _ ((0 : Fin 2), (0 : Fin 2))
  let Γ₂ : Equiv.Perm.CycleQuotient cπ := Quotient.mk _ ((0 : Fin 2), (1 : Fin 2))
  ext p
  rw [Equiv.Perm.friezeBlock_def, Finset.mem_biUnion]
  simp only [Finset.mem_attach, true_and, Subtype.exists, Finset.mem_image, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨Γ, -, q, hq, rfl⟩
    rw [ex3_cycleLen_eq_two] at hq
    obtain rfl : q = 0 := by omega
    rcases ex3_cycleQuotient_cases Γ with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · refine ⟨Γ₁, Finset.mem_univ _, 0, ?_, by dsimp [Γ₁, cπ]; rw [zero_add]⟩
      rw [ex3_cycleLen_eq_two]; decide
    · refine ⟨Γ₂, Finset.mem_univ _, 0, ?_, by dsimp [Γ₂, cπ]; rw [zero_add]⟩
      rw [ex3_cycleLen_eq_two]; decide

/-- **Example 3 (`\label{ex3}`, order `n = 5`, `r = 2`, `k = 2`)**: For the transposition
`π = Equiv.swap 0 1` on `Fin 2`, `cAction (Fin 2) π` has two `2`-cycles and hence `2` friezes of
modulus `d = 2` on `Finset.univ`. The two cross-sections `{(0,0), (0,1)}` and `{(0,0), (1,0)}`
yield `ex3Partition₁` and `ex3Partition₂`, respectively; both present $3$-nilpotent semigroups of
order `5` and rank `2`, both are stabilized by `π`, neither is block-fixed (`¬ IsActSemirigid π _`),
neither is semirigid, and both are omitted from the count of Proposition `\label{the list}`(ii). -/
theorem ex3_orderFive_friezes :
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let cπ := cAction (Fin 2) π
    let Γ₁ := Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) ((0 : Fin 2), (0 : Fin 2))
    let G : Finset (Equiv.Perm.CycleQuotient cπ) := Finset.univ
    let E₁ : G → Fin 2 × Fin 2 := fun Γ ↦ if Γ.1 = Γ₁ then (0, 0) else (0, 1)
    let E₂ : G → Fin 2 × Fin 2 := fun Γ ↦ if Γ.1 = Γ₁ then (0, 0) else (1, 0)
    ∃ (hG : G.Nonempty) (hdiv : ∀ Γ ∈ G, 2 ∣ Equiv.Perm.cycleLen cπ Γ)
      (hE₁ : ∀ Γ : G, Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) (E₁ Γ) = Γ.1)
      (hE₂ : ∀ Γ : G, Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) (E₂ Γ) = Γ.1),
      ex3Partition₁ ≠ ex3Partition₂ ∧
        #ex3Partition₁.parts = 2 ∧
        #ex3Partition₂.parts = 2 ∧
        (IsThreeNilpotent (presentationSemigroup ex3Partition₁) ∧
          Fintype.card (presentationSemigroup ex3Partition₁) = 5) ∧
        (IsThreeNilpotent (presentationSemigroup ex3Partition₂) ∧
          Fintype.card (presentationSemigroup ex3Partition₂) = 5) ∧
        G.card = 2 ∧
        #{F : Finpartition (G.biUnion (Equiv.Perm.cycleFinset cπ)) |
            Equiv.Perm.IsFriezeOf cπ G 2 F} = 2 ∧
        (Equiv.Perm.frieze cπ G hG 2 (by decide) hdiv E₁ hE₁).toPartialFinpartition.ofLE
          (Finset.subset_univ _) = ex3Partition₁ ∧
        (Equiv.Perm.frieze cπ G hG 2 (by decide) hdiv E₂ hE₂).toPartialFinpartition.ofLE
          (Finset.subset_univ _) = ex3Partition₂ ∧
        cAction (Fin 2) π • ex3Partition₁ = ex3Partition₁ ∧
        cAction (Fin 2) π • ex3Partition₂ = ex3Partition₂ ∧
        ¬ IsActSemirigid π ex3Partition₁ ∧
        ¬ IsActSemirigid π ex3Partition₂ ∧
        ¬ IsSemirigidPart ex3Partition₁ ∧
        ¬ IsSemirigidPart ex3Partition₂ ∧
        ¬ IsSemirigid (presentationSemigroup ex3Partition₁) ∧
        ¬ IsSemirigid (presentationSemigroup ex3Partition₂) ∧
        ex3Partition₁ ∉ (Finset.univ.filter fun P ↦ IsActSemirigid π P) ∧
        ex3Partition₂ ∉ (Finset.univ.filter fun P ↦ IsActSemirigid π P) := by
  classical
  dsimp only
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let cπ := cAction (Fin 2) π
  let Γ₁ := Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) ((0 : Fin 2), (0 : Fin 2))
  let G : Finset (Equiv.Perm.CycleQuotient cπ) := Finset.univ
  have hG : G.Nonempty := ⟨Γ₁, Finset.mem_univ _⟩
  have hdiv : ∀ Γ ∈ G, 2 ∣ Equiv.Perm.cycleLen cπ Γ :=
    fun Γ _ ↦ (ex3_cycleLen_eq_two Γ).symm ▸ dvd_refl 2
  let E₁ : G → Fin 2 × Fin 2 := fun Γ ↦ if Γ.1 = Γ₁ then (0, 0) else (0, 1)
  let E₂ : G → Fin 2 × Fin 2 := fun Γ ↦ if Γ.1 = Γ₁ then (0, 0) else (1, 0)
  have hE₁ : ∀ Γ : G, Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) (E₁ Γ) = Γ.1 := fun Γ ↦ by
    dsimp only [E₁]; split_ifs with h
    · exact h.symm
    · rcases ex3_cycleQuotient_cases Γ.1 with h1 | h2
      · exact absurd h1 h
      · exact h2.symm
  have hE₂ : ∀ Γ : G, Quotient.mk (Equiv.Perm.SameCycle.setoid cπ) (E₂ Γ) = Γ.1 := fun Γ ↦ by
    dsimp only [E₂]; split_ifs with h
    · exact h.symm
    · rcases ex3_cycleQuotient_cases Γ.1 with h1 | h2
      · exact absurd h1 h
      · have hsc : cπ.SameCycle ((1 : Fin 2), (0 : Fin 2)) (0, 1) := ⟨(1 : ℤ), by decide⟩
        exact (Quotient.sound hsc).trans h2.symm
  refine ⟨hG, hdiv, hE₁, hE₂, ?_⟩
  have hGcard : G.card = 2 := by
    dsimp only [G, cπ]
    rw [Finset.card_univ, Equiv.Perm.card_cycleQuotient, cAction_def,
      Equiv.Perm.orbitCount_prodCongr_self, beta_swap_finTwo]
  have h12 : ex3Partition₁ ≠ ex3Partition₂ := by
    intro h
    have hp := congrArg PartialFinpartition.parts h
    rw [ex3Partition₁_parts, ex3Partition₂_parts] at hp
    exact absurd hp (by decide)
  have hcard1 : #ex3Partition₁.parts = 2 := by rw [ex3Partition₁_parts]; decide
  have hcard2 : #ex3Partition₂.parts = 2 := by rw [ex3Partition₂_parts]; decide
  have hord1 : IsThreeNilpotent (presentationSemigroup ex3Partition₁) ∧
      Fintype.card (presentationSemigroup ex3Partition₁) = 5 :=
    presentation_order_threeNilpotent_and_card (by decide) ex3Partition₁ hcard1
  have hord2 : IsThreeNilpotent (presentationSemigroup ex3Partition₂) ∧
      Fintype.card (presentationSemigroup ex3Partition₂) = 5 :=
    presentation_order_threeNilpotent_and_card (by decide) ex3Partition₂ hcard2
  have hnf : #{F : Finpartition (G.biUnion (Equiv.Perm.cycleFinset cπ)) |
      Equiv.Perm.IsFriezeOf cπ G 2 F} = 2 := by
    rw [frieze_nchoice cπ G hG (by decide) hdiv, hGcard]; decide
  have hneΓ := ex3_cycleQuotient_ne
  have hsw0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have hsw1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  have hf1_eq :
      (Equiv.Perm.frieze cπ G hG 2 (by decide) hdiv E₁ hE₁).toPartialFinpartition.ofLE
        (Finset.subset_univ _) = ex3Partition₁ := by
    have he1a : E₁ ⟨Quotient.mk _ ((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩ = (0, 0) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have he1b : E₁ ⟨Quotient.mk _ ((0 : Fin 2), (1 : Fin 2)), Finset.mem_univ _⟩ = (0, 1) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hneΓ.symm
    refine PartialFinpartition.ext_parts fun B ↦ ?_
    rw [PartialFinpartition.ofLE_parts, Finpartition.toPartialFinpartition_parts,
      Equiv.Perm.frieze_parts, show Finset.range 2 = {0, 1} by decide, Finset.image_insert,
      Finset.image_singleton, ex3_friezeBlock_eq E₁ 0, ex3_friezeBlock_eq E₁ 1, ex3Partition₁_parts,
      he1a, he1b]
    simp [hsw0, hsw1]
  have hf2_eq :
      (Equiv.Perm.frieze cπ G hG 2 (by decide) hdiv E₂ hE₂).toPartialFinpartition.ofLE
        (Finset.subset_univ _) = ex3Partition₂ := by
    have he2a : E₂ ⟨Quotient.mk _ ((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩ = (0, 0) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have he2b : E₂ ⟨Quotient.mk _ ((0 : Fin 2), (1 : Fin 2)), Finset.mem_univ _⟩ = (1, 0) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hneΓ.symm
    refine PartialFinpartition.ext_parts fun B ↦ ?_
    rw [PartialFinpartition.ofLE_parts, Finpartition.toPartialFinpartition_parts,
      Equiv.Perm.frieze_parts, show Finset.range 2 = {0, 1} by decide, Finset.image_insert,
      Finset.image_singleton, ex3_friezeBlock_eq E₂ 0, ex3_friezeBlock_eq E₂ 1, ex3Partition₂_parts,
      he2a, he2b]
    simp [hsw0, hsw1]
  have hstab1 : cAction (Fin 2) π • ex3Partition₁ = ex3Partition₁ := by
    rw [← hf1_eq]
    exact Equiv.Perm.frieze_stabilized cπ G hG 2 (by decide) hdiv E₁ hE₁
  have hstab2 : cAction (Fin 2) π • ex3Partition₂ = ex3Partition₂ := by
    rw [← hf2_eq]
    exact Equiv.Perm.frieze_stabilized cπ G hG 2 (by decide) hdiv E₂ hE₂
  have hnot_act1 : ¬ IsActSemirigid π ex3Partition₁ := fun h ↦ by
    have hmem := h {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))}
      (by rw [ex3Partition₁_parts]; decide)
    exact absurd hmem (by decide)
  have hnot_act2 : ¬ IsActSemirigid π ex3Partition₂ := fun h ↦ by
    have hmem := h {((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}
      (by rw [ex3Partition₂_parts]; decide)
    exact absurd hmem (by decide)
  have hnot_semi1 : ¬ IsSemirigidPart ex3Partition₁ := fun h ↦ hnot_act1 (h π hstab1)
  have hnot_semi2 : ¬ IsSemirigidPart ex3Partition₂ := fun h ↦ hnot_act2 (h π hstab2)
  refine ⟨h12, hcard1, hcard2, hord1, hord2, hGcard, hnf, hf1_eq, hf2_eq, hstab1, hstab2,
    hnot_act1, hnot_act2, hnot_semi1, hnot_semi2,
    (isSemirigid_presentationSemigroup_iff ex3Partition₁).not.2 hnot_semi1,
    (isSemirigid_presentationSemigroup_iff ex3Partition₂).not.2 hnot_semi2, ?_, ?_⟩
  · rw [Finset.mem_filter]; exact fun h ↦ hnot_act1 h.2
  · rw [Finset.mem_filter]; exact fun h ↦ hnot_act2 h.2

end Example3

end Papers.arxiv_2411_00466

end
