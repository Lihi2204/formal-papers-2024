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

public import Papers.arxiv_2411_00466.OrbitCountingFriezes
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Basic
public import Mathlib.Data.Rat.Floor

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Bounding Isomorphism Counts for 3-Nilpotent Semigroups

Formalization of Section 6 (`Semirigid_rev1.tex`, lines 577–754) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`), under standard Lean axioms.

Main results: exact frieze orbit formulas (`card_orbits_rank_eq`, `tBar_exact_frieze_formula`),
Cartesian-square cycle counts (`cCycle_mem_panel`, `cCycle_panel_count_and_len`,
`betaD_eq_sum`, `beta_eq_sum_gcd`, `beta_le_sq`, `beta_ones`,
`weight_eq_prod_pow_mul_factorial`, `card_perm_partition_eq_div_weight`), Theorem `\label{count}`
bounds (`card_semirigid_rank_stabilized_le_beta_stirling`, `card_semirigid_orbits_rank_le`,
`countUpperBound`, `sBar_le_countUpperBound`, `countUpperBound_le_tBar`,
`ones_term_countUpperBound`, `t_div_factorial_le_countUpperBound`), `1^{μ₁} 2^{μ₂}` correction
formulas (`one_two_correction_formula`, `one_two_correction_k_eq_two`,
`one_two_correction_k_eq_three`), fast evaluation exports (`enumPartitions`,
`stirlingSecond_eq_of_alternating_sum`), Table 3 (`table3_concrete_values`), and Examples
`\label{ex1-red}`–`\label{ex6}`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

/-! ### 1. Exact Frieze Formula for Isomorphism Classes (`\label{exact}`) -/

section ExactOrbitFormula

/-- **Proposition (`\label{exact}`)**: The number of orbits of `Equiv.Perm (Fin r)` acting on
rank-`k` partial partitions of `Fin r × Fin r` equals the Burnside average over `π : Equiv.Perm
(Fin r)` of the frieze sum `∑ G, ∑ d, ∏ B ∈ G.parts, (d B) ^ (#B - 1)` restricted to admissible
moduli satisfying `∑ B ∈ G.parts, d B = k`. -/
theorem card_orbits_rank_eq (r k : ℕ) :
    (Nat.card (Quotient (pOrbitSetoid (Fin r) k)) : ℚ) =
      ∑ π : Equiv.Perm (Fin r), (1 / (r ! : ℚ)) *
        ∑ G : PartialFinpartition
            (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction (Fin r) π))),
          ∑ d ∈ (Finset.univ : Finset
              {d // PartialFinpartition.IsAdmissibleModuli (cAction (Fin r) π) G d}).filter
              (fun d ↦ ∑ B ∈ G.parts, d.1 B = k),
            ∏ B ∈ G.parts, (d.1 B : ℚ) ^ (B.card - 1) := by
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hnat := card_pOrbits_mul_factorial r k
  simp_rw [card_stabilized_cAction_rank_eq] at hnat
  rw [← Finset.mul_sum, one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hfac, mul_comm]
  exact_mod_cast hnat.symm

/-- Exact frieze formula for the total isomorphism-class count `ThreeNilpSemigroup.tBar n`
obtained by summing Proposition `\label{exact}` over all ranks `r ∈ Finset.Icc 1 (n - 2)`. -/
theorem tBar_exact_frieze_formula (n : ℕ) :
    (ThreeNilpSemigroup.tBar n : ℚ) =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        ∑ π : Equiv.Perm (Fin r), (1 / (r ! : ℚ)) *
          ∑ G : PartialFinpartition
              (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction (Fin r) π))),
            ∑ d ∈ (Finset.univ : Finset
                {d // PartialFinpartition.IsAdmissibleModuli (cAction (Fin r) π) G d}).filter
                (fun d ↦ ∑ B ∈ G.parts, d.1 B = n - r - 1),
              ∏ B ∈ G.parts, (d.1 B : ℚ) ^ (B.card - 1) := by
  rw [ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ card_orbits_rank_eq r (n - r - 1)

end ExactOrbitFormula

/-! ### 2. Cartesian-Square Cycle Structure (`\label{key}`) and Partition Invariants -/

section KeyLemmaAndInvariants

/-- **Lemma (`\label{key}`(i))**: Every cycle of `cAction X π` on `X × X` is contained in a
unique panel `cycleFinset π p.1 ×ˢ cycleFinset π p.2` formed by two cycles of `π` on `X`. -/
theorem cCycle_mem_panel {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (Γ : Equiv.Perm.CycleQuotient (cAction X π)) :
    ∃! p : Equiv.Perm.CycleQuotient π × Equiv.Perm.CycleQuotient π,
      Equiv.Perm.cycleFinset (cAction X π) Γ ⊆
        Equiv.Perm.cycleFinset π p.1 ×ˢ Equiv.Perm.cycleFinset π p.2 :=
  Equiv.Perm.prodCongr_self_cycleFinset_subset π Γ

/-- **Lemma (`\label{key}`(ii))**: Each panel `cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂` decomposes
into exactly `Nat.gcd (cycleLen π Γ₁) (cycleLen π Γ₂)` cycles of `cAction X π`, each of length
`Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂)`. -/
theorem cCycle_panel_count_and_len {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (Γ₁ Γ₂ : Equiv.Perm.CycleQuotient π) :
    #{Γ : Equiv.Perm.CycleQuotient (cAction X π) |
        Equiv.Perm.cycleFinset (cAction X π) Γ ⊆
          Equiv.Perm.cycleFinset π Γ₁ ×ˢ Equiv.Perm.cycleFinset π Γ₂} =
      Nat.gcd (Equiv.Perm.cycleLen π Γ₁) (Equiv.Perm.cycleLen π Γ₂) ∧
    (∀ Γ : Equiv.Perm.CycleQuotient (cAction X π),
      Equiv.Perm.cycleFinset (cAction X π) Γ ⊆
        Equiv.Perm.cycleFinset π Γ₁ ×ˢ Equiv.Perm.cycleFinset π Γ₂ →
      Equiv.Perm.cycleLen (cAction X π) Γ =
        Nat.lcm (Equiv.Perm.cycleLen π Γ₁) (Equiv.Perm.cycleLen π Γ₂)) ∧
    (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
        Equiv.Perm.cycleFinset (cAction X π) Γ ⊆
          Equiv.Perm.cycleFinset π Γ₁ ×ˢ Equiv.Perm.cycleFinset π Γ₂).biUnion
        (Equiv.Perm.cycleFinset (cAction X π)) =
      Equiv.Perm.cycleFinset π Γ₁ ×ˢ Equiv.Perm.cycleFinset π Γ₂ := by
  refine ⟨Equiv.Perm.card_cycles_in_panel π Γ₁ Γ₂,
    fun _ hsub ↦ Equiv.Perm.cycleLen_prodCongr_self hsub, Finset.ext fun ⟨x, y⟩ ↦ ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  refine ⟨fun ⟨_, hsub, hxy⟩ ↦ Finset.mem_product.1 (hsub hxy), fun ⟨hx, hy⟩ ↦ ?_⟩
  let Γ : Equiv.Perm.CycleQuotient (cAction X π) := Quotient.mk _ (x, y)
  refine ⟨Γ, ?_, Equiv.Perm.mem_cycleFinset.2 rfl⟩
  obtain ⟨p, hp, _⟩ := cCycle_mem_panel π Γ
  obtain ⟨hx', hy'⟩ := Finset.mem_product.1 (hp (Equiv.Perm.mem_cycleFinset.2 rfl))
  rwa [← (Equiv.Perm.mem_cycleFinset.1 hx').symm.trans (Equiv.Perm.mem_cycleFinset.1 hx),
    ← (Equiv.Perm.mem_cycleFinset.1 hy').symm.trans (Equiv.Perm.mem_cycleFinset.1 hy)]

/-- The number of c-cycles of `cAction X π` whose length is divisible by `d` equals
`π.partition.betaD d`. -/
theorem card_cCycles_dvd_eq_betaD {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (d : ℕ) :
    #{Γ : Equiv.Perm.CycleQuotient (cAction X π) |
        d ∣ Equiv.Perm.cycleLen (cAction X π) Γ} = π.partition.betaD d :=
  Equiv.Perm.card_cycles_dvd_prodCongr_self π d

/-- Double-sum formula for `β_d(π) = ∑_{i, j} [d ∣ lcm(λ_i, λ_j)] gcd(λ_i, λ_j)` over all
ordered pairs of cycles of `π`. -/
theorem betaD_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (d : ℕ) :
    π.partition.betaD d =
      ∑ Γ₁ : Equiv.Perm.CycleQuotient π, ∑ Γ₂ : Equiv.Perm.CycleQuotient π,
        if d ∣ Nat.lcm (Equiv.Perm.cycleLen π Γ₁) (Equiv.Perm.cycleLen π Γ₂) then
          Nat.gcd (Equiv.Perm.cycleLen π Γ₁) (Equiv.Perm.cycleLen π Γ₂) else 0 := by
  rw [Nat.Partition.betaD_def, ← Equiv.Perm.map_cycleLen_eq_parts_partition π]
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

/-- Double-sum formula `β(π) = ∑_{i, j} gcd(λ_i, λ_j)` over all ordered pairs of cycles of
`π`. -/
theorem beta_eq_sum_gcd {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    π.partition.beta =
      ∑ Γ₁ : Equiv.Perm.CycleQuotient π, ∑ Γ₂ : Equiv.Perm.CycleQuotient π,
        Nat.gcd (Equiv.Perm.cycleLen π Γ₁) (Equiv.Perm.cycleLen π Γ₂) := by
  simpa [Nat.Partition.beta_def] using betaD_eq_sum π 1

/-- The total number of c-cycles of `cAction X π` equals `π.partition.beta`. -/
theorem card_cCycles_eq_beta {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    Fintype.card (Equiv.Perm.CycleQuotient (cAction X π)) = π.partition.beta := by
  rw [Equiv.Perm.card_cycleQuotient, cAction_def, Equiv.Perm.orbitCount_prodCongr_self]

/-- Quadratic upper bound `p.beta ≤ r ^ 2` for every partition `p : Nat.Partition r`. -/
theorem beta_le_sq {r : ℕ} (p : Nat.Partition r) : p.beta ≤ r ^ 2 :=
  Nat.Partition.beta_le_sq p

/-- Maximum attainment `(TauCeti.Nat.Partition.ones r).beta = r ^ 2`. -/
theorem beta_ones (r : ℕ) : (TauCeti.Nat.Partition.ones r).beta = r ^ 2 :=
  Nat.Partition.beta_ones r

/-- Explicit cycle-multiplicity formula `w(λ) = (∏ m, m^{μ_m}) * (∏ m, μ_m!)` for the centralizer
weight `Nat.Partition.weight`. -/
theorem weight_eq_prod_pow_mul_factorial {r : ℕ} (p : Nat.Partition r) :
    p.weight =
      (∏ m ∈ p.parts.toFinset, m ^ (p.parts.count m)) *
        ∏ m ∈ p.parts.toFinset, (p.parts.count m)! := by
  rw [Nat.Partition.weight_def]; congr 1; exact Finset.prod_multiset_count p.parts

/-- Cycle-type partition of `π : Equiv.Perm (Fin r)` viewed in `Nat.Partition r` with identical
`parts` multiset. -/
@[expose] def finPermPartition {r : ℕ} (π : Equiv.Perm (Fin r)) : Nat.Partition r where
  parts := π.partition.parts
  parts_pos := π.partition.parts_pos
  parts_sum := by rw [π.partition.parts_sum, Fintype.card_fin]

/-- Definitional parts equality for `finPermPartition`. -/
@[simp]
theorem finPermPartition_parts {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (finPermPartition π).parts = π.partition.parts := rfl

/-- Conjugacy-class size formula: the number of permutations `σ : Equiv.Perm (Fin r)` with
cycle-type partition `p : Nat.Partition r` equals `r ! / p.weight`. -/
theorem card_perm_partition_eq_div_weight {r : ℕ} (p : Nat.Partition r) :
    #{σ : Equiv.Perm (Fin r) | finPermPartition σ = p} = r ! / p.weight := by
  rw [Finset.filter_congr (q := fun σ : Equiv.Perm (Fin r) ↦ σ.partition.parts = p.parts)
    fun _ _ ↦ ⟨fun h ↦ congrArg Nat.Partition.parts h, fun h ↦ Nat.Partition.ext h⟩]
  exact Equiv.Perm.card_filter_partition_eq p

/-- Re-indexing a conjugacy-class-invariant average over `Equiv.Perm (Fin r)` into a weighted
sum over `Nat.Partition r`. -/
theorem sum_perm_partition_div_factorial {r : ℕ} (f : Nat.Partition r → ℚ) :
    (∑ π : Equiv.Perm (Fin r), f (finPermPartition π)) / (r ! : ℚ) =
      ∑ p : Nat.Partition r, f p / (p.weight : ℚ) := by
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin r))) finPermPartition]
  have hterm (p : Nat.Partition r) :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) ↦ finPermPartition π = p),
        f (finPermPartition π)) = (r ! : ℚ) * (f p / (p.weight : ℚ)) := by
    have hw : ((r ! / p.weight : ℕ) : ℚ) = (r ! : ℚ) / (p.weight : ℚ) :=
      eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.weight_pos.ne')
        (by exact_mod_cast Nat.div_mul_cancel p.weight_dvd_factorial)
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2], Finset.sum_const,
      nsmul_eq_mul, card_perm_partition_eq_div_weight p, hw]; ring
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.mul_sum, mul_div_cancel_left₀ _ hfac]

end KeyLemmaAndInvariants

/-! ### 3. Semirigid Upper Bound (`\label{tech}`, `\label{upbd}`) and Theorem `\label{count}` -/

section BoundsAndTheoremCount

/-- **Lemma (`\label{tech}`)**: The number of rank-`k` semirigid partial partitions of `X × X`
stabilized by `π` is bounded above by `(π.partition.beta + 1).stirlingSecond (k + 1)`. -/
theorem card_semirigid_rank_stabilized_le_beta_stirling {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ cAction X π • P = P ∧ #P.parts = k} ≤
      (π.partition.beta + 1).stirlingSecond (k + 1) :=
  card_semirigid_rank_stabilized_le_stirlingSecond π k

/-- Burnside orbit-counting formula on the subact of semirigid rank-`k` partial partitions of
`Fin r × Fin r`. -/
theorem card_semirigid_pOrbits_mul_factorial (r k : ℕ) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // IsSemirigidOrbit q} * r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          IsSemirigidPart P ∧ cAction (Fin r) π • P = P ∧ #P.parts = k} := by
  classical
  let instMA : MulAction (Equiv.Perm (Fin r)) (PartialFinpartition
      (Finset.univ : Finset (Fin r × Fin r))) := MulAction.compHom _ (cAction (Fin r))
  let S : SubMulAction (Equiv.Perm (Fin r))
      (PartialFinpartition (Finset.univ : Finset (Fin r × Fin r))) :=
    ⟨{P | IsSemirigidPart P ∧ #P.parts = k}, fun π P hP ↦
      ⟨(isSemirigidPart_smul π P).2 hP.1, (smul_cAction_card_parts π P).trans hP.2⟩⟩
  have hburn : (∑ π : Equiv.Perm (Fin r), Nat.card (MulAction.fixedBy (↥S) π)) =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (↥S)) * r ! := by
    have hcard : Nat.card (Equiv.Perm (Fin r)) = r ! := by simp [Fintype.card_perm]
    simpa only [Fintype.card_eq_nat_card, hcard] using
      MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin r)) (↥S)
  have hinv {π : Equiv.Perm (Fin r)} {P₁ P₂ : PartialFinpartition
      (Finset.univ : Finset (Fin r × Fin r))} (h : cAction (Fin r) π • P₂ = P₁) :
      cAction (Fin r) π⁻¹ • P₁ = P₂ := by
    rw [← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  let eQuot : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (↥S) ≃
      {q : Quotient (pOrbitSetoid (Fin r) k) // IsSemirigidOrbit q} :=
    ⟨fun q ↦ Quotient.liftOn q (fun P ↦ ⟨Quotient.mk (pOrbitSetoid (Fin r) k) ⟨P.1, P.2.2⟩,
        (isSemirigidOrbit_mk ⟨P.1, P.2.2⟩).2 P.2.1⟩) fun _ _ h ↦ Subtype.ext (Quotient.sound <|
        let ⟨π, hπ⟩ := MulAction.orbitRel_apply.1 h; ⟨π⁻¹, hinv (congrArg Subtype.val hπ)⟩),
     fun q ↦ Quotient.mk _ ⟨q.1.out.1,
       (isSemirigidOrbit_mk q.1.out).1 ((Quotient.out_eq q.1).symm ▸ q.2), q.1.out.2⟩,
     fun q ↦ Quotient.inductionOn q fun P ↦ Quotient.sound <| by
       obtain ⟨π, hπ⟩ := quotient_pOrbitSetoid_mk_eq_iff.1
         (Quotient.out_eq (Quotient.mk (pOrbitSetoid (Fin r) k) ⟨P.1, P.2.2⟩))
       exact MulAction.mem_orbit_iff.2 ⟨π⁻¹, Subtype.ext (hinv hπ)⟩,
     fun q ↦ Subtype.ext (Quotient.out_eq q.1)⟩
  rw [← Nat.card_congr eQuot, ← hburn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let e : MulAction.fixedBy (↥S) π ≃
      {P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) //
        IsSemirigidPart P ∧ cAction (Fin r) π • P = P ∧ #P.parts = k} :=
    ⟨fun P ↦ ⟨P.1.1, P.1.2.1, congrArg Subtype.val (MulAction.mem_fixedBy.1 P.2), P.1.2.2⟩,
     fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.2⟩, MulAction.mem_fixedBy.2 (Subtype.ext P.2.2.1)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Proposition (`\label{upbd}`)**: The number of p-action orbits on semirigid rank-`k` partial
partitions of `Fin r × Fin r` is bounded above by
`(∑ π : Equiv.Perm (Fin r), ((π.partition.beta + 1).stirlingSecond (k + 1) : ℚ)) / (r ! : ℚ)`. -/
theorem card_semirigid_orbits_rank_le (r k : ℕ) :
    (Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // IsSemirigidOrbit q} : ℚ) ≤
      (∑ π : Equiv.Perm (Fin r), ((π.partition.beta + 1).stirlingSecond (k + 1) : ℚ)) /
        (r ! : ℚ) := by
  refine (le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r))).2 ?_
  exact_mod_cast (card_semirigid_pOrbits_mul_factorial r k).symm ▸
    Finset.sum_le_sum fun π _ ↦ card_semirigid_rank_stabilized_le_beta_stirling π k

/-- Dual lower bound on all p-action orbits of rank `k` via block-fixed partial partitions. -/
theorem card_orbits_rank_ge (r k : ℕ) :
    (∑ π : Equiv.Perm (Fin r), ((π.partition.beta + 1).stirlingSecond (k + 1) : ℚ)) /
        (r ! : ℚ) ≤
      (Nat.card (Quotient (pOrbitSetoid (Fin r) k)) : ℚ) := by
  refine (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r))).2 ?_
  exact_mod_cast (by
    rw [card_pOrbits_mul_factorial]; refine Finset.sum_le_sum fun π _ ↦ ?_
    rw [← card_actSemirigid_rank_eq_stirlingSecond π k]
    exact Finset.card_le_card fun P hP ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact ⟨hP.1.smul_eq, hP.2⟩ :
    ∑ π : Equiv.Perm (Fin r), (π.partition.beta + 1).stirlingSecond (k + 1) ≤
      Nat.card (Quotient (pOrbitSetoid (Fin r) k)) * r !)

/-- The rational bounding sum of Theorem `\label{count}`:
`∑ r ∈ Finset.Icc 1 (n - 2), ∑ p : Nat.Partition r, ((p.beta + 1).stirlingSecond (n - r) : ℚ) /
(p.weight : ℚ)`. -/
@[expose] def countUpperBound (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (n - 2),
    ∑ p : Nat.Partition r, ((p.beta + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ)

/-- Definitional unfolding of `countUpperBound`. -/
theorem countUpperBound_def (n : ℕ) :
    countUpperBound n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        ∑ p : Nat.Partition r, ((p.beta + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ) := rfl

private lemma inner_countUpperBound_eq_perm_avg {n r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 2)) :
    (∑ p : Nat.Partition r, ((p.beta + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ)) =
      (∑ π : Equiv.Perm (Fin r),
        ((π.partition.beta + 1).stirlingSecond (n - r - 1 + 1) : ℚ)) / (r ! : ℚ) := by
  obtain ⟨_, _⟩ := Finset.mem_Icc.1 hr
  rw [← sum_perm_partition_div_factorial
    (fun p : Nat.Partition r ↦ ((p.beta + 1).stirlingSecond (n - r) : ℚ)),
    show n - r - 1 + 1 = n - r by omega]; rfl

/-- **Theorem (`\label{count}`, upper bound)**: The number `ThreeNilpSemigroup.sBar n` of
non-isomorphic semirigid $3$-nilpotent semigroups of order `n` is bounded above by
`countUpperBound n`. -/
theorem sBar_le_countUpperBound (n : ℕ) :
    (ThreeNilpSemigroup.sBar n : ℚ) ≤ countUpperBound n := by
  rw [ThreeNilpSemigroup.sBar_eq_sum, Nat.cast_sum, countUpperBound_def]
  exact Finset.sum_le_sum fun r hr ↦
    (inner_countUpperBound_eq_perm_avg hr).symm ▸ card_semirigid_orbits_rank_le r (n - r - 1)

/-- **Theorem (`\label{count}`, lower bound)**: `countUpperBound n` is a lower bound for the
total number `ThreeNilpSemigroup.tBar n` of non-isomorphic $3$-nilpotent semigroups of order
`n`. -/
theorem countUpperBound_le_tBar (n : ℕ) :
    countUpperBound n ≤ (ThreeNilpSemigroup.tBar n : ℚ) := by
  rw [ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum, countUpperBound_def]
  exact Finset.sum_le_sum fun r hr ↦
    (inner_countUpperBound_eq_perm_avg hr).symm ▸ card_orbits_rank_ge r (n - r - 1)

/-- **Theorem (`\label{count}`)**: `sBar n ≤ countUpperBound n ≤ tBar n` in `ℚ`. -/
theorem sBar_le_countUpperBound_le_tBar (n : ℕ) :
    (ThreeNilpSemigroup.sBar n : ℚ) ≤ countUpperBound n ∧
      countUpperBound n ≤ (ThreeNilpSemigroup.tBar n : ℚ) :=
  ⟨sBar_le_countUpperBound n, countUpperBound_le_tBar n⟩

/-- Refined integer floor upper bound `sBar n ≤ Nat.floor (countUpperBound n)`
(`Semirigid_rev1.tex`, lines 644–645). -/
theorem sBar_le_floor_countUpperBound (n : ℕ) :
    ThreeNilpSemigroup.sBar n ≤ Nat.floor (countUpperBound n) :=
  Nat.le_floor (sBar_le_countUpperBound n)

/-- Refined integer ceiling lower bound `Nat.ceil (countUpperBound n) ≤ tBar n`. -/
theorem ceil_countUpperBound_le_tBar (n : ℕ) :
    Nat.ceil (countUpperBound n) ≤ ThreeNilpSemigroup.tBar n :=
  Nat.ceil_le.2 (countUpperBound_le_tBar n)

/-- The weight of the finest partition `1^r` equals `r !`. -/
@[simp]
theorem ones_weight_eq_factorial (r : ℕ) : (TauCeti.Nat.Partition.ones r).weight = r ! := by
  rw [Nat.Partition.weight_def, TauCeti.Nat.Partition.ones_parts, Multiset.prod_replicate,
    one_pow, one_mul, Finset.prod_subset (s₂ := ({1} : Finset ℕ))
      (fun m hm ↦ Finset.mem_singleton.2
        (Multiset.mem_replicate.1 (Multiset.mem_toFinset.1 hm)).2)
      fun m _ hm ↦ by simp [Multiset.count_eq_zero.2 fun h ↦ hm (Multiset.mem_toFinset.2 h)]]
  simp [Multiset.count_replicate]

/-- The `1^r` summand in `countUpperBound n` equals `((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) /
(r ! : ℚ)`. -/
theorem ones_term_countUpperBound (n r : ℕ) :
    (((TauCeti.Nat.Partition.ones r).beta + 1).stirlingSecond (n - r) : ℚ) /
        ((TauCeti.Nat.Partition.ones r).weight : ℚ) =
      ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) / (r ! : ℚ) := by
  rw [beta_ones, ones_weight_eq_factorial]

/-- Comparison with Corollary `\label{tn/n!}` (`Semirigid_rev1.tex`, line 714):
`t n / n ! ≤ countUpperBound n`. -/
theorem t_div_factorial_le_countUpperBound (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℚ) / (n ! : ℚ) ≤ countUpperBound n := by
  rw [t_div_factorial_eq_sum, countUpperBound_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← ones_term_countUpperBound n r]
  exact Finset.single_le_sum
    (f := fun p : Nat.Partition r ↦ ((p.beta + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ))
    (fun p _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.mem_univ (TauCeti.Nat.Partition.ones r))

end BoundsAndTheoremCount

/-! ### 4. Cycle Type `1^{μ₁} 2^{μ₂}` and Correction Formulas -/

section OneTwoCorrection

/-- The partition `1^{μ₁} 2^{μ₂}` of `μ₁ + 2 * μ₂`. -/
@[expose] def oneTwoPartition (μ₁ μ₂ : ℕ) : Nat.Partition (μ₁ + 2 * μ₂) where
  parts := Multiset.replicate μ₁ 1 + Multiset.replicate μ₂ 2
  parts_pos {a} ha := (Multiset.mem_add.1 ha).elim
    (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; decide)
    (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; decide)
  parts_sum := by simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Definitional parts multiset of `oneTwoPartition`. -/
@[simp]
theorem oneTwoPartition_parts (μ₁ μ₂ : ℕ) :
    (oneTwoPartition μ₁ μ₂).parts = Multiset.replicate μ₁ 1 + Multiset.replicate μ₂ 2 := rfl

private lemma multiset_double_sum_add_replicate {a b : ℕ} (μ₁ μ₂ : ℕ) (g : ℕ → ℕ → ℕ) :
    (((Multiset.replicate μ₁ a + Multiset.replicate μ₂ b).map fun x ↦
      ((Multiset.replicate μ₁ a + Multiset.replicate μ₂ b).map fun y ↦ g x y).sum).sum) =
      μ₁ * (μ₁ * g a a + μ₂ * g a b) + μ₂ * (μ₁ * g b a + μ₂ * g b b) := by
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul]

/-- Explicit `β₁` invariant for cycle type `1^{μ₁} 2^{μ₂}`:
`β(1^{μ₁} 2^{μ₂}) = (μ₁ + μ₂) ^ 2 + μ₂ ^ 2`. -/
theorem beta_one_two_type (μ₁ μ₂ : ℕ) :
    (oneTwoPartition μ₁ μ₂).beta = (μ₁ + μ₂) ^ 2 + μ₂ ^ 2 := by
  rw [Nat.Partition.beta_eq_sum, oneTwoPartition_parts,
    multiset_double_sum_add_replicate (g := Nat.gcd), show Nat.gcd 1 1 = 1 from rfl,
    show Nat.gcd 1 2 = 1 from rfl, show Nat.gcd 2 1 = 1 from rfl, show Nat.gcd 2 2 = 2 from rfl]
  ring

/-- Explicit `β₂` invariant for cycle type `1^{μ₁} 2^{μ₂}`:
`β₂(1^{μ₁} 2^{μ₂}) = 2 * μ₂ * (μ₁ + μ₂)`. -/
theorem betaD_two_one_two_type (μ₁ μ₂ : ℕ) :
    (oneTwoPartition μ₁ μ₂).betaD 2 = 2 * μ₂ * (μ₁ + μ₂) := by
  rw [Nat.Partition.betaD_def, oneTwoPartition_parts,
    multiset_double_sum_add_replicate (g := fun x y ↦ if 2 ∣ Nat.lcm x y then Nat.gcd x y else 0),
    show (if 2 ∣ Nat.lcm 1 1 then Nat.gcd 1 1 else 0) = 0 by decide,
    show (if 2 ∣ Nat.lcm 1 2 then Nat.gcd 1 2 else 0) = 1 by decide,
    show (if 2 ∣ Nat.lcm 2 1 then Nat.gcd 2 1 else 0) = 1 by decide,
    show (if 2 ∣ Nat.lcm 2 2 then Nat.gcd 2 2 else 0) = 2 by decide]
  ring

/-- Difference `β₁ - β₂ = μ₁ ^ 2` for cycle type `1^{μ₁} 2^{μ₂}`. -/
theorem beta_sub_betaD_two_one_two_type (μ₁ μ₂ : ℕ) :
    (oneTwoPartition μ₁ μ₂).beta - (oneTwoPartition μ₁ μ₂).betaD 2 = μ₁ ^ 2 := by
  rw [beta_one_two_type, betaD_two_one_two_type]
  have : (μ₁ + μ₂) ^ 2 + μ₂ ^ 2 = 2 * μ₂ * (μ₁ + μ₂) + μ₁ ^ 2 := by ring
  omega

/-- Centralizer weight `w(1^{μ₁} 2^{μ₂}) = 2 ^ μ₂ * μ₁ ! * μ₂ !`. -/
theorem weight_one_two_type (μ₁ μ₂ : ℕ) :
    (oneTwoPartition μ₁ μ₂).weight = 2 ^ μ₂ * μ₁ ! * μ₂ ! := by
  rw [Nat.Partition.weight_def, oneTwoPartition_parts, Multiset.prod_add,
    Multiset.prod_replicate, Multiset.prod_replicate, one_pow, one_mul,
    Finset.prod_subset (s₂ := ({1, 2} : Finset ℕ)) (fun m hm ↦ by
        rcases Multiset.mem_add.1 (Multiset.mem_toFinset.1 hm) with h | h <;>
          simp [Multiset.eq_of_mem_replicate h])
      fun m _ hm ↦ by simp [Multiset.count_eq_zero.2 fun h ↦ hm (Multiset.mem_toFinset.2 h)],
    Finset.prod_pair (by decide)]
  simp [Multiset.count_add, Multiset.count_replicate, mul_assoc]

private lemma sum_d_eq_of_forall_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) (k : ℕ) :
    (∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)),
      ∑ d ∈ (Finset.univ : Finset
          {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ∀ B ∈ G.parts, d.1 B = 1),
        ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)) =
      (TauCeti.orbitCount σ + 1).stirlingSecond (k + 1) := by
  classical
  rw [← Equiv.Perm.card_cycleQuotient σ, ← Finset.card_univ,
    ← PartialFinpartition.card_filter_card_parts_eq
      (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)) k]
  have hterm (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) :
      (∑ d ∈ (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ∀ B ∈ G.parts, d.1 B = 1),
        ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)) = if #G.parts = k then 1 else 0 := by
    split_ifs with hG
    · let d₀ : {d // PartialFinpartition.IsAdmissibleModuli σ G d} :=
        ⟨fun B ↦ if B ∈ G.parts then 1 else 0, ⟨fun _ h ↦ by simp [h], fun _ h ↦ by simp [h]⟩⟩
      have hsing : ((Finset.univ : Finset
          {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ∀ B ∈ G.parts, d.1 B = 1)) = {d₀} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hd1⟩ ↦ Subtype.ext (funext fun B ↦ ?_),
          fun h ↦ h ▸ ⟨by simp [d₀, Finset.sum_ite_mem, hG], fun B hB ↦ by simp [d₀, hB]⟩⟩
        by_cases hB : B ∈ G.parts <;> [simp [d₀, hB, hd1 B hB]; simp [d₀, hB, d.2.2 B hB]]
      rw [hsing, Finset.sum_singleton]
      exact Finset.prod_eq_one fun B hB ↦ by simp [d₀, hB]
    · refine Finset.sum_eq_zero fun d hd ↦ False.elim ?_
      obtain ⟨hsum, hd1⟩ := (Finset.mem_filter.1 hd).2
      have := Finset.sum_congr rfl hd1; simp at this; exact hG (this.symm.trans hsum)
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]

/-- Exact split of `σ`-stabilized rank-`k` partial partitions into block-fixed partitions and
non-block-fixed partitions (`¬ P.IsBlockFixed σ`). -/
theorem card_stabilized_eq_stirling_add_nonBlockFixed {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | σ • P = P ∧ #P.parts = k} =
      (TauCeti.orbitCount σ + 1).stirlingSecond (k + 1) +
        #{P : PartialFinpartition (Finset.univ : Finset Y) |
          σ • P = P ∧ #P.parts = k ∧ ¬ P.IsBlockFixed σ} := by
  classical
  have hsp := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset Y) ↦
      σ • P = P ∧ #P.parts = k) (p := fun P ↦ P.IsBlockFixed σ)
  simp only [Finset.filter_filter] at hsp
  rw [show #{P : PartialFinpartition (Finset.univ : Finset Y) |
      (σ • P = P ∧ #P.parts = k) ∧ P.IsBlockFixed σ} =
      (TauCeti.orbitCount σ + 1).stirlingSecond (k + 1) from by
    rw [← PartialFinpartition.card_filter_isBlockFixed_card_parts_eq σ k]; congr 1; ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.smul_eq, h.2⟩, h.1⟩⟩] at hsp
  simpa only [and_assoc] using hsp.symm

/-- Exact frieze sum formula for non-block-fixed `σ`-stabilized rank-`k` partial partitions
(`¬ P.IsBlockFixed σ`). -/
theorem card_stabilized_nonBlockFixed_eq_friezeSum {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) |
        σ • P = P ∧ #P.parts = k ∧ ¬ P.IsBlockFixed σ} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)),
        ∑ d ∈ (Finset.univ : Finset
            {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
            (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ∃ B ∈ G.parts, 2 ≤ d.1 B),
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) := by
  classical
  have htot := PartialFinpartition.card_filter_smul_eq_and_card_parts_eq σ k
  rw [card_stabilized_eq_stirling_add_nonBlockFixed, ← sum_d_eq_of_forall_one σ k] at htot
  have hsp (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) :=
    (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
        (fun d ↦ ∑ B ∈ G.parts, d.1 B = k)) (fun d ↦ ∀ B ∈ G.parts, d.1 B = 1)
      (fun d ↦ ∏ B ∈ G.parts, d.1 B ^ (B.card - 1))).symm
  simp only [Finset.filter_filter] at hsp
  have hc (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) :
      ((Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ¬ ∀ B ∈ G.parts, d.1 B = 1)) =
        (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧ ∃ B ∈ G.parts, 2 ≤ d.1 B) :=
    Finset.filter_congr fun d _ ↦ and_congr_right fun _ ↦ by
      rw [not_forall]; exact exists_congr fun B ↦
        ⟨fun h ↦ let ⟨hB, _⟩ := Classical.not_imp.1 h; ⟨hB, by have := (d.2.1 B hB).1; omega⟩,
         fun ⟨hB, h2⟩ h' ↦ by have := h' hB; omega⟩
  simp_rw [hc] at hsp
  rw [Finset.sum_congr rfl fun G _ ↦ hsp G, Finset.sum_add_distrib] at htot; omega

private lemma partialFinpartition_heq_of_eq {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset α} (hs : s₁ = s₂) {P₁ : PartialFinpartition s₁} {P₂ : PartialFinpartition s₂}
    (hp : P₁.parts = P₂.parts) : P₁ ≍ P₂ := by
  subst hs; exact heq_of_eq (PartialFinpartition.ext_parts fun _ ↦ by rw [hp])

private def eraseBlock {α : Type*} [DecidableEq α] {s : Finset α}
    (P : PartialFinpartition s) (B : Finset α) (hB : B ∈ P.parts) :
    PartialFinpartition (s \ B) where
  parts := P.parts.erase B
  supIndep := P.supIndep.subset (Finset.erase_subset B P.parts)
  sup_le := Finset.sup_le fun _ hA ↦ Finset.subset_sdiff.2
    ⟨P.le (Finset.mem_erase.1 hA).2,
      P.disjoint (Finset.mem_erase.1 hA).2 hB (Finset.mem_erase.1 hA).1⟩
  bot_notMem := fun h ↦ P.bot_notMem (Finset.mem_of_mem_erase h)

private def insertBlock {α : Type*} [DecidableEq α] {s B : Finset α}
    (hB : B ⊆ s) (hBne : B.Nonempty) (Q : PartialFinpartition (s \ B)) :
    PartialFinpartition s where
  parts := insert B Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨Q.disjoint, fun A hA _ ↦ Finset.disjoint_left.2 fun x hxB hxA ↦
      (Finset.mem_sdiff.1 (Q.le (Finset.mem_coe.1 hA) hxA)).2 hxB⟩
  sup_le := Finset.sup_le fun _ hA ↦
    (Finset.mem_insert.1 hA).elim (fun h ↦ h ▸ hB) fun h ↦ (Q.le h).trans Finset.sdiff_subset
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_insert]
    rintro (rfl | h) <;> [exact hBne.ne_empty rfl; exact Q.bot_notMem h]

/-- Exact count of all frieze data `(G, d)` of total rank `k` having a single block `B₀` of
modulus `m ≥ 2` and all remaining blocks of modulus `1`:
`∑ t ∈ Icc 1 (#C_m), (#C_m).choose t * m ^ (t - 1) * (orbitCount σ - t + 1).stirlingSecond
(k - m + 1)`, where `C_m` is the finset of `σ`-cycles with length divisible by `m`. -/
theorem card_singleHighFrieze_sum_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) :
    (∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)),
      ∑ d ∈ (Finset.univ : Finset
          {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧
            ∃ B₀ ∈ G.parts, d.1 B₀ = m ∧ ∀ B ∈ G.parts, B ≠ B₀ → d.1 B = 1),
        ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)) =
      ∑ t ∈ Finset.Icc 1 #{Γ : Equiv.Perm.CycleQuotient σ | m ∣ Equiv.Perm.cycleLen σ Γ},
        (#{Γ : Equiv.Perm.CycleQuotient σ | m ∣ Equiv.Perm.cycleLen σ Γ}).choose t *
          m ^ (t - 1) * (TauCeti.orbitCount σ - t + 1).stirlingSecond (k - m + 1) := by
  classical
  let Cm := (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)).filter
    fun Γ ↦ m ∣ Equiv.Perm.cycleLen σ Γ
  let B0Set := Cm.powerset.filter Finset.Nonempty
  let pred (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)))
      (d : {d // PartialFinpartition.IsAdmissibleModuli σ G d}) : Prop :=
    ∑ B ∈ G.parts, d.1 B = k ∧ ∃ B₀ ∈ G.parts, d.1 B₀ = m ∧ ∀ B ∈ G.parts, B ≠ B₀ → d.1 B = 1
  let lhsDom := (Finset.univ : Finset
      (PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ)))).sigma
      fun G ↦ (Finset.univ : Finset
        {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter (pred G)
  let rhsDom := B0Set.sigma fun B₀ ↦ (Finset.univ : Finset
    (PartialFinpartition (Finset.univ \ B₀))).filter fun G' ↦ #G'.parts = k - m
  have hrhs_eq : ∑ p ∈ rhsDom, m ^ (p.1.card - 1) =
      ∑ t ∈ Finset.Icc 1 Cm.card, Cm.card.choose t * m ^ (t - 1) *
        (TauCeti.orbitCount σ - t + 1).stirlingSecond (k - m + 1) := by
    have hfib (B₀ : Finset (Equiv.Perm.CycleQuotient σ)) (_ : B₀ ∈ B0Set) :
        (∑ _G' ∈ (Finset.univ : Finset (PartialFinpartition (Finset.univ \ B₀))).filter
            (fun G' ↦ #G'.parts = k - m), m ^ (B₀.card - 1)) =
          m ^ (B₀.card - 1) *
            (TauCeti.orbitCount σ - B₀.card + 1).stirlingSecond (k - m + 1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, PartialFinpartition.card_filter_card_parts_eq,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Equiv.Perm.card_cycleQuotient]
    rw [Finset.sum_sigma, Finset.sum_congr rfl hfib,
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 Cm.card)
        (f := fun B₀ ↦ m ^ (B₀.card - 1) *
          (TauCeti.orbitCount σ - B₀.card + 1).stirlingSecond (k - m + 1))
        fun B₀ hB₀ ↦ Finset.mem_Icc.2 ⟨Finset.card_pos.2 (Finset.mem_filter.1 hB₀).2,
          Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hB₀).1)⟩]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hflt : B0Set.filter (fun B₀ ↦ B₀.card = t) = Cm.powersetCard t := by
      ext B₀; simp only [B0Set, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨h.1, hc⟩,
        fun ⟨h, hc⟩ ↦ ⟨⟨h, Finset.card_pos.1 (by have := (Finset.mem_Icc.1 ht).1; omega)⟩, hc⟩⟩
    rw [Finset.sum_congr rfl (fun B₀ hB₀ ↦ by rw [(Finset.mem_filter.1 hB₀).2]), hflt,
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]; ring
  rw [(Finset.sum_sigma (s := Finset.univ)
    (t := fun G ↦ (Finset.univ : Finset
      {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter (pred G))
    (f := fun p ↦ ∏ B ∈ p.1.parts, p.2.1 B ^ (B.card - 1))).symm, ← hrhs_eq]
  refine Finset.sum_bij (s := lhsDom) (t := rhsDom)
    (fun p hp ↦ let hEx := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2.2
      ⟨hEx.choose, eraseBlock p.1 hEx.choose hEx.choose_spec.1⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hsum, hEx⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    obtain ⟨hB₀_mem, hB₀_m, hrest⟩ := hEx.choose_spec
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun Γ hΓ ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hB₀_m ▸ (p.2.2.1 hEx.choose hB₀_mem).2 Γ hΓ⟩,
      p.1.nonempty_of_mem_parts hB₀_mem⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have hsum_er : ∑ B ∈ p.1.parts.erase hEx.choose, p.2.1 B = #(p.1.parts.erase hEx.choose) := by
      rw [Finset.sum_congr rfl fun B hB ↦
        hrest B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.1 hB).1]; simp
    have := Finset.add_sum_erase p.1.parts p.2.1 hB₀_mem
    change #(p.1.parts.erase hEx.choose) = k - m; omega
  · have hEx₁ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₁).2).2.2
    have hEx₂ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).2.2
    have hB₁₂ : hEx₁.choose = hEx₂.choose := congrArg Sigma.fst heq
    have hG_er : p₁.1.parts.erase hEx₁.choose = p₂.1.parts.erase hEx₂.choose := by
      simpa [eraseBlock] using congrArg
        (fun x : (B₀ : _) × PartialFinpartition (Finset.univ \ B₀) ↦ x.2.parts) heq
    have hG_eq : p₁.1 = p₂.1 := PartialFinpartition.ext_parts fun B ↦ by
      rw [← Finset.insert_erase hEx₁.choose_spec.1, ← Finset.insert_erase hEx₂.choose_spec.1,
        hG_er, hB₁₂]
    have hd_eq : p₁.2.1 = p₂.2.1 := funext fun B ↦ by
      by_cases hB : B ∈ p₁.1.parts
      · by_cases hBB₁ : B = hEx₁.choose
        · rw [hBB₁, hEx₁.choose_spec.2.1, hB₁₂, hEx₂.choose_spec.2.1]
        · exact (hEx₁.choose_spec.2.2 B hB hBB₁).trans
            (hEx₂.choose_spec.2.2 B (hG_eq ▸ hB) fun h ↦ hBB₁ (h.trans hB₁₂.symm)).symm
      · rw [p₁.2.2.2 B hB, p₂.2.2.2 B (hG_eq ▸ hB)]
    cases p₁; cases p₂; dsimp only at hG_eq hd_eq; subst hG_eq; congr 1; exact Subtype.ext hd_eq
  · obtain ⟨hB₀_mem, hG'⟩ := Finset.mem_sigma.1 hq
    obtain ⟨hB₀_sub, hB₀_ne⟩ := Finset.mem_filter.1 hB₀_mem
    have hB₀_notMem : q.1 ∉ q.2.parts := fun hm ↦
      let ⟨x, hx⟩ := hB₀_ne; (Finset.mem_sdiff.1 (q.2.le hm hx)).2 hx
    let G := insertBlock (Finset.subset_univ q.1) hB₀_ne q.2
    let dFun : Finset _ → ℕ := fun B ↦ if B = q.1 then m else if B ∈ q.2.parts then 1 else 0
    let d : {d // PartialFinpartition.IsAdmissibleModuli σ G d} := ⟨dFun,
      ⟨fun B hB ↦ by
        dsimp [dFun]; split_ifs with h1 h2
        · exact ⟨by omega, fun Γ hΓ ↦
            (Finset.mem_filter.1 (Finset.mem_powerset.1 hB₀_sub (h1 ▸ hΓ))).2⟩
        · exact ⟨Nat.one_pos, fun _ _ ↦ one_dvd _⟩
        · exact ((Finset.mem_insert.1 hB).elim h1 h2).elim,
       fun B hB ↦ by
         dsimp [dFun]; split_ifs with h1 h2 <;>
           [exact absurd (h1 ▸ Finset.mem_insert_self _ _) hB;
            exact absurd (Finset.mem_insert_of_mem h2) hB; rfl]⟩⟩
    have hd_mem : d ∈ (Finset.univ : Finset
        {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter (pred G) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        change ∑ B ∈ insert q.1 q.2.parts, dFun B = k
        rw [Finset.sum_insert hB₀_notMem, Finset.sum_congr rfl (g := fun _ ↦ 1) fun B hB ↦ by
            simp [dFun, hB, show B ≠ q.1 from fun h ↦ hB₀_notMem (h ▸ hB)],
          Finset.sum_const, smul_eq_mul, mul_one]
        have := (Finset.mem_filter.1 hG').2; simp [dFun]; omega,
        ⟨q.1, Finset.mem_insert_self _ _, by simp [d, dFun], fun B hB hne ↦ by
          simp [d, dFun, hne, (Finset.mem_insert.1 hB).resolve_left hne]⟩⟩
    refine ⟨⟨G, d⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hd_mem⟩, ?_⟩
    have hEx' := (Finset.mem_filter.1 hd_mem).2.2
    have hB_eq : hEx'.choose = q.1 := by_contra fun hne ↦ by
      have h1 : dFun hEx'.choose = m := hEx'.choose_spec.2.1
      simp [dFun, hne, (Finset.mem_insert.1 hEx'.choose_spec.1).resolve_left hne] at h1; omega
    exact Sigma.ext hB_eq (partialFinpartition_heq_of_eq (congrArg (Finset.univ \ ·) hB_eq) (by
      change (insert q.1 q.2.parts).erase hEx'.choose = q.2.parts
      rw [hB_eq, Finset.erase_insert hB₀_notMem]))
  · have hEx := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2.2
    rw [← Finset.mul_prod_erase p.1.parts (fun B ↦ p.2.1 B ^ (B.card - 1)) hEx.choose_spec.1,
      hEx.choose_spec.2.1, Finset.prod_eq_one (fun B hB ↦ by
        rw [hEx.choose_spec.2.2 B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.1 hB).1]
        exact one_pow _), mul_one]

private lemma sum_Icc_one_choose_mul_pow (a b : ℕ) :
    ∑ t ∈ Finset.Icc 1 b, (b.choose t : ℚ) * (a : ℚ) ^ t = ((a : ℚ) + 1) ^ b - 1 := by
  rw [add_pow (a : ℚ) (1 : ℚ) b, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos b)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one]
  change _ = 1 + ∑ t ∈ Finset.Icc 1 b, (a : ℚ) ^ t * (b.choose t : ℚ) - 1
  rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

private lemma sum_Icc_one_choose_mul_pow_sub_one (a b : ℕ) (ha : (a : ℚ) ≠ 0) :
    ∑ t ∈ Finset.Icc 1 b, (b.choose t : ℚ) * (a : ℚ) ^ (t - 1) =
      (((a : ℚ) + 1) ^ b - 1) / (a : ℚ) := by
  refine (eq_div_iff ha).2 ?_
  rw [mul_comm, Finset.mul_sum, ← sum_Icc_one_choose_mul_pow a b]
  exact Finset.sum_congr rfl fun t ht ↦ by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.1 ht).1]

private lemma stirlingSecond_succ_two (m : ℕ) : (m + 1).stirlingSecond 2 = 2 ^ m - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_one_right, pow_succ']
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide); omega

private lemma sum_Icc_one_choose_mul_two_pow_stirling_two {b₁ b₂ : ℕ} (hb : b₂ ≤ b₁) :
    ∑ t ∈ Finset.Icc 1 b₂,
        (b₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) * ((b₁ - t + 1).stirlingSecond 2 : ℚ) =
      ((2 : ℚ) ^ (b₁ + b₂) - (2 : ℚ) ^ b₁ - (3 : ℚ) ^ b₂ + 1) / 2 := by
  have hmul : 2 * ∑ t ∈ Finset.Icc 1 b₂,
        (b₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) * ((b₁ - t + 1).stirlingSecond 2 : ℚ) =
      ∑ t ∈ Finset.Icc 1 b₂, (b₂.choose t : ℚ) * (2 : ℚ) ^ b₁ -
        ∑ t ∈ Finset.Icc 1 b₂, (b₂.choose t : ℚ) * (2 : ℚ) ^ t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    have hst : ((b₁ - t + 1).stirlingSecond 2 : ℚ) = (2 : ℚ) ^ (b₁ - t) - 1 := by
      rw [stirlingSecond_succ_two, Nat.cast_sub (Nat.one_le_pow (b₁ - t) 2 (by decide))]; norm_num
    have hlin : 2 * ((b₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) * ((2 : ℚ) ^ (b₁ - t) - 1)) =
        (b₂.choose t : ℚ) * ((2 * (2 : ℚ) ^ (t - 1)) * (2 : ℚ) ^ (b₁ - t)) -
          (b₂.choose t : ℚ) * (2 * (2 : ℚ) ^ (t - 1)) := by ring
    rw [hst, hlin, ← pow_succ', Nat.sub_add_cancel ht1, ← pow_add,
      Nat.add_sub_cancel' (ht2.trans hb)]
  have h1 := sum_Icc_one_choose_mul_pow 1 b₂; simp only [Nat.cast_one, one_pow, mul_one] at h1
  have hsum1 : ∑ t ∈ Finset.Icc 1 b₂, (b₂.choose t : ℚ) * (2 : ℚ) ^ b₁ =
      ((2 : ℚ) ^ b₂ - 1) * (2 : ℚ) ^ b₁ := by rw [← Finset.sum_mul, h1]; norm_num
  have hsum2 : ∑ t ∈ Finset.Icc 1 b₂, (b₂.choose t : ℚ) * (2 : ℚ) ^ t = (3 : ℚ) ^ b₂ - 1 := by
    simpa [show (2 : ℚ) + 1 = 3 by norm_num] using sum_Icc_one_choose_mul_pow 2 b₂
  have hp12 : (2 : ℚ) ^ b₂ * (2 : ℚ) ^ b₁ = (2 : ℚ) ^ (b₁ + b₂) := by rw [← pow_add, add_comm]
  rw [hsum1, hsum2] at hmul; linarith

private lemma admissible_rest_eq_one_of_sum_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    {σ : Equiv.Perm Y}
    {G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))}
    (d : {d // PartialFinpartition.IsAdmissibleModuli σ G d}) {B₀ : Finset _} (hB₀ : B₀ ∈ G.parts)
    {k m : ℕ} (hsum : ∑ B ∈ G.parts, d.1 B = k) (hm : m ≤ d.1 B₀) (hkm : k ≤ m + 1)
    {B : Finset _} (hB : B ∈ G.parts) (hne : B ≠ B₀) : d.1 B = 1 := by
  have := Finset.add_sum_erase G.parts d.1 hB₀
  have := Finset.single_le_sum (fun B' _ ↦ Nat.zero_le (d.1 B')) (Finset.mem_erase.2 ⟨hne, hB⟩)
  have := (d.2.1 B hB).1; omega

/-- Non-block-fixed stabilized count at rank `k = 2` for any permutation `σ`: equals
`(3 ^ #{Γ | 2 ∣ cycleLen σ Γ} - 1) / 2`. -/
theorem card_stabilized_nonBlockFixed_rank_two {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) :
    (#{P : PartialFinpartition (Finset.univ : Finset Y) |
        σ • P = P ∧ #P.parts = 2 ∧ ¬ P.IsBlockFixed σ} : ℚ) =
      ((3 : ℚ) ^ #{Γ : Equiv.Perm.CycleQuotient σ | 2 ∣ Equiv.Perm.cycleLen σ Γ} - 1) / 2 := by
  rw [card_stabilized_nonBlockFixed_eq_friezeSum σ 2]
  have hflt (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) :
      ((Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = 2 ∧ ∃ B ∈ G.parts, 2 ≤ d.1 B)) =
        (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = 2 ∧
            ∃ B₀ ∈ G.parts, d.1 B₀ = 2 ∧ ∀ B ∈ G.parts, B ≠ B₀ → d.1 B = 1) :=
    Finset.filter_congr fun d _ ↦ and_congr_right fun hsum ↦
      ⟨fun ⟨B₀, hB₀, h2⟩ ↦ ⟨B₀, hB₀, le_antisymm ((Finset.single_le_sum (fun B' _ ↦
        Nat.zero_le (d.1 B')) hB₀).trans hsum.le) h2, fun _ hB hne ↦
        admissible_rest_eq_one_of_sum_eq d hB₀ hsum h2 (by decide) hB hne⟩,
       fun ⟨B₀, hB₀, h2, _⟩ ↦ ⟨B₀, hB₀, h2.ge⟩⟩
  have hnat := card_singleHighFrieze_sum_eq σ (m := 2) (k := 2) (by decide) le_rfl
  simp only [Nat.sub_self, zero_add, Nat.stirlingSecond_one_right, mul_one] at hnat
  simp_rw [hflt, hnat, Nat.cast_sum]; push_cast
  simpa [show (2 : ℚ) + 1 = 3 by norm_num] using
    sum_Icc_one_choose_mul_pow_sub_one 2 _ (by norm_num)

/-- Non-block-fixed stabilized count at rank `k = 3` for any permutation `σ`. -/
theorem card_stabilized_nonBlockFixed_rank_three {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm Y) :
    (#{P : PartialFinpartition (Finset.univ : Finset Y) |
        σ • P = P ∧ #P.parts = 3 ∧ ¬ P.IsBlockFixed σ} : ℚ) =
      ((4 : ℚ) ^ #{Γ : Equiv.Perm.CycleQuotient σ | 3 ∣ Equiv.Perm.cycleLen σ Γ} - 1) / 3 +
        ((2 : ℚ) ^ (TauCeti.orbitCount σ +
            #{Γ : Equiv.Perm.CycleQuotient σ | 2 ∣ Equiv.Perm.cycleLen σ Γ}) -
          (2 : ℚ) ^ TauCeti.orbitCount σ -
          (3 : ℚ) ^ #{Γ : Equiv.Perm.CycleQuotient σ | 2 ∣ Equiv.Perm.cycleLen σ Γ} + 1) / 2 := by
  rw [card_stabilized_nonBlockFixed_eq_friezeSum σ 3]
  let flt (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) (m : ℕ) :=
    (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
      (fun d ↦ ∑ B ∈ G.parts, d.1 B = 3 ∧
        ∃ B₀ ∈ G.parts, d.1 B₀ = m ∧ ∀ B ∈ G.parts, B ≠ B₀ → d.1 B = 1)
  have hsplit (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient σ))) :
      (∑ d ∈ (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli σ G d}).filter
          (fun d ↦ ∑ B ∈ G.parts, d.1 B = 3 ∧ ∃ B ∈ G.parts, 2 ≤ d.1 B),
        ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)) =
      (∑ d ∈ flt G 3, ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)) +
        ∑ d ∈ flt G 2, ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) := by
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun d h3 h2 ↦ by
      obtain ⟨_, B₁, hB₁, h3v, _⟩ := (Finset.mem_filter.1 h3).2
      obtain ⟨_, B₂, _, h2v, hr2⟩ := (Finset.mem_filter.1 h2).2
      by_cases heq : B₁ = B₂ <;> [rw [heq, h2v] at h3v; have := hr2 B₁ hB₁ heq] <;> omega)]
    congr 1; ext d
    simp only [flt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hsum, B₀, hB₀, h2⟩ ↦ ?_, fun h ↦ by rcases h with ⟨hsum, B₀, hB₀, h3, _⟩ |
      ⟨hsum, B₀, hB₀, h2eq, _⟩ <;> exact ⟨hsum, B₀, hB₀, by omega⟩⟩
    have := (Finset.single_le_sum (fun B' _ ↦ Nat.zero_le (d.1 B')) hB₀).trans hsum.le
    have hrest {B} (hB : B ∈ G.parts) (hne : B ≠ B₀) : d.1 B = 1 :=
      admissible_rest_eq_one_of_sum_eq d hB₀ hsum (by omega) (by decide) hB hne
    rcases (by omega : d.1 B₀ = 3 ∨ d.1 B₀ = 2) with h3 | h2eq <;>
      [exact Or.inl ⟨hsum, B₀, hB₀, h3, fun _ ↦ hrest⟩;
       exact Or.inr ⟨hsum, B₀, hB₀, h2eq, fun _ ↦ hrest⟩]
  have h3 := card_singleHighFrieze_sum_eq σ (m := 3) (k := 3) (by decide) le_rfl
  simp only [Nat.sub_self, zero_add, Nat.stirlingSecond_one_right, mul_one] at h3
  rw [Finset.sum_congr rfl fun G _ ↦ hsplit G, Finset.sum_add_distrib, h3,
    card_singleHighFrieze_sum_eq σ (m := 2) (k := 3) (by decide) (by decide), Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum]; push_cast; congr 1
  · simpa [show (3 : ℚ) + 1 = 4 by norm_num] using
      sum_Icc_one_choose_mul_pow_sub_one 3 _ (by norm_num)
  · simpa using sum_Icc_one_choose_mul_two_pow_stirling_two (b₁ := TauCeti.orbitCount σ) (by
      rw [← Equiv.Perm.card_cycleQuotient σ, ← Finset.card_univ]; exact Finset.card_filter_le _ _)

private lemma avg_one_two_const (μ₁ μ₂ : ℕ) (val : ℚ)
    (g : Equiv.Perm (Fin (μ₁ + 2 * μ₂)) → ℚ)
    (hg : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (μ₁ + 2 * μ₂)) ↦
      finPermPartition π = oneTwoPartition μ₁ μ₂), g π = val) :
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (μ₁ + 2 * μ₂)) ↦
        finPermPartition π = oneTwoPartition μ₁ μ₂), g π) / ((μ₁ + 2 * μ₂)! : ℚ) =
      val / ((2 : ℚ) ^ μ₂ * (μ₁ ! : ℚ) * (μ₂ ! : ℚ)) := by
  let r := μ₁ + 2 * μ₂
  have hdvd : 2 ^ μ₂ * μ₁ ! * μ₂ ! ∣ r ! :=
    weight_one_two_type μ₁ μ₂ ▸ (oneTwoPartition μ₁ μ₂).weight_dvd_factorial
  have hdiv : ((r ! / (2 ^ μ₂ * μ₁ ! * μ₂ !) : ℕ) : ℚ) =
      (r ! : ℚ) / ((2 : ℚ) ^ μ₂ * (μ₁ ! : ℚ) * (μ₂ ! : ℚ)) :=
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast Nat.div_mul_cancel hdvd)
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  rw [Finset.sum_congr rfl hg, Finset.sum_const, nsmul_eq_mul,
    card_perm_partition_eq_div_weight (oneTwoPartition μ₁ μ₂), weight_one_two_type, hdiv]
  dsimp only [r] at hfac ⊢; field_simp [hfac]

private lemma filter_not_isActSemirigid_eq {r k : ℕ} (π : Equiv.Perm (Fin r)) :
    (Finset.univ.filter fun P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) ↦
        cAction (Fin r) π • P = P ∧ #P.parts = k ∧ ¬ IsActSemirigid π P) =
      Finset.univ.filter fun P ↦
        cAction (Fin r) π • P = P ∧ #P.parts = k ∧ ¬ P.IsBlockFixed (cAction (Fin r) π) := by
  ext P; simp

private lemma beta_of_finPerm_oneTwo {μ₁ μ₂ : ℕ} {π : Equiv.Perm (Fin (μ₁ + 2 * μ₂))}
    (h : finPermPartition π = oneTwoPartition μ₁ μ₂) :
    π.partition.beta = (μ₁ + μ₂) ^ 2 + μ₂ ^ 2 :=
  (congrArg Nat.Partition.beta h).trans (beta_one_two_type μ₁ μ₂)

private lemma betaD_two_of_finPerm_oneTwo {μ₁ μ₂ : ℕ} {π : Equiv.Perm (Fin (μ₁ + 2 * μ₂))}
    (h : finPermPartition π = oneTwoPartition μ₁ μ₂) :
    π.partition.betaD 2 = 2 * μ₂ * (μ₁ + μ₂) :=
  (congrArg (Nat.Partition.betaD 2) h).trans (betaD_two_one_two_type μ₁ μ₂)

private lemma betaD_three_of_finPerm_oneTwo {μ₁ μ₂ : ℕ} {π : Equiv.Perm (Fin (μ₁ + 2 * μ₂))}
    (h : finPermPartition π = oneTwoPartition μ₁ μ₂) : π.partition.betaD 3 = 0 := by
  refine (congrArg (Nat.Partition.betaD 3) h).trans ?_
  rw [Nat.Partition.betaD_def, oneTwoPartition_parts, multiset_double_sum_add_replicate
    (g := fun x y ↦ if 3 ∣ Nat.lcm x y then Nat.gcd x y else 0)]; simp

/-- Single-modulus-`2` frieze count on cycle type `1^{μ₁} 2^{μ₂}` at rank `k ≥ 2`
(`Semirigid_rev1.tex`, lines 718–722):
`((∑_{t=1}^{β₂} C(β₂, t) 2^{t-1} S(β₁ - t + 1, k - 2 + 1)) / (2^{μ₂} μ₁! μ₂!))`. -/
theorem one_two_correction_formula (μ₁ μ₂ k : ℕ) (hk : 2 ≤ k) :
    let r := μ₁ + 2 * μ₂
    let β₁ := (μ₁ + μ₂) ^ 2 + μ₂ ^ 2
    let β₂ := 2 * μ₂ * (μ₁ + μ₂)
    (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) ↦
        finPermPartition π = oneTwoPartition μ₁ μ₂),
      (∑ G : PartialFinpartition
          (Finset.univ : Finset (Equiv.Perm.CycleQuotient (cAction (Fin r) π))),
        ∑ d ∈ (Finset.univ : Finset
            {d // PartialFinpartition.IsAdmissibleModuli (cAction (Fin r) π) G d}).filter
            (fun d ↦ ∑ B ∈ G.parts, d.1 B = k ∧
              ∃ B₀ ∈ G.parts, d.1 B₀ = 2 ∧ ∀ B ∈ G.parts, B ≠ B₀ → d.1 B = 1),
          ∏ B ∈ G.parts, (d.1 B : ℚ) ^ (B.card - 1))) / (r ! : ℚ) =
      (∑ t ∈ Finset.Icc 1 β₂, (β₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) *
          ((β₁ - t + 1).stirlingSecond (k - 2 + 1) : ℚ)) /
        ((2 : ℚ) ^ μ₂ * (μ₁ ! : ℚ) * (μ₂ ! : ℚ)) := by
  dsimp only; refine avg_one_two_const μ₁ μ₂ _ _ fun π hπ ↦ ?_
  have hpi := (Finset.mem_filter.1 hπ).2
  have hnat := card_singleHighFrieze_sum_eq (cAction (Fin (μ₁ + 2 * μ₂)) π) le_rfl hk
  rw [card_cCycles_dvd_eq_betaD π 2, cAction_def, Equiv.Perm.orbitCount_prodCongr_self,
    beta_of_finPerm_oneTwo hpi, betaD_two_of_finPerm_oneTwo hpi] at hnat; exact_mod_cast hnat

/-- Rank-`2` specialization (`Semirigid_rev1.tex`, lines 723–727):
`(3 ^ β₂ - 1) / 2` and the full non-block-fixed contribution
`(3 ^ β₂ - 1) / (2 * 2 ^ μ₂ * μ₁ ! * μ₂ !)` for cycle type `1^{μ₁} 2^{μ₂}`. -/
theorem one_two_correction_k_eq_two (μ₁ μ₂ : ℕ) :
    let r := μ₁ + 2 * μ₂
    let β₁ := (μ₁ + μ₂) ^ 2 + μ₂ ^ 2
    let β₂ := 2 * μ₂ * (μ₁ + μ₂)
    (∑ t ∈ Finset.Icc 1 β₂, (β₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) *
        ((β₁ - t + 1).stirlingSecond (2 - 2 + 1) : ℚ)) = ((3 : ℚ) ^ β₂ - 1) / 2 ∧
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) ↦
          finPermPartition π = oneTwoPartition μ₁ μ₂),
        (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = 2 ∧ ¬ IsActSemirigid π P} : ℚ)) / (r ! : ℚ) =
        (((3 : ℚ) ^ β₂ - 1) / 2) / ((2 : ℚ) ^ μ₂ * (μ₁ ! : ℚ) * (μ₂ ! : ℚ)) := by
  dsimp only; refine ⟨?_, avg_one_two_const μ₁ μ₂ _ _ fun π hπ ↦ ?_⟩
  · simp_rw [show 2 - 2 + 1 = 1 by decide, Nat.stirlingSecond_one_right, Nat.cast_one, mul_one]
    simpa [show (2 : ℚ) + 1 = 3 by norm_num] using
      sum_Icc_one_choose_mul_pow_sub_one 2 _ (by norm_num)
  · rw [filter_not_isActSemirigid_eq, card_stabilized_nonBlockFixed_rank_two,
      card_cCycles_dvd_eq_betaD π 2, betaD_two_of_finPerm_oneTwo (Finset.mem_filter.1 hπ).2]

/-- Rank-`3` specialization (`Semirigid_rev1.tex`, lines 727–733):
`(2 ^ (β₁ + β₂) - 2 ^ β₁ - 3 ^ β₂ + 1) / 2` and the full non-block-fixed contribution
for cycle type `1^{μ₁} 2^{μ₂}`. -/
theorem one_two_correction_k_eq_three (μ₁ μ₂ : ℕ) :
    let r := μ₁ + 2 * μ₂
    let β₁ := (μ₁ + μ₂) ^ 2 + μ₂ ^ 2
    let β₂ := 2 * μ₂ * (μ₁ + μ₂)
    (∑ t ∈ Finset.Icc 1 β₂, (β₂.choose t : ℚ) * (2 : ℚ) ^ (t - 1) *
        ((β₁ - t + 1).stirlingSecond (3 - 2 + 1) : ℚ)) =
        ((2 : ℚ) ^ (β₁ + β₂) - (2 : ℚ) ^ β₁ - (3 : ℚ) ^ β₂ + 1) / 2 ∧
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) ↦
          finPermPartition π = oneTwoPartition μ₁ μ₂),
        (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = 3 ∧ ¬ IsActSemirigid π P} : ℚ)) / (r ! : ℚ) =
        (((2 : ℚ) ^ (β₁ + β₂) - (2 : ℚ) ^ β₁ - (3 : ℚ) ^ β₂ + 1) / 2) /
          ((2 : ℚ) ^ μ₂ * (μ₁ ! : ℚ) * (μ₂ ! : ℚ)) := by
  dsimp only; refine ⟨?_, avg_one_two_const μ₁ μ₂ _ _ fun π hπ ↦ ?_⟩
  · have hle : 2 * μ₂ * (μ₁ + μ₂) ≤ (μ₁ + μ₂) ^ 2 + μ₂ ^ 2 := by
      have : (μ₁ + μ₂) ^ 2 + μ₂ ^ 2 = 2 * μ₂ * (μ₁ + μ₂) + μ₁ ^ 2 := by ring
      omega
    simpa [show 3 - 2 + 1 = 2 by decide] using sum_Icc_one_choose_mul_two_pow_stirling_two hle
  · have hpi := (Finset.mem_filter.1 hπ).2
    rw [filter_not_isActSemirigid_eq, card_stabilized_nonBlockFixed_rank_three,
      card_cCycles_dvd_eq_betaD π 2, card_cCycles_dvd_eq_betaD π 3, cAction_def,
      Equiv.Perm.orbitCount_prodCongr_self, beta_of_finPerm_oneTwo hpi,
      betaD_two_of_finPerm_oneTwo hpi, betaD_three_of_finPerm_oneTwo hpi]; norm_num

end OneTwoCorrection

/-! ### 5. Fast Evaluation, Table 3, and Examples (`\label{ex1-red}`–`\label{ex6}`) -/

section FastEvalTable3AndExamples

/-- Fuel-bounded structural generator of decreasingly sorted positive integer-partition lists of
`rem` with parts `≤ m`. -/
@[expose] def enumPartitionListsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, rem + 1, m + 1 =>
    (if m + 1 ≤ rem + 1 then
      (enumPartitionListsFuel fuel (rem + 1 - (m + 1)) (m + 1)).map ((m + 1) :: ·)
    else []) ++ enumPartitionListsFuel fuel (rem + 1) m

/-- Computable list of decreasingly sorted positive integer-partition lists of `r`. -/
@[expose] def enumPartitionLists (r : ℕ) : List (List ℕ) :=
  enumPartitionListsFuel (2 * r + 1) r r

private lemma mem_enumPartitionListsFuel :
    ∀ (fuel rem m : ℕ), rem + m + 1 ≤ fuel → ∀ l : List ℕ,
      l ∈ enumPartitionListsFuel fuel rem m ↔
        l.sum = rem ∧ (∀ x ∈ l, 0 < x ∧ x ≤ m) ∧ l.Pairwise (· ≥ ·)
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, [] => by simp [enumPartitionListsFuel]
  | _ + 1, 0, _, _, x :: _ => by
    simp only [enumPartitionListsFuel, List.mem_singleton, List.cons_ne_nil, false_iff, not_and]
    exact fun hs hp ↦ by have := (hp x (by simp)).1; simp only [List.sum_cons] at hs; omega
  | _ + 1, _ + 1, 0, _, l => by
    simp only [enumPartitionListsFuel, List.not_mem_nil, false_iff, not_and]
    exact fun hs hp ↦ by
      rcases l with _ | ⟨x, _⟩ <;> [simp at hs; exact absurd (hp x (by simp)) (by omega)]
  | fuel + 1, rem + 1, m + 1, hfuel, l => by
    simp only [enumPartitionListsFuel, List.mem_append]; constructor
    · rintro (hl | hr)
      · split_ifs at hl with hle
        · rcases List.mem_map.1 hl with ⟨t, ht, rfl⟩
          obtain ⟨hts, htp, htpw⟩ :=
            (mem_enumPartitionListsFuel fuel (rem + 1 - (m + 1)) (m + 1) (by omega) t).1 ht
          exact ⟨by simp [hts]; omega, fun x hx ↦ (List.mem_cons.1 hx).elim
            (fun h ↦ h ▸ ⟨by omega, le_rfl⟩) (htp x),
            List.pairwise_cons.2 ⟨fun y hy ↦ (htp y hy).2, htpw⟩⟩
        · cases hl
      · obtain ⟨hs, hp, hpw⟩ := (mem_enumPartitionListsFuel fuel (rem + 1) m (by omega) l).1 hr
        exact ⟨hs, fun x hx ↦ ⟨(hp x hx).1, (hp x hx).2.trans (Nat.le_succ m)⟩, hpw⟩
    · rintro ⟨hsum, hpos, hpw⟩
      rcases l with _ | ⟨x, t⟩
      · simp at hsum
      · have hx := hpos x (by simp); obtain ⟨hx_ge, htpw⟩ := List.pairwise_cons.1 hpw
        by_cases hxm : x = m + 1
        · subst hxm; have hle : m + 1 ≤ rem + 1 := by simp only [List.sum_cons] at hsum; omega
          simp only [hle, ite_true, List.mem_map]
          exact Or.inl ⟨t, (mem_enumPartitionListsFuel fuel (rem + 1 - (m + 1)) (m + 1)
            (by omega) t).2 ⟨by simp only [List.sum_cons] at hsum; omega,
              fun y hy ↦ hpos y (by simp [hy]), htpw⟩, rfl⟩
        · exact Or.inr <| (mem_enumPartitionListsFuel fuel (rem + 1) m (by omega) (x :: t)).2
            ⟨hsum, fun y hy ↦ ⟨(hpos y hy).1, (List.mem_cons.1 hy).elim (fun h ↦ by omega)
              fun hyt ↦ (hx_ge y hyt).trans (by omega)⟩, hpw⟩

private lemma nodup_enumPartitionListsFuel :
    ∀ (fuel rem m : ℕ), rem + m + 1 ≤ fuel → (enumPartitionListsFuel fuel rem m).Nodup
  | 0, _, _, h => by omega
  | _ + 1, 0, _, _ => List.nodup_singleton []
  | _ + 1, _ + 1, 0, _ => List.nodup_nil
  | fuel + 1, rem + 1, m + 1, hfuel => by
    simp only [enumPartitionListsFuel]
    refine List.nodup_append.2 ⟨?_, nodup_enumPartitionListsFuel fuel (rem + 1) m (by omega), ?_⟩
    · split_ifs with hle
      · exact (nodup_enumPartitionListsFuel fuel (rem + 1 - (m + 1)) (m + 1) (by omega)).map
          fun _ _ h ↦ (List.cons.inj h).2
      · exact List.nodup_nil
    · intro l hl1 l₂ hl2 rfl
      split_ifs at hl1 with hle
      · rcases List.mem_map.1 hl1 with ⟨t, _, rfl⟩
        have := ((mem_enumPartitionListsFuel fuel (rem + 1) m (by omega) ((m + 1) :: t)).1
          hl2).2.1 (m + 1) (by simp); omega
      · cases hl1

/-- Characterization of lists produced by `enumPartitionLists r`. -/
theorem mem_enumPartitionLists (r : ℕ) (l : List ℕ) :
    l ∈ enumPartitionLists r ↔ l.sum = r ∧ (∀ x ∈ l, 0 < x ∧ x ≤ r) ∧ l.Pairwise (· ≥ ·) :=
  mem_enumPartitionListsFuel (2 * r + 1) r r (by omega) l

private lemma nodup_enumPartitionLists (r : ℕ) : (enumPartitionLists r).Nodup :=
  nodup_enumPartitionListsFuel (2 * r + 1) r r (by omega)

/-- Computable list enumerating every integer partition in `Nat.Partition r` without
duplicates. -/
@[expose] def enumPartitions (r : ℕ) : List (Nat.Partition r) :=
  (enumPartitionLists r).attach.map fun x ↦
    ⟨(x.1 : Multiset ℕ), fun {a} ha ↦ ((mem_enumPartitionLists r x.1).1 x.2).2.1 a
      (Multiset.mem_coe.1 ha) |>.1,
     by rw [Multiset.sum_coe]; exact ((mem_enumPartitionLists r x.1).1 x.2).1⟩

/-- `enumPartitions r` has no duplicates. -/
theorem enumPartitions_nodup (r : ℕ) : (enumPartitions r).Nodup :=
  ((nodup_enumPartitionLists r).attach).map fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ heq ↦ Subtype.ext
    (List.Perm.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ Nat.le_antisymm h21 h12)
      ((mem_enumPartitionLists r l₁).1 h₁).2.2 ((mem_enumPartitionLists r l₂).1 h₂).2.2
      (Multiset.coe_eq_coe.1 (congrArg Nat.Partition.parts heq)))

/-- Every partition `p : Nat.Partition r` belongs to `enumPartitions r`. -/
theorem mem_enumPartitions (r : ℕ) (p : Nat.Partition r) : p ∈ enumPartitions r := by
  let l := p.parts.sort (· ≥ ·); have hl : l.sum = r := Nat.Partition.sum_sort_parts p
  exact List.mem_map.2 ⟨⟨l, (mem_enumPartitionLists r l).2 ⟨hl, fun x hx ↦
    ⟨p.parts_pos ((Multiset.mem_sort (· ≥ ·)).1 hx), hl ▸ List.le_sum_of_mem hx⟩,
    Multiset.pairwise_sort p.parts (· ≥ ·)⟩⟩, List.mem_attach _ _,
    Nat.Partition.ext (Multiset.sort_eq p.parts (· ≥ ·))⟩

/-- Rewriting a sum over `Nat.Partition r` as a list sum over `enumPartitions r`. -/
theorem sum_partition_eq_enumPartitions_sum {α : Type*} [AddCommMonoid α]
    (r : ℕ) (f : Nat.Partition r → α) :
    ∑ p : Nat.Partition r, f p = ((enumPartitions r).map f).sum := by
  rw [← List.sum_toFinset _ (enumPartitions_nodup r)]; congr 1; ext p; simp [mem_enumPartitions]

/-- Rewriting a sum over `Nat.Partition r` as a list sum over `enumPartitionLists r` for any
representative-invariant function `g : List ℕ → α`. -/
theorem sum_partition_eq_enumPartitionLists_sum {α : Type*} [AddCommMonoid α]
    (r : ℕ) (f : Nat.Partition r → α) (g : List ℕ → α)
    (hfg : ∀ (p : Nat.Partition r) (l : List ℕ), (l : Multiset ℕ) = p.parts → f p = g l) :
    ∑ p : Nat.Partition r, f p = ((enumPartitionLists r).map g).sum := by
  rw [sum_partition_eq_enumPartitions_sum, enumPartitions, List.map_map]
  conv_rhs => rw [← List.attach_map_val (l := enumPartitionLists r)]
  exact congrArg List.sum (List.map_congr_left fun ⟨l, _⟩ _ ↦ hfg _ l rfl)

/-- Partial alternating binomial sum `∑_{j=0}^{t-1} (-1)^{k-j} C(k, j) j^m`. -/
@[expose] def stirlingAltSumAux (m k : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => stirlingAltSumAux m k j + (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ m

/-- Full alternating binomial sum `k! * S(m, k)` in `ℤ`. -/
@[expose] def stirlingAltSum (m k : ℕ) : ℤ := stirlingAltSumAux m k (k + 1)

/-- Fast structural computation of Stirling numbers of the second kind `m.stirlingSecond k`. -/
@[expose] def stirlingSecondFast (m k : ℕ) : ℕ := (stirlingAltSum m k).toNat / k !

/-- Identity bridging Mathlib's `Nat.stirlingSecond` and `stirlingSecondFast` via
`Nat.factorial_mul_stirlingSecond_eq_alternating_sum`. -/
theorem stirlingSecond_eq_of_alternating_sum (m k : ℕ) :
    m.stirlingSecond k = stirlingSecondFast m k := by
  have haux : ∀ t : ℕ, stirlingAltSumAux m k t =
      ∑ j ∈ Finset.range t, (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ m := fun t ↦ by
    induction t with
    | zero => simp [stirlingAltSumAux]
    | succ t ih => simp [stirlingAltSumAux, Finset.sum_range_succ, ih]
  have htoNat : k ! * m.stirlingSecond k = (stirlingAltSum m k).toNat := by
    rw [stirlingAltSum, ← (Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k).trans
      (haux (k + 1)).symm, Int.toNat_natCast]
  rw [stirlingSecondFast, ← htoNat, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

/-- Computable list-level `β_d` invariant. -/
@[expose] def listBetaD (d : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun a ↦ (l.map fun b ↦ if d ∣ Nat.lcm a b then Nat.gcd a b else 0).sum).sum

/-- Computable list-level `β` invariant. -/
@[expose] def listBeta (l : List ℕ) : ℕ := listBetaD 1 l

/-- Computable list-level centralizer weight `w`. -/
@[expose] def listWeight (l : List ℕ) : ℕ := l.prod * (l.dedup.map fun m ↦ (l.count m)!).prod

/-- Agreement between `Nat.Partition.betaD` and `listBetaD` along `(l : Multiset ℕ) = p.parts`. -/
theorem betaD_eq_listBetaD_of_coe {r : ℕ} (d : ℕ) (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.betaD d = listBetaD d l := by
  rw [Nat.Partition.betaD_def, ← hl]; rfl

/-- Agreement between `Nat.Partition.beta` and `listBeta` along `(l : Multiset ℕ) = p.parts`. -/
theorem beta_eq_listBeta_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.beta = listBeta l :=
  betaD_eq_listBetaD_of_coe 1 p l hl

/-- Agreement between `Nat.Partition.weight` and `listWeight` along
`(l : Multiset ℕ) = p.parts`. -/
theorem weight_eq_listWeight_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.weight = listWeight l := by
  rw [Nat.Partition.weight_def, ← hl, Multiset.prod_coe, listWeight]; congr 1
  have hfin : (l : Multiset ℕ).toFinset = l.dedup.toFinset := by ext x; simp
  rw [hfin, List.prod_toFinset _ l.nodup_dedup]; simp [Multiset.coe_count]

private def countUpperBoundNum (n : ℕ) : ℕ :=
  ((List.range (n - 2)).map fun i ↦
    ((enumPartitionLists (i + 1)).map fun l ↦
      ((n - 2)! / listWeight l) * stirlingSecondFast (listBeta l + 1) (n - (i + 1))).sum).sum

private lemma countUpperBound_eq_num_div_factorial (n : ℕ) :
    countUpperBound n = (countUpperBoundNum n : ℚ) / ((n - 2)! : ℚ) := by
  refine (eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).2 ?_
  have hIcc : Finset.Icc 1 (n - 2) = ((List.range (n - 2)).map (· + 1)).toFinset := by
    ext r; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [countUpperBound_def, Finset.sum_mul, hIcc,
    List.sum_toFinset _ (List.nodup_range.map fun _ _ h ↦ by omega), countUpperBoundNum,
    List.map_map, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Finset.sum_mul]
  simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using
    sum_partition_eq_enumPartitionLists_sum (i + 1)
      (fun p ↦ ((p.beta + 1).stirlingSecond (n - (i + 1)) : ℚ) / (p.weight : ℚ) * ((n - 2)! : ℚ))
      (fun l ↦ ((((n - 2)! / listWeight l) *
        stirlingSecondFast (listBeta l + 1) (n - (i + 1)) : ℕ) : ℚ))
      fun p l hl ↦ by
        have hmul : (((n - 2)! / p.weight : ℕ) : ℚ) * (p.weight : ℚ) = ((n - 2)! : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (p.weight_dvd_factorial.trans
            (Nat.factorial_dvd_factorial (by have := List.mem_range.1 hi; omega)))
        rw [← beta_eq_listBeta_of_coe p l hl, ← weight_eq_listWeight_of_coe p l hl,
          ← stirlingSecond_eq_of_alternating_sum, ← hmul, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.2 p.weight_pos.ne']

private lemma countUpperBound_eval_and_floor {n a b k : ℕ} (hb : 0 < b)
    (hnum : countUpperBoundNum n * b = (n - 2)! * a) (hlo : k * b ≤ a) (hhi : a < (k + 1) * b) :
    countUpperBound n = (a : ℚ) / (b : ℚ) ∧ Nat.floor (countUpperBound n) = k := by
  have hb0 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  have heq : countUpperBound n = (a : ℚ) / (b : ℚ) := by
    rw [countUpperBound_eq_num_div_factorial,
      div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hb0.ne']
    exact_mod_cast hnum.trans (mul_comm _ _)
  exact ⟨heq, heq ▸ (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).2
    ⟨(le_div_iff₀ hb0).2 (by exact_mod_cast hlo), (div_lt_iff₀ hb0).2 (by exact_mod_cast hhi)⟩⟩

private lemma countUpperBound_eval_nat {n a : ℕ} (hnum : countUpperBoundNum n = (n - 2)! * a) :
    countUpperBound n = (a : ℚ) ∧ Nat.floor (countUpperBound n) = a := by
  simpa using countUpperBound_eval_and_floor (n := n) (a := a) (b := 1) (k := a) (by decide)
    (by simpa using hnum) (by omega) (by omega)

/-- **Table 3 (`Semirigid_rev1.tex`, lines 659–688)**: Exact rational values of
`countUpperBound n` and rounded-down integer bounds `b_n = Nat.floor (countUpperBound n)` for
`n = 3, …, 10`. -/
theorem table3_concrete_values :
    (countUpperBound 3 = 1 ∧ Nat.floor (countUpperBound 3) = 1) ∧
    (countUpperBound 4 = 9 ∧ Nat.floor (countUpperBound 4) = 9) ∧
    (countUpperBound 5 = 116 ∧ Nat.floor (countUpperBound 5) = 116) ∧
    (countUpperBound 6 = 4650 ∧ Nat.floor (countUpperBound 6) = 4650) ∧
    (countUpperBound 7 = 2398741 / 2 ∧ Nat.floor (countUpperBound 7) = 1199370) ∧
    (countUpperBound 8 = 10984431901 / 3 ∧ Nat.floor (countUpperBound 8) = 3661477300) ∧
    (countUpperBound 9 = 1271182357228249 / 12 ∧
      Nat.floor (countUpperBound 9) = 105931863102354) ∧
    (countUpperBound 10 = 298014762905228262719 / 12 ∧
      Nat.floor (countUpperBound 10) = 24834563575435688559) :=
  ⟨countUpperBound_eval_nat (by decide), countUpperBound_eval_nat (by decide),
    countUpperBound_eval_nat (by decide), countUpperBound_eval_nat (by decide),
    countUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    countUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    countUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide),
    countUpperBound_eval_and_floor (by decide) (by decide) (by decide) (by decide)⟩

private def nonBF (r k : ℕ) : ℚ :=
  (∑ π : Equiv.Perm (Fin r),
    (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      cAction (Fin r) π • P = P ∧ #P.parts = k ∧ ¬ IsActSemirigid π P} : ℚ)) / (r ! : ℚ)

private lemma orbits_rank_eq_count_add_nonBF (r k : ℕ) :
    (Nat.card (Quotient (pOrbitSetoid (Fin r) k)) : ℚ) =
      (∑ p : Nat.Partition r, ((p.beta + 1).stirlingSecond (k + 1) : ℚ) / (p.weight : ℚ)) +
        nonBF r k := by
  have hfac : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hnat := card_pOrbits_mul_factorial r k
  have hstep (π : Equiv.Perm (Fin r)) :
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = k} =
        (π.partition.beta + 1).stirlingSecond (k + 1) +
          #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
            cAction (Fin r) π • P = P ∧ #P.parts = k ∧ ¬ IsActSemirigid π P} := by
    have h0 := card_stabilized_eq_stirling_add_nonBlockFixed (cAction (Fin r) π) k
    rw [← filter_not_isActSemirigid_eq] at h0
    rwa [cAction_def, Equiv.Perm.orbitCount_prodCongr_self] at h0
  simp_rw [hstep] at hnat
  rw [← mul_div_cancel_right₀ (Nat.card (Quotient (pOrbitSetoid (Fin r) k)) : ℚ) hfac,
    show (Nat.card (Quotient (pOrbitSetoid (Fin r) k)) : ℚ) * (r ! : ℚ) =
      ∑ π : Equiv.Perm (Fin r), (((π.partition.beta + 1).stirlingSecond (k + 1) : ℚ) +
        (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          cAction (Fin r) π • P = P ∧ #P.parts = k ∧ ¬ IsActSemirigid π P} : ℚ)) from by
      exact_mod_cast hnat, Finset.sum_add_distrib, add_div, ← sum_perm_partition_div_factorial
      (fun p : Nat.Partition r ↦ ((p.beta + 1).stirlingSecond (k + 1) : ℚ))]; rfl

private lemma nonBF_rank_one_zero (r : ℕ) : nonBF r 1 = 0 := by
  rw [nonBF, Finset.sum_eq_zero (fun π _ ↦ by
    rw [Nat.cast_eq_zero, filter_not_isActSemirigid_eq,
      card_stabilized_nonBlockFixed_eq_friezeSum]
    refine Finset.sum_eq_zero fun G _ ↦ Finset.sum_eq_zero fun d hd ↦ False.elim ?_
    obtain ⟨_, B, hB, _⟩ := (Finset.mem_filter.1 hd).2
    have := Finset.single_le_sum (fun B' _ ↦ Nat.zero_le (d.1 B')) hB; omega), zero_div]

private lemma nonBF_finOne_zero {k : ℕ} (hk : 2 ≤ k) : nonBF 1 k = 0 := by
  rw [nonBF, Finset.sum_eq_zero (fun π _ ↦ by
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ _; have := P.card_parts_le_card.trans_eq
      (by decide : #(Finset.univ : Finset (Fin 1 × Fin 1)) = 1); omega), zero_div]

private lemma nonBF_rank_two_list (r : ℕ) :
    nonBF r 2 = ((enumPartitionLists r).map fun l ↦
      (((3 : ℚ) ^ listBetaD 2 l - 1) / 2) / (listWeight l : ℚ)).sum := by
  rw [nonBF, Finset.sum_congr rfl fun π _ ↦ show
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        cAction (Fin r) π • P = P ∧ #P.parts = 2 ∧ ¬ IsActSemirigid π P} : ℚ) =
        ((3 : ℚ) ^ (finPermPartition π).betaD 2 - 1) / 2 from by
      rw [filter_not_isActSemirigid_eq, card_stabilized_nonBlockFixed_rank_two,
        card_cCycles_dvd_eq_betaD π 2]; rfl,
    sum_perm_partition_div_factorial (fun p : Nat.Partition r ↦ (((3 : ℚ) ^ p.betaD 2 - 1) / 2)),
    sum_partition_eq_enumPartitionLists_sum r _ _ fun p l hl ↦ by
      rw [betaD_eq_listBetaD_of_coe 2 p l hl, weight_eq_listWeight_of_coe p l hl]]

private lemma nonBF_rank_three_list (r : ℕ) :
    nonBF r 3 = ((enumPartitionLists r).map fun l ↦ (((4 : ℚ) ^ listBetaD 3 l - 1) / 3 +
      ((2 : ℚ) ^ (listBeta l + listBetaD 2 l) - (2 : ℚ) ^ listBeta l -
        (3 : ℚ) ^ listBetaD 2 l + 1) / 2) / (listWeight l : ℚ)).sum := by
  rw [nonBF, Finset.sum_congr rfl fun π _ ↦ show
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        cAction (Fin r) π • P = P ∧ #P.parts = 3 ∧ ¬ IsActSemirigid π P} : ℚ) =
        ((4 : ℚ) ^ (finPermPartition π).betaD 3 - 1) / 3 +
          ((2 : ℚ) ^ ((finPermPartition π).beta + (finPermPartition π).betaD 2) -
            (2 : ℚ) ^ (finPermPartition π).beta - (3 : ℚ) ^ (finPermPartition π).betaD 2 + 1) /
            2 from by
      rw [filter_not_isActSemirigid_eq, card_stabilized_nonBlockFixed_rank_three,
        card_cCycles_dvd_eq_betaD π 2, card_cCycles_dvd_eq_betaD π 3, cAction_def,
        Equiv.Perm.orbitCount_prodCongr_self]; rfl,
    sum_perm_partition_div_factorial (fun p : Nat.Partition r ↦
      (((4 : ℚ) ^ p.betaD 3 - 1) / 3 + ((2 : ℚ) ^ (p.beta + p.betaD 2) -
        (2 : ℚ) ^ p.beta - (3 : ℚ) ^ p.betaD 2 + 1) / 2)),
    sum_partition_eq_enumPartitionLists_sum r _ _ fun p l hl ↦ by
      rw [beta_eq_listBeta_of_coe p l hl, betaD_eq_listBetaD_of_coe 2 p l hl,
        betaD_eq_listBetaD_of_coe 3 p l hl, weight_eq_listWeight_of_coe p l hl]]

private lemma perm_finTwo_eq_one_or_swap (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h2 (π 0) with h0 | h0 <;> rcases h2 (π 1) with h1 | h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact Or.inl (Equiv.ext fun x ↦ by fin_cases x <;> simp [h0, h1])
  · exact Or.inr (Equiv.ext fun x ↦ by fin_cases x <;> simp [h0, h1])
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma nonBF_finTwo_eq (k : ℕ) :
    nonBF 2 k = (#{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      cAction (Fin 2) (Equiv.swap 0 1) • P = P ∧ #P.parts = k ∧
        ¬ IsActSemirigid (Equiv.swap 0 1) P} : ℚ) / 2 := by
  have h1 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      cAction (Fin 2) 1 • P = P ∧ #P.parts = k ∧ ¬ IsActSemirigid 1 P} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro P _ hP
    exact hP.2.2 (by
      rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π; simp [perm_finTwo_eq_one_or_swap π]
  rw [nonBF, huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1), h1,
    Nat.cast_zero, zero_add, Nat.factorial_two, Nat.cast_ofNat]

private lemma tBar_eq_countUpperBound_add_nonBF (n : ℕ) :
    (ThreeNilpSemigroup.tBar n : ℚ) = countUpperBound n + ∑ r ∈ Finset.Icc 1 (n - 2),
      nonBF r (n - r - 1) := by
  rw [ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum, countUpperBound_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r hr ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.1 hr
    rw [orbits_rank_eq_count_add_nonBF, show n - r - 1 + 1 = n - r by omega]

private lemma nonBF_finTwo_rank_two : nonBF 2 2 = 2 := by
  rw [nonBF_rank_two_list, show enumPartitionLists 2 = [[2], [1, 1]] by decide]
  norm_num [listBetaD, listWeight, Nat.factorial]

private lemma nonBF_finTwo_rank_three : nonBF 2 3 = 1 := by
  rw [nonBF_rank_three_list, show enumPartitionLists 2 = [[2], [1, 1]] by decide]
  norm_num [listBeta, listBetaD, listWeight, Nat.factorial]

private lemma nonBF_finThree_rank_two : nonBF 3 2 = 20 := by
  rw [nonBF_rank_two_list, show enumPartitionLists 3 = [[3], [2, 1], [1, 1, 1]] by decide]
  norm_num [listBetaD, listWeight, Nat.factorial]

/-- **Example 1 (redux) (`\label{ex1-red}`, lines 692–695)**: At `n = 4`, the single contributing
rank `r = 2` sums over `1^2` (`β = 4, w = 2`) and `2^1` (`β = 2, w = 2`) to
`S(5, 2) / 2 + S(3, 2) / 2 = 15/2 + 3/2 = 9 = countUpperBound 4 = sBar 4 = tBar 4`. -/
theorem ex1_redux_orderFour :
    (oneTwoPartition 2 0).beta = 4 ∧ (oneTwoPartition 2 0).weight = 2 ∧
    (oneTwoPartition 0 1).beta = 2 ∧ (oneTwoPartition 0 1).weight = 2 ∧
    ((4 + 1).stirlingSecond 2 : ℚ) / 2 + ((2 + 1).stirlingSecond 2 : ℚ) / 2 = 9 ∧
    countUpperBound 4 = 9 ∧ ThreeNilpSemigroup.sBar 4 = 9 ∧ ThreeNilpSemigroup.tBar 4 = 9 :=
  ⟨by rw [beta_one_two_type]; norm_num, by rw [weight_one_two_type]; decide,
    by rw [beta_one_two_type]; norm_num, by rw [weight_one_two_type]; decide,
    by rw [show Nat.stirlingSecond (4 + 1) 2 = 15 by decide,
         show Nat.stirlingSecond (2 + 1) 2 = 3 by decide]; norm_num,
    table3_concrete_values.2.1.1, ex1_orderFour_semirigidity.2.2.2.2.2.2.1,
    ex1_orderFour_semirigidity.2.2.2.2.2.2.2⟩

/-- **Example 3 (redux) (`\label{ex3-red}`, lines 697–703)**: At `n = 5`, `r = 2` contributes `13`
from `d = 1` (`25/2 + 1/2`) plus `2` from `d = 2` non-block-fixed friezes, while `r = 3` (`k = 1`,
`d = 1`) contributes `S(10, 2)/6 + S(6, 2)/2 + S(4, 2)/3 = 511/6 + 31/2 + 7/3 = 103`, giving
`countUpperBound 5 = 116` and `ThreeNilpSemigroup.tBar 5 = 118`. -/
theorem ex3_redux_orderFive :
    ((4 + 1).stirlingSecond 3 : ℚ) / 2 + ((2 + 1).stirlingSecond 3 : ℚ) / 2 = 13 ∧
    (∑ π : Equiv.Perm (Fin 2),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        cAction (Fin 2) π • P = P ∧ #P.parts = 2 ∧ ¬ IsActSemirigid π P} : ℚ)) / (2 ! : ℚ) = 2 ∧
    ((oneTwoPartition 3 0).beta = 9 ∧ (oneTwoPartition 3 0).weight = 6) ∧
    ((oneTwoPartition 1 1).beta = 5 ∧ (oneTwoPartition 1 1).weight = 2) ∧
    ((Nat.Partition.indiscrete 3).beta = 3 ∧ (Nat.Partition.indiscrete 3).weight = 3) ∧
    (((9 + 1).stirlingSecond 2 : ℚ) / 6 + ((5 + 1).stirlingSecond 2 : ℚ) / 2 +
        ((3 + 1).stirlingSecond 2 : ℚ) / 3 = 511 / 6 + 31 / 2 + 7 / 3 ∧
      (511 : ℚ) / 6 + 31 / 2 + 7 / 3 = 103) ∧
    countUpperBound 5 = 116 ∧ ThreeNilpSemigroup.tBar 5 = 118 :=
  ⟨by rw [show Nat.stirlingSecond (4 + 1) 3 = 25 by decide,
        show Nat.stirlingSecond (2 + 1) 3 = 1 by decide]; norm_num,
    nonBF_finTwo_rank_two,
    ⟨by rw [beta_one_two_type]; norm_num, by rw [weight_one_two_type]; decide⟩,
    ⟨by rw [beta_one_two_type]; norm_num, by rw [weight_one_two_type]; decide⟩,
    ⟨by rw [beta_eq_listBeta_of_coe _ [3] (by simp)]; decide,
      by rw [weight_eq_listWeight_of_coe _ [3] (by simp)]; decide⟩,
    ⟨by simp_rw [stirlingSecond_eq_of_alternating_sum, show stirlingSecondFast (9 + 1) 2 = 511 by
          decide, show stirlingSecondFast (5 + 1) 2 = 31 by decide,
          show stirlingSecondFast (3 + 1) 2 = 7 by decide]; norm_num, by norm_num⟩,
    table3_concrete_values.2.2.1.1, by exact_mod_cast (by
      rw [tBar_eq_countUpperBound_add_nonBF, table3_concrete_values.2.2.1.1,
        show Finset.Icc 1 (5 - 2) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, nonBF_finOne_zero (by decide),
        nonBF_finTwo_rank_two, nonBF_rank_one_zero 3]; norm_num :
      (ThreeNilpSemigroup.tBar 5 : ℚ) = 118)⟩

/-- **Example 4 (`\label{ex4}`, lines 705–707)**: At `n = 7, r = 2, k = 4`, the discrete partition
`P := discretePartition (Fin 2)` presenting $F_2$ has `Aut(F_2) ≃* Perm (Fin 2)` (order `2`), is
non-semirigid while `IsActSemirigid 1 P`, and its `1^2` term `S(5, 5) / 2 = 1 / 2` makes
`countUpperBound 7 = 2398741 / 2 ∉ ℤ`. -/
theorem ex4_freeTwo_orderSeven :
    let P := discretePartition (Fin 2)
    #P.parts = 4 ∧ IsThreeNilpotent (presentationSemigroup P) ∧
      Fintype.card (presentationSemigroup P) = 7 ∧
      ¬ IsSemirigidPart P ∧ ¬ IsSemirigid (presentationSemigroup P) ∧
      IsActSemirigid (1 : Equiv.Perm (Fin 2)) P ∧
      pStabilizer P = ⊤ ∧ Nonempty (MulAut (presentationSemigroup P) ≃* Equiv.Perm (Fin 2)) ∧
      Fintype.card (MulAut (presentationSemigroup P)) = 2 ∧
      ((2 ^ 2 + 1).stirlingSecond (7 - 2) : ℚ) / (2 ! : ℚ) = 1 / 2 ∧
      countUpperBound 7 = 2398741 / 2 ∧ ¬ ∃ m : ℤ, (m : ℚ) = countUpperBound 7 := by
  dsimp only; let P := discretePartition (Fin 2)
  have hcard : #P.parts = 4 := by decide
  have h3 := presentation_order_threeNilpotent_and_card (n := 7) (by decide) P hcard
  have htop : pStabilizer P = ⊤ := (Subgroup.eq_top_iff' _).2 fun π ↦
    (perm_finTwo_eq_one_or_swap π).elim (fun h ↦ h ▸ (pStabilizer P).one_mem)
      fun h ↦ h ▸ exists_actSemirigid_not_isSemirigidPart.2.2.1
  have eAut := ((mulAut_presentationSemigroup_mulEquiv P).trans
    (MulEquiv.subgroupCongr htop)).trans Subgroup.topEquiv
  refine ⟨hcard, h3.1, h3.2, exists_actSemirigid_not_isSemirigidPart.2.1,
    exists_actSemirigid_not_isSemirigidPart.2.2.2.2, exists_actSemirigid_not_isSemirigidPart.1,
    htop, ⟨eAut⟩,
    by rw [Fintype.card_congr eAut.toEquiv, Fintype.card_perm, Fintype.card_fin]; decide,
    by rw [show 2 ^ 2 + 1 = 5 by decide, show 7 - 2 = 5 by decide, Nat.stirlingSecond_self]
       norm_num [Nat.factorial],
    table3_concrete_values.2.2.2.2.1.1, fun ⟨m, hm⟩ ↦ by
      rw [table3_concrete_values.2.2.2.2.1.1] at hm
      have : (2 : ℤ) * m = 2398741 := by exact_mod_cast (by linarith : (2 : ℚ) * m = 2398741)
      omega⟩

/-- **Example 5 (`\label{ex5}`, lines 709–712)**: At `n = 6`, `countUpperBound 6 = 4650` captures
all `d = 1` terms, while `d = 2` contributes `1` from `r = 2, k = 3` (`2^1`) and `20` from
`r = 3, k = 2` (`1^1 2^1`), yielding `ThreeNilpSemigroup.tBar 6 = 4650 + 1 + 20 = 4671`. -/
theorem ex5_orderSix :
    countUpperBound 6 = 4650 ∧
    (∑ π : Equiv.Perm (Fin 2),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        cAction (Fin 2) π • P = P ∧ #P.parts = 3 ∧ ¬ IsActSemirigid π P} : ℚ)) / (2 ! : ℚ) = 1 ∧
    (∑ π : Equiv.Perm (Fin 3),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 3 × Fin 3)) |
        cAction (Fin 3) π • P = P ∧ #P.parts = 2 ∧ ¬ IsActSemirigid π P} : ℚ)) / (3 ! : ℚ) =
      20 ∧
    ThreeNilpSemigroup.tBar 6 = 4671 :=
  ⟨table3_concrete_values.2.2.2.1.1, nonBF_finTwo_rank_three, nonBF_finThree_rank_two, by
    exact_mod_cast (by
      rw [tBar_eq_countUpperBound_add_nonBF, table3_concrete_values.2.2.2.1.1,
        show Finset.Icc 1 (6 - 2) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        nonBF_finOne_zero (by decide), nonBF_finTwo_rank_three, nonBF_finThree_rank_two,
        nonBF_rank_one_zero 4]; norm_num : (ThreeNilpSemigroup.tBar 6 : ℚ) = 4671)⟩

/-- **Example 6 (`\label{ex6}`, lines 735–754)**: At `n = 7`, `countUpperBound 7 = 2398741 / 2`
(`1199370.5`), and the `d > 1` excess contributions are `91 + 410 + 10 = 511` (`r = 4, k = 2`),
`100 + 7 = 107` (`r = 3, k = 3`), and `1 / 2` (`r = 2, k = 4`), totaling `618.5` (`1237 / 2`)
and yielding `ThreeNilpSemigroup.tBar 7 = 1199989`. -/
theorem ex6_orderSeven :
    countUpperBound 7 = 2398741 / 2 ∧
    (((3 : ℚ) ^ (oneTwoPartition 2 1).betaD 2 - 1) / 2) /
        ((oneTwoPartition 2 1).weight : ℚ) = 91 ∧
    (((3 : ℚ) ^ (oneTwoPartition 0 2).betaD 2 - 1) / 2) /
        ((oneTwoPartition 0 2).weight : ℚ) = 410 ∧
    (((3 : ℚ) ^ (Nat.Partition.indiscrete 4).betaD 2 - 1) / 2) /
        ((Nat.Partition.indiscrete 4).weight : ℚ) = 10 ∧
    (∑ π : Equiv.Perm (Fin 4),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 4 × Fin 4)) |
        cAction (Fin 4) π • P = P ∧ #P.parts = 2 ∧ ¬ IsActSemirigid π P} : ℚ)) / (4 ! : ℚ) =
      511 ∧
    (((2 : ℚ) ^ ((oneTwoPartition 1 1).beta + (oneTwoPartition 1 1).betaD 2) -
        (2 : ℚ) ^ (oneTwoPartition 1 1).beta - (3 : ℚ) ^ (oneTwoPartition 1 1).betaD 2 + 1) /
        2) / ((oneTwoPartition 1 1).weight : ℚ) = 100 ∧
    (((4 : ℚ) ^ (Nat.Partition.indiscrete 3).betaD 3 - 1) / 3) /
        ((Nat.Partition.indiscrete 3).weight : ℚ) = 7 ∧
    (∑ π : Equiv.Perm (Fin 3),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 3 × Fin 3)) |
        cAction (Fin 3) π • P = P ∧ #P.parts = 3 ∧ ¬ IsActSemirigid π P} : ℚ)) / (3 ! : ℚ) =
      107 ∧
    (∑ π : Equiv.Perm (Fin 2),
      (#{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
        cAction (Fin 2) π • P = P ∧ #P.parts = 4 ∧ ¬ IsActSemirigid π P} : ℚ)) / (2 ! : ℚ) =
      1 / 2 ∧
    ThreeNilpSemigroup.tBar 7 = 1199989 := by
  have hex4 : nonBF 4 2 = 511 := by
    rw [nonBF_rank_two_list, show enumPartitionLists 4 = [[4], [3, 1], [2, 2], [2, 1, 1],
      [1, 1, 1, 1]] by decide]; norm_num [listBetaD, listWeight, Nat.factorial]
  have hex3 : nonBF 3 3 = 107 := by
    rw [nonBF_rank_three_list, show enumPartitionLists 3 = [[3], [2, 1], [1, 1, 1]] by decide]
    norm_num [listBeta, listBetaD, listWeight, Nat.factorial]
  have hex2 : nonBF 2 4 = 1 / 2 := by
    have hflt : (Finset.univ.filter fun
        P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
        cAction (Fin 2) (Equiv.swap 0 1) • P = P ∧ #P.parts = 4 ∧
          ¬ IsActSemirigid (Equiv.swap 0 1) P) = {discretePartition (Fin 2)} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hcard, _⟩ ↦ PartialFinpartition.parts_injective ?_, fun h ↦ h ▸
        ⟨exists_actSemirigid_not_isSemirigidPart.2.2.1, by decide,
          exists_actSemirigid_not_isSemirigidPart.2.2.2.1⟩⟩
      have hpos : ∀ B ∈ P.parts, 1 ≤ #(id B) := fun B hB ↦
        Finset.card_pos.2 (P.nonempty_of_mem_parts hB)
      have hone := (Finset.sum_eq_sum_iff_of_le hpos).1 (le_antisymm (Finset.sum_le_sum hpos) (by
        rw [← Finset.card_biUnion P.disjoint, Finset.sum_const, smul_eq_mul, mul_one, hcard]
        exact (Finset.card_le_card (Finset.biUnion_subset.2 fun _ hB ↦ P.le hB)).trans
          (by decide) : ∑ B ∈ P.parts, #(id B) ≤ ∑ _B ∈ P.parts, 1))
      exact Finset.eq_of_subset_of_card_le (fun B hB ↦ by
        obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hone B hB).symm
        exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩) (by rw [hcard]; decide)
    rw [nonBF_finTwo_eq, hflt, Finset.card_singleton, Nat.cast_one]
  refine ⟨table3_concrete_values.2.2.2.2.1.1,
    by rw [betaD_two_one_two_type, weight_one_two_type]; norm_num [Nat.factorial],
    by rw [betaD_two_one_two_type, weight_one_two_type]; norm_num [Nat.factorial],
    by rw [betaD_eq_listBetaD_of_coe 2 _ [4] (by simp), weight_eq_listWeight_of_coe _ [4]
         (by simp)]; norm_num [listBetaD, listWeight, Nat.factorial],
    hex4,
    by rw [beta_one_two_type, betaD_two_one_two_type, weight_one_two_type]
       norm_num [Nat.factorial],
    by rw [betaD_eq_listBetaD_of_coe 3 _ [3] (by simp), weight_eq_listWeight_of_coe _ [3]
         (by simp)]; norm_num [listBetaD, listWeight, Nat.factorial],
    hex3, hex2, by exact_mod_cast (by
      rw [tBar_eq_countUpperBound_add_nonBF, table3_concrete_values.2.2.2.2.1.1,
        show Finset.Icc 1 (7 - 2) = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, nonBF_finOne_zero (by decide), hex2,
        hex3, hex4, nonBF_rank_one_zero 5]; norm_num : (ThreeNilpSemigroup.tBar 7 : ℚ) = 1199989)⟩

end FastEvalTable3AndExamples

end Papers.arxiv_2411_00466

end
