module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.SharpP
public import Papers.arxiv_2406_17613.ColumnSum

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Combinatorial Factorization Sets and `#P` Complexity of Column Sums

Formalizes Section 3 and Appendix B.2 of
`arXiv:2406.17613v1` under standard Lean axioms on `Equiv.Perm (Fin n)`, `Nat.Partition`,
`TauCeti.productOneTriples`, `Computability.ComputableInPolyTime`, `InP`, `InNP`, and `InSharpP`.

## Main declarations

- `Papers.arxiv_2406_17613.factPrime`, `Papers.arxiv_2406_17613.factTriples`,
  `Papers.arxiv_2406_17613.canonicalClassRep`, `Papers.arxiv_2406_17613.factUnion`,
  `Papers.arxiv_2406_17613.card_factUnion_eq_columnSumNat`,
  `Papers.arxiv_2406_17613.columnSum_eq_card_factUnion`.
- `Papers.arxiv_2406_17613.UnaryPartitionInput`, `Papers.arxiv_2406_17613.encodeUnaryPartition`,
  `Papers.arxiv_2406_17613.computableInPolyTime_memConjClass`,
  `Papers.arxiv_2406_17613.computableInPolyTime_permMul`,
  `Papers.arxiv_2406_17613.computableInPolyTime_permTrans`,
  `Papers.arxiv_2406_17613.factTriples_inSharpP`,
  `Papers.arxiv_2406_17613.columnSumNat_inSharpP`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 3.1 (`\eqref{Cmunulam}`, `\eqref{cmunulam}`, `\eqref{eq:combiCol}`, `\eqref{eq:sTTmu}`,
    `\eqref{CClam}`, Theorem 1 `\label{sumF}`): `classStructureConstant_eq_inv_classSize_mul_delta`,
    `classStructureConstant_eq_inv_classSize_mul_sum_delta`,
    `groupAlgebraDelta_of_mul_centralClassSum`, `factPrime`, `factPrimeEquivMulMem`,
    `filter_mem_carrier_mul_eq_one`, `factTriples`, `card_factTriples_symm`, `canonicalClassRep`,
    `factUnion`, `columnSum_eq_card_factUnion`.
  - Section 3.2 & Appendix B.2 (Theorem 2 `\label{theo:Cmunulam}`, Lemma 1 `\label{lemclass}`,
    Lemma 2 `\label{lemcompo}`, Theorem 3 `\label{theo:RIBn}`, lines 787–804 & 849):
    `encodeUnaryPartition`, `encodeUnaryPartitionTriple`, `encodePermInput`,
    `computableInPolyTime_memConjClass`, `computableInPolyTime_permMul`,
    `computableInPolyTime_permTrans`, `factTriples_inSharpP`, `factTriples_nonempty_inNP`,
    `columnSumNat_inSharpP`, `factUnion_nonempty_inNP`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_17613

open Computability Equiv
open scoped BigOperators MonoidAlgebra Nat

/-! ### 1. Class-Algebra Delta Identities and Factorization Sets -/

private lemma centralClassSum_eq_sum_filter (k : Type*) [Semiring k] {n : ℕ} (μ : n.Partition) :
    centralClassSum k μ = ∑ σ ∈ (by classical exact Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ ∈ (conjClassOfPartition μ).carrier), MonoidAlgebra.of k (Perm (Fin n)) σ := by
  classical
  rw [centralClassSum_def, TauCeti.classSum_eq_sum]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

/-- Conjugation invariance $\delta(\gamma \sigma \gamma^{-1} T_\nu T_\lambda) =
\delta(\sigma T_\nu T_\lambda)$. -/
theorem groupAlgebraDelta_of_mul_centralClassSum_conj (k : Type*) [CommSemiring k] {n : ℕ}
    (ν lam : n.Partition) (σ γ : Perm (Fin n)) :
    groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) (γ * σ * γ⁻¹) *
        centralClassSum k ν * centralClassSum k lam) =
      groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ *
        centralClassSum k ν * centralClassSum k lam) := by
  let e := MonoidAlgebra.of k (Perm (Fin n)); let T : n.Partition → _ := centralClassSum k
  have hc (μ : n.Partition) : T μ * e γ = e γ * T μ := by
    dsimp only [T, e]; rw [centralClassSum_def]; exact TauCeti.classSum_commutes (k := k) _ γ
  calc groupAlgebraDelta (e (γ * σ * γ⁻¹) * T ν * T lam)
    _ = groupAlgebraDelta (e γ * (e (σ * γ⁻¹) * T ν * T lam)) := by
        simp only [e, map_mul, mul_assoc]
    _ = groupAlgebraDelta (e (σ * γ⁻¹) * T ν * (T lam * e γ)) := by
        rw [groupAlgebraDelta_mul_comm]; simp only [mul_assoc]
    _ = _ := by
        rw [hc lam, ← mul_assoc (e (σ * γ⁻¹) * _), mul_assoc (e (σ * γ⁻¹)), hc ν, ← mul_assoc]
        dsimp only [e]; rw [← map_mul, mul_assoc σ, inv_mul_cancel, mul_one]

/-- Constancy of $\sigma \mapsto \delta(\sigma T_\nu T_\lambda)$ on $\mathcal{C}_\mu$. -/
theorem groupAlgebraDelta_of_mul_centralClassSum_eq_of_mem_carrier (k : Type*) [CommSemiring k]
    {n : ℕ} {μ : n.Partition} (ν lam : n.Partition) {σ σ' : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition μ).carrier) (hσ' : σ' ∈ (conjClassOfPartition μ).carrier) :
    groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ' *
        centralClassSum k ν * centralClassSum k lam) =
      groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ *
        centralClassSum k ν * centralClassSum k lam) := by
  obtain ⟨γ, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    ((ConjClasses.mem_carrier_iff_mk_eq.mp hσ).trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hσ').symm))
  exact groupAlgebraDelta_of_mul_centralClassSum_conj k ν lam σ γ

/-- Representative-fixed factorization set $\mathrm{Fact}'(\mu; \nu, \lambda)$. -/
@[expose] noncomputable def factPrime {n : ℕ} (σ_μ : Perm (Fin n)) (ν lam : n.Partition) :
    Finset (Perm (Fin n) × Perm (Fin n)) := by
  classical exact {p ∈ Finset.univ | p.1 ∈ (conjClassOfPartition ν).carrier ∧
    p.2 ∈ (conjClassOfPartition lam).carrier ∧ σ_μ * p.1 * p.2 = 1}

theorem factPrime_def {n : ℕ} (σ_μ : Perm (Fin n)) (ν lam : n.Partition) :
    factPrime σ_μ ν lam = (by classical exact {p ∈ Finset.univ |
      p.1 ∈ (conjClassOfPartition ν).carrier ∧
        p.2 ∈ (conjClassOfPartition lam).carrier ∧ σ_μ * p.1 * p.2 = 1}) := rfl

@[simp, grind =]
theorem mem_factPrime {n : ℕ} {σ_μ : Perm (Fin n)} {ν lam : n.Partition}
    {p : Perm (Fin n) × Perm (Fin n)} :
    p ∈ factPrime σ_μ ν lam ↔ p.1 ∈ (conjClassOfPartition ν).carrier ∧
      p.2 ∈ (conjClassOfPartition lam).carrier ∧ σ_μ * p.1 * p.2 = 1 := by
  classical simp [factPrime_def]

/-- Expanding $T_\nu, T_\lambda$ identifies $\delta(\sigma_\mu^* T_\nu T_\lambda)$ with
`(factPrime σ_μ ν lam).card`. -/
theorem groupAlgebraDelta_of_mul_centralClassSum_eq_card_factPrime (k : Type*) [Semiring k]
    {n : ℕ} (σ_μ : Perm (Fin n)) (ν lam : n.Partition) :
    groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ_μ *
        centralClassSum k ν * centralClassSum k lam) = ((factPrime σ_μ ν lam).card : k) := by
  classical
  rw [centralClassSum_eq_sum_filter k ν, centralClassSum_eq_sum_filter k lam,
    Finset.mul_sum, groupAlgebraDelta_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul, groupAlgebraDelta_sum, ← map_mul, groupAlgebraDelta_of]
  rw [Finset.sum_comm, ← Finset.sum_product']
  have hsub : factPrime σ_μ ν lam =
      ((Finset.univ.filter fun σ : Perm (Fin n) ↦ σ ∈ (conjClassOfPartition ν).carrier) ×ˢ
        (Finset.univ.filter fun τ : Perm (Fin n) ↦ τ ∈ (conjClassOfPartition lam).carrier)).filter
        fun p ↦ σ_μ * p.1 * p.2 = 1 := by ext ⟨σ, τ⟩; simp [and_assoc]
  rw [hsub, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- For $\sigma_\mu \in \mathcal{C}_\mu$, `(factPrime σ_μ ν lam).card` equals
`classStructureConstant ν lam μ`. -/
theorem card_factPrime_eq_classStructureConstant {n : ℕ} {μ : n.Partition} {σ_μ : Perm (Fin n)}
    (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier) (ν lam : n.Partition) :
    (factPrime σ_μ ν lam).card = classStructureConstant ν lam μ := by
  classical
  let S := Finset.univ.filter fun ρ : Perm (Fin n) ↦ ρ ∈ (conjClassOfPartition μ).carrier
  let T : n.Partition → _ := centralClassSum ℕ
  have hS : S.card = classSize μ := by
    rw [classSize_def, ← Fintype.card_eq_nat_card, Fintype.card_of_subtype S (by simp [S])]
  have hsum : groupAlgebraDelta (T μ * T ν * T lam) = S.card * (factPrime σ_μ ν lam).card := by
    dsimp only [T]; rw [centralClassSum_eq_sum_filter ℕ μ, Finset.sum_mul, Finset.sum_mul,
      groupAlgebraDelta_sum, Finset.sum_congr rfl fun ρ hρ ↦ by
        rw [groupAlgebraDelta_of_mul_centralClassSum_eq_of_mem_carrier ℕ ν lam hσ
            (Finset.mem_filter.mp hρ).2,
          groupAlgebraDelta_of_mul_centralClassSum_eq_card_factPrime, Nat.cast_id],
      Finset.sum_const, smul_eq_mul]
  have htri : groupAlgebraDelta (T μ * T ν * T lam) =
      classSize μ * classStructureConstant ν lam μ := by
    dsimp only [T]; rw [mul_assoc, groupAlgebraDelta_mul_comm,
      groupAlgebraDelta_triple_centralClassSum ℕ ν lam μ]; simp
  rw [hS, htri] at hsum; exact Nat.eq_of_mul_eq_mul_left (classSize_pos μ) hsum.symm

/-- Representative evaluation $\delta(\sigma_\mu T_\nu T_\lambda) = C_{\nu \lambda}^{\;\;\;\mu}$. -/
theorem groupAlgebraDelta_of_mul_centralClassSum (k : Type*) [Semiring k] {n : ℕ}
    {μ : n.Partition} {σ_μ : Perm (Fin n)} (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier)
    (ν lam : n.Partition) :
    groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ_μ *
        centralClassSum k ν * centralClassSum k lam) = (classStructureConstant ν lam μ : k) := by
  rw [groupAlgebraDelta_of_mul_centralClassSum_eq_card_factPrime,
    card_factPrime_eq_classStructureConstant hσ]

/-- Over $\mathbb{Q}$, $C_{\nu \lambda}^{\;\;\;\mu} = |\mathcal{C}_\mu|^{-1}
\delta(T_\nu T_\lambda T_\mu) = |\mathcal{C}_\mu|^{-1} \delta(T_\mu T_\nu T_\lambda)$. -/
theorem classStructureConstant_eq_inv_classSize_mul_delta {n : ℕ} (μ ν lam : n.Partition) :
    (classStructureConstant ν lam μ : ℚ) = (1 / (classSize μ : ℚ)) *
        groupAlgebraDelta (centralClassSum ℚ ν * centralClassSum ℚ lam * centralClassSum ℚ μ) ∧
      (1 / (classSize μ : ℚ)) *
          groupAlgebraDelta (centralClassSum ℚ ν * centralClassSum ℚ lam * centralClassSum ℚ μ) =
        (1 / (classSize μ : ℚ)) * groupAlgebraDelta (centralClassSum ℚ μ * centralClassSum ℚ ν *
          centralClassSum ℚ lam) := by
  have hcs : (classSize μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'
  refine ⟨by rw [groupAlgebraDelta_triple_centralClassSum]; field_simp, congrArg _ ?_⟩
  rw [groupAlgebraDelta_mul_comm (centralClassSum ℚ ν * centralClassSum ℚ lam), ← mul_assoc]

/-- Class-average formula $C_{\nu \lambda}^{\;\;\;\mu} = |\mathcal{C}_\mu|^{-1}
\sum_{\sigma \in \mathcal{C}_\mu} \delta(\sigma T_\nu T_\lambda)$. -/
theorem classStructureConstant_eq_inv_classSize_mul_sum_delta {n : ℕ} (μ ν lam : n.Partition) :
    (classStructureConstant ν lam μ : ℚ) = (1 / (classSize μ : ℚ)) *
      ∑ σ ∈ (by classical exact Finset.univ.filter fun σ : Perm (Fin n) ↦
          σ ∈ (conjClassOfPartition μ).carrier),
        groupAlgebraDelta (MonoidAlgebra.of ℚ (Perm (Fin n)) σ *
          centralClassSum ℚ ν * centralClassSum ℚ lam) := by
  classical
  obtain ⟨h1, h2⟩ := classStructureConstant_eq_inv_classSize_mul_delta μ ν lam
  rw [h1, h2, centralClassSum_eq_sum_filter ℚ μ, Finset.sum_mul, Finset.sum_mul,
    groupAlgebraDelta_sum]

/-- Right-factor expansion of $\delta(\sigma_\mu^* T_\nu T_\lambda)$ over $\mathcal{C}_\lambda$. -/
theorem groupAlgebraDelta_of_mul_centralClassSum_eq_sum_right (k : Type*) [Semiring k] {n : ℕ}
    (σ_μ : Perm (Fin n)) (ν lam : n.Partition) :
    groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ_μ *
        centralClassSum k ν * centralClassSum k lam) =
      ∑ τ ∈ (by classical exact Finset.univ.filter fun τ : Perm (Fin n) ↦
          τ ∈ (conjClassOfPartition lam).carrier),
        groupAlgebraDelta (MonoidAlgebra.of k (Perm (Fin n)) σ_μ *
          centralClassSum k ν * MonoidAlgebra.of k (Perm (Fin n)) τ) := by
  classical
  rw [centralClassSum_eq_sum_filter k lam, Finset.mul_sum, groupAlgebraDelta_sum]

/-- Bijection between `factPrime σ_μ ν lam` and
$\{\sigma \in \mathcal{C}_\nu \mid \sigma_\mu^* \sigma \in \mathcal{C}_\lambda\}$. -/
noncomputable def factPrimeEquivMulMem {n : ℕ} (σ_μ : Perm (Fin n)) (ν lam : n.Partition) :
    factPrime σ_μ ν lam ≃ {σ : Perm (Fin n) //
      σ ∈ (conjClassOfPartition ν).carrier ∧ σ_μ * σ ∈ (conjClassOfPartition lam).carrier} where
  toFun p := ⟨p.1.1, (mem_factPrime.mp p.2).1, by
    obtain ⟨_, hτ, hprod⟩ := mem_factPrime.mp p.2
    rwa [eq_inv_of_mul_eq_one_left hprod, inv_mem_carrier_conjClassOfPartition_iff]⟩
  invFun σ := ⟨(σ.1, (σ_μ * σ.1)⁻¹), mem_factPrime.mpr
    ⟨σ.2.1, inv_mem_carrier_conjClassOfPartition_iff.mpr σ.2.2, mul_inv_cancel (σ_μ * σ.1)⟩⟩
  left_inv p :=
    Subtype.ext (Prod.ext rfl (eq_inv_of_mul_eq_one_right (mem_factPrime.mp p.2).2.2).symm)
  right_inv _ := rfl

/-- Cardinality of $\{\sigma \in \mathcal{C}_\nu \mid \sigma_\mu^* \sigma \in \mathcal{C}_\lambda\}$
equals `(factPrime σ_μ ν lam).card` and $C_{\nu \lambda}^{\;\;\;\mu}$. -/
theorem card_filter_mul_mem_carrier_eq_classStructureConstant {n : ℕ} {μ : n.Partition}
    {σ_μ : Perm (Fin n)} (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier) (ν lam : n.Partition) :
    (by classical exact (Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ ∈ (conjClassOfPartition ν).carrier ∧
          σ_μ * σ ∈ (conjClassOfPartition lam).carrier).card) = (factPrime σ_μ ν lam).card ∧
      (factPrime σ_μ ν lam).card = classStructureConstant ν lam μ := by
  classical
  refine ⟨?_, card_factPrime_eq_classStructureConstant hσ ν lam⟩
  rw [← Fintype.card_coe (factPrime σ_μ ν lam), Fintype.card_congr (factPrimeEquivMulMem σ_μ ν lam),
    Fintype.card_of_subtype (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ ∈ (conjClassOfPartition ν).carrier ∧ σ_μ * σ ∈ (conjClassOfPartition lam).carrier)
      (by simp)]

/-- Singleton reduction $\{\sigma \in \mathcal{C}_\mu \mid \sigma_\mu \sigma = 1\} =
\{\sigma_\mu^{-1}\}$. -/
theorem filter_mem_carrier_mul_eq_one {n : ℕ} {μ : n.Partition} {σ_μ : Perm (Fin n)}
    (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier) :
    (by classical exact Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ ∈ (conjClassOfPartition μ).carrier ∧ σ_μ * σ = 1 : Finset (Perm (Fin n))) =
      {σ_μ⁻¹} := by
  classical
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, hm⟩ ↦ eq_inv_of_mul_eq_one_right hm,
    fun h ↦ h ▸ ⟨inv_mem_carrier_conjClassOfPartition_iff.mpr hσ, mul_inv_cancel σ_μ⟩⟩

/-- Symmetric triple factorization set $\mathrm{Fact}(\mu, \nu, \lambda)$. -/
@[expose] noncomputable def factTriples {n : ℕ} (μ ν lam : n.Partition) :
    Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) := by
  classical exact {t ∈ Finset.univ | t.1 ∈ (conjClassOfPartition μ).carrier ∧
    t.2.1 ∈ (conjClassOfPartition ν).carrier ∧
    t.2.2 ∈ (conjClassOfPartition lam).carrier ∧ t.1 * t.2.1 * t.2.2 = 1}

theorem factTriples_def {n : ℕ} (μ ν lam : n.Partition) :
    factTriples μ ν lam = (by classical exact {t ∈ Finset.univ |
      t.1 ∈ (conjClassOfPartition μ).carrier ∧ t.2.1 ∈ (conjClassOfPartition ν).carrier ∧
        t.2.2 ∈ (conjClassOfPartition lam).carrier ∧ t.1 * t.2.1 * t.2.2 = 1}) := rfl

@[simp, grind =]
theorem mem_factTriples {n : ℕ} {μ ν lam : n.Partition}
    {t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)} :
    t ∈ factTriples μ ν lam ↔ t.1 ∈ (conjClassOfPartition μ).carrier ∧
      t.2.1 ∈ (conjClassOfPartition ν).carrier ∧
      t.2.2 ∈ (conjClassOfPartition lam).carrier ∧ t.1 * t.2.1 * t.2.2 = 1 := by
  classical simp [factTriples_def]

/-- Componentwise inversion identifies `factTriples μ ν lam` with `TauCeti.productOneTriples`. -/
noncomputable def factTriplesEquivProductOneTriples {n : ℕ} (μ ν lam : n.Partition) :
    factTriples μ ν lam ≃ TauCeti.productOneTriples (conjClassOfPartition μ)
      (conjClassOfPartition ν) (conjClassOfPartition lam) where
  toFun t := ⟨(t.1.1⁻¹, t.1.2.1⁻¹, t.1.2.2⁻¹), by
    obtain ⟨h1, h2, h3, hm⟩ := mem_factTriples.mp t.2
    rw [TauCeti.mem_productOneTriples, ← ConjClasses.mem_carrier_iff_mk_eq,
      ← ConjClasses.mem_carrier_iff_mk_eq, ← ConjClasses.mem_carrier_iff_mk_eq]
    exact ⟨inv_mem_carrier_conjClassOfPartition_iff.mpr h1,
      inv_mem_carrier_conjClassOfPartition_iff.mpr h2,
      inv_mem_carrier_conjClassOfPartition_iff.mpr h3,
      by rw [show t.1.2.2⁻¹ * t.1.2.1⁻¹ * t.1.1⁻¹ = (t.1.1 * t.1.2.1 * t.1.2.2)⁻¹ by group,
          hm, inv_one]⟩⟩
  invFun t := ⟨(t.1.1⁻¹, t.1.2.1⁻¹, t.1.2.2⁻¹), by
    obtain ⟨h1, h2, h3, hm⟩ := TauCeti.mem_productOneTriples.mp t.2
    exact mem_factTriples.mpr ⟨inv_mem_carrier_conjClassOfPartition_iff.mpr
      (ConjClasses.mem_carrier_iff_mk_eq.mpr h1),
      inv_mem_carrier_conjClassOfPartition_iff.mpr (ConjClasses.mem_carrier_iff_mk_eq.mpr h2),
      inv_mem_carrier_conjClassOfPartition_iff.mpr (ConjClasses.mem_carrier_iff_mk_eq.mpr h3),
      by rw [show t.1.1⁻¹ * t.1.2.1⁻¹ * t.1.2.2⁻¹ = (t.1.2.2 * t.1.2.1 * t.1.1)⁻¹ by group,
          hm, inv_one]⟩⟩
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp

/-- Cardinality of `factTriples μ ν lam` equals $C_{\mu \nu \lambda}$. -/
@[simp, grind =]
theorem card_factTriples_eq_tripleStructureConstant {n : ℕ} (μ ν lam : n.Partition) :
    (factTriples μ ν lam).card = tripleStructureConstant μ ν lam := by
  rw [tripleStructureConstant_eq_card_productOneTriples, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (factTriplesEquivProductOneTriples μ ν lam)

/-- Multiplicative relation $|\mathrm{Fact}(\mu, \nu, \lambda)| = |\mathcal{C}_\mu|
C_{\nu \lambda}^{\;\;\;\mu} = |\mathcal{C}_\mu| |\mathrm{Fact}'(\mu; \nu, \lambda)|$. -/
theorem card_factTriples_eq_classSize_mul_card_factPrime {n : ℕ} {μ : n.Partition}
    {σ_μ : Perm (Fin n)} (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier) (ν lam : n.Partition) :
    (factTriples μ ν lam).card = classSize μ * classStructureConstant ν lam μ ∧
      classSize μ * classStructureConstant ν lam μ = classSize μ * (factPrime σ_μ ν lam).card :=
  ⟨by rw [card_factTriples_eq_tripleStructureConstant, tripleStructureConstant_rotate,
        tripleStructureConstant_def, mul_comm],
   by rw [card_factPrime_eq_classStructureConstant hσ]⟩

/-- Cyclic rotation $(\rho, \sigma, \tau) \mapsto (\sigma, \tau, \rho)$ on `factTriples`. -/
noncomputable def factTriplesRotateEquiv {n : ℕ} (μ ν lam : n.Partition) :
    factTriples μ ν lam ≃ factTriples ν lam μ where
  toFun t := ⟨(t.1.2.1, t.1.2.2, t.1.1), by
    obtain ⟨h1, h2, h3, hm⟩ := mem_factTriples.mp t.2
    have hr := eq_inv_of_mul_eq_one_right (by rwa [mul_assoc] at hm)
    exact mem_factTriples.mpr ⟨h2, h3, h1, by rw [hr]; group⟩⟩
  invFun t := ⟨(t.1.2.2, t.1.1, t.1.2.1), by
    obtain ⟨h1, h2, h3, hm⟩ := mem_factTriples.mp t.2
    have hr := eq_inv_of_mul_eq_one_right hm
    exact mem_factTriples.mpr ⟨h3, h1, h2, by rw [hr]; group⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma swapLeft_mem {n : ℕ} {μ ν lam : n.Partition}
    {t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)} (ht : t ∈ factTriples μ ν lam) :
    (t.2.1⁻¹, t.1⁻¹, t.2.2⁻¹) ∈ factTriples ν μ lam := by
  obtain ⟨h1, h2, h3, hm⟩ := mem_factTriples.mp ht
  have hrot : t.2.2 * (t.1 * t.2.1) = 1 := by rw [eq_inv_of_mul_eq_one_right hm, inv_mul_cancel]
  simp only [mem_factTriples, inv_mem_carrier_conjClassOfPartition_iff, h2, h1, h3, true_and]
  rw [show t.2.1⁻¹ * t.1⁻¹ * t.2.2⁻¹ = (t.2.2 * (t.1 * t.2.1))⁻¹ by group, hrot, inv_one]

/-- Transposition bijection $(\rho, \sigma, \tau) \mapsto (\sigma^{-1}, \rho^{-1}, \tau^{-1})$. -/
noncomputable def factTriplesSwapLeftEquiv {n : ℕ} (μ ν lam : n.Partition) :
    factTriples μ ν lam ≃ factTriples ν μ lam where
  toFun t := ⟨(t.1.2.1⁻¹, t.1.1⁻¹, t.1.2.2⁻¹), swapLeft_mem t.2⟩
  invFun t := ⟨(t.1.2.1⁻¹, t.1.1⁻¹, t.1.2.2⁻¹), swapLeft_mem t.2⟩
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp

/-- Full $S_3$ cardinality symmetries of `factTriples`. -/
theorem card_factTriples_symm {n : ℕ} (μ ν lam : n.Partition) :
    (factTriples μ ν lam).card = (factTriples ν lam μ).card ∧
      (factTriples μ ν lam).card = (factTriples ν μ lam).card ∧
      (factTriples μ ν lam).card = (factTriples μ lam ν).card := by
  simp only [card_factTriples_eq_tripleStructureConstant]
  exact ⟨tripleStructureConstant_rotate μ ν lam, tripleStructureConstant_comm_left μ ν lam,
    tripleStructureConstant_comm_right μ ν lam⟩

/-- `factTriples μ ν lam` is nonempty iff `factPrime σ_μ ν lam` is nonempty. -/
theorem factTriples_nonempty_iff_factPrime_nonempty {n : ℕ} {μ : n.Partition} {σ_μ : Perm (Fin n)}
    (hσ : σ_μ ∈ (conjClassOfPartition μ).carrier) (ν lam : n.Partition) :
    (factTriples μ ν lam).Nonempty ↔ (factPrime σ_μ ν lam).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, (card_factTriples_eq_classSize_mul_card_factPrime hσ
    ν lam).1.trans (card_factTriples_eq_classSize_mul_card_factPrime hσ ν lam).2,
    Nat.mul_pos_iff_of_pos_left (classSize_pos μ)]

/-! ### 2. Canonical Class Representatives, `factUnion`, and the Column-Sum Theorem -/

private def blockCyclePerm : (L : List ℕ) → Perm (Fin L.sum)
  | [] => 1
  | m :: ms =>
    (finCongr List.sum_cons.symm).permCongr (Perm.finSumPerm (finRotate m) (blockCyclePerm ms))

private lemma parts_partition_blockCyclePerm {L : List ℕ} (hpos : ∀ m ∈ L, 0 < m) :
    (blockCyclePerm L).partition.parts = Multiset.ofList L := by
  induction L with
  | nil => rw [blockCyclePerm, ← Perm.fullCycleType_def, Perm.fullCycleType_one]; rfl
  | cons m ms ih =>
    rw [blockCyclePerm, Perm.parts_partition_permCongr, Perm.parts_partition_finSumPerm,
      TauCeti.parts_partition_finRotate (hpos m List.mem_cons_self).ne',
      ih fun x hx ↦ hpos x (List.mem_cons_of_mem m hx)]; simp

private def sortedPartsDesc {n : ℕ} (μ : n.Partition) : List ℕ :=
  (List.range n).flatMap fun r ↦ List.replicate (μ.parts.count (n - r)) (n - r)

private lemma count_replicate_nat (k c m : ℕ) :
    (List.replicate c m).count k = if m = k then c else 0 := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.replicate_succ, List.count_cons, ih]; split_ifs <;> simp_all

private lemma range_sum_ite (m r₀ c : ℕ) (h : r₀ < m) :
    ((List.range m).map fun r ↦ if r = r₀ then c else 0).sum = c := by
  induction m with
  | zero => cases h
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
    · rw [List.sum_eq_zero fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hr
        split_ifs <;> omega]; simp
    · simp [hlt.ne', ih hlt]

private lemma ofList_sortedPartsDesc {n : ℕ} (μ : n.Partition) :
    Multiset.ofList (sortedPartsDesc μ) = μ.parts := by
  refine Multiset.ext.mpr fun k ↦ ?_; rw [Multiset.coe_count, sortedPartsDesc, List.count_flatMap]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [List.map_congr_left (g := fun r ↦ if r = n - k then μ.parts.count k else 0) fun r hr ↦ by
      have := List.mem_range.mp hr; dsimp only [Function.comp_apply]; rw [count_replicate_nat]
      by_cases hrk : r = n - k
      · subst hrk; simp [show n - (n - k) = k by omega]
      · simp [hrk, show n - r ≠ k by omega]]
    exact range_sum_ite n (n - k) (μ.parts.count k) (by omega)
  · rw [Multiset.count_eq_zero.mpr fun hm ↦ hk ⟨μ.parts_pos hm,
      (Multiset.le_sum_of_mem hm).trans_eq μ.parts_sum⟩]
    exact List.sum_eq_zero fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; dsimp only [Function.comp_apply]
      rw [count_replicate_nat]; have := List.mem_range.mp hr; split_ifs <;> omega

private lemma sum_sortedPartsDesc {n : ℕ} (μ : n.Partition) : (sortedPartsDesc μ).sum = n := by
  rw [← Multiset.sum_coe, ofList_sortedPartsDesc, μ.parts_sum]

private lemma length_sortedPartsDesc {n : ℕ} (μ : n.Partition) :
    (sortedPartsDesc μ).length = μ.parts.card := by rw [← Multiset.coe_card, ofList_sortedPartsDesc]

private lemma pos_of_mem_sortedPartsDesc {n : ℕ} (μ : n.Partition) {m : ℕ}
    (hm : m ∈ sortedPartsDesc μ) : 0 < m :=
  μ.parts_pos (by rw [← ofList_sortedPartsDesc μ]; exact Multiset.mem_coe.mpr hm)

/-- Canonical representative of $\mathcal{C}_\mu$ acting by contiguous cyclic rotations. -/
def canonicalClassRep {n : ℕ} (μ : n.Partition) :
    {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier} :=
  ⟨(finCongr (sum_sortedPartsDesc μ)).permCongr (blockCyclePerm (sortedPartsDesc μ)), by
    rw [mem_carrier_conjClassOfPartition_iff, Perm.parts_partition_permCongr,
      parts_partition_blockCyclePerm (fun _ hm ↦ pos_of_mem_sortedPartsDesc μ hm),
      ofList_sortedPartsDesc]⟩

/-- The canonical representative `canonicalClassRep μ` lies in $\mathcal{C}_\mu$. -/
theorem canonicalClassRep_mem {n : ℕ} (μ : n.Partition) :
    (canonicalClassRep μ).1 ∈ (conjClassOfPartition μ).carrier := (canonicalClassRep μ).2

/-- Disjoint union $\mathrm{Fact}(\lambda) = \bigsqcup_{\mu \vdash n}
\mathrm{Fact}'(\mu; \mu, \lambda)$. -/
@[expose] noncomputable def factUnion {n : ℕ}
    (rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) : Finset (Perm (Fin n) × Perm (Fin n)) :=
  Finset.univ.biUnion fun μ ↦ factPrime (rep μ).1 μ lam

theorem factUnion_def {n : ℕ}
    (rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) :
    factUnion rep lam = Finset.univ.biUnion fun μ ↦ factPrime (rep μ).1 μ lam := rfl

@[simp, grind =]
theorem mem_factUnion {n : ℕ}
    {rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier}}
    {lam : n.Partition} {p : Perm (Fin n) × Perm (Fin n)} :
    p ∈ factUnion rep lam ↔ ∃ μ : n.Partition, p ∈ factPrime (rep μ).1 μ lam := by
  simp [factUnion_def]

/-- Pairwise disjointness of `factPrime (rep μ).1 μ lam` across $\mu \vdash n$. -/
theorem pairwiseDisjoint_factPrime {n : ℕ}
    (rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset n.Partition))
      (fun μ ↦ factPrime (rep μ).1 μ lam) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (Nat.Partition.ext
    ((mem_carrier_conjClassOfPartition_iff.mp (mem_factPrime.mp hp₁).1).symm.trans
      (mem_carrier_conjClassOfPartition_iff.mp (mem_factPrime.mp hp₂).1)))

/-- `(factUnion rep lam).card = columnSumNat lam` for any choice of class representatives `rep`. -/
@[simp, grind =]
theorem card_factUnion_eq_columnSumNat {n : ℕ}
    (rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) : (factUnion rep lam).card = columnSumNat lam := by
  rw [factUnion_def, Finset.card_biUnion (pairwiseDisjoint_factPrime rep lam), columnSumNat_def]
  exact Finset.sum_congr rfl fun μ _ ↦ card_factPrime_eq_classStructureConstant (rep μ).2 μ lam

/-- Independence of `(factUnion rep lam).card` from the choice of representatives `rep`. -/
theorem card_factUnion_congr {n : ℕ}
    (rep₁ rep₂ : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) : (factUnion rep₁ lam).card = (factUnion rep₂ lam).card := by
  rw [card_factUnion_eq_columnSumNat, card_factUnion_eq_columnSumNat]

/-- Combinatorial column-sum identity $\sum_{R \vdash n} \widehat{\chi}^R(T_\lambda) =
|\mathrm{Fact}(\lambda)|$. -/
theorem columnSum_eq_card_factUnion {n : ℕ}
    (rep : ∀ μ : n.Partition, {σ : Perm (Fin n) // σ ∈ (conjClassOfPartition μ).carrier})
    (lam : n.Partition) : columnSum lam = ((factUnion rep lam).card : ℚ) := by
  rw [card_factUnion_eq_columnSumNat, cast_columnSumNat]

/-! ### 3. Unary Partition and Permutation Encodings -/

/-- Dependent pair $(n, \mu)$ of a degree $n \in \mathbb{N}$ and a partition $\mu \vdash n$. -/
abbrev UnaryPartitionInput : Type := Σ n : ℕ, n.Partition

/-- Unary Boolean encoding of $(n, \mu)$ with `true` runs separated by `false` delimiters. -/
@[expose] def encodeUnaryPartition (x : UnaryPartitionInput) : List Bool :=
  ((List.range x.1).flatMap fun r ↦
    List.replicate (x.2.parts.count (x.1 - r)) (x.1 - r)).flatMap
    fun m ↦ List.replicate m true ++ [false]

theorem encodeUnaryPartition_def (x : UnaryPartitionInput) :
    encodeUnaryPartition x = ((List.range x.1).flatMap fun r ↦
      List.replicate (x.2.parts.count (x.1 - r)) (x.1 - r)).flatMap
      fun m ↦ List.replicate m true ++ [false] := rfl

private lemma flatMap_unaryChunk_stats (L : List ℕ) :
    (L.flatMap fun m ↦ List.replicate m true ++ [false]).length = L.sum + L.length ∧
      (L.flatMap fun m ↦ List.replicate m true ++ [false]).count true = L.sum ∧
      (L.flatMap fun m ↦ List.replicate m true ++ [false]).count false = L.length := by
  induction L with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hl, ht, hf⟩ := ih
    simp only [List.flatMap_cons, List.length_append, List.count_append, List.count_replicate,
      hl, ht, hf]; simp; omega

@[simp, grind =]
theorem length_encodeUnaryPartition (x : UnaryPartitionInput) :
    (encodeUnaryPartition x).length = x.1 + x.2.parts.card := by
  change ((sortedPartsDesc x.2).flatMap _).length = _
  rw [(flatMap_unaryChunk_stats _).1, sum_sortedPartsDesc, length_sortedPartsDesc]

@[simp, grind =]
theorem count_true_encodeUnaryPartition (x : UnaryPartitionInput) :
    (encodeUnaryPartition x).count true = x.1 := by
  change ((sortedPartsDesc x.2).flatMap _).count true = _
  rw [(flatMap_unaryChunk_stats _).2.1, sum_sortedPartsDesc]

@[simp, grind =]
theorem count_false_encodeUnaryPartition (x : UnaryPartitionInput) :
    (encodeUnaryPartition x).count false = x.2.parts.card := by
  change ((sortedPartsDesc x.2).flatMap _).count false = _
  rw [(flatMap_unaryChunk_stats _).2.2, length_sortedPartsDesc]

/-- Lower bound $n \le |\mathrm{encodeUnaryPartition}(n, \mu)|$. -/
theorem le_length_encodeUnaryPartition (x : UnaryPartitionInput) :
    x.1 ≤ (encodeUnaryPartition x).length := by rw [length_encodeUnaryPartition]; omega

/-- Linear upper bound $|\mathrm{encodeUnaryPartition}(n, \mu)| \le 2 n$. -/
theorem length_encodeUnaryPartition_le (x : UnaryPartitionInput) :
    (encodeUnaryPartition x).length ≤ 2 * x.1 := by
  rw [length_encodeUnaryPartition]
  have hc : x.2.parts.card ≤ x.2.parts.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := x.2.parts) (a := 1) fun m hm ↦ x.2.parts_pos hm
  rw [x.2.parts_sum] at hc; omega

private def runBefore (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if w.getD i false then runBefore w i + 1 else 0

private lemma runBefore_le (w : List Bool) (t : ℕ) : runBefore w t ≤ t := by
  induction t with | zero => exact le_rfl | succ t ih => simp only [runBefore]; split_ifs <;> omega

private def countRuns (w : List Bool) (k : ℕ) : ℕ :=
  ((List.range w.length).filter fun idx ↦ !w.getD idx false && decide (runBefore w idx = k)).length

private lemma getD_rep_true_cons (m : ℕ) (rest : List Bool) :
    (∀ i < m, (List.replicate m true ++ false :: rest).getD i false = true) ∧
      (List.replicate m true ++ false :: rest).getD m false = false ∧
      ∀ j, (List.replicate m true ++ false :: rest).getD (m + 1 + j) false = rest.getD j false := by
  refine ⟨fun i hi ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate_of_lt hi]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega)]; simp [show m + 1 + j - m = j + 1 by omega]

private lemma runBefore_unaryChunk_prefix (m : ℕ) (rest : List Bool) :
    (∀ i ≤ m, runBefore (List.replicate m true ++ false :: rest) i = i) ∧
      ∀ j, runBefore (List.replicate m true ++ false :: rest) (m + 1 + j) = runBefore rest j := by
  obtain ⟨ht, hf, htl⟩ := getD_rep_true_cons m rest; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [runBefore, ht i (by omega), ih (by omega)]; rfl
  · induction j with
    | zero => dsimp only [Nat.add_zero, runBefore]; rw [hf]; rfl
    | succ j ih =>
      rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, runBefore, htl j, ih, runBefore]

private lemma countRuns_flatMap_unaryChunk (L : List ℕ) (k : ℕ) :
    countRuns (L.flatMap fun m ↦ List.replicate m true ++ [false]) k = L.count k := by
  induction L with
  | nil => simp [countRuns]
  | cons m ms ih =>
    let rest := ms.flatMap fun r ↦ List.replicate r true ++ [false]
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append]
    let w := List.replicate m true ++ false :: rest; change countRuns w k = (m :: ms).count k
    obtain ⟨ht, hf, htl⟩ := getD_rep_true_cons m rest
    obtain ⟨hpre, hpost⟩ := runBefore_unaryChunk_prefix m rest
    rw [countRuns, show w.length = (m + 1) + rest.length by simp [w]; omega,
      List.range_add, List.filter_append, List.length_append]
    have hL : ((List.range (m + 1)).filter fun i ↦
        !w.getD i false && decide (runBefore w i = k)).length = if m = k then 1 else 0 := by
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_eq_nil_iff.mpr
        fun i hi ↦ by dsimp only [w]; rw [ht i (List.mem_range.mp hi)]; simp,
        List.length_nil, zero_add, List.filter_cons, List.filter_nil]
      dsimp only [w]; rw [hf, hpre m le_rfl]; by_cases hmk : m = k <;> simp [hmk]
    have hR : (((List.range rest.length).map (m + 1 + ·)).filter fun i ↦
        !w.getD i false && decide (runBefore w i = k)).length = countRuns rest k := by
      rw [List.filter_map, List.length_map, countRuns]
      exact congrArg List.length (List.filter_congr fun j _ ↦ by
        dsimp only [Function.comp_apply, w]; rw [htl j, hpost j])
    rw [hL, hR, ih, List.count_cons]; by_cases hmk : m = k <;> simp [hmk]; omega

private lemma countRuns_encodeUnaryPartition (x : UnaryPartitionInput) (k : ℕ) :
    countRuns (encodeUnaryPartition x) k = x.2.parts.count k := by
  change countRuns ((sortedPartsDesc x.2).flatMap _) k = _
  rw [countRuns_flatMap_unaryChunk, ← Multiset.coe_count, ofList_sortedPartsDesc]

/-- `encodeUnaryPartition` is injective on `UnaryPartitionInput`. -/
theorem encodeUnaryPartition_injective : Function.Injective encodeUnaryPartition := by
  rintro ⟨n₁, μ₁⟩ ⟨n₂, μ₂⟩ h
  obtain rfl : n₁ = n₂ := by
    simpa [count_true_encodeUnaryPartition] using congrArg (fun w ↦ w.count true) h
  refine Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (Multiset.ext.mpr fun k ↦ ?_)))
  simpa [countRuns_encodeUnaryPartition] using congrArg (fun w ↦ countRuns w k) h

private lemma length_filterMap_bool_unit (l : List Bool) (v : Bool) :
    (l.filterMap fun b ↦ if b = v then some () else none).length = l.count v := by
  induction l with | nil => rfl | cons b _ ih => cases b <;> cases v <;> simp [ih]

/-- Extracting $n$ in unary from `encodeUnaryPartition` is polynomial-time computable. -/
theorem computableInPolyTime_unaryPartition_dim :
    ComputableInPolyTime encodeUnaryPartition unaryUnit (fun x ↦ x.1) := by
  refine (computableInPolyTime_filterMap fun b : Bool ↦ if b = true then some () else none).reencode
    fun x ↦ ?_
  rw [unaryUnit_def, ← count_true_encodeUnaryPartition x, ← length_filterMap_bool_unit]
  exact (List.eq_replicate_iff.mpr ⟨rfl, fun u _ ↦ Subsingleton.elim u ()⟩).symm

/-- Extracting $\ell(\mu)$ in unary from `encodeUnaryPartition` is polynomial-time computable. -/
theorem computableInPolyTime_unaryPartition_numParts :
    ComputableInPolyTime encodeUnaryPartition unaryUnit (fun x ↦ x.2.parts.card) := by
  refine (computableInPolyTime_filterMap
    fun b : Bool ↦ if b = false then some () else none).reencode fun x ↦ ?_
  rw [unaryUnit_def, ← count_false_encodeUnaryPartition x, ← length_filterMap_bool_unit]
  exact (List.eq_replicate_iff.mpr ⟨rfl, fun u _ ↦ Subsingleton.elim u ()⟩).symm

/-- Dependent triple $(n, (\mu, \nu, \lambda))$ of partitions of $n$. -/
abbrev UnaryPartitionTripleInput : Type := Σ n : ℕ, n.Partition × n.Partition × n.Partition

/-- Unary encoding of $(n, \mu, \nu, \lambda)$ via nested `encodeProdList`. -/
@[expose] def encodeUnaryPartitionTriple (x : UnaryPartitionTripleInput) :
    List (Bool ⊕ (Bool ⊕ Bool)) :=
  encodeProdList encodeUnaryPartition (encodeProdList encodeUnaryPartition encodeUnaryPartition)
    (⟨x.1, x.2.1⟩, (⟨x.1, x.2.2.1⟩, ⟨x.1, x.2.2.2⟩))

@[simp, grind =]
theorem length_encodeUnaryPartitionTriple (x : UnaryPartitionTripleInput) :
    (encodeUnaryPartitionTriple x).length = (encodeUnaryPartition ⟨x.1, x.2.1⟩).length +
      ((encodeUnaryPartition ⟨x.1, x.2.2.1⟩).length +
        (encodeUnaryPartition ⟨x.1, x.2.2.2⟩).length) := by simp [encodeUnaryPartitionTriple]

/-- `encodeUnaryPartitionTriple` has length bounded between $3 n$ and $6 n$. -/
theorem length_encodeUnaryPartitionTriple_bounds (x : UnaryPartitionTripleInput) :
    3 * x.1 ≤ (encodeUnaryPartitionTriple x).length ∧
      (encodeUnaryPartitionTriple x).length ≤ 6 * x.1 := by
  have h1 := le_length_encodeUnaryPartition ⟨x.1, x.2.1⟩
  have h2 := le_length_encodeUnaryPartition ⟨x.1, x.2.2.1⟩
  have h3 := le_length_encodeUnaryPartition ⟨x.1, x.2.2.2⟩
  have u1 := length_encodeUnaryPartition_le ⟨x.1, x.2.1⟩
  have u2 := length_encodeUnaryPartition_le ⟨x.1, x.2.2.1⟩
  have u3 := length_encodeUnaryPartition_le ⟨x.1, x.2.2.2⟩
  dsimp only at h1 h2 h3 u1 u2 u3; rw [length_encodeUnaryPartitionTriple]; omega

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hR : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha hL) (hb hR)

/-- `encodeUnaryPartitionTriple` is injective on `UnaryPartitionTripleInput`. -/
theorem encodeUnaryPartitionTriple_injective : Function.Injective encodeUnaryPartitionTriple := by
  rintro ⟨n₁, μ₁, ν₁, l₁⟩ ⟨n₂, μ₂, ν₂, l₂⟩ h
  have hp := encodeProdList_inj encodeUnaryPartition_injective
    (encodeProdList_inj encodeUnaryPartition_injective encodeUnaryPartition_injective) h
  cases congrArg Prod.fst hp; cases congrArg (Prod.fst ∘ Prod.snd) hp
  cases congrArg (Prod.snd ∘ Prod.snd) hp; rfl

/-- Row-major $n \times n$ Boolean matrix encoding of $\sigma \in S_n$. -/
@[expose] def permToBits {n : ℕ} (σ : Perm (Fin n)) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    if h : 0 < n then decide ((σ ⟨idx % n, Nat.mod_lt _ h⟩).1 = idx / n) else false

@[simp, grind =]
theorem length_permToBits {n : ℕ} (σ : Perm (Fin n)) : (permToBits σ).length = n * n := by
  simp [permToBits]

/-- Bit lookup at entry $(i, j)$ in `permToBits σ` decides whether $\sigma(j) = i$. -/
theorem getD_permToBits {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    (permToBits σ).getD (i.1 * n + j.1) false = decide (σ j = i) := by
  have hidx : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  have hmod : (i.1 * n + j.1) % n = j.1 := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
  simp only [permToBits, List.getElem_map, List.getElem_range, hn, ↓reduceDIte, Option.getD_some,
    hdiv]
  exact congrArg (fun x : Fin n ↦ decide ((σ x).1 = i.1))
    (@Fin.ext n ⟨(i.1 * n + j.1) % n, Nat.mod_lt _ hn⟩ j hmod)

theorem permToBits_injective {n : ℕ} : Function.Injective (permToBits (n := n)) := fun σ₁ σ₂ h ↦
  Equiv.ext fun j ↦ by
    have heq := congrArg (fun w ↦ w.getD ((σ₁ j).1 * n + j.1) false) h
    rw [getD_permToBits, getD_permToBits] at heq
    exact (of_decide_eq_true (heq.symm.trans (decide_eq_true rfl))).symm

/-- Dependent pair $(n, \sigma)$ of a degree $n$ and a permutation $\sigma \in S_n$. -/
abbrev PermInput : Type := Σ n : ℕ, Perm (Fin n)

/-- Canonical encoding of $(n, \sigma)$ pairing unary $n$ with `permToBits σ`. -/
@[expose] def encodePermInput (x : PermInput) : List (Unit ⊕ Bool) :=
  encodeProdList unaryUnit id (x.1, permToBits x.2)

@[simp, grind =]
theorem length_encodePermInput (x : PermInput) : (encodePermInput x).length = x.1 + x.1 * x.1 := by
  simp [encodePermInput]

/-- `encodePermInput` is injective on `PermInput`. -/
theorem encodePermInput_injective : Function.Injective encodePermInput := by
  rintro ⟨n₁, σ₁⟩ ⟨n₂, σ₂⟩ h
  have hp := encodeProdList_inj (fun a b hab ↦ by simpa using congrArg List.length hab)
    Function.injective_id h
  obtain rfl : n₁ = n₂ := congrArg Prod.fst hp
  exact Sigma.ext rfl (heq_of_eq (permToBits_injective (congrArg Prod.snd hp)))

/-- Input $(n, \sigma, \mu)$ for conjugacy-class membership testing. -/
abbrev PermPartitionInput : Type := Σ n : ℕ, Perm (Fin n) × n.Partition

/-- Encoding of $(n, \sigma, \mu)$ pairing `encodePermInput` with `encodeUnaryPartition`. -/
@[expose] def encodePermPartitionInput (x : PermPartitionInput) : List ((Unit ⊕ Bool) ⊕ Bool) :=
  encodeProdList encodePermInput encodeUnaryPartition (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)

/-- Input $(n, \gamma, \sigma)$ of two permutations in $S_n$ for composition. -/
abbrev PermPairInput : Type := Σ n : ℕ, Perm (Fin n) × Perm (Fin n)

/-- Encoding of $(n, \gamma, \sigma)$ pairing two `encodePermInput` codes. -/
@[expose] def encodePermPairInput (x : PermPairInput) : List ((Unit ⊕ Bool) ⊕ (Unit ⊕ Bool)) :=
  encodeProdList encodePermInput encodePermInput (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)

/-! ### 4. Polynomial-Time Permutation Primitives and `#P` Complexity -/

private abbrev idB : List Bool → List Bool := id
private abbrev Poly := @ComputableInPolyTime
private abbrev encBU := encodeProdList unaryUnit idB
private abbrev encBBU := encodeProdList encBU idB
private abbrev encBUU := encodeProdList encBU unaryUnit

section PolyHelpers
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : Poly ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (hf : Poly ea unaryUnit f) (hg : Poly ea unaryUnit g) :
    Poly ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : Poly ea idB f)
    (hg : Poly ea unaryUnit g) : Poly ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma ppull {ea' : α → List βΓ} {p : α → β} {f : β → γ} (hf : Poly eb ec f)
    (hp : ∀ x, ea' x = eb (p x)) : Poly ea' ec (fun x ↦ f (p x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa only [hp x] using M.outputsFun (p x) }⟩
private lemma ppush {ec' : γ → List βΓ} {f : α → β} {q : α → γ} (hf : Poly ea eb f)
    (hq : ∀ x, ec' (q x) = eb (f x)) : Poly ea ec' q := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa only [hq x] using M.outputsFun x }⟩
end PolyHelpers

private lemma length_filter_range_eq_card {n : ℕ} (P : ℕ → Bool) :
    ((List.range n).filter P).length = (Finset.univ.filter fun i : Fin n ↦ P i.1 = true).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

private lemma poly_runBefore : Poly (encodeProdList idB unaryUnit) unaryUnit
    (fun p ↦ runBefore p.1 p.2) := by
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ if q.1.1.1.getD q.1.2 false then true :: q.2 else []
  have hinv : ∀ (p : List Bool × ℕ) (i : ℕ),
      iterUnary step (fun _ ↦ []) p i = List.replicate (runBefore p.1 i) true := fun ⟨w, _⟩ i ↦ by
    induction i with
    | zero => simp [runBefore]
    | succ i ih =>
      rw [iterUnary_succ, ih]; dsimp only [step, runBefore]
      cases w.getD i false <;> simp [List.replicate_succ]
  have hstep : Poly (encodeProdList (encodeProdList (encodeProdList idB unaryUnit) unaryUnit) idB)
      idB step := ComputableInPolyTime.ite (pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd))
      (((pconst true).prodMk psnd).comp computableInPolyTime_list_cons) (pconst [])
  have hiter := (psnd (ea := idB) (eb := unaryUnit)).iterate_unary (pconst ([] : List Bool)) hstep
    Polynomial.X fun ⟨w, _⟩ j hj ↦ by
      rw [hinv (w, _) j]; simp only [List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]
      exact (runBefore_le w j).trans (hj.trans (Nat.le_add_left _ _))
  exact (hiter.comp (computableInPolyTime_length idB)).of_eq fun ⟨w, idx⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (w, idx) idx]; simp

private lemma poly_countRuns : Poly (encodeProdList idB unaryUnit) unaryUnit
    (fun p ↦ countRuns p.1 p.2) :=
  (pfst.comp (computableInPolyTime_length idB)).count_lt ((pgetD (pfst.comp pfst) psnd).not.and
    (peq (((pfst.comp pfst).prodMk psnd).comp poly_runBefore) (pfst.comp psnd)))

private def orbitStepBits (n : ℕ) (w st : List Bool) : List Bool :=
  (List.range n).map fun i ↦
    st.getD i false || (List.range n).any fun j ↦ st.getD j false && w.getD (i * n + j) false

private lemma poly_orbitStepBits : Poly encBBU idB (fun p ↦ orbitStepBits p.1.1 p.1.2 p.2) := by
  have hn : Poly encBBU unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  exact hn.build_bool_list ((pgetD (pfst.comp psnd) psnd).or ((pfst.comp hn).exists_lt
    ((pgetD (pfst.comp (pfst.comp psnd)) psnd).and
      (pgetD (pfst.comp (pfst.comp (pfst.comp psnd)))
        (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hn))) psnd)))))

private def orbitReachBits (n : ℕ) (w : List Bool) (x : ℕ) : List Bool :=
  iterUnary (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool ↦
      orbitStepBits q.1.1.1.1 q.1.1.1.2 q.2)
    (fun p : (ℕ × List Bool) × ℕ ↦ (List.range p.1.1).map fun j ↦ decide (j = p.2)) ((n, w), x) n

private def orbitLenBits (n : ℕ) (w : List Bool) (x : ℕ) : ℕ :=
  ((List.range n).filter fun i ↦ (orbitReachBits n w x).getD i false).length

private lemma poly_orbitLenBits : Poly encBUU unaryUnit (fun p ↦ orbitLenBits p.1.1 p.1.2 p.2) := by
  have hn0 : Poly encBUU unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hstep : Poly (encodeProdList (encodeProdList encBUU unaryUnit) idB) idB
      (fun q ↦ orbitStepBits q.1.1.1.1 q.1.1.1.2 q.2) :=
    (((pfst.comp (pfst.comp pfst)).prodMk psnd).comp poly_orbitStepBits).of_eq fun _ ↦ rfl
  have hreach : Poly encBUU idB (fun p ↦ orbitReachBits p.1.1 p.1.2 p.2) :=
    hn0.iterate_unary (hn0.build_bool_list (peq psnd (pfst.comp psnd))) hstep Polynomial.X
      fun ⟨⟨n, _⟩, _⟩ j _ ↦ by cases j <;> simp [iterUnary_succ, orbitStepBits, encBUU, encBU]
  exact hn0.count_lt (pgetD (pfst.comp hreach) psnd)

private lemma getD_orbitReachBits {n : ℕ} (σ : Perm (Fin n)) (x i : Fin n) :
    (orbitReachBits n (permToBits σ) x.1).getD i.1 false = true ↔ σ.SameCycle x i := by
  let step : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ orbitStepBits q.1.1.1.1 q.1.1.1.2 q.2
  let init : (ℕ × List Bool) × ℕ → List Bool :=
    fun p ↦ (List.range p.1.1).map fun j ↦ decide (j = p.2)
  have hinv : ∀ (t : ℕ) (u : Fin n),
      (iterUnary step init ((n, permToBits σ), x.1) t).getD u.1 false = true ↔
        ∃ s ≤ t, (σ ^ s) x = u := fun t ↦ by
    induction t with
    | zero =>
      intro u; rw [iterUnary_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [init] : u.1 < (init _).length)]
      simp only [init, List.getElem_map, List.getElem_range, Option.getD_some, Nat.le_zero,
        exists_eq_left, pow_zero, Perm.one_apply, Fin.ext_iff]
      by_cases hxu : u.1 = x.1 <;> [simp [hxu]; simp [hxu, Ne.symm hxu]]
    | succ t ih =>
      intro u; rw [iterUnary_succ]; dsimp only [step, orbitStepBits]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_map, List.getElem_range, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rintro (hu | ⟨j, hj, hstj, hwj⟩)
        · obtain ⟨s, hs, hsu⟩ := (ih u).mp hu; exact ⟨s, hs.trans (Nat.le_succ t), hsu⟩
        · obtain ⟨s, hs, hsj⟩ := (ih ⟨j, hj⟩).mp hstj
          have hwj' := of_decide_eq_true ((getD_permToBits σ u ⟨j, hj⟩).symm.trans hwj)
          exact ⟨s + 1, Nat.succ_le_succ hs, by rw [pow_succ', Perm.mul_apply, hsj, hwj']⟩
      · rintro ⟨s, hs, hsu⟩; rcases Nat.of_le_succ hs with hst | rfl
        · exact Or.inl ((ih u).mpr ⟨s, hst, hsu⟩)
        · refine Or.inr ⟨((σ ^ t) x).1, ((σ ^ t) x).2, (ih ((σ ^ t) x)).mpr ⟨t, le_rfl, rfl⟩, ?_⟩
          exact (getD_permToBits σ u ((σ ^ t) x)).trans
            (decide_eq_true (by simpa [pow_succ', Perm.mul_apply] using hsu))
  change (iterUnary step init ((n, permToBits σ), x.1) n).getD i.1 false = true ↔ _
  rw [hinv n i]; refine ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, by simpa using hs⟩, fun hsc ↦ ?_⟩
  by_cases hx : x ∈ σ.support
  · obtain ⟨s, hs, hsi⟩ := hsc.exists_pow_eq_of_mem_support hx
    exact ⟨s, hs.le.trans ((σ.cycleOf x).support.card_le_univ.trans_eq (Fintype.card_fin n)), hsi⟩
  · rw [Perm.notMem_support] at hx; exact ⟨0, Nat.zero_le n, by simpa using hsc.eq_of_left hx⟩

private lemma count_orbitLen_eq_mul_count_parts {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    ((List.range n).filter fun x ↦ decide (orbitLenBits n (permToBits σ) x = k)).length =
      k * (σ.partition.parts.count k) := by
  classical
  let m : Fin n → Quotient (Perm.SameCycle.setoid σ) := Quotient.mk (Perm.SameCycle.setoid σ)
  have hm : ∀ x y : Fin n, σ.SameCycle x y ↔ m x = m y :=
    fun x y ↦ (@Quotient.eq _ (Perm.SameCycle.setoid σ) x y).symm
  have horb (x : Fin n) : orbitLenBits n (permToBits σ) x.1 =
      (Finset.univ.filter fun i : Fin n ↦ m i = m x).card := by
    rw [orbitLenBits, length_filter_range_eq_card]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (getD_orbitReachBits σ x i).trans ((hm x i).trans eq_comm)
  rw [length_filter_range_eq_card]
  have hl : (Finset.univ.filter fun x : Fin n ↦
      decide (orbitLenBits n (permToBits σ) x.1 = k) = true) =
      Finset.univ.filter fun x : Fin n ↦ (Finset.univ.filter fun i ↦ m i = m x).card = k := by
    ext x; simp [horb]
  rw [hl]
  let S := Finset.univ.filter fun x : Fin n ↦ (Finset.univ.filter fun i ↦ m i = m x).card = k
  let Q := (Finset.univ.image m).filter fun q ↦ (Finset.univ.filter fun i ↦ m i = q).card = k
  rw [Finset.card_eq_sum_card_fiberwise (t := Q) fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem m (Finset.mem_univ x),
      (Finset.mem_filter.mp hx).2⟩]
  have hfib : ∀ q ∈ Q, (S.filter fun x ↦ m x = q).card = k := fun q hq ↦ by
    have heq : S.filter (fun x ↦ m x = q) = Finset.univ.filter (fun i ↦ m i = q) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (Finset.mem_filter.mp hq).2, h⟩⟩
    rw [heq, (Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
  rw [← Perm.fullCycleType_def, Perm.fullCycleType_eq_map_card_filter σ m hm,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, ← Finset.card_def]; congr 1; ext q
  simp only [Q, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact and_congr_right fun _ ↦
    eq_comm.trans (Eq.to_iff (congrArg (k = Finset.card ·) (by ext; simp)))

private def matchesPartitionBits (n : ℕ) (wσ wμ : List Bool) : Bool :=
  (List.range n).all fun r ↦
    let k := r + 1
    decide (((List.range n).filter fun x ↦ decide (orbitLenBits n wσ x = k)).length =
      k * countRuns wμ k)

private lemma matchesPartitionBits_eq_true_iff {n : ℕ} (σ : Perm (Fin n)) (μ : n.Partition) :
    matchesPartitionBits n (permToBits σ) (encodeUnaryPartition ⟨n, μ⟩) = true ↔
      σ ∈ (conjClassOfPartition μ).carrier := by
  rw [mem_carrier_conjClassOfPartition_iff]
  simp only [matchesPartitionBits, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    count_orbitLen_eq_mul_count_parts, countRuns_encodeUnaryPartition]
  refine ⟨fun h ↦ Multiset.ext.mpr fun k ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · have hr := h (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at hr
    exact Nat.eq_of_mul_eq_mul_left (by omega) hr
  · rw [Multiset.count_eq_zero.mpr fun hm ↦ hk ⟨σ.partition.parts_pos hm,
        (Multiset.le_sum_of_mem hm).trans_eq (by simp [σ.partition.parts_sum])⟩,
      Multiset.count_eq_zero.mpr fun hm ↦ hk ⟨μ.parts_pos hm,
        (Multiset.le_sum_of_mem hm).trans_eq μ.parts_sum⟩]

private lemma poly_matchesPartitionBits : Poly encBBU encodeBool
    (fun p ↦ matchesPartitionBits p.1.1 p.1.2 p.2) := by
  have hn : Poly encBBU unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hk : Poly (encodeProdList encBBU unaryUnit) unaryUnit (fun q ↦ q.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  exact hn.forall_lt (peq ((pfst.comp hn).count_lt
    (peq (((pfst.comp (pfst.comp pfst)).prodMk psnd).comp poly_orbitLenBits) (pfst.comp hk)))
    (pmul hk (((pfst.comp psnd).prodMk hk).comp poly_countRuns)))

/-- Checking whether $\sigma \in S_n$ belongs to $\mathcal{C}_\mu$ is polynomial-time computable. -/
theorem computableInPolyTime_memConjClass :
    ComputableInPolyTime encodePermPartitionInput encodeBool
      (fun x ↦ by classical exact decide (x.2.1 ∈ (conjClassOfPartition x.2.2).carrier)) := by
  have hp1 : Poly encodePermPartitionInput encodePermInput (fun x ↦ ⟨x.1, x.2.1⟩) :=
    ppull pfst fun _ ↦ rfl
  have hp2 : Poly encodePermPartitionInput idB (fun x ↦ encodeUnaryPartition ⟨x.1, x.2.2⟩) :=
    ppush (ppull psnd fun _ ↦ rfl) fun _ ↦ rfl
  have hn : Poly encodePermPartitionInput unaryUnit (fun x ↦ x.1) :=
    hp1.comp (ppull pfst fun _ ↦ rfl)
  have hwσ : Poly encodePermPartitionInput idB (fun x ↦ permToBits x.2.1) :=
    hp1.comp (ppull psnd fun _ ↦ rfl)
  refine (((hn.prodMk hwσ).prodMk hp2).comp poly_matchesPartitionBits).of_eq fun ⟨n, σ, μ⟩ ↦ ?_
  classical
  dsimp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, matchesPartitionBits_eq_true_iff σ μ, decide_eq_true_eq]

/-- The conjugacy-class membership decision language lies in `InP`. -/
theorem inP_memConjClass :
    InP encodePermPartitionInput {x | x.2.1 ∈ (conjClassOfPartition x.2.2).carrier} := by
  classical
  have hs : {x : PermPartitionInput | x.2.1 ∈ (conjClassOfPartition x.2.2).carrier} =
      {x | (decide (x.2.1 ∈ (conjClassOfPartition x.2.2).carrier)) = true} := by ext; simp
  rw [hs]; exact InP.of_bool_computableInPolyTime _ computableInPolyTime_memConjClass

private def permMulBits (n : ℕ) (w₁ w₂ : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    (List.range n).any fun k ↦ w₁.getD ((idx / n) * n + k) false && w₂.getD (k * n + idx % n) false

private lemma permMulBits_permToBits {n : ℕ} (τ σ : Perm (Fin n)) :
    permMulBits n (permToBits τ) (permToBits σ) = permToBits (τ * σ) := by
  dsimp only [permMulBits]; conv_rhs => rw [permToBits]
  refine List.map_congr_left fun idx hidx ↦ ?_
  have hlt : idx < n * n := List.mem_range.mp hidx
  have hn : 0 < n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
  let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
  let j : Fin n := ⟨idx % n, Nat.mod_lt _ hn⟩
  simp only [hn, ↓reduceDIte]; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  rw [Perm.mul_apply]; refine ⟨fun ⟨k, hk, h1, h2⟩ ↦ ?_, fun h ↦ ⟨(σ j).1, (σ j).2, ?_, ?_⟩⟩
  · have e1 := of_decide_eq_true ((getD_permToBits τ i ⟨k, hk⟩).symm.trans h1)
    have e2 := of_decide_eq_true ((getD_permToBits σ ⟨k, hk⟩ j).symm.trans h2)
    change (τ (σ j)).1 = i.1; rw [e2, e1]
  · exact (getD_permToBits τ i (σ j)).trans (decide_eq_true (@Fin.ext n (τ (σ j)) i h))
  · exact (getD_permToBits σ (σ j) j).trans (decide_eq_true rfl)

private lemma poly_permMulBits : Poly encBBU idB (fun p ↦ permMulBits p.1.1 p.1.2 p.2) := by
  let enc1 := encodeProdList encBBU unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : Poly encBBU unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn1 : Poly enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hn2 : Poly enc2 unaryUnit (fun r ↦ r.1.1.1.1) := pfst.comp hn1
  have hidx : Poly enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hw1 : Poly enc2 idB (fun r ↦ r.1.1.1.2) := pfst.comp (pfst.comp (pfst.comp psnd))
  have hw2 : Poly enc2 idB (fun r ↦ r.1.1.2) := pfst.comp (pfst.comp psnd)
  exact (pmul hn0 hn0).build_bool_list (hn1.exists_lt
    ((pgetD hw1 (padd (pmul (pdiv hidx hn2) hn2) psnd)).and
      (pgetD hw2 (padd (pmul psnd hn2) (pmod hidx hn2)))))

/-- Composing two permutations $(n, \gamma, \sigma) \mapsto (n, \gamma \sigma)$ is polynomial-time
computable. -/
theorem computableInPolyTime_permMul :
    ComputableInPolyTime encodePermPairInput encodePermInput (fun x ↦ ⟨x.1, x.2.1 * x.2.2⟩) := by
  have hp1 : Poly encodePermPairInput encodePermInput (fun x ↦ ⟨x.1, x.2.1⟩) :=
    ppull pfst fun _ ↦ rfl
  have hp2 : Poly encodePermPairInput encodePermInput (fun x ↦ ⟨x.1, x.2.2⟩) :=
    ppull psnd fun _ ↦ rfl
  have hn : Poly encodePermPairInput unaryUnit (fun x ↦ x.1) := hp1.comp (ppull pfst fun _ ↦ rfl)
  have hw1 : Poly encodePermPairInput idB (fun x ↦ permToBits x.2.1) :=
    hp1.comp (ppull psnd fun _ ↦ rfl)
  have hw2 : Poly encodePermPairInput idB (fun x ↦ permToBits x.2.2) :=
    hp2.comp (ppull psnd fun _ ↦ rfl)
  exact ppush (hn.prodMk (((hn.prodMk hw1).prodMk hw2).comp poly_permMulBits)) fun x ↦ by
    simp [encodePermInput, permMulBits_permToBits]

/-- Composing two permutations $(n, \gamma, \sigma) \mapsto (n, \gamma.\mathrm{trans}\;\sigma)$ is
polynomial-time computable. -/
theorem computableInPolyTime_permTrans :
    ComputableInPolyTime encodePermPairInput encodePermInput
      (fun x ↦ ⟨x.1, x.2.1.trans x.2.2⟩) := by
  have hp1 : Poly encodePermPairInput encodePermInput (fun x ↦ ⟨x.1, x.2.1⟩) :=
    ppull pfst fun _ ↦ rfl
  have hp2 : Poly encodePermPairInput encodePermInput (fun x ↦ ⟨x.1, x.2.2⟩) :=
    ppull psnd fun _ ↦ rfl
  have hsw : Poly encodePermPairInput encodePermPairInput (fun x ↦ ⟨x.1, (x.2.2, x.2.1)⟩) :=
    ppush (hp2.prodMk hp1) fun _ ↦ rfl
  exact (hsw.comp computableInPolyTime_permMul).of_eq fun _ ↦ rfl

private def isPermBits (n : ℕ) (w : List Bool) : Bool :=
  decide (w.length = n * n) &&
    ((List.range n).all fun i ↦
      decide (((List.range n).filter fun j ↦ w.getD (i * n + j) false).length = 1)) &&
    ((List.range n).all fun j ↦
      decide (((List.range n).filter fun i ↦ w.getD (i * n + j) false).length = 1))

private lemma existsUnique_fin_of_filter_range_eq_one {n : ℕ} {P : ℕ → Bool}
    (h : ((List.range n).filter P).length = 1) : ∃! k : Fin n, P k.1 = true := by
  rw [length_filter_range_eq_card, Finset.card_eq_one] at h; obtain ⟨a, ha⟩ := h
  have hm (k : Fin n) : P k.1 = true ↔ k = a := by
    simpa [ha] using (Finset.mem_filter (s := Finset.univ) (p := fun i : Fin n ↦ P i.1 = true)
      (a := k)).symm
  exact ⟨a, (hm a).mpr rfl, fun k hk ↦ (hm k).mp hk⟩

private lemma length_filter_range_eq_one {n k : ℕ} (hk : k < n) :
    ((List.range n).filter fun j ↦ decide (j = k)).length = 1 := by
  rw [length_filter_range_eq_card]; refine Finset.card_eq_one.mpr ⟨⟨k, hk⟩, ?_⟩
  ext j; simp [Fin.ext_iff]

private lemma isPermBits_permToBits {n : ℕ} (σ : Perm (Fin n)) :
    isPermBits n (permToBits σ) = true := by
  simp only [isPermBits, length_permToBits, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [List.filter_congr (q := fun j ↦ decide (j = (σ.symm ⟨i, hi⟩).1)) fun j hj ↦ by
      have hj' : j < n := List.mem_range.mp hj
      change (permToBits σ).getD ((⟨i, hi⟩ : Fin n).1 * n + (⟨j, hj'⟩ : Fin n).1) false = _
      rw [getD_permToBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun h ↦ congrArg Fin.val ((Equiv.eq_symm_apply σ).mpr h),
        fun h ↦ (Equiv.eq_symm_apply σ).mp (@Fin.ext n ⟨j, hj'⟩ (σ.symm ⟨i, hi⟩) h)⟩]
    exact length_filter_range_eq_one (σ.symm ⟨i, hi⟩).2
  · rw [List.filter_congr (q := fun i ↦ decide (i = (σ ⟨j, hj⟩).1)) fun i hi ↦ by
      have hi' : i < n := List.mem_range.mp hi
      change (permToBits σ).getD ((⟨i, hi'⟩ : Fin n).1 * n + (⟨j, hj⟩ : Fin n).1) false = _
      rw [getD_permToBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun h ↦ congrArg Fin.val h.symm,
        fun h ↦ (@Fin.ext n ⟨i, hi'⟩ (σ ⟨j, hj⟩) h).symm⟩]
    exact length_filter_range_eq_one (σ ⟨j, hj⟩).2

private lemma exists_permToBits_of_isPermBits {n : ℕ} {w : List Bool}
    (hw : isPermBits n w = true) : ∃ σ : Perm (Fin n), permToBits σ = w := by
  classical
  simp only [isPermBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hw
  obtain ⟨⟨hlen, hrow⟩, hcol⟩ := hw
  have hc (j : Fin n) := existsUnique_fin_of_filter_range_eq_one (hcol j.1 j.2)
  have hr (i : Fin n) := existsUnique_fin_of_filter_range_eq_one (hrow i.1 i.2)
  let σ : Perm (Fin n) := ⟨fun j ↦ (hc j).exists.choose, fun i ↦ (hr i).exists.choose,
    fun j ↦ (hr _).unique (hr _).exists.choose_spec (hc j).exists.choose_spec,
    fun i ↦ (hc _).unique (hc _).exists.choose_spec (hr i).exists.choose_spec⟩
  refine ⟨σ, List.ext_getElem (by rw [length_permToBits, hlen]) fun idx h1 h2 ↦ ?_⟩
  have hidx : idx < n * n := by simpa [length_permToBits] using h1
  have hn0 : 0 < n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
  let r : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
  let c : Fin n := ⟨idx % n, Nat.mod_lt _ hn0⟩
  have hrc : r.1 * n + c.1 = idx := by dsimp only [r, c]; rw [mul_comm, Nat.div_add_mod]
  have hgl : (permToBits σ)[idx]'h1 = (permToBits σ).getD (r.1 * n + c.1) false := by
    rw [hrc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have hgr : w[idx]'h2 = w.getD (r.1 * n + c.1) false := by
    rw [hrc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [hgl, hgr, getD_permToBits]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  exact ⟨fun e ↦ e ▸ (hc c).exists.choose_spec,
    fun hwt ↦ (hc c).unique (hc c).exists.choose_spec hwt⟩

private lemma poly_isPermBits : Poly encBU encodeBool (fun p ↦ isPermBits p.1 p.2) := by
  have hn : Poly encBU unaryUnit Prod.fst := pfst; have hw : Poly encBU idB Prod.snd := psnd
  have hrow := (pfst.comp hn).count_lt (pgetD (pfst.comp (pfst.comp hw))
    (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hn))) psnd))
  have hcol := (pfst.comp hn).count_lt (pgetD (pfst.comp (pfst.comp hw))
    (padd (pmul psnd (pfst.comp (pfst.comp hn))) (pfst.comp psnd)))
  exact ((peq (hw.comp (computableInPolyTime_length idB)) (pmul hn hn)).and
    (hn.forall_lt (peq hrow (pconst 1)))).and (hn.forall_lt (peq hcol (pconst 1)))

private def sliceBits (w : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun idx ↦ w.getD (off + idx) false

private lemma poly_sliceBits :
    Poly (encodeProdList (encodeProdList idB unaryUnit) unaryUnit) idB
      (fun p ↦ sliceBits p.1.1 p.1.2 p.2) :=
  (psnd.build_bool_list (pgetD (pfst.comp (pfst.comp pfst))
    (padd (pfst.comp (pfst.comp psnd)) psnd))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma sliceBits_eq_take_drop {w : List Bool} {off len : ℕ} (h : off + len ≤ w.length) :
    sliceBits w off len = (w.drop off).take len := by
  unfold sliceBits; refine List.ext_getElem (by simp; omega) fun i h1 _ ↦ ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp at h1; omega), Option.getD_some,
    List.getElem_take, List.getElem_drop]

private lemma sliceBits_join2 {w : List Bool} {m : ℕ} (hw : w.length = 2 * m) :
    sliceBits w 0 m ++ sliceBits w m m = w := by
  rw [sliceBits_eq_take_drop (by omega), sliceBits_eq_take_drop (by omega), List.drop_zero,
    List.take_of_length_le (l := w.drop m) (by simp [hw]; omega), List.take_append_drop]

private lemma sliceBits_join3 {w : List Bool} {m : ℕ} (hw : w.length = 3 * m) :
    sliceBits w 0 m ++ (sliceBits w m m ++ sliceBits w (2 * m) m) = w := by
  rw [sliceBits_eq_take_drop (by omega), sliceBits_eq_take_drop (by omega),
    sliceBits_eq_take_drop (by omega), List.drop_zero, Nat.two_mul, ← List.drop_drop,
    List.take_of_length_le (l := (w.drop m).drop m) (by simp [hw]; omega),
    List.take_append_drop, List.take_append_drop]

private lemma sliceBits_split2 {a b : List Bool} {m : ℕ} (ha : a.length = m) (hb : b.length = m) :
    sliceBits (a ++ b) 0 m = a ∧ sliceBits (a ++ b) m m = b :=
  ⟨by rw [sliceBits_eq_take_drop (by simp [ha, hb]), List.drop_zero, List.take_left' ha],
   by rw [sliceBits_eq_take_drop (by simp [ha, hb]), List.drop_left' ha,
        List.take_of_length_le hb.le]⟩

private def isIdPermBits (n : ℕ) (u : List Bool) : Bool :=
  (List.range n).all fun j ↦ u.getD (j * n + j) false

private lemma isIdPermBits_permToBits_iff {n : ℕ} (σ : Perm (Fin n)) :
    isIdPermBits n (permToBits σ) = true ↔ σ = 1 := by
  simp only [isIdPermBits, List.all_eq_true, List.mem_range]
  refine ⟨fun h ↦ Equiv.ext fun j ↦ ?_, fun h j hj ↦ ?_⟩
  · exact of_decide_eq_true ((getD_permToBits σ j j).symm.trans (h j.1 j.2))
  · subst h; exact (getD_permToBits (1 : Perm (Fin n)) ⟨j, hj⟩ ⟨j, hj⟩).trans (decide_eq_true rfl)

private lemma poly_isIdPermBits : Poly encBU encodeBool (fun p ↦ isIdPermBits p.1 p.2) :=
  ((pfst (ea := unaryUnit) (eb := idB)).forall_lt
    (pgetD (pfst.comp psnd) (padd (pmul psnd (pfst.comp pfst)) psnd))).of_eq fun _ ↦ rfl

private def factTripleVerifier (p : UnaryPartitionTripleInput × List Bool) : Bool :=
  let n := p.1.1; let m := n * n; let w := p.2
  let w₁ := sliceBits w 0 m; let w₂ := sliceBits w m m; let w₃ := sliceBits w (2 * m) m
  decide (w.length = 3 * m) && isPermBits n w₁ && isPermBits n w₂ && isPermBits n w₃ &&
    matchesPartitionBits n w₁ (encodeUnaryPartition ⟨n, p.1.2.1⟩) &&
    matchesPartitionBits n w₂ (encodeUnaryPartition ⟨n, p.1.2.2.1⟩) &&
    matchesPartitionBits n w₃ (encodeUnaryPartition ⟨n, p.1.2.2.2⟩) &&
    isIdPermBits n (permMulBits n (permMulBits n w₁ w₂) w₃)

/-- Counting $(\mu, \nu, \lambda) \mapsto |\mathrm{Fact}(\mu, \nu, \lambda)|$ under unary partition
encoding lies in `#P`. -/
theorem factTriples_inSharpP :
    InSharpP encodeUnaryPartitionTriple (fun x ↦ (factTriples x.2.1 x.2.2.1 x.2.2.2).card) := by
  let enc := encodeProdList encodeUnaryPartitionTriple idB
  have hu1 : Poly encodeUnaryPartitionTriple encodeUnaryPartition (fun x ↦ ⟨x.1, x.2.1⟩) :=
    ppull pfst fun _ ↦ rfl
  have hu2 : Poly encodeUnaryPartitionTriple encodeUnaryPartition (fun x ↦ ⟨x.1, x.2.2.1⟩) :=
    ppull (psnd.comp pfst) fun _ ↦ rfl
  have hu3 : Poly encodeUnaryPartitionTriple encodeUnaryPartition (fun x ↦ ⟨x.1, x.2.2.2⟩) :=
    ppull (psnd.comp psnd) fun _ ↦ rfl
  have hn : Poly enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp (hu1.comp computableInPolyTime_unaryPartition_dim)
  have hm := pmul hn hn; have hw : Poly enc idB Prod.snd := psnd
  have hw1 := ((hw.prodMk (pconst 0)).prodMk hm).comp poly_sliceBits
  have hw2 := ((hw.prodMk hm).prodMk hm).comp poly_sliceBits
  have hw3 := ((hw.prodMk (pmul (pconst 2) hm)).prodMk hm).comp poly_sliceBits
  have hp123 := ((hn.prodMk (((hn.prodMk hw1).prodMk hw2).comp poly_permMulBits)).prodMk hw3).comp
    poly_permMulBits
  have hbμ : Poly enc idB _ := ppush (pfst.comp hu1) fun _ ↦ rfl
  have hbν : Poly enc idB _ := ppush (pfst.comp hu2) fun _ ↦ rfl
  have hbl : Poly enc idB _ := ppush (pfst.comp hu3) fun _ ↦ rfl
  have hV : Poly enc encodeBool factTripleVerifier :=
    ((((((((peq (hw.comp (computableInPolyTime_length idB)) (pmul (pconst 3) hm)).and
      ((hn.prodMk hw1).comp poly_isPermBits)).and ((hn.prodMk hw2).comp poly_isPermBits)).and
      ((hn.prodMk hw3).comp poly_isPermBits)).and
      (((hn.prodMk hw1).prodMk hbμ).comp poly_matchesPartitionBits)).and
      (((hn.prodMk hw2).prodMk hbν).comp poly_matchesPartitionBits)).and
      (((hn.prodMk hw3).prodMk hbl).comp poly_matchesPartitionBits)).and
      ((hn.prodMk hp123).comp poly_isIdPermBits)).of_eq fun ⟨_, _⟩ ↦ rfl
  let q : Polynomial ℕ := Polynomial.C 3 * (Polynomial.X * Polynomial.X)
  refine inSharpP_iff_natCard.mpr ⟨q, factTripleVerifier, hV, fun ⟨n, μ, ν, lam⟩ ↦ ?_⟩
  have hB : 3 * (n * n) ≤ q.eval (encodeUnaryPartitionTriple ⟨n, μ, ν, lam⟩).length := by
    have hb := (length_encodeUnaryPartitionTriple_bounds ⟨n, μ, ν, lam⟩).1; dsimp only at hb
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) (by omega))
  rw [← Fintype.card_coe (factTriples μ ν lam), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun ⟨⟨ρ, σ, τ⟩, ht⟩ ↦ ⟨permToBits ρ ++ (permToBits σ ++ permToBits τ), ?_, ?_⟩) ⟨?_, ?_⟩)
  · exact (by simp; omega : _ ≤ 3 * (n * n)).trans hB
  · obtain ⟨h1, h2, h3, hmul⟩ := mem_factTriples.mp ht; dsimp only at h1 h2 h3 hmul
    have hwl : (permToBits ρ ++ (permToBits σ ++ permToBits τ)).length = 3 * (n * n) := by
      simp; omega
    have s1 : sliceBits (permToBits ρ ++ (permToBits σ ++ permToBits τ)) 0 (n * n) =
        permToBits ρ := by
      rw [sliceBits_eq_take_drop (by omega), List.drop_zero, List.take_left' (length_permToBits ρ)]
    have s2 : sliceBits (permToBits ρ ++ (permToBits σ ++ permToBits τ)) (n * n) (n * n) =
        permToBits σ := by
      rw [sliceBits_eq_take_drop (by omega), List.drop_left' (length_permToBits ρ),
        List.take_left' (length_permToBits σ)]
    have s3 : sliceBits (permToBits ρ ++ (permToBits σ ++ permToBits τ)) (2 * (n * n)) (n * n) =
        permToBits τ := by
      rw [sliceBits_eq_take_drop (by omega), Nat.two_mul, ← List.drop_drop,
        List.drop_left' (length_permToBits ρ), List.drop_left' (length_permToBits σ),
        List.take_of_length_le (length_permToBits τ).le]
    simp only [factTripleVerifier, hwl, s1, s2, s3, isPermBits_permToBits,
      (matchesPartitionBits_eq_true_iff ρ μ).mpr h1, (matchesPartitionBits_eq_true_iff σ ν).mpr h2,
      (matchesPartitionBits_eq_true_iff τ lam).mpr h3, permMulBits_permToBits,
      (isIdPermBits_permToBits_iff _).mpr hmul, decide_true, Bool.and_self]
  · rintro ⟨⟨ρ₁, σ₁, τ₁⟩, _⟩ ⟨⟨ρ₂, σ₂, τ₂⟩, _⟩ heq
    obtain ⟨e1, er⟩ := List.append_inj (Subtype.ext_iff.mp heq) (by simp)
    obtain ⟨e2, e3⟩ := List.append_inj er (by simp)
    exact Subtype.ext (Prod.ext (permToBits_injective e1)
      (Prod.ext (permToBits_injective e2) (permToBits_injective e3)))
  · rintro ⟨w, _, hw⟩
    simp only [factTripleVerifier, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨hwl, hp1⟩, hp2⟩, hp3⟩, hm1⟩, hm2⟩, hm3⟩, heq⟩ := hw
    obtain ⟨ρ, hρ⟩ := exists_permToBits_of_isPermBits hp1
    obtain ⟨σ, hσ⟩ := exists_permToBits_of_isPermBits hp2
    obtain ⟨τ, hτ⟩ := exists_permToBits_of_isPermBits hp3
    rw [← hρ] at hm1 heq; rw [← hσ] at hm2 heq; rw [← hτ] at hm3 heq
    rw [permMulBits_permToBits, permMulBits_permToBits, isIdPermBits_permToBits_iff] at heq
    refine ⟨⟨(ρ, σ, τ), mem_factTriples.mpr ⟨(matchesPartitionBits_eq_true_iff ρ μ).mp hm1,
      (matchesPartitionBits_eq_true_iff σ ν).mp hm2,
      (matchesPartitionBits_eq_true_iff τ lam).mp hm3, heq⟩⟩, Subtype.ext ?_⟩
    dsimp only; rw [hρ, hσ, hτ]; exact sliceBits_join3 hwl

/-- Decision problem $\mathrm{FCT}_n$ for nonemptiness of `factTriples` lies in `InNP`. -/
theorem factTriples_nonempty_inNP :
    InNP encodeUnaryPartitionTriple {x | (factTriples x.2.1 x.2.2.1 x.2.2.2).Nonempty} := by
  have heq : {x : UnaryPartitionTripleInput | (factTriples x.2.1 x.2.2.1 x.2.2.2).Nonempty} =
      {x | 0 < (factTriples x.2.1 x.2.2.1 x.2.2.2).card} := by ext x; exact Finset.card_pos.symm
  rw [heq]; exact factTriples_inSharpP.inNP_pos

private def blockEndBits (L : List ℕ) : List Bool :=
  L.flatMap fun m ↦ List.replicate (m - 1) true ++ [false]

private lemma blockCyclePerm_val_eq {L : List ℕ} (hpos : ∀ m ∈ L, 0 < m) (j : Fin L.sum) :
    (blockCyclePerm L j).1 = if (blockEndBits L).getD j.1 false then j.1 + 1
      else j.1 - runBefore (blockEndBits L) j.1 := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons m ms ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (hpos m List.mem_cons_self).ne' with ⟨m', rfl⟩
    have ih' := ih fun x hx ↦ hpos x (List.mem_cons_of_mem (m' + 1) hx)
    let rest := blockEndBits ms
    have hB : blockEndBits ((m' + 1) :: ms) = List.replicate m' true ++ false :: rest := by
      simp [blockEndBits, rest]
    obtain ⟨ht, hf, htl⟩ := getD_rep_true_cons m' rest
    obtain ⟨hpre, hpost⟩ := runBefore_unaryChunk_prefix m' rest; rw [hB]
    by_cases hj : j.1 < m' + 1
    · have hc : (finCongr List.sum_cons.symm).symm j = Fin.castAdd ms.sum ⟨j.1, hj⟩ := by ext; rfl
      have ha : (blockCyclePerm ((m' + 1) :: ms) j).1 = if j.1 = m' then 0 else j.1 + 1 := by
        dsimp only [blockCyclePerm]; rw [Equiv.permCongr_apply, hc, finCongr_apply, Fin.val_cast,
          Perm.finSumPerm_apply_castAdd, Fin.val_castAdd, coe_finRotate]; simp [Fin.ext_iff]
      by_cases hj' : j.1 < m'
      · rw [ha, ht j.1 hj']; simp [show j.1 ≠ m' by omega]
      · obtain hjm : j.1 = m' := by omega
        rw [ha, hjm, hf, hpre m' le_rfl]; simp
    · let u : Fin ms.sum := ⟨j.1 - (m' + 1), by have := j.2; simp at this; omega⟩
      have hc : (finCongr List.sum_cons.symm).symm j = Fin.natAdd (m' + 1) u := by
        ext; change j.1 = m' + 1 + (j.1 - (m' + 1)); omega
      have ha : (blockCyclePerm ((m' + 1) :: ms) j).1 = (m' + 1) + (blockCyclePerm ms u).1 := by
        dsimp only [blockCyclePerm]; rw [Equiv.permCongr_apply, hc, finCongr_apply, Fin.val_cast,
          Perm.finSumPerm_apply_natAdd, Fin.val_natAdd]
      rw [ha, ih' u, show j.1 = m' + 1 + u.1 by dsimp only [u]; omega, htl u.1, hpost u.1]
      have hle := runBefore_le rest u.1; dsimp only [rest] at htl hpost hle ⊢
      cases (blockEndBits ms).getD u.1 false <;> simp <;> omega

private def canonicalRepBits (n : ℕ) (wσ : List Bool) : List Bool :=
  let B := (List.range n).flatMap fun r ↦
    let k := n - r
    let mult := ((List.range n).filter fun x ↦ decide (orbitLenBits n wσ x = k)).length / k
    (List.range mult).flatMap fun _ ↦ List.replicate (k - 1) true ++ [false]
  (List.range (n * n)).map fun idx ↦
    let i := idx / n; let j := idx % n
    decide ((if B.getD j false then j + 1 else j - runBefore B j) = i)

private lemma canonicalRepBits_permToBits {n : ℕ} (σ : Perm (Fin n)) :
    canonicalRepBits n (permToBits σ) = permToBits (canonicalClassRep
      ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ))).1 := by
  let μ : n.Partition := (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)
  have hμ : μ.parts = σ.partition.parts := TauCeti.parts_partitionEquivConjClasses_symm_mk n σ
  have hB : ((List.range n).flatMap fun r ↦
      let k := n - r
      let mult := ((List.range n).filter fun x ↦
        decide (orbitLenBits n (permToBits σ) x = k)).length / k
      (List.range mult).flatMap fun _ ↦ List.replicate (k - 1) true ++ [false]) =
      blockEndBits (sortedPartsDesc μ) := by
    dsimp only [blockEndBits, sortedPartsDesc]; rw [List.flatMap_assoc]
    refine List.flatMap_congr fun r hr ↦ ?_
    have hk : 0 < n - r := by have := List.mem_range.mp hr; omega
    rw [count_orbitLen_eq_mul_count_parts σ (n - r), Nat.mul_div_right _ hk, ← hμ]
    induction μ.parts.count (n - r) with
    | zero => simp
    | succ c ih =>
      rw [List.range_succ, List.replicate_succ', List.flatMap_append, List.flatMap_append, ih]; rfl
  dsimp only [canonicalRepBits, canonicalClassRep]; rw [hB]
  refine List.map_congr_left fun idx hidx ↦ ?_
  have hlt : idx < n * n := List.mem_range.mp hidx
  have hn : 0 < n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
  let c : Fin (sortedPartsDesc μ).sum :=
    ⟨idx % n, (Nat.mod_lt _ hn).trans_eq (sum_sortedPartsDesc μ).symm⟩
  simp only [hn, ↓reduceDIte, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  have hval := blockCyclePerm_val_eq (fun _ hm ↦ pos_of_mem_sortedPartsDesc μ hm) c
  dsimp only [c] at hval; rw [← hval]; rfl

private lemma poly_canonicalRepBits : Poly encBU idB (fun p ↦ canonicalRepBits p.1 p.2) := by
  have hn0 : Poly encBU unaryUnit Prod.fst := pfst
  have hk1 : Poly encBUU unaryUnit (fun q ↦ q.1.1 - q.2) := psub (pfst.comp hn0) psnd
  have hmult := pdiv ((pfst.comp hn0).count_lt
    (peq (((pfst.comp pfst).prodMk psnd).comp poly_orbitLenBits) (pfst.comp hk1))) hk1
  have hchk : Poly (encodeProdList encBUU unaryUnit) idB
      (fun r : ((ℕ × List Bool) × ℕ) × ℕ ↦ List.replicate (r.1.1.1 - r.1.2 - 1) true ++ [false]) :=
    ((((psub (pfst.comp hk1) (pconst 1)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate).prodMk (pconst [false])).comp
      computableInPolyTime_list_append
  have hB : Poly encBU idB (fun p : ℕ × List Bool ↦ (List.range p.1).flatMap fun r ↦
      let k := p.1 - r
      let mult := ((List.range p.1).filter fun x ↦ decide (orbitLenBits p.1 p.2 x = k)).length / k
      (List.range mult).flatMap fun _ ↦ List.replicate (k - 1) true ++ [false]) :=
    hn0.build_flatMap_bool (hmult.build_flatMap_bool hchk)
  have hnP : Poly encBUU unaryUnit (fun q ↦ q.1.1) := pfst.comp hn0
  have hBP : Poly encBUU idB _ := pfst.comp hB; have hjP := pmod psnd hnP
  have htarget := ComputableInPolyTime.ite (pgetD hBP hjP) (padd hjP (pconst 1))
    (psub hjP ((hBP.prodMk hjP).comp poly_runBefore))
  exact ((pmul hn0 hn0).build_bool_list (peq htarget (pdiv psnd hnP))).of_eq fun _ ↦ rfl

private def factUnionVerifier (p : UnaryPartitionInput × List Bool) : Bool :=
  let n := p.1.1; let m := n * n; let w := p.2
  let w₁ := sliceBits w 0 m; let w₂ := sliceBits w m m
  decide (w.length = 2 * m) && isPermBits n w₁ && isPermBits n w₂ &&
    matchesPartitionBits n w₂ (encodeUnaryPartition p.1) &&
    isIdPermBits n (permMulBits n (permMulBits n (canonicalRepBits n w₁) w₁) w₂)

/-- Computing the column sum $\lambda \mapsto \sum_{R \vdash n} \widehat{\chi}^R(T_\lambda)$
(`columnSumNat`) under unary partition encoding lies in `#P`. -/
theorem columnSumNat_inSharpP : InSharpP encodeUnaryPartition (fun x ↦ columnSumNat x.2) := by
  let enc := encodeProdList encodeUnaryPartition idB
  have hn : Poly enc unaryUnit (fun p ↦ p.1.1) := pfst.comp computableInPolyTime_unaryPartition_dim
  have hm := pmul hn hn; have hw : Poly enc idB Prod.snd := psnd
  have hw1 := ((hw.prodMk (pconst 0)).prodMk hm).comp poly_sliceBits
  have hw2 := ((hw.prodMk hm).prodMk hm).comp poly_sliceBits
  have hbl : Poly enc idB _ := ppush pfst fun _ ↦ rfl
  have hp1 := ((hn.prodMk ((hn.prodMk hw1).comp poly_canonicalRepBits)).prodMk hw1).comp
    poly_permMulBits
  have hp12 := ((hn.prodMk hp1).prodMk hw2).comp poly_permMulBits
  have hV : Poly enc encodeBool factUnionVerifier :=
    (((((peq (hw.comp (computableInPolyTime_length idB)) (pmul (pconst 2) hm)).and
      ((hn.prodMk hw1).comp poly_isPermBits)).and ((hn.prodMk hw2).comp poly_isPermBits)).and
      (((hn.prodMk hw2).prodMk hbl).comp poly_matchesPartitionBits)).and
      ((hn.prodMk hp12).comp poly_isIdPermBits)).of_eq fun ⟨_, _⟩ ↦ rfl
  let q : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X * Polynomial.X)
  refine inSharpP_iff_natCard.mpr ⟨q, factUnionVerifier, hV, fun ⟨n, lam⟩ ↦ ?_⟩
  rw [← card_factUnion_eq_columnSumNat canonicalClassRep lam,
    ← Fintype.card_coe (factUnion canonicalClassRep lam), ← Nat.card_eq_fintype_card]
  have hB : 2 * (n * n) ≤ q.eval (encodeUnaryPartition ⟨n, lam⟩).length := by
    have hb := le_length_encodeUnaryPartition ⟨n, lam⟩; dsimp only at hb
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb hb)
  have hmem (σ τ : Perm (Fin n)) : (σ, τ) ∈ factUnion canonicalClassRep lam ↔
      τ ∈ (conjClassOfPartition lam).carrier ∧ (canonicalClassRep
        ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ))).1 * σ * τ = 1 := by
    rw [mem_factUnion]; let μ₀ := (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)
    have hσ₀ : σ ∈ (conjClassOfPartition μ₀).carrier := by
      rw [mem_carrier_conjClassOfPartition_iff, TauCeti.parts_partitionEquivConjClasses_symm_mk]
    refine ⟨fun ⟨μ, hp⟩ ↦ ?_, fun ⟨hτ, hmul⟩ ↦ ⟨μ₀, mem_factPrime.mpr ⟨hσ₀, hτ, hmul⟩⟩⟩
    obtain ⟨hσ, hτ, hmul⟩ := mem_factPrime.mp hp
    obtain rfl : μ = μ₀ := Nat.Partition.ext
      ((mem_carrier_conjClassOfPartition_iff.mp hσ).symm.trans
        (mem_carrier_conjClassOfPartition_iff.mp hσ₀))
    exact ⟨hτ, hmul⟩
  refine Nat.card_congr (Equiv.ofBijective
    (fun ⟨⟨σ, τ⟩, hp⟩ ↦ ⟨permToBits σ ++ permToBits τ, ?_, ?_⟩) ⟨?_, ?_⟩)
  · exact (by simp; omega : _ ≤ 2 * (n * n)).trans hB
  · obtain ⟨hτ, hmul⟩ := (hmem σ τ).mp hp
    obtain ⟨s1, s2⟩ := sliceBits_split2 (length_permToBits σ) (length_permToBits τ)
    have hwl : (permToBits σ ++ permToBits τ).length = 2 * (n * n) := by simp; omega
    simp only [factUnionVerifier, hwl, s1, s2, isPermBits_permToBits,
      (matchesPartitionBits_eq_true_iff τ lam).mpr hτ, canonicalRepBits_permToBits,
      permMulBits_permToBits, (isIdPermBits_permToBits_iff _).mpr hmul, decide_true, Bool.and_self]
  · rintro ⟨⟨σ₁, τ₁⟩, _⟩ ⟨⟨σ₂, τ₂⟩, _⟩ heq
    obtain ⟨e1, e2⟩ := List.append_inj (Subtype.ext_iff.mp heq) (by simp)
    exact Subtype.ext (Prod.ext (permToBits_injective e1) (permToBits_injective e2))
  · rintro ⟨w, _, hw⟩
    simp only [factUnionVerifier, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hwl, hp1⟩, hp2⟩, hm2⟩, heq⟩ := hw
    obtain ⟨σ, hσ⟩ := exists_permToBits_of_isPermBits hp1
    obtain ⟨τ, hτ⟩ := exists_permToBits_of_isPermBits hp2
    rw [← hσ] at heq; rw [← hτ] at hm2 heq
    rw [canonicalRepBits_permToBits, permMulBits_permToBits, permMulBits_permToBits,
      isIdPermBits_permToBits_iff] at heq
    refine ⟨⟨(σ, τ), (hmem σ τ).mpr ⟨(matchesPartitionBits_eq_true_iff τ lam).mp hm2, heq⟩⟩,
      Subtype.ext ?_⟩
    dsimp only; rw [hσ, hτ]; exact sliceBits_join2 hwl

/-- Decision problem $\mathrm{FCT}'_n$ for nonemptiness of `factUnion canonicalClassRep` lies in
`InNP`. -/
theorem factUnion_nonempty_inNP :
    InNP encodeUnaryPartition {x | (factUnion canonicalClassRep x.2).Nonempty} := by
  have heq : {x : UnaryPartitionInput | (factUnion canonicalClassRep x.2).Nonempty} =
      {x | 0 < columnSumNat x.2} := by
    ext x
    change (factUnion canonicalClassRep x.2).Nonempty ↔ 0 < columnSumNat x.2
    rw [← Finset.card_pos, card_factUnion_eq_columnSumNat]
  rw [heq]; exact columnSumNat_inSharpP.inNP_pos

end Papers.arxiv_2406_17613
