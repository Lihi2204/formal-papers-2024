module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2402_13994.Circuits
public import Papers.arxiv_2402_13994.CounterExample
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.Gates
public import Papers.arxiv_2402_13994.MultiQudit
public import Papers.arxiv_2402_13994.Simulation
public import Papers.arxiv_2402_13994.StabilizerTheory
public import Papers.arxiv_2402_13994.SymplecticAction
public import Papers.arxiv_2402_13994.TableauModel
public import Papers.arxiv_2402_13994.Universality

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Papers.arxiv_2402_13994.AbelianStructure
import Papers.arxiv_2402_13994.GeneratingSet
import Papers.arxiv_2402_13994.LocalClifford
import Papers.arxiv_2402_13994.PauliClifford

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides unconditional, non-degenerate intended-domain witnesses over concrete
non-cyclic finite abelian groups ($G_{24} = \mathbb{Z}_2 \times \mathbb{Z}_4$ of order $8$,
$G_{24}^2$ of order $64$, and $G_6 = \mathbb{Z}_2 \times \mathbb{Z}_3$ of order $6$) demonstrating
joint satisfiability of the hypotheses of all main theorems, repairs, and refutations in
`Papers.arxiv_2402_13994`.

## Main results

- `witness_noncyclic_G24_nontrivial`: $G_{24} = \mathbb{Z}_2 \times \mathbb{Z}_4$ has order $8$
  and is non-cyclic (`¬ IsCyclic G24`).
- `witness_joint_quad_symDual_clifford_G24`: joint witness on $G_{24}$ inhabiting a non-degenerate
  `QuadraticFormG`, a symmetric dual isomorphism `IsSymmetricDualIso`, non-trivial Clifford gates,
  and Theorem `main-theorem-1` (`clifford_generating_set_theorem`).
- `witness_joint_multi_qudit_G24`: joint witness on two $G_{24}$-qudits (`Fin 2 → G24`, order $64$)
  inhabiting Theorem `main-theorem-2` (`clifford_multi_qudit_decomposition`).
- `witness_joint_stabilizer_gottesman_knill_G24`: joint witness on $G_{24}$ inhabiting
  `IsStabilizerSubgroup`, a non-identity Pauli observable $Q$ of order $4$,
  `gottesman_knill_clifford_simulation`, and `gottesman_knill_intermediate_measurement_step`.
- `witness_computable_simMeasureProb_G24`: kernel-verified computable evaluation of
  `simMeasureProb` on $\mathbb{Z}_2 \times \mathbb{Z}_4$ (`q = ![2, 4]`, `q₀ = 4`).
- `witness_joint_fourier_split_subgroup_G24`: joint witness for the repaired Section 6 Fourier
  split-subgroup theorem (`fourier_split_subgroup_of_isSymmetric`) on $G_{24}$.
- `witness_standing_hyps_magic_state_refutation`: standing-hypothesis non-vacuity witness for the
  Section 5 universality refutation (`magic_state_universality_refutation`) on
  $\mathbb{Z}_2 \times \mathbb{Z}_3$.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-- The group $G_{24} = \mathbb{Z}_2 \times \mathbb{Z}_4$ has cardinality $8$ and is genuinely
non-cyclic (`¬ IsCyclic G24`). -/
public theorem witness_noncyclic_G24_nontrivial :
    Fintype.card G24 = 8 ∧ ¬ IsCyclic G24 := by
  have hcard : Fintype.card G24 = 8 := by
    simp [Fintype.card_prod, ZMod.card]
  refine ⟨hcard, ?_⟩
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hg4 : g ^ 4 = 1 := by
    rcases g with ⟨a, b⟩
    apply Prod.ext
    · change a ^ 4 = 1
      have ha2 : a ^ 2 = 1 := by
        have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by simp [ZMod.card]
        simpa [hc] using pow_card_eq_one (x := a)
      calc a ^ 4 = (a ^ 2) ^ 2 := by rw [← pow_mul]
        _ = 1 := by rw [ha2, one_pow]
    · change b ^ 4 = 1
      have hc : Fintype.card (Multiplicative (ZMod 4)) = 4 := by simp [ZMod.card]
      simpa [hc] using pow_card_eq_one (x := b)
  have hord_le : orderOf g ≤ 4 := orderOf_le_of_pow_eq_one (by norm_num) hg4
  have hord_eq : orderOf g = Fintype.card G24 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  omega

/-- Joint intended-domain witness on the non-cyclic group $G_{24}$ (order $8$): there exist a
non-degenerate quadratic form $\xi$ and a symmetric dual isomorphism $i$ whose Fourier gate lies
in `cliffordGroup G24` and decomposes via `clifford_generating_set_theorem`. -/
public theorem witness_joint_quad_symDual_clifford_G24 :
    ∃ (ξ : QuadraticFormG G24) (i : Char G24 ≃* G24),
      ξ.IsNonDegenerate ∧
      IsSymmetricDualIso i ∧
      quadPhaseGate ξ ∈ cliffordGroup G24 ∧
      fourierGate i ∈ cliffordGroup G24 ∧
      ∃ (ω : Circle) (L : List (ElementaryCliffordGate G24)),
        L.length ≤ 23 * Nat.log 2 (Fintype.card G24) + 4 ∧
        fourierGate i = phaseOp ω * evalElementaryCircuit L := by
  obtain ⟨ξ, hξ⟩ := exists_nonDegenerate_quad G24
  obtain ⟨i, hi⟩ := exists_isSymmetricDualIso G24
  have hS : quadPhaseGate ξ ∈ cliffordGroup G24 := quadPhaseGate_mem_cliffordGroup ξ
  have hF : fourierGate i ∈ cliffordGroup G24 := fourierGate_mem_cliffordGroup i
  obtain ⟨ω, L, hlen, hEq⟩ := clifford_generating_set_theorem (fourierGate i) hF
  exact ⟨ξ, i, hξ, hi, hS, hF, ω, L, hlen, hEq⟩

/-- Joint intended-domain witness on two non-cyclic $G_{24}$-qudits (`Fin 2 → G24`, order $64$)
inhabiting the repaired Theorem `main-theorem-2` (`clifford_multi_qudit_decomposition`). -/
public theorem witness_joint_multi_qudit_G24 :
    Fintype.card (Fin 2 → G24) = 64 ∧
    ∃ (U : UnitaryOp (Fin 2 → G24)),
      U ∈ cliffordGroup (Fin 2 → G24) ∧
      U ≠ 1 ∧
      ∃ (ω : Circle) (L : List (OneOrTwoQuditGate G24 2)),
        L.length ≤ 108 * (Nat.log 2 (Fintype.card G24) + 1) ^ 2 * (2 + 1) ^ 3 ∧
        U = phaseOp ω * evalOneOrTwoCircuit L := by
  have hcard : Fintype.card (Fin 2 → G24) = 64 := by
    simp [Fintype.card_prod, ZMod.card]
  let g0 : Fin 2 → G24 := fun _ ↦ (Multiplicative.ofAdd (1 : ZMod 2), 1)
  have hg0_ne : g0 ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : Fin 2 → G24 ↦ Multiplicative.toAdd (f 0).1) h
    simp [g0] at h0
  let U : UnitaryOp (Fin 2 → G24) := pauliX g0
  have hU_cliff : U ∈ cliffordGroup (Fin 2 → G24) :=
    pauliGroup_le_cliffordGroup (Fin 2 → G24) (pauliX_mem_pauliGroup g0)
  have hU_ne : U ≠ 1 := by
    intro h
    have hket := congrArg (fun V : UnitaryOp (Fin 2 → G24) ↦
      (V : EuclideanSpace ℂ (Fin 2 → G24) →L[ℂ] EuclideanSpace ℂ (Fin 2 → G24)) (ket 1)) h
    simp only [U, pauliX_ket, mul_one, unitaryOp_one_apply] at hket
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → G24) ↦ v.ofLp 1) hket
    simp [ket_apply, Ne.symm hg0_ne] at hcoord
  obtain ⟨ω, L, hlen, hEq⟩ := clifford_multi_qudit_decomposition 2 U hU_cliff
  exact ⟨hcard, U, hU_cliff, hU_ne, ω, L, hlen, hEq⟩

/-- Joint intended-domain witness on the non-cyclic group $G_{24}$ inhabiting
`IsStabilizerSubgroup`, a non-identity Pauli observable $Q$ of order $4$,
`gottesman_knill_clifford_simulation`, and `gottesman_knill_intermediate_measurement_step`. -/
public theorem witness_joint_stabilizer_gottesman_knill_G24 :
    ∃ (S : Subgroup (UnitaryOp G24)) (ψ : EuclideanSpace ℂ G24)
      (U Q : UnitaryOp G24),
      IsStabilizerSubgroup S ∧
      ‖ψ‖ = 1 ∧
      (∀ M ∈ S, (M : EuclideanSpace ℂ G24 →L[ℂ] EuclideanSpace ℂ G24) ψ = ψ) ∧
      U ∈ cliffordGroup G24 ∧
      Q ∈ pauliGroup G24 ∧
      Q ≠ 1 ∧
      Q ^ 4 = 1 := by
  obtain ⟨hS, hfix⟩ := stabilizer_ket_one G24
  obtain ⟨i, _⟩ := exists_isSymmetricDualIso G24
  let gQ : G24 := (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 4))
  have hgQ_ne : gQ ≠ 1 := by
    intro h
    have h1 := congrArg (fun x : G24 ↦ Multiplicative.toAdd x.1) h
    simp [gQ] at h1
  have hgQ4 : gQ ^ 4 = 1 := by
    apply Prod.ext
    · change (Multiplicative.ofAdd (1 : ZMod 2)) ^ 4 = 1
      rw [← ofAdd_nsmul]; rfl
    · change (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1
      rw [← ofAdd_nsmul]; rfl
  let Q : UnitaryOp G24 := pauliX gQ
  have hQ_ne : Q ≠ 1 := by
    intro h
    have hket := congrArg (fun V : UnitaryOp G24 ↦
      (V : EuclideanSpace ℂ G24 →L[ℂ] EuclideanSpace ℂ G24) (ket (1 : G24))) h
    simp only [Q, pauliX_ket, mul_one, unitaryOp_one_apply] at hket
    have hcoord := congrArg (fun v : EuclideanSpace ℂ G24 ↦ v.ofLp 1) hket
    simp [ket_apply, Ne.symm hgQ_ne] at hcoord
  have hQ4 : Q ^ 4 = 1 := by
    have hpow : ∀ n : ℕ, pauliX gQ ^ n = pauliX (gQ ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, pauliX_mul]
    rw [show Q = pauliX gQ from rfl, hpow 4, hgQ4, pauliX_one]
  exact ⟨ketOneStabilizer G24, ket (1 : G24), fourierGate i, Q,
    hS, norm_ket (1 : G24), hfix, fourierGate_mem_cliffordGroup i,
    pauliX_mem_pauliGroup gQ, hQ_ne, hQ4⟩

/-- Verified evaluation of the computable readout `simMeasureProb` on the non-cyclic group
$\mathbb{Z}_2 \times \mathbb{Z}_4$ (`q = ![2, 4]`, `q₀ = 4`): on the initial stabilizer tableau
`initTableau 2` (representing $\ket{1}$), outcome $(0, 0)$ has probability $1$ and outcome $(1, 0)$
has probability $0$. -/
public theorem witness_computable_simMeasureProb_G24 :
    let q : Fin 2 → ℕ := ![2, 4]
    simMeasureProb q 4 (initTableau 2) ![0, 0] = 1 ∧
    simMeasureProb q 4 (initTableau 2) ![1, 0] = 0 := by
  let q : Fin 2 → ℕ := ![2, 4]
  have hne : ∀ k : Fin 2, NeZero (q k) := fun k ↦ by fin_cases k <;> exact ⟨by decide⟩
  have hq : ∀ k : Fin 2, 0 < q k ∧ q k ∣ 4 := fun k ↦ by fin_cases k <;> decide
  obtain ⟨hS, hfix⟩ := stabilizer_ket_one (ModGroup q)
  have hgen := closure_initTableau (q := q) (q₀ := 4) (by norm_num) hq
  have hnorm : ‖ket (1 : ModGroup q)‖ = 1 := norm_ket (1 : ModGroup q)
  constructor
  · have hvec : groupToVec q (1 : ModGroup q) = ![0, 0] := by
      ext k; fin_cases k <;> rfl
    have hsound := simMeasureProb_sound (by norm_num) hq hS hgen hnorm hfix (1 : ModGroup q)
    rw [hvec] at hsound
    have hm : measureProb (ket (1 : ModGroup q)) {1} = 1 := by
      simp [measureProb, ket_apply]
    rw [hm] at hsound
    exact Rat.cast_injective (α := ℝ) (by simpa using hsound)
  · let g1 : ModGroup q := fun k ↦
      if h : k = 0 then h ▸ Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hvec : groupToVec q g1 = ![1, 0] := by
      ext k; fin_cases k <;> rfl
    have hg1_ne : g1 ≠ 1 := by
      intro h
      have h0 := congrArg (fun f : ModGroup q ↦ Multiplicative.toAdd (f 0)) h
      exact absurd h0 (by decide)
    have hsound := simMeasureProb_sound (by norm_num) hq hS hgen hnorm hfix g1
    rw [hvec] at hsound
    have hm : measureProb (ket (1 : ModGroup q)) {g1} = 0 := by
      simp [measureProb, ket_apply, hg1_ne]
    rw [hm] at hsound
    exact Rat.cast_injective (α := ℝ) (by simpa using hsound)

/-- Joint intended-domain witness for the repaired Section 6 Fourier split-subgroup theorem
(`fourier_split_subgroup_of_isSymmetric`) on the non-cyclic split product
$G_{24} = \mathbb{Z}_2 \times \mathbb{Z}_4$. -/
public theorem witness_joint_fourier_split_subgroup_G24 :
    ∃ (ξ : QuadraticFormG (Multiplicative (ZMod 2)))
      (hξ : ξ.IsNonDegenerate)
      (i : Char (Multiplicative (ZMod 4)) ≃* Multiplicative (ZMod 4)),
      IsSymmetricDualIso i ∧
      tensorOp (quadPhaseGate ξ) (autGate (MulEquiv.inv (Multiplicative (ZMod 4)))) *
        fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
        tensorOp (quadPhaseGate ξ) (1 : UnitaryOp (Multiplicative (ZMod 4))) *
        fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
        tensorOp (quadPhaseGate ξ) (1 : UnitaryOp (Multiplicative (ZMod 4))) =
      phaseOp (gaussSumCircle ξ hξ) *
        tensorOp (fourierGate ((MulEquiv.inv _).trans (dualIsoOfQuad ξ hξ)))
          (1 : UnitaryOp (Multiplicative (ZMod 4))) := by
  obtain ⟨ξ, hξ⟩ := exists_nonDegenerate_quad (Multiplicative (ZMod 2))
  obtain ⟨i, hi⟩ := exists_isSymmetricDualIso (Multiplicative (ZMod 4))
  exact ⟨ξ, hξ, i, hi, fourier_split_subgroup_of_isSymmetric ξ hξ i hi⟩

/-- Standing-hypothesis non-vacuity witness for the Section 5 universality refutation
(`magic_state_universality_refutation`) on $G_6 = \mathbb{Z}_2 \times \mathbb{Z}_3$ (order $6$):
`magicTPhase` satisfies every hypothesis of the Section 5 proposition (`main.tex:452-455`) and
`entanglingUnitary6 1` lies at operator-norm distance $> 1/2$ from every Clifford + `magicTPhase`
circuit (up to global phase). -/
public theorem witness_standing_hyps_magic_state_refutation :
    Fintype.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) = 6 ∧
    (∀ k : Multiplicative (ZMod 2) × Multiplicative (ZMod 3),
      ∃ η : QuadraticFormG (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)),
        ∀ g, (η g : ℂ) = (phaseBichar magicTPhase k g : ℂ)) ∧
    (¬ ∃ η : QuadraticFormG (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)),
      ∀ g, (η g : ℂ) = (magicTPhase g : ℂ)) ∧
    ∀ (ω : Circle),
      ∀ W ∈ cliffordPlusMagicSubgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))
        1 magicTPhase,
      (1 / 2 : ℝ) <
        ‖((entanglingUnitary6 1 (by norm_num) :
            UnitaryOp (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) :
            EuclideanSpace ℂ (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) →L[ℂ]
            EuclideanSpace ℂ (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) -
          ((phaseOp ω * W :
            UnitaryOp (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) :
            EuclideanSpace ℂ (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) →L[ℂ]
            EuclideanSpace ℂ (Fin 1 → Multiplicative (ZMod 2) × Multiplicative (ZMod 3)))‖ :=
  ⟨by simp [Fintype.card_prod, ZMod.card],
    magicTPhase_bichar_isQuadratic, magicTPhase_not_isQuadratic,
    magic_state_universality_refutation.2.2 1 (by norm_num)⟩

end Papers.arxiv_2402_13994
