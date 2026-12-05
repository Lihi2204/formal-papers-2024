module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqi Zhao, Andrew C. Doherty, Isaac H.
   Kim, "On the energy barrier of hypergraph product codes", arXiv:2407.20526v1,
   https://arxiv.org/abs/2407.20526v1, DOI: https://doi.org/10.1103/PhysRevLett.134.180601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Energy Barrier Foundations for Stabilizer, CSS, and Classical Codes

This module formalizes the foundational definitions of energy cost, Pauli operator paths,
quantum energy barrier (Definition 1, `\label{dfn:quantum_energy_barrier}`), and classical
energy barrier from `arXiv:2407.20526` (*On the energy barrier of hypergraph product codes*
by Guangqi Zhao, Andrew C. Doherty, and Isaac H. Kim).

## Main definitions

* `Papers.«arxiv-2407.20526».StabilizerGenerators`: a stabilizer code equipped with a finite
  indexed generating set `gen : ρ → PauliOp ι` generating `code.stabilizer`.
* `Papers.«arxiv-2407.20526».pauliEnergy`: the energy cost `ε(P)` of a Pauli operator `P`,
  counting anticommuting generators, together with the stabilizer Hamiltonian `hamiltonian`
  and its ground-state expectation identity `inner_hamiltonian_eq_pauliEnergy`.
* `Papers.«arxiv-2407.20526».PauliPath`, `Papers.«arxiv-2407.20526».pauliEnergyBarrier`,
  `Papers.«arxiv-2407.20526».quantumEnergyBarrierENat`,
  `Papers.«arxiv-2407.20526».quantumEnergyBarrier`: Pauli paths differing on at most one qubit
  per step, operator energy barrier `Δ(P)`, and code energy barrier `Δ(H)`.
* `Papers.«arxiv-2407.20526».ClassicalPath`, `Papers.«arxiv-2407.20526».classicalEnergy`,
  `Papers.«arxiv-2407.20526».classicalVecEnergyBarrier`,
  `Papers.«arxiv-2407.20526».classicalEnergyBarrierENat`,
  `Papers.«arxiv-2407.20526».classicalEnergyBarrier`: classical energy barrier counterparts.
* `Papers.«arxiv-2407.20526».cssStabilizerGenerators`: canonical generator presentation of a
  CSS code, its exact syndrome energy formula, and pure-`Z`/pure-`X` path projection identities.
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix
open InformationTheory.Coding
open scoped BigOperators InnerProductSpace

/-! ### 1. Auxiliary Pauli commutation and weight lemmas -/

section PauliAux

variable {ι : Type*} [Fintype ι]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- Two multi-qubit Pauli operators that do not commute anticommute: `P * Q = -I * (Q * P)`. -/
theorem pauliOp_anticommute_of_not_commute {P Q : PauliOp ι} (h : ¬ Commute P Q) :
    P * Q = PauliOp.negOne * (Q * P) := by
  have hsymp : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 := by
    have hne : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec ≠ 0 := by
      rw [ne_eq, ← PauliOp.commute_iff_symplecticInner_eq_zero]
      exact h
    exact (zmod2_cases _).resolve_left hne
  have hsum : (∑ q : ι, P.zVec q * Q.xVec q) + (∑ q : ι, Q.zVec q * P.xVec q) = 1 := by
    rw [← Finset.sum_add_distrib]
    simpa [PauliOp.symplecticInner_def, mul_comm, add_comm] using hsymp
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    have h2 : ∀ a b : ZMod 2, a + b = 1 →
        (2 : ZMod 4) * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
    have hph := h2 _ _ hsum
    rw [hph]
    ring
  · simp [add_comm]
  · simp [add_comm]

/-- Conjugating a Pauli operator `g` by a commuting Pauli operator `P` yields `g`. -/
theorem pauliOp_conj_of_commute {g P : PauliOp ι} (h : Commute g P) :
    P⁻¹ * g * P = g := by
  rw [mul_assoc, h.eq, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Conjugating a Pauli operator `g` by an anticommuting Pauli operator `P` yields `-g`. -/
theorem pauliOp_conj_of_not_commute {g P : PauliOp ι} (h : ¬ Commute g P) :
    P⁻¹ * g * P = PauliOp.negOne * g := by
  rw [mul_assoc, pauliOp_anticommute_of_not_commute h]
  have hcomm : Commute P⁻¹ PauliOp.negOne := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    simp [PauliOp.symplecticInner_def]
  rw [← mul_assoc, hcomm.eq, mul_assoc, ← mul_assoc P⁻¹ P, inv_mul_cancel, one_mul]

/-- The weight of `P⁻¹ * Q` equals the Hamming distance between their symplectic vectors. -/
theorem pauliOp_weight_inv_mul_eq_hammingDist (P Q : PauliOp ι) :
    (P⁻¹ * Q).weight = hammingDist P.symplecticVec Q.symplecticVec := by
  rw [PauliOp.weight_eq_hammingNorm, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv,
    hammingNorm, hammingDist]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ne_eq, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [h]

/-- The `Z`-component Hamming distance never exceeds the Pauli step weight `(P⁻¹ * Q).weight`. -/
theorem hammingDist_zVec_le_weight_inv_mul (P Q : PauliOp ι) :
    hammingDist P.zVec Q.zVec ≤ (P⁻¹ * Q).weight := by
  rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist, hammingDist]
  refine Finset.card_le_card fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, PauliOp.symplecticVec_apply,
    Prod.ext_iff] at hq ⊢
  exact fun h ↦ hq h.2

/-- The `X`-component Hamming distance never exceeds the Pauli step weight `(P⁻¹ * Q).weight`. -/
theorem hammingDist_xVec_le_weight_inv_mul (P Q : PauliOp ι) :
    hammingDist P.xVec Q.xVec ≤ (P⁻¹ * Q).weight := by
  rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist, hammingDist]
  refine Finset.card_le_card fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, PauliOp.symplecticVec_apply,
    Prod.ext_iff] at hq ⊢
  exact fun h ↦ hq h.1

/-- Weight of `pauliZ z` equals `hammingNorm z`. -/
@[simp]
theorem pauliOp_weight_pauliZ (z : ι → ZMod 2) :
    (PauliOp.pauliZ z).weight = hammingNorm z := by
  simp [PauliOp.weight_def, PauliOp.support_def, hammingNorm]

/-- Weight of `pauliX x` equals `hammingNorm x`. -/
@[simp]
theorem pauliOp_weight_pauliX (x : ι → ZMod 2) :
    (PauliOp.pauliX x).weight = hammingNorm x := by
  simp [PauliOp.weight_def, PauliOp.support_def, hammingNorm]

/-- Weight of `(pauliZ z₁)⁻¹ * pauliZ z₂` equals `hammingDist z₁ z₂`. -/
@[simp]
theorem pauliOp_weight_inv_mul_pauliZ (z₁ z₂ : ι → ZMod 2) :
    ((PauliOp.pauliZ z₁)⁻¹ * PauliOp.pauliZ z₂).weight = hammingDist z₁ z₂ := by
  rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist, hammingDist]
  congr 1
  ext q
  simp

/-- Weight of `(pauliX x₁)⁻¹ * pauliX x₂` equals `hammingDist x₁ x₂`. -/
@[simp]
theorem pauliOp_weight_inv_mul_pauliX (x₁ x₂ : ι → ZMod 2) :
    ((PauliOp.pauliX x₁)⁻¹ * PauliOp.pauliX x₂).weight = hammingDist x₁ x₂ := by
  rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist, hammingDist]
  congr 1
  ext q
  simp

end PauliAux

/-! ### 2. Stabilizer generator presentations, Hamiltonian, and energy cost -/

/-- A stabilizer code on finite qubit set `ι` paired with an indexed family of generators
`gen : ρ → PauliOp ι` generating `code.stabilizer`. -/
@[ext]
structure StabilizerGenerators (ρ ι : Type*) [Fintype ρ] [Fintype ι] [DecidableEq ι] where
  /-- The underlying quantum stabilizer code. -/
  code : StabilizerCode ι
  /-- Indexed family of stabilizer generators. -/
  gen : ρ → PauliOp ι
  /-- The indexed generators generate `code.stabilizer`. -/
  closure_eq : Subgroup.closure (Set.range gen) = code.stabilizer

section StabilizerEnergy

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- Every indexed generator lies in `S.code.stabilizer`. -/
theorem StabilizerGenerators.gen_mem (S : StabilizerGenerators ρ ι) (i : ρ) :
    S.gen i ∈ S.code.stabilizer :=
  S.closure_eq ▸ Subgroup.subset_closure ⟨i, rfl⟩

/-- Every indexed generator is an involution (`(S.gen i) * (S.gen i) = 1`). -/
theorem StabilizerGenerators.gen_mul_self (S : StabilizerGenerators ρ ι) (i : ρ) :
    S.gen i * S.gen i = 1 :=
  S.code.mul_self_eq_one (S.gen_mem i)

/-- The energy cost `ε(P)` of a Pauli operator `P` with respect to stabilizer generators `S`:
the number of generators `S.gen i` that anticommute with `P`. -/
noncomputable def pauliEnergy (S : StabilizerGenerators ρ ι) (P : PauliOp ι) : ℕ :=
  #(Finset.univ.filter fun i : ρ ↦
    PauliOp.symplecticInner (S.gen i).symplecticVec P.symplecticVec ≠ 0)

/-- `pauliEnergy S P` counts the generators that do not commute with `P`. -/
theorem pauliEnergy_eq_card_not_commute (S : StabilizerGenerators ρ ι) (P : PauliOp ι)
    [DecidablePred fun i : ρ ↦ ¬ Commute (S.gen i) P] :
    pauliEnergy S P = #(Finset.univ.filter fun i : ρ ↦ ¬ Commute (S.gen i) P) := by
  rw [pauliEnergy]
  congr 1
  ext i
  simp [PauliOp.commute_iff_symplecticInner_eq_zero]

/-- `pauliEnergy S P` counts the generators satisfying `S.gen i * P = -I * (P * S.gen i)`. -/
theorem pauliEnergy_eq_card_anticommute (S : StabilizerGenerators ρ ι) (P : PauliOp ι) :
    pauliEnergy S P =
      #(Finset.univ.filter fun i : ρ ↦ S.gen i * P = PauliOp.negOne * (P * S.gen i)) := by
  classical
  rw [pauliEnergy_eq_card_not_commute]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact pauliOp_anticommute_of_not_commute
  · intro hanti hcomm
    have h1 : PauliOp.negOne * (P * S.gen i) = P * S.gen i := hanti.symm.trans hcomm.eq
    have h2 : PauliOp.negOne = (1 : PauliOp ι) := by
      simpa using mul_right_cancel (b := P * S.gen i) (by simpa [one_mul] using h1)
    exact PauliOp.negOne_ne_one h2

/-- Symplectic inner product characterization of `pauliEnergy`. -/
theorem pauliEnergy_eq_card_symplecticInner (S : StabilizerGenerators ρ ι) (P : PauliOp ι) :
    pauliEnergy S P =
      #(Finset.univ.filter fun i : ρ ↦
        PauliOp.symplecticInner (S.gen i).symplecticVec P.symplecticVec ≠ 0) := by
  rfl

/-- The identity Pauli operator has energy `0`. -/
@[simp]
theorem pauliEnergy_one (S : StabilizerGenerators ρ ι) : pauliEnergy S 1 = 0 := by
  classical
  rw [pauliEnergy_eq_card_not_commute]
  simp [Commute.one_right]

/-- Any Pauli operator in the centralizer (in particular any logical or stabilizer operator)
has energy `0`. -/
theorem pauliEnergy_eq_zero_of_mem_centralizer {S : StabilizerGenerators ρ ι} {L : PauliOp ι}
    (hL : L ∈ S.code.centralizer) : pauliEnergy S L = 0 := by
  classical
  rw [pauliEnergy_eq_card_not_commute, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff] at hL
  exact not_not.mpr (hL (S.gen i) (S.gen_mem i))

omit [DecidableEq ι] in
private lemma symplecticInner_add_right (u v w : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u (v + w) =
      PauliOp.symplecticInner u v + PauliOp.symplecticInner u w := by
  rw [← PauliOp.symplecticBilin_apply, map_add, PauliOp.symplecticBilin_apply,
    PauliOp.symplecticBilin_apply]

/-- Left multiplication by any centralizer element `L ∈ S.code.centralizer` preserves energy. -/
theorem pauliEnergy_mul_left_of_mem_centralizer {S : StabilizerGenerators ρ ι}
    {L : PauliOp ι} (hL : L ∈ S.code.centralizer) (P : PauliOp ι) :
    pauliEnergy S (L * P) = pauliEnergy S P := by
  rw [pauliEnergy_eq_card_symplecticInner, pauliEnergy_eq_card_symplecticInner]
  congr 1
  ext i
  have hLi : PauliOp.symplecticInner (S.gen i).symplecticVec L.symplecticVec = 0 :=
    (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hL) _
      (StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨S.gen i, S.gen_mem i, rfl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.symplecticVec_mul,
    symplecticInner_add_right, hLi, zero_add]

/-- Right multiplication by any centralizer element `L ∈ S.code.centralizer` preserves energy. -/
theorem pauliEnergy_mul_right_of_mem_centralizer {S : StabilizerGenerators ρ ι}
    {L : PauliOp ι} (hL : L ∈ S.code.centralizer) (P : PauliOp ι) :
    pauliEnergy S (P * L) = pauliEnergy S P := by
  rw [pauliEnergy_eq_card_symplecticInner, pauliEnergy_eq_card_symplecticInner]
  congr 1
  ext i
  have hLi : PauliOp.symplecticInner (S.gen i).symplecticVec L.symplecticVec = 0 :=
    (StabilizerCode.mem_centralizer_iff_symplecticInner.mp hL) _
      (StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨S.gen i, S.gen_mem i, rfl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.symplecticVec_mul,
    symplecticInner_add_right, hLi, add_zero]

/-- Energy depends only on the binary symplectic vector of `P` (not its global phase). -/
theorem pauliEnergy_eq_of_symplecticVec_eq {S : StabilizerGenerators ρ ι} {P Q : PauliOp ι}
    (h : P.symplecticVec = Q.symplecticVec) : pauliEnergy S P = pauliEnergy S Q := by
  rw [pauliEnergy_eq_card_symplecticInner, pauliEnergy_eq_card_symplecticInner, h]

/-- Subadditivity of `pauliEnergy` under multiplication of Pauli operators. -/
theorem pauliEnergy_mul_le (S : StabilizerGenerators ρ ι) (P Q : PauliOp ι) :
    pauliEnergy S (P * Q) ≤ pauliEnergy S P + pauliEnergy S Q := by
  classical
  rw [pauliEnergy_eq_card_symplecticInner, pauliEnergy_eq_card_symplecticInner,
    pauliEnergy_eq_card_symplecticInner]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.symplecticVec_mul,
    symplecticInner_add_right, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- The stabilizer code Hamiltonian `H = ∑ i, (1 / 2) • (I - s_i)` on `QubitHilbert ι`. -/
noncomputable def StabilizerGenerators.hamiltonian (S : StabilizerGenerators ρ ι) :
    QubitHilbert ι →ₗ[ℂ] QubitHilbert ι :=
  ∑ i : ρ, ((2 : ℂ)⁻¹) • (LinearMap.id - (S.gen i).toLin)

private lemma inner_pauliOp_toLin_conj (P g : PauliOp ι) (ψ : QubitHilbert ι) :
    ⟪P.toLin ψ, g.toLin (P.toLin ψ)⟫_ℂ = ⟪ψ, (P⁻¹ * g * P).toLin ψ⟫_ℂ := by
  have h1 : g.toLin (P.toLin ψ) = (g * P).toLin ψ := by simp [PauliOp.toLin_mul]
  have h2 : (P⁻¹ * g * P).toLin ψ = (P⁻¹).toLin ((g * P).toLin ψ) := by
    simp [mul_assoc, PauliOp.toLin_mul]
  rw [h1, h2]
  have hct : P.toMatrix.conjTranspose = (P⁻¹).toMatrix := by
    calc P.toMatrix.conjTranspose
        = P.toMatrix.conjTranspose * (P * P⁻¹).toMatrix := by simp
      _ = (P.toMatrix.conjTranspose * P.toMatrix) * (P⁻¹).toMatrix := by
          rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
      _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  simp only [PauliOp.toLin_def, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [← hct]
  change ((g * P).toMatrix *ᵥ ψ.ofLp) ⬝ᵥ star (P.toMatrix *ᵥ ψ.ofLp) =
    (P.toMatrixᴴ *ᵥ ((g * P).toMatrix *ᵥ ψ.ofLp)) ⬝ᵥ star ψ.ofLp
  rw [Matrix.star_mulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec (star ψ.ofLp) P.toMatrixᴴ ((g * P).toMatrix *ᵥ ψ.ofLp),
    dotProduct_comm]

/-- For any normalized code state `ψ ∈ S.code.codeSubspace` (`‖ψ‖ = 1`), the Hamiltonian
expectation value `⟨P ψ, H (P ψ)⟩` equals `pauliEnergy S P`. -/
theorem inner_hamiltonian_eq_pauliEnergy (S : StabilizerGenerators ρ ι) (P : PauliOp ι)
    {ψ : QubitHilbert ι} (hψ : ψ ∈ S.code.codeSubspace) (hnorm : ‖ψ‖ = 1) :
    ⟪P.toLin ψ, S.hamiltonian (P.toLin ψ)⟫_ℂ = (pauliEnergy S P : ℂ) := by
  classical
  have hself : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hPnorm : ⟪P.toLin ψ, P.toLin ψ⟫_ℂ = 1 := by
    have h := inner_pauliOp_toLin_conj P 1 ψ
    rw [PauliOp.toLin_one, LinearMap.id_apply, mul_one, inv_mul_cancel, PauliOp.toLin_one,
      LinearMap.id_apply, hself] at h
    exact h
  rw [StabilizerGenerators.hamiltonian, LinearMap.sum_apply, inner_sum]
  have hterm : ∀ i : ρ,
      ⟪P.toLin ψ,
          (((2 : ℂ)⁻¹ • (LinearMap.id - (S.gen i).toLin) :
            QubitHilbert ι →ₗ[ℂ] QubitHilbert ι) (P.toLin ψ))⟫_ℂ =
        if ¬ Commute (S.gen i) P then 1 else 0 := by
    intro i
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, inner_smul_right,
      inner_sub_right, hPnorm, inner_pauliOp_toLin_conj]
    have hgi : (S.gen i).toLin ψ = ψ :=
      StabilizerCode.mem_codeSubspace_iff.mp hψ (S.gen i) (S.gen_mem i)
    by_cases hc : Commute (S.gen i) P
    · rw [pauliOp_conj_of_commute hc, hgi, hself]
      simp [hc]
    · rw [pauliOp_conj_of_not_commute hc]
      have hneg : (PauliOp.negOne * S.gen i).toLin ψ = -ψ := by
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hgi, PauliOp.toLin_def,
          PauliOp.toMatrix_negOne]
        ext x
        simp
      rw [hneg, inner_neg_right, hself]
      simp only [hc, not_false_eq_true, ↓reduceIte]
      ring
  simp_rw [hterm]
  rw [pauliEnergy_eq_card_not_commute, Finset.sum_boole]

end StabilizerEnergy

/-! ### 3. Pauli paths and quantum energy barrier (Definition 1) -/

/-- A Pauli path `P_0, P_1, ..., P_t` from `P₀` to `P₁` in `PauliOp ι` where consecutive
operators differ on at most one qubit (`((step i.castSucc)⁻¹ * step i.succ).weight ≤ 1`). -/
structure PauliPath {ι : Type*} [Fintype ι] [DecidableEq ι] (P₀ P₁ : PauliOp ι) where
  /-- Number of steps `t` in the path. -/
  length : ℕ
  /-- Sequence of Pauli operators along the path. -/
  step : Fin (length + 1) → PauliOp ι
  /-- Starting operator equality `step 0 = P₀`. -/
  start_eq : step 0 = P₀
  /-- Ending operator equality `step ⟨length, _⟩ = P₁`. -/
  finish_eq : step ⟨length, Nat.lt_succ_self length⟩ = P₁
  /-- Consecutive operators differ on at most one qubit. -/
  step_weight : ∀ i : Fin length, ((step i.castSucc)⁻¹ * step i.succ).weight ≤ 1

namespace PauliPath

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- Constant length-`0` path from `P` to `P`. -/
def refl (P : PauliOp ι) : PauliPath P P where
  length := 0
  step := fun _ ↦ P
  start_eq := rfl
  finish_eq := rfl
  step_weight i := Fin.elim0 i

/-- Single-step path from `P` to `Q` when `(P⁻¹ * Q).weight ≤ 1`. -/
def single {P Q : PauliOp ι} (h : (P⁻¹ * Q).weight ≤ 1) : PauliPath P Q where
  length := 1
  step i := if i.1 = 0 then P else Q
  start_eq := rfl
  finish_eq := rfl
  step_weight i := by
    fin_cases i
    simpa using h

/-- Concatenation of a path `r₁ : PauliPath P₀ P₁` and `r₂ : PauliPath P₁ P₂`. -/
def append {P₀ P₁ P₂ : PauliOp ι} (r₁ : PauliPath P₀ P₁) (r₂ : PauliPath P₁ P₂) :
    PauliPath P₀ P₂ where
  length := r₁.length + r₂.length
  step i :=
    if h : i.1 ≤ r₁.length then
      r₁.step ⟨i.1, Nat.lt_succ_of_le h⟩
    else
      r₂.step ⟨i.1 - r₁.length, by omega⟩
  start_eq := by
    simp [r₁.start_eq]
  finish_eq := by
    by_cases h : r₂.length = 0
    · simp only [h, add_zero, le_refl, ↓reduceDIte, r₁.finish_eq]
      have h12 : P₁ = P₂ := by
        have h0 : r₂.step 0 = P₁ := r₂.start_eq
        have h1 : r₂.step ⟨r₂.length, Nat.lt_succ_self _⟩ = P₂ := r₂.finish_eq
        have hidx : (0 : Fin (r₂.length + 1)) = ⟨r₂.length, Nat.lt_succ_self _⟩ := by
          ext; exact h.symm
        rw [← h0, hidx, h1]
      exact h12
    · have hgt : ¬ r₁.length + r₂.length ≤ r₁.length := by omega
      simp only [hgt, ↓reduceDIte]
      convert r₂.finish_eq using 2
      ext
      dsimp only
      omega
  step_weight i := by
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : i.1 < r₁.length
    · have ha : i.1 ≤ r₁.length := Nat.le_of_lt h1
      have hb : i.1 + 1 ≤ r₁.length := h1
      simp only [ha, hb, ↓reduceDIte]
      exact r₁.step_weight ⟨i.1, h1⟩
    · by_cases h2 : i.1 = r₁.length
      · have ha : i.1 ≤ r₁.length := le_of_eq h2
        have hb : ¬ i.1 + 1 ≤ r₁.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        have heq1 : r₁.step ⟨i.1, Nat.lt_succ_of_le ha⟩ = r₂.step 0 := by
          have : (⟨i.1, Nat.lt_succ_of_le ha⟩ : Fin (r₁.length + 1)) =
              ⟨r₁.length, Nat.lt_succ_self _⟩ := by ext; exact h2
          rw [this, r₁.finish_eq, r₂.start_eq]
        rw [heq1]
        have hr2pos : 0 < r₂.length := by omega
        have heq2 : (⟨i.1 + 1 - r₁.length, by omega⟩ : Fin (r₂.length + 1)) =
            (⟨0, hr2pos⟩ : Fin r₂.length).succ := by ext; simp [h2]
        rw [heq2]
        exact r₂.step_weight ⟨0, hr2pos⟩
      · have ha : ¬ i.1 ≤ r₁.length := by omega
        have hb : ¬ i.1 + 1 ≤ r₁.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        have hi : i.1 - r₁.length < r₂.length := by omega
        have heq : (⟨i.1 + 1 - r₁.length, by omega⟩ : Fin (r₂.length + 1)) =
            (⟨i.1 - r₁.length, hi⟩ : Fin r₂.length).succ := by
          ext; dsimp only [Fin.val_succ]; omega
        rw [heq]
        exact r₂.step_weight ⟨i.1 - r₁.length, hi⟩

/-- Left-multiplying every operator in a path by a fixed Pauli operator `L`. -/
def mulLeft (L : PauliOp ι) {P₀ P₁ : PauliOp ι} (r : PauliPath P₀ P₁) :
    PauliPath (L * P₀) (L * P₁) where
  length := r.length
  step i := L * r.step i
  start_eq := by rw [r.start_eq]
  finish_eq := by rw [r.finish_eq]
  step_weight i := by
    have hmul : (L * r.step i.castSucc)⁻¹ * (L * r.step i.succ) =
        (r.step i.castSucc)⁻¹ * r.step i.succ := by
      group
    rw [hmul]
    exact r.step_weight i

/-- Highest energy attained along a Pauli path `r` with respect to stabilizer generators `S`. -/
noncomputable def maxEnergy (S : StabilizerGenerators ρ ι) {P₀ P₁ : PauliOp ι}
    (r : PauliPath P₀ P₁) : ℕ :=
  Finset.univ.sup fun i : Fin (r.length + 1) ↦ pauliEnergy S (r.step i)

/-- Every step energy is at most `r.maxEnergy S`. -/
theorem pauliEnergy_le_maxEnergy (S : StabilizerGenerators ρ ι) {P₀ P₁ : PauliOp ι}
    (r : PauliPath P₀ P₁) (i : Fin (r.length + 1)) :
    pauliEnergy S (r.step i) ≤ r.maxEnergy S :=
  Finset.le_sup (f := fun j : Fin (r.length + 1) ↦ pauliEnergy S (r.step j)) (Finset.mem_univ i)

/-- `r.maxEnergy S ≤ e` iff every step of `r` has energy at most `e`. -/
theorem maxEnergy_le_iff (S : StabilizerGenerators ρ ι) {P₀ P₁ : PauliOp ι}
    (r : PauliPath P₀ P₁) {e : ℕ} :
    r.maxEnergy S ≤ e ↔ ∀ i : Fin (r.length + 1), pauliEnergy S (r.step i) ≤ e := by
  simp [maxEnergy, Finset.sup_le_iff]

/-- The maximum energy of an appended path is at most `max (r₁.maxEnergy S) (r₂.maxEnergy S)`. -/
theorem maxEnergy_append_le (S : StabilizerGenerators ρ ι) {P₀ P₁ P₂ : PauliOp ι}
    (r₁ : PauliPath P₀ P₁) (r₂ : PauliPath P₁ P₂) :
    (r₁.append r₂).maxEnergy S ≤ max (r₁.maxEnergy S) (r₂.maxEnergy S) := by
  rw [maxEnergy_le_iff]
  intro i
  have hi : i.1 < r₁.length + r₂.length + 1 := i.2
  change pauliEnergy S (if h : i.1 ≤ r₁.length then r₁.step ⟨i.1, Nat.lt_succ_of_le h⟩
    else r₂.step ⟨i.1 - r₁.length, by omega⟩) ≤ _
  split_ifs with h
  · exact le_trans (r₁.pauliEnergy_le_maxEnergy S _) (le_max_left _ _)
  · exact le_trans (r₂.pauliEnergy_le_maxEnergy S _) (le_max_right _ _)

/-- Left multiplication by a centralizer element preserves `maxEnergy`. -/
theorem maxEnergy_mulLeft_of_mem_centralizer {S : StabilizerGenerators ρ ι}
    {L : PauliOp ι} (hL : L ∈ S.code.centralizer) {P₀ P₁ : PauliOp ι} (r : PauliPath P₀ P₁) :
    (r.mulLeft L).maxEnergy S = r.maxEnergy S := by
  simp only [maxEnergy, mulLeft, pauliEnergy_mul_left_of_mem_centralizer hL]
  rfl

/-- Existence of a Pauli path between any two Pauli operators (changing one qubit at a time). -/
theorem exists_path (P₀ P₁ : PauliOp ι) : Nonempty (PauliPath P₀ P₁) := by
  suffices ∀ n : ℕ, ∀ A B : PauliOp ι, (A⁻¹ * B).weight ≤ n → Nonempty (PauliPath A B) from
    this ((P₀⁻¹ * P₁).weight) P₀ P₁ le_rfl
  intro n
  induction n with
  | zero =>
    intro A B h
    exact ⟨single (le_trans h (Nat.zero_le 1))⟩
  | succ k ih =>
    intro A B h
    by_cases hw : (A⁻¹ * B).weight ≤ 1
    · exact ⟨single hw⟩
    · have hne : (A⁻¹ * B).support.Nonempty := by
        rw [← Finset.card_pos, ← PauliOp.weight_def]
        omega
      obtain ⟨q₀, hq₀⟩ := hne
      let M : PauliOp ι :=
        ⟨A.phase, Function.update A.xVec q₀ (B.xVec q₀), Function.update A.zVec q₀ (B.zVec q₀)⟩
      have hAM : (A⁻¹ * M).weight ≤ 1 := by
        rw [pauliOp_weight_inv_mul_eq_hammingDist, hammingDist]
        refine (Finset.card_le_card (t := {q₀}) fun q hq ↦ ?_).trans (by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          PauliOp.symplecticVec_apply, Finset.mem_singleton] at hq ⊢
        by_contra hne'
        exact hq (Prod.ext (by simp [M, hne']) (by simp [M, hne']))
      have hMB : (M⁻¹ * B).weight ≤ k := by
        have hsub : (M⁻¹ * B).support ⊆ (A⁻¹ * B).support.erase q₀ := by
          intro q hq
          rw [Finset.mem_erase]
          rw [PauliOp.mem_support_iff, PauliOp.xVec_mul, PauliOp.zVec_mul, PauliOp.xVec_inv,
            PauliOp.zVec_inv, Pi.add_apply, Pi.add_apply] at hq
          have hqne : q ≠ q₀ := by
            rintro rfl
            simp only [M, Function.update_self, zmod2_add_self, ne_eq, not_true_eq_false,
              or_self] at hq
          refine ⟨hqne, ?_⟩
          rw [PauliOp.mem_support_iff, PauliOp.xVec_mul, PauliOp.zVec_mul, PauliOp.xVec_inv,
            PauliOp.zVec_inv, Pi.add_apply, Pi.add_apply]
          simpa [M, hqne] using hq
        have hcard : (M⁻¹ * B).weight ≤ (A⁻¹ * B).weight - 1 := by
          rw [PauliOp.weight_def, PauliOp.weight_def, ← Finset.card_erase_of_mem hq₀]
          exact Finset.card_le_card hsub
        omega
      obtain ⟨r⟩ := ih M B hMB
      exact ⟨(single hAM).append r⟩

end PauliPath

section QuantumEnergyBarrier

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- The energy barrier `Δ(P)` of a Pauli operator `P` with respect to stabilizer generators `S`:
the minimum over all paths `r ∈ w(I, P)` of `r.maxEnergy S`. -/
noncomputable def pauliEnergyBarrier (S : StabilizerGenerators ρ ι) (P : PauliOp ι) : ℕ :=
  sInf {e : ℕ | ∃ r : PauliPath 1 P, r.maxEnergy S = e}

/-- Every path from `1` to `P` upper-bounds `pauliEnergyBarrier S P`. -/
theorem pauliEnergyBarrier_le_maxEnergy (S : StabilizerGenerators ρ ι) {P : PauliOp ι}
    (r : PauliPath 1 P) : pauliEnergyBarrier S P ≤ r.maxEnergy S :=
  Nat.sInf_le ⟨r, rfl⟩

/-- There exists an optimal path `r : PauliPath 1 P` attaining `pauliEnergyBarrier S P`. -/
theorem exists_pauliPath_maxEnergy_eq (S : StabilizerGenerators ρ ι) (P : PauliOp ι) :
    ∃ r : PauliPath 1 P, r.maxEnergy S = pauliEnergyBarrier S P := by
  obtain ⟨r₀⟩ := PauliPath.exists_path (1 : PauliOp ι) P
  exact Nat.sInf_mem (s := {e : ℕ | ∃ r : PauliPath 1 P, r.maxEnergy S = e})
    ⟨r₀.maxEnergy S, r₀, rfl⟩

/-- Lower-bound characterization of `pauliEnergyBarrier S P`. -/
theorem le_pauliEnergyBarrier_iff (S : StabilizerGenerators ρ ι) (P : PauliOp ι) {d : ℕ} :
    d ≤ pauliEnergyBarrier S P ↔ ∀ r : PauliPath 1 P, d ≤ r.maxEnergy S := by
  refine ⟨fun hd r ↦ hd.trans (pauliEnergyBarrier_le_maxEnergy S r), fun hall ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq S P
  exact hr ▸ hall r

/-- The energy barrier of the identity operator is `0`. -/
@[simp]
theorem pauliEnergyBarrier_one (S : StabilizerGenerators ρ ι) :
    pauliEnergyBarrier S 1 = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  calc pauliEnergyBarrier S 1
      ≤ (PauliPath.refl (1 : PauliOp ι)).maxEnergy S := pauliEnergyBarrier_le_maxEnergy S _
    _ = 0 := by simp [PauliPath.maxEnergy, PauliPath.refl]

/-- Extended (`ℕ∞`-valued) energy barrier `Δ(H)` of a stabilizer code with generators `S`
(Definition 1, `\label{dfn:quantum_energy_barrier}`): equals `⊤` when `numLogicalQubits = 0`. -/
noncomputable def quantumEnergyBarrierENat (S : StabilizerGenerators ρ ι) : ℕ∞ :=
  ⨅ (L : PauliOp ι) (_ : S.code.IsNontrivialLogical L), (pauliEnergyBarrier S L : ℕ∞)

/-- Natural-valued energy barrier `Δ(H)` of a stabilizer code with generators `S`
(Definition 1, `\label{dfn:quantum_energy_barrier}`). -/
noncomputable def quantumEnergyBarrier (S : StabilizerGenerators ρ ι) : ℕ :=
  sInf {e : ℕ | ∃ L : PauliOp ι, S.code.IsNontrivialLogical L ∧ pauliEnergyBarrier S L = e}

/-- Every nontrivial logical operator upper-bounds `quantumEnergyBarrierENat S`. -/
theorem quantumEnergyBarrierENat_le (S : StabilizerGenerators ρ ι) {L : PauliOp ι}
    (hL : S.code.IsNontrivialLogical L) :
    quantumEnergyBarrierENat S ≤ (pauliEnergyBarrier S L : ℕ∞) :=
  iInf₂_le L hL

/-- Lower-bound characterization of `quantumEnergyBarrierENat S`. -/
theorem le_quantumEnergyBarrierENat_iff (S : StabilizerGenerators ρ ι) (d : ℕ∞) :
    d ≤ quantumEnergyBarrierENat S ↔
      ∀ L : PauliOp ι, S.code.IsNontrivialLogical L → d ≤ (pauliEnergyBarrier S L : ℕ∞) := by
  simp [quantumEnergyBarrierENat]

/-- `quantumEnergyBarrierENat S = ⊤` if and only if `S.code.numLogicalQubits = 0`. -/
@[simp]
theorem quantumEnergyBarrierENat_eq_top_iff (S : StabilizerGenerators ρ ι) :
    quantumEnergyBarrierENat S = ⊤ ↔ S.code.numLogicalQubits = 0 := by
  rw [quantumEnergyBarrierENat, iInf_eq_top]
  have h : (∀ L : PauliOp ι,
      (⨅ (_ : S.code.IsNontrivialLogical L), (pauliEnergyBarrier S L : ℕ∞)) = ⊤) ↔
      ¬ ∃ L, S.code.IsNontrivialLogical L := by
    simp [iInf_eq_top]
  rw [h, S.code.exists_isNontrivialLogical_iff]
  omega

/-- Every nontrivial logical operator upper-bounds `quantumEnergyBarrier S`. -/
theorem quantumEnergyBarrier_le (S : StabilizerGenerators ρ ι) {L : PauliOp ι}
    (hL : S.code.IsNontrivialLogical L) :
    quantumEnergyBarrier S ≤ pauliEnergyBarrier S L :=
  Nat.sInf_le ⟨L, hL, rfl⟩

/-- When `0 < S.code.numLogicalQubits`, a nontrivial logical operator attains
`quantumEnergyBarrier S`. -/
theorem exists_isNontrivialLogical_barrier_eq (S : StabilizerGenerators ρ ι)
    (hk : 0 < S.code.numLogicalQubits) :
    ∃ L : PauliOp ι, S.code.IsNontrivialLogical L ∧
      pauliEnergyBarrier S L = quantumEnergyBarrier S := by
  obtain ⟨L₀, hL₀⟩ := S.code.exists_isNontrivialLogical_iff.mpr hk
  exact Nat.sInf_mem (s := {e : ℕ | ∃ L, S.code.IsNontrivialLogical L ∧ pauliEnergyBarrier S L = e})
    ⟨pauliEnergyBarrier S L₀, L₀, hL₀, rfl⟩

/-- When `0 < S.code.numLogicalQubits`, `quantumEnergyBarrierENat S` equals
`(quantumEnergyBarrier S : ℕ∞)`. -/
theorem quantumEnergyBarrierENat_eq_coe (S : StabilizerGenerators ρ ι)
    (hk : 0 < S.code.numLogicalQubits) :
    quantumEnergyBarrierENat S = (quantumEnergyBarrier S : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun L hL ↦ Nat.cast_le.mpr (quantumEnergyBarrier_le S hL))
  obtain ⟨L, hL, hbar⟩ := exists_isNontrivialLogical_barrier_eq S hk
  exact (quantumEnergyBarrierENat_le S hL).trans (by rw [hbar])

end QuantumEnergyBarrier

/-! ### 4. Classical energy barrier -/

/-- A classical path `x_0, ..., x_t` in `ι → ZMod 2` where consecutive bit-strings differ in
at most one bit (`hammingDist (step i.castSucc) (step i.succ) ≤ 1`). -/
structure ClassicalPath {ι : Type*} [Fintype ι] (x₀ x₁ : ι → ZMod 2) where
  /-- Number of steps `t` in the path. -/
  length : ℕ
  /-- Sequence of binary vectors along the path. -/
  step : Fin (length + 1) → (ι → ZMod 2)
  /-- Starting vector equality `step 0 = x₀`. -/
  start_eq : step 0 = x₀
  /-- Ending vector equality `step ⟨length, _⟩ = x₁`. -/
  finish_eq : step ⟨length, Nat.lt_succ_self length⟩ = x₁
  /-- Consecutive bit-strings differ in at most one coordinate. -/
  step_dist : ∀ i : Fin length, hammingDist (step i.castSucc) (step i.succ) ≤ 1

section ClassicalEnergyBarrier

variable {ρ ι : Type*} [Fintype ι]

/-- Existence of a nonzero codeword of `H` is equivalent to `0 < finrank (ZMod 2) H.checkedBy`. -/
theorem exists_nonzero_codeword_iff (H : Matrix ρ ι (ZMod 2)) :
    (∃ x : ι → ZMod 2, H *ᵥ x = 0 ∧ x ≠ 0) ↔ 0 < Module.finrank (ZMod 2) H.checkedBy := by
  constructor
  · rintro ⟨x, hx, hx0⟩
    have hne : (H.checkedBy : Submodule (ZMod 2) (ι → ZMod 2)) ≠ ⊥ := by
      intro hbot
      have hmem : x ∈ (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) :=
        hbot ▸ Matrix.mem_checkedBy_iff.mpr hx
      exact hx0 (Submodule.mem_bot (R := ZMod 2) |>.mp hmem)
    exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
  · intro hpos
    have hne : (H.checkedBy : Submodule (ZMod 2) (ι → ZMod 2)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, Matrix.mem_checkedBy_iff.mp hx, hx0⟩

variable [Fintype ρ]

/-- Classical energy `ε_H(x) = wt(H x)` of a bit-string `x : ι → ZMod 2` for parity-check
matrix `H : Matrix ρ ι (ZMod 2)`. -/
def classicalEnergy (H : Matrix ρ ι (ZMod 2)) (x : ι → ZMod 2) : ℕ :=
  hammingNorm (H *ᵥ x)

/-- Formula for `classicalEnergy H x` as the syndrome Hamming weight `hammingNorm (H *ᵥ x)`. -/
theorem classicalEnergy_eq (H : Matrix ρ ι (ZMod 2)) (x : ι → ZMod 2) :
    classicalEnergy H x = hammingNorm (H *ᵥ x) := by
  rfl

/-- Highest classical energy along a classical path `r`. -/
def ClassicalPath.maxEnergy (H : Matrix ρ ι (ZMod 2)) {x₀ x₁ : ι → ZMod 2}
    (r : ClassicalPath x₀ x₁) : ℕ :=
  Finset.univ.sup fun i : Fin (r.length + 1) ↦ classicalEnergy H (r.step i)

/-- Every step energy is at most `r.maxEnergy H`. -/
theorem ClassicalPath.energy_le_maxEnergy (H : Matrix ρ ι (ZMod 2)) {x₀ x₁ : ι → ZMod 2}
    (r : ClassicalPath x₀ x₁) (i : Fin (r.length + 1)) :
    classicalEnergy H (r.step i) ≤ r.maxEnergy H :=
  Finset.le_sup (f := fun j : Fin (r.length + 1) ↦ classicalEnergy H (r.step j)) (Finset.mem_univ i)

/-- `r.maxEnergy H ≤ e` iff every step has energy at most `e`. -/
theorem ClassicalPath.maxEnergy_le_iff (H : Matrix ρ ι (ZMod 2)) {x₀ x₁ : ι → ZMod 2}
    (r : ClassicalPath x₀ x₁) {e : ℕ} :
    r.maxEnergy H ≤ e ↔ ∀ i : Fin (r.length + 1), classicalEnergy H (r.step i) ≤ e := by
  simp [ClassicalPath.maxEnergy, Finset.sup_le_iff]

/-- Existence of a classical path between any two binary vectors. -/
theorem ClassicalPath.exists_path (x₀ x₁ : ι → ZMod 2) : Nonempty (ClassicalPath x₀ x₁) := by
  classical
  obtain ⟨r⟩ := PauliPath.exists_path (PauliOp.pauliZ x₀) (PauliOp.pauliZ x₁)
  refine ⟨{
    length := r.length
    step := fun i ↦ (r.step i).zVec
    start_eq := by rw [r.start_eq, PauliOp.zVec_pauliZ]
    finish_eq := by rw [r.finish_eq, PauliOp.zVec_pauliZ]
    step_dist := fun i ↦ (hammingDist_zVec_le_weight_inv_mul _ _).trans (r.step_weight i)
  }⟩

/-- Classical energy barrier `Δ_H(x)` of a vector `x : ι → ZMod 2`. -/
noncomputable def classicalVecEnergyBarrier (H : Matrix ρ ι (ZMod 2)) (x : ι → ZMod 2) : ℕ :=
  sInf {e : ℕ | ∃ r : ClassicalPath 0 x, r.maxEnergy H = e}

/-- Every classical path from `0` to `x` upper-bounds `classicalVecEnergyBarrier H x`. -/
theorem classicalVecEnergyBarrier_le_maxEnergy (H : Matrix ρ ι (ZMod 2)) {x : ι → ZMod 2}
    (r : ClassicalPath 0 x) : classicalVecEnergyBarrier H x ≤ r.maxEnergy H :=
  Nat.sInf_le ⟨r, rfl⟩

/-- There exists an optimal classical path attaining `classicalVecEnergyBarrier H x`. -/
theorem exists_classicalPath_maxEnergy_eq (H : Matrix ρ ι (ZMod 2)) (x : ι → ZMod 2) :
    ∃ r : ClassicalPath 0 x, r.maxEnergy H = classicalVecEnergyBarrier H x := by
  obtain ⟨r₀⟩ := ClassicalPath.exists_path (0 : ι → ZMod 2) x
  exact Nat.sInf_mem (s := {e : ℕ | ∃ r : ClassicalPath 0 x, r.maxEnergy H = e})
    ⟨r₀.maxEnergy H, r₀, rfl⟩

/-- Extended (`ℕ∞`-valued) classical energy barrier `Δ(H)` over nonzero codewords of `H`
(equals `⊤` when `H.checkedBy = ⊥`). -/
noncomputable def classicalEnergyBarrierENat (H : Matrix ρ ι (ZMod 2)) : ℕ∞ :=
  ⨅ (x : ι → ZMod 2) (_ : H *ᵥ x = 0) (_ : x ≠ 0), (classicalVecEnergyBarrier H x : ℕ∞)

/-- Natural-valued classical energy barrier `Δ(H)` over nonzero codewords of `H`. -/
noncomputable def classicalEnergyBarrier (H : Matrix ρ ι (ZMod 2)) : ℕ :=
  sInf {e : ℕ | ∃ x : ι → ZMod 2, H *ᵥ x = 0 ∧ x ≠ 0 ∧ classicalVecEnergyBarrier H x = e}

/-- Every nonzero codeword `x ∈ ker H` upper-bounds `classicalEnergyBarrierENat H`. -/
theorem classicalEnergyBarrierENat_le (H : Matrix ρ ι (ZMod 2)) {x : ι → ZMod 2}
    (hx : H *ᵥ x = 0) (hx0 : x ≠ 0) :
    classicalEnergyBarrierENat H ≤ (classicalVecEnergyBarrier H x : ℕ∞) :=
  iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le hx0 le_rfl))

/-- Lower-bound characterization of `classicalEnergyBarrierENat H`. -/
theorem le_classicalEnergyBarrierENat_iff (H : Matrix ρ ι (ZMod 2)) (d : ℕ∞) :
    d ≤ classicalEnergyBarrierENat H ↔
      ∀ x : ι → ZMod 2, H *ᵥ x = 0 → x ≠ 0 → d ≤ (classicalVecEnergyBarrier H x : ℕ∞) := by
  simp [classicalEnergyBarrierENat]

/-- `classicalEnergyBarrierENat H = ⊤` iff `Module.finrank (ZMod 2) H.checkedBy = 0`. -/
@[simp]
theorem classicalEnergyBarrierENat_eq_top_iff (H : Matrix ρ ι (ZMod 2)) :
    classicalEnergyBarrierENat H = ⊤ ↔ Module.finrank (ZMod 2) H.checkedBy = 0 := by
  rw [classicalEnergyBarrierENat, iInf_eq_top]
  have h : (∀ x : ι → ZMod 2, (⨅ (_ : H *ᵥ x = 0) (_ : x ≠ 0),
      (classicalVecEnergyBarrier H x : ℕ∞)) = ⊤) ↔
      ¬ ∃ x : ι → ZMod 2, H *ᵥ x = 0 ∧ x ≠ 0 := by
    simp [iInf_eq_top]
  rw [h, exists_nonzero_codeword_iff]
  omega

/-- Every nonzero codeword upper-bounds `classicalEnergyBarrier H`. -/
theorem classicalEnergyBarrier_le (H : Matrix ρ ι (ZMod 2)) {x : ι → ZMod 2}
    (hx : H *ᵥ x = 0) (hx0 : x ≠ 0) :
    classicalEnergyBarrier H ≤ classicalVecEnergyBarrier H x :=
  Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- When `0 < finrank (ZMod 2) H.checkedBy`, a nonzero codeword attains
`classicalEnergyBarrier H`. -/
theorem exists_codeword_barrier_eq (H : Matrix ρ ι (ZMod 2))
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    ∃ x : ι → ZMod 2, H *ᵥ x = 0 ∧ x ≠ 0 ∧
      classicalVecEnergyBarrier H x = classicalEnergyBarrier H := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := (exists_nonzero_codeword_iff H).mpr hk
  exact Nat.sInf_mem
    (s := {e : ℕ | ∃ x, H *ᵥ x = 0 ∧ x ≠ 0 ∧ classicalVecEnergyBarrier H x = e})
    ⟨classicalVecEnergyBarrier H x₀, x₀, hx₀, hx₀0, rfl⟩

/-- When `0 < finrank (ZMod 2) H.checkedBy`, `classicalEnergyBarrierENat H` equals
`(classicalEnergyBarrier H : ℕ∞)`. -/
theorem classicalEnergyBarrierENat_eq_coe (H : Matrix ρ ι (ZMod 2))
    (hk : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    classicalEnergyBarrierENat H = (classicalEnergyBarrier H : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hx0, hbar⟩ := exists_codeword_barrier_eq H hk
    exact (classicalEnergyBarrierENat_le H hx hx0).trans (by rw [hbar])
  · rw [le_classicalEnergyBarrierENat_iff]
    intro x hx hx0
    exact Nat.cast_le.mpr (classicalEnergyBarrier_le H hx hx0)

/-- Reindexing rows and columns of a parity-check matrix preserves `classicalVecEnergyBarrier`. -/
theorem classicalVecEnergyBarrier_submatrix {ρ' ι' : Type*} [Fintype ρ'] [Fintype ι']
    (H : Matrix ρ ι (ZMod 2)) (eρ : ρ' ≃ ρ) (eι : ι' ≃ ι) (x : ι' → ZMod 2) :
    classicalVecEnergyBarrier (H.submatrix eρ eι) x =
      classicalVecEnergyBarrier H (x ∘ eι.symm) := by
  have henergy : ∀ y : ι' → ZMod 2,
      classicalEnergy (H.submatrix eρ eι) y = classicalEnergy H (y ∘ eι.symm) := by
    intro y
    have hmv : (H.submatrix eρ eι) *ᵥ y = (H *ᵥ (y ∘ eι.symm)) ∘ eρ := by
      ext r'
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_equiv eι _ _ fun i' ↦ by simp
    rw [classicalEnergy, classicalEnergy, hmv, Equiv.hammingNorm_comp]
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq H (x ∘ eι.symm)
    let r' : ClassicalPath 0 x :=
      { length := r.length
        step := fun i ↦ r.step i ∘ eι
        start_eq := by rw [r.start_eq]; rfl
        finish_eq := by rw [r.finish_eq]; ext i'; simp
        step_dist := fun i ↦ by
          simpa [Equiv.hammingDist_comp] using r.step_dist i }
    have hmax : r'.maxEnergy (H.submatrix eρ eι) = r.maxEnergy H := by
      simp only [ClassicalPath.maxEnergy, r', henergy]
      congr 1; ext i; congr 2; ext j; simp
    exact (classicalVecEnergyBarrier_le_maxEnergy _ r').trans_eq (hmax.trans hr)
  · obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq (H.submatrix eρ eι) x
    let r' : ClassicalPath 0 (x ∘ eι.symm) :=
      { length := r.length
        step := fun i ↦ r.step i ∘ eι.symm
        start_eq := by rw [r.start_eq]; rfl
        finish_eq := by rw [r.finish_eq]
        step_dist := fun i ↦ by
          simpa [Equiv.hammingDist_comp] using r.step_dist i }
    have hmax : r'.maxEnergy H = r.maxEnergy (H.submatrix eρ eι) := by
      simp only [ClassicalPath.maxEnergy, r', henergy]
    exact (classicalVecEnergyBarrier_le_maxEnergy _ r').trans_eq (hmax.trans hr)

end ClassicalEnergyBarrier

/-! ### 5. CSS code generator presentations and pure-`Z` / pure-`X` energy splitting -/

section CSSGenerators

variable {rowX rowZ ι : Type*} [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]

/-- Canonical stabilizer generator presentation of a binary CSS code `C`: the `X`-check rows
followed by the `Z`-check rows. -/
noncomputable def cssStabilizerGenerators (C : CSSCode rowX rowZ ι) :
    StabilizerGenerators (rowX ⊕ rowZ) ι where
  code := C.toStabilizerCode
  gen := Sum.elim (fun i ↦ PauliOp.pauliX (C.hX i)) (fun j ↦ PauliOp.pauliZ (C.hZ j))
  closure_eq := by
    rw [C.stabilizer_toStabilizerCode_eq_closure]
    congr 1
    ext P
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_union,
      Set.mem_ofPred_eq]

/-- The underlying stabilizer code of `cssStabilizerGenerators C` is `C.toStabilizerCode`. -/
@[simp]
theorem cssStabilizerGenerators_code (C : CSSCode rowX rowZ ι) :
    (cssStabilizerGenerators C).code = C.toStabilizerCode := by
  rfl

/-- Evaluation of `(cssStabilizerGenerators C).gen` on `Sum.inl i`. -/
@[simp]
theorem cssStabilizerGenerators_gen_inl (C : CSSCode rowX rowZ ι) (i : rowX) :
    (cssStabilizerGenerators C).gen (.inl i) = PauliOp.pauliX (C.hX i) := by
  rfl

/-- Evaluation of `(cssStabilizerGenerators C).gen` on `Sum.inr j`. -/
@[simp]
theorem cssStabilizerGenerators_gen_inr (C : CSSCode rowX rowZ ι) (j : rowZ) :
    (cssStabilizerGenerators C).gen (.inr j) = PauliOp.pauliZ (C.hZ j) := by
  rfl

/-- For a CSS code, `pauliEnergy (cssStabilizerGenerators C) P` equals
`wt(hX *ᵥ P.zVec) + wt(hZ *ᵥ P.xVec)`. -/
theorem pauliEnergy_cssStabilizerGenerators (C : CSSCode rowX rowZ ι) (P : PauliOp ι) :
    pauliEnergy (cssStabilizerGenerators C) P =
      hammingNorm (C.hX *ᵥ P.zVec) + hammingNorm (C.hZ *ᵥ P.xVec) := by
  classical
  rw [pauliEnergy_eq_card_symplecticInner]
  have hcard :
      #(Finset.univ.filter fun r : rowX ⊕ rowZ ↦
        PauliOp.symplecticInner ((cssStabilizerGenerators C).gen r).symplecticVec
          P.symplecticVec ≠ 0) =
      #(Finset.univ.filter fun i : rowX ↦ (C.hX *ᵥ P.zVec) i ≠ 0) +
        #(Finset.univ.filter fun j : rowZ ↦ (C.hZ *ᵥ P.xVec) j ≠ 0) := by
    have hsplit :
        (Finset.univ.filter fun r : rowX ⊕ rowZ ↦
          PauliOp.symplecticInner ((cssStabilizerGenerators C).gen r).symplecticVec
            P.symplecticVec ≠ 0) =
        (Finset.univ.filter fun i : rowX ↦ (C.hX *ᵥ P.zVec) i ≠ 0).disjSum
          (Finset.univ.filter fun j : rowZ ↦ (C.hZ *ᵥ P.xVec) j ≠ 0) := by
      ext (i | j)
      · simp [cssStabilizerGenerators, PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct]
      · simp [cssStabilizerGenerators, PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct,
          mul_comm]
    rw [hsplit, Finset.card_disjSum]
  simpa [hammingNorm] using hcard

/-- Energy of a pure `Z`-type Pauli operator in a CSS code is `wt(hX *ᵥ z)`. -/
@[simp]
theorem pauliEnergy_css_pauliZ (C : CSSCode rowX rowZ ι) (z : ι → ZMod 2) :
    pauliEnergy (cssStabilizerGenerators C) (PauliOp.pauliZ z) = hammingNorm (C.hX *ᵥ z) := by
  simp [pauliEnergy_cssStabilizerGenerators]

/-- Energy of a pure `X`-type Pauli operator in a CSS code is `wt(hZ *ᵥ x)`. -/
@[simp]
theorem pauliEnergy_css_pauliX (C : CSSCode rowX rowZ ι) (x : ι → ZMod 2) :
    pauliEnergy (cssStabilizerGenerators C) (PauliOp.pauliX x) = hammingNorm (C.hZ *ᵥ x) := by
  simp [pauliEnergy_cssStabilizerGenerators]

/-- Projecting a Pauli path onto its `Z`-components produces a pure-`Z` path of no greater
maximum energy in any CSS code. -/
theorem pauliEnergyBarrier_pauliZ_le_of_pauli (C : CSSCode rowX rowZ ι) (P : PauliOp ι) :
    pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliZ P.zVec) ≤
      pauliEnergyBarrier (cssStabilizerGenerators C) P := by
  obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (cssStabilizerGenerators C) P
  let rZ : PauliPath 1 (PauliOp.pauliZ P.zVec) :=
    { length := r.length
      step := fun i ↦ PauliOp.pauliZ (r.step i).zVec
      start_eq := by rw [r.start_eq, PauliOp.zVec_one, PauliOp.pauliZ_zero]
      finish_eq := by rw [r.finish_eq]
      step_weight := fun i ↦ by
        rw [pauliOp_weight_inv_mul_pauliZ]
        exact (hammingDist_zVec_le_weight_inv_mul _ _).trans (r.step_weight i) }
  have hle :
      rZ.maxEnergy (cssStabilizerGenerators C) ≤ r.maxEnergy (cssStabilizerGenerators C) := by
    rw [PauliPath.maxEnergy_le_iff]
    intro i
    calc pauliEnergy (cssStabilizerGenerators C) (rZ.step i)
        = hammingNorm (C.hX *ᵥ (r.step i).zVec) := pauliEnergy_css_pauliZ C _
      _ ≤ hammingNorm (C.hX *ᵥ (r.step i).zVec) + hammingNorm (C.hZ *ᵥ (r.step i).xVec) :=
          Nat.le_add_right _ _
      _ = pauliEnergy (cssStabilizerGenerators C) (r.step i) :=
          (pauliEnergy_cssStabilizerGenerators C _).symm
      _ ≤ r.maxEnergy (cssStabilizerGenerators C) := r.pauliEnergy_le_maxEnergy _ i
  exact (pauliEnergyBarrier_le_maxEnergy _ rZ).trans (hle.trans_eq hr)

/-- Projecting a Pauli path onto its `X`-components produces a pure-`X` path of no greater
maximum energy in any CSS code. -/
theorem pauliEnergyBarrier_pauliX_le_of_pauli (C : CSSCode rowX rowZ ι) (P : PauliOp ι) :
    pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliX P.xVec) ≤
      pauliEnergyBarrier (cssStabilizerGenerators C) P := by
  obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (cssStabilizerGenerators C) P
  let rX : PauliPath 1 (PauliOp.pauliX P.xVec) :=
    { length := r.length
      step := fun i ↦ PauliOp.pauliX (r.step i).xVec
      start_eq := by rw [r.start_eq, PauliOp.xVec_one, PauliOp.pauliX_zero]
      finish_eq := by rw [r.finish_eq]
      step_weight := fun i ↦ by
        rw [pauliOp_weight_inv_mul_pauliX]
        exact (hammingDist_xVec_le_weight_inv_mul _ _).trans (r.step_weight i) }
  have hle :
      rX.maxEnergy (cssStabilizerGenerators C) ≤ r.maxEnergy (cssStabilizerGenerators C) := by
    rw [PauliPath.maxEnergy_le_iff]
    intro i
    calc pauliEnergy (cssStabilizerGenerators C) (rX.step i)
        = hammingNorm (C.hZ *ᵥ (r.step i).xVec) := pauliEnergy_css_pauliX C _
      _ ≤ hammingNorm (C.hX *ᵥ (r.step i).zVec) + hammingNorm (C.hZ *ᵥ (r.step i).xVec) :=
          Nat.le_add_left _ _
      _ = pauliEnergy (cssStabilizerGenerators C) (r.step i) :=
          (pauliEnergy_cssStabilizerGenerators C _).symm
      _ ≤ r.maxEnergy (cssStabilizerGenerators C) := r.pauliEnergy_le_maxEnergy _ i
  exact (pauliEnergyBarrier_le_maxEnergy _ rX).trans (hle.trans_eq hr)

/-- For a pure `Z`-operator in a CSS code, the quantum energy barrier equals the classical
energy barrier with respect to `C.hX`. -/
theorem pauliEnergyBarrier_css_pauliZ_eq_classical (C : CSSCode rowX rowZ ι) (z : ι → ZMod 2) :
    pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliZ z) =
      classicalVecEnergyBarrier C.hX z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq C.hX z
    let rP : PauliPath 1 (PauliOp.pauliZ z) :=
      { length := r.length
        step := fun i ↦ PauliOp.pauliZ (r.step i)
        start_eq := by rw [r.start_eq, PauliOp.pauliZ_zero]
        finish_eq := by rw [r.finish_eq]
        step_weight := fun i ↦ by rw [pauliOp_weight_inv_mul_pauliZ]; exact r.step_dist i }
    have hmax : rP.maxEnergy (cssStabilizerGenerators C) = r.maxEnergy C.hX := by
      simp [PauliPath.maxEnergy, ClassicalPath.maxEnergy, rP, classicalEnergy]
    exact (pauliEnergyBarrier_le_maxEnergy _ rP).trans_eq (hmax.trans hr)
  · obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (cssStabilizerGenerators C) (PauliOp.pauliZ z)
    let rC : ClassicalPath 0 z :=
      { length := r.length
        step := fun i ↦ (r.step i).zVec
        start_eq := by rw [r.start_eq, PauliOp.zVec_one]
        finish_eq := by rw [r.finish_eq, PauliOp.zVec_pauliZ]
        step_dist := fun i ↦ (hammingDist_zVec_le_weight_inv_mul _ _).trans (r.step_weight i) }
    have hle : rC.maxEnergy C.hX ≤ r.maxEnergy (cssStabilizerGenerators C) := by
      rw [ClassicalPath.maxEnergy_le_iff]
      intro i
      calc classicalEnergy C.hX (rC.step i)
          = hammingNorm (C.hX *ᵥ (r.step i).zVec) := rfl
        _ ≤ hammingNorm (C.hX *ᵥ (r.step i).zVec) + hammingNorm (C.hZ *ᵥ (r.step i).xVec) :=
            Nat.le_add_right _ _
        _ = pauliEnergy (cssStabilizerGenerators C) (r.step i) :=
            (pauliEnergy_cssStabilizerGenerators C _).symm
        _ ≤ r.maxEnergy (cssStabilizerGenerators C) := r.pauliEnergy_le_maxEnergy _ i
    exact (classicalVecEnergyBarrier_le_maxEnergy C.hX rC).trans (hle.trans_eq hr)

/-- For a pure `X`-operator in a CSS code, the quantum energy barrier equals the classical
energy barrier with respect to `C.hZ`. -/
theorem pauliEnergyBarrier_css_pauliX_eq_classical (C : CSSCode rowX rowZ ι) (x : ι → ZMod 2) :
    pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliX x) =
      classicalVecEnergyBarrier C.hZ x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq C.hZ x
    let rP : PauliPath 1 (PauliOp.pauliX x) :=
      { length := r.length
        step := fun i ↦ PauliOp.pauliX (r.step i)
        start_eq := by rw [r.start_eq, PauliOp.pauliX_zero]
        finish_eq := by rw [r.finish_eq]
        step_weight := fun i ↦ by rw [pauliOp_weight_inv_mul_pauliX]; exact r.step_dist i }
    have hmax : rP.maxEnergy (cssStabilizerGenerators C) = r.maxEnergy C.hZ := by
      simp [PauliPath.maxEnergy, ClassicalPath.maxEnergy, rP, classicalEnergy]
    exact (pauliEnergyBarrier_le_maxEnergy _ rP).trans_eq (hmax.trans hr)
  · obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (cssStabilizerGenerators C) (PauliOp.pauliX x)
    let rC : ClassicalPath 0 x :=
      { length := r.length
        step := fun i ↦ (r.step i).xVec
        start_eq := by rw [r.start_eq, PauliOp.xVec_one]
        finish_eq := by rw [r.finish_eq, PauliOp.xVec_pauliX]
        step_dist := fun i ↦ (hammingDist_xVec_le_weight_inv_mul _ _).trans (r.step_weight i) }
    have hle : rC.maxEnergy C.hZ ≤ r.maxEnergy (cssStabilizerGenerators C) := by
      rw [ClassicalPath.maxEnergy_le_iff]
      intro i
      calc classicalEnergy C.hZ (rC.step i)
          = hammingNorm (C.hZ *ᵥ (r.step i).xVec) := rfl
        _ ≤ hammingNorm (C.hX *ᵥ (r.step i).zVec) + hammingNorm (C.hZ *ᵥ (r.step i).xVec) :=
            Nat.le_add_left _ _
        _ = pauliEnergy (cssStabilizerGenerators C) (r.step i) :=
            (pauliEnergy_cssStabilizerGenerators C _).symm
        _ ≤ r.maxEnergy (cssStabilizerGenerators C) := r.pauliEnergy_le_maxEnergy _ i
    exact (classicalVecEnergyBarrier_le_maxEnergy C.hZ rC).trans (hle.trans_eq hr)

/-- Characterization of `C.toStabilizerCode.centralizer` in terms of `hX *ᵥ L.zVec = 0` and
`hZ *ᵥ L.xVec = 0`. -/
theorem mem_centralizer_css_iff (C : CSSCode rowX rowZ ι) (L : PauliOp ι) :
    L ∈ C.toStabilizerCode.centralizer ↔ C.hX *ᵥ L.zVec = 0 ∧ C.hZ *ᵥ L.xVec = 0 := by
  have hzero : pauliEnergy (cssStabilizerGenerators C) L = 0 ↔
      L ∈ C.toStabilizerCode.centralizer := by
    classical
    rw [pauliEnergy_eq_card_not_commute, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      have hcl : Subgroup.closure (Set.range (cssStabilizerGenerators C).gen) =
          C.toStabilizerCode.stabilizer := (cssStabilizerGenerators C).closure_eq
      rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff, ← hcl]
      have hsub : Set.range (cssStabilizerGenerators C).gen ⊆
          (Subgroup.centralizer ({L} : Set (PauliOp ι)) : Set (PauliOp ι)) := by
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        have hc : Commute ((cssStabilizerGenerators C).gen i) L :=
          not_not.mp (h (Finset.mem_univ i))
        exact hc.symm.eq
      intro P hP
      exact (Subgroup.mem_centralizer_iff.mp ((Subgroup.closure_le _).mpr hsub hP) L rfl).symm
    · intro hL i _
      rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff] at hL
      exact not_not.mpr (hL _ ((cssStabilizerGenerators C).gen_mem i))
  rw [← hzero, pauliEnergy_cssStabilizerGenerators, Nat.add_eq_zero_iff, hammingNorm_eq_zero,
    hammingNorm_eq_zero]

/-- A pure `Z`-operator `pauliZ z` is a nontrivial logical operator of `C` iff
`C.hX *ᵥ z = 0` and `z ∉ C.hZ.generatedBy`. -/
theorem isNontrivialLogical_css_pauliZ_iff (C : CSSCode rowX rowZ ι) (z : ι → ZMod 2) :
    C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliZ z) ↔
      C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy := by
  rw [StabilizerCode.isNontrivialLogical_def, mem_centralizer_css_iff,
    CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
  simp only [PauliOp.zVec_pauliZ, PauliOp.xVec_pauliZ, Matrix.mulVec_zero, and_true,
    PauliOp.symplecticVec_apply, C.hX.generatedBy.zero_mem, true_and]

/-- A pure `X`-operator `pauliX x` is a nontrivial logical operator of `C` iff
`C.hZ *ᵥ x = 0` and `x ∉ C.hX.generatedBy`. -/
theorem isNontrivialLogical_css_pauliX_iff (C : CSSCode rowX rowZ ι) (x : ι → ZMod 2) :
    C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) ↔
      C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy := by
  rw [StabilizerCode.isNontrivialLogical_def, mem_centralizer_css_iff,
    CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
  simp only [PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, Matrix.mulVec_zero, true_and,
    PauliOp.symplecticVec_apply, C.hZ.generatedBy.zero_mem, and_true]

/-- The quantum energy barrier of a CSS code splits as the minimum of its pure-`Z` and
pure-`X` nontrivial logical energy barriers. -/
theorem quantumEnergyBarrierENat_css_eq_min (C : CSSCode rowX rowZ ι) :
    quantumEnergyBarrierENat (cssStabilizerGenerators C) =
      min
        (⨅ (z : ι → ZMod 2) (_ : C.hX *ᵥ z = 0) (_ : z ∉ C.hZ.generatedBy),
          (pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliZ z) : ℕ∞))
        (⨅ (x : ι → ZMod 2) (_ : C.hZ *ᵥ x = 0) (_ : x ∉ C.hX.generatedBy),
          (pauliEnergyBarrier (cssStabilizerGenerators C) (PauliOp.pauliX x) : ℕ∞)) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hz_not ↦ ?_
    exact quantumEnergyBarrierENat_le _ ((isNontrivialLogical_css_pauliZ_iff C z).mpr ⟨hz, hz_not⟩)
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun hx_not ↦ ?_
    exact quantumEnergyBarrierENat_le _ ((isNontrivialLogical_css_pauliX_iff C x).mpr ⟨hx, hx_not⟩)
  · rw [le_quantumEnergyBarrierENat_iff]
    intro L hL
    rw [cssStabilizerGenerators_code, StabilizerCode.isNontrivialLogical_def,
      mem_centralizer_css_iff, CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hL
    obtain ⟨⟨hz, hx⟩, hnot⟩ := hL
    simp only [PauliOp.symplecticVec_apply, not_and_or] at hnot
    rcases hnot with hx_not | hz_not
    · refine (min_le_right _ _).trans ?_
      refine iInf_le_of_le L.xVec (iInf_le_of_le hx (iInf_le_of_le hx_not ?_))
      exact Nat.cast_le.mpr (pauliEnergyBarrier_pauliX_le_of_pauli C L)
    · refine (min_le_left _ _).trans ?_
      refine iInf_le_of_le L.zVec (iInf_le_of_le hz (iInf_le_of_le hz_not ?_))
      exact Nat.cast_le.mpr (pauliEnergyBarrier_pauliZ_le_of_pauli C L)

end CSSGenerators

end Papers.arxiv_2407_20526
