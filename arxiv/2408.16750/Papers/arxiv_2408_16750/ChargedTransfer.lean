module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.UnitaryGeneric
public import PaperLib.GroupTheory.FreeGroup.UnitaryWitness
public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import PaperLib.LinearAlgebra.Matrix.PositiveStochastic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.QubitTransferGap
public import Papers.arxiv_2408_16750.TransferSpectrum

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Charged Block Transfer Matrices and Asymptotic Soliton Dephasing Convergence

This module formalizes the general rank-2 soliton basis and blocked charged dual-unitary ensemble
on local dimension $d = 2m$, the counterexample to Eq. (52b) of `arXiv:2408.16750v3`, the
projected sector transfer matrices and left-moving charge-string commutation, the folded soliton
dephasing projector, and the almost-sure exponential convergence of charged left and right transfer
matrix powers to tensor powers of soliton-block dephasing channels under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.chargeBasisEquiv`, `Papers.arxiv_2408_16750.rankTwoProj`,
  `Papers.arxiv_2408_16750.exists_unitaryGroup_rankTwoProj_eq`,
  `Papers.arxiv_2408_16750.blockedGate`, `Papers.arxiv_2408_16750.ChargedBlockParams`,
  `Papers.arxiv_2408_16750.genericChargedBlockMeasure`,
  `Papers.arxiv_2408_16750.genericBlockedGate`:
  general rank-2 left/right soliton basis parameterization and blocked charged dual-unitary gate
  ensemble.
* `Papers.arxiv_2408_16750.swappedLeftQubitGate`,
  `Papers.arxiv_2408_16750.swappedLeftQubitGate_two_eigenvectors`:
  counterexample to the swapped-leg ansatz $v^{\alpha,\beta} \otimes \mathbf{1}_2$ in Eq. (52b).
* `Papers.arxiv_2408_16750.leftSectorTransferMatrix`,
  `Papers.arxiv_2408_16750.leftSectorStringProj`,
  `Papers.arxiv_2408_16750.foldedDephase`,
  `Papers.arxiv_2408_16750.ae_spectralGap_leftTransferMatrix_genericBlockedGate`,
  `Papers.arxiv_2408_16750.ae_spectralGap_rightTransferMatrix_genericBlockedGate`,
  `Papers.arxiv_2408_16750.ae_asymptotic_chargedBlockedTransferMatrix`:
  projected sector transfer matrices, commutation with left-moving charge strings, folded
  dephasing channels, and almost-sure exponential convergence of charged transfer matrix powers.

## Source correspondence

* Appendix C, Eqs. (51)–(64) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open Filter
open scoped ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Rank-2 Soliton Basis, Blocked Dual-Unitary Ensemble, and Eq. (52b) Counterexample -/

/-- Canonical index equivalence pairing soliton charge sector `α : Fin m` and internal qubit
index `j : Fin 2` with `Fin (2 * m)`. -/
def chargeBasisEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

theorem chargeBasisEquiv_def (m : ℕ) :
    chargeBasisEquiv m = finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)) := by rfl

private noncomputable def sectorDiag (m : ℕ) (α : Fin m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.diagonal fun p ↦ if ((chargeBasisEquiv m).symm p).1 = α then 1 else 0

/-- Rank-2 orthogonal projector `Π_α` onto the `α`-th charge sector spanned by the columns
`chargeBasisEquiv m (α, 0)` and `chargeBasisEquiv m (α, 1)` of a unitary basis `U`. -/
noncomputable def rankTwoProj {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (α : Fin m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) * sectorDiag m α *
    (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ

theorem rankTwoProj_def {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (α : Fin m) :
    rankTwoProj U α =
      (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
        Matrix.diagonal (fun p : Fin (2 * m) ↦
          if ((chargeBasisEquiv m).symm p).1 = α then (1 : ℂ) else 0) *
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ := by rfl

theorem rankTwoProj_apply {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (α : Fin m)
    (i k : Fin (2 * m)) :
    rankTwoProj U α i k = ∑ j : Fin 2,
      (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) i (chargeBasisEquiv m (α, j)) *
        star ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) k (chargeBasisEquiv m (α, j))) := by
  rw [rankTwoProj_def, Matrix.mul_assoc, Matrix.mul_apply,
    ← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hβ]) (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.conjTranspose_apply]

private lemma unitary_coe_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_coe_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma sectorDiag_conjTranspose (m : ℕ) (α : Fin m) :
    (sectorDiag m α)ᴴ = sectorDiag m α := by
  rw [sectorDiag, Matrix.diagonal_conjTranspose]; ext p q; by_cases hp : p = q
  · subst hp; by_cases h : ((chargeBasisEquiv m).symm p).1 = α <;> simp [h]
  · simp [hp]

private lemma sectorDiag_mul_sectorDiag (m : ℕ) (α β : Fin m) :
    sectorDiag m α * sectorDiag m β = if α = β then sectorDiag m α else 0 := by
  rw [sectorDiag, sectorDiag, Matrix.diagonal_mul_diagonal]
  split_ifs with hab
  · subst hab; congr 1; ext p; by_cases h : ((chargeBasisEquiv m).symm p).1 = α <;> simp [h]
  · rw [← Matrix.diagonal_zero]; congr 1; ext p
    by_cases h : ((chargeBasisEquiv m).symm p).1 = α <;> simp [h, hab]

private lemma sum_sectorDiag (m : ℕ) : (∑ α : Fin m, sectorDiag m α) = 1 := by
  ext p q; simp only [sectorDiag, Matrix.diagonal_apply, Matrix.one_apply, Matrix.sum_apply]
  split_ifs with hpq <;> simp [hpq]

/-- For every unitary basis `U`, `rankTwoProj U` is a complete orthogonal projector set. -/
theorem isCompleteProjSet_rankTwoProj {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    IsCompleteProjSet (rankTwoProj U) := by
  set Um : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  have h1U : Umᴴ * Um = 1 := unitary_coe_conjTranspose_mul U
  refine ⟨fun α ↦ ?_, fun α ↦ ?_, fun {α β} hab ↦ ?_, ?_⟩
  · change (rankTwoProj U α)ᴴ = rankTwoProj U α
    rw [rankTwoProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, sectorDiag_conjTranspose, Matrix.mul_assoc]
  · change (Um * sectorDiag m α * Umᴴ) * (Um * sectorDiag m α * Umᴴ) = Um * sectorDiag m α * Umᴴ
    calc Um * sectorDiag m α * Umᴴ * (Um * sectorDiag m α * Umᴴ)
        = Um * (sectorDiag m α * ((Umᴴ * Um) * sectorDiag m α)) * Umᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Um * sectorDiag m α * Umᴴ := by
            rw [h1U, Matrix.one_mul, sectorDiag_mul_sectorDiag,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · change (Um * sectorDiag m α * Umᴴ) * (Um * sectorDiag m β * Umᴴ) = 0
    calc Um * sectorDiag m α * Umᴴ * (Um * sectorDiag m β * Umᴴ)
        = Um * (sectorDiag m α * ((Umᴴ * Um) * sectorDiag m β)) * Umᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [h1U, Matrix.one_mul, sectorDiag_mul_sectorDiag,
              ite_eq_right_iff.mpr fun h ↦ absurd h hab, Matrix.mul_zero, Matrix.zero_mul]
  · simp only [rankTwoProj, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_sectorDiag, Matrix.mul_one,
      unitary_coe_mul_conjTranspose]

/-- Every sector projector `rankTwoProj U α` has effective Hilbert-space dimension `2`
(Eq. (52a)). -/
theorem chargeDim_rankTwoProj {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (α : Fin m) :
    chargeDim (rankTwoProj U) α = 2 := by
  rw [chargeDim_def, rankTwoProj_def, Matrix.trace_mul_cycle, unitary_coe_conjTranspose_mul U,
    Matrix.one_mul, Matrix.trace_diagonal, ← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp

/-- Completeness of the unitary rank-2 parameterization: any complete orthogonal projector set
`PL : Fin m → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ` with `∀ α, chargeDim PL α = 2` arises as
`rankTwoProj UL` for some `UL ∈ U(2 * m)`. -/
theorem exists_unitaryGroup_rankTwoProj_eq {m : ℕ}
    {PL : Fin m → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hPL : IsCompleteProjSet PL) (hdim : ∀ α : Fin m, chargeDim PL α = 2) :
    ∃ UL : Matrix.unitaryGroup (Fin (2 * m)) ℂ, PL = rankTwoProj UL := by
  have heig01 : ∀ (α : Fin m) (i : Fin (2 * m)),
      (hPL.isHermitian α).eigenvalues i = 0 ∨
        (hPL.isHermitian α).eigenvalues i = 1 := fun α i ↦ by
    let hA := hPL.isHermitian α; let v := (hA.eigenvectorBasis i).ofLp
    have hv : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℂ)]
      exact (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i).trans (by simp)
    have hmul : PL α *ᵥ v = (hA.eigenvalues i : ℂ) • v := hA.mulVec_eigenvectorBasis i
    have hmul2 : PL α *ᵥ v = ((hA.eigenvalues i : ℂ) ^ 2) • v := by
      calc PL α *ᵥ v = (PL α * PL α) *ᵥ v := by rw [hPL.mul_self α]
        _ = PL α *ᵥ (PL α *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((hA.eigenvalues i : ℂ) ^ 2) • v := by
          rw [hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
    have h1 := congr_arg (star v ⬝ᵥ ·) hmul
    have h2 := congr_arg (star v ⬝ᵥ ·) hmul2
    rw [dotProduct_smul, hv, smul_eq_mul, mul_one] at h1 h2
    have hsqR : hA.eigenvalues i ^ 2 = hA.eigenvalues i := by exact_mod_cast h2.symm.trans h1
    rcases mul_eq_zero.mp (by nlinarith : hA.eigenvalues i * (hA.eigenvalues i - 1) = 0) with
      h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have hcard : ∀ α : Fin m,
      (Finset.univ.filter fun i : Fin (2 * m) ↦ (hPL.isHermitian α).eigenvalues i = 1).card =
        2 := fun α ↦ by
    let hA := hPL.isHermitian α
    let s := Finset.univ.filter fun i : Fin (2 * m) ↦ hA.eigenvalues i = 1
    have hsum : (∑ i : Fin (2 * m), hA.eigenvalues i) = (s.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hA.eigenvalues i = 1)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬hA.eigenvalues i = 1),
          hA.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (heig01 α i).resolve_right (Finset.mem_filter.mp hi).2
      have h1 : ∑ i ∈ s, hA.eigenvalues i = (s.card : ℝ) := by
        calc ∑ i ∈ s, hA.eigenvalues i = ∑ _i ∈ s, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ = (s.card : ℝ) := by simp
      rw [show Finset.univ.filter (fun i : Fin (2 * m) ↦ hA.eigenvalues i = 1) = s from rfl,
        h1, h0, add_zero]
    have hdim_eq : (chargeDim PL α : ℝ) = ∑ i : Fin (2 * m), hA.eigenvalues i := by
      rw [chargeDim_def, hA.trace_eq_sum_eigenvalues]; simp
    exact_mod_cast (by rw [← hsum, ← hdim_eq, hdim α] : ((s.card : ℕ) : ℝ) = 2)
  let idxEquiv : ∀ α : Fin m, Fin 2 ≃
      ↥(Finset.univ.filter fun i : Fin (2 * m) ↦ (hPL.isHermitian α).eigenvalues i = 1) :=
    fun α ↦ (Finset.equivFinOfCardEq (hcard α)).symm
  let vec : (Fin m × Fin 2) → EuclideanSpace ℂ (Fin (2 * m)) := fun ⟨α, j⟩ ↦
    (hPL.isHermitian α).eigenvectorBasis (idxEquiv α j).1
  have hvec_mem : ∀ α j, PL α *ᵥ (vec (α, j)).ofLp = (vec (α, j)).ofLp := fun α j ↦ by
    have heig1 : (hPL.isHermitian α).eigenvalues (idxEquiv α j).1 = 1 :=
      (Finset.mem_filter.mp (idxEquiv α j).2).2
    simpa [vec, heig1] using (hPL.isHermitian α).mulVec_eigenvectorBasis (idxEquiv α j).1
  have hvec_orth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]; rintro ⟨α₁, j₁⟩ ⟨α₂, j₂⟩
    by_cases hα : α₁ = α₂
    · subst hα
      have hinj : (idxEquiv α₁ j₁).1 = (idxEquiv α₁ j₂).1 ↔ (α₁, j₁) = (α₁, j₂) := by
        simp [(idxEquiv α₁).injective.eq_iff]
      simpa [vec, hinj] using (orthonormal_iff_ite.mp
        (hPL.isHermitian α₁).eigenvectorBasis.orthonormal) (idxEquiv α₁ j₁).1 (idxEquiv α₁ j₂).1
    · have hne : (α₁, j₁) ≠ (α₂, j₂) := fun h ↦ hα (congr_arg Prod.fst h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), EuclideanSpace.inner_eq_star_dotProduct]
      calc (vec (α₂, j₂)).ofLp ⬝ᵥ star (vec (α₁, j₁)).ofLp
          = (PL α₂ *ᵥ (vec (α₂, j₂)).ofLp) ⬝ᵥ star (PL α₁ *ᵥ (vec (α₁, j₁)).ofLp) := by
              rw [hvec_mem, hvec_mem]
        _ = (vec (α₂, j₂)).ofLp ⬝ᵥ star ((PL α₂ * PL α₁) *ᵥ (vec (α₁, j₁)).ofLp) := by
              have hT : ∀ x y : Fin (2 * m) → ℂ,
                  (PL α₂ *ᵥ x) ⬝ᵥ star y = x ⬝ᵥ star (PL α₂ *ᵥ y) := fun x y ↦ by
                have hc : ∀ r s, PL α₂ s r = star (PL α₂ r s) := fun r s ↦ by
                  simpa [Matrix.conjTranspose_apply] using
                    (congr_fun (congr_fun (hPL.isHermitian α₂).eq s) r).symm
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                  Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
                  rw [hc r s]; simp only [RCLike.star_def]; ring
              rw [hT, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hPL.mul_eq_zero_of_ne (Ne.symm hα), Matrix.zero_mulVec, star_zero,
            dotProduct_zero]
  let cols : Fin (2 * m) → EuclideanSpace ℂ (Fin (2 * m)) := fun q ↦
    vec ((chargeBasisEquiv m).symm q)
  let UL_mat : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i q ↦ (cols q).ofLp i
  have hUL_unit : UL_mat ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; ext p q
    simpa [UL_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      (orthonormal_iff_ite.mp (hvec_orth.comp _ (chargeBasisEquiv m).symm.injective)) p q
  have hUL_UUH : UL_mat * UL_matᴴ = 1 := unitary_coe_mul_conjTranspose ⟨UL_mat, hUL_unit⟩
  have hcols_span : ∀ x : Fin (2 * m) → ℂ,
      x = ∑ q : Fin (2 * m), (star (cols q).ofLp ⬝ᵥ x) • (cols q).ofLp := fun x ↦ by
    calc x = (UL_mat * UL_matᴴ) *ᵥ x := by rw [hUL_UUH, Matrix.one_mulVec]
      _ = UL_mat *ᵥ (UL_matᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = ∑ q : Fin (2 * m), ((UL_matᴴ *ᵥ x) q) • (cols q).ofLp := by
          ext i; simp [UL_mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      _ = ∑ q : Fin (2 * m), (star (cols q).ofLp ⬝ᵥ x) • (cols q).ofLp :=
          Finset.sum_congr rfl fun q _ ↦ by
            simp [UL_mat, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine ⟨⟨UL_mat, hUL_unit⟩, ?_⟩; ext α i k
  have hPL_basis : ∀ x : Fin (2 * m) → ℂ,
      (PL α *ᵥ x) i = (rankTwoProj ⟨UL_mat, hUL_unit⟩ α *ᵥ x) i := fun x ↦ by
    have hlin : ∀ (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        M *ᵥ x = ∑ q : Fin (2 * m), (star (cols q).ofLp ⬝ᵥ x) • (M *ᵥ (cols q).ofLp) := fun M ↦ by
      conv_lhs => rw [hcols_span x]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun q _ ↦ Matrix.mulVec_smul M _ _
    have hact_PL : ∀ q : Fin (2 * m), PL α *ᵥ (cols q).ofLp =
        if ((chargeBasisEquiv m).symm q).1 = α then (cols q).ofLp else 0 := fun q ↦ by
      dsimp only [cols]; rcases hq : (chargeBasisEquiv m).symm q with ⟨β, j⟩
      by_cases hβα : β = α
      · subst hβα; simp [hvec_mem]
      · simp only [hβα, ↓reduceIte]
        calc PL α *ᵥ (vec (β, j)).ofLp = PL α *ᵥ (PL β *ᵥ (vec (β, j)).ofLp) := by rw [hvec_mem]
          _ = (PL α * PL β) *ᵥ (vec (β, j)).ofLp := Matrix.mulVec_mulVec _ _ _
          _ = 0 := by rw [hPL.mul_eq_zero_of_ne (Ne.symm hβα), Matrix.zero_mulVec]
    have hact_rk : ∀ q : Fin (2 * m),
        rankTwoProj ⟨UL_mat, hUL_unit⟩ α *ᵥ (cols q).ofLp =
          if ((chargeBasisEquiv m).symm q).1 = α then (cols q).ofLp else 0 := fun q ↦ by
      have hUcol : UL_matᴴ *ᵥ (cols q).ofLp = Pi.single q 1 := by
        ext r; simpa [UL_mat, Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.single_apply,
          Matrix.one_apply, eq_comm] using
          congr_fun (congr_fun (unitary_coe_conjTranspose_mul ⟨UL_mat, hUL_unit⟩) r) q
      have hDcol : sectorDiag m α *ᵥ (Pi.single q (1 : ℂ)) =
          if ((chargeBasisEquiv m).symm q).1 = α then Pi.single q 1 else 0 := by
        ext r; simp only [sectorDiag, Matrix.mulVec_diagonal, Pi.single_apply]
        by_cases hqr : r = q
        · subst hqr; by_cases hqα : ((chargeBasisEquiv m).symm r).1 = α <;> simp [hqα]
        · split_ifs <;> simp [hqr]
      rw [rankTwoProj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change UL_mat *ᵥ (sectorDiag m α *ᵥ (UL_matᴴ *ᵥ (cols q).ofLp)) = _
      rw [hUcol, hDcol]; by_cases hqα : ((chargeBasisEquiv m).symm q).1 = α
      · simp only [hqα, ↓reduceIte]; ext s
        simp [UL_mat, Matrix.mulVec, dotProduct, Pi.single_apply]
      · simp [hqα]
    rw [hlin (PL α), hlin (rankTwoProj ⟨UL_mat, hUL_unit⟩ α)]; simp_rw [hact_PL, hact_rk]
  have hev : ∀ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
      (M *ᵥ (Pi.single k 1 : Fin (2 * m) → ℂ)) i = M i k := fun M ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa [hev] using hPL_basis (Pi.single k 1)

/-- Blocked charged two-qudit gate $U = \bigoplus_{\alpha, \beta} U^{\alpha,\beta}$ on
`Fin (2 * m) × Fin (2 * m)` in left/right soliton bases `UL, UR ∈ U(2 * m)`, mapping input
sector `(α, β)` (in `UR ⊗ UL`) to output sector `(β, α)` (in `UL ⊗ UR`) via `blocks α β`
(Eqs. (51)–(52)). -/
noncomputable def blockedGate {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * m) × Fin (2 * m)) (Fin (2 * m) × Fin (2 * m)) ℂ :=
  ((UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ
      (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
    (Matrix.of fun p q : Fin (2 * m) × Fin (2 * m) ↦
      let p₁ := (chargeBasisEquiv m).symm p.1
      let p₂ := (chargeBasisEquiv m).symm p.2
      let q₁ := (chargeBasisEquiv m).symm q.1
      let q₂ := (chargeBasisEquiv m).symm q.2
      if p₁.1 = q₂.1 ∧ p₂.1 = q₁.1 then blocks q₁.1 q₂.1 (p₁.2, p₂.2) (q₁.2, q₂.2) else 0) *
    ((UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ⊗ₖ
      (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ)

theorem blockedGate_def {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blockedGate UL UR blocks =
      ((UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ
          (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        (Matrix.of fun p q : Fin (2 * m) × Fin (2 * m) ↦
          let p₁ := (chargeBasisEquiv m).symm p.1
          let p₂ := (chargeBasisEquiv m).symm p.2
          let q₁ := (chargeBasisEquiv m).symm q.1
          let q₂ := (chargeBasisEquiv m).symm q.2
          if p₁.1 = q₂.1 ∧ p₂.1 = q₁.1 then
            blocks q₁.1 q₂.1 (p₁.2, p₂.2) (q₁.2, q₂.2) else 0) *
        ((UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ⊗ₖ
          (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) := by rfl

private lemma blockedGate_basis_conj {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blockedGate UL UR blocks =
      ((UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ
          (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        blockedGate 1 1 blocks *
        ((UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ⊗ₖ
          (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) := by
  simp [blockedGate_def]

@[simp] theorem blockedGate_one_one_apply {m : ℕ}
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin (2 * m) × Fin (2 * m)) :
    blockedGate 1 1 blocks p q =
      let p₁ := (chargeBasisEquiv m).symm p.1
      let p₂ := (chargeBasisEquiv m).symm p.2
      let q₁ := (chargeBasisEquiv m).symm q.1
      let q₂ := (chargeBasisEquiv m).symm q.2
      if p₁.1 = q₂.1 ∧ p₂.1 = q₁.1 then blocks q₁.1 q₂.1 (p₁.2, p₂.2) (q₁.2, q₂.2) else 0 := by
  simp [blockedGate_def]

/-- Spatial reflection of `blockedGate UL UR blocks` swaps `UL`/`UR` and spatially reflects every
qubit block. -/
theorem swapGate_mul_blockedGate_mul_swapGate {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapGate (2 * m) * blockedGate UL UR blocks * swapGate (2 * m) =
      blockedGate UR UL (fun β α ↦ swapGate 2 * blocks α β * swapGate 2) := by
  rw [blockedGate_basis_conj UL UR blocks, blockedGate_basis_conj UR UL]
  have h1 : swapGate (2 * m) * ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) =
      ((UR : Matrix _ _ ℂ) ⊗ₖ (UL : Matrix _ _ ℂ)) * swapGate (2 * m) := by
    calc swapGate (2 * m) * ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ))
        = (swapGate (2 * m) * ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) * swapGate (2 * m)) *
            swapGate (2 * m) := by rw [Matrix.mul_assoc, swapGate_mul_self, Matrix.mul_one]
      _ = ((UR : Matrix _ _ ℂ) ⊗ₖ (UL : Matrix _ _ ℂ)) * swapGate (2 * m) := by
            rw [swapGate_mul_kronecker_mul_swapGate]
  have h2 : ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) * swapGate (2 * m) =
      swapGate (2 * m) * ((UL : Matrix _ _ ℂ)ᴴ ⊗ₖ (UR : Matrix _ _ ℂ)ᴴ) := by
    calc ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) * swapGate (2 * m)
        = (swapGate (2 * m) * ((UL : Matrix _ _ ℂ)ᴴ ⊗ₖ (UR : Matrix _ _ ℂ)ᴴ) *
            swapGate (2 * m)) * swapGate (2 * m) := by rw [swapGate_mul_kronecker_mul_swapGate]
      _ = swapGate (2 * m) * ((UL : Matrix _ _ ℂ)ᴴ ⊗ₖ (UR : Matrix _ _ ℂ)ᴴ) := by
          rw [Matrix.mul_assoc, swapGate_mul_self, Matrix.mul_one]
  have hmid : swapGate (2 * m) * blockedGate 1 1 blocks * swapGate (2 * m) =
      blockedGate 1 1 (fun β α ↦ swapGate 2 * blocks α β * swapGate 2) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [mul_swapGate_apply, swapGate_mul_apply, blockedGate_one_one_apply,
      Prod.swap_prod_mk]
    by_cases h : ((chargeBasisEquiv m).symm p₂).1 = ((chargeBasisEquiv m).symm q₁).1 ∧
        ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₂).1
    · simp [h]
    · rw [ite_eq_right_iff.mpr (fun hab ↦ absurd hab h),
        ite_eq_right_iff.mpr (fun ⟨a, b⟩ ↦ absurd ⟨b, a⟩ h)]
  calc swapGate (2 * m) * (((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) *
        blockedGate 1 1 blocks * ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ)) *
        swapGate (2 * m)
      = (swapGate (2 * m) * ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ))) *
          blockedGate 1 1 blocks * (((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) *
          swapGate (2 * m)) := by simp only [Matrix.mul_assoc]
    _ = ((UR : Matrix _ _ ℂ) ⊗ₖ (UL : Matrix _ _ ℂ)) *
          (swapGate (2 * m) * blockedGate 1 1 blocks * swapGate (2 * m)) *
          ((UL : Matrix _ _ ℂ)ᴴ ⊗ₖ (UR : Matrix _ _ ℂ)ᴴ) := by
            rw [h1, h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]

private lemma blockedGate_one_one_mul_conjTranspose {m : ℕ}
    (M : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hM : ∀ α β : Fin m, M α β * (M α β)ᴴ = 1) :
    blockedGate 1 1 M * (blockedGate 1 1 M)ᴴ = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, blockedGate_one_one_apply]
  rcases hp1 : (chargeBasisEquiv m).symm p₁ with ⟨β₁, i₁⟩
  rcases hp2 : (chargeBasisEquiv m).symm p₂ with ⟨α₁, j₁⟩
  rcases hq1 : (chargeBasisEquiv m).symm q₁ with ⟨β₂, i₂⟩
  rcases hq2 : (chargeBasisEquiv m).symm q₂ with ⟨α₂, j₂⟩
  have h1' : p₁ = chargeBasisEquiv m (β₁, i₁) := by rw [← hp1, Equiv.apply_symm_apply]
  have h2' : p₂ = chargeBasisEquiv m (α₁, j₁) := by rw [← hp2, Equiv.apply_symm_apply]
  have h3' : q₁ = chargeBasisEquiv m (β₂, i₂) := by rw [← hq1, Equiv.apply_symm_apply]
  have h4' : q₂ = chargeBasisEquiv m (α₂, j₂) := by rw [← hq2, Equiv.apply_symm_apply]
  rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply]
  by_cases hαβ : α₁ = α₂ ∧ β₁ = β₂
  · rcases hαβ with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single α₁ (fun α _ hα ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hα]) (by simp)]
    have hterm : (∑ k₁ : Fin 2, ∑ x : Fin m, ∑ k₂ : Fin 2,
        (if β₁ = x ∧ α₁ = α₁ then M α₁ x (i₁, j₁) (k₁, k₂) else 0) *
          star (if β₁ = x ∧ α₁ = α₁ then M α₁ x (i₂, j₂) (k₁, k₂) else 0)) =
        (M α₁ β₁ * (M α₁ β₁)ᴴ) (i₁, j₁) (i₂, j₂) := by
      rw [Finset.sum_comm, Finset.sum_eq_single β₁ (fun β _ hβ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hβ]) (by simp)]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
    rw [hterm, hM α₁ β₁, h1', h2', h3', h4']
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [Matrix.one_apply, hi, hj]
  · rw [Matrix.one_apply_ne (by
      intro hpq; apply hαβ
      have ha := congr_arg Prod.fst (congr_arg (chargeBasisEquiv m).symm (congr_arg Prod.fst hpq))
      have hb := congr_arg Prod.fst (congr_arg (chargeBasisEquiv m).symm (congr_arg Prod.snd hpq))
      rw [hp1, hq1] at ha; rw [hp2, hq2] at hb; exact ⟨hb, ha⟩)]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h1 : β₁ = β ∧ α₁ = α
    · have h2 : ¬(β₂ = β ∧ α₂ = α) := fun ⟨hβ, hα⟩ ↦ hαβ ⟨h1.2.trans hα.symm, h1.1.trans hβ.symm⟩
      simp [h1, h2]
    · simp [h1]

private lemma blockedGate_one_one_isDualUnitary {m : ℕ}
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) :
    IsDualUnitary (blockedGate 1 1 blocks) := by
  rw [isDualUnitary_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact blockedGate_one_one_mul_conjTranspose blocks fun α β ↦ by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (hblocks α β).mem_unitaryGroup
  · have hst : spaceTimeSwap (blockedGate 1 1 blocks) =
        blockedGate 1 1 (fun β α ↦ spaceTimeSwap (blocks α β)) := by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      simp only [spaceTimeSwap_apply, blockedGate_one_one_apply]
      by_cases h : ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₂).1 ∧
          ((chargeBasisEquiv m).symm p₂).1 = ((chargeBasisEquiv m).symm q₁).1
      · simp [h]
      · rw [ite_eq_right_iff.mpr (fun hab ↦ absurd hab h),
          ite_eq_right_iff.mpr (fun ⟨a, b⟩ ↦ absurd ⟨b.symm, a⟩ h)]
    rw [hst, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact blockedGate_one_one_mul_conjTranspose (fun β α ↦ spaceTimeSwap (blocks α β))
      fun β α ↦ by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (hblocks α β).spaceTimeSwap_mem_unitaryGroup

/-- Whenever every block `blocks α β` is dual-unitary, `blockedGate UL UR blocks` is dual-unitary
with respect to `rankTwoProj UL` and `rankTwoProj UR` (Eqs. (51)–(52)). -/
theorem isDualUnitary_blockedGate {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) :
    IsDualUnitary (blockedGate UL UR blocks) := by
  have hUH : ∀ W : Matrix.unitaryGroup (Fin (2 * m)) ℂ,
      (W : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ :=
    fun W ↦ by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem W.2
  rw [blockedGate_basis_conj UL UR blocks]
  exact ((blockedGate_one_one_isDualUnitary hblocks).kronecker_mul UL.2 UR.2).mul_kronecker
    (hUH UR) (hUH UL)

private lemma sectorDiag_kronecker (m : ℕ) (α β : Fin m) :
    sectorDiag m α ⊗ₖ sectorDiag m β = Matrix.diagonal (fun p : Fin (2 * m) × Fin (2 * m) ↦
      if ((chargeBasisEquiv m).symm p.1).1 = α ∧ ((chargeBasisEquiv m).symm p.2).1 = β then 1
      else 0) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [sectorDiag, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂
  · subst h1; subst h2
    by_cases ha : ((chargeBasisEquiv m).symm p₁).1 = α <;>
      by_cases hb : ((chargeBasisEquiv m).symm p₂).1 = β <;> simp [ha, hb]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma blockedGate_one_one_mul_sectorDiag {m : ℕ}
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α β : Fin m) :
    blockedGate 1 1 blocks * (sectorDiag m α ⊗ₖ sectorDiag m β) =
      (sectorDiag m β ⊗ₖ sectorDiag m α) * blockedGate 1 1 blocks := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [sectorDiag_kronecker, sectorDiag_kronecker, Matrix.mul_diagonal, Matrix.diagonal_mul,
    blockedGate_one_one_apply]
  by_cases hp : ((chargeBasisEquiv m).symm p₁).1 = β ∧ ((chargeBasisEquiv m).symm p₂).1 = α <;>
    by_cases hq : ((chargeBasisEquiv m).symm q₁).1 = α ∧ ((chargeBasisEquiv m).symm q₂).1 = β
  · simp [hp, hq]
  · simp only [hp, and_self, ↓reduceIte, hq, mul_zero, one_mul]
    rw [eq_comm, ite_eq_right_iff]; intro ⟨ha, hb⟩; exact False.elim (hq ⟨hb.symm, ha.symm⟩)
  · simp [hp, hq]
  · simp [hp, hq]

private lemma blockedGate_conj_sectorDiag_left {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α β : Fin m) :
    blockedGate UL UR blocks * (rankTwoProj UR α ⊗ₖ rankTwoProj UL β) =
      ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) *
        (blockedGate 1 1 blocks * (sectorDiag m α ⊗ₖ sectorDiag m β)) *
        ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) := by
  rw [blockedGate_basis_conj UL UR blocks, rankTwoProj, rankTwoProj]
  set UmL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  set UmR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  have h1 : UmLᴴ * UmL = 1 := unitary_coe_conjTranspose_mul UL
  have h2 : UmRᴴ * UmR = 1 := unitary_coe_conjTranspose_mul UR
  calc (UmL ⊗ₖ UmR) * blockedGate 1 1 blocks * (UmRᴴ ⊗ₖ UmLᴴ) *
        ((UmR * sectorDiag m α * UmRᴴ) ⊗ₖ (UmL * sectorDiag m β * UmLᴴ))
      = (UmL ⊗ₖ UmR) * blockedGate 1 1 blocks *
          (((UmRᴴ * UmR) * sectorDiag m α * UmRᴴ) ⊗ₖ ((UmLᴴ * UmL) * sectorDiag m β * UmLᴴ)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = (UmL ⊗ₖ UmR) * blockedGate 1 1 blocks *
          ((sectorDiag m α * UmRᴴ) ⊗ₖ (sectorDiag m β * UmLᴴ)) := by
          simp only [h1, h2, Matrix.one_mul]
    _ = _ := by
          rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc ((UmL ⊗ₖ UmR) * _)]
          simp only [Matrix.mul_assoc]

private lemma sectorDiag_mul_blockedGate_conj {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α β : Fin m) :
    (rankTwoProj UL β ⊗ₖ rankTwoProj UR α) * blockedGate UL UR blocks =
      ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) *
        ((sectorDiag m β ⊗ₖ sectorDiag m α) * blockedGate 1 1 blocks) *
        ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) := by
  rw [blockedGate_basis_conj UL UR blocks, rankTwoProj, rankTwoProj]
  set UmL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  set UmR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  have h1 : UmLᴴ * UmL = 1 := unitary_coe_conjTranspose_mul UL
  have h2 : UmRᴴ * UmR = 1 := unitary_coe_conjTranspose_mul UR
  calc ((UmL * sectorDiag m β * UmLᴴ) ⊗ₖ (UmR * sectorDiag m α * UmRᴴ)) *
        ((UmL ⊗ₖ UmR) * blockedGate 1 1 blocks * (UmRᴴ ⊗ₖ UmLᴴ))
      = (((UmL * sectorDiag m β * (UmLᴴ * UmL)) ⊗ₖ
            (UmR * sectorDiag m α * (UmRᴴ * UmR)))) *
          blockedGate 1 1 blocks * (UmRᴴ ⊗ₖ UmLᴴ) := by
          simp only [← Matrix.mul_assoc]; rw [← Matrix.mul_kronecker_mul]
    _ = ((UmL * sectorDiag m β) ⊗ₖ (UmR * sectorDiag m α)) *
          blockedGate 1 1 blocks * (UmRᴴ ⊗ₖ UmLᴴ) := by simp only [h1, h2, Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc (UmL ⊗ₖ UmR)]

/-- Whenever every block `blocks α β` is dual-unitary, `blockedGate UL UR blocks` is a charged
dual-unitary gate for `rankTwoProj UL` and `rankTwoProj UR`. -/
theorem isChargedDualUnitary_blockedGate {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    {blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hblocks : ∀ α β : Fin m, IsDualUnitary (blocks α β)) :
    IsChargedDualUnitary (blockedGate UL UR blocks) (rankTwoProj UL) (rankTwoProj UR) := by
  refine ⟨isDualUnitary_blockedGate UL UR hblocks, isCompleteProjSet_rankTwoProj UL,
    isCompleteProjSet_rankTwoProj UR, fun α β ↦ ?_⟩
  rw [blockedGate_conj_sectorDiag_left, sectorDiag_mul_blockedGate_conj,
    blockedGate_one_one_mul_sectorDiag]

/-- The `(α, β)` projected block of `blockedGate UL UR blocks` isolates the single qubit block
`blocks α β` in the `UL`, `UR` basis (Eq. (51)). -/
theorem chargeBlock_blockedGate {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (blocks : Fin m → Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α β : Fin m) :
    chargeBlock (blockedGate UL UR blocks) (rankTwoProj UL) (rankTwoProj UR) α β =
      ((UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ
          (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        (Matrix.of fun p q : Fin (2 * m) × Fin (2 * m) ↦
          let p₁ := (chargeBasisEquiv m).symm p.1
          let p₂ := (chargeBasisEquiv m).symm p.2
          let q₁ := (chargeBasisEquiv m).symm q.1
          let q₂ := (chargeBasisEquiv m).symm q.2
          if p₁.1 = β ∧ p₂.1 = α ∧ q₁.1 = α ∧ q₂.1 = β
            then blocks α β (p₁.2, p₂.2) (q₁.2, q₂.2) else 0) *
        ((UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ ⊗ₖ
          (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ) := by
  have hconj : chargeBlock (blockedGate UL UR blocks) (rankTwoProj UL) (rankTwoProj UR) α β =
      ((UL : Matrix _ _ ℂ) ⊗ₖ (UR : Matrix _ _ ℂ)) *
        ((sectorDiag m β ⊗ₖ sectorDiag m α) * blockedGate 1 1 blocks *
          (sectorDiag m α ⊗ₖ sectorDiag m β)) *
        ((UR : Matrix _ _ ℂ)ᴴ ⊗ₖ (UL : Matrix _ _ ℂ)ᴴ) := by
    rw [chargeBlock_def, Matrix.mul_assoc, blockedGate_conj_sectorDiag_left, rankTwoProj,
      rankTwoProj]
    set UmL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    set UmR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    have h1 : UmLᴴ * UmL = 1 := unitary_coe_conjTranspose_mul UL
    have h2 : UmRᴴ * UmR = 1 := unitary_coe_conjTranspose_mul UR
    calc ((UmL * sectorDiag m β * UmLᴴ) ⊗ₖ (UmR * sectorDiag m α * UmRᴴ)) *
          ((UmL ⊗ₖ UmR) * (blockedGate 1 1 blocks * (sectorDiag m α ⊗ₖ sectorDiag m β)) *
            (UmRᴴ ⊗ₖ UmLᴴ))
        = (((UmL * sectorDiag m β * (UmLᴴ * UmL)) ⊗ₖ
              (UmR * sectorDiag m α * (UmRᴴ * UmR)))) *
            (blockedGate 1 1 blocks * (sectorDiag m α ⊗ₖ sectorDiag m β)) * (UmRᴴ ⊗ₖ UmLᴴ) := by
            simp only [← Matrix.mul_assoc]; rw [← Matrix.mul_kronecker_mul]
      _ = ((UmL * sectorDiag m β) ⊗ₖ (UmR * sectorDiag m α)) *
            (blockedGate 1 1 blocks * (sectorDiag m α ⊗ₖ sectorDiag m β)) * (UmRᴴ ⊗ₖ UmLᴴ) := by
            simp only [h1, h2, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
  rw [hconj]; congr 2
  rw [Matrix.mul_assoc, blockedGate_one_one_mul_sectorDiag, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, sectorDiag_mul_sectorDiag, sectorDiag_mul_sectorDiag,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    sectorDiag_kronecker]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, blockedGate_one_one_apply]
  by_cases hp : ((chargeBasisEquiv m).symm p₁).1 = β ∧ ((chargeBasisEquiv m).symm p₂).1 = α <;>
    by_cases hq : ((chargeBasisEquiv m).symm q₁).1 = α ∧ ((chargeBasisEquiv m).symm q₂).1 = β
  · simp [hp, hq]
  · simp only [hp, and_self, ↓reduceIte, hq, and_false, one_mul]
    split_ifs with h <;> first | rfl | exact False.elim (hq ⟨h.2.symm, h.1.symm⟩)
  · simp [hp, hq]
  · simp [hp, hq]

/-- Independent `m × m` array of qubit `DUParams 2` parameters for the blocked charged
dual-unitary ensemble (Appendix C). -/
abbrev ChargedBlockParams (m : ℕ) : Type := (Fin m × Fin m) → DUParams 2

/-- Product probability measure on `ChargedBlockParams m` drawing each `(α, β)` qubit block
independently from `genericDUMeasure 2`. -/
noncomputable def genericChargedBlockMeasure (m : ℕ) :
    MeasureTheory.Measure (ChargedBlockParams m) :=
  MeasureTheory.Measure.pi fun _ : Fin m × Fin m ↦ genericDUMeasure 2

theorem genericChargedBlockMeasure_def (m : ℕ) :
    genericChargedBlockMeasure m =
      MeasureTheory.Measure.pi fun _ : Fin m × Fin m ↦ genericDUMeasure 2 := by rfl

/-- `genericChargedBlockMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureGenericChargedBlockMeasure (m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (genericChargedBlockMeasure m) := by
  rw [genericChargedBlockMeasure_def]; infer_instance

/-- Blocked charged dual-unitary gate `blockedGate UL UR (fun α β ↦ leftDUGate (bp (α, β)))`
drawn from `ChargedBlockParams m` using the corrected convention
$\mathbf{1}_2 \otimes v^{\alpha,\beta}$. -/
noncomputable def genericBlockedGate {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (bp : ChargedBlockParams m) :
    Matrix (Fin (2 * m) × Fin (2 * m)) (Fin (2 * m) × Fin (2 * m)) ℂ :=
  blockedGate UL UR (fun α β ↦ leftDUGate (bp (α, β)))

theorem genericBlockedGate_def {m : ℕ} (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (bp : ChargedBlockParams m) :
    genericBlockedGate UL UR bp =
      blockedGate UL UR (fun α β ↦ leftDUGate (bp (α, β))) := by rfl

/-- Every gate `genericBlockedGate UL UR bp` is charged dual-unitary with respect to
`rankTwoProj UL` and `rankTwoProj UR`. -/
theorem isChargedDualUnitary_genericBlockedGate {m : ℕ}
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (bp : ChargedBlockParams m) :
    IsChargedDualUnitary (genericBlockedGate UL UR bp) (rankTwoProj UL) (rankTwoProj UR) :=
  isChargedDualUnitary_blockedGate UL UR fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))

/-- **Counterexample gate for Eq. (52b)** (`arXiv:2408.16750v3`, line 849): the literal swapped-leg
ansatz $S \cdot U^{[u],\leftarrow} \cdot (v \otimes \mathbf{1}_2)$ in place of
$\mathbf{1}_2 \otimes v$. -/
noncomputable def swappedLeftQubitGate (p : DUParams 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  swapGate 2 * controlLeftGate (fun j ↦ (p.2 j : Matrix (Fin 2) (Fin 2) ℂ)) *
    ((p.1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)

theorem swappedLeftQubitGate_def (p : DUParams 2) :
    swappedLeftQubitGate p =
      swapGate 2 * controlLeftGate (fun j ↦ (p.2 j : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((p.1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) := by rfl

/-- Entrywise identification: the swapped-leg ansatz $S \cdot U^{[u],\leftarrow} \cdot
(v \otimes \mathbf{1}_2)$ equals the bare control gate $S \cdot U^{[u v],\leftarrow}$, so its
transfer matrix is diagonal in the computational basis regardless of `v`. -/
theorem swappedLeftQubitGate_eq_bareLeftGate (p : DUParams 2) :
    swappedLeftQubitGate p = bareLeftGate (fun j ↦ p.2 j * p.1) := by
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  rw [swappedLeftQubitGate_def, ← bareLeftGate_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bareLeftGate_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hpq : p₁ = q₂
  · subst hpq; simp only [↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_eq_single p₁ (fun r₂ _ hr₂ ↦ by simp [Ne.symm hr₂]) (by simp)]; simp
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
    by_cases hpr : p₁ = r₂
    · subst hpr; simp [hpq]
    · simp [hpr]

/-- **Counterexample for Eq. (52b)** (`arXiv:2408.16750v3`, line 849): for every
`p : DUParams 2` and `z : ℕ`, `leftTransferMatrix (swappedLeftQubitGate p) z` equals the diagonal
control matrix `bareLeftTransferMatrix (fun j ↦ p.2 j * p.1) z`. -/
theorem leftTransferMatrix_swappedLeftQubitGate (p : DUParams 2) (z : ℕ) :
    leftTransferMatrix (swappedLeftQubitGate p) z =
      bareLeftTransferMatrix (fun j ↦ p.2 j * p.1) z := by
  rw [swappedLeftQubitGate_eq_bareLeftGate, bareLeftTransferMatrix_def]

/-- For every `p : DUParams 2` and `z : ℕ`, `leftTransferMatrix (swappedLeftQubitGate p) z` has
at least two linearly independent eigenvectors `|(0,0)⟩^⊗z` and `|(1,1)⟩^⊗z` with eigenvalue `2`
(in fact `2^z` computational-basis eigenvectors), refuting simplicity of the leading eigenvalue on
the qubit block claimed after Eq. (52b). -/
theorem swappedLeftQubitGate_two_eigenvectors (p : DUParams 2) (z : ℕ) :
    let e₀ : (Fin z → FoldedSite 2) → ℂ := Pi.single (fun _ : Fin z ↦ (0, 0)) 1
    let e₁ : (Fin z → FoldedSite 2) → ℂ := Pi.single (fun _ : Fin z ↦ (1, 1)) 1
    leftTransferMatrix (swappedLeftQubitGate p) z *ᵥ e₀ = (2 : ℂ) • e₀ ∧
      leftTransferMatrix (swappedLeftQubitGate p) z *ᵥ e₁ = (2 : ℂ) • e₁ ∧
      (1 ≤ z → LinearIndependent ℂ ![e₀, e₁]) := by
  intro e₀ e₁
  rw [leftTransferMatrix_swappedLeftQubitGate, bareLeftTransferMatrix_eq_diagonal]
  have heig : ∀ (j : Fin 2),
      Matrix.diagonal (bareEigenvalue (fun k ↦ p.2 k * p.1) z) *ᵥ
        Pi.single (fun _ : Fin z ↦ (j, j)) (1 : ℂ) =
      (2 : ℂ) • Pi.single (fun _ : Fin z ↦ (j, j)) (1 : ℂ) := fun j ↦ by
    ext σ; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hσ : σ = fun _ : Fin z ↦ (j, j)
    · subst hσ; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, mul_one,
        bareEigenvalue_eq_of_fst_eq_snd _ z fun _ ↦ rfl]; simp
    · simp [hσ]
  refine ⟨heig 0, heig 1, fun hz ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0_ne_1 : (fun _ : Fin z ↦ ((0 : Fin 2), (0 : Fin 2))) ≠
      (fun _ : Fin z ↦ ((1 : Fin 2), (1 : Fin 2))) := fun h ↦ by
    have := congr_fun h ⟨0, hz⟩; simp at this
  have hval := congr_fun hg (fun _ : Fin z ↦ if i = 0 then (0, 0) else (1, 1))
  fin_cases i
  · simpa [e₀, e₁, Fin.sum_univ_two, h0_ne_1] using hval
  · simpa [e₀, e₁, Fin.sum_univ_two, h0_ne_1.symm] using hval

end Papers.arxiv_2408_16750
