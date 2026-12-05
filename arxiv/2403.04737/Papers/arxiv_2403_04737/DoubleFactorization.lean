module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian L. Cortes, Dario Rocca, Jerome
   Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias
   Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif, "Assessing the query complexity
   limits of quantum phase estimation using symmetry aware spectral bounds", arXiv:2403.04737,
   https://arxiv.org/abs/2403.04737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04737.OneBodyScaling

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Double Factorization and `O(η²)` Two-Body Scaling Analysis (Appendix A.2.2)

This module formalizes Appendix A.2.2 (`main.tex:474-506`, Eqs. (A.14)–(A.20)) and the headline
`Δ_μ ≤ O(g(N_orb) η²)` scaling claim (`main.tex:260, 503`) of Cortes et al., arXiv:2403.04737,
together with a concrete non-degenerate `N = 2` minimal-basis electronic structure witness:

1. Double-factorized four-index tensor `g_{pqrs} = ∑_{t,k,l} α^t_k α^t_l U^(t)_{pk} U^(t)_{qk}
   U^(t)_{rl} U^(t)_{sl}` (Eq. (A.14)) and its automatic 8-fold real integral symmetries.
2. Complete-square Majorana identity `H_2body = (1/2) ∑_t v̂_t²` (Eq. (A.15)) with Givens-rotated
   leaves `v̂_t` (Eq. (A.16)).
3. Exact two-body sector spectral bounds `(1/2) Δ_μ^(2body) ≤ (1/4) ∑_t Δ_μ(v̂_t²) ≤
   (1/4) ∑_t ‖v̂_t‖_μ²` (Eqs. (A.17), (A.18), and (A.20a)), together with the exact leaf semi-norm
   `‖v̂_t‖_μ` (Eq. (A.19)).
4. Explicit `O(η²)` scaling bounds (`main.tex:260, 503`):
   - Unconditionally for any double-factorized electronic structure Hamiltonian `Ĥ` in every
     `(η_α, η_β)` sector (via normal-ordered double factorization),
   - For Majorana `H_2body` unconditionally whenever `η ≥ 1`, and without any `η ≥ 1` guard when
     leaves are traceless (`∑_k α^t_k = 0`).
5. Concrete non-degenerate `N = 2` electronic structure witness verifying joint non-vacuity of the
   Hamiltonian, Majorana decomposition, ROHF spin eigenstate, variational bound, and strict
   positive sector gap `Δ_(1,1)(Ĥ) ≥ 4`.

## Main definitions

- `Papers.arxiv_2403_04737.dfTensor`: double-factorized 2-electron integral tensor (Eq. (A.14)).
- `Papers.arxiv_2403_04737.dfLeafMatrix`, `dfMajoranaLeaf`, `dfElectronicLeaf`: per-leaf
  matrices and Majorana / normal-ordered one-body operators (Eq. (A.16)).
- `Papers.arxiv_2403_04737.dfExchangeShift`: one-body exchange contraction `-(1/2) ∑_r g_{prrq}`.

## Main results

- `Papers.arxiv_2403_04737.majoranaTwoBody_dfTensor`: `H_2body = (1/2) ∑_t v̂_t²` (Eq. (A.15)).
- `Papers.arxiv_2403_04737.half_sectorSpectralRange_majoranaTwoBody_le`: Eqs. (A.17)–(A.18),
  (A.20a).
- `Papers.arxiv_2403_04737.electronicHamiltonian_df_eta_sq_scaling`: unconditional `O(η²)`
  scaling bound for the full double-factorized electronic structure Hamiltonian (`main.tex:260`).
- `Papers.arxiv_2403_04737.minimal_h2_model_witness`: concrete non-degenerate `N = 2` witness.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace Matrix

variable {N : ℕ}

section DoubleFactorizationDef

variable {ι : Type*}

/-- Symmetric real leaf matrix `L^(t) = U^(t) diag(α^t) (U^(t))ᵀ` for double factorization leaf `t`.
-/
def dfLeafMatrix (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    Matrix (Fin N) (Fin N) ℝ :=
  U t * Matrix.diagonal (α t) * (U t)ᵀ

lemma dfLeafMatrix_apply (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (t : ι) (p q : Fin N) :
    dfLeafMatrix α U t p q = ∑ k : Fin N, α t k * U t p k * U t q k := by
  unfold dfLeafMatrix
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

lemma isSymm_dfLeafMatrix (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    (dfLeafMatrix α U t).IsSymm := by
  unfold dfLeafMatrix
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Majorana one-body leaf operator `v̂_t` (`main.tex:485`, Eq. (A.16)). -/
noncomputable def dfMajoranaLeaf (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    FockSpace N →L[ℂ] FockSpace N :=
  majoranaOneBody (dfLeafMatrix α U t)

lemma dfMajoranaLeaf_eq (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    dfMajoranaLeaf α U t = majoranaOneBody (dfLeafMatrix α U t) := by rfl

lemma isSelfAdjoint_dfMajoranaLeaf (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (t : ι) : IsSelfAdjoint (dfMajoranaLeaf α U t) := by
  rw [dfMajoranaLeaf_eq]
  exact isSelfAdjoint_majoranaOneBody (isSymm_dfLeafMatrix α U t)

lemma isBlockDiagonal_dfMajoranaLeaf (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (t : ι) : (spinNumberDecomp N).IsBlockDiagonal (dfMajoranaLeaf α U t) := by
  rw [dfMajoranaLeaf_eq]
  exact isBlockDiagonal_majoranaOneBody (isSymm_dfLeafMatrix α U t)

/-- Normal-ordered one-body leaf operator `ŵ_t = ∑_{p,q,σ} L^(t)_{pq} â†_{pσ} â_{qσ}`. -/
noncomputable def dfElectronicLeaf (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    FockSpace N →L[ℂ] FockSpace N :=
  electronicOneBody (dfLeafMatrix α U t)

lemma dfElectronicLeaf_eq (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) (t : ι) :
    dfElectronicLeaf α U t = electronicOneBody (dfLeafMatrix α U t) := by rfl

/-- Givens orbital-rotation form of each double-factorization leaf `v̂_t` (`main.tex:485-487`,
Eq. (A.16)). -/
theorem dfMajoranaLeaf_givens (α : ι → Fin N → ℝ) {U : ι → Matrix (Fin N) (Fin N) ℝ}
    (t : ι) (hUtU : (U t)ᵀ * U t = 1) :
    ∃ K : Matrix (Fin N) (Fin N) ℂ,
      Kᴴ = -K ∧ NormedSpace.exp K = (U t).map Complex.ofReal ∧
      dfMajoranaLeaf α U t =
        star (orbitalRotation (-K)) ∘L diagMajoranaOneBody (α t) ∘L orbitalRotation (-K) := by
  obtain ⟨K, hK, hexp, hmaj, _⟩ := givens_diagonalization_majoranaOneBody hUtU
    (show dfLeafMatrix α U t = U t * Matrix.diagonal (α t) * (U t)ᵀ from rfl)
  exact ⟨K, hK, hexp, hmaj⟩

variable [Fintype ι]

/-- Double-factorized four-index electron repulsion integral tensor (`main.tex:477`, Eq. (A.14)):
`g_{pqrs} = ∑_{t,k,l} α^t_k α^t_l U^(t)_{pk} U^(t)_{qk} U^(t)_{rl} U^(t)_{sl}`. -/
def dfTensor (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) :
    Fin N → Fin N → Fin N → Fin N → ℝ :=
  fun p q r s ↦
    ∑ t : ι, ∑ k : Fin N, ∑ l : Fin N,
      α t k * α t l * U t p k * U t q k * U t r l * U t s l

lemma dfTensor_eq_sum_leaf (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (p q r s : Fin N) :
    dfTensor α U p q r s = ∑ t : ι, dfLeafMatrix α U t p q * dfLeafMatrix α U t r s := by
  unfold dfTensor
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [dfLeafMatrix_apply, dfLeafMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

lemma dfTensor_symm_pq (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (p q r s : Fin N) : dfTensor α U p q r s = dfTensor α U q p r s := by
  simp only [dfTensor_eq_sum_leaf]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := congrFun (congrFun (isSymm_dfLeafMatrix α U t) q) p
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma dfTensor_symm_rs (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (p q r s : Fin N) : dfTensor α U p q r s = dfTensor α U p q s r := by
  simp only [dfTensor_eq_sum_leaf]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := congrFun (congrFun (isSymm_dfLeafMatrix α U t) s) r
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma dfTensor_symm_pair (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (p q r s : Fin N) : dfTensor α U p q r s = dfTensor α U r s p q := by
  simp only [dfTensor_eq_sum_leaf]
  refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

lemma dfTensor_symm_herm (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ)
    (p q r s : Fin N) : dfTensor α U p q r s = dfTensor α U q p s r := by
  rw [dfTensor_symm_pq, dfTensor_symm_rs]

/-- One-body exchange contraction matrix `-(1/2) ∑_r g_{prrq}` appearing in normal-ordered double
factorization. -/
noncomputable def dfExchangeShift (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ -(1 / 2 : ℝ) * ∑ r : Fin N, dfTensor α U p r r q

lemma isSymm_dfExchangeShift (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) :
    (dfExchangeShift α U).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, dfExchangeShift, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dfTensor_symm_pair α U q r r p, dfTensor_symm_pq α U r p q r, dfTensor_symm_rs α U p r q r]

/-- **Complete-Square Majorana Two-Body Identity (`main.tex:481`, Eq. (A.15))**:
`H_2body = (1 / 2) ∑_t v̂_t²`. -/
theorem majoranaTwoBody_dfTensor (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) :
    majoranaTwoBody (dfTensor α U) =
      (1 / 2 : ℂ) • ∑ t : ι, (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) := by
  have hleaf_sq : ∀ t : ι,
      dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t =
      -(1 / 4 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        ∑ σ : Spin, ∑ τ : Spin,
          ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
            (majorana0 (p, σ) ∘L majorana1 (q, σ) ∘L majorana0 (r, τ) ∘L majorana1 (s, τ)) := by
    intro t
    rw [dfMajoranaLeaf_eq, majoranaOneBody_eq]
    change ((Complex.I / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ σ : Spin,
        (dfLeafMatrix α U t p q : ℂ) • (majorana0 (p, σ) * majorana1 (q, σ))) *
      ((Complex.I / 2 : ℂ) • ∑ r : Fin N, ∑ s : Fin N, ∑ τ : Spin,
        (dfLeafMatrix α U t r s : ℂ) • (majorana0 (r, τ) * majorana1 (s, τ))) = _
    rw [smul_mul_smul_comm]
    have hI : (Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ) = -(1 / 4 : ℂ) := by
      have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ) = (Complex.I * Complex.I) / 4 := by ring
        _ = -1 / 4 := by rw [h]
        _ = -(1 / 4 : ℂ) := by ring
    rw [hI]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    calc (∑ σ : Spin, ∑ r : Fin N, ∑ s : Fin N, ∑ τ : Spin,
            ((dfLeafMatrix α U t p q : ℂ) * (dfLeafMatrix α U t r s : ℂ)) •
              ((majorana0 (p, σ) * majorana1 (q, σ)) * (majorana0 (r, τ) * majorana1 (s, τ))))
        = ∑ r : Fin N, ∑ σ : Spin, ∑ s : Fin N, ∑ τ : Spin,
            ((dfLeafMatrix α U t p q : ℂ) * (dfLeafMatrix α U t r s : ℂ)) •
              ((majorana0 (p, σ) * majorana1 (q, σ)) * (majorana0 (r, τ) * majorana1 (s, τ))) :=
          Finset.sum_comm
      _ = ∑ r : Fin N, ∑ s : Fin N, ∑ σ : Spin, ∑ τ : Spin,
            ((dfLeafMatrix α U t p q : ℂ) * (dfLeafMatrix α U t r s : ℂ)) •
              ((majorana0 (p, σ) * majorana1 (q, σ)) * (majorana0 (r, τ) * majorana1 (s, τ))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← Complex.ofReal_mul]
          rfl
  simp_rw [hleaf_sq, ← Finset.smul_sum, smul_smul]
  rw [majoranaTwoBody_eq]
  have h18 : (1 / 2 : ℂ) * -(1 / 4 : ℂ) = -(1 / 8 : ℂ) := by ring
  rw [h18]
  congr 1
  simp_rw [dfTensor_eq_sum_leaf, Complex.ofReal_sum, Finset.sum_smul]
  have hpull : ∀ (F : ι → Fin N → Fin N → Fin N → Fin N → Spin → Spin →
      FockSpace N →L[ℂ] FockSpace N),
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, ∑ σ : Spin, ∑ τ : Spin, ∑ t : ι,
        F t p q r s σ τ) =
      ∑ t : ι, ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, ∑ σ : Spin, ∑ τ : Spin,
        F t p q r s σ τ := fun F ↦ by
    calc (∑ p, ∑ q, ∑ r, ∑ s, ∑ σ, ∑ τ, ∑ t, F t p q r s σ τ)
        = ∑ p, ∑ q, ∑ r, ∑ s, ∑ σ, ∑ t, ∑ τ, F t p q r s σ τ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ σ, ∑ τ, F t p q r s σ τ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ r, ∑ t, ∑ s, ∑ σ, ∑ τ, F t p q r s σ τ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ t, ∑ r, ∑ s, ∑ σ, ∑ τ, F t p q r s σ τ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ t, ∑ q, ∑ r, ∑ s, ∑ σ, ∑ τ, F t p q r s σ τ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hpull]
  simp_rw [Finset.smul_sum]

/-- Normal-ordered double factorization identity:
`electronicTwoBody (dfTensor α U) = electronicOneBody (dfExchangeShift α U) + (1/2) ∑_t ŵ_t²`. -/
theorem electronicTwoBody_dfTensor (α : ι → Fin N → ℝ) (U : ι → Matrix (Fin N) (Fin N) ℝ) :
    electronicTwoBody (dfTensor α U) =
      electronicOneBody (dfExchangeShift α U) +
        (1 / 2 : ℂ) • ∑ t : ι, (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) := by
  rw [electronicTwoBody_eq_excitation]
  have hsq : (∑ t : ι, (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t)) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (dfTensor α U p q r s : ℂ) • (excitation p q ∘L excitation r s) := by
    have hterm : ∀ t : ι,
        dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t =
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
            (excitation p q ∘L excitation r s) := fun t ↦ by
      unfold dfElectronicLeaf
      rw [electronicOneBody_eq, oneBodyOp_eq]
      change (∑ p : Fin N, ∑ q : Fin N, (dfLeafMatrix α U t p q : ℂ) • excitation p q) *
        (∑ r : Fin N, ∑ s : Fin N, (dfLeafMatrix α U t r s : ℂ) • excitation r s) = _
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← Complex.ofReal_mul]
      rfl
    simp_rw [hterm, dfTensor_eq_sum_leaf, Complex.ofReal_sum, Finset.sum_smul]
    calc (∑ t : ι, ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
            ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
              (excitation p q ∘L excitation r s))
        = ∑ p : Fin N, ∑ t : ι, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
            ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
              (excitation p q ∘L excitation r s) := Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ t : ι, ∑ r : Fin N, ∑ s : Fin N,
            ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
              (excitation p q ∘L excitation r s) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ t : ι, ∑ s : Fin N,
            ((dfLeafMatrix α U t p q * dfLeafMatrix α U t r s : ℝ) : ℂ) •
              (excitation p q ∘L excitation r s) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsq]
  simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]
  have hexch : electronicOneBody (dfExchangeShift α U) =
      -((1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (dfTensor α U p q r s : ℂ) • (if q = r then excitation p s else 0)) := by
    rw [electronicOneBody_eq, oneBodyOp_eq]
    simp only [Matrix.map_apply, dfExchangeShift, Matrix.of_apply, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sum, neg_mul, neg_smul, Finset.sum_neg_distrib]
    congr 1
    simp_rw [mul_smul, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : ∀ q r : Fin N,
        (∑ s : Fin N, (dfTensor α U p q r s : ℂ) • (if q = r then excitation p s else 0)) =
        if q = r then ∑ s : Fin N, (dfTensor α U p q r s : ℂ) • excitation p s else 0 :=
      fun q r ↦ by by_cases hqr : q = r <;> simp [hqr]
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_smul]
  rw [hexch]
  abel

end DoubleFactorizationDef

section TwoBodyScalingBounds

variable {ι : Type*}

private lemma dfLeafMatrix_sorted_eq (α : ι → Fin N → ℝ) {U : ι → Matrix (Fin N) (Fin N) ℝ}
    (t : ι) (hUtU : (U t)ᵀ * U t = 1) :
    let σ := Tuple.sort (α t)
    let lam := α t ∘ σ
    let U' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k ↦ U t i (σ k)
    Monotone lam ∧ U'ᵀ * U' = 1 ∧
      dfLeafMatrix α U t = U' * Matrix.diagonal lam * U'ᵀ ∧
      maxAbsFin lam = maxAbsFin (α t) ∧ (∑ k : Fin N, lam k) = ∑ k : Fin N, α t k := by
  intro σ lam U'
  refine ⟨Tuple.monotone_sort (α t), ?_, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U', Matrix.of_apply, Matrix.one_apply]
    have h := congrFun (congrFun hUtU (σ a)) (σ b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  · ext i j
    rw [dfLeafMatrix_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, U', Matrix.of_apply, lam,
      Function.comp_apply]
    rw [Equiv.sum_comp σ (fun k ↦ U t i k * α t k * U t j k)]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · apply le_antisymm
    · rw [maxAbsFin_le_iff (maxAbsFin_nonneg (α t))]
      intro k; exact abs_le_maxAbsFin (α t) (σ k)
    · rw [maxAbsFin_le_iff (maxAbsFin_nonneg lam)]
      intro k
      have h := abs_le_maxAbsFin lam (σ.symm k)
      simpa [lam] using h
  · exact Equiv.sum_comp σ (α t)

variable [Fintype ι]

/-- **Two-Body Double-Factorization Spectral Bound (`main.tex:489-495, 503`, Eqs. (A.17), (A.18),
and (A.20a))**:
`(1/2) Δ_μ(H_2body) ≤ (1/4) ∑_t Δ_μ(v̂_t²) ≤ (1/4) ∑_t ‖v̂_t‖_μ²`. -/
theorem half_sectorSpectralRange_majoranaTwoBody_le (α : ι → Fin N → ℝ)
    (U : ι → Matrix (Fin N) (Fin N) ℝ) (μ : Fin (N + 1) × Fin (N + 1)) :
    let hbd := isBlockDiagonal_majoranaTwoBody (dfTensor_symm_pq α U)
      (dfTensor_symm_rs α U) (dfTensor_symm_pair α U)
    let hleaf_bd : ∀ t : ι, (spinNumberDecomp N).IsBlockDiagonal (dfMajoranaLeaf α U t) :=
      fun t ↦ isBlockDiagonal_dfMajoranaLeaf α U t
    let hsq_bd : ∀ t : ι, (spinNumberDecomp N).IsBlockDiagonal
        (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) :=
      fun t ↦ (spinNumberDecomp N).isBlockDiagonal_comp (hleaf_bd t) (hleaf_bd t)
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (majoranaTwoBody (dfTensor α U)) hbd μ ≤
      (1 / 4 : ℝ) * ∑ t : ι, (spinNumberDecomp N).sectorSpectralRange
        (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) (hsq_bd t) μ ∧
    (1 / 4 : ℝ) * ∑ t : ι, (spinNumberDecomp N).sectorSpectralRange
        (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) (hsq_bd t) μ ≤
      (1 / 4 : ℝ) * ∑ t : ι,
        ((spinNumberDecomp N).sectorFermionicSeminorm
          (dfMajoranaLeaf α U t) (hleaf_bd t) μ) ^ 2 := by
  intro hbd hleaf_bd hsq_bd
  have := (spinNumberDecomp N).complete μ
  have := (spinNumberDecomp N).nontrivial μ
  have hleaf_sa : ∀ t : ι, IsSelfAdjoint (dfMajoranaLeaf α U t) :=
    fun t ↦ isSelfAdjoint_dfMajoranaLeaf α U t
  have hsq_sa : ∀ t : ι, IsSelfAdjoint (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) := fun t ↦ by
    rw [isSelfAdjoint_iff]
    change star (dfMajoranaLeaf α U t * dfMajoranaLeaf α U t) = _
    rw [star_mul, (hleaf_sa t).star_eq]
    rfl
  have hsum_bd : (spinNumberDecomp N).IsBlockDiagonal
      (∑ t : ι, dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) :=
    (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun t _ ↦ hsq_bd t
  have hsum_sa : IsSelfAdjoint (∑ t : ι, dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) :=
    isSelfAdjoint_sum Finset.univ fun t _ ↦ hsq_sa t
  have hscale :
      (spinNumberDecomp N).sectorSpectralRange (majoranaTwoBody (dfTensor α U)) hbd μ =
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (∑ t : ι, dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) hsum_bd μ := by
    have hblk : (spinNumberDecomp N).sectorBlock (majoranaTwoBody (dfTensor α U)) hbd μ =
        ((1 / 2 : ℝ) : ℂ) • (spinNumberDecomp N).sectorBlock
          (∑ t : ι, dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) hsum_bd μ := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      rw [SymmetryDecomposition.coe_sectorBlock_apply, smul_apply,
        SetLike.val_smul, SymmetryDecomposition.coe_sectorBlock_apply, majoranaTwoBody_dfTensor]
      simp
    rw [SymmetryDecomposition.sectorSpectralRange_eq, SymmetryDecomposition.sectorSpectralMax_eq,
      SymmetryDecomposition.sectorSpectralMin_eq, SymmetryDecomposition.sectorSpectralRange_eq,
      SymmetryDecomposition.sectorSpectralMax_eq, SymmetryDecomposition.sectorSpectralMin_eq, hblk,
      spectralMax_smul_of_nonneg ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hsum_sa hsum_bd μ)
        (by norm_num),
      spectralMin_smul_of_nonneg ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hsum_sa hsum_bd μ)
        (by norm_num)]
    ring
  constructor
  · rw [hscale]
    have hincoh := (spinNumberDecomp N).incoherent_symmetry_sector_bound Finset.univ
      (fun t ↦ dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t)
      (fun t _ ↦ hsq_sa t) (fun t _ ↦ hsq_bd t) μ
    rw [Finset.sum_attach Finset.univ (fun t ↦ (1 / 2 : ℝ) *
      (spinNumberDecomp N).sectorSpectralRange
        (dfMajoranaLeaf α U t ∘L dfMajoranaLeaf α U t) (hsq_bd t) μ),
      ← Finset.mul_sum] at hincoh
    linarith
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num)
    have hsq := (spinNumberDecomp N).sectorSpectralRange_sq_le_sq_seminorm
      (hleaf_sa t) (hleaf_bd t) μ
    exact hsq.1.trans_eq hsq.2

/-- **Traceless Majorana Two-Body `η²` Scaling Bound (`main.tex:503`, Eq. (A.20))**:
when every double-factorization leaf is traceless (`∑_k α^t_k = 0`),
`(1/2) Δ_μ(H_2body) ≤ (1/4) (∑_t (max_k |α^t_k|)²) (η_α + η_β)²`. -/
theorem half_sectorSpectralRange_majoranaTwoBody_eta_sq_of_trace_zero (α : ι → Fin N → ℝ)
    {U : ι → Matrix (Fin N) (Fin N) ℝ} (hUtU : ∀ t : ι, (U t)ᵀ * U t = 1)
    (htr : ∀ t : ι, ∑ k : Fin N, α t k = 0) (ηα ηβ : Fin (N + 1)) :
    let hbd := isBlockDiagonal_majoranaTwoBody (dfTensor_symm_pq α U)
      (dfTensor_symm_rs α U) (dfTensor_symm_pair α U)
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (majoranaTwoBody (dfTensor α U)) hbd (ηα, ηβ) ≤
      (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t)) ^ 2) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
  intro hbd
  have hmain := half_sectorSpectralRange_majoranaTwoBody_le α U (ηα, ηβ)
  have h1 := hmain.1.trans hmain.2
  have hleaf_bound : ∀ t : ι,
      ((spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ)) ^ 2 ≤
      (maxAbsFin (α t)) ^ 2 * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
    intro t
    obtain ⟨hmono, hU'tU', hL_eq, hmax_eq, hsum_eq⟩ := dfLeafMatrix_sorted_eq α t (hUtU t)
    have hL_tr : (dfLeafMatrix α U t).trace = 0 := by
      rw [hL_eq, Matrix.trace_mul_cycle, hU'tU', Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [hsum_eq, htr t]
    have hsemi : (spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ) ≤
        maxAbsFin (α t) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
      have h := sectorFermionicSeminorm_majoranaOneBody_le_of_trace_zero hmono hU'tU'
        hL_eq hL_tr ηα ηβ
      dsimp only at h
      rw [hmax_eq] at h
      simpa only [dfMajoranaLeaf_eq] using h
    have hnn : 0 ≤ (spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ) := by
      rw [SymmetryDecomposition.sectorFermionicSeminorm_eq]; exact norm_nonneg _
    have hsq : ((spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ)) ^ 2 ≤
        (maxAbsFin (α t) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hnn hsemi 2
    simpa [mul_pow] using hsq
  calc (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
          (majoranaTwoBody (dfTensor α U)) hbd (ηα, ηβ)
      ≤ (1 / 4 : ℝ) * ∑ t : ι,
          ((spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
            (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ)) ^ 2 := h1
    _ ≤ (1 / 4 : ℝ) * ∑ t : ι, (maxAbsFin (α t)) ^ 2 * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hleaf_bound t) (by norm_num)
    _ = (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t)) ^ 2) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, mul_assoc]

/-- **General Majorana Two-Body `η²` Scaling Bound (`main.tex:503`)**: for any double-factorized
`g` (no trace assumption) and any nonempty-particle sector `1 ≤ η_α + η_β`,
`(1/2) Δ_μ(H_2body) ≤ (1/4) (∑_t (max_k |α^t_k| + |∑_k α^t_k|)²) (η_α + η_β)²`. -/
theorem half_sectorSpectralRange_majoranaTwoBody_eta_sq (α : ι → Fin N → ℝ)
    {U : ι → Matrix (Fin N) (Fin N) ℝ} (hUtU : ∀ t : ι, (U t)ᵀ * U t = 1)
    {ηα ηβ : Fin (N + 1)} (hη : 1 ≤ ηα.1 + ηβ.1) :
    let hbd := isBlockDiagonal_majoranaTwoBody (dfTensor_symm_pq α U)
      (dfTensor_symm_rs α U) (dfTensor_symm_pair α U)
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (majoranaTwoBody (dfTensor α U)) hbd (ηα, ηβ) ≤
      (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t) + |∑ k : Fin N, α t k|) ^ 2) *
        ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
  intro hbd
  have hmain := half_sectorSpectralRange_majoranaTwoBody_le α U (ηα, ηβ)
  have h1 := hmain.1.trans hmain.2
  have hηR : (1 : ℝ) ≤ (ηα.1 : ℝ) + (ηβ.1 : ℝ) := by exact_mod_cast hη
  have hleaf_bound : ∀ t : ι,
      ((spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ)) ^ 2 ≤
      (maxAbsFin (α t) + |∑ k : Fin N, α t k|) ^ 2 * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
    intro t
    obtain ⟨hmono, hU'tU', hL_eq, hmax_eq, hsum_eq⟩ := dfLeafMatrix_sorted_eq α t (hUtU t)
    have hL_tr : (dfLeafMatrix α U t).trace = ∑ k : Fin N, α t k := by
      rw [hL_eq, Matrix.trace_mul_cycle, hU'tU', Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      exact hsum_eq
    have hsemi : (spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ) ≤
        maxAbsFin (α t) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) + |∑ k : Fin N, α t k| := by
      have h := sectorFermionicSeminorm_majoranaOneBody_le_add_trace hmono hU'tU' hL_eq ηα ηβ
      dsimp only at h
      rw [hmax_eq, hL_tr] at h
      simpa only [dfMajoranaLeaf_eq] using h
    have hsemi' : (spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ) ≤
        (maxAbsFin (α t) + |∑ k : Fin N, α t k|) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
      have htr_le : |∑ k : Fin N, α t k| ≤ |∑ k : Fin N, α t k| * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) :=
        le_mul_of_one_le_right (abs_nonneg _) hηR
      linarith
    have hnn : 0 ≤ (spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
        (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ) := by
      rw [SymmetryDecomposition.sectorFermionicSeminorm_eq]; exact norm_nonneg _
    have hsq := pow_le_pow_left₀ hnn hsemi' 2
    simpa [mul_pow] using hsq
  calc (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
          (majoranaTwoBody (dfTensor α U)) hbd (ηα, ηβ)
      ≤ (1 / 4 : ℝ) * ∑ t : ι,
          ((spinNumberDecomp N).sectorFermionicSeminorm (dfMajoranaLeaf α U t)
            (isBlockDiagonal_dfMajoranaLeaf α U t) (ηα, ηβ)) ^ 2 := h1
    _ ≤ (1 / 4 : ℝ) * ∑ t : ι,
          (maxAbsFin (α t) + |∑ k : Fin N, α t k|) ^ 2 * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hleaf_bound t) (by norm_num)
    _ = (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t) + |∑ k : Fin N, α t k|) ^ 2) *
          ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, mul_assoc]

/-- **Unconditional `O(η²)` Scaling Bound for Double-Factorized Electronic Structure Hamiltonians
(`main.tex:260, 503`)**: for ANY real symmetric `h`, ANY double-factorized `g = dfTensor α U`
with orthogonal `U t`, and ANY sector `(η_α, η_β)` (including `η = 0`, with no trace assumption),
`(1/2) Δ_μ(Ĥ) ≤ M_1 η + (1/4) (∑_t (max_k |α^t_k|)²) η²`, where
`M_1 = max|eig(h + dfExchangeShift)|` depends only on the orbitals and integrals, not on `η`. -/
theorem electronicHamiltonian_df_eta_sq_scaling {h : Matrix (Fin N) (Fin N) ℝ} (hh : h.IsSymm)
    (α : ι → Fin N → ℝ) {U : ι → Matrix (Fin N) (Fin N) ℝ}
    (hUtU : ∀ t : ι, (U t)ᵀ * U t = 1) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ηα ηβ : Fin (N + 1),
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
          (electronicHamiltonian h (dfTensor α U))
          (isBlockDiagonal_electronicHamiltonian h (dfTensor α U)) (ηα, ηβ) ≤
        M₁ * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) +
        (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t)) ^ 2) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
  let h' : Matrix (Fin N) (Fin N) ℝ := h + dfExchangeShift α U
  have hh' : h'.IsSymm := hh.add (isSymm_dfExchangeShift α U)
  obtain ⟨lam', U', hmono', hU'tU', _, hh'_eq⟩ := exists_sorted_eigendecomposition hh'
  refine ⟨maxAbsFin lam', maxAbsFin_nonneg lam', fun ηα ηβ ↦ ?_⟩
  have := (spinNumberDecomp N).complete (ηα, ηβ)
  have := (spinNumberDecomp N).nontrivial (ηα, ηβ)
  have hH_decomp : electronicHamiltonian h (dfTensor α U) =
      electronicOneBody h' +
        (1 / 2 : ℂ) • ∑ t : ι, (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) := by
    rw [electronicHamiltonian_eq, electronicTwoBody_dfTensor]
    have hadd : electronicOneBody h' = electronicOneBody h +
        electronicOneBody (dfExchangeShift α U) := by
      rw [electronicOneBody_eq, electronicOneBody_eq, electronicOneBody_eq,
        oneBodyOp_eq, oneBodyOp_eq, oneBodyOp_eq]
      simp only [h', Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add, add_smul,
        Finset.sum_add_distrib]
    rw [hadd]; abel
  have h1sa : IsSelfAdjoint (electronicOneBody h') := isSelfAdjoint_electronicOneBody hh'
  have h1bd : (spinNumberDecomp N).IsBlockDiagonal (electronicOneBody h') := by
    rw [electronicOneBody_eq, oneBodyOp_eq]
    exact (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
        (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
  have hleaf_sa : ∀ t : ι, IsSelfAdjoint (dfElectronicLeaf α U t) :=
    fun t ↦ isSelfAdjoint_electronicOneBody (isSymm_dfLeafMatrix α U t)
  have hleaf_bd : ∀ t : ι, (spinNumberDecomp N).IsBlockDiagonal (dfElectronicLeaf α U t) := by
    intro t
    unfold dfElectronicLeaf
    rw [electronicOneBody_eq, oneBodyOp_eq]
    exact (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
        (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
  have hsq_sa : ∀ t : ι, IsSelfAdjoint (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) := by
    intro t
    rw [isSelfAdjoint_iff]
    change star (dfElectronicLeaf α U t * dfElectronicLeaf α U t) = _
    rw [star_mul, (hleaf_sa t).star_eq]
    rfl
  have hsq_bd : ∀ t : ι, (spinNumberDecomp N).IsBlockDiagonal
      (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) :=
    fun t ↦ (spinNumberDecomp N).isBlockDiagonal_comp (hleaf_bd t) (hleaf_bd t)
  have hsum_sa : IsSelfAdjoint (∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) :=
    isSelfAdjoint_sum Finset.univ fun t _ ↦ hsq_sa t
  have hsum_bd : (spinNumberDecomp N).IsBlockDiagonal
      (∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) :=
    (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun t _ ↦ hsq_bd t
  have h2sa : IsSelfAdjoint
      ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) := by
    rw [isSelfAdjoint_iff, star_smul, hsum_sa.star_eq]; simp
  have h2bd : (spinNumberDecomp N).IsBlockDiagonal
      ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) :=
    (spinNumberDecomp N).isBlockDiagonal_smul _ hsum_bd
  have hsplit :
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (electronicHamiltonian h (dfTensor α U))
        (isBlockDiagonal_electronicHamiltonian h (dfTensor α U)) (ηα, ηβ) ≤
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (electronicOneBody h') h1bd (ηα, ηβ) +
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t)
        h2bd (ηα, ηβ) := by
    let A : Fin 2 → FockSpace N →L[ℂ] FockSpace N :=
      ![electronicOneBody h',
        (1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t]
    have hAsa : ∀ i : Fin 2, IsSelfAdjoint (A i) := fun i ↦ by fin_cases i <;> assumption
    have hAbd : ∀ i : Fin 2, (spinNumberDecomp N).IsBlockDiagonal (A i) := fun i ↦ by
      fin_cases i <;> assumption
    have hincoh := (spinNumberDecomp N).incoherent_symmetry_sector_bound Finset.univ
      A (fun i _ ↦ hAsa i) (fun i _ ↦ hAbd i) (ηα, ηβ)
    rw [Finset.sum_attach Finset.univ (fun i ↦ (1 / 2 : ℝ) *
      (spinNumberDecomp N).sectorSpectralRange (A i) (hAbd i) (ηα, ηβ))] at hincoh
    have hsum_eq : ∑ i : Fin 2, A i = electronicHamiltonian h (dfTensor α U) := by
      rw [Fin.sum_univ_two, hH_decomp]; rfl
    simpa only [hsum_eq, A, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hincoh
  have h1_bound :
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (electronicOneBody h') h1bd (ηα, ηβ) ≤
      maxAbsFin lam' * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) :=
    ((spinNumberDecomp N).half_sectorSpectralRange_le_seminorm h1sa h1bd (ηα, ηβ)).trans
      (sectorFermionicSeminorm_electronicOneBody_le hmono' hU'tU' hh'_eq ηα ηβ)
  have h2_scale :
      (spinNumberDecomp N).sectorSpectralRange
        ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) h2bd (ηα, ηβ) =
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) hsum_bd (ηα, ηβ) := by
    have hblk : (spinNumberDecomp N).sectorBlock
        ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) h2bd (ηα, ηβ) =
        ((1 / 2 : ℝ) : ℂ) • (spinNumberDecomp N).sectorBlock
          (∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) hsum_bd (ηα, ηβ) := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      simp [SymmetryDecomposition.coe_sectorBlock_apply]
    rw [SymmetryDecomposition.sectorSpectralRange_eq, SymmetryDecomposition.sectorSpectralMax_eq,
      SymmetryDecomposition.sectorSpectralMin_eq, SymmetryDecomposition.sectorSpectralRange_eq,
      SymmetryDecomposition.sectorSpectralMax_eq, SymmetryDecomposition.sectorSpectralMin_eq, hblk,
      spectralMax_smul_of_nonneg ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hsum_sa hsum_bd _)
        (by norm_num),
      spectralMin_smul_of_nonneg ((spinNumberDecomp N).isSelfAdjoint_sectorBlock hsum_sa hsum_bd _)
        (by norm_num)]
    ring
  have h2_bound :
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        ((1 / 2 : ℂ) • ∑ t : ι, dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) h2bd (ηα, ηβ) ≤
      (1 / 4 : ℝ) * (∑ t : ι, (maxAbsFin (α t)) ^ 2) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
    rw [h2_scale]
    have hincoh := (spinNumberDecomp N).incoherent_symmetry_sector_bound Finset.univ
      (fun t ↦ dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t)
      (fun t _ ↦ hsq_sa t) (fun t _ ↦ hsq_bd t) (ηα, ηβ)
    rw [Finset.sum_attach Finset.univ (fun t ↦ (1 / 2 : ℝ) *
      (spinNumberDecomp N).sectorSpectralRange
        (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) (hsq_bd t) (ηα, ηβ)),
      ← Finset.mul_sum] at hincoh
    have hsq_le : ∑ t : ι, (spinNumberDecomp N).sectorSpectralRange
          (dfElectronicLeaf α U t ∘L dfElectronicLeaf α U t) (hsq_bd t) (ηα, ηβ) ≤
        ∑ t : ι, (maxAbsFin (α t)) ^ 2 * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have h1 := (spinNumberDecomp N).sectorSpectralRange_sq_le_sq_seminorm
        (hleaf_sa t) (hleaf_bd t) (ηα, ηβ)
      obtain ⟨hmono, hU''t, hL_eq, hmax_eq, _⟩ := dfLeafMatrix_sorted_eq α t (hUtU t)
      have hsemi : (spinNumberDecomp N).sectorFermionicSeminorm
          (dfElectronicLeaf α U t) (hleaf_bd t) (ηα, ηβ) ≤
          maxAbsFin (α t) * ((ηα.1 : ℝ) + (ηβ.1 : ℝ)) := by
        have h := sectorFermionicSeminorm_electronicOneBody_le hmono hU''t hL_eq ηα ηβ
        dsimp only at h
        rw [hmax_eq] at h
        simpa only [dfElectronicLeaf_eq] using h
      have hnn : 0 ≤ (spinNumberDecomp N).sectorFermionicSeminorm
          (dfElectronicLeaf α U t) (hleaf_bd t) (ηα, ηβ) := by
        rw [SymmetryDecomposition.sectorFermionicSeminorm_eq]; exact norm_nonneg _
      have hpow := pow_le_pow_left₀ hnn hsemi 2
      rw [mul_pow] at hpow
      exact (h1.1.trans_eq h1.2).trans hpow
    rw [← Finset.sum_mul] at hsq_le
    linarith
  linarith

end TwoBodyScalingBounds

section PhysicalWitness

/-- Concrete non-degenerate `N = 2` minimal-basis electronic structure witness (two spatial
orbitals, singlet closed-shell sector `(η_α, η_β) = (1, 1)`), jointly verifying:
1. Hermiticity and `(η_α, η_β)` block-diagonality of `electronicHamiltonian h g`,
2. Exact Majorana decomposition (Eq. (A.3)),
3. Exact closed-shell singlet spin expectation `⟨Φ|Ŝ²|Φ⟩ = 0` (Eq. (29)),
4. Variational inequality `Δ_(1,1)^(HF) ≤ Δ_(1,1)^(FCI)` (Eq. (22)),
5. Strict non-degeneracy: `4 ≤ Δ_(1,1)(Ĥ)` (`0 < (1/2) Δ_(1,1)(Ĥ)`). -/
theorem minimal_h2_model_witness :
    let h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 1]
    let α : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    let U : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let g := dfTensor α U
    let μ : Fin 3 × Fin 3 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    IsSelfAdjoint (electronicHamiltonian h g) ∧
    (spinNumberDecomp 2).IsBlockDiagonal (electronicHamiltonian h g) ∧
    electronicHamiltonian h g =
      (coreEnergy 0 h g : ℂ) • (1 : FockSpace 2 →L[ℂ] FockSpace 2) +
        majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g ∧
    ⟪orbitalRotation (0 : Matrix (Fin 2) (Fin 2) ℂ) (slaterDet 2 μ.1 μ.2),
      spinSqOp 2 (orbitalRotation (0 : Matrix (Fin 2) (Fin 2) ℂ) (slaterDet 2 μ.1 μ.2))⟫_ℂ = 0 ∧
    hfSpectralRange h g μ.1 μ.2 ≤
      (spinNumberDecomp 2).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ ∧
    4 ≤ (spinNumberDecomp 2).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ := by
  intro h α U g μ
  have hh : h.IsSymm := Matrix.isSymm_diagonal _
  have hgpq := dfTensor_symm_pq α U
  have hgrs := dfTensor_symm_rs α U
  have hgpair := dfTensor_symm_pair α U
  have hgherm := dfTensor_symm_herm α U
  have hsa := isSelfAdjoint_electronicHamiltonian hh hgherm
  have hbd := isBlockDiagonal_electronicHamiltonian h g
  refine ⟨hsa, hbd, ?_, ?_, hfSpectralRange_le_fci hh hgherm hgpair μ.1 μ.2, ?_⟩
  · have hm := electronicHamiltonian_eq_majorana 0 hh hgpq hgrs hgpair
    simpa using hm
  · have hspin := rohf_spinSq_expectation (N := 2) (K := 0) (by simp)
      (show μ.2 ≤ μ.1 from le_rfl)
    simpa [μ] using hspin
  · -- Compute exact energies on two orthonormal basis states in sector `(1, 1)`:
    -- `n_0`: both electrons in orbital 0 (energy = `-1`), `n_1`: both in orbital 1 (energy = `+3`).
    let n₀ : FockConfig 2 := slaterConfig 2 μ.1 μ.2
    let n₁ : FockConfig 2 := fun ⟨p, _⟩ ↦ decide (p.1 = 1)
    have hn₀_mem : fockBasis n₀ ∈ (spinNumberDecomp 2).sector μ := by
      rw [spinNumberDecomp_sector, ← slaterDet_eq]
      exact slaterDet_mem_spinNumberSector μ.1 μ.2
    have hn₁_mem : fockBasis n₁ ∈ (spinNumberDecomp 2).sector μ := by
      rw [spinNumberDecomp_sector]
      refine fockBasis_mem_spinNumberSector n₁ μ ?_ ?_
      · rw [alphaCount_eq]; decide
      · rw [betaCount_eq]; decide
    have hE_diag : ∀ n : FockConfig 2,
        electronicHamiltonian h g (fockBasis n) =
          (((if n (0, Spin.alpha) = true then (-1 : ℝ) else 0) +
            (if n (1, Spin.alpha) = true then (1 : ℝ) else 0) +
            (if n (0, Spin.beta) = true then (-1 : ℝ) else 0) +
            (if n (1, Spin.beta) = true then (1 : ℝ) else 0) +
            (1 / 2 : ℝ) *
              (((if n (0, Spin.alpha) = true then (1 : ℝ) else 0) +
                (if n (0, Spin.beta) = true then (1 : ℝ) else 0) -
                (if n (1, Spin.alpha) = true then (1 : ℝ) else 0) -
                (if n (1, Spin.beta) = true then (1 : ℝ) else 0)) ^ 2 -
               ((if n (0, Spin.alpha) = true then (1 : ℝ) else 0) +
                (if n (0, Spin.beta) = true then (1 : ℝ) else 0) +
                (if n (1, Spin.alpha) = true then (1 : ℝ) else 0) +
                (if n (1, Spin.beta) = true then (1 : ℝ) else 0))) : ℝ) : ℂ) •
          fockBasis n := by
      intro n
      have hdecomp : electronicHamiltonian h g =
          electronicOneBody (h + dfExchangeShift α U) +
          (1 / 2 : ℂ) • (dfElectronicLeaf α U 0 ∘L dfElectronicLeaf α U 0) := by
        rw [electronicHamiltonian_eq, electronicTwoBody_dfTensor, Fin.sum_univ_one]
        have hadd : electronicOneBody (h + dfExchangeShift α U) =
            electronicOneBody h + electronicOneBody (dfExchangeShift α U) := by
          rw [electronicOneBody_eq, electronicOneBody_eq, electronicOneBody_eq,
            oneBodyOp_eq, oneBodyOp_eq, oneBodyOp_eq]
          simp only [Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add, add_smul,
            Finset.sum_add_distrib]
        rw [hadd]; abel
      have hsh : dfExchangeShift α U = Matrix.diagonal ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [dfExchangeShift, dfTensor, α, U, Matrix.diagonal, Fin.sum_univ_two]
      have hsum_mat : h + dfExchangeShift α U =
          Matrix.diagonal ![-(3 / 2 : ℝ), (1 / 2 : ℝ)] := by
        rw [hsh]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [h, Matrix.diagonal] <;> norm_num
      have hleaf_mat : dfLeafMatrix α U 0 = Matrix.diagonal ![(1 : ℝ), -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [dfLeafMatrix, α, U, Matrix.diagonal]
      rw [hdecomp]
      change electronicOneBody (h + dfExchangeShift α U) (fockBasis n) +
        (1 / 2 : ℂ) • (dfElectronicLeaf α U 0 (dfElectronicLeaf α U 0 (fockBasis n))) = _
      rw [hsum_mat, diagElectronicOneBody_fockBasis]
      unfold dfElectronicLeaf
      rw [hleaf_mat, diagElectronicOneBody_fockBasis, map_smul, diagElectronicOneBody_fockBasis,
        smul_smul, smul_smul, ← add_smul]
      congr 1
      simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h0a : n (0, Spin.alpha) = true <;> by_cases h1a : n (1, Spin.alpha) = true <;>
        by_cases h0b : n (0, Spin.beta) = true <;> by_cases h1b : n (1, Spin.beta) = true <;>
        simp [h0a, h1a, h0b, h1b] <;> norm_num
    have hn₀_eval : electronicHamiltonian h g (fockBasis n₀) = ((-1 : ℝ) : ℂ) • fockBasis n₀ := by
      rw [hE_diag n₀]
      have h0a : n₀ (0, Spin.alpha) = true := by dsimp only [n₀]; rw [slaterConfig_alpha]; decide
      have h1a : n₀ (1, Spin.alpha) = false := by dsimp only [n₀]; rw [slaterConfig_alpha]; decide
      have h0b : n₀ (0, Spin.beta) = true := by dsimp only [n₀]; rw [slaterConfig_beta]; decide
      have h1b : n₀ (1, Spin.beta) = false := by dsimp only [n₀]; rw [slaterConfig_beta]; decide
      simp [h0a, h1a, h0b, h1b]; norm_num
    have hn₁_eval : electronicHamiltonian h g (fockBasis n₁) = ((3 : ℝ) : ℂ) • fockBasis n₁ := by
      rw [hE_diag n₁]
      have h0a : n₁ (0, Spin.alpha) = false := by decide
      have h1a : n₁ (1, Spin.alpha) = true := by decide
      have h0b : n₁ (0, Spin.beta) = false := by decide
      have h1b : n₁ (1, Spin.beta) = true := by decide
      simp [h0a, h1a, h0b, h1b]; norm_num
    have := (spinNumberDecomp 2).complete μ
    have := (spinNumberDecomp 2).nontrivial μ
    have hblk_sa := (spinNumberDecomp 2).isSelfAdjoint_sectorBlock hsa hbd μ
    let x₀ : (spinNumberDecomp 2).sector μ := ⟨fockBasis n₀, hn₀_mem⟩
    let x₁ : (spinNumberDecomp 2).sector μ := ⟨fockBasis n₁, hn₁_mem⟩
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hv : fockBasis n₀ = 0 := congrArg Subtype.val h0
      have hn := norm_fockBasis n₀; rw [hv, norm_zero] at hn; norm_num at hn
    have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
      have hv : fockBasis n₁ = 0 := congrArg Subtype.val h0
      have hn := norm_fockBasis n₁; rw [hv, norm_zero] at hn; norm_num at hn
    have hray₀ :
        ((spinNumberDecomp 2).sectorBlock (electronicHamiltonian h g) hbd μ).rayleighQuotient
          x₀ = -1 := by
      unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
      rw [Submodule.coe_inner, SymmetryDecomposition.coe_sectorBlock_apply]
      change RCLike.re ⟪electronicHamiltonian h g (fockBasis n₀), fockBasis n₀⟫_ℂ /
        ‖fockBasis n₀‖ ^ 2 = -1
      rw [hn₀_eval, inner_smul_left, inner_fockBasis, norm_fockBasis]
      simp
    have hray₁ :
        ((spinNumberDecomp 2).sectorBlock (electronicHamiltonian h g) hbd μ).rayleighQuotient
          x₁ = 3 := by
      unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
      rw [Submodule.coe_inner, SymmetryDecomposition.coe_sectorBlock_apply]
      change RCLike.re ⟪electronicHamiltonian h g (fockBasis n₁), fockBasis n₁⟫_ℂ /
        ‖fockBasis n₁‖ ^ 2 = 3
      rw [hn₁_eval, inner_smul_left, inner_fockBasis, norm_fockBasis]
      simp
    have hlo := spectralMin_le_rayleighQuotient hblk_sa hx₀_ne
    have hhi := rayleighQuotient_le_spectralMax hblk_sa hx₁_ne
    rw [hray₀] at hlo
    rw [hray₁] at hhi
    rw [SymmetryDecomposition.sectorSpectralRange_eq, SymmetryDecomposition.sectorSpectralMax_eq,
      SymmetryDecomposition.sectorSpectralMin_eq]
    linarith

end PhysicalWitness

end Papers.arxiv_2403_04737

end
