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

public import Papers.arxiv_2403_04737.ElectronicHamiltonian

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Majorana Representation and Givens One-Body Diagonalization (Appendix A.2)

This module formalizes Appendix A.2 (`main.tex:427-458`, Eqs. (A.3)–(A.10)) of Cortes et al.,
arXiv:2403.04737:

1. Exact Majorana decomposition `Ĥ + E_nuc • 1 = E_o • 1 + H_1body + H_2body` (Eqs. (A.3)–(A.7))
   and incoherent spectral bounds `(1/2) Δ(Ĥ) ≤ (1/2) Δ(H_1body) + (1/2) Δ(H_2body)` both globally
   and in every `(η_α, η_β)` symmetry sector (Eq. (A.8)).
2. Ascending eigendecomposition `κ = U diag(λ) Uᵀ` (Eq. (A.9)) and exact Givens orbital-rotation
   diagonalization of `H_1body` (Eq. (A.10)).

## Main definitions

- `Papers.arxiv_2403_04737.coreEnergy`, `dressedOneBody`, `majoranaOneBody`, `majoranaTwoBody`:
  Majorana representation of the electronic structure Hamiltonian (`main.tex:430-442`).
- `Papers.arxiv_2403_04737.diagMajoranaOneBody`: diagonal Majorana one-body operator.

## Main results

- `Papers.arxiv_2403_04737.electronicHamiltonian_eq_majorana`: exact Eq. (A.3).
- `Papers.arxiv_2403_04737.incoherent_majorana_spectral_bound` and
  `incoherent_majorana_sector_bound`: global and sector Eq. (A.8).
- `Papers.arxiv_2403_04737.exists_sorted_eigendecomposition` and
  `exists_givens_diagonalization_majoranaOneBody`: Eqs. (A.9)–(A.10).
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace Matrix

variable {N : ℕ}

section MajoranaDecomposition

/-- Core energy shift `E_o = E_nuc + ∑_p h_{pp} + (1/2) ∑_{p,r} g_{pprr} - (1/2) ∑_{p,r} g_{prrp}`
(`main.tex:439`, Eq. (A.6)). -/
noncomputable def coreEnergy (eNuc : ℝ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) : ℝ :=
  eNuc + (∑ p : Fin N, h p p) +
    (1 / 2 : ℝ) * (∑ p : Fin N, ∑ r : Fin N, g p p r r) -
    (1 / 2 : ℝ) * (∑ p : Fin N, ∑ r : Fin N, g p r r p)

/-- Dressed one-electron integral matrix `κ_{pq} = h_{pq} - (1/2) ∑_r g_{prrq} + ∑_r g_{pqrr}`
(`main.tex:440`, Eq. (A.7)). -/
noncomputable def dressedOneBody (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦
    h p q - (1 / 2 : ℝ) * (∑ r : Fin N, g p r r q) + ∑ r : Fin N, g p q r r

/-- Majorana one-body Hamiltonian `H_1body = (i / 2) ∑_{p,q,σ} κ_{pq} γ̂_{pσ,0} γ̂_{qσ,1}`
(`main.tex:434`, Eq. (A.4)). -/
noncomputable def majoranaOneBody (κ : Matrix (Fin N) (Fin N) ℝ) :
    FockSpace N →L[ℂ] FockSpace N :=
  (Complex.I / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ σ : Spin,
    (κ p q : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ))

lemma majoranaOneBody_eq (κ : Matrix (Fin N) (Fin N) ℝ) :
    majoranaOneBody κ = (Complex.I / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ σ : Spin,
      (κ p q : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ)) := by rfl

/-- Majorana two-body Hamiltonian
`H_2body = -(1 / 8) ∑_{p,q,r,s,σ,τ} g_{pqrs} γ̂_{pσ,0} γ̂_{qσ,1} γ̂_{rτ,0} γ̂_{sτ,1}`
(`main.tex:435`, Eq. (A.5)). -/
noncomputable def majoranaTwoBody (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    FockSpace N →L[ℂ] FockSpace N :=
  -(1 / 8 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
    ∑ σ : Spin, ∑ τ : Spin,
      (g p q r s : ℂ) •
        (majorana0 (p, σ) ∘L majorana1 (q, σ) ∘L majorana0 (r, τ) ∘L majorana1 (s, τ))

lemma majoranaTwoBody_eq (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    majoranaTwoBody g = -(1 / 8 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      ∑ σ : Spin, ∑ τ : Spin, (g p q r s : ℂ) •
        (majorana0 (p, σ) ∘L majorana1 (q, σ) ∘L majorana0 (r, τ) ∘L majorana1 (s, τ)) := by rfl

/-- Symmetrized Majorana bilinear identity:
`(i/2)(γ̂_{pσ,0} γ̂_{qσ,1} + γ̂_{qσ,0} γ̂_{pσ,1}) = â†_{pσ} â_{qσ} + â†_{qσ} â_{pσ} - δ_{pq} 1`. -/
private lemma majorana_pair_symm (p q : Fin N) (σ : Spin) :
    (Complex.I / 2 : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ)) +
      (Complex.I / 2 : ℂ) • (majorana0 (q, σ) ∘L majorana1 (p, σ)) =
      create (p, σ) ∘L annihilate (q, σ) + create (q, σ) ∘L annihilate (p, σ) -
        if p = q then (1 : FockSpace N →L[ℂ] FockSpace N) else 0 := by
  rw [majorana_pair_eq (p, σ) (q, σ), majorana_pair_eq (q, σ) (p, σ), ← smul_add]
  have ha := annihilate_anticomm (p, σ) (q, σ)
  have hc := create_anticomm (p, σ) (q, σ)
  have hdelta : (if (p, σ) = (q, σ) then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) =
      if p = q then 1 else 0 := by simp
  have hdelta' : (if (q, σ) = (p, σ) then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) =
      if p = q then 1 else 0 := by simp [eq_comm]
  rw [hdelta, hdelta']
  have hsum :
      (create (p, σ) ∘L annihilate (q, σ) + create (q, σ) ∘L annihilate (p, σ) -
          (if p = q then 1 else 0) + annihilate (p, σ) ∘L annihilate (q, σ) -
          create (p, σ) ∘L create (q, σ)) +
      (create (q, σ) ∘L annihilate (p, σ) + create (p, σ) ∘L annihilate (q, σ) -
          (if p = q then 1 else 0) + annihilate (q, σ) ∘L annihilate (p, σ) -
          create (q, σ) ∘L create (p, σ)) =
      (2 : ℂ) • (create (p, σ) ∘L annihilate (q, σ) + create (q, σ) ∘L annihilate (p, σ) -
          if p = q then 1 else 0) +
        (annihilate (p, σ) ∘L annihilate (q, σ) + annihilate (q, σ) ∘L annihilate (p, σ)) -
        (create (p, σ) ∘L create (q, σ) + create (q, σ) ∘L create (p, σ)) := by
    rw [two_smul]
    abel
  rw [hsum, ha, hc, add_zero, sub_zero, smul_smul]
  norm_num

/-- For any symmetric real matrix `κ`, the Majorana one-body operator equals the normal-ordered
one-body operator minus `(Tr κ) • 1`. -/
theorem majoranaOneBody_eq_electronicOneBody_sub_trace {κ : Matrix (Fin N) (Fin N) ℝ}
    (hκ : κ.IsSymm) :
    majoranaOneBody κ =
      electronicOneBody κ - (κ.trace : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
  unfold majoranaOneBody
  let B : Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N := fun p q ↦
    ∑ σ : Spin, (Complex.I / 2 : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ))
  have hB_symm : ∀ p q : Fin N,
      B p q + B q p = excitation p q + excitation q p -
        (2 : ℂ) • (if p = q then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) := by
    intro p q
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    simp_rw [majorana_pair_symm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← excitation_eq_sum, ← excitation_eq_sum]
    congr 1
    rw [Spin.sum_univ, two_smul]
  have hL : (Complex.I / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ σ : Spin,
      (κ p q : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ)) =
      ∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B p q := by
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [B]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [hL]
  have hswap : (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B p q) =
      ∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B q p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hκ q) p
    simp only [Matrix.transpose_apply] at hpq
    rw [hpq]
  have h2 : (2 : ℂ) • (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B p q) =
      (2 : ℂ) • (electronicOneBody κ - (κ.trace : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N)) := by
    have hadd : (2 : ℂ) • (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B p q) =
        (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B p q) +
        (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • B q p) := by
      rw [two_smul, ← hswap]
    rw [hadd, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, hB_symm, smul_sub, smul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have he1 : (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • excitation p q) =
        electronicOneBody κ := by
      rw [electronicOneBody_eq, oneBodyOp_eq]; rfl
    have he2 : (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) • excitation q p) =
        electronicOneBody κ := by
      rw [Finset.sum_comm]
      rw [electronicOneBody_eq, oneBodyOp_eq]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq := congrFun (congrFun hκ q) p
      simp only [Matrix.transpose_apply] at hpq
      simp [hpq]
    have htr : (∑ p : Fin N, ∑ q : Fin N, (κ p q : ℂ) •
        ((2 : ℂ) • (if p = q then (1 : FockSpace N →L[ℂ] FockSpace N) else 0))) =
        (2 : ℂ) • ((κ.trace : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N)) := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [he1, he2, htr, ← two_smul ℂ (electronicOneBody κ)]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma isSelfAdjoint_majoranaOneBody {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κ.IsSymm) :
    IsSelfAdjoint (majoranaOneBody κ) := by
  rw [majoranaOneBody_eq_electronicOneBody_sub_trace hκ]
  exact isSelfAdjoint_sub_real_smul_one (isSelfAdjoint_electronicOneBody hκ) κ.trace

lemma isBlockDiagonal_majoranaOneBody {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κ.IsSymm) :
    (spinNumberDecomp N).IsBlockDiagonal (majoranaOneBody κ) := by
  rw [majoranaOneBody_eq_electronicOneBody_sub_trace hκ]
  refine (spinNumberDecomp N).isBlockDiagonal_sub ?_
    ((spinNumberDecomp N).isBlockDiagonal_smul _ (spinNumberDecomp N).isBlockDiagonal_one)
  rw [electronicOneBody_eq, oneBodyOp_eq]
  refine (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
    (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
      (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)

/-- Excitation-operator expansion of `majoranaTwoBody g` under standard real integral symmetries
`g_{pqrs} = g_{qprs} = g_{pqsr} = g_{rspq}`. -/
theorem majoranaTwoBody_eq_excitation {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    majoranaTwoBody g =
      (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (g p q r s : ℂ) • (excitation p q ∘L excitation r s) -
      (∑ p : Fin N, ∑ q : Fin N, ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q) +
      (((1 / 2 : ℝ) * ∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
        (1 : FockSpace N →L[ℂ] FockSpace N) := by
  let B : Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N := fun p q ↦
    ∑ σ : Spin, (Complex.I / 2 : ℂ) • (majorana0 (p, σ) ∘L majorana1 (q, σ))
  let E₀ : Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N := fun p q ↦
    excitation p q - if p = q then (1 : FockSpace N →L[ℂ] FockSpace N) else 0
  have hB_symm : ∀ p q : Fin N, B p q + B q p = E₀ p q + E₀ q p := by
    intro p q
    dsimp only [B, E₀]
    rw [← Finset.sum_add_distrib]
    simp_rw [majorana_pair_symm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← excitation_eq_sum, ← excitation_eq_sum, Spin.sum_univ]
    have hq : (if q = p then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) =
        if p = q then 1 else 0 := by simp [eq_comm]
    rw [hq]
    abel
  have hM_eq : majoranaTwoBody g =
      (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (g p q r s : ℂ) • (B p q ∘L B r s) := by
    unfold majoranaTwoBody
    have hcoeff : -(1 / 8 : ℂ) = (1 / 2 : ℂ) * ((Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ)) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc -(1 / 8 : ℂ) = (1 / 2 : ℂ) * (-1 / 4 : ℂ) := by ring
        _ = (1 / 2 : ℂ) * ((Complex.I * Complex.I) / 4) := by rw [hI]
        _ = _ := by ring
    rw [hcoeff, ← smul_smul]
    congr 1
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [B]
    change ∑ σ : Spin, ∑ τ : Spin, _ = (g p q r s : ℂ) •
      ((∑ σ : Spin, (Complex.I / 2 : ℂ) • (majorana0 (p, σ) * majorana1 (q, σ))) *
       (∑ τ : Spin, (Complex.I / 2 : ℂ) • (majorana0 (r, τ) * majorana1 (s, τ))))
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    change ((Complex.I / 2 * (Complex.I / 2)) * (g p q r s : ℂ)) •
      (majorana0 (p, σ) * (majorana1 (q, σ) * (majorana0 (r, τ) * majorana1 (s, τ)))) =
      ((g p q r s : ℂ) * (Complex.I / 2 * (Complex.I / 2))) •
      ((majorana0 (p, σ) * majorana1 (q, σ)) * (majorana0 (r, τ) * majorana1 (s, τ)))
    rw [mul_comm (g p q r s : ℂ), mul_assoc, mul_assoc]
  have hsym_pq : ∀ r s : Fin N,
      (∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (B p q ∘L B r s)) =
      ∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s) := by
    intro r s
    have h1 : (∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (B p q ∘L B r s)) =
        ∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (B q p ∘L B r s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hg_pq q p r s]
    have h2 : (∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s)) =
        ∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (E₀ q p ∘L B r s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hg_pq q p r s]
    have hdbl : (2 : ℂ) • (∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (B p q ∘L B r s)) =
        (2 : ℂ) • (∑ p : Fin N, ∑ q : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s)) := by
      rw [two_smul, two_smul]
      conv_lhs => arg 2; rw [h1]
      conv_rhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← smul_add, ← smul_add]
      congr 1
      change B p q * B r s + B q p * B r s = E₀ p q * B r s + E₀ q p * B r s
      rw [← add_mul, ← add_mul, hB_symm p q]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hdbl
  have hsym_rs : ∀ p q : Fin N,
      (∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s)) =
      ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L E₀ r s) := by
    intro p q
    have h1 : (∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s)) =
        ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B s r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hg_rs p q s r]
    have h2 : (∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L E₀ r s)) =
        ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L E₀ s r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hg_rs p q s r]
    have hdbl : (2 : ℂ) • (∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L B r s)) =
        (2 : ℂ) • (∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L E₀ r s)) := by
      rw [two_smul, two_smul]
      conv_lhs => arg 2; rw [h1]
      conv_rhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← smul_add, ← smul_add]
      congr 1
      change E₀ p q * B r s + E₀ p q * B s r = E₀ p q * E₀ r s + E₀ p q * E₀ s r
      rw [← mul_add, ← mul_add, hB_symm r s]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hdbl
  have hE0 :
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (B p q ∘L B r s)) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (E₀ p q ∘L E₀ r s) := by
    have hstep1 :
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) • (B p q ∘L B r s)) =
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          (g p q r s : ℂ) • (E₀ p q ∘L B r s) := by
      have hswap : ∀ (F : Fin N → Fin N → Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N),
          (∑ p, ∑ q, ∑ r, ∑ s, F p q r s) = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := fun F ↦ by
        calc (∑ p, ∑ q, ∑ r, ∑ s, F p q r s)
            = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
          _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap (fun p q r s ↦ (g p q r s : ℂ) • (B p q ∘L B r s)),
        hswap (fun p q r s ↦ (g p q r s : ℂ) • (E₀ p q ∘L B r s))]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hsym_pq r s
    rw [hstep1]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hsym_rs p q
  rw [hM_eq, hE0]
  have hexpand : ∀ p q r s : Fin N,
      (g p q r s : ℂ) • (E₀ p q ∘L E₀ r s) =
      (g p q r s : ℂ) • (excitation p q ∘L excitation r s) -
      (if r = s then (g p q r s : ℂ) • excitation p q else 0) -
      (if p = q then (g p q r s : ℂ) • excitation r s else 0) +
      (if p = q ∧ r = s then (g p q r s : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0) := by
    intro p q r s
    dsimp only [E₀]
    change (g p q r s : ℂ) • ((excitation p q - if p = q then 1 else 0) *
      (excitation r s - if r = s then 1 else 0)) =
      (g p q r s : ℂ) • (excitation p q * excitation r s) -
      (if r = s then (g p q r s : ℂ) • excitation p q else 0) -
      (if p = q then (g p q r s : ℂ) • excitation r s else 0) +
      (if p = q ∧ r = s then (g p q r s : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0)
    by_cases hpq : p = q <;> by_cases hrs : r = s <;>
      simp [hpq, hrs, sub_mul, mul_sub, smul_sub]
    abel
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  have h1 :
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        if r = s then (g p q r s : ℂ) • excitation p q else 0) =
      ∑ p : Fin N, ∑ q : Fin N, ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum,
      ← Finset.sum_smul]
  have h2 :
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        if p = q then (g p q r s : ℂ) • excitation r s else 0) =
      ∑ p : Fin N, ∑ q : Fin N, ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q := by
    have hswap : ∀ (F : Fin N → Fin N → Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N),
        (∑ p, ∑ q, ∑ r, ∑ s, F p q r s) = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := fun F ↦ by
      calc (∑ p, ∑ q, ∑ r, ∑ s, F p q r s)
          = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
        _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum,
      ← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ congrArg Complex.ofReal (hg_pair p p r s)
  have h3 :
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        if p = q ∧ r = s then (g p q r s : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0) =
      ((∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    have hinner : ∀ p : Fin N,
        (∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          if p = q ∧ r = s then (g p q r s : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0) =
        ∑ r : Fin N, (g p p r r : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := fun p ↦ by
      trans ∑ q : Fin N, if p = q then
          ∑ r : Fin N, ∑ s : Fin N,
            if r = s then (g p q r s : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0
        else 0
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hpq : p = q <;> simp [hpq]
      · simp
    simp_rw [hinner, ← Finset.sum_smul, Complex.ofReal_sum]
  rw [h1, h2, h3]
  have hsub2 : ∀ x : FockSpace N →L[ℂ] FockSpace N,
      (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := fun x ↦ by
    rw [← add_smul]; norm_num
  have hscal : (1 / 2 : ℂ) • (((∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
      (1 : FockSpace N →L[ℂ] FockSpace N)) =
      (((1 / 2 : ℝ) * ∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
        (1 : FockSpace N →L[ℂ] FockSpace N) := by
    rw [smul_smul]; push_cast; rfl
  rw [hscal]
  set A := (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      (g p q r s : ℂ) • (excitation p q ∘L excitation r s)
  set C := ∑ p : Fin N, ∑ q : Fin N, ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q
  set D := (((1 / 2 : ℝ) * ∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
      (1 : FockSpace N →L[ℂ] FockSpace N)
  calc A - (1 / 2 : ℂ) • C - (1 / 2 : ℂ) • C + D
      = A - ((1 / 2 : ℂ) • C + (1 / 2 : ℂ) • C) + D := by abel
    _ = A - C + D := by rw [hsub2 C]

lemma isSelfAdjoint_majoranaTwoBody {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    IsSelfAdjoint (majoranaTwoBody g) := by
  rw [majoranaTwoBody_eq_excitation hg_pq hg_rs hg_pair]
  have h1 : IsSelfAdjoint ((1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      (g p q r s : ℂ) • (excitation p q ∘L excitation r s)) := by
    rw [isSelfAdjoint_iff, star_smul]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hc]
    congr 1
    simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal]
    have hst : ∀ p q r s : Fin N,
        star (excitation p q ∘L excitation r s) = excitation s r ∘L excitation q p :=
      fun p q r s ↦ by
      change star (excitation p q * excitation r s) = excitation s r * excitation q p
      rw [star_mul, star_excitation, star_excitation]
    simp_rw [hst]
    have hswap : ∀ (F : Fin N → Fin N → Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N),
        (∑ p, ∑ q, ∑ r, ∑ s, F p q r s) = ∑ s, ∑ r, ∑ q, ∑ p, F p q r s := fun F ↦ by
      calc (∑ p, ∑ q, ∑ r, ∑ s, F p q r s)
          = ∑ p, ∑ q, ∑ s, ∑ r, F p q r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ s, ∑ q, ∑ r, F p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ q, ∑ r, F p q r s := Finset.sum_comm
        _ = ∑ s, ∑ p, ∑ r, ∑ q, F p q r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ r, ∑ p, ∑ q, F p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hsym : g p q r s = g s r q p := by
      rw [hg_pair p q r s, hg_pq r s p q, hg_rs s r p q]
    rw [hsym]
  have h2 : IsSelfAdjoint (∑ p : Fin N, ∑ q : Fin N,
      ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q) := by
    have hsym : (Matrix.of fun p q : Fin N ↦ ∑ r : Fin N, g p q r r).IsSymm := by
      ext p q
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ ↦ hg_pq q p r r
    simpa [electronicOneBody_eq, oneBodyOp_eq] using isSelfAdjoint_electronicOneBody hsym
  have h3 : IsSelfAdjoint ((((1 / 2 : ℝ) * ∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
      (1 : FockSpace N →L[ℂ] FockSpace N)) := by
    rw [isSelfAdjoint_iff, star_smul, star_one]; simp
  exact (h1.sub h2).add h3

lemma isBlockDiagonal_majoranaTwoBody {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    (spinNumberDecomp N).IsBlockDiagonal (majoranaTwoBody g) := by
  rw [majoranaTwoBody_eq_excitation hg_pq hg_rs hg_pair]
  refine (spinNumberDecomp N).isBlockDiagonal_add
    ((spinNumberDecomp N).isBlockDiagonal_sub ?_ ?_) ?_
  · refine (spinNumberDecomp N).isBlockDiagonal_smul _ ?_
    refine (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun r _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun s _ ↦
      (spinNumberDecomp N).isBlockDiagonal_smul _
        ((spinNumberDecomp N).isBlockDiagonal_comp
          (isBlockDiagonal_excitation p q) (isBlockDiagonal_excitation r s))
  · refine (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun p _ ↦
      (spinNumberDecomp N).isBlockDiagonal_sum Finset.univ fun q _ ↦
      (spinNumberDecomp N).isBlockDiagonal_smul _ (isBlockDiagonal_excitation p q)
  · exact (spinNumberDecomp N).isBlockDiagonal_smul _ (spinNumberDecomp N).isBlockDiagonal_one

lemma isSymm_dressedOneBody {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm)
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    (dressedOneBody h g).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, dressedOneBody, Matrix.of_apply]
  have hh' : h q p = h p q := congrFun (congrFun hh p) q
  have h1 : (∑ r : Fin N, g q r r p) = ∑ r : Fin N, g p r r q :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [hg_pair q r r p, hg_pq r p q r, hg_rs p r q r]
  have h2 : (∑ r : Fin N, g q p r r) = ∑ r : Fin N, g p q r r :=
    Finset.sum_congr rfl fun r _ ↦ hg_pq q p r r
  rw [hh', h1, h2]

/-- Exact Majorana representation of the electronic structure Hamiltonian (`main.tex:430-442`,
Eqs. (A.3)–(A.7)): `Ĥ + E_nuc • 1 = E_o • 1 + H_1body + H_2body`. -/
theorem electronicHamiltonian_eq_majorana (eNuc : ℝ) {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm)
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    electronicHamiltonian h g + (eNuc : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) =
      (coreEnergy eNuc h g : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) +
        majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g := by
  have hκ : (dressedOneBody h g).IsSymm := isSymm_dressedOneBody hh hg_pq hg_rs hg_pair
  rw [majoranaOneBody_eq_electronicOneBody_sub_trace hκ,
    majoranaTwoBody_eq_excitation hg_pq hg_rs hg_pair,
    electronicHamiltonian_eq, electronicTwoBody_eq_excitation]
  have hE1 : electronicOneBody (dressedOneBody h g) =
      electronicOneBody h -
      (1 / 2 : ℂ) • (∑ p : Fin N, ∑ q : Fin N,
        ((∑ r : Fin N, g p r r q : ℝ) : ℂ) • excitation p q) +
      (∑ p : Fin N, ∑ q : Fin N, ((∑ r : Fin N, g p q r r : ℝ) : ℂ) • excitation p q) := by
    rw [electronicOneBody_eq, electronicOneBody_eq, oneBodyOp_eq, oneBodyOp_eq]
    simp only [Matrix.map_apply, dressedOneBody, Matrix.of_apply, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.smul_sum, smul_smul]
  have h2sub :
      (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (g p q r s : ℂ) •
          (excitation p q ∘L excitation r s - if q = r then excitation p s else 0) =
      (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (g p q r s : ℂ) • (excitation p q ∘L excitation r s) -
      (1 / 2 : ℂ) • (∑ p : Fin N, ∑ s : Fin N,
        ((∑ r : Fin N, g p r r s : ℝ) : ℂ) • excitation p s) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]
    congr 2
    have hcollapse : ∀ p : Fin N,
        (∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          (g p q r s : ℂ) • (if q = r then excitation p s else 0)) =
        ∑ s : Fin N, ((∑ r : Fin N, g p r r s : ℝ) : ℂ) • excitation p s := fun p ↦ by
      have h1 : ∀ q r : Fin N,
          (∑ s : Fin N, (g p q r s : ℂ) • (if q = r then excitation p s else 0)) =
          if q = r then ∑ s : Fin N, (g p q r s : ℂ) • excitation p s else 0 := fun q r ↦ by
        by_cases hqr : q = r <;> simp [hqr]
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ ↦ hcollapse p
  have htr : (dressedOneBody h g).trace =
      (∑ p : Fin N, h p p) - (1 / 2 : ℝ) * (∑ p : Fin N, ∑ r : Fin N, g p r r p) +
        (∑ p : Fin N, ∑ r : Fin N, g p p r r) := by
    simp only [Matrix.trace, Matrix.diag_apply, dressedOneBody, Matrix.of_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hscal :
      (coreEnergy eNuc h g : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) -
      ((dressedOneBody h g).trace : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) +
      (((1 / 2 : ℝ) * ∑ p : Fin N, ∑ r : Fin N, g p p r r : ℝ) : ℂ) •
        (1 : FockSpace N →L[ℂ] FockSpace N) =
      (eNuc : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    rw [← sub_smul, ← add_smul]
    congr 1
    rw [htr]
    unfold coreEnergy
    push_cast
    ring
  rw [hE1, h2sub]
  calc electronicOneBody h +
        ((1 / 2 : ℂ) • ∑ p, ∑ q, ∑ r, ∑ s, (g p q r s : ℂ) • (excitation p q ∘L excitation r s) -
          (1 / 2 : ℂ) • ∑ p, ∑ s, ((∑ r, g p r r s : ℝ) : ℂ) • excitation p s) +
        (eNuc : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N)
      = electronicOneBody h +
        ((1 / 2 : ℂ) • ∑ p, ∑ q, ∑ r, ∑ s, (g p q r s : ℂ) • (excitation p q ∘L excitation r s) -
          (1 / 2 : ℂ) • ∑ p, ∑ s, ((∑ r, g p r r s : ℝ) : ℂ) • excitation p s) +
        ((coreEnergy eNuc h g : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) -
          ((dressedOneBody h g).trace : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) +
          (((1 / 2 : ℝ) * ∑ p, ∑ r, g p p r r : ℝ) : ℂ) •
            (1 : FockSpace N →L[ℂ] FockSpace N)) := by rw [hscal]
    _ = _ := by abel

/-- Global incoherent Majorana spectral bound (`main.tex:445`, Eq. (A.8)):
`(1/2) Δ(Ĥ) ≤ (1/2) Δ(H_1body) + (1/2) Δ(H_2body)`. -/
theorem incoherent_majorana_spectral_bound {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm)
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q) :
    (1 / 2 : ℝ) * spectralRange (electronicHamiltonian h g) ≤
      (1 / 2 : ℝ) * spectralRange (majoranaOneBody (dressedOneBody h g)) +
      (1 / 2 : ℝ) * spectralRange (majoranaTwoBody g) := by
  have hκ := isSymm_dressedOneBody hh hg_pq hg_rs hg_pair
  have h1sa := isSelfAdjoint_majoranaOneBody hκ
  have h2sa := isSelfAdjoint_majoranaTwoBody hg_pq hg_rs hg_pair
  have hH_eq : electronicHamiltonian h g =
      (majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g) +
        (coreEnergy 0 h g : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    have hm := electronicHamiltonian_eq_majorana 0 hh hg_pq hg_rs hg_pair
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hm
    rw [hm]; abel
  rw [hH_eq, spectralRange_add_smul_one (h1sa.add h2sa)]
  let A : Fin 2 → FockSpace N →L[ℂ] FockSpace N :=
    ![majoranaOneBody (dressedOneBody h g), majoranaTwoBody g]
  have hA : ∀ i : Fin 2, IsSelfAdjoint (A i) := fun i ↦ by fin_cases i <;> assumption
  have hincoh := incoherent_spectral_bound Finset.univ A (fun i _ ↦ hA i)
  simpa [A, Fin.sum_univ_two] using hincoh

/-- Symmetry-sector incoherent Majorana spectral bound (`main.tex:445-447`, sector Eq. (A.8)):
`(1/2) Δ_μ(Ĥ) ≤ (1/2) Δ_μ(H_1body) + (1/2) Δ_μ(H_2body)`. -/
theorem incoherent_majorana_sector_bound {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm)
    (hg_pq : ∀ p q r s, g p q r s = g q p r s)
    (hg_rs : ∀ p q r s, g p q r s = g p q s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q)
    (μ : Fin (N + 1) × Fin (N + 1)) :
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ ≤
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange
        (majoranaOneBody (dressedOneBody h g))
        (isBlockDiagonal_majoranaOneBody (isSymm_dressedOneBody hh hg_pq hg_rs hg_pair)) μ +
      (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (majoranaTwoBody g)
        (isBlockDiagonal_majoranaTwoBody hg_pq hg_rs hg_pair) μ := by
  have hκ := isSymm_dressedOneBody hh hg_pq hg_rs hg_pair
  have h1sa := isSelfAdjoint_majoranaOneBody hκ
  have h2sa := isSelfAdjoint_majoranaTwoBody hg_pq hg_rs hg_pair
  have h1bd := isBlockDiagonal_majoranaOneBody hκ
  have h2bd := isBlockDiagonal_majoranaTwoBody hg_pq hg_rs hg_pair
  have hH_eq : electronicHamiltonian h g =
      (majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g) +
        (coreEnergy 0 h g : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    have hm := electronicHamiltonian_eq_majorana 0 hh hg_pq hg_rs hg_pair
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hm
    rw [hm]; abel
  have hshift :
      (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ =
      (spinNumberDecomp N).sectorSpectralRange
        (majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g)
        ((spinNumberDecomp N).isBlockDiagonal_add h1bd h2bd) μ := by
    have := (spinNumberDecomp N).complete μ
    have := (spinNumberDecomp N).nontrivial μ
    have hblk : (spinNumberDecomp N).sectorBlock (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ =
        (spinNumberDecomp N).sectorBlock
          (majoranaOneBody (dressedOneBody h g) + majoranaTwoBody g)
          ((spinNumberDecomp N).isBlockDiagonal_add h1bd h2bd) μ +
        (coreEnergy 0 h g : ℂ) • (1 : (spinNumberDecomp N).sector μ →L[ℂ] _) := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      rw [SymmetryDecomposition.coe_sectorBlock_apply, add_apply,
        Submodule.coe_add, SymmetryDecomposition.coe_sectorBlock_apply,
        smul_apply, SetLike.val_smul, hH_eq]
      rfl
    rw [SymmetryDecomposition.sectorSpectralRange_eq, SymmetryDecomposition.sectorSpectralMax_eq,
      SymmetryDecomposition.sectorSpectralMin_eq, SymmetryDecomposition.sectorSpectralRange_eq,
      SymmetryDecomposition.sectorSpectralMax_eq, SymmetryDecomposition.sectorSpectralMin_eq]
    rw [hblk, spectralMax_add_smul_one ((spinNumberDecomp N).isSelfAdjoint_sectorBlock
        (h1sa.add h2sa) _ μ),
      spectralMin_add_smul_one ((spinNumberDecomp N).isSelfAdjoint_sectorBlock
        (h1sa.add h2sa) _ μ)]
    ring
  rw [hshift]
  let A : Fin 2 → FockSpace N →L[ℂ] FockSpace N :=
    ![majoranaOneBody (dressedOneBody h g), majoranaTwoBody g]
  have hAsa : ∀ i : Fin 2, IsSelfAdjoint (A i) := fun i ↦ by fin_cases i <;> assumption
  have hAbd : ∀ i : Fin 2, (spinNumberDecomp N).IsBlockDiagonal (A i) := fun i ↦ by
    fin_cases i <;> assumption
  have hincoh := (spinNumberDecomp N).incoherent_symmetry_sector_bound Finset.univ A
    (fun i _ ↦ hAsa i) (fun i _ ↦ hAbd i) μ
  simpa [A, Fin.sum_univ_two] using hincoh

end MajoranaDecomposition

section OneBodyDiagonalization

/-- Diagonal Majorana one-body operator `(i / 2) ∑_{k,σ} λ_k γ̂_{kσ,0} γ̂_{kσ,1}`
(`main.tex:456, 485`). -/
noncomputable def diagMajoranaOneBody (lam : Fin N → ℝ) : FockSpace N →L[ℂ] FockSpace N :=
  (Complex.I / 2 : ℂ) • ∑ k : Fin N, ∑ σ : Spin,
    (lam k : ℂ) • (majorana0 (k, σ) ∘L majorana1 (k, σ))

lemma diagMajoranaOneBody_eq_majoranaOneBody (lam : Fin N → ℝ) :
    diagMajoranaOneBody lam = majoranaOneBody (Matrix.diagonal lam) := by
  unfold diagMajoranaOneBody majoranaOneBody
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  trans ∑ q : Fin N, if k = q then ∑ σ : Spin,
      (lam k : ℂ) • (majorana0 (k, σ) ∘L majorana1 (q, σ)) else 0
  · simp
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hkq : k = q
    · subst hkq; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hkq]

lemma diagMajoranaOneBody_fockBasis (lam : Fin N → ℝ) (n : FockConfig N) :
    diagMajoranaOneBody lam (fockBasis n) =
      ((((∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true, lam p) -
          (1 / 2 : ℝ) * ∑ k : Fin N, lam k) +
        ((∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true, lam p) -
          (1 / 2 : ℝ) * ∑ k : Fin N, lam k) : ℝ) : ℂ) • fockBasis n := by
  unfold diagMajoranaOneBody
  have hpush : (Complex.I / 2 : ℂ) • ∑ k : Fin N, ∑ σ : Spin,
      (lam k : ℂ) • (majorana0 (k, σ) ∘L majorana1 (k, σ)) =
      ∑ k : Fin N, ∑ σ : Spin, (lam k : ℂ) •
        (numOp (k, σ) - (1 / 2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N)) := by
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm, majorana_pair_diag]
  rw [hpush]
  simp only [FunLike.coe_sum, Finset.sum_apply, Spin.sum_univ, add_apply,
    smul_apply, sub_apply, one_apply_eq_self, numOp_fockBasis,
    smul_sub, smul_smul, ← sub_smul, ← add_smul, ← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_filter,
    apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_one, mul_zero, ← Finset.sum_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum]
  ring

lemma diagElectronicOneBody_fockBasis (lam : Fin N → ℝ) (n : FockConfig N) :
    electronicOneBody (Matrix.diagonal lam) (fockBasis n) =
      (((∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true, lam p) +
        (∑ p ∈ Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true, lam p) : ℝ) : ℂ) •
        fockBasis n := by
  have h1 := diagMajoranaOneBody_fockBasis lam n
  rw [diagMajoranaOneBody_eq_majoranaOneBody,
    majoranaOneBody_eq_electronicOneBody_sub_trace (Matrix.isSymm_diagonal lam)] at h1
  change electronicOneBody (Matrix.diagonal lam) (fockBasis n) -
    ((Matrix.diagonal lam).trace : ℂ) • fockBasis n = _ at h1
  have h2 := eq_add_of_sub_eq h1
  rw [h2, ← add_smul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  push_cast
  ring

/-- Ascending eigendecomposition (`main.tex:452`, Eq. (A.9)): every real symmetric `κ` admits
ascending eigenvalues `λ_0 ≤ … ≤ λ_{N-1}` and a real orthogonal matrix `U` with
`κ = U diag(λ) Uᵀ`. -/
theorem exists_sorted_eigendecomposition {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κ.IsSymm) :
    ∃ (lam : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℝ),
      Monotone lam ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ κ = U * Matrix.diagonal lam * Uᵀ := by
  have hH : κ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hκ
  let ev : Fin N → ℝ := hH.eigenvalues
  let σ : Equiv.Perm (Fin N) := Tuple.sort ev
  let lam : Fin N → ℝ := ev ∘ σ
  let U₀ : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k ↦ U₀ i (σ k)
  have hstar : star U₀ = U₀ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU₀_left : U₀ᵀ * U₀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U₀, hstar] using h
  have hU₀_right : U₀ * U₀ᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U₀, hstar] using h
  have hspec : κ = U₀ * Matrix.diagonal ev * U₀ᵀ := by
    have hs := hH.spectral_theorem
    simpa [U₀, ev, Unitary.conjStarAlgAut_apply, hstar, Matrix.mul_assoc] using hs
  refine ⟨lam, U, Tuple.monotone_sort ev, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have h := congrFun (congrFun hU₀_left (σ a)) (σ b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp σ (fun k ↦ U₀ i k * U₀ j k)]
    have h := congrFun (congrFun hU₀_right i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  · ext i j
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, U, Matrix.of_apply, lam,
      Function.comp_apply]
    exact (Equiv.sum_comp σ (fun k ↦ U₀ i k * ev k * U₀ j k)).symm

/-- Exact Givens orbital-rotation diagonalization (`main.tex:456-458`, Eq. (A.10)): for any
orthogonal eigendecomposition `κ = U diag(λ) Uᵀ`, there exists a skew-Hermitian matrix `K` with
`exp K = U` such that `H_1body(κ) = G† diagMajoranaOneBody(λ) G` where `G = orbitalRotation (-K)`.
-/
theorem givens_diagonalization_majoranaOneBody {κ U : Matrix (Fin N) (Fin N) ℝ}
    {lam : Fin N → ℝ} (hUtU : Uᵀ * U = 1)
    (hκ_eq : κ = U * Matrix.diagonal lam * Uᵀ) :
    ∃ K : Matrix (Fin N) (Fin N) ℂ,
      Kᴴ = -K ∧ NormedSpace.exp K = U.map Complex.ofReal ∧
      majoranaOneBody κ =
        star (orbitalRotation (-K)) ∘L diagMajoranaOneBody lam ∘L orbitalRotation (-K) ∧
      electronicOneBody κ =
        star (orbitalRotation (-K)) ∘L electronicOneBody (Matrix.diagonal lam) ∘L
          orbitalRotation (-K) := by
  let Uℂ : Matrix (Fin N) (Fin N) ℂ := U.map Complex.ofReal
  have hUℂ_mem : Uℂ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Uℂ, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.one_apply]
    have h := congrFun (congrFun hUtU i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have hc := congrArg Complex.ofReal h
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using hc
  obtain ⟨K, hK, hexp⟩ := exists_skewHermitian_exp_eq_unitary ⟨Uℂ, hUℂ_mem⟩
  have hKneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK, neg_neg]
  have hstar_neg : star (orbitalRotation (-K)) = orbitalRotation K := by
    rw [star_orbitalRotation hKneg, neg_neg]
  have hneg_star : orbitalRotation (-K) = star (orbitalRotation K) := (star_orbitalRotation hK).symm
  have hκ_symm : κ.IsSymm := by
    rw [hκ_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have helec : electronicOneBody κ =
      star (orbitalRotation (-K)) ∘L electronicOneBody (Matrix.diagonal lam) ∘L
        orbitalRotation (-K) := by
    rw [hstar_neg, hneg_star, electronicOneBody_eq, electronicOneBody_eq,
      orbitalRotation_conj_oneBodyOp hK, hexp]
    congr 1
    ext i j
    rw [hκ_eq]
    simp only [Uℂ, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      apply_ite Complex.ofReal, Complex.ofReal_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have htr : κ.trace = (Matrix.diagonal lam).trace := by
    rw [hκ_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  have hmaj : majoranaOneBody κ =
      star (orbitalRotation (-K)) ∘L diagMajoranaOneBody lam ∘L orbitalRotation (-K) := by
    rw [majoranaOneBody_eq_electronicOneBody_sub_trace hκ_symm,
      diagMajoranaOneBody_eq_majoranaOneBody,
      majoranaOneBody_eq_electronicOneBody_sub_trace (Matrix.isSymm_diagonal lam), helec, htr]
    have hUU : star (orbitalRotation (-K)) ∘L orbitalRotation (-K) = 1 := by
      rw [hstar_neg]; exact orbitalRotation_mul_neg K
    change star (orbitalRotation (-K)) * electronicOneBody (Matrix.diagonal lam) *
        orbitalRotation (-K) - ((Matrix.diagonal lam).trace : ℂ) • 1 =
      star (orbitalRotation (-K)) * (electronicOneBody (Matrix.diagonal lam) -
        ((Matrix.diagonal lam).trace : ℂ) • 1) * orbitalRotation (-K)
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    change _ = _ - ((Matrix.diagonal lam).trace : ℂ) •
      (star (orbitalRotation (-K)) ∘L orbitalRotation (-K))
    rw [hUU]
  exact ⟨K, hK, hexp, hmaj, helec⟩

/-- Existence of ascending Givens diagonalization for any symmetric `κ` (Eqs. (A.9)–(A.10)). -/
theorem exists_givens_diagonalization_majoranaOneBody {κ : Matrix (Fin N) (Fin N) ℝ}
    (hκ : κ.IsSymm) :
    ∃ (lam : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin N) (Fin N) ℂ),
      Monotone lam ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ κ = U * Matrix.diagonal lam * Uᵀ ∧
      Kᴴ = -K ∧ NormedSpace.exp K = U.map Complex.ofReal ∧
      majoranaOneBody κ =
        star (orbitalRotation (-K)) ∘L diagMajoranaOneBody lam ∘L orbitalRotation (-K) ∧
      electronicOneBody κ =
        star (orbitalRotation (-K)) ∘L electronicOneBody (Matrix.diagonal lam) ∘L
          orbitalRotation (-K) := by
  obtain ⟨lam, U, hmono, hUtU, hUUt, hκ_eq⟩ := exists_sorted_eigendecomposition hκ
  obtain ⟨K, hK, hexp, hmaj, helec⟩ := givens_diagonalization_majoranaOneBody hUtU hκ_eq
  exact ⟨lam, U, K, hmono, hUtU, hUUt, hκ_eq, hK, hexp, hmaj, helec⟩

end OneBodyDiagonalization

end Papers.arxiv_2403_04737

end
