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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2403_04737.OrbitalRotations

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Electronic Structure Hamiltonian, Symmetry Sectors, and Orbital Optimization

This module formalizes Section III.A (`main.tex:244-261`) and Section IV / Appendix B
(`main.tex:262-312, 507-511`) of Cortes et al., arXiv:2403.04737:

1. Second-quantized electronic structure Hamiltonian (`main.tex:247`, Eq. (17)), Hermiticity,
   exact conservation of `(N̂_α, N̂_β, N̂, Ŝ_z, Ŝ_+, Ŝ_-, Ŝ²)`, block-diagonality across
   `spinNumberDecomp N`, and specialization of Corollary 2, Theorem 3, and Theorem 4.
2. Exact symmetry-sector counting (`main.tex:270`, Eq. (23)): `(N + 1)(N + 2) / 2` distinct
   `(η, S)` sectors in explicit bijection with ROHF pairs `(η_α, η_β)` (`η_β ≤ η_α ≤ N`).
3. ROHF total-spin eigenstate theorem (`main.tex:309`, Eq. (29)):
   `Ŝ² |Φ(κ)⟩ = ((η_α - η_β)/2)((η_α - η_β)/2 + 1) |Φ(κ)⟩` for `η_β ≤ η_α`.
4. Exact Hartree–Fock orbital-optimized energy functional `E_HF(κ)` (`main.tex:284-298`,
   Eqs. (24)–(26)), variational inequality `Δ_μ^(HF) ≤ Δ_μ^(FCI)` (`main.tex:266, 510`, Eq. (22)),
   negation minimization (`main.tex:307`), real skew-symmetric parameter count `N(N-1)/2`, and
   Löwdin symmetric pre-orthogonalization `S^{-1/2}` (`main.tex:301-305`, Eqs. (27)–(28)).

## Main definitions

- `Papers.arxiv_2403_04737.electronicOneBody`, `electronicTwoBody`, `electronicHamiltonian`:
  second-quantized electronic structure Hamiltonian (`main.tex:247`).
- `Papers.arxiv_2403_04737.validSpinSectors` and `rohfSpinPairs`: symmetry-sector index sets.
- `Papers.arxiv_2403_04737.transformedOneBody`, `transformedTwoBody`, `hartreeFockEnergy`,
  `hfMinEnergy`, `hfMaxEnergy`, `hfSpectralRange`: orbital-optimized HF energy and spectral range.
- `Papers.arxiv_2403_04737.realSkewSymmSubmodule`: real `N × N` skew-symmetric parameter space.
- `Papers.arxiv_2403_04737.lowdinInvSqrt`, `preorthOneBody`, `preorthTwoBody`: symmetric
  pre-orthogonalization `S^{-1/2}` (`main.tex:301-305`).

## Main results

- `Papers.arxiv_2403_04737.isSelfAdjoint_electronicHamiltonian` and
  `isBlockDiagonal_electronicHamiltonian`: Hermiticity and `(η_α, η_β)` block-diagonality.
- `Papers.arxiv_2403_04737.card_validSpinSectors`: `(N + 1)(N + 2) / 2` unique `(η, S)` sectors.
- `Papers.arxiv_2403_04737.rohf_spinSq_expectation`: exact `⟨Ŝ²⟩` eigenstate theorem (Eq. (29)).
- `Papers.arxiv_2403_04737.hartreeFockEnergy_eq_expectation`: `E_HF(κ) = ⟨Φ(κ)|Ĥ|Φ(κ)⟩`.
- `Papers.arxiv_2403_04737.hfSpectralRange_le_fci`: variational bound `Δ_μ^(HF) ≤ Δ_μ^(FCI)`.
- `Papers.arxiv_2403_04737.finrank_realSkewSymmSubmodule`: `dim = N(N - 1) / 2`.
- `Papers.arxiv_2403_04737.lowdinInvSqrt_mul_overlap_mul`: `S^{-1/2} S S^{-1/2} = I`.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace Matrix Pointwise

variable {N : ℕ}

section ElectronicStructureHamiltonian

/-- One-electron part of the second-quantized electronic structure Hamiltonian:
`∑_{p,q,σ} h_{pq} â†_{pσ} â_{qσ}` (`main.tex:247`). -/
noncomputable def electronicOneBody (h : Matrix (Fin N) (Fin N) ℝ) :
    FockSpace N →L[ℂ] FockSpace N :=
  oneBodyOp (h.map Complex.ofReal)

/-- Two-electron part of the second-quantized electronic structure Hamiltonian:
`(1/2) ∑_{p,q,r,s,σ,τ} g_{pqrs} â†_{pσ} â†_{rτ} â_{sτ} â_{qσ}` (`main.tex:247`). -/
noncomputable def electronicTwoBody (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    FockSpace N →L[ℂ] FockSpace N :=
  (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
    (g p q r s : ℂ) • ∑ σ : Spin, ∑ τ : Spin,
      create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)

/-- Full second-quantized electronic structure Hamiltonian (`main.tex:247`, Eq. (17)):
`Ĥ = ∑_{p,q,σ} h_{pq} â†_{pσ} â_{qσ} + (1/2) ∑_{p,q,r,s,σ,τ} g_{pqrs} â†_{pσ} â†_{rτ} â_{sτ} â_{qσ}`
represented as `electronicOneBody h + electronicTwoBody g`. -/
noncomputable def electronicHamiltonian (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) : FockSpace N →L[ℂ] FockSpace N :=
  electronicOneBody h + electronicTwoBody g

lemma electronicHamiltonian_eq (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    electronicHamiltonian h g = electronicOneBody h + electronicTwoBody g := by rfl

lemma electronicOneBody_eq (h : Matrix (Fin N) (Fin N) ℝ) :
    electronicOneBody h = oneBodyOp (h.map Complex.ofReal) := by rfl

lemma electronicTwoBody_eq_excitation (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    electronicTwoBody g =
      (1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        (g p q r s : ℂ) •
          (excitation p q ∘L excitation r s - if q = r then excitation p s else 0) := by
  unfold electronicTwoBody
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  exact congrArg ((g p q r s : ℂ) • ·) (twoBodyExcitation_eq p q r s)

lemma isSelfAdjoint_electronicOneBody {h : Matrix (Fin N) (Fin N) ℝ} (hh : h.IsSymm) :
    IsSelfAdjoint (electronicOneBody h) := by
  unfold electronicOneBody
  refine oneBodyOp_isSelfAdjoint ?_
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hh p) q)

lemma isSelfAdjoint_electronicTwoBody {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : ∀ p q r s, g p q r s = g q p s r) :
    IsSelfAdjoint (electronicTwoBody g) := by
  unfold electronicTwoBody
  rw [isSelfAdjoint_iff, star_smul]
  have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hc]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ (p q r s : Fin N) (σ τ : Spin),
      star (create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) =
      create (q, σ) ∘L create (s, τ) ∘L annihilate (r, τ) ∘L annihilate (p, σ) := by
    intro p q r s σ τ
    change star (create (p, σ) * (create (r, τ) * (annihilate (s, τ) * annihilate (q, σ)))) =
      create (q, σ) * (create (s, τ) * (annihilate (r, τ) * annihilate (p, σ)))
    rw [star_mul, star_mul, star_mul, star_annihilate, star_annihilate, star_create, star_create]
    noncomm_ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hg p q r s]

/-- Hermiticity of the electronic structure Hamiltonian under standard real integral symmetries
`h_{pq} = h_{qp}` and `g_{pqrs} = g_{qpsr}` (`main.tex:247`). -/
theorem isSelfAdjoint_electronicHamiltonian {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg : ∀ p q r s, g p q r s = g q p s r) :
    IsSelfAdjoint (electronicHamiltonian h g) :=
  (isSelfAdjoint_electronicOneBody hh).add (isSelfAdjoint_electronicTwoBody hg)

private lemma commute_electronicOneBody_of_commute_excitation (h : Matrix (Fin N) (Fin N) ℝ)
    {S : FockSpace N →L[ℂ] FockSpace N} (hS : ∀ p q : Fin N, Commute (excitation p q) S) :
    Commute (electronicOneBody h) S := by
  rw [electronicOneBody_eq, oneBodyOp_eq]
  refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_left _ _ _ fun q _ ↦ ?_
  exact (hS p q).smul_left _

private lemma commute_electronicTwoBody_of_commute_excitation
    (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    {S : FockSpace N →L[ℂ] FockSpace N} (hS : ∀ p q : Fin N, Commute (excitation p q) S) :
    Commute (electronicTwoBody g) S := by
  rw [electronicTwoBody_eq_excitation]
  refine Commute.smul_left ?_ _
  refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_left _ _ _ fun q _ ↦
    Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_left _ _ _ fun s _ ↦ ?_
  refine Commute.smul_left ?_ _
  refine ((hS p q).mul_left (hS r s)).sub_left ?_
  split_ifs
  · exact hS p s
  · exact Commute.zero_left S

lemma commute_electronicHamiltonian_alphaNumOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (alphaNumOp N) :=
  (commute_electronicOneBody_of_commute_excitation h commute_excitation_alphaNumOp).add_left
    (commute_electronicTwoBody_of_commute_excitation g commute_excitation_alphaNumOp)

lemma commute_electronicHamiltonian_betaNumOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (betaNumOp N) :=
  (commute_electronicOneBody_of_commute_excitation h commute_excitation_betaNumOp).add_left
    (commute_electronicTwoBody_of_commute_excitation g commute_excitation_betaNumOp)

/-- Conservation of total particle number `[Ĥ, N̂] = 0` (`main.tex:250-252`). -/
theorem commute_electronicHamiltonian_totalNumOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (totalNumOp N) := by
  rw [totalNumOp_eq]
  exact (commute_electronicHamiltonian_alphaNumOp h g).add_right
    (commute_electronicHamiltonian_betaNumOp h g)

/-- Conservation of spin projection `[Ĥ, Ŝ_z] = 0` (`main.tex:250, 253`). -/
theorem commute_electronicHamiltonian_spinZOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (spinZOp N) := by
  rw [spinZOp_eq]
  exact ((commute_electronicHamiltonian_alphaNumOp h g).sub_right
    (commute_electronicHamiltonian_betaNumOp h g)).smul_right _

/-- Conservation of spin raising operator `[Ĥ, Ŝ_+] = 0`. -/
theorem commute_electronicHamiltonian_spinPlusOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (spinPlusOp N) :=
  (commute_electronicOneBody_of_commute_excitation h commute_excitation_spinPlusOp).add_left
    (commute_electronicTwoBody_of_commute_excitation g commute_excitation_spinPlusOp)

/-- Conservation of spin lowering operator `[Ĥ, Ŝ_-] = 0`. -/
theorem commute_electronicHamiltonian_spinMinusOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (spinMinusOp N) :=
  (commute_electronicOneBody_of_commute_excitation h commute_excitation_spinMinusOp).add_left
    (commute_electronicTwoBody_of_commute_excitation g commute_excitation_spinMinusOp)

/-- Conservation of total spin squared `[Ĥ, Ŝ²] = 0` (`main.tex:250, 254`). -/
theorem commute_electronicHamiltonian_spinSqOp (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Commute (electronicHamiltonian h g) (spinSqOp N) :=
  (commute_electronicOneBody_of_commute_excitation h commute_excitation_spinSqOp).add_left
    (commute_electronicTwoBody_of_commute_excitation g commute_excitation_spinSqOp)

/-- The electronic structure Hamiltonian is block-diagonal across `(η_α, η_β)` symmetry sectors. -/
theorem isBlockDiagonal_electronicHamiltonian (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (spinNumberDecomp N).IsBlockDiagonal (electronicHamiltonian h g) :=
  isBlockDiagonal_of_commute_alphaBeta (commute_electronicHamiltonian_alphaNumOp h g)
    (commute_electronicHamiltonian_betaNumOp h g)

/-- Corollary 2 (`thm:SymmetryBound`) instantiated on the electronic structure Hamiltonian:
`Δ_μ / 2 ≤ Δ_s / 2 ≤ Δ / 2` for every `(η_α, η_β)` symmetry sector (`main.tex:182-206, 247`). -/
theorem electronicHamiltonian_symmetry_aware_spectral_bounds
    {h : Matrix (Fin N) (Fin N) ℝ} {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg : ∀ p q r s, g p q r s = g q p s r)
    (μ : Fin (N + 1) × Fin (N + 1)) :
    let hbd := isBlockDiagonal_electronicHamiltonian h g
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g) hbd μ ≤
      (1 / 2 : ℝ) * (spinNumberDecomp N).symmetrySpectralRange (electronicHamiltonian h g) hbd ∧
    (1 / 2 : ℝ) * (spinNumberDecomp N).symmetrySpectralRange (electronicHamiltonian h g) hbd ≤
      (1 / 2 : ℝ) * spectralRange (electronicHamiltonian h g) :=
  (spinNumberDecomp N).symmetry_aware_spectral_bounds
    (isSelfAdjoint_electronicHamiltonian hh hg)
    (isBlockDiagonal_electronicHamiltonian h g) μ

/-- Theorem 3 (`thm:SymmetrySpectralBound`) instantiated on the electronic structure Hamiltonian
for any symmetry-shifted operator `Ĥ - f(N̂_α, N̂_β)` (`main.tex:210-229, 256`). -/
theorem electronicHamiltonian_symmetry_shifted_bound
    {h : Matrix (Fin N) (Fin N) ℝ} {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg : ∀ p q r s, g p q r s = g q p s r)
    (s : Fin (N + 1) × Fin (N + 1) → ℝ)
    {ιL : Type*} [Fintype ιL] {c : ιL → ℂ} {U : ιL → unitary (FockSpace N →L[ℂ] FockSpace N)}
    (hLCU : ∑ i, c i • (U i : FockSpace N →L[ℂ] FockSpace N) =
      (spinNumberDecomp N).symmetryShifted (electronicHamiltonian h g) s) :
    (1 / 2 : ℝ) * (spinNumberDecomp N).symmetrySpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) ≤ lcuOneNorm c :=
  (spinNumberDecomp N).symmetry_shifted_one_norm_bound
    (isSelfAdjoint_electronicHamiltonian hh hg)
    (isBlockDiagonal_electronicHamiltonian h g) s hLCU

/-- Theorem 4 (`thm:SymmetrySectorBound`) instantiated on the electronic structure Hamiltonian
for any block-invariant operator `H_BI = H_S - B (ĝ(S) - g_μ)` (`main.tex:231-240, 256`). -/
theorem electronicHamiltonian_block_invariant_bound
    {h : Matrix (Fin N) (Fin N) ℝ} {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg : ∀ p q r s, g p q r s = g q p s r)
    {B : FockSpace N →L[ℂ] FockSpace N} (hBsa : IsSelfAdjoint B)
    (f gSym : Fin (N + 1) × Fin (N + 1) → ℝ) (μ : Fin (N + 1) × Fin (N + 1))
    (hcomm : Commute B ((spinNumberDecomp N).symmetryFunction gSym))
    {ιL : Type*} [Fintype ιL] {c : ιL → ℂ} {U : ιL → unitary (FockSpace N →L[ℂ] FockSpace N)}
    (hLCU : ∑ i, c i • (U i : FockSpace N →L[ℂ] FockSpace N) =
      (spinNumberDecomp N).blockInvariant
        ((spinNumberDecomp N).symmetryShifted (electronicHamiltonian h g) f) B gSym μ) :
    (1 / 2 : ℝ) * (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) μ ≤ lcuOneNorm c :=
  (spinNumberDecomp N).block_invariant_one_norm_bound
    (isSelfAdjoint_electronicHamiltonian hh hg)
    (isBlockDiagonal_electronicHamiltonian h g) hBsa f gSym μ hcomm hLCU

end ElectronicStructureHamiltonian

section SymmetrySectorCounting

/-- Valid symmetry-sector quantum numbers `(η, 2S)` for `N` spatial orbitals (`main.tex:268-271`):
total electrons `η ∈ [0, 2N]` and total spin `S = twoS / 2` satisfying `2S ≤ η`, `η + 2S ≤ 2N`,
and `η + 2S` even (so `S` has the same half-integer parity as `η / 2`). -/
def validSpinSectors (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * N + 1)) ×ˢ (Finset.range (N + 1))).filter fun p ↦
    p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 2 * N ∧ (p.1 + p.2) % 2 = 0

/-- ROHF spin-number pairs `(η_α, η_β)` with `0 ≤ η_β ≤ η_α ≤ N` (`main.tex:309-311`). -/
def rohfSpinPairs (N : ℕ) : Finset (Fin (N + 1) × Fin (N + 1)) :=
  Finset.univ.filter fun p ↦ p.2 ≤ p.1

/-- Explicit bijection between ROHF pairs `(η_α, η_β)` (`η_β ≤ η_α ≤ N`) and unique `(η, 2S)`
symmetry sectors (`main.tex:309-311`). -/
theorem card_rohfSpinPairs_eq_validSpinSectors (N : ℕ) :
    (rohfSpinPairs N).card = (validSpinSectors N).card := by
  refine Finset.card_bij (fun p _ ↦ (p.1.1 + p.2.1, p.1.1 - p.2.1)) ?_ ?_ ?_
  · intro ⟨ηα, ηβ⟩ hp
    simp only [rohfSpinPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
    simp only [validSpinSectors, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hα := ηα.2
    have hβ := ηβ.2
    omega
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [rohfSpinPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    have hle1 : b₁.1 ≤ a₁.1 := h₁
    have hle2 : b₂.1 ≤ a₂.1 := h₂
    have heq1 : a₁.1 + b₁.1 = a₂.1 + b₂.1 := heq.1
    have heq2 : a₁.1 - b₁.1 = a₂.1 - b₂.1 := heq.2
    have ha : a₁ = a₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    exact Prod.ext ha hb
  · intro ⟨η, twoS⟩ hmem
    simp only [validSpinSectors, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
    obtain ⟨⟨_, _⟩, hle, hsum, heven⟩ := hmem
    let ηα : Fin (N + 1) := ⟨(η + twoS) / 2, by omega⟩
    let ηβ : Fin (N + 1) := ⟨(η - twoS) / 2, by omega⟩
    refine ⟨(ηα, ηβ), ?_, ?_⟩
    · simp only [rohfSpinPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, ηα, ηβ]
      omega
    · simp only [Prod.mk.injEq, ηα, ηβ]
      omega

/-- Exact count of ROHF pairs `(η_α, η_β)` with `η_β ≤ η_α ≤ N`: `(N + 1)(N + 2) / 2`. -/
theorem two_mul_card_rohfSpinPairs (N : ℕ) :
    2 * (rohfSpinPairs N).card = (N + 1) * (N + 2) := by
  have hcard : (rohfSpinPairs N).card = ∑ k ∈ Finset.range (N + 1), (k + 1) := by
    have hbij : (rohfSpinPairs N).card =
        ((Finset.range (N + 1)).sigma fun k ↦ Finset.range (k + 1)).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1.1, p.2.1⟩) ?_ ?_ ?_
      · intro ⟨ηα, ηβ⟩ hp
        simp only [rohfSpinPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨ηα.2, Nat.lt_succ_of_le hp⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_sigma, Finset.mem_range] at hab
        refine ⟨(⟨a, hab.1⟩, ⟨b, by omega⟩), ?_, rfl⟩
        simp only [rohfSpinPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
    rw [hbij, Finset.card_sigma]
    simp
  rw [hcard]
  clear hcard
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Symmetry sector counting theorem (`main.tex:270`, Eq. (23)): the number of distinct `(η, S)`
sectors with unique energy eigenvalues in `N` spatial orbitals is `(N + 1)(N + 2) / 2`. -/
theorem card_validSpinSectors (N : ℕ) :
    (validSpinSectors N).card = (N + 1) * (N + 2) / 2 := by
  have h := two_mul_card_rohfSpinPairs N
  rw [card_rohfSpinPairs_eq_validSpinSectors] at h
  omega

end SymmetrySectorCounting

section ROHFTotalSpin

/-- For `η_β ≤ η_α`, the reference Slater determinant `|Φ_{η_α, η_β}⟩` is a highest-weight spin
state annihilated by `Ŝ_+`. -/
theorem spinPlusOp_slaterDet_eq_zero {ηα ηβ : Fin (N + 1)} (h : ηβ ≤ ηα) :
    spinPlusOp N (slaterDet N ηα ηβ) = 0 := by
  rw [spinPlusOp_eq, slaterDet_eq, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  change create (p, Spin.alpha) (annihilate (p, Spin.beta) (fockBasis (slaterConfig N ηα ηβ))) = 0
  rw [annihilate_fockBasis, slaterConfig_beta]
  by_cases hpβ : p.1 < ηβ.1
  · have hpα : p.1 < ηα.1 := lt_of_lt_of_le hpβ h
    simp only [hpβ, decide_true, ↓reduceIte, map_smul, create_fockBasis]
    have hupd : Function.update (slaterConfig N ηα ηβ) (p, Spin.beta) false (p, Spin.alpha) =
        true := by
      have hne : (p, Spin.alpha) ≠ (p, Spin.beta) := by simp
      rw [Function.update_of_ne hne, slaterConfig_alpha]
      simp [hpα]
    rw [hupd]
    simp
  · simp [hpβ]

/-- Exact `Ŝ²` eigenvalue equation for any ROHF orbital-rotated determinant
`G(K) |Φ_{η_α, η_β}⟩` with `η_β ≤ η_α` (`main.tex:309`, Eq. (29)). -/
theorem spinSqOp_rohf_state (K : Matrix (Fin N) (Fin N) ℂ) {ηα ηβ : Fin (N + 1)} (h : ηβ ≤ ηα) :
    spinSqOp N (orbitalRotation K (slaterDet N ηα ηβ)) =
      ((((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) * ((((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) + 1)) •
        orbitalRotation K (slaterDet N ηα ηβ) := by
  have hcomm := congrArg (fun T : FockSpace N →L[ℂ] FockSpace N ↦ T (slaterDet N ηα ηβ))
    (commute_orbitalRotation_spinSqOp K).eq
  change orbitalRotation K (spinSqOp N (slaterDet N ηα ηβ)) =
    spinSqOp N (orbitalRotation K (slaterDet N ηα ηβ)) at hcomm
  rw [← hcomm]
  have href : spinSqOp N (slaterDet N ηα ηβ) =
      ((((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) * ((((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) + 1)) •
        slaterDet N ηα ηβ := by
    rw [spinSqOp_eq_minus_plus]
    change spinMinusOp N (spinPlusOp N (slaterDet N ηα ηβ)) +
      spinZOp N (spinZOp N (slaterDet N ηα ηβ) + slaterDet N ηα ηβ) = _
    rw [spinPlusOp_slaterDet_eq_zero h, map_zero, zero_add, slaterDet_eq, spinZOp_fockBasis,
      alphaCount_slaterConfig, betaCount_slaterConfig, map_add, map_smul, spinZOp_fockBasis,
      alphaCount_slaterConfig, betaCount_slaterConfig, smul_smul, ← add_smul]
    congr 1
    ring
  rw [href, map_smul]

/-- ROHF total-spin expectation value (`main.tex:309`, Eq. (29)): for any skew-Hermitian `K` and
`η_β ≤ η_α`, `Φ = G(K) |Φ_{η_α, η_β}⟩` has unit norm and
`⟨Φ | Ŝ² | Φ⟩ = ((η_α - η_β)/2)((η_α - η_β)/2 + 1)`. -/
theorem rohf_spinSq_expectation {K : Matrix (Fin N) (Fin N) ℂ} (hK : Kᴴ = -K)
    {ηα ηβ : Fin (N + 1)} (h : ηβ ≤ ηα) :
    ⟪orbitalRotation K (slaterDet N ηα ηβ),
        spinSqOp N (orbitalRotation K (slaterDet N ηα ηβ))⟫_ℂ =
      (((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) * ((((ηα.1 : ℂ) - (ηβ.1 : ℂ)) / 2) + 1) := by
  rw [spinSqOp_rohf_state K h, inner_smul_right]
  have hnorm1 : ‖orbitalRotation K (slaterDet N ηα ηβ)‖ = 1 := by
    have hU := orbitalRotation_mem_unitary hK
    have hsq : ⟪orbitalRotation K (slaterDet N ηα ηβ),
        orbitalRotation K (slaterDet N ηα ηβ)⟫_ℂ = 1 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(star (orbitalRotation K) * orbitalRotation K) (slaterDet N ηα ηβ),
        slaterDet N ηα ηβ⟫_ℂ = 1
      rw [(Unitary.mem_iff.mp hU).1]
      change ⟪slaterDet N ηα ηβ, slaterDet N ηα ηβ⟫_ℂ = 1
      rw [slaterDet_eq, inner_fockBasis]
      simp
    have hreal : ‖orbitalRotation K (slaterDet N ηα ηβ)‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K] at hsq
      have hre := congrArg RCLike.re hsq
      rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (orbitalRotation K (slaterDet N ηα ηβ))]
  rw [inner_self_eq_norm_sq_to_K, hnorm1]
  simp

end ROHFTotalSpin

section OrbitalOptimization

/-- Orbital-transformed one-electron integrals (`main.tex:294`, Eq. (25)):
`h_{ij}(κ) = ∑_{p,q} h_{pq} [exp(-κ)]_{pi} [exp(-κ)]_{qj}`. -/
noncomputable def transformedOneBody (h : Matrix (Fin N) (Fin N) ℝ)
    (κ : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Fin N, ∑ q : Fin N,
      h p q * (NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j

/-- Orbital-transformed two-electron integrals (`main.tex:295-297`, Eq. (26)):
`g_{ijkl}(κ) = ∑_{p,q,r,s} g_{pqrs} [exp(-κ)]_{pi} [exp(-κ)]_{qj} [exp(-κ)]_{rk} [exp(-κ)]_{sl}`. -/
noncomputable def transformedTwoBody (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (κ : Matrix (Fin N) (Fin N) ℝ) : Fin N → Fin N → Fin N → Fin N → ℝ :=
  fun i j k l ↦
    ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
      g p q r s * (NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
        (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l

/-- Hartree–Fock orbital-optimization energy functional `E_HF(κ)` in sector `(η_α, η_β)`
(`main.tex:284-288`, Eq. (24)). -/
noncomputable def hartreeFockEnergy (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1))
    (κ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  let h' := transformedOneBody h κ
  let g' := transformedTwoBody g κ
  let occα := Finset.univ.filter fun i : Fin N ↦ i.1 < ηα.1
  let occβ := Finset.univ.filter fun i : Fin N ↦ i.1 < ηβ.1
  (∑ i ∈ occα, h' i i) + (∑ i ∈ occβ, h' i i) +
    (1 / 2 : ℝ) *
      ((∑ i ∈ occα, ∑ j ∈ occα, g' i i j j) +
       (∑ i ∈ occβ, ∑ j ∈ occβ, g' i i j j) +
       2 * (∑ i ∈ occα, ∑ j ∈ occβ, g' i i j j) -
       (∑ i ∈ occα, ∑ j ∈ occα, g' i j j i) -
       (∑ i ∈ occβ, ∑ j ∈ occβ, g' i j j i))

/-- Submodule of real `N × N` skew-symmetric matrices `{κ ∈ ℝ^{N × N} | κᵀ = -κ}`
(`main.tex:307`). -/
def realSkewSymmSubmodule (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {κ | κᵀ = -κ}
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b)ᵀ = -(a + b)
    rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by change (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ = -0; simp
  smul_mem' := fun c {x} hx ↦ by
    change (c • x)ᵀ = -(c • x)
    rw [Matrix.transpose_smul, hx, smul_neg]

private lemma exp_map_ofReal_apply_of_skew {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κᵀ = -κ)
    (i p : Fin N) :
    (NormedSpace.exp (κ.map Complex.ofReal)) i p = ((NormedSpace.exp (-κ)) p i : ℂ) := by
  rw [← real_matrix_exp_map_ofReal κ, Matrix.map_apply]
  congr 1
  have ht : (NormedSpace.exp κ)ᵀ = NormedSpace.exp (-κ) := by
    rw [← Matrix.exp_transpose, hκ]
  exact congrFun (congrFun ht p) i

/-- One-body operator conjugation under a real skew-symmetric orbital rotation `G(-κ)`. -/
theorem orbitalRotation_conj_electronicOneBody (h : Matrix (Fin N) (Fin N) ℝ)
    {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κᵀ = -κ) :
    star (orbitalRotation (-κ.map Complex.ofReal)) ∘L electronicOneBody h ∘L
        orbitalRotation (-κ.map Complex.ofReal) =
      electronicOneBody (transformedOneBody h κ) := by
  let K : Matrix (Fin N) (Fin N) ℂ := κ.map Complex.ofReal
  have hK : Kᴴ = -K := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, Matrix.neg_apply]
    have hji := congrFun (congrFun hκ i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg Complex.ofReal hji
  have hKneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK, neg_neg]
  have hstar : star (orbitalRotation (-K)) = orbitalRotation K := by
    rw [star_orbitalRotation hKneg, neg_neg]
  have hstar2 : orbitalRotation (-K) = star (orbitalRotation K) := (star_orbitalRotation hK).symm
  rw [hstar, hstar2, electronicOneBody_eq, electronicOneBody_eq, orbitalRotation_conj_oneBodyOp hK]
  congr 1
  ext i j
  simp only [Matrix.map_apply, transformedOneBody, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : (NormedSpace.exp K) i q = ((NormedSpace.exp (-κ)) q i : ℂ) :=
    exp_map_ofReal_apply_of_skew hκ i q
  have h2 : (NormedSpace.exp K) j p = ((NormedSpace.exp (-κ)) p j : ℂ) :=
    exp_map_ofReal_apply_of_skew hκ j p
  rw [h1, h2]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  ring

/-- Two-body operator conjugation under a real skew-symmetric orbital rotation `G(-κ)`. -/
theorem orbitalRotation_conj_electronicTwoBody (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κᵀ = -κ) :
    star (orbitalRotation (-κ.map Complex.ofReal)) ∘L electronicTwoBody g ∘L
        orbitalRotation (-κ.map Complex.ofReal) =
      electronicTwoBody (transformedTwoBody g κ) := by
  let K : Matrix (Fin N) (Fin N) ℂ := κ.map Complex.ofReal
  have hK : Kᴴ = -K := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, Matrix.neg_apply]
    have hji := congrFun (congrFun hκ i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg Complex.ofReal hji
  have hKneg : (-K)ᴴ = -(-K) := by rw [Matrix.conjTranspose_neg, hK, neg_neg]
  let G : FockSpace N →L[ℂ] FockSpace N := orbitalRotation (-K)
  have hGstar : star G = orbitalRotation K := by
    dsimp [G]; rw [star_orbitalRotation hKneg, neg_neg]
  have hG_eq : G = star (orbitalRotation K) := (star_orbitalRotation hK).symm
  have hGG : G ∘L star G = 1 := by
    dsimp [G]; rw [star_orbitalRotation hKneg]; exact orbitalRotation_mul_neg (-K)
  have hcre : ∀ (p : Fin N) (σ : Spin),
      star G ∘L create (p, σ) ∘L G =
        ∑ i : Fin N, ((NormedSpace.exp (-κ)) p i : ℂ) • create (i, σ) := by
    intro p σ
    rw [hGstar]
    dsimp [G]
    rw [orbitalRotation_conj_create K p σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [exp_map_ofReal_apply_of_skew hκ i p]
    exact Complex.coe_smul _ _
  have hann : ∀ (q : Fin N) (σ : Spin),
      star G ∘L annihilate (q, σ) ∘L G =
        ∑ j : Fin N, ((NormedSpace.exp (-κ)) q j : ℂ) • annihilate (j, σ) := by
    intro q σ
    rw [hGstar, hG_eq, orbitalRotation_conj_annihilate hK q σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [exp_map_ofReal_apply_of_skew hκ j q, RCLike.star_def, Complex.conj_ofReal]
  have hquad : ∀ (p q r s : Fin N) (σ τ : Spin),
      star G ∘L (create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) ∘L G =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (((NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
          (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l : ℝ) : ℂ) •
          (create (i, σ) ∘L create (k, τ) ∘L annihilate (l, τ) ∘L annihilate (j, σ)) := by
    intro p q r s σ τ
    have hsplit :
        star G ∘L (create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) ∘L G =
        (star G ∘L create (p, σ) ∘L G) ∘L (star G ∘L create (r, τ) ∘L G) ∘L
          (star G ∘L annihilate (s, τ) ∘L G) ∘L (star G ∘L annihilate (q, σ) ∘L G) := by
      change star G * (create (p, σ) * create (r, τ) * annihilate (s, τ) * annihilate (q, σ)) * G =
        (star G * create (p, σ) * G) * (star G * create (r, τ) * G) *
          (star G * annihilate (s, τ) * G) * (star G * annihilate (q, σ) * G)
      have hGG' : G * star G = 1 := hGG
      calc star G * (create (p, σ) * create (r, τ) * annihilate (s, τ) * annihilate (q, σ)) * G
          = star G * create (p, σ) * 1 * create (r, τ) * 1 * annihilate (s, τ) * 1 *
              annihilate (q, σ) * G := by noncomm_ring
        _ = star G * create (p, σ) * (G * star G) * create (r, τ) * (G * star G) *
              annihilate (s, τ) * (G * star G) * annihilate (q, σ) * G := by rw [hGG']
        _ = _ := by noncomm_ring
    rw [hsplit, hcre p σ, hcre r τ, hann s τ, hann q σ]
    change (∑ i : Fin N, ((NormedSpace.exp (-κ)) p i : ℂ) • create (i, σ)) *
      ((∑ k : Fin N, ((NormedSpace.exp (-κ)) r k : ℂ) • create (k, τ)) *
        ((∑ l : Fin N, ((NormedSpace.exp (-κ)) s l : ℂ) • annihilate (l, τ)) *
          (∑ j : Fin N, ((NormedSpace.exp (-κ)) q j : ℂ) • annihilate (j, σ)))) = _
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
            (((NormedSpace.exp (-κ)) p i : ℂ) * (((NormedSpace.exp (-κ)) r k : ℂ) *
              (((NormedSpace.exp (-κ)) s l : ℂ) * ((NormedSpace.exp (-κ)) q j : ℂ)))) •
              (create (i, σ) * (create (k, τ) * (annihilate (l, τ) * annihilate (j, σ)))))
        = ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (((NormedSpace.exp (-κ)) p i : ℂ) * (((NormedSpace.exp (-κ)) r k : ℂ) *
              (((NormedSpace.exp (-κ)) s l : ℂ) * ((NormedSpace.exp (-κ)) q j : ℂ)))) •
              (create (i, σ) * (create (k, τ) * (annihilate (l, τ) * annihilate (j, σ)))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (((NormedSpace.exp (-κ)) p i : ℂ) * (((NormedSpace.exp (-κ)) r k : ℂ) *
              (((NormedSpace.exp (-κ)) s l : ℂ) * ((NormedSpace.exp (-κ)) q j : ℂ)))) •
              (create (i, σ) * (create (k, τ) * (annihilate (l, τ) * annihilate (j, σ)))) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          push_cast
          ring
  change star G * electronicTwoBody g * G = electronicTwoBody (transformedTwoBody g κ)
  unfold electronicTwoBody
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hpush : ∀ p q r s : Fin N,
      (g p q r s : ℂ) • ∑ σ : Spin, ∑ τ : Spin,
        star G * (create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) * G =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((g p q r s * (NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
          (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l : ℝ) : ℂ) •
          ∑ σ : Spin, ∑ τ : Spin,
            create (i, σ) ∘L create (k, τ) ∘L annihilate (l, τ) ∘L annihilate (j, σ) := by
    intro p q r s
    have hq' : ∀ σ τ : Spin,
        star G * (create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) * G =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (((NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
            (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l : ℝ) : ℂ) •
            (create (i, σ) ∘L create (k, τ) ∘L annihilate (l, τ) ∘L annihilate (j, σ)) := by
      intro σ τ
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hquad p q r s σ τ
    simp_rw [hq']
    let c : Fin N → Fin N → Fin N → Fin N → ℂ := fun i j k l ↦
      (((NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
        (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l : ℝ) : ℂ)
    let T : Fin N → Fin N → Fin N → Fin N → Spin → Spin → FockSpace N →L[ℂ] FockSpace N :=
      fun i j k l σ τ ↦ create (i, σ) ∘L create (k, τ) ∘L annihilate (l, τ) ∘L annihilate (j, σ)
    have hswap : (∑ σ : Spin, ∑ τ : Spin, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          c i j k l • T i j k l σ τ) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          c i j k l • ∑ σ : Spin, ∑ τ : Spin, T i j k l σ τ := by
      have hswap1 : ∀ σ : Spin,
          (∑ τ : Spin, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            c i j k l • T i j k l σ τ) =
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            ∑ τ : Spin, c i j k l • T i j k l σ τ := fun σ ↦ by
        calc (∑ τ : Spin, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
                c i j k l • T i j k l σ τ)
            = ∑ i : Fin N, ∑ τ : Spin, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
                c i j k l • T i j k l σ τ := Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, ∑ τ : Spin, ∑ k : Fin N, ∑ l : Fin N,
                c i j k l • T i j k l σ τ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ τ : Spin, ∑ l : Fin N,
                c i j k l • T i j k l σ τ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      calc (∑ σ : Spin, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ∑ τ : Spin, c i j k l • T i j k l σ τ)
          = ∑ i : Fin N, ∑ σ : Spin, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ∑ τ : Spin, c i j k l • T i j k l σ τ := Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ σ : Spin, ∑ k : Fin N, ∑ l : Fin N,
              ∑ τ : Spin, c i j k l • T i j k l σ τ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ σ : Spin, ∑ l : Fin N,
              ∑ τ : Spin, c i j k l • T i j k l σ τ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ∑ σ : Spin, ∑ τ : Spin, c i j k l • T i j k l σ τ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            simp_rw [← Finset.smul_sum]
    change (g p q r s : ℂ) • (∑ σ : Spin, ∑ τ : Spin, ∑ i : Fin N, ∑ j : Fin N,
      ∑ k : Fin N, ∑ l : Fin N, c i j k l • T i j k l σ τ) = _
    rw [hswap]
    simp_rw [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    refine congrArg (· • _) ?_
    dsimp [c]
    push_cast
    ring
  have hstep :
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, (g p q r s : ℂ) •
        ((star G * ∑ σ : Spin, ∑ τ : Spin,
          create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ)) * G)) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          ((g p q r s * (NormedSpace.exp (-κ)) p i * (NormedSpace.exp (-κ)) q j *
            (NormedSpace.exp (-κ)) r k * (NormedSpace.exp (-κ)) s l : ℝ) : ℂ) •
            ∑ σ : Spin, ∑ τ : Spin,
              create (i, σ) ∘L create (k, τ) ∘L annihilate (l, τ) ∘L annihilate (j, σ) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact hpush p q r s
  rw [hstep]
  have hswap4 : ∀ (F : Fin N → Fin N → Fin N → Fin N →
      Fin N → Fin N → Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N),
      (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, F p q r s i j k l) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, F p q r s i j k l := by
    intro F
    have h1 : ∀ (G : Fin N → Fin N → Fin N → Fin N → Fin N → FockSpace N →L[ℂ] FockSpace N),
        (∑ a : Fin N, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, G a i j k l) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ a : Fin N, G a i j k l := by
      intro G
      calc (∑ a, ∑ i, ∑ j, ∑ k, ∑ l, G a i j k l)
          = ∑ i, ∑ a, ∑ j, ∑ k, ∑ l, G a i j k l := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ a, ∑ k, ∑ l, G a i j k l :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ l, G a i j k l :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    calc (∑ p, ∑ q, ∑ r, ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, F p q r s i j k l)
        = ∑ p, ∑ q, ∑ r, ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, F p q r s i j k l :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun r _ ↦ h1 (F p q r)
      _ = ∑ p, ∑ q, ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, F p q r s i j k l :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            h1 (fun r i j k l ↦ ∑ s, F p q r s i j k l)
      _ = ∑ p, ∑ i, ∑ j, ∑ k, ∑ l, ∑ q, ∑ r, ∑ s, F p q r s i j k l :=
          Finset.sum_congr rfl fun p _ ↦
            h1 (fun q i j k l ↦ ∑ r, ∑ s, F p q r s i j k l)
      _ = _ := h1 (fun p i j k l ↦ ∑ q, ∑ r, ∑ s, F p q r s i j k l)
  rw [hswap4]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  simp only [transformedTwoBody, Complex.ofReal_sum]

/-- Slater–Condon one-body expectation value on a computational occupation-number basis state. -/
private lemma inner_fockBasis_create_annihilate (n : FockConfig N) (a b : SpinOrbital N) :
    ⟪fockBasis n, (create a ∘L annihilate b) (fockBasis n)⟫_ℂ =
      if a = b ∧ n a = true then 1 else 0 := by
  change ⟪fockBasis n, create a (annihilate b (fockBasis n))⟫_ℂ = _
  rw [← adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right]
  rw [annihilate_fockBasis, annihilate_fockBasis]
  by_cases ha : n a = true
  · by_cases hb : n b = true
    · simp only [ha, hb, ↓reduceIte, inner_smul_left, inner_smul_right, inner_fockBasis]
      by_cases hab : a = b
      · subst hab
        simp [starRingEnd_apply, star_jwSign, jwSign_mul_self]
      · have hne : Function.update n a false ≠ Function.update n b false := by
          intro h
          have h1 := congrFun h a
          rw [Function.update_self, Function.update_of_ne hab] at h1
          exact Bool.false_ne_true (h1.trans ha)
        simp [hab, hne.symm]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hb, hab]
  · simp [ha]

/-- Slater–Condon two-body expectation value on a computational occupation-number basis state. -/
private lemma inner_fockBasis_twoBody (n : FockConfig N) (a b c d : SpinOrbital N) :
    ⟪fockBasis n, (create a ∘L create b ∘L annihilate c ∘L annihilate d) (fockBasis n)⟫_ℂ =
      (if a = d ∧ b = c ∧ n a = true ∧ n b = true then 1 else 0) -
      (if a = c ∧ b = d ∧ n a = true ∧ n b = true then 1 else 0) := by
  have hadj : ⟪fockBasis n,
      (create a ∘L create b ∘L annihilate c ∘L annihilate d) (fockBasis n)⟫_ℂ =
      ⟪annihilate b (annihilate a (fockBasis n)),
        annihilate c (annihilate d (fockBasis n))⟫_ℂ := by
    change ⟪fockBasis n, create a (create b (annihilate c (annihilate d (fockBasis n))))⟫_ℂ = _
    rw [← adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right,
      ← adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right]
  rw [hadj]
  have hann2 : ∀ x y : SpinOrbital N,
      annihilate y (annihilate x (fockBasis n)) =
        if x ≠ y ∧ n x = true ∧ n y = true then
          (jwSign x n * jwSign y (Function.update n x false)) •
            fockBasis (Function.update (Function.update n x false) y false)
        else 0 := by
    intro x y
    rw [annihilate_fockBasis]
    by_cases hx : n x = true
    · simp only [hx, ↓reduceIte, map_smul, annihilate_fockBasis]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : y ≠ x := Ne.symm hxy
        rw [Function.update_of_ne hne]
        by_cases hy : n y = true
        · simp [hxy, hy, smul_smul]
        · simp [hxy, hy]
    · simp [hx]
  by_cases hab : a = b
  · subst hab
    have h0 : annihilate a (annihilate a (fockBasis n)) = 0 := by
      rw [hann2]; simp
    rw [h0, inner_zero_left]
    by_cases hc : a = c ∧ a = d ∧ n a = true
    · rcases hc with ⟨rfl, rfl, ha⟩; simp [ha]
    · have h1 : ¬ (a = d ∧ a = c ∧ n a = true) := fun h ↦ hc ⟨h.2.1, h.1, h.2.2⟩
      simp [hc, h1]
  · by_cases ha : n a = true
    · by_cases hb : n b = true
      · by_cases hdir : a = d ∧ b = c
        · rcases hdir with ⟨rfl, rfl⟩
          simp only [true_and, ha, hb, ↓reduceIte, hab, false_and, sub_zero]
          rw [hann2 a b]
          simp only [hab, ha, hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            inner_smul_left, inner_smul_right, inner_fockBasis, mul_one]
          rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_jwSign, star_jwSign]
          calc jwSign a n * jwSign b (Function.update n a false) *
                (jwSign a n * jwSign b (Function.update n a false))
              = (jwSign a n * jwSign a n) *
                (jwSign b (Function.update n a false) * jwSign b (Function.update n a false)) := by
                ring
            _ = 1 := by rw [jwSign_mul_self, jwSign_mul_self, one_mul]
        · by_cases hexch : a = c ∧ b = d
          · rcases hexch with ⟨rfl, rfl⟩
            simp only [true_and, ha, hb, ↓reduceIte, hab, false_and, zero_sub]
            have hanti : annihilate a (annihilate b (fockBasis n)) =
                -(annihilate b (annihilate a (fockBasis n))) := by
              have h := congrArg (fun T : FockSpace N →L[ℂ] FockSpace N ↦ T (fockBasis n))
                (annihilate_anticomm a b)
              change annihilate a (annihilate b (fockBasis n)) +
                annihilate b (annihilate a (fockBasis n)) = 0 at h
              exact eq_neg_of_add_eq_zero_left h
            rw [hanti, inner_neg_right, hann2 a b]
            simp only [hab, ha, hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
              inner_smul_left, inner_smul_right, inner_fockBasis, mul_one]
            rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_jwSign, star_jwSign]
            have h1 : jwSign a n * jwSign b (Function.update n a false) *
                (jwSign a n * jwSign b (Function.update n a false)) = 1 := by
              calc jwSign a n * jwSign b (Function.update n a false) *
                    (jwSign a n * jwSign b (Function.update n a false))
                  = (jwSign a n * jwSign a n) *
                    (jwSign b (Function.update n a false) *
                      jwSign b (Function.update n a false)) := by ring
                _ = 1 := by rw [jwSign_mul_self, jwSign_mul_self, one_mul]
            rw [h1]
          · have hnot1 : ¬ (a = d ∧ b = c ∧ n a = true ∧ n b = true) := by tauto
            have hnot2 : ¬ (a = c ∧ b = d ∧ n a = true ∧ n b = true) := by tauto
            simp only [hnot1, hnot2, ↓reduceIte, sub_self]
            rw [hann2 a b, hann2 d c]
            by_cases hcd : d ≠ c ∧ n d = true ∧ n c = true
            · simp only [hab, ha, hb, hcd, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                inner_smul_left, inner_smul_right, inner_fockBasis]
              have hne : Function.update (Function.update n a false) b false ≠
                  Function.update (Function.update n d false) c false := by
                intro h
                have hmem : ∀ x : SpinOrbital N,
                    (x = a ∨ x = b) ↔ (x = d ∨ x = c) := by
                  intro x
                  have hx := congrFun h x
                  by_cases hxb : x = b
                  · subst hxb
                    rw [Function.update_self] at hx
                    constructor
                    · intro _
                      by_cases hxc : x = c
                      · exact Or.inr hxc
                      · rw [Function.update_of_ne hxc] at hx
                        by_cases hxd : x = d
                        · exact Or.inl hxd
                        · rw [Function.update_of_ne hxd] at hx
                          exact absurd (hx.trans hb) Bool.false_ne_true
                    · intro _; exact Or.inr rfl
                  · rw [Function.update_of_ne hxb] at hx
                    by_cases hxa : x = a
                    · subst hxa
                      rw [Function.update_self] at hx
                      constructor
                      · intro _
                        by_cases hxc : x = c
                        · exact Or.inr hxc
                        · rw [Function.update_of_ne hxc] at hx
                          by_cases hxd : x = d
                          · exact Or.inl hxd
                          · rw [Function.update_of_ne hxd] at hx
                            exact absurd (hx.trans ha) Bool.false_ne_true
                      · intro _; exact Or.inl rfl
                    · rw [Function.update_of_ne hxa] at hx
                      constructor
                      · rintro (rfl | rfl)
                        · exact absurd rfl hxa
                        · exact absurd rfl hxb
                      · rintro (rfl | rfl)
                        · rw [Function.update_of_ne hcd.1, Function.update_self] at hx
                          exact absurd (hx.symm.trans hcd.2.1) Bool.false_ne_true
                        · rw [Function.update_self] at hx
                          exact absurd (hx.symm.trans hcd.2.2) Bool.false_ne_true
                have ha_dc := (hmem a).mp (Or.inl rfl)
                have hb_dc := (hmem b).mp (Or.inr rfl)
                rcases ha_dc with rfl | rfl <;> rcases hb_dc with hbd | hbc
                · exact hab hbd.symm
                · exact hdir ⟨rfl, hbc⟩
                · exact hexch ⟨rfl, hbd⟩
                · exact hab hbc.symm
              simp [hne.symm]
            · simp [hcd]
      · rw [hann2 a b]; simp [hb]
    · rw [hann2 a b]; simp [ha]

private lemma sum4_swap_pairs {M : Type*} [AddCommMonoid M]
    (F : Fin N → Fin N → Fin N → Fin N → M) :
    (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N, F p q r s) =
      ∑ r : Fin N, ∑ s : Fin N, ∑ p : Fin N, ∑ q : Fin N, F p q r s := by
  calc (∑ p, ∑ q, ∑ r, ∑ s, F p q r s)
      = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma transformedTwoBody_symm_pair {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : ∀ p q r s, g p q r s = g r s p q) (κ : Matrix (Fin N) (Fin N) ℝ)
    (i j k l : Fin N) :
    transformedTwoBody g κ i j k l = transformedTwoBody g κ k l i j := by
  unfold transformedTwoBody
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hg p q r s]; ring

/-- Exact Hartree–Fock energy identity (`main.tex:284-298`, Eqs. (24)–(26)): for real symmetric
`h`, real `g` with particle-exchange symmetry `g_{pqrs} = g_{rspq}`, and real skew-symmetric
`κᵀ = -κ`, `E_HF(κ)` equals the exact expectation value `Re ⟨Φ(κ) | Ĥ | Φ(κ)⟩` of the
electronic structure Hamiltonian in the rotated Slater determinant
`Φ(κ) = G(-κ) |Φ_{η_α, η_β}⟩`. -/
theorem hartreeFockEnergy_eq_expectation (h : Matrix (Fin N) (Fin N) ℝ)
    {g : Fin N → Fin N → Fin N → Fin N → ℝ} (hg : ∀ p q r s, g p q r s = g r s p q)
    (ηα ηβ : Fin (N + 1)) {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κᵀ = -κ) :
    (hartreeFockEnergy h g ηα ηβ κ : ℂ) =
      ⟪orbitalRotation (-κ.map Complex.ofReal) (slaterDet N ηα ηβ),
        electronicHamiltonian h g
          (orbitalRotation (-κ.map Complex.ofReal) (slaterDet N ηα ηβ))⟫_ℂ := by
  let G := orbitalRotation (-κ.map Complex.ofReal)
  have hconj : ⟪G (slaterDet N ηα ηβ), electronicHamiltonian h g (G (slaterDet N ηα ηβ))⟫_ℂ =
      ⟪slaterDet N ηα ηβ,
        (star G ∘L electronicHamiltonian h g ∘L G) (slaterDet N ηα ηβ)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hconj]
  have hH_conj : star G ∘L electronicHamiltonian h g ∘L G =
      electronicHamiltonian (transformedOneBody h κ) (transformedTwoBody g κ) := by
    rw [electronicHamiltonian_eq, electronicHamiltonian_eq]
    change star G * (electronicOneBody h + electronicTwoBody g) * G = _
    rw [mul_add, add_mul]
    exact congrArg₂ (· + ·) (orbitalRotation_conj_electronicOneBody h hκ)
      (orbitalRotation_conj_electronicTwoBody g hκ)
  rw [hH_conj, electronicHamiltonian_eq]
  change _ = ⟪slaterDet N ηα ηβ,
    electronicOneBody (transformedOneBody h κ) (slaterDet N ηα ηβ) +
    electronicTwoBody (transformedTwoBody g κ) (slaterDet N ηα ηβ)⟫_ℂ
  rw [inner_add_right]
  let h' := transformedOneBody h κ
  let g' := transformedTwoBody g κ
  let n := slaterConfig N ηα ηβ
  let occα := Finset.univ.filter fun i : Fin N ↦ i.1 < ηα.1
  let occβ := Finset.univ.filter fun i : Fin N ↦ i.1 < ηβ.1
  have hone : ⟪slaterDet N ηα ηβ, electronicOneBody h' (slaterDet N ηα ηβ)⟫_ℂ =
      ((∑ i ∈ occα, h' i i) + (∑ i ∈ occβ, h' i i) : ℝ) := by
    rw [slaterDet_eq, electronicOneBody_eq, oneBodyOp_eq]
    simp_rw [excitation_eq_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      inner_sum, inner_smul_right, Matrix.map_apply, inner_fockBasis_create_annihilate,
      Finset.mul_sum, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero]
    have hsplit : ∀ p q : Fin N,
        (∑ σ : Spin, if p = q ∧ n (p, σ) = true then (h' p q : ℂ) else 0) =
        (if p = q ∧ p.1 < ηα.1 then (h' p q : ℂ) else 0) +
        (if p = q ∧ p.1 < ηβ.1 then (h' p q : ℂ) else 0) := fun p q ↦ by
      rw [Spin.sum_univ]
      simp [n, slaterConfig_alpha, slaterConfig_beta]
    have hrew : (∑ p : Fin N, ∑ q : Fin N,
        ∑ σ : Spin, if p = q ∧ n (p, σ) = true then (h' p q : ℂ) else 0) =
        (∑ p : Fin N, ∑ q : Fin N, if p = q ∧ p.1 < ηα.1 then (h' p q : ℂ) else 0) +
        (∑ p : Fin N, ∑ q : Fin N, if p = q ∧ p.1 < ηβ.1 then (h' p q : ℂ) else 0) := by
      calc (∑ p, ∑ q, ∑ σ, if p = q ∧ n (p, σ) = true then (h' p q : ℂ) else 0)
          = ∑ p, ∑ q, ((if p = q ∧ p.1 < ηα.1 then (h' p q : ℂ) else 0) +
              (if p = q ∧ p.1 < ηβ.1 then (h' p q : ℂ) else 0)) :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hsplit p q
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    change (∑ p : Fin N, ∑ q : Fin N,
        ∑ σ : Spin, if p = q ∧ n (p, σ) = true then (h' p q : ℂ) else 0) = _
    rw [hrew]
    push_cast
    congr 1
    · trans ∑ p : Fin N, if p.1 < ηα.1 then (h' p p : ℂ) else 0
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 < ηα.1
        · simp [hp]
        · simp [hp]
      · simp [occα, Finset.sum_filter]
    · trans ∑ p : Fin N, if p.1 < ηβ.1 then (h' p p : ℂ) else 0
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 < ηβ.1
        · simp [hp]
        · simp [hp]
      · simp [occβ, Finset.sum_filter]
  have htwo : ⟪slaterDet N ηα ηβ, electronicTwoBody g' (slaterDet N ηα ηβ)⟫_ℂ =
      ((1 / 2 : ℝ) *
        ((∑ i ∈ occα, ∑ j ∈ occα, g' i i j j) +
         (∑ i ∈ occβ, ∑ j ∈ occβ, g' i i j j) +
         2 * (∑ i ∈ occα, ∑ j ∈ occβ, g' i i j j) -
         (∑ i ∈ occα, ∑ j ∈ occα, g' i j j i) -
         (∑ i ∈ occβ, ∑ j ∈ occβ, g' i j j i)) : ℝ) := by
    rw [slaterDet_eq]
    unfold electronicTwoBody
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      inner_smul_right, inner_sum, inner_fockBasis_twoBody]
    push_cast
    congr 1
    simp only [Finset.mul_sum, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    have hdir_sum :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          ∑ σ : Spin, ∑ τ : Spin,
            if (i, σ) = (j, σ) ∧ (k, τ) = (l, τ) ∧ n (i, σ) = true ∧ n (k, τ) = true
            then (g' i j k l : ℂ) else 0) =
        (∑ i ∈ occα, ∑ k ∈ occα, (g' i i k k : ℂ)) +
        (∑ i ∈ occβ, ∑ k ∈ occβ, (g' i i k k : ℂ)) +
        2 * (∑ i ∈ occα, ∑ k ∈ occβ, (g' i i k k : ℂ)) := by
      have hterm : ∀ i j k l : Fin N,
          (∑ σ : Spin, ∑ τ : Spin,
            if (i, σ) = (j, σ) ∧ (k, τ) = (l, τ) ∧ n (i, σ) = true ∧ n (k, τ) = true
            then (g' i j k l : ℂ) else 0) =
          (if i = j ∧ k = l ∧ i.1 < ηα.1 ∧ k.1 < ηα.1 then (g' i j k l : ℂ) else 0) +
          (if i = j ∧ k = l ∧ i.1 < ηα.1 ∧ k.1 < ηβ.1 then (g' i j k l : ℂ) else 0) +
          (if i = j ∧ k = l ∧ i.1 < ηβ.1 ∧ k.1 < ηα.1 then (g' i j k l : ℂ) else 0) +
          (if i = j ∧ k = l ∧ i.1 < ηβ.1 ∧ k.1 < ηβ.1 then (g' i j k l : ℂ) else 0) := by
        intro i j k l
        rw [Spin.sum_univ, Spin.sum_univ, Spin.sum_univ]
        simp [n, slaterConfig_alpha, slaterConfig_beta, add_assoc]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcollapse : ∀ (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q],
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            if i = j ∧ k = l ∧ P i ∧ Q k then (g' i j k l : ℂ) else 0) =
          ∑ i ∈ Finset.univ.filter P, ∑ k ∈ Finset.univ.filter Q, (g' i i k k : ℂ) := by
        intro P Q _ _
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : P i
        · simp only [hi, true_and, ↓reduceIte]
          trans ∑ j : Fin N, if i = j then
              ∑ k : Fin N, ∑ l : Fin N, if k = l ∧ Q k then (g' i j k l : ℂ) else 0 else 0
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j <;> simp [hij]
          · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : Q k <;> simp [hk]
        · simp [hi]
      rw [hcollapse, hcollapse, hcollapse, hcollapse]
      have hβα : (∑ i ∈ occβ, ∑ k ∈ occα, (g' i i k k : ℂ)) =
          ∑ i ∈ occα, ∑ k ∈ occβ, (g' i i k k : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact congrArg Complex.ofReal (transformedTwoBody_symm_pair hg κ k k i i)
      change _ + _ + _ + _ = _
      rw [hβα]
      ring
    have hexch_sum :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          ∑ σ : Spin, ∑ τ : Spin,
            if (i, σ) = (l, τ) ∧ (k, τ) = (j, σ) ∧ n (i, σ) = true ∧ n (k, τ) = true
            then (g' i j k l : ℂ) else 0) =
        (∑ i ∈ occα, ∑ j ∈ occα, (g' i j j i : ℂ)) +
        (∑ i ∈ occβ, ∑ j ∈ occβ, (g' i j j i : ℂ)) := by
      have hterm : ∀ i j k l : Fin N,
          (∑ σ : Spin, ∑ τ : Spin,
            if (i, σ) = (l, τ) ∧ (k, τ) = (j, σ) ∧ n (i, σ) = true ∧ n (k, τ) = true
            then (g' i j k l : ℂ) else 0) =
          (if i = l ∧ k = j ∧ i.1 < ηα.1 ∧ k.1 < ηα.1 then (g' i j k l : ℂ) else 0) +
          (if i = l ∧ k = j ∧ i.1 < ηβ.1 ∧ k.1 < ηβ.1 then (g' i j k l : ℂ) else 0) := by
        intro i j k l
        rw [Spin.sum_univ, Spin.sum_univ, Spin.sum_univ]
        simp [n, slaterConfig_alpha, slaterConfig_beta]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcollapse : ∀ (P : Fin N → Prop) [DecidablePred P],
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            if i = l ∧ k = j ∧ P i ∧ P k then (g' i j k l : ℂ) else 0) =
          ∑ i ∈ Finset.univ.filter P, ∑ j ∈ Finset.univ.filter P, (g' i j j i : ℂ) := by
        intro P _
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : P i
        · simp only [hi, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : P j
          · simp only [hj, ↓reduceIte]
            trans ∑ k : Fin N, if k = j then
                ∑ l : Fin N, if i = l then (g' i j k l : ℂ) else 0 else 0
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases hkj : k = j
              · subst hkj; simp [hj]
              · simp [hkj]
            · simp
          · have h0 : ∀ k l : Fin N, ¬ (i = l ∧ k = j ∧ P k) := by
              rintro k l ⟨_, rfl, hk⟩; exact hj hk
            simp [hj, h0]
        · simp [hi]
      rw [hcollapse, hcollapse]
    rw [hdir_sum, hexch_sum]
    simp only [Finset.mul_sum]
    ring
  rw [hone, htwo]
  unfold hartreeFockEnergy
  push_cast
  rfl

/-- Negation symmetry of `E_HF(κ)` (`main.tex:307`): maximizing `E_HF` is equivalent to minimizing
`E_HF` for the negated integrals `(-h, -g)`. -/
theorem hartreeFockEnergy_neg (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1))
    (κ : Matrix (Fin N) (Fin N) ℝ) :
    hartreeFockEnergy (-h) (-g) ηα ηβ κ = -hartreeFockEnergy h g ηα ηβ κ := by
  have h1 : transformedOneBody (-h) κ = -transformedOneBody h κ := by
    ext i j
    simp [transformedOneBody, Finset.sum_neg_distrib]
  have h2 : transformedTwoBody (-g) κ = -transformedTwoBody g κ := by
    ext i j k l
    simp [transformedTwoBody, Finset.sum_neg_distrib]
  unfold hartreeFockEnergy
  rw [h1, h2]
  simp only [Matrix.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

/-- Global Hartree–Fock minimum energy `E_min^(HF)` in sector `(η_α, η_β)` (`main.tex:282`). -/
noncomputable def hfMinEnergy (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1)) : ℝ :=
  sInf (Set.range fun κ : realSkewSymmSubmodule N ↦ hartreeFockEnergy h g ηα ηβ κ.1)

/-- Global Hartree–Fock maximum energy `E_max^(HF)` in sector `(η_α, η_β)` (`main.tex:307`). -/
noncomputable def hfMaxEnergy (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1)) : ℝ :=
  sSup (Set.range fun κ : realSkewSymmSubmodule N ↦ hartreeFockEnergy h g ηα ηβ κ.1)

/-- Global Hartree–Fock spectral range `Δ_μ^(HF) = E_max^(HF) - E_min^(HF)`
(`main.tex:266, 510`, Eq. (22)). -/
noncomputable def hfSpectralRange (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1)) : ℝ :=
  hfMaxEnergy h g ηα ηβ - hfMinEnergy h g ηα ηβ

/-- Maximization via negation (`main.tex:307`): `E_max^(HF)(h, g) = -E_min^(HF)(-h, -g)`. -/
theorem hfMaxEnergy_eq_neg_hfMinEnergy_neg (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (ηα ηβ : Fin (N + 1)) :
    hfMaxEnergy h g ηα ηβ = -hfMinEnergy (-h) (-g) ηα ηβ := by
  unfold hfMaxEnergy hfMinEnergy
  have hset : (Set.range fun κ : realSkewSymmSubmodule N ↦ hartreeFockEnergy (-h) (-g) ηα ηβ κ.1) =
      -(Set.range fun κ : realSkewSymmSubmodule N ↦ hartreeFockEnergy h g ηα ηβ κ.1) := by
    ext x
    simp only [Set.mem_range, Set.mem_neg, hartreeFockEnergy_neg]
    constructor
    · rintro ⟨κ, rfl⟩; exact ⟨κ, by ring⟩
    · rintro ⟨κ, hx⟩; exact ⟨κ, by linarith⟩
  rw [hset, Real.sInf_neg, neg_neg]

/-- Every Hartree–Fock trial energy `E_HF(κ)` lies inside the exact FCI spectral interval
`[E_min^(μ), E_max^(μ)]` of the `(η_α, η_β)` symmetry sector. -/
theorem hartreeFockEnergy_mem_fci_interval {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg_herm : ∀ p q r s, g p q r s = g q p s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q)
    (ηα ηβ : Fin (N + 1)) {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κᵀ = -κ) :
    let hbd := isBlockDiagonal_electronicHamiltonian h g
    (spinNumberDecomp N).sectorSpectralMin (electronicHamiltonian h g) hbd (ηα, ηβ) ≤
      hartreeFockEnergy h g ηα ηβ κ ∧
    hartreeFockEnergy h g ηα ηβ κ ≤
      (spinNumberDecomp N).sectorSpectralMax (electronicHamiltonian h g) hbd (ηα, ηβ) := by
  intro hbd
  let K : Matrix (Fin N) (Fin N) ℂ := -κ.map Complex.ofReal
  have hK : Kᴴ = -K := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Matrix.neg_apply, neg_neg, map_neg, Complex.conj_ofReal]
    have hji := congrFun (congrFun hκ j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using (congrArg Complex.ofReal hji).symm
  let Φ : FockSpace N := orbitalRotation K (slaterDet N ηα ηβ)
  have hΦ_mem : Φ ∈ (spinNumberDecomp N).sector (ηα, ηβ) := by
    have hbdK := isBlockDiagonal_orbitalRotation K
    rw [SymmetryDecomposition.isBlockDiagonal_iff] at hbdK
    have hmem : slaterDet N ηα ηβ ∈ (spinNumberDecomp N).sector (ηα, ηβ) := by
      rw [spinNumberDecomp_sector]; exact slaterDet_mem_spinNumberSector ηα ηβ
    exact hbdK (ηα, ηβ) (slaterDet N ηα ηβ) hmem
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hU := orbitalRotation_mem_unitary hK
    have hsq : ⟪Φ, Φ⟫_ℂ = 1 := by
      dsimp [Φ]
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(star (orbitalRotation K) * orbitalRotation K) (slaterDet N ηα ηβ),
        slaterDet N ηα ηβ⟫_ℂ = 1
      rw [(Unitary.mem_iff.mp hU).1]
      change ⟪slaterDet N ηα ηβ, slaterDet N ηα ηβ⟫_ℂ = 1
      rw [slaterDet_eq, inner_fockBasis]
      simp
    rw [inner_self_eq_norm_sq_to_K] at hsq
    have hre := congrArg RCLike.re hsq
    rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
    nlinarith [norm_nonneg Φ]
  let x : (spinNumberDecomp N).sector (ηα, ηβ) := ⟨Φ, hΦ_mem⟩
  have hx_norm : ‖x‖ = 1 := hΦ_norm
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    norm_num at hx_norm
  have := (spinNumberDecomp N).complete (ηα, ηβ)
  have := (spinNumberDecomp N).nontrivial (ηα, ηβ)
  have hblock_sa : IsSelfAdjoint
      ((spinNumberDecomp N).sectorBlock (electronicHamiltonian h g) hbd (ηα, ηβ)) :=
    (spinNumberDecomp N).isSelfAdjoint_sectorBlock
      (isSelfAdjoint_electronicHamiltonian hh hg_herm) hbd (ηα, ηβ)
  have hray : ((spinNumberDecomp N).sectorBlock (electronicHamiltonian h g) hbd
      (ηα, ηβ)).rayleighQuotient x = hartreeFockEnergy h g ηα ηβ κ := by
    unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
    rw [hx_norm, one_pow, div_one, Submodule.coe_inner,
      SymmetryDecomposition.coe_sectorBlock_apply]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_electronicHamiltonian hh hg_herm)
    change RCLike.re ⟪electronicHamiltonian h g Φ, Φ⟫_ℂ = _
    rw [show ⟪electronicHamiltonian h g Φ, Φ⟫_ℂ = ⟪Φ, electronicHamiltonian h g Φ⟫_ℂ from
      hsym Φ Φ]
    have hexp := hartreeFockEnergy_eq_expectation h hg_pair ηα ηβ hκ
    have hre := congrArg Complex.re hexp
    simpa [Φ, K] using hre.symm
  have hmin := spectralMin_le_rayleighQuotient hblock_sa hx_ne
  have hmax := rayleighQuotient_le_spectralMax hblock_sa hx_ne
  rw [hray] at hmin hmax
  rw [SymmetryDecomposition.sectorSpectralMin_eq, SymmetryDecomposition.sectorSpectralMax_eq]
  exact ⟨hmin, hmax⟩

/-- Variational spectral-range principle (`main.tex:266, 510`, Eq. (22) & Appendix B):
`Δ_μ^(HF) ≤ Δ_μ^(FCI)`. -/
theorem hfSpectralRange_le_fci {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg_herm : ∀ p q r s, g p q r s = g q p s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q)
    (ηα ηβ : Fin (N + 1)) :
    hfSpectralRange h g ηα ηβ ≤
      (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) (ηα, ηβ) := by
  let hbd := isBlockDiagonal_electronicHamiltonian h g
  have hne : (Set.range fun κ : realSkewSymmSubmodule N ↦
      hartreeFockEnergy h g ηα ηβ κ.1).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hmax_le : hfMaxEnergy h g ηα ηβ ≤
      (spinNumberDecomp N).sectorSpectralMax (electronicHamiltonian h g) hbd (ηα, ηβ) := by
    refine csSup_le hne ?_
    rintro _ ⟨κ, rfl⟩
    exact (hartreeFockEnergy_mem_fci_interval hh hg_herm hg_pair ηα ηβ κ.2).2
  have hmin_ge :
      (spinNumberDecomp N).sectorSpectralMin (electronicHamiltonian h g) hbd (ηα, ηβ) ≤
      hfMinEnergy h g ηα ηβ := by
    refine le_csInf hne ?_
    rintro _ ⟨κ, rfl⟩
    exact (hartreeFockEnergy_mem_fci_interval hh hg_herm hg_pair ηα ηβ κ.2).1
  unfold hfSpectralRange
  rw [SymmetryDecomposition.sectorSpectralRange_eq]
  linarith

/-- Local-optimum variational bound (`main.tex:510`, Appendix B): any two real skew-symmetric
orbital parameters `κ_min, κ_max` satisfy `E_HF(κ_max) - E_HF(κ_min) ≤ Δ_μ^(HF) ≤ Δ_μ^(FCI)`. -/
theorem local_hf_diff_le_hfSpectralRange {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : h.IsSymm) (hg_herm : ∀ p q r s, g p q r s = g q p s r)
    (hg_pair : ∀ p q r s, g p q r s = g r s p q)
    (ηα ηβ : Fin (N + 1)) {κ_min κ_max : Matrix (Fin N) (Fin N) ℝ}
    (hmin : κ_minᵀ = -κ_min) (hmax : κ_maxᵀ = -κ_max) :
    hartreeFockEnergy h g ηα ηβ κ_max - hartreeFockEnergy h g ηα ηβ κ_min ≤
      hfSpectralRange h g ηα ηβ ∧
    hfSpectralRange h g ηα ηβ ≤
      (spinNumberDecomp N).sectorSpectralRange (electronicHamiltonian h g)
        (isBlockDiagonal_electronicHamiltonian h g) (ηα, ηβ) := by
  let hbd := isBlockDiagonal_electronicHamiltonian h g
  have hbddAbove : BddAbove (Set.range fun κ : realSkewSymmSubmodule N ↦
      hartreeFockEnergy h g ηα ηβ κ.1) := by
    refine ⟨(spinNumberDecomp N).sectorSpectralMax (electronicHamiltonian h g) hbd (ηα, ηβ), ?_⟩
    rintro _ ⟨κ, rfl⟩
    exact (hartreeFockEnergy_mem_fci_interval hh hg_herm hg_pair ηα ηβ κ.2).2
  have hbddBelow : BddBelow (Set.range fun κ : realSkewSymmSubmodule N ↦
      hartreeFockEnergy h g ηα ηβ κ.1) := by
    refine ⟨(spinNumberDecomp N).sectorSpectralMin (electronicHamiltonian h g) hbd (ηα, ηβ), ?_⟩
    rintro _ ⟨κ, rfl⟩
    exact (hartreeFockEnergy_mem_fci_interval hh hg_herm hg_pair ηα ηβ κ.2).1
  have h1 : hartreeFockEnergy h g ηα ηβ κ_max ≤ hfMaxEnergy h g ηα ηβ :=
    le_csSup hbddAbove ⟨⟨κ_max, hmax⟩, rfl⟩
  have h2 : hfMinEnergy h g ηα ηβ ≤ hartreeFockEnergy h g ηα ηβ κ_min :=
    csInf_le hbddBelow ⟨⟨κ_min, hmin⟩, rfl⟩
  refine ⟨?_, hfSpectralRange_le_fci hh hg_herm hg_pair ηα ηβ⟩
  unfold hfSpectralRange
  linarith

/-- Real skew-symmetric parameter count (`main.tex:307`): the space of real `N × N`
skew-symmetric matrices has dimension `N(N - 1) / 2`. -/
theorem finrank_realSkewSymmSubmodule (N : ℕ) :
    Module.finrank ℝ (realSkewSymmSubmodule N) = N * (N - 1) / 2 := by
  let U := {p : Fin N × Fin N // p.1 < p.2}
  let e : realSkewSymmSubmodule N ≃ₗ[ℝ] (U → ℝ) :=
    { toFun := fun κ p ↦ κ.1 p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦
        ⟨Matrix.of fun i j ↦
            if hij : i < j then v ⟨(i, j), hij⟩
            else if hji : j < i then -v ⟨(j, i), hji⟩
            else 0, by
          ext i j
          simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
            simp [hij, hnot]
          · simp
          · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji)
            simp [hji, hnot]⟩
      left_inv := fun ⟨κ, hκ⟩ ↦ by
        apply Subtype.ext
        ext i j
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij]
        · have hdiag := congrFun (congrFun hκ i) i
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
          have h0 : κ i i = 0 := by linarith
          simp [h0]
        · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji)
          have hji_eq := congrFun (congrFun hκ i) j
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hji_eq
          simp only [hnot, hji, ↓reduceDIte]
          linarith
      right_inv := fun v ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]
  have hcard : 2 * Fintype.card U = N * (N - 1) := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
        ∑ k ∈ Finset.range N, k := by
      have h1 : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
          ((Finset.range N).sigma fun k ↦ Finset.range k).card := by
        refine Finset.card_bij (fun p _ ↦ ⟨p.2.1, p.1.1⟩) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
          simp only [Finset.mem_sigma, Finset.mem_range]
          exact ⟨j.2, hp⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          simp only [Sigma.mk.injEq, heq_eq_eq] at heq
          exact Prod.ext (Fin.ext heq.2) (Fin.ext heq.1)
        · intro ⟨j, i⟩ hji
          simp only [Finset.mem_sigma, Finset.mem_range] at hji
          refine ⟨(⟨i, lt_trans hji.2 hji.1⟩, ⟨j, hji.1⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hji.2
      rw [h1, Finset.card_sigma]
      simp
    rw [hbij]
    clear hbij e U
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

end OrbitalOptimization

section LowdinPreOrthogonalization

/-- Löwdin symmetric inverse square root `S^{-1/2}` of a real symmetric positive definite overlap
matrix `S` (`main.tex:300-306`, Eqs. (27)–(28)). -/
noncomputable def lowdinInvSqrt {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) :
    Matrix (Fin N) (Fin N) ℝ :=
  let U : Matrix (Fin N) (Fin N) ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  U * Matrix.diagonal (fun k ↦ (Real.sqrt (hS.isHermitian.eigenvalues k))⁻¹) * Uᵀ

/-- The Löwdin inverse square root `S^{-1/2}` is symmetric. -/
theorem isSymm_lowdinInvSqrt {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) :
    (lowdinInvSqrt hS).IsSymm := by
  unfold lowdinInvSqrt
  dsimp only
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Fundamental Löwdin orthogonalization identity: `S^{-1/2} S S^{-1/2} = I` (`main.tex:300`). -/
theorem lowdinInvSqrt_mul_overlap_mul {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) :
    lowdinInvSqrt hS * S * lowdinInvSqrt hS = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let d : Fin N → ℝ := hS.isHermitian.eigenvalues
  let dInvSqrt : Fin N → ℝ := fun k ↦ (Real.sqrt (d k))⁻¹
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_left : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hS.isHermitian.eigenvectorUnitary.2
    simpa [U, hstar] using h
  have hU_right : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hS.isHermitian.eigenvectorUnitary.2
    simpa [U, hstar] using h
  have hspec : S = U * Matrix.diagonal d * Uᵀ := by
    have hs := hS.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, hstar, Matrix.mul_assoc] using hs
  have hdiag : Matrix.diagonal dInvSqrt * Matrix.diagonal d * Matrix.diagonal dInvSqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext k
    have hpos : 0 < d k := hS.eigenvalues_pos k
    have hsq : Real.sqrt (d k) * Real.sqrt (d k) = d k := Real.mul_self_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (d k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    dsimp [dInvSqrt]
    field_simp [hne]
    linarith [hsq]
  calc lowdinInvSqrt hS * S * lowdinInvSqrt hS
      = (U * Matrix.diagonal dInvSqrt * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) *
          (U * Matrix.diagonal dInvSqrt * Uᵀ) := by rw [← hspec]; rfl
    _ = U * Matrix.diagonal dInvSqrt * (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) *
          Matrix.diagonal dInvSqrt * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal dInvSqrt * Matrix.diagonal d * Matrix.diagonal dInvSqrt) * Uᵀ := by
          rw [hU_left]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := hU_right

/-- Pre-orthogonalized one-electron integrals (`main.tex:301`, Eq. (27)):
`h_{pq} = ∑_{μ,ν} h_{μν} [S^{-1/2}]_{μp} [S^{-1/2}]_{νq}`. -/
noncomputable def preorthOneBody {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (h_ao : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦
    ∑ μ : Fin N, ∑ ν : Fin N, h_ao μ ν * lowdinInvSqrt hS μ p * lowdinInvSqrt hS ν q

/-- Pre-orthogonalized two-electron integrals (`main.tex:302-305`, Eq. (28)):
`g_{pqrs} = ∑_{μ,ν,ρ,σ} g_{μνρσ} [S^{-1/2}]_{μp} [S^{-1/2}]_{νq} [S^{-1/2}]_{ρr} [S^{-1/2}]_{σs}`
defined via the Löwdin inverse square root `S^{-1/2}`. -/
noncomputable def preorthTwoBody {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (g_ao : Fin N → Fin N → Fin N → Fin N → ℝ) : Fin N → Fin N → Fin N → Fin N → ℝ :=
  fun p q r s ↦
    ∑ μ : Fin N, ∑ ν : Fin N, ∑ ρ : Fin N, ∑ σ : Fin N,
      g_ao μ ν ρ σ * lowdinInvSqrt hS μ p * lowdinInvSqrt hS ν q *
        lowdinInvSqrt hS ρ r * lowdinInvSqrt hS σ s

/-- Symmetric pre-orthogonalization preserves one-electron integral symmetry `h_{pq} = h_{qp}`. -/
theorem isSymm_preorthOneBody {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {h_ao : Matrix (Fin N) (Fin N) ℝ} (hh : h_ao.IsSymm) :
    (preorthOneBody hS h_ao).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, preorthOneBody, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  have hμν := congrFun (congrFun hh μ) ν
  simp only [Matrix.transpose_apply] at hμν
  rw [hμν]
  ring

/-- Symmetric pre-orthogonalization preserves two-electron Hermiticity symmetry
`g_{pqrs} = g_{qpsr}`. -/
theorem preorthTwoBody_herm_symm {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {g_ao : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : ∀ μ ν ρ σ, g_ao μ ν ρ σ = g_ao ν μ σ ρ) (p q r s : Fin N) :
    preorthTwoBody hS g_ao p q r s = preorthTwoBody hS g_ao q p s r := by
  unfold preorthTwoBody
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [hg μ ν ρ σ]
  ring

/-- Symmetric pre-orthogonalization preserves two-electron particle-exchange symmetry
`g_{pqrs} = g_{rspq}`. -/
theorem preorthTwoBody_pair_symm {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {g_ao : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : ∀ μ ν ρ σ, g_ao μ ν ρ σ = g_ao ρ σ μ ν) (p q r s : Fin N) :
    preorthTwoBody hS g_ao p q r s = preorthTwoBody hS g_ao r s p q := by
  unfold preorthTwoBody
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hg μ ν ρ σ]; ring

end LowdinPreOrthogonalization

end Papers.arxiv_2403_04737

end
