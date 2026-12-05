module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v1),
   https://arxiv.org/abs/2401.00699v1, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00699.SimplicialComplex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Tactic

/-!
# Discrete-Time Fourier Quantum Walk on Simplicial Complexes

This module formalizes Section 4.1 of Euijun Song (arXiv:2401.00699v1): the translation-state
Hilbert space `\mathcal{H}` and its orthonormal basis `|\sigma_i \to \sigma_j\rangle`, the
Fourier coin operator `C = \bigoplus_i F_{\sigma_i}` and its entanglement property, the shift
operator `S` and its `2 × 2` swap-block decomposition, and the unitary time-evolution operator
`U = SC`.

## Main declarations

* `Papers.arxiv_2401_00699.TransState`, `Papers.arxiv_2401_00699.LowerNeighbor`,
  `Papers.arxiv_2401_00699.WalkHilbertSpace`, `Papers.arxiv_2401_00699.LocalWalkSpace`,
  `Papers.arxiv_2401_00699.transKet`, `Papers.arxiv_2401_00699.ket`,
  `Papers.arxiv_2401_00699.finrank_walkHilbertSpace`,
  `Papers.arxiv_2401_00699.sum_norm_sq_state_eq_one`: translation-state Hilbert space and
  orthonormal basis.
* `Papers.arxiv_2401_00699.canonicalCellLinearOrder`,
  `Papers.arxiv_2401_00699.canonicalLowerNeighborEquiv`,
  `Papers.arxiv_2401_00699.fourierCoinBlock`,
  `Papers.arxiv_2401_00699.fourierCoinBlock_mem_unitaryGroup`,
  `Papers.arxiv_2401_00699.coinMatrixOf`, `Papers.arxiv_2401_00699.coinMatrix`,
  `Papers.arxiv_2401_00699.coinMatrixOf_mem_unitaryGroup`,
  `Papers.arxiv_2401_00699.coinMatrixOf_ket_entanglement`: Fourier coin blocks and operator.
* `Papers.arxiv_2401_00699.shiftMatrix`,
  `Papers.arxiv_2401_00699.shiftMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2401_00699.UnorderedLowerPair`,
  `Papers.arxiv_2401_00699.transStateEquivPairProdFinTwo`,
  `Papers.arxiv_2401_00699.shiftMatrix_reindex_eq_swapBlocks`: shift operator and `2 × 2`
  swap-block decomposition.
* `Papers.arxiv_2401_00699.walkMatrixOf`, `Papers.arxiv_2401_00699.walkMatrix`,
  `Papers.arxiv_2401_00699.walkOpOf`, `Papers.arxiv_2401_00699.walkOp`,
  `Papers.arxiv_2401_00699.walkOp_prob_sum_eq_one`,
  `Papers.arxiv_2401_00699.walkMatrix_pow_toEuclideanLin_eq`: unitary walk evolution `U = SC`.

## Source correspondence

* `Manuscript_QW.tex` (arXiv:2401.00699v1), Section 4.1 (`secqw`, lines 174-207).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset
open scoped InnerProductSpace Matrix

section HilbertSpace

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)

/-- Directed lower-adjacency pairs `(σ, τ)` with `σ \smile τ`, indexing the translation-state
basis `|σ → τ⟩`. -/
abbrev TransState := { p : K.RealizationCell n × K.RealizationCell n // LowerAdj K p.1 p.2 }

/-- Type of lower-adjacent neighbors `τ` of an `n`-simplex `σ`. -/
abbrev LowerNeighbor (σ : K.RealizationCell n) := { τ : K.RealizationCell n // LowerAdj K σ τ }

/-- Total Hilbert space `\mathcal{H}` spanned by all translation states `|σ → τ⟩`. -/
abbrev WalkHilbertSpace := EuclideanSpace ℂ (TransState K n)

/-- Local Hilbert space `\mathcal{H}_\sigma` spanned by translation states starting at `σ`. -/
abbrev LocalWalkSpace (σ : K.RealizationCell n) := EuclideanSpace ℂ (LowerNeighbor K n σ)

/-- Equivalence decomposing `TransState K n` as a sigma type over base simplices `σ`. -/
def transStateSigmaEquiv :
    TransState K n ≃ Σ σ : K.RealizationCell n, LowerNeighbor K n σ where
  toFun e := ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem transStateSigmaEquiv_apply (e : TransState K n) :
    transStateSigmaEquiv K n e = ⟨e.1.1, ⟨e.1.2, e.2⟩⟩ := by rfl

@[simp]
theorem transStateSigmaEquiv_symm_apply (p : Σ σ : K.RealizationCell n, LowerNeighbor K n σ) :
    (transStateSigmaEquiv K n).symm p = ⟨(p.1, p.2.1), p.2.2⟩ := by rfl

/-- Isometric direct-sum decomposition of `\mathcal{H}` into
`\bigoplus_\sigma \mathcal{H}_\sigma`. -/
def walkHilbertSpaceEquivPiLp [Fintype (TransState K n)] [Fintype (K.RealizationCell n)]
    [∀ σ : K.RealizationCell n, Fintype (LowerNeighbor K n σ)] :
    WalkHilbertSpace K n ≃ₗᵢ[ℂ]
      PiLp 2 (fun σ : K.RealizationCell n ↦ LocalWalkSpace K n σ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (transStateSigmaEquiv K n)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ _ ↦ ℂ)

section

variable [Finite (TauCeti.SetLike.Face K)]

/-- Equivalence between `LowerNeighbor K n σ` and elements of `lowerNeighborhood K n σ`. -/
def lowerNeighborEquiv (σ : K.RealizationCell n) :
    LowerNeighbor K n σ ≃ lowerNeighborhood K n σ where
  toFun τ := ⟨τ.1, (mem_lowerNeighborhood_iff K n σ τ.1).mpr τ.2⟩
  invFun τ := ⟨τ.1, (mem_lowerNeighborhood_iff K n σ τ.1).mp τ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem lowerNeighborEquiv_apply (σ : K.RealizationCell n) (τ : LowerNeighbor K n σ) :
    (lowerNeighborEquiv K n σ τ : K.RealizationCell n) = τ.1 := by rfl

@[simp]
theorem lowerNeighborEquiv_symm_apply (σ : K.RealizationCell n)
    (τ : lowerNeighborhood K n σ) :
    ((lowerNeighborEquiv K n σ).symm τ : K.RealizationCell n) = τ.1 := by rfl

/-- The number of lower neighbors of `σ` equals `(lowerNeighborhood K n σ).card`. -/
theorem card_lowerNeighbor_eq_card_lowerNeighborhood (σ : K.RealizationCell n)
    [Fintype (LowerNeighbor K n σ)] :
    Fintype.card (LowerNeighbor K n σ) = (lowerNeighborhood K n σ).card := by
  classical
  rw [Fintype.card_congr (lowerNeighborEquiv K n σ), Fintype.card_coe]

/-- The number of translation states equals the total lower volume `totalLowerDegree K n`. -/
theorem card_transState_eq_totalLowerDegree [Fintype (TransState K n)] :
    Fintype.card (TransState K n) = totalLowerDegree K n := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell n)
  let _ : ∀ σ : K.RealizationCell n, Fintype (LowerNeighbor K n σ) :=
    fun σ ↦ Fintype.ofFinite (LowerNeighbor K n σ)
  rw [Fintype.card_congr (transStateSigmaEquiv K n), Fintype.card_sigma, totalLowerDegree_def]
  exact Finset.sum_congr rfl fun σ _ ↦ card_lowerNeighbor_eq_card_lowerNeighborhood K n σ

/-- The dimension of `\mathcal{H}_\sigma` is `|\mathcal{N}^l(\sigma)|`. -/
theorem finrank_localWalkSpace (σ : K.RealizationCell n) :
    Module.finrank ℂ (LocalWalkSpace K n σ) = (lowerNeighborhood K n σ).card := by
  let _ := Fintype.ofFinite (LowerNeighbor K n σ)
  rw [finrank_euclideanSpace, card_lowerNeighbor_eq_card_lowerNeighborhood]

/-- The dimension of the total Hilbert space `\mathcal{H}` equals `m_n`. -/
theorem finrank_walkHilbertSpace :
    Module.finrank ℂ (WalkHilbertSpace K n) = totalLowerDegree K n := by
  let _ := Fintype.ofFinite (TransState K n)
  rw [finrank_euclideanSpace, card_transState_eq_totalLowerDegree]

end

section

variable [Fintype (TransState K n)]

/-- Standard basis translation state `|e⟩` in `WalkHilbertSpace K n`. -/
def transKet (e : TransState K n) : WalkHilbertSpace K n :=
  EuclideanSpace.basisFun (TransState K n) ℂ e

theorem transKet_def (e : TransState K n) :
    transKet K n e = EuclideanSpace.basisFun (TransState K n) ℂ e := by rfl

@[simp]
theorem transKet_apply_self (e : TransState K n) : transKet K n e e = 1 := by
  classical
  rw [transKet_def, EuclideanSpace.basisFun_apply]; simp

@[simp]
theorem transKet_apply_of_ne {e₁ e₂ : TransState K n} (h : e₂ ≠ e₁) :
    transKet K n e₁ e₂ = 0 := by
  classical
  rw [transKet_def, EuclideanSpace.basisFun_apply]; simp [h]

theorem transKet_apply [DecidableEq (TransState K n)] (e₁ e₂ : TransState K n) :
    transKet K n e₁ e₂ = if e₂ = e₁ then 1 else 0 := by
  rw [transKet_def, EuclideanSpace.basisFun_apply]; simp [PiLp.single_apply]

/-- The translation-state basis vectors are orthonormal. -/
theorem transKet_orthonormal [DecidableEq (TransState K n)] (e₁ e₂ : TransState K n) :
    ⟪transKet K n e₁, transKet K n e₂⟫_ℂ = if e₁ = e₂ then 1 else 0 := by
  rw [transKet_def]; exact (EuclideanSpace.basisFun (TransState K n) ℂ).inner_eq_ite e₁ e₂

@[simp]
theorem norm_transKet (e : TransState K n) : ‖transKet K n e‖ = 1 := by
  rw [transKet_def]; exact (EuclideanSpace.basisFun (TransState K n) ℂ).norm_eq_one e

@[simp]
theorem inner_transKet_left (e : TransState K n) (ψ : WalkHilbertSpace K n) :
    ⟪transKet K n e, ψ⟫_ℂ = ψ e := by rw [transKet_def, EuclideanSpace.basisFun_inner]

theorem inner_transKet_right (ψ : WalkHilbertSpace K n) (e : TransState K n) :
    ⟪ψ, transKet K n e⟫_ℂ = starRingEnd ℂ (ψ e) := by
  rw [← inner_conj_symm, inner_transKet_left]

/-- Named translation ket `|σ → τ⟩` for a lower-adjacent pair `σ \smile τ`. -/
def ket (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ) : WalkHilbertSpace K n :=
  transKet K n ⟨(σ, τ), h⟩

theorem ket_def (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ) :
    ket K n σ τ h = transKet K n ⟨(σ, τ), h⟩ := by rfl

@[simp]
theorem norm_ket (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ) : ‖ket K n σ τ h‖ = 1 := by
  rw [ket_def, norm_transKet]

@[simp]
theorem inner_ket_left (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ)
    (ψ : WalkHilbertSpace K n) : ⟪ket K n σ τ h, ψ⟫_ℂ = ψ ⟨(σ, τ), h⟩ := by
  rw [ket_def, inner_transKet_left]

theorem ket_orthonormal [DecidableEq (K.RealizationCell n)] (σ₁ τ₁ σ₂ τ₂ : K.RealizationCell n)
    (h₁ : LowerAdj K σ₁ τ₁) (h₂ : LowerAdj K σ₂ τ₂) :
    ⟪ket K n σ₁ τ₁ h₁, ket K n σ₂ τ₂ h₂⟫_ℂ = if (σ₁, τ₁) = (σ₂, τ₂) then 1 else 0 := by
  classical
  rw [ket_def, ket_def, transKet_orthonormal]
  by_cases hp : (σ₁, τ₁) = (σ₂, τ₂) <;> simp [hp]

/-- Expansion of any state `ψ` in the translation-state basis `|e⟩`. -/
theorem walkHilbertSpace_state_expansion (ψ : WalkHilbertSpace K n) :
    ψ = ∑ e : TransState K n, ψ e • transKet K n e := by
  simpa [transKet_def, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (TransState K n) ℂ).sum_repr' ψ).symm

/-- Inner product `⟨ψ, ψ⟩` equals the sum of squared moduli of translation amplitudes. -/
theorem inner_self_eq_sum_norm_sq (ψ : WalkHilbertSpace K n) :
    ⟪ψ, ψ⟫_ℂ = ∑ e : TransState K n, ((‖ψ e‖ ^ 2 : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Normalization condition: for a unit state `‖ψ‖ = 1`, the squared amplitudes sum to `1`. -/
theorem sum_norm_sq_state_eq_one (ψ : WalkHilbertSpace K n) (hψ : ‖ψ‖ = 1) :
    ∑ e : TransState K n, ‖ψ e‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]

end

end HilbertSpace

section FourierBlock

/-- Local `d × d` Fourier coin matrix with entries `(√d)⁻¹ * exp(2πi α β / d)`. -/
def fourierCoinBlock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun (β α : Fin d) ↦
    (Real.sqrt d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (β : ℂ) / (d : ℂ))

theorem fourierCoinBlock_def (d : ℕ) :
    fourierCoinBlock d = Matrix.of fun (β α : Fin d) ↦
      (Real.sqrt d : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (β : ℂ) / (d : ℂ)) := by rfl

@[simp]
theorem fourierCoinBlock_apply (d : ℕ) (β α : Fin d) :
    fourierCoinBlock d β α = (Real.sqrt d : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (β : ℂ) / (d : ℂ)) := by rfl

private lemma sum_pos_exp_fin_eq_ite {d : ℕ} [NeZero d] (k : ℤ) :
    ∑ r : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (d : ℂ)) =
      if (d : ℤ) ∣ k then (d : ℂ) else 0 := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have h1 (r : Fin d) :
        Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (m : ℂ)) * (r : ℂ) / (d : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((d : ℂ) * (m : ℂ)) * (r : ℂ) / (d : ℂ) =
          ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hdne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (d : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (k : ℂ) / (d : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
      exact hk ⟨m, by exact_mod_cast (show (k : ℂ) = (d : ℂ) * (m : ℂ) by rw [← hkm]; field_simp)⟩
    have hzd : z ^ d = 1 := by
      rw [← hz_pow d, show 2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (d : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hdne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (d : ℂ)) =
        ∑ r ∈ Finset.range d, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzd, sub_self, zero_div]

/-- Unitarity of the local Fourier coin block: `Fᴴ F = 1` for `d ≠ 0`. -/
theorem fourierCoinBlock_conjTranspose_mul_self (d : ℕ) [NeZero d] :
    (fourierCoinBlock d)ᴴ * fourierCoinBlock d = 1 := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsqrt_sq : ((Real.sqrt d : ℂ)⁻¹) * ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (r : Fin d) :
      (fourierCoinBlock d)ᴴ i r * fourierCoinBlock d r j =
        (d : ℂ)⁻¹ * Complex.exp
          (2 * Real.pi * Complex.I * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (r : ℂ) / (d : ℂ)) := by
    simp only [Matrix.conjTranspose_apply, fourierCoinBlock_apply, RCLike.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [show starRingEnd ℂ (2 * Real.pi * Complex.I * (i : ℂ) * (r : ℂ) / (d : ℂ)) =
        -(2 * Real.pi * Complex.I * (i : ℂ) * (r : ℂ) / (d : ℂ)) by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring,
      mul_mul_mul_comm, hsqrt_sq, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_pos_exp_fin_eq_ite]
  have hdvd : (d : ℤ) ∣ ((j : ℤ) - (i : ℤ)) ↔ i = j :=
    ⟨fun ⟨m, hm⟩ ↦ Fin.ext <| by
      have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr i.2, Int.ofNat_lt.mpr j.2]
      rw [hm0, mul_zero] at hm; omega, fun h ↦ by subst h; simp⟩
  by_cases hij : i = j <;> simp [hdvd, hij, hdne]

/-- For `d ≠ 0`, `fourierCoinBlock d` lies in `Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem fourierCoinBlock_mem_unitaryGroup (d : ℕ) [NeZero d] :
    fourierCoinBlock d ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (fourierCoinBlock_conjTranspose_mul_self d)

end FourierBlock

section FourierCoin

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)

/-- Deterministic linear order on `n`-simplices obtained by sorting their vertex sets.
Defined as a plain `def` (not a global `instance`) to avoid polluting `TauCeti` types. -/
@[instance_reducible]
def canonicalCellLinearOrder [LinearOrder ι] : LinearOrder (K.RealizationCell n) :=
  LinearOrder.lift' (fun σ : K.RealizationCell n ↦ σ.1.1.sort (· ≤ ·)) fun σ τ h ↦ by
    dsimp only at h
    apply RealizationCell.ext
    rw [← Finset.sort_toFinset σ.1.1 (· ≤ ·), ← Finset.sort_toFinset τ.1.1 (· ≤ ·), h]

section

variable [Finite (TauCeti.SetLike.Face K)]

/-- Canonical deterministic enumeration of `LowerNeighbor K n σ` by `Fin d`. -/
def canonicalLowerNeighborEquiv [LinearOrder ι] (σ : K.RealizationCell n) :
    Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ :=
  let _ := canonicalCellLinearOrder K n
  ((lowerNeighborhood K n σ).orderIsoOfFin rfl).toEquiv.trans (lowerNeighborEquiv K n σ).symm

/-- Block-diagonal Fourier coin matrix `C = \bigoplus_i F_{\sigma_i}` parameterized by local
neighborhood enumerations `enum`. -/
def coinMatrixOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    Matrix (TransState K n) (TransState K n) ℂ :=
  let _ := Classical.decEq (K.RealizationCell n)
  Matrix.of fun e₁ e₂ ↦
    if h : e₁.1.1 = e₂.1.1 then
      fourierCoinBlock (lowerNeighborhood K n e₁.1.1).card
        ((enum e₁.1.1).symm ⟨e₁.1.2, e₁.2⟩) ((enum e₁.1.1).symm ⟨e₂.1.2, h ▸ e₂.2⟩)
    else 0

theorem coinMatrixOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    [DecidableEq (K.RealizationCell n)] :
    coinMatrixOf K n enum = Matrix.of fun e₁ e₂ ↦
      if h : e₁.1.1 = e₂.1.1 then
        fourierCoinBlock (lowerNeighborhood K n e₁.1.1).card
          ((enum e₁.1.1).symm ⟨e₁.1.2, e₁.2⟩) ((enum e₁.1.1).symm ⟨e₂.1.2, h ▸ e₂.2⟩)
      else 0 := by
  ext e₁ e₂; simp only [coinMatrixOf, Matrix.of_apply]; split_ifs <;> rfl

theorem coinMatrixOf_apply_same
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {σ : K.RealizationCell n} {e₁ e₂ : TransState K n} (h₁ : e₁.1.1 = σ) (h₂ : e₂.1.1 = σ) :
    coinMatrixOf K n enum e₁ e₂ = fourierCoinBlock (lowerNeighborhood K n σ).card
      ((enum σ).symm ⟨e₁.1.2, h₁ ▸ e₁.2⟩) ((enum σ).symm ⟨e₂.1.2, h₂ ▸ e₂.2⟩) := by
  subst h₁
  classical
  rw [coinMatrixOf_def, Matrix.of_apply]
  split_ifs with h <;> [rfl; exact (h h₂.symm).elim]

@[simp]
theorem coinMatrixOf_apply_of_ne
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {e₁ e₂ : TransState K n} (h : e₁.1.1 ≠ e₂.1.1) : coinMatrixOf K n enum e₁ e₂ = 0 := by
  classical
  rw [coinMatrixOf_def, Matrix.of_apply, dite_eq_right_iff.mpr]
  exact (h · |>.elim)

/-- Canonical Fourier coin matrix `C` using `canonicalLowerNeighborEquiv`. -/
def coinMatrix [LinearOrder ι] : Matrix (TransState K n) (TransState K n) ℂ :=
  coinMatrixOf K n (canonicalLowerNeighborEquiv K n)

theorem coinMatrix_def [LinearOrder ι] :
    coinMatrix K n = coinMatrixOf K n (canonicalLowerNeighborEquiv K n) := by rfl

private def transStateFinEquiv
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    TransState K n ≃ Σ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card :=
  (transStateSigmaEquiv K n).trans (Equiv.sigmaCongrRight fun σ ↦ (enum σ).symm)

private lemma transStateFinEquiv_symm_apply
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ : K.RealizationCell n) (γ : Fin (lowerNeighborhood K n σ).card) :
    (transStateFinEquiv K n enum).symm ⟨σ, γ⟩ = ⟨(σ, (enum σ γ).1), (enum σ γ).2⟩ := by rfl

section

variable [Fintype (TransState K n)] [DecidableEq (TransState K n)]

/-- Unitarity of the parameterized Fourier coin matrix: `Cᴴ C = 1`. -/
theorem coinMatrixOf_conjTranspose_mul_self
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    (coinMatrixOf K n enum)ᴴ * coinMatrixOf K n enum = 1 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell n)
  ext e₁ e₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hbase : e₁.1.1 = e₂.1.1
  · let σ := e₁.1.1
    have h₁ : e₁.1.1 = σ := rfl
    have h₂ : e₂.1.1 = σ := hbase.symm
    let α₁ : Fin (lowerNeighborhood K n σ).card := (enum σ).symm ⟨e₁.1.2, h₁ ▸ e₁.2⟩
    let α₂ : Fin (lowerNeighborhood K n σ).card := (enum σ).symm ⟨e₂.1.2, h₂ ▸ e₂.2⟩
    have hne_zero : NeZero (lowerNeighborhood K n σ).card := ⟨(Fin.pos α₁).ne'⟩
    have hsum :
        (∑ k : TransState K n,
          (coinMatrixOf K n enum)ᴴ e₁ k * coinMatrixOf K n enum k e₂) =
        ∑ p : Σ ρ : K.RealizationCell n, Fin (lowerNeighborhood K n ρ).card,
          star (coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm p) e₁) *
            coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm p) e₂ := by
      refine Fintype.sum_equiv (transStateFinEquiv K n enum) _ _ fun k ↦ ?_
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Equiv.symm_apply_apply]
    rw [hsum, Fintype.sum_sigma]
    have houter : ∀ ρ : K.RealizationCell n, ρ ≠ σ →
        (∑ γ : Fin (lowerNeighborhood K n ρ).card,
          star (coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm ⟨ρ, γ⟩) e₁) *
            coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm ⟨ρ, γ⟩) e₂) = 0 :=
      fun ρ hρ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        rw [transStateFinEquiv_symm_apply, coinMatrixOf_apply_of_ne K n enum hρ, star_zero,
          zero_mul]
    rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ houter ρ hρ)
      (fun h ↦ (h (Finset.mem_univ σ)).elim)]
    have hinner :
        (∑ γ : Fin (lowerNeighborhood K n σ).card,
          star (coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm ⟨σ, γ⟩) e₁) *
            coinMatrixOf K n enum ((transStateFinEquiv K n enum).symm ⟨σ, γ⟩) e₂) =
        ((fourierCoinBlock (lowerNeighborhood K n σ).card)ᴴ *
          fourierCoinBlock (lowerNeighborhood K n σ).card) α₁ α₂ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hk {e : TransState K n} (he : e.1.1 = σ) :
          coinMatrixOf K n enum ⟨(σ, (enum σ γ).1), (enum σ γ).2⟩ e =
            fourierCoinBlock (lowerNeighborhood K n σ).card γ ((enum σ).symm ⟨e.1.2, he ▸ e.2⟩) :=
        (coinMatrixOf_apply_same K n enum (σ := σ)
          (e₁ := ⟨(σ, (enum σ γ).1), (enum σ γ).2⟩) rfl he).trans <| by
          congr 2; exact Equiv.symm_apply_apply (enum σ) γ
      rw [transStateFinEquiv_symm_apply, hk h₁, hk h₂, Matrix.conjTranspose_apply,
        RCLike.star_def]
    rw [hinner, fourierCoinBlock_conjTranspose_mul_self, Matrix.one_apply]
    have hiff : α₁ = α₂ ↔ e₁ = e₂ :=
      ⟨fun hα ↦ Subtype.ext (Prod.ext hbase (congrArg Subtype.val ((enum σ).symm.injective hα))),
       fun he ↦ by subst he; rfl⟩
    by_cases hα : α₁ = α₂
    · simp [hα, hiff.mp hα]
    · have he : e₁ ≠ e₂ := fun he ↦ hα (hiff.mpr he); simp [hα, he]
  · have hne : e₁ ≠ e₂ := fun h ↦ hbase (congrArg (fun x ↦ x.1.1) h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
    by_cases hk1 : k.1.1 = e₁.1.1
    · have hk2 : k.1.1 ≠ e₂.1.1 := hk1 ▸ hbase
      rw [coinMatrixOf_apply_of_ne K n enum hk2, mul_zero]
    · rw [coinMatrixOf_apply_of_ne K n enum hk1, map_zero, zero_mul]

/-- The parameterized Fourier coin matrix is unitary. -/
theorem coinMatrixOf_mem_unitaryGroup
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    coinMatrixOf K n enum ∈ Matrix.unitaryGroup (TransState K n) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (coinMatrixOf_conjTranspose_mul_self K n enum)

/-- The canonical Fourier coin matrix `coinMatrix K n` is unitary. -/
theorem coinMatrix_mem_unitaryGroup [LinearOrder ι] :
    coinMatrix K n ∈ Matrix.unitaryGroup (TransState K n) ℂ :=
  coinMatrixOf_mem_unitaryGroup K n (canonicalLowerNeighborEquiv K n)

/-- Action of the Fourier coin operator on a basis translation state `|σ → τ_α⟩`. -/
theorem coinMatrixOf_toEuclideanCLM_ket
    (enum : ∀ ρ : K.RealizationCell n, Fin (lowerNeighborhood K n ρ).card ≃ LowerNeighbor K n ρ)
    (σ : K.RealizationCell n) (α : Fin (lowerNeighborhood K n σ).card) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (coinMatrixOf K n enum)
        (ket K n σ (enum σ α).1 (enum σ α).2) =
      ∑ β : Fin (lowerNeighborhood K n σ).card,
        fourierCoinBlock (lowerNeighborhood K n σ).card β α •
          ket K n σ (enum σ β).1 (enum σ β).2 := by
  classical
  ext e
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hL : (∑ j : TransState K n,
      coinMatrixOf K n enum e j * ket K n σ (enum σ α).1 (enum σ α).2 j) =
      coinMatrixOf K n enum e ⟨(σ, (enum σ α).1), (enum σ α).2⟩ := by
    rw [Finset.sum_eq_single ⟨(σ, (enum σ α).1), (enum σ α).2⟩]
    · rw [ket_def, transKet_apply_self, mul_one]
    · intro j _ hj; rw [ket_def, transKet_apply_of_ne K n hj, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hL]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases he : e.1.1 = σ
  · let β₀ : Fin (lowerNeighborhood K n σ).card := (enum σ).symm ⟨e.1.2, he ▸ e.2⟩
    have he_eq : e = ⟨(σ, (enum σ β₀).1), (enum σ β₀).2⟩ := Subtype.ext <|
      Prod.ext he (congrArg Subtype.val (Equiv.apply_symm_apply (enum σ) ⟨e.1.2, he ▸ e.2⟩)).symm
    rw [Finset.sum_eq_single β₀]
    · have hentry : coinMatrixOf K n enum e ⟨(σ, (enum σ α).1), (enum σ α).2⟩ =
          fourierCoinBlock (lowerNeighborhood K n σ).card β₀ α :=
        (coinMatrixOf_apply_same K n enum he rfl).trans <| by
          congr 2; exact Equiv.symm_apply_apply (enum σ) α
      rw [hentry, ket_def, ← he_eq, transKet_apply_self, mul_one]
    · intro β _ hβ
      have hne : e ≠ ⟨(σ, (enum σ β).1), (enum σ β).2⟩ := fun h ↦ hβ <| by
        have hs : ⟨e.1.2, he ▸ e.2⟩ = enum σ β := Subtype.ext (congrArg (fun x ↦ x.1.2) h)
        exact ((show β₀ = (enum σ).symm (enum σ β) from congrArg (enum σ).symm hs).trans
          (Equiv.symm_apply_apply (enum σ) β)).symm
      rw [ket_def, transKet_apply_of_ne K n hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [coinMatrixOf_apply_of_ne K n enum he]; symm
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : e ≠ ⟨(σ, (enum σ β).1), (enum σ β).2⟩ := fun h ↦ he (congrArg (fun x ↦ x.1.1) h)
    rw [ket_def, transKet_apply_of_ne K n hne, mul_zero]

/-- Entanglement property: applying the Fourier coin to `|σ → τ_α⟩` gives squared amplitude
`|\mathcal{N}^l(\sigma)|⁻¹` on every translation state `|σ → τ_β⟩` based at `σ`. -/
theorem coinMatrixOf_ket_entanglement
    (enum : ∀ ρ : K.RealizationCell n, Fin (lowerNeighborhood K n ρ).card ≃ LowerNeighbor K n ρ)
    (σ : K.RealizationCell n) (α β : Fin (lowerNeighborhood K n σ).card) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (coinMatrixOf K n enum)
      (ket K n σ (enum σ α).1 (enum σ α).2)) ⟨(σ, (enum σ β).1), (enum σ β).2⟩‖ ^ 2 =
      ((lowerNeighborhood K n σ).card : ℝ)⁻¹ := by
  classical
  rw [coinMatrixOf_toEuclideanCLM_ket]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single β]
  · rw [ket_def, transKet_apply_self, mul_one, fourierCoinBlock_apply, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (β : ℂ) /
          ((lowerNeighborhood K n σ).card : ℂ)) =
          Complex.exp (((2 * Real.pi * (α : ℝ) * (β : ℝ) /
            ((lowerNeighborhood K n σ).card : ℝ) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · intro γ _ hγ
    have hne : (⟨(σ, (enum σ β).1), (enum σ β).2⟩ : TransState K n) ≠
        ⟨(σ, (enum σ γ).1), (enum σ γ).2⟩ := fun h ↦ hγ <|
      ((enum σ).injective (Subtype.ext (congrArg (fun x ↦ x.1.2) h))).symm
    rw [ket_def, transKet_apply_of_ne K n hne, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Applying the Fourier coin to `|σ → τ_α⟩` gives zero amplitude at any state whose base
simplex is not `σ`. -/
theorem coinMatrixOf_ket_apply_ne
    (enum : ∀ ρ : K.RealizationCell n, Fin (lowerNeighborhood K n ρ).card ≃ LowerNeighbor K n ρ)
    (σ : K.RealizationCell n) (α : Fin (lowerNeighborhood K n σ).card)
    {e : TransState K n} (he : e.1.1 ≠ σ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (coinMatrixOf K n enum)
      (ket K n σ (enum σ α).1 (enum σ α).2)) e = 0 := by
  rw [coinMatrixOf_toEuclideanCLM_ket]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hne : e ≠ ⟨(σ, (enum σ β).1), (enum σ β).2⟩ := fun h ↦ he (congrArg (fun x ↦ x.1.1) h)
  rw [ket_def, transKet_apply_of_ne K n hne, mul_zero]

/-- Entanglement property specialized to the canonical Fourier coin matrix `coinMatrix K n`. -/
theorem coinMatrix_ket_entanglement [LinearOrder ι]
    (σ : K.RealizationCell n) (α β : Fin (lowerNeighborhood K n σ).card) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (coinMatrix K n)
      (ket K n σ (canonicalLowerNeighborEquiv K n σ α).1
        (canonicalLowerNeighborEquiv K n σ α).2))
      ⟨(σ, (canonicalLowerNeighborEquiv K n σ β).1),
        (canonicalLowerNeighborEquiv K n σ β).2⟩‖ ^ 2 =
      ((lowerNeighborhood K n σ).card : ℝ)⁻¹ :=
  coinMatrixOf_ket_entanglement K n (canonicalLowerNeighborEquiv K n) σ α β

end

end

end FourierCoin

section ShiftAndWalk

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)

/-- Shift operator matrix `S` flipping each directed translation state `|σ → τ⟩` to
`|τ → σ⟩`. -/
def shiftMatrix : Matrix (TransState K n) (TransState K n) ℂ :=
  let _ := Classical.propDecidable
  Matrix.of fun e₁ e₂ ↦ if e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1 then 1 else 0

theorem shiftMatrix_def [DecidableEq (K.RealizationCell n)] :
    shiftMatrix K n = Matrix.of fun e₁ e₂ ↦
      if e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1 then 1 else 0 := by
  ext e₁ e₂; simp only [shiftMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp]
theorem shiftMatrix_apply_swap {e₁ e₂ : TransState K n}
    (h1 : e₁.1.1 = e₂.1.2) (h2 : e₁.1.2 = e₂.1.1) : shiftMatrix K n e₁ e₂ = 1 := by
  classical
  rw [shiftMatrix_def, Matrix.of_apply, ite_eq_left_iff.mpr (fun hc ↦ hc ⟨h1, h2⟩ |>.elim)]

@[simp]
theorem shiftMatrix_apply_of_ne {e₁ e₂ : TransState K n}
    (h : ¬ (e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1)) : shiftMatrix K n e₁ e₂ = 0 := by
  classical
  rw [shiftMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr (fun hc ↦ h hc |>.elim)]

theorem shiftMatrix_apply [DecidableEq (K.RealizationCell n)] (e₁ e₂ : TransState K n) :
    shiftMatrix K n e₁ e₂ = if e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1 then 1 else 0 := by
  rw [shiftMatrix_def, Matrix.of_apply]

/-- The shift matrix `S` is Hermitian. -/
theorem shiftMatrix_isHermitian : (shiftMatrix K n).IsHermitian := by
  classical
  ext e₁ e₂
  rw [Matrix.conjTranspose_apply, RCLike.star_def]
  by_cases h : e₂.1.1 = e₁.1.2 ∧ e₂.1.2 = e₁.1.1
  · rw [shiftMatrix_apply_swap K n h.1 h.2, shiftMatrix_apply_swap K n h.2.symm h.1.symm, map_one]
  · have h' : ¬ (e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1) := fun ⟨a, b⟩ ↦ h ⟨b.symm, a.symm⟩
    rw [shiftMatrix_apply_of_ne K n h, shiftMatrix_apply_of_ne K n h', map_zero]

section

variable [Fintype (TransState K n)] [DecidableEq (TransState K n)]

/-- The shift matrix `S` is an involution: `S * S = 1`. -/
theorem shiftMatrix_mul_self : shiftMatrix K n * shiftMatrix K n = 1 := by
  classical
  ext e₁ e₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let swap₁ : TransState K n := ⟨(e₁.1.2, e₁.1.1), lowerAdj_symm e₁.2⟩
  rw [Finset.sum_eq_single swap₁]
  · rw [shiftMatrix_apply_swap K n rfl rfl, one_mul, shiftMatrix_apply]
    have hiff : swap₁.1.1 = e₂.1.2 ∧ swap₁.1.2 = e₂.1.1 ↔ e₁ = e₂ :=
      ⟨fun ⟨ha, hb⟩ ↦ Subtype.ext (Prod.ext hb ha), fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    by_cases h : e₁ = e₂
    · simp [h, hiff.mpr h]
    · have hs : ¬ (swap₁.1.1 = e₂.1.2 ∧ swap₁.1.2 = e₂.1.1) := fun hc ↦ h (hiff.mp hc)
      simp [h, hs]
  · intro k _ hk
    have hne : ¬ (e₁.1.1 = k.1.2 ∧ e₁.1.2 = k.1.1) := fun ⟨ha, hb⟩ ↦
      hk (Subtype.ext (Prod.ext hb.symm ha.symm))
    rw [shiftMatrix_apply_of_ne K n hne, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The shift matrix `S` is unitary. -/
theorem shiftMatrix_mem_unitaryGroup :
    shiftMatrix K n ∈ Matrix.unitaryGroup (TransState K n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (shiftMatrix_isHermitian K n).eq, shiftMatrix_mul_self]

/-- Action of `S` on translation basis vectors: `S |σ → τ⟩ = |τ → σ⟩`. -/
theorem shiftMatrix_toEuclideanCLM_ket (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftMatrix K n) (ket K n σ τ h) =
      ket K n τ σ (lowerAdj_symm h) := by
  classical
  ext e
  rw [Matrix.toEuclideanCLM_apply_apply]
  let e₀ : TransState K n := ⟨(σ, τ), h⟩
  rw [Finset.sum_eq_single e₀]
  · rw [ket_def, transKet_apply_self, mul_one, ket_def]
    by_cases he : e = ⟨(τ, σ), lowerAdj_symm h⟩
    · rw [shiftMatrix_apply_swap K n (congrArg (fun x ↦ x.1.1) he)
        (congrArg (fun x ↦ x.1.2) he), he, transKet_apply_self]
    · have hne : ¬ (e.1.1 = e₀.1.2 ∧ e.1.2 = e₀.1.1) := fun ⟨ha, hb⟩ ↦
        he (Subtype.ext (Prod.ext ha hb))
      rw [shiftMatrix_apply_of_ne K n hne, transKet_apply_of_ne K n he]
  · intro k _ hk; rw [ket_def, transKet_apply_of_ne K n hk, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end

/-- Unordered pairs of lower-adjacent `n`-simplices represented canonically as ordered pairs
`(σ, τ)` with `σ < τ` under `canonicalCellLinearOrder K n`. -/
abbrev UnorderedLowerPair [LinearOrder ι] :=
  { p : K.RealizationCell n × K.RealizationCell n //
    (canonicalCellLinearOrder K n).lt p.1 p.2 ∧ LowerAdj K p.1 p.2 }

private lemma canonicalCell_lt_asymm {K : AbstractSimplicialComplex ι} {n : ℕ} [LinearOrder ι]
    {a b : K.RealizationCell n} (h : (canonicalCellLinearOrder K n).lt a b) :
    ¬ (canonicalCellLinearOrder K n).lt b a :=
  @lt_asymm (K.RealizationCell n) (canonicalCellLinearOrder K n).toPreorder a b h

private lemma canonicalCell_lt_of_not_lt_of_ne {K : AbstractSimplicialComplex ι} {n : ℕ}
    [LinearOrder ι] {a b : K.RealizationCell n}
    (hlt : ¬ (canonicalCellLinearOrder K n).lt a b) (hne : a ≠ b) :
    (canonicalCellLinearOrder K n).lt b a :=
  @lt_of_le_of_ne (K.RealizationCell n) (canonicalCellLinearOrder K n).toPartialOrder b a
    ((@not_lt (K.RealizationCell n) (canonicalCellLinearOrder K n) a b).mp hlt) hne.symm

/-- Equivalence splitting directed translation states into unordered lower-adjacent pairs times
orientation bit `Fin 2`. -/
def transStateEquivPairProdFinTwo [LinearOrder ι] :
    TransState K n ≃ UnorderedLowerPair K n × Fin 2 where
  toFun e :=
    @dite _ ((canonicalCellLinearOrder K n).lt e.1.1 e.1.2) (Classical.propDecidable _)
      (fun hlt ↦ (⟨(e.1.1, e.1.2), hlt, e.2⟩, 0))
      (fun hlt ↦
        have hne : e.1.1 ≠ e.1.2 := fun heq ↦ lowerAdj_irrefl K n e.1.1 (heq ▸ e.2)
        (⟨(e.1.2, e.1.1), canonicalCell_lt_of_not_lt_of_ne hlt hne, lowerAdj_symm e.2⟩, 1))
  invFun p :=
    if p.2 = 0 then ⟨(p.1.1.1, p.1.1.2), p.1.2.2⟩
    else ⟨(p.1.1.2, p.1.1.1), lowerAdj_symm p.1.2.2⟩
  left_inv e := by dsimp only; split_ifs <;> simp_all
  right_inv := fun ⟨⟨⟨a, b⟩, hlt, hab⟩, k⟩ ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      split_ifs with h <;> [rfl; exact (h hlt).elim]
    · dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      split_ifs with h <;> [exact (canonicalCell_lt_asymm hlt h).elim; rfl]

@[simp]
theorem transStateEquivPairProdFinTwo_symm_zero [LinearOrder ι]
    (p : UnorderedLowerPair K n) :
    (transStateEquivPairProdFinTwo K n).symm (p, 0) = ⟨(p.1.1, p.1.2), p.2.2⟩ := by rfl

@[simp]
theorem transStateEquivPairProdFinTwo_symm_one [LinearOrder ι]
    (p : UnorderedLowerPair K n) :
    (transStateEquivPairProdFinTwo K n).symm (p, 1) =
      ⟨(p.1.2, p.1.1), lowerAdj_symm p.2.2⟩ := by rfl

/-- Direct-sum decomposition of the shift matrix `S` into `2 × 2` swap blocks
`[[0, 1], [1, 0]]` indexed by `UnorderedLowerPair K n`. -/
theorem shiftMatrix_reindex_eq_swapBlocks [LinearOrder ι]
    (p₁ p₂ : UnorderedLowerPair K n × Fin 2) :
    Matrix.reindex (transStateEquivPairProdFinTwo K n) (transStateEquivPairProdFinTwo K n)
        (shiftMatrix K n) p₁ p₂ =
      if p₁.1 = p₂.1 then (if p₁.2 = p₂.2 then 0 else 1) else 0 := by
  rcases p₁ with ⟨q₁, k₁⟩; rcases p₂ with ⟨q₂, k₂⟩
  have sz := transStateEquivPairProdFinTwo_symm_zero K n
  have so := transStateEquivPairProdFinTwo_symm_one K n
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain rfl | rfl : k₁ = 0 ∨ k₁ = 1 := by fin_cases k₁ <;> simp
  · obtain rfl | rfl : k₂ = 0 ∨ k₂ = 1 := by fin_cases k₂ <;> simp
    · have hne : ¬ (q₁.1.1 = q₂.1.2 ∧ q₁.1.2 = q₂.1.1) := fun ⟨h1, h2⟩ ↦
        canonicalCell_lt_asymm (h1 ▸ h2 ▸ q₁.2.1) q₂.2.1
      dsimp only; rw [sz, sz]; simp only [ite_true, ite_self]
      exact shiftMatrix_apply_of_ne K n hne
    · dsimp only; rw [sz, so]
      by_cases hq : q₁ = q₂
      · subst hq; have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [ite_true, h01, ite_false]; exact shiftMatrix_apply_swap K n rfl rfl
      · have hne : ¬ (q₁.1.1 = q₂.1.1 ∧ q₁.1.2 = q₂.1.2) := fun ⟨h1, h2⟩ ↦
          hq (Subtype.ext (Prod.ext h1 h2))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]; exact shiftMatrix_apply_of_ne K n hne
  · obtain rfl | rfl : k₂ = 0 ∨ k₂ = 1 := by fin_cases k₂ <;> simp
    · dsimp only; rw [so, sz]
      by_cases hq : q₁ = q₂
      · subst hq; have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [ite_true, h10, ite_false]; exact shiftMatrix_apply_swap K n rfl rfl
      · have hne : ¬ (q₁.1.2 = q₂.1.2 ∧ q₁.1.1 = q₂.1.1) := fun ⟨h1, h2⟩ ↦
          hq (Subtype.ext (Prod.ext h2 h1))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]; exact shiftMatrix_apply_of_ne K n hne
    · have hne : ¬ (q₁.1.2 = q₂.1.1 ∧ q₁.1.1 = q₂.1.2) := fun ⟨h1, h2⟩ ↦
        canonicalCell_lt_asymm q₁.2.1 (h1 ▸ h2 ▸ q₂.2.1)
      dsimp only; rw [so, so]; simp only [ite_true, ite_self]
      exact shiftMatrix_apply_of_ne K n hne

/-- Quantum walk matrix `U = S C` parameterized by local neighborhood enumerations `enum`. -/
def walkMatrixOf [Finite (TauCeti.SetLike.Face K)]
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    Matrix (TransState K n) (TransState K n) ℂ :=
  let _ := Fintype.ofFinite (TransState K n)
  shiftMatrix K n * coinMatrixOf K n enum

theorem walkMatrixOf_def [Finite (TauCeti.SetLike.Face K)] [h : Fintype (TransState K n)]
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    walkMatrixOf K n enum = shiftMatrix K n * coinMatrixOf K n enum := by
  change (let _ := Fintype.ofFinite (TransState K n); shiftMatrix K n * coinMatrixOf K n enum) =
    _
  rw [Subsingleton.elim (Fintype.ofFinite (TransState K n)) h]

/-- Canonical quantum walk matrix `U = S C`. -/
def walkMatrix [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] :
    Matrix (TransState K n) (TransState K n) ℂ :=
  walkMatrixOf K n (canonicalLowerNeighborEquiv K n)

theorem walkMatrix_def [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    [Fintype (TransState K n)] : walkMatrix K n = shiftMatrix K n * coinMatrix K n := by
  rw [walkMatrix, walkMatrixOf_def, coinMatrix_def]

section WalkOperators

variable [Finite (TauCeti.SetLike.Face K)] [Fintype (TransState K n)]
  [DecidableEq (TransState K n)]

/-- The parameterized walk matrix `U = S C` is unitary. -/
theorem walkMatrixOf_mem_unitaryGroup
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    walkMatrixOf K n enum ∈ Matrix.unitaryGroup (TransState K n) ℂ := by
  rw [walkMatrixOf_def]
  exact Submonoid.mul_mem _ (shiftMatrix_mem_unitaryGroup K n)
    (coinMatrixOf_mem_unitaryGroup K n enum)

/-- The canonical walk matrix `U = S C` is unitary. -/
theorem walkMatrix_mem_unitaryGroup [LinearOrder ι] :
    walkMatrix K n ∈ Matrix.unitaryGroup (TransState K n) ℂ :=
  walkMatrixOf_mem_unitaryGroup K n (canonicalLowerNeighborEquiv K n)

/-- Parameterized unitary time-evolution operator `U : \mathcal{H} \simeqₗᵢ[ℂ] \mathcal{H}`. -/
def walkOpOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    WalkHilbertSpace K n ≃ₗᵢ[ℂ] WalkHilbertSpace K n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨walkMatrixOf K n enum, walkMatrixOf_mem_unitaryGroup K n enum⟩

/-- Canonical unitary time-evolution operator `U : \mathcal{H} \simeqₗᵢ[ℂ] \mathcal{H}`. -/
def walkOp [LinearOrder ι] : WalkHilbertSpace K n ≃ₗᵢ[ℂ] WalkHilbertSpace K n :=
  walkOpOf K n (canonicalLowerNeighborEquiv K n)

theorem walkOpOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ) :
    walkOpOf K n enum = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨walkMatrixOf K n enum, walkMatrixOf_mem_unitaryGroup K n enum⟩ := by rfl

theorem walkOp_def [LinearOrder ι] :
    walkOp K n = walkOpOf K n (canonicalLowerNeighborEquiv K n) := by rfl

@[simp]
theorem walkOpOf_apply
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (ψ : WalkHilbertSpace K n) :
    walkOpOf K n enum ψ = (walkMatrixOf K n enum).toEuclideanLin ψ := by
  rw [walkOpOf_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl

@[simp]
theorem walkOp_apply [LinearOrder ι] (ψ : WalkHilbertSpace K n) :
    walkOp K n ψ = (walkMatrix K n).toEuclideanLin ψ :=
  walkOpOf_apply K n (canonicalLowerNeighborEquiv K n) ψ

theorem walkOp_apply_eq_shift_coin [LinearOrder ι] (ψ : WalkHilbertSpace K n) :
    walkOp K n ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftMatrix K n)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (coinMatrix K n) ψ) := by
  rw [walkOp_apply, walkMatrix_def, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Time evolution `U^t` preserves the norm of every state vector. -/
theorem walkOpOf_apply_pow_norm
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (t : ℕ) (ψ : WalkHilbertSpace K n) : ‖(walkOpOf K n enum ^ t) ψ‖ = ‖ψ‖ :=
  (walkOpOf K n enum ^ t).norm_map ψ

/-- Time evolution `U^t` preserves the norm of every state vector. -/
theorem walkOp_apply_pow_norm [LinearOrder ι] (t : ℕ) (ψ : WalkHilbertSpace K n) :
    ‖(walkOp K n ^ t) ψ‖ = ‖ψ‖ :=
  (walkOp K n ^ t).norm_map ψ

/-- Conservation of probability: for any normalized initial state `‖ψ‖ = 1` and time `t : ℕ`,
the squared amplitudes of `U^t ψ` sum to `1`. -/
theorem walkOpOf_prob_sum_eq_one
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (t : ℕ) (ψ : WalkHilbertSpace K n) (hψ : ‖ψ‖ = 1) :
    ∑ e : TransState K n, ‖((walkOpOf K n enum ^ t) ψ) e‖ ^ 2 = 1 :=
  sum_norm_sq_state_eq_one K n ((walkOpOf K n enum ^ t) ψ) (by rw [walkOpOf_apply_pow_norm, hψ])

/-- Conservation of probability: for any normalized initial state `‖ψ‖ = 1` and time `t : ℕ`,
the squared amplitudes of `U^t ψ` sum to `1`. -/
theorem walkOp_prob_sum_eq_one [LinearOrder ι] (t : ℕ) (ψ : WalkHilbertSpace K n)
    (hψ : ‖ψ‖ = 1) : ∑ e : TransState K n, ‖((walkOp K n ^ t) ψ) e‖ ^ 2 = 1 :=
  walkOpOf_prob_sum_eq_one K n (canonicalLowerNeighborEquiv K n) t ψ hψ

/-- Matrix-operator correspondence for `t`-step evolution `(walkOpOf K n enum ^ t) ψ`. -/
theorem walkMatrixOf_pow_toEuclideanLin_eq
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (t : ℕ) (ψ : WalkHilbertSpace K n) :
    (walkOpOf K n enum ^ t) ψ = (walkMatrixOf K n enum ^ t).toEuclideanLin ψ := by
  rw [walkOpOf_def, ← map_pow, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl

/-- Matrix-operator correspondence for `t`-step evolution `U^t ψ = (U_{mat}^t) ψ`. -/
theorem walkMatrix_pow_toEuclideanLin_eq [LinearOrder ι] (t : ℕ) (ψ : WalkHilbertSpace K n) :
    (walkOp K n ^ t) ψ = (walkMatrix K n ^ t).toEuclideanLin ψ :=
  walkMatrixOf_pow_toEuclideanLin_eq K n (canonicalLowerNeighborEquiv K n) t ψ

end WalkOperators

end ShiftAndWalk

end Papers.arxiv_2401_00699
