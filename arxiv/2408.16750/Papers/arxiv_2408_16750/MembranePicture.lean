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

public import Papers.arxiv_2408_16750.IntermediateLightcone

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Entanglement Membrane Picture for Generic Dual-Unitary Circuits

This module proves the entanglement membrane picture (Eqs. (17)–(18) of `arXiv:2408.16750v3`) as a
direct consequence of Theorem 1 (`theorem1_generic_leftTransferMatrix` /
`theorem1_generic_rightTransferMatrix`) and the Fig. 3 intermediate-time transfer-matrix
factorization (`exists_intermediate_transfer_factorization`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.ae_membrane_leftDUFamily`: for `genericDUMeasure d`-a.e. parameter
  `p : DUParams d`, every interval width `l` admits an exponential relaxation rate `lam₂ < d` such
  that the intermediate-time reduced density matrix approaches the maximally mixed state
  `((d : ℝ) ^ (4 * l))⁻¹ • 1` at rate `(lam₂ / d) ^ x`, and the disjoint-interval entanglement
  entropy matches the membrane prediction `min (8 * t) (4 * l) * log d` up to `O((lam₂ / d) ^ x)`
  at all times `t` (early, intermediate, and late).
* `Papers.arxiv_2408_16750.ae_membrane_rightDUFamily`: exact right-family mirror for
  `rightDUGate p`.

## Source correspondence

* Membrane picture and exponential convergence to the maximally mixed state:
  `\label{sec:entanglementchaotic}`, Eqs. (17)–(18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Operator-Norm Invariance and Entropy Perturbation Helpers -/

private lemma l2_opNorm_submatrix_equiv_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ β := WithLp.toLp 2 (fun b ↦ v.ofLp (e.symm b))
  have hnorm_w : ‖w‖ = ‖v‖ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1; exact e.symm.sum_comp fun a ↦ ‖v.ofLp a‖ ^ 2
  have hnorm_out :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := α) (n := α)).trans
          LinearMap.toContinuousLinearMap) (M.submatrix e e) v‖ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := β) (n := β)).trans
          LinearMap.toContinuousLinearMap) M w‖ := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← e.sum_comp (fun x ↦ M (e a) x * w.ofLp x)]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp [w]
  rw [hnorm_out, ← hnorm_w]
  exact ContinuousLinearMap.le_opNorm _ w

private lemma l2_opNorm_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e M) ?_
  have hback := l2_opNorm_submatrix_equiv_le e.symm (M.submatrix e e)
  simpa [Matrix.submatrix_submatrix] using hback

private lemma l2_opNorm_unitary_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) : ‖W‖ ≤ 1 := by
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hsq : ‖W‖ * ‖W‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hWW]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg W]

private lemma l2_opNorm_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (M : Matrix α α ℂ) :
    ‖W * M * Wᴴ‖ = ‖M‖ := by
  have hW1 : ‖W‖ ≤ 1 := l2_opNorm_unitary_le_one hW
  have hWh1 : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hW1
  have hle : ‖W * M * Wᴴ‖ ≤ ‖M‖ := calc
    ‖W * M * Wᴴ‖ ≤ ‖W * M‖ * ‖Wᴴ‖ := norm_mul_le _ _
    _ ≤ (‖W‖ * ‖M‖) * ‖Wᴴ‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring
  have hge : ‖M‖ ≤ ‖W * M * Wᴴ‖ := by
    have h1 : Wᴴ * (W * M * Wᴴ) * W = M := by
      have hWW : Wᴴ * W = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
      calc Wᴴ * (W * M * Wᴴ) * W
          = (Wᴴ * W) * M * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
    calc ‖M‖ = ‖Wᴴ * (W * M * Wᴴ) * W‖ := by rw [h1]
      _ ≤ ‖Wᴴ * (W * M * Wᴴ)‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ (‖Wᴴ‖ * ‖W * M * Wᴴ‖) * ‖W‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * ‖W * M * Wᴴ‖) * 1 := by gcongr
      _ = ‖W * M * Wᴴ‖ := by ring
  exact le_antisymm hle hge

private lemma l2_opNorm_smul_one_kronecker_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (Δ : Matrix β β ℂ) :
    ‖(c • (1 : Matrix α α ℂ)) ⊗ₖ Δ‖ ≤ ‖Δ‖ := by
  rw [Matrix.l2_opNorm_kronecker, norm_smul, Real.norm_of_nonneg hc0]
  calc c * ‖(1 : Matrix α α ℂ)‖ * ‖Δ‖
      ≤ 1 * 1 * ‖Δ‖ := by gcongr; exact Matrix.l2_opNorm_one_le
    _ = ‖Δ‖ := by ring

private lemma vecMul_scaled_leftTransferMatrix_pow {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (l : ℕ) :
    ∀ p : ℕ, bulletTensorVec d l ᵥ* (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p) =
      bulletTensorVec d l
  | 0 => by simp
  | p + 1 => by
      have h1 : bulletTensorVec d l ᵥ* ((d : ℂ)⁻¹ • leftTransferMatrix U l) =
          bulletTensorVec d l := by
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc bulletTensorVec d l ᵥ* ((d : ℂ)⁻¹ • leftTransferMatrix U l)
            = (bulletTensorVec d l ᵥ* bulletProj d l) ᵥ*
                ((d : ℂ)⁻¹ • leftTransferMatrix U l) := by
              rw [vecMul_bulletProj_bulletTensorVec hd l]
          _ = bulletTensorVec d l ᵥ*
                ((d : ℂ)⁻¹ • (bulletProj d l * leftTransferMatrix U l)) := by
              rw [Matrix.vecMul_vecMul, Matrix.mul_smul]
          _ = bulletTensorVec d l ᵥ* bulletProj d l := by
              rw [bulletProj_mul_leftTransferMatrix hU l, smul_smul, inv_mul_cancel₀ hd0, one_smul]
          _ = bulletTensorVec d l := vecMul_bulletProj_bulletTensorVec hd l
      rw [pow_succ, ← Matrix.vecMul_vecMul, vecMul_scaled_leftTransferMatrix_pow hd hU l p, h1]

private lemma vecMul_scaled_rightTransferMatrix_pow {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (l : ℕ) :
    ∀ p : ℕ, bulletTensorVec d l ᵥ* (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p) =
      bulletTensorVec d l
  | 0 => by simp
  | p + 1 => by
      have h1 : bulletTensorVec d l ᵥ* ((d : ℂ)⁻¹ • rightTransferMatrix U l) =
          bulletTensorVec d l := by
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc bulletTensorVec d l ᵥ* ((d : ℂ)⁻¹ • rightTransferMatrix U l)
            = (bulletTensorVec d l ᵥ* bulletProj d l) ᵥ*
                ((d : ℂ)⁻¹ • rightTransferMatrix U l) := by
              rw [vecMul_bulletProj_bulletTensorVec hd l]
          _ = bulletTensorVec d l ᵥ*
                ((d : ℂ)⁻¹ • (bulletProj d l * rightTransferMatrix U l)) := by
              rw [Matrix.vecMul_vecMul, Matrix.mul_smul]
          _ = bulletTensorVec d l ᵥ* bulletProj d l := by
              rw [bulletProj_mul_rightTransferMatrix hU l, smul_smul, inv_mul_cancel₀ hd0, one_smul]
          _ = bulletTensorVec d l := vecMul_bulletProj_bulletTensorVec hd l
      rw [pow_succ, ← Matrix.vecMul_vecMul, vecMul_scaled_rightTransferMatrix_pow hd hU l p, h1]

private lemma card_strippedConfig (l d : ℕ) :
    Fintype.card (StrippedConfig l d) = d ^ (4 * l) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, ← pow_add]
  congr 1; omega

private lemma exists_global_lipschitz_vonNeumannEntropy_stripped {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ∃ K > 0, ∀ ρ : Matrix (StrippedConfig l d) (StrippedConfig l d) ℂ,
      ρ.IsDensityMatrix →
      |ρ.vonNeumannEntropy - (4 * l : ℝ) * Real.log d| ≤
        K * ‖ρ - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (StrippedConfig l d) := inferInstance
  obtain ⟨δ, hδ, L, hL, hlip⟩ :=
    Matrix.exists_lipschitz_vonNeumannEntropy_inv_card_smul_one
      (𝕜 := ℂ) (n := StrippedConfig l d)
  have hcard : (Fintype.card (StrippedConfig l d) : ℝ) = (d : ℝ) ^ (4 * l) := by
    rw [card_strippedConfig]; push_cast; rfl
  have hlog : Real.log (Fintype.card (StrippedConfig l d) : ℝ) = (4 * l : ℝ) * Real.log d := by
    rw [hcard, Real.log_pow]; push_cast; ring
  have hlog_nonneg : 0 ≤ (4 * l : ℝ) * Real.log d :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hd))
  refine ⟨max L ((4 * l : ℝ) * Real.log d / δ), lt_of_lt_of_le hL (le_max_left _ _),
    fun ρ hρ ↦ ?_⟩
  by_cases hclose : ‖ρ - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ ≤ δ
  · have h1 := hlip ρ hρ.posSemidef.isHermitian (by rwa [hcard])
    rw [hlog, hcard] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hclose
    have h0 : 0 ≤ ρ.vonNeumannEntropy := hρ.vonNeumannEntropy_nonneg
    have hle : ρ.vonNeumannEntropy ≤ (4 * l : ℝ) * Real.log d := by
      rw [← hlog]; exact hρ.vonNeumannEntropy_le_log_card
    have habs : |ρ.vonNeumannEntropy - (4 * l : ℝ) * Real.log d| ≤ (4 * l : ℝ) * Real.log d := by
      rw [abs_le]; constructor <;> linarith
    calc |ρ.vonNeumannEntropy - (4 * l : ℝ) * Real.log d|
        ≤ (4 * l : ℝ) * Real.log d := habs
      _ = ((4 * l : ℝ) * Real.log d / δ) * δ := by field_simp
      _ ≤ ((4 * l : ℝ) * Real.log d / δ) * ‖ρ - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ :=
          mul_le_mul_of_nonneg_left hclose.le (div_nonneg hlog_nonneg hδ.le)
      _ ≤ max L ((4 * l : ℝ) * Real.log d / δ) * ‖ρ - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ### 2. Deterministic Membrane Bounds from Transfer-Matrix Spectral Gap -/

private lemma norm_pow_sub_bulletProj_le {d l : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin l → FoldedSite d) (Fin l → FoldedSite d) ℂ}
    {lam₂ C₀ : ℝ} (hgap : ∀ p : ℕ, ‖T ^ p - (d : ℂ) ^ p • bulletProj d l‖ ≤ C₀ * lam₂ ^ p)
    (p : ℕ) :
    ‖((d : ℂ)⁻¹ • T) ^ p - bulletProj d l‖ ≤ C₀ * (lam₂ / (d : ℝ)) ^ p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : ((d : ℂ)⁻¹ • T) ^ p - bulletProj d l =
      (((d : ℂ) ^ p)⁻¹) • (T ^ p - (d : ℂ) ^ p • bulletProj d l) := by
    rw [smul_pow, smul_sub, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero p hd_ne), one_smul]
  rw [hscale, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, div_pow, div_eq_inv_mul]
  calc ((d : ℝ) ^ p)⁻¹ * ‖T ^ p - (d : ℂ) ^ p • bulletProj d l‖
      ≤ ((d : ℝ) ^ p)⁻¹ * (C₀ * lam₂ ^ p) :=
        mul_le_mul_of_nonneg_left (hgap p) (by positivity)
    _ = C₀ * (((d : ℝ) ^ p)⁻¹ * lam₂ ^ p) := by ring

private lemma membrane_of_transfer_gap {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) (l : ℕ)
    {lam₂ C₀ : ℝ} (hlam : lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ)) (hC₀ : 0 < C₀)
    (hgap : (∀ p : ℕ, ‖(leftTransferMatrix U l) ^ p - (d : ℂ) ^ p • bulletProj d l‖ ≤
        C₀ * lam₂ ^ p) ∨
      (∀ p : ℕ, ‖(rightTransferMatrix U l) ^ p - (d : ℂ) ^ p • bulletProj d l‖ ≤
        C₀ * lam₂ ^ p)) :
    ∃ C > 0, ∀ (x t L : ℕ) [NeZero L], l ≤ x → 2 * l + x + 2 * t ≤ L →
      (x < 2 * t → 2 * t < x + 2 * l →
        ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ ≤
          C * (lam₂ / (d : ℝ)) ^ x) ∧
      |entanglementEntropy U L l x t - (min (8 * t) (4 * l) : ℝ) * Real.log d| ≤
        C * (lam₂ / (d : ℝ)) ^ x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nonneg : 0 ≤ lam₂ / (d : ℝ) := div_nonneg hlam.1 hd_pos.le
  have hq_lt : lam₂ / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hlam.2
  obtain ⟨K, hK, hlip⟩ := exists_global_lipschitz_vonNeumannEntropy_stripped hd l
  let factor : ℝ := if lam₂ = 0 then 1 else ((lam₂ / (d : ℝ)) ^ l)⁻¹
  have hfac_pos : 0 < factor := by
    dsimp only [factor]; split_ifs with h0
    · norm_num
    · have hlam_pos : 0 < lam₂ := lt_of_le_of_ne hlam.1 (Ne.symm h0)
      positivity
  let C : ℝ := max 1 K * (C₀ * factor)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (mul_pos hC₀ hfac_pos)
  refine ⟨C, hC_pos, fun x t L _ hlx hL ↦ ?_⟩
  have hstate : x < 2 * t → 2 * t < x + 2 * l →
      ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ ≤
        (C₀ * factor) * (lam₂ / (d : ℝ)) ^ x := fun ht1 ht2 ↦ by
    set p := min x (2 * t - l)
    obtain ⟨e, W, hW, hfac, hmargR, hmargL⟩ :=
      exists_intermediate_transfer_factorization hd hU L l x t hlx ht1 ht2 hL
    have hWW : W * Wᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
    have hnorm_eq : ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ =
        ‖(W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm -
          ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ := by
      rw [← l2_opNorm_unitary_conj hW, ← l2_opNorm_submatrix_equiv e.symm]
      congr 1
      have h1 : W * (reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1) * Wᴴ =
          W * reducedDensityMatrix U L l x t * Wᴴ - ((d : ℝ) ^ (4 * l))⁻¹ • 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW]
      rw [h1]
      ext i j; simp [Matrix.one_apply]
    rw [hnorm_eq, hfac]
    have hmix_eq :
        ((((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
          ((((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)) ⊗ₖ
           (((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)))) =
        ((d : ℝ) ^ (4 * l))⁻¹ • (1 : Matrix (StrippedConfig l d) (StrippedConfig l d) ℂ) := by
      ext ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul, Prod.mk.injEq]
      by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;>
        by_cases h3 : c1 = c2 <;> by_cases h4 : d1 = d2
      · simp only [h1, h2, h3, h4, and_self, ↓reduceIte, mul_one,
          show 4 * l = 2 * l + (l + l) by omega, pow_add, mul_inv]
        push_cast; ring
      all_goals simp [h1, h2, h3, h4]
    have hsub_kron : ∀ Y Z : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
          ((Fin l → Fin d) × (Fin l → Fin d)) ℂ,
        ((((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
              ((Fin l → Fin d) × (Fin l → Fin d)) ℂ)) ⊗ₖ Y) -
          ((((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
              ((Fin l → Fin d) × (Fin l → Fin d)) ℂ)) ⊗ₖ Z) =
        (((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
              ((Fin l → Fin d) × (Fin l → Fin d)) ℂ)) ⊗ₖ (Y - Z) := fun Y Z ↦ by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
    have hc0 : (0 : ℝ) ≤ ((d : ℝ) ^ (2 * l))⁻¹ := by positivity
    have hc1 : ((d : ℝ) ^ (2 * l))⁻¹ ≤ 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hd1)
    set M₁ := (d : ℂ)⁻¹ • leftTransferMatrix U l
    set M₂ := (d : ℂ)⁻¹ • rightTransferMatrix U l
    set σ := coreTwoIntervalState U l x t
    have hσ : σ.IsDensityMatrix :=
      isDensityMatrix_coreTwoIntervalState hd hU.mem_unitaryGroup l x t
    have hp_pos : 0 < p := by dsimp only [p]; omega
    have hM₁_le : ‖M₁ ^ p‖ ≤ 1 := by
      have h1 : ‖M₁‖ ≤ 1 := by
        dsimp only [M₁]; rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc (d : ℝ)⁻¹ * ‖leftTransferMatrix U l‖
            ≤ (d : ℝ)⁻¹ * (d : ℝ) :=
              mul_le_mul_of_nonneg_left (norm_leftTransferMatrix_le hU.mem_unitaryGroup l)
                (by positivity)
          _ = 1 := inv_mul_cancel₀ hd_pos.ne'
      calc ‖M₁ ^ p‖ ≤ ‖M₁‖ ^ p := norm_pow_le' _ hp_pos
        _ ≤ 1 ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
        _ = 1 := one_pow p
    have hM₂_le : ‖M₂ ^ p‖ ≤ 1 := by
      have h1 : ‖M₂‖ ≤ 1 := by
        dsimp only [M₂]; rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc (d : ℝ)⁻¹ * ‖rightTransferMatrix U l‖
            ≤ (d : ℝ)⁻¹ * (d : ℝ) :=
              mul_le_mul_of_nonneg_left (norm_rightTransferMatrix_le hU.mem_unitaryGroup l)
                (by positivity)
          _ = 1 := inv_mul_cancel₀ hd_pos.ne'
      calc ‖M₂ ^ p‖ ≤ ‖M₂‖ ^ p := norm_pow_le' _ hp_pos
        _ ≤ 1 ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
        _ = 1 := one_pow p
    have hdelta : ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ -
          ((((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)) ⊗ₖ
           (((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)))‖ ≤
        C₀ * (lam₂ / (d : ℝ)) ^ p := by
      rcases hgap with hgapL | hgapR
      · have hproj := bipartiteMap_bulletProj_left hmargR
          (vecMul_scaled_leftTransferMatrix_pow hd hU.mem_unitaryGroup l p)
        rw [← hproj]
        calc ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap (bulletProj d l) (M₂ ^ p) σ‖
            ≤ ‖M₁ ^ p - bulletProj d l‖ * ‖M₂ ^ p‖ :=
              norm_bipartiteMap_sub_le (M₁ ^ p) (bulletProj d l) (M₂ ^ p) hσ
          _ ≤ (C₀ * (lam₂ / (d : ℝ)) ^ p) * 1 :=
              mul_le_mul (norm_pow_sub_bulletProj_le hd hgapL p) hM₂_le (norm_nonneg _)
                (mul_nonneg hC₀.le (pow_nonneg hq_nonneg p))
          _ = C₀ * (lam₂ / (d : ℝ)) ^ p := mul_one _
      · have hproj := bipartiteMap_bulletProj_right hmargL
          (vecMul_scaled_rightTransferMatrix_pow hd hU.mem_unitaryGroup l p)
        rw [← hproj]
        calc ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap (M₁ ^ p) (bulletProj d l) σ‖
            ≤ ‖M₁ ^ p‖ * ‖M₂ ^ p - bulletProj d l‖ :=
              norm_bipartiteMap_sub_right_le (M₁ ^ p) (M₂ ^ p) (bulletProj d l) hσ
          _ ≤ 1 * (C₀ * (lam₂ / (d : ℝ)) ^ p) :=
              mul_le_mul hM₁_le (norm_pow_sub_bulletProj_le hd hgapR p) (norm_nonneg _) zero_le_one
          _ = C₀ * (lam₂ / (d : ℝ)) ^ p := one_mul _
    have hpow_cmp : (lam₂ / (d : ℝ)) ^ p ≤ factor * (lam₂ / (d : ℝ)) ^ x := by
      dsimp only [factor]; split_ifs with h0
      · subst h0
        have hx_pos : 0 < x := by omega
        simp [zero_div, zero_pow hp_pos.ne', zero_pow hx_pos.ne']
      · have hlam_pos : 0 < lam₂ := lt_of_le_of_ne hlam.1 (Ne.symm h0)
        have hq_pos : 0 < lam₂ / (d : ℝ) := div_pos hlam_pos hd_pos
        have hle : x - l ≤ p := by dsimp only [p]; omega
        calc (lam₂ / (d : ℝ)) ^ p
            ≤ (lam₂ / (d : ℝ)) ^ (x - l) := pow_le_pow_of_le_one hq_nonneg hq_lt.le hle
          _ = ((lam₂ / (d : ℝ)) ^ l)⁻¹ * (lam₂ / (d : ℝ)) ^ x := by
              conv_rhs => rw [show x = l + (x - l) by omega]
              rw [pow_add, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero l hq_pos.ne'), one_mul]
    rw [← hmix_eq, hsub_kron]
    calc ‖(((d : ℝ) ^ (2 * l))⁻¹ • (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ _‖
        ≤ ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ -
            ((((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)) ⊗ₖ
             (((d : ℝ) ^ l)⁻¹ • (1 : Matrix (Fin l → Fin d) _ ℂ)))‖ :=
          l2_opNorm_smul_one_kronecker_le hc0 hc1 _
      _ ≤ C₀ * (lam₂ / (d : ℝ)) ^ p := hdelta
      _ ≤ C₀ * (factor * (lam₂ / (d : ℝ)) ^ x) :=
          mul_le_mul_of_nonneg_left hpow_cmp hC₀.le
      _ = (C₀ * factor) * (lam₂ / (d : ℝ)) ^ x := by ring
  refine ⟨fun ht1 ht2 ↦ ?_, ?_⟩
  · calc ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖
        ≤ (C₀ * factor) * (lam₂ / (d : ℝ)) ^ x := hstate ht1 ht2
      _ ≤ C * (lam₂ / (d : ℝ)) ^ x := by
          dsimp only [C]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (mul_nonneg hC₀.le hfac_pos.le) (le_max_left 1 K))
            (pow_nonneg hq_nonneg x)
  · by_cases ht1 : 2 * t ≤ x
    · have hmin : (min (8 * t) (4 * l) : ℝ) = 4 * (min (2 * t) l : ℝ) := by
        simp only [min_def]; split_ifs <;> linarith
      rw [entanglementEntropy_early hd hU L l x t ht1 hL, hmin, sub_self, abs_zero]
      exact mul_nonneg hC_pos.le (pow_nonneg hq_nonneg x)
    · by_cases ht2 : 2 * l + x ≤ 2 * t
      · have hmin : (min (8 * t) (4 * l) : ℝ) = 4 * (l : ℝ) :=
          min_eq_right (by exact_mod_cast (show 4 * l ≤ 8 * t by omega))
        rw [entanglementEntropy_late hd hU L l x t ht2 hL, hmin, sub_self, abs_zero]
        exact mul_nonneg hC_pos.le (pow_nonneg hq_nonneg x)
      · have hlt1 : x < 2 * t := by omega
        have hlt2 : 2 * t < x + 2 * l := by omega
        have hmin : (min (8 * t) (4 * l) : ℝ) = (4 * l : ℝ) :=
          min_eq_right (by exact_mod_cast (show 4 * l ≤ 8 * t by omega))
        obtain ⟨e, W, hW, -, -, -⟩ :=
          exists_intermediate_transfer_factorization hd hU L l x t hlx hlt1 hlt2 hL
        have hWW : W * Wᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
        have hWWh : Wᴴ * W = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
        set ρ' := (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm
        have hρ_dm : (reducedDensityMatrix U L l x t).IsDensityMatrix :=
          isDensityMatrix_reducedDensityMatrix hd hU.mem_unitaryGroup L l x t
        have hρ'_dm : ρ'.IsDensityMatrix := by
          refine (Matrix.isDensityMatrix_submatrix_equiv e.symm).mpr ?_
          rw [Matrix.isDensityMatrix_iff]
          refine ⟨by simpa [Matrix.mul_assoc] using
            hρ_dm.posSemidef.mul_mul_conjTranspose_same W, ?_⟩
          rw [Matrix.trace_mul_cycle, hWWh, Matrix.one_mul]; exact hρ_dm.trace
        have hent_eq : entanglementEntropy U L l x t = ρ'.vonNeumannEntropy := by
          rw [entanglementEntropy_def]
          dsimp only [ρ']
          rw [Matrix.vonNeumannEntropy_submatrix_equiv,
            Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWWh]
        have hnorm_eq : ‖ρ' - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ =
            ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ := by
          rw [← l2_opNorm_unitary_conj hW, ← l2_opNorm_submatrix_equiv e.symm]
          congr 1
          have h1 : W * (reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1) * Wᴴ =
              W * reducedDensityMatrix U L l x t * Wᴴ - ((d : ℝ) ^ (4 * l))⁻¹ • 1 := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              hWW]
          rw [h1]; ext i j; simp [ρ', Matrix.one_apply]
        rw [hmin, hent_eq]
        calc |ρ'.vonNeumannEntropy - (4 * l : ℝ) * Real.log d|
            ≤ K * ‖ρ' - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ := hlip ρ' hρ'_dm
          _ = K * ‖reducedDensityMatrix U L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ := by
              rw [hnorm_eq]
          _ ≤ K * ((C₀ * factor) * (lam₂ / (d : ℝ)) ^ x) :=
              mul_le_mul_of_nonneg_left (hstate hlt1 hlt2) hK.le
          _ ≤ C * (lam₂ / (d : ℝ)) ^ x := by
              dsimp only [C]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 1 K) (mul_nonneg hC₀.le hfac_pos.le))
                (pow_nonneg hq_nonneg x)

/-! ### 3. Almost-Sure Membrane Picture for Generic Dual-Unitary Families (Eqs. (17)–(18)) -/

/-- **Membrane picture for the generic left dual-unitary family $\mathcal{S}_{\leftarrow}$
(Eqs. (17)–(18))**: for every local dimension `1 ≤ d`, for `genericDUMeasure d`-a.e. gate
`leftDUGate p`, every interval length `l : ℕ` admits an exponential relaxation rate
`lam₂ ∈ [0, d)` and constant `C > 0` such that the intermediate-time reduced density matrix
converges exponentially in `x` to the maximally mixed state `((d : ℝ) ^ (4 * l))⁻¹ • 1` and the
disjoint-interval entanglement entropy obeys the membrane formula `min (8 * t) (4 * l) * log d` up
to `C * (lam₂ / d) ^ x` at all times `t`. -/
theorem ae_membrane_leftDUFamily {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d, ∀ l : ℕ,
      ∃ lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ), ∃ C > 0,
        ∀ (x t L : ℕ) [NeZero L], l ≤ x → 2 * l + x + 2 * t ≤ L →
          (x < 2 * t → 2 * t < x + 2 * l →
            ‖reducedDensityMatrix (leftDUGate p) L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ ≤
              C * (lam₂ / (d : ℝ)) ^ x) ∧
          |entanglementEntropy (leftDUGate p) L l x t -
              (min (8 * t) (4 * l) : ℝ) * Real.log d| ≤
            C * (lam₂ / (d : ℝ)) ^ x := by
  filter_upwards [theorem1_generic_leftTransferMatrix hd] with p hp l
  obtain ⟨_, _, ⟨lam₂, hlam, C₀, hC₀, hgap⟩, _⟩ := hp l
  obtain ⟨C, hC, hbound⟩ := membrane_of_transfer_gap hd (isDualUnitary_leftDUGate p) l hlam hC₀
    (Or.inl hgap)
  exact ⟨lam₂, hlam, C, hC, hbound⟩

/-- **Membrane picture for the generic right dual-unitary family $\mathcal{S}_{\rightarrow}$
(Eqs. (17)–(18))**: exact mirror of `ae_membrane_leftDUFamily` for `rightDUGate p`, using the
right-moving transfer matrix spectral gap `theorem1_generic_rightTransferMatrix`. -/
theorem ae_membrane_rightDUFamily {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d, ∀ l : ℕ,
      ∃ lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ), ∃ C > 0,
        ∀ (x t L : ℕ) [NeZero L], l ≤ x → 2 * l + x + 2 * t ≤ L →
          (x < 2 * t → 2 * t < x + 2 * l →
            ‖reducedDensityMatrix (rightDUGate p) L l x t - ((d : ℝ) ^ (4 * l))⁻¹ • 1‖ ≤
              C * (lam₂ / (d : ℝ)) ^ x) ∧
          |entanglementEntropy (rightDUGate p) L l x t -
              (min (8 * t) (4 * l) : ℝ) * Real.log d| ≤
            C * (lam₂ / (d : ℝ)) ^ x := by
  filter_upwards [theorem1_generic_rightTransferMatrix hd] with p hp l
  obtain ⟨_, _, ⟨lam₂, hlam, C₀, hC₀, hgap⟩, _⟩ := hp l
  obtain ⟨C, hC, hbound⟩ := membrane_of_transfer_gap hd (isDualUnitary_rightDUGate p) l hlam hC₀
    (Or.inr hgap)
  exact ⟨lam₂, hlam, C, hC, hbound⟩

end Papers.arxiv_2408_16750
