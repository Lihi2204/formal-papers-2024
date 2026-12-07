module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_2404_17263.UplinkGaussianLaws

import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Zero-Forcing and Maximum-Ratio Precoders, Biorthogonality, and Lemma 1

Strong-UE Gram matrix `strongGramMatrix` and its almost-sure invertibility (`|S_m| ≤ N`), PZF
(`zfPrecoder`, Eq. `(8)`) and MR (`mrPrecoder`, Eq. `(9)`) precoding vectors, biorthogonality
(`Eq. (10)`), Lemma 1 (`\label{lemma:wPZF}`, Eq. `(57)`), precoder norm second moments, and an
explicit counterexample to Appendix A `L1547` / `L1613` when `γ_{mk}` varies across `k ∈ S_m`.

## Main declarations

- `Papers.arxiv_2404_17263.strongGramMatrix`,
  `Papers.arxiv_2404_17263.ae_isUnit_det_strongGram`: strong-UE Gram matrix and invertibility.
- `Papers.arxiv_2404_17263.zfPrecoder`, `Papers.arxiv_2404_17263.mrPrecoder`,
  `Papers.arxiv_2404_17263.dotProduct_gHat_zfPrecoder_of_isUnit`,
  `Papers.arxiv_2404_17263.ae_dotProduct_gHat_zfPrecoder`: precoders and biorthogonality.
- `Papers.arxiv_2404_17263.integral_zfPrecoder_outerProd`,
  `Papers.arxiv_2404_17263.integral_normSq_zfPrecoder`,
  `Papers.arxiv_2404_17263.integral_normSq_mrPrecoder`,
  `Papers.arxiv_2404_17263.integral_trace_inv_strongGramMatrix`: Lemma 1 and trace identity.
- `Papers.arxiv_2404_17263.exists_appendixA_L1547_L1613_counterexample`: Appendix A disproof.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`): Section II-C (`L573–588`),
  Appendix A Lemma 1 (`L1530–1614`, Eqs. `(8)`–`(10)`, `(57)`).

## Formalization Notes

- Appendix A (`L1547`, `L1613`) claims
  `γ_{mk}² 𝔼[q_k q_k^†] = (γ_{mk}² / |S_m|) ∑_{k'} 𝔼[q_{k'} q_{k'}^†]` and
  `(1/N) 𝔼[tr((Ĝ_{S_m}^† Ĝ_{S_m})⁻¹)] = |S_m| / (N(N - |S_m|) γ_{mk})`, which fail when
  `γ_{mk'}` varies across `k' ∈ S_m` (`exists_appendixA_L1547_L1613_counterexample`). Eq. `(57)`
  itself holds and is proved via whitened `Z_m` and left unitary invariance.
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator

/-! ### Section 1: Strong-UE Indexing, Gram Matrix, and Almost-Sure Invertibility -/

/-- Canonical column index of `k ∈ S` inside `(S.orderEmbOfFin rfl)`. -/
def strongIndex {K : ℕ} (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm ⟨k, hk⟩

lemma strongIndex_def {K : ℕ} (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S) :
    strongIndex S hk = (S.orderIsoOfFin rfl).symm ⟨k, hk⟩ := (rfl)

@[simp] lemma orderEmbOfFin_strongIndex {K : ℕ} (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S) :
    S.orderEmbOfFin rfl (strongIndex S hk) = k := by
  rw [strongIndex_def, ← Finset.coe_orderIsoOfFin_apply S rfl]; simp

@[simp] lemma strongIndex_orderEmbOfFin {K : ℕ} (S : Finset (Fin K)) (j : Fin S.card) :
    strongIndex S (Finset.orderEmbOfFin_mem S rfl j) = j := by
  rw [strongIndex_def]; apply (S.orderIsoOfFin rfl).injective; ext; simp

lemma strongIndex_eq_iff {K : ℕ} {S : Finset (Fin K)} {k₁ k₂ : Fin K}
    (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) : strongIndex S hk₁ = strongIndex S hk₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ by simpa using congrArg (S.orderEmbOfFin rfl) h, fun h ↦ by subst h; rfl⟩

/-- Strong-UE channel-estimate Gram matrix `Ĝ_{S_m}ᴴ * Ĝ_{S_m}`. -/
noncomputable def strongGramMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : Matrix (Fin (S m).card) (Fin (S m).card) ℂ :=
  (estimateMatrix ρt β Φ S ω m)ᴴ * estimateMatrix ρt β Φ S ω m

lemma strongGramMatrix_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : strongGramMatrix ρt β Φ S ω m =
      (estimateMatrix ρt β Φ S ω m)ᴴ * estimateMatrix ρt β Φ S ω m := (rfl)

@[fun_prop] lemma measurable_strongGramMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ strongGramMatrix ρt β Φ S ω m) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [strongGramMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun n _ ↦
    (continuous_star.measurable.comp ((Matrix.measurable_apply (i := n) (j := i)).comp
      (measurable_estimateMatrix ρt β Φ S m))).mul
      ((Matrix.measurable_apply (i := n) (j := j)).comp (measurable_estimateMatrix ρt β Φ S m))

private noncomputable def normalizedScaleDiag {M K : ℕ} (τt : ℕ) (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (S : Fin M → Finset (Fin K)) (m : Fin M) :
    Matrix (Fin (S m).card) (Fin (S m).card) ℂ :=
  Matrix.diagonal fun j ↦
    (Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) : ℂ)

private lemma isUnit_det_normalizedScaleDiag {M K τt : ℕ} {ρt : ℝ} {β : Fin M → Fin K → ℝ}
    {S : Fin M → Finset (Fin K)} {m : Fin M} (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k ∈ S m, 0 < β m k) : IsUnit (normalizedScaleDiag τt ρt β S m).det := by
  rw [normalizedScaleDiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ _ (Finset.orderEmbOfFin_mem (S m) rfl j)))).ne'

private lemma inv_normalizedScaleDiag {M K τt : ℕ} {ρt : ℝ} {β : Fin M → Fin K → ℝ}
    {S : Fin M → Finset (Fin K)} {m : Fin M} (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k ∈ S m, 0 < β m k) :
    (normalizedScaleDiag τt ρt β S m)⁻¹ = Matrix.diagonal fun j ↦
      ((Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) : ℂ))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [normalizedScaleDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ _ (Finset.orderEmbOfFin_mem (S m) rfl j)))).ne')

private lemma strongGramMatrix_eq_diag_mul {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M)
    (hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k)) :
    strongGramMatrix ρt β Φ S ω m = normalizedScaleDiag τt ρt β S m *
      ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ * normalizedEstimateMatrix ρt β Φ S ω m) *
      normalizedScaleDiag τt ρt β S m := by
  have hDh : (normalizedScaleDiag τt ρt β S m)ᴴ = normalizedScaleDiag τt ρt β S m := by
    rw [normalizedScaleDiag, Matrix.diagonal_conjTranspose]; congr 1; funext j; simp
  rw [strongGramMatrix_def, estimateMatrix_eq_normalizedEstimateMatrix_mul_diagonal ρt β Φ S ω m hγ]
  change (normalizedEstimateMatrix ρt β Φ S ω m * normalizedScaleDiag τt ρt β S m)ᴴ *
      (normalizedEstimateMatrix ρt β Φ S ω m * normalizedScaleDiag τt ρt β S m) = _
  rw [Matrix.conjTranspose_mul, hDh, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma inv_strongGramMatrix_eq {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k ∈ S m, 0 < β m k) (hZ : IsUnit ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
      normalizedEstimateMatrix ρt β Φ S ω m).det) :
    (strongGramMatrix ρt β Φ S ω m)⁻¹ = (normalizedScaleDiag τt ρt β S m)⁻¹ *
      ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ * normalizedEstimateMatrix ρt β Φ S ω m)⁻¹ *
      (normalizedScaleDiag τt ρt β S m)⁻¹ := by
  have hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k) := fun k hk ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k hk)
  let Z := normalizedEstimateMatrix ρt β Φ S ω m
  let D := normalizedScaleDiag τt ρt β S m
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_det_normalizedScaleDiag hτ hρ hβ)
  have hZinv : (Zᴴ * Z) * (Zᴴ * Z)⁻¹ = 1 := Matrix.mul_nonsing_inv (Zᴴ * Z) hZ
  rw [strongGramMatrix_eq_diag_mul ρt β Φ S ω m hγ]
  refine Matrix.inv_eq_right_inv ?_
  calc (D * (Zᴴ * Z) * D) * (D⁻¹ * (Zᴴ * Z)⁻¹ * D⁻¹)
      = D * ((Zᴴ * Z) * ((D * D⁻¹) * (Zᴴ * Z)⁻¹)) * D⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDinv, Matrix.one_mul, hZinv, Matrix.mul_one, hDinv]

/-- Almost surely under `uplinkPilotMeasure`, `Z_mᴴ * Z_m` has unit determinant when
`(S m).card ≤ N`, `Φᴴ * Φ = 1`, `0 < τt`, `0 < ρt`, and `0 < β_{mk}` on `S m`. -/
theorem ae_isUnit_det_normalizedGram {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (hcard : (S m).card ≤ N) (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k ∈ S m, 0 < β m k) :
    ∀ᵐ ω ∂uplinkPilotMeasure M K τt N, IsUnit ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
      normalizedEstimateMatrix ρt β Φ S ω m).det := by
  have hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k) := fun k hk ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k hk)
  have hlaw := hasLaw_normalizedEstimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρ.le (fun k hk ↦ (hβ k hk).le) hγ
  have hae := ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := N)
    (K := (S m).card) hcard
  rw [← hlaw.map_eq] at hae; exact ae_of_ae_map hlaw.aemeasurable hae

/-- Almost surely under `uplinkPilotMeasure`, `strongGramMatrix` has unit determinant when
`(S m).card ≤ N`, `Φᴴ * Φ = 1`, `0 < τt`, `0 < ρt`, and `0 < β_{mk}` on `S m`. -/
theorem ae_isUnit_det_strongGram {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (hcard : (S m).card ≤ N) (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k ∈ S m, 0 < β m k) :
    ∀ᵐ ω ∂uplinkPilotMeasure M K τt N, IsUnit (strongGramMatrix ρt β Φ S ω m).det := by
  have hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k) := fun k hk ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k hk)
  have hD := isUnit_det_normalizedScaleDiag (τt := τt) (ρt := ρt) (β := β) (S := S) (m := m)
    hτ hρ hβ
  filter_upwards [ae_isUnit_det_normalizedGram ρt β hΦ S m hcard hτ hρ hβ] with ω hZ
  rw [strongGramMatrix_eq_diag_mul ρt β Φ S ω m hγ, Matrix.det_mul, Matrix.det_mul]
  exact (hD.mul hZ).mul hD

/-! ### Section 2: ZF and MR Precoders, Whitening, and Biorthogonality `(8)`–`(10)` -/

/-- Partial zero-forcing (PZF) downlink precoding vector `t^{ZF-Com}_{mk}` from Eq. `(8)`. -/
noncomputable def zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) : Fin N → ℂ :=
  if hk : k ∈ S m then
    (mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (estimateMatrix ρt β Φ S ω m *ᵥ
      ((strongGramMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1))
  else 0

lemma zfPrecoder_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) : zfPrecoder ρt β Φ S ω m k =
      if hk : k ∈ S m then
        (mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (estimateMatrix ρt β Φ S ω m *ᵥ
          ((strongGramMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1))
      else 0 := (rfl)

@[simp] lemma zfPrecoder_of_mem {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) {k : Fin K} (hk : k ∈ S m) :
    zfPrecoder ρt β Φ S ω m k = (mmseGain (τt : ℝ) ρt (β m k) : ℂ) •
      (estimateMatrix ρt β Φ S ω m *ᵥ
        ((strongGramMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1)) := by
  rw [zfPrecoder_def]; split_ifs; rfl

@[simp] lemma zfPrecoder_of_not_mem {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) {k : Fin K} (hk : k ∉ S m) :
    zfPrecoder ρt β Φ S ω m k = 0 := by rw [zfPrecoder_def]; split_ifs; rfl

private lemma measurable_matrix_inv_local (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Measurable (fun W : Matrix κ κ ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_conjTranspose_mul_inv (N K' : ℕ) :
    Measurable (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ (Zᴴ * Z)⁻¹) := by
  refine (measurable_matrix_inv_local (Fin K')).comp (Measurable.of_eval_matrix _ fun _ _ ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

@[fun_prop] lemma measurable_zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k) := by
  by_cases hk : k ∈ S m
  · have hm : Measurable (fun ω : UplinkPilotSpace M K τt N ↦ estimateMatrix ρt β Φ S ω m *ᵥ
        ((strongGramMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1)) := by
      refine measurable_pi_iff.mpr fun n ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := n) (j := j)).comp
          (measurable_estimateMatrix ρt β Φ S m)).mul
          (Finset.measurable_sum Finset.univ fun i _ ↦
            ((Matrix.measurable_apply (i := j) (j := i)).comp ((measurable_matrix_inv_local _).comp
              (measurable_strongGramMatrix ρt β Φ S m))).mul measurable_const)
    rw [show (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k) =
        fun ω ↦ (mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (estimateMatrix ρt β Φ S ω m *ᵥ
          ((strongGramMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1)) from
        funext fun ω ↦ zfPrecoder_of_mem _ _ _ _ _ _ hk]
    exact hm.const_smul (mmseGain (τt : ℝ) ρt (β m k) : ℂ)
  · simpa only [zfPrecoder_of_not_mem _ _ _ _ _ _ hk] using measurable_const

/-- Maximum-ratio (MR) downlink precoding vector `t^{MR-Com}_{mk} = ĝ_{mk}` from Eq. `(9)`. -/
noncomputable def mrPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) : Fin N → ℂ := gHat ρt β Φ ω m k

lemma mrPrecoder_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    mrPrecoder ρt β Φ ω m k = gHat ρt β Φ ω m k := (rfl)

@[simp] lemma mrPrecoder_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) : mrPrecoder ρt β Φ ω m k n = gHat ρt β Φ ω m k n := (rfl)

@[fun_prop] lemma measurable_mrPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ mrPrecoder ρt β Φ ω m k) :=
  measurable_gHat ρt β Φ m k

/-- Whitened representation of `zfPrecoder` on `{ω | IsUnit (Z_mᴴ * Z_m).det}`:
`t^{ZF-Com}_{mk} = √γ_{mk} • (Z_m *ᵥ ((Z_mᴴ * Z_m)⁻¹ *ᵥ e_j))`. -/
theorem zfPrecoder_eq_normalized {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) {k : Fin K} (hk : k ∈ S m)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k')
    (hZ : IsUnit ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
      normalizedEstimateMatrix ρt β Φ S ω m).det) :
    zfPrecoder ρt β Φ S ω m k = (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) •
      (normalizedEstimateMatrix ρt β Φ S ω m *ᵥ (((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
        normalizedEstimateMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1)) := by
  have hγ : ∀ k' ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k') := fun k' hk' ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k' hk')
  let Z := normalizedEstimateMatrix ρt β Φ S ω m
  let D := normalizedScaleDiag τt ρt β S m
  let j := strongIndex (S m) hk
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_det_normalizedScaleDiag hτ hρ hβ)
  have hmat : estimateMatrix ρt β Φ S ω m * (strongGramMatrix ρt β Φ S ω m)⁻¹ =
      (Z * (Zᴴ * Z)⁻¹) * D⁻¹ := by
    rw [estimateMatrix_eq_normalizedEstimateMatrix_mul_diagonal ρt β Φ S ω m hγ,
      inv_strongGramMatrix_eq ρt β Φ S ω m hτ hρ hβ hZ]
    change (Z * D) * (D⁻¹ * (Zᴴ * Z)⁻¹ * D⁻¹) = _
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D D⁻¹, hDinv, Matrix.one_mul]
  have hDinv_single : D⁻¹ *ᵥ Pi.single j (1 : ℂ) =
      ((Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ))⁻¹ • Pi.single j (1 : ℂ) := by
    ext i; rw [inv_normalizedScaleDiag hτ hρ hβ, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij, j]
  have hsqrt_sq : (mmseGain (τt : ℝ) ρt (β m k) : ℂ) *
      ((Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ))⁻¹ =
      (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) := by
    have hsne : (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ k hk)).ne'
    have hsq : (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) *
        (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) =
        (mmseGain (τt : ℝ) ρt (β m k) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hγ k hk).le
    rw [← hsq, mul_assoc, mul_inv_cancel₀ hsne, mul_one]
  rw [zfPrecoder_of_mem ρt β Φ S ω m hk, Matrix.mulVec_mulVec, hmat]
  change (mmseGain (τt : ℝ) ρt (β m k) : ℂ) •
      (((Z * (Zᴴ * Z)⁻¹) * D⁻¹) *ᵥ Pi.single j (1 : ℂ)) = _
  rw [← Matrix.mulVec_mulVec, hDinv_single, Matrix.mulVec_smul, smul_smul, hsqrt_sq,
    ← Matrix.mulVec_mulVec]

/-- Almost-sure whitened representation of `zfPrecoder`. -/
theorem ae_zfPrecoder_eq_normalized {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card ≤ N) (hτ : 0 < τt) (hρ : 0 < ρt)
    (hβ : ∀ k' ∈ S m, 0 < β m k') : ∀ᵐ ω ∂uplinkPilotMeasure M K τt N,
    zfPrecoder ρt β Φ S ω m k = (Real.sqrt (mmseGain (τt : ℝ) ρt (β m k)) : ℂ) •
      (normalizedEstimateMatrix ρt β Φ S ω m *ᵥ (((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
        normalizedEstimateMatrix ρt β Φ S ω m)⁻¹ *ᵥ Pi.single (strongIndex (S m) hk) 1)) := by
  filter_upwards [ae_isUnit_det_normalizedGram ρt β hΦ S m hcard hτ hρ hβ] with ω hZ
  exact zfPrecoder_eq_normalized ρt β Φ S ω m hk hτ hρ hβ hZ

/-- Deterministic biorthogonality Eq. `(10)` whenever `strongGramMatrix` is invertible. -/
theorem dotProduct_gHat_zfPrecoder_of_isUnit {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) {k k' : Fin K}
    (hk : k ∈ S m) (hk' : k' ∈ S m) (hG : IsUnit (strongGramMatrix ρt β Φ S ω m).det) :
    star (gHat ρt β Φ ω m k') ⬝ᵥ zfPrecoder ρt β Φ S ω m k =
      if k' = k then (mmseGain (τt : ℝ) ρt (β m k) : ℂ) else 0 := by
  let G := estimateMatrix ρt β Φ S ω m
  let j := strongIndex (S m) hk; let j' := strongIndex (S m) hk'
  have hrow : star (gHat ρt β Φ ω m k') = (Gᴴ) j' := by
    ext n; simp [G, j', estimateMatrix_apply, orderEmbOfFin_strongIndex]
  have hmul : (Gᴴ *ᵥ zfPrecoder ρt β Φ S ω m k) j' =
      (mmseGain (τt : ℝ) ρt (β m k) : ℂ) * (Pi.single j (1 : ℂ) : Fin (S m).card → ℂ) j' := by
    rw [zfPrecoder_of_mem ρt β Φ S ω m hk, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← strongGramMatrix_def,
      Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  rw [hrow]; change (Gᴴ *ᵥ zfPrecoder ρt β Φ S ω m k) j' = _; rw [hmul, Pi.single_apply]
  by_cases hkk' : k' = k
  · have hjj' : j' = j := (strongIndex_eq_iff hk' hk).mpr hkk'
    simp [hkk', hjj']
  · have hjj' : j' ≠ j := fun h ↦ hkk' ((strongIndex_eq_iff hk' hk).mp h)
    simp [hkk', hjj']

/-- Almost-sure biorthogonality Eq. `(10)` between `ĝ_{mk'}` and `t^{ZF-Com}_{mk}` for
`k, k' ∈ S_m`. -/
theorem ae_dotProduct_gHat_zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k k' : Fin K} (hk : k ∈ S m) (hk' : k' ∈ S m) (hcard : (S m).card ≤ N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k'' ∈ S m, 0 < β m k'') :
    ∀ᵐ ω ∂uplinkPilotMeasure M K τt N,
      star (gHat ρt β Φ ω m k') ⬝ᵥ zfPrecoder ρt β Φ S ω m k =
        if k' = k then (mmseGain (τt : ℝ) ρt (β m k) : ℂ) else 0 := by
  filter_upwards [ae_isUnit_det_strongGram ρt β hΦ S m hcard hτ hρ hβ] with ω hG
  exact dotProduct_gHat_zfPrecoder_of_isUnit ρt β Φ S ω m hk hk' hG

/-! ### Section 3: Outer Product and Lemma 1 (`lemma:wPZF`, Eq. `(57)`) -/

/-- Matrix outer product `v vᴴ` of `v : Fin N → ℂ`. -/
def outerProdVec {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

lemma outerProdVec_def {N : ℕ} (v : Fin N → ℂ) :
    outerProdVec v = Matrix.of fun i j ↦ v i * star (v j) := (rfl)

@[simp] lemma outerProdVec_apply {N : ℕ} (v : Fin N → ℂ) (i j : Fin N) :
    outerProdVec v i j = v i * star (v j) := (rfl)

@[fun_prop] lemma continuous_outerProdVec {N : ℕ} : Continuous (outerProdVec (N := N)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).mul (continuous_star.comp (continuous_apply j))

@[fun_prop] lemma measurable_outerProdVec {N : ℕ} : Measurable (outerProdVec (N := N)) :=
  continuous_outerProdVec.measurable

private lemma outerProdVec_smul_real {N : ℕ} (c : ℝ) (v : Fin N → ℂ) :
    outerProdVec ((c : ℂ) • v) = ((c ^ 2 : ℝ) : ℂ) • outerProdVec v := by
  ext i j
  simp only [outerProdVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring

private lemma outerProdVec_mulVec {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    outerProdVec (U *ᵥ v) = U * outerProdVec v * Uᴴ := by
  ext r s
  simp only [outerProdVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_outerProdVec {N : ℕ} (v : Fin N → ℂ) :
    (outerProdVec v).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, outerProdVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_normSq_eq_re_trace_outerProdVec {N : ℕ} (v : Fin N → ℂ) :
    ∑ n : Fin N, ‖v n‖ ^ 2 = ((outerProdVec v).trace).re := by
  simp only [Matrix.trace, Matrix.diag, outerProdVec_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private noncomputable def zfUnitVec {N K' : ℕ} (j : Fin K')
    (Z : Matrix (Fin N) (Fin K') ℂ) : Fin N → ℂ :=
  Z *ᵥ ((Zᴴ * Z)⁻¹ *ᵥ Pi.single j 1)

@[local fun_prop]
private lemma measurable_zfUnitVec {N K' : ℕ} (j : Fin K') : Measurable (zfUnitVec (N := N) j) := by
  refine measurable_pi_iff.mpr fun _ ↦ ?_
  simp only [zfUnitVec, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      (Matrix.measurable_apply.comp (measurable_conjTranspose_mul_inv N K')).mul measurable_const)

private lemma zfUnitVec_mul_left {N K' : ℕ} (j : Fin K')
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (Z : Matrix (Fin N) (Fin K') ℂ) :
    zfUnitVec j (U * Z) = U *ᵥ zfUnitVec j Z := by
  have hgram : (U * Z)ᴴ * (U * Z) = Zᴴ * Z := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U Z, hU, Matrix.one_mul]
  rw [zfUnitVec, hgram, zfUnitVec, ← Matrix.mulVec_mulVec]

private lemma star_zfUnitVec_dotProduct_self {N K' : ℕ} (j : Fin K')
    {Z : Matrix (Fin N) (Fin K') ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    star (zfUnitVec j Z) ⬝ᵥ zfUnitVec j Z = (Zᴴ * Z)⁻¹ j j := by
  let w := (Zᴴ * Z)⁻¹ *ᵥ Pi.single j (1 : ℂ)
  have hH : ((Zᴴ * Z)⁻¹)ᴴ = (Zᴴ * Z)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hw_eq : w j = (Zᴴ * Z)⁻¹ j j := by simp [w, Matrix.mulVec_single]
  have hw : star (w j) = w j := by
    rw [hw_eq]; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH j) j
  calc star (zfUnitVec j Z) ⬝ᵥ zfUnitVec j Z
      = (star w ᵥ* Zᴴ) ⬝ᵥ (Z *ᵥ w) := by rw [zfUnitVec, Matrix.star_mulVec]
    _ = star w ⬝ᵥ ((Zᴴ * Z) *ᵥ w) := by rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    _ = star w ⬝ᵥ Pi.single j (1 : ℂ) := by
          dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZ, Matrix.one_mulVec]
    _ = star (w j) := by rw [dotProduct_single, mul_one]; rfl
    _ = (Zᴴ * Z)⁻¹ j j := hw.trans hw_eq

private lemma norm_outerProdVec_zfUnitVec_le {N K' : ℕ} (j : Fin K')
    {Z : Matrix (Fin N) (Fin K') ℂ} (hZ : IsUnit (Zᴴ * Z).det) (r s : Fin N) :
    ‖outerProdVec (zfUnitVec j Z) r s‖ ≤ ‖(Zᴴ * Z)⁻¹ j j‖ := by
  have hsum_c : (∑ n : Fin N, ((‖zfUnitVec j Z n‖ ^ 2 : ℝ) : ℂ)) = (Zᴴ * Z)⁻¹ j j := by
    rw [← star_zfUnitVec_dotProduct_self j hZ, ← trace_outerProdVec]
    simp only [Matrix.trace, Matrix.diag, outerProdVec_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum_r : ∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2 = ((Zᴴ * Z)⁻¹ j j).re := by
    have hre := congrArg Complex.re hsum_c; rw [Complex.re_sum] at hre
    simp_rw [Complex.ofReal_re] at hre; exact hre
  have hr : ‖zfUnitVec j Z r‖ ^ 2 ≤ ∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2 :=
    Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖zfUnitVec j Z x‖) (Finset.mem_univ r)
  have hs : ‖zfUnitVec j Z s‖ ^ 2 ≤ ∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2 :=
    Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖zfUnitVec j Z x‖) (Finset.mem_univ s)
  have hsum_nn : 0 ≤ ∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (‖zfUnitVec j Z r‖ * ‖zfUnitVec j Z s‖) ^ 2 ≤
      (∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2) ^ 2 := by
    rw [mul_pow, sq (∑ n : Fin N, ‖zfUnitVec j Z n‖ ^ 2)]
    exact mul_le_mul hr hs (sq_nonneg _) hsum_nn
  rw [outerProdVec_apply, norm_mul, norm_star]
  exact ((abs_le_of_sq_le_sq' hsq hsum_nn).2).trans (hsum_r ▸ Complex.re_le_norm _)

private lemma hasLaw_conjTranspose_mul_stdComplexGaussian (N K' : ℕ) :
    HasLaw (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ Zᴴ * Z)
      (stdComplexWishartMeasure N K') (stdComplexGaussianMatrix N K') := by
  rw [stdComplexGaussianMatrix_def]
  exact hasLaw_conjTranspose_mul_complexGaussianMatrix N K' 0 1

private noncomputable def entryCLM {K' : ℕ} (j : Fin K') : Matrix (Fin K') (Fin K') ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ W j j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def traceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)

private lemma integrable_inv_entry_stdComplexGaussian {N K' : ℕ} (hKN : K' < N) (j : Fin K') :
    Integrable (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ (Zᴴ * Z)⁻¹ j j)
      (stdComplexGaussianMatrix N K') := by
  have hW : Integrable (fun W : Matrix (Fin K') (Fin K') ℂ ↦ W⁻¹ j j)
      (stdComplexWishartMeasure N K') :=
    (entryCLM j).integrable_comp (integrable_inv_stdComplexWishartMeasure hKN)
  have hlaw := hasLaw_conjTranspose_mul_stdComplexGaussian N K'
  rw [← hlaw.map_eq] at hW
  exact (integrable_map_measure ((Matrix.measurable_apply (i := j) (j := j)).comp
    (measurable_matrix_inv_local (Fin K'))).aestronglyMeasurable hlaw.aemeasurable).mp hW

private lemma integral_inv_entry_stdComplexGaussian {N K' : ℕ} (hKN : K' < N) (j : Fin K') :
    ∫ Z : Matrix (Fin N) (Fin K') ℂ, (Zᴴ * Z)⁻¹ j j ∂stdComplexGaussianMatrix N K' =
      ((N : ℂ) - (K' : ℂ))⁻¹ := by
  have hlaw := hasLaw_conjTranspose_mul_stdComplexGaussian N K'
  have hmap := integral_map hlaw.aemeasurable ((Matrix.measurable_apply (i := j) (j := j)).comp
    (measurable_matrix_inv_local (Fin K'))).aestronglyMeasurable
    (μ := stdComplexGaussianMatrix N K')
  rw [hlaw.map_eq] at hmap; dsimp only [Function.comp_apply] at hmap
  have hcomp := (entryCLM j).integral_comp_comm (integrable_inv_stdComplexWishartMeasure hKN)
  rw [integral_inv_stdComplexWishartMeasure hKN] at hcomp
  change (∫ W : Matrix (Fin K') (Fin K') ℂ, W⁻¹ j j ∂stdComplexWishartMeasure N K') =
    (((N : ℂ) - (K' : ℂ))⁻¹ • (1 : Matrix (Fin K') (Fin K') ℂ)) j j at hcomp
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcomp
  exact hmap.symm.trans hcomp

private lemma integrable_outerProdVec_zfUnitVec {N K' : ℕ} (hKN : K' < N) (j : Fin K') :
    Integrable (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ outerProdVec (zfUnitVec j Z))
      (stdComplexGaussianMatrix N K') := by
  have hentry (r s : Fin N) : Integrable
      (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ outerProdVec (zfUnitVec j Z) r s)
      (stdComplexGaussianMatrix N K') := by
    refine Integrable.mono' (integrable_inv_entry_stdComplexGaussian hKN j).norm
      ((Matrix.measurable_apply (i := r) (j := s)).comp
        (measurable_outerProdVec.comp (measurable_zfUnitVec j))).aestronglyMeasurable ?_
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKN.le] with Z hZ
    exact norm_outerProdVec_zfUnitVec_le j hZ r s
  have hdecomp : (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ outerProdVec (zfUnitVec j Z)) =
      fun Z ↦ ∑ r : Fin N, ∑ s : Fin N,
        (outerProdVec (zfUnitVec j Z) r s) • Matrix.single r s (1 : ℂ) := by
    funext Z; ext i k
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ (hentry r s).smul_const _

private lemma integral_outerProdVec_zfUnitVec {N K' : ℕ} (hKN : K' < N) (j : Fin K') :
    ∫ Z : Matrix (Fin N) (Fin K') ℂ, outerProdVec (zfUnitVec j Z)
        ∂stdComplexGaussianMatrix N K' =
      (((N : ℂ) * ((N : ℂ) - (K' : ℂ)))⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  let μ := stdComplexGaussianMatrix N K'
  have hint := integrable_outerProdVec_zfUnitVec hKN j
  let B := ∫ Z : Matrix (Fin N) (Fin K') ℂ, outerProdVec (zfUnitVec j Z) ∂μ
  have hconj (U : Matrix (Fin N) (Fin N) ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) :
      U * B * Uᴴ = B := by
    let LU : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ U * A * Uᴴ
          map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun _ _ ↦ by simp }
    have hcomm := LU.integral_comp_comm hint
    have hmulZ : (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ U * outerProdVec (zfUnitVec j Z) * Uᴴ) =
        fun Z ↦ outerProdVec (zfUnitVec j (U * Z)) := by
      funext Z; rw [← outerProdVec_mulVec, zfUnitVec_mul_left j hUhU]
    have hmL : Measurable (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ U * Z) := by
      refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply
    have hmap := integral_map hmL.aemeasurable
      (measurable_outerProdVec.comp (measurable_zfUnitVec j)).aestronglyMeasurable (μ := μ)
    rw [map_mul_left_stdComplexGaussianMatrix N K' hUU] at hmap
    dsimp only [Function.comp_apply] at hmap
    change LU B = B; rw [← hcomm]
    change ∫ Z, U * outerProdVec (zfUnitVec j Z) * Uᴴ ∂μ = B; rw [hmulZ]; exact hmap.symm
  have hoff (r s : Fin N) (hrs : r ≠ s) : B r s = 0 := by
    let U : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ if i = r then (-1 : ℂ) else 1
    have hUh : Uᴴ = U := by
      dsimp [U]; rw [Matrix.diagonal_conjTranspose]; congr 1
      funext i; by_cases hi : i = r <;> simp [hi]
    have hUU : U * Uᴴ = 1 := by
      rw [hUh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; by_cases hi : i = r <;> simp [hi]
    have heq := congrFun (congrFun (hconj U hUU (by simpa [hUh] using hUU)) r) s
    rw [hUh] at heq
    simp only [U, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, hrs.symm,
      neg_one_mul, mul_one] at heq
    exact CharZero.eq_neg_self_iff.mp heq.symm
  have hdiag (r s : Fin N) : B r r = B s s := by
    let U : Matrix (Fin N) (Fin N) ℂ := Matrix.swap ℂ r s
    have hUh : Uᴴ = U := Matrix.conjTranspose_swap r s
    have hUU : U * Uᴴ = 1 := by rw [hUh]; exact Matrix.swap_mul_self r s
    have heq := congrFun (congrFun (hconj U hUU (by simpa [hUh] using hUU)) r) r
    rw [hUh] at heq
    simpa [U, Matrix.mul_swap_apply_right, Matrix.swap_mul_apply_right] using heq.symm
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hKN
  let c : ℂ := B ⟨0, hNpos⟩ ⟨0, hNpos⟩
  have hB : B = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp [c, hdiag r ⟨0, hNpos⟩]
    · simp [hrs, hoff r s hrs]
  have htr_ae : (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ (outerProdVec (zfUnitVec j Z)).trace) =ᵐ[μ]
      fun Z ↦ (Zᴴ * Z)⁻¹ j j := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKN.le] with Z hZ
    rw [trace_outerProdVec, star_zfUnitVec_dotProduct_self j hZ]
  have htr_B : B.trace = (N : ℂ) * c := by
    rw [hB, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have htr_val : B.trace = ((N : ℂ) - (K' : ℂ))⁻¹ := by
    have h0 : traceCLM N B = ∫ Z, traceCLM N (outerProdVec (zfUnitVec j Z)) ∂μ :=
      ((traceCLM N).integral_comp_comm hint).symm
    change B.trace = ∫ Z, (outerProdVec (zfUnitVec j Z)).trace ∂μ at h0
    rw [h0, integral_congr_ae htr_ae]; exact integral_inv_entry_stdComplexGaussian hKN j
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hc : c = ((N : ℂ) * ((N : ℂ) - (K' : ℂ)))⁻¹ := by
    have hmul : (N : ℂ) * c = ((N : ℂ) - (K' : ℂ))⁻¹ := htr_B.symm.trans htr_val
    calc c = (N : ℂ)⁻¹ * ((N : ℂ) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
      _ = ((N : ℂ) * ((N : ℂ) - (K' : ℂ)))⁻¹ := by
          rw [hmul, mul_inv (N : ℂ) ((N : ℂ) - (K' : ℂ))]
  rw [← hc]; exact hB

/-- Integrability of `ω ↦ outerProdVec (zfPrecoder ρt β Φ S ω m k)` under `uplinkPilotMeasure`
for `k ∈ S m`, `|S_m| < N`, `Φᴴ * Φ = 1`, `0 < τt`, `0 < ρt`, and `0 < β_{mk'}` on `S m`. -/
theorem integrable_zfPrecoder_outerProd {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') :
    Integrable (fun ω : UplinkPilotSpace M K τt N ↦
      outerProdVec (zfPrecoder ρt β Φ S ω m k)) (uplinkPilotMeasure M K τt N) := by
  have hγ : ∀ k' ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k') := fun k' hk' ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k' hk')
  have hlaw := hasLaw_normalizedEstimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρ.le (fun k' hk' ↦ (hβ k' hk').le) hγ
  let j := strongIndex (S m) hk
  have hint_Z : Integrable (fun Z : Matrix (Fin N) (Fin (S m).card) ℂ ↦
      (mmseGain (τt : ℝ) ρt (β m k) : ℂ) • outerProdVec (zfUnitVec j Z))
      (stdComplexGaussianMatrix N (S m).card) :=
    (integrable_outerProdVec_zfUnitVec hcard j).smul (mmseGain (τt : ℝ) ρt (β m k) : ℂ)
  rw [← hlaw.map_eq] at hint_Z
  have hm : Measurable (fun Z : Matrix (Fin N) (Fin (S m).card) ℂ ↦
      (mmseGain (τt : ℝ) ρt (β m k) : ℂ) • outerProdVec (zfUnitVec j Z)) := by fun_prop
  refine ((integrable_map_measure hm.aestronglyMeasurable hlaw.aemeasurable).mp hint_Z).congr ?_
  filter_upwards [ae_zfPrecoder_eq_normalized ρt β hΦ S m hk hcard.le hτ hρ hβ] with ω hω
  rw [hω, outerProdVec_smul_real, Real.sq_sqrt (hγ k hk).le]; rfl

/-- Lemma 1 (`\label{lemma:wPZF}`, Eq. `(57)` `eq:outerprod_wPZF`):
`𝔼[t^{ZF-Com}_{mk} (t^{ZF-Com}_{mk})ᴴ] = (γ_{mk} / (N (N - |S_m|))) I_N`. -/
theorem integral_zfPrecoder_outerProd {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') :
    ∫ ω : UplinkPilotSpace M K τt N,
        outerProdVec (zfPrecoder ρt β Φ S ω m k) ∂uplinkPilotMeasure M K τt N =
      ((mmseGain (τt : ℝ) ρt (β m k) /
          ((N : ℝ) * ((N : ℝ) - ((S m).card : ℝ))) : ℝ) : ℂ) •
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hγ : ∀ k' ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k') := fun k' hk' ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k' hk')
  have hlaw := hasLaw_normalizedEstimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρ.le (fun k' hk' ↦ (hβ k' hk').le) hγ
  let j := strongIndex (S m) hk
  have hae : (fun ω : UplinkPilotSpace M K τt N ↦
        outerProdVec (zfPrecoder ρt β Φ S ω m k)) =ᵐ[uplinkPilotMeasure M K τt N]
      fun ω ↦ (mmseGain (τt : ℝ) ρt (β m k) : ℂ) •
        outerProdVec (zfUnitVec j (normalizedEstimateMatrix ρt β Φ S ω m)) := by
    filter_upwards [ae_zfPrecoder_eq_normalized ρt β hΦ S m hk hcard.le hτ hρ hβ] with ω hω
    rw [hω, outerProdVec_smul_real, Real.sq_sqrt (hγ k hk).le]; rfl
  have hmap := integral_map hlaw.aemeasurable
    (measurable_outerProdVec.comp (measurable_zfUnitVec j)).aestronglyMeasurable
    (μ := uplinkPilotMeasure M K τt N)
  rw [hlaw.map_eq] at hmap; dsimp only [Function.comp_apply] at hmap
  rw [integral_congr_ae hae, integral_smul, ← hmap, integral_outerProdVec_zfUnitVec hcard j,
    smul_smul]
  congr 1; push_cast [div_eq_mul_inv]; ring

/-- Integrability of `∑ n, ‖zfPrecoder ... ω m k n‖ ^ 2` under `uplinkPilotMeasure`. -/
theorem integrable_normSq_zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') :
    Integrable (fun ω : UplinkPilotSpace M K τt N ↦
        ∑ n : Fin N, ‖zfPrecoder ρt β Φ S ω m k n‖ ^ 2) (uplinkPilotMeasure M K τt N) := by
  have htr : Integrable (fun ω : UplinkPilotSpace M K τt N ↦
      (outerProdVec (zfPrecoder ρt β Φ S ω m k)).trace) (uplinkPilotMeasure M K τt N) :=
    (traceCLM N).integrable_comp (integrable_zfPrecoder_outerProd ρt β hΦ S m hk hcard hτ hρ hβ)
  simpa only [RCLike.re_eq_complex_re, sum_normSq_eq_re_trace_outerProdVec] using htr.re

/-- Second moment of the PZF precoder norm: `𝔼[‖t^{ZF-Com}_{mk}‖²] = γ_{mk} / (N - |S_m|)`. -/
theorem integral_normSq_zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') :
    ∫ ω : UplinkPilotSpace M K τt N,
        ∑ n : Fin N, ‖zfPrecoder ρt β Φ S ω m k n‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      mmseGain (τt : ℝ) ρt (β m k) / ((N : ℝ) - ((S m).card : ℝ)) := by
  have hint := integrable_zfPrecoder_outerProd (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hk hcard hτ hρ hβ
  have htr_comm := (traceCLM N).integral_comp_comm hint
  have htr_re := Complex.reCLM.integral_comp_comm ((traceCLM N).integrable_comp hint)
  have hcomp : (fun ω : UplinkPilotSpace M K τt N ↦
      ∑ n : Fin N, ‖zfPrecoder ρt β Φ S ω m k n‖ ^ 2) =
      fun ω ↦ Complex.reCLM (traceCLM N (outerProdVec (zfPrecoder ρt β Φ S ω m k))) := by
    funext ω; exact sum_normSq_eq_re_trace_outerProdVec _
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) hcard).ne'
  rw [hcomp, htr_re, htr_comm, integral_zfPrecoder_outerProd ρt β hΦ S m hk hcard hτ hρ hβ]
  change ((((mmseGain (τt : ℝ) ρt (β m k) / ((N : ℝ) * ((N : ℝ) - ((S m).card : ℝ))) : ℝ) : ℂ) •
      (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re = _
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hNne]; ring

private lemma integrable_normSq_mrPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρ : 0 ≤ ρt) (hβ : 0 ≤ β m k) (n : Fin N) :
    Integrable (fun ω : UplinkPilotSpace M K τt N ↦ ‖mrPrecoder ρt β Φ ω m k n‖ ^ 2)
      (uplinkPilotMeasure M K τt N) := by
  have hlaw := hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρ hβ
  have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n
  simp only [Pi.zero_apply, sub_zero] at hint; rw [← hlaw.map_eq] at hint
  exact (integrable_map_measure
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2).aestronglyMeasurable
    hlaw.aemeasurable).mp hint

/-- Integrability of `∑ n, ‖mrPrecoder ... ω m k n‖ ^ 2` under `uplinkPilotMeasure`. -/
theorem integrable_normSq_mrPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρ : 0 ≤ ρt) (hβ : 0 ≤ β m k) :
    Integrable (fun ω : UplinkPilotSpace M K τt N ↦
        ∑ n : Fin N, ‖mrPrecoder ρt β Φ ω m k n‖ ^ 2) (uplinkPilotMeasure M K τt N) :=
  integrable_finsetSum Finset.univ fun n _ ↦
    integrable_normSq_mrPrecoder_coord ρt β hΦ m k hρ hβ n

/-- Second moment of the MR precoder norm: `𝔼[‖t^{MR-Com}_{mk}‖²] = N * γ_{mk}`. -/
theorem integral_normSq_mrPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρ : 0 ≤ ρt) (hβ : 0 ≤ β m k) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ∑ n : Fin N, ‖mrPrecoder ρt β Φ ω m k n‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * mmseGain (τt : ℝ) ρt (β m k) := by
  have hlaw := hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρ hβ
  have hpsd : ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) •
      (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul
      (Complex.zero_le_real.mpr (mmseGain_nonneg (Nat.cast_nonneg τt) hρ hβ))
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_normSq_mrPrecoder_coord ρt β hΦ m k hρ hβ n]
  have hterm (n : Fin N) : ∫ ω : UplinkPilotSpace M K τt N,
      ‖mrPrecoder ρt β Φ ω m k n‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      mmseGain (τt : ℝ) ρt (β m k) := by
    have hcomp := integral_map hlaw.aemeasurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2).aestronglyMeasurable
      (μ := uplinkPilotMeasure M K τt N)
    rw [hlaw.map_eq] at hcomp
    have hmom := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ) hpsd n
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_re] at hmom
    exact hcomp.symm.trans hmom
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 4: Counterexample to Appendix A `L1547` and `L1613` -/

/-- Heterogeneous-gain expected inverse Gram trace identity repairing Appendix A `L1613`:
`𝔼[tr((Ĝ_{S_m}ᴴ Ĝ_{S_m})⁻¹)] = ∑_{k' ∈ S_m} ((N - |S_m|) γ_{mk'})⁻¹`. -/
theorem integral_trace_inv_strongGramMatrix {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (S : Fin M → Finset (Fin K)) (m : Fin M) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : ∀ k ∈ S m, 0 < β m k) :
    ∫ ω : UplinkPilotSpace M K τt N, (strongGramMatrix ρt β Φ S ω m)⁻¹.trace
        ∂uplinkPilotMeasure M K τt N =
      ∑ j : Fin (S m).card,
        (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j)) : ℂ)⁻¹ *
          ((N : ℂ) - ((S m).card : ℂ))⁻¹ := by
  have hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k) := fun k hk ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρ (hβ k hk)
  have hlaw := hasLaw_normalizedEstimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρ.le (fun k hk ↦ (hβ k hk).le) hγ
  have hae : (fun ω : UplinkPilotSpace M K τt N ↦ (strongGramMatrix ρt β Φ S ω m)⁻¹.trace)
      =ᵐ[uplinkPilotMeasure M K τt N]
      fun ω ↦ ∑ j : Fin (S m).card,
        (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j)) : ℂ)⁻¹ *
          ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
            normalizedEstimateMatrix ρt β Φ S ω m)⁻¹ j j := by
    filter_upwards [ae_isUnit_det_normalizedGram ρt β hΦ S m hcard.le hτ hρ hβ] with ω hZ
    rw [inv_strongGramMatrix_eq ρt β Φ S ω m hτ hρ hβ hZ]; simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_normalizedScaleDiag hτ hρ hβ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsq : (Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) : ℂ) *
        (Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) : ℂ) =
        (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j)) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hγ _ (Finset.orderEmbOfFin_mem (S m) rfl j)).le
    rw [mul_right_comm, ← mul_inv, hsq]
  have hmZ (j : Fin (S m).card) : Measurable (fun Z : Matrix (Fin N) (Fin (S m).card) ℂ ↦
      (Zᴴ * Z)⁻¹ j j) :=
    (Matrix.measurable_apply (i := j) (j := j)).comp (measurable_conjTranspose_mul_inv N _)
  have hint_j (j : Fin (S m).card) : Integrable (fun ω : UplinkPilotSpace M K τt N ↦
      (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j)) : ℂ)⁻¹ *
        ((normalizedEstimateMatrix ρt β Φ S ω m)ᴴ *
          normalizedEstimateMatrix ρt β Φ S ω m)⁻¹ j j) (uplinkPilotMeasure M K τt N) := by
    refine Integrable.const_mul ?_ _
    have hZ := integrable_inv_entry_stdComplexGaussian (N := N) hcard j
    rw [← hlaw.map_eq] at hZ
    exact (integrable_map_measure (hmZ j).aestronglyMeasurable hlaw.aemeasurable).mp hZ
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmap := integral_map hlaw.aemeasurable (hmZ j).aestronglyMeasurable
    (μ := uplinkPilotMeasure M K τt N)
  rw [hlaw.map_eq] at hmap
  rw [integral_const_mul, ← hmap, integral_inv_entry_stdComplexGaussian hcard j]

/-- Genuine-carrier counterexample (`M = 1, K = 2, τt = 2, N = 3, ρt = 1, S 0 = {0, 1}`)
disproving Appendix A `L1547` (`γ_{mk}² 𝔼[q_k q_kᴴ] = (γ_{mk}²/|S_m|) ∑_{k'} 𝔼[q_{k'} q_{k'}ᴴ]`)
and `L1613` (`(1/N) 𝔼[tr((Ĝᴴ Ĝ)⁻¹)] = |S_m| / (N(N - |S_m|)γ_{mk})`) when `γ_{mk'}` varies across
`k' ∈ S_m`. -/
theorem exists_appendixA_L1547_L1613_counterexample :
    ∃ (β : Fin 1 → Fin 2 → ℝ) (Φ : Matrix (Fin 2) (Fin 2) ℂ) (S : Fin 1 → Finset (Fin 2)),
      Φᴴ * Φ = 1 ∧ (∀ m k, 0 < β m k) ∧ S 0 = Finset.univ ∧ (S 0).card < 3 ∧
      mmseGain 2 1 (β 0 0) ≠ mmseGain 2 1 (β 0 1) ∧
      (let q : UplinkPilotSpace 1 2 2 3 → Fin 2 → Fin 3 → ℂ := fun ω k ↦
          (mmseGain 2 1 (β 0 k) : ℂ)⁻¹ • zfPrecoder 1 β Φ S ω 0 k
       (mmseGain 2 1 (β 0 0) ^ 2 : ℂ) •
          ∫ ω, outerProdVec (q ω 0) ∂uplinkPilotMeasure 1 2 2 3 ≠
        ((mmseGain 2 1 (β 0 0) ^ 2 / 2 : ℝ) : ℂ) •
          ∑ k' ∈ S 0, ∫ ω, outerProdVec (q ω k') ∂uplinkPilotMeasure 1 2 2 3 ∧
       (1 / (3 : ℂ)) *
          ∫ ω, (strongGramMatrix 1 β Φ S ω 0)⁻¹.trace ∂uplinkPilotMeasure 1 2 2 3 ≠
        ((2 : ℂ) / (3 * (3 - 2) * (mmseGain 2 1 (β 0 0) : ℂ)))) := by
  let β : Fin 1 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 3
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let S : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hγ0 : mmseGain 2 1 (β 0 0) = 2 / 3 := by simp [β, mmseGain_def]; norm_num
  have hγ1 : mmseGain 2 1 (β 0 1) = 18 / 7 := by simp [β, mmseGain_def]; norm_num
  refine ⟨β, Φ, S, by simp [Φ], fun _ k ↦ by fin_cases k <;> norm_num [β], rfl,
    by decide, by rw [hγ0, hγ1]; norm_num, ?_⟩
  dsimp only
  have hΦ : Φᴴ * Φ = 1 := by simp [Φ]
  have hβ : ∀ k ∈ S 0, 0 < β 0 k := fun k _ ↦ by fin_cases k <;> norm_num [β]
  have hcard_nat : (S 0).card = 2 := by decide
  have hq_int (k : Fin 2) :
      ∫ ω, outerProdVec ((mmseGain 2 1 (β 0 k) : ℂ)⁻¹ • zfPrecoder 1 β Φ S ω 0 k)
          ∂uplinkPilotMeasure 1 2 2 3 =
        ((mmseGain 2 1 (β 0 k) * 3 * (3 - 2) : ℝ)⁻¹ : ℂ) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hfn : (fun ω : UplinkPilotSpace 1 2 2 3 ↦
          outerProdVec ((mmseGain 2 1 (β 0 k) : ℂ)⁻¹ • zfPrecoder 1 β Φ S ω 0 k)) =
        fun ω ↦ (((mmseGain 2 1 (β 0 k))⁻¹ ^ 2 : ℝ) : ℂ) •
          outerProdVec (zfPrecoder 1 β Φ S ω 0 k) := by
      funext ω; rw [← Complex.ofReal_inv, outerProdVec_smul_real]
    rw [hfn, integral_smul, integral_zfPrecoder_outerProd 1 β hΦ S 0 (Finset.mem_univ k)
      (by decide) (by decide) zero_lt_one hβ, smul_smul]
    have hcard_r : ((S 0).card : ℝ) = 2 := by rw [hcard_nat]; norm_num
    have hγpos : mmseGain 2 1 (β 0 k) ≠ 0 :=
      (mmseGain_pos (by norm_num) zero_lt_one (hβ k (Finset.mem_univ k))).ne'
    congr 1; rw [hcard_r]; push_cast; field_simp [hγpos]
  constructor
  · intro heq
    have hsum : (∑ k' ∈ S 0, ∫ ω, outerProdVec ((mmseGain 2 1 (β 0 k') : ℂ)⁻¹ •
        zfPrecoder 1 β Φ S ω 0 k') ∂uplinkPilotMeasure 1 2 2 3) =
        (((mmseGain 2 1 (β 0 0) * 3 * (3 - 2) : ℝ)⁻¹ : ℂ) +
          ((mmseGain 2 1 (β 0 1) * 3 * (3 - 2) : ℝ)⁻¹ : ℂ)) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [S, Fin.sum_univ_two]; rw [hq_int 0, hq_int 1, add_smul]
    rw [hq_int 0, hsum] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hγ0, hγ1] at h00
    norm_num at h00
  · have htr := integral_trace_inv_strongGramMatrix (M := 1) (K := 2) (τt := 2) (N := 3)
      1 β hΦ S 0 (by decide) (by decide) zero_lt_one hβ
    have hsum_img : (∑ j : Fin (S 0).card,
        (mmseGain (2 : ℕ) 1 (β 0 ((S 0).orderEmbOfFin rfl j)) : ℂ)⁻¹ *
          (((3 : ℕ) : ℂ) - ((S 0).card : ℂ))⁻¹) =
        ∑ k ∈ S 0, (mmseGain 2 1 (β 0 k) : ℂ)⁻¹ * (((3 : ℕ) : ℂ) - ((S 0).card : ℂ))⁻¹ := by
      let f : Fin 2 → ℂ := fun k ↦
        (mmseGain 2 1 (β 0 k) : ℂ)⁻¹ * (((3 : ℕ) : ℂ) - ((S 0).card : ℂ))⁻¹
      change (∑ j : Fin (S 0).card, f ((S 0).orderEmbOfFin rfl j)) = ∑ k ∈ S 0, f k
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (S 0) rfl,
        Finset.sum_image fun a _ b _ hab ↦ ((S 0).orderEmbOfFin rfl).injective hab]
    have hcard_c : ((S 0).card : ℂ) = 2 := by rw [hcard_nat]; norm_num
    rw [htr, hsum_img]; simp only [S, Fin.sum_univ_two, hcard_c, hγ0, hγ1, Nat.cast_ofNat]; norm_num

end Papers.arxiv_2404_17263
