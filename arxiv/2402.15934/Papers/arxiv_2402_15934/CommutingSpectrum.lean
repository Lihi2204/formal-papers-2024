module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2402_15934.Pseudospectrum
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# The Commuting Case: Dimension Two, Gelfand Joint Spectrum, and Compact Realizations

This module formalizes the first half of Section 3 (*The commuting and essentially commuting
cases*, lines 262–318) of `arXiv:2402.15934`
(`multvariable_PS.tex`):

1. **Dimension $d = 2$ Clifford and essential Clifford spectra and the bilateral shift**:
   characterization $(x, y) \in \Lambda(A_1, A_2) \iff x + iy \in \sigma(A_1 + iA_2)$ (and its
   Calkin / essential-spectrum counterpart), construction of the bilateral shift $W$ on
   $\ell^2(\mathbb{Z}, \mathbb{C})$ with $\sigma(W) = \mathbb{T}^1$, and realization of the unit
   circle $\Lambda(A_1, A_2) = \mathbb{T}^1$ (Eq. 3.1).
2. **Commuting Hermitian $d$-tuples and the standard Gelfand joint spectrum (Lemma 3.1)**:
   the commutative generated unital $C^*$-subalgebra `generatedStarSubalgebra A`, the Gelfand
   joint spectrum `jointSpectrum A` (together with its ambient character-space, ideal-theoretic,
   and quadratic-spectrum characterizations), the scalar Clifford combination spectrum, and
   equality $\Lambda(A_1, \dots, A_d) = \mathrm{jointSpectrum}(A_1, \dots, A_d)$ for pairwise
   commuting Hermitian elements.
3. **Realizing any compact nonempty subset of $\mathbb{R}^d$ (Example 3.2)**:
   separability of $\ell^2(\mathbb{N}, \mathbb{C})$ and diagonal-operator realization of every
   compact nonempty $X \subseteq \mathbb{R}^d$ as $\Lambda(A_1, \dots, A_d)$ for pairwise
   commuting self-adjoint operators on a separable complex Hilbert space.

Block-commuting tuples, scalar coordinate reductions, and block-diagonal matrix cardinality bounds
(Theorems 3.3–3.5, lines 320–434) continue in
`Papers.«arxiv-2402.15934».CommutingBlockMatrix`. All results in this module are proved under
standard Lean axioms.

## Main declarations

- `isUnit_cstarMatrix_fin_two_offDiag_iff`, `mem_cliffordSpectrum_two_iff`,
  `mem_essentialCliffordSpectrum_two_iff`: $d = 2$ Clifford and essential Clifford spectrum
  characterizations via $A_0 + iA_1$.
- `bilateralShiftEquiv`, `bilateralShift`, `bilateralShift_mem_unitary`,
  `spectrum_bilateralShift`, `bilateralShiftRe`, `bilateralShiftIm`,
  `cliffordSpectrum_bilateralShiftRe_bilateralShiftIm`: the bilateral shift on
  $\ell^2(\mathbb{Z}, \mathbb{C})$ and the unit-circle Clifford spectrum example.
- `generatedStarSubalgebra`, `generatorInSubalgebra`, `mul_comm_of_mem_generatedStarSubalgebra`,
  `commCStarAlgebraGenerated`, `jointSpectrum`, `quadraticSpectrum_eq_characterSpace`,
  `quadraticSpectrum_eq_jointSpectrum_of_commute`, `jointSpectrum_eq_characterSpace`,
  `mem_jointSpectrum_iff_one_notMem_idealSpan`, `spectrum_sum_smul_cliffordRep_subset`,
  `cliffordSpectrum_eq_jointSpectrum_of_commute`: Gelfand joint spectrum and Lemma 3.1.
- `separableSpace_lp_nat_complex`, `exists_commuting_lp_cliffordSpectrum_eq`,
  `exists_separable_hilbert_commuting_cliffordSpectrum_eq`: Example 3.2.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 3
  (lines 262–318):
  - Dimension $d = 2$ localizer & Eq. (3.1) (lines 266–276):
    `isUnit_cstarMatrix_fin_two_offDiag_iff`, `mem_cliffordSpectrum_two_iff`,
    `mem_essentialCliffordSpectrum_two_iff`, `bilateralShift`, `spectrum_bilateralShift`,
    `cliffordSpectrum_bilateralShiftRe_bilateralShiftIm`.
  - Lemma 3.1 (lines 280–307): `generatedStarSubalgebra`, `jointSpectrum`,
    `spectrum_sum_smul_cliffordRep_subset`, `cliffordSpectrum_eq_jointSpectrum_of_commute`.
  - Example 3.2 (`\label{ex:any_space_occurs}`, lines 310–317):
    `separableSpace_lp_nat_complex`, `exists_commuting_lp_cliffordSpectrum_eq`,
    `exists_separable_hilbert_commuting_cliffordSpectrum_eq`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open WeakDual
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Dimension $d = 2$ Clifford Spectrum and the Bilateral Shift Circle Example -/

section DimensionTwoAndBilateralShift

/-- An off-diagonal $2 \times 2$ matrix $\begin{bmatrix} 0 & Y \\ X & 0 \end{bmatrix}$ in
$M_2(\mathcal{A})$ is invertible if and only if both off-diagonal entries $X$ and $Y$ are
invertible in $\mathcal{A}$. -/
theorem isUnit_cstarMatrix_fin_two_offDiag_iff {𝒜 : Type*} [CStarAlgebra 𝒜]
    {M : CStarMatrix (Fin 2) (Fin 2) 𝒜} (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) :
    IsUnit M ↔ IsUnit (M 1 0) ∧ IsUnit (M 0 1) := by
  constructor
  · rintro ⟨u, hu⟩
    let N : CStarMatrix (Fin 2) (Fin 2) 𝒜 := (u⁻¹ : (CStarMatrix (Fin 2) (Fin 2) 𝒜)ˣ)
    have hMN : M * N = 1 := hu ▸ u.mul_inv
    have hNM : N * M = 1 := hu ▸ u.inv_mul
    have hX1 : M 1 0 * N 0 1 = 1 := by
      have h := congr_fun (congr_fun hMN 1) 1
      simpa [CStarMatrix.mul_apply, Fin.sum_univ_two, h11] using h
    have hX2 : N 0 1 * M 1 0 = 1 := by
      have h := congr_fun (congr_fun hNM 0) 0
      simpa [CStarMatrix.mul_apply, Fin.sum_univ_two, h00] using h
    have hY1 : M 0 1 * N 1 0 = 1 := by
      have h := congr_fun (congr_fun hMN 0) 0
      simpa [CStarMatrix.mul_apply, Fin.sum_univ_two, h00] using h
    have hY2 : N 1 0 * M 0 1 = 1 := by
      have h := congr_fun (congr_fun hNM 1) 1
      simpa [CStarMatrix.mul_apply, Fin.sum_univ_two, h11] using h
    exact ⟨⟨⟨M 1 0, N 0 1, hX1, hX2⟩, rfl⟩, ⟨⟨M 0 1, N 1 0, hY1, hY2⟩, rfl⟩⟩
  · rintro ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
    let N : CStarMatrix (Fin 2) (Fin 2) 𝒜 :=
      CStarMatrix.ofMatrix (Matrix.of ![![0, (ux⁻¹ : 𝒜ˣ).1], ![(uy⁻¹ : 𝒜ˣ).1, 0]])
    have hMN : M * N = 1 := by
      ext i j
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [N, h00, h11, ← hux, ← huy]
    have hNM : N * M = 1 := by
      ext i j
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [N, h00, h11, ← hux, ← huy]
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- For two self-adjoint elements $A_0, A_1 \in \mathcal{A}$ and $(x, y) \in \mathbb{R}^2$,
$(x, y) \in \Lambda(A_0, A_1)$ if and only if $x + iy \in \sigma_{\mathbb{C}}(A_0 + iA_1)$. -/
theorem mem_cliffordSpectrum_two_iff {𝒜 : Type*} [CStarAlgebra 𝒜] {A : Fin 2 → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin 2)) :
    lam ∈ cliffordSpectrum A ↔
      (lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ) ∈ spectrum ℂ (A 0 + Complex.I • A 1) := by
  let L := spectralLocalizer A lam
  have h00 : L 0 0 = 0 := spectralLocalizer_two_apply_zero_zero A lam
  have h11 : L 1 1 = 0 := spectralLocalizer_two_apply_one_one A lam
  have hL_sa : IsSelfAdjoint L := isSelfAdjoint_spectralLocalizer hA lam
  have h01 : L 0 1 = star (L 1 0) := by
    have h := congr_fun (congr_fun hL_sa.star_eq 0) 1
    simpa [CStarMatrix.star_apply] using h.symm
  have h10 : L 1 0 = -(algebraMap ℂ 𝒜 ((lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ)) -
      (A 0 + Complex.I • A 1)) := by
    change spectralLocalizer A lam 1 0 = _
    rw [spectralLocalizer_two_apply_one_zero]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜 (lam.ofLp 0),
      IsScalarTower.algebraMap_apply ℝ ℂ 𝒜 (lam.ofLp 1), Complex.coe_algebraMap,
      map_add, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
    abel
  rw [mem_cliffordSpectrum_iff, spectrum.mem_iff, not_iff_not,
    isUnit_cstarMatrix_fin_two_offDiag_iff h00 h11, h01, isUnit_star, and_self, h10,
    IsUnit.neg_iff]

/-- Hilbert-space essential Clifford spectrum characterization in dimension $d = 2$: for
self-adjoint bounded operators $A_0, A_1 \in \mathcal{B}(H)$, $(x, y) \in \Lambda^{\mathrm{e}}(A_0,
A_1)$ if and only if $x + iy \in \sigma_{\mathrm{ess}}(A_0 + iA_1)$. -/
theorem mem_essentialCliffordSpectrum_two_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : Fin 2 → H →L[ℂ] H}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin 2)) :
    lam ∈ essentialCliffordSpectrum A ↔
      (lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ) ∈
        ContinuousLinearMap.essentialSpectrum ℂ (A 0 + Complex.I • A 1) := by
  have hAc : ∀ j, IsSelfAdjoint (ContinuousLinearMap.calkinMk ℂ H (A j)) := fun j ↦
    ContinuousLinearMap.calkinStarAlgHom_apply (A j) ▸
      (hA j).map (ContinuousLinearMap.calkinStarAlgHom H)
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk, mem_cliffordSpectrum_two_iff hAc,
    ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk, map_add, map_smul]

/-- The bilateral shift on $\ell^2(\mathbb{Z}, \mathbb{C})$ as a linear isometric equivalence
$(W x)_n = x_{n - 1}$. -/
def bilateralShiftEquiv : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ x (n - 1), by
    change Memℓp _ 2
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    exact (Equiv.subRight (1 : ℤ)).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))⟩
  invFun x := ⟨fun n ↦ x (n + 1), by
    change Memℓp _ 2
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    exact (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))⟩
  left_inv x := by ext n; exact congrArg x (add_sub_cancel_right n 1)
  right_inv x := by ext n; exact congrArg x (sub_add_cancel n 1)
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne',
      lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal

/-- The bilateral shift bounded operator $W \in \mathcal{B}(\ell^2(\mathbb{Z}, \mathbb{C}))$
defined by $(W x)_n = x_{n - 1}$. -/
def bilateralShift : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  bilateralShiftEquiv.toContinuousLinearEquiv

theorem bilateralShift_def :
    bilateralShift = (bilateralShiftEquiv.toContinuousLinearEquiv :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by rfl

@[simp, grind =]
theorem bilateralShift_apply (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShift x n = x (n - 1) := by rfl

@[simp, grind =]
theorem star_bilateralShift_apply (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (star bilateralShift) x n = x (n + 1) := by
  have hadj : star bilateralShift =
      (bilateralShiftEquiv.symm.toContinuousLinearEquiv :
        lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
    rw [bilateralShift_def, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    exact (bilateralShiftEquiv.inner_map_map (bilateralShiftEquiv.symm u) v).symm.trans (by simp)
  rw [hadj]; rfl

/-- The bilateral shift $W$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ is unitary, with adjoint
$(W^* x)_n = x_{n + 1}$. -/
theorem bilateralShift_mem_unitary :
    bilateralShift ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  rw [Unitary.mem_iff]
  constructor <;> ext x n <;> simp [sub_add_cancel, add_sub_cancel_right]

private lemma nontrivial_lp_int : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := by
  refine ⟨lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ ?_⟩
  have h0 := congr_arg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (f : ℤ → ℂ) 0) h; simp at h0

private def phaseDiagSeq (ζ : ℂ) (hζ : ‖ζ‖ = 1) : lp (fun _ : ℤ ↦ ℂ) ∞ :=
  ⟨fun n : ℤ ↦ ζ ^ n, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp [norm_zpow, hζ]⟩⟩

private lemma phaseDiagCLM_conj_bilateralShift {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    lp.diagonalCLM (p := 2) (phaseDiagSeq ζ hζ) * bilateralShift *
        lp.diagonalCLM (p := 2) (phaseDiagSeq ζ⁻¹ (by simp [hζ])) =
      ζ • bilateralShift := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  ext x n
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
    lp.diagonalCLM_apply, bilateralShift_apply, phaseDiagSeq]
  change ζ ^ n * ((ζ⁻¹) ^ (n - 1) * x (n - 1)) = ζ * x (n - 1)
  rw [inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hζ0]
  have hexp : n + -(n - 1) = 1 := by ring
  rw [hexp, zpow_one]

/-- The complex spectrum of the bilateral shift $W$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ is the
entire unit circle $\mathbb{T}^1 = \{z \in \mathbb{C} : \|z\| = 1\}$. -/
theorem spectrum_bilateralShift :
    spectrum ℂ bilateralShift = Metric.sphere (0 : ℂ) 1 := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_lp_int
  refine Set.Subset.antisymm (spectrum.subset_circle_of_unitary bilateralShift_mem_unitary) ?_
  obtain ⟨z₀, hz₀⟩ := spectrum.nonempty bilateralShift
  have hz₀_norm : ‖z₀‖ = 1 := by
    simpa using spectrum.subset_circle_of_unitary bilateralShift_mem_unitary hz₀
  intro w hw
  have hw_norm : ‖w‖ = 1 := by simpa using hw
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  let ζ : ℂ := z₀ * w⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, hz₀_norm, hw_norm]
  have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_norm
  let U := lp.diagonalCLM (p := 2) (phaseDiagSeq ζ hζ_norm)
  let V := lp.diagonalCLM (p := 2) (phaseDiagSeq ζ⁻¹ (by simp [hζ_norm]))
  have hUV : U * V = 1 := by
    change (lp.diagonalCLM (p := 2) (phaseDiagSeq ζ hζ_norm)).comp
      (lp.diagonalCLM (p := 2) (phaseDiagSeq ζ⁻¹ _)) = ContinuousLinearMap.id ℂ _
    rw [← lp.diagonalCLM_mul, ← lp.diagonalCLM_one]
    congr 1; ext n
    change ζ ^ n * (ζ⁻¹) ^ n = 1
    rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero n hζ_ne)]
  have hVU : V * U = 1 := by
    change (lp.diagonalCLM (p := 2) (phaseDiagSeq ζ⁻¹ _)).comp
      (lp.diagonalCLM (p := 2) (phaseDiagSeq ζ hζ_norm)) = ContinuousLinearMap.id ℂ _
    rw [← lp.diagonalCLM_mul, ← lp.diagonalCLM_one]
    congr 1; ext n
    change (ζ⁻¹) ^ n * ζ ^ n = 1
    rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero n hζ_ne)]
  have huU : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have huV : IsUnit V := ⟨⟨V, U, hVU, hUV⟩, rfl⟩
  rw [spectrum.mem_iff] at hz₀ ⊢
  intro hunit
  have hconj : U * (algebraMap ℂ _ z₀ - bilateralShift) * V =
      algebraMap ℂ _ ζ * (algebraMap ℂ _ w - bilateralShift) := by
    have h1 : U * bilateralShift * V = ζ • bilateralShift :=
      phaseDiagCLM_conj_bilateralShift hζ_norm
    have h2 : U * algebraMap ℂ _ z₀ * V = algebraMap ℂ _ z₀ := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hUV]
    have hz₀_eq : ζ * w = z₀ := inv_mul_cancel_right₀ hw_ne z₀
    rw [mul_sub, sub_mul, h1, h2, ← Algebra.smul_def, smul_sub, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul, hz₀_eq]
  have hu' : IsUnit (U * (algebraMap ℂ _ z₀ - bilateralShift) * V) := by
    rw [hconj]; exact ((Ne.isUnit hζ_ne).map (algebraMap ℂ _)).mul hunit
  have hu'' : IsUnit (V * (U * (algebraMap ℂ _ z₀ - bilateralShift) * V) * U) :=
    (huV.mul hu').mul huU
  have hback : V * (U * (algebraMap ℂ _ z₀ - bilateralShift) * V) * U =
      algebraMap ℂ _ z₀ - bilateralShift := by
    calc V * (U * (algebraMap ℂ _ z₀ - bilateralShift) * V) * U
        = (V * U) * (algebraMap ℂ _ z₀ - bilateralShift) * (V * U) := by simp only [mul_assoc]
      _ = algebraMap ℂ _ z₀ - bilateralShift := by rw [hVU, one_mul, mul_one]
  exact hz₀ (hback ▸ hu'')

/-- Self-adjoint real part $A_1 = \frac{1}{2}(W + W^*)$ of the bilateral shift on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def bilateralShiftRe : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (2⁻¹ : ℂ) • (bilateralShift + star bilateralShift)

theorem bilateralShiftRe_def :
    bilateralShiftRe = (2⁻¹ : ℂ) • (bilateralShift + star bilateralShift) := by rfl

/-- Self-adjoint imaginary part $A_2 = \frac{1}{2i}(W - W^*)$ of the bilateral shift on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def bilateralShiftIm : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (-(Complex.I * 2⁻¹)) • (bilateralShift - star bilateralShift)

theorem bilateralShiftIm_def :
    bilateralShiftIm = (-(Complex.I * 2⁻¹)) • (bilateralShift - star bilateralShift) := by rfl

/-- `bilateralShiftRe` is self-adjoint. -/
theorem isSelfAdjoint_bilateralShiftRe : IsSelfAdjoint bilateralShiftRe := by
  rw [bilateralShiftRe_def, IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
  congr 1; simp

/-- `bilateralShiftIm` is self-adjoint. -/
theorem isSelfAdjoint_bilateralShiftIm : IsSelfAdjoint bilateralShiftIm := by
  rw [bilateralShiftIm_def, IsSelfAdjoint, star_smul, star_sub, star_star]
  have hstar : star (-(Complex.I * 2⁻¹)) = Complex.I * 2⁻¹ := by simp
  rw [hstar, ← neg_sub, smul_neg, ← neg_smul]

/-- `bilateralShiftRe` and `bilateralShiftIm` commute. -/
theorem commute_bilateralShiftRe_bilateralShiftIm :
    Commute bilateralShiftRe bilateralShiftIm := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp bilateralShift_mem_unitary
  have hcW : Commute bilateralShift (star bilateralShift) := h2.trans h1.symm
  rw [bilateralShiftRe_def, bilateralShiftIm_def]
  exact ((Commute.refl bilateralShift).add_left hcW.symm).sub_right
    (hcW.add_left (Commute.refl _)) |>.smul_left _ |>.smul_right _

/-- Decomposition $A_1 + i A_2 = W$ recovering the bilateral shift from its self-adjoint real and
imaginary parts. -/
theorem bilateralShiftRe_add_I_smul_bilateralShiftIm :
    bilateralShiftRe + Complex.I • bilateralShiftIm = bilateralShift := by
  rw [bilateralShiftRe_def, bilateralShiftIm_def, smul_smul]
  have hI : Complex.I * -(Complex.I * (2⁻¹ : ℂ)) = 2⁻¹ := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [hI]
  module

/-- The Clifford spectrum of the commuting Hermitian pair $(A_1, A_2)$ associated with the
bilateral shift on $\ell^2(\mathbb{Z}, \mathbb{C})$ is the unit circle
$\mathbb{T}^1 = \{\boldsymbol{\lambda} \in \mathbb{R}^2 : \|\boldsymbol{\lambda}\| = 1\}$. -/
theorem cliffordSpectrum_bilateralShiftRe_bilateralShiftIm :
    cliffordSpectrum ![bilateralShiftRe, bilateralShiftIm] =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hA : ∀ j : Fin 2, IsSelfAdjoint (![bilateralShiftRe, bilateralShiftIm] j) := fun j ↦ by
    fin_cases j
    · exact isSelfAdjoint_bilateralShiftRe
    · exact isSelfAdjoint_bilateralShiftIm
  ext lam
  rw [mem_cliffordSpectrum_two_iff hA]
  change (lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ) ∈
    spectrum ℂ (bilateralShiftRe + Complex.I • bilateralShiftIm) ↔ _
  rw [bilateralShiftRe_add_I_smul_bilateralShiftIm, spectrum_bilateralShift,
    Metric.mem_sphere, Metric.mem_sphere, dist_zero_right, dist_zero_right]
  have hsq : ‖(lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ)‖ ^ 2 = ‖lam‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hre : ((lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ)).re = lam.ofLp 0 := by simp
    have him : ((lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ)).im = lam.ofLp 1 := by simp
    rw [Complex.normSq_apply, hre, him, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hnorm : ‖(lam.ofLp 0 : ℂ) + Complex.I * (lam.ofLp 1 : ℂ)‖ = ‖lam‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm]

end DimensionTwoAndBilateralShift

/-! ### Commuting Hermitian $d$-Tuples and the Standard Joint Spectrum -/

section CommutingJointSpectrum

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {d : ℕ}

/-- The unital $C^*$-subalgebra of $\mathcal{A}$ generated by a $d$-tuple
$A : \mathrm{Fin}\,d \to \mathcal{A}$, defined as the topological closure of the unital
$*$-subalgebra generated by $\{A_1, \dots, A_d\}$. -/
def generatedStarSubalgebra (A : Fin d → 𝒜) : StarSubalgebra ℂ 𝒜 :=
  (StarAlgebra.adjoin ℂ (Set.range A)).topologicalClosure

theorem generatedStarSubalgebra_def (A : Fin d → 𝒜) :
    generatedStarSubalgebra A = (StarAlgebra.adjoin ℂ (Set.range A)).topologicalClosure := by rfl

instance isClosed_generatedStarSubalgebra (A : Fin d → 𝒜) :
    IsClosed (generatedStarSubalgebra A : Set 𝒜) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Each coordinate $A_j$ belongs to `generatedStarSubalgebra A`. -/
theorem mem_generatedStarSubalgebra_self (A : Fin d → 𝒜) (j : Fin d) :
    A j ∈ generatedStarSubalgebra A :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ (Set.range A) ⟨j, rfl⟩)

/-- Coordinate $A_j$ viewed as an element of `generatedStarSubalgebra A`. -/
def generatorInSubalgebra (A : Fin d → 𝒜) (j : Fin d) : generatedStarSubalgebra A :=
  ⟨A j, mem_generatedStarSubalgebra_self A j⟩

@[simp, grind =]
theorem coe_generatorInSubalgebra (A : Fin d → 𝒜) (j : Fin d) :
    (generatorInSubalgebra A j : 𝒜) = A j := by rfl

/-- If $A_1, \dots, A_d \in \mathcal{A}$ are pairwise commuting self-adjoint elements, then any
two elements of `generatedStarSubalgebra A` commute. -/
theorem mul_comm_of_mem_generatedStarSubalgebra {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (hcomm : Pairwise fun j k ↦ Commute (A j) (A k))
    (x y : generatedStarSubalgebra A) : x * y = y * x := by
  let S₀ := StarAlgebra.adjoin ℂ (Set.range A)
  have hAj_Ak (j k : Fin d) : Commute (A j) (A k) := by
    by_cases hjk : j = k
    · subst hjk; exact Commute.refl _
    · exact hcomm hjk
  have hAj_S₀ (j : Fin d) : ∀ b ∈ S₀, Commute (A j) b := by
    intro b hb
    refine StarAlgebra.adjoin_induction (p := fun b _ ↦ Commute (A j) b)
      (fun c hc ↦ by rcases hc with ⟨k, rfl⟩; exact hAj_Ak j k)
      (fun r ↦ (Algebra.commutes r (A j)).symm)
      (fun u v _ _ hu hv ↦ hu.add_right hv)
      (fun u v _ _ hu hv ↦ hu.mul_right hv)
      (fun u _ hu ↦ ?_) hb
    change A j * star u = star u * A j
    have hst := congrArg star hu.eq
    rwa [star_mul, star_mul, (hA j).star_eq, eq_comm] at hst
  have hS₀_S₀ : ∀ a ∈ S₀, ∀ b ∈ S₀, a * b = b * a := by
    intro a ha b hb
    have hboth : Commute a b ∧ Commute a (star b) := by
      refine StarAlgebra.adjoin_induction
        (p := fun a _ ↦ Commute a b ∧ Commute a (star b))
        (fun c hc ↦ ?_)
        (fun r ↦ ⟨Algebra.commutes r b, Algebra.commutes r (star b)⟩)
        (fun u v _ _ hu hv ↦ ⟨hu.1.add_left hv.1, hu.2.add_left hv.2⟩)
        (fun u v _ _ hu hv ↦ ⟨hu.1.mul_left hv.1, hu.2.mul_left hv.2⟩)
        (fun u _ hu ↦ ?_) ha
      · rcases hc with ⟨j, rfl⟩
        exact ⟨hAj_S₀ j b hb, hAj_S₀ j (star b) (star_mem hb)⟩
      · refine ⟨?_, ?_⟩
        · change star u * b = b * star u
          have hst := congrArg star hu.2.eq
          rwa [star_mul, star_mul, star_star, eq_comm] at hst
        · change star u * star b = star b * star u
          have hst := congrArg star hu.1.eq
          rwa [star_mul, star_mul, eq_comm] at hst
    exact hboth.1.eq
  have hS₀_clos : ∀ a ∈ S₀, ∀ b ∈ closure (S₀ : Set 𝒜), a * b = b * a := by
    intro a ha b hb
    have hcl : IsClosed {z : 𝒜 | a * z = z * a} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact closure_minimal (fun z hz ↦ hS₀_S₀ a ha z hz) hcl hb
  have hclos_clos : ∀ a ∈ closure (S₀ : Set 𝒜), ∀ b ∈ closure (S₀ : Set 𝒜), a * b = b * a := by
    intro a ha b hb
    have hcl : IsClosed {z : 𝒜 | z * b = b * z} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact closure_minimal (fun z hz ↦ hS₀_clos z hz b hb) hcl ha
  exact Subtype.ext (hclos_clos x.1 x.2 y.1 y.2)

/-- Commutative $C^*$-algebra structure on `generatedStarSubalgebra A` for pairwise commuting
self-adjoint elements $A_1, \dots, A_d \in \mathcal{A}$. -/
@[instance_reducible]
def commCStarAlgebraGenerated {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (hcomm : Pairwise fun j k ↦ Commute (A j) (A k)) :
    CommCStarAlgebra (generatedStarSubalgebra A) :=
  let _ : NormedCommRing (generatedStarSubalgebra A) :=
    { (inferInstance : NormedRing (generatedStarSubalgebra A)) with
      mul_comm := mul_comm_of_mem_generatedStarSubalgebra hA hcomm }
  {}

/-- The standard Gelfand *joint spectrum* of a $d$-tuple $A : \mathrm{Fin}\,d \to \mathcal{A}$,
consisting of all $\boldsymbol{\lambda} \in \mathbb{R}^d$ for which there exists a character
$\varphi \in \mathrm{characterSpace}\,\mathbb{C}\,(\mathrm{generatedStarSubalgebra}\,A)$ satisfying
$\varphi(A_j) = \lambda_j$ for every $j$. -/
def jointSpectrum (A : Fin d → 𝒜) : Set (EuclideanSpace ℝ (Fin d)) :=
  {lam | ∃ φ : characterSpace ℂ (generatedStarSubalgebra A),
    ∀ j, φ (generatorInSubalgebra A j) = (lam.ofLp j : ℂ)}

theorem jointSpectrum_def (A : Fin d → 𝒜) :
    jointSpectrum A =
      {lam | ∃ φ : characterSpace ℂ (generatedStarSubalgebra A),
        ∀ j, φ (generatorInSubalgebra A j) = (lam.ofLp j : ℂ)} := by rfl

@[simp, grind =]
theorem mem_jointSpectrum_iff {A : Fin d → 𝒜} {lam : EuclideanSpace ℝ (Fin d)} :
    lam ∈ jointSpectrum A ↔
      ∃ φ : characterSpace ℂ (generatedStarSubalgebra A),
        ∀ j, φ (generatorInSubalgebra A j) = (lam.ofLp j : ℂ) := Iff.rfl

private lemma characterSpace_apply_isSelfAdjoint_eq_re {𝒞 : Type*} [CommCStarAlgebra 𝒞]
    (φ : characterSpace ℂ 𝒞) {c : 𝒞} (hc : IsSelfAdjoint c) :
    ((φ c).re : ℂ) = φ c := by
  have hgt : gelfandTransform ℂ 𝒞 (star c) φ = star (gelfandTransform ℂ 𝒞 c φ) := by
    rw [gelfandTransform_map_star]; rfl
  rw [hc.star_eq] at hgt
  change φ c = (starRingEnd ℂ) (φ c) at hgt
  exact Complex.conj_eq_iff_re.mp hgt.symm

/-- In a commutative unital $C^*$-algebra $\mathcal{C}$, the quadratic spectrum of self-adjoint
elements $C_1, \dots, C_d \in \mathcal{C}$ coincides with the set of joint character evaluations on
$\mathrm{characterSpace}\,\mathbb{C}\,\mathcal{C}$. -/
theorem quadraticSpectrum_eq_characterSpace {𝒞 : Type*} [CommCStarAlgebra 𝒞] {C : Fin d → 𝒞}
    (hC : ∀ j, IsSelfAdjoint (C j)) :
    quadraticSpectrum C =
      {lam | ∃ φ : characterSpace ℂ 𝒞, ∀ j, φ (C j) = (lam.ofLp j : ℂ)} := by
  ext lam
  rw [mem_quadraticSpectrum_iff, Set.mem_ofPred_eq]
  let φAlg := fun φ : characterSpace ℂ 𝒞 ↦ CharacterSpace.equivAlgHom φ
  have hφ_quad (φ : characterSpace ℂ 𝒞) :
      φ (quadraticLocalizer C lam) =
        ((∑ j : Fin d, ((φ (C j)).re - lam.ofLp j) ^ 2 : ℝ) : ℂ) := by
    change φAlg φ (quadraticLocalizer C lam) = _
    rw [quadraticLocalizer_def, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_sub, IsScalarTower.algebraMap_apply ℝ ℂ 𝒞, AlgHomClass.commutes,
      Complex.coe_algebraMap]
    change (φ (C j) - (lam.ofLp j : ℂ)) ^ 2 = _
    have hre_eq := (characterSpace_apply_isSelfAdjoint_eq_re φ (hC j)).symm
    nth_rw 1 [hre_eq]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_pow]
  constructor
  · intro hnot
    obtain ⟨φ, hφ0⟩ := CharacterSpace.exists_apply_eq_zero hnot
    refine ⟨φ, fun j ↦ ?_⟩
    rw [hφ_quad φ, Complex.ofReal_eq_zero] at hφ0
    have hj0 : ((φ (C j)).re - lam.ofLp j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hφ0 j (Finset.mem_univ j)
    have hre : (φ (C j)).re = lam.ofLp j := sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    rw [← characterSpace_apply_isSelfAdjoint_eq_re φ (hC j), hre]
  · rintro ⟨φ, hφ⟩ hu
    have h0 : φ (quadraticLocalizer C lam) = 0 := by
      rw [hφ_quad φ, Complex.ofReal_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (φ (C j)).re = lam.ofLp j := by rw [hφ j]; simp
      simp [hj]
    have hu_map : IsUnit (φAlg φ (quadraticLocalizer C lam)) := hu.map (φAlg φ).toMonoidHom
    change IsUnit (φ (quadraticLocalizer C lam)) at hu_map
    rw [h0] at hu_map
    exact not_isUnit_zero hu_map

/-- For pairwise commuting self-adjoint elements $A_1, \dots, A_d \in \mathcal{A}$, the quadratic
spectrum coincides with `jointSpectrum A`. -/
theorem quadraticSpectrum_eq_jointSpectrum_of_commute {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (hcomm : Pairwise fun j k ↦ Commute (A j) (A k)) :
    quadraticSpectrum A = jointSpectrum A := by
  let _ : CommCStarAlgebra (generatedStarSubalgebra A) := commCStarAlgebraGenerated hA hcomm
  have hAgen : ∀ j, IsSelfAdjoint (generatorInSubalgebra A j) := fun j ↦
    Subtype.ext (hA j).star_eq
  have hperm : quadraticSpectrum A = quadraticSpectrum (generatorInSubalgebra A) := by
    ext lam
    rw [mem_quadraticSpectrum_iff, mem_quadraticSpectrum_iff, not_iff_not]
    have hmap : (generatedStarSubalgebra A).subtype
        (quadraticLocalizer (generatorInSubalgebra A) lam) = quadraticLocalizer A lam :=
      map_quadraticLocalizer (generatedStarSubalgebra A).subtype (generatorInSubalgebra A) lam
    rw [← hmap, starAlgHom_isUnit_map_iff Subtype.val_injective]
  rw [hperm, quadraticSpectrum_eq_characterSpace (𝒞 := generatedStarSubalgebra A) hAgen,
    jointSpectrum_def]

/-- In a commutative unital $C^*$-algebra $\mathcal{A}$, `jointSpectrum A` for self-adjoint
elements $A_1, \dots, A_d \in \mathcal{A}$ coincides directly with joint character evaluations on
$\mathrm{characterSpace}\,\mathbb{C}\,\mathcal{A}$. -/
theorem jointSpectrum_eq_characterSpace {𝒞 : Type*} [CommCStarAlgebra 𝒞] {A : Fin d → 𝒞}
    (hA : ∀ j, IsSelfAdjoint (A j)) :
    jointSpectrum A =
      {lam | ∃ φ : characterSpace ℂ 𝒞, ∀ j, φ (A j) = (lam.ofLp j : ℂ)} := by
  rw [← quadraticSpectrum_eq_jointSpectrum_of_commute hA (fun _ _ _ ↦ Commute.all _ _),
    quadraticSpectrum_eq_characterSpace hA]

/-- Ideal-theoretic characterization of `jointSpectrum A` for pairwise commuting self-adjoint
elements $A_1, \dots, A_d \in \mathcal{A}$: $\boldsymbol{\lambda} \in \mathrm{jointSpectrum}\,A$
if and only if $1$ does not belong to the ideal generated by $\{A_j - \lambda_j I\}_{j = 1}^d$ in
`generatedStarSubalgebra A`. -/
theorem mem_jointSpectrum_iff_one_notMem_idealSpan {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (hcomm : Pairwise fun j k ↦ Commute (A j) (A k))
    (lam : EuclideanSpace ℝ (Fin d)) :
    lam ∈ jointSpectrum A ↔
      (1 : generatedStarSubalgebra A) ∉
        Ideal.span (Set.range fun j ↦
          generatorInSubalgebra A j -
            algebraMap ℂ (generatedStarSubalgebra A) (lam.ofLp j : ℂ)) := by
  let _ : CommCStarAlgebra (generatedStarSubalgebra A) := commCStarAlgebraGenerated hA hcomm
  set I : Ideal (generatedStarSubalgebra A) :=
    Ideal.span (Set.range fun j ↦
      generatorInSubalgebra A j - algebraMap ℂ (generatedStarSubalgebra A) (lam.ofLp j : ℂ))
  constructor
  · rintro ⟨φ, hφ⟩ h1I
    let φRing : generatedStarSubalgebra A →+* ℂ :=
      (CharacterSpace.equivAlgHom φ).toRingHom
    have hle : I ≤ RingHom.ker φRing := Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change (CharacterSpace.equivAlgHom φ)
        (generatorInSubalgebra A j - algebraMap ℂ _ (lam.ofLp j : ℂ)) = 0
      rw [map_sub, AlgHomClass.commutes]
      change φ (generatorInSubalgebra A j) - (lam.ofLp j : ℂ) = 0
      rw [hφ j, sub_self])
    have h10 : φRing 1 = 0 := hle h1I
    rw [map_one] at h10
    exact one_ne_zero h10
  · intro h1not
    rw [← quadraticSpectrum_eq_jointSpectrum_of_commute hA hcomm]
    have hmem : quadraticLocalizer (generatorInSubalgebra A) lam ∈ I := by
      rw [quadraticLocalizer_def]
      refine I.sum_mem fun j _ ↦ ?_
      rw [sq, IsScalarTower.algebraMap_apply ℝ ℂ (generatedStarSubalgebra A),
        Complex.coe_algebraMap]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
    have hnotUnit : ¬ IsUnit (quadraticLocalizer (generatorInSubalgebra A) lam) := fun hu ↦ by
      have htop : I = ⊤ := I.eq_top_of_isUnit_mem hmem hu
      exact h1not (htop ▸ Submodule.mem_top)
    rw [mem_quadraticSpectrum_iff]
    have hmap : (generatedStarSubalgebra A).subtype
        (quadraticLocalizer (generatorInSubalgebra A) lam) = quadraticLocalizer A lam :=
      map_quadraticLocalizer (generatedStarSubalgebra A).subtype (generatorInSubalgebra A) lam
    rwa [← hmap, starAlgHom_isUnit_map_iff Subtype.val_injective]

/-- For any Clifford representation $\Gamma : \mathrm{Fin}\,d \to M_r(\mathbb{C})$ with $r \ge 1$
and real scalars $\alpha : \mathrm{Fin}\,d \to \mathbb{R}$, every eigenvalue of
$\sum_j \alpha_j \Gamma_j$ lies in $\{\pm \sqrt{\sum_j \alpha_j^2}\}$, and
$\sum_j \alpha_j \Gamma_j$ is singular if and only if $\alpha = 0$. -/
theorem spectrum_sum_smul_cliffordRep_subset {r : ℕ} [NeZero r]
    {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ) (α : Fin d → ℝ) :
    spectrum ℂ (∑ j, (α j : ℂ) • Γ j) ⊆
      {(Real.sqrt (∑ j, α j ^ 2) : ℂ), -(Real.sqrt (∑ j, α j ^ 2) : ℂ)} ∧
    (¬ IsUnit (∑ j, (α j : ℂ) • Γ j) ↔ ∀ j, α j = 0) := by
  let M : Matrix (Fin r) (Fin r) ℂ := ∑ j, (α j : ℂ) • Γ j
  let s : ℝ := ∑ j, α j ^ 2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ sq_nonneg (α j)
  have hnt : Nontrivial (Matrix (Fin r) (Fin r) ℂ) := by
    refine ⟨0, 1, fun h ↦ zero_ne_one (α := ℂ) ?_⟩
    simpa using congr_fun (congr_fun h 0) 0
  have hM_sq : M ^ 2 = algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) ((Real.sqrt s : ℂ) ^ 2) := by
    change (∑ j, (α j : ℂ) • Γ j) ^ 2 = _
    rw [hΓ.sum_smul_sq α, Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_pow,
      Real.sq_sqrt hs_nn, Complex.ofReal_sum]
    congr 2; ext j; rw [Complex.ofReal_pow]
  have hunit_alg (c : ℂ) :
      IsUnit (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) c) ↔ c ≠ 0 := by
    constructor
    · intro hu h0; rw [h0, map_zero] at hu; exact not_isUnit_zero hu
    · intro hne; exact (Ne.isUnit hne).map (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ))
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · by_contra hzne
    have hdiff_ne : z ^ 2 - (Real.sqrt s : ℂ) ^ 2 ≠ 0 := fun h0 ↦
      hzne (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0))
    have hc : Commute (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) z) M := Algebra.commutes z M
    have hprod : (algebraMap ℂ _ z + M) * (algebraMap ℂ _ z - M) =
        algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) (z ^ 2 - (Real.sqrt s : ℂ) ^ 2) := by
      rw [← hc.sq_sub_sq, ← map_pow, hM_sq, ← map_sub]
    have hc_left : Commute (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) z)
        (algebraMap ℂ _ z - M) := Algebra.commutes z _
    have hc2 : Commute (algebraMap ℂ _ z + M) (algebraMap ℂ _ z - M) :=
      hc_left.add_left (hc.symm.sub_right (Commute.refl M))
    have hu_prod : IsUnit ((algebraMap ℂ _ z + M) * (algebraMap ℂ _ z - M)) :=
      hprod ▸ (hunit_alg _).mpr hdiff_ne
    exact spectrum.mem_iff.mp hz (hc2.isUnit_mul_iff.mp hu_prod).2
  · rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hM_sq, hunit_alg, not_not, sq_eq_zero_iff,
      Complex.ofReal_eq_zero, Real.sqrt_eq_zero hs_nn,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (α j)]
    simp

/-- If $A_1, \dots, A_d$ are pairwise commuting self-adjoint elements of a unital $C^*$-algebra
$\mathcal{A}$, then their Clifford spectrum equals their standard Gelfand joint spectrum:
$\Lambda(A_1, \dots, A_d) = \mathrm{jointSpectrum}(A_1, \dots, A_d)$. -/
theorem cliffordSpectrum_eq_jointSpectrum_of_commute {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (hcomm : Pairwise fun j k ↦ Commute (A j) (A k)) :
    cliffordSpectrum A = jointSpectrum A := by
  rw [← quadraticSpectrum_eq_jointSpectrum_of_commute hA hcomm]
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · ext lam
    rw [mem_cliffordSpectrum_iff, mem_quadraticSpectrum_iff, not_iff_not]
    exact ⟨fun _ ↦ Subsingleton.elim (quadraticLocalizer A lam) 1 ▸ isUnit_one,
      fun _ ↦ Subsingleton.elim (spectralLocalizer A lam) 1 ▸ isUnit_one⟩
  · ext lam
    rw [← cliffordPseudospectrum_eq_zero_iff_mem_cliffordSpectrum,
      ← quadraticPseudospectrum_eq_zero_iff_mem_quadraticSpectrum,
      cliffordPseudospectrum_eq_quadraticPseudospectrum_of_commute hA hcomm]

end CommutingJointSpectrum

/-! ### Realizing Any Compact Nonempty Subset of $\mathbb{R}^d$ on a Separable Hilbert Space -/

section AnyCompactOccurs

/-- The sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ is separable. -/
theorem separableSpace_lp_nat_complex :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)

/-- Every compact nonempty subset $X \subseteq \mathbb{R}^d$ arises as the Clifford spectrum of a
$d$-tuple of pairwise commuting self-adjoint bounded operators on the separable Hilbert space
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem exists_commuting_lp_cliffordSpectrum_eq {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    ∃ A : Fin d → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ j, IsSelfAdjoint (A j)) ∧
      (Pairwise fun j k ↦ Commute (A j) (A k)) ∧
      cliffordSpectrum A = X := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  have : Nonempty X := hX_ne.to_subtype
  obtain ⟨x, hx_dense⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hX_comp.isBounded
  let coordSeq : Fin d → lp (fun _ : ℕ ↦ ℂ) ∞ := fun j ↦
    ⟨fun n ↦ (((x n).1.ofLp j : ℝ) : ℂ), memℓp_infty ⟨C, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le (x n).1 j).trans (hC (x n).1 (x n).2)⟩⟩
  let A : Fin d → H₀ →L[ℂ] H₀ := fun j ↦
    lp.diagonalCLM (p := 2) (coordSeq j)
  have hA : ∀ j, IsSelfAdjoint (A j) := fun j ↦
    (lp.isSelfAdjoint_diagonalCLM_iff (coordSeq j)).mpr fun n ↦ Complex.conj_ofReal _
  have hcomm : Pairwise fun j k ↦ Commute (A j) (A k) := fun j k _ ↦ by
    change (A j).comp (A k) = (A k).comp (A j)
    rw [← lp.diagonalCLM_mul, ← lp.diagonalCLM_mul, mul_comm]
  refine ⟨A, hA, hcomm, ?_⟩
  rw [cliffordSpectrum_eq_jointSpectrum_of_commute hA hcomm,
    ← quadraticSpectrum_eq_jointSpectrum_of_commute hA hcomm]
  ext lam
  let qSeq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
    ⟨fun n ↦ ((‖(x n).1 - lam‖ ^ 2 : ℝ) : ℂ), memℓp_infty ⟨(C + ‖lam‖) ^ 2, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖(x n).1 - lam‖ ≤ C + ‖lam‖ :=
        (norm_sub_le _ _).trans (add_le_add (hC (x n).1 (x n).2) le_rfl)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2⟩⟩
  have hQ_eq : quadraticLocalizer A lam = lp.diagonalCLM (p := 2) qSeq := by
    have hdiag_sum : ∀ (s : Finset (Fin d)) (g : Fin d → lp (fun _ : ℕ ↦ ℂ) ∞),
        (∑ j ∈ s, lp.diagonalCLM (p := 2) (g j) : H₀ →L[ℂ] H₀) =
          lp.diagonalCLM (p := 2) (∑ j ∈ s, g j) := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.diagonalCLM_add, ih]
    let sqSeq : Fin d → lp (fun _ : ℕ ↦ ℂ) ∞ := fun j ↦
      ⟨fun n ↦ ((((x n).1.ofLp j - lam.ofLp j) ^ 2 : ℝ) : ℂ),
        memℓp_infty ⟨(C + ‖lam‖) ^ 2, by
          rintro _ ⟨n, rfl⟩
          dsimp only
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
          have hle : ‖(x n).1.ofLp j - lam.ofLp j‖ ≤ C + ‖lam‖ :=
            (PiLp.norm_apply_le ((x n).1 - lam) j).trans
              ((norm_sub_le _ _).trans (add_le_add (hC (x n).1 (x n).2) le_rfl))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2⟩⟩
    have hterm (j : Fin d) :
        (A j - algebraMap ℝ (H₀ →L[ℂ] H₀) (lam.ofLp j)) ^ 2 =
          lp.diagonalCLM (p := 2) (sqSeq j) := by
      let B : H₀ →L[ℂ] H₀ := A j - algebraMap ℝ (H₀ →L[ℂ] H₀) (lam.ofLp j)
      have hB_eval (u : H₀) (k : ℕ) :
          (B u) k = (((x k).1.ofLp j : ℂ) - (lam.ofLp j : ℂ)) * u k := by
        change ((A j - algebraMap ℝ (H₀ →L[ℂ] H₀) (lam.ofLp j)) u) k = _
        rw [sub_apply, IsScalarTower.algebraMap_apply ℝ ℂ (H₀ →L[ℂ] H₀),
          Complex.coe_algebraMap, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, lp.diagonalCLM_apply]
        change (((x k).1.ofLp j : ℂ) * u k - (lam.ofLp j : ℂ) * u k) = _
        ring
      ext v k
      change ((B ^ 2) v) k = (lp.diagonalCLM (p := 2) (sqSeq j) v) k
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hB_eval, hB_eval,
        lp.diagonalCLM_apply]
      change (((x k).1.ofLp j : ℂ) - (lam.ofLp j : ℂ)) *
          ((((x k).1.ofLp j : ℂ) - (lam.ofLp j : ℂ)) * v k) =
        ((((x k).1.ofLp j - lam.ofLp j) ^ 2 : ℝ) : ℂ) * v k
      push_cast; ring
    refine (quadraticLocalizer_def A lam).trans
      ((Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_)
    rw [hdiag_sum]
    congr 1; ext n
    have hsum_eval : ∀ (s : Finset (Fin d)) (g : Fin d → lp (fun _ : ℕ ↦ ℂ) ∞),
        (∑ j ∈ s, g j) n = ∑ j ∈ s, g j n := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [hsum_eval]
    change ∑ j : Fin d, ((((x n).1.ofLp j - lam.ofLp j) ^ 2 : ℝ) : ℂ) =
      ((‖(x n).1 - lam‖ ^ 2 : ℝ) : ℂ)
    rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
    rfl
  rw [mem_quadraticSpectrum_iff, hQ_eq]
  have h0_spec : ¬ IsUnit (lp.diagonalCLM (p := 2) qSeq) ↔
      (0 : ℂ) ∈ spectrum ℂ (lp.diagonalCLM (p := 2) qSeq) := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
  rw [h0_spec, lp.mem_spectrum_diagonalCLM_iff]
  constructor
  · intro h0_clos
    rw [← hX_comp.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp h0_clos (ε ^ 2) (sq_pos_of_pos hε)
    rw [dist_zero_left, show qSeq n = ((‖(x n).1 - lam‖ ^ 2 : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
    refine ⟨(x n).1, (x n).2, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn
  · intro hlam
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp
      (hx_dense ⟨lam, hlam⟩) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨qSeq n, ⟨n, rfl⟩, ?_⟩
    rw [dist_zero_left, show qSeq n = ((‖(x n).1 - lam‖ ^ 2 : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hdist : ‖(x n).1 - lam‖ < Real.sqrt ε := by
      simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn
    exact ((sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr hdist).trans_eq
      (Real.sq_sqrt hε.le)

/-- Existential separable Hilbert space realization: for every compact nonempty subset
$X \subseteq \mathbb{R}^d$, there exist a separable complex Hilbert space $H$ and pairwise
commuting self-adjoint operators $A_1, \dots, A_d \in \mathcal{B}(H)$ with
$\Lambda(A_1, \dots, A_d) = X$. -/
theorem exists_separable_hilbert_commuting_cliffordSpectrum_eq {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (A : Fin d → H →L[ℂ] H),
      (∀ j, IsSelfAdjoint (A j)) ∧
      (Pairwise fun j k ↦ Commute (A j) (A k)) ∧
      cliffordSpectrum A = X := by
  obtain ⟨A, hA, hcomm, hspec⟩ := exists_commuting_lp_cliffordSpectrum_eq hX_comp hX_ne
  exact ⟨lp (fun _ : ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
    separableSpace_lp_nat_complex, A, hA, hcomm, hspec⟩

end AnyCompactOccurs

end Papers.arxiv_2402_15934
