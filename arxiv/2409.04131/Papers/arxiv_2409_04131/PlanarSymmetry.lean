module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v1),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2409_04131.PlanarIntegral
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Symmetry Properties of Jacobi Coefficients for Isotropic Random Tensors

Complete proof of Section 3 (`[SIKZ]`, Eqs. (4)–(6)) of A. S. Il'yn, A. V. Kopyev, V. A. Sirota,
and K. P. Zybin, *Stochastic identities for random isotropic fields* (`arXiv:2409.04131v1`,
*Phys. Rev. Fluids* 10, L022602):

1. Adjacent-pair permutation symmetry `m_p ↔ m_{p+1}` of the Jacobi correlator
   `C(m_1, ..., m_d) = ⟨D_1^{m_1+1} ⋯ D_d^{m_d+d}⟩` whenever the tensor law `μ` is invariant under
   rotations in the `(p, p + 1)` plane (Eqs. (4)–(5)).
2. Equivalence between density conjugation invariance `ρ(A) = ρ(Oᵀ A O)` and measure conjugation
   invariance on `μ = volume.withDensity ρ`.
3. Full symmetric-group invariance `C(m ∘ σ) = C(m)` for every `σ ∈ S_d` under `SO(d)` or `O(d)`
   isotropy (Eq. (6), L181–L189), proved by induction over adjacent transpositions via
   `Equiv.Perm.mclosure_swap_castSucc_succ`.

## Main declarations

* `Papers.arxiv_2409_04131.leadingMinorSq_conj_adjPlaneRotation_of_le`,
  `Papers.arxiv_2409_04131.leadingMinorSq_conj_adjPlaneRotation_of_gt`,
  `Papers.arxiv_2409_04131.exists_quadForm_leadingMinorSq_conj_adjPlaneRotation`: transformation
  of all leading principal minors of `Γ` under conjugation by `adjPlaneRotation p θ`.
* `Papers.arxiv_2409_04131.jacobiCorrelatorENN_swap_adj`,
  `Papers.arxiv_2409_04131.jacobiCorrelator_swap_adj`: Eq. (5) adjacent-pair symmetry under
  `(p, p + 1)` planar rotation invariance (`IsPlaneRotationInvariant μ p`).
* `Papers.arxiv_2409_04131.isPlaneRotationInvariant_withDensity_of_conj`,
  `Papers.arxiv_2409_04131.isIsotropicMatrixLaw_withDensity_of_conj`: density-to-measure bridges
  for Eqs. (4) and (6).
* `Papers.arxiv_2409_04131.jacobiCorrelatorENN_perm_of_isSOInvariant`,
  `Papers.arxiv_2409_04131.jacobiCorrelator_perm_of_isSOInvariant`,
  `Papers.arxiv_2409_04131.jacobiCorrelatorENN_perm`,
  `Papers.arxiv_2409_04131.jacobiCorrelator_perm`: full `S_d` permutation symmetry of the
  correlator under `SO(d)` and `O(d)` isotropy.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v1`):
  - Eq. (`\label{E:p-iso}`, L164–L173) -> `isPlaneRotationInvariant_withDensity_of_conj`
  - Eq. (`\label{E:correlator}`, L174–L180) -> `jacobiCorrelatorENN_swap_adj`,
    `jacobiCorrelator_swap_adj`
  - Eq. (6) & `S_d` symmetry (L181–L189) -> `isIsotropicMatrixLaw_withDensity_of_conj`,
    `jacobiCorrelatorENN_perm`, `jacobiCorrelator_perm`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. `2 × 2` symmetric positive-definite `SO(2)` diagonalization -/

section FinTwoDiag

private noncomputable def rot2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

private lemma rot2_mul (α β : ℝ) : rot2 α * rot2 β = rot2 (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_transpose (α : ℝ) : (rot2 α)ᵀ = rot2 (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

private lemma rot2_det (φ : ℝ) : (rot2 φ).det = 1 := by
  rw [rot2, Matrix.det_fin_two_of]
  linarith [Real.sin_sq_add_cos_sq φ]

private lemma exists_angle_of_sq_add_sq_eq_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  let z : ℂ := ⟨c, s⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linarith
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hnorm, div_one]
  · rw [Complex.sin_arg, hnorm, div_one]

/-- Every symmetric positive-definite `2 × 2` real matrix can be conjugated by a planar rotation
`rot2 φ ∈ SO(2)` to a positive diagonal matrix `diagonal ![lam₁, lam₂]`. -/
private lemma exists_rot2_diag_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ (φ lam₁ lam₂ : ℝ), 0 < lam₁ ∧ 0 < lam₂ ∧
      S = rot2 φ * Matrix.diagonal ![lam₁, lam₂] * (rot2 φ)ᵀ := by
  have hH : S.IsHermitian := hS.isHermitian
  let U0 : Matrix (Fin 2) (Fin 2) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  have hU0_orth : U0 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := (hH.eigenvectorUnitary).prop
  have hspec : S = U0 * Matrix.diagonal hH.eigenvalues * U0ᵀ := by
    have hs := hH.spectral_theorem
    simpa [U0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let μ₁ : ℝ := hH.eigenvalues 0
  let μ₂ : ℝ := hH.eigenvalues 1
  have hμ₁ : 0 < μ₁ := hS.eigenvalues_pos 0
  have hμ₂ : 0 < μ₂ := hS.eigenvalues_pos 1
  have hdiag_eq : Matrix.diagonal hH.eigenvalues = Matrix.diagonal ![μ₁, μ₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [μ₁, μ₂]
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU0_orth with hdet1 | hdet_neg
  · have hSO : U0 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hU0_orth, hdet1⟩
    rcases Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hSO with ⟨h00, h01, hsq⟩
    have hsq' : U0 0 0 ^ 2 + U0 1 0 ^ 2 = 1 := by
      rw [h01] at hsq
      linarith
    obtain ⟨φ, hc, hs⟩ := exists_angle_of_sq_add_sq_eq_one hsq'
    have hU0_eq : U0 = rot2 φ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot2, hc, hs, h00, h01]
    exact ⟨φ, μ₁, μ₂, hμ₁, hμ₂, by rw [hspec, hdiag_eq, hU0_eq]⟩
  · let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    have hJ_det : J.det = -1 := by simp [J, Matrix.det_fin_two]
    let U : Matrix (Fin 2) (Fin 2) ℝ := U0 * J
    have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
      Submonoid.mul_mem _ hU0_orth hJ_orth
    have hU_det : U.det = 1 := by
      rw [Matrix.det_mul, hdet_neg, hJ_det]
      ring
    have hSO : U ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hU_orth, hU_det⟩
    rcases Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hSO with ⟨h00, h01, hsq⟩
    have hsq' : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
      rw [h01] at hsq
      linarith
    obtain ⟨φ, hc, hs⟩ := exists_angle_of_sq_add_sq_eq_one hsq'
    have hU_eq : U = rot2 φ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rot2, hc, hs, h00, h01]
    have hJ_diag : J * Matrix.diagonal ![μ₁, μ₂] * Jᵀ = Matrix.diagonal ![μ₁, μ₂] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    have hU_conj : U * Matrix.diagonal ![μ₁, μ₂] * Uᵀ =
        U0 * Matrix.diagonal ![μ₁, μ₂] * U0ᵀ := by
      dsimp only [U]
      rw [Matrix.transpose_mul]
      calc
        U0 * J * Matrix.diagonal ![μ₁, μ₂] * (Jᵀ * U0ᵀ)
          = U0 * (J * Matrix.diagonal ![μ₁, μ₂] * Jᵀ) * U0ᵀ := by simp only [Matrix.mul_assoc]
        _ = U0 * Matrix.diagonal ![μ₁, μ₂] * U0ᵀ := by rw [hJ_diag]
    exact ⟨φ, μ₁, μ₂, hμ₁, hμ₂, by rw [hspec, hdiag_eq, ← hU_conj, hU_eq]⟩

private lemma rot2_conj_apply_zero_zero (φ θ lam₁ lam₂ : ℝ) :
    (((rot2 θ)ᵀ * (rot2 φ * Matrix.diagonal ![lam₁, lam₂] * (rot2 φ)ᵀ) * rot2 θ) 0 0) =
      lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2 := by
  have hstep : (rot2 θ)ᵀ * (rot2 φ * Matrix.diagonal ![lam₁, lam₂] * (rot2 φ)ᵀ) * rot2 θ =
      rot2 (φ - θ) * Matrix.diagonal ![lam₁, lam₂] * (rot2 (φ - θ))ᵀ := by
    rw [rot2_transpose θ, rot2_transpose φ, rot2_transpose (φ - θ)]
    calc
      rot2 (-θ) * (rot2 φ * Matrix.diagonal ![lam₁, lam₂] * rot2 (-φ)) * rot2 θ
        = ((rot2 (-θ) * rot2 φ) * Matrix.diagonal ![lam₁, lam₂]) * (rot2 (-φ) * rot2 θ) := by
            simp only [Matrix.mul_assoc]
      _ = rot2 (-θ + φ) * Matrix.diagonal ![lam₁, lam₂] * rot2 (-φ + θ) := by
            rw [rot2_mul, rot2_mul]
      _ = rot2 (φ - θ) * Matrix.diagonal ![lam₁, lam₂] * rot2 (-(φ - θ)) := by
            have h1 : -θ + φ = φ - θ := by ring
            have h2 : -φ + θ = -(φ - θ) := by ring
            rw [h1, h2]
  rw [hstep]
  simp only [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hc : Real.cos (φ - θ) = Real.cos (θ - φ) := by
    rw [show φ - θ = -(θ - φ) by ring, Real.cos_neg]
  have hs : Real.sin (φ - θ) = -Real.sin (θ - φ) := by
    rw [show φ - θ = -(θ - φ) by ring, Real.sin_neg]
  simp [hc, hs]
  ring

private lemma rot2_diag_det (φ lam₁ lam₂ : ℝ) :
    (rot2 φ * Matrix.diagonal ![lam₁, lam₂] * (rot2 φ)ᵀ).det = lam₁ * lam₂ := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rot2_det, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp

end FinTwoDiag

/-! ### 2. Leading principal minors under `adjPlaneRotation p θ` -/

section BlockMinors

variable {d : ℕ}

/-- Leading principal minors of order `k ≤ p` are invariant under conjugation by
`adjPlaneRotation p θ`. -/
theorem leadingMinorSq_conj_adjPlaneRotation_of_le (Γ : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin (d - 1)) (θ : ℝ) {k : ℕ} (hk : k ≤ d) (hkp : k ≤ p.val) :
    leadingMinorSq ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) k hk =
      leadingMinorSq Γ k hk := by
  rw [leadingMinorSq_def, leadingMinorSq_def, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalMinor_def]
  congr 1
  ext i j
  rw [Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.mul_apply]
  have hRcol (u : Fin k) (r : Fin d) :
      adjPlaneRotation p θ r (Fin.castLE hk u) = if r = Fin.castLE hk u then 1 else 0 := by
    rw [adjPlaneRotation_def, planeRotation_apply]
    have h1 : Fin.castLE hk u ≠ ⟨p.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : Fin.castLE hk u ≠ ⟨p.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    simp [h1, h2]
  have hsum1 : (∑ x : Fin d, ((adjPlaneRotation p θ)ᵀ * Γ) (Fin.castLE hk i) x *
      adjPlaneRotation p θ x (Fin.castLE hk j)) =
      ((adjPlaneRotation p θ)ᵀ * Γ) (Fin.castLE hk i) (Fin.castLE hk j) := by
    rw [Finset.sum_eq_single (Fin.castLE hk j)]
    · rw [hRcol j (Fin.castLE hk j)]
      simp
    · intro r _ hr
      rw [hRcol j r]
      simp [hr]
    · simp
  rw [hsum1, Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hk i)]
  · rw [Matrix.transpose_apply, hRcol i (Fin.castLE hk i)]
    simp
  · intro r _ hr
    rw [Matrix.transpose_apply, hRcol i r]
    simp [hr]
  · simp

/-- Leading principal minors of order `k ≥ p + 2` are invariant under conjugation by
`adjPlaneRotation p θ`, because `adjPlaneRotation p θ` restricts to an orthogonal matrix on the
first `k` coordinates. -/
theorem leadingMinorSq_conj_adjPlaneRotation_of_gt (Γ : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin (d - 1)) (θ : ℝ) {k : ℕ} (hk : k ≤ d) (hkp : p.val + 2 ≤ k) :
    leadingMinorSq ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) k hk =
      leadingMinorSq Γ k hk := by
  rw [leadingMinorSq_def, leadingMinorSq_def, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalMinor_def]
  let p' : Fin k := ⟨p.val, by omega⟩
  let q' : Fin k := ⟨p.val + 1, by omega⟩
  have hpq' : p' ≠ q' := Fin.ne_of_val_ne (by dsimp [p', q']; omega)
  let Rk : Matrix (Fin k) (Fin k) ℝ := planeRotation p' q' hpq' θ
  have hRk_det : Rk.det = 1 := planeRotation_det p' q' hpq' θ
  have hsub : (((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ).leadingPrincipalSubmatrix hk) =
      Rkᵀ * Γ.leadingPrincipalSubmatrix hk * Rk := by
    ext i j
    rw [Matrix.leadingPrincipalSubmatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hzero_out (u : Fin k) (r : Fin d) (hr : k ≤ r.val) :
        adjPlaneRotation p θ r (Fin.castLE hk u) = 0 := by
      rw [adjPlaneRotation_def, planeRotation_apply]
      have h1 : r ≠ ⟨p.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h2 : r ≠ ⟨p.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h3 : r ≠ Fin.castLE hk u := Fin.ne_of_val_ne (by dsimp; omega)
      simp [h1, h2, h3]
    have hmatch (u v : Fin k) :
        adjPlaneRotation p θ (Fin.castLE hk u) (Fin.castLE hk v) = Rk u v := by
      dsimp only [Rk]
      rw [adjPlaneRotation_def, planeRotation_apply, planeRotation_apply]
      have heq_p (w : Fin k) : (Fin.castLE hk w = ⟨p.val, by omega⟩) ↔ (w = p') := by
        simp [Fin.ext_iff, p']
      have heq_q (w : Fin k) : (Fin.castLE hk w = ⟨p.val + 1, by omega⟩) ↔ (w = q') := by
        simp [Fin.ext_iff, q']
      have heq_uv : (Fin.castLE hk u = Fin.castLE hk v) ↔ (u = v) := by
        simp [Fin.ext_iff]
      simp [heq_p, heq_q, heq_uv]
    have hsum_col :
        (∑ r : Fin d, ((adjPlaneRotation p θ)ᵀ * Γ) (Fin.castLE hk i) r *
          adjPlaneRotation p θ r (Fin.castLE hk j)) =
        ∑ v : Fin k, ((adjPlaneRotation p θ)ᵀ * Γ) (Fin.castLE hk i) (Fin.castLE hk v) *
          Rk v j := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        change ((adjPlaneRotation p θ)ᵀ * Γ) (Fin.castLE hk i) (Fin.castLE hk v) *
            adjPlaneRotation p θ (Fin.castLE hk v) (Fin.castLE hk j) = _
        rw [hmatch v j]
      · intro r _ hr_not
        have hr_ge : k ≤ r.val := by
          by_contra hlt
          have hlt' : r.val < k := Nat.lt_of_not_le hlt
          exact hr_not (Finset.mem_map.mpr ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hzero_out j r hr_ge, mul_zero]
    rw [hsum_col]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk)))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (adjPlaneRotation p θ)ᵀ (Fin.castLE hk i) (Fin.castLE hk u) *
          Γ (Fin.castLE hk u) (Fin.castLE hk v) =
        Rkᵀ i u * (Γ.leadingPrincipalSubmatrix hk) u v
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hmatch u i,
        Matrix.leadingPrincipalSubmatrix_apply]
    · intro r _ hr_not
      have hr_ge : k ≤ r.val := by
        by_contra hlt
        have hlt' : r.val < k := Nat.lt_of_not_le hlt
        exact hr_not (Finset.mem_map.mpr ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [Matrix.transpose_apply, hzero_out i r hr_ge, zero_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hRk_det]
  ring

/-- Schur-complement formula for the `(p + 1)`-st leading principal minor under conjugation by
`adjPlaneRotation p θ`: there exist `lam₁, lam₂ > 0` and phase `φ : ℝ` depending only on `Γ` and
`p` such that
`s_{p+1}^2(R_p(θ)ᵀ Γ R_p(θ)) = s_p^2(Γ) * (lam₁ cos^2(θ - φ) + lam₂ sin^2(θ - φ))`
and `s_{p+2}^2(Γ) = s_p^2(Γ) * (lam₁ * lam₂)`. -/
theorem exists_quadForm_leadingMinorSq_conj_adjPlaneRotation
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (p : Fin (d - 1)) :
    ∃ (φ lam₁ lam₂ : ℝ), 0 < lam₁ ∧ 0 < lam₂ ∧
      leadingMinorSq Γ (p.val + 2) (by omega) =
        leadingMinorSq Γ p.val (by omega) * (lam₁ * lam₂) ∧
      ∀ θ : ℝ,
        leadingMinorSq ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ)
            (p.val + 1) (by omega) =
          leadingMinorSq Γ p.val (by omega) *
            (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) := by
  have hp2 : p.val + 2 ≤ d := by omega
  have hp1 : p.val + 1 ≤ d := by omega
  have hp0 : p.val ≤ d := by omega
  let M2 : Matrix (Fin (p.val + 2)) (Fin (p.val + 2)) ℝ := Γ.leadingPrincipalSubmatrix hp2
  have hM2_pos : M2.PosDef := hΓ.leadingPrincipalSubmatrix hp2
  let e : Fin p.val ⊕ Fin 2 ≃ Fin (p.val + 2) := finSumFinEquiv
  let MB : Matrix (Fin p.val ⊕ Fin 2) (Fin p.val ⊕ Fin 2) ℝ := M2.submatrix e e
  have hMB_pos : MB.PosDef := hM2_pos.submatrix e.injective
  let A0 : Matrix (Fin p.val) (Fin p.val) ℝ := MB.toBlocks₁₁
  let B0 : Matrix (Fin p.val) (Fin 2) ℝ := MB.toBlocks₁₂
  let C0 : Matrix (Fin 2) (Fin p.val) ℝ := MB.toBlocks₂₁
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := MB.toBlocks₂₂
  have hMB_blocks : MB = Matrix.fromBlocks A0 B0 C0 D0 := (Matrix.fromBlocks_toBlocks MB).symm
  have hA0_eq : A0 = Γ.leadingPrincipalSubmatrix hp0 := by
    ext i j
    change M2 (e (Sum.inl i)) (e (Sum.inl j)) =
      (Γ.leadingPrincipalSubmatrix hp0) i j
    dsimp only [M2]
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
    congr 1
  have hA0_pos : A0.PosDef := hA0_eq ▸ hΓ.leadingPrincipalSubmatrix hp0
  have hA0_det_pos : 0 < A0.det := hA0_pos.det_pos
  let _instDet : Invertible A0.det := invertibleOfNonzero hA0_det_pos.ne'
  let _instA0 : Invertible A0 := Matrix.invertibleOfDetInvertible A0
  have hinv_eq : (⅟A0 : Matrix (Fin p.val) (Fin p.val) ℝ) = A0⁻¹ := Matrix.invOf_eq_nonsing_inv A0
  have hM2_symm : M2ᵀ = M2 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM2_pos.isHermitian.eq
  have hC0_eq : C0 = B0ᵀ := by
    ext i j
    change M2 (e (Sum.inr i)) (e (Sum.inl j)) = M2 (e (Sum.inl j)) (e (Sum.inr i))
    exact (congrFun (congrFun hM2_symm (e (Sum.inr i))) (e (Sum.inl j))).symm
  let S : Matrix (Fin 2) (Fin 2) ℝ := D0 - C0 * A0⁻¹ * B0
  have hS_pos : S.PosDef := by
    let L : Matrix (Fin p.val ⊕ Fin 2) (Fin p.val ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks 1 0 (-C0 * A0⁻¹) 1
    have hA0_symm : A0ᵀ = A0 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA0_pos.isHermitian.eq
    have hA0_inv_symm : (A0⁻¹)ᵀ = A0⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hA0_symm]
    have hA0_mul_inv : A0 * A0⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A0 (isUnit_iff_ne_zero.mpr hA0_det_pos.ne')
    have hinv_mul_A0 : A0⁻¹ * A0 = 1 :=
      Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr hA0_det_pos.ne')
    have hL_det : L.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hL_inj : Function.Injective Lᵀ.mulVec :=
      Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det Lᵀ).mpr
          (by rw [Matrix.det_transpose, hL_det]; exact isUnit_one))
    have hconj_pos : (L * MB * Lᵀ).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hMB_pos.conjTranspose_mul_mul_same (B := Lᵀ) hL_inj
    have hL_tr : Lᵀ = Matrix.fromBlocks 1 (-(A0⁻¹ * B0)) 0 1 := by
      dsimp only [L]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_one,
        Matrix.transpose_zero, hC0_eq]
      congr 1
      rw [Matrix.transpose_mul, hA0_inv_symm, Matrix.transpose_neg, Matrix.transpose_transpose,
        Matrix.mul_neg]
    have hprod : L * MB * Lᵀ = Matrix.fromBlocks A0 0 0 S := by
      rw [hMB_blocks, hL_tr]
      dsimp only [L]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        Matrix.neg_mul, Matrix.mul_neg]
      congr 1
      · rw [← Matrix.mul_assoc, hA0_mul_inv, Matrix.one_mul, neg_add_cancel]
      · rw [Matrix.mul_assoc C0 A0⁻¹ A0, hinv_mul_A0, Matrix.mul_one, neg_add_cancel]
      · dsimp only [S]
        rw [Matrix.mul_assoc C0 A0⁻¹ A0, hinv_mul_A0, Matrix.mul_one, neg_add_cancel,
          Matrix.zero_mul, neg_zero, zero_add]
        abel
    have hsub_S : S = (L * MB * Lᵀ).submatrix Sum.inr Sum.inr := by
      rw [hprod]
      ext i j
      simp
    rw [hsub_S]
    exact hconj_pos.submatrix Sum.inr_injective
  obtain ⟨φ, lam₁, lam₂, hlam₁, hlam₂, hS_diag⟩ := exists_rot2_diag_posDef hS_pos
  refine ⟨φ, lam₁, lam₂, hlam₁, hlam₂, ?_, ?_⟩
  · have hdet_MB : MB.det = M2.det := Matrix.det_reindex_self e.symm M2
    have hschur : MB.det = A0.det * S.det := by
      rw [hMB_blocks, Matrix.det_fromBlocks₁₁, hinv_eq]
    have hS_det : S.det = lam₁ * lam₂ := by
      rw [hS_diag, rot2_diag_det]
    rw [leadingMinorSq_def, leadingMinorSq_def, Matrix.leadingPrincipalMinor_def,
      Matrix.leadingPrincipalMinor_def, ← hA0_eq, ← hdet_MB, hschur, hS_det]
  · intro θ
    let R : Matrix (Fin d) (Fin d) ℝ := adjPlaneRotation p θ
    let M2θ : Matrix (Fin (p.val + 2)) (Fin (p.val + 2)) ℝ :=
      (Rᵀ * Γ * R).leadingPrincipalSubmatrix hp2
    let MBθ : Matrix (Fin p.val ⊕ Fin 2) (Fin p.val ⊕ Fin 2) ℝ := M2θ.submatrix e e
    let U2 : Matrix (Fin p.val ⊕ Fin 2) (Fin p.val ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks 1 0 0 (rot2 θ)
    have hMBθ_eq : MBθ = U2ᵀ * MB * U2 := by
      have hR_out (u : Fin (p.val + 2)) (r : Fin d) (hr : p.val + 2 ≤ r.val) :
          R r (Fin.castLE hp2 u) = 0 := by
        dsimp only [R]
        rw [adjPlaneRotation_def, planeRotation_apply]
        have h1 : r ≠ ⟨p.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : r ≠ ⟨p.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : r ≠ Fin.castLE hp2 u := Fin.ne_of_val_ne (by dsimp; omega)
        simp [h1, h2, h3]
      let R2 : Matrix (Fin (p.val + 2)) (Fin (p.val + 2)) ℝ := R.leadingPrincipalSubmatrix hp2
      have hM2θ_conj : M2θ = R2ᵀ * M2 * R2 := by
        ext i j
        dsimp only [M2θ]
        rw [Matrix.leadingPrincipalSubmatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
        have hcol : (∑ r : Fin d, (Rᵀ * Γ) (Fin.castLE hp2 i) r * R r (Fin.castLE hp2 j)) =
            ∑ v : Fin (p.val + 2), (Rᵀ * Γ) (Fin.castLE hp2 i) (Fin.castLE hp2 v) * R2 v j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hp2)))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun v _ ↦ rfl
          · intro r _ hr_not
            have hr_ge : p.val + 2 ≤ r.val := by
              by_contra hlt
              have hlt' : r.val < p.val + 2 := Nat.lt_of_not_le hlt
              exact hr_not (Finset.mem_map.mpr ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [hR_out j r hr_ge, mul_zero]
        rw [hcol]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hp2)))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun u _ ↦ rfl
        · intro r _ hr_not
          have hr_ge : p.val + 2 ≤ r.val := by
            by_contra hlt
            have hlt' : r.val < p.val + 2 := Nat.lt_of_not_le hlt
            exact hr_not (Finset.mem_map.mpr ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [Matrix.transpose_apply, hR_out i r hr_ge, zero_mul]
      have hR2_sub : R2.submatrix e e = U2 := by
        ext x y
        rcases x with ix | ix <;> rcases y with iy | iy
        · change R (Fin.castLE hp2 (e (Sum.inl ix))) (Fin.castLE hp2 (e (Sum.inl iy))) =
            (1 : Matrix (Fin p.val) (Fin p.val) ℝ) ix iy
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
          dsimp only [R]
          rw [adjPlaneRotation_def, planeRotation_apply, Matrix.one_apply]
          have h1 : Fin.castLE hp2 (Fin.castAdd 2 ix) ≠ ⟨p.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; exact ix.isLt.ne)
          have h2 : Fin.castLE hp2 (Fin.castAdd 2 ix) ≠ ⟨p.val + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; have := ix.isLt; omega)
          have heq : (Fin.castLE hp2 (Fin.castAdd 2 ix) = Fin.castLE hp2 (Fin.castAdd 2 iy)) ↔
              ix = iy := by simp [Fin.ext_iff]
          simp [h1, h2, heq]
        · change R (Fin.castLE hp2 (e (Sum.inl ix))) (Fin.castLE hp2 (e (Sum.inr iy))) = 0
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          dsimp only [R]
          rw [adjPlaneRotation_def, planeRotation_apply]
          have h1 : Fin.castLE hp2 (Fin.castAdd 2 ix) ≠ ⟨p.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; exact ix.isLt.ne)
          have h2 : Fin.castLE hp2 (Fin.castAdd 2 ix) ≠ ⟨p.val + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; have := ix.isLt; omega)
          have h3 : Fin.castLE hp2 (Fin.castAdd 2 ix) ≠ Fin.castLE hp2 (Fin.natAdd p.val iy) :=
            Fin.ne_of_val_ne (by dsimp; have := ix.isLt; omega)
          simp [h1, h2, h3]
        · change R (Fin.castLE hp2 (e (Sum.inr ix))) (Fin.castLE hp2 (e (Sum.inl iy))) = 0
          rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
          dsimp only [R]
          rw [adjPlaneRotation_def, planeRotation_apply]
          have h1 : Fin.castLE hp2 (Fin.castAdd 2 iy) ≠ ⟨p.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; exact iy.isLt.ne)
          have h2 : Fin.castLE hp2 (Fin.castAdd 2 iy) ≠ ⟨p.val + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; have := iy.isLt; omega)
          have h3 : Fin.castLE hp2 (Fin.natAdd p.val ix) ≠ Fin.castLE hp2 (Fin.castAdd 2 iy) :=
            Fin.ne_of_val_ne (by dsimp; have := iy.isLt; omega)
          simp [h1, h2, h3]
        · change R (Fin.castLE hp2 (e (Sum.inr ix))) (Fin.castLE hp2 (e (Sum.inr iy))) =
            rot2 θ ix iy
          rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
          dsimp only [R]
          rw [adjPlaneRotation_def, planeRotation_apply]
          fin_cases ix <;> fin_cases iy <;> simp [rot2, Fin.ext_iff]
      dsimp only [MBθ, MB]
      rw [hM2θ_conj, ← hR2_sub]
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have h1 := Equiv.sum_comp e (fun k ↦ (∑ u, R2 u (e x) * M2 u k) * R2 k (e y))
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact (Equiv.sum_comp e (fun u ↦ R2 u (e x) * M2 u (e k))).symm
    let e1 : Fin p.val ⊕ Fin 1 ≃ Fin (p.val + 1) := finSumFinEquiv
    let ι1 : Fin p.val ⊕ Fin 1 → Fin p.val ⊕ Fin 2 :=
      Sum.map id (fun _ ↦ (0 : Fin 2))
    let M1θ : Matrix (Fin (p.val + 1)) (Fin (p.val + 1)) ℝ :=
      (Rᵀ * Γ * R).leadingPrincipalSubmatrix hp1
    have hM1θ_sub : M1θ.submatrix e1 e1 = MBθ.submatrix ι1 ι1 := by
      ext x y
      have hcast (z : Fin p.val ⊕ Fin 1) :
          Fin.castLE hp1 (e1 z) = Fin.castLE hp2 (e (ι1 z)) := by
        rcases z with iz | iz
        · simp [e1, e, ι1, Fin.ext_iff]
        · fin_cases iz
          simp [e1, e, ι1, Fin.ext_iff]
      change (Rᵀ * Γ * R) (Fin.castLE hp1 (e1 x)) (Fin.castLE hp1 (e1 y)) =
        (Rᵀ * Γ * R) (Fin.castLE hp2 (e (ι1 x))) (Fin.castLE hp2 (e (ι1 y)))
      rw [hcast x, hcast y]
    have hMBθ_blocks : MBθ = Matrix.fromBlocks A0 (B0 * rot2 θ) ((rot2 θ)ᵀ * C0)
        ((rot2 θ)ᵀ * D0 * rot2 θ) := by
      rw [hMBθ_eq, hMB_blocks]
      dsimp only [U2]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    have hMBθ_ι1 : MBθ.submatrix ι1 ι1 =
        Matrix.fromBlocks A0 (B0 * rot2 θ * Eᵀ) (E * (rot2 θ)ᵀ * C0)
          (E * ((rot2 θ)ᵀ * D0 * rot2 θ) * Eᵀ) := by
      rw [hMBθ_blocks]
      ext x y
      rcases x with ix | ix <;> rcases y with iy | iy
      · rfl
      · fin_cases iy
        simp [ι1, E, Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases ix
        simp [ι1, E, Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases ix; fin_cases iy
        simp [ι1, E, Matrix.mul_apply, Fin.sum_univ_two]
    have hdet_M1θ : M1θ.det = (MBθ.submatrix ι1 ι1).det := by
      rw [← hM1θ_sub]
      exact (Matrix.det_reindex_self e1.symm M1θ).symm
    have hschur1 : (MBθ.submatrix ι1 ι1).det =
        A0.det * (E * ((rot2 θ)ᵀ * S * rot2 θ) * Eᵀ).det := by
      rw [hMBθ_ι1, Matrix.det_fromBlocks₁₁, hinv_eq]
      congr 2
      dsimp only [S]
      ext i j
      fin_cases i; fin_cases j
      have hdist : E * ((rot2 θ)ᵀ * D0 * rot2 θ) * Eᵀ -
          (E * (rot2 θ)ᵀ * C0) * A0⁻¹ * (B0 * rot2 θ * Eᵀ) =
          E * ((rot2 θ)ᵀ * (D0 - C0 * A0⁻¹ * B0) * rot2 θ) * Eᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      exact congrFun (congrFun hdist 0) 0
    have h1x1_det : (E * ((rot2 θ)ᵀ * S * rot2 θ) * Eᵀ).det =
        ((rot2 θ)ᵀ * S * rot2 θ) 0 0 := by
      rw [Matrix.det_fin_one]
      simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    rw [leadingMinorSq_def, leadingMinorSq_def, Matrix.leadingPrincipalMinor_def,
      Matrix.leadingPrincipalMinor_def, ← hA0_eq, hdet_M1θ, hschur1, h1x1_det, hS_diag,
      rot2_conj_apply_zero_zero]

end BlockMinors

/-! ### 3. Adjacent-pair correlator symmetry, density bridge, and `S_d` induction -/

section PlanarAndPermSymmetry

variable {d : ℕ}

/-- Fiberwise `SO(2)` identity: for every nonsingular `A : Matrix (Fin d) (Fin d) ℝ` and adjacent
pair `(p, p + 1)`, integrating `jacobiMonomial m (R_p(θ)ᵀ A R_p(θ))` over `θ ∈ (0, 2π]` yields the
same `ℝ≥0∞` value when `m_p` and `m_{p+1}` are exchanged. -/
theorem jacobiMonomial_conj_adjPlaneRotation_lintegral_swap
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) (p : Fin (d - 1)) (m : Fin d → ℝ) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal
        (jacobiMonomial (m ∘ Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩)
          ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ))) =
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal
        (jacobiMonomial m ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ))) := by
  let sw : Equiv.Perm (Fin d) := Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩
  let Γ : Matrix (Fin d) (Fin d) ℝ := gramMatrix A
  have hΓ : Γ.PosDef := gramMatrix_posDef hA
  let ip : Fin d := ⟨p.val, by omega⟩
  let iq : Fin d := ⟨p.val + 1, by omega⟩
  have hipq : ip ≠ iq := Fin.ne_of_val_ne (by dsimp [ip, iq]; omega)
  obtain ⟨φ, lam₁, lam₂, hlam₁, hlam₂, hsp2_eq, hsp1_eq⟩ :=
    exists_quadForm_leadingMinorSq_conj_adjPlaneRotation hΓ p
  have hGram_conj (θ : ℝ) :
      gramMatrix ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ) =
        (adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ := by
    simpa [Γ] using gramMatrix_conj_orthogonal (adjPlaneRotation_mem_orthogonalGroup p θ) A
  have hjac_other (θ : ℝ) (i : Fin d) (hip : i ≠ ip) (hiq : i ≠ iq) :
      jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) i = jacobiCoeff Γ i := by
    rw [jacobiCoeff_def, jacobiCoeff_def, leadingMinorSqrt_def, leadingMinorSqrt_def,
      leadingMinorSqrt_def, leadingMinorSqrt_def,
      ← leadingMinorSq_def, ← leadingMinorSq_def, ← leadingMinorSq_def, ← leadingMinorSq_def]
    have hne1 : i.val ≠ p.val := fun h ↦ hip (Fin.ext h)
    have hne2 : i.val ≠ p.val + 1 := fun h ↦ hiq (Fin.ext h)
    by_cases hlt : i.val < p.val
    · rw [leadingMinorSq_conj_adjPlaneRotation_of_le Γ p θ _ (by omega),
        leadingMinorSq_conj_adjPlaneRotation_of_le Γ p θ _ (by omega)]
    · have hgt : p.val + 2 ≤ i.val := by omega
      rw [leadingMinorSq_conj_adjPlaneRotation_of_gt Γ p θ _ (by omega),
        leadingMinorSq_conj_adjPlaneRotation_of_gt Γ p θ _ hgt]
  let S_rest : Finset (Fin d) := (Finset.univ.erase iq).erase ip
  have hprod_split (μ_exp : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
      (∏ i : Fin d, jacobiCoeff M i ^ (μ_exp i + (i.val + 1 : ℝ))) =
        (∏ i ∈ S_rest, jacobiCoeff M i ^ (μ_exp i + (i.val + 1 : ℝ))) *
          (jacobiCoeff M ip ^ (μ_exp ip + (p.val + 1 : ℝ)) *
            jacobiCoeff M iq ^ (μ_exp iq + (p.val + 2 : ℝ))) := by
    have hip_mem : ip ∈ Finset.univ.erase iq :=
      Finset.mem_erase.mpr ⟨hipq, Finset.mem_univ ip⟩
    have h1 := (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun i ↦ jacobiCoeff M i ^ (μ_exp i + (i.val + 1 : ℝ))) (Finset.mem_univ iq)).symm
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase iq)
      (fun i ↦ jacobiCoeff M i ^ (μ_exp i + (i.val + 1 : ℝ))) hip_mem).symm
    rw [h1, h2]
    dsimp only [S_rest, ip, iq]
    have h2eq : ((p.val + 1 : ℕ) : ℝ) + 1 = (p.val : ℝ) + 2 := by push_cast; ring
    rw [h2eq]
    ring
  let C_rest : ℝ := ∏ i ∈ S_rest, jacobiCoeff Γ i ^ (m i + (i.val + 1 : ℝ))
  have hC_rest_nonneg : 0 ≤ C_rest :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (jacobiCoeff_pos hΓ i).le _
  have hrest_eq (θ : ℝ) (μ_exp : Fin d → ℝ)
      (hμ_rest : ∀ i ∈ S_rest, μ_exp i = m i) :
      (∏ i ∈ S_rest,
        jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) i ^
          (μ_exp i + (i.val + 1 : ℝ))) = C_rest := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hip : i ≠ ip := (Finset.mem_erase.mp hi).1
    have hiq : i ≠ iq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hjac_other θ i hip hiq, hμ_rest i hi]
  let sp0 : ℝ := leadingMinorSq Γ p.val (by omega)
  have hsp0_pos : 0 < sp0 := leadingMinorSq_pos hΓ p.val (by omega)
  have hpair_formula (θ α β : ℝ) :
      jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) ip ^ α *
        jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) iq ^ β =
      (lam₁ * lam₂) ^ (β / 2) *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((α - β) / 2) := by
    let Q : ℝ := lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2
    have hQ_pos : 0 < Q := by
      have hc0 : 0 ≤ lam₁ * Real.cos (θ - φ) ^ 2 := mul_nonneg hlam₁.le (sq_nonneg _)
      have hs0 : 0 ≤ lam₂ * Real.sin (θ - φ) ^ 2 := mul_nonneg hlam₂.le (sq_nonneg _)
      by_cases hc : Real.cos (θ - φ) = 0
      · have hs : Real.sin (θ - φ) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (θ - φ)
          rw [hc] at this; linarith
        dsimp only [Q]; rw [hc, hs]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hlam₁ (sq_pos_of_ne_zero hc)) hs0
    have hDip : jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) ip =
        Real.sqrt Q := by
      rw [jacobiCoeff_def, leadingMinorSqrt_def, leadingMinorSqrt_def,
        ← leadingMinorSq_def, ← leadingMinorSq_def]
      dsimp only [ip]
      rw [hsp1_eq θ, leadingMinorSq_conj_adjPlaneRotation_of_le Γ p θ (by omega) le_rfl,
        Real.sqrt_mul hsp0_pos.le,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hsp0_pos).ne']
    have hDiq : jacobiCoeff ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ) iq =
        Real.sqrt (lam₁ * lam₂) / Real.sqrt Q := by
      rw [jacobiCoeff_def, leadingMinorSqrt_def, leadingMinorSqrt_def,
        ← leadingMinorSq_def, ← leadingMinorSq_def]
      dsimp only [iq]
      have hgt_term :
          leadingMinorSq ((adjPlaneRotation p θ)ᵀ * Γ * adjPlaneRotation p θ)
            (p.val + 1 + 1) (Nat.succ_le_of_lt iq.isLt) =
            leadingMinorSq Γ (p.val + 2) (by omega) := by
        simpa only [Nat.add_assoc] using
          leadingMinorSq_conj_adjPlaneRotation_of_gt Γ p θ (by omega) le_rfl
      rw [hgt_term, hsp2_eq, hsp1_eq θ, Real.sqrt_mul hsp0_pos.le, Real.sqrt_mul hsp0_pos.le,
        mul_div_mul_left _ _ (Real.sqrt_pos.mpr hsp0_pos).ne']
    rw [hDip, hDiq, Real.div_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hQ_pos.le,
      ← Real.rpow_mul (mul_pos hlam₁ hlam₂).le]
    calc
      Q ^ ((1 : ℝ) / 2 * α) * ((lam₁ * lam₂) ^ ((1 : ℝ) / 2 * β) / Q ^ ((1 : ℝ) / 2 * β))
        = (lam₁ * lam₂) ^ (β / 2) * (Q ^ (α / 2) / Q ^ (β / 2)) := by
            have h1 : (1 : ℝ) / 2 * α = α / 2 := by ring
            have h2 : (1 : ℝ) / 2 * β = β / 2 := by ring
            rw [h1, h2]
            ring
      _ = (lam₁ * lam₂) ^ (β / 2) * Q ^ ((α - β) / 2) := by
            rw [← Real.rpow_sub hQ_pos]
            congr 2
            ring
  let α : ℝ := m ip + (p.val + 1 : ℝ)
  let β : ℝ := m iq + (p.val + 2 : ℝ)
  have hswap_ip : (m ∘ sw) ip + (p.val + 1 : ℝ) = β - 1 := by
    change m (Equiv.swap ip iq ip) + (p.val + 1 : ℝ) = m iq + (p.val + 2 : ℝ) - 1
    rw [Equiv.swap_apply_left]
    ring
  have hswap_iq : (m ∘ sw) iq + (p.val + 2 : ℝ) = α + 1 := by
    change m (Equiv.swap ip iq iq) + (p.val + 2 : ℝ) = m ip + (p.val + 1 : ℝ) + 1
    rw [Equiv.swap_apply_right]
    ring
  have hswap_rest : ∀ i ∈ S_rest, (m ∘ sw) i = m i := by
    intro i hi
    have hip : i ≠ ip := (Finset.mem_erase.mp hi).1
    have hiq : i ≠ iq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    change m (Equiv.swap ip iq i) = m i
    rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  have hlhs_fn (θ : ℝ) :
      ENNReal.ofReal
        (jacobiMonomial (m ∘ sw) ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ)) =
      ENNReal.ofReal C_rest *
        ENNReal.ofReal ((lam₁ * lam₂) ^ ((α + 1) / 2) *
          (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((β - α - 2) / 2)) := by
    rw [jacobiMonomial_def, hGram_conj θ, hprod_split (m ∘ sw),
      hrest_eq θ (m ∘ sw) hswap_rest, hswap_ip, hswap_iq,
      hpair_formula θ (β - 1) (α + 1), ENNReal.ofReal_mul hC_rest_nonneg]
    have hexp : ((β - 1) - (α + 1)) / 2 = (β - α - 2) / 2 := by ring
    rw [hexp]
  have hrhs_fn (θ : ℝ) :
      ENNReal.ofReal
        (jacobiMonomial m ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ)) =
      ENNReal.ofReal C_rest *
        ENNReal.ofReal ((lam₁ * lam₂) ^ (β / 2) *
          (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((α - β) / 2)) := by
    rw [jacobiMonomial_def, hGram_conj θ, hprod_split m,
      hrest_eq θ m (fun _ _ ↦ rfl), hpair_formula θ α β, ENNReal.ofReal_mul hC_rest_nonneg]
  change (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal
        (jacobiMonomial (m ∘ sw) ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ))) = _
  simp_rw [hlhs_fn, hrhs_fn]
  have hm1 : Measurable fun θ : ℝ ↦
      ENNReal.ofReal ((lam₁ * lam₂) ^ ((α + 1) / 2) *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((β - α - 2) / 2)) := by
    fun_prop
  have hm2 : Measurable fun θ : ℝ ↦
      ENNReal.ofReal ((lam₁ * lam₂) ^ (β / 2) *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((α - β) / 2)) := by
    fun_prop
  rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
    lintegral_quadForm_rpow_symm hlam₁ hlam₂ φ α β]

/-- **Eq. (5) (`\label{E:correlator}`, `[SIKZ]`, `ℝ≥0∞` version)**: if a sigma-finite measure `μ`
on `Matrix (Fin d) (Fin d) ℝ` is supported on nonsingular matrices and invariant under rotations in
the `(p, p + 1)` plane (`IsPlaneRotationInvariant μ p`), then `jacobiCorrelatorENN μ` is invariant
under swapping `m_p ↔ m_{p+1}`. -/
theorem jacobiCorrelatorENN_swap_adj {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) {p : Fin (d - 1)} (hinv : IsPlaneRotationInvariant μ p)
    (m : Fin d → ℝ) :
    jacobiCorrelatorENN μ (m ∘ Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩) =
      jacobiCorrelatorENN μ m := by
  let sw : Equiv.Perm (Fin d) := Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hν_vol : ν Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [ν, Real.volume_Ioc]
  have hν_ne_zero : ν Set.univ ≠ 0 := by
    rw [hν_vol]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hν_ne_top : ν Set.univ ≠ ⊤ := by
    rw [hν_vol]
    exact ENNReal.ofReal_ne_top
  let act : ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun θ A ↦ (adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ
  have hact_cont : Continuous (Function.uncurry act) := by
    have h1 : Continuous fun x : ℝ × Matrix (Fin d) (Fin d) ℝ ↦ adjPlaneRotation (d := d) p x.1 :=
      (continuous_adjPlaneRotation p).comp continuous_fst
    exact (h1.matrix_transpose.mul continuous_snd).mul h1
  have havg (μ_exp : Fin d → ℝ) :
      ν Set.univ * jacobiCorrelatorENN μ μ_exp =
        ∫⁻ A, (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (jacobiMonomial μ_exp (act θ A))) ∂μ := by
    have hconst : ∀ θ : ℝ,
        (∫⁻ A, ENNReal.ofReal (jacobiMonomial μ_exp (act θ A)) ∂μ) =
          jacobiCorrelatorENN μ μ_exp := by
      intro θ
      have hm_act : Measurable (act θ) := (hact_cont.comp (Continuous.prodMk_right θ)).measurable
      have hm_mon : Measurable fun A ↦ ENNReal.ofReal (jacobiMonomial μ_exp A) :=
        ENNReal.measurable_ofReal.comp (measurable_jacobiMonomial μ_exp)
      have hmap_eq : Measure.map (act θ) μ = μ := (isPlaneRotationInvariant_iff μ p).mp hinv θ
      calc
        (∫⁻ A, ENNReal.ofReal (jacobiMonomial μ_exp (act θ A)) ∂μ)
          = ∫⁻ A, ENNReal.ofReal (jacobiMonomial μ_exp A) ∂(Measure.map (act θ) μ) :=
              (lintegral_map hm_mon hm_act).symm
        _ = jacobiCorrelatorENN μ μ_exp := by
              rw [hmap_eq, jacobiCorrelatorENN_def]
    have hmeas_pair : Measurable fun x : ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        ENNReal.ofReal (jacobiMonomial μ_exp (act x.1 x.2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_jacobiMonomial μ_exp).comp hact_cont.measurable)
    calc
      ν Set.univ * jacobiCorrelatorENN μ μ_exp
        = ∫⁻ θ, jacobiCorrelatorENN μ μ_exp ∂ν := by
            rw [lintegral_const, mul_comm]
      _ = ∫⁻ θ, (∫⁻ A, ENNReal.ofReal (jacobiMonomial μ_exp (act θ A)) ∂μ) ∂ν := by
            simp_rw [hconst]
      _ = ∫⁻ A, (∫⁻ θ, ENNReal.ofReal (jacobiMonomial μ_exp (act θ A)) ∂ν) ∂μ :=
            lintegral_lintegral_swap hmeas_pair.aemeasurable
  have h_ae : ∀ᵐ A ∂μ,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (jacobiMonomial (m ∘ sw) (act θ A))) =
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (jacobiMonomial m (act θ A))) := by
    filter_upwards [hdet] with A hA
    exact jacobiMonomial_conj_adjPlaneRotation_lintegral_swap hA p m
  have hmul_eq :
      ν Set.univ * jacobiCorrelatorENN μ (m ∘ sw) =
        ν Set.univ * jacobiCorrelatorENN μ m := by
    rw [havg (m ∘ sw), havg m]
    exact lintegral_congr_ae h_ae
  exact (ENNReal.mul_right_inj hν_ne_zero hν_ne_top).mp hmul_eq

/-- **Eq. (5) (`\label{E:correlator}`, `[SIKZ]`, real Bochner-integral version)**: under `(p, p+1)`
planar rotation invariance, `jacobiCorrelator μ` is symmetric with respect to `m_p ↔ m_{p+1}`. -/
theorem jacobiCorrelator_swap_adj {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) {p : Fin (d - 1)} (hinv : IsPlaneRotationInvariant μ p)
    (m : Fin d → ℝ) :
    jacobiCorrelator μ (m ∘ Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩) =
      jacobiCorrelator μ m := by
  rw [jacobiCorrelator_def, jacobiCorrelator_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (jacobiMonomial_nonneg _))
      (measurable_jacobiMonomial _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (jacobiMonomial_nonneg _))
      (measurable_jacobiMonomial _).aestronglyMeasurable,
    ← jacobiCorrelatorENN_def, ← jacobiCorrelatorENN_def,
    jacobiCorrelatorENN_swap_adj hdet hinv m]

/-! ### 4. Density-to-measure bridge (Eqs. (4) and (6)) -/

/-- Orthogonal matrix conjugation `A ↦ Oᵀ * A * O` preserves Lebesgue measure `volume` on
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem volume_preserving_conj_orthogonal {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Oᵀ * A * O) volume volume := by
  have hO_mul : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  have hO_tr_mul : Oᵀ * O = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  let eM := TauCeti.matrixVecMeasurableEquiv (m := Fin d) (n := Fin d) (α := ℝ) 2
  have heM_mp : MeasurePreserving eM volume volume :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv
  have heM_apply (M : Matrix (Fin d) (Fin d) ℝ) (j i : Fin d) :
      (eM M).ofLp (j, i) = M i j := by
    simp [eM, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
  have heM_symm_apply (x : EuclideanSpace ℝ (Fin d × Fin d)) (i j : Fin d) :
      eM.symm x i j = x.ofLp (j, i) := by
    simp [eM, TauCeti.matrixVecMeasurableEquiv_symm_apply]
  have heM_symm_add (x y : EuclideanSpace ℝ (Fin d × Fin d)) :
      eM.symm (x + y) = eM.symm x + eM.symm y := by
    ext i j
    simp [heM_symm_apply]
  have heM_symm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d × Fin d)) :
      eM.symm (c • x) = c • eM.symm x := by
    ext i j
    simp [heM_symm_apply]
  let L_lin : EuclideanSpace ℝ (Fin d × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
    { toFun := fun x ↦ eM (Oᵀ * eM.symm x * O)
      map_add' := fun x y ↦ by
        ext ⟨j, i⟩
        rw [PiLp.add_apply]
        change (eM (Oᵀ * eM.symm (x + y) * O)).ofLp (j, i) =
          (eM (Oᵀ * eM.symm x * O)).ofLp (j, i) + (eM (Oᵀ * eM.symm y * O)).ofLp (j, i)
        rw [heM_apply, heM_apply, heM_apply, heM_symm_add]
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        ext ⟨j, i⟩
        rw [RingHom.id_apply, PiLp.smul_apply]
        change (eM (Oᵀ * eM.symm (c • x) * O)).ofLp (j, i) =
          c * (eM (Oᵀ * eM.symm x * O)).ofLp (j, i)
        rw [heM_apply, heM_apply, heM_symm_smul]
        simp }
  let R_lin : EuclideanSpace ℝ (Fin d × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
    { toFun := fun x ↦ eM (O * eM.symm x * Oᵀ)
      map_add' := fun x y ↦ by
        ext ⟨j, i⟩
        rw [PiLp.add_apply]
        change (eM (O * eM.symm (x + y) * Oᵀ)).ofLp (j, i) =
          (eM (O * eM.symm x * Oᵀ)).ofLp (j, i) + (eM (O * eM.symm y * Oᵀ)).ofLp (j, i)
        rw [heM_apply, heM_apply, heM_apply, heM_symm_add]
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        ext ⟨j, i⟩
        rw [RingHom.id_apply, PiLp.smul_apply]
        change (eM (O * eM.symm (c • x) * Oᵀ)).ofLp (j, i) =
          c * (eM (O * eM.symm x * Oᵀ)).ofLp (j, i)
        rw [heM_apply, heM_apply, heM_symm_smul]
        simp }
  have hnorm_sq (M : Matrix (Fin d) (Fin d) ℝ) :
      ‖eM M‖ ^ 2 = (Mᵀ * M).trace := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have h1 : (∑ q : Fin d × Fin d, (eM M q) ^ 2) = ∑ j : Fin d, ∑ i : Fin d, (M i j) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change ((eM M).ofLp (j, i)) ^ 2 = (M i j) ^ 2
      rw [heM_apply]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, sq]
  have hnorm_conj (M : Matrix (Fin d) (Fin d) ℝ) :
      ‖eM (Oᵀ * M * O)‖ = ‖eM M‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
    calc
      ((Oᵀ * M * O)ᵀ * (Oᵀ * M * O)).trace
        = (Oᵀ * Mᵀ * O * (Oᵀ * M * O)).trace := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Oᵀ * Mᵀ * (O * Oᵀ) * M * O).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Oᵀ * (Mᵀ * M * O)).trace := by
            rw [hO_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = ((Mᵀ * M * O) * Oᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Mᵀ * M * (O * Oᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * M).trace := by rw [hO_mul, Matrix.mul_one]
  let iso : EuclideanSpace ℝ (Fin d × Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
    { toLinearEquiv :=
        { toLinearMap := L_lin
          invFun := R_lin
          left_inv := fun x ↦ by
            change eM (O * eM.symm (eM (Oᵀ * eM.symm x * O)) * Oᵀ) = x
            rw [MeasurableEquiv.symm_apply_apply]
            have h : O * (Oᵀ * eM.symm x * O) * Oᵀ = eM.symm x := by
              calc
                O * (Oᵀ * eM.symm x * O) * Oᵀ
                  = (O * Oᵀ) * eM.symm x * (O * Oᵀ) := by simp only [Matrix.mul_assoc]
                _ = eM.symm x := by rw [hO_mul, Matrix.one_mul, Matrix.mul_one]
            rw [h, MeasurableEquiv.apply_symm_apply]
          right_inv := fun x ↦ by
            change eM (Oᵀ * eM.symm (eM (O * eM.symm x * Oᵀ)) * O) = x
            rw [MeasurableEquiv.symm_apply_apply]
            have h : Oᵀ * (O * eM.symm x * Oᵀ) * O = eM.symm x := by
              calc
                Oᵀ * (O * eM.symm x * Oᵀ) * O
                  = (Oᵀ * O) * eM.symm x * (Oᵀ * O) := by simp only [Matrix.mul_assoc]
                _ = eM.symm x := by rw [hO_tr_mul, Matrix.one_mul, Matrix.mul_one]
            rw [h, MeasurableEquiv.apply_symm_apply] }
      norm_map' := fun x ↦ by
        change ‖eM (Oᵀ * eM.symm x * O)‖ = ‖x‖
        rw [hnorm_conj, MeasurableEquiv.apply_symm_apply] }
  have hiso_mp : MeasurePreserving iso volume volume := iso.measurePreserving
  have hcomp : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Oᵀ * A * O) =
      eM.symm ∘ iso ∘ eM := by
    ext A i j
    change (Oᵀ * A * O) i j = (eM.symm (eM (Oᵀ * eM.symm (eM A) * O))) i j
    simp only [MeasurableEquiv.symm_apply_apply]
  rw [hcomp]
  exact heM_mp.symm.comp (hiso_mp.comp heM_mp)

/-- Density-form bridge for Eq. (4): if `ρ : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞`
is measurable and satisfies `ρ(A) = ρ(R_p(θ)ᵀ A R_p(θ))` for all `θ` and `A`, then
`volume.withDensity ρ` satisfies `IsPlaneRotationInvariant · p`. -/
theorem isPlaneRotationInvariant_withDensity_of_conj
    {ρ : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞} (hρ : Measurable ρ) (p : Fin (d - 1))
    (hconj : ∀ (θ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
      ρ ((adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ) = ρ A) :
    IsPlaneRotationInvariant (volume.withDensity ρ) p := by
  rw [isPlaneRotationInvariant_iff]
  intro θ
  let T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun A ↦ (adjPlaneRotation p θ)ᵀ * A * adjPlaneRotation p θ
  have hT_meas : Measurable T :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hT_mp : MeasurePreserving T volume volume :=
    volume_preserving_conj_orthogonal (adjPlaneRotation_mem_orthogonalGroup p θ)
  have hρ_comp : ρ = ρ ∘ T := by
    funext A
    exact (hconj θ A).symm
  calc
    Measure.map T (volume.withDensity ρ)
      = Measure.map T (volume.withDensity (ρ ∘ T)) := by rw [← hρ_comp]
    _ = (Measure.map T volume).withDensity ρ :=
          Measure.map_withDensity_comp hT_meas hρ
    _ = volume.withDensity ρ := by rw [hT_mp.map_eq]

/-- Density-form bridge for Eq. (6): if `ρ : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞` is measurable and
satisfies `ρ(A) = ρ(Oᵀ A O)` for every `O ∈ O(d)` and `A`, then `volume.withDensity ρ` is an
isotropic tensor law (`IsIsotropicMatrixLaw`). -/
theorem isIsotropicMatrixLaw_withDensity_of_conj
    {ρ : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (hconj : ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ A : Matrix (Fin d) (Fin d) ℝ,
      ρ (Oᵀ * A * O) = ρ A) :
    IsIsotropicMatrixLaw (volume.withDensity ρ) := by
  rw [isIsotropicMatrixLaw_iff]
  intro O hO
  let T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Oᵀ * A * O
  have hT_meas : Measurable T :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hT_mp : MeasurePreserving T volume volume := volume_preserving_conj_orthogonal hO
  have hρ_comp : ρ = ρ ∘ T := by
    funext A
    exact (hconj O hO A).symm
  calc
    Measure.map T (volume.withDensity ρ)
      = Measure.map T (volume.withDensity (ρ ∘ T)) := by rw [← hρ_comp]
    _ = (Measure.map T volume).withDensity ρ :=
          Measure.map_withDensity_comp hT_meas hρ
    _ = volume.withDensity ρ := by rw [hT_mp.map_eq]

/-! ### 5. Full symmetric-group invariance under `SO(d)` / `O(d)` isotropy -/

/-- Under `SO(d)` invariance, `jacobiCorrelatorENN μ (m ∘ σ) = jacobiCorrelatorENN μ m` for every
permutation `σ ∈ S_d` (induction on adjacent swaps via `Equiv.Perm.mclosure_swap_castSucc_succ`). -/
theorem jacobiCorrelatorENN_perm_of_isSOInvariant
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ)
    (m : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    jacobiCorrelatorENN μ (m ∘ σ) = jacobiCorrelatorENN μ m := by
  cases d with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    rw [hσ]
    rfl
  | succ n =>
    let S_sub : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {τ | ∀ m' : Fin (n + 1) → ℝ,
          jacobiCorrelatorENN μ (m' ∘ τ) = jacobiCorrelatorENN μ m'}
        one_mem' := fun m' ↦ rfl
        mul_mem' := by
          intro τ₁ τ₂ h₁ h₂ m'
          have hcomp : m' ∘ ⇑(τ₁ * τ₂) = (m' ∘ ⇑τ₁) ∘ ⇑τ₂ := rfl
          rw [hcomp, h₂ (m' ∘ ⇑τ₁), h₁ m'] }
    have hgen : Set.range (fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) ≤ S_sub := by
      rintro _ ⟨i, rfl⟩ m'
      dsimp only
      let p : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
      have hswap_eq : Equiv.swap i.castSucc i.succ =
          Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ := rfl
      rw [hswap_eq]
      exact jacobiCorrelatorENN_swap_adj hdet (hSO.isPlaneRotationInvariant p) m'
    have htop : S_sub = ⊤ :=
      top_unique (Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.closure_le.mpr hgen)
    have hmem : σ ∈ S_sub := htop.symm ▸ Submonoid.mem_top σ
    exact hmem m

/-- Real Bochner-integral version of `jacobiCorrelatorENN_perm_of_isSOInvariant`. -/
theorem jacobiCorrelator_perm_of_isSOInvariant
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ)
    (m : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    jacobiCorrelator μ (m ∘ σ) = jacobiCorrelator μ m := by
  rw [jacobiCorrelator_def, jacobiCorrelator_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (jacobiMonomial_nonneg _))
      (measurable_jacobiMonomial _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (jacobiMonomial_nonneg _))
      (measurable_jacobiMonomial _).aestronglyMeasurable,
    ← jacobiCorrelatorENN_def, ← jacobiCorrelatorENN_def,
    jacobiCorrelatorENN_perm_of_isSOInvariant hdet hSO m σ]

/-- **Section 3 main theorem (`ℝ≥0∞` version, L181–L189)**: for any `O(d)`-isotropic random tensor
law `μ` with `det A ≠ 0` `μ`-a.e., the correlator `C(m_1, ..., m_d)` is symmetric under every
permutation `σ ∈ S_d`. -/
theorem jacobiCorrelatorENN_perm
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ)
    (m : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    jacobiCorrelatorENN μ (m ∘ σ) = jacobiCorrelatorENN μ m :=
  jacobiCorrelatorENN_perm_of_isSOInvariant hdet hiso.isSOInvariant m σ

/-- **Section 3 main theorem (real version, L181–L189)**: for any `O(d)`-isotropic random tensor
law `μ` with `det A ≠ 0` `μ`-a.e., `C(m_{σ(1)}, ..., m_{σ(d)}) = C(m_1, ..., m_d)` for all
`σ ∈ S_d`. -/
theorem jacobiCorrelator_perm
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [SFinite μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ)
    (m : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    jacobiCorrelator μ (m ∘ σ) = jacobiCorrelator μ m :=
  jacobiCorrelator_perm_of_isSOInvariant hdet hiso.isSOInvariant m σ

end PlanarAndPermSymmetry

end Papers.arxiv_2409_04131
