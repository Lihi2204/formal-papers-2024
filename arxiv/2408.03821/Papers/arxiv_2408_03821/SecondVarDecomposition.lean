module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2408_03821.SectionThree

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Orthogonal Second-Variation Decomposition for $SO(3) \times SO(3)$-Invariant Energies

Formalization of Chen's (1987) nine-dimensional orthogonal decomposition of the second directional
variation `secondVar W (diagonal v) H` for any $C^2$, `SO(3) × SO(3)`-invariant hyperelastic
stored energy `W : Matrix (Fin 3) (Fin 3) ℝ → ℝ` with principal-stretch representation
`g(v) = W(diagonal v)` on `PosOrthant 3` (Section 3.3 of `arXiv:2408.03821v1`).

## Main declarations

- `Papers.«arxiv-2408.03821».secondVar_conj_SO3`: `SO(3) × SO(3)` invariance of the second
  variation.
- `Papers.«arxiv-2408.03821».chenShearQuotient`,
  `Papers.«arxiv-2408.03821».chenShearQuotient_def`,
  `Papers.«arxiv-2408.03821».chenShearQuotient_symm`,
  `Papers.«arxiv-2408.03821».chen_hessian_isHermitian`,
  `Papers.«arxiv-2408.03821».chen_two_equal_symm`: principal-stretch shear quotient and
  stabilizer symmetry identities.
- `Papers.«arxiv-2408.03821».chen_secondVar_eq`: Chen's (1987) orthogonal block decomposition of
  `secondVar W (Matrix.diagonal v) H`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 3.3
  (`\label{ips3}`, `\eqref{ssc1}`, `\eqref{staine1}`, `\eqref{snr}`).

## Formalization notes

None in the decomposition itself (see `ChenStability` for the literal `\epsilon_{ij}` formula in
`\eqref{staine1}` and Table 1).
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Finset Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Flat Coordinate Transport and Planar `SO(3)` Symmetries -/

section PlanarSymmetries

private noncomputable def matToFlat :
    Matrix (Fin 3) (Fin 3) ℝ ≃L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun F p ↦ F p.1 p.2
      invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma contDiffAt_flat {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hW : ContDiffAt ℝ 2 W F) :
    ContDiffAt ℝ 2 (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)) (matToFlat F) :=
  hW.comp (matToFlat F)
    (matToFlat.symm : (Fin 3 × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ).contDiff.contDiffAt

private lemma secondVar_eq_sndFDeriv {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hW : ContDiffAt ℝ 2 W F)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    secondVar W F H =
      fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
        (matToFlat F) (matToFlat H) (matToFlat H) := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  let x₀ := matToFlat F
  let h₀ := matToFlat H
  have hW₀ : ContDiffAt ℝ 2 W₀ x₀ := contDiffAt_flat hW
  have hW₀_nhds : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ W₀ x := by
    have hcd1 : ContDiffAt ℝ 1 W₀ x₀ := hW₀.of_le (by norm_num)
    exact (hcd1.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
  have hline_tend : Tendsto (fun t : ℝ ↦ x₀ + t • h₀) (𝓝 0) (𝓝 x₀) := by
    have hc : Continuous (fun t : ℝ ↦ x₀ + t • h₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hrew : ∀ t : ℝ, W (F + t • H) = W₀ (x₀ + t • h₀) := fun t ↦ by
    simp only [W₀, x₀, h₀, ← map_smul, ← map_add, matToFlat.symm_apply_apply]
  have hev_deriv : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ W (F + t • H)) s) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ W₀ (x₀ + s • h₀) h₀ := by
    filter_upwards [hline_tend hW₀_nhds] with s hs
    have hd : HasDerivAt (fun t : ℝ ↦ x₀ + t • h₀) h₀ s :=
      (((hasDerivAt_id s).smul_const h₀).const_add x₀).congr_deriv (by simp)
    have hcd := (hs.hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ hrew t)
    exact hcd.deriv
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ W₀) x₀ := hW₀.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ W₀) (x₀ + (0 : ℝ) • h₀) := by
    simpa only [zero_smul, add_zero] using hfd_cd.differentiableAt one_ne_zero
  have hd0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • h₀) h₀ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const h₀).const_add x₀).congr_deriv (by simp)
  have heval := (((ContinuousLinearMap.apply ℝ ℝ h₀).hasFDerivAt.comp (x₀ + (0 : ℝ) • h₀)
    hfd_diff.hasFDerivAt).comp_hasDerivAt 0 hd0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [secondVar_def, hev_deriv.deriv_eq]
  have hev := heval.deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, zero_smul,
    add_zero] at hev
  exact hev

/-- `SO(3) × SO(3)` invariance of the second directional variation on `GL⁺(3)`. -/
theorem secondVar_conj_SO3 {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : 0 < D.det)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    secondVar W (Q₁ * D * Q₂) H = secondVar W D (Q₁ᵀ * H * Q₂ᵀ) := by
  have hQ₁_R : Q₁ * Q₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₁.1
  have hQ₂_L : Q₂ᵀ * Q₂ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₂.1
  let H' := Q₁ᵀ * H * Q₂ᵀ
  have hcont_line : Continuous (fun t : ℝ ↦ D + t • H') :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (D + t • H').det :=
    (hcont_line.continuousAt (x := 0)).tendsto (isOpen_det_pos_fin3.mem_nhds (by simpa using hD))
  have hev_eq : (fun t : ℝ ↦ W (Q₁ * D * Q₂ + t • H)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ W (D + t • H') := by
    filter_upwards [hev_pos] with t ht
    have hmat : Q₁ * D * Q₂ + t • H = Q₁ * (D + t • H') * Q₂ := by
      calc Q₁ * D * Q₂ + t • H
          = Q₁ * D * Q₂ + t • ((Q₁ * Q₁ᵀ) * H * (Q₂ᵀ * Q₂)) := by
              rw [hQ₁_R, hQ₂_L, Matrix.one_mul, Matrix.mul_one]
        _ = Q₁ * (D + t • H') * Q₂ := by
              simp only [H', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
    rw [hmat]
    exact hW_iso Q₁ hQ₁ Q₂ hQ₂ (D + t • H') ht
  have hderiv_ev : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ W (Q₁ * D * Q₂ + t • H)) s) =ᶠ[𝓝 0]
      fun s : ℝ ↦ deriv (fun t : ℝ ↦ W (D + t • H')) s :=
    hev_eq.deriv
  rw [secondVar_def, secondVar_def, hderiv_ev.deriv_eq]

private lemma sndFDeriv_add_fderiv_eq_zero_of_const_along_curve
    {W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ} {x₀ : Fin 3 × Fin 3 → ℝ} (hW₀ : ContDiffAt ℝ 2 W₀ x₀)
    {γ γ₁ : ℝ → Fin 3 × Fin 3 → ℝ} {K₁ K₂ : Fin 3 × Fin 3 → ℝ}
    (hγ0 : γ 0 = x₀) (hγ10 : γ₁ 0 = K₁)
    (hconst : (fun t : ℝ ↦ W₀ (γ t)) =ᶠ[𝓝 0] fun _ ↦ W₀ x₀)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ₁ t) t)
    (hd2 : HasDerivAt γ₁ K₂ 0) :
    fderiv ℝ (fderiv ℝ W₀) x₀ K₁ K₁ + fderiv ℝ W₀ x₀ K₂ = 0 := by
  have hW_diff_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ W₀ (γ t) := by
    have hcd1 : ContDiffAt ℝ 1 W₀ x₀ := hW₀.of_le (by norm_num)
    have hev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ W₀ x :=
      (hcd1.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
    have hcont : ContinuousAt γ 0 := (hd1.self_of_nhds).continuousAt
    rw [← hγ0] at hev
    exact hcont.tendsto hev
  have hzero_near : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ W₀ (γ t) (γ₁ t) = 0 := by
    filter_upwards [hd1, hW_diff_near, hconst.deriv] with t hdt hWt hct
    have hcomp := hWt.hasFDerivAt.comp_hasDerivAt t hdt
    rw [← hcomp.deriv]
    change deriv (fun s ↦ W₀ (γ s)) t = 0
    rw [hct, deriv_const']
  have hcomp_fd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ W₀ (γ t))
      (fderiv ℝ (fderiv ℝ W₀) x₀ K₁) 0 := by
    have hdγ0 : HasDerivAt γ K₁ 0 := hγ10 ▸ hd1.self_of_nhds
    have hfd_at : HasFDerivAt (fderiv ℝ W₀) (fderiv ℝ (fderiv ℝ W₀) x₀) (γ 0) := by
      rw [hγ0]
      exact ((hW₀.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact hfd_at.comp_hasDerivAt 0 hdγ0
  have happ := hcomp_fd.clm_apply hd2
  have hzero_deriv : HasDerivAt (fun t : ℝ ↦ fderiv ℝ W₀ (γ t) (γ₁ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_near
  have heq := happ.unique hzero_deriv
  rw [hγ0, hγ10] at heq
  exact heq

private def signDiag3 (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun k ↦ if k = m then 1 else -1)

private lemma signDiag3_mem_SO3 (m : Fin 3) :
    signDiag3 m ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [signDiag3, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases m <;> simp [signDiag3, det_diagonal, Fin.prod_univ_three]

private lemma signDiag3_transpose (m : Fin 3) : (signDiag3 m)ᵀ = signDiag3 m :=
  Matrix.diagonal_transpose _

private lemma signDiag3_conj_diagonal (m : Fin 3) (v : Fin 3 → ℝ) :
    signDiag3 m * Matrix.diagonal v * signDiag3 m = Matrix.diagonal v := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [signDiag3, Matrix.mul_apply, Fin.sum_univ_three]

private lemma signDiag3_conj_single (m i j : Fin 3) :
    signDiag3 m * Matrix.single i j (1 : ℝ) * signDiag3 m =
      ((if i = m then (1 : ℝ) else -1) * (if j = m then 1 else -1)) •
        Matrix.single i j (1 : ℝ) := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [signDiag3, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]

private lemma diagonal_single_one (k : Fin 3) :
    Matrix.diagonal (Pi.single k (1 : ℝ)) = Matrix.single k k 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private lemma givensMatrix_eq_one_add {i j : Fin 3} (hij : i ≠ j) (c s : ℝ) :
    Matrix.givensMatrix i j c s =
      1 + (c - 1) • (Matrix.single i i 1 + Matrix.single j j 1) +
        s • (Matrix.single i j 1 - Matrix.single j i 1) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext r s'; fin_cases r <;> fin_cases s' <;> simp

private lemma givensMatrix_zero {i j : Fin 3} (hij : i ≠ j) :
    Matrix.givensMatrix i j (1 : ℝ) (0 : ℝ) = 1 := by
  rw [givensMatrix_eq_one_add hij]
  simp

private lemma givensMatrix_mem_SO3 {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨Elasticity.givensMatrix_mem_orthogonal hij θ, Matrix.det_givensMatrix hij ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Real.cos_sq_add_sin_sq θ

private lemma givensMatrix_transpose_mem_SO3 {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    (Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := givensMatrix_mem_SO3 hij θ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp h.1
  · rw [det_transpose]; exact h.2

private def signedSwap3 (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s ↦
    if s = Equiv.swap i j r then (if r ≠ i ∧ r ≠ j then (-1 : ℝ) else 1) else 0

private lemma signedSwap3_mem_SO3 {i j : Fin 3} (hij : i ≠ j) :
    signedSwap3 i j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [signedSwap3, Matrix.mul_apply, Equiv.swap_apply_def, Function.swap]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [signedSwap3, det_fin_three, Equiv.swap_apply_def]

private lemma signedSwap3_transpose_mem_SO3 {i j : Fin 3} (hij : i ≠ j) :
    (signedSwap3 i j)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := signedSwap3_mem_SO3 hij
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp h.1
  · rw [det_transpose]; exact h.2

private lemma signedSwap3_conj_diagonal {i j : Fin 3} (hij : i ≠ j) {v : Fin 3 → ℝ}
    (hv : v i = v j) :
    (signedSwap3 i j)ᵀ * Matrix.diagonal v * signedSwap3 i j = Matrix.diagonal v := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    dsimp at hv
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [signedSwap3, Matrix.mul_apply, Fin.sum_univ_three, Equiv.swap_apply_def,
        Function.swap, hv]

private lemma signedSwap3_conj_single {i j : Fin 3} (hij : i ≠ j) :
    (signedSwap3 i j)ᵀ * Matrix.single i j (1 : ℝ) * signedSwap3 i j =
      Matrix.single j i (1 : ℝ) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [signedSwap3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Equiv.swap_apply_def, Function.swap]

private lemma signedSwap3_conj_single_diag {i j : Fin 3} (hij : i ≠ j) :
    (signedSwap3 i j)ᵀ * Matrix.single i i (1 : ℝ) * signedSwap3 i j =
      Matrix.single j j (1 : ℝ) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [signedSwap3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Equiv.swap_apply_def, Function.swap]

private lemma diagonal_sub_single_fin3 (i j : Fin 3) :
    Matrix.diagonal ((Pi.single i 1 - Pi.single j 1 : Fin 3 → ℝ)) =
      Matrix.single i i (1 : ℝ) - Matrix.single j j (1 : ℝ) := by
  rw [← diagonal_single_one i, ← diagonal_single_one j]
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma givensMatrix_conj_diagonal_fin3 {i j : Fin 3} (hij : i ≠ j)
    (v : Fin 3 → ℝ) (θ : ℝ) :
    (Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ * Matrix.diagonal v *
        Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) =
      Matrix.diagonal v +
        ((v j - v i) * Real.sin θ ^ 2) • (Matrix.single i i 1 - Matrix.single j j 1) +
        ((v i - v j) * Real.cos θ * Real.sin θ) •
          (Matrix.single i j 1 + Matrix.single j i 1) := by
  rw [Elasticity.givensMatrix_conj_diagonal_eq hij v θ, diagonal_sub_single_fin3 i j]

private lemma givensMatrix_pi_div_four_conj_single_diff {i j : Fin 3} (hij : i ≠ j) :
    (Matrix.givensMatrix i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)))ᵀ *
        (Matrix.single i i (1 : ℝ) - Matrix.single j j (1 : ℝ)) *
        Matrix.givensMatrix i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) =
      Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ) := by
  let δ : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
  have hdiag : Matrix.diagonal δ = Matrix.single i i (1 : ℝ) - Matrix.single j j 1 :=
    diagonal_sub_single_fin3 i j
  have hδi : δ i = 1 := by simp [δ, hij.symm]
  have hδj : δ j = -1 := by simp [δ, hij]
  have hsin : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [← hdiag, givensMatrix_conj_diagonal_fin3 hij δ (Real.pi / 4), hdiag, hδi, hδj, hsin,
    show ((-1 : ℝ) - 1) * (1 / 2 : ℝ) = -1 by ring,
    show (1 - (-1 : ℝ)) * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 by
      rw [mul_assoc, hcs]; ring,
    neg_one_smul, add_neg_cancel, zero_add, one_smul]

private lemma givensMatrix_pi_div_four_conj_diagonal {i j : Fin 3} (hij : i ≠ j) {v : Fin 3 → ℝ}
    (hv : v i = v j) :
    (Matrix.givensMatrix i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)))ᵀ *
        Matrix.diagonal v *
        Matrix.givensMatrix i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) =
      Matrix.diagonal v := by
  simp only [givensMatrix_conj_diagonal_fin3 hij v (Real.pi / 4), hv, sub_self, zero_mul,
    zero_smul, add_zero]

private lemma givensMatrix_mul_diagonal_mul_self_eq {i j : Fin 3} (hij : i ≠ j)
    (v : Fin 3 → ℝ) (θ : ℝ) :
    Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) * Matrix.diagonal v *
        Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) =
      Matrix.diagonal v -
        ((v i + v j) * Real.sin θ ^ 2) • (Matrix.single i i 1 + Matrix.single j j 1) +
        ((v i + v j) * Real.cos θ * Real.sin θ) • (Matrix.single i j 1 - Matrix.single j i 1) := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [givensMatrix_eq_one_add hij]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext r s; fin_cases r <;> fin_cases s <;>
      (dsimp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply];
        simp_rw [Fin.sum_univ_three, ite_and]; dsimp;
        first | (ring; done) | linear_combination v 0 * htrig |
          linear_combination v 1 * htrig | linear_combination v 2 * htrig)

private lemma single_diag_mul_diagonal_fin3 (i : Fin 3) (v : Fin 3 → ℝ) :
    Matrix.single i i (1 : ℝ) * Matrix.diagonal v = v i • Matrix.single i i 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

private lemma single_mul_diagonal_fin3 {i j : Fin 3} (hij : i ≠ j) (v : Fin 3 → ℝ) :
    (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) * Matrix.diagonal v =
      v j • Matrix.single i j 1 - v i • Matrix.single j i 1 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.single_apply]

private lemma diagonal_mul_single_fin3 {i j : Fin 3} (hij : i ≠ j) (v : Fin 3 → ℝ) :
    Matrix.diagonal v * (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) =
      v i • Matrix.single i j 1 - v j • Matrix.single j i 1 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.single_apply]

end PlanarSymmetries

/-! ### Section 2: Chen (1987) Second-Variation Orthogonal Decomposition -/

section SecondVarBlockDecomposition

/-- Chen (1987) off-diagonal shear quotient at singular values `v : Fin 3 → ℝ` for `i ≠ j`:
`(T_i - T_j) / (v_i - v_j)` when `v_i ≠ v_j`, and the limit `∂_{ii} g(v) - ∂_{ij} g(v)` when
`v_i = v_j`, where `T = D g(v)`. -/
noncomputable def chenShearQuotient (g : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if v i = v j then
    Elasticity.fderivMatrix (fun w k ↦ fderiv ℝ g w (Pi.single k 1)) v i i -
      Elasticity.fderivMatrix (fun w k ↦ fderiv ℝ g w (Pi.single k 1)) v i j
  else
    (fderiv ℝ g v (Pi.single i 1) - fderiv ℝ g v (Pi.single j 1)) / (v i - v j)

theorem chenShearQuotient_def (g : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) :
    chenShearQuotient g v i j =
      if v i = v j then
        Elasticity.fderivMatrix (fun w k ↦ fderiv ℝ g w (Pi.single k 1)) v i i -
          Elasticity.fderivMatrix (fun w k ↦ fderiv ℝ g w (Pi.single k 1)) v i j
      else
        (fderiv ℝ g v (Pi.single i 1) - fderiv ℝ g v (Pi.single j 1)) / (v i - v j) := rfl

private lemma stabilizer_fderiv_eq {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    {D P : Matrix (Fin 3) (Fin 3) ℝ} (hD : 0 < D.det)
    (hW_cd : ContDiffAt ℝ 2 W D)
    (hP1 : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hP2 : Pᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hstab : Pᵀ * D * P = D) :
    (∀ A, fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x))
        (matToFlat D) (matToFlat (Pᵀ * A * P)) =
      fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x))
        (matToFlat D) (matToFlat A)) ∧
    (∀ H₁ H₂, fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
        (matToFlat D) (matToFlat (Pᵀ * H₁ * P)) (matToFlat (Pᵀ * H₂ * P)) =
      fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
        (matToFlat D) (matToFlat H₁) (matToFlat H₂)) := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  have hW₀ : ContDiffAt ℝ 2 W₀ (matToFlat D) := contDiffAt_flat hW_cd
  let conjFlatL : (Fin 3 × Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ matToFlat (Pᵀ * matToFlat.symm x * P)
        map_add' := fun x y ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hconj_D : conjFlatL (matToFlat D) = matToFlat D := by
    change matToFlat (Pᵀ * D * P) = matToFlat D
    rw [hstab]
  have hopen : IsOpen {x : Fin 3 × Fin 3 → ℝ | 0 < (matToFlat.symm x).det} :=
    isOpen_det_pos_fin3.preimage matToFlat.symm.continuous
  have hev_W : W₀ ∘ conjFlatL =ᶠ[𝓝 (matToFlat D)] W₀ := by
    filter_upwards [hopen.mem_nhds (by simpa using hD)] with x hx
    exact hW_iso Pᵀ hP2 P hP1 (matToFlat.symm x) hx
  have hW_nhds : ∀ᶠ x in 𝓝 (matToFlat D), DifferentiableAt ℝ W₀ x :=
    ((hW₀.of_le (by norm_num)).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt one_ne_zero
  have hev_fd : (fun x ↦ (fderiv ℝ W₀ (conjFlatL x)).comp conjFlatL) =ᶠ[𝓝 (matToFlat D)]
      fderiv ℝ W₀ := by
    have hconj_nhds : ∀ᶠ x in 𝓝 (matToFlat D), DifferentiableAt ℝ W₀ (conjFlatL x) := by
      have hcont : Tendsto conjFlatL (𝓝 (matToFlat D)) (𝓝 (matToFlat D)) := by
        simpa only [hconj_D] using (conjFlatL.continuous.continuousAt (x := matToFlat D)).tendsto
      exact hcont hW_nhds
    have hev_W_fd : fderiv ℝ (W₀ ∘ conjFlatL) =ᶠ[𝓝 (matToFlat D)] fderiv ℝ W₀ := hev_W.fderiv
    filter_upwards [hev_W_fd, hconj_nhds] with x hfd_eq hWA
    have hchain := (hWA.hasFDerivAt.comp x conjFlatL.hasFDerivAt).fderiv
    exact hchain.symm.trans hfd_eq
  have h1 : fderiv ℝ W₀ (matToFlat D) = (fderiv ℝ W₀ (matToFlat D)).comp conjFlatL := by
    have hD_eq := hev_fd.self_of_nhds
    change (fderiv ℝ W₀ (conjFlatL (matToFlat D))).comp conjFlatL =
      fderiv ℝ W₀ (matToFlat D) at hD_eq
    rw [hconj_D] at hD_eq
    exact hD_eq.symm
  refine ⟨fun A ↦ (DFunLike.congr_fun h1 (matToFlat A)).symm, fun H₁ H₂ ↦ ?_⟩
  let precompL : ((Fin 3 × Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin 3 × Fin 3 → ℝ) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ L.comp conjFlatL
        map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.add_comp L₁ L₂ conjFlatL
        map_smul' := fun r L ↦ ContinuousLinearMap.smul_comp r L conjFlatL }
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ W₀) (matToFlat D) :=
    (hW₀.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp_deriv : HasFDerivAt (fun x ↦ precompL (fderiv ℝ W₀ (conjFlatL x)))
      (precompL.comp ((fderiv ℝ (fderiv ℝ W₀) (matToFlat D)).comp conjFlatL)) (matToFlat D) := by
    have hfd_at : HasFDerivAt (fderiv ℝ W₀) (fderiv ℝ (fderiv ℝ W₀) (matToFlat D))
        (conjFlatL (matToFlat D)) := by
      rw [hconj_D]; exact hfd_diff.hasFDerivAt
    exact precompL.hasFDerivAt.comp (matToFlat D) (hfd_at.comp (matToFlat D) conjFlatL.hasFDerivAt)
  have hev_fd' : (fun x ↦ precompL (fderiv ℝ W₀ (conjFlatL x))) =ᶠ[𝓝 (matToFlat D)]
      fderiv ℝ W₀ := hev_fd
  have hfd_eq2 : precompL.comp ((fderiv ℝ (fderiv ℝ W₀) (matToFlat D)).comp conjFlatL) =
      fderiv ℝ (fderiv ℝ W₀) (matToFlat D) :=
    (hcomp_deriv.congr_of_eventuallyEq hev_fd'.symm).unique hfd_diff.hasFDerivAt
  have happ := DFunLike.congr_fun (DFunLike.congr_fun hfd_eq2 (matToFlat H₁)) (matToFlat H₂)
  simpa only [ContinuousLinearMap.comp_apply, precompL, conjFlatL,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    matToFlat.symm_apply_apply] using happ

private lemma hasDerivAt_flat_givensMatrix {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    HasDerivAt (fun t ↦ matToFlat (Matrix.givensMatrix i j (Real.cos t) (Real.sin t)))
      ((-Real.sin θ) • (matToFlat (Matrix.single i i 1) + matToFlat (Matrix.single j j 1)) +
        Real.cos θ • (matToFlat (Matrix.single i j 1) - matToFlat (Matrix.single j i 1))) θ := by
  have hrew : ∀ t : ℝ, matToFlat (Matrix.givensMatrix i j (Real.cos t) (Real.sin t)) =
      matToFlat 1 + (Real.cos t - 1) • (matToFlat (Matrix.single i i 1) +
        matToFlat (Matrix.single j j 1)) +
        Real.sin t • (matToFlat (Matrix.single i j 1) - matToFlat (Matrix.single j i 1)) := by
    intro t; simp only [givensMatrix_eq_one_add hij, map_add, map_sub, map_smul]
  have h1 := ((Real.hasDerivAt_cos θ).sub_const 1).smul_const
    (matToFlat (Matrix.single i i (1 : ℝ)) + matToFlat (Matrix.single j j 1))
  have h2 := (Real.hasDerivAt_sin θ).smul_const
    (matToFlat (Matrix.single i j (1 : ℝ)) - matToFlat (Matrix.single j i 1))
  exact (((hasDerivAt_const θ (matToFlat (1 : Matrix (Fin 3) (Fin 3) ℝ))).add h1).add
    h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hrew) |>.congr_deriv (by simp)

private lemma hasDerivAt_flat_givensMatrix_deriv {i j : Fin 3} (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (-Real.sin t) • (matToFlat (Matrix.single i i (1 : ℝ)) +
          matToFlat (Matrix.single j j 1)) +
        Real.cos t • (matToFlat (Matrix.single i j (1 : ℝ)) - matToFlat (Matrix.single j i 1)))
      ((-Real.cos θ) • (matToFlat (Matrix.single i i (1 : ℝ)) + matToFlat (Matrix.single j j 1)) +
        (-Real.sin θ) • (matToFlat (Matrix.single i j (1 : ℝ)) - matToFlat (Matrix.single j i 1)))
      θ :=
  ((Real.hasDerivAt_sin θ).neg.smul_const _).add ((Real.hasDerivAt_cos θ).smul_const _)

private lemma fderiv_diagonal_of_iso {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (h : Fin 3 → ℝ) :
    fderiv ℝ g v h =
      fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x))
        (matToFlat (Matrix.diagonal v)) (matToFlat (Matrix.diagonal h)) := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  let diagFlatL : (Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ matToFlat (Matrix.diagonal w)
        map_add' := fun x y ↦ by
          ext ⟨a, b⟩
          change Matrix.diagonal (x + y) a b = Matrix.diagonal x a b + Matrix.diagonal y a b
          by_cases h : a = b <;> simp [h]
        map_smul' := fun r x ↦ by simp [Matrix.diagonal_smul] }
  have hv_det : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW₀_at : ContDiffAt ℝ 2 W₀ (matToFlat (Matrix.diagonal v)) :=
    contDiffAt_flat (hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hv_det))
  have hW₀_diff : DifferentiableAt ℝ W₀ (matToFlat (Matrix.diagonal v)) :=
    (hW₀_at.of_le (by norm_num)).differentiableAt one_ne_zero
  have hev : g =ᶠ[𝓝 v] W₀ ∘ diagFlatL := by
    filter_upwards [(Elasticity.isOpen_posOrthant 3).mem_nhds hv] with w hw
    exact (hWg w hw).symm
  have hd := ((hW₀_diff.hasFDerivAt.comp v diagFlatL.hasFDerivAt).congr_of_eventuallyEq
    hev).fderiv
  exact DFunLike.congr_fun hd h

private lemma fderiv2_hessian_eq_sndFDeriv {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (k l : Fin 3) :
    Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v k l =
      fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
        (matToFlat (Matrix.diagonal v))
        (matToFlat (Matrix.single l l 1)) (matToFlat (Matrix.single k k 1)) := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  let diagFlatL : (Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ matToFlat (Matrix.diagonal w)
        map_add' := fun x y ↦ by
          ext ⟨a, b⟩
          change Matrix.diagonal (x + y) a b = Matrix.diagonal x a b + Matrix.diagonal y a b
          by_cases h : a = b <;> simp [h]
        map_smul' := fun r x ↦ by simp [Matrix.diagonal_smul] }
  have hv_det : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW₀_at : ContDiffAt ℝ 2 W₀ (matToFlat (Matrix.diagonal v)) :=
    contDiffAt_flat (hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hv_det))
  have hfd_W : DifferentiableAt ℝ (fderiv ℝ W₀) (diagFlatL v) :=
    (hW₀_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) =ᶠ[𝓝 v]
      fun w r ↦ fderiv ℝ W₀ (diagFlatL w) (matToFlat (Matrix.single r r 1)) := by
    filter_upwards [(Elasticity.isOpen_posOrthant 3).mem_nhds hv] with w hw
    ext r
    dsimp only [W₀]
    rw [fderiv_diagonal_of_iso hW_cd hWg hw (Pi.single r 1), diagonal_single_one]
    rfl
  have hcomp := hasFDerivAt_pi.mpr fun r : Fin 3 ↦
    ((ContinuousLinearMap.apply ℝ ℝ (matToFlat (Matrix.single r r (1 : ℝ)))).hasFDerivAt.comp
      (diagFlatL v) hfd_W.hasFDerivAt).comp v diagFlatL.hasFDerivAt
  have hd := (hcomp.congr_of_eventuallyEq hev).fderiv
  rw [Elasticity.fderivMatrix_apply]
  have h1 := congrFun (DFunLike.congr_fun hd (Pi.single l 1)) k
  simpa only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, diagFlatL, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, diagonal_single_one] using h1

private lemma chen_block_curves {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) {i j : Fin 3} (hij : i ≠ j) :
    let D := Matrix.diagonal v
    let B := fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
      (matToFlat D)
    let Eij := matToFlat (Matrix.single i j (1 : ℝ))
    let Eji := matToFlat (Matrix.single j i (1 : ℝ))
    let Ti := fderiv ℝ g v (Pi.single i 1)
    let Tj := fderiv ℝ g v (Pi.single j 1)
    B Eij Eij = B Eji Eji ∧
      B Eij Eij + B Eij Eji = chenShearQuotient g v i j ∧
      B Eij Eij - B Eij Eji = (Ti + Tj) / (v i + v j) := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  set D := Matrix.diagonal v
  have hD_pos : 0 < D.det := by
    rw [det_diagonal, Fin.prod_univ_three]
    exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW_at : ContDiffAt ℝ 2 W D := hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hD_pos)
  have hW₀_at : ContDiffAt ℝ 2 W₀ (matToFlat D) := contDiffAt_flat hW_at
  set B := fderiv ℝ (fderiv ℝ W₀) (matToFlat D)
  have hB_symm : IsSymmSndFDerivAt ℝ W₀ (matToFlat D) :=
    hW₀_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  let Eij := Matrix.single i j (1 : ℝ)
  let Eji := Matrix.single j i (1 : ℝ)
  let Eii := Matrix.single i i (1 : ℝ)
  let Ejj := Matrix.single j j (1 : ℝ)
  let Ti := fderiv ℝ g v (Pi.single i 1)
  let Tj := fderiv ℝ g v (Pi.single j 1)
  have hfd_ii : fderiv ℝ W₀ (matToFlat D) (matToFlat Eii) = Ti := by
    dsimp only [Ti, W₀, Eii]
    rw [fderiv_diagonal_of_iso hW_cd hWg hv (Pi.single i 1), diagonal_single_one]
  have hfd_jj : fderiv ℝ W₀ (matToFlat D) (matToFlat Ejj) = Tj := by
    dsimp only [Tj, W₀, Ejj]
    rw [fderiv_diagonal_of_iso hW_cd hWg hv (Pi.single j 1), diagonal_single_one]
  let a := B (matToFlat Eij) (matToFlat Eij)
  let b := B (matToFlat Eji) (matToFlat Eji)
  let c := B (matToFlat Eij) (matToFlat Eji)
  let G : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ Matrix.givensMatrix i j (Real.cos t) (Real.sin t)
  have heq1 : v j ^ 2 * a + v i ^ 2 * b - 2 * v i * v j * c = v i * Ti + v j * Tj := by
    let rm : (Fin 3 × Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ matToFlat (matToFlat.symm X * D)
          map_add' := fun X Y ↦ by rw [map_add, add_mul, map_add]
          map_smul' := fun r X ↦ by simp only [RingHom.id_apply, map_smul, smul_mul] }
    let R' (t : ℝ) : Fin 3 × Fin 3 → ℝ :=
      (-Real.sin t) • (matToFlat Eii + matToFlat Ejj) +
        Real.cos t • (matToFlat Eij - matToFlat Eji)
    let R'' (t : ℝ) : Fin 3 × Fin 3 → ℝ :=
      (-Real.cos t) • (matToFlat Eii + matToFlat Ejj) +
        (-Real.sin t) • (matToFlat Eij - matToFlat Eji)
    have hconst : (fun t ↦ W₀ (rm (matToFlat (G t)))) =ᶠ[𝓝 0]
        fun _ ↦ W₀ (matToFlat D) := by
      filter_upwards with t
      change W (G t * D) = W D
      rw [show G t * D = G t * D * 1 by rw [Matrix.mul_one]]
      exact hW_iso _ (givensMatrix_mem_SO3 hij t) _ (Submonoid.one_mem _) D hD_pos
    have hcurve := sndFDeriv_add_fderiv_eq_zero_of_const_along_curve hW₀_at
      (show rm (matToFlat (G 0)) = matToFlat D by
        change matToFlat (G 0 * D) = matToFlat D; simp [G, givensMatrix_zero hij])
      (show rm (R' 0) = rm (R' 0) from rfl)
      hconst
      (Filter.Eventually.of_forall fun t ↦
        rm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flat_givensMatrix hij t))
      (rm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_flat_givensMatrix_deriv (i := i) (j := j) 0))
    have hK1 : rm (R' 0) = v j • matToFlat Eij - v i • matToFlat Eji := by
      change matToFlat (matToFlat.symm (R' 0) * D) = _
      have hsym : matToFlat.symm (R' 0) = Eij - Eji := by
        simp only [R', Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add,
          ← map_sub]
        rfl
      rw [hsym, single_mul_diagonal_fin3 hij v, map_sub, map_smul, map_smul]
    have hK2 : rm (R'' 0) = -(v i • matToFlat Eii + v j • matToFlat Ejj) := by
      change matToFlat (matToFlat.symm (R'' 0) * D) = _
      have hsym : matToFlat.symm (R'' 0) = -(Eii + Ejj) := by
        simp only [R'', Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, add_zero, neg_smul,
          one_smul, ← map_add, ← map_neg]
        rfl
      rw [hsym, neg_mul, add_mul, single_diag_mul_diagonal_fin3 i v,
        single_diag_mul_diagonal_fin3 j v, map_neg, map_add, map_smul, map_smul]
    rw [hK1, hK2] at hcurve
    have hB1 : B (v j • matToFlat Eij - v i • matToFlat Eji)
        (v j • matToFlat Eij - v i • matToFlat Eji) =
        v j ^ 2 * a + v i ^ 2 * b - 2 * v i * v j * c := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, show B (matToFlat Eji) (matToFlat Eij) =
          B (matToFlat Eij) (matToFlat Eji) from hB_symm.eq _ _]
      dsimp only [a, b, c]; ring
    have hfd_K2 : fderiv ℝ W₀ (matToFlat D) (-(v i • matToFlat Eii + v j • matToFlat Ejj)) =
        -(v i * Ti + v j * Tj) := by
      rw [map_neg, map_add, map_smul, map_smul, hfd_ii, hfd_jj, smul_eq_mul, smul_eq_mul]
    rw [hB1, hfd_K2] at hcurve; linarith
  have heq2 : v i ^ 2 * a + v j ^ 2 * b - 2 * v i * v j * c = v i * Ti + v j * Tj := by
    let lm : (Fin 3 × Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ matToFlat (D * matToFlat.symm X)
          map_add' := fun X Y ↦ by rw [map_add, mul_add, map_add]
          map_smul' := fun r X ↦ by simp only [RingHom.id_apply, map_smul, Matrix.mul_smul] }
    let R' (t : ℝ) : Fin 3 × Fin 3 → ℝ :=
      (-Real.sin t) • (matToFlat Eii + matToFlat Ejj) +
        Real.cos t • (matToFlat Eij - matToFlat Eji)
    let R'' (t : ℝ) : Fin 3 × Fin 3 → ℝ :=
      (-Real.cos t) • (matToFlat Eii + matToFlat Ejj) +
        (-Real.sin t) • (matToFlat Eij - matToFlat Eji)
    have hconst : (fun t ↦ W₀ (lm (matToFlat (G t)))) =ᶠ[𝓝 0]
        fun _ ↦ W₀ (matToFlat D) := by
      filter_upwards with t
      change W (D * G t) = W D
      rw [show D * G t = 1 * D * G t by rw [Matrix.one_mul]]
      exact hW_iso _ (Submonoid.one_mem _) _ (givensMatrix_mem_SO3 hij t) D hD_pos
    have hcurve := sndFDeriv_add_fderiv_eq_zero_of_const_along_curve hW₀_at
      (show lm (matToFlat (G 0)) = matToFlat D by
        change matToFlat (D * G 0) = matToFlat D; simp [G, givensMatrix_zero hij])
      (show lm (R' 0) = lm (R' 0) from rfl)
      hconst
      (Filter.Eventually.of_forall fun t ↦
        lm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flat_givensMatrix hij t))
      (lm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_flat_givensMatrix_deriv (i := i) (j := j) 0))
    have hK1 : lm (R' 0) = v i • matToFlat Eij - v j • matToFlat Eji := by
      change matToFlat (D * matToFlat.symm (R' 0)) = _
      have hsym : matToFlat.symm (R' 0) = Eij - Eji := by
        simp only [R', Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add,
          ← map_sub]
        rfl
      rw [hsym, diagonal_mul_single_fin3 hij v, map_sub, map_smul, map_smul]
    have hK2 : lm (R'' 0) = -(v i • matToFlat Eii + v j • matToFlat Ejj) := by
      change matToFlat (D * matToFlat.symm (R'' 0)) = _
      have hsym : matToFlat.symm (R'' 0) = -(Eii + Ejj) := by
        simp only [R'', Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, add_zero, neg_smul,
          one_smul, ← map_add, ← map_neg]
        rfl
      have hcomm : ∀ k : Fin 3, D * Matrix.single k k (1 : ℝ) = v k • Matrix.single k k 1 := by
        intro k; fin_cases k <;> ext r s <;> fin_cases r <;> fin_cases s <;>
          simp [D, Matrix.mul_apply, Matrix.single_apply]
      rw [hsym, mul_neg, mul_add, hcomm i, hcomm j, map_neg, map_add, map_smul, map_smul]
    rw [hK1, hK2] at hcurve
    have hB2 : B (v i • matToFlat Eij - v j • matToFlat Eji)
        (v i • matToFlat Eij - v j • matToFlat Eji) =
        v i ^ 2 * a + v j ^ 2 * b - 2 * v i * v j * c := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, show B (matToFlat Eji) (matToFlat Eij) =
          B (matToFlat Eij) (matToFlat Eji) from hB_symm.eq _ _]
      dsimp only [a, b, c]; ring
    have hfd_K2 : fderiv ℝ W₀ (matToFlat D) (-(v i • matToFlat Eii + v j • matToFlat Ejj)) =
        -(v i * Ti + v j * Tj) := by
      rw [map_neg, map_add, map_smul, map_smul, hfd_ii, hfd_jj, smul_eq_mul, smul_eq_mul]
    rw [hB2, hfd_K2] at hcurve; linarith
  have heq4 : (v i + v j) ^ 2 * (a + b - 2 * c) = 2 * (v i + v j) * (Ti + Tj) := by
    let γ (t : ℝ) := matToFlat (G t * D * G t)
    let γ1 (t : ℝ) := (-((v i + v j) * (2 * Real.sin t * Real.cos t))) •
        (matToFlat Eii + matToFlat Ejj) +
      ((v i + v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) • (matToFlat Eij - matToFlat Eji)
    let K1 := (v i + v j) • (matToFlat Eij - matToFlat Eji)
    let K2 := (-2 * (v i + v j)) • (matToFlat Eii + matToFlat Ejj)
    have hγ_eq : ∀ t, γ t = matToFlat D -
        ((v i + v j) * Real.sin t ^ 2) • (matToFlat Eii + matToFlat Ejj) +
        ((v i + v j) * Real.cos t * Real.sin t) • (matToFlat Eij - matToFlat Eji) := fun t ↦ by
      dsimp only [γ, G]
      rw [givensMatrix_mul_diagonal_mul_self_eq hij v t, map_add, map_sub, map_smul, map_smul,
        map_add, map_sub]
    have hd1 : ∀ t, HasDerivAt γ (γ1 t) t := fun t ↦ by
      have hsin2 : HasDerivAt (fun s ↦ (v i + v j) * Real.sin s ^ 2)
          ((v i + v j) * (2 * Real.sin t * Real.cos t)) t := by
        have := ((Real.hasDerivAt_sin t).pow 2).const_mul (v i + v j)
        exact this.congr_deriv (by ring)
      have hcs : HasDerivAt (fun s ↦ (v i + v j) * Real.cos s * Real.sin s)
          ((v i + v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
        have hd := ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul (v i + v j)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
          (by ring)
        change (v i + v j) * Real.cos s * Real.sin s = (v i + v j) * (Real.cos s * Real.sin s)
        ring
      have htot := ((hasDerivAt_const t (matToFlat D)).sub
          (hsin2.smul_const (matToFlat Eii + matToFlat Ejj))).add
        (hcs.smul_const (matToFlat Eij - matToFlat Eji))
      exact (htot.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hγ_eq s)).congr_deriv
        (by simp [γ1, neg_smul]; abel)
    have hd2 : HasDerivAt γ1 K2 0 := by
      have hs : HasDerivAt (fun t ↦ -((v i + v j) * (2 * Real.sin t * Real.cos t)))
          (-2 * (v i + v j)) 0 := by
        have h1 := ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (2 : ℝ)
        refine (((h1.const_mul (v i + v j)).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp; ring)
        change -((v i + v j) * (2 * Real.sin t * Real.cos t)) =
          -((v i + v j) * (2 * (Real.sin t * Real.cos t)))
        ring
      have hc : HasDerivAt (fun t ↦ (v i + v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) 0 0 := by
        have h1 := ((Real.hasDerivAt_cos 0).pow 2).sub ((Real.hasDerivAt_sin 0).pow 2)
        exact (h1.const_mul (v i + v j)).congr_deriv (by simp)
      exact ((hs.smul_const (matToFlat Eii + matToFlat Ejj)).add
        (hc.smul_const (matToFlat Eij - matToFlat Eji))).congr_deriv (by simp [K2])
    have hconst : (fun t ↦ W₀ (γ t)) =ᶠ[𝓝 0] fun _ ↦ W₀ (matToFlat D) := by
      filter_upwards with t
      exact hW_iso _ (givensMatrix_mem_SO3 hij t) _ (givensMatrix_mem_SO3 hij t) D hD_pos
    have hγ10 : γ1 0 = K1 := by simp [γ1, K1, Real.sin_zero, Real.cos_zero]
    have hcurve := sndFDeriv_add_fderiv_eq_zero_of_const_along_curve hW₀_at
      (show γ 0 = matToFlat D by simp [γ, G, givensMatrix_zero hij]) hγ10
      hconst (Filter.Eventually.of_forall hd1) hd2
    have hB4 : B K1 K1 = (v i + v j) ^ 2 * (a + b - 2 * c) := by
      simp only [K1, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
        show B (matToFlat Eji) (matToFlat Eij) =
          B (matToFlat Eij) (matToFlat Eji) from hB_symm.eq _ _]
      dsimp only [a, b, c]; ring
    have hfd_K2 : fderiv ℝ W₀ (matToFlat D) K2 = -2 * (v i + v j) * (Ti + Tj) := by
      simp only [K2, map_smul, map_add, hfd_ii, hfd_jj, smul_eq_mul]
    rw [hB4, hfd_K2] at hcurve; linarith
  have hab : a = b := by
    by_cases hveq : v i = v j
    · have hstab := (stabilizer_fderiv_eq hW_iso hD_pos hW_at (signedSwap3_mem_SO3 hij)
        (signedSwap3_transpose_mem_SO3 hij) (signedSwap3_conj_diagonal hij hveq)).2 Eij Eij
      rw [signedSwap3_conj_single hij] at hstab
      exact hstab.symm
    · have hdiff_sq : (v j ^ 2 - v i ^ 2) * (a - b) = 0 := by linarith
      have hne0 : v j ^ 2 - v i ^ 2 ≠ 0 := by
        rw [show v j ^ 2 - v i ^ 2 = (v j - v i) * (v j + v i) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hveq)) (by linarith [hv i, hv j])
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_sq).resolve_left hne0)
  have hsum_pos : v i + v j ≠ 0 := by linarith [hv i, hv j]
  have hsub_eq : a - c = (Ti + Tj) / (v i + v j) := by
    have h1 : (v i + v j) ^ 2 * (2 * (a - c)) = (v i + v j) * (2 * (Ti + Tj)) := by
      rw [← hab] at heq4; linarith
    have h2 : (v i + v j) * (a - c) = Ti + Tj := by
      apply mul_left_cancel₀ hsum_pos
      nlinarith
    exact eq_div_of_mul_eq hsum_pos (by rw [mul_comm]; exact h2)
  have hadd_eq : a + c = chenShearQuotient g v i j := by
    rw [chenShearQuotient_def]
    split_ifs with hveq
    · have hrot := (stabilizer_fderiv_eq hW_iso hD_pos hW_at
        (givensMatrix_mem_SO3 hij (Real.pi / 4))
        (givensMatrix_transpose_mem_SO3 hij (Real.pi / 4))
        (givensMatrix_pi_div_four_conj_diagonal hij hveq)).2 (Eii - Ejj) (Eii - Ejj)
      rw [givensMatrix_pi_div_four_conj_single_diff hij] at hrot
      have hL : B (matToFlat Eij + matToFlat Eji) (matToFlat Eij + matToFlat Eji) =
          2 * (a + c) := by
        simp only [map_add, add_apply,
          show B (matToFlat Eji) (matToFlat Eij) =
            B (matToFlat Eij) (matToFlat Eji) from hB_symm.eq _ _]
        dsimp only [a, b, c] at hab ⊢; rw [← hab]; ring
      have hii_jj : B (matToFlat Eii) (matToFlat Eii) =
          B (matToFlat Ejj) (matToFlat Ejj) := by
        have hsw := (stabilizer_fderiv_eq hW_iso hD_pos hW_at (signedSwap3_mem_SO3 hij)
          (signedSwap3_transpose_mem_SO3 hij) (signedSwap3_conj_diagonal hij hveq)).2 Eii Eii
        rw [signedSwap3_conj_single_diag hij] at hsw
        exact hsw.symm
      have hR : B (matToFlat Eii - matToFlat Ejj) (matToFlat Eii - matToFlat Ejj) =
          2 * (B (matToFlat Eii) (matToFlat Eii) - B (matToFlat Ejj) (matToFlat Eii)) := by
        simp only [map_sub, sub_apply,
          show B (matToFlat Eii) (matToFlat Ejj) =
            B (matToFlat Ejj) (matToFlat Eii) from hB_symm.eq _ _]
        linarith
      have hij_hess : Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v i i -
          Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v i j =
          B (matToFlat Eii) (matToFlat Eii) - B (matToFlat Ejj) (matToFlat Eii) := by
        rw [fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv i i,
          fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv i j]
      rw [map_add, map_sub] at hrot
      rw [hL, hR] at hrot
      rw [hij_hess]; linarith
    · let γ (t : ℝ) := matToFlat ((G t)ᵀ * D * G t)
      let γ1 (t : ℝ) := ((v j - v i) * (2 * Real.sin t * Real.cos t)) •
          (matToFlat Eii - matToFlat Ejj) +
        ((v i - v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) • (matToFlat Eij + matToFlat Eji)
      let K1 := (v i - v j) • (matToFlat Eij + matToFlat Eji)
      let K2 := (2 * (v j - v i)) • (matToFlat Eii - matToFlat Ejj)
      have hγ_eq : ∀ t, γ t = matToFlat D +
          ((v j - v i) * Real.sin t ^ 2) • (matToFlat Eii - matToFlat Ejj) +
          ((v i - v j) * Real.cos t * Real.sin t) • (matToFlat Eij + matToFlat Eji) := fun t ↦ by
        dsimp only [γ, G]
        rw [givensMatrix_conj_diagonal_fin3 hij v t, map_add, map_add, map_smul, map_smul,
          map_sub, map_add]
      have hd1 : ∀ t, HasDerivAt γ (γ1 t) t := fun t ↦ by
        have hsin2 : HasDerivAt (fun s ↦ (v j - v i) * Real.sin s ^ 2)
            ((v j - v i) * (2 * Real.sin t * Real.cos t)) t := by
          have := ((Real.hasDerivAt_sin t).pow 2).const_mul (v j - v i)
          exact this.congr_deriv (by ring)
        have hcs : HasDerivAt (fun s ↦ (v i - v j) * Real.cos s * Real.sin s)
            ((v i - v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
          have hd := ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul (v i - v j)
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
            (by ring)
          change (v i - v j) * Real.cos s * Real.sin s = (v i - v j) * (Real.cos s * Real.sin s)
          ring
        have htot := ((hasDerivAt_const t (matToFlat D)).add
            (hsin2.smul_const (matToFlat Eii - matToFlat Ejj))).add
          (hcs.smul_const (matToFlat Eij + matToFlat Eji))
        exact (htot.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ hγ_eq s)).congr_deriv (by simp [γ1])
      have hd2 : HasDerivAt γ1 K2 0 := by
        have hs : HasDerivAt (fun t ↦ (v j - v i) * (2 * Real.sin t * Real.cos t))
            (2 * (v j - v i)) 0 := by
          have h1 := ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (2 : ℝ)
          refine ((h1.const_mul (v j - v i)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp; ring)
          change (v j - v i) * (2 * Real.sin t * Real.cos t) =
            (v j - v i) * (2 * (Real.sin t * Real.cos t))
          ring
        have hc : HasDerivAt (fun t ↦ (v i - v j) * (Real.cos t ^ 2 - Real.sin t ^ 2)) 0 0 := by
          have h1 := ((Real.hasDerivAt_cos 0).pow 2).sub ((Real.hasDerivAt_sin 0).pow 2)
          exact (h1.const_mul (v i - v j)).congr_deriv (by simp)
        exact ((hs.smul_const (matToFlat Eii - matToFlat Ejj)).add
          (hc.smul_const (matToFlat Eij + matToFlat Eji))).congr_deriv (by simp [K2])
      have hconst : (fun t ↦ W₀ (γ t)) =ᶠ[𝓝 0] fun _ ↦ W₀ (matToFlat D) := by
        filter_upwards with t
        exact hW_iso _ (givensMatrix_transpose_mem_SO3 hij t) _ (givensMatrix_mem_SO3 hij t)
          D hD_pos
      have hγ10 : γ1 0 = K1 := by simp [γ1, K1, Real.sin_zero, Real.cos_zero]
      have hcurve := sndFDeriv_add_fderiv_eq_zero_of_const_along_curve hW₀_at
        (show γ 0 = matToFlat D by simp [γ, G, givensMatrix_zero hij]) hγ10
        hconst (Filter.Eventually.of_forall hd1) hd2
      have hB3 : B K1 K1 = (v i - v j) ^ 2 * (2 * (a + c)) := by
        simp only [K1, map_smul, map_add, smul_apply, add_apply, smul_eq_mul,
          show B (matToFlat Eji) (matToFlat Eij) =
            B (matToFlat Eij) (matToFlat Eji) from hB_symm.eq _ _]
        dsimp only [a, b, c] at hab ⊢; rw [← hab]; ring
      have hfd_K2 : fderiv ℝ W₀ (matToFlat D) K2 = 2 * (v j - v i) * (Ti - Tj) := by
        simp only [K2, map_smul, map_sub, hfd_ii, hfd_jj, smul_eq_mul]
      rw [hB3, hfd_K2] at hcurve
      have hsub_ne : v i - v j ≠ 0 := sub_ne_zero.mpr hveq
      have hlin : (v i - v j) * (a + c) = Ti - Tj := by
        apply mul_left_cancel₀ hsub_ne; linarith
      exact eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; exact hlin)
  exact ⟨hab, hadd_eq, hsub_eq⟩

private lemma sndFDeriv_eq_zero_of_signDiag {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    {v : Fin 3 → ℝ} (hD_pos : 0 < (Matrix.diagonal v).det)
    (hW_at : ContDiffAt ℝ 2 W (Matrix.diagonal v))
    (m : Fin 3) {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : signDiag3 m * X * signDiag3 m = X)
    (hY : signDiag3 m * Y * signDiag3 m = -Y) :
    fderiv ℝ (fderiv ℝ (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x)))
      (matToFlat (Matrix.diagonal v)) (matToFlat X) (matToFlat Y) = 0 := by
  have h := (stabilizer_fderiv_eq hW_iso hD_pos hW_at (signDiag3_mem_SO3 m)
    (signDiag3_transpose m ▸ signDiag3_mem_SO3 m)
    (by rw [signDiag3_transpose, signDiag3_conj_diagonal])).2 X Y
  rw [signDiag3_transpose, hX, hY, map_neg, map_neg] at h
  linarith

/-- Symmetry of `D^2 g(v)` for a $C^2$ isotropic stored energy `W`. -/
theorem chen_hessian_isHermitian {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) :
    (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v).IsHermitian := by
  have hD_pos : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW₀_at : ContDiffAt ℝ 2 (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x))
      (matToFlat (Matrix.diagonal v)) :=
    contDiffAt_flat (hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hD_pos))
  have hB_symm := hW₀_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [Matrix.isHermitian_iff_isSymm]; ext a b
  rw [Matrix.transpose_apply, fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv b a,
    fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv a b, hB_symm.eq]

/-- Symmetry `chenShearQuotient g v i j = chenShearQuotient g v j i` for `i ≠ j`. -/
theorem chenShearQuotient_symm {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) {i j : Fin 3} (hij : i ≠ j) :
    chenShearQuotient g v i j = chenShearQuotient g v j i := by
  have hD_pos : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW₀_at : ContDiffAt ℝ 2 (fun x : Fin 3 × Fin 3 → ℝ ↦ W (matToFlat.symm x))
      (matToFlat (Matrix.diagonal v)) :=
    contDiffAt_flat (hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hD_pos))
  have hB_symm := hW₀_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  obtain ⟨hab, h1, _⟩ := chen_block_curves hW_cd hW_iso hWg hv hij
  obtain ⟨_, h2, _⟩ := chen_block_curves hW_cd hW_iso hWg hv hij.symm
  rw [← h1, ← h2, hab]
  congr 1
  exact hB_symm.eq _ _

/-- Stabilizer symmetry identities for first and second derivatives at equal singular values
`v i = v j` (`i ≠ j`). -/
theorem chen_two_equal_symm {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) {i j : Fin 3} (hij : i ≠ j) (hveq : v i = v j) :
    let Hess := Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v
    fderiv ℝ g v (Pi.single i 1) = fderiv ℝ g v (Pi.single j 1) ∧
      Hess j j - Hess j i = Hess i i - Hess i j := by
  have hD_pos : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW_at : ContDiffAt ℝ 2 W (Matrix.diagonal v) :=
    hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hD_pos)
  have hW₀_at := contDiffAt_flat hW_at
  have hB_symm := hW₀_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hstab := stabilizer_fderiv_eq hW_iso hD_pos hW_at (signedSwap3_mem_SO3 hij)
    (signedSwap3_transpose_mem_SO3 hij) (signedSwap3_conj_diagonal hij hveq)
  constructor
  · have h1 := hstab.1 (Matrix.single i i 1)
    rw [signedSwap3_conj_single_diag hij] at h1
    rw [fderiv_diagonal_of_iso hW_cd hWg hv (Pi.single i 1),
      fderiv_diagonal_of_iso hW_cd hWg hv (Pi.single j 1), diagonal_single_one,
      diagonal_single_one, h1]
  · have h2 := hstab.2 (Matrix.single i i 1) (Matrix.single i i 1)
    rw [signedSwap3_conj_single_diag hij] at h2
    rw [fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv j j,
      fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv j i,
      fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv i i,
      fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv i j, h2,
      hB_symm.eq (matToFlat (Matrix.single j j 1)) (matToFlat (Matrix.single i i 1))]

/-- **Chen (1987) nine-dimensional second-variation formula**: for any $C^2$, `SO(3) × SO(3)`-
invariant stored energy `W` with principal-stretch function `g(v) = W(diag v)` on `PosOrthant 3`,
`secondVar W (diagonal v) H` splits orthogonally into the Hessian quadratic form of `g` on the
diagonal of `H` plus the three `(i, j)` shear and rotational squares. -/
theorem chen_secondVar_eq {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    secondVar W (Matrix.diagonal v) H =
      (fun k ↦ H k k) ⬝ᵥ
          (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v *ᵥ fun k ↦ H k k) +
        (1 / 2 : ℝ) * chenShearQuotient g v 0 1 * (H 0 1 + H 1 0) ^ 2 +
        (1 / 2 : ℝ) * ((fderiv ℝ g v (Pi.single 0 1) + fderiv ℝ g v (Pi.single 1 1)) /
          (v 0 + v 1)) * (H 0 1 - H 1 0) ^ 2 +
        (1 / 2 : ℝ) * chenShearQuotient g v 1 2 * (H 1 2 + H 2 1) ^ 2 +
        (1 / 2 : ℝ) * ((fderiv ℝ g v (Pi.single 1 1) + fderiv ℝ g v (Pi.single 2 1)) /
          (v 1 + v 2)) * (H 1 2 - H 2 1) ^ 2 +
        (1 / 2 : ℝ) * chenShearQuotient g v 0 2 * (H 0 2 + H 2 0) ^ 2 +
        (1 / 2 : ℝ) * ((fderiv ℝ g v (Pi.single 0 1) + fderiv ℝ g v (Pi.single 2 1)) /
          (v 0 + v 2)) * (H 0 2 - H 2 0) ^ 2 := by
  let W₀ : (Fin 3 × Fin 3 → ℝ) → ℝ := fun x ↦ W (matToFlat.symm x)
  set D := Matrix.diagonal v
  have hD_pos : 0 < D.det := by
    rw [det_diagonal, Fin.prod_univ_three]
    exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hW_at : ContDiffAt ℝ 2 W D := hW_cd.contDiffAt (isOpen_det_pos_fin3.mem_nhds hD_pos)
  have hW₀_at : ContDiffAt ℝ 2 W₀ (matToFlat D) := contDiffAt_flat hW_at
  set B := fderiv ℝ (fderiv ℝ W₀) (matToFlat D)
  have hB_symm : IsSymmSndFDerivAt ℝ W₀ (matToFlat D) :=
    hW₀_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [secondVar_eq_sndFDeriv hW_at H]
  let h : Fin 3 → ℝ := fun k ↦ H k k
  let H0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal h
  let H01 : Matrix (Fin 3) (Fin 3) ℝ :=
    H 0 1 • Matrix.single 0 1 1 + H 1 0 • Matrix.single 1 0 1
  let H12 : Matrix (Fin 3) (Fin 3) ℝ :=
    H 1 2 • Matrix.single 1 2 1 + H 2 1 • Matrix.single 2 1 1
  let H02 : Matrix (Fin 3) (Fin 3) ℝ :=
    H 0 2 • Matrix.single 0 2 1 + H 2 0 • Matrix.single 2 0 1
  have hH_decomp : H = H0 + H01 + H12 + H02 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [H0, h, H01, H12, H02]
  have hs0_H0 : signDiag3 0 * H0 * signDiag3 0 = H0 := signDiag3_conj_diagonal 0 h
  have hs1_H0 : signDiag3 1 * H0 * signDiag3 1 = H0 := signDiag3_conj_diagonal 1 h
  have hpair_conj : ∀ (m i j : Fin 3) (x y : ℝ),
      signDiag3 m * (x • Matrix.single i j 1 + y • Matrix.single j i 1) * signDiag3 m =
        ((if i = m then (1 : ℝ) else -1) * (if j = m then 1 else -1)) •
          (x • Matrix.single i j 1 + y • Matrix.single j i 1) := by
    intro m i j x y
    have hmul : signDiag3 m * (x • Matrix.single i j 1 + y • Matrix.single j i 1) * signDiag3 m =
        x • (signDiag3 m * Matrix.single i j 1 * signDiag3 m) +
          y • (signDiag3 m * Matrix.single j i 1 * signDiag3 m) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul, signDiag3_conj_single, signDiag3_conj_single]
    rw [mul_comm (if j = m then (1 : ℝ) else -1) (if i = m then 1 else -1),
      smul_comm x, smul_comm y, ← smul_add]
  have hs0_H01 : signDiag3 0 * H01 * signDiag3 0 = -H01 := by
    rw [show H01 = H 0 1 • Matrix.single 0 1 1 + H 1 0 • Matrix.single 1 0 1 from rfl,
      hpair_conj]; norm_num; abel
  have hs1_H01 : signDiag3 1 * H01 * signDiag3 1 = -H01 := by
    rw [show H01 = H 0 1 • Matrix.single 0 1 1 + H 1 0 • Matrix.single 1 0 1 from rfl,
      hpair_conj]; norm_num; abel
  have hs0_H12 : signDiag3 0 * H12 * signDiag3 0 = H12 := by
    rw [show H12 = H 1 2 • Matrix.single 1 2 1 + H 2 1 • Matrix.single 2 1 1 from rfl,
      hpair_conj]; norm_num
  have hs1_H12 : signDiag3 1 * H12 * signDiag3 1 = -H12 := by
    rw [show H12 = H 1 2 • Matrix.single 1 2 1 + H 2 1 • Matrix.single 2 1 1 from rfl,
      hpair_conj]; norm_num; abel
  have hs0_H02 : signDiag3 0 * H02 * signDiag3 0 = -H02 := by
    rw [show H02 = H 0 2 • Matrix.single 0 2 1 + H 2 0 • Matrix.single 2 0 1 from rfl,
      hpair_conj]; norm_num; abel
  have hs1_H02 : signDiag3 1 * H02 * signDiag3 1 = H02 := by
    rw [show H02 = H 0 2 • Matrix.single 0 2 1 + H 2 0 • Matrix.single 2 0 1 from rfl,
      hpair_conj]; norm_num
  have hz01 := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 0 hs0_H0 hs0_H01
  have hz02 := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 0 hs0_H0 hs0_H02
  have hz12 := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 1 hs1_H0 hs1_H12
  have hz01_12 : B (matToFlat H01) (matToFlat H12) = 0 := by
    have := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 0 hs0_H12 hs0_H01
    rwa [hB_symm.eq (matToFlat H12) (matToFlat H01)] at this
  have hz01_02 : B (matToFlat H01) (matToFlat H02) = 0 := by
    have := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 1 hs1_H02 hs1_H01
    rwa [hB_symm.eq (matToFlat H02) (matToFlat H01)] at this
  have hz12_02 := sndFDeriv_eq_zero_of_signDiag hW_iso hD_pos hW_at 1 hs1_H02 hs1_H12
  have hB_expand : B (matToFlat H) (matToFlat H) =
      B (matToFlat H0) (matToFlat H0) + B (matToFlat H01) (matToFlat H01) +
        B (matToFlat H12) (matToFlat H12) + B (matToFlat H02) (matToFlat H02) := by
    rw [hH_decomp, map_add, map_add, map_add]
    simp only [map_add, add_apply]
    have s1 := hB_symm.eq (matToFlat H01) (matToFlat H0)
    have s2 := hB_symm.eq (matToFlat H12) (matToFlat H0)
    have s3 := hB_symm.eq (matToFlat H02) (matToFlat H0)
    have s4 := hB_symm.eq (matToFlat H12) (matToFlat H01)
    have s5 := hB_symm.eq (matToFlat H02) (matToFlat H01)
    have s6 := hB_symm.eq (matToFlat H02) (matToFlat H12)
    have h12' : B (matToFlat H12) (matToFlat H02) = 0 := by rw [← s6]; exact hz12_02
    linarith
  have hB_diag : B (matToFlat H0) (matToFlat H0) =
      h ⬝ᵥ (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v *ᵥ h) := by
    have hdiag_sum : matToFlat H0 =
        ∑ k : Fin 3, h k • matToFlat (Matrix.single k k (1 : ℝ)) := by
      have hm : H0 = ∑ k : Fin 3, h k • Matrix.single k k (1 : ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [H0, Fin.sum_univ_three]
      rw [hm, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul matToFlat _ _
    rw [hdiag_sum]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fderiv2_hessian_eq_sndFDeriv hW_cd hWg hv k l, hB_symm.eq (matToFlat (Matrix.single l l 1))]
    ring
  have hB_pair : ∀ {i j : Fin 3} (hij : i ≠ j),
      B (matToFlat (H i j • Matrix.single i j 1 + H j i • Matrix.single j i 1))
          (matToFlat (H i j • Matrix.single i j 1 + H j i • Matrix.single j i 1)) =
        (1 / 2 : ℝ) * chenShearQuotient g v i j * (H i j + H j i) ^ 2 +
          (1 / 2 : ℝ) * ((fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) /
            (v i + v j)) * (H i j - H j i) ^ 2 := by
    intro i j hij
    obtain ⟨hab, hadd, hsub⟩ := chen_block_curves hW_cd hW_iso hWg hv hij
    rw [map_add, map_smul, map_smul]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, show B (matToFlat (Matrix.single j i 1)) (matToFlat (Matrix.single i j 1)) =
        B (matToFlat (Matrix.single i j 1)) (matToFlat (Matrix.single j i 1)) from hB_symm.eq _ _]
    rw [← hab]
    have h1 : B (matToFlat (Matrix.single i j 1)) (matToFlat (Matrix.single i j 1)) =
        (chenShearQuotient g v i j +
          (fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) / (v i + v j)) / 2 := by
      linarith
    have h2 : B (matToFlat (Matrix.single i j 1)) (matToFlat (Matrix.single j i 1)) =
        (chenShearQuotient g v i j -
          (fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) / (v i + v j)) / 2 := by
      linarith
    rw [h1, h2]
    ring
  rw [hB_expand, hB_diag, hB_pair (by decide : (0 : Fin 3) ≠ 1),
    hB_pair (by decide : (1 : Fin 3) ≠ 2), hB_pair (by decide : (0 : Fin 3) ≠ 2)]
  ring

end SecondVarBlockDecomposition

end Papers.arxiv_2408_03821
