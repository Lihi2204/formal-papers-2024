module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Valerio d'Agostino, Sebastian
   Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio
   Neff, "A constitutive condition for idealized isotropic Cauchy elasticity involving the
   logarithmic strain", arXiv:2409.01811, https://arxiv.org/abs/2409.01811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Isotropic.Monotonicity
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDeriv
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDomain
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2409_01811.ConstitutivePostulates

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Hill's Kirchhoff Corotational Stability Equivalence and Hill's Inequality

Formalization of Appendix `\label{appendixhill}` (`Leblond.tex` lines 3783–4206), Hill's
equivalence `\eqref{eq2.1}`, Hill's inequality `\eqref{eq3}` (lines 588–600), and strict convexity
of the hyperelastic logarithmic strain energy (`Leblond.tex`,
lines 2317–2320), including both general `SO(3)`-equivariant Cauchy-elastic `CSP` theorems
(`cauchyElastic_satisfiesKirchhoffCSP_iff`) and distinct-eigenframe / `spectralLift` forms
(`quadraticKirchhoffRate_hyperelastic_eq_split_of_distinct_eigenframe`,
`quadraticKirchhoffRate_cauchy_eq_split_of_distinct_eigenframe`,
`cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff`).
Source discrepancies: None (see `Kinematics.lean` for `\eqref{eqappendix01}` L3814).
-/
@[expose] public section
namespace Papers.arxiv_2409_01811
open Filter Matrix NormedSpace
open scoped ContDiff Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Kirchhoff Eigenbasis Normal/Shear Quadratic-Form Split -/
private lemma unitary_mul_transpose_hill {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ
private lemma unitary_conj_cancel_hill {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : U * (Uᵀ * A * U) * Uᵀ = A :=
  calc U * (Uᵀ * A * U) * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [unitary_mul_transpose_hill hU, Matrix.one_mul, Matrix.mul_one]
/-- Normal part $Q_{\tau,\mathrm{hyp}(1)}$ (`\eqref{eqappendix02}`, `Leblond.tex` L3857–3873). -/
noncomputable def quadraticTauHyp1 (dW : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) : ℝ := (∑ i : Fin 3, (H i i + (2 / lamSq i) * dW i) * (v i) ^ 2) +
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, H i j * v i * v j
/-- Shear part $Q_{\tau,\mathrm{hyp}(2)} = Q_{\mathrm{hyp}(2)}$ (`Leblond.tex` L3876–3885). -/
noncomputable def quadraticTauHyp2 (dW : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  quadraticHyp2 dW dd lamSq w
/-- Symmetric `3 × 3` matrix $\widehat Q_{\tau,\mathrm{hyp}(1)}$ (`\eqref{eqappendix02}`). -/
noncomputable def matrixQTauHyp1 (dW : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦ if i = j then H i i + (2 / lamSq i) * dW i else H i j
/-- Diagonal `3 × 3` shear matrix $\widehat Q_{\tau,\mathrm{hyp}(2)}$. -/
noncomputable def matrixQTauHyp2 (dW : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  matrixQHyp2 dW dd lamSq
theorem isSymm_matrixQTauHyp1 {dW : Fin 3 → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (lamSq : Fin 3 → ℝ) : (matrixQTauHyp1 dW H lamSq).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [matrixQTauHyp1, hij, Ne.symm, hH.apply j i]
theorem quadraticTauHyp1_eq_dotProduct_matrixQTauHyp1 (dW : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (lamSq v : Fin 3 → ℝ) :
    quadraticTauHyp1 dW H lamSq v = v ⬝ᵥ (matrixQTauHyp1 dW H lamSq *ᵥ v) := by
  simp [quadraticTauHyp1, matrixQTauHyp1, dotProduct, mulVec, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]; ring
/-- Normal part $Q_{\tau,\mathrm{ela}(1)}$ (`Leblond.tex` L4018). -/
noncomputable def quadraticTauEla1 (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) : ℝ := (∑ i : Fin 3, (Ds i i + 2 * (s i / lamSq i)) * (v i) ^ 2) +
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, Ds i j * v i * v j
/-- Shear part $Q_{\tau,\mathrm{ela}(2)} = Q_{\mathrm{ela}(2)}$ (`Leblond.tex` L4022–4027). -/
noncomputable def quadraticTauEla2 (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  quadraticEla2 s dd lamSq w
/-- `3 × 3` matrix $\widehat Q_{\tau,\mathrm{ela}(1)}$ (`Leblond.tex` L4031–4057). -/
noncomputable def matrixQTauEla1 (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦ if i = j then Ds i i + 2 * (s i / lamSq i) else Ds i j
/-- Diagonal `3 × 3` shear matrix $\widehat Q_{\tau,\mathrm{ela}(2)}$. -/
noncomputable def matrixQTauEla2 (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  matrixQEla2 s dd lamSq
theorem quadraticTauEla1_eq_dotProduct_matrixQTauEla1 (s : Fin 3 → ℝ)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ) (lamSq v : Fin 3 → ℝ) :
    quadraticTauEla1 s Ds lamSq v = v ⬝ᵥ (matrixQTauEla1 s Ds lamSq *ᵥ v) := by
  simp [quadraticTauEla1, matrixQTauEla1, dotProduct, mulVec, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]; ring
theorem dotProduct_matrixQTauEla1_eq_symPart (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) : v ⬝ᵥ (matrixQTauEla1 s Ds lamSq *ᵥ v) =
      v ⬝ᵥ (infinitesimalStrain (matrixQTauEla1 s Ds lamSq) *ᵥ v) := by
  simp only [dotProduct, mulVec, infinitesimalStrain_apply, Fin.sum_univ_three]; ring
/-- **Kirchhoff normal/shear split** (`\eqref{eqtau3}`, `Leblond.tex` L4010). -/
theorem quadraticKirchhoffRate_cauchy_eq_split {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) {lamSq s : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then
      ∑ k : Fin 3, Ds i k * E'tilde k k else dd i j * E'tilde i j
    quadraticKirchhoffRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ) (U * S₂'tilde * Uᵀ)
      (U * E'tilde * Uᵀ) = quadraticTauEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
        quadraticTauEla2 s dd lamSq (fun i j ↦ E'tilde i j) := by
  intro S₂'tilde
  obtain ⟨h1, _, h3⟩ := propeqall2_cauchy_identities (s := s) hU hlam Ds dd E'tilde hE'
  have hEla2 : quadraticTauEla2 s dd lamSq (fun i j ↦ E'tilde i j) = ∑ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i, (dd i j + (1 / lamSq i) * s j +
        (1 / lamSq j) * s i) * (E'tilde i j) ^ 2 := rfl
  rw [quadraticKirchhoffRate_def, h1, h3, hEla2]; dsimp only [quadraticTauEla1]
  simp only [Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _)]; ring
/-- **Hyperelastic Kirchhoff normal/shear split** (`\eqref{eqtau1}`, `Leblond.tex` L3848). -/
theorem quadraticKirchhoffRate_hyperelastic_eq_split {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) {lamSq dW : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then
      ∑ k : Fin 3, H i k * E'tilde k k else dd i j * E'tilde i j
    quadraticKirchhoffRate (U * diagonal lamSq * Uᵀ) (U * diagonal dW * Uᵀ) (U * S₂'tilde * Uᵀ)
      (U * E'tilde * Uᵀ) = quadraticTauHyp1 dW H lamSq (fun i ↦ E'tilde i i) +
        quadraticTauHyp2 dW dd lamSq (fun i j ↦ E'tilde i j) := by
  intro S₂'tilde
  rw [quadraticKirchhoffRate_cauchy_eq_split (s := dW) hU hlam H dd E'tilde hE',
    show quadraticTauEla2 dW dd lamSq (fun i j ↦ E'tilde i j) =
      quadraticTauHyp2 dW dd lamSq (fun i j ↦ E'tilde i j) from rfl]
  dsimp only [quadraticTauEla1, quadraticTauHyp1]; simp only [Fin.sum_univ_three]; ring
/-- **Block positive-definiteness criterion for $Q_{\tau,\mathrm{hyp}}$** (`Leblond.tex` L3846). -/
theorem forall_symm_quadraticKirchhoffRate_hyperelastic_pos_iff {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) {lamSq dW : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    {dd : Fin 3 → Fin 3 → ℝ} (hdd : ∀ i j, dd j i = dd i j) :
    (∀ E' : Matrix (Fin 3) (Fin 3) ℝ, E'.IsSymm → E' ≠ 0 → let E'tilde := Uᵀ * E' * U
      let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then
        ∑ k : Fin 3, H i k * E'tilde k k else dd i j * E'tilde i j
      0 < quadraticKirchhoffRate (U * diagonal lamSq * Uᵀ) (U * diagonal dW * Uᵀ)
            (U * S₂'tilde * Uᵀ) E') ↔
      (matrixQTauHyp1 dW H lamSq).PosDef ∧ (matrixQTauHyp2 dW dd lamSq).PosDef := by
  let H' : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then H i i + (1 / lamSq i) * dW i
    else H i j + (1 / 2 : ℝ) * ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i)
  have hH' : H'.IsSymm := by
    ext i j; by_cases h : i = j <;> simp [H', h, Ne.symm, hH.apply j i]; ring
  have hMH1 (i j) : matrixQHyp1 dW H' lamSq i j = if i = j then H' i i + (1 / lamSq i) * dW i
      else H' i j - (1 / 2 : ℝ) * ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) := rfl
  have hQ1 : matrixQTauHyp1 dW H lamSq = matrixQHyp1 dW H' lamSq := by
    ext i j; rw [hMH1]; by_cases hij : i = j <;> simp [matrixQTauHyp1, H', hij]; ring
  rw [hQ1, show matrixQTauHyp2 dW dd lamSq = matrixQHyp2 dW dd lamSq from rfl,
    ← forall_symm_quadraticCauchyRate_hyperelastic_pos_iff (dW := dW) hU hlam hH' hdd]
  refine forall_congr' fun E' ↦ forall_congr' fun hE' ↦ forall_congr' fun _ ↦ ?_
  have hEt : (Uᵀ * E' * U).IsSymm := by simpa using hE'.conjOrthogonal Uᵀ
  have h1 := quadraticKirchhoffRate_hyperelastic_eq_split (dW := dW) hU hlam H dd _ hEt
  have h2 := quadraticCauchyRate_hyperelastic_eq_split (dW := dW) hU hlam H' dd _ hEt
  dsimp only at h1 h2 ⊢; rw [unitary_conj_cancel_hill hU E'] at h1 h2
  rw [h1, h2, quadraticTauHyp1_eq_dotProduct_matrixQTauHyp1,
    quadraticHyp1_eq_dotProduct_matrixQHyp1, hQ1]; rfl
/-- **Block positive-definiteness criterion for $Q_{\tau,\mathrm{ela}}$** (`Leblond.tex` L4010). -/
theorem forall_symm_quadraticKirchhoffRate_cauchy_pos_iff {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) {lamSq s : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ) {dd : Fin 3 → Fin 3 → ℝ} (hdd : ∀ i j, dd j i = dd i j) :
    (∀ E' : Matrix (Fin 3) (Fin 3) ℝ, E'.IsSymm → E' ≠ 0 → let E'tilde := Uᵀ * E' * U
      let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then
        ∑ k : Fin 3, Ds i k * E'tilde k k else dd i j * E'tilde i j
      0 < quadraticKirchhoffRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
            (U * S₂'tilde * Uᵀ) E') ↔ (infinitesimalStrain (matrixQTauEla1 s Ds lamSq)).PosDef ∧
        (matrixQTauEla2 s dd lamSq).PosDef := by
  have hQ1_eq : infinitesimalStrain (matrixQTauEla1 s Ds lamSq) =
      matrixQTauHyp1 s (infinitesimalStrain Ds) lamSq := by
    ext i j; by_cases hij : i = j <;>
      simp [infinitesimalStrain_apply, matrixQTauEla1, matrixQTauHyp1, hij, Ne.symm]; ring
  rw [hQ1_eq, show matrixQTauEla2 s dd lamSq = matrixQTauHyp2 s dd lamSq from rfl,
    ← forall_symm_quadraticKirchhoffRate_hyperelastic_pos_iff (dW := s) hU hlam
      (isSymm_infinitesimalStrain Ds) hdd]
  refine forall_congr' fun E' ↦ forall_congr' fun hE' ↦ forall_congr' fun _ ↦ ?_
  have hEt : (Uᵀ * E' * U).IsSymm := by simpa using hE'.conjOrthogonal Uᵀ
  have h1 := quadraticKirchhoffRate_cauchy_eq_split (s := s) hU hlam Ds dd _ hEt
  have h2 := quadraticKirchhoffRate_hyperelastic_eq_split (dW := s) hU hlam
    (infinitesimalStrain Ds) dd _ hEt
  dsimp only at h1 h2 ⊢; rw [unitary_conj_cancel_hill hU E'] at h1 h2
  rw [h1, h2, quadraticTauEla1_eq_dotProduct_matrixQTauEla1, dotProduct_matrixQTauEla1_eq_symPart,
    hQ1_eq, quadraticTauHyp1_eq_dotProduct_matrixQTauHyp1]; rfl
/-- Distinct-eigenvalue form of `\eqref{eqtau1}` along a differentiable orthonormal eigenframe
`U(s), e(s)` with `Pairwise (· ≠ ·) (e t)`. -/
theorem quadraticKirchhoffRate_hyperelastic_eq_split_of_distinct_eigenframe
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ lamSq : Fin 3 → ℝ}
    {wGrad : Fin 3 → (Fin 3 → ℝ) → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t)
    (hdist : Pairwise fun i j ↦ e t i ≠ e t j) (hlam : ∀ i, 0 < lamSq i)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s ↦ wGrad i (e s)) (∑ j : Fin 3, H i j * e'₀ j) t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    let E'tilde := (U t)ᵀ * E'₀ * U t
    let dW := fun i ↦ wGrad i (e t)
    let dd : Fin 3 → Fin 3 → ℝ := fun i j ↦ (dW i - dW j) / (e t i - e t j)
    let C := U t * diagonal lamSq * (U t)ᵀ
    let S₂ := fun s ↦ ∑ i : Fin 3, wGrad i (e s) •
      rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i)
    quadraticKirchhoffRate C (S₂ t) (deriv S₂ t) E'₀ =
      quadraticTauHyp1 dW H lamSq (fun i ↦ E'tilde i i) +
        quadraticTauHyp2 dW dd lamSq (fun i j ↦ E'tilde i j) := by
  intro E'₀ E'tilde dW dd C S₂
  have hE'₀_symm : E'₀.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [E'₀]
    simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]; abel
  have hE'tilde_symm : E'tilde.IsSymm := by
    simpa only [E'tilde, transpose_transpose] using hE'₀_symm.conjOrthogonal (U t)ᵀ
  have hS₂'_eq : deriv S₂ t = U t * (of fun i j ↦
      if i = j then ∑ k : Fin 3, H i k * E'tilde k k
      else dd i j * E'tilde i j) * (U t)ᵀ :=
    (hasDerivAt_pk2Stress_eigenbasis_distinct hU_orth hU he hdist hg).deriv
  have hS₂_eq : S₂ t = U t * diagonal dW * (U t)ᵀ := by
    dsimp only [S₂, dW]; rw [sum_rankOneOuter_eigenvectors_eq]
  have hspl := quadraticKirchhoffRate_hyperelastic_eq_split (dW := dW) (hU_orth t) hlam H dd
    E'tilde hE'tilde_symm
  dsimp only at hspl ⊢
  rw [unitary_conj_cancel_hill (hU_orth t) E'₀] at hspl
  rw [hS₂'_eq, hS₂_eq]
  exact hspl
/-- Distinct-eigenvalue form of `\eqref{eqtau3}` along a differentiable orthonormal eigenframe
`U(s), e(s)` with `Pairwise (· ≠ ·) (e t)`. -/
theorem quadraticKirchhoffRate_cauchy_eq_split_of_distinct_eigenframe
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ lamSq : Fin 3 → ℝ}
    {sBreve : Fin 3 → (Fin 3 → ℝ) → ℝ} {Ds : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t)
    (hdist : Pairwise fun i j ↦ e t i ≠ e t j) (hlam : ∀ i, 0 < lamSq i)
    (hs : ∀ i : Fin 3, HasDerivAt (fun r ↦ sBreve i (e r)) (∑ j : Fin 3, Ds i j * e'₀ j) t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    let E'tilde := (U t)ᵀ * E'₀ * U t
    let s := fun i ↦ sBreve i (e t)
    let dd : Fin 3 → Fin 3 → ℝ := fun i j ↦ (s i - s j) / (e t i - e t j)
    let C := U t * diagonal lamSq * (U t)ᵀ
    let S₂ := fun r ↦ ∑ i : Fin 3, sBreve i (e r) •
      rankOneOuter (fun a ↦ U r a i) (fun a ↦ U r a i)
    quadraticKirchhoffRate C (S₂ t) (deriv S₂ t) E'₀ =
      quadraticTauEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
        quadraticTauEla2 s dd lamSq (fun i j ↦ E'tilde i j) := by
  intro E'₀ E'tilde s dd C S₂
  have h := quadraticKirchhoffRate_hyperelastic_eq_split_of_distinct_eigenframe
    hU_orth hU he hdist hlam hs
  dsimp only at h ⊢
  rw [h]
  change quadraticTauHyp1 s Ds lamSq (fun i ↦ E'tilde i i) +
      quadraticTauHyp2 s dd lamSq (fun i j ↦ E'tilde i j) =
    quadraticTauEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
      quadraticTauEla2 s dd lamSq (fun i j ↦ E'tilde i j)
  dsimp only [quadraticTauHyp1, quadraticTauEla1, quadraticTauHyp2, quadraticTauEla2]
  congr 1; simp only [Fin.sum_univ_three]; ring

/-! ### 2. Logarithmic Kirchhoff Chain-Rule & Congruence Identities -/
private noncomputable def projFin3 (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
private lemma isOpen_strainDomain_hill : IsOpen {x : Fin 3 → ℝ | ∀ k, -1 / 2 < x k} := by
  rw [show {x : Fin 3 → ℝ | ∀ k, -1 / 2 < x k} = Set.univ.pi fun _ ↦ Set.Ioi (-1 / 2 : ℝ) by
    ext; simp]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
private lemma diffAt_strainFromLog_of_contDiffOn {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ k, -1 / 2 < x k}) (z : Fin 3 → ℝ) :
    DifferentiableAt ℝ sBreve (strainFromLog z) :=
  (hs_c1.differentiableOn (by simp) _ (neg_half_lt_strainFromLog z)).differentiableAt
    (isOpen_strainDomain_hill.mem_nhds (neg_half_lt_strainFromLog z))
private lemma contDiffOn_gradStrain {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ k, -1 / 2 < x k}) :
    ContDiffOn ℝ 1 (fun e k ↦ fderiv ℝ wBreve e (Pi.single k 1)) {x | ∀ k, -1 / 2 < x k} :=
  contDiffOn_pi.mpr fun k ↦ (ContinuousLinearMap.apply ℝ ℝ
    (Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1)).contDiff.comp_contDiffOn
      (hw.fderiv_of_isOpen isOpen_strainDomain_hill (m := 1) (by norm_num))
private lemma exp_two_mul_sq (t : ℝ) : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by
  rw [sq, ← Real.exp_add]; congr 1; ring
private lemma hasFDerivAt_exp_two_proj (z : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (2 * y i))
      ((2 * Real.exp (2 * z i)) • projFin3 i) z := by
  have h1d : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * z i)) (z i) :=
    ((Real.hasDerivAt_exp (2 * z i)).comp (z i)
      ((hasDerivAt_id' (z i)).const_mul (2 : ℝ))).congr_deriv (by ring)
  refine (h1d.comp_hasFDerivAt z (projFin3 i).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [projFin3, ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]
private noncomputable def strainFromLogDerivCLM (z : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin 3 ↦ Real.exp (2 * z k) • projFin3 k
private lemma strainFromLogDerivCLM_single (z : Fin 3 → ℝ) (j : Fin 3) :
    strainFromLogDerivCLM z (Pi.single j 1) = Real.exp (2 * z j) • Pi.single j 1 := by
  ext k; by_cases hkj : k = j <;> simp [strainFromLogDerivCLM, projFin3, hkj]
private lemma hasFDerivAt_strainFromLog (z : Fin 3 → ℝ) :
    HasFDerivAt strainFromLog (strainFromLogDerivCLM z) z := hasFDerivAt_pi.mpr fun k ↦ by
  rw [show (fun x ↦ strainFromLog x k) = fun x ↦ (1 / 2 : ℝ) * (Real.exp (2 * x k) - 1) from
    funext fun x ↦ strainFromLog_apply x k]
  refine (((hasFDerivAt_exp_two_proj z k).sub_const 1).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [projFin3, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
private lemma contDiff_strainFromLog {n : ℕ∞ω} : ContDiff ℝ n strainFromLog :=
  contDiff_pi.mpr fun k ↦ by
    rw [show (fun x ↦ strainFromLog x k) = fun x ↦ (1 / 2 : ℝ) * (Real.exp (2 * x k) - 1) from
      funext fun x ↦ strainFromLog_apply x k]
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k)).exp).sub contDiff_const)
private lemma differentiableAt_logPK2Aux_hill {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) : DifferentiableAt ℝ (logPK2Aux sBreve) z :=
  (show logPK2Aux sBreve = sBreve ∘ strainFromLog from funext (logPK2Aux_def sBreve)) ▸
    (hs.hasFDerivAt.comp z (hasFDerivAt_strainFromLog z)).differentiableAt
private lemma fderiv_logPK2Aux_single_hill {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (i j : Fin 3) :
    fderiv ℝ (logPK2Aux sBreve) z (Pi.single j 1) i =
      fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i * Real.exp (2 * z j) := by
  rw [show logPK2Aux sBreve = sBreve ∘ strainFromLog from funext (logPK2Aux_def sBreve),
    (hs.hasFDerivAt.comp z (hasFDerivAt_strainFromLog z)).fderiv, ContinuousLinearMap.comp_apply,
    strainFromLogDerivCLM_single, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
private lemma hasFDerivAt_logKirchhoffAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) :
    HasFDerivAt (logKirchhoffAux sBreve) (ContinuousLinearMap.pi fun k : Fin 3 ↦
      sBreve (strainFromLog z) k • ((2 * Real.exp (2 * z k)) • projFin3 k) +
        Real.exp (2 * z k) • ((projFin3 k).comp (fderiv ℝ (logPK2Aux sBreve) z))) z :=
  hasFDerivAt_pi.mpr fun k ↦ by
    rw [show (fun y : Fin 3 → ℝ ↦ logKirchhoffAux sBreve y k) =
        (fun y : Fin 3 → ℝ ↦ Real.exp (2 * y k)) * (⇑(projFin3 k) ∘ logPK2Aux sBreve) from
      funext fun y ↦ by simp [projFin3, logKirchhoffAux_apply, logPK2Aux_apply]]
    refine ((hasFDerivAt_exp_two_proj z k).mul ((projFin3 k).hasFDerivAt.comp z
      (differentiableAt_logPK2Aux_hill hs).hasFDerivAt)).congr_fderiv ?_
    ext u; simp only [projFin3, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply, logPK2Aux_apply, smul_eq_mul]; ring
theorem differentiableAt_logKirchhoffAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) :
    DifferentiableAt ℝ (logKirchhoffAux sBreve) z :=
  (hasFDerivAt_logKirchhoffAux hs).differentiableAt
theorem contDiffOn_logKirchhoffAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {n : ℕ∞ω}
    (hs : ContDiffOn ℝ n sBreve {x | ∀ i, -1 / 2 < x i}) :
    ContDiffOn ℝ n (logKirchhoffAux sBreve) Set.univ := by
  have hpk := (show logPK2Aux sBreve = sBreve ∘ strainFromLog from funext (logPK2Aux_def sBreve)) ▸
    hs.comp contDiff_strainFromLog.contDiffOn (s := Set.univ) fun z _ ↦ neg_half_lt_strainFromLog z
  refine contDiffOn_pi.mpr fun i ↦ ?_
  rw [show (fun z : Fin 3 → ℝ ↦ logKirchhoffAux sBreve z i) =
      fun z ↦ Real.exp (2 * z i) * ((fun f : Fin 3 → ℝ ↦ f i) ∘ logPK2Aux sBreve) z from
    funext fun z ↦ by simp [logKirchhoffAux_apply, logPK2Aux_apply]]
  exact (((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i)).exp).contDiffOn).mul
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp_contDiffOn hpk)
/-- **Diagonal Kirchhoff chain rule (`\eqref{eqsym01}`, `Leblond.tex` L4142–4144)**. -/
theorem fderiv_logKirchhoffAux_diag {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (i : Fin 3) :
    fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single i 1) i =
      2 * Real.exp (2 * z i) * sBreve (strainFromLog z) i +
        Real.exp (4 * z i) * fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) i := by
  rw [(hasFDerivAt_logKirchhoffAux hs).fderiv]; simp only [projFin3, ContinuousLinearMap.pi_apply,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, Pi.single_eq_same, fderiv_logPK2Aux_single_hill hs]
  linear_combination fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) i * exp_two_mul_sq (z i)
/-- **Off-diagonal Kirchhoff chain rule (`Leblond.tex` L4147)**. -/
theorem fderiv_logKirchhoffAux_offDiag {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) {i j : Fin 3} (hij : i ≠ j) :
    fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i = Real.exp (2 * z i) *
      Real.exp (2 * z j) * fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i := by
  rw [(hasFDerivAt_logKirchhoffAux hs).fderiv]; simp only [projFin3, ContinuousLinearMap.pi_apply,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, Pi.single_eq_of_ne hij, fderiv_logPK2Aux_single_hill hs]; ring
/-- **Symmetrized off-diagonal Kirchhoff derivative (`\eqref{eqsym02}`, `Leblond.tex` L4151)**. -/
theorem symPart_fderiv_logKirchhoffAux_offDiag {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) {i j : Fin 3} (hij : i ≠ j) :
    (1 / 2 : ℝ) * (fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i +
        fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single i 1) j) = (1 / 2 : ℝ) * Real.exp (2 * z i) *
      Real.exp (2 * z j) * (fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i +
        fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) j) := by
  rw [fderiv_logKirchhoffAux_offDiag hs hij, fderiv_logKirchhoffAux_offDiag hs hij.symm]; ring
/-- **Equation `\eqref{eqtausym01}` (`Leblond.tex` L4088–4111)**. -/
theorem eqtausym01_congruence {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (v : Fin 3 → ℝ) :
    let Ds := of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let Q1 := matrixQTauEla1 (sBreve (strainFromLog z)) Ds (fun i ↦ Real.exp (2 * z i))
    (fun i ↦ v i / Real.exp (2 * z i)) ⬝ᵥ (infinitesimalStrain
      (of fun i j ↦ fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i) *ᵥ
      (fun i ↦ v i / Real.exp (2 * z i))) = v ⬝ᵥ (infinitesimalStrain Q1 *ᵥ v) ∧
    v ⬝ᵥ (infinitesimalStrain Q1 *ᵥ v) = v ⬝ᵥ (Q1 *ᵥ v) := by
  intro Ds Q1; refine ⟨?_, (dotProduct_matrixQTauEla1_eq_symPart _ _ _ v).symm⟩
  simp only [dotProduct, mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases eq_or_ne i j with rfl | hij
  · simp only [Q1, Ds, infinitesimalStrain_apply, matrixQTauEla1, of_apply, ↓reduceIte,
      fderiv_logKirchhoffAux_diag hs i, ← exp_two_mul_sq (z i)]
    field_simp [(Real.exp_pos (2 * z i)).ne']; ring
  · simp only [Q1, Ds, infinitesimalStrain_apply, matrixQTauEla1, of_apply, hij, Ne.symm hij,
      ↓reduceIte, symPart_fderiv_logKirchhoffAux_offDiag hs hij]
    field_simp [(Real.exp_pos (2 * z i)).ne', (Real.exp_pos (2 * z j)).ne']
/-- **Positive-definiteness equivalence (`Leblond.tex` L4088–4154)**. -/
theorem posDef_symPart_matrixQTauEla1_iff {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) :
    (infinitesimalStrain (matrixQTauEla1 (sBreve (strainFromLog z))
      (of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i)
      (fun i ↦ Real.exp (2 * z i)))).PosDef ↔ (infinitesimalStrain
        (of fun i j ↦ fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain _), true_and]
  refine ⟨fun hQ u hu ↦ ?_, fun hT v hv ↦ ?_⟩
  · let v : Fin 3 → ℝ := fun i ↦ Real.exp (2 * z i) * u i
    have hcong := (eqtausym01_congruence hs v).1
    rw [show (fun i ↦ v i / Real.exp (2 * z i)) = u from
      funext fun i ↦ mul_div_cancel_left₀ (u i) (Real.exp_pos _).ne'] at hcong
    exact hcong.symm ▸ hQ fun h0 ↦ hu (funext fun i ↦
      (mul_eq_zero.mp (congrFun h0 i)).resolve_left (Real.exp_pos _).ne')
  · exact (eqtausym01_congruence hs v).1 ▸ hT fun h0 ↦ hv (funext fun i ↦
      (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (Real.exp_pos _).ne')
/-- **Richter's logarithmic Kirchhoff stress formula (`\eqref{eqappendix03}`, L3895)**. -/
theorem fderiv_logEnergyAux_eq_logKirchhoffAux {wBreve : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ wBreve (strainFromLog z)) (i : Fin 3) :
    fderiv ℝ (logEnergyAux wBreve) z (Pi.single i 1) =
      logKirchhoffAux (fun e k ↦ fderiv ℝ wBreve e (Pi.single k 1)) z i := by
  rw [show logEnergyAux wBreve = wBreve ∘ strainFromLog from funext (logEnergyAux_def wBreve),
    (hw.hasFDerivAt.comp z (hasFDerivAt_strainFromLog z)).fderiv, ContinuousLinearMap.comp_apply,
    strainFromLogDerivCLM_single, map_smul, smul_eq_mul, logKirchhoffAux_apply]
private lemma partial_comm_of_contDiffOn {g : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {x : Fin 3 → ℝ} (hx : x ∈ U)
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hF : ∀ y ∈ U, ∀ k, F y k = fderiv ℝ g y (Pi.single k 1))
    (i j : Fin 3) : fderiv ℝ F x (Pi.single j 1) i = fderiv ℝ F x (Pi.single i 1) j := by
  let evalS (k : Fin 3) := ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1)
  have hd2 := ((hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
    (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hev : F =ᶠ[𝓝 x] fun y k ↦ evalS k (fderiv ℝ g y) :=
    eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ funext fun k ↦ hF y hy k
  rw [(hev.hasFDerivAt_iff.mpr
    (hasFDerivAt_pi.mpr fun k ↦ (evalS k).hasFDerivAt.comp x hd2.hasFDerivAt)).fderiv]
  simpa only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, evalS,
    ContinuousLinearMap.apply_apply] using
      ((hg.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq
        (Pi.single j 1) (Pi.single i 1)
/-- **Hyperelastic major symmetry of `D_{log λ} \widehat\tau` (`\eqref{eqappendix04}`)**. -/
theorem fderiv_logKirchhoffAux_comm_of_contDiffOn {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ k, -1 / 2 < x k}) (z : Fin 3 → ℝ) (i j : Fin 3) :
    let sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun e k ↦ fderiv ℝ wBreve e (Pi.single k 1)
    fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i =
      fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single i 1) j := by
  intro sBreve; exact partial_comm_of_contDiffOn isOpen_univ
    ((show logEnergyAux wBreve = wBreve ∘ strainFromLog from funext (logEnergyAux_def wBreve)) ▸
      hw.comp contDiff_strainFromLog.contDiffOn (s := Set.univ) fun y _ ↦
        neg_half_lt_strainFromLog y)
    (Set.mem_univ z) (fun y _ k ↦ (fderiv_logEnergyAux_eq_logKirchhoffAux
      ((hw.differentiableOn (by simp) _
        (neg_half_lt_strainFromLog y)).differentiableAt
        (isOpen_strainDomain_hill.mem_nhds (neg_half_lt_strainFromLog y))) k).symm) i j
/-- **Hyperelastic normal-block positive-definiteness equivalence (`Leblond.tex` L3912–3939)**. -/
theorem posDef_matrixQTauHyp1_iff {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ k, -1 / 2 < x k}) (z : Fin 3 → ℝ) :
    let sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun e k ↦ fderiv ℝ wBreve e (Pi.single k 1)
    let e := strainFromLog z
    (matrixQTauHyp1 (sBreve e) (of fun i j ↦ fderiv ℝ sBreve e (Pi.single j 1) i)
      (fun i ↦ Real.exp (2 * z i))).PosDef ↔
      (of fun i j ↦ fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i).PosDef := by
  intro sBreve e; let H := of fun i j ↦ fderiv ℝ sBreve e (Pi.single j 1) i
  have h1 : matrixQTauHyp1 (sBreve e) H (fun i ↦ Real.exp (2 * z i)) =
      matrixQTauEla1 (sBreve e) H (fun i ↦ Real.exp (2 * z i)) := by
    ext i j; by_cases hij : i = j <;> simp [matrixQTauHyp1, matrixQTauEla1, hij]; ring
  have hH_symm : H.IsSymm := IsSymm.ext fun i j ↦ partial_comm_of_contDiffOn
    isOpen_strainDomain_hill hw (neg_half_lt_strainFromLog z) (fun _ _ _ ↦ rfl) j i
  have hK_symm : (of fun i j ↦ fderiv ℝ (logKirchhoffAux sBreve) z (Pi.single j 1) i).IsSymm :=
    IsSymm.ext fun i j ↦ fderiv_logKirchhoffAux_comm_of_contDiffOn hw z j i
  rw [← infinitesimalStrain_eq_self_of_isSymm (isSymm_matrixQTauHyp1 hH_symm _), h1,
    posDef_symPart_matrixQTauEla1_iff
      (diffAt_strainFromLog_of_contDiffOn (contDiffOn_gradStrain hw) z),
    infinitesimalStrain_eq_self_of_isSymm hK_symm]

/-! ### 3. Kirchhoff Shear Identities & Coalescing-Stretch Bridge -/
/-- **Kirchhoff shear identity at distinct stretches (`Leblond.tex` L3960, L4192)**. -/
theorem kirchhoff_shear_coeff_eq_of_ne {lam : Fin 3 → ℝ} (hlam : ∀ k, 0 < lam k)
    (s : Fin 3 → ℝ) {i j : Fin 3} (hij : lam i ≠ lam j) :
    let tau : Fin 3 → ℝ := fun k ↦ (lam k) ^ 2 * s k
    (s i - s j) / (strainFromStretch lam i - strainFromStretch lam j) + s j / (lam i) ^ 2 +
      s i / (lam j) ^ 2 = ((tau i - tau j) / ((lam i) ^ 2 - (lam j) ^ 2)) *
        (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2) := by
  intro tau; have hsq_ne : (lam i) ^ 2 - (lam j) ^ 2 ≠ 0 := by
    rcases lt_or_gt_of_ne hij with h | h <;> nlinarith [hlam i, hlam j]
  rw [show strainFromStretch lam i - strainFromStretch lam j =
      (1 / 2 : ℝ) * ((lam i) ^ 2 - (lam j) ^ 2) by
    rw [strainFromStretch_apply, strainFromStretch_apply]; ring]
  dsimp only [tau]; field_simp [(hlam i).ne', (hlam j).ne', hsq_ne]; ring
/-- **Unified Daleckii–Krein Kirchhoff shear positivity** at all `z ∈ ℝ³`. -/
theorem kirchhoff_shear_coeff_pos_of_posDef_symPart {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ k, -1 / 2 < x k})
    (hpd : ∀ z' : Fin 3 → ℝ, (infinitesimalStrain
      (of fun p q ↦ fderiv ℝ (logKirchhoffAux sBreve) z' (Pi.single q 1) p)).PosDef)
    (z : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    0 < spectralDividedDiff sBreve (strainFromLog z) i j +
      (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
      (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i := by
  have hs_diff := diffAt_strainFromLog_of_contDiffOn hs_c1; by_cases hzij : z i = z j
  · have hQ_pd := (posDef_symPart_matrixQTauEla1_iff (hs_diff z)).mpr (hpd z)
    have heij : strainFromLog z i = strainFromLog z j := by simp [strainFromLog_apply, hzij]
    have hs_ij := hs_eq.apply_eq_of_eq (neg_half_lt_strainFromLog z) heij
    have hdd_symm := spectralDividedDiff_symm isOpen_Ioi hs_eq (neg_half_lt_strainFromLog z)
      (hs_diff z) i j
    let v : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
    have hpos := (posDef_iff_dotProduct_mulVec.mp hQ_pd).2 (x := v) fun h0 ↦ by
      have h := congrFun h0 i; simp [v, hij] at h
    simp only [star_trivial, ← dotProduct_matrixQTauEla1_eq_symPart] at hpos
    simp only [v, mulVec, dotProduct, Pi.sub_apply, Pi.single_apply, sub_mul, mul_sub, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hpos
    simp only [matrixQTauEla1, of_apply, hij, hij.symm, ↓reduceIte] at hpos
    rw [spectralDividedDiff_of_eq _ heij, spectralDividedDiff_of_eq _ heij.symm] at hdd_symm
    rw [spectralDividedDiff_of_eq sBreve heij]; rw [hzij, hs_ij] at hpos ⊢
    linarith [show (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) j =
      sBreve (strainFromLog z) j / Real.exp (2 * z j) by ring]
  · let lam := stretchFromLog z; have hlam : ∀ k, 0 < lam k := stretchFromLog_pos z
    have hlam_ne : lam i ≠ lam j := fun heq ↦ hzij (Real.exp_injective (by simpa [lam] using heq))
    have he_ne : strainFromLog z i ≠ strainFromLog z j := fun heq ↦ hzij (by
      rw [strainFromLog_apply, strainFromLog_apply] at heq
      linarith [Real.exp_injective (show Real.exp (2 * z i) = Real.exp (2 * z j) by linarith)])
    have hexp_sq (k) : Real.exp (2 * z k) = (lam k) ^ 2 := by
      simp only [lam, stretchFromLog_apply]; rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    have hstrong := (isTSTSMPlusPlus_spectralLiftSymm_iff (isPermEquivariantOn_logKirchhoffAux
      hs_eq) (contDiffOn_logKirchhoffAux hs_c1)).mpr
        ((isStronglyVectorMonotoneOn_univ_iff_posDef_symPart fun z' ↦
          differentiableAt_logKirchhoffAux (hs_diff z')).mpr hpd)
    have hBE := (satisfiesBakerEricksen_def _).mp
      (hstrong.satisfiesBakerEricksen (isPermEquivariantOn_logKirchhoffAux hs_eq)) hlam hlam_ne
    rw [log_stretchFromLog z] at hBE; let s := sBreve (strainFromStretch lam)
    have hid := kirchhoff_shear_coeff_eq_of_ne hlam s hlam_ne
    have htau (k) : logKirchhoffAux sBreve z k = (lam k) ^ 2 * s k := by
      rw [logKirchhoffAux_apply, hexp_sq k, strainFromLog_eq_strainFromStretch]
    dsimp only at hid; rw [spectralDividedDiff_of_ne sBreve he_ne, hexp_sq i, hexp_sq j,
      strainFromLog_eq_strainFromStretch z, show sBreve (strainFromStretch lam) = s from rfl,
      add_assoc, show (1 / (lam i) ^ 2) * s j + (1 / (lam j) ^ 2) * s i =
        s j / (lam i) ^ 2 + s i / (lam j) ^ 2 by ring, ← add_assoc, hid, ← htau i, ← htau j]
    have hi := hlam i; have hj := hlam j; refine mul_pos ?_ (by positivity)
    rcases lt_or_gt_of_ne hlam_ne with h | h <;>
      [exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith);
        exact div_pos (by nlinarith) (by nlinarith)]

/-! ### 4. Hill's Equivalence Theorems & Hyperelastic Convexity -/
private noncomputable def greenStVenantSymm (F : Matrix (Fin 3) (Fin 3) ℝ) :
    SymmFrobenius (Fin 3) := SymmFrobenius.ofIsSymm (greenStVenant F) (isSymm_greenStVenant F)
private noncomputable def symPartSymmCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] SymmFrobenius (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ SymmFrobenius.ofIsSymm (infinitesimalStrain M) (isSymm_infinitesimalStrain M)
    map_add' := fun _ _ ↦
      SymmFrobenius.toMatrix_injective (by ext; simp [infinitesimalStrain_apply]; ring)
    map_smul' := fun _ _ ↦
      SymmFrobenius.toMatrix_injective (by ext; simp [infinitesimalStrain_apply]; ring) }
private noncomputable def diagSymmCLM : (Fin 3 → ℝ) →L[ℝ] SymmFrobenius (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ SymmFrobenius.ofIsSymm (diagonal v) (isSymm_diagonal v)
    map_add' := fun u v ↦ SymmFrobenius.toMatrix_injective (diagonal_add u v).symm
    map_smul' := fun r v ↦ SymmFrobenius.toMatrix_injective (diagonal_smul r v) }
private noncomputable def diagEntryCLM_hill (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
private lemma exists_rightCauchyGreen_log_decomp {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ), U ∈ unitaryGroup (Fin 3) ℝ ∧
      rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ ∧
      (greenStVenantSymm G).toMatrix = U * diagonal (strainFromLog z) * Uᵀ := by
  have hC_pd := posDef_rightCauchyGreen_of_isUnit (isUnit_iff_isUnit_det _ |>.mpr hG.isUnit)
  let hH_C := hC_pd.isHermitian; let U : Matrix (Fin 3) (Fin 3) ℝ := hH_C.eigenvectorUnitary
  let z : Fin 3 → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.log (hH_C.eigenvalues i)
  have hexp_d : (fun i ↦ Real.exp (2 * z i)) = hH_C.eigenvalues := funext fun i ↦ by
    simp only [z, ← mul_assoc]; norm_num; exact Real.exp_log (hC_pd.eigenvalues_pos i)
  have hC_decomp : rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ := by
    rw [hexp_d]; simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH_C.spectral_theorem
  refine ⟨U, z, hH_C.eigenvectorUnitary.prop, hC_decomp, ?_⟩
  change greenStVenant G = _; rw [greenStVenant_def, ← rightCauchyGreen_def, hC_decomp]
  nth_rw 1 [show (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * 1 * Uᵀ by
    rw [Matrix.mul_one, unitary_mul_transpose_hill hH_C.eigenvectorUnitary.prop]]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, strainFromLog_apply]
private lemma greenStVenant_spec_subset_hill {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0) :
    spectrum ℝ (greenStVenant G) ⊆ Set.Ioi (-1 / 2 : ℝ) := by
  obtain ⟨U, z, hU, _, hE⟩ := exists_rightCauchyGreen_log_decomp hG
  change spectrum ℝ (greenStVenantSymm G).toMatrix ⊆ _
  rw [hE, show spectrum ℝ (U * diagonal (strainFromLog z) * Uᵀ) =
      spectrum ℝ (diagonal (strainFromLog z)) by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
        (a := diagonal (strainFromLog z)), _root_.spectrum_diagonal]
  rintro x ⟨i, rfl⟩; exact neg_half_lt_strainFromLog z i
private lemma inner_zarembaJaumann_kirchhoff_spectralLift {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i})
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F'₀ U : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hdet : (F t).det ≠ 0) (hU : U ∈ unitaryGroup (Fin 3) ℝ)
    (hC : rightCauchyGreen (F t) = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ)
    (hE : (greenStVenantSymm (F t)).toMatrix = U * diagonal (strainFromLog z) * Uᵀ) :
    let τ := fun s ↦ kirchhoffFromPK2 (F s) (spectralLift sBreve (greenStVenant (F s)))
    let L := velocityGrad (F t) F'₀; let M := Uᵀ * ((F t)ᵀ * strainRate L * F t) * U
    ⟪zarembaJaumannRate (kirchhoffFromPK2 (F t) (spectralLift sBreve (greenStVenant (F t))))
        (deriv τ t) (vorticity L), strainRate L⟫_ℝ =
      quadraticTauEla1 (sBreve (strainFromLog z))
        (of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i)
        (fun i ↦ Real.exp (2 * z i)) (fun i ↦ M i i) +
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, (spectralDividedDiff sBreve (strainFromLog z) i j +
        (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
        (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i) * (M i j) ^ 2 := by
  intro τ L M; let e := strainFromLog z; let E'₀ := (F t)ᵀ * strainRate L * F t
  have hE'₀_eq : (1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀) = E'₀ :=
    greenStVenantRate_eq_transpose_mul_strainRate_mul (F t) F'₀ hdet
  have hE'₀_symm : E'₀.IsSymm := by rw [← hE'₀_eq, IsSymm]; simp [transpose_mul, add_comm]
  let H := symPartSymmCLM E'₀
  have hH_mat : H.toMatrix = E'₀ := infinitesimalStrain_eq_self_of_isSymm hE'₀_symm
  let toMatCLM : SymmFrobenius (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨SymmFrobenius.toMatrix, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hE_deriv : HasDerivAt (fun s ↦ greenStVenantSymm (F s)) H t := by
    have hc := symPartSymmCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_greenStVenant hF)
    rw [hE'₀_eq] at hc; rwa [show (symPartSymmCLM ∘ fun s ↦ greenStVenant (F s)) =
      fun s ↦ greenStVenantSymm (F s) from funext fun s ↦ SymmFrobenius.toMatrix_injective
        (infinitesimalStrain_eq_self_of_isSymm (isSymm_greenStVenant (F s)))] at hc
  have hS_deriv : HasDerivAt (fun s ↦ spectralLift sBreve (greenStVenant (F s)))
      (spectralLiftDerivCLM sBreve U e H).toMatrix t := by
    have hcomp := toMatCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_spectralLiftSymm isOpen_Ioi
      (convex_Ioi (-1 / 2 : ℝ)) hs_eq hs_c1 hU hE (neg_half_lt_strainFromLog z)).comp_hasDerivAt
      t hE_deriv)
    rwa [show (⇑toMatCLM ∘ spectralLiftSymm sBreve ∘ fun s ↦ greenStVenantSymm (F s)) =
      fun s ↦ spectralLift sBreve (greenStVenant (F s)) from funext fun s ↦
        toMatrix_spectralLiftSymm sBreve (greenStVenantSymm (F s))] at hcomp
  have hS0 : spectralLift sBreve (greenStVenant (F t)) = U * diagonal (sBreve e) * Uᵀ :=
    spectralLift_eq_orthogonal_conj hs_eq hU hE (neg_half_lt_strainFromLog z)
  rw [inner_zarembaJaumannRate_kirchhoffFromPK2_eq hF hS_deriv hdet, hE'₀_eq, hC, hS0]
  let Ds := of fun i j ↦ fderiv ℝ sBreve e (Pi.single j 1) i
  have hMsymm : M.IsSymm := by simpa [M] using hE'₀_symm.conjOrthogonal Uᵀ
  have htr := (propeqall2_cauchy_identities (s := sBreve e) hU
    (fun i ↦ Real.exp_pos (2 * z i)) Ds (spectralDividedDiff sBreve e) M hMsymm).2.2
  rw [show U * M * Uᵀ = E'₀ from unitary_conj_cancel_hill hU E'₀] at htr
  have hfd_sum (i : Fin 3) : fderiv ℝ sBreve e (fun r ↦ M r r) i = ∑ j : Fin 3, Ds i j * M j j := by
    rw [show (fun r : Fin 3 ↦ M r r) = ∑ j : Fin 3, M j j • Pi.single j 1 by
      ext k; simp [Pi.single_apply]]; simp [Ds, map_sum, map_smul, mul_comm]
  rw [quadraticKirchhoffRate_def, show ⟪(spectralLiftDerivCLM sBreve U e H).toMatrix, E'₀⟫_ℝ =
      ⟪spectralLiftDerivCLM sBreve U e H, H⟫_ℝ by
    rw [← hH_mat, frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      (spectralLiftDerivCLM sBreve U e H).isSymm_toMatrix.eq, SymmFrobenius.inner_eq_trace_mul],
    inner_spectralLiftDerivCLM sBreve U e H, htr]
  simp [quadraticTauEla1, hH_mat, show Uᵀ * E'₀ * U = M from rfl, hfd_sum, Ds, e,
    Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _)]; ring
/-- Spectral-lift specialization of `cauchyElastic_satisfiesKirchhoffCSP_iff`
(`\eqref{eq2.1}`, `Leblond.tex` L594, L3791, L4205). -/
theorem cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i}) :
    SatisfiesKirchhoffCSP (spectralLift sBreve) ↔
      IsTSTSMPlusPlus (spectralLiftSymm (logKirchhoffAux sBreve)) := by
  have hs_diff := diffAt_strainFromLog_of_contDiffOn hs_c1
  rw [satisfiesKirchhoffCSP_def, isTSTSMPlusPlus_spectralLiftSymm_iff
    (isPermEquivariantOn_logKirchhoffAux hs_eq) (contDiffOn_logKirchhoffAux hs_c1),
    isStronglyVectorMonotoneOn_univ_iff_posDef_symPart
      (fun z ↦ differentiableAt_logKirchhoffAux (hs_diff z))]
  refine ⟨fun hCSP z ↦ ?_, fun hpd F t hF_diff hdet hD_ne ↦ ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain _), fun u hu ↦ ?_⟩
    simp only [star_trivial]; let F₀ := diagonal (stretchFromLog z)
    have hF₀_det : 0 < F₀.det := by
      rw [det_diagonal]; exact Finset.prod_pos fun i _ ↦ stretchFromLog_pos z i
    obtain ⟨F, hF0, hF_deriv, hD_eq, _, _⟩ :=
      exists_curve_with_strainRate_fin3 hF₀_det (isSymm_diagonal u)
    have hD : strainRate (velocityGrad (F 0) (deriv F 0)) = diagonal u :=
      (show deriv F 0 = diagonal u * F₀ from hF_deriv.deriv).symm ▸ hD_eq
    have hpos := hCSP F 0 hF_deriv.differentiableAt (by rwa [hF0]) (by
      rw [hD]; exact fun h0 ↦ hu (funext fun i ↦ by simpa using congrFun (congrFun h0 i) i))
    have hC0 : rightCauchyGreen F₀ = 1 * diagonal (fun i ↦ Real.exp (2 * z i)) * 1ᵀ := by
      rw [rightCauchyGreen_def]; simp [F₀, stretchFromLog_apply, ← Real.exp_add, ← two_mul]
    have hE0 : (greenStVenantSymm F₀).toMatrix = 1 * diagonal (strainFromLog z) * 1ᵀ := by
      change greenStVenant F₀ = _; rw [greenStVenant_def, ← rightCauchyGreen_def, hC0]
      ext i j; by_cases h : i = j <;> simp [strainFromLog_apply, h]
    dsimp only at hpos; rw [inner_zarembaJaumann_kirchhoff_spectralLift hs_eq hs_c1
      ((show deriv F 0 = diagonal u * F₀ from hF_deriv.deriv) ▸ hF_deriv)
      (hF0 ▸ hF₀_det.ne') (Submonoid.one_mem _) (hF0 ▸ hC0) (hF0 ▸ hE0), hD, hF0] at hpos
    let v : Fin 3 → ℝ := fun i ↦ Real.exp (2 * z i) * u i
    have hM_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (F₀ᵀ * diagonal u * F₀) * 1 = diagonal v := by
      ext i j; by_cases h : i = j
      · subst h
        simp only [transpose_one, one_mul, mul_one, F₀, diagonal_transpose, diagonal_mul_diagonal,
          diagonal_apply_eq, stretchFromLog_apply, v]
        rw [mul_right_comm, ← Real.exp_add, ← two_mul]
      · simp [F₀, h]
    rw [hM_eq, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [(Finset.ne_of_mem_erase hj).symm], add_zero,
      show (fun i : Fin 3 ↦ diagonal v i i) = v by ext i; simp,
      quadraticTauEla1_eq_dotProduct_matrixQTauEla1, dotProduct_matrixQTauEla1_eq_symPart,
      ← (eqtausym01_congruence (hs_diff z) v).1, show (fun i ↦ v i / Real.exp (2 * z i)) = u from
        funext fun i ↦ mul_div_cancel_left₀ (u i) (Real.exp_pos _).ne'] at hpos; exact hpos
  · have hF : HasDerivAt F (deriv F t) t := hF_diff.hasDerivAt
    obtain ⟨U, z, hU, hC_decomp, hE_decomp⟩ := exists_rightCauchyGreen_log_decomp hdet.ne'
    dsimp only; rw [inner_zarembaJaumann_kirchhoff_spectralLift hs_eq hs_c1 hF hdet.ne' hU
      hC_decomp hE_decomp]
    let D := strainRate (velocityGrad (F t) (deriv F t)); let M := Uᵀ * ((F t)ᵀ * D * F t) * U
    have hM_ne : M ≠ 0 := fun h0 ↦ hD_ne <| by
      have hFD0 : (F t)ᵀ * D * F t = 0 := by
        simpa [M, h0] using (unitary_conj_cancel_hill hU ((F t)ᵀ * D * F t)).symm
      have hpush := inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate (F t) (deriv F t)
        hdet.ne'
      rw [greenStVenantRate_eq_transpose_mul_strainRate_mul (F t) (deriv F t) hdet.ne',
        hFD0] at hpush; simpa [D] using hpush.symm
    have hQ1_pd := (posDef_symPart_matrixQTauEla1_iff (hs_diff z)).mpr (hpd z)
    let c (i j : Fin 3) : ℝ := (spectralDividedDiff sBreve (strainFromLog z) i j +
      (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
      (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i) * (M i j) ^ 2
    have hc_nn (i : Fin 3) : ∀ j ∈ Finset.univ.erase i, 0 ≤ c i j := fun j hj ↦
      mul_nonneg (kirchhoff_shear_coeff_pos_of_posDef_symPart hs_eq hs_c1 hpd z
        (Finset.ne_of_mem_erase hj).symm).le (sq_nonneg _)
    change 0 < quadraticTauEla1 _ _ _ (fun i ↦ M i i) +
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, c i j
    by_cases hv : (fun i ↦ M i i) = 0
    · obtain ⟨i₀, j₀, hij₀, hMij₀⟩ : ∃ i₀ j₀ : Fin 3, i₀ ≠ j₀ ∧ M i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; apply hM_ne; ext i j
        by_cases hij : i = j <;> [exact hij ▸ congrFun hv i; exact hall i j hij]
      rw [hv, show quadraticTauEla1 _ _ _ 0 = 0 by simp [quadraticTauEla1], zero_add]
      exact (mul_pos (kirchhoff_shear_coeff_pos_of_posDef_symPart hs_eq hs_c1 hpd z hij₀)
        (sq_pos_of_ne_zero hMij₀)).trans_le ((Finset.single_le_sum (hc_nn i₀)
          (Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.univ.erase i, c i j)
          (fun i _ ↦ Finset.sum_nonneg (hc_nn i)) (Finset.mem_univ i₀)))
    · refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg (hc_nn i))
      rw [quadraticTauEla1_eq_dotProduct_matrixQTauEla1, dotProduct_matrixQTauEla1_eq_symPart]
      simpa only [star_trivial] using (posDef_iff_dotProduct_mulVec.mp hQ1_pd).2 hv
/-- Spectral-lift specialization of `cauchyElastic_satisfiesKirchhoffCSP_iff_logB`. -/
theorem cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff_logB
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i}) :
    SatisfiesKirchhoffCSP (spectralLift sBreve) ↔
      IsTSTSMPlusPlus (fun LB ↦ spectralLiftSymm (logKirchhoffAux sBreve) ((1 / 2 : ℝ) • LB)) :=
  (cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff hs_eq hs_c1).trans
    isTSTSMPlusPlus_iff_logB
/-- Spectral-lift specialization of `cauchyElastic_hill_inequality_of_satisfiesKirchhoffCSP`. -/
theorem cauchyElastic_hill_inequality_spectralLift_of_satisfiesKirchhoffCSP
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i})
    (hCSP : SatisfiesKirchhoffCSP (spectralLift sBreve)) :
    IsTSTSMPlus (spectralLiftSymm (logKirchhoffAux sBreve)) ∧
      ∀ ⦃B₁ B₂ : SymmFrobenius (Fin 3)⦄, B₁.toMatrix.PosDef → B₂.toMatrix.PosDef → B₁ ≠ B₂ →
        0 < ⟪spectralLiftSymm (logKirchhoffAux sBreve) ((1 / 2 : ℝ) • cfcLogSymm B₁) -
            spectralLiftSymm (logKirchhoffAux sBreve) ((1 / 2 : ℝ) • cfcLogSymm B₂),
          cfcLogSymm B₁ - cfcLogSymm B₂⟫_ℝ := by
  have hm := ((cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff hs_eq hs_c1).mp
    hCSP).isTSTSMPlus
  exact ⟨hm, isTSTSMPlus_iff_logB.mp hm⟩
/-- **Hill's Kirchhoff CSP Equivalence (`\eqref{eq2.1}`, `Leblond.tex` L594, L3791, L4205)**:
for any `SO(3)`-equivariant $C^1$ PK2 stress response `S₂` on `E > (-1/2) I` (automatically
symmetric on symmetric arguments in dimension `3` by
`eq_spectralLift_of_isSpecialOrthogonalEquivariantOn`), `SatisfiesKirchhoffCSP S₂` holds iff
`Σ̃ (logKirchhoffAux (eigDiag S₂))` satisfies `TSTS-M⁺⁺`. -/
theorem cauchyElastic_satisfiesKirchhoffCSP_iff
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    SatisfiesKirchhoffCSP S₂ ↔
      IsTSTSMPlusPlus (spectralLiftSymm (logKirchhoffAux (eigDiag S₂))) := by
  have hs_eq : IsPermEquivariantOn (eigDiag S₂) (Set.Ioi (-1 / 2 : ℝ)) :=
    isPermEquivariantOn_eigDiag_of_specialOrthogonal hS₂_iso
  have hs_c1 : ContDiffOn ℝ 1 (eigDiag S₂) {x | ∀ i, -1 / 2 < x i} :=
    contDiffOn_pi.mpr fun i ↦ (diagEntryCLM_hill i).contDiff.comp_contDiffOn
      (hS₂_c1.comp diagSymmCLM.contDiff.contDiffOn fun e he ↦ by
        rw [mem_spectralDomain]; change spectrum ℝ (diagonal e) ⊆ _
        rw [_root_.spectrum_diagonal]; rintro x ⟨k, rfl⟩; exact he k)
  have hS₂_on {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0) :
      S₂ (greenStVenant G) = spectralLift (eigDiag S₂) (greenStVenant G) :=
    eq_spectralLift_of_isSpecialOrthogonalEquivariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) hS₂_iso
      (isSymm_greenStVenant G) (greenStVenant_spec_subset_hill hG)
  have hCSP_iff : SatisfiesKirchhoffCSP S₂ ↔ SatisfiesKirchhoffCSP (spectralLift (eigDiag S₂)) := by
    rw [satisfiesKirchhoffCSP_def, satisfiesKirchhoffCSP_def]
    refine forall_congr' fun F ↦ forall_congr' fun t ↦ forall_congr' fun hF ↦
      forall_congr' fun hdet ↦ forall_congr' fun _ ↦ ?_
    have hev_tau : (fun s ↦ kirchhoffFromPK2 (F s) (S₂ (greenStVenant (F s)))) =ᶠ[𝓝 t]
        fun s ↦ kirchhoffFromPK2 (F s) (spectralLift (eigDiag S₂) (greenStVenant (F s))) :=
      ((hasDerivAt_det_eq_det_mul_trace_strainRate_of_hasDerivAt hF.hasDerivAt
        hdet.ne').continuousAt.eventually (lt_mem_nhds hdet)).mono fun s hs ↦
          congrArg (kirchhoffFromPK2 (F s)) (hS₂_on hs.ne')
    have hderiv_eq : deriv (fun s ↦ kirchhoffFromPK2 (F s) (S₂ (greenStVenant (F s)))) t =
        deriv (fun s ↦ kirchhoffFromPK2 (F s)
          (spectralLift (eigDiag S₂) (greenStVenant (F s)))) t := hev_tau.deriv_eq
    dsimp only; rw [hS₂_on hdet.ne', hderiv_eq]
  exact hCSP_iff.trans (cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff hs_eq hs_c1)
/-- **Equation `\eqref{eq2.1}` in terms of `log B = 2 log V` (`Leblond.tex` L594)** for general
`SO(3)`-equivariant $C^1$ PK2 stress `S₂`. -/
theorem cauchyElastic_satisfiesKirchhoffCSP_iff_logB
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    SatisfiesKirchhoffCSP S₂ ↔
      IsTSTSMPlusPlus
        (fun LB ↦ spectralLiftSymm (logKirchhoffAux (eigDiag S₂)) ((1 / 2 : ℝ) • LB)) :=
  (cauchyElastic_satisfiesKirchhoffCSP_iff hS₂_iso hS₂_c1).trans isTSTSMPlusPlus_iff_logB
/-- **Hill's Inequality Corollary (`\eqref{eq3}`, `Leblond.tex` L597–600, L2319, L3792)** for
general `SO(3)`-equivariant $C^1$ PK2 stress `S₂`. -/
theorem cauchyElastic_hill_inequality_of_satisfiesKirchhoffCSP
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))))
    (hCSP : SatisfiesKirchhoffCSP S₂) :
    IsTSTSMPlus (spectralLiftSymm (logKirchhoffAux (eigDiag S₂))) ∧
      ∀ ⦃B₁ B₂ : SymmFrobenius (Fin 3)⦄, B₁.toMatrix.PosDef → B₂.toMatrix.PosDef → B₁ ≠ B₂ →
        0 < ⟪spectralLiftSymm (logKirchhoffAux (eigDiag S₂)) ((1 / 2 : ℝ) • cfcLogSymm B₁) -
            spectralLiftSymm (logKirchhoffAux (eigDiag S₂)) ((1 / 2 : ℝ) • cfcLogSymm B₂),
          cfcLogSymm B₁ - cfcLogSymm B₂⟫_ℝ := by
  have hm := ((cauchyElastic_satisfiesKirchhoffCSP_iff hS₂_iso hS₂_c1).mp hCSP).isTSTSMPlus
  exact ⟨hm, isTSTSMPlus_iff_logB.mp hm⟩
/-- Second Piola–Kirchhoff stress response `S₂(E) = ∇W(E)` on symmetric strain tensors. -/
noncomputable def hyperelasticPK2Stress (W : SymmFrobenius (Fin 3) → ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if hE : E.IsSymm then (gradient W (SymmFrobenius.ofIsSymm E hE)).toMatrix else 0
theorem hyperelasticPK2Stress_def (W : SymmFrobenius (Fin 3) → ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) : hyperelasticPK2Stress W E =
      if hE : E.IsSymm then (gradient W (SymmFrobenius.ofIsSymm E hE)).toMatrix else 0 := rfl
@[simp] theorem hyperelasticPK2Stress_of_isSymm (W : SymmFrobenius (Fin 3) → ℝ)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    hyperelasticPK2Stress W E = (gradient W (SymmFrobenius.ofIsSymm E hE)).toMatrix := by
  simp [hyperelasticPK2Stress_def, hE]
/-- Spatial logarithmic strain energy `\widehat W(H) := W((1/2) (\exp(2 H) - I))` on `Sym(3)`. -/
noncomputable def logStrainEnergySymm (W : SymmFrobenius (Fin 3) → ℝ)
    (H : SymmFrobenius (Fin 3)) : ℝ := W (spectralLiftSymm strainFromLog H)
theorem logStrainEnergySymm_def (W : SymmFrobenius (Fin 3) → ℝ) (H : SymmFrobenius (Fin 3)) :
    logStrainEnergySymm W H = W (spectralLiftSymm strainFromLog H) := rfl
private lemma mem_spectralDomain_conj_diag {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) (z : Fin 3 → ℝ) {A : SymmFrobenius (Fin 3)}
    (hA : A.toMatrix = U * diagonal (strainFromLog z) * Uᵀ) :
    A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)) := by
  rw [mem_spectralDomain, hA, show spectrum ℝ (U * diagonal (strainFromLog z) * Uᵀ) =
      spectrum ℝ (diagonal (strainFromLog z)) by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
        (a := diagonal (strainFromLog z)), _root_.spectrum_diagonal]
  rintro x ⟨i, rfl⟩; exact neg_half_lt_strainFromLog z i
private lemma spectralLiftSymm_strainFromLog_mem (H : SymmFrobenius (Fin 3)) :
    spectralLiftSymm strainFromLog H ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)) := by
  let hH := H.isHermitian_toMatrix
  refine mem_spectralDomain_conj_diag hH.eigenvectorUnitary.prop hH.eigenvalues ?_
  rw [toMatrix_spectralLiftSymm]; refine spectralLift_eq_orthogonal_conj (f := strainFromLog)
    (S := Set.univ) (fun σ z _ ↦ strainFromLog_comp_perm z σ) hH.eigenvectorUnitary.prop ?_
    (fun _ ↦ Set.mem_univ _)
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    hH.spectral_theorem
private lemma differentiable_logStrainEnergySymm {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_diff : ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)), DifferentiableAt ℝ W A) :
    Differentiable ℝ (logStrainEnergySymm W) := fun H ↦
  (hW_diff _ (spectralLiftSymm_strainFromLog_mem H)).comp H
    (((contDiffOn_spectralLiftSymm isOpen_univ convex_univ
      (fun σ z _ ↦ strainFromLog_comp_perm z σ) contDiff_strainFromLog.contDiffOn).differentiableOn
      (by simp) H (Set.subset_univ _)).differentiableAt
      ((isOpen_spectralDomain isOpen_univ).mem_nhds (Set.subset_univ _)))
/-- **Tensor Richter / Hill gradient formula (`Leblond.tex` L605, L2318, L3910)**. -/
theorem gradient_logStrainEnergySymm {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_inv : ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ) (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)), DifferentiableAt ℝ W A)
    (H : SymmFrobenius (Fin 3)) : gradient (logStrainEnergySymm W) H = spectralLiftSymm
      (logKirchhoffAux (fun e i ↦ fderiv ℝ (energyOfStrainEigenvalues W) e (Pi.single i 1))) H := by
  apply SymmFrobenius.toMatrix_injective; rw [
    gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) isOpen_univ (fun Q hQ A _ ↦ by
        have hconj := spectralLift_conj_orthogonal (f := strainFromLog) (S := Set.univ)
          (fun σ z _ ↦ strainFromLog_comp_perm z σ) (specialUnitaryGroup_le_unitaryGroup hQ)
          A.isSymm_toMatrix (fun _ _ ↦ Set.mem_univ _)
        dsimp only [logStrainEnergySymm]; rw [show spectralLiftSymm strainFromLog
            (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ) (A.isSymm_toMatrix.conjOrthogonal Q)) =
            SymmFrobenius.ofIsSymm (Q * (spectralLiftSymm strainFromLog A).toMatrix * Qᵀ)
              ((spectralLiftSymm strainFromLog A).isSymm_toMatrix.conjOrthogonal Q) from
          SymmFrobenius.toMatrix_injective hconj]
        exact hW_inv Q hQ _ (spectralLiftSymm_strainFromLog_mem A))
      (fun A _ ↦ differentiable_logStrainEnergySymm hW_diff A) (Set.subset_univ _),
    toMatrix_spectralLiftSymm]
  congr 1; ext z i
  change fderiv ℝ (fun x ↦ logStrainEnergySymm W (diagSymmCLM x)) z (Pi.single i 1) = _
  rw [show (fun x : Fin 3 → ℝ ↦ logStrainEnergySymm W (diagSymmCLM x)) =
      logEnergyAux (energyOfStrainEigenvalues W) from funext fun x ↦ by
    dsimp only [logStrainEnergySymm]; rw [logEnergyAux_def, energyOfStrainEigenvalues_def]
    congr 1; exact SymmFrobenius.toMatrix_injective (spectralLift_diagonal (S := Set.univ)
      (fun σ z _ ↦ strainFromLog_comp_perm z σ) (fun _ ↦ Set.mem_univ _))]
  exact fderiv_logEnergyAux_eq_logKirchhoffAux
    ((hW_diff _ (mem_spectralDomain_conj_diag (Submonoid.one_mem _) z
      (A := diagSymmCLM (strainFromLog z)) (by simp [diagSymmCLM]))).comp (strainFromLog z)
      diagSymmCLM.differentiableAt) i
private lemma diffAt_of_contDiffOn_strain {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_c2 : ContDiffOn ℝ 2 W (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)), DifferentiableAt ℝ W A :=
  fun A hA ↦ (hW_c2.differentiableOn (by simp) A hA).differentiableAt
    ((isOpen_spectralDomain isOpen_Ioi).mem_nhds hA)
/-- **Hyperelastic Hill Kirchhoff CSP Equivalence (`\eqref{eq2.1}`, L2317–2320, L3972)**. -/
theorem hyperelastic_satisfiesKirchhoffCSP_iff {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_inv : ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ) (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_c2 : ContDiffOn ℝ 2 W (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    let sBreve := fun (e : Fin 3 → ℝ) (i : Fin 3) ↦
      fderiv ℝ (energyOfStrainEigenvalues W) e (Pi.single i 1)
    (SatisfiesKirchhoffCSP (hyperelasticPK2Stress W) ↔
      IsTSTSMPlusPlus (spectralLiftSymm (logKirchhoffAux sBreve))) ∧
    (SatisfiesKirchhoffCSP (hyperelasticPK2Stress W) ↔
      IsTSTSMPlusPlus (gradient (logStrainEnergySymm W))) := by
  intro sBreve; have hW_diff := diffAt_of_contDiffOn_strain hW_c2
  have hw_c2 : ContDiffOn ℝ 2 (energyOfStrainEigenvalues W) {x | ∀ i, -1 / 2 < x i} :=
    hW_c2.comp diagSymmCLM.contDiff.contDiffOn fun e he ↦ by
      rw [mem_spectralDomain]; change spectrum ℝ (diagonal e) ⊆ _
      rw [_root_.spectrum_diagonal]; rintro x ⟨k, rfl⟩; exact he k
  have hperm_conj (τ : Equiv.Perm (Fin 3)) (y : Fin 3 → ℝ) :
      diagonal (y ∘ ⇑τ) = (τ.permMatrix ℝ) * diagonal y * (τ.permMatrix ℝ)ᵀ := by
    ext a b; by_cases hab : a = b <;> simp [Matrix.mul_apply, PEquiv.toMatrix_apply,
      Equiv.symm_apply_eq, (Equiv.injective τ).eq_iff, hab]
  have hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)) := fun σ d hd ↦ by
    have hQ_orth : (σ.permMatrix ℝ : Matrix (Fin 3) (Fin 3) ℝ) ∈ orthogonalGroup (Fin 3) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
        permMatrix_one]
    have h1 := pk2Stress_eq_spectralLift_partial isOpen_Ioi hW_inv hW_diff
      (isSymm_diagonal (d ∘ ⇑σ)) (Submonoid.one_mem _) (fun i ↦ hd (σ i)) (by simp)
    have h2 := pk2Stress_eq_spectralLift_partial isOpen_Ioi hW_inv hW_diff
      (isSymm_diagonal (d ∘ ⇑σ)) hQ_orth hd (hperm_conj σ d)
    rw [← sum_rankOneOuter_eigenvectors_eq, transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
    rw [← sum_rankOneOuter_eigenvectors_eq, ← hperm_conj σ (sBreve d)] at h2
    ext i; have h := congrFun (congrFun (h1.symm.trans h2) i) i
    simp only [diagonal_apply_eq] at h; exact h
  have hS_eq {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0) :
      hyperelasticPK2Stress W (greenStVenant G) = spectralLift sBreve (greenStVenant G) := by
    obtain ⟨U, z, hU, _, hE_sp⟩ := exists_rightCauchyGreen_log_decomp hG
    simp only [hyperelasticPK2Stress, isSymm_greenStVenant G, ↓reduceDIte]
    exact gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) isOpen_Ioi hW_inv hW_diff
      (mem_spectralDomain_conj_diag hU z hE_sp)
  have hCSP_iff : SatisfiesKirchhoffCSP (hyperelasticPK2Stress W) ↔
      SatisfiesKirchhoffCSP (spectralLift sBreve) := by
    rw [satisfiesKirchhoffCSP_def, satisfiesKirchhoffCSP_def]
    refine forall_congr' fun F ↦ forall_congr' fun t ↦ forall_congr' fun hF ↦
      forall_congr' fun hdet ↦ forall_congr' fun _ ↦ ?_
    have hev_tau : (fun s ↦ kirchhoffFromPK2 (F s) (hyperelasticPK2Stress W (greenStVenant (F s))))
        =ᶠ[𝓝 t] fun s ↦ kirchhoffFromPK2 (F s) (spectralLift sBreve (greenStVenant (F s))) :=
      ((hasDerivAt_det_eq_det_mul_trace_strainRate_of_hasDerivAt hF.hasDerivAt
        hdet.ne').continuousAt.eventually (lt_mem_nhds hdet)).mono fun s hs ↦
          congrArg (kirchhoffFromPK2 (F s)) (hS_eq hs.ne')
    have hderiv_eq : deriv (fun s ↦ kirchhoffFromPK2 (F s)
        (hyperelasticPK2Stress W (greenStVenant (F s)))) t = deriv (fun s ↦ kirchhoffFromPK2 (F s)
          (spectralLift sBreve (greenStVenant (F s)))) t := hev_tau.deriv_eq
    dsimp only; rw [hS_eq hdet.ne', hderiv_eq]
  have h1 := hCSP_iff.trans
    (cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff hs_eq (contDiffOn_gradStrain hw_c2))
  exact ⟨h1, by rwa [funext (gradient_logStrainEnergySymm hW_inv hW_diff)]⟩
/-- **Hyperelastic Strict Convexity of `\widehat W` & Hill's Inequality (`Leblond.tex` L2317)**. -/
theorem hyperelastic_strictConvexOn_and_hill_inequality_of_satisfiesKirchhoffCSP
    {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_inv : ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ) (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_c2 : ContDiffOn ℝ 2 W (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))))
    (hCSP : SatisfiesKirchhoffCSP (hyperelasticPK2Stress W)) :
    StrictConvexOn ℝ Set.univ (logStrainEnergySymm W) ∧
      IsTSTSMPlus (gradient (logStrainEnergySymm W)) := by
  have hf_diff := differentiable_logStrainEnergySymm (diffAt_of_contDiffOn_strain hW_c2)
  have hm := ((hyperelastic_satisfiesKirchhoffCSP_iff hW_inv hW_c2).2.mp hCSP).isTSTSMPlus
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, hm⟩
  let φ : ℝ → ℝ := fun t ↦ logStrainEnergySymm W (x + t • (y - x))
  have hφ_deriv (t : ℝ) :
      HasDerivAt φ ⟪gradient (logStrainEnergySymm W) (x + t • (y - x)), y - x⟫_ℝ t := by
    simpa only [φ, Function.comp_def, inner_gradient_left] using
      (hf_diff (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const (y - x)))
  have hφ'_mono : StrictMonoOn (deriv φ) (interior (Set.univ : Set ℝ)) := fun t₁ _ t₂ _ ht ↦ by
    rw [(hφ_deriv t₁).deriv, (hφ_deriv t₂).deriv]
    have hz_sub : (x + t₂ • (y - x)) - (x + t₁ • (y - x)) = (t₂ - t₁) • (y - x) := by module
    have hpos := isTSTSMPlus_iff_forall_symm.mp hm (H₁ := x + t₂ • (y - x))
      (H₂ := x + t₁ • (y - x)) fun h0 ↦ sub_ne_zero.mpr hxy.symm
        ((smul_eq_zero.mp (hz_sub.symm.trans (sub_eq_zero.mpr h0))).resolve_left
          (sub_pos.mpr ht).ne')
    rw [hz_sub, inner_smul_right, inner_sub_left] at hpos; nlinarith [sub_pos.mpr ht]
  have hb_pt : φ (a • (0 : ℝ) + b • (1 : ℝ)) = logStrainEnergySymm W (a • x + b • y) := by
    simp only [φ, smul_eq_mul, mul_zero, zero_add, mul_one]; congr 1
    rw [show a = 1 - b by linarith]; module
  simpa only [hb_pt, show φ 0 = logStrainEnergySymm W x by simp [φ],
    show φ 1 = logStrainEnergySymm W y by simp [φ]] using
    (hφ'_mono.strictConvexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn).2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab

end Papers.arxiv_2409_01811
