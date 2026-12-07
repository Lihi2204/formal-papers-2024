module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.Defs
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.FundamentalMatrix

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spectral Comparisons and SLEM Speedup

Formalization of Section 3.2 of Choi–Hird–Wang (`arXiv:2411.08295`), establishing the eigentime
identity, similarity invariance of spectral quantities and Kemeny's constant under involution
conjugation, eigenvalue and SLEM speedup for the permuted mixture $\overline{P}_\alpha(Q)$,
positive-semidefinite lower bounds, and optimality of $\alpha = 1/2$. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.l2Inner_sub_right`,
  `Papers.arxiv_2411_08295.l2Inner_add_right`,
  `Papers.arxiv_2411_08295.l2Inner_smul_right`,
  `Papers.arxiv_2411_08295.isStochasticMatrix_conj`:
  auxiliary $\ell^2(\pi)$ inner-product and stochastic conjugation lemmas.
* `Papers.arxiv_2411_08295.kemenyConstant_eq_sum_inv_one_sub_meanZeroEigenvalues`:
  eigentime identity $t_{\mathrm{av}}(P) = \sum_{i=2}^n (1 - \lambda_i(P))^{-1}$.
* `Papers.arxiv_2411_08295.charpoly_conj_eq`,
  `Papers.arxiv_2411_08295.rightRelaxationTime_conj_eq`,
  `Papers.arxiv_2411_08295.kemenyConstant_conj_eq`: Proposition 3.4 (`prop:similar`).
* `Papers.arxiv_2411_08295.secondEigenvalue_piQMix_le`,
  `Papers.arxiv_2411_08295.secondEigenvalue_piQMix_eq_iff`,
  `Papers.arxiv_2411_08295.minEigenvalue_le_minEigenvalue_piQMix`,
  `Papers.arxiv_2411_08295.minEigenvalue_piQMix_eq_iff`,
  `Papers.arxiv_2411_08295.secondEigenvalueAbs_piQMix_le`,
  `Papers.arxiv_2411_08295.max_mul_secondEigenvalue_le_piQMix`:
  Proposition 3.5 (`prop:spectralspeedup`).
* `Papers.arxiv_2411_08295.isLeast_secondEigenvalueAbs_piQMix`,
  `Papers.arxiv_2411_08295.isLeast_secondEigenvalue_piQMix`:
  Corollary 3.2 (`cor:optimal1/22`).

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 3.2: `rightRelaxationTime`, `minEigenvalue`, `avgHittingTime`, eigentime identity.
* Proposition 3.4 (`prop:similar`): similarity of $Q P Q$ and $P$.
* Proposition 3.5 (`prop:spectralspeedup`): eigenvalue and SLEM speedup for
  $\overline{P}_\alpha(Q)$.
* Corollary 3.2 (`cor:optimal1/22`): optimality of $\alpha = 1/2$ for SLEM and $\lambda_2$.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section AuxiliaryAlgebra

variable {S : Type*}

lemma symmetrizedMarkov_add (π : S → ℝ) (A B : Matrix S S ℝ) :
    symmetrizedMarkov (A + B) π = symmetrizedMarkov A π + symmetrizedMarkov B π := by
  ext x y; simp [symmetrizedMarkov_apply]; ring

lemma symmetrizedMarkov_sub (π : S → ℝ) (A B : Matrix S S ℝ) :
    symmetrizedMarkov (A - B) π = symmetrizedMarkov A π - symmetrizedMarkov B π := by
  ext x y; simp [symmetrizedMarkov_apply]; ring

lemma symmetrizedMarkov_one [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    symmetrizedMarkov (1 : Matrix S S ℝ) π = 1 := by
  ext x y
  rw [symmetrizedMarkov_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [mul_one, div_self (Real.sqrt_pos.mpr (hπ x)).ne']
  · simp

variable [Fintype S]

lemma l2Inner_sub_right (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ - g₂) = l2Inner π f g₁ - l2Inner π f g₂ := by
  simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma l2Inner_add_right (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ + g₂) = l2Inner π f g₁ + l2Inner π f g₂ := by
  simp only [l2Inner_def, Pi.add_apply, mul_add, sum_add_distrib]

lemma l2Inner_smul_right (π : S → ℝ) (c : ℝ) (f g : S → ℝ) :
    l2Inner π f (c • g) = c * l2Inner π f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

lemma l2Inner_self_pos_of_ne_zero {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {f : S → ℝ} (hf : f ≠ 0) : 0 < l2Inner π f f := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
  rw [l2Inner_def]
  exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
    (single_le_sum (fun x _ ↦ mul_nonneg (hπ x).le (mul_self_nonneg (f x))) (mem_univ x₀))

lemma symmetrizedMarkov_stationaryProj_mulVec_meanZero {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) {v : EuclideanSpace ℝ S} (hv : v ∈ meanZeroSubmodule π) :
    symmetrizedMarkov (stationaryProj π) π *ᵥ ⇑v = 0 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, symmetrizedMarkov_apply, stationaryProj_apply,
    Pi.zero_apply]
  have hterm : ∀ y : S, √(π x) * π y / √(π y) * v y = √(π x) * (√(π y) * v y) := fun y ↦ by
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
    field_simp [hsy]
    rw [Real.sq_sqrt (hπ y).le]
  simp_rw [hterm, ← mul_sum]
  rw [(mem_meanZeroSubmodule_iff_sum).mp hv, mul_zero]

lemma symmetrizedMarkov_stationaryProj_mulVec_sqrt {π : S → ℝ}
    (hπ : FullSupportProbDist π) :
    symmetrizedMarkov (stationaryProj π) π *ᵥ (fun x ↦ √(π x)) = fun x ↦ √(π x) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, symmetrizedMarkov_apply, stationaryProj_apply]
  have hterm : ∀ y : S, √(π x) * π y / √(π y) * √(π y) = √(π x) * π y := fun y ↦ by
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
    field_simp [hsy]
  simp_rw [hterm, ← mul_sum, hπ.sum_eq_one, mul_one]

lemma symmetrizedMarkov_mul {π : S → ℝ} (hπ : ∀ x, 0 < π x) (A B : Matrix S S ℝ) :
    symmetrizedMarkov (A * B) π = symmetrizedMarkov A π * symmetrizedMarkov B π := by
  classical
  have hne : ∀ x : S, √(π x) ≠ 0 := fun x ↦ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hinv : Matrix.diagonal (fun x ↦ (√(π x))⁻¹) * Matrix.diagonal (fun x ↦ √(π x)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := ℝ)]
    congr 1; ext x; exact inv_mul_cancel₀ (hne x)
  rw [symmetrizedMarkov_eq_diagonal_mul_diagonal, symmetrizedMarkov_eq_diagonal_mul_diagonal,
    symmetrizedMarkov_eq_diagonal_mul_diagonal]
  calc Matrix.diagonal (fun x ↦ √(π x)) * (A * B) * Matrix.diagonal (fun x ↦ (√(π x))⁻¹)
      = Matrix.diagonal (fun x ↦ √(π x)) * A * 1 * B *
          Matrix.diagonal (fun x ↦ (√(π x))⁻¹) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = Matrix.diagonal (fun x ↦ √(π x)) * A *
          (Matrix.diagonal (fun x ↦ (√(π x))⁻¹) * Matrix.diagonal (fun x ↦ √(π x))) *
          B * Matrix.diagonal (fun x ↦ (√(π x))⁻¹) := by rw [hinv]
    _ = (Matrix.diagonal (fun x ↦ √(π x)) * A * Matrix.diagonal (fun x ↦ (√(π x))⁻¹)) *
          (Matrix.diagonal (fun x ↦ √(π x)) * B * Matrix.diagonal (fun x ↦ (√(π x))⁻¹)) := by
        simp only [Matrix.mul_assoc]

lemma l2Inner_piQMix_mulVec (π : S → ℝ) (α : ℝ) (Q P : Matrix S S ℝ) (f : S → ℝ) :
    l2Inner π f (piQMix α Q P *ᵥ f) =
      α * l2Inner π f (P *ᵥ f) + (1 - α) * l2Inner π f ((Q * P * Q) *ᵥ f) := by
  rw [piQMix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    l2Inner_add_right, l2Inner_smul_right, l2Inner_smul_right]

lemma isStochasticMatrix_conj {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQst : IsStochasticMatrix Q) :
    IsStochasticMatrix (Q * P * Q) :=
  IsStochasticMatrix.mul (IsStochasticMatrix.mul hQst hP) hQst

lemma isStochasticMatrix_piQMix {P Q : Matrix S S ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hP : IsStochasticMatrix P) (hQst : IsStochasticMatrix Q) :
    IsStochasticMatrix (piQMix α Q P) := by
  rw [piQMix_def]
  exact isStochasticMatrix_convex hα0 hα1 hP (isStochasticMatrix_conj hP hQst)

variable [DecidableEq S]

lemma IsIsometricInvolution.mul_self {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : IsIsometricInvolution π Q) : Q * Q = 1 :=
  ((isIsometricInvolution_iff π Q).mp hQ).1

lemma IsIsometricInvolution.weightedAdjoint_eq {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : IsIsometricInvolution π Q) : weightedAdjoint π Q = Q :=
  ((isIsometricInvolution_iff π Q).mp hQ).2

lemma isReversibleMeasure_of_isIsometricInvolution {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) :
    IsReversibleMeasure Q π :=
  (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos Q).mpr hQ.weightedAdjoint_eq

lemma isReversibleMeasure_conj {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) :
    IsReversibleMeasure (Q * P * Q) π := by
  rw [isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos]
  rw [weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero,
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hrev,
    hQ.weightedAdjoint_eq, Matrix.mul_assoc]

lemma isReversibleMeasure_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (α : ℝ) :
    IsReversibleMeasure (piQMix α Q P) π := by
  have hQPQ := isReversibleMeasure_conj hπ hrev hQ
  intro x y
  simp only [piQMix_apply]
  have h1 := hrev x y
  have h2 := hQPQ x y
  calc π x * (α * P x y + (1 - α) * (Q * P * Q) x y)
      = α * (π x * P x y) + (1 - α) * (π x * (Q * P * Q) x y) := by ring
    _ = α * (π y * P y x) + (1 - α) * (π y * (Q * P * Q) y x) := by rw [h1, h2]
    _ = π y * (α * P y x + (1 - α) * (Q * P * Q) y x) := by ring

lemma conj_conj_eq {Q M : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    Q * (Q * M * Q) * Q = M := by
  calc Q * (Q * M * Q) * Q = (Q * Q) * M * (Q * Q) := by simp [Matrix.mul_assoc]
    _ = M := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]

lemma conj_stationaryProj_eq {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    Q * stationaryProj π * Q = stationaryProj π := by
  have hQstat : IsStationaryMeasure Q π :=
    (isReversibleMeasure_of_isIsometricInvolution hπ hQ).isStationaryMeasure hQst
  have h1 : Q * stationaryProj π = stationaryProj π := by
    ext x y
    simp only [Matrix.mul_apply, stationaryProj_apply, ← sum_mul, hQst.row_sum x, one_mul]
  rw [h1]
  ext x y
  simp only [Matrix.mul_apply, stationaryProj_apply]
  rw [isStationaryMeasure_iff] at hQstat
  simpa [Matrix.vecMul, dotProduct] using congrFun hQstat y

lemma spectral_inner_expansion {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : FullSupportProbDist π) {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    let w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩
    let b := meanZeroEigenvectorBasis hP hrev hπ.pos
    l2Inner π f f = (∑ j, ⟪b j, w⟫ ^ 2) ∧
      l2Inner π f (P *ᵥ f) =
        ∑ j, meanZeroEigenvalues hP hrev hπ.pos j * ⟪b j, w⟫ ^ 2 := by
  intro w b
  have hnorm : l2Inner π f f = ∑ j, ⟪b j, w⟫ ^ 2 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg f f, real_inner_self_eq_norm_sq,
      show ‖(WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S)‖ = ‖w‖ from rfl,
      ← b.sum_sq_norm_inner_right w]
    exact sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hact : (symmetrizedMarkov P π).toEuclideanLin (w : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P *ᵥ f) x) := by
    ext x
    simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply,
      mul_sum, w]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
      field_simp [hsy]
  let T := symmetrizedMarkovRestrict hP hrev hπ.pos
  have hTw : l2Inner π f (P *ᵥ f) = ⟪w, T w⟫ := by
    rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg f (P *ᵥ f), ← hact]; rfl
  refine ⟨hnorm, ?_⟩
  rw [hTw, ← b.sum_inner_mul_inner w (T w)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ.pos) (b j) w,
    apply_meanZeroEigenvectorBasis hP hrev hπ.pos j]
  change ⟪(w : EuclideanSpace ℝ S), (b j : EuclideanSpace ℝ S)⟫ *
      ⟪meanZeroEigenvalues hP hrev hπ.pos j • (b j : EuclideanSpace ℝ S),
        (w : EuclideanSpace ℝ S)⟫ =
    meanZeroEigenvalues hP hrev hπ.pos j *
      ⟪(b j : EuclideanSpace ℝ S), (w : EuclideanSpace ℝ S)⟫ ^ 2
  rw [real_inner_smul_left, real_inner_comm (w : EuclideanSpace ℝ S)]
  ring

lemma exists_unit_meanZero_eigenvector_of_idx {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : FullSupportProbDist π) (j₀ : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    ∃ f : S → ℝ, f ≠ 0 ∧ l2Inner π f (fun _ ↦ 1) = 0 ∧ l2Inner π f f = 1 ∧
      P *ᵥ f = meanZeroEigenvalues hP hrev hπ.pos j₀ • f := by
  set u : EuclideanSpace ℝ S :=
    (meanZeroEigenvectorBasis hP hrev hπ.pos j₀ : EuclideanSpace ℝ S)
  let f : S → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : S) : √(π x) * f x = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ.pos x)).ne'
  have hlp : (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u := by
    ext x; exact hmul x
  have hmean : l2Inner π f (fun _ ↦ 1) = 0 :=
    (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mp
      (hlp ▸ (meanZeroEigenvectorBasis hP hrev hπ.pos j₀).2)
  have hnorm : l2Inner π f f = 1 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg f f, hlp, real_inner_self_eq_norm_sq,
      show ‖u‖ = 1 from (meanZeroEigenvectorBasis hP hrev hπ.pos).orthonormal.norm_eq_one j₀,
      one_pow]
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0] at hnorm; simp [l2Inner_def] at hnorm
  have heig : P *ᵥ f = meanZeroEigenvalues hP hrev hπ.pos j₀ • f := by
    rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ.pos, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ.pos j₀
  exact ⟨f, hf_ne, hmean, hnorm, heig⟩

private lemma mulVec_eq_smul_of_meanZero_basis_eq {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : FullSupportProbDist π) {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) {r : ℝ}
    (hcoef : ∀ j, (meanZeroEigenvalues hP hrev hπ.pos j - r) *
      ⟪meanZeroEigenvectorBasis hP hrev hπ.pos j,
        (⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
          (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩ : meanZeroSubmodule π)⟫ = 0) :
    P *ᵥ f = r • f := by
  let w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
    (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩
  let b := meanZeroEigenvectorBasis hP hrev hπ.pos
  let T := symmetrizedMarkovRestrict hP hrev hπ.pos
  have hTw : T w = r • w := by
    apply b.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ.pos) (b j) w,
      apply_meanZeroEigenvectorBasis hP hrev hπ.pos j, real_inner_smul_left]
    linarith [hcoef j]
  rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ.pos]
  have hcoe := congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ S)) hTw
  ext x
  have hx := congrArg (fun u : EuclideanSpace ℝ S ↦ u x) hcoe
  simpa [T, w, coe_symmetrizedMarkovRestrict_apply, toLpLin_apply] using hx

lemma meanZero_rayleigh_le_secondEigenvalue [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π f (P *ᵥ f) ≤ P.secondEigenvalue * l2Inner π f f := by
  obtain ⟨hnorm, hPf⟩ := spectral_inner_expansion hP hrev hπ hf
  rw [hnorm, hPf, mul_sum,
    secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos]
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_sup' _ (mem_univ j)) (sq_nonneg _)

end AuxiliaryAlgebra

/-! ### 1. Spectral definitions and eigentime identity (Section 3.2) -/

section SpectralDefinitions

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Right relaxation time $t_{\mathrm{rel}}(P) = 1 / \gamma(P) = 1 / (1 - \lambda_2(P))$. -/
noncomputable def rightRelaxationTime (P : Matrix S S ℝ) : ℝ :=
  1 / P.spectralGap

lemma rightRelaxationTime_def (P : Matrix S S ℝ) :
    rightRelaxationTime P = 1 / P.spectralGap := by rfl

/-- Smallest real eigenvalue $\lambda_n(P) = \inf \{r \in \mathbb{R} \mid p_P(r) = 0\}$. -/
noncomputable def minEigenvalue (P : Matrix S S ℝ) : ℝ :=
  sInf {r : ℝ | P.charpoly.IsRoot r}

lemma minEigenvalue_def (P : Matrix S S ℝ) :
    minEigenvalue P = sInf {r : ℝ | P.charpoly.IsRoot r} := by rfl

/-- On a nontrivial finite state space, the smallest eigenvalue $\lambda_n(P)$ of a reversible
row-stochastic matrix equals the minimum of `meanZeroEigenvalues`. -/
theorem minEigenvalue_eq_inf'_meanZeroEigenvalues [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π) :
    minEigenvalue P =
      univ.inf' (meanZeroFin_nonempty hπ.isProbDist) (meanZeroEigenvalues hP hrev hπ.pos) := by
  set m := univ.inf' (meanZeroFin_nonempty hπ.isProbDist) (meanZeroEigenvalues hP hrev hπ.pos)
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_inf' (meanZeroFin_nonempty hπ.isProbDist)
    (meanZeroEigenvalues hP hrev hπ.pos)
  have hm : m = meanZeroEigenvalues hP hrev hπ.pos j₀ := hj₀
  have hcp := charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos
  have hmem : m ∈ {r : ℝ | P.charpoly.IsRoot r} := by
    change P.charpoly.IsRoot m
    rw [hm, ← mem_spectrum_iff_isRoot_charpoly]
    exact meanZeroEigenvalues_mem_spectrum_real hP hrev hπ.isProbDist hπ.pos j₀
  have hlb : ∀ r ∈ {r : ℝ | P.charpoly.IsRoot r}, m ≤ r := by
    intro r hr
    change P.charpoly.IsRoot r at hr
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod] at hr
    rcases mul_eq_zero.mp hr with h1 | hprod
    · have hr1 : r = 1 := sub_eq_zero.mp h1
      rw [hr1, hm]
      exact (abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ.isProbDist hπ.pos j₀)).2
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      rw [hj]
      exact inf'_le _ (mem_univ j)
  rw [minEigenvalue_def]
  exact le_antisymm (csInf_le ⟨m, hlb⟩ hmem) (le_csInf ⟨m, hmem⟩ hlb)

/-- SLEM characterization (Equation \eqref{def:SLEMP}): for a reversible row-stochastic matrix
on a nontrivial state space, $\mathrm{SLEM}(P) = \max\{\lambda_2(P), |\lambda_n(P)|\}$. -/
theorem secondEigenvalueAbs_eq_max_secondEigenvalue_abs_minEigenvalue [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π) :
    P.secondEigenvalueAbs = max P.secondEigenvalue |minEigenvalue P| := by
  rw [secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos,
    secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos,
    minEigenvalue_eq_inf'_meanZeroEigenvalues hP hrev hπ]
  set lam := meanZeroEigenvalues hP hrev hπ.pos
  set hne := meanZeroFin_nonempty hπ.isProbDist
  apply le_antisymm
  · rw [sup'_le_iff]
    intro j _
    rcases le_total 0 (lam j) with hj | hj
    · rw [abs_of_nonneg hj]
      exact le_max_of_le_left (le_sup' lam (mem_univ j))
    · rw [abs_of_nonpos hj]
      have hle : univ.inf' hne lam ≤ lam j := inf'_le lam (mem_univ j)
      exact le_max_of_le_right (by linarith [neg_le_abs (univ.inf' hne lam)])
  · apply max_le
    · obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' hne lam
      rw [hj₀]
      exact (le_abs_self (lam j₀)).trans (le_sup' (fun j ↦ |lam j|) (mem_univ j₀))
    · obtain ⟨j₁, _, hj₁⟩ := exists_mem_eq_inf' hne lam
      rw [hj₁]
      exact le_sup' (fun j ↦ |lam j|) (mem_univ j₁)

/-- Average hitting time $t_{\mathrm{av}}(P) = \sum_{x, y} \pi(x) \pi(y) \mathbb{E}_x(\tau_y)$
for a row-stochastic matrix $P$ and stationary distribution $\pi$. -/
noncomputable def avgHittingTime (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  let _ := Classical.propDecidable (IsStochasticMatrix P)
  if hP : IsStochasticMatrix P then
    let _ : MeasurableSpace S := ⊤
    let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
    ∑ x : S, ∑ y : S, π x * π y * (κ.meanHittingTime x y).toReal
  else 0

lemma avgHittingTime_def (π : S → ℝ) (P : Matrix S S ℝ) :
    avgHittingTime π P =
      let _ := Classical.propDecidable (IsStochasticMatrix P)
      if hP : IsStochasticMatrix P then
        let _ : MeasurableSpace S := ⊤
        let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
        ∑ x : S, ∑ y : S, π x * π y * (κ.meanHittingTime x y).toReal
      else 0 := by rfl

/-- For an irreducible row-stochastic matrix $P$ with stationary distribution $\pi$, the average
hitting time $t_{\mathrm{av}}(P)$ coincides with Kemeny's constant `hUni.kemenyConstant`. -/
theorem avgHittingTime_eq_kemenyConstant {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hIrr : P.IsIrreducible) :
    let _ : Nonempty S := hπ.nonempty
    avgHittingTime π P = (hIrr.isUnichain hP).kemenyConstant := by
  have _ : Nonempty S := hπ.nonempty
  set hUni : P.IsUnichain := hIrr.isUnichain hP
  have hπeq : π = hUni.stationary := hUni.eq_stationary hπ hstat
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  dsimp only
  rw [avgHittingTime_def]
  split_ifs
  have hrow : ∀ x : S,
      ∑ y : S, π x * π y *
        ((Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).meanHittingTime
          x y).toReal = π x * hUni.kemenyConstant := by
    intro x
    have hk := hUni.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible hIrr x
    dsimp only at hk
    calc ∑ y : S, π x * π y *
            ((Matrix.rowStochastic.toKernel
              (IsStochasticMatrix.toRowStochastic hP)).meanHittingTime x y).toReal
        = π x * ∑ y : S,
            ((Matrix.rowStochastic.toKernel
              (IsStochasticMatrix.toRowStochastic hP)).meanHittingTime x y).toReal *
              hUni.stationary y := by
          rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_; rw [hπeq]; ring
      _ = π x * hUni.kemenyConstant := by rw [hk]
  simp_rw [hrow, ← sum_mul, hπ.sum_eq_one, one_mul]

/-- Eigentime identity: for a reversible unichain Markov chain $P$ with full-support stationary
distribution $\pi$, Kemeny's constant equals $\sum_{j} (1 - \lambda_j(P))^{-1}$ over the
mean-zero eigenvalues of $P$. -/
theorem kemenyConstant_eq_sum_inv_one_sub_meanZeroEigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : FullSupportProbDist π) (hUni : P.IsUnichain) :
    hUni.kemenyConstant =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j) := by
  have hπeq : hUni.stationary = π :=
    (hUni.eq_stationary hπ.isProbDist (hrev.isStationaryMeasure hP)).symm
  have hstatMat : hUni.stationaryMatrix = stationaryProj π := by
    ext x y; simp [IsUnichain.stationaryMatrix_apply, stationaryProj_apply, hπeq]
  set D : Matrix S S ℝ := hUni.deviationMatrix
  set SD : Matrix S S ℝ := symmetrizedMarkov D π
  have hSD_trace : SD.trace = hUni.kemenyConstant := by
    rw [IsUnichain.kemenyConstant_def]
    have hne : ∀ x : S, √(π x) ≠ 0 := fun x ↦ (Real.sqrt_pos.mpr (hπ.pos x)).ne'
    have hinv : Matrix.diagonal (fun x ↦ (√(π x))⁻¹) * Matrix.diagonal (fun x ↦ √(π x)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := ℝ)]
      congr 1; ext x; exact inv_mul_cancel₀ (hne x)
    calc SD.trace
        = (Matrix.diagonal (fun x ↦ √(π x)) * D * Matrix.diagonal (fun x ↦ (√(π x))⁻¹)).trace := by
          dsimp only [SD]; rw [symmetrizedMarkov_eq_diagonal_mul_diagonal]
      _ = (Matrix.diagonal (fun x ↦ (√(π x))⁻¹) *
            (Matrix.diagonal (fun x ↦ √(π x)) * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Matrix.diagonal (fun x ↦ (√(π x))⁻¹) * Matrix.diagonal (fun x ↦ √(π x))) * D).trace :=
          by simp only [Matrix.mul_assoc]
      _ = D.trace := by rw [hinv, Matrix.one_mul]
  have hSD_sqrt : SD.toEuclideanLin (sqrtVec π) = 0 := by
    have hD1 : D *ᵥ (fun _ : S ↦ (1 : ℝ)) = 0 := hUni.deviationMatrix_mulVec_one
    ext x
    simp only [toLpLin_apply, SD, Matrix.mulVec, dotProduct, symmetrizedMarkov_apply,
      sqrtVec_apply, PiLp.zero_apply]
    have hterm : ∀ y : S, √(π x) * D x y / √(π y) * √(π y) = √(π x) * D x y := fun y ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
      field_simp [hsy]
    simp_rw [hterm, ← mul_sum]
    have hx := congrFun hD1 x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hx
    rw [hx, mul_zero]
  have hSD_mul : SD * (1 - symmetrizedMarkov P π) =
      1 - symmetrizedMarkov (stationaryProj π) π := by
    rw [← symmetrizedMarkov_one hπ.pos, ← symmetrizedMarkov_sub, ← symmetrizedMarkov_mul hπ.pos,
      hUni.deviationMatrix_mul_one_sub, hstatMat, symmetrizedMarkov_sub,
      symmetrizedMarkov_one hπ.pos]
  let b := meanZeroEigenvectorBasis hP hrev hπ.pos
  have hSD_basis : ∀ j, SD.toEuclideanLin (b j : EuclideanSpace ℝ S) =
      (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) • (b j : EuclideanSpace ℝ S) := by
    intro j
    set lam := meanZeroEigenvalues hP hrev hπ.pos j
    have hmul := congrArg (fun M : Matrix S S ℝ ↦ M *ᵥ ⇑(b j : EuclideanSpace ℝ S)) hSD_mul
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      mulVec_meanZeroEigenvectorBasis hP hrev hπ.pos j,
      show ⇑(b j : EuclideanSpace ℝ S) - lam • ⇑(b j : EuclideanSpace ℝ S) =
        (1 - lam) • ⇑(b j : EuclideanSpace ℝ S) by ext x; simp; ring,
      Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      symmetrizedMarkov_stationaryProj_mulVec_meanZero hπ.pos (b j).2, sub_zero] at hmul
    have hne0 : 1 - lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hmul
      have hnorm : ‖(b j : EuclideanSpace ℝ S)‖ = 1 := b.orthonormal.norm_eq_one j
      have hzero : (b j : EuclideanSpace ℝ S) = 0 := by ext x; exact (congrFun hmul x).symm
      rw [hzero, norm_zero] at hnorm; norm_num at hnorm
    ext x
    have hx := congrFun hmul x
    simp only [toLpLin_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply] at hx ⊢
    rw [one_div, eq_inv_mul_iff_mul_eq₀ hne0]
    exact hx
  have hSD_maps : ∀ v ∈ meanZeroSubmodule π, SD.toEuclideanLin v ∈ meanZeroSubmodule π := by
    intro v hv
    set w : meanZeroSubmodule π := ⟨v, hv⟩
    have hsum : w = ∑ j, ⟪b j, w⟫ • b j := (b.sum_repr' w).symm
    have hv_eq : v = ∑ j, ⟪b j, w⟫ • (b j : EuclideanSpace ℝ S) := by
      simpa using congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ S)) hsum
    rw [hv_eq, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hSD_basis j]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (b j).2)
  let TD : meanZeroSubmodule π →ₗ[ℝ] meanZeroSubmodule π := SD.toEuclideanLin.restrict hSD_maps
  have hTD_basis : ∀ j, TD (b j) =
      (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) • b j := by
    intro j
    apply Subtype.ext
    exact hSD_basis j
  set V : Submodule ℝ (EuclideanSpace ℝ S) := ℝ ∙ sqrtVec π
  have hcompl : IsCompl V (meanZeroSubmodule π) := meanZeroSubmodule_def π ▸ V.isCompl_orthogonal
  let e : (V × meanZeroSubmodule π) ≃ₗ[ℝ] EuclideanSpace ℝ S :=
    Submodule.prodEquivOfIsCompl V (meanZeroSubmodule π) hcompl
  have hconj : e.conj ((0 : V →ₗ[ℝ] V).prodMap TD) = SD.toEuclideanLin := by
    apply LinearMap.ext; intro x; obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective x
    have hv0 : SD.toEuclideanLin (v : EuclideanSpace ℝ S) = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      rw [← hc, map_smul, hSD_sqrt, smul_zero]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.zero_apply]
    dsimp only [e]
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add, hv0,
      ZeroMemClass.coe_zero, zero_add, zero_add]
    rfl
  rw [← hSD_trace]
  have htr_eq : SD.trace = LinearMap.trace ℝ (EuclideanSpace ℝ S) SD.toEuclideanLin := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun S ℝ).toBasis]
    congr 1
    ext x y
    simp [LinearMap.toMatrix_apply, toLpLin_apply]
  rw [htr_eq, ← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, zero_add,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis TD, Matrix.trace]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, hTD_basis j]

/-- Eigentime identity in terms of `avgHittingTime`: for an irreducible reversible chain $P$,
$t_{\mathrm{av}}(P) = \sum_j (1 - \lambda_j(P))^{-1}$. -/
theorem avgHittingTime_eq_sum_inv_one_sub_meanZeroEigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : FullSupportProbDist π) (hIrr : P.IsIrreducible) :
    avgHittingTime π P =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j) := by
  have _ : Nonempty S := hπ.isProbDist.nonempty
  rw [avgHittingTime_eq_kemenyConstant hP (hrev.isStationaryMeasure hP) hπ.isProbDist hIrr]
  exact kemenyConstant_eq_sum_inv_one_sub_meanZeroEigenvalues hP hrev hπ (hIrr.isUnichain hP)

end SpectralDefinitions

/-! ### 2. Proposition 3.4: Similarity of $Q P Q$ and $P$ -/

section Prop34

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Proposition 3.4 (`prop:similar`), characteristic polynomial invariance:
for $Q^2 = I$, $Q P Q$ and $P$ have the same characteristic polynomial (hence the same
spectrum with multiplicities). -/
theorem charpoly_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    (Q * P * Q).charpoly = P.charpoly := by
  calc (Q * P * Q).charpoly = (Q * (P * Q)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((P * Q) * Q).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (P * (Q * Q)).charpoly := by rw [Matrix.mul_assoc]
    _ = P.charpoly := by rw [hQ2, Matrix.mul_one]

/-- Proposition 3.4 (`prop:similar`): $\lambda_2(Q P Q) = \lambda_2(P)$. -/
theorem secondEigenvalue_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    (Q * P * Q).secondEigenvalue = P.secondEigenvalue := by
  simp only [secondEigenvalue_def, charpoly_conj_eq hQ2]

/-- Proposition 3.4 (`prop:similar`): $\mathrm{SLEM}(Q P Q) = \mathrm{SLEM}(P)$. -/
theorem secondEigenvalueAbs_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    (Q * P * Q).secondEigenvalueAbs = P.secondEigenvalueAbs := by
  have hcp : ((Q * P * Q).map Complex.ofReal).charpoly = (P.map Complex.ofReal).charpoly := by
    rw [show ((Q * P * Q).map Complex.ofReal).charpoly =
        (Q * P * Q).charpoly.map Complex.ofRealHom from Matrix.charpoly_map _ Complex.ofRealHom,
      show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
        Matrix.charpoly_map _ Complex.ofRealHom,
      charpoly_conj_eq hQ2]
  simp only [secondEigenvalueAbs_def, hcp]

/-- Proposition 3.4 (`prop:similar`): $\lambda_n(Q P Q) = \lambda_n(P)$. -/
theorem minEigenvalue_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    minEigenvalue (Q * P * Q) = minEigenvalue P := by
  simp only [minEigenvalue_def, charpoly_conj_eq hQ2]

/-- Proposition 3.4 (`prop:similar`): $\gamma(Q P Q) = \gamma(P)$. -/
theorem spectralGap_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    (Q * P * Q).spectralGap = P.spectralGap := by
  rw [spectralGap_def, spectralGap_def, secondEigenvalue_conj_eq hQ2]

/-- Proposition 3.4 (`prop:similar`): $t_{\mathrm{rel}}(Q P Q) = t_{\mathrm{rel}}(P)$. -/
theorem rightRelaxationTime_conj_eq {P Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) :
    rightRelaxationTime (Q * P * Q) = rightRelaxationTime P := by
  rw [rightRelaxationTime_def, rightRelaxationTime_def, spectralGap_conj_eq hQ2]

/-- Conjugation by an isometric involution transition matrix $Q \in \mathcal{I}(\pi) \cap
\mathcal{L}$ preserves irreducibility. -/
theorem isIrreducible_conj {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hIrr : P.IsIrreducible) :
    (Q * P * Q).IsIrreducible := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    (isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q).mp ⟨hQ, hQst⟩
  have hinv : ∀ x : S, ψ (ψ x) = x := ((isEquiProbInvolution_iff π ψ).mp hψ).1
  have hQ2 : ψ.permMatrix ℝ * ψ.permMatrix ℝ = 1 := hQ.mul_self
  have hpow : ∀ k : ℕ, (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) ^ k =
      ψ.permMatrix ℝ * P ^ k * ψ.permMatrix ℝ := by
    intro k
    induction k with
    | zero => simp [hQ2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc ψ.permMatrix ℝ * P ^ k * ψ.permMatrix ℝ * (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ)
          = ψ.permMatrix ℝ * P ^ k * (ψ.permMatrix ℝ * ψ.permMatrix ℝ) * P * ψ.permMatrix ℝ := by
            simp [Matrix.mul_assoc]
        _ = ψ.permMatrix ℝ * (P ^ k * P) * ψ.permMatrix ℝ := by
            rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hψsymm : ∀ x : S, ψ.symm x = ψ x := fun x ↦ by
    have := hinv (ψ.symm x); simpa using this.symm
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_conj hP hQst).nonneg]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg] at hIrr
  intro x y
  obtain ⟨k, hk, hpos⟩ := hIrr (ψ x) (ψ y)
  refine ⟨k, hk, ?_⟩
  rw [hpow k, Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply, hψsymm]
  exact hpos

/-- Proposition 3.4 (`prop:similar`): $t_{\mathrm{av}}(Q P Q) = t_{\mathrm{av}}(P)$ in terms
of Kemeny's constant. -/
theorem kemenyConstant_conj_eq {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hIrr : P.IsIrreducible) :
    let _ : Nonempty S := hπ.isProbDist.nonempty
    ((isIrreducible_conj hπ hP hQ hQst hIrr).isUnichain
      (isStochasticMatrix_conj hP hQst)).kemenyConstant =
      (hIrr.isUnichain hP).kemenyConstant := by
  have _ : Nonempty S := hπ.isProbDist.nonempty
  set hUni := hIrr.isUnichain hP
  set hUniQ := (isIrreducible_conj hπ hP hQ hQst hIrr).isUnichain (isStochasticMatrix_conj hP hQst)
  have hπ1 : hUni.stationary = π :=
    (hUni.eq_stationary hπ.isProbDist (hrev.isStationaryMeasure hP)).symm
  have hπ2 : hUniQ.stationary = π :=
    (hUniQ.eq_stationary hπ.isProbDist
      ((isReversibleMeasure_conj hπ hrev hQ).isStationaryMeasure
        (isStochasticMatrix_conj hP hQst))).symm
  have hM1 : hUni.stationaryMatrix = stationaryProj π := by
    ext x y; simp [IsUnichain.stationaryMatrix_apply, stationaryProj_apply, hπ1]
  have hM2 : hUniQ.stationaryMatrix = stationaryProj π := by
    ext x y; simp [IsUnichain.stationaryMatrix_apply, stationaryProj_apply, hπ2]
  have hconj_eq : 1 - (Q * P * Q) + hUniQ.stationaryMatrix =
      Q * (1 - P + hUni.stationaryMatrix) * Q := by
    rw [hM1, hM2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQ.mul_self, conj_stationaryProj_eq hπ hQ hQst]
  have hfund : hUniQ.fundamentalMatrix = Q * hUni.fundamentalMatrix * Q := by
    rw [IsUnichain.fundamentalMatrix_def, IsUnichain.fundamentalMatrix_def, hconj_eq]
    apply Matrix.inv_eq_right_inv
    calc Q * (1 - P + hUni.stationaryMatrix) * Q * (Q * (1 - P + hUni.stationaryMatrix)⁻¹ * Q)
        = Q * (1 - P + hUni.stationaryMatrix) * (Q * Q) *
            (1 - P + hUni.stationaryMatrix)⁻¹ * Q := by simp [Matrix.mul_assoc]
      _ = Q * ((1 - P + hUni.stationaryMatrix) * (1 - P + hUni.stationaryMatrix)⁻¹) * Q := by
          rw [hQ.mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Q * Q := by
          rw [← IsUnichain.fundamentalMatrix_def,
            hUni.one_sub_add_stationaryMatrix_mul_fundamentalMatrix, Matrix.mul_one]
      _ = 1 := hQ.mul_self
  change hUniQ.kemenyConstant = hUni.kemenyConstant
  rw [hUniQ.kemenyConstant_eq_trace_fundamentalMatrix_sub_one,
    hUni.kemenyConstant_eq_trace_fundamentalMatrix_sub_one, hfund]
  congr 1
  calc (Q * hUni.fundamentalMatrix * Q).trace
      = (Q * (hUni.fundamentalMatrix * Q)).trace := by rw [Matrix.mul_assoc]
    _ = (hUni.fundamentalMatrix * Q * Q).trace := Matrix.trace_mul_comm _ _
    _ = (hUni.fundamentalMatrix * (Q * Q)).trace := by rw [Matrix.mul_assoc]
    _ = hUni.fundamentalMatrix.trace := by rw [hQ.mul_self, Matrix.mul_one]

/-- Proposition 3.4 (`prop:similar`): $t_{\mathrm{av}}(Q P Q) = t_{\mathrm{av}}(P)$ in terms
of `avgHittingTime`. -/
theorem avgHittingTime_conj_eq {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hIrr : P.IsIrreducible) :
    avgHittingTime π (Q * P * Q) = avgHittingTime π P := by
  have _ : Nonempty S := hπ.isProbDist.nonempty
  rw [avgHittingTime_eq_kemenyConstant (isStochasticMatrix_conj hP hQst)
      ((isReversibleMeasure_conj hπ hrev hQ).isStationaryMeasure (isStochasticMatrix_conj hP hQst))
      hπ.isProbDist (isIrreducible_conj hπ hP hQ hQst hIrr),
    avgHittingTime_eq_kemenyConstant hP (hrev.isStationaryMeasure hP) hπ.isProbDist hIrr]
  exact kemenyConstant_conj_eq hπ hP hrev hQ hQst hIrr

end Prop34

/-! ### 3. Proposition 3.5 & Corollary 3.2: Eigenvalue / SLEM Speedup and $\alpha = 1/2$ -/

section Prop35AndCor32

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma meanZero_rayleigh_eq_secondEigenvalue_iff [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π f (P *ᵥ f) = P.secondEigenvalue * l2Inner π f f ↔
      P *ᵥ f = P.secondEigenvalue • f := by
  constructor
  · intro heq
    obtain ⟨hnorm, hPf⟩ := spectral_inner_expansion hP hrev hπ hf
    set w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩
    set b := meanZeroEigenvectorBasis hP hrev hπ.pos
    have hsum0 : ∑ j, (P.secondEigenvalue - meanZeroEigenvalues hP hrev hπ.pos j) *
        ⟪b j, w⟫ ^ 2 = 0 := by
      have : ∑ j, (P.secondEigenvalue - meanZeroEigenvalues hP hrev hπ.pos j) * ⟪b j, w⟫ ^ 2 =
          P.secondEigenvalue * (∑ j, ⟪b j, w⟫ ^ 2) -
          ∑ j, meanZeroEigenvalues hP hrev hπ.pos j * ⟪b j, w⟫ ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [this, ← hnorm, ← hPf, heq, sub_self]
    have hterm_nn : ∀ j, 0 ≤ (P.secondEigenvalue - meanZeroEigenvalues hP hrev hπ.pos j) *
        ⟪b j, w⟫ ^ 2 := fun j ↦ by
      refine mul_nonneg ?_ (sq_nonneg _)
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos]
      linarith [le_sup' (meanZeroEigenvalues hP hrev hπ.pos) (mem_univ j)]
    have hterm0 : ∀ j ∈ univ, (P.secondEigenvalue - meanZeroEigenvalues hP hrev hπ.pos j) *
        ⟪b j, w⟫ ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum0
    refine mulVec_eq_smul_of_meanZero_basis_eq hP hrev hπ hf fun j ↦ ?_
    rcases mul_eq_zero.mp (hterm0 j (mem_univ j)) with h1 | h2
    · rw [show meanZeroEigenvalues hP hrev hπ.pos j - P.secondEigenvalue = 0 by linarith, zero_mul]
    · rw [sq_eq_zero_iff.mp h2, mul_zero]
  · intro hPf
    rw [hPf, l2Inner_smul_right]

private lemma minEigenvalue_mul_le_meanZero_rayleigh [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    minEigenvalue P * l2Inner π f f ≤ l2Inner π f (P *ᵥ f) := by
  obtain ⟨hnorm, hPf⟩ := spectral_inner_expansion hP hrev hπ hf
  rw [hnorm, hPf, mul_sum, minEigenvalue_eq_inf'_meanZeroEigenvalues hP hrev hπ]
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (inf'_le _ (mem_univ j)) (sq_nonneg _)

private lemma minEigenvalue_mul_eq_meanZero_rayleigh_iff [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π f (P *ᵥ f) = minEigenvalue P * l2Inner π f f ↔
      P *ᵥ f = minEigenvalue P • f := by
  constructor
  · intro heq
    obtain ⟨hnorm, hPf⟩ := spectral_inner_expansion hP hrev hπ hf
    set w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩
    set b := meanZeroEigenvectorBasis hP hrev hπ.pos
    have hsum0 : ∑ j, (meanZeroEigenvalues hP hrev hπ.pos j - minEigenvalue P) *
        ⟪b j, w⟫ ^ 2 = 0 := by
      have : ∑ j, (meanZeroEigenvalues hP hrev hπ.pos j - minEigenvalue P) * ⟪b j, w⟫ ^ 2 =
          (∑ j, meanZeroEigenvalues hP hrev hπ.pos j * ⟪b j, w⟫ ^ 2) -
          minEigenvalue P * (∑ j, ⟪b j, w⟫ ^ 2) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [this, ← hnorm, ← hPf, heq, sub_self]
    have hterm_nn : ∀ j, 0 ≤ (meanZeroEigenvalues hP hrev hπ.pos j - minEigenvalue P) *
        ⟪b j, w⟫ ^ 2 := fun j ↦ by
      refine mul_nonneg ?_ (sq_nonneg _)
      rw [minEigenvalue_eq_inf'_meanZeroEigenvalues hP hrev hπ]
      linarith [inf'_le (meanZeroEigenvalues hP hrev hπ.pos) (mem_univ j)]
    have hterm0 : ∀ j ∈ univ, (meanZeroEigenvalues hP hrev hπ.pos j - minEigenvalue P) *
        ⟪b j, w⟫ ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum0
    refine mulVec_eq_smul_of_meanZero_basis_eq hP hrev hπ hf fun j ↦ ?_
    rcases mul_eq_zero.mp (hterm0 j (mem_univ j)) with h1 | h2
    · rw [h1, zero_mul]
    · rw [sq_eq_zero_iff.mp h2, mul_zero]
  · intro hPf
    rw [hPf, l2Inner_smul_right]

/-- Proposition 3.5 (`prop:spectralspeedup`), first inequality:
$\lambda_2(\overline{P}_\alpha(Q)) \le \lambda_2(P)$ for $\alpha \in [0, 1]$. -/
theorem secondEigenvalue_piQMix_le {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (piQMix α Q P).secondEigenvalue ≤ P.secondEigenvalue := by
  by_cases hsub : Subsingleton S
  · have _ : Nonempty S := hπ.isProbDist.nonempty
    have h1 := spectralGap_of_subsingleton hP
    have h2 := spectralGap_of_subsingleton (isStochasticMatrix_piQMix hα0 hα1 hP hQst)
    rw [spectralGap_def] at h1 h2; linarith
  · have _ : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
    have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hMst hMrev hπ.pos)
    obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hMst hMrev hπ j₀
    have hlam : (piQMix α Q P).secondEigenvalue =
        meanZeroEigenvalues hMst hMrev hπ.pos j₀ := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hMst hMrev hπ.isProbDist hπ.pos, hj₀]
    have hle1 := meanZero_rayleigh_le_secondEigenvalue hP hrev hπ hfmean
    have hle2 := meanZero_rayleigh_le_secondEigenvalue
      (isStochasticMatrix_conj hP hQst) (isReversibleMeasure_conj hπ hrev hQ) hπ hfmean
    rw [secondEigenvalue_conj_eq hQ.mul_self, hfnorm, mul_one] at hle2
    rw [hfnorm, mul_one] at hle1
    have hval : (piQMix α Q P).secondEigenvalue =
        l2Inner π f (piQMix α Q P *ᵥ f) := by
      rw [hfeig, l2Inner_smul_right, hfnorm, mul_one, hlam]
    rw [hval, l2Inner_piQMix_mulVec]
    have h1 : α * l2Inner π f (P *ᵥ f) ≤ α * P.secondEigenvalue :=
      mul_le_mul_of_nonneg_left hle1 hα0
    have h2 : (1 - α) * l2Inner π f ((Q * P * Q) *ᵥ f) ≤ (1 - α) * P.secondEigenvalue :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hα1)
    linarith

/-- Proposition 3.5 (`prop:spectralspeedup`), first equality characterization:
for $\alpha \in (0, 1)$, $\lambda_2(\overline{P}_\alpha(Q)) = \lambda_2(P)$ if and only if
$\overline{P}_\alpha(Q)$, $P$, and $Q P Q$ share a nonzero eigenvector for $\lambda_2$. -/
theorem secondEigenvalue_piQMix_eq_iff [Nontrivial S] {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (piQMix α Q P).secondEigenvalue = P.secondEigenvalue ↔
      ∃ f : S → ℝ, f ≠ 0 ∧
        piQMix α Q P *ᵥ f = (piQMix α Q P).secondEigenvalue • f ∧
        P *ᵥ f = P.secondEigenvalue • f ∧
        (Q * P * Q) *ᵥ f = (Q * P * Q).secondEigenvalue • f := by
  have hMst := isStochasticMatrix_piQMix hα.1.le hα.2.le hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  constructor
  · intro heq
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hMst hMrev hπ.pos)
    obtain ⟨f, hfne, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hMst hMrev hπ j₀
    have hlam : meanZeroEigenvalues hMst hMrev hπ.pos j₀ = (piQMix α Q P).secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hMst hMrev hπ.isProbDist hπ.pos, hj₀]
    rw [hlam] at hfeig
    have hle1 := meanZero_rayleigh_le_secondEigenvalue hP hrev hπ hfmean
    have hle2 := meanZero_rayleigh_le_secondEigenvalue
      (isStochasticMatrix_conj hP hQst) (isReversibleMeasure_conj hπ hrev hQ) hπ hfmean
    rw [hfnorm, mul_one] at hle1 hle2
    have hcomb : α * l2Inner π f (P *ᵥ f) + (1 - α) * l2Inner π f ((Q * P * Q) *ᵥ f) =
        P.secondEigenvalue := by
      rw [← l2Inner_piQMix_mulVec, hfeig, l2Inner_smul_right, hfnorm, mul_one, heq]
    have hconj_lam : (Q * P * Q).secondEigenvalue = P.secondEigenvalue :=
      secondEigenvalue_conj_eq hQ.mul_self
    rw [hconj_lam] at hle2
    have heq1 : l2Inner π f (P *ᵥ f) = P.secondEigenvalue := by
      nlinarith [hα.1, hα.2]
    have heq2 : l2Inner π f ((Q * P * Q) *ᵥ f) = (Q * P * Q).secondEigenvalue := by
      rw [hconj_lam]; nlinarith [hα.1, hα.2]
    refine ⟨f, hfne, hfeig, ?_, ?_⟩
    · exact (meanZero_rayleigh_eq_secondEigenvalue_iff hP hrev hπ hfmean).mp
        (by rw [hfnorm, mul_one]; exact heq1)
    · exact (meanZero_rayleigh_eq_secondEigenvalue_iff (isStochasticMatrix_conj hP hQst)
        (isReversibleMeasure_conj hπ hrev hQ) hπ hfmean).mp
        (by rw [hfnorm, mul_one]; exact heq2)
  · rintro ⟨f, hfne, hMf, hPf, hQPQf⟩
    have hcomb : piQMix α Q P *ᵥ f = P.secondEigenvalue • f := by
      rw [piQMix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hPf, hQPQf,
        secondEigenvalue_conj_eq hQ.mul_self, smul_smul, smul_smul, ← add_smul]
      have : α * P.secondEigenvalue + (1 - α) * P.secondEigenvalue = P.secondEigenvalue := by ring
      rw [this]
    have heq_smul : (piQMix α Q P).secondEigenvalue • f = P.secondEigenvalue • f :=
      hMf.symm.trans hcomb
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hfne
    have hx := congrFun heq_smul x₀
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    exact mul_right_cancel₀ hx₀ hx

/-- Proposition 3.5 (`prop:spectralspeedup`), second inequality:
$\lambda_n(P) \le \lambda_n(\overline{P}_\alpha(Q))$ for $\alpha \in [0, 1]$. -/
theorem minEigenvalue_le_minEigenvalue_piQMix [Nontrivial S] {π : S → ℝ}
    {P Q : Matrix S S ℝ} {α : ℝ} (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    minEigenvalue P ≤ minEigenvalue (piQMix α Q P) := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_inf' (meanZeroFin_nonempty hπ.isProbDist)
    (meanZeroEigenvalues hMst hMrev hπ.pos)
  obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
    exists_unit_meanZero_eigenvector_of_idx hMst hMrev hπ j₀
  have hlam : minEigenvalue (piQMix α Q P) = meanZeroEigenvalues hMst hMrev hπ.pos j₀ := by
    rw [minEigenvalue_eq_inf'_meanZeroEigenvalues hMst hMrev hπ, hj₀]
  have hge1 := minEigenvalue_mul_le_meanZero_rayleigh hP hrev hπ hfmean
  have hge2 := minEigenvalue_mul_le_meanZero_rayleigh
    (isStochasticMatrix_conj hP hQst) (isReversibleMeasure_conj hπ hrev hQ) hπ hfmean
  rw [minEigenvalue_conj_eq hQ.mul_self, hfnorm, mul_one] at hge2
  rw [hfnorm, mul_one] at hge1
  have hval : minEigenvalue (piQMix α Q P) = l2Inner π f (piQMix α Q P *ᵥ f) := by
    rw [hfeig, l2Inner_smul_right, hfnorm, mul_one, hlam]
  rw [hval, l2Inner_piQMix_mulVec]
  have h1 : α * minEigenvalue P ≤ α * l2Inner π f (P *ᵥ f) :=
    mul_le_mul_of_nonneg_left hge1 hα0
  have h2 : (1 - α) * minEigenvalue P ≤ (1 - α) * l2Inner π f ((Q * P * Q) *ᵥ f) :=
    mul_le_mul_of_nonneg_left hge2 (sub_nonneg.mpr hα1)
  linarith

/-- Proposition 3.5 (`prop:spectralspeedup`), second equality characterization:
for $\alpha \in (0, 1)$, $\lambda_n(P) = \lambda_n(\overline{P}_\alpha(Q))$ if and only if
$\overline{P}_\alpha(Q)$, $P$, and $Q P Q$ share a nonzero eigenvector for $\lambda_n$. -/
theorem minEigenvalue_piQMix_eq_iff [Nontrivial S] {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    minEigenvalue P = minEigenvalue (piQMix α Q P) ↔
      ∃ g : S → ℝ, g ≠ 0 ∧
        piQMix α Q P *ᵥ g = minEigenvalue (piQMix α Q P) • g ∧
        P *ᵥ g = minEigenvalue P • g ∧
        (Q * P * Q) *ᵥ g = minEigenvalue (Q * P * Q) • g := by
  have hMst := isStochasticMatrix_piQMix hα.1.le hα.2.le hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  constructor
  · intro heq
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_inf' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hMst hMrev hπ.pos)
    obtain ⟨g, hgne, hgmean, hgnorm, hgeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hMst hMrev hπ j₀
    have hlam : meanZeroEigenvalues hMst hMrev hπ.pos j₀ = minEigenvalue (piQMix α Q P) := by
      rw [minEigenvalue_eq_inf'_meanZeroEigenvalues hMst hMrev hπ, hj₀]
    rw [hlam] at hgeig
    have hge1 := minEigenvalue_mul_le_meanZero_rayleigh hP hrev hπ hgmean
    have hge2 := minEigenvalue_mul_le_meanZero_rayleigh
      (isStochasticMatrix_conj hP hQst) (isReversibleMeasure_conj hπ hrev hQ) hπ hgmean
    rw [hgnorm, mul_one] at hge1 hge2
    have hcomb : α * l2Inner π g (P *ᵥ g) + (1 - α) * l2Inner π g ((Q * P * Q) *ᵥ g) =
        minEigenvalue P := by
      rw [← l2Inner_piQMix_mulVec, hgeig, l2Inner_smul_right, hgnorm, mul_one, ← heq]
    have hconj_lam : minEigenvalue (Q * P * Q) = minEigenvalue P :=
      minEigenvalue_conj_eq hQ.mul_self
    rw [hconj_lam] at hge2
    have heq1 : l2Inner π g (P *ᵥ g) = minEigenvalue P := by nlinarith [hα.1, hα.2]
    have heq2 : l2Inner π g ((Q * P * Q) *ᵥ g) = minEigenvalue (Q * P * Q) := by
      rw [hconj_lam]; nlinarith [hα.1, hα.2]
    refine ⟨g, hgne, hgeig, ?_, ?_⟩
    · exact (minEigenvalue_mul_eq_meanZero_rayleigh_iff hP hrev hπ hgmean).mp
        (by rw [hgnorm, mul_one]; exact heq1)
    · exact (minEigenvalue_mul_eq_meanZero_rayleigh_iff (isStochasticMatrix_conj hP hQst)
        (isReversibleMeasure_conj hπ hrev hQ) hπ hgmean).mp
        (by rw [hgnorm, mul_one]; exact heq2)
  · rintro ⟨g, hgne, hMg, hPg, hQPQg⟩
    have hcomb : piQMix α Q P *ᵥ g = minEigenvalue P • g := by
      rw [piQMix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hPg, hQPQg,
        minEigenvalue_conj_eq hQ.mul_self, smul_smul, smul_smul, ← add_smul]
      have : α * minEigenvalue P + (1 - α) * minEigenvalue P = minEigenvalue P := by ring
      rw [this]
    have heq_smul : minEigenvalue P • g = minEigenvalue (piQMix α Q P) • g :=
      hcomb.symm.trans hMg
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hgne
    have hx := congrFun heq_smul x₀
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    exact mul_right_cancel₀ hx₀ hx

/-- Proposition 3.5 (`prop:spectralspeedup`), SLEM inequality:
$\mathrm{SLEM}(\overline{P}_\alpha(Q)) \le \mathrm{SLEM}(P)$ for $\alpha \in [0, 1]$. -/
theorem secondEigenvalueAbs_piQMix_le {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (piQMix α Q P).secondEigenvalueAbs ≤ P.secondEigenvalueAbs := by
  by_cases hsub : Subsingleton S
  · have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
    have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
    rw [secondEigenvalueAbs_eq_zero_of_subsingleton hMst hMrev hπ.isProbDist hπ.pos,
      secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ.isProbDist hπ.pos]
  · have _ : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
    have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
    rw [secondEigenvalueAbs_eq_max_secondEigenvalue_abs_minEigenvalue hMst hMrev hπ,
      secondEigenvalueAbs_eq_max_secondEigenvalue_abs_minEigenvalue hP hrev hπ]
    have h2 := secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα0 hα1
    have hn := minEigenvalue_le_minEigenvalue_piQMix hπ hP hrev hQ hQst hα0 hα1
    have hmn_le : minEigenvalue (piQMix α Q P) ≤ (piQMix α Q P).secondEigenvalue := by
      rw [minEigenvalue_eq_inf'_meanZeroEigenvalues hMst hMrev hπ,
        secondEigenvalue_eq_sup'_meanZeroEigenvalues hMst hMrev hπ.isProbDist hπ.pos]
      obtain ⟨j₀, hj₀⟩ := meanZeroFin_nonempty hπ.isProbDist
      exact (inf'_le _ hj₀).trans (le_sup' _ hj₀)
    apply max_le
    · exact le_max_of_le_left h2
    · rcases le_total 0 (minEigenvalue (piQMix α Q P)) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact le_max_of_le_left (hmn_le.trans h2)
      · rw [abs_of_nonpos hneg]
        exact le_max_of_le_right (by linarith [neg_le_abs (minEigenvalue P)])

private lemma psd_conj {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f)) :
    ∀ f : S → ℝ, 0 ≤ l2Inner π f ((Q * P * Q) *ᵥ f) := by
  intro f
  have hQrev := isReversibleMeasure_of_isIsometricInvolution hπ hQ
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← l2Inner_mulVec_eq hQrev]
  exact hpsd (Q *ᵥ f)

private lemma psd_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ f : S → ℝ, 0 ≤ l2Inner π f (piQMix α Q P *ᵥ f) := by
  intro f
  rw [l2Inner_piQMix_mulVec]
  exact add_nonneg (mul_nonneg hα0 (hpsd f))
    (mul_nonneg (sub_nonneg.mpr hα1) (psd_conj hπ hQ hpsd f))

/-- Proposition 3.5 (`prop:spectralspeedup`), PSD lower bound for $\lambda_2$:
if $P$ is positive-semidefinite in $\ell^2(\pi)$, then
$\max\{\alpha, 1 - \alpha\} \lambda_2(P) \le \lambda_2(\overline{P}_\alpha(Q))$. -/
theorem max_mul_secondEigenvalue_le_piQMix [Nontrivial S] {π : S → ℝ}
    {P Q : Matrix S S ℝ} {α : ℝ} (hπ : FullSupportProbDist π)
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f))
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max α (1 - α) * P.secondEigenvalue ≤ (piQMix α Q P).secondEigenvalue := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  have hQpsd := psd_conj hπ hQ hpsd
  have h1 : α * P.secondEigenvalue ≤ (piQMix α Q P).secondEigenvalue := by
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hP hrev hπ.pos)
    obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hP hrev hπ j₀
    have hlam : meanZeroEigenvalues hP hrev hπ.pos j₀ = P.secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos, hj₀]
    rw [hlam] at hfeig
    have hray := meanZero_rayleigh_le_secondEigenvalue hMst hMrev hπ hfmean
    rw [hfnorm, mul_one, l2Inner_piQMix_mulVec, hfeig, l2Inner_smul_right, hfnorm, mul_one] at hray
    linarith [mul_nonneg (sub_nonneg.mpr hα1) (hQpsd f)]
  have h2 : (1 - α) * P.secondEigenvalue ≤ (piQMix α Q P).secondEigenvalue := by
    have hQPQst := isStochasticMatrix_conj hP hQst
    have hQPQrev := isReversibleMeasure_conj hπ hrev hQ
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hQPQst hQPQrev hπ.pos)
    obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hQPQst hQPQrev hπ j₀
    have hlam : meanZeroEigenvalues hQPQst hQPQrev hπ.pos j₀ = P.secondEigenvalue := by
      rw [← secondEigenvalue_conj_eq hQ.mul_self,
        secondEigenvalue_eq_sup'_meanZeroEigenvalues hQPQst hQPQrev hπ.isProbDist hπ.pos, hj₀]
    rw [hlam] at hfeig
    have hray := meanZero_rayleigh_le_secondEigenvalue hMst hMrev hπ hfmean
    rw [hfnorm, mul_one, l2Inner_piQMix_mulVec, hfeig, l2Inner_smul_right, hfnorm, mul_one] at hray
    linarith [mul_nonneg hα0 (hpsd f)]
  rcases le_total α (1 - α) with hle | hle
  · rw [max_eq_right hle]; exact h2
  · rw [max_eq_left hle]; exact h1

/-- Proposition 3.5 (`prop:spectralspeedup`), PSD lower bound for SLEM:
if $P$ is positive-semidefinite in $\ell^2(\pi)$, then
$\max\{\alpha, 1 - \alpha\} \mathrm{SLEM}(P) \le \mathrm{SLEM}(\overline{P}_\alpha(Q))$. -/
theorem max_mul_secondEigenvalueAbs_le_piQMix [Nontrivial S] {π : S → ℝ}
    {P Q : Matrix S S ℝ} {α : ℝ} (hπ : FullSupportProbDist π)
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f))
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max α (1 - α) * P.secondEigenvalueAbs ≤ (piQMix α Q P).secondEigenvalueAbs := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  rw [secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hπ.isProbDist hπ.pos
      (fun r hr ↦ nonneg_of_mem_spectrum_of_l2Inner_nonneg hπ.pos hpsd hr),
    secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hMst hMrev hπ.isProbDist hπ.pos
      (fun r hr ↦ nonneg_of_mem_spectrum_of_l2Inner_nonneg hπ.pos
        (psd_piQMix hπ hQ hpsd hα0 hα1) hr)]
  exact max_mul_secondEigenvalue_le_piQMix hπ hP hrev hpsd hQ hQst hα0 hα1

/-- Corollary 3.2 (`cor:optimal1/22`): $\mathrm{SLEM}(\overline{P}(Q)) \le
\mathrm{SLEM}(\overline{P}_\alpha(Q))$ for all $\alpha \in [0, 1]$. -/
theorem secondEigenvalueAbs_permutedMixture_le_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (permutedMixture π Q P).secondEigenvalueAbs ≤ (piQMix α Q P).secondEigenvalueAbs := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  rw [← permutedMixture_piQMix hπ hrev hQ α, ← piQMix_half_eq_permutedMixture hπ.pos hMrev]
  exact secondEigenvalueAbs_piQMix_le hπ hMst hMrev hQ hQst (by norm_num) (by norm_num)

/-- Corollary 3.2 (`cor:optimal1/22`): $\alpha = 1/2$ minimizes
$\mathrm{SLEM}(\overline{P}_\alpha(Q))$ over $\alpha \in [0, 1]$. -/
theorem isLeast_secondEigenvalueAbs_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    IsLeast ((fun α : ℝ ↦ (piQMix α Q P).secondEigenvalueAbs) '' Set.Icc (0 : ℝ) 1)
      (permutedMixture π Q P).secondEigenvalueAbs := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only; rw [piQMix_half_eq_permutedMixture hπ.pos hrev]
  · rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
    exact secondEigenvalueAbs_permutedMixture_le_piQMix hπ hP hrev hQ hQst hα0 hα1

/-- Corollary 3.2 (`cor:optimal1/22`): $\lambda_2(\overline{P}(Q)) \le
\lambda_2(\overline{P}_\alpha(Q))$ for all $\alpha \in [0, 1]$. -/
theorem secondEigenvalue_permutedMixture_le_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (permutedMixture π Q P).secondEigenvalue ≤ (piQMix α Q P).secondEigenvalue := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  rw [← permutedMixture_piQMix hπ hrev hQ α, ← piQMix_half_eq_permutedMixture hπ.pos hMrev]
  exact secondEigenvalue_piQMix_le hπ hMst hMrev hQ hQst (by norm_num) (by norm_num)

/-- Corollary 3.2 (`cor:optimal1/22`): $\alpha = 1/2$ minimizes $\lambda_2(\overline{P}_\alpha(Q))$
over $\alpha \in [0, 1]$. -/
theorem isLeast_secondEigenvalue_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    IsLeast ((fun α : ℝ ↦ (piQMix α Q P).secondEigenvalue) '' Set.Icc (0 : ℝ) 1)
      (permutedMixture π Q P).secondEigenvalue := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only; rw [piQMix_half_eq_permutedMixture hπ.pos hrev]
  · rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
    exact secondEigenvalue_permutedMixture_le_piQMix hπ hP hrev hQ hQst hα0 hα1

end Prop35AndCor32

end Papers.arxiv_2411_08295
