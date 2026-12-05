module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.SpectralComparison
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Asymptotic Variance Speedup and Lower-Bound Repair

Formalization of Section 3.3 of Choi–Hird–Wang (`arXiv:2411.08295`), establishing the fundamental
matrix and asymptotic variance identities, variational characterization, worst-case and
average-case asymptotic variance speedup, optimality of $\alpha = 1/2$, and the counterexample
and sharp repair for the positive-semidefinite lower bound in Proposition 3.7.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.fundamentalMat`,
  `Papers.arxiv_2411_08295.asympVar`,
  `Papers.arxiv_2411_08295.worstAsympVar`,
  `Papers.arxiv_2411_08295.avgAsympVar`: Section 3.3 definitions.
* `Papers.arxiv_2411_08295.asympVar_eq_conj`,
  `Papers.arxiv_2411_08295.asympVar_eq_sSup`,
  `Papers.arxiv_2411_08295.worstAsympVar_eq_one_add_div_one_sub`,
  `Papers.arxiv_2411_08295.avgAsympVar_conj_eq`: Section 3.3 identities.
* `Papers.arxiv_2411_08295.asympVar_piQMix_le`,
  `Papers.arxiv_2411_08295.asympVar_piQMix_le_of_eig`,
  `Papers.arxiv_2411_08295.isLeast_asympVar_piQMix`:
  Proposition 3.6 (`prop:compareasympv`).
* `Papers.arxiv_2411_08295.worstAsympVar_piQMix_le`,
  `Papers.arxiv_2411_08295.worstAsympVar_piQMix_eq_iff`,
  `Papers.arxiv_2411_08295.avgAsympVar_piQMix_le`,
  `Papers.arxiv_2411_08295.isLeast_worstAsympVar_piQMix`,
  `Papers.arxiv_2411_08295.isLeast_avgAsympVar_piQMix`,
  `Papers.arxiv_2411_08295.not_psd_worstAsympVar_linear_lower_bound`,
  `Papers.arxiv_2411_08295.psd_worstAsympVar_lower_bound_repaired`:
  Proposition 3.7 (`prop:asympvarspeedup`), counterexample, and sharp repair.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 3.3: `fundamentalMat`, `asympVar`, `worstAsympVar`, `avgAsympVar`, Eqs. (10)–(12).
* Proposition 3.6 (`prop:compareasympv`): asymptotic variance upper bound and $\alpha = 1/2$.
* Proposition 3.7 (`prop:asympvarspeedup`): worst-case and average-case speedup, plus
  counterexample and sharp PSD lower bound repair.

## Formalization notes

Proposition 3.7 (`prop:asympvarspeedup`) states $\max\{\alpha, 1 - \alpha\} V(P) \le
V(\overline{P}_\alpha(Q))$ for positive-semidefinite $P$, relying on the invalid inequality
$a \frac{1 + c}{1 - c} \le \frac{1 + a c}{1 - a c}$ for $a \in (0, 1)$, $c \in (0, 1)$.
`not_psd_worstAsympVar_linear_lower_bound` refutes this linear lower bound on an explicit
4-state primitive PSD reversible chain ($V(P) = 9$, $V(\overline{P}_{1/2}(Q)) = 7/3 < 9/2$),
and `psd_worstAsympVar_lower_bound_repaired` proves the sharp bound
$\frac{1 + \max\{\alpha, 1 - \alpha\} \lambda_2(P)}{1 - \max\{\alpha, 1 - \alpha\} \lambda_2(P)}
\le V(\overline{P}_\alpha(Q))$.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2411_08295

/-! ### 1. Asymptotic variance definitions and identities (Section 3.3) -/

section RealMonotonicity

private lemma one_add_div_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    (1 + a) / (1 - a) ≤ (1 + b) / (1 - b) := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

private lemma one_add_div_one_sub_strictMono {a b : ℝ} (hab : a < b) (hb : b < 1) :
    (1 + a) / (1 - a) < (1 + b) / (1 - b) := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  rw [div_lt_div_iff₀ ha1 hb1]
  nlinarith

end RealMonotonicity

section AsymptoticVariance

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma meanZeroEigenvalues_lt_one {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    meanZeroEigenvalues hP hrev hπ.pos j < 1 := by
  have _ : Nontrivial S := by
    by_contra hns
    have hsub : Subsingleton S := not_nontrivial_iff_subsingleton.mp hns
    have hfin : Module.finrank ℝ (meanZeroSubmodule π) = 0 := by
      have := finrank_meanZeroSubmodule hπ.isProbDist
      have hcard : Fintype.card S = 1 := Fintype.card_eq_one_iff.mpr
        ⟨hπ.isProbDist.nonempty.some, fun x ↦ Subsingleton.elim x _⟩
      omega
    exact absurd j.isLt (by omega)
  have hle : meanZeroEigenvalues hP hrev hπ.pos j ≤ P.secondEigenvalue := by
    rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos]
    exact le_sup' _ (mem_univ j)
  linarith

/-- Fundamental matrix $Z(P) = (I - (P - \Pi))^{-1}$ for a transition matrix $P$ with stationary
distribution $\pi$. -/
noncomputable def fundamentalMat (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - (P - stationaryProj π))⁻¹

lemma fundamentalMat_def (π : S → ℝ) (P : Matrix S S ℝ) :
    fundamentalMat π P = (1 - (P - stationaryProj π))⁻¹ := by rfl

/-- When $P$ is reversible row-stochastic with $\lambda_2(P) < 1$, the matrix
$I - (P - \Pi)$ is invertible. -/
theorem isUnit_one_sub_sub_stationaryProj {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1) :
    IsUnit (1 - (P - stationaryProj π)) := by
  set M : Matrix S S ℝ := 1 - (P - stationaryProj π)
  have hSM : symmetrizedMarkov M π =
      1 - symmetrizedMarkov P π + symmetrizedMarkov (stationaryProj π) π := by
    simp only [M, sub_sub_eq_add_sub, symmetrizedMarkov_sub, symmetrizedMarkov_add,
      symmetrizedMarkov_one hπ.pos]
    abel
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hMf : M *ᵥ f = 0 := hf
    have hSMf : symmetrizedMarkov M π *ᵥ (fun x ↦ √(π x) * f x) = 0 := by
      have h0 := (mulVec_eq_smul_iff_symmetrizedMarkov hπ.pos f 0).mp (by simpa using hMf)
      simpa using h0
    set u : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
    set c₀ : ℝ := ⟪sqrtVec π, u⟫
    set w0 : EuclideanSpace ℝ S := u - c₀ • sqrtVec π
    have hw_mem : w0 ∈ meanZeroSubmodule π := by
      rw [mem_meanZeroSubmodule_iff, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_sqrtVec_eq_one hπ.isProbDist, one_pow, mul_one, sub_self]
    set w : meanZeroSubmodule π := ⟨w0, hw_mem⟩
    have hu_eq : u = c₀ • sqrtVec π + (w : EuclideanSpace ℝ S) := by
      simp [w, w0]
    have hSM_sqrt : (symmetrizedMarkov M π).toEuclideanLin (sqrtVec π) = sqrtVec π := by
      ext x
      have h1 := congrFun (symmetrizedMarkov_mulVec_sqrt hP hπ.pos) x
      have h2 := congrFun (symmetrizedMarkov_stationaryProj_mulVec_sqrt hπ) x
      simp only [hSM, toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.sub_apply, sqrtVec_apply]
      have h1' : (symmetrizedMarkov P π *ᵥ ⇑(sqrtVec π)) x = √(π x) := by
        simpa [sqrtVec_def] using h1
      have h2' : (symmetrizedMarkov (stationaryProj π) π *ᵥ ⇑(sqrtVec π)) x = √(π x) := by
        simpa [sqrtVec_def] using h2
      linarith
    let b := meanZeroEigenvectorBasis hP hrev hπ.pos
    have hSM_basis : ∀ j, (symmetrizedMarkov M π).toEuclideanLin (b j : EuclideanSpace ℝ S) =
        (1 - meanZeroEigenvalues hP hrev hπ.pos j) • (b j : EuclideanSpace ℝ S) := by
      intro j
      ext x
      have h1 := congrFun (mulVec_meanZeroEigenvectorBasis hP hrev hπ.pos j) x
      have h2 := congrFun (symmetrizedMarkov_stationaryProj_mulVec_meanZero hπ.pos (b j).2) x
      simp only [hSM, toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply]
        at h1 h2 ⊢
      rw [h1, h2]; ring
    have hw_sum : (w : EuclideanSpace ℝ S) = ∑ j, ⟪b j, w⟫ • (b j : EuclideanSpace ℝ S) := by
      simpa using congrArg (fun z : meanZeroSubmodule π ↦ (z : EuclideanSpace ℝ S))
        (b.sum_repr' w).symm
    have hlin0 : (symmetrizedMarkov M π).toEuclideanLin u = 0 := by
      ext x; simpa [toLpLin_apply, u] using congrFun hSMf x
    rw [hu_eq, map_add, map_smul, hSM_sqrt, hw_sum, map_sum] at hlin0
    have hlin0' : c₀ • sqrtVec π + ∑ j, ((1 - meanZeroEigenvalues hP hrev hπ.pos j) *
        ⟪b j, w⟫) • (b j : EuclideanSpace ℝ S) = 0 := by
      convert hlin0 using 2
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hSM_basis j, smul_smul, mul_comm]
    have hc0 : c₀ = 0 := by
      have h := congrArg (fun z : EuclideanSpace ℝ S ↦ ⟪sqrtVec π, z⟫) hlin0'
      rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_sqrtVec_eq_one hπ.isProbDist, one_pow, mul_one, inner_sum] at h
      have hzero_sum : ∑ j, ⟪sqrtVec π, ((1 - meanZeroEigenvalues hP hrev hπ.pos j) *
          ⟪b j, w⟫) • (b j : EuclideanSpace ℝ S)⟫ = 0 := by
        refine sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_smul_right, mem_meanZeroSubmodule_iff.mp (b j).2, mul_zero]
      linarith
    have hbj0 : ∀ j, ⟪b j, w⟫ = 0 := by
      intro j
      have h := congrArg (fun z : EuclideanSpace ℝ S ↦ ⟪(b j : EuclideanSpace ℝ S), z⟫) hlin0'
      rw [hc0, zero_smul, zero_add, inner_zero_right, inner_sum] at h
      have horth : ∀ k, ⟪(b j : EuclideanSpace ℝ S),
          ((1 - meanZeroEigenvalues hP hrev hπ.pos k) * ⟪b k, w⟫) •
            (b k : EuclideanSpace ℝ S)⟫ =
          if k = j then (1 - meanZeroEigenvalues hP hrev hπ.pos j) * ⟪b j, w⟫ else 0 := by
        intro k
        rw [real_inner_smul_right]
        by_cases hkj : k = j
        · subst hkj
          have h1 : ⟪(b k : EuclideanSpace ℝ S), (b k : EuclideanSpace ℝ S)⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq,
              show ‖(b k : EuclideanSpace ℝ S)‖ = 1 from b.orthonormal.norm_eq_one k, one_pow]
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, h1, mul_one]
        · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hkj]
          have h0 : ⟪(b j : EuclideanSpace ℝ S), (b k : EuclideanSpace ℝ S)⟫ = 0 :=
            b.orthonormal.2 (Ne.symm hkj)
          rw [h0, mul_zero]
      simp only [horth, sum_ite_eq', mem_univ, ↓reduceIte] at h
      have hpos_eig : 1 - meanZeroEigenvalues hP hrev hπ.pos j ≠ 0 :=
        sub_ne_zero.mpr (meanZeroEigenvalues_lt_one hπ hP hrev hgap j).ne'
      exact (mul_eq_zero.mp h).resolve_left hpos_eig
    have hu0 : u = 0 := by
      rw [hu_eq, hc0, zero_smul, zero_add, hw_sum]
      exact sum_eq_zero fun j _ ↦ by rw [hbj0 j, zero_smul]
    ext x
    have hx := congrArg (fun z : EuclideanSpace ℝ S ↦ z x) hu0
    simp only [u, PiLp.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.sqrt_pos.mpr (hπ.pos x)).ne'
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eM := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  let N := LinearMap.toMatrix' eM.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, N, Matrix.toLin'_toMatrix']
    exact eM.apply_symm_apply v
  exact isUnit_iff_exists_inv.mpr ⟨N, hMN⟩

/-- Similarity of fundamental matrices: $Z(Q P Q) = Q Z(P) Q$. -/
theorem fundamentalMat_conj_eq {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    fundamentalMat π (Q * P * Q) = Q * fundamentalMat π P * Q := by
  have hinner : 1 - (Q * P * Q - stationaryProj π) = Q * (1 - (P - stationaryProj π)) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hQ.mul_self, conj_stationaryProj_eq hπ hQ hQst]
  rw [fundamentalMat_def, fundamentalMat_def, hinner]
  set A := 1 - (P - stationaryProj π)
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    calc Q * A * Q * (Q * A⁻¹ * Q)
        = Q * A * (Q * Q) * A⁻¹ * Q := by simp [Matrix.mul_assoc]
      _ = Q * (A * A⁻¹) * Q := by rw [hQ.mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Q * Q := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
      _ = 1 := hQ.mul_self
  · have hdetA : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
    have hdetQ : ¬ IsUnit (Q * A * Q).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hdetA, mul_zero, zero_mul]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit A hA,
      Matrix.nonsing_inv_apply_not_isUnit (Q * A * Q) hdetQ]
    simp

private lemma symmetrizedMarkov_fundamentalMat_basis {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    symmetrizedMarkov (fundamentalMat π P) π *ᵥ
        ⇑(meanZeroEigenvectorBasis hP hrev hπ.pos j : EuclideanSpace ℝ S) =
      (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) •
        ⇑(meanZeroEigenvectorBasis hP hrev hπ.pos j : EuclideanSpace ℝ S) := by
  set M := 1 - (P - stationaryProj π)
  have hunit : IsUnit M := isUnit_one_sub_sub_stationaryProj hπ hP hrev hgap
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hinv_mul : fundamentalMat π P * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hSM_inv : symmetrizedMarkov (fundamentalMat π P) π * symmetrizedMarkov M π = 1 := by
    rw [← symmetrizedMarkov_mul hπ.pos, hinv_mul, symmetrizedMarkov_one hπ.pos]
  let b := meanZeroEigenvectorBasis hP hrev hπ.pos
  set lam := meanZeroEigenvalues hP hrev hπ.pos j
  have hSM_M : symmetrizedMarkov M π *ᵥ ⇑(b j : EuclideanSpace ℝ S) =
      (1 - lam) • ⇑(b j : EuclideanSpace ℝ S) := by
    have hSM : symmetrizedMarkov M π =
        1 - symmetrizedMarkov P π + symmetrizedMarkov (stationaryProj π) π := by
      simp only [M, sub_sub_eq_add_sub, symmetrizedMarkov_sub, symmetrizedMarkov_add,
        symmetrizedMarkov_one hπ.pos]
      abel
    rw [hSM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      mulVec_meanZeroEigenvectorBasis hP hrev hπ.pos j,
      symmetrizedMarkov_stationaryProj_mulVec_meanZero hπ.pos (b j).2, add_zero]
    ext x; simp; ring
  have hmul := congrArg (fun A : Matrix S S ℝ ↦ A *ᵥ ⇑(b j : EuclideanSpace ℝ S)) hSM_inv
  rw [← Matrix.mulVec_mulVec, hSM_M, Matrix.mulVec_smul, Matrix.one_mulVec] at hmul
  have hne0 : 1 - lam ≠ 0 :=
    sub_ne_zero.mpr (meanZeroEigenvalues_lt_one hπ hP hrev hgap j).ne'
  ext x
  have hx := congrFun hmul x
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hne0]
  exact hx

/-- Asymptotic variance $v(f, P) = 2 \langle f, Z(P) f \rangle_\pi - \langle f, f \rangle_\pi$. -/
noncomputable def asympVar (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  2 * l2Inner π f (fundamentalMat π P *ᵥ f) - l2Inner π f f

lemma asympVar_def (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    asympVar π P f = 2 * l2Inner π f (fundamentalMat π P *ᵥ f) - l2Inner π f f := by rfl

private lemma asympVar_spectral_expansion {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    let w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hf⟩
    let b := meanZeroEigenvectorBasis hP hrev hπ.pos
    asympVar π P f =
      ∑ j, ((1 + meanZeroEigenvalues hP hrev hπ.pos j) /
        (1 - meanZeroEigenvalues hP hrev hπ.pos j)) * ⟪b j, w⟫ ^ 2 := by
  intro w b
  have hnorm : l2Inner π f f = ∑ j, ⟪b j, w⟫ ^ 2 :=
    (spectral_inner_expansion hP hrev hπ hf).1
  have hact : (symmetrizedMarkov (fundamentalMat π P) π).toEuclideanLin (w : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (fun x ↦ √(π x) * (fundamentalMat π P *ᵥ f) x) := by
    ext x
    simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply,
      mul_sum, w]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
      field_simp [hsy]
  have hw_sum : (w : EuclideanSpace ℝ S) = ∑ j, ⟪b j, w⟫ • (b j : EuclideanSpace ℝ S) := by
    simpa using congrArg (fun z : meanZeroSubmodule π ↦ (z : EuclideanSpace ℝ S))
      (b.sum_repr' w).symm
  have hZ_sum : (symmetrizedMarkov (fundamentalMat π P) π).toEuclideanLin (w : EuclideanSpace ℝ S) =
      ∑ j, ((1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) * ⟪b j, w⟫) •
        (b j : EuclideanSpace ℝ S) := by
    conv_lhs => rw [hw_sum]
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    have hbj : (symmetrizedMarkov (fundamentalMat π P) π).toEuclideanLin
        (b j : EuclideanSpace ℝ S) =
        (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) • (b j : EuclideanSpace ℝ S) := by
      ext x
      simpa [toLpLin_apply] using
        congrFun (symmetrizedMarkov_fundamentalMat_basis hπ hP hrev hgap j) x
    rw [hbj, smul_smul, mul_comm]
  have hZf : l2Inner π f (fundamentalMat π P *ᵥ f) =
      ∑ j, (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) * ⟪b j, w⟫ ^ 2 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg f (fundamentalMat π P *ᵥ f), ← hact, hZ_sum]
    change ⟪(w : EuclideanSpace ℝ S), _⟫ = _
    rw [inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (b j : EuclideanSpace ℝ S)]
    change (1 / (1 - meanZeroEigenvalues hP hrev hπ.pos j)) * ⟪b j, w⟫ * ⟪b j, w⟫ = _
    ring
  rw [asympVar_def, hZf, hnorm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hne0 : 1 - meanZeroEigenvalues hP hrev hπ.pos j ≠ 0 :=
    sub_ne_zero.mpr (meanZeroEigenvalues_lt_one hπ hP hrev hgap j).ne'
  field_simp [hne0]
  ring

/-- Nonnegativity of asymptotic variance on mean-zero observables $f \in \ell^2_0(\pi)$. -/
theorem asympVar_nonneg {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    0 ≤ asympVar π P f := by
  rw [asympVar_spectral_expansion hπ hP hrev hgap hf]
  refine sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
  have habs := abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ.isProbDist hπ.pos j)
  have hlt := meanZeroEigenvalues_lt_one hπ hP hrev hgap j
  exact div_nonneg (by linarith [habs.1]) (by linarith)

/-- Equation \eqref{eq:varfvarqf}: $v(f, P) = v(Q f, Q P Q)$. -/
theorem asympVar_eq_conj {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (f : S → ℝ) :
    asympVar π P f = asympVar π (Q * P * Q) (Q *ᵥ f) := by
  have hQrev := isReversibleMeasure_of_isIsometricInvolution hπ hQ
  rw [asympVar_def, asympVar_def, fundamentalMat_conj_eq hπ hQ hQst]
  have h1 : l2Inner π (Q *ᵥ f) ((Q * fundamentalMat π P * Q) *ᵥ (Q *ᵥ f)) =
      l2Inner π f (fundamentalMat π P *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQ.mul_self, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, l2Inner_mulVec_eq hQrev, Matrix.mulVec_mulVec, hQ.mul_self,
      Matrix.one_mulVec]
  have h2 : l2Inner π (Q *ᵥ f) (Q *ᵥ f) = l2Inner π f f := by
    rw [l2Inner_mulVec_eq hQrev, Matrix.mulVec_mulVec, hQ.mul_self, Matrix.one_mulVec]
  rw [h1, h2]

private lemma variational_eq_asympVar_sub_dirichlet {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π (fundamentalMat π P *ᵥ f) (fun _ ↦ 1) = 0 ∧
      ∀ g : S → ℝ,
        4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f =
          asympVar π P f - 2 * P.dirichletEnergy π (g - fundamentalMat π P *ᵥ f) := by
  set g₀ : S → ℝ := fundamentalMat π P *ᵥ f
  set M : Matrix S S ℝ := 1 - (P - stationaryProj π)
  have hunit : IsUnit M := isUnit_one_sub_sub_stationaryProj hπ hP hrev hgap
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hMg0 : M *ᵥ g₀ = f := by
    rw [show M *ᵥ g₀ = (M * fundamentalMat π P) *ᵥ f from Matrix.mulVec_mulVec f M _,
      fundamentalMat_def, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hg0_mean : l2Inner π g₀ (fun _ ↦ 1) = 0 := by
    have h1 : l2Inner π (M *ᵥ g₀) (fun _ ↦ 1) = l2Inner π g₀ (fun _ ↦ 1) := by
      have hMmul : M *ᵥ g₀ = g₀ - P *ᵥ g₀ + stationaryProj π *ᵥ g₀ := by
        simp only [M, sub_sub_eq_add_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
        abel
      rw [hMmul, l2Inner_add_left, l2Inner_comm π (g₀ - P *ᵥ g₀), l2Inner_sub_right,
        l2Inner_comm π (fun _ ↦ 1) g₀, l2Inner_comm π (fun _ ↦ 1) (P *ᵥ g₀),
        l2Inner_mulVec_eq hrev]
      have hP1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = fun _ ↦ 1 := by
        ext x; simp [Matrix.mulVec, dotProduct, hP.row_sum x]
      have hStatProj_g : stationaryProj π *ᵥ g₀ = fun _ ↦ l2Inner π g₀ (fun _ ↦ 1) := by
        ext x
        simp [Matrix.mulVec, dotProduct, stationaryProj_apply, l2Inner_def]
      rw [hP1, sub_self, zero_add, hStatProj_g]
      simp [l2Inner_def, ← sum_mul, hπ.sum_eq_one]
    rw [← h1, hMg0, hf]
  have h1Pg0 : g₀ - P *ᵥ g₀ = f := by
    have hStatProj_g : stationaryProj π *ᵥ g₀ = 0 := by
      ext x
      have : (stationaryProj π *ᵥ g₀) x = l2Inner π g₀ (fun _ ↦ 1) := by
        simp [Matrix.mulVec, dotProduct, stationaryProj_apply, l2Inner_def]
      rw [this, hg0_mean]; rfl
    have hMmul : M *ᵥ g₀ = g₀ - P *ᵥ g₀ + stationaryProj π *ᵥ g₀ := by
      simp only [M, sub_sub_eq_add_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      abel
    rw [hMmul, hStatProj_g, add_zero] at hMg0
    exact hMg0
  refine ⟨hg0_mean, fun g ↦ ?_⟩
  set h := g - g₀
  have hg : g = g₀ + h := by simp [h]
  have hE : P.dirichletEnergy π g =
      P.dirichletEnergy π g₀ + 2 * P.dirichletForm π h g₀ + P.dirichletEnergy π h := by
    rw [hg, dirichletEnergy_def, dirichletForm_add_left, dirichletForm_add_right,
      dirichletForm_add_right, dirichletForm_symm hrev g₀ h, ← dirichletEnergy_def,
      ← dirichletEnergy_def]
    ring
  have hEg0 : P.dirichletEnergy π g₀ = l2Inner π f g₀ := by
    rw [dirichletEnergy_def, dirichletForm_def, h1Pg0, l2Inner_comm]
  have hFh : P.dirichletForm π h g₀ = l2Inner π f h := by
    rw [dirichletForm_def, h1Pg0, l2Inner_comm]
  have hfg : l2Inner π f g = l2Inner π f g₀ + l2Inner π f h := by
    rw [hg, l2Inner_add_right]
  rw [hE, hEg0, hFh, hfg, asympVar_def]
  ring

/-- Variational characterization of asymptotic variance (Equation \eqref{eq:asympvvar}):
$v(f, P) = \sup_{g \in \ell^2_0(\pi)} (4 \langle f, g \rangle_\pi - 2 \mathcal{E}_{P, \pi}(g)
- \langle f, f \rangle_\pi)$. -/
theorem asympVar_eq_sSup {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    asympVar π P f =
      sSup {r : ℝ | ∃ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 ∧
        r = 4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f} := by
  obtain ⟨hg0_mean, hcomplete⟩ := variational_eq_asympVar_sub_dirichlet hπ hP hrev hgap hf
  set g₀ : S → ℝ := fundamentalMat π P *ᵥ f
  have hmem : asympVar π P f ∈
      {r : ℝ | ∃ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 ∧
        r = 4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f} := by
    refine ⟨g₀, hg0_mean, ?_⟩
    rw [hcomplete g₀, sub_self, dirichletEnergy_zero, mul_zero, sub_zero]
  have hub : ∀ r ∈ {r : ℝ | ∃ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 ∧
      r = 4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f},
      r ≤ asympVar π P f := by
    rintro _ ⟨g, _, rfl⟩
    rw [hcomplete g]
    have hnn := dirichletEnergy_nonneg hP (hrev.isStationaryMeasure hP) hπ.nonneg (g - g₀)
    linarith
  exact le_antisymm (le_csSup ⟨asympVar π P f, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)

/-- Worst-case asymptotic variance $V(P) = \sup \{v(f, P) \mid f \in \ell^2_0(\pi),
\|f\|_\pi = 1\}$. -/
noncomputable def worstAsympVar (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧ l2Inner π f f = 1 ∧
    r = asympVar π P f}

lemma worstAsympVar_def (π : S → ℝ) (P : Matrix S S ℝ) :
    worstAsympVar π P =
      sSup {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧ l2Inner π f f = 1 ∧
        r = asympVar π P f} := by rfl

/-- Equation \eqref{eq:worstasympvar}: for a reversible chain $P$ on a nontrivial finite space
with $\lambda_2(P) < 1$, $V(P) = (1 + \lambda_2(P)) / (1 - \lambda_2(P))$. -/
theorem worstAsympVar_eq_one_add_div_one_sub [Nontrivial S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1) :
    worstAsympVar π P = (1 + P.secondEigenvalue) / (1 - P.secondEigenvalue) := by
  set rhs := (1 + P.secondEigenvalue) / (1 - P.secondEigenvalue)
  have hub : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧ l2Inner π f f = 1 ∧
      r = asympVar π P f}, r ≤ rhs := by
    rintro _ ⟨f, hfmean, hfnorm, rfl⟩
    rw [asympVar_spectral_expansion hπ hP hrev hgap hfmean]
    have hsum1 : ∑ j, ⟪meanZeroEigenvectorBasis hP hrev hπ.pos j,
        (⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
          (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hfmean⟩ :
            meanZeroSubmodule π)⟫ ^ 2 = 1 := by
      rw [← (spectral_inner_expansion hP hrev hπ hfmean).1, hfnorm]
    calc ∑ j, ((1 + meanZeroEigenvalues hP hrev hπ.pos j) /
            (1 - meanZeroEigenvalues hP hrev hπ.pos j)) *
            ⟪meanZeroEigenvectorBasis hP hrev hπ.pos j,
              (⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
                (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hfmean⟩ :
                  meanZeroSubmodule π)⟫ ^ 2
        ≤ ∑ j, rhs * ⟪meanZeroEigenvectorBasis hP hrev hπ.pos j,
            (⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
              (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr hfmean⟩ :
                meanZeroSubmodule π)⟫ ^ 2 := by
          refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine one_add_div_one_sub_mono ?_ hgap
          rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos]
          exact le_sup' _ (mem_univ j)
      _ = rhs := by rw [← mul_sum, hsum1, mul_one]
  have hmem : rhs ∈ {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧ l2Inner π f f = 1 ∧
      r = asympVar π P f} := by
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hP hrev hπ.pos)
    obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hP hrev hπ j₀
    have hlam : meanZeroEigenvalues hP hrev hπ.pos j₀ = P.secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos, hj₀]
    rw [hlam] at hfeig
    refine ⟨f, hfmean, hfnorm, ?_⟩
    have hM := isUnit_one_sub_sub_stationaryProj hπ hP hrev hgap
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
    have hStatProj_f : stationaryProj π *ᵥ f = 0 := by
      ext x
      have : (stationaryProj π *ᵥ f) x = l2Inner π f (fun _ ↦ 1) := by
        simp [Matrix.mulVec, dotProduct, stationaryProj_apply, l2Inner_def]
      rw [this, hfmean]; rfl
    have hMf : (1 - (P - stationaryProj π)) *ᵥ f = (1 - P.secondEigenvalue) • f := by
      rw [sub_sub_eq_add_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        hStatProj_f, add_zero, hfeig]
      ext x; simp; ring
    have hZf : fundamentalMat π P *ᵥ f = (1 / (1 - P.secondEigenvalue)) • f := by
      have h := congrArg (fun v : S → ℝ ↦ fundamentalMat π P *ᵥ v) hMf
      rw [Matrix.mulVec_mulVec, fundamentalMat_def, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.mulVec_smul] at h
      ext x
      have hx := congrFun h x
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [fundamentalMat_def, one_div, eq_inv_mul_iff_mul_eq₀ (by linarith)]
      exact hx.symm
    rw [asympVar_def, hZf, l2Inner_smul_right, hfnorm, mul_one]
    have hne : 1 - P.secondEigenvalue ≠ 0 := by linarith
    dsimp only [rhs]; field_simp [hne]; ring
  rw [worstAsympVar_def]
  exact le_antisymm (csSup_le ⟨rhs, hmem⟩ hub) (le_csSup ⟨rhs, hub⟩ hmem)

/-- Average-case asymptotic variance (Equation \eqref{eq:averageasympvar}):
$\overline{v}(P) = \int_{f \in \ell^2_0(\pi), \|f\|_\pi = 1} v(f, P)\, dS(f)$,
integrated against the uniform probability measure on the unit sphere of `meanZeroSubmodule π`. -/
noncomputable def avgAsympVar (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  ∫ u : Metric.sphere (0 : meanZeroSubmodule π) 1,
    asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))
    ∂TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π)

lemma avgAsympVar_def (π : S → ℝ) (P : Matrix S S ℝ) :
    avgAsympVar π P =
      ∫ u : Metric.sphere (0 : meanZeroSubmodule π) 1,
        asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))
        ∂TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π) := by rfl

private lemma continuous_asympVar_sphere (π : S → ℝ) (P : Matrix S S ℝ) :
    Continuous (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))) := by
  have hcoord : ∀ x : S, Continuous (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      (u.1 : EuclideanSpace ℝ S) x / √(π x)) := fun x ↦
    ((PiLp.continuous_apply 2 (fun _ : S ↦ ℝ) x).comp
      (continuous_subtype_val.comp continuous_subtype_val)).div_const _
  have hsum : ∀ (s : Finset S) (f : S → Metric.sphere (0 : meanZeroSubmodule π) 1 → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | @insert i s hi ih =>
      intro f hf
      have h1 : Continuous (fun u ↦ f i u + ∑ j ∈ s, f j u) :=
        (hf i (Finset.mem_insert_self i s)).add
          (ih f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using h1
  simp only [asympVar_def, l2Inner_def, Matrix.mulVec, dotProduct]
  refine Continuous.sub (continuous_const.mul ?_) ?_
  · refine hsum Finset.univ _ fun x _ ↦
      continuous_const.mul ((hcoord x).mul (hsum Finset.univ _ fun y _ ↦
        continuous_const.mul (hcoord y)))
  · refine hsum Finset.univ _ fun x _ ↦
      continuous_const.mul ((hcoord x).mul (hcoord x))

private lemma integrable_asympVar_sphere (π : S → ℝ) (P : Matrix S S ℝ) :
    Integrable (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)))
      (TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π)) :=
  (continuous_asympVar_sphere π P).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [DecidableEq S] in
private lemma mem_meanZero_of_sphere {π : S → ℝ} (hπ : FullSupportProbDist π)
    (u : Metric.sphere (0 : meanZeroSubmodule π) 1) :
    l2Inner π (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)) (fun _ ↦ 1) = 0 := by
  have hmul : (WithLp.toLp 2 (fun x ↦ √(π x) * ((u.1 : EuclideanSpace ℝ S) x / √(π x))) :
      EuclideanSpace ℝ S) = (u.1 : EuclideanSpace ℝ S) := by
    ext x; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ.pos x)).ne'
  rw [← mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg, hmul]
  exact u.1.2

/-- Nonnegativity of average-case asymptotic variance $\overline{v}(P) \ge 0$. -/
theorem avgAsympVar_nonneg {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1) :
    0 ≤ avgAsympVar π P := by
  rw [avgAsympVar_def]
  exact integral_nonneg fun u ↦
    asympVar_nonneg hπ hP hrev hgap (mem_meanZero_of_sphere hπ u)

private noncomputable def isometryOfInvolution {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    meanZeroSubmodule π ≃ₗᵢ[ℝ] meanZeroSubmodule π := by
  have hQrev := isReversibleMeasure_of_isIsometricInvolution hπ hQ
  let T := symmetrizedMarkovRestrict hQst hQrev hπ.pos
  have hT2 : ∀ u : meanZeroSubmodule π, T (T u) = u := by
    intro u
    apply Subtype.ext
    ext x
    have hsq : symmetrizedMarkov Q π * symmetrizedMarkov Q π = 1 := by
      rw [← symmetrizedMarkov_mul hπ.pos, hQ.mul_self, symmetrizedMarkov_one hπ.pos]
    change (symmetrizedMarkov Q π *ᵥ (symmetrizedMarkov Q π *ᵥ ⇑(u : EuclideanSpace ℝ S))) x =
      (u : EuclideanSpace ℝ S) x
    rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
  have hnorm : ∀ u : meanZeroSubmodule π, ‖T u‖ = ‖u‖ := by
    intro u
    have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        isSymmetric_symmetrizedMarkovRestrict hQst hQrev hπ.pos u (T u), hT2 u]
    nlinarith [norm_nonneg (T u), norm_nonneg u]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap T T (LinearMap.ext hT2) (LinearMap.ext hT2)
      norm_map' := hnorm }

/-- Similarity invariance of average-case asymptotic variance:
$\overline{v}(Q P Q) = \overline{v}(P)$. -/
theorem avgAsympVar_conj_eq {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    avgAsympVar π (Q * P * Q) = avgAsympVar π P := by
  let eQ := isometryOfInvolution hπ hQ hQst
  let g : Metric.sphere (0 : meanZeroSubmodule π) 1 →
      Metric.sphere (0 : meanZeroSubmodule π) 1 :=
    Subtype.map eQ (fun x hx ↦ by simpa using hx)
  have hmap : (TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π)).map g =
      TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π) :=
    LinearIsometryEquiv.map_uniformSphereMeasure eQ
  have hQ_act : ∀ u : Metric.sphere (0 : meanZeroSubmodule π) 1,
      (fun x ↦ ((g u).1 : EuclideanSpace ℝ S) x / √(π x)) =
        Q *ᵥ (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)) := by
    intro u
    ext x
    have h1 : ((g u).1 : EuclideanSpace ℝ S) x =
        (symmetrizedMarkov Q π *ᵥ ⇑(u.1 : EuclideanSpace ℝ S)) x := rfl
    rw [h1, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simp only [symmetrizedMarkov_apply]
    have hterm : ∀ y : S, √(π x) * Q x y / √(π y) * (u.1 : EuclideanSpace ℝ S) y =
        √(π x) * (Q x y * ((u.1 : EuclideanSpace ℝ S) y / √(π y))) := fun y ↦ by ring
    simp_rw [hterm, ← mul_sum]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hπ.pos x)).ne'
  have hrhs : avgAsympVar π P =
      ∫ u : Metric.sphere (0 : meanZeroSubmodule π) 1,
        asympVar π P (fun x ↦ ((g u).1 : EuclideanSpace ℝ S) x / √(π x))
        ∂TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π) := by
    conv_lhs => rw [avgAsympVar_def, ← hmap]
    exact integral_map (eQ.continuous.subtype_map _).measurable.aemeasurable
      (continuous_asympVar_sphere π P).aestronglyMeasurable
  rw [avgAsympVar_def, hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hQ_act u]
  have h := asympVar_eq_conj hπ hQ hQst (P := Q * P * Q)
    (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))
  rwa [conj_conj_eq hQ.mul_self] at h

end AsymptoticVariance

/-! ### 2. Proposition 3.6: Asymptotic Variance Comparisons -/

section Prop36

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Proposition 3.6 (`prop:compareasympv`): for reversible $P$ with $\lambda_2(P) < 1$,
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, $\alpha \in [0, 1]$, and $f \in \ell^2_0(\pi)$,
$v(f, \overline{P}_\alpha(Q)) \le \alpha v(f, P) + (1 - \alpha) v(Q f, P)$. -/
theorem asympVar_piQMix_le {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    asympVar π (piQMix α Q P) f ≤ α * asympVar π P f + (1 - α) * asympVar π P (Q *ᵥ f) := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  have hMgap : (piQMix α Q P).secondEigenvalue < 1 :=
    (secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα0 hα1).trans_lt hgap
  have hQPQst := isStochasticMatrix_conj hP hQst
  have hQPQrev := isReversibleMeasure_conj hπ hrev hQ
  have hQPQgap : (Q * P * Q).secondEigenvalue < 1 := by
    rw [secondEigenvalue_conj_eq hQ.mul_self]; exact hgap
  rw [asympVar_eq_sSup hπ hMst hMrev hMgap hf]
  have hne : {r : ℝ | ∃ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 ∧
      r = 4 * l2Inner π f g - 2 * (piQMix α Q P).dirichletEnergy π g - l2Inner π f f}.Nonempty :=
    ⟨4 * l2Inner π f 0 - 2 * (piQMix α Q P).dirichletEnergy π 0 - l2Inner π f f,
      0, by simp [l2Inner_def], rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨g, _, rfl⟩
  have hdir_mix : (piQMix α Q P).dirichletEnergy π g =
      α * P.dirichletEnergy π g + (1 - α) * (Q * P * Q).dirichletEnergy π g := by
    simp only [dirichletEnergy_def, dirichletForm_def, l2Inner_sub_right, l2Inner_piQMix_mulVec]
    ring
  have h1 : 4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f ≤ asympVar π P f := by
    rw [(variational_eq_asympVar_sub_dirichlet hπ hP hrev hgap hf).2 g]
    have hnn := dirichletEnergy_nonneg hP (hrev.isStationaryMeasure hP) hπ.nonneg
      (g - fundamentalMat π P *ᵥ f)
    linarith
  have h2 : 4 * l2Inner π f g - 2 * (Q * P * Q).dirichletEnergy π g - l2Inner π f f ≤
      asympVar π (Q * P * Q) f := by
    rw [(variational_eq_asympVar_sub_dirichlet hπ hQPQst hQPQrev hQPQgap hf).2 g]
    have hnn := dirichletEnergy_nonneg hQPQst (hQPQrev.isStationaryMeasure hQPQst) hπ.nonneg
      (g - fundamentalMat π (Q * P * Q) *ᵥ f)
    linarith
  have hconj_v : asympVar π (Q * P * Q) f = asympVar π P (Q *ᵥ f) := by
    have h := asympVar_eq_conj hπ hQ hQst (P := Q * P * Q) f
    rwa [conj_conj_eq hQ.mul_self] at h
  rw [hconj_v] at h2
  have hsplit : 4 * l2Inner π f g - 2 * (piQMix α Q P).dirichletEnergy π g - l2Inner π f f =
      α * (4 * l2Inner π f g - 2 * P.dirichletEnergy π g - l2Inner π f f) +
        (1 - α) * (4 * l2Inner π f g - 2 * (Q * P * Q).dirichletEnergy π g - l2Inner π f f) := by
    rw [hdir_mix]; ring
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hα0)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hα1))

private lemma asympVar_neg (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    asympVar π P (-f) = asympVar π P f := by
  simp only [asympVar_def, l2Inner_def, Matrix.mulVec_neg, Pi.neg_apply]
  congr 1
  · congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  · exact sum_congr rfl fun _ _ ↦ by ring

/-- Proposition 3.6 (`prop:compareasympv`): when $Q f = \pm f$,
$v(f, \overline{P}_\alpha(Q)) \le v(f, P)$ for all $\alpha \in [0, 1]$. -/
theorem asympVar_piQMix_le_of_eig {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0)
    (hQf : Q *ᵥ f = f ∨ Q *ᵥ f = -f) :
    asympVar π (piQMix α Q P) f ≤ asympVar π P f := by
  have h := asympVar_piQMix_le hπ hP hrev hgap hQ hQst hα0 hα1 hf
  rcases hQf with hpos | hneg
  · rw [hpos] at h; linarith
  · rw [hneg, asympVar_neg] at h; linarith

private lemma isLeast_piQMix_of_half_le {F : Matrix S S ℝ → ℝ}
    {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hle : ∀ M : Matrix S S ℝ, IsStochasticMatrix M → IsReversibleMeasure M π →
      M.secondEigenvalue < 1 → F (piQMix (1 / 2 : ℝ) Q M) ≤ F M) :
    IsLeast ((fun α : ℝ ↦ F (piQMix α Q P)) '' Set.Icc (0 : ℝ) 1)
      (F (permutedMixture π Q P)) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only; rw [piQMix_half_eq_permutedMixture hπ.pos hrev]
  · rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
    have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
    have hMgap : (piQMix α Q P).secondEigenvalue < 1 :=
      (secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα0 hα1).trans_lt hgap
    rw [← permutedMixture_piQMix hπ hrev hQ α, ← piQMix_half_eq_permutedMixture hπ.pos hMrev]
    exact hle _ hMst hMrev hMgap

/-- Proposition 3.6 (`prop:compareasympv`): when $Q f = \pm f$, $\alpha = 1/2$ minimizes
$v(f, \overline{P}_\alpha(Q))$ over $\alpha \in [0, 1]$. -/
theorem isLeast_asympVar_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0)
    (hQf : Q *ᵥ f = f ∨ Q *ᵥ f = -f) :
    IsLeast ((fun α : ℝ ↦ asympVar π (piQMix α Q P) f) '' Set.Icc (0 : ℝ) 1)
      (asympVar π (permutedMixture π Q P) f) :=
  isLeast_piQMix_of_half_le (F := fun M ↦ asympVar π M f) hπ hP hrev hgap hQ hQst
    fun _ hMst hMrev hMgap ↦
      asympVar_piQMix_le_of_eig hπ hMst hMrev hMgap hQ hQst (by norm_num) (by norm_num) hf hQf

end Prop36

/-! ### 3. Proposition 3.7: Worst-Case & Average-Case Speedup, Counterexample, and Repair -/

section Prop37

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Proposition 3.7 (`prop:asympvarspeedup`), worst-case speedup:
$V(\overline{P}_\alpha(Q)) \le V(P)$ for $\alpha \in [0, 1]$. -/
theorem worstAsympVar_piQMix_le [Nontrivial S] {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    worstAsympVar π (piQMix α Q P) ≤ worstAsympVar π P := by
  have hMst := isStochasticMatrix_piQMix hα0 hα1 hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  have hle := secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα0 hα1
  rw [worstAsympVar_eq_one_add_div_one_sub hπ hMst hMrev (hle.trans_lt hgap),
    worstAsympVar_eq_one_add_div_one_sub hπ hP hrev hgap]
  exact one_add_div_one_sub_mono hle hgap

/-- Proposition 3.7 (`prop:asympvarspeedup`), worst-case equality characterization:
for $\alpha \in (0, 1)$, $V(\overline{P}_\alpha(Q)) = V(P) \iff \lambda_2(\overline{P}_\alpha(Q))
= \lambda_2(P) \iff$ existence of a common $\lambda_2$-eigenvector. -/
theorem worstAsympVar_piQMix_eq_iff [Nontrivial S] {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (worstAsympVar π (piQMix α Q P) = worstAsympVar π P ↔
      (piQMix α Q P).secondEigenvalue = P.secondEigenvalue) ∧
    (worstAsympVar π (piQMix α Q P) = worstAsympVar π P ↔
      ∃ g : S → ℝ, g ≠ 0 ∧
        piQMix α Q P *ᵥ g = (piQMix α Q P).secondEigenvalue • g ∧
        P *ᵥ g = P.secondEigenvalue • g ∧
        (Q * P * Q) *ᵥ g = (Q * P * Q).secondEigenvalue • g) := by
  have hMst := isStochasticMatrix_piQMix hα.1.le hα.2.le hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  have hle := secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα.1.le hα.2.le
  have h1 : worstAsympVar π (piQMix α Q P) = worstAsympVar π P ↔
      (piQMix α Q P).secondEigenvalue = P.secondEigenvalue := by
    rw [worstAsympVar_eq_one_add_div_one_sub hπ hMst hMrev (hle.trans_lt hgap),
      worstAsympVar_eq_one_add_div_one_sub hπ hP hrev hgap]
    constructor
    · intro heq
      by_contra hne
      have hlt : (piQMix α Q P).secondEigenvalue < P.secondEigenvalue :=
        lt_of_le_of_ne hle hne
      exact (one_add_div_one_sub_strictMono hlt hgap).ne heq
    · intro heq; rw [heq]
  exact ⟨h1, h1.trans (secondEigenvalue_piQMix_eq_iff hπ hP hrev hQ hQst hα)⟩

/-- Sharp repaired PSD lower bound for Proposition 3.7 (`prop:asympvarspeedup`):
if $P$ is positive-semidefinite with $\lambda_2(P) < 1$ and $\alpha \in (0, 1)$, then
$\frac{1 + \max\{\alpha, 1 - \alpha\} \lambda_2(P)}{1 - \max\{\alpha, 1 - \alpha\} \lambda_2(P)}
\le V(\overline{P}_\alpha(Q)) \le V(P)$. -/
theorem psd_worstAsympVar_lower_bound_repaired [Nontrivial S] {π : S → ℝ}
    {P Q : Matrix S S ℝ} {α : ℝ} (hπ : FullSupportProbDist π)
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hgap : P.secondEigenvalue < 1)
    (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f))
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 + max α (1 - α) * P.secondEigenvalue) / (1 - max α (1 - α) * P.secondEigenvalue) ≤
      worstAsympVar π (piQMix α Q P) ∧
    worstAsympVar π (piQMix α Q P) ≤ worstAsympVar π P := by
  have hMst := isStochasticMatrix_piQMix hα.1.le hα.2.le hP hQst
  have hMrev := isReversibleMeasure_piQMix hπ hrev hQ α
  have hle := secondEigenvalue_piQMix_le hπ hP hrev hQ hQst hα.1.le hα.2.le
  have hMgap : (piQMix α Q P).secondEigenvalue < 1 := hle.trans_lt hgap
  have hge := max_mul_secondEigenvalue_le_piQMix hπ hP hrev hpsd hQ hQst hα.1.le hα.2.le
  refine ⟨?_, worstAsympVar_piQMix_le hπ hP hrev hgap hQ hQst hα.1.le hα.2.le⟩
  rw [worstAsympVar_eq_one_add_div_one_sub hπ hMst hMrev hMgap]
  exact one_add_div_one_sub_mono hge hMgap

/-- Proposition 3.7 (`prop:asympvarspeedup`), average-case speedup:
$\overline{v}(\overline{P}_\alpha(Q)) \le \overline{v}(P)$ for $\alpha \in [0, 1]$. -/
theorem avgAsympVar_piQMix_le {π : S → ℝ} {P Q : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    avgAsympVar π (piQMix α Q P) ≤ avgAsympVar π P := by
  set μ := TauCeti.Probability.uniformSphereMeasure (meanZeroSubmodule π)
  have hint_mix : Integrable (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      asympVar π (piQMix α Q P) (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))) μ :=
    integrable_asympVar_sphere π (piQMix α Q P)
  have hint_P : Integrable (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))) μ :=
    integrable_asympVar_sphere π P
  have hint_QPQ : Integrable (fun u : Metric.sphere (0 : meanZeroSubmodule π) 1 ↦
      asympVar π (Q * P * Q) (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))) μ :=
    integrable_asympVar_sphere π (Q * P * Q)
  have hpt : ∀ u : Metric.sphere (0 : meanZeroSubmodule π) 1,
      asympVar π (piQMix α Q P) (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)) ≤
        α * asympVar π P (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)) +
          (1 - α) * asympVar π (Q * P * Q) (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x)) := by
    intro u
    have h := asympVar_piQMix_le hπ hP hrev hgap hQ hQst hα0 hα1 (mem_meanZero_of_sphere hπ u)
    have hconj := asympVar_eq_conj hπ hQ hQst (P := Q * P * Q)
      (fun x ↦ (u.1 : EuclideanSpace ℝ S) x / √(π x))
    rw [conj_conj_eq hQ.mul_self] at hconj
    rwa [← hconj] at h
  have hmono := integral_mono hint_mix ((hint_P.const_mul α).add (hint_QPQ.const_mul (1 - α))) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hint_P.const_mul α) (hint_QPQ.const_mul (1 - α)),
    integral_const_mul, integral_const_mul] at hmono
  change avgAsympVar π (piQMix α Q P) ≤ α * avgAsympVar π P + (1 - α) * avgAsympVar π (Q * P * Q)
    at hmono
  rw [avgAsympVar_conj_eq hπ hQ hQst] at hmono
  linarith

/-- Proposition 3.7 (`prop:asympvarspeedup`): $\alpha = 1/2$ minimizes worst-case asymptotic
variance $V(\overline{P}_\alpha(Q))$ over $\alpha \in [0, 1]$. -/
theorem isLeast_worstAsympVar_piQMix [Nontrivial S] {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsLeast ((fun α : ℝ ↦ worstAsympVar π (piQMix α Q P)) '' Set.Icc (0 : ℝ) 1)
      (worstAsympVar π (permutedMixture π Q P)) :=
  isLeast_piQMix_of_half_le hπ hP hrev hgap hQ hQst fun _ hMst hMrev hMgap ↦
    worstAsympVar_piQMix_le hπ hMst hMrev hMgap hQ hQst (by norm_num) (by norm_num)

/-- Proposition 3.7 (`prop:asympvarspeedup`): $\alpha = 1/2$ minimizes average-case asymptotic
variance $\overline{v}(\overline{P}_\alpha(Q))$ over $\alpha \in [0, 1]$. -/
theorem isLeast_avgAsympVar_piQMix {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hgap : P.secondEigenvalue < 1)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsLeast ((fun α : ℝ ↦ avgAsympVar π (piQMix α Q P)) '' Set.Icc (0 : ℝ) 1)
      (avgAsympVar π (permutedMixture π Q P)) :=
  isLeast_piQMix_of_half_le hπ hP hrev hgap hQ hQst fun _ hMst hMrev hMgap ↦
    avgAsympVar_piQMix_le hπ hMst hMrev hMgap hQ hQst (by norm_num) (by norm_num)

end Prop37

/-! ### 4. Counterexample for Proposition 3.7 PSD Linear Lower Bound -/

section LowerBoundCounterexample

private noncomputable def psdCounterexampleBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun x y : Fin 4 ↦ if x.val / 2 = y.val / 2 then (1 / 2 : ℝ) else 0

private noncomputable def psdCounterexampleP : Matrix (Fin 4) (Fin 4) ℝ :=
  (4 / 5 : ℝ) • psdCounterexampleBlock +
    (1 / 5 : ℝ) • stationaryProj (fun _ : Fin 4 ↦ (1 / 4 : ℝ))

private def psdCounterexampleQ : Matrix (Fin 4) (Fin 4) ℝ :=
  (Equiv.swap (1 : Fin 4) 2).permMatrix ℝ

private lemma psdCounterexampleP_apply (x y : Fin 4) :
    psdCounterexampleP x y = if x.val / 2 = y.val / 2 then (9 / 20 : ℝ) else 1 / 20 := by
  simp only [psdCounterexampleP, psdCounterexampleBlock, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, stationaryProj_apply, smul_eq_mul]
  split_ifs <;> norm_num

private lemma secondEigenvalue_eq_of_meanZero_basis {P : Matrix (Fin 4) (Fin 4) ℝ}
    {π : Fin 4 → ℝ} (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) {r : ℝ}
    (hupper : ∀ f : Fin 4 → ℝ, l2Inner π f (fun _ ↦ 1) = 0 →
      l2Inner π f (P *ᵥ f) ≤ r * l2Inner π f f)
    {f₀ : Fin 4 → ℝ} (hf₀ne : f₀ ≠ 0) (hf₀mean : l2Inner π f₀ (fun _ ↦ 1) = 0)
    (hf₀eig : P *ᵥ f₀ = r • f₀) :
    P.secondEigenvalue = r := by
  apply le_antisymm
  · obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ.isProbDist)
      (meanZeroEigenvalues hP hrev hπ.pos)
    obtain ⟨f, _, hfmean, hfnorm, hfeig⟩ :=
      exists_unit_meanZero_eigenvector_of_idx hP hrev hπ j₀
    have hlam : meanZeroEigenvalues hP hrev hπ.pos j₀ = P.secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos, hj₀]
    rw [hlam] at hfeig
    have hu := hupper f hfmean
    rw [hfeig, l2Inner_smul_right, hfnorm, mul_one, mul_one] at hu
    exact hu
  · have hray := meanZero_rayleigh_le_secondEigenvalue hP hrev hπ hf₀mean
    rw [hf₀eig, l2Inner_smul_right] at hray
    have hpos := l2Inner_self_pos_of_ne_zero hπ.pos hf₀ne
    exact le_of_mul_le_mul_right hray hpos

/-- Counterexample refuting the literal PSD linear lower bound
$\max\{\alpha, 1 - \alpha\} V(P) \le V(\overline{P}_\alpha(Q))$ in Proposition 3.7
(`prop:asympvarspeedup`). On `Fin 4` with uniform $\pi$, the primitive positive-semidefinite
reversible chain $P = \frac{4}{5} B + \frac{1}{5} \Pi$ and swap involution $Q = Q_{(1\,2)}$
with $\alpha = 1/2$ satisfy all standing and local hypotheses while $V(P) = 9$ and
$V(\overline{P}_{1/2}(Q)) = 7/3 < 9/2 = \max\{1/2, 1 - 1/2\} V(P)$. -/
theorem not_psd_worstAsympVar_linear_lower_bound :
    ∃ (π : Fin 4 → ℝ) (P Q : Matrix (Fin 4) (Fin 4) ℝ) (α : ℝ),
      FullSupportProbDist π ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P π ∧
      P.IsPrimitive ∧
      (∀ f : Fin 4 → ℝ, 0 ≤ l2Inner π f (P *ᵥ f)) ∧
      IsIsometricInvolution π Q ∧
      IsStochasticMatrix Q ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      worstAsympVar π P = 9 ∧
      worstAsympVar π (piQMix α Q P) = 7 / 3 ∧
      ¬ (max α (1 - α) * worstAsympVar π P ≤ worstAsympVar π (piQMix α Q P)) := by
  let π : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let P := psdCounterexampleP
  let Q := psdCounterexampleQ
  have hP_apply : ∀ x y : Fin 4,
      P x y = if x.val / 2 = y.val / 2 then (9 / 20 : ℝ) else 1 / 20 :=
    psdCounterexampleP_apply
  have hπ : FullSupportProbDist π := by
    rw [fullSupportProbDist_def]
    refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [π], ?_⟩, fun _ ↦ by norm_num [π]⟩
    simp [π]
  have hPst : IsStochasticMatrix P := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [hP_apply]; split_ifs <;> norm_num
    · fin_cases x <;> simp [Fin.sum_univ_four, hP_apply] <;> norm_num
  have hPrev : IsReversibleMeasure P π := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [π, hP_apply]
  have hPpos : ∀ x y : Fin 4, 0 < P x y := by
    intro x y; rw [hP_apply]; split_ifs <;> norm_num
  have hPprim : P.IsPrimitive := by
    rw [Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]
    refine ⟨(Matrix.isIrreducible_iff_exists_pow_pos hPst.nonneg).mpr fun x y ↦
      ⟨1, Nat.one_pos, by simpa using hPpos x y⟩, ?_⟩
    rw [Matrix.isAperiodic_iff]
    intro x
    refine ⟨1, fun k hk ↦ ?_⟩
    have hpow_pos : ∀ m : ℕ, 1 ≤ m → ∀ a b : Fin 4, 0 < (P ^ m) a b := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        intro a b
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using hPpos a b
        · rw [pow_succ, Matrix.mul_apply]
          exact lt_of_lt_of_le (mul_pos (ih (Nat.one_le_iff_ne_zero.mpr hm0) a a) (hPpos a b))
            (single_le_sum (fun z _ ↦ mul_nonneg ((hPst.pow m).nonneg a z) (hPst.nonneg z b))
              (mem_univ a))
    exact hpow_pos k hk x x
  have hPpsd : ∀ f : Fin 4 → ℝ, 0 ≤ l2Inner π f (P *ᵥ f) := by
    intro f
    have hid : l2Inner π f (P *ᵥ f) =
        (1 / 10 : ℝ) * (f 0 + f 1) ^ 2 + (1 / 10 : ℝ) * (f 2 + f 3) ^ 2 +
          (1 / 80 : ℝ) * (f 0 + f 1 + f 2 + f 3) ^ 2 := by
      simp only [l2Inner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, π, hP_apply]
      norm_num; ring
    rw [hid]; positivity
  have hQboth : IsIsometricInvolution π Q ∧ IsStochasticMatrix Q := by
    rw [isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q]
    refine ⟨Equiv.swap (1 : Fin 4) 2,
      (isEquiProbInvolution_iff _ _).mpr ⟨fun x ↦ Equiv.swap_apply_self _ _ x, fun _ ↦ rfl⟩, rfl⟩
  have hlamP : P.secondEigenvalue = 4 / 5 := by
    refine secondEigenvalue_eq_of_meanZero_basis hπ hPst hPrev ?_
      (f₀ := fun x : Fin 4 ↦ if x.val / 2 = 0 then (1 : ℝ) else -1) ?_ ?_ ?_
    · intro f hfmean
      have hsum0 : f 0 + f 1 + f 2 + f 3 = 0 := by
        simp only [l2Inner_def, Fin.sum_univ_four, π, mul_one] at hfmean
        linarith
      have hdiff : (4 / 5 : ℝ) * l2Inner π f f - l2Inner π f (P *ᵥ f) =
          (1 / 10 : ℝ) * (f 0 - f 1) ^ 2 + (1 / 10 : ℝ) * (f 2 - f 3) ^ 2 -
            (1 / 80 : ℝ) * (f 0 + f 1 + f 2 + f 3) ^ 2 := by
        simp only [l2Inner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, π, hP_apply]
        norm_num; ring
      rw [hsum0] at hdiff
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 2 - f 3)]
    · intro h0
      have h := congrFun h0 0
      norm_num at h
    · simp only [l2Inner_def, Fin.sum_univ_four, π, mul_one]; norm_num
    · ext x
      fin_cases x <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hP_apply] <;>
        norm_num
  have hMapply : ∀ x y : Fin 4, piQMix (1 / 2 : ℝ) Q P x y =
      (if x.val / 2 = y.val / 2 then (9 / 40 : ℝ) else 1 / 40) +
        (if (Equiv.swap (1 : Fin 4) 2 x).val / 2 = (Equiv.swap (1 : Fin 4) 2 y).val / 2
          then (9 / 40 : ℝ) else 1 / 40) := by
    intro x y
    rw [piQMix_apply, hP_apply]
    have hQxy : (Q * P * Q) x y =
        P (Equiv.swap (1 : Fin 4) 2 x) (Equiv.swap (1 : Fin 4) 2 y) := by
      simp only [Q, psdCounterexampleQ, permMatrix_mul_apply,
        mul_permMatrix_apply, Equiv.symm_swap]
    rw [hQxy, hP_apply]
    split_ifs <;> norm_num
  have hMst := isStochasticMatrix_piQMix (α := 1 / 2) (by norm_num) (by norm_num) hPst hQboth.2
  have hMrev := isReversibleMeasure_piQMix hπ hPrev hQboth.1 (1 / 2 : ℝ)
  have hlamM : (piQMix (1 / 2 : ℝ) Q P).secondEigenvalue = 2 / 5 := by
    refine secondEigenvalue_eq_of_meanZero_basis hπ hMst hMrev ?_
      (f₀ := fun x : Fin 4 ↦ if x.val / 2 = 0 then (1 : ℝ) else -1) ?_ ?_ ?_
    · intro f hfmean
      have hsum0 : f 0 + f 1 + f 2 + f 3 = 0 := by
        simp only [l2Inner_def, Fin.sum_univ_four, π, mul_one] at hfmean
        linarith
      have hdiff : (2 / 5 : ℝ) * l2Inner π f f - l2Inner π f (piQMix (1 / 2 : ℝ) Q P *ᵥ f) =
          (1 / 40 : ℝ) * (f 0 - f 1 - f 2 + f 3) ^ 2 -
            (3 / 80 : ℝ) * (f 0 + f 1 + f 2 + f 3) ^ 2 := by
        simp only [l2Inner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, π, hMapply]
        norm_num [Equiv.swap_apply_def]; ring
      rw [hsum0] at hdiff
      nlinarith [sq_nonneg (f 0 - f 1 - f 2 + f 3)]
    · intro h0
      have h := congrFun h0 0
      norm_num at h
    · simp only [l2Inner_def, Fin.sum_univ_four, π, mul_one]; norm_num
    · ext x
      fin_cases x <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hMapply, Pi.smul_apply,
          smul_eq_mul, Equiv.swap_apply_def] <;>
        norm_num
  have hVP : worstAsympVar π P = 9 := by
    rw [worstAsympVar_eq_one_add_div_one_sub hπ hPst hPrev (by linarith), hlamP]
    norm_num
  have hVM : worstAsympVar π (piQMix (1 / 2 : ℝ) Q P) = 7 / 3 := by
    rw [worstAsympVar_eq_one_add_div_one_sub hπ hMst hMrev (by linarith), hlamM]
    norm_num
  refine ⟨π, P, Q, 1 / 2, hπ, hPst, hPrev, hPprim, hPpsd, hQboth.1, hQboth.2,
    ⟨by norm_num, by norm_num⟩, hVP, hVM, ?_⟩
  rw [hVP, hVM]
  norm_num

end LowerBoundCounterexample

end Papers.arxiv_2411_08295
