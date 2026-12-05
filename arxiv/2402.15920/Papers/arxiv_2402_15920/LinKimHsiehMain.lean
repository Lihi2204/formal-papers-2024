module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Michael P. Loss, "On an
   inequality of Lin, Kim and Hsieh and Strong Subadditivity", arXiv:2402.15920 (v1),
   https://arxiv.org/abs/2402.15920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15920.LinKimHsieh

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Proof of the Lin–Kim–Hsieh Operator Inequality

This module completes the proof of Theorem 1.1 (`\label{LKHTh}`, `\eqref{LKH1}`) and Remark 1.1
(`\label{Rem1}`) of Eric A. Carlen and Michael P. Loss, *"On an inequality of Lin, Kim and Hsieh
and Strong Subadditivity"* (`arXiv:2402.15920v1`):
$$\rho_1^{-1} \otimes \sigma_{23} \le \rho_{12}^{-1} \otimes \sigma_3.$$

## Main declarations

- `Papers.«arxiv-2402.15920».linKimHsieh_density_reg_of_le`: convex extension of Lemma 2.1
  (`\eqref{LKH5}`) to arbitrary density matrices $\rho_{12}$ (`main.tex` lines 641–642).
- `Papers.«arxiv-2402.15920».linKimHsieh_pureState_of_isUnit`: operator-inverse step `\eqref{LKH6}`
  and $\epsilon \to 0^+$ limit recovering `\eqref{LKH1}` for pure states $\sigma_{23}$ with
  invertible $\sigma_3$ (`main.tex` lines 642–645).
- `Papers.«arxiv-2402.15920».exists_tendsto_isUnitVec_isUnit_partialTraceLeft`: density of pure
  states on $d_2 \times d_3$ with invertible $\sigma_3$ when $|d_3| \le |d_2|$ (`main.tex` line
  645).
- `Papers.«arxiv-2402.15920».linKimHsieh_ineq_of_card_le`: `\eqref{LKH1}` under $|d_3| \le |d_2|$.
- `Papers.«arxiv-2402.15920».linKimHsieh_ineq`: **Theorem 1.1** (`\label{LKHTh}`, `\eqref{LKH1}`)
  for arbitrary finite index types $d_1, d_2, d_3$.
- `Papers.«arxiv-2402.15920».linKimHsieh_ineq_pos`: **Remark 1.1** (`\label{Rem1}`) extending
  `\eqref{LKH1}` to arbitrary positive definite $X > 0$ on $d_1 \times d_2$ and positive
  semidefinite $Y \ge 0$ on $d_2 \times d_3$.
- `Papers.«arxiv-2402.15920».remark1_proj_not_invertible_counterexample` and
  `Papers.«arxiv-2402.15920».remark1_orthCompl_proj_invertible`: counterexample and repaired
  orthogonal-complement projection for the dimension-embedding step in Remark 1.1 (`main.tex` lines
  611–614).

## Source correspondence

- `\label{LKHTh}` (`main.tex` lines 580–585, 640–646) & `\eqref{LKH1}`, `\eqref{LKH6}`:
  `linKimHsieh_density_reg_of_le`, `linKimHsieh_pureState_of_isUnit`,
  `exists_tendsto_isUnitVec_isUnit_partialTraceLeft`, `linKimHsieh_ineq_of_card_le`,
  `linKimHsieh_ineq`.
- `\label{Rem1}` (`main.tex` lines 607–615):
  `linKimHsieh_ineq_pos`, `linKimHsieh_ineq`, `remark1_proj_not_invertible_counterexample`,
  `remark1_orthCompl_proj_invertible`.
-/

public section

noncomputable section

open Filter Matrix Polynomial Topology
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2402_15920

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma inv_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n 𝕜) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  by_cases hA : IsUnit A
  · let _ : Invertible A := hA.invertible
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e fun k ↦ A (e i) k * A⁻¹ k (e j)]
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun₂ (Matrix.mul_inv_of_invertible A) (e i) (e j)
  · have hdetA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hsub : ¬ IsUnit (A.submatrix e e) := by
      intro h
      apply hA
      have hdet : IsUnit (A.submatrix e e).det := (Matrix.isUnit_iff_isUnit_det _).mp h
      change IsUnit (A.reindex e.symm e.symm).det at hdet
      rw [Matrix.det_reindex_self] at hdet
      exact (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    have hdetsub : ¬ IsUnit (A.submatrix e e).det :=
      mt (Matrix.isUnit_iff_isUnit_det _).mpr hsub
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdetA,
      Matrix.nonsing_inv_apply_not_isUnit _ hdetsub]
    ext i j
    simp

private lemma inv_kronecker [Fintype n] [DecidableEq n] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible B := hB.invertible
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul, Matrix.mul_inv_of_invertible, Matrix.mul_inv_of_invertible,
    one_kronecker_one]

private lemma inv_real_smul [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ : Invertible A := hA.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_inv_of_invertible]

private lemma kronecker_real_smul {m : Type*} (A : Matrix m m 𝕜) (c : ℝ) (B : Matrix n n 𝕜) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul, mul_left_comm]

private lemma real_smul_kronecker {m : Type*} (c : ℝ) (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul, mul_assoc]

private lemma sum_kronecker_left {ι m : Type*} (s : Finset ι) (f : ι → Matrix m m 𝕜)
    (B : Matrix n n 𝕜) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum_right {ι m : Type*} (A : Matrix m m 𝕜) (s : Finset ι)
    (g : ι → Matrix n n 𝕜) :
    A ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, A ⊗ₖ g i := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma partialTraceRight_sum {ι α₁ α₂ : Type*} [Fintype α₂] (s : Finset ι)
    (f : ι → Matrix (α₁ × α₂) (α₁ × α₂) 𝕜) :
    (∑ i ∈ s, f i).partialTraceRight = ∑ i ∈ s, (f i).partialTraceRight := by
  ext a b
  simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceLeft_sum {ι α₁ α₂ : Type*} [Fintype α₁] (s : Finset ι)
    (f : ι → Matrix (α₁ × α₂) (α₁ × α₂) 𝕜) :
    (∑ i ∈ s, f i).partialTraceLeft = ∑ i ∈ s, (f i).partialTraceLeft := by
  ext a b
  simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceRight_real_smul {α₁ α₂ : Type*} [Fintype α₂] (c : ℝ)
    (X : Matrix (α₁ × α₂) (α₁ × α₂) 𝕜) :
    (c • X).partialTraceRight = c • X.partialTraceRight := by
  ext a b
  simp [Matrix.partialTraceRight_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]

private lemma partialTraceLeft_real_smul {α₁ α₂ : Type*} [Fintype α₁] (c : ℝ)
    (X : Matrix (α₁ × α₂) (α₁ × α₂) 𝕜) :
    (c • X).partialTraceLeft = c • X.partialTraceLeft := by
  ext a b
  simp [Matrix.partialTraceLeft_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]

private lemma partialTraceRight_posDef_of_posDef {α₁ α₂ : Type*} [Fintype α₂] [Nonempty α₂]
    {X : Matrix (α₁ × α₂) (α₁ × α₂) 𝕜} (hX : X.PosDef) :
    X.partialTraceRight.PosDef := by
  have hrow (k : α₂) : (X.submatrix (·, k) (·, k)).PosDef :=
    hX.submatrix (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have heq : X.partialTraceRight = ∑ k : α₂, X.submatrix (·, k) (·, k) := by
    ext i j
    simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]
  rw [heq]
  exact PosDef.finset_sum Finset.univ_nonempty fun k _ ↦ hrow k

private lemma posSemidef_spectral_sum_pureState [Fintype n] {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) :
    ∃ (lam : n → ℝ) (u : n → n → 𝕜),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, IsUnitVec (u i)) ∧
      ρ = ∑ i : n, lam i • pureState (u i) := by
  classical
  set b := hρ.isHermitian.eigenvectorBasis
  set ev := hρ.isHermitian.eigenvalues
  refine ⟨ev, fun i ↦ (b i).ofLp, hρ.eigenvalues_nonneg, ?_, ?_⟩
  · intro i
    rw [isUnitVec_iff]
    have horth := orthonormal_iff_ite.mp b.orthonormal i i
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at horth
    rwa [dotProduct_comm] at horth
  · have hspec := hρ.isHermitian.spectral_theorem
    ext r s
    have hrs := congr_fun₂ hspec r s
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      IsHermitian.eigenvectorUnitary_apply, star_apply, RCLike.star_def,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply] at hrs
    rw [hrs, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, pureState_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
    ring

private lemma posSemidef_tendsto_of_tendsto {α ι : Type*} [Finite ι]
    {l : Filter α} [l.NeBot] {f g : α → Matrix ι ι 𝕜} {A B : Matrix ι ι 𝕜}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) (hle : ∀ᶠ t in l, f t ≤ g t) :
    A ≤ B := by
  have := Fintype.ofFinite ι
  have hsub : Tendsto (fun t ↦ g t - f t) l (𝓝 (B - A)) := hg.sub hf
  have hH : (B - A).IsHermitian := by
    ext i j
    have hentry (a b : ι) :
        Tendsto (fun t ↦ (g t - f t) a b) l (𝓝 ((B - A) a b)) := by
      have hc : Continuous (fun M : Matrix ι ι 𝕜 ↦ M a b) :=
        (continuous_apply b).comp (continuous_apply a)
      exact (hc.tendsto _).comp hsub
    have hconj : Tendsto (fun t ↦ star ((g t - f t) j i)) l (𝓝 (star ((B - A) j i))) :=
      (hentry j i).star
    have heq : ∀ᶠ t in l, star ((g t - f t) j i) = (g t - f t) i j := by
      filter_upwards [hle] with t ht
      exact (Matrix.le_iff.mp ht).isHermitian.apply i j
    exact tendsto_nhds_unique_of_eventuallyEq hconj (hentry i j) heq
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have hq :
      Tendsto (fun t ↦ RCLike.re (star x ⬝ᵥ (g t - f t) *ᵥ x)) l
        (𝓝 (RCLike.re (star x ⬝ᵥ (B - A) *ᵥ x))) := by
    have hc : Continuous (fun M : Matrix ι ι 𝕜 ↦ RCLike.re (star x ⬝ᵥ M *ᵥ x)) := by
      fun_prop
    exact (hc.tendsto _).comp hsub
  exact ge_of_tendsto hq (by
    filter_upwards [hle] with t ht
    exact (Matrix.le_iff.mp ht).re_dotProduct_nonneg x)

private lemma sum_le_sum_matrix {ι m : Type*} {s : Finset ι}
    {f g : ι → Matrix m m 𝕜} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun i hi ↦ Matrix.le_iff.mp (h i hi)

end Helpers

/-! ### 1. Convex Extension, Inverse Monotonicity (`\eqref{LKH6}`), and Pure-State Density -/

section CardLeProof

variable {𝕜 d₁ d₂ d₃ : Type*} [RCLike 𝕜] [Fintype d₂] [Fintype d₃]

/-- Convex extension of the regularized pure-state inequality: for any positive semidefinite matrix
$\rho_{12} \ge 0$ on $d_1 \times d_2$ (with $\rho_1 = \mathrm{tr}_2[\rho_{12}]$), any unit vector
`Φ : d₂ × d₃ → 𝕜` (`IsUnitVec Φ`) whose partial trace
$\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ is positive definite (`PosDef`), with
$X_{23}(\epsilon) = |\Phi\rangle\langle\Phi| + \epsilon(1 - |\Phi\rangle\langle\Phi|)$, and all
$0 < \epsilon \le (\lambda_{\min}(\sigma_3) / |d_2|)^2$,
$$\bigl(\rho_{12} \otimes \sigma_3^{-1}\bigr)|_{d_1 \times (d_2 \times d_3)} \le
  (1 + \sqrt{\epsilon})\bigl(\rho_1 \otimes X_{23}(\epsilon)^{-1}\bigr).$$ -/
theorem linKimHsieh_density_reg_of_le [Finite d₁] [DecidableEq d₂] [DecidableEq d₃] [Nonempty d₃]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.PosSemidef)
    {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ) (hσ3_pd : (pureState Φ).partialTraceLeft.PosDef)
    {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ (hσ3_pd.isHermitian.minEigenvalue / (Fintype.card d₂ : ℝ)) ^ 2) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e ≤
      (1 + Real.sqrt ε) • (ρ₁₂.partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹) := by
  have := Fintype.ofFinite d₁
  intro e
  obtain ⟨lam, u, hlam, _, hρ_eq⟩ := posSemidef_spectral_sum_pureState hρ₁₂
  have hlhs :
      (ρ₁₂ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e =
        ∑ i : d₁ × d₂, lam i •
          ((pureState (u i) ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e) := by
    rw [hρ_eq, sum_kronecker_left]
    ext p q
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, real_smul_kronecker]
  have hrhs :
      (1 + Real.sqrt ε) • (ρ₁₂.partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹) =
        ∑ i : d₁ × d₂, lam i •
          ((1 + Real.sqrt ε) • ((pureState (u i)).partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹)) := by
    rw [hρ_eq, partialTraceRight_sum, sum_kronecker_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialTraceRight_real_smul, real_smul_kronecker, smul_comm]
  rw [hlhs, hrhs]
  refine sum_le_sum_matrix fun i _ ↦ ?_
  exact smul_le_smul_of_nonneg_left
    (linKimHsieh_pureState_reg_of_le (u i) hΦ hσ3_pd hε hε_le) (hlam i)

/-- Pure-state Lin–Kim–Hsieh inequality via operator-inverse monotonicity and $\epsilon \to 0^+$:
for any invertible density matrix $\rho_{12}$ on $d_1 \times d_2$ (with
$\rho_1 = \mathrm{tr}_2[\rho_{12}]$) and any unit vector $\Phi : d_2 \times d_3 \to \mathbb{k}$
with $\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ invertible,
$$\rho_1^{-1} \otimes |\Phi\rangle\langle\Phi| \le
  \bigl(\rho_{12}^{-1} \otimes \sigma_3\bigr)|_{d_1 \times (d_2 \times d_3)}.$$ -/
theorem linKimHsieh_pureState_of_isUnit [Fintype d₁] [DecidableEq d₁] [DecidableEq d₂]
    [DecidableEq d₃]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ) (hσ3 : IsUnit (pureState Φ).partialTraceLeft) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState Φ ≤
      (ρ₁₂⁻¹ ⊗ₖ (pureState Φ).partialTraceLeft).submatrix e e := by
  intro e
  let _ : Nonempty d₂ := ⟨hΦ.nonempty.some.1⟩
  let _ : Nonempty d₃ := ⟨hΦ.nonempty.some.2⟩
  have hρ₁₂_pd : ρ₁₂.PosDef := hρ₁₂.posSemidef.posDef_iff_isUnit.mpr hρ₁₂_unit
  have hρ₁_pd : ρ₁₂.partialTraceRight.PosDef := partialTraceRight_posDef_of_posDef hρ₁₂_pd
  have hσ3_pd : (pureState Φ).partialTraceLeft.PosDef :=
    ((posSemidef_pureState Φ).partialTraceLeft).posDef_iff_isUnit.mpr hσ3
  set μ : ℝ := hσ3_pd.isHermitian.minEigenvalue
  have hμ_pos : 0 < μ := hσ3_pd.minEigenvalue_pos
  have hd2_pos : (0 : ℝ) < (Fintype.card d₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set ε₀ : ℝ := (μ / (Fintype.card d₂ : ℝ)) ^ 2
  have hε₀_pos : 0 < ε₀ := sq_pos_of_pos (div_pos hμ_pos hd2_pos)
  have hlkh6 : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 + Real.sqrt ε)⁻¹ • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ ε) ≤
        (ρ₁₂⁻¹ ⊗ₖ (pureState Φ).partialTraceLeft).submatrix e e := by
    intro ε hε hε_le
    have hreg := linKimHsieh_density_reg_of_le hρ₁₂.posSemidef hΦ hσ3_pd hε hε_le
    have hA_pd : ((ρ₁₂ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e).PosDef :=
      (hρ₁₂_pd.kronecker hσ3_pd.inv).submatrix e.injective
    have hinv := hA_pd.inv_le_inv hreg
    have hinv_lhs :
        (((ρ₁₂ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e))⁻¹ =
          (ρ₁₂⁻¹ ⊗ₖ (pureState Φ).partialTraceLeft).submatrix e e := by
      let _ : Invertible (pureState Φ).partialTraceLeft := hσ3.invertible
      rw [inv_submatrix_equiv, inv_kronecker hρ₁₂_unit hσ3_pd.inv.isUnit,
        Matrix.inv_inv_of_invertible]
    have h1_pos : 0 < 1 + Real.sqrt ε := by positivity
    have hX_pd : (regPureState Φ ε).PosDef := hΦ.posDef_regPureState hε
    have hinv_rhs :
        ((1 + Real.sqrt ε) • (ρ₁₂.partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹))⁻¹ =
          (1 + Real.sqrt ε)⁻¹ • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ ε) := by
      let _ : Invertible (regPureState Φ ε) := hX_pd.isUnit.invertible
      rw [inv_real_smul h1_pos.ne' (hρ₁_pd.isUnit.kronecker hX_pd.inv.isUnit),
        inv_kronecker hρ₁_pd.isUnit hX_pd.inv.isUnit, Matrix.inv_inv_of_invertible]
    rwa [hinv_lhs, hinv_rhs] at hinv
  have hcont_lhs :
      Tendsto (fun ε : ℝ ↦ (1 + Real.sqrt ε)⁻¹ • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ ε))
        (𝓝[>] (0 : ℝ)) (𝓝 ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState Φ)) := by
    have hc : Continuous (fun ε : ℝ ↦
        (1 + Real.sqrt ε)⁻¹ • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ ε)) := by
      have hc_reg : Continuous (fun ε : ℝ ↦ regPureState Φ ε) := by
        simp only [regPureState_def]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hc_kr : Continuous (fun ε : ℝ ↦ (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ ε) :=
        continuous_const.matrix_kronecker hc_reg
      have hc_sc : Continuous (fun ε : ℝ ↦ (1 + Real.sqrt ε)⁻¹) :=
        (continuous_const.add Real.continuous_sqrt).inv₀
          (fun ε ↦ (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg ε)).ne')
      exact hc_sc.smul hc_kr
    have h0 : (1 + Real.sqrt (0 : ℝ))⁻¹ • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ regPureState Φ 0) =
        (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState Φ := by
      simp
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine posSemidef_tendsto_of_tendsto (l := 𝓝[>] (0 : ℝ)) hcont_lhs tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  exact hlkh6 ε hε.1 hε.2.le

/-- Density of pure states with invertible reduced state: when $|d_3| \le |d_2|$, every unit vector
$\Phi : d_2 \times d_3 \to \mathbb{k}$ is the limit of a sequence of unit vectors $\Phi_k$ whose
reduced state $\sigma_3(\Phi_k) = \mathrm{tr}_2[|\Phi_k\rangle\langle\Phi_k|]$ is invertible. -/
theorem exists_tendsto_isUnitVec_isUnit_partialTraceLeft [DecidableEq d₃]
    (hcard : Fintype.card d₃ ≤ Fintype.card d₂) {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ) :
    ∃ Φseq : ℕ → d₂ × d₃ → 𝕜,
      (∀ k, IsUnitVec (Φseq k)) ∧
      (∀ k, IsUnit (pureState (Φseq k)).partialTraceLeft) ∧
      Tendsto Φseq atTop (𝓝 Φ) := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let J : Matrix d₂ d₃ 𝕜 := Matrix.of fun i₂ i₃ ↦ if i₂ = emb i₃ then 1 else 0
  have hJJ : Jᴴ * J = 1 := by
    ext i₃ j₃
    simp only [Matrix.mul_apply, conjTranspose_apply, J, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (emb i₃)]
    · simp [emb.injective.eq_iff]
    · intro i₂ _ hi₂
      simp [hi₂]
    · intro hmem
      exact absurd (Finset.mem_univ (emb i₃)) hmem
  set F : Matrix d₂ d₃ 𝕜 := bipartiteMatrix Φ
  let Mpoly : Matrix d₃ d₃ 𝕜[X] :=
    Matrix.of fun i₃ j₃ ↦
      ∑ i₂ : d₂,
        ((1 - Polynomial.X) * Polynomial.C (star (F i₂ i₃)) +
            Polynomial.X * Polynomial.C (star (J i₂ i₃))) *
          ((1 - Polynomial.X) * Polynomial.C (F i₂ j₃) +
            Polynomial.X * Polynomial.C (J i₂ j₃))
  let q : 𝕜[X] := Mpoly.det
  let Ft : ℝ → Matrix d₂ d₃ 𝕜 := fun t ↦ (1 - t) • F + t • J
  have hq_eval (t : ℝ) : q.eval (t : 𝕜) = ((Ft t)ᴴ * Ft t).det := by
    dsimp only [q]
    change Polynomial.evalRingHom (t : 𝕜) Mpoly.det = _
    rw [RingHom.map_det]
    congr 1
    ext i₃ j₃
    change Polynomial.evalRingHom (t : 𝕜) (Mpoly i₃ j₃) = _
    simp only [Mpoly, of_apply, map_sum, map_mul, map_add, map_sub, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, Ft, Matrix.mul_apply,
      conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
      star_add, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  have hq_one : q.eval 1 = 1 := by
    have h1 := hq_eval 1
    simp only [RCLike.ofReal_one, Ft, sub_self, zero_smul, zero_add, one_smul, hJJ, det_one] at h1
    exact h1
  have hq_ne_zero : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hq_one
    exact zero_ne_one hq_one
  have hfin_roots : {t : ℝ | q.eval (t : 𝕜) = 0}.Finite := by
    have hinj : Function.Injective (fun t : ℝ ↦ (t : 𝕜)) := RCLike.ofReal_injective
    have hsub :
        (fun t : ℝ ↦ (t : 𝕜)) '' {t : ℝ | q.eval (t : 𝕜) = 0} ⊆
          (q.roots.toFinset : Set 𝕜) := by
      rintro _ ⟨t, ht, rfl⟩
      exact Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne_zero).mpr ht))
    exact Set.Finite.of_finite_image ((q.roots.toFinset.finite_toSet).subset hsub)
      hinj.injOn
  have hex_δ : ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ → q.eval (t : 𝕜) ≠ 0 := by
    have hclosed : IsClosed ({t : ℝ | q.eval (t : 𝕜) = 0} \ {0}) :=
      (hfin_roots.subset Set.sdiff_subset).isClosed
    have h0_not_mem : (0 : ℝ) ∉ ({t : ℝ | q.eval (t : 𝕜) = 0} \ {0}) := by simp
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 h0_not_mem
    refine ⟨δ, hδ_pos, fun t ht_pos ht_lt heval ↦ ?_⟩
    have hdist : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt
    exact hball hdist ⟨heval, ht_pos.ne'⟩
  obtain ⟨δ, hδ_pos, hδ_ne⟩ := hex_δ
  let tseq : ℕ → ℝ := fun k ↦ min (δ / 2) ((k + 1 : ℝ)⁻¹)
  have ht_pos (k : ℕ) : 0 < tseq k := lt_min (half_pos hδ_pos) (by positivity)
  have ht_lt (k : ℕ) : tseq k < δ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht_tendsto : Tendsto tseq atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmin : Tendsto (fun k : ℕ ↦ min (δ / 2) ((k + 1 : ℝ)⁻¹)) atTop (𝓝 (min (δ / 2) 0)) :=
      (continuous_const.min continuous_id).tendsto _ |>.comp hinv
    simpa [min_eq_right (half_pos hδ_pos).le] using hmin
  let ψraw : ℕ → d₂ × d₃ → 𝕜 := fun k ij ↦ Ft (tseq k) ij.1 ij.2
  have hψraw_tendsto : Tendsto ψraw atTop (𝓝 Φ) := by
    rw [tendsto_pi_nhds]
    intro ⟨i₂, i₃⟩
    have hc : Continuous (fun t : ℝ ↦ ((1 - t) • F + t • J) i₂ i₃) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      fun_prop
    have h0 : ((1 - (0 : ℝ)) • F + (0 : ℝ) • J) i₂ i₃ = Φ (i₂, i₃) := by
      simp [F]
    exact h0 ▸ (hc.tendsto 0).comp ht_tendsto
  have hnorm_tendsto :
      Tendsto (fun k ↦ Real.sqrt (RCLike.re (star (ψraw k) ⬝ᵥ ψraw k))) atTop (𝓝 1) := by
    have hc : Continuous (fun v : d₂ × d₃ → 𝕜 ↦ Real.sqrt (RCLike.re (star v ⬝ᵥ v))) := by
      fun_prop
    have h1 : Real.sqrt (RCLike.re (star Φ ⬝ᵥ Φ)) = 1 := by
      rw [hΦ.star_dotProduct_self, RCLike.one_re, Real.sqrt_one]
    exact h1 ▸ (hc.tendsto Φ).comp hψraw_tendsto
  let _ : Nonempty d₃ := ⟨hΦ.nonempty.some.2⟩
  have hψraw_ne_zero (k : ℕ) : ψraw k ≠ 0 := by
    intro h0
    have hF0 : Ft (tseq k) = 0 := by
      ext i₂ i₃
      exact congr_fun h0 (i₂, i₃)
    have hdet0 : ((Ft (tseq k))ᴴ * Ft (tseq k)).det = 0 := by
      rw [hF0, conjTranspose_zero, Matrix.mul_zero, det_zero]
    exact hδ_ne (tseq k) (ht_pos k) (ht_lt k) ((hq_eval (tseq k)).trans hdet0)
  have hnorm_pos (k : ℕ) : 0 < Real.sqrt (RCLike.re (star (ψraw k) ⬝ᵥ ψraw k)) := by
    apply Real.sqrt_pos.mpr
    have hpsd := (posSemidef_pureState (ψraw k))
    have htr : (pureState (ψraw k)).trace = star (ψraw k) ⬝ᵥ ψraw k := trace_pureState (ψraw k)
    have hne_mat : pureState (ψraw k) ≠ 0 := by
      intro hp0
      apply hψraw_ne_zero k
      ext p
      have hpp := congr_fun₂ hp0 p p
      simp only [pureState_apply, Matrix.zero_apply, mul_eq_zero, star_eq_zero, or_self] at hpp
      exact hpp
    rw [← htr]
    exact hpsd.re_trace_pos_of_ne_zero hne_mat
  let nrm : ℕ → ℝ := fun k ↦ Real.sqrt (RCLike.re (star (ψraw k) ⬝ᵥ ψraw k))
  let Φseq : ℕ → d₂ × d₃ → 𝕜 := fun k ij ↦ ((nrm k)⁻¹ : ℝ) • ψraw k ij
  refine ⟨Φseq, ?_, ?_, ?_⟩
  · intro k
    rw [isUnitVec_iff]
    have him : RCLike.im (star (ψraw k) ⬝ᵥ ψraw k) = 0 := by
      rw [← trace_pureState]
      have htr := (isHermitian_pureState (ψraw k)).trace_eq_sum_eigenvalues
      rw [htr, map_sum]
      simp
    have hval : star (ψraw k) ⬝ᵥ ψraw k = ((nrm k ^ 2 : ℝ) : 𝕜) := by
      apply RCLike.ext
      · simp [nrm, Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp (hnorm_pos k)))]
      · simp [him]
    have hdot :
        star (Φseq k) ⬝ᵥ Φseq k = (((nrm k)⁻¹ ^ 2 : ℝ) : 𝕜) * (star (ψraw k) ⬝ᵥ ψraw k) := by
      simp only [Φseq, dotProduct, Pi.star_apply, RCLike.real_smul_eq_coe_mul, star_mul',
        RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hdot, hval, ← RCLike.ofReal_mul, ← mul_pow, inv_mul_cancel₀ (hnorm_pos k).ne', one_pow,
      RCLike.ofReal_one]
  · intro k
    have hbm : bipartiteMatrix (Φseq k) = ((nrm k)⁻¹ : 𝕜) • Ft (tseq k) := by
      ext i₂ i₃
      simp [Φseq, ψraw, RCLike.real_smul_eq_coe_mul]
    rw [partialTraceLeft_pureState, hbm, conjTranspose_smul, star_inv₀, RCLike.star_def,
      RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, transpose_smul,
      isUnit_iff_isUnit_det, det_smul, det_transpose, isUnit_iff_ne_zero]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · exact mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hnorm_pos k).ne'))
        (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hnorm_pos k).ne'))
    · rw [← hq_eval (tseq k)]
      exact hδ_ne (tseq k) (ht_pos k) (ht_lt k)
  · rw [tendsto_pi_nhds]
    intro p
    have hinv_one : Tendsto (fun k ↦ (nrm k)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hnorm_tendsto.inv₀ one_ne_zero
    rw [inv_one] at hinv_one
    have hp := (tendsto_pi_nhds.mp hψraw_tendsto) p
    simpa [Φseq] using hinv_one.smul hp

/-- Lin–Kim–Hsieh operator inequality under the dimension hypothesis $|d_3| \le |d_2|$: for any
invertible density matrix $\rho_{12}$ on $d_1 \times d_2$ (with $\rho_1 = \mathrm{tr}_2[\rho_{12}]$)
and any density matrix $\sigma_{23}$ on $d_2 \times d_3$ (with
$\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$),
$$\rho_1^{-1} \otimes \sigma_{23} \le
  \bigl(\rho_{12}^{-1} \otimes \sigma_3\bigr)|_{d_1 \times (d_2 \times d_3)}.$$ -/
theorem linKimHsieh_ineq_of_card_le [Fintype d₁] [DecidableEq d₁] [DecidableEq d₂]
    (hcard : Fintype.card d₃ ≤ Fintype.card d₂)
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≤
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
  classical
  intro e
  have hpure : ∀ Φ : d₂ × d₃ → 𝕜, IsUnitVec Φ →
      (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState Φ ≤
        (ρ₁₂⁻¹ ⊗ₖ (pureState Φ).partialTraceLeft).submatrix e e := by
    intro Φ hΦ
    obtain ⟨Φseq, hΦ_unit, hσ3_unit, hΦ_lim⟩ :=
      exists_tendsto_isUnitVec_isUnit_partialTraceLeft hcard hΦ
    have hc_pure : Continuous (fun ψ : d₂ × d₃ → 𝕜 ↦ pureState ψ) := by
      apply continuous_matrix
      intro i j
      simp only [pureState_apply]
      exact (continuous_apply i).mul (continuous_apply j).star
    have hc_ptL : Continuous (fun M : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜 ↦ M.partialTraceLeft) := by
      apply continuous_matrix
      intro i j
      simp only [partialTraceLeft_apply]
      fun_prop
    have hc_lhs :
        Tendsto (fun k ↦ (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState (Φseq k)) atTop
          (𝓝 ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState Φ)) :=
      (continuous_const.matrix_kronecker hc_pure).tendsto Φ |>.comp hΦ_lim
    have hc_sub : Continuous (fun M : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜 ↦
        M.submatrix e e) := by
      apply continuous_matrix
      intro i j
      exact continuous_apply_apply (e i) (e j)
    have hc_rhs :
        Tendsto (fun k ↦ (ρ₁₂⁻¹ ⊗ₖ (pureState (Φseq k)).partialTraceLeft).submatrix e e) atTop
          (𝓝 ((ρ₁₂⁻¹ ⊗ₖ (pureState Φ).partialTraceLeft).submatrix e e)) :=
      (hc_sub.comp (continuous_const.matrix_kronecker (hc_ptL.comp hc_pure))).tendsto Φ |>.comp
        hΦ_lim
    refine posSemidef_tendsto_of_tendsto hc_lhs hc_rhs ?_
    exact Eventually.of_forall fun k ↦
      linKimHsieh_pureState_of_isUnit hρ₁₂ hρ₁₂_unit (hΦ_unit k) (hσ3_unit k)
  obtain ⟨lam, v, hlam, hv_unit, hσ_eq⟩ := posSemidef_spectral_sum_pureState hσ₂₃.posSemidef
  have hlhs :
      (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ =
        ∑ i : d₂ × d₃, lam i • ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ pureState (v i)) := by
    rw [hσ_eq, kronecker_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ kronecker_real_smul _ _ _
  have hrhs :
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e =
        ∑ i : d₂ × d₃, lam i •
          ((ρ₁₂⁻¹ ⊗ₖ (pureState (v i)).partialTraceLeft).submatrix e e) := by
    rw [hσ_eq, partialTraceLeft_sum, kronecker_sum_right]
    ext p q
    simp only [submatrix_apply, Matrix.sum_apply, partialTraceLeft_real_smul,
      kronecker_real_smul, Matrix.smul_apply]
  rw [hlhs, hrhs]
  exact sum_le_sum_matrix fun i _ ↦
    smul_le_smul_of_nonneg_left (hpure (v i) (hv_unit i)) (hlam i)

end CardLeProof

/-! ### 2. Dimension Embedding (Remark 1.1), Theorem 1.1, and Positive Operators -/

section MainTheoremAndRemark

variable {𝕜 d₁ d₂ d₃ : Type*} [RCLike 𝕜]

/-- On $d_1 = \mathrm{Fin}\ 2$, $d_2 = \mathrm{Fin}\ 2$, and proper extension
$\widetilde{d}_2 = \mathrm{Fin}\ 2 \oplus \mathrm{Fin}\ 2$, let
$\rho_{12} = |d_1 \times d_2|^{-1} \cdot 1$ (an invertible density matrix on $d_1 \times d_2$), let
$\widetilde{\rho}_{12}$ be $\rho_{12}$ extended by $0$ off $d_2$, and let $P$ be the orthogonal
projection onto $\mathcal{H}_2$ inside $\widetilde{\mathcal{H}}_2$. Then $\widetilde{\rho}_{12}$ is
a density matrix on $d_1 \times \widetilde{d}_2$, and for every $\epsilon : \mathbb{R}$,
$\widetilde{\rho}_{12} + \epsilon (1_{d_1} \otimes P)$ is not invertible on
$d_1 \times \widetilde{d}_2$. -/
theorem remark1_proj_not_invertible_counterexample (ε : ℝ) :
    let ρ₁₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
      (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ • 1
    let eSum : Fin 2 × (Fin 2 ⊕ Fin 2) ≃ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) :=
      Equiv.prodSumDistrib (Fin 2) (Fin 2) (Fin 2)
    let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromBlocks 1 0 0 0
    let ρtilde : Matrix (Fin 2 × (Fin 2 ⊕ Fin 2)) (Fin 2 × (Fin 2 ⊕ Fin 2)) 𝕜 :=
      (Matrix.fromBlocks ρ₁₂ 0 0 0).submatrix eSum eSum
    ρ₁₂.IsDensityMatrix ∧ IsUnit ρ₁₂ ∧ ρtilde.IsDensityMatrix ∧
      ¬ IsUnit (ρtilde + ε • ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ P)) := by
  intro ρ₁₂ eSum P ρtilde
  have hρ₁₂_dens : ρ₁₂.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  have hρ₁₂_pd : ρ₁₂.PosDef := posDef_inv_card_smul_one
  refine ⟨hρ₁₂_dens, hρ₁₂_pd.isUnit, ?_, ?_⟩
  · rw [isDensityMatrix_submatrix_equiv]
    refine isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hρ₁₂_dens.isHermitian.fromBlocks conjTranspose_zero isHermitian_zero, fun x ↦ ?_⟩
      let x₁ : Fin 2 × Fin 2 → 𝕜 := x ∘ Sum.inl
      have hq : star x ⬝ᵥ Matrix.fromBlocks ρ₁₂ 0 0
            (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) *ᵥ x =
          star x₁ ⬝ᵥ ρ₁₂ *ᵥ x₁ := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁]
      rw [hq]
      exact hρ₁₂_dens.posSemidef.dotProduct_mulVec_nonneg x₁
    · simpa [Matrix.trace, Fintype.sum_sum_type] using hρ₁₂_dens.trace
  · intro hunit
    let v : Fin 2 × (Fin 2 ⊕ Fin 2) → 𝕜 := fun p ↦
      if p = (0, Sum.inr 0) then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      exact one_ne_zero (congr_fun h0 (0, Sum.inr 0))
    have hmul0 : (ρtilde + ε • ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ P)) *ᵥ v = 0 := by
      ext ⟨i₁, i₂₃⟩
      rw [mulVec, dotProduct, Fintype.sum_eq_single (0, Sum.inr (0 : Fin 2))]
      · cases i₂₃ with
        | inl i₂ => simp [ρtilde, eSum, P, v]
        | inr i₃ => simp [ρtilde, eSum, P, v]
      · intro p hp
        simp [v, hp]
    exact hv_ne (Matrix.mulVec_injective_of_isUnit hunit (by simpa using hmul0))

/-- If $\rho_{12}$ is positive definite on $d_1 \times d_2$ and $P_\perp$ is the orthogonal
projection onto $\mathcal{H}_2^\perp$ in $\widetilde{\mathcal{H}}_2 = d_2 \oplus d_3$ (equivalently
the block matrix $\mathrm{fromBlocks}\ \rho_{12}\ 0\ 0\ (\epsilon \cdot 1)$ under
$d_1 \times (d_2 \oplus d_3) \simeq (d_1 \times d_2) \oplus (d_1 \times d_3)$), then
$\widetilde{\rho}_{12} + \epsilon (1_{d_1} \otimes P_\perp)$ is positive definite (hence
invertible) for every $\epsilon > 0$. -/
theorem remark1_orthCompl_proj_invertible [Finite d₁] [Finite d₂] [Finite d₃]
    [DecidableEq d₁] [DecidableEq d₃]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    let eSum : d₁ × (d₂ ⊕ d₃) ≃ (d₁ × d₂) ⊕ (d₁ × d₃) := Equiv.prodSumDistrib d₁ d₂ d₃
    let ρtilde : Matrix (d₁ × (d₂ ⊕ d₃)) (d₁ × (d₂ ⊕ d₃)) 𝕜 :=
      (Matrix.fromBlocks ρ₁₂ 0 0 0).submatrix eSum eSum
    let Pperp : Matrix (d₂ ⊕ d₃) (d₂ ⊕ d₃) 𝕜 := Matrix.fromBlocks 0 0 0 1
    (ρtilde + ε • ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ Pperp)).PosDef := by
  have := Fintype.ofFinite d₁
  have := Fintype.ofFinite d₂
  have := Fintype.ofFinite d₃
  intro eSum ρtilde Pperp
  have heq :
      ρtilde + ε • ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ Pperp) =
        (Matrix.fromBlocks ρ₁₂ 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))).submatrix
          eSum eSum := by
    ext ⟨i₁, i₂₃⟩ ⟨j₁, j₂₃⟩
    cases i₂₃ with
    | inl i₂ =>
      cases j₂₃ with
      | inl j₂ => simp [ρtilde, Pperp, eSum]
      | inr j₃ => simp [ρtilde, Pperp, eSum]
    | inr i₃ =>
      cases j₂₃ with
      | inl j₂ => simp [ρtilde, Pperp, eSum]
      | inr j₃ =>
        by_cases h1 : i₁ = j₁ <;> by_cases h3 : i₃ = j₃ <;>
          simp [ρtilde, Pperp, eSum, h1, h3]
  rw [heq]
  have hblk_pd :
      (Matrix.fromBlocks ρ₁₂ 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hρ₁₂.isHermitian.fromBlocks conjTranspose_zero
      (isHermitian_one.smul (IsSelfAdjoint.all ε)), fun x hx ↦ ?_⟩
    let x₁ : d₁ × d₂ → 𝕜 := x ∘ Sum.inl
    let x₂ : d₁ × d₃ → 𝕜 := x ∘ Sum.inr
    have hsplit :
        star x ⬝ᵥ Matrix.fromBlocks ρ₁₂ 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) *ᵥ x =
          star x₁ ⬝ᵥ ρ₁₂ *ᵥ x₁ + star x₂ ⬝ᵥ (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) *ᵥ x₂ := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁, x₂]
    rw [hsplit]
    have hx_or : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext s
      cases s with
      | inl a => exact congr_fun hboth.1 a
      | inr b => exact congr_fun hboth.2 b
    have hε_pd : (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)).PosDef := PosDef.one.smul hε
    rcases hx_or with hx₁ | hx₂
    · exact add_pos_of_pos_of_nonneg
        ((posDef_iff_dotProduct_mulVec.mp hρ₁₂).2 hx₁)
        (hε_pd.posSemidef.dotProduct_mulVec_nonneg x₂)
    · exact add_pos_of_nonneg_of_pos
        (hρ₁₂.posSemidef.dotProduct_mulVec_nonneg x₁)
        ((posDef_iff_dotProduct_mulVec.mp hε_pd).2 hx₂)
  exact hblk_pd.submatrix eSum.injective

/-- **Lin–Kim–Hsieh inequality for positive operators**: for arbitrary finite index types
$d_1, d_2, d_3$, if $X \in \mathrm{Matrix}\ (d_1 \times d_2)\ (d_1 \times d_2)\ \mathbb{k}$ is
positive definite (with $X_1 = \mathrm{tr}_2[X]$) and
$Y \in \mathrm{Matrix}\ (d_2 \times d_3)\ (d_2 \times d_3)\ \mathbb{k}$ is positive semidefinite
(with $Y_3 = \mathrm{tr}_2[Y]$), then
$$X_1^{-1} \otimes Y \le \bigl(X^{-1} \otimes Y_3\bigr)|_{d_1 \times (d_2 \times d_3)}.$$ -/
theorem linKimHsieh_ineq_pos [Fintype d₁] [Fintype d₂] [Finite d₃] [DecidableEq d₁] [DecidableEq d₂]
    {X : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hX : X.PosDef)
    {Y : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hY : Y.PosSemidef) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (X.partialTraceRight)⁻¹ ⊗ₖ Y ≤ (X⁻¹ ⊗ₖ Y.partialTraceLeft).submatrix e e := by
  classical
  have := Fintype.ofFinite d₃
  intro e
  by_cases hY0 : Y = 0
  · subst hY0
    have hpt0 : (0 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜).partialTraceLeft = 0 := by
      ext i j; simp
    rw [kronecker_zero, hpt0, kronecker_zero]
    have hsub0 : (0 : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜).submatrix e e = 0 := by
      ext p q; simp
    rw [hsub0]
  have htrY_pos : 0 < RCLike.re Y.trace := hY.re_trace_pos_of_ne_zero hY0
  have hY_herm := hY.isHermitian
  have htrY_im : RCLike.im Y.trace = 0 := by
    rw [hY_herm.trace_eq_sum_eigenvalues, map_sum]
    simp
  have htrY_coe : ((RCLike.re Y.trace : ℝ) : 𝕜) = Y.trace :=
    RCLike.ext (by simp) (by simp [htrY_im])
  let σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜 := (RCLike.re Y.trace)⁻¹ • Y
  have hσ₂₃ : σ₂₃.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hY.smul (inv_nonneg.mpr htrY_pos.le), ?_⟩
    rw [trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, htrY_coe,
      inv_mul_cancel₀ (by rw [← htrY_coe]; exact RCLike.ofReal_ne_zero.mpr htrY_pos.ne')]
  let _ : Nonempty d₂ := ⟨hσ₂₃.nonempty.some.1⟩
  let _ : Nonempty d₃ := ⟨hσ₂₃.nonempty.some.2⟩
  rcases isEmpty_or_nonempty d₁ with hd₁_empty | hd₁_ne
  · rw [Matrix.le_iff]
    have h0 :
        (X⁻¹ ⊗ₖ Y.partialTraceLeft).submatrix e e - (X.partialTraceRight)⁻¹ ⊗ₖ Y = 0 := by
      ext ⟨i₁, _⟩ _
      exact hd₁_empty.elim i₁
    rw [h0]
    exact PosSemidef.zero
  have hX_ne : X ≠ 0 := by
    intro hX0
    have h0pd : (0 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜).PosDef := hX0 ▸ hX
    have hpos := h0pd.minEigenvalue_pos
    simp at hpos
  let d₂tilde := d₂ ⊕ d₃
  have hcard_tilde : Fintype.card d₃ ≤ Fintype.card d₂tilde := by
    simp [d₂tilde]
  let eSum : d₁ × d₂tilde ≃ (d₁ × d₂) ⊕ (d₁ × d₃) := Equiv.prodSumDistrib d₁ d₂ d₃
  let eSum23 : d₂tilde × d₃ ≃ (d₂ × d₃) ⊕ (d₃ × d₃) := Equiv.sumProdDistrib d₂ d₃ d₃
  let σtilde : Matrix (d₂tilde × d₃) (d₂tilde × d₃) 𝕜 :=
    (Matrix.fromBlocks σ₂₃ 0 0 0).submatrix eSum23 eSum23
  have hσtilde : σtilde.IsDensityMatrix := by
    rw [isDensityMatrix_submatrix_equiv]
    refine isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hσ₂₃.isHermitian.fromBlocks conjTranspose_zero isHermitian_zero, fun x ↦ ?_⟩
      let x₁ : d₂ × d₃ → 𝕜 := x ∘ Sum.inl
      have hq : star x ⬝ᵥ Matrix.fromBlocks σ₂₃ 0 0 (0 : Matrix (d₃ × d₃) (d₃ × d₃) 𝕜) *ᵥ x =
          star x₁ ⬝ᵥ σ₂₃ *ᵥ x₁ := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁]
      rw [hq]
      exact hσ₂₃.posSemidef.dotProduct_mulVec_nonneg x₁
    · simpa [Matrix.trace, Fintype.sum_sum_type] using hσ₂₃.trace
  have hσtilde_pt : σtilde.partialTraceLeft = σ₂₃.partialTraceLeft := by
    ext i₃ j₃
    simp only [σtilde, partialTraceLeft_apply, submatrix_apply]
    rw [Fintype.sum_sum_type]
    have h1 : (∑ k : d₂,
        Matrix.fromBlocks σ₂₃ 0 0 (0 : Matrix (d₃ × d₃) (d₃ × d₃) 𝕜)
          (eSum23 (Sum.inl k, i₃)) (eSum23 (Sum.inl k, j₃))) =
        ∑ k : d₂, σ₂₃ (k, i₃) (k, j₃) := rfl
    have h2 : (∑ k : d₃,
        Matrix.fromBlocks σ₂₃ 0 0 (0 : Matrix (d₃ × d₃) (d₃ × d₃) 𝕜)
          (eSum23 (Sum.inr k, i₃)) (eSum23 (Sum.inr k, j₃))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ rfl
    rw [h1, h2, add_zero]
  let Xtilde : ℝ → Matrix (d₁ × d₂tilde) (d₁ × d₂tilde) 𝕜 := fun ε ↦
    (Matrix.fromBlocks X 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))).submatrix eSum eSum
  have hXtilde_pd {ε : ℝ} (hε : 0 < ε) : (Xtilde ε).PosDef := by
    have hrep :
        ((Matrix.fromBlocks X 0 0 (0 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)).submatrix eSum eSum +
          ε • ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ
            (Matrix.fromBlocks 0 0 0 1 : Matrix d₂tilde d₂tilde 𝕜))).PosDef :=
      remark1_orthCompl_proj_invertible (d₃ := d₃) hX hε
    have heq_X :
        (Matrix.fromBlocks X 0 0 (0 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)).submatrix eSum eSum +
            ε • ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ
              (Matrix.fromBlocks 0 0 0 1 : Matrix d₂tilde d₂tilde 𝕜)) =
          Xtilde ε := by
      ext ⟨i₁, i₂₃⟩ ⟨j₁, j₂₃⟩
      cases i₂₃ with
      | inl i₂ =>
        cases j₂₃ with
        | inl j₂ =>
          change X (i₁, i₂) (j₁, j₂) +
              ε • ((1 : Matrix d₁ d₁ 𝕜) i₁ j₁ * (0 : Matrix d₂ d₂ 𝕜) i₂ j₂) =
            X (i₁, i₂) (j₁, j₂)
          simp
        | inr j₃ =>
          change (0 : Matrix (d₁ × d₂) (d₁ × d₃) 𝕜) (i₁, i₂) (j₁, j₃) +
              ε • ((1 : Matrix d₁ d₁ 𝕜) i₁ j₁ * (0 : Matrix d₂ d₃ 𝕜) i₂ j₃) =
            (0 : Matrix (d₁ × d₂) (d₁ × d₃) 𝕜) (i₁, i₂) (j₁, j₃)
          simp
      | inr i₃ =>
        cases j₂₃ with
        | inl j₂ =>
          change (0 : Matrix (d₁ × d₃) (d₁ × d₂) 𝕜) (i₁, i₃) (j₁, j₂) +
              ε • ((1 : Matrix d₁ d₁ 𝕜) i₁ j₁ * (0 : Matrix d₃ d₂ 𝕜) i₃ j₂) =
            (0 : Matrix (d₁ × d₃) (d₁ × d₂) 𝕜) (i₁, i₃) (j₁, j₂)
          simp
        | inr j₃ =>
          change (0 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜) (i₁, i₃) (j₁, j₃) +
              ε • ((1 : Matrix d₁ d₁ 𝕜) i₁ j₁ * (1 : Matrix d₃ d₃ 𝕜) i₃ j₃) =
            (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) (i₁, i₃) (j₁, j₃)
          by_cases h1 : i₁ = j₁ <;> by_cases h3 : i₃ = j₃
          · subst h1; subst h3; simp
          · simp [h1, h3]
          · simp [h1, h3]
          · simp [h1, h3]
    rwa [heq_X] at hrep
  have hXtilde_pt (ε : ℝ) :
      (Xtilde ε).partialTraceRight =
        X.partialTraceRight + ((Fintype.card d₃ : ℝ) * ε) • (1 : Matrix d₁ d₁ 𝕜) := by
    ext i₁ j₁
    simp only [Xtilde, partialTraceRight_apply, submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
    rw [Fintype.sum_sum_type]
    have h1 : (∑ k : d₂,
        Matrix.fromBlocks X 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))
          (eSum (i₁, Sum.inl k)) (eSum (j₁, Sum.inl k))) =
        ∑ k : d₂, X (i₁, k) (j₁, k) := rfl
    have h2 : (∑ k : d₃,
        Matrix.fromBlocks X 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))
          (eSum (i₁, Sum.inr k)) (eSum (j₁, Sum.inr k))) =
        ((Fintype.card d₃ : ℝ) * ε : 𝕜) * (if i₁ = j₁ then 1 else 0) := by
      have hterm (k : d₃) :
          Matrix.fromBlocks X 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))
            (eSum (i₁, Sum.inr k)) (eSum (j₁, Sum.inr k)) =
          if i₁ = j₁ then (ε : 𝕜) else 0 := by
        change (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) (i₁, k) (j₁, k) = _
        by_cases hij : i₁ = j₁ <;> simp [hij, RCLike.real_smul_eq_coe_mul]
      simp_rw [hterm]
      by_cases hij : i₁ = j₁
      · subst hij
        simp [Finset.sum_const, nsmul_eq_mul]
      · simp [hij]
    rw [h1, h2]
    simp [RCLike.ofReal_mul]
  have hXtilde_inv {ε : ℝ} (hε : 0 < ε) :
      (Xtilde ε)⁻¹ =
        (Matrix.fromBlocks X⁻¹ 0 0 (ε⁻¹ • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜))).submatrix
          eSum eSum := by
    dsimp only [Xtilde]
    rw [inv_submatrix_equiv]
    congr 1
    let _ : Invertible X := hX.isUnit.invertible
    apply Matrix.inv_eq_right_inv
    have hmul :
        Matrix.fromBlocks X 0 0 (ε • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) *
            Matrix.fromBlocks X⁻¹ 0 0 (ε⁻¹ • (1 : Matrix (d₁ × d₃) (d₁ × d₃) 𝕜)) =
          Matrix.fromBlocks 1 0 0 1 := by
      rw [fromBlocks_multiply]
      simp [Matrix.mul_inv_of_invertible, smul_smul, inv_mul_cancel₀ hε.ne']
    rw [hmul, fromBlocks_one]
  have hineq_ε {ε : ℝ} (hε : 0 < ε) :
      ((Xtilde ε).partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≤
        (X⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
    have hpd := hXtilde_pd hε
    have hne : Xtilde ε ≠ 0 := by
      intro h0
      have h0pd : (0 : Matrix (d₁ × d₂tilde) (d₁ × d₂tilde) 𝕜).PosDef := h0 ▸ hpd
      have hpos := h0pd.minEigenvalue_pos
      simp at hpos
    set c : ℝ := RCLike.re (Xtilde ε).trace
    have hc_pos : 0 < c := hpd.posSemidef.re_trace_pos_of_ne_zero hne
    have hc_im : RCLike.im (Xtilde ε).trace = 0 := by
      rw [hpd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp
    have hc_coe : ((c : ℝ) : 𝕜) = (Xtilde ε).trace :=
      RCLike.ext (by simp [c]) (by simp [hc_im])
    let ρtilde : Matrix (d₁ × d₂tilde) (d₁ × d₂tilde) 𝕜 := c⁻¹ • Xtilde ε
    have hρtilde : ρtilde.IsDensityMatrix := by
      refine isDensityMatrix_iff.mpr ⟨hpd.posSemidef.smul (inv_nonneg.mpr hc_pos.le), ?_⟩
      rw [trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, hc_coe,
        inv_mul_cancel₀ (by rw [← hc_coe]; exact RCLike.ofReal_ne_zero.mpr hc_pos.ne')]
    have hρtilde_unit : IsUnit ρtilde := (hpd.smul (inv_pos.mpr hc_pos)).isUnit
    have hlkh := linKimHsieh_ineq_of_card_le hcard_tilde hρtilde hρtilde_unit hσtilde
    let emb : d₁ × d₂ × d₃ → d₁ × d₂tilde × d₃ := fun ⟨i₁, i₂, i₃⟩ ↦ (i₁, Sum.inl i₂, i₃)
    have hres_psd := (Matrix.le_iff.mp hlkh).submatrix emb
    have hsub_eq :
        (((ρtilde⁻¹ ⊗ₖ σtilde.partialTraceLeft).submatrix
              (triAssoc d₁ d₂tilde d₃).symm (triAssoc d₁ d₂tilde d₃).symm -
            (ρtilde.partialTraceRight)⁻¹ ⊗ₖ σtilde)).submatrix emb emb =
          ((ρtilde⁻¹ ⊗ₖ σtilde.partialTraceLeft).submatrix
              (triAssoc d₁ d₂tilde d₃).symm (triAssoc d₁ d₂tilde d₃).symm).submatrix emb emb -
            ((ρtilde.partialTraceRight)⁻¹ ⊗ₖ σtilde).submatrix emb emb := by
      ext p q; simp
    have hres :
        ((ρtilde.partialTraceRight)⁻¹ ⊗ₖ σtilde).submatrix emb emb ≤
          ((ρtilde⁻¹ ⊗ₖ σtilde.partialTraceLeft).submatrix
            (triAssoc d₁ d₂tilde d₃).symm (triAssoc d₁ d₂tilde d₃).symm).submatrix emb emb :=
      Matrix.le_iff.mpr (hsub_eq ▸ hres_psd)
    have hpt_unit : IsUnit (Xtilde ε).partialTraceRight :=
      (partialTraceRight_posDef_of_posDef hpd).isUnit
    have hlhs_emb :
        ((ρtilde.partialTraceRight)⁻¹ ⊗ₖ σtilde).submatrix emb emb =
          c • (((Xtilde ε).partialTraceRight)⁻¹ ⊗ₖ σ₂₃) := by
      have hpt_inv : (ρtilde.partialTraceRight)⁻¹ = c • ((Xtilde ε).partialTraceRight)⁻¹ := by
        rw [partialTraceRight_real_smul, inv_real_smul (inv_ne_zero hc_pos.ne') hpt_unit, inv_inv]
      rw [hpt_inv, real_smul_kronecker]
      ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
      rfl
    have hrhs_emb :
        ((ρtilde⁻¹ ⊗ₖ σtilde.partialTraceLeft).submatrix
            (triAssoc d₁ d₂tilde d₃).symm (triAssoc d₁ d₂tilde d₃).symm).submatrix emb emb =
          c • ((X⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e) := by
      have hinv_ρ : ρtilde⁻¹ = c • (Xtilde ε)⁻¹ := by
        rw [inv_real_smul (inv_ne_zero hc_pos.ne') hpd.isUnit, inv_inv]
      rw [hinv_ρ, hσtilde_pt, real_smul_kronecker, hXtilde_inv hε]
      ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
      simp only [submatrix_apply, emb, e, triAssoc_symm_apply, Matrix.smul_apply,
        kroneckerMap_apply]
      rfl
    rw [hlhs_emb, hrhs_emb] at hres
    have hcancel := smul_le_smul_of_nonneg_left hres (inv_nonneg.mpr hc_pos.le)
    rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul] at hcancel
  have hX1_pd : X.partialTraceRight.PosDef := partialTraceRight_posDef_of_posDef hX
  have hX1_det : X.partialTraceRight.det ≠ 0 := hX1_pd.posSemidef.posDef_iff_det_ne_zero.mp hX1_pd
  have hcont_pt : ContinuousAt (fun ε : ℝ ↦ ((Xtilde ε).partialTraceRight)⁻¹) 0 := by
    have hc_fn : Continuous (fun ε : ℝ ↦
        X.partialTraceRight + ((Fintype.card d₃ : ℝ) * ε) • (1 : Matrix d₁ d₁ 𝕜)) := by
      fun_prop
    have h0_eq :
        X.partialTraceRight + ((Fintype.card d₃ : ℝ) * (0 : ℝ)) • (1 : Matrix d₁ d₁ 𝕜) =
          X.partialTraceRight := by simp
    have hc_inv : ContinuousAt (fun ε : ℝ ↦
        (X.partialTraceRight + ((Fintype.card d₃ : ℝ) * ε) • (1 : Matrix d₁ d₁ 𝕜))⁻¹) 0 :=
      (hc_fn.continuousAt).matrix_inv (by simpa [h0_eq] using hX1_det)
    have hfn_eq : (fun ε : ℝ ↦ ((Xtilde ε).partialTraceRight)⁻¹) =
        fun ε ↦ (X.partialTraceRight +
          ((Fintype.card d₃ : ℝ) * ε) • (1 : Matrix d₁ d₁ 𝕜))⁻¹ := by
      ext ε i j
      rw [hXtilde_pt]
    rwa [hfn_eq]
  have htendsto_lhs :
      Tendsto (fun ε : ℝ ↦ ((Xtilde ε).partialTraceRight)⁻¹ ⊗ₖ σ₂₃)
        (𝓝[>] (0 : ℝ)) (𝓝 ((X.partialTraceRight)⁻¹ ⊗ₖ σ₂₃)) := by
    have h0 : ((Xtilde 0).partialTraceRight)⁻¹ = (X.partialTraceRight)⁻¹ := by
      rw [hXtilde_pt, mul_zero, zero_smul, add_zero]
    have hc_kr : Continuous (fun M : Matrix d₁ d₁ 𝕜 ↦ M ⊗ₖ σ₂₃) :=
      continuous_id.matrix_kronecker continuous_const
    have ht0 : Tendsto
        ((fun M : Matrix d₁ d₁ 𝕜 ↦ M ⊗ₖ σ₂₃) ∘ fun ε : ℝ ↦ ((Xtilde ε).partialTraceRight)⁻¹)
        (𝓝 (0 : ℝ)) (𝓝 ((X.partialTraceRight)⁻¹ ⊗ₖ σ₂₃)) := by
      rw [← h0]
      exact (hc_kr.tendsto ((Xtilde 0).partialTraceRight)⁻¹).comp hcont_pt.tendsto
    exact ht0.mono_left nhdsWithin_le_nhds
  have hσ_ineq :
      (X.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≤ (X⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
    refine posSemidef_tendsto_of_tendsto (l := 𝓝[>] (0 : ℝ)) htendsto_lhs tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hineq_ε hε
  have hscale := smul_le_smul_of_nonneg_left hσ_ineq htrY_pos.le
  have hlhs_Y :
      (RCLike.re Y.trace) • ((X.partialTraceRight)⁻¹ ⊗ₖ σ₂₃) = (X.partialTraceRight)⁻¹ ⊗ₖ Y := by
    dsimp only [σ₂₃]
    rw [kronecker_real_smul, smul_smul, mul_inv_cancel₀ htrY_pos.ne', one_smul]
  have hrhs_Y :
      (RCLike.re Y.trace) • ((X⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e) =
        (X⁻¹ ⊗ₖ Y.partialTraceLeft).submatrix e e := by
    dsimp only [σ₂₃]
    ext p q
    simp only [Matrix.smul_apply, submatrix_apply, partialTraceLeft_real_smul, kronecker_real_smul,
      smul_smul, mul_inv_cancel₀ htrY_pos.ne', one_smul]
  rwa [hlhs_Y, hrhs_Y] at hscale

/-- **Lin–Kim–Hsieh operator inequality**: let $\rho_{12}$ be an invertible density matrix on
$d_1 \times d_2$ (with $\rho_1 = \mathrm{tr}_2[\rho_{12}]$) and let $\sigma_{23}$ be any density
matrix on $d_2 \times d_3$ (with $\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$). Then
$$\rho_1^{-1} \otimes \sigma_{23} \le
  \bigl(\rho_{12}^{-1} \otimes \sigma_3\bigr)|_{d_1 \times (d_2 \times d_3)}.$$ -/
theorem linKimHsieh_ineq [Fintype d₁] [Fintype d₂] [Fintype d₃] [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≤
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e :=
  linKimHsieh_ineq_pos (hρ₁₂.posSemidef.posDef_iff_isUnit.mpr hρ₁₂_unit) hσ₂₃.posSemidef

end MainTheoremAndRemark

end Papers.arxiv_2402_15920
