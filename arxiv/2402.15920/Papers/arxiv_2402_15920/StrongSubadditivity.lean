module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Michael P. Loss, "On an
   inequality of Lin, Kim and Hsieh and Strong Subadditivity", arXiv:2402.15920 (v2),
   https://arxiv.org/abs/2402.15920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15920.LinKimHsiehMain
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Logarithmic Lin–Kim–Hsieh Inequality, Strong Subadditivity, and Equality Rigidity

This module formalizes the remaining Section 1 and Section 2 theorems of Eric A. Carlen and
Michael P. Loss, *"On an inequality of Lin, Kim and Hsieh and Strong Subadditivity"*
(`arXiv:2402.15920v2`):

1. **Operator-logarithm Lin–Kim–Hsieh inequality (`\eqref{LKH2}`)** (`main.tex` lines 590–593):
   for invertible density matrices $\rho_{12}$ and $\sigma_{23}$,
   $$\log \rho_{12} \otimes 1_3 + 1_1 \otimes \log \sigma_{23} -
     \log \rho_1 \otimes 1_2 \otimes 1_3 - 1_1 \otimes 1_2 \otimes \log \sigma_3 \le 0,$$
   together with `log_linKimHsieh_singular_counterexample` showing that when $\sigma_{23}$ is
   singular (even with $\rho_{12}$ and $\sigma_3$ invertible), no finite matrix logarithm $L$
   satisfies $\exp(L) = \sigma_{23}$.
2. **Contraction equivalence (`main.tex` lines 596–604)**:
   - `linKimHsieh_contraction_equiv`: for an invertible density matrix $\rho_{12}$ and any density
     matrix $\sigma_{23}$ with invertible reduced state $\sigma_3$, the factorization identity
     $(\rho_{12}^{1/2}\rho_1^{-1/2})(\sigma_{23}^{1/2}\sigma_3^{-1/2})^* =
     \rho_{12}^{1/2}\sigma_3^{-1/2}\rho_1^{-1/2}\sigma_{23}^{1/2}$ holds, and the contractivity
     condition $T^* T \le 1$, the conjugated inequality
     $(\rho_1^{-1}\otimes \sigma_{23})^{1/2}(\rho_{12}\otimes \sigma_3^{-1})
     (\rho_1^{-1}\otimes \sigma_{23})^{1/2} \le 1$, and `\eqref{LKH1}` are mutually equivalent.
3. **Araki–Lieb entropy inequality (`\eqref{LKH3}`) and Strong Subadditivity (`\eqref{SSA}`)**
   (`main.tex` lines 533–539, 589–595):
   - `arakiLieb_ineq` (`\eqref{LKH3}`): $S(\rho_{12}) + S(\rho_{23}) - S(\rho_1) - S(\rho_3) \ge 0$
     for every tripartite density matrix $\rho_{123}$ (via tracing `\eqref{LKH2}` against
     $-\rho_{123}$ in the positive-definite case and removing invertibility by continuity of
     `Matrix.vonNeumannEntropy`).
   - `strongSubadditivity` (`\eqref{SSA}`):
     $S(\rho_{123}) + S(\rho_2) \le S(\rho_{12}) + S(\rho_{23})$ for every tripartite density
     matrix $\rho_{123}$ across arbitrary finite index types, deduced directly from
     `purification_identities` (`\eqref{IDENT}`) and `arakiLieb_ineq`.
4. **Theorem 2.2 (`\label{Cases of equality}`) and one-dimensional sharpness** (`main.tex` lines
   733–749):
   - `no_equality_linKimHsieh`: when $|d_2| > 1$, there are no density matrices $\rho_{12}$
     (invertible on $d_1 \times d_2$) and $\sigma_{23}$ (on $d_2 \times d_3$) achieving equality in
     `\eqref{LKH1}`, following the paper's kernel-discarding, operator-factorization
     ($X = Y^{-1}$, $X = 1 \otimes A \otimes 1$, $Y = 1 \otimes B \otimes 1$), and
     $\mathrm{tr}[B^{-1}] \ge (\mathrm{tr}[B])^{-1}$ proof.
   - `equality_linKimHsieh_of_subsingleton`: sharp equality holds whenever $|d_2| = 1$
     (`Subsingleton d₂`), showing the hypothesis $1 < \dim(\mathcal{H}_2)$ is sharp.

## Main declarations

- `Papers.«arxiv-2402.15920».log_linKimHsieh_ineq`: Equation `\eqref{LKH2}`.
- `Papers.«arxiv-2402.15920».log_linKimHsieh_singular_counterexample`: non-existence of a finite
  matrix logarithm when $\sigma_{23}$ is singular (even with $\rho_{12}$ and $\sigma_3$ invertible).
- `Papers.«arxiv-2402.15920».linKimHsieh_contraction_equiv`: twisted-factorization identity and
  contraction equivalence with `\eqref{LKH1}` (`main.tex` lines 596–604).
- `Papers.«arxiv-2402.15920».arakiLieb_ineq`: Equation `\eqref{LKH3}`.
- `Papers.«arxiv-2402.15920».strongSubadditivity`: Strong Subadditivity (`\eqref{SSA}`).
- `Papers.«arxiv-2402.15920».no_equality_linKimHsieh`: Theorem 2.2 (`\label{Cases of equality}`).
- `Papers.«arxiv-2402.15920».equality_linKimHsieh_of_subsingleton`: sharp equality for
  $\dim(\mathcal{H}_2) = 1$.

## Source correspondence

- `\eqref{LKH2}` (`main.tex` lines 590–595): `log_linKimHsieh_ineq`,
  `log_linKimHsieh_singular_counterexample`.
- Contraction equivalence (`main.tex` lines 596–604): `linKimHsieh_contraction_equiv`.
- `\eqref{LKH3}` & `\eqref{SSA}` (`main.tex` lines 533–539, 589–595):
  `arakiLieb_ineq`, `strongSubadditivity`.
- `\label{Cases of equality}` & `\eqref{LKH30}` (`main.tex` lines 733–749):
  `no_equality_linKimHsieh`, `equality_linKimHsieh_of_subsingleton`.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.Norms.Operator MatrixOrder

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

private lemma inv_kronecker_eq {m : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible B := hB.invertible
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul, Matrix.mul_inv_of_invertible, Matrix.mul_inv_of_invertible,
    one_kronecker_one]

private lemma cfc_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (f : ℝ → ℝ) (A : Matrix n n 𝕜) :
    cfc f (A.submatrix e e) = (cfc f A).submatrix e e := by
  let W : Matrix m n 𝕜 := (1 : Matrix n n 𝕜).submatrix e id
  have hW_conj (M : Matrix n n 𝕜) : M.submatrix e e = W * M * Wᴴ := by
    ext i j; simp [W, Matrix.mul_apply, Matrix.one_apply]
  have hWW : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      have hki : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hki]
  have hWW' : W * Wᴴ = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, e.injective.eq_iff]
    · intro k hk
      simp [hk.symm]
  by_cases hA : A.IsHermitian
  · set B : Matrix m m 𝕜 := W * A * Wᴴ
    have hB : B.IsHermitian := (isHermitian_conj_iff_of_conjTranspose_mul_self hWW).mpr hA
    have hBW : B * W = W * A := by
      dsimp only [B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hWW, mul_one]
    have hcfcW : cfc f B * W = W * cfc f A := hB.cfc_mul_eq_mul_cfc hA hBW f
    rw [hW_conj A, hW_conj (cfc f A), show W * A * Wᴴ = B from rfl, ← hcfcW, Matrix.mul_assoc,
      hWW', mul_one]
  · have hB : ¬ (A.submatrix e e).IsHermitian := by
      rw [hW_conj A]
      exact mt (isHermitian_conj_iff_of_conjTranspose_mul_self hWW).mp hA
    rw [cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hB),
      cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hA)]
    ext i j; simp

private lemma cfc_log_inv_posDef [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.log A⁻¹ = -cfc Real.log A := by
  have hfin := A.finite_real_spectrum
  have hinv_cfc : A⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) A := by
    apply Matrix.inv_eq_right_inv
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ A) := hfin.continuousOn _
    nth_rw 1 [show A * cfc (fun x : ℝ ↦ x⁻¹) A =
        cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x⁻¹) A by
      rw [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]]
    rw [← cfc_mul _ _ A (hfin.continuousOn _) hcont]
    have h1 : cfc (fun x : ℝ ↦ x * x⁻¹) A = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
      refine cfc_congr fun x hx ↦ ?_
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
    rw [h1, cfc_const (1 : ℝ) A hA.isHermitian.isSelfAdjoint, map_one]
  have hcont_log : ContinuousOn Real.log ((fun x : ℝ ↦ x⁻¹) '' spectrum ℝ A) :=
    (hfin.image (fun x : ℝ ↦ x⁻¹)).continuousOn _
  rw [hinv_cfc, ← cfc_comp' Real.log (fun x : ℝ ↦ x⁻¹) A hcont_log
    (hfin.continuousOn _) hA.isHermitian.isSelfAdjoint]
  have hcongr : cfc (fun x : ℝ ↦ Real.log x⁻¹) A = cfc (fun x : ℝ ↦ -Real.log x) A :=
    cfc_congr fun x _ ↦ Real.log_inv x
  rw [hcongr, cfc_neg]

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

private lemma partialTraceLeft_posDef_of_posDef {α₁ α₂ : Type*} [Fintype α₁] [Nonempty α₁]
    {X : Matrix (α₁ × α₂) (α₁ × α₂) 𝕜} (hX : X.PosDef) :
    X.partialTraceLeft.PosDef := by
  have hcol (k : α₁) : (X.submatrix (k, ·) (k, ·)).PosDef :=
    hX.submatrix (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have heq : X.partialTraceLeft = ∑ k : α₁, X.submatrix (k, ·) (k, ·) := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  rw [heq]
  exact PosDef.finset_sum Finset.univ_nonempty fun k _ ↦ hcol k

private lemma re_trace_mul_nonneg_of_posSemidef [Fintype n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  rw [show A * B = cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) B by
    rw [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, cfc_id' ℝ B hB.isHermitian.isSelfAdjoint],
    IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

private lemma continuous_vonNeumannEntropy_of_isHermitian {α : Type*} [TopologicalSpace α]
    [Fintype n] [DecidableEq n] {f : α → Matrix n n 𝕜} (hf_cont : Continuous f)
    (hf_herm : ∀ t, (f t).IsHermitian) :
    Continuous (fun t ↦ (f t).vonNeumannEntropy) := by
  have h_eq : (fun t ↦ (f t).vonNeumannEntropy) =
      fun t ↦ ∑ i : n, Real.negMulLog ((hf_herm t).eigenvalues i) := by
    ext t
    exact (hf_herm t).vonNeumannEntropy_eq_sum_negMulLog
  rw [h_eq]
  let g : α → {M : Matrix n n 𝕜 // M.IsHermitian} := fun t ↦ ⟨f t, hf_herm t⟩
  have hg : Continuous g := hf_cont.subtype_mk hf_herm
  have heig : Continuous (fun t ↦ (hf_herm t).eigenvalues) :=
    (Matrix.continuous_eigenvalues (n := n) (𝕜 := 𝕜)).comp hg
  fun_prop

end Helpers

/-! ### 1. Operator-Logarithm Inequality (`\eqref{LKH2}`) and Strong Subadditivity -/

section LogAndSSA

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Logarithmic Lin–Kim–Hsieh inequality**: for any invertible density matrices $\rho_{12}$ on
$d_1 \times d_2$ (with $\rho_1 = \mathrm{tr}_2[\rho_{12}]$) and $\sigma_{23}$ on $d_2 \times d_3$
(with $\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$),
$$\bigl(\log \rho_{12} \otimes 1_3\bigr)|_{d_1 \times (d_2 \times d_3)} +
  1_1 \otimes \log \sigma_{23} -
  \log \rho_1 \otimes 1_{23} -
  \bigl(1_{12} \otimes \log \sigma_3\bigr)|_{d_1 \times (d_2 \times d_3)} \le 0.$$ -/
theorem log_linKimHsieh_ineq {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix) (hσ₂₃_unit : IsUnit σ₂₃) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e +
        (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log σ₂₃ -
      cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜) -
      ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ cfc Real.log σ₂₃.partialTraceLeft).submatrix e e ≤
      0 := by
  intro e
  let _ : Nonempty d₁ := ⟨hρ₁₂.nonempty.some.1⟩
  let _ : Nonempty d₂ := ⟨hρ₁₂.nonempty.some.2⟩
  let _ : Nonempty d₃ := ⟨hσ₂₃.nonempty.some.2⟩
  have hρ₁₂_pd : ρ₁₂.PosDef := hρ₁₂.posSemidef.posDef_iff_isUnit.mpr hρ₁₂_unit
  have hσ₂₃_pd : σ₂₃.PosDef := hσ₂₃.posSemidef.posDef_iff_isUnit.mpr hσ₂₃_unit
  have hρ₁_pd : ρ₁₂.partialTraceRight.PosDef := partialTraceRight_posDef_of_posDef hρ₁₂_pd
  have hσ₃_pd : σ₂₃.partialTraceLeft.PosDef := partialTraceLeft_posDef_of_posDef hσ₂₃_pd
  have hlkh := linKimHsieh_ineq hρ₁₂ hρ₁₂_unit hσ₂₃
  have hlhs_pd : ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃).PosDef := hρ₁_pd.inv.kronecker hσ₂₃_pd
  have hlog_le := Matrix.cfc_log_le_cfc_log_of_le hlhs_pd hlkh
  have hlhs_log :
      cfc Real.log ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃) =
        -(cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) +
          (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log σ₂₃ := by
    rw [PosDef.cfc_log_kronecker hρ₁_pd.inv hσ₂₃_pd, cfc_log_inv_posDef hρ₁_pd]
    ext p q
    simp
  have hrhs_log :
      cfc Real.log ((ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e) =
        -(cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e +
          ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
            cfc Real.log σ₂₃.partialTraceLeft).submatrix e e := by
    rw [cfc_submatrix_equiv, PosDef.cfc_log_kronecker hρ₁₂_pd.inv hσ₃_pd,
      cfc_log_inv_posDef hρ₁₂_pd]
    ext p q
    simp
  rw [hlhs_log, hrhs_log] at hlog_le
  rw [Matrix.le_iff] at hlog_le ⊢
  have heq :
      (0 : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜) -
        ((cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e +
          (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log σ₂₃ -
          cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜) -
          ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
            cfc Real.log σ₂₃.partialTraceLeft).submatrix e e) =
        (-(cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e +
          ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
            cfc Real.log σ₂₃.partialTraceLeft).submatrix e e) -
        (-(cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) +
          (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log σ₂₃) := by
    abel
  rwa [heq]

/-- Necessity of invertibility of $\sigma_{23}$ for the finite operator logarithm in `\eqref{LKH2}`:
on $d_1 = d_2 = d_3 = \mathrm{Fin}\ 2$, taking the invertible density matrix
$\rho_{12} = \frac{1}{2} 1_2 \otimes \mathrm{diag}(\frac{3}{4}, \frac{1}{4})$ and the singular
maximally entangled Bell pure state $\sigma_{23} = |\Phi_{\mathrm{Bell}}\rangle\langle
\Phi_{\mathrm{Bell}}|$ (whose reduced state $\sigma_3 = \frac{1}{2} 1_2$ is invertible),
1. $\rho_{12}$ is an invertible density matrix and $\sigma_{23}$ is a density matrix with
   invertible reduced state $\sigma_3$, and
2. no finite matrix logarithm $L$ satisfies $\exp(L) = \sigma_{23}$. -/
theorem log_linKimHsieh_singular_counterexample :
    let D₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.diagonal fun i ↦ if i = 0 then ((3 / 4 : ℝ) : 𝕜) else ((1 / 4 : ℝ) : 𝕜)
    let ρ₁₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) ⊗ₖ D₂
    let bell : Fin 2 × Fin 2 → 𝕜 :=
      fun ij ↦ if ij.1 = ij.2 then (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) else 0
    let σ₂₃ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := pureState bell
    ρ₁₂.IsDensityMatrix ∧ IsUnit ρ₁₂ ∧ σ₂₃.IsDensityMatrix ∧ IsUnit σ₂₃.partialTraceLeft ∧
      (¬ ∃ L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜, NormedSpace.exp L = σ₂₃) := by
  intro D₂ ρ₁₂ bell σ₂₃
  have hD₂_pd : D₂.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [D₂, RCLike.star_def]
    · have hex : ∃ i : Fin 2, x i ≠ 0 := Function.ne_iff.mp hx
      have hterm (i : Fin 2) :
          star (x i) * (D₂ i i * x i) =
            (((if i = 0 then (3 / 4 : ℝ) else 1 / 4) * ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
        dsimp only [D₂]
        rw [diagonal_apply_eq, RCLike.ofReal_mul, RCLike.ofReal_pow]
        split_ifs <;> rfl
      have hpos_i (i : Fin 2) : (0 : ℝ) < if i = 0 then (3 / 4 : ℝ) else 1 / 4 := by
        fin_cases i <;> norm_num
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, D₂]
      obtain ⟨i₀, hi₀⟩ := hex
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have ht_nn (i : Fin 2) :
          0 ≤ star (x i) * ((if i = 0 then ((3 / 4 : ℝ) : 𝕜) else ((1 / 4 : ℝ) : 𝕜)) * x i) := by
        have h := hterm i
        simp only [D₂, diagonal_apply_eq] at h
        rw [h]
        exact RCLike.ofReal_nonneg.mpr (mul_nonneg (hpos_i i).le (sq_nonneg _))
      have ht_pos :
          0 < star (x i₀) *
            ((if i₀ = 0 then ((3 / 4 : ℝ) : 𝕜) else ((1 / 4 : ℝ) : 𝕜)) * x i₀) := by
        have h := hterm i₀
        simp only [D₂, diagonal_apply_eq] at h
        rw [h]
        exact RCLike.ofReal_pos.mpr
          (mul_pos (hpos_i i₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀)))
      exact add_pos_of_pos_of_nonneg ht_pos (Finset.sum_nonneg fun i _ ↦ ht_nn i)
  have hhalf_pd : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).PosDef :=
    PosDef.one.smul (by norm_num)
  have hρ₁₂_pd : ρ₁₂.PosDef := hhalf_pd.kronecker hD₂_pd
  have hD₂_tr : D₂.trace = 1 := by
    simp only [Matrix.trace, diag_apply, D₂, diagonal_apply_eq, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    rw [← RCLike.ofReal_add]
    norm_num
  have hhalf_tr : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).trace = 1 := by
    simp only [Matrix.trace, diag_apply, Matrix.smul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
      RCLike.real_smul_eq_coe_mul, mul_one, ← RCLike.ofReal_add]
    norm_num
  have hρ₁₂_dens : ρ₁₂.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hρ₁₂_pd.posSemidef, ?_⟩
    rw [trace_kronecker, hhalf_tr, hD₂_tr, one_mul]
  have hbell : IsUnitVec bell := by
    rw [isUnitVec_iff]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, bell,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add,
      RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [hsq]
    norm_num
  have hσ₂₃_dens : σ₂₃.IsDensityMatrix := hbell.isDensityMatrix_pureState
  have hσ₃_eq : σ₂₃.partialTraceLeft = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have hsq :
        ((Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹) = (2⁻¹ : ℝ) • (1 : 𝕜) := by
      rw [RCLike.real_smul_eq_coe_mul, mul_one, ← mul_inv, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (by norm_num), RCLike.ofReal_inv, RCLike.ofReal_ofNat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ₂₃, partialTraceLeft_apply, pureState_apply, bell]
    · simpa [RCLike.algebraMap_eq_ofReal] using hsq
    · simpa [RCLike.algebraMap_eq_ofReal] using hsq
  have hσ₃_pd : σ₂₃.partialTraceLeft.PosDef := hσ₃_eq ▸ hhalf_pd
  refine ⟨hρ₁₂_dens, hρ₁₂_pd.isUnit, hσ₂₃_dens, hσ₃_pd.isUnit, ?_⟩
  rintro ⟨L, hL⟩
  have hunit_σ : IsUnit σ₂₃ := hL ▸ NormedSpace.isUnit_exp L
  let v : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p = (0, 1) then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    exact one_ne_zero (congr_fun h0 (0, 1))
  have hmul0 : σ₂₃ *ᵥ v = 0 := by
    dsimp only [σ₂₃]
    rw [pureState_mulVec]
    have hdot : star bell ⬝ᵥ v = 0 := by
      simp [dotProduct, bell, v]
    rw [hdot, zero_smul]
  exact hv_ne (Matrix.mulVec_injective_of_isUnit hunit_σ (by simpa using hmul0))

private lemma conjTranspose_mul_self_le_one_iff_mul_conjTranspose_le_one {m : Type*}
    [Fintype m] [DecidableEq m] (T : Matrix m m 𝕜) :
    Tᴴ * T ≤ 1 ↔ T * Tᴴ ≤ 1 := by
  have hdir : ∀ M : Matrix m m 𝕜, Mᴴ * M ≤ 1 → M * Mᴴ ≤ 1 := by
    intro M hM
    rw [Matrix.le_iff] at hM ⊢
    have hH : (1 - M * Mᴴ).IsHermitian :=
      isHermitian_one.sub (posSemidef_self_mul_conjTranspose M).isHermitian
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun y ↦
      RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self y⟩
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, sub_nonneg]
    set v : m → 𝕜 := Mᴴ *ᵥ y
    have hre_norm_sq : ∀ x : m → 𝕜,
        RCLike.re (star x ⬝ᵥ x) = ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 m)‖ ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, map_sum, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hMv_le :
        RCLike.re (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ v) := by
      have hq := hM.re_dotProduct_nonneg v
      simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hq
      have hre_eq : star v ⬝ᵥ (Mᴴ * M) *ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      rwa [hre_eq] at hq
    have hv_inner :
        star v ⬝ᵥ v = inner 𝕜 (WithLp.toLp 2 y) (WithLp.toLp 2 (M *ᵥ v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      calc
        star v ⬝ᵥ v = star (Mᴴ *ᵥ y) ⬝ᵥ v := rfl
        _ = (star y ᵥ* M) ⬝ᵥ v := by rw [star_mulVec, conjTranspose_conjTranspose]
        _ = star y ⬝ᵥ (M *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = (M *ᵥ v) ⬝ᵥ star y := dotProduct_comm _ _
    have hcs :
        ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 4 ≤
          ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ ^ 2 *
            ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace 𝕜 m)‖ ^ 2 := by
      have h1 : ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2 =
          ‖inner 𝕜 (WithLp.toLp 2 y) (WithLp.toLp 2 (M *ᵥ v))‖ := by
        rw [← hv_inner]
        have him : RCLike.im (star v ⬝ᵥ v) = 0 := by
          have := (isHermitian_one (n := m) (α := 𝕜)).im_star_dotProduct_mulVec_self v
          simpa only [one_mulVec] using this
        have hcoe : star v ⬝ᵥ v = ((RCLike.re (star v ⬝ᵥ v) : ℝ) : 𝕜) :=
          RCLike.ext (by simp) (by simp [him])
        rw [hcoe, RCLike.norm_ofReal, abs_of_nonneg (by rw [hre_norm_sq]; positivity), hre_norm_sq]
      have h2 := norm_inner_le_norm (𝕜 := 𝕜) (WithLp.toLp 2 y) (WithLp.toLp 2 (M *ᵥ v))
      have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2 ≤
          ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ *
            ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace 𝕜 m)‖ := h1 ▸ h2
      calc
        ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 4
            = (‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ *
              ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace 𝕜 m)‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
        _ = ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ ^ 2 *
              ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace 𝕜 m)‖ ^ 2 := by ring
    have hMv_norm :
        ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace 𝕜 m)‖ ^ 2 ≤
          ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2 := by
      rwa [← hre_norm_sq, ← hre_norm_sq]
    have hv_le_y :
        ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2 ≤
          ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ ^ 2 := by
      have h4 :
          ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 4 ≤
            ‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖ ^ 2 *
              ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hMv_norm (sq_nonneg _))
      nlinarith [sq_nonneg (‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 m)‖ ^ 2),
        sq_nonneg (‖(WithLp.toLp 2 y : EuclideanSpace 𝕜 m)‖)]
    have hlhs : star y ⬝ᵥ (M * Mᴴ) *ᵥ y = star v ⬝ᵥ v := by
      rw [← mulVec_mulVec, dotProduct_mulVec,
        show star y ᵥ* M = star (Mᴴ *ᵥ y) by rw [star_mulVec, conjTranspose_conjTranspose]]
    rw [hlhs, hre_norm_sq, hre_norm_sq]
    exact hv_le_y
  exact ⟨hdir T, fun h ↦ by
    simpa only [conjTranspose_conjTranspose] using hdir Tᴴ (by simpa using h)⟩

private lemma isUnit_cfc_sqrt_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : M.PosDef) : IsUnit (CFC.sqrt M) :=
  .of_mul_eq_one (CFC.sqrt M * M⁻¹) (by
    let _ : Invertible M := hM.isUnit.invertible
    rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg,
      Matrix.mul_inv_of_invertible])

private lemma cfc_sqrt_inv_mul_self_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  let _ : Invertible (CFC.sqrt M) := (isUnit_cfc_sqrt_of_posDef hM).invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc
    M * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹)
        = (CFC.sqrt M * CFC.sqrt M) * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
    _ = CFC.sqrt M * (CFC.sqrt M * (CFC.sqrt M)⁻¹) * (CFC.sqrt M)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

/-- Twisted-factorization identity and contraction equivalence (`main.tex` lines 596–604):
for an invertible density matrix $\rho_{12}$ on $d_1 \times d_2$ and any density matrix
$\sigma_{23}$ on $d_2 \times d_3$ with invertible reduced state
$\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$, let
$T = (\rho_{12}^{1/2} \otimes \sigma_3^{-1/2})(\rho_1^{-1/2} \otimes \sigma_{23}^{1/2})$.
Then:
1. $(\rho_{12}^{1/2} \rho_1^{-1/2})(\sigma_{23}^{1/2} \sigma_3^{-1/2})^* = T$, and
2. $T$ is a contraction ($T^* T \le 1$) if and only if
   $(\rho_1^{-1} \otimes \sigma_{23})^{1/2}(\rho_{12} \otimes \sigma_3^{-1})
   (\rho_1^{-1} \otimes \sigma_{23})^{1/2} \le 1$, if and only if
   $\rho_1^{-1} \otimes \sigma_{23} \le \rho_{12}^{-1} \otimes \sigma_3$ (`\eqref{LKH1}`). -/
theorem linKimHsieh_contraction_equiv {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix)
    (hσ₃_unit : IsUnit σ₂₃.partialTraceLeft) :
    let e := (triAssoc d₁ d₂ d₃).symm
    let ρ₁ := ρ₁₂.partialTraceRight
    let σ₃ := σ₂₃.partialTraceLeft
    let T₁ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      (CFC.sqrt ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e *
        ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜))
    let T₂ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ CFC.sqrt σ₂₃) *
        ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e
    let T : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      (CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e *
        ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃)
    let A : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := (ρ₁₂ ⊗ₖ σ₃⁻¹).submatrix e e
    let B : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := ρ₁⁻¹ ⊗ₖ σ₂₃
    T₁ * T₂ᴴ = T ∧
      (Tᴴ * T ≤ 1 ↔ CFC.sqrt B * A * CFC.sqrt B ≤ 1) ∧
      (CFC.sqrt B * A * CFC.sqrt B ≤ 1 ↔
        ρ₁⁻¹ ⊗ₖ σ₂₃ ≤ (ρ₁₂⁻¹ ⊗ₖ σ₃).submatrix e e) := by
  intro e ρ₁ σ₃ T₁ T₂ T A B
  let _ : Nonempty d₂ := ⟨hρ₁₂.nonempty.some.2⟩
  have hρ₁₂_pd : ρ₁₂.PosDef := hρ₁₂.posSemidef.posDef_iff_isUnit.mpr hρ₁₂_unit
  have hρ₁_pd : ρ₁.PosDef := partialTraceRight_posDef_of_posDef hρ₁₂_pd
  have hσ₃_pd : σ₃.PosDef := hσ₂₃.posSemidef.partialTraceLeft.posDef_iff_isUnit.mpr hσ₃_unit
  have hsub_mul : ∀ M₁ M₂ : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜,
      M₁.submatrix e e * M₂.submatrix e e = (M₁ * M₂).submatrix e e := fun M₁ M₂ ↦ by
    ext p q
    simp only [Matrix.mul_apply, submatrix_apply]
    exact Equiv.sum_comp e fun k ↦ M₁ (e p) k * M₂ k (e q)
  have hcomm :
      ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) *
          ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e =
        ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e *
          ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) := by
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, submatrix_apply, e,
      triAssoc_symm_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single i₃]
        · symm
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single i₂]
            · rw [Finset.sum_eq_single j₃]
              · by_cases h₂ : i₂ = j₂ <;> simp [h₂, mul_comm]
              · intro k₃ _ hk₃; simp [hk₃]
              · intro hm; exact absurd (Finset.mem_univ j₃) hm
            · intro k₂ _ hk₂; simp [hk₂.symm]
            · intro hm; exact absurd (Finset.mem_univ i₂) hm
          · intro k₁ _ hk₁; simp [hk₁.symm]
          · intro hm; exact absurd (Finset.mem_univ i₁) hm
        · intro k₃ _ hk₃; simp [hk₃.symm]
        · intro hm; exact absurd (Finset.mem_univ i₃) hm
      · intro k₂ _ hk₂; simp [hk₂.symm]
      · intro hm; exact absurd (Finset.mem_univ i₂) hm
    · intro k₁ _ hk₁; simp [hk₁]
    · intro hm; exact absurd (Finset.mem_univ j₁) hm
  have hσ₂₃_sqH : (CFC.sqrt σ₂₃).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hσ₃_sqH : (CFC.sqrt σ₃).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hA_sqH : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hB_sqH : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hT_id : T₁ * T₂ᴴ = T := by
    dsimp only [T₁, T₂, T]
    rw [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      hσ₂₃_sqH.eq, hσ₃_sqH.inv.eq]
    calc
      (CFC.sqrt ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e *
            ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) *
          (((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e *
            ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ CFC.sqrt σ₂₃))
          = (CFC.sqrt ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e *
              (((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) *
                ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e) *
              ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ CFC.sqrt σ₂₃) := by simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e *
              ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e) *
            (((CFC.sqrt ρ₁)⁻¹ ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) *
              ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ CFC.sqrt σ₂₃)) := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e *
            ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃) := by
            rw [hsub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
              Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hsqrtA : CFC.sqrt A = (CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e := by
    have hpsd : ((CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e).PosSemidef := by
      have h1 : (CFC.sqrt ρ₁₂).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have h2 : (CFC.sqrt σ₃).PosDef :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).posDef_iff_isUnit.mpr
          (isUnit_cfc_sqrt_of_posDef hσ₃_pd)
      exact (h1.kronecker h2.inv.posSemidef).submatrix e
    have hsq :
        ((CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e) *
          ((CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e) = A := by
      rw [hsub_mul, ← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρ₁₂ hρ₁₂.posSemidef.nonneg,
        cfc_sqrt_inv_mul_self_of_posDef hσ₃_pd]
    exact (CFC.sqrt_eq_iff A ((CFC.sqrt ρ₁₂ ⊗ₖ (CFC.sqrt σ₃)⁻¹).submatrix e e)
      ((hρ₁₂.posSemidef.kronecker hσ₃_pd.inv.posSemidef).submatrix e).nonneg hpsd.nonneg).mpr hsq
  have hsqrtB : CFC.sqrt B = (CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃ := by
    have h1 : (CFC.sqrt ρ₁).PosDef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).posDef_iff_isUnit.mpr
        (isUnit_cfc_sqrt_of_posDef hρ₁_pd)
    have h2 : (CFC.sqrt σ₂₃).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hpsd : ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃).PosSemidef := h1.inv.posSemidef.kronecker h2
    have hsq :
        ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃) * ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃) = B := by
      rw [← mul_kronecker_mul, cfc_sqrt_inv_mul_self_of_posDef hρ₁_pd,
        CFC.sqrt_mul_sqrt_self σ₂₃ hσ₂₃.posSemidef.nonneg]
    exact (CFC.sqrt_eq_iff B ((CFC.sqrt ρ₁)⁻¹ ⊗ₖ CFC.sqrt σ₂₃)
      (hρ₁_pd.inv.posSemidef.kronecker hσ₂₃.posSemidef).nonneg hpsd.nonneg).mpr hsq
  have hT_eq : T = CFC.sqrt A * CFC.sqrt B := by rw [hsqrtA, hsqrtB]
  have hA_pd : A.PosDef := (hρ₁₂_pd.kronecker hσ₃_pd.inv).submatrix e.injective
  have hB_psd : B.PosSemidef := hρ₁_pd.inv.posSemidef.kronecker hσ₂₃.posSemidef
  have hT_star_T : Tᴴ * T = CFC.sqrt B * A * CFC.sqrt B := by
    rw [hT_eq, conjTranspose_mul, hA_sqH.eq, hB_sqH.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A),
      CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg, ← Matrix.mul_assoc]
  have hT_T_star : T * Tᴴ = CFC.sqrt A * B * CFC.sqrt A := by
    rw [hT_eq, conjTranspose_mul, hA_sqH.eq, hB_sqH.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt B),
      CFC.sqrt_mul_sqrt_self B hB_psd.nonneg, ← Matrix.mul_assoc]
  have hA_inv : A⁻¹ = (ρ₁₂⁻¹ ⊗ₖ σ₃).submatrix e e := by
    let _ : Invertible σ₃ := hσ₃_unit.invertible
    dsimp only [A]
    rw [inv_submatrix_equiv, inv_kronecker_eq hρ₁₂_unit hσ₃_pd.inv.isUnit,
      Matrix.inv_inv_of_invertible]
  refine ⟨hT_id, by rw [hT_star_T], ?_⟩
  rw [← hT_star_T, conjTranspose_mul_self_le_one_iff_mul_conjTranspose_le_one, hT_T_star, ← hA_inv]
  have hsqA_unit : IsUnit (CFC.sqrt A) := isUnit_cfc_sqrt_of_posDef hA_pd
  let _ : Invertible (CFC.sqrt A) := hsqA_unit.invertible
  constructor
  · intro hle
    have hdiff := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same (CFC.sqrt A)⁻¹
    rw [hA_sqH.inv.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      cfc_sqrt_inv_mul_self_of_posDef hA_pd] at hdiff
    have hmid : (CFC.sqrt A)⁻¹ * (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹ = B := by
      calc
        (CFC.sqrt A)⁻¹ * (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹
            = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * B * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = B := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
    rw [hmid] at hdiff
    exact Matrix.le_iff.mpr hdiff
  · intro hle
    have hdiff := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same (CFC.sqrt A)
    rw [hA_sqH.eq, Matrix.mul_sub, Matrix.sub_mul] at hdiff
    have hmid : CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
      rw [← cfc_sqrt_inv_mul_self_of_posDef hA_pd]
      calc
        CFC.sqrt A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * CFC.sqrt A
            = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hmid] at hdiff
    exact Matrix.le_iff.mpr hdiff

/-- Positive-definite case of the Araki–Lieb entropy inequality: taking the trace of the
logarithmic Lin–Kim–Hsieh inequality against $-\rho_{123}$ yields
$0 \le S(\rho_{12}) + S(\rho_{23}) - S(\rho_1) - S(\rho_3)$. -/
private lemma arakiLieb_ineq_of_posDef {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) (hρ_pd : ρ₁₂₃.PosDef) :
    0 ≤ (partialTrace3 ρ₁₂₃).vonNeumannEntropy + (partialTrace1 ρ₁₂₃).vonNeumannEntropy -
      (marginal1 ρ₁₂₃).vonNeumannEntropy - (marginal3 ρ₁₂₃).vonNeumannEntropy := by
  let _ : Nonempty d₁ := ⟨hρ.nonempty.some.1⟩
  let _ : Nonempty d₂ := ⟨hρ.nonempty.some.2.1⟩
  let _ : Nonempty d₃ := ⟨hρ.nonempty.some.2.2⟩
  set e := (triAssoc d₁ d₂ d₃).symm
  set ρ₁₂ := partialTrace3 ρ₁₂₃
  set ρ₂₃ := partialTrace1 ρ₁₂₃
  set ρ₁ := marginal1 ρ₁₂₃
  set ρ₃ := marginal3 ρ₁₂₃
  have hρ₁₂_dens : ρ₁₂.IsDensityMatrix := isDensityMatrix_partialTrace3 hρ
  have hρ₂₃_dens : ρ₂₃.IsDensityMatrix := isDensityMatrix_partialTrace1 hρ
  have hρ₁_dens : ρ₁.IsDensityMatrix := isDensityMatrix_marginal1 hρ
  have hρ₃_dens : ρ₃.IsDensityMatrix := isDensityMatrix_marginal3 hρ
  have hρ₁₂_pd : ρ₁₂.PosDef := by
    dsimp only [ρ₁₂]; rw [partialTrace3_def]
    exact partialTraceRight_posDef_of_posDef (hρ_pd.submatrix (triAssoc d₁ d₂ d₃).injective)
  have hρ₂₃_pd : ρ₂₃.PosDef := by
    dsimp only [ρ₂₃]; rw [partialTrace1_def]
    exact partialTraceLeft_posDef_of_posDef hρ_pd
  have hlog := log_linKimHsieh_ineq hρ₁₂_dens hρ₁₂_pd.isUnit hρ₂₃_dens hρ₂₃_pd.isUnit
  set D :=
    (0 : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜) -
      ((cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e +
        (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log ρ₂₃ -
        cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜) -
        ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
          cfc Real.log ρ₂₃.partialTraceLeft).submatrix e e)
  have hD_psd : D.PosSemidef := Matrix.le_iff.mp hlog
  have htr_nn : 0 ≤ RCLike.re (ρ₁₂₃ * D).trace :=
    re_trace_mul_nonneg_of_posSemidef hρ.posSemidef hD_psd
  have htr12 :
      (ρ₁₂₃ * (cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e).trace =
        (ρ₁₂ * cfc Real.log ρ₁₂).trace := by
    have hsub_mul :
        ρ₁₂₃ * (cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e =
          ((ρ₁₂₃.submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃)) *
            (cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜))).submatrix e e := by
      ext p q
      simp only [Matrix.mul_apply, submatrix_apply]
      rw [(triAssoc d₁ d₂ d₃).apply_symm_apply p]
      have hcomp := Equiv.sum_comp e fun k ↦
        ρ₁₂₃ p (triAssoc d₁ d₂ d₃ k) *
          (cfc Real.log ρ₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)) k (e q)
      refine Eq.trans ?_ hcomp
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(triAssoc d₁ d₂ d₃).apply_symm_apply j]
    have htr_sub : ∀ M : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜,
        (M.submatrix e e).trace = M.trace := fun M ↦ by
      simp only [Matrix.trace, diag_apply, submatrix_apply]
      exact Equiv.sum_comp e fun k ↦ M k k
    rw [hsub_mul, htr_sub, ← trace_partialTraceRight, partialTraceRight_mul_kronecker_one,
      ← partialTrace3_def]
  have htr23 :
      (ρ₁₂₃ * ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ cfc Real.log ρ₂₃)).trace =
        (ρ₂₃ * cfc Real.log ρ₂₃).trace := by
    rw [← trace_partialTraceLeft, partialTraceLeft_mul_one_kronecker, ← partialTrace1_def]
  have htr1 :
      (ρ₁₂₃ * (cfc Real.log ρ₁₂.partialTraceRight ⊗ₖ
          (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜))).trace =
        (ρ₁ * cfc Real.log ρ₁).trace := by
    rw [← trace_partialTraceRight, partialTraceRight_mul_kronecker_one,
      ← marginal1_eq_partialTraceRight, ← marginal1_def]
  have htr3 :
      (ρ₁₂₃ * ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
          cfc Real.log ρ₂₃.partialTraceLeft).submatrix e e).trace =
        (ρ₃ * cfc Real.log ρ₃).trace := by
    have hsub_mul :
        ρ₁₂₃ * ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
            cfc Real.log ρ₂₃.partialTraceLeft).submatrix e e =
          ((ρ₁₂₃.submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃)) *
            ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
              cfc Real.log ρ₂₃.partialTraceLeft)).submatrix e e := by
      ext p q
      simp only [Matrix.mul_apply, submatrix_apply]
      rw [(triAssoc d₁ d₂ d₃).apply_symm_apply p]
      have hcomp := Equiv.sum_comp e fun k ↦
        ρ₁₂₃ p (triAssoc d₁ d₂ d₃ k) *
          ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ
            cfc Real.log ρ₂₃.partialTraceLeft) k (e q)
      refine Eq.trans ?_ hcomp
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(triAssoc d₁ d₂ d₃).apply_symm_apply j]
    have htr_sub : ∀ M : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜,
        (M.submatrix e e).trace = M.trace := fun M ↦ by
      simp only [Matrix.trace, diag_apply, submatrix_apply]
      exact Equiv.sum_comp e fun k ↦ M k k
    rw [hsub_mul, htr_sub, ← trace_partialTraceLeft, partialTraceLeft_mul_one_kronecker,
      ← marginal3_eq_partialTraceLeft_submatrix, ← marginal3_def]
  have htr_eq :
      RCLike.re (ρ₁₂₃ * D).trace =
        ρ₁₂.vonNeumannEntropy + ρ₂₃.vonNeumannEntropy -
          ρ₁.vonNeumannEntropy - ρ₃.vonNeumannEntropy := by
    simp only [D, zero_sub, mul_neg, mul_sub, mul_add, trace_neg, trace_sub, trace_add,
      map_neg, map_sub, map_add, htr12, htr23, htr1, htr3,
      hρ₁₂_dens.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρ₂₃_dens.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρ₁_dens.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρ₃_dens.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  rwa [htr_eq] at htr_nn

/-- **Araki–Lieb entropy inequality**: for every tripartite density matrix $\rho_{123}$ on
$d_1 \times d_2 \times d_3$ (with marginals $\rho_{12} = \mathrm{tr}_3[\rho_{123}]$,
$\rho_{23} = \mathrm{tr}_1[\rho_{123}]$, $\rho_1 = \mathrm{tr}_{23}[\rho_{123}]$, and
$\rho_3 = \mathrm{tr}_{12}[\rho_{123}]$),
$$0 \le S(\rho_{12}) + S(\rho_{23}) - S(\rho_1) - S(\rho_3).$$ -/
theorem arakiLieb_ineq {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜} (hρ : ρ₁₂₃.IsDensityMatrix) :
    0 ≤ (partialTrace3 ρ₁₂₃).vonNeumannEntropy + (partialTrace1 ρ₁₂₃).vonNeumannEntropy -
      (marginal1 ρ₁₂₃).vonNeumannEntropy - (marginal3 ρ₁₂₃).vonNeumannEntropy := by
  let _ : Nonempty (d₁ × d₂ × d₃) := hρ.nonempty
  set μ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
    (Fintype.card (d₁ × d₂ × d₃) : ℝ)⁻¹ • 1
  have hμ_pd : μ.PosDef := posDef_inv_card_smul_one
  have hμ_dens : μ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  let ρt : ℝ → Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := fun t ↦ (1 - t) • ρ₁₂₃ + t • μ
  have hρt_herm (t : ℝ) : (ρt t).IsHermitian :=
    (hρ.isHermitian.smul (IsSelfAdjoint.all (1 - t))).add
      (hμ_dens.isHermitian.smul (IsSelfAdjoint.all t))
  have hc_pt3 : Continuous (fun t ↦ partialTrace3 (ρt t)) := by
    apply continuous_matrix; intro i j; simp only [partialTrace3_apply]; fun_prop
  have hc_pt1 : Continuous (fun t ↦ partialTrace1 (ρt t)) := by
    apply continuous_matrix; intro i j; simp only [partialTrace1_apply]; fun_prop
  have hc_m1 : Continuous (fun t ↦ marginal1 (ρt t)) := by
    apply continuous_matrix
    intro i j
    simp only [marginal1_eq_partialTraceRight, partialTraceRight_apply]
    fun_prop
  have hc_m3 : Continuous (fun t ↦ marginal3 (ρt t)) := by
    apply continuous_matrix
    intro i j
    simp only [marginal3_def, partialTrace1_def, partialTraceLeft_apply]
    fun_prop
  have hh_pt3 (t : ℝ) : (partialTrace3 (ρt t)).IsHermitian := by
    rw [partialTrace3_def, IsHermitian, ← partialTraceRight_conjTranspose]
    have hs : ((ρt t).submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃))ᴴ =
        (ρt t).submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃) :=
      (hρt_herm t).submatrix (triAssoc d₁ d₂ d₃)
    rw [hs]
  have hh_pt1 (t : ℝ) : (partialTrace1 (ρt t)).IsHermitian := by
    rw [partialTrace1_def, IsHermitian, ← partialTraceLeft_conjTranspose, (hρt_herm t).eq]
  have hh_m1 (t : ℝ) : (marginal1 (ρt t)).IsHermitian := by
    rw [marginal1_eq_partialTraceRight, IsHermitian, ← partialTraceRight_conjTranspose,
      (hρt_herm t).eq]
  have hh_m3 (t : ℝ) : (marginal3 (ρt t)).IsHermitian := by
    rw [marginal3_def, IsHermitian, ← partialTraceLeft_conjTranspose, (hh_pt1 t).eq]
  let F : ℝ → ℝ := fun t ↦
    (partialTrace3 (ρt t)).vonNeumannEntropy + (partialTrace1 (ρt t)).vonNeumannEntropy -
      (marginal1 (ρt t)).vonNeumannEntropy - (marginal3 (ρt t)).vonNeumannEntropy
  have hF_cont : Continuous F :=
    (((continuous_vonNeumannEntropy_of_isHermitian hc_pt3 hh_pt3).add
        (continuous_vonNeumannEntropy_of_isHermitian hc_pt1 hh_pt1)).sub
      (continuous_vonNeumannEntropy_of_isHermitian hc_m1 hh_m1)).sub
      (continuous_vonNeumannEntropy_of_isHermitian hc_m3 hh_m3)
  have hF0 : F 0 =
      (partialTrace3 ρ₁₂₃).vonNeumannEntropy + (partialTrace1 ρ₁₂₃).vonNeumannEntropy -
        (marginal1 ρ₁₂₃).vonNeumannEntropy - (marginal3 ρ₁₂₃).vonNeumannEntropy := by
    have h0 : ρt 0 = ρ₁₂₃ := by simp [ρt]
    simp [F, h0]
  rw [← hF0]
  have hF_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hF_lim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hρt_dens : (ρt t).IsDensityMatrix :=
    convex_setOf_isDensityMatrix hρ hμ_dens h1t ht.1.le (sub_add_cancel 1 t)
  have hρt_pd : (ρt t).PosDef := by
    rw [show ρt t = t • μ + (1 - t) • ρ₁₂₃ from add_comm _ _]
    exact (hμ_pd.smul ht.1).add_posSemidef (hρ.posSemidef.smul h1t)
  exact arakiLieb_ineq_of_posDef hρt_dens hρt_pd

/-- **Strong Subadditivity of von Neumann entropy**: for any finite index types $d_1, d_2, d_3$
and every tripartite density matrix $\rho_{123}$ on $d_1 \times d_2 \times d_3$ (with marginals
$\rho_2 = \mathrm{tr}_{13}[\rho_{123}]$, $\rho_{12} = \mathrm{tr}_3[\rho_{123}]$, and
$\rho_{23} = \mathrm{tr}_1[\rho_{123}]$),
$$S(\rho_{123}) + S(\rho_2) \le S(\rho_{12}) + S(\rho_{23}).$$ -/
theorem strongSubadditivity {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜} (hρ : ρ₁₂₃.IsDensityMatrix) :
    ρ₁₂₃.vonNeumannEntropy + (marginal2 ρ₁₂₃).vonNeumannEntropy ≤
      (partialTrace3 ρ₁₂₃).vonNeumannEntropy + (partialTrace1 ρ₁₂₃).vonNeumannEntropy := by
  obtain ⟨_, _, hρ₂₁₄, hid1, hid2, hid3, hid4, _, _⟩ := purification_identities hρ
  have hAL := arakiLieb_ineq hρ₂₁₄
  linarith

end LogAndSSA

/-! ### 2. Theorem 2.2 (`\label{Cases of equality}`) and 1D Sharpness -/

section CasesOfEquality

variable {𝕜 d₁ d₂ d₃ : Type*} [RCLike 𝕜]

/-- Positive-definite case of equality rigidity: when $\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$ is
invertible, equality forces $X = Y^{-1}$, hence $X = 1 \otimes A \otimes 1$ and
$Y = 1 \otimes B \otimes 1$ with $\mathrm{tr}[B] = \mathrm{tr}[B^{-1}] = 1$, contradicting
$1 < |d_2|$ via Cauchy–Schwarz $(\sum_j \lambda_j)(\sum_j \lambda_j^{-1}) \ge |d_2|^2$. -/
private lemma no_equality_linKimHsieh_of_posDef [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂]
    (hd₂ : 1 < Fintype.card d₂)
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix)
    (hσ₃_pd : σ₂₃.partialTraceLeft.PosDef) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≠
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
  classical
  intro e heq
  let _ : Nonempty d₁ := ⟨hρ₁₂.nonempty.some.1⟩
  let _ : Nonempty d₂ := ⟨hρ₁₂.nonempty.some.2⟩
  let _ : Nonempty d₃ := ⟨hσ₂₃.nonempty.some.2⟩
  have hρ₁₂_pd : ρ₁₂.PosDef := hρ₁₂.posSemidef.posDef_iff_isUnit.mpr hρ₁₂_unit
  have hρ₁_pd : ρ₁₂.partialTraceRight.PosDef := partialTraceRight_posDef_of_posDef hρ₁₂_pd
  -- Because the RHS is invertible (`PosDef`), `σ₂₃` is invertible too (`main.tex` line 737).
  have hrhs_pd : ((ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e).PosDef :=
    (hρ₁₂_pd.inv.kronecker hσ₃_pd).submatrix e.injective
  have hlhs_pd : ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃).PosDef := heq.symm ▸ hrhs_pd
  obtain ⟨i₁₀⟩ := ‹Nonempty d₁›
  have h1σ_unit : IsUnit ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ σ₂₃) := by
    have hprod :
        (ρ₁₂.partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) *
          ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃) =
        (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ σ₂₃ := by
      let _ : Invertible ρ₁₂.partialTraceRight := hρ₁_pd.isUnit.invertible
      rw [← mul_kronecker_mul, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    rw [← hprod]
    exact (hρ₁_pd.isUnit.kronecker isUnit_one).mul hlhs_pd.isUnit
  have hσ₂₃_pd : σ₂₃.PosDef := by
    have hsub : ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ σ₂₃).submatrix (fun p ↦ (i₁₀, p)) (fun p ↦ (i₁₀, p)) =
        σ₂₃ := by
      ext p q; simp
    have h1σ_pd : ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ σ₂₃).PosDef :=
      (PosDef.one.posSemidef.kronecker hσ₂₃.posSemidef).posDef_iff_isUnit.mpr h1σ_unit
    rw [← hsub]
    exact h1σ_pd.submatrix (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  set R₁ : Matrix d₁ d₁ 𝕜 := CFC.sqrt ρ₁₂.partialTraceRight
  set S₃ : Matrix d₃ d₃ 𝕜 := CFC.sqrt σ₂₃.partialTraceLeft
  have hS₃_herm : S₃.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hR₁_sq : R₁ * R₁ = ρ₁₂.partialTraceRight :=
    CFC.sqrt_mul_sqrt_self _ hρ₁_pd.posSemidef.nonneg
  have hS₃_sq : S₃ * S₃ = σ₂₃.partialTraceLeft :=
    CFC.sqrt_mul_sqrt_self _ hσ₃_pd.posSemidef.nonneg
  have hR₁_unit : IsUnit R₁ := .of_mul_eq_one (R₁ * (ρ₁₂.partialTraceRight)⁻¹) (by
    let _ : Invertible ρ₁₂.partialTraceRight := hρ₁_pd.isUnit.invertible
    rw [← Matrix.mul_assoc, hR₁_sq, Matrix.mul_inv_of_invertible])
  have hS₃_unit : IsUnit S₃ := .of_mul_eq_one (S₃ * (σ₂₃.partialTraceLeft)⁻¹) (by
    let _ : Invertible σ₂₃.partialTraceLeft := hσ₃_pd.isUnit.invertible
    rw [← Matrix.mul_assoc, hS₃_sq, Matrix.mul_inv_of_invertible])
  let _ : Invertible R₁ := hR₁_unit.invertible
  let _ : Invertible S₃ := hS₃_unit.invertible
  have hR₁_inv_unit : IsUnit R₁⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR₁_unit
  have hS₃_inv_unit : IsUnit S₃⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS₃_unit
  have hR₁_inv_sq : R₁⁻¹ * R₁⁻¹ = (ρ₁₂.partialTraceRight)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc
      ρ₁₂.partialTraceRight * (R₁⁻¹ * R₁⁻¹)
          = R₁ * (R₁ * R₁⁻¹) * R₁⁻¹ := by rw [← hR₁_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  -- Define `X₂₃ = (1₂ ⊗ₖ S₃⁻¹) * σ₂₃ * (1₂ ⊗ₖ S₃⁻¹)` on `d₂ × d₃` and
  -- `Y₁₂ = (R₁⁻¹ ⊗ₖ 1₂) * ρ₁₂ * (R₁⁻¹ ⊗ₖ 1₂)` on `d₁ × d₂` (`main.tex` lines 739–740).
  let X₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜 :=
    ((1 : Matrix d₂ d₂ 𝕜) ⊗ₖ S₃⁻¹) * σ₂₃ * ((1 : Matrix d₂ d₂ 𝕜) ⊗ₖ S₃⁻¹)
  let Y₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜 :=
    (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂ * (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜))
  let X : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ X₂₃
  let Y : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
    (Y₁₂ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e
  -- Verify `X = Y⁻¹` (`\eqref{LKH30}`) by conjugating `heq`.
  have hY₁₂_inv : Y₁₂⁻¹ = (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂⁻¹ * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) := by
    let _ : Invertible ρ₁₂ := hρ₁₂_unit.invertible
    apply Matrix.inv_eq_right_inv
    dsimp only [Y₁₂]
    have hRR : (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) = 1 := by
      rw [← mul_kronecker_mul, Matrix.inv_mul_of_invertible, Matrix.mul_one, one_kronecker_one]
    calc
      (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂ * (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) *
          ((R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂⁻¹ * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)))
          = (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂ *
              ((R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜))) *
              ρ₁₂⁻¹ * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) := by simp only [Matrix.mul_assoc]
      _ = (R₁⁻¹ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * (ρ₁₂ * ρ₁₂⁻¹) * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) := by
            rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, hRR]
  have hY₁₂_unit : IsUnit Y₁₂ :=
    ((hR₁_inv_unit.kronecker isUnit_one).mul hρ₁₂_unit).mul (hR₁_inv_unit.kronecker isUnit_one)
  have hX_eq_Yinv : X = Y⁻¹ := by
    dsimp only [Y]
    rw [inv_submatrix_equiv, inv_kronecker_eq hY₁₂_unit isUnit_one, inv_one, hY₁₂_inv]
    let C : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      R₁ ⊗ₖ ((1 : Matrix d₂ d₂ 𝕜) ⊗ₖ S₃⁻¹)
    have hC_eq_sub :
        C = ((R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) ⊗ₖ S₃⁻¹).submatrix e e := by
      ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
      simp [C, e, mul_assoc]
    have hconj : C * (((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃)) * C =
        C * ((ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e) * C := by
      rw [heq]
    have hlhs_conj : C * ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃) * C = X := by
      dsimp only [C, X, X₂₃]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← hR₁_inv_sq]
      have hR_cancel : R₁ * (R₁⁻¹ * R₁⁻¹) * R₁ = 1 := by
        calc
          R₁ * (R₁⁻¹ * R₁⁻¹) * R₁ = (R₁ * R₁⁻¹) * (R₁⁻¹ * R₁) := by simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      rw [hR_cancel]
    have hrhs_conj :
        C * ((ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e) * C =
          (((R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) * ρ₁₂⁻¹ * (R₁ ⊗ₖ (1 : Matrix d₂ d₂ 𝕜))) ⊗ₖ
            (1 : Matrix d₃ d₃ 𝕜)).submatrix e e := by
      have hsub_mul : ∀ M₁ M₂ : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜,
          M₁.submatrix e e * M₂.submatrix e e = (M₁ * M₂).submatrix e e := fun M₁ M₂ ↦ by
        ext p q
        simp only [Matrix.mul_apply, submatrix_apply]
        exact Equiv.sum_comp e fun k ↦ M₁ (e p) k * M₂ k (e q)
      rw [hC_eq_sub, hsub_mul, hsub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hS₃_sq]
      have hS_cancel : S₃⁻¹ * (S₃ * S₃) * S₃⁻¹ = 1 := by
        calc
          S₃⁻¹ * (S₃ * S₃) * S₃⁻¹ = (S₃⁻¹ * S₃) * (S₃ * S₃⁻¹) := by
            simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      rw [hS_cancel]
    rwa [hlhs_conj, hrhs_conj] at hconj
  -- Follow `main.tex` lines 744–748: `X` is independent of `d₁` and `Y` is independent of `d₃`.
  obtain ⟨i₃₀⟩ := ‹Nonempty d₃›
  let B : Matrix d₂ d₂ 𝕜 := Matrix.of fun i₂ j₂ ↦ Y₁₂ (i₁₀, i₂) (i₁₀, j₂)
  let A : Matrix d₂ d₂ 𝕜 := Matrix.of fun i₂ j₂ ↦ X₂₃ (i₂, i₃₀) (j₂, i₃₀)
  have hX₂₃_eq : X₂₃ = A ⊗ₖ (1 : Matrix d₃ d₃ 𝕜) := by
    ext ⟨i₂, i₃⟩ ⟨j₂, j₃⟩
    have hentry := congr_fun₂ hX_eq_Yinv (i₁₀, i₂, i₃) (i₁₀, j₂, j₃)
    have hentry0 := congr_fun₂ hX_eq_Yinv (i₁₀, i₂, i₃₀) (i₁₀, j₂, i₃₀)
    dsimp only [X, Y] at hentry hentry0
    rw [inv_submatrix_equiv, inv_kronecker_eq hY₁₂_unit isUnit_one, inv_one] at hentry hentry0
    simp only [kronecker_apply, Matrix.one_apply, ↓reduceIte, one_mul, submatrix_apply, e,
      triAssoc_symm_apply, mul_one] at hentry hentry0
    rw [kronecker_apply, hentry, ← hentry0]
    rfl
  have hY₁₂_inv_eq : Y₁₂⁻¹ = (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ A := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hentry := congr_fun₂ hX_eq_Yinv (i₁, i₂, i₃₀) (j₁, j₂, i₃₀)
    dsimp only [X, Y] at hentry
    rw [inv_submatrix_equiv, inv_kronecker_eq hY₁₂_unit isUnit_one, inv_one] at hentry
    simp only [kronecker_apply, Matrix.one_apply, submatrix_apply, e, triAssoc_symm_apply,
      ↓reduceIte, mul_one] at hentry
    rw [← hentry, kronecker_apply]
    rfl
  have hA_pd : A.PosDef := by
    have hX₂₃_pd : X₂₃.PosDef := by
      dsimp only [X₂₃]
      have hC_herm : ((1 : Matrix d₂ d₂ 𝕜) ⊗ₖ S₃⁻¹)ᴴ = (1 : Matrix d₂ d₂ 𝕜) ⊗ₖ S₃⁻¹ := by
        rw [conjTranspose_kronecker, conjTranspose_one, hS₃_herm.inv.eq]
      nth_rw 2 [← hC_herm]
      exact hσ₂₃_pd.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_of_isUnit (isUnit_one.kronecker hS₃_inv_unit))
    have hsub : X₂₃.submatrix (·, i₃₀) (·, i₃₀) = A := by ext i₂ j₂; rfl
    rw [← hsub]
    exact hX₂₃_pd.submatrix (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hY₁₂_eq : Y₁₂ = (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ A⁻¹ := by
    let _ : Invertible Y₁₂ := hY₁₂_unit.invertible
    have h1 := congrArg Inv.inv hY₁₂_inv_eq
    rw [Matrix.inv_inv_of_invertible, inv_kronecker_eq isUnit_one hA_pd.isUnit, inv_one] at h1
    exact h1
  have hB_eq : B = A⁻¹ := by
    ext i₂ j₂
    simp [B, hY₁₂_eq]
  have hB_pd : B.PosDef := hB_eq ▸ hA_pd.inv
  have htrA : A.trace = 1 := by
    have hptX : X₂₃.partialTraceLeft = 1 := by
      dsimp only [X₂₃]
      rw [Matrix.mul_assoc, partialTraceLeft_one_kronecker_mul,
        partialTraceLeft_mul_one_kronecker, ← Matrix.mul_assoc,
        show S₃⁻¹ * σ₂₃.partialTraceLeft * S₃⁻¹ = 1 by
          rw [← hS₃_sq]
          calc
            S₃⁻¹ * (S₃ * S₃) * S₃⁻¹ = (S₃⁻¹ * S₃) * (S₃ * S₃⁻¹) := by
              simp only [Matrix.mul_assoc]
            _ = 1 := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]]
    rw [hX₂₃_eq, partialTraceLeft_kronecker] at hptX
    have hentry := congr_fun₂ hptX i₃₀ i₃₀
    simpa using hentry
  have htrB : B.trace = 1 := by
    have hptY : Y₁₂.partialTraceRight = 1 := by
      dsimp only [Y₁₂]
      rw [Matrix.mul_assoc, partialTraceRight_kronecker_one_mul,
        partialTraceRight_mul_kronecker_one, ← Matrix.mul_assoc,
        show R₁⁻¹ * ρ₁₂.partialTraceRight * R₁⁻¹ = 1 by
          rw [← hR₁_sq]
          calc
            R₁⁻¹ * (R₁ * R₁) * R₁⁻¹ = (R₁⁻¹ * R₁) * (R₁ * R₁⁻¹) := by
              simp only [Matrix.mul_assoc]
            _ = 1 := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]]
    rw [hY₁₂_eq, ← hB_eq, partialTraceRight_kronecker] at hptY
    have hentry := congr_fun₂ hptY i₁₀ i₁₀
    simpa using hentry
  have hBinv_eq : B⁻¹ = A := by
    let _ : Invertible A := hA_pd.isUnit.invertible
    rw [hB_eq, Matrix.inv_inv_of_invertible]
  set ev := hB_pd.isHermitian.eigenvalues
  have hev_pos (j : d₂) : 0 < ev j := hB_pd.eigenvalues_pos j
  have hsum_ev : ∑ j : d₂, ev j = 1 := by
    have h1 := congrArg RCLike.re hB_pd.isHermitian.trace_eq_sum_eigenvalues
    rw [htrB, RCLike.one_re, map_sum] at h1
    simpa [ev] using h1.symm
  have hsum_inv_ev : ∑ j : d₂, (ev j)⁻¹ = 1 := by
    have hinv_cfc : B⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) B := by
      have hfin := B.finite_real_spectrum
      apply Matrix.inv_eq_right_inv
      have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ B) := hfin.continuousOn _
      nth_rw 1 [show B * cfc (fun x : ℝ ↦ x⁻¹) B =
          cfc (fun x : ℝ ↦ x) B * cfc (fun x : ℝ ↦ x⁻¹) B by
        rw [cfc_id' ℝ B hB_pd.isHermitian.isSelfAdjoint]]
      rw [← cfc_mul _ _ B (hfin.continuousOn _) hcont]
      have h1 : cfc (fun x : ℝ ↦ x * x⁻¹) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
        refine cfc_congr fun x hx ↦ ?_
        rw [hB_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨j, rfl⟩ := hx
        exact mul_inv_cancel₀ (hev_pos j).ne'
      rw [h1, cfc_const (1 : ℝ) B hB_pd.isHermitian.isSelfAdjoint, map_one]
    have htr_inv := congrArg RCLike.re (congrArg Matrix.trace hinv_cfc)
    rw [hBinv_eq, htrA, RCLike.one_re, hB_pd.isHermitian.trace_cfc, map_sum] at htr_inv
    have hre : (∑ j : d₂, RCLike.re (((ev j)⁻¹ : ℝ) : 𝕜)) = ∑ j : d₂, (ev j)⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ RCLike.ofReal_re _
    exact hre ▸ htr_inv.symm
  have hcard_sq : ((Fintype.card d₂ : ℝ) ^ 2) ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : d₂ ↦ Real.sqrt (ev j)) (fun j : d₂ ↦ (Real.sqrt (ev j))⁻¹)
    have hlhs_cs :
        (∑ j : d₂, Real.sqrt (ev j) * (Real.sqrt (ev j))⁻¹) = (Fintype.card d₂ : ℝ) := by
      have ht (j : d₂) : Real.sqrt (ev j) * (Real.sqrt (ev j))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos j)).ne'
      simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hrhs1 : (∑ j : d₂, Real.sqrt (ev j) ^ 2) = 1 := by
      have ht (j : d₂) : Real.sqrt (ev j) ^ 2 = ev j := Real.sq_sqrt (hev_pos j).le
      simp_rw [ht, hsum_ev]
    have hrhs2 : (∑ j : d₂, ((Real.sqrt (ev j))⁻¹) ^ 2) = 1 := by
      have ht (j : d₂) : ((Real.sqrt (ev j))⁻¹) ^ 2 = (ev j)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hev_pos j).le]
      simp_rw [ht, hsum_inv_ev]
    rw [hlhs_cs, hrhs1, hrhs2, mul_one] at hcs
    exact hcs
  have hcard_gt : (1 : ℝ) < (Fintype.card d₂ : ℝ) ^ 2 := by
    have hgt1 : (1 : ℝ) < (Fintype.card d₂ : ℝ) := by exact_mod_cast hd₂
    nlinarith
  linarith

/-- **No cases of equality when $\dim(\mathcal{H}_2) > 1$**: if $|d_2| > 1$, there are no
invertible density matrix $\rho_{12}$ on $d_1 \times d_2$ and density matrix $\sigma_{23}$ on
$d_2 \times d_3$ achieving equality in the Lin–Kim–Hsieh operator inequality:
$$\rho_1^{-1} \otimes \sigma_{23} \ne
  \bigl(\rho_{12}^{-1} \otimes \sigma_3\bigr)|_{d_1 \times (d_2 \times d_3)}.$$ -/
theorem no_equality_linKimHsieh [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂]
    (hd₂ : 1 < Fintype.card d₂)
    {ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hρ₁₂ : ρ₁₂.IsDensityMatrix) (hρ₁₂_unit : IsUnit ρ₁₂)
    {σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜} (hσ₂₃ : σ₂₃.IsDensityMatrix) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ ≠
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
  classical
  intro e heq
  -- Following `main.tex` lines 736–737: discard the kernel of `σ₃ = σ₂₃.partialTraceLeft` by
  -- restricting `d₃` to the positive-eigenvalue support `S₃ = {k : d₃ // 0 < ev₃ k}` via the
  -- eigenvector isometry `W₃ : Matrix S₃ d₃ 𝕜` (`W₃ * W₃ᴴ = 1`).
  set σ₃ : Matrix d₃ d₃ 𝕜 := σ₂₃.partialTraceLeft
  have hσ₃_psd : σ₃.PosSemidef := hσ₂₃.posSemidef.partialTraceLeft
  set b₃ := hσ₃_psd.isHermitian.eigenvectorBasis
  set ev₃ := hσ₃_psd.isHermitian.eigenvalues
  let S₃ := {k : d₃ // 0 < ev₃ k}
  let W₃ : Matrix S₃ d₃ 𝕜 := Matrix.of fun k j ↦ star ((b₃ k.1).ofLp j)
  let W₂₃ : Matrix (d₂ × S₃) (d₂ × d₃) 𝕜 :=
    kroneckerMap (· * ·) (1 : Matrix d₂ d₂ 𝕜) W₃
  let σ₂₃' : Matrix (d₂ × S₃) (d₂ × S₃) 𝕜 := W₂₃ * σ₂₃ * W₂₃ᴴ
  have hbasis_sum : (∑ k : d₃, pureState (b₃ k).ofLp) = 1 := by
    have hU : (hσ₃_psd.isHermitian.eigenvectorUnitary : Matrix d₃ d₃ 𝕜) *
        star (hσ₃_psd.isHermitian.eigenvectorUnitary : Matrix d₃ d₃ 𝕜) = 1 :=
      Unitary.coe_mul_star_self hσ₃_psd.isHermitian.eigenvectorUnitary
    ext r s
    have hrs := congr_fun₂ hU r s
    rw [Matrix.mul_apply] at hrs
    rw [Matrix.sum_apply, ← hrs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [pureState_apply, b₃, IsHermitian.eigenvectorUnitary_apply, RCLike.star_def]
  have hWW_eq : W₃ᴴ * W₃ = ∑ k : S₃, pureState (b₃ k.1).ofLp := by
    ext i₃ j₃
    simp only [W₃, Matrix.mul_apply, conjTranspose_apply, of_apply, star_star, Matrix.sum_apply,
      pureState_apply]
  have hzero_eig {k : d₃} (hk : ¬ 0 < ev₃ k) : σ₃ *ᵥ (b₃ k).ofLp = 0 := by
    have hk0 : ev₃ k = 0 := le_antisymm (not_lt.mp hk) (hσ₃_psd.eigenvalues_nonneg k)
    have hm := hσ₃_psd.isHermitian.mulVec_eigenvectorBasis k
    simpa [ev₃, hk0] using hm
  have htr_σ₂₃' : σ₂₃'.trace = 1 := by
    dsimp only [σ₂₃']
    rw [trace_mul_cycle]
    have hW₂₃_prod : W₂₃ᴴ * W₂₃ = (1 : Matrix d₂ d₂ 𝕜) ⊗ₖ (W₃ᴴ * W₃) := by
      dsimp only [W₂₃]
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [hW₂₃_prod, ← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul, hWW_eq]
    have hcomp_mul : (∑ k : S₃, pureState (b₃ k.1).ofLp) * σ₃ = σ₃ := by
      have hall : (∑ k : d₃, pureState (b₃ k).ofLp * σ₃) = σ₃ := by
        rw [← Matrix.sum_mul, hbasis_sum, Matrix.one_mul]
      conv_rhs => rw [← hall]
      rw [Matrix.sum_mul]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun k : d₃ ↦ 0 < ev₃ k))
        (fun _ ↦ by simp) (fun k : d₃ ↦ pureState (b₃ k).ofLp * σ₃)]
      refine Finset.sum_filter_of_ne fun k _ hk ↦ ?_
      by_contra hlt
      apply hk
      ext i₃ j₃
      have h0 := hzero_eig hlt
      have hvec : (σ₃ᴴ *ᵥ (b₃ k).ofLp) = 0 := by rwa [hσ₃_psd.isHermitian.eq]
      rw [Matrix.mul_apply]
      have hsum_j :
          ∑ l : d₃, pureState (b₃ k).ofLp i₃ l * σ₃ l j₃ =
            (b₃ k).ofLp i₃ * star ((σ₃ᴴ *ᵥ (b₃ k).ofLp) j₃) := by
        simp only [pureState_apply, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul',
          star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum_j, hvec]
      simp
    rw [hcomp_mul, trace_partialTraceLeft, hσ₂₃.trace]
  have hσ₂₃'_dens : σ₂₃'.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hσ₂₃.posSemidef.mul_mul_conjTranspose_same W₂₃, htr_σ₂₃'⟩
  have hpt_σ₂₃' : σ₂₃'.partialTraceLeft = W₃ * σ₃ * W₃ᴴ := by
    dsimp only [σ₂₃', W₂₃, σ₃]
    rw [conjTranspose_kronecker, conjTranspose_one]
    ext k₁ k₂
    simp only [partialTraceLeft_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    trans ∑ i₂ : d₂, ∑ r₃ : d₃, (∑ l₃ : d₃, W₃ k₁ l₃ * σ₂₃ (i₂, l₃) (i₂, r₃)) * (W₃ᴴ) r₃ k₂
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_eq_single i₂]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro x₂ _ hx₂; simp [hx₂.symm]
        · intro hm; exact absurd (Finset.mem_univ i₂) hm
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ i₂) hm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
  have hσ₃'_diag : W₃ * σ₃ * W₃ᴴ = Matrix.diagonal (fun k : S₃ ↦ (ev₃ k.1 : 𝕜)) := by
    ext k₁ k₂
    have hmul : (σ₃ * W₃ᴴ) = Matrix.of fun j k ↦ (ev₃ k.1 : 𝕜) * (b₃ k.1).ofLp j := by
      ext j k
      have hm := congr_fun (hσ₃_psd.isHermitian.mulVec_eigenvectorBasis k.1) j
      simp only [mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at hm
      simpa only [Matrix.mul_apply, conjTranspose_apply, W₃, of_apply, star_star] using hm
    rw [Matrix.mul_assoc, hmul, Matrix.mul_apply]
    simp only [W₃, of_apply, Matrix.diagonal_apply]
    have horth := orthonormal_iff_ite.mp b₃.orthonormal k₁.1 k₂.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    have hsum :
        (∑ j : d₃, star ((b₃ k₁.1).ofLp j) * ((ev₃ k₂.1 : 𝕜) * (b₃ k₂.1).ofLp j)) =
          (ev₃ k₂.1 : 𝕜) * (star (b₃ k₁.1).ofLp ⬝ᵥ (b₃ k₂.1).ofLp) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, horth]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hkval : k₁.1 ≠ k₂.1 := fun h ↦ hk (Subtype.ext h)
      simp [hk, hkval]
  have hσ₃'_pd : σ₂₃'.partialTraceLeft.PosDef := by
    rw [hpt_σ₂₃', hσ₃'_diag, posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext k₁ k₂
      by_cases hk : k₁ = k₂
      · subst hk; simp [RCLike.star_def]
      · simp [hk, Ne.symm hk]
    · have hex : ∃ k : S₃, x k ≠ 0 := Function.ne_iff.mp hx
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
      have hterm_nn (k : S₃) : 0 ≤ star (x k) * ((ev₃ k.1 : 𝕜) * x k) := by
        have heq_t : star (x k) * ((ev₃ k.1 : 𝕜) * x k) =
            ((ev₃ k.1 * ‖x k‖ ^ 2 : ℝ) : 𝕜) := by
          rw [← mul_assoc, mul_comm (star (x k)), mul_assoc, RCLike.star_def, RCLike.conj_mul,
            ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
        rw [heq_t]
        exact RCLike.ofReal_nonneg.mpr (mul_nonneg k.2.le (sq_nonneg _))
      obtain ⟨k₀, hk₀⟩ := hex
      have hk₀_pos : 0 < star (x k₀) * ((ev₃ k₀.1 : 𝕜) * x k₀) := by
        have heq_t : star (x k₀) * ((ev₃ k₀.1 : 𝕜) * x k₀) =
            ((ev₃ k₀.1 * ‖x k₀‖ ^ 2 : ℝ) : 𝕜) := by
          rw [← mul_assoc, mul_comm (star (x k₀)), mul_assoc, RCLike.star_def, RCLike.conj_mul,
            ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
        rw [heq_t]
        exact RCLike.ofReal_pos.mpr (mul_pos k₀.2 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₀)))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      exact add_pos_of_pos_of_nonneg hk₀_pos
        (Finset.sum_nonneg fun k _ ↦ hterm_nn k)
  let W₁₂₃ : Matrix (d₁ × d₂ × S₃) (d₁ × d₂ × d₃) 𝕜 :=
    kroneckerMap (· * ·) (1 : Matrix d₁ d₁ 𝕜) W₂₃
  have heq' :
      (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃' =
        (ρ₁₂⁻¹ ⊗ₖ σ₂₃'.partialTraceLeft).submatrix
          (triAssoc d₁ d₂ S₃).symm (triAssoc d₁ d₂ S₃).symm := by
    have hconj := congrArg (fun M ↦ W₁₂₃ * M * W₁₂₃ᴴ) heq
    have hlhs :
        W₁₂₃ * ((ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃) * W₁₂₃ᴴ =
          (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃' := by
      dsimp only [W₁₂₃, σ₂₃']
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    have hrhs :
        W₁₂₃ * ((ρ₁₂⁻¹ ⊗ₖ σ₃).submatrix e e) * W₁₂₃ᴴ =
          (ρ₁₂⁻¹ ⊗ₖ (W₃ * σ₃ * W₃ᴴ)).submatrix
            (triAssoc d₁ d₂ S₃).symm (triAssoc d₁ d₂ S₃).symm := by
      have hW₁₂₃_sub :
          W₁₂₃ =
            (kroneckerMap (· * ·) (1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) W₃).submatrix
              (triAssoc d₁ d₂ S₃).symm (triAssoc d₁ d₂ d₃).symm := by
        ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
        simp only [W₁₂₃, W₂₃, kroneckerMap_apply, submatrix_apply, triAssoc_symm_apply,
          Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
      have hW₁₂₃_conj_sub :
          W₁₂₃ᴴ =
            ((1 : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) ⊗ₖ W₃ᴴ).submatrix
              (triAssoc d₁ d₂ d₃).symm (triAssoc d₁ d₂ S₃).symm := by
        rw [hW₁₂₃_sub]
        ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
        simp only [conjTranspose_apply, submatrix_apply, kroneckerMap_apply,
          triAssoc_symm_apply, Matrix.one_apply, star_mul', Prod.mk.injEq]
        by_cases h1 : j₁ = i₁
        · subst h1
          by_cases h2 : j₂ = i₂
          · subst h2; simp
          · have h2' : i₂ ≠ j₂ := Ne.symm h2
            simp [h2, h2']
        · have h1' : i₁ ≠ j₁ := Ne.symm h1
          simp [h1, h1']
      have hsub_mul₁ :
          ∀ (M₁ : Matrix ((d₁ × d₂) × S₃) ((d₁ × d₂) × d₃) 𝕜)
            (M₂ : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) 𝕜),
            M₁.submatrix (triAssoc d₁ d₂ S₃).symm e * M₂.submatrix e e =
              (M₁ * M₂).submatrix (triAssoc d₁ d₂ S₃).symm e := fun M₁ M₂ ↦ by
        ext p q
        simp only [Matrix.mul_apply, submatrix_apply]
        exact Equiv.sum_comp e fun k ↦ M₁ ((triAssoc d₁ d₂ S₃).symm p) k * M₂ k (e q)
      have hsub_mul₂ :
          ∀ (M₁ : Matrix ((d₁ × d₂) × S₃) ((d₁ × d₂) × d₃) 𝕜)
            (M₂ : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × S₃) 𝕜),
            M₁.submatrix (triAssoc d₁ d₂ S₃).symm e *
                M₂.submatrix e (triAssoc d₁ d₂ S₃).symm =
              (M₁ * M₂).submatrix (triAssoc d₁ d₂ S₃).symm (triAssoc d₁ d₂ S₃).symm :=
        fun M₁ M₂ ↦ by
          ext p q
          simp only [Matrix.mul_apply, submatrix_apply]
          exact Equiv.sum_comp e fun k ↦
            M₁ ((triAssoc d₁ d₂ S₃).symm p) k * M₂ k ((triAssoc d₁ d₂ S₃).symm q)
      rw [hW₁₂₃_conj_sub, hW₁₂₃_sub]
      dsimp only [e]
      rw [hsub_mul₁, hsub_mul₂, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    rw [hlhs, hrhs, ← hpt_σ₂₃'] at hconj
    exact hconj
  exact no_equality_linKimHsieh_of_posDef hd₂ hρ₁₂ hρ₁₂_unit hσ₂₃'_dens hσ₃'_pd heq'

/-- Sharpness of the condition $\dim(\mathcal{H}_2) > 1$: when $\mathcal{H}_2$ is at most
one-dimensional (`[Subsingleton d₂]`), equality holds identically in the Lin–Kim–Hsieh operator
inequality for **all** matrices $\rho_{12}$ and $\sigma_{23}$. -/
theorem equality_linKimHsieh_of_subsingleton [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] [Subsingleton d₂]
    (ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜) (σ₂₃ : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (ρ₁₂.partialTraceRight)⁻¹ ⊗ₖ σ₂₃ =
      (ρ₁₂⁻¹ ⊗ₖ σ₂₃.partialTraceLeft).submatrix e e := by
  intro e
  rcases isEmpty_or_nonempty d₂ with hd₂_empty | ⟨⟨k₂⟩⟩
  · ext ⟨_, i₂, _⟩ _
    exact hd₂_empty.elim i₂
  · let e₁ : d₁ ≃ d₁ × d₂ :=
      { toFun := fun i₁ ↦ (i₁, k₂)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, i₂⟩ ↦ Prod.ext rfl (Subsingleton.elim k₂ i₂) }
    have hpt1 : ρ₁₂.partialTraceRight = ρ₁₂.submatrix e₁ e₁ := by
      ext i₁ j₁
      simp only [partialTraceRight_apply, submatrix_apply]
      rw [Finset.sum_eq_single k₂]
      · rfl
      · intro x _ hx; exact absurd (Subsingleton.elim x k₂) hx
      · intro hm; exact absurd (Finset.mem_univ k₂) hm
    have hpt3 : ∀ i₂ j₂ i₃ j₃, σ₂₃.partialTraceLeft i₃ j₃ = σ₂₃ (i₂, i₃) (j₂, j₃) := by
      intro i₂ j₂ i₃ j₃
      simp only [partialTraceLeft_apply]
      rw [Finset.sum_eq_single k₂]
      · rw [Subsingleton.elim i₂ k₂, Subsingleton.elim j₂ k₂]
      · intro x _ hx; exact absurd (Subsingleton.elim x k₂) hx
      · intro hm; exact absurd (Finset.mem_univ k₂) hm
    rw [hpt1, inv_submatrix_equiv]
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [kronecker_apply, submatrix_apply, e, triAssoc_symm_apply]
    rw [Subsingleton.elim i₂ k₂, Subsingleton.elim j₂ k₂, hpt3 k₂ k₂ i₃ j₃]
    rfl

end CasesOfEquality

end Papers.arxiv_2402_15920
