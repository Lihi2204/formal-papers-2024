module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On the spectrum of
   $2\times 2$ Dirac operator with degenerate boundary conditions", arXiv:2402.10606,
   https://arxiv.org/abs/2402.10606. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10606.FundamentalMatrix

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Characteristic Determinant and Spectral Characterization

Defines the characteristic determinant $\Delta(\lambda)$ (associated with the fundamental
matrix $E(x, \lambda)$ normalized at $\pi/2$) and $\tilde{\Delta}(\lambda)$ (associated with
$\tilde{E}(x, \lambda)$ normalized at $0$), proves that $\tilde{\Delta}(\lambda) = \Delta(\lambda)$,
constructs the bounded Green's-function resolvent $(\lambda I - \mathbb{L})^{-1}$ whenever
$\Delta(\lambda) \neq 0$, and establishes the spectral equivalence
$\lambda \in \sigma(\mathbb{L}) \iff \Delta(\lambda) = 0$.

## Main declarations

* `Papers.arxiv_2402_10606.boundaryCharMatAt`, `Papers.arxiv_2402_10606.charDetAt`,
  `Papers.arxiv_2402_10606.charDet`, `Papers.arxiv_2402_10606.charDetZero`:
  characteristic boundary matrices and determinants $\Delta(\lambda)$ and $\tilde{\Delta}(\lambda)$.
* `Papers.arxiv_2402_10606.charDetZero_eq_charDet`: invariance of the characteristic
  determinant under changing normalization anchor from $\pi/2$ to $0$.
* `Papers.arxiv_2402_10606.mem_spectrum_iff_charDet_eq_zero`:
  $\lambda \in \sigma(\mathbb{L}) \iff \Delta(\lambda) = 0$ for all $p, q \in L_1(0, \pi)$.

## Source correspondence

* `main.tex` (`arXiv:2402.10606`), Section 2:
  characteristic determinant $\Delta(\lambda)$ (`main.tex:244-266`) and Remark 2
  $\tilde{\Delta}(\lambda)$ (`main.tex:339-355`).

## Formalization Notes

None for the characteristic determinant definition or spectral characterization.
-/

public section

namespace Papers.arxiv_2402_10606

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Characteristic boundary matrices and determinants -/

/-- The $2 \times 2$ boundary value matrix $(U_{i+1}(E^{[j+1]}(\cdot, \lambda; t_0)))_{i,j}$
formed by applying the boundary functionals `(2)` to the columns of `diracFundMatAt`. -/
noncomputable def boundaryCharMatAt (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ)
    (t₀ : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    boundaryForm A i (fun x ↦ diracFundMatAt p q lam t₀ x 0 j)
      (fun x ↦ diracFundMatAt p q lam t₀ x 1 j)

/-- Characteristic determinant $\Delta_{t_0}(\lambda) = \det(U_i(E^{[j]}(\cdot, \lambda; t_0)))$
anchored at `t₀`. -/
noncomputable def charDetAt (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ)
    (t₀ : ℝ) (lam : ℂ) : ℂ :=
  (boundaryCharMatAt p q A t₀ lam).det

/-- The characteristic determinant $\Delta(\lambda)$ of problem `(1)–(2)` formed from the
fundamental matrix $E(x, \lambda)$ with $E(\pi/2, \lambda) = I$ (`main.tex:250-257`). -/
noncomputable def charDet (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) (lam : ℂ) : ℂ :=
  charDetAt p q A (Real.pi / 2) lam

/-- The characteristic determinant $\tilde{\Delta}(\lambda)$ formed from the fundamental matrix
$\tilde{E}(x, \lambda)$ with $\tilde{E}(0, \lambda) = I$ (Remark 2, `main.tex:340-355`). -/
noncomputable def charDetZero (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) (lam : ℂ) : ℂ :=
  charDetAt p q A 0 lam

theorem charDet_eq (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) (lam : ℂ) :
    charDet p q A lam =
      boundaryForm A 0 (fun x ↦ diracFundMatrix p q lam x 0 0)
        (fun x ↦ diracFundMatrix p q lam x 1 0) *
      boundaryForm A 1 (fun x ↦ diracFundMatrix p q lam x 0 1)
        (fun x ↦ diracFundMatrix p q lam x 1 1) -
      boundaryForm A 0 (fun x ↦ diracFundMatrix p q lam x 0 1)
        (fun x ↦ diracFundMatrix p q lam x 1 1) *
      boundaryForm A 1 (fun x ↦ diracFundMatrix p q lam x 0 0)
        (fun x ↦ diracFundMatrix p q lam x 1 0) := by
  simp only [charDet, charDetAt, boundaryCharMatAt, Matrix.det_fin_two, Matrix.of_apply,
    diracFundMatrix_def]

theorem charDetZero_eq (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) (lam : ℂ) :
    charDetZero p q A lam =
      boundaryForm A 0 (fun x ↦ diracFundMatrixZero p q lam x 0 0)
        (fun x ↦ diracFundMatrixZero p q lam x 1 0) *
      boundaryForm A 1 (fun x ↦ diracFundMatrixZero p q lam x 0 1)
        (fun x ↦ diracFundMatrixZero p q lam x 1 1) -
      boundaryForm A 0 (fun x ↦ diracFundMatrixZero p q lam x 0 1)
        (fun x ↦ diracFundMatrixZero p q lam x 1 1) *
      boundaryForm A 1 (fun x ↦ diracFundMatrixZero p q lam x 0 0)
        (fun x ↦ diracFundMatrixZero p q lam x 1 0) := by
  simp only [charDetZero, charDetAt, boundaryCharMatAt, Matrix.det_fin_two, Matrix.of_apply,
    diracFundMatrixZero_def]

/-- Changing the normalization anchor from $\pi/2$ to $0$ leaves the characteristic determinant
unchanged: $\tilde{\Delta}(\lambda) = \Delta(\lambda)$. -/
theorem charDetZero_eq_charDet {p q : ℝ → ℂ} (A : Matrix (Fin 2) (Fin 4) ℂ) (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    charDetZero p q A lam = charDet p q A lam := by
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  have hcol (j : Fin 2) :
      ∀ x ∈ Icc 0 Real.pi,
        diracFundMatrixZero p q lam x 0 j =
          diracFundMatrixZero p q lam (Real.pi / 2) 0 j * diracFundMatrix p q lam x 0 0 +
          diracFundMatrixZero p q lam (Real.pi / 2) 1 j * diracFundMatrix p q lam x 0 1 ∧
        diracFundMatrixZero p q lam x 1 j =
          diracFundMatrixZero p q lam (Real.pi / 2) 0 j * diracFundMatrix p q lam x 1 0 +
          diracFundMatrixZero p q lam (Real.pi / 2) 1 j * diracFundMatrix p q lam x 1 1 := by
    simp only [diracFundMatrixZero_def, diracFundMatrix_def]
    have hae := ae_hasDerivAt_diracFundMatAt lam hp hq h0
    refine eqOn_diracFundMatAt_mulVec_of_sol lam hp hq half_pi_mem_Icc
      (isW11OnIcc_diracFundMatAt lam hp hq h0 0 j)
      (isW11OnIcc_diracFundMatAt lam hp hq h0 1 j) ?_
    filter_upwards [hae] with x ⟨h00, h10, h01, h11⟩
    fin_cases j
    · exact ⟨h00, h10⟩
    · exact ⟨h01, h11⟩
  have hmat : boundaryCharMatAt p q A 0 lam =
      boundaryCharMatAt p q A (Real.pi / 2) lam * diracFundMatrixZero p q lam (Real.pi / 2) := by
    ext i j
    simp only [boundaryCharMatAt, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : EqOn (fun x ↦ diracFundMatAt p q lam 0 x 0 j)
        (diracFundMatrixZero p q lam (Real.pi / 2) 0 j •
          (fun x ↦ diracFundMatrix p q lam x 0 0) +
         diracFundMatrixZero p q lam (Real.pi / 2) 1 j •
          (fun x ↦ diracFundMatrix p q lam x 0 1)) (Icc 0 Real.pi) :=
      fun x hx ↦ (hcol j x hx).1
    have h2 : EqOn (fun x ↦ diracFundMatAt p q lam 0 x 1 j)
        (diracFundMatrixZero p q lam (Real.pi / 2) 0 j •
          (fun x ↦ diracFundMatrix p q lam x 1 0) +
         diracFundMatrixZero p q lam (Real.pi / 2) 1 j •
          (fun x ↦ diracFundMatrix p q lam x 1 1)) (Icc 0 Real.pi) :=
      fun x hx ↦ (hcol j x hx).2
    rw [boundaryForm_congr h1 h2, boundaryForm_add, boundaryForm_smul, boundaryForm_smul]
    simp only [diracFundMatrix_def, diracFundMatrixZero_def]
    ring
  simp only [charDetZero, charDet, charDetAt, hmat, Matrix.det_mul]
  have hdet1 : (diracFundMatrixZero p q lam (Real.pi / 2)).det = 1 := by
    rw [diracFundMatrixZero_def]
    exact det_diracFundMatAt lam hp hq h0 half_pi_mem_Icc
  rw [hdet1, mul_one]

/-! ### 2. Embedding $W_1^1[0, \pi]$ solutions into $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ -/

private lemma memLp_of_isW11OnIcc {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    MemLp y 2 (volume.restrict (Ioo 0 Real.pi)) := by
  have hcont : ContinuousOn y (Icc 0 Real.pi) := uIcc_of_le Real.pi_pos.le ▸ hy.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) C ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private noncomputable def diracHilbertOfW11 {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂) : DiracHilbert :=
  WithLp.toLp 2 ((memLp_of_isW11OnIcc hy₁).toLp y₁, (memLp_of_isW11OnIcc hy₂).toLp y₂)

private lemma diracHilbertOfW11_fst_ae {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂) :
    ((diracHilbertOfW11 hy₁ hy₂).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₁ :=
  MemLp.coeFn_toLp (memLp_of_isW11OnIcc hy₁)

private lemma diracHilbertOfW11_snd_ae {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂) :
    ((diracHilbertOfW11 hy₁ hy₂).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₂ :=
  MemLp.coeFn_toLp (memLp_of_isW11OnIcc hy₂)

private lemma diracHilbertOfW11_eq_of_eqOn {y₁ y₂ z₁ z₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂)
    (hz₁ : IsW11OnIcc z₁) (hz₂ : IsW11OnIcc z₂)
    (h1 : EqOn y₁ z₁ (Icc 0 Real.pi)) (h2 : EqOn y₂ z₂ (Icc 0 Real.pi)) :
    diracHilbertOfW11 hy₁ hy₂ = diracHilbertOfW11 hz₁ hz₂ := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply Lp.ext
  · refine (diracHilbertOfW11_fst_ae hy₁ hy₂).trans ?_
    refine EventuallyEq.trans ?_ (diracHilbertOfW11_fst_ae hz₁ hz₂).symm
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact h1 (Ioo_subset_Icc_self hx)
  · refine (diracHilbertOfW11_snd_ae hy₁ hy₂).trans ?_
    refine EventuallyEq.trans ?_ (diracHilbertOfW11_snd_ae hz₁ hz₂).symm
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact h2 (Ioo_subset_Icc_self hx)

private lemma diracHilbertOfW11_ne_zero_of_ne {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 Real.pi)
    (hne : (y₁ x₀, y₂ x₀) ≠ (0, 0)) :
    diracHilbertOfW11 hy₁ hy₂ ≠ 0 := by
  intro hzero
  have h1_ae : y₁ =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 := by
    have h := diracHilbertOfW11_fst_ae hy₁ hy₂
    rw [hzero, WithLp.zero_fst] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 _)
  have h2_ae : y₂ =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 := by
    have h := diracHilbertOfW11_snd_ae hy₁ hy₂
    rw [hzero, WithLp.zero_snd] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 _)
  have hy₁_cont : ContinuousOn y₁ (Icc 0 Real.pi) :=
    uIcc_of_le Real.pi_pos.le ▸ hy₁.continuousOn
  have hy₂_cont : ContinuousOn y₂ (Icc 0 Real.pi) :=
    uIcc_of_le Real.pi_pos.le ▸ hy₂.continuousOn
  have hy₁0 : y₁ x₀ = 0 := eqOn_Icc_of_ae_eq_Ioo hy₁_cont continuousOn_const h1_ae hx₀
  have hy₂0 : y₂ x₀ = 0 := eqOn_Icc_of_ae_eq_Ioo hy₂_cont continuousOn_const h2_ae hx₀
  exact hne (Prod.ext hy₁0 hy₂0)

private lemma norm_diracHilbertOfW11_le {y₁ y₂ : ℝ → ℂ}
    (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂) {C : ℝ}
    (h1 : ∀ x ∈ Icc 0 Real.pi, ‖y₁ x‖ ≤ C)
    (h2 : ∀ x ∈ Icc 0 Real.pi, ‖y₂ x‖ ≤ C) :
    ‖diracHilbertOfW11 hy₁ hy₂‖ ≤ 2 * (volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * C) := by
  have hs : volume (Ioo (0 : ℝ) Real.pi) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hb1 : ‖(memLp_of_isW11OnIcc hy₁).toLp y₁‖ ≤
      volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * C := by
    refine MemLp.norm_toLp_le_measureReal_rpow_mul (by norm_num) hs
      (memLp_of_isW11OnIcc hy₁) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact h1 x (Ioo_subset_Icc_self hx)
  have hb2 : ‖(memLp_of_isW11OnIcc hy₂).toLp y₂‖ ≤
      volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * C := by
    refine MemLp.norm_toLp_le_measureReal_rpow_mul (by norm_num) hs
      (memLp_of_isW11OnIcc hy₂) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact h2 x (Ioo_subset_Icc_self hx)
  have hprod := WithLp.prod_norm_le_norm_fst_add_norm_snd (diracHilbertOfW11 hy₁ hy₂)
  exact (hprod.trans (add_le_add hb1 hb2)).trans_eq (two_mul _).symm

/-! ### 3. Spectrum membership when $\Delta(\lambda) = 0$ -/

/-- Every root $\lambda$ of $\Delta(\lambda) = 0$ belongs to the spectrum $\sigma(\mathbb{L})$
(in fact, is an eigenvalue of $\mathbb{L}$). -/
theorem mem_spectrum_of_charDet_eq_zero {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    {lam : ℂ} (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hdet : charDet p q A lam = 0) :
    lam ∈ (diracOp p q A).spectrum := by
  let M := boundaryCharMatAt p q A (Real.pi / 2) lam
  have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simpa only [charDet, charDetAt, M, Matrix.det_fin_two] using hdet
  have hex : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
      M 0 0 * c₁ + M 0 1 * c₂ = 0 ∧ M 1 0 * c₁ + M 1 1 * c₂ = 0 := by
    by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
    · by_cases h1 : M 1 0 = 0 ∧ M 1 1 = 0
      · exact ⟨1, 0, by simp, by simp [h0.1], by simp [h1.1]⟩
      · refine ⟨M 1 1, -M 1 0, ?_, by simp [h0.1, h0.2], by ring⟩
        intro heq
        apply h1
        exact ⟨neg_eq_zero.mp (congrArg Prod.snd heq), congrArg Prod.fst heq⟩
    · refine ⟨M 0 1, -M 0 0, ?_, by ring, ?_⟩
      · intro heq
        apply h0
        exact ⟨neg_eq_zero.mp (congrArg Prod.snd heq), congrArg Prod.fst heq⟩
      · linear_combination -hMdet
  obtain ⟨c₁, c₂, hcne, hMc0, hMc1⟩ := hex
  let y₁ : ℝ → ℂ := fun x ↦
    c₁ * diracFundMatrix p q lam x 0 0 + c₂ * diracFundMatrix p q lam x 0 1
  let y₂ : ℝ → ℂ := fun x ↦
    c₁ * diracFundMatrix p q lam x 1 0 + c₂ * diracFundMatrix p q lam x 1 1
  have hy₁ : IsW11OnIcc y₁ :=
    ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 0).smul c₁).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 1).smul c₂)
  have hy₂ : IsW11OnIcc y₂ :=
    ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 0).smul c₁).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 1).smul c₂)
  have hode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      diracExpr₁ p q y₁ y₂ x = lam * y₁ x ∧ diracExpr₂ p q y₁ y₂ x = lam * y₂ x := by
    filter_upwards [ae_hasDerivAt_diracFundMatAt lam hp hq half_pi_mem_Icc] with x
      ⟨h00, h10, h01, h11⟩
    have hd1 : HasDerivAt y₁ (q x * y₁ x - (lam + p x) * y₂ x) x := by
      refine ((h00.const_mul c₁).add (h01.const_mul c₂)).congr_deriv ?_
      dsimp only [y₁, y₂]; simp only [diracFundMatrix_def]; ring
    have hd2 : HasDerivAt y₂ ((lam - p x) * y₁ x - q x * y₂ x) x := by
      refine ((h10.const_mul c₁).add (h11.const_mul c₂)).congr_deriv ?_
      dsimp only [y₁, y₂]; simp only [diracFundMatrix_def]; ring
    simp only [diracExpr₁_def, diracExpr₂_def, hd1.deriv, hd2.deriv]
    constructor <;> ring
  have hL₁ : MemLp (diracExpr₁ p q y₁ y₂) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    refine ((memLp_of_isW11OnIcc hy₁).const_mul lam).ae_eq ?_
    filter_upwards [hode] with x ⟨h1, _⟩
    exact h1.symm
  have hL₂ : MemLp (diracExpr₂ p q y₁ y₂) 2 (volume.restrict (Ioo 0 Real.pi)) := by
    refine ((memLp_of_isW11OnIcc hy₂).const_mul lam).ae_eq ?_
    filter_upwards [hode] with x ⟨_, h2⟩
    exact h2.symm
  have hbc : ∀ i : Fin 2, boundaryForm A i y₁ y₂ = 0 := by
    intro i
    have heq1 : y₁ = c₁ • (fun x ↦ diracFundMatrix p q lam x 0 0) +
        c₂ • (fun x ↦ diracFundMatrix p q lam x 0 1) := by
      ext x; simp only [y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heq2 : y₂ = c₁ • (fun x ↦ diracFundMatrix p q lam x 1 0) +
        c₂ • (fun x ↦ diracFundMatrix p q lam x 1 1) := by
      ext x; simp only [y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq1, heq2, boundaryForm_add, boundaryForm_smul, boundaryForm_smul]
    match i with
    | 0 =>
      have h0 : M 0 0 * c₁ + M 0 1 * c₂ = 0 := hMc0
      simp only [M, boundaryCharMatAt, Matrix.of_apply] at h0
      simp only [diracFundMatrix_def]
      linear_combination h0
    | 1 =>
      have h1 : M 1 0 * c₁ + M 1 1 * c₂ = 0 := hMc1
      simp only [M, boundaryCharMatAt, Matrix.of_apply] at h1
      simp only [diracFundMatrix_def]
      linear_combination h1
  let u := diracHilbertOfW11 hy₁ hy₂
  have hu_dom : u ∈ (diracOp p q A).domain :=
    mem_diracOp_domain_iff.mpr ⟨y₁, y₂, hy₁, hy₂,
      diracHilbertOfW11_fst_ae hy₁ hy₂, diracHilbertOfW11_snd_ae hy₁ hy₂, hL₁, hL₂, hbc⟩
  have hu_ne : u ≠ 0 := by
    refine diracHilbertOfW11_ne_zero_of_ne hy₁ hy₂ half_pi_mem_Icc ?_
    simp only [y₁, y₂, diracFundMatrix_half_pi lam hp hq, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add]
    exact hcne
  have heig : diracOp p q A ⟨u, hu_dom⟩ = lam • u := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul]
    apply Prod.ext <;> apply Lp.ext
    · refine (diracOp_apply_fst_ae ⟨u, hu_dom⟩ hy₁ hy₂
        (diracHilbertOfW11_fst_ae hy₁ hy₂) (diracHilbertOfW11_snd_ae hy₁ hy₂)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul lam u.fst).symm
      filter_upwards [hode, diracHilbertOfW11_fst_ae hy₁ hy₂] with x ⟨h1, _⟩ hfu
      dsimp only [u]
      simp only [h1, hfu, Pi.smul_apply, smul_eq_mul]
    · refine (diracOp_apply_snd_ae ⟨u, hu_dom⟩ hy₁ hy₂
        (diracHilbertOfW11_fst_ae hy₁ hy₂) (diracHilbertOfW11_snd_ae hy₁ hy₂)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul lam u.snd).symm
      filter_upwards [hode, diracHilbertOfW11_snd_ae hy₁ hy₂] with x ⟨_, h2⟩ hfu
      dsimp only [u]
      simp only [h2, hfu, Pi.smul_apply, smul_eq_mul]
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  have hzero := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨u, hu_dom⟩ heig
  exact hu_ne (congrArg Subtype.val hzero)

/-! ### 4. Green's-function resolvent when $\Delta(\lambda) \neq 0$ -/

private lemma integrableOn_L2Interval (g : L2Interval) :
    IntegrableOn (g : ℝ → ℂ) (Ioo 0 Real.pi) :=
  (Lp.memLp g).integrable one_le_two

private lemma diracInhomSol_congr_ae_on_Icc {p q f₁ f₂ g₁ g₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi))
    (hg₁ : IntegrableOn g₁ (Ioo 0 Real.pi)) (hg₂ : IntegrableOn g₂ (Ioo 0 Real.pi))
    (h1 : f₁ =ᵐ[volume.restrict (Ioo 0 Real.pi)] g₁)
    (h2 : f₂ =ᵐ[volume.restrict (Ioo 0 Real.pi)] g₂) :
    EqOn (diracInhomSol p q lam f₁ f₂) (diracInhomSol p q lam g₁ g₂) (Icc 0 Real.pi) := by
  let u₁ := fun x ↦ (diracInhomSol p q lam f₁ f₂ x).1 - (diracInhomSol p q lam g₁ g₂ x).1
  let u₂ := fun x ↦ (diracInhomSol p q lam f₁ f₂ x).2 - (diracInhomSol p q lam g₁ g₂ x).2
  have hu₁ : IsW11OnIcc u₁ :=
    (isW11OnIcc_diracInhomSol_fst lam hp hq hf₁ hf₂).sub
      (isW11OnIcc_diracInhomSol_fst lam hp hq hg₁ hg₂)
  have hu₂ : IsW11OnIcc u₂ :=
    (isW11OnIcc_diracInhomSol_snd lam hp hq hf₁ hf₂).sub
      (isW11OnIcc_diracInhomSol_snd lam hp hq hg₁ hg₂)
  have hode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt u₁ (q x * u₁ x - (lam + p x) * u₂ x) x ∧
      HasDerivAt u₂ ((lam - p x) * u₁ x - q x * u₂ x) x := by
    filter_upwards [ae_hasDerivAt_diracInhomSol lam hp hq hf₁ hf₂,
      ae_hasDerivAt_diracInhomSol lam hp hq hg₁ hg₂, h1, h2] with x ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ he1 he2
    constructor
    · refine (hf1.sub hg1).congr_deriv ?_
      dsimp only [u₁, u₂]; rw [he2]; ring
    · refine (hf2.sub hg2).congr_deriv ?_
      dsimp only [u₁, u₂]; rw [he1]; ring
  have hut₀ : (u₁ (Real.pi / 2), u₂ (Real.pi / 2)) = (0, 0) := by
    have hf0 := diracInhomSol_eq lam hp hq hf₁ hf₂ (Real.pi / 2)
    have hg0 := diracInhomSol_eq lam hp hq hg₁ hg₂ (Real.pi / 2)
    rw [anchorCaratheodorySol_at] at hf0 hg0
    ext <;> simp [u₁, u₂, hf0, hg0]
  have heq := eqOn_diracIVPSol_of_sol lam hp hq half_pi_mem_Icc hu₁ hu₂ hode
  have hzero : EqOn (diracIVPSol p q lam (Real.pi / 2) (0, 0))
      (fun _ : ℝ ↦ ((0 : ℂ), (0 : ℂ))) (Icc 0 Real.pi) := by
    refine (eqOn_diracIVPSol_of_sol lam hp hq half_pi_mem_Icc isW11OnIcc_zero
      isW11OnIcc_zero ?_).symm.trans fun x _ ↦ ?_
    · filter_upwards with x
      exact ⟨(hasDerivAt_const x (0 : ℂ)).congr_deriv (by simp),
        (hasDerivAt_const x (0 : ℂ)).congr_deriv (by simp)⟩
    · exact Prod.ext rfl rfl
  intro x hx
  have h1 := heq hx
  rw [hut₀] at h1
  have h2 := h1.trans (hzero hx)
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h2))
    (sub_eq_zero.mp (congrArg Prod.snd h2))

private lemma integral_norm_pair_le (f : DiracHilbert) :
    (∫ s in (0 : ℝ)..Real.pi,
      ‖((f.snd : ℝ → ℂ) s, -((f.fst : ℝ → ℂ) s))‖) ≤ (Real.pi + 1) * ‖f‖ := by
  have hunit (g : DiracHilbert) (hg : ‖g‖ ≤ 1) :
      (∫ s in (0 : ℝ)..Real.pi,
        ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖) ≤ Real.pi + 1 := by
    have hg1 : IntegrableOn (fun s ↦ ‖(g.fst : ℝ → ℂ) s‖ ^ 2) (Ioo 0 Real.pi) :=
      (Lp.memLp g.fst).norm.integrable_sq
    have hg2 : IntegrableOn (fun s ↦ ‖(g.snd : ℝ → ℂ) s‖ ^ 2) (Ioo 0 Real.pi) :=
      (Lp.memLp g.snd).norm.integrable_sq
    have hgi1 : IntervalIntegrable (fun s ↦ ‖(g.fst : ℝ → ℂ) s‖ ^ 2) volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hg1
    have hgi2 : IntervalIntegrable (fun s ↦ ‖(g.snd : ℝ → ℂ) s‖ ^ 2) volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hg2
    have hgp : IntervalIntegrable
        (fun s ↦ ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖) volume 0 Real.pi := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr ?_
      exact ((integrableOn_L2Interval g.snd).prodMk (integrableOn_L2Interval g.fst).neg).norm
    have hdom : IntervalIntegrable
        (fun s ↦ (1 : ℝ) + ‖(g.fst : ℝ → ℂ) s‖ ^ 2 + ‖(g.snd : ℝ → ℂ) s‖ ^ 2) volume 0 Real.pi :=
      (intervalIntegrable_const.add hgi1).add hgi2
    have hpt : ∀ s ∈ Icc (0 : ℝ) Real.pi,
        ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖ ≤
          1 + ‖(g.fst : ℝ → ℂ) s‖ ^ 2 + ‖(g.snd : ℝ → ℂ) s‖ ^ 2 := by
      intro s _
      simp only [Prod.norm_mk, norm_neg]
      have ha : ‖(g.snd : ℝ → ℂ) s‖ ≤ 1 + ‖(g.snd : ℝ → ℂ) s‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(g.snd : ℝ → ℂ) s‖ - 1 / 2)]
      have hb : ‖(g.fst : ℝ → ℂ) s‖ ≤ 1 + ‖(g.fst : ℝ → ℂ) s‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(g.fst : ℝ → ℂ) s‖ - 1 / 2)]
      exact max_le (by linarith [sq_nonneg ‖(g.fst : ℝ → ℂ) s‖])
        (by linarith [sq_nonneg ‖(g.snd : ℝ → ℂ) s‖])
    calc ∫ s in (0 : ℝ)..Real.pi, ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖
      _ ≤ ∫ s in (0 : ℝ)..Real.pi,
            ((1 : ℝ) + ‖(g.fst : ℝ → ℂ) s‖ ^ 2 + ‖(g.snd : ℝ → ℂ) s‖ ^ 2) :=
          intervalIntegral.integral_mono_on Real.pi_pos.le hgp hdom hpt
      _ = (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ)) +
            (∫ s in (0 : ℝ)..Real.pi, ‖(g.fst : ℝ → ℂ) s‖ ^ 2) +
            (∫ s in (0 : ℝ)..Real.pi, ‖(g.snd : ℝ → ℂ) s‖ ^ 2) := by
          rw [intervalIntegral.integral_add (intervalIntegrable_const.add hgi1) hgi2,
            intervalIntegral.integral_add intervalIntegrable_const hgi1]
      _ = Real.pi + ‖g.fst‖ ^ 2 + ‖g.snd‖ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
          have hs1 : ∫ s in (0 : ℝ)..Real.pi, ‖(g.fst : ℝ → ℂ) s‖ ^ 2 = ‖g.fst‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le Real.pi_pos.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
            exact MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g.fst
          have hs2 : ∫ s in (0 : ℝ)..Real.pi, ‖(g.snd : ℝ → ℂ) s‖ ^ 2 = ‖g.snd‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le Real.pi_pos.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
            exact MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g.snd
          rw [hs1, hs2]
      _ = Real.pi + ‖g‖ ^ 2 := by
          rw [add_assoc, ← WithLp.prod_norm_sq_eq_of_L2 g]
      _ ≤ Real.pi + 1 := by
          nlinarith [norm_nonneg g]
  by_cases hf0 : ‖f‖ = 0
  · have hfeq : f = 0 := norm_eq_zero.mp hf0
    subst hfeq
    have h0ae : ∀ᵐ s ∂volume.restrict (Ioo 0 Real.pi),
        ‖(((0 : DiracHilbert).snd : ℝ → ℂ) s, -(((0 : DiracHilbert).fst : ℝ → ℂ) s))‖ = 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 Real.pi))] with s hs
      simp only [WithLp.zero_fst, WithLp.zero_snd, hs, Pi.zero_apply, neg_zero,
        Prod.mk_zero_zero, norm_zero]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_congr_ae h0ae, integral_zero, hf0, mul_zero]
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    set g : DiracHilbert := (‖f‖⁻¹ : ℝ) • f
    have hgnorm : ‖g‖ ≤ 1 := by
      simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf0, le_refl]
    have hscale : ∀ᵐ s ∂volume.restrict (Ioo 0 Real.pi),
        ‖((f.snd : ℝ → ℂ) s, -((f.fst : ℝ → ℂ) s))‖ =
          ‖f‖ * ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖ := by
      have h1 := Lp.coeFn_smul (‖f‖⁻¹ : ℝ) f.fst
      have h2 := Lp.coeFn_smul (‖f‖⁻¹ : ℝ) f.snd
      filter_upwards [h1, h2] with s hs1 hs2
      have hgf : ((g.fst : ℝ → ℂ) s) = (‖f‖⁻¹ : ℝ) • (f.fst : ℝ → ℂ) s := by
        have hsmul : g.fst = (‖f‖⁻¹ : ℝ) • f.fst := rfl
        rw [hsmul, hs1, Pi.smul_apply]
      have hgs : ((g.snd : ℝ → ℂ) s) = (‖f‖⁻¹ : ℝ) • (f.snd : ℝ → ℂ) s := by
        have hsmul : g.snd = (‖f‖⁻¹ : ℝ) • f.snd := rfl
        rw [hsmul, hs2, Pi.smul_apply]
      rw [Prod.norm_mk, norm_neg, Prod.norm_mk, norm_neg, hgf, hgs, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hfpos.le),
        ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hfpos.le), mul_inv_cancel_left₀ hf0]
    have hint_eq : (∫ s in (0 : ℝ)..Real.pi,
        ‖((f.snd : ℝ → ℂ) s, -((f.fst : ℝ → ℂ) s))‖) =
        ‖f‖ * ∫ s in (0 : ℝ)..Real.pi,
          ‖((g.snd : ℝ → ℂ) s, -((g.fst : ℝ → ℂ) s))‖ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hscale, integral_const_mul]
    rw [hint_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit g hgnorm) hfpos.le

/-- Any $\lambda \in \mathbb{C}$ with $\Delta(\lambda) \neq 0$ lies in the resolvent set
$\rho(\mathbb{L})$ via explicit construction of the Green's-function resolvent operator. -/
theorem mem_resolventSet_of_charDet_ne_zero {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    {lam : ℂ} (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hdet : charDet p q A lam ≠ 0) :
    lam ∈ (diracOp p q A).resolventSet := by
  let M := boundaryCharMatAt p q A (Real.pi / 2) lam
  have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = charDet p q A lam := by
    simp only [charDet, charDetAt, M, Matrix.det_fin_two]
  let c₁ : DiracHilbert → ℂ := fun f ↦
    let yp := diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ)
    (-(M 1 1 * boundaryForm A 0 (fun x ↦ (yp x).1) (fun x ↦ (yp x).2) -
      M 0 1 * boundaryForm A 1 (fun x ↦ (yp x).1) (fun x ↦ (yp x).2))) / charDet p q A lam
  let c₂ : DiracHilbert → ℂ := fun f ↦
    let yp := diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ)
    (-(-M 1 0 * boundaryForm A 0 (fun x ↦ (yp x).1) (fun x ↦ (yp x).2) +
      M 0 0 * boundaryForm A 1 (fun x ↦ (yp x).1) (fun x ↦ (yp x).2))) / charDet p q A lam
  let y₁ : DiracHilbert → ℝ → ℂ := fun f x ↦
    (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1 +
      c₁ f * diracFundMatrix p q lam x 0 0 + c₂ f * diracFundMatrix p q lam x 0 1
  let y₂ : DiracHilbert → ℝ → ℂ := fun f x ↦
    (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2 +
      c₁ f * diracFundMatrix p q lam x 1 0 + c₂ f * diracFundMatrix p q lam x 1 1
  have hy₁_w11 (f : DiracHilbert) : IsW11OnIcc (y₁ f) :=
    ((isW11OnIcc_diracInhomSol_fst lam hp hq
      (integrableOn_L2Interval f.fst) (integrableOn_L2Interval f.snd)).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 0).smul (c₁ f))).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 0 1).smul (c₂ f))
  have hy₂_w11 (f : DiracHilbert) : IsW11OnIcc (y₂ f) :=
    ((isW11OnIcc_diracInhomSol_snd lam hp hq
      (integrableOn_L2Interval f.fst) (integrableOn_L2Interval f.snd)).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 0).smul (c₁ f))).add
      ((isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc 1 1).smul (c₂ f))
  have hode (f : DiracHilbert) : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      diracExpr₁ p q (y₁ f) (y₂ f) x = lam * y₁ f x - (f.fst : ℝ → ℂ) x ∧
      diracExpr₂ p q (y₁ f) (y₂ f) x = lam * y₂ f x - (f.snd : ℝ → ℂ) x := by
    have hp_ode := ae_hasDerivAt_diracInhomSol lam hp hq
      (integrableOn_L2Interval f.fst) (integrableOn_L2Interval f.snd)
    have hf_ode := ae_hasDerivAt_diracFundMatAt lam hp hq half_pi_mem_Icc
    filter_upwards [hp_ode, hf_ode] with x ⟨hp1, hp2⟩ ⟨h00, h10, h01, h11⟩
    have hd1 : HasDerivAt (y₁ f)
        (q x * y₁ f x - (lam + p x) * y₂ f x + (f.snd : ℝ → ℂ) x) x := by
      refine (((hp1.add (h00.const_mul (c₁ f))).add (h01.const_mul (c₂ f)))).congr_deriv ?_
      dsimp only [y₁, y₂]; simp only [diracFundMatrix_def]; ring
    have hd2 : HasDerivAt (y₂ f)
        ((lam - p x) * y₁ f x - q x * y₂ f x - (f.fst : ℝ → ℂ) x) x := by
      refine (((hp2.add (h10.const_mul (c₁ f))).add (h11.const_mul (c₂ f)))).congr_deriv ?_
      dsimp only [y₁, y₂]; simp only [diracFundMatrix_def]; ring
    simp only [diracExpr₁_def, diracExpr₂_def, hd1.deriv, hd2.deriv]
    constructor <;> ring
  have hbc (f : DiracHilbert) (i : Fin 2) : boundaryForm A i (y₁ f) (y₂ f) = 0 := by
    have heq1 : y₁ f = (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1) +
        c₁ f • (fun x ↦ diracFundMatrix p q lam x 0 0) +
        c₂ f • (fun x ↦ diracFundMatrix p q lam x 0 1) := by
      ext x; simp only [y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heq2 : y₂ f = (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2) +
        c₁ f • (fun x ↦ diracFundMatrix p q lam x 1 0) +
        c₂ f • (fun x ↦ diracFundMatrix p q lam x 1 1) := by
      ext x; simp only [y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [heq1, heq2, boundaryForm_add, boundaryForm_smul]
    match i with
    | 0 =>
      have h0 : boundaryForm A 0
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2) +
          c₁ f * M 0 0 + c₂ f * M 0 1 = 0 := by
        dsimp only [c₁, c₂]
        field_simp [hdet]
        linear_combination -(boundaryForm A 0
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)) * hMdet
      simp only [M, boundaryCharMatAt, Matrix.of_apply] at h0
      simp only [diracFundMatrix_def]
      exact h0
    | 1 =>
      have h1 : boundaryForm A 1
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2) +
          c₁ f * M 1 0 + c₂ f * M 1 1 = 0 := by
        dsimp only [c₁, c₂]
        field_simp [hdet]
        linear_combination -(boundaryForm A 1
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)) * hMdet
      simp only [M, boundaryCharMatAt, Matrix.of_apply] at h1
      simp only [diracFundMatrix_def]
      exact h1
  let R0 : DiracHilbert → DiracHilbert := fun f ↦
    diracHilbertOfW11 (hy₁_w11 f) (hy₂_w11 f)
  have hR0_add (f g : DiracHilbert) : R0 (f + g) = R0 f + R0 g := by
    have hae1 : ((f + g).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (f.fst : ℝ → ℂ) + (g.fst : ℝ → ℂ) := by
      change (((f + g).ofLp).1 : ℝ → ℂ) =ᵐ[_] (f.ofLp.1 : ℝ → ℂ) + (g.ofLp.1 : ℝ → ℂ)
      rw [WithLp.ofLp_add]; exact Lp.coeFn_add f.fst g.fst
    have hae2 : ((f + g).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        (f.snd : ℝ → ℂ) + (g.snd : ℝ → ℂ) := by
      change (((f + g).ofLp).2 : ℝ → ℂ) =ᵐ[_] (f.ofLp.2 : ℝ → ℂ) + (g.ofLp.2 : ℝ → ℂ)
      rw [WithLp.ofLp_add]; exact Lp.coeFn_add f.snd g.snd
    have hinhom : EqOn (diracInhomSol p q lam ((f + g).fst : ℝ → ℂ) ((f + g).snd : ℝ → ℂ))
        (fun x ↦ diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x +
          diracInhomSol p q lam (g.fst : ℝ → ℂ) (g.snd : ℝ → ℂ) x) (Icc 0 Real.pi) := by
      refine (diracInhomSol_congr_ae_on_Icc lam hp hq
        (integrableOn_L2Interval (f + g).fst) (integrableOn_L2Interval (f + g).snd)
        ((integrableOn_L2Interval f.fst).add (integrableOn_L2Interval g.fst))
        ((integrableOn_L2Interval f.snd).add (integrableOn_L2Interval g.snd))
        hae1 hae2).trans ?_
      exact diracInhomSol_add lam hp hq (integrableOn_L2Interval f.fst)
        (integrableOn_L2Interval f.snd) (integrableOn_L2Interval g.fst)
        (integrableOn_L2Interval g.snd)
    have hbf (i : Fin 2) :
        boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam ((f + g).fst : ℝ → ℂ) ((f + g).snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam ((f + g).fst : ℝ → ℂ) ((f + g).snd : ℝ → ℂ) x).2) =
        boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2) +
        boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam (g.fst : ℝ → ℂ) (g.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (g.fst : ℝ → ℂ) (g.snd : ℝ → ℂ) x).2) := by
      rw [← boundaryForm_add]
      exact boundaryForm_congr (fun x hx ↦ congrArg Prod.fst (hinhom hx))
        (fun x hx ↦ congrArg Prod.snd (hinhom hx))
    have hc1 : c₁ (f + g) = c₁ f + c₁ g := by
      dsimp only [c₁]; rw [hbf 0, hbf 1]; ring
    have hc2 : c₂ (f + g) = c₂ f + c₂ g := by
      dsimp only [c₂]; rw [hbf 0, hbf 1]; ring
    have hy1_eq : EqOn (y₁ (f + g)) (y₁ f + y₁ g) (Icc 0 Real.pi) := by
      intro x hx
      simp only [y₁, Pi.add_apply, congrArg Prod.fst (hinhom hx), Prod.fst_add, hc1, hc2]
      ring
    have hy2_eq : EqOn (y₂ (f + g)) (y₂ f + y₂ g) (Icc 0 Real.pi) := by
      intro x hx
      simp only [y₂, Pi.add_apply, congrArg Prod.snd (hinhom hx), Prod.snd_add, hc1, hc2]
      ring
    have hsum_eq : diracHilbertOfW11 ((hy₁_w11 f).add (hy₁_w11 g)) ((hy₂_w11 f).add (hy₂_w11 g)) =
        R0 f + R0 g := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_add]
      apply Prod.ext <;> apply Lp.ext
      · refine (diracHilbertOfW11_fst_ae _ _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add (R0 f).fst (R0 g).fst).symm
        filter_upwards [diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f),
          diracHilbertOfW11_fst_ae (hy₁_w11 g) (hy₂_w11 g)] with x hfx hgx
        dsimp only [R0]
        simp only [Pi.add_apply, hfx, hgx]
      · refine (diracHilbertOfW11_snd_ae _ _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add (R0 f).snd (R0 g).snd).symm
        filter_upwards [diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f),
          diracHilbertOfW11_snd_ae (hy₁_w11 g) (hy₂_w11 g)] with x hfx hgx
        dsimp only [R0]
        simp only [Pi.add_apply, hfx, hgx]
    exact (diracHilbertOfW11_eq_of_eqOn (hy₁_w11 (f + g)) (hy₂_w11 (f + g))
      ((hy₁_w11 f).add (hy₁_w11 g)) ((hy₂_w11 f).add (hy₂_w11 g)) hy1_eq hy2_eq).trans hsum_eq
  have hR0_smul (a : ℂ) (f : DiracHilbert) : R0 (a • f) = a • R0 f := by
    have hae1 : ((a • f).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        a • (f.fst : ℝ → ℂ) := by
      change (((a • f).ofLp).1 : ℝ → ℂ) =ᵐ[_] a • (f.ofLp.1 : ℝ → ℂ)
      rw [WithLp.ofLp_smul]; exact Lp.coeFn_smul a f.fst
    have hae2 : ((a • f).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
        a • (f.snd : ℝ → ℂ) := by
      change (((a • f).ofLp).2 : ℝ → ℂ) =ᵐ[_] a • (f.ofLp.2 : ℝ → ℂ)
      rw [WithLp.ofLp_smul]; exact Lp.coeFn_smul a f.snd
    have hinhom : EqOn (diracInhomSol p q lam ((a • f).fst : ℝ → ℂ) ((a • f).snd : ℝ → ℂ))
        (fun x ↦ a • diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x) (Icc 0 Real.pi) := by
      refine (diracInhomSol_congr_ae_on_Icc lam hp hq
        (integrableOn_L2Interval (a • f).fst) (integrableOn_L2Interval (a • f).snd)
        ((integrableOn_L2Interval f.fst).smul a) ((integrableOn_L2Interval f.snd).smul a)
        hae1 hae2).trans ?_
      exact diracInhomSol_smul lam a hp hq (integrableOn_L2Interval f.fst)
        (integrableOn_L2Interval f.snd)
    have hbf (i : Fin 2) :
        boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam ((a • f).fst : ℝ → ℂ) ((a • f).snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam ((a • f).fst : ℝ → ℂ) ((a • f).snd : ℝ → ℂ) x).2) =
        a * boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2) := by
      rw [← boundaryForm_smul]
      exact boundaryForm_congr (fun x hx ↦ congrArg Prod.fst (hinhom hx))
        (fun x hx ↦ congrArg Prod.snd (hinhom hx))
    have hc1 : c₁ (a • f) = a * c₁ f := by
      dsimp only [c₁]; rw [hbf 0, hbf 1]; ring
    have hc2 : c₂ (a • f) = a * c₂ f := by
      dsimp only [c₂]; rw [hbf 0, hbf 1]; ring
    have hy1_eq : EqOn (y₁ (a • f)) (a • y₁ f) (Icc 0 Real.pi) := by
      intro x hx
      simp only [y₁, Pi.smul_apply, smul_eq_mul, Prod.smul_fst,
        congrArg Prod.fst (hinhom hx), hc1, hc2]
      ring
    have hy2_eq : EqOn (y₂ (a • f)) (a • y₂ f) (Icc 0 Real.pi) := by
      intro x hx
      simp only [y₂, Pi.smul_apply, smul_eq_mul, Prod.smul_snd,
        congrArg Prod.snd (hinhom hx), hc1, hc2]
      ring
    have hsmul_eq : diracHilbertOfW11 ((hy₁_w11 f).smul a) ((hy₂_w11 f).smul a) = a • R0 f := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_smul]
      apply Prod.ext <;> apply Lp.ext
      · refine (diracHilbertOfW11_fst_ae _ _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul a (R0 f).fst).symm
        filter_upwards [diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f)] with x hfx
        dsimp only [R0]
        simp only [Pi.smul_apply, smul_eq_mul, hfx]
      · refine (diracHilbertOfW11_snd_ae _ _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul a (R0 f).snd).symm
        filter_upwards [diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f)] with x hfx
        dsimp only [R0]
        simp only [Pi.smul_apply, smul_eq_mul, hfx]
    exact (diracHilbertOfW11_eq_of_eqOn (hy₁_w11 (a • f)) (hy₂_w11 (a • f))
      ((hy₁_w11 f).smul a) ((hy₂_w11 f).smul a) hy1_eq hy2_eq).trans hsmul_eq
  have hR0_bound : ∃ C : ℝ, ∀ f : DiracHilbert, ‖R0 f‖ ≤ C * ‖f‖ := by
    have hE_cont (i j : Fin 2) :
        ContinuousOn (fun x ↦ diracFundMatrix p q lam x i j) (Icc 0 Real.pi) :=
      uIcc_of_le Real.pi_pos.le ▸
        (isW11OnIcc_diracFundMatAt lam hp hq half_pi_mem_Icc i j).continuousOn
    obtain ⟨B00, hB00⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE_cont 0 0)
    obtain ⟨B01, hB01⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE_cont 0 1)
    obtain ⟨B10, hB10⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE_cont 1 0)
    obtain ⟨B11, hB11⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE_cont 1 1)
    let BF : ℝ := max (max ‖B00‖ ‖B01‖) (max ‖B10‖ ‖B11‖)
    have hBF_nonneg : 0 ≤ BF := le_trans (norm_nonneg _)
      ((le_max_left _ _).trans (le_max_left _ _))
    have hBF (i j : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
        ‖diracFundMatrix p q lam x i j‖ ≤ BF := by
      fin_cases i <;> fin_cases j
      · exact (hB00 x hx).trans ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (hB01 x hx).trans ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact (hB10 x hx).trans ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hB11 x hx).trans
          ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    let Kexp : ℝ := (Real.pi + 1) *
      Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖)
    have hKexp_nonneg : 0 ≤ Kexp :=
      mul_nonneg (by linarith [Real.pi_pos]) (Real.exp_nonneg _)
    let BA : ℝ := ∑ i : Fin 2, ∑ j : Fin 4, ‖A i j‖
    have hBA_nonneg : 0 ≤ BA :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let Kc1 : ℝ := (‖M 1 1‖ + ‖M 0 1‖) * BA * Kexp / ‖charDet p q A lam‖
    let Kc2 : ℝ := (‖M 1 0‖ + ‖M 0 0‖) * BA * Kexp / ‖charDet p q A lam‖
    have hKc1_nonneg : 0 ≤ Kc1 := div_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hBA_nonneg) hKexp_nonneg)
      (norm_nonneg _)
    have hKc2_nonneg : 0 ≤ Kc2 := div_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hBA_nonneg) hKexp_nonneg)
      (norm_nonneg _)
    let Cpt : ℝ := Kexp + Kc1 * BF + Kc2 * BF
    have hCpt_nonneg : 0 ≤ Cpt :=
      add_nonneg (add_nonneg hKexp_nonneg (mul_nonneg hKc1_nonneg hBF_nonneg))
        (mul_nonneg hKc2_nonneg hBF_nonneg)
    refine ⟨2 * (volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * Cpt), fun f ↦ ?_⟩
    have hyp {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
        ‖diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x‖ ≤ Kexp * ‖f‖ := by
      calc ‖diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x‖
        _ ≤ (∫ s in (0 : ℝ)..Real.pi, ‖((f.snd : ℝ → ℂ) s, -((f.fst : ℝ → ℂ) s))‖) *
              Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖) :=
            norm_diracInhomSol_le lam hp hq (integrableOn_L2Interval f.fst)
              (integrableOn_L2Interval f.snd) hx
        _ ≤ ((Real.pi + 1) * ‖f‖) *
              Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖) :=
            mul_le_mul_of_nonneg_right (integral_norm_pair_le f) (Real.exp_nonneg _)
        _ = Kexp * ‖f‖ := by dsimp only [Kexp]; ring
    have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.mpr Real.pi_pos.le
    have hpi : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
    have hbf_bound (i : Fin 2) :
        ‖boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)‖ ≤
          BA * (Kexp * ‖f‖) := by
      have hi_le : ∑ j : Fin 4, ‖A i j‖ ≤ BA :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      have hterm : ‖boundaryForm A i
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
          (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)‖ ≤
          (∑ j : Fin 4, ‖A i j‖) * (Kexp * ‖f‖) := by
        simp only [boundaryForm_def, Fin.sum_univ_four]
        have b0 : ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) 0).1‖ ≤ Kexp * ‖f‖ :=
          (norm_fst_le _).trans (hyp h0)
        have b1 : ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) 0).2‖ ≤ Kexp * ‖f‖ :=
          (norm_snd_le _).trans (hyp h0)
        have b2 : ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) Real.pi).1‖ ≤
            Kexp * ‖f‖ :=
          (norm_fst_le _).trans (hyp hpi)
        have b3 : ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) Real.pi).2‖ ≤
            Kexp * ‖f‖ :=
          (norm_snd_le _).trans (hyp hpi)
        let z0 := (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) 0).1
        let z1 := (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) 0).2
        let z2 := (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) Real.pi).1
        let z3 := (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) Real.pi).2
        calc ‖A i 0 * z0 + A i 1 * z1 + A i 2 * z2 + A i 3 * z3‖
          _ ≤ ‖A i 0 * z0 + A i 1 * z1 + A i 2 * z2‖ + ‖A i 3 * z3‖ := norm_add_le _ _
          _ ≤ ‖A i 0 * z0 + A i 1 * z1‖ + ‖A i 2 * z2‖ + ‖A i 3 * z3‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ ‖A i 0‖ * ‖z0‖ + ‖A i 1‖ * ‖z1‖ + ‖A i 2‖ * ‖z2‖ + ‖A i 3‖ * ‖z3‖ := by
              simp only [← norm_mul]; gcongr; exact norm_add_le _ _
          _ ≤ ‖A i 0‖ * (Kexp * ‖f‖) + ‖A i 1‖ * (Kexp * ‖f‖) +
                ‖A i 2‖ * (Kexp * ‖f‖) + ‖A i 3‖ * (Kexp * ‖f‖) := by
              gcongr
          _ = (‖A i 0‖ + ‖A i 1‖ + ‖A i 2‖ + ‖A i 3‖) * (Kexp * ‖f‖) := by ring
      exact hterm.trans (mul_le_mul_of_nonneg_right hi_le (mul_nonneg hKexp_nonneg (norm_nonneg f)))
    have hc1_bound : ‖c₁ f‖ ≤ Kc1 * ‖f‖ := by
      dsimp only [c₁, Kc1]
      rw [norm_div, norm_neg, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg (charDet p q A lam))
      let bf0 := boundaryForm A 0
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)
      let bf1 := boundaryForm A 1
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)
      calc ‖M 1 1 * bf0 - M 0 1 * bf1‖
        _ ≤ ‖M 1 1‖ * ‖bf0‖ + ‖M 0 1‖ * ‖bf1‖ := by
            simp only [← norm_mul]; exact norm_sub_le _ _
        _ ≤ ‖M 1 1‖ * (BA * (Kexp * ‖f‖)) + ‖M 0 1‖ * (BA * (Kexp * ‖f‖)) := by
            gcongr
            · exact hbf_bound 0
            · exact hbf_bound 1
        _ = (‖M 1 1‖ + ‖M 0 1‖) * BA * Kexp * ‖f‖ := by ring
    have hc2_bound : ‖c₂ f‖ ≤ Kc2 * ‖f‖ := by
      dsimp only [c₂, Kc2]
      rw [norm_div, norm_neg, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg (charDet p q A lam))
      let bf0 := boundaryForm A 0
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)
      let bf1 := boundaryForm A 1
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1)
        (fun x ↦ (diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2)
      calc ‖-M 1 0 * bf0 + M 0 0 * bf1‖
        _ ≤ ‖-M 1 0 * bf0‖ + ‖M 0 0 * bf1‖ := norm_add_le _ _
        _ = ‖M 1 0‖ * ‖bf0‖ + ‖M 0 0‖ * ‖bf1‖ := by simp only [norm_mul, norm_neg]
        _ ≤ ‖M 1 0‖ * (BA * (Kexp * ‖f‖)) + ‖M 0 0‖ * (BA * (Kexp * ‖f‖)) := by
            gcongr
            · exact hbf_bound 0
            · exact hbf_bound 1
        _ = (‖M 1 0‖ + ‖M 0 0‖) * BA * Kexp * ‖f‖ := by ring
    have hy1_bound (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : ‖y₁ f x‖ ≤ Cpt * ‖f‖ := by
      dsimp only [y₁, Cpt]
      calc ‖_ + c₁ f * diracFundMatrix p q lam x 0 0 + c₂ f * diracFundMatrix p q lam x 0 1‖
        _ ≤ ‖_ + c₁ f * diracFundMatrix p q lam x 0 0‖ +
              ‖c₂ f * diracFundMatrix p q lam x 0 1‖ := norm_add_le _ _
        _ ≤ ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).1‖ +
              ‖c₁ f‖ * ‖diracFundMatrix p q lam x 0 0‖ +
              ‖c₂ f‖ * ‖diracFundMatrix p q lam x 0 1‖ := by
            simp only [← norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ Kexp * ‖f‖ + (Kc1 * ‖f‖) * BF + (Kc2 * ‖f‖) * BF := by
            gcongr
            · exact (norm_fst_le _).trans (hyp hx)
            · exact hBF 0 0 hx
            · exact hBF 0 1 hx
        _ = (Kexp + Kc1 * BF + Kc2 * BF) * ‖f‖ := by ring
    have hy2_bound (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : ‖y₂ f x‖ ≤ Cpt * ‖f‖ := by
      dsimp only [y₂, Cpt]
      calc ‖_ + c₁ f * diracFundMatrix p q lam x 1 0 + c₂ f * diracFundMatrix p q lam x 1 1‖
        _ ≤ ‖_ + c₁ f * diracFundMatrix p q lam x 1 0‖ +
              ‖c₂ f * diracFundMatrix p q lam x 1 1‖ := norm_add_le _ _
        _ ≤ ‖(diracInhomSol p q lam (f.fst : ℝ → ℂ) (f.snd : ℝ → ℂ) x).2‖ +
              ‖c₁ f‖ * ‖diracFundMatrix p q lam x 1 0‖ +
              ‖c₂ f‖ * ‖diracFundMatrix p q lam x 1 1‖ := by
            simp only [← norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ Kexp * ‖f‖ + (Kc1 * ‖f‖) * BF + (Kc2 * ‖f‖) * BF := by
            gcongr
            · exact (norm_snd_le _).trans (hyp hx)
            · exact hBF 1 0 hx
            · exact hBF 1 1 hx
        _ = (Kexp + Kc1 * BF + Kc2 * BF) * ‖f‖ := by ring
    have hnorm := norm_diracHilbertOfW11_le (hy₁_w11 f) (hy₂_w11 f) hy1_bound hy2_bound
    linarith [show 2 * (volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * (Cpt * ‖f‖)) =
      2 * (volume.real (Ioo (0 : ℝ) Real.pi) ^ (2 : ℝ)⁻¹ * Cpt) * ‖f‖ by ring]
  let R : DiracHilbert →L[ℂ] DiracHilbert :=
    LinearMap.mkContinuousOfExistsBound
      { toFun := R0, map_add' := hR0_add, map_smul' := hR0_smul } hR0_bound
  have hres : LinearPMap.IsResolventAt (diracOp p q A) lam R := by
    refine
      { mem_domain := fun f ↦ ?_
        smul_sub_apply := fun f ↦ ?_
        apply_smul_sub := fun u ↦ ?_ }
    · refine mem_diracOp_domain_iff.mpr ⟨y₁ f, y₂ f, hy₁_w11 f, hy₂_w11 f,
        diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f),
        diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f), ?_, ?_, hbc f⟩
      · refine (((memLp_of_isW11OnIcc (hy₁_w11 f)).const_mul lam).sub (Lp.memLp f.fst)).ae_eq ?_
        filter_upwards [hode f] with x ⟨h1, _⟩
        simp only [Pi.sub_apply, h1.symm]
      · refine (((memLp_of_isW11OnIcc (hy₂_w11 f)).const_mul lam).sub (Lp.memLp f.snd)).ae_eq ?_
        filter_upwards [hode f] with x ⟨_, h2⟩
        simp only [Pi.sub_apply, h2.symm]
    · have hdom_f : R f ∈ (diracOp p q A).domain :=
        mem_diracOp_domain_iff.mpr ⟨y₁ f, y₂ f, hy₁_w11 f, hy₂_w11 f,
          diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f),
          diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f),
          (((memLp_of_isW11OnIcc (hy₁_w11 f)).const_mul lam).sub (Lp.memLp f.fst)).ae_eq (by
            filter_upwards [hode f] with x ⟨h1, _⟩; simp only [Pi.sub_apply, h1.symm]),
          (((memLp_of_isW11OnIcc (hy₂_w11 f)).const_mul lam).sub (Lp.memLp f.snd)).ae_eq (by
            filter_upwards [hode f] with x ⟨_, h2⟩; simp only [Pi.sub_apply, h2.symm]),
          hbc f⟩
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul]
      apply Prod.ext <;> apply Lp.ext
      · refine (Lp.coeFn_sub (lam • (R f).fst) ((diracOp p q A ⟨R f, hdom_f⟩).fst)).trans ?_
        filter_upwards [Lp.coeFn_smul lam (R f).fst,
          diracOp_apply_fst_ae ⟨R f, hdom_f⟩ (hy₁_w11 f) (hy₂_w11 f)
            (diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f))
            (diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f)),
          diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f), hode f] with x hsmul hop hrf ⟨h1, _⟩
        change (lam • (R f).fst) x - (diracOp p q A ⟨R f, hdom_f⟩).fst x = f.fst x
        change (R f).fst x = y₁ f x at hrf
        rw [hsmul, hop, Pi.smul_apply, smul_eq_mul, hrf, h1]
        ring
      · refine (Lp.coeFn_sub (lam • (R f).snd) ((diracOp p q A ⟨R f, hdom_f⟩).snd)).trans ?_
        filter_upwards [Lp.coeFn_smul lam (R f).snd,
          diracOp_apply_snd_ae ⟨R f, hdom_f⟩ (hy₁_w11 f) (hy₂_w11 f)
            (diracHilbertOfW11_fst_ae (hy₁_w11 f) (hy₂_w11 f))
            (diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f)),
          diracHilbertOfW11_snd_ae (hy₁_w11 f) (hy₂_w11 f), hode f] with x hsmul hop hrf ⟨_, h2⟩
        change (lam • (R f).snd) x - (diracOp p q A ⟨R f, hdom_f⟩).snd x = f.snd x
        change (R f).snd x = y₂ f x at hrf
        rw [hsmul, hop, Pi.smul_apply, smul_eq_mul, hrf, h2]
        ring
    · let g : DiracHilbert := lam • (u : DiracHilbert) - diracOp p q A u
      obtain ⟨u₁, u₂, hu₁, hu₂, hae_u1, hae_u2, _, _, hbc_u⟩ :=
        mem_diracOp_domain_iff.mp u.2
      let w₁ : ℝ → ℂ := fun x ↦ y₁ g x - u₁ x
      let w₂ : ℝ → ℂ := fun x ↦ y₂ g x - u₂ x
      have hw₁ : IsW11OnIcc w₁ := (hy₁_w11 g).sub hu₁
      have hw₂ : IsW11OnIcc w₂ := (hy₂_w11 g).sub hu₂
      have hw_bc (i : Fin 2) : boundaryForm A i w₁ w₂ = 0 := by
        have hsub1 : w₁ = y₁ g + (-1 : ℂ) • u₁ := by ext x; simp [w₁, sub_eq_add_neg]
        have hsub2 : w₂ = y₂ g + (-1 : ℂ) • u₂ := by ext x; simp [w₂, sub_eq_add_neg]
        rw [hsub1, hsub2, boundaryForm_add, boundaryForm_smul, hbc g i, hbc_u i]
        ring
      have hw_ode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
          HasDerivAt w₁ (q x * w₁ x - (lam + p x) * w₂ x) x ∧
          HasDerivAt w₂ ((lam - p x) * w₁ x - q x * w₂ x) x := by
        have hg1 : (g.fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
            fun x ↦ lam * u₁ x - diracExpr₁ p q u₁ u₂ x := by
          have hsub := Lp.coeFn_sub (lam • (u : DiracHilbert).fst) ((diracOp p q A u).fst)
          filter_upwards [hsub, Lp.coeFn_smul lam (u : DiracHilbert).fst, hae_u1,
            diracOp_apply_fst_ae u hu₁ hu₂ hae_u1 hae_u2] with x hs hsm hu1x hop
          change (lam • (u : DiracHilbert).fst - (diracOp p q A u).fst) x = _
          rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hu1x, hop]
        have hg2 : (g.snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
            fun x ↦ lam * u₂ x - diracExpr₂ p q u₁ u₂ x := by
          have hsub := Lp.coeFn_sub (lam • (u : DiracHilbert).snd) ((diracOp p q A u).snd)
          filter_upwards [hsub, Lp.coeFn_smul lam (u : DiracHilbert).snd, hae_u2,
            diracOp_apply_snd_ae u hu₁ hu₂ hae_u1 hae_u2] with x hs hsm hu2x hop
          change (lam • (u : DiracHilbert).snd - (diracOp p q A u).snd) x = _
          rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hu2x, hop]
        filter_upwards [hode g, hg1, hg2, (hy₁_w11 g).ae_hasDerivAt, (hy₂_w11 g).ae_hasDerivAt,
          hu₁.ae_hasDerivAt, hu₂.ae_hasDerivAt] with x
          ⟨hRg1, hRg2⟩ hg1x hg2x hdy1 hdy2 hdu1 hdu2
        have hdw1 : HasDerivAt w₁ (deriv (y₁ g) x - deriv u₁ x) x := hdy1.sub hdu1
        have hdw2 : HasDerivAt w₂ (deriv (y₂ g) x - deriv u₂ x) x := hdy2.sub hdu2
        have heq1 : deriv (y₁ g) x - deriv u₁ x = q x * w₁ x - (lam + p x) * w₂ x := by
          have hB : -deriv (y₁ g) x + q x * y₁ g x - p x * y₂ g x =
              lam * y₂ g x - (lam * u₂ x - (-deriv u₁ x + q x * u₁ x - p x * u₂ x)) := by
            simpa only [diracExpr₂_def, hg2x] using hRg2
          change deriv (y₁ g) x - deriv u₁ x =
            q x * (y₁ g x - u₁ x) - (lam + p x) * (y₂ g x - u₂ x)
          linear_combination -hB
        have heq2 : deriv (y₂ g) x - deriv u₂ x = (lam - p x) * w₁ x - q x * w₂ x := by
          have hA : deriv (y₂ g) x + p x * y₁ g x + q x * y₂ g x =
              lam * y₁ g x - (lam * u₁ x - (deriv u₂ x + p x * u₁ x + q x * u₂ x)) := by
            simpa only [diracExpr₁_def, hg1x] using hRg1
          change deriv (y₂ g) x - deriv u₂ x =
            (lam - p x) * (y₁ g x - u₁ x) - q x * (y₂ g x - u₂ x)
          linear_combination hA
        exact ⟨heq1 ▸ hdw1, heq2 ▸ hdw2⟩
      have hw_rep := eqOn_diracFundMatAt_mulVec_of_sol lam hp hq half_pi_mem_Icc hw₁ hw₂ hw_ode
      have hw_half_pi : w₁ (Real.pi / 2) = 0 ∧ w₂ (Real.pi / 2) = 0 := by
        have hlin0 : M 0 0 * w₁ (Real.pi / 2) + M 0 1 * w₂ (Real.pi / 2) = 0 := by
          have h1 : EqOn w₁ (w₁ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 0 0) +
              w₂ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 0 1)) (Icc 0 Real.pi) :=
            fun x hx ↦ (hw_rep x hx).1
          have h2 : EqOn w₂ (w₁ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 1 0) +
              w₂ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 1 1)) (Icc 0 Real.pi) :=
            fun x hx ↦ (hw_rep x hx).2
          have h0 := hw_bc 0
          rw [boundaryForm_congr h1 h2, boundaryForm_add, boundaryForm_smul, boundaryForm_smul]
            at h0
          convert h0 using 1
          simp only [M, boundaryCharMatAt, Matrix.of_apply, diracFundMatrix_def]
          ring
        have hlin1 : M 1 0 * w₁ (Real.pi / 2) + M 1 1 * w₂ (Real.pi / 2) = 0 := by
          have h1 : EqOn w₁ (w₁ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 0 0) +
              w₂ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 0 1)) (Icc 0 Real.pi) :=
            fun x hx ↦ (hw_rep x hx).1
          have h2 : EqOn w₂ (w₁ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 1 0) +
              w₂ (Real.pi / 2) • (fun x ↦ diracFundMatrix p q lam x 1 1)) (Icc 0 Real.pi) :=
            fun x hx ↦ (hw_rep x hx).2
          have h0 := hw_bc 1
          rw [boundaryForm_congr h1 h2, boundaryForm_add, boundaryForm_smul, boundaryForm_smul]
            at h0
          convert h0 using 1
          simp only [M, boundaryCharMatAt, Matrix.of_apply, diracFundMatrix_def]
          ring
        have hdet_w1 : charDet p q A lam * w₁ (Real.pi / 2) = 0 := by
          linear_combination -hMdet * w₁ (Real.pi / 2) + M 1 1 * hlin0 - M 0 1 * hlin1
        have hdet_w2 : charDet p q A lam * w₂ (Real.pi / 2) = 0 := by
          linear_combination -hMdet * w₂ (Real.pi / 2) - M 1 0 * hlin0 + M 0 0 * hlin1
        exact ⟨(mul_eq_zero.mp hdet_w1).resolve_left hdet,
          (mul_eq_zero.mp hdet_w2).resolve_left hdet⟩
      have hw_zero_Icc : ∀ x ∈ Icc 0 Real.pi, w₁ x = 0 ∧ w₂ x = 0 := by
        intro x hx
        obtain ⟨h1, h2⟩ := hw_rep x hx
        rw [hw_half_pi.1, hw_half_pi.2] at h1 h2
        simp only [zero_mul, add_zero] at h1 h2
        exact ⟨h1, h2⟩
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> apply Lp.ext
      · refine (diracHilbertOfW11_fst_ae (hy₁_w11 g) (hy₂_w11 g)).trans ?_
        refine EventuallyEq.trans ?_ hae_u1.symm
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with x hx
        exact sub_eq_zero.mp (hw_zero_Icc x (Ioo_subset_Icc_self hx)).1
      · refine (diracHilbertOfW11_snd_ae (hy₁_w11 g) (hy₂_w11 g)).trans ?_
        refine EventuallyEq.trans ?_ hae_u2.symm
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with x hx
        exact sub_eq_zero.mp (hw_zero_Icc x (Ioo_subset_Icc_self hx)).2
  exact hres.mem_resolventSet

/-- Spectral characterization for the Dirac operator `(1)–(2)`: for $p, q \in L_1(0, \pi)$,
a complex number $\lambda$ belongs to $\sigma(\mathbb{L})$ if and only if $\Delta(\lambda) = 0$
(`main.tex:244-247`). -/
theorem mem_spectrum_iff_charDet_eq_zero {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    {lam : ℂ} (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    lam ∈ (diracOp p q A).spectrum ↔ charDet p q A lam = 0 := by
  constructor
  · intro hspec
    by_contra hne
    rw [LinearPMap.mem_spectrum_iff] at hspec
    exact hspec (mem_resolventSet_of_charDet_ne_zero hp hq hne)
  · exact mem_spectrum_of_charDet_eq_zero hp hq

end Papers.arxiv_2402_10606
