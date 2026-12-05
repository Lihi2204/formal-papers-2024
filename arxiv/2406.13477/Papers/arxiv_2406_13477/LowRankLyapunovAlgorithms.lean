module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2406_13477.LowRankLyapunovADI
public import PaperLib.NumericalAnalysis.LinearAlgebra.ShiftedCayley

/-!
# Low-Rank Lyapunov ADI Algorithms & Errata (`arXiv:2406.13477v1`, §4.2)

Formalization of the thin QR Frobenius norm algorithm, stopping criteria, generalized low-rank
Lyapunov ADI steps, complex conjugate double-step disproof and repair, and shifted-increment
equivalence from Section 4 (`\label{sec:lyapunov}`, lines 691–830) of Jonas Schulze and Jens Saak,
*"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences"* (`arXiv:2406.13477v1`):

- **Thin QR Frobenius norm, stopping criteria, Algorithm 3, erratum disproof & repair, and
  shifted-increment equivalence**: thin QR Frobenius norm invariance,
  absolute and relative convergence predicates, generalized initial residual and single real step,
  disproof (`errata_alg3_complex_double_step_false`) and repair
  (`alg3_complex_double_step_repaired`) of the complex conjugate double-step formula in
  Algorithm 3, and Remark 4.6 (`lyapOp_add_eq`).

## Main declarations

- `alg2FrobeniusNorm`, `alg2_thin_qr_frobenius_norm`, `alg2_exists_thin_qr_frobenius_norm`
- `lyapAdiConvergedAbs`, `lyapAdiConvergedRel`, `lyapAdiConvergedAbs_of_qr`,
  `lyapAdiConvergedRel_of_qr`
- `generalizedLyapResidualR`, `generalizedLyapResidualR_def`, `generalizedLyapResidualR_one`,
  `generalizedLyapResidual_eq_generalizedLyapOp`
- `alg3_single_step_identity`, `errata_alg3_complex_double_step_false`,
  `alg3_complex_double_step_repaired`
- `lyapOp_add_eq`, `lyapOp_add_eq_zero_iff`

## Source correspondence

- `content.tex`, Section 4 (`\label{sec:lyapunov}`, lines 691–830):
  `\label{eq:adi:convergence}`, Algorithm 2,
  Algorithm 3, Remark 4.5 (line 800), Remark 4.6 (line 819).

## Formalization Notes

- `content.tex`, Algorithm 3 (`\label{alg:lyapunov}`, line 773):
  for a complex conjugate shift pair $(\alpha_k, \overline{\alpha_k})$ with
  $\mathrm{Im}(\alpha_k) \ne 0$ and $\delta_k = \mathrm{Re}(\alpha_k) /
  \mathrm{Im}(\alpha_k)$, the printed update
  $V_{k+1} \gets \sqrt{2\delta_k + 2}\,\mathrm{Im}(\hat{V}_k)$ omits the square on
  $\delta_k$: for $\delta_k < -1$ (such as $\alpha_0 = -2 + i$, giving $2\delta_0 + 2 = -2 < 0$) the
  radicand is negative, and even when $2\delta_k + 2 > 0$ (such as $\alpha_0 = -\tfrac{1}{2} + i$)
  the resulting real increment sum $V_k T V_k^{\mathrm{T}} + V_{k+1} T V_{k+1}^{\mathrm{T}}$ fails
  to equal $\hat{V}_k T \hat{V}_k^{\mathrm{H}} + \tilde{V}_k T \tilde{V}_k^{\mathrm{H}}$. Replacing
  $\sqrt{2\delta_k + 2}$ by $\sqrt{2(\delta_k^2 + 1)}$ (`alg3_complex_double_step_repaired`) keeps
  the radicand strictly positive for all $\delta_k \in \mathbb{R}$ and restores the exact real
  low-rank two-step increment factorization alongside the real residual update.
-/

@[expose] public section

namespace Papers.arxiv_2406_13477

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

private lemma conjTranspose_fromCols {m n₁ n₂ : Type*} (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ) :
    (fromCols A₁ A₂)ᴴ = fromRows A₁ᴴ A₂ᴴ := by
  ext (i | i) j <;> simp

private lemma fromCols_mul_fromBlocks {m n₁ n₂ p₁ p₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m n₁ ℂ) (A₂ : Matrix m n₂ ℂ)
    (B₁₁ : Matrix n₁ p₁ ℂ) (B₁₂ : Matrix n₁ p₂ ℂ)
    (B₂₁ : Matrix n₂ p₁ ℂ) (B₂₂ : Matrix n₂ p₂ ℂ) :
    fromCols A₁ A₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromCols (A₁ * B₁₁ + A₂ * B₂₁) (A₁ * B₁₂ + A₂ * B₂₂) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

/-! ### 5. Thin QR Norm, Convergence Predicates, Algorithm 3, Errata & Remark 4.6 -/

section Algorithm3AndErrata

/-- Frobenius norm `‖R * Y * Rᴴ‖` of a factored low-rank matrix after thin QR reduction. -/
noncomputable def alg2FrobeniusNorm {z : Type*} [Fintype z] (R Y : Matrix z z ℂ) : ℝ :=
  ‖R * Y * Rᴴ‖

/-- For any thin QR factorization `Z = Q * R` with `Q.IsUnitaryCols`, `‖R * Y * Rᴴ‖` equals
`‖Z * Y * Zᴴ‖`. -/
theorem alg2_thin_qr_frobenius_norm {n z 𝕜 : Type*} [Fintype n] [Fintype z] [DecidableEq z]
    [RCLike 𝕜] {Z Q : Matrix n z 𝕜} {R Y : Matrix z z 𝕜}
    (hQ : Q.IsUnitaryCols) (hZ : Z = Q * R) :
    ‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖ :=
  frobenius_norm_conj_of_qr hQ hZ

/-- Existence of a thin QR factor `R : Matrix (Fin z) (Fin z) ℂ` for `z ≤ n` computing
`‖Z * Y * Zᴴ‖` via `alg2FrobeniusNorm R Y`. -/
theorem alg2_exists_thin_qr_frobenius_norm {n z : ℕ} (hzn : z ≤ n)
    (Z : Matrix (Fin n) (Fin z) ℂ) (Y : Matrix (Fin z) (Fin z) ℂ) :
    ∃ (Q : Matrix (Fin n) (Fin z) ℂ) (R : Matrix (Fin z) (Fin z) ℂ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin z, 0 ≤ R j j) ∧ Z = Q * R ∧
      ‖Z * Y * Zᴴ‖ = alg2FrobeniusNorm R Y :=
  exists_thin_qr_frobenius_norm_eq hzn Z Y

/-- Absolute Frobenius-norm stopping criterion `‖R * T * Rᴴ‖ ≤ abstol` for low-rank Lyapunov ADI. -/
def lyapAdiConvergedAbs {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix n m ℂ) (T : Matrix m m ℂ) (abstol : ℝ) : Prop :=
  ‖R * T * Rᴴ‖ ≤ abstol

/-- Relative Frobenius-norm stopping criterion `‖R * T * Rᴴ‖ ≤ reltol * ‖G * S * Gᴴ‖` for
low-rank Lyapunov ADI. -/
def lyapAdiConvergedRel {n m g : Type*} [Fintype n] [Fintype m] [Fintype g]
    (R : Matrix n m ℂ) (T : Matrix m m ℂ) (G : Matrix n g ℂ) (S : Matrix g g ℂ)
    (reltol : ℝ) : Prop :=
  ‖R * T * Rᴴ‖ ≤ reltol * ‖G * S * Gᴴ‖

/-- Under thin QR `Z = Q * R` with `Q.IsUnitaryCols`, `lyapAdiConvergedAbs` reduces to
`lyapAdiConvergedAbs R T abstol`. -/
theorem lyapAdiConvergedAbs_of_qr {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Z Q : Matrix n m ℂ} {R T : Matrix m m ℂ} (hQ : Q.IsUnitaryCols) (hZ : Z = Q * R)
    (abstol : ℝ) :
    lyapAdiConvergedAbs Z T abstol ↔ lyapAdiConvergedAbs R T abstol := by
  simp only [lyapAdiConvergedAbs, frobenius_norm_conj_of_qr hQ hZ]

/-- Under thin QR `Z = Q * R` with `Q.IsUnitaryCols`, `lyapAdiConvergedRel` reduces to
`‖R * T * Rᴴ‖ ≤ reltol * ‖G * S * Gᴴ‖`. -/
theorem lyapAdiConvergedRel_of_qr {n m g : Type*} [Fintype n] [Fintype m] [Fintype g]
    [DecidableEq m] {Z Q : Matrix n m ℂ} {R T : Matrix m m ℂ} (G : Matrix n g ℂ)
    (S : Matrix g g ℂ) (hQ : Q.IsUnitaryCols) (hZ : Z = Q * R) (reltol : ℝ) :
    lyapAdiConvergedRel Z T G S reltol ↔ ‖R * T * Rᴴ‖ ≤ reltol * ‖G * S * Gᴴ‖ := by
  simp only [lyapAdiConvergedRel, frobenius_norm_conj_of_qr hQ hZ]

/-- Generalized initial outer residual factor `[G, E * Z₀, A * Z₀]`. -/
def generalizedLyapResidualR {n g z : Type*} [Fintype n] (G : Matrix n g ℂ)
    (E A : Matrix n n ℂ) (Z₀ : Matrix n z ℂ) : Matrix n (g ⊕ (z ⊕ z)) ℂ :=
  fromCols G (fromCols (E * Z₀) (A * Z₀))

/-- Definitional expansion of `generalizedLyapResidualR`. -/
theorem generalizedLyapResidualR_def {n g z : Type*} [Fintype n] (G : Matrix n g ℂ)
    (E A : Matrix n n ℂ) (Z₀ : Matrix n z ℂ) :
    generalizedLyapResidualR G E A Z₀ = fromCols G (fromCols (E * Z₀) (A * Z₀)) := rfl

/-- Setting `E = 1` in `generalizedLyapResidualR` recovers `lyapResidualR`. -/
@[simp, grind =]
theorem generalizedLyapResidualR_one {n g z : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n g ℂ) (A : Matrix n n ℂ) (Z₀ : Matrix n z ℂ) :
    generalizedLyapResidualR G 1 A Z₀ = lyapResidualR G A Z₀ := by
  simp [generalizedLyapResidualR_def, lyapResidualR_def]

/-- Generalized initial residual factorization identity:
`generalizedLyapResidualR G E A Z₀ * lyapResidualT S Y₀ * (generalizedLyapResidualR G E A Z₀)ᴴ =
generalizedLyapOp G S E A (Z₀ * Y₀ * Z₀ᴴ)`. -/
theorem generalizedLyapResidual_eq_generalizedLyapOp {n g z : Type*} [Fintype n] [Fintype g]
    [Fintype z] (G : Matrix n g ℂ) (S : Matrix g g ℂ) (E A : Matrix n n ℂ)
    (Z₀ : Matrix n z ℂ) (Y₀ : Matrix z z ℂ) :
    generalizedLyapResidualR G E A Z₀ * lyapResidualT S Y₀ *
        (generalizedLyapResidualR G E A Z₀)ᴴ =
      generalizedLyapOp G S E A (Z₀ * Y₀ * Z₀ᴴ) := by
  rw [generalizedLyapResidualR_def, lyapResidualT_def, conjTranspose_fromCols,
    conjTranspose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, zero_add, add_zero]
  rw [fromCols_mul_fromRows, fromCols_mul_fromRows, generalizedLyapOp_def]
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  abel

/-- Single step of low-rank generalized Lyapunov ADI for any complex shift `α : ℂ`: if
`(A + α • E) * V = R`, `R_next = R - (2 * α.re : ℂ) • (E * V)`, and
`ΔX = V * (-(2 * α.re : ℂ) • T) * Vᴴ`, then
`R_next * T * R_nextᴴ = R * T * Rᴴ + A * ΔX * Eᴴ + E * ΔX * Aᴴ`. -/
theorem alg3_single_step_identity {n m : Type*} [Fintype n] [Fintype m]
    (E A : Matrix n n ℂ) (α : ℂ) {V R : Matrix n m ℂ} (T : Matrix m m ℂ)
    (hV : (A + α • E) * V = R) :
    let R_next := R - (2 * α.re : ℂ) • (E * V)
    let ΔX := V * (-(2 * α.re : ℂ) • T) * Vᴴ
    R_next * T * R_nextᴴ = R * T * Rᴴ + A * ΔX * Eᴴ + E * ΔX * Aᴴ := by
  dsimp only
  set c : ℂ := (2 * α.re : ℂ)
  have hsum : α + star α = c := by
    simpa only [c, RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.add_conj α
  have hAV : A * V = R - α • (E * V) := by
    rw [Matrix.add_mul, Matrix.smul_mul] at hV
    exact eq_sub_of_add_eq hV
  have hAVh : Vᴴ * Aᴴ = Rᴴ - star α • (E * V)ᴴ := by
    rw [← conjTranspose_mul, hAV, conjTranspose_sub, conjTranspose_smul]
  have h1 : A * (V * (-c • T) * Vᴴ) * Eᴴ =
      -c • (R * T * (E * V)ᴴ) + (c * α) • ((E * V) * T * (E * V)ᴴ) := by
    calc A * (V * (-c • T) * Vᴴ) * Eᴴ
        = (-c) • ((A * V) * T * (E * V)ᴴ) := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-c) • ((R - α • (E * V)) * T * (E * V)ᴴ) := by rw [hAV]
      _ = -c • (R * T * (E * V)ᴴ) + (c * α) • ((E * V) * T * (E * V)ᴴ) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub,
            smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add]
  have h2 : E * (V * (-c • T) * Vᴴ) * Aᴴ =
      -c • ((E * V) * T * Rᴴ) + (c * star α) • ((E * V) * T * (E * V)ᴴ) := by
    calc E * (V * (-c • T) * Vᴴ) * Aᴴ
        = (-c) • ((E * V) * T * (Vᴴ * Aᴴ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-c) • ((E * V) * T * (Rᴴ - star α • (E * V)ᴴ)) := by rw [hAVh]
      _ = -c • ((E * V) * T * Rᴴ) + (c * star α) • ((E * V) * T * (E * V)ᴴ) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, neg_mul, neg_smul,
            neg_smul, sub_neg_eq_add]
  have hquad : (c * α) • ((E * V) * T * (E * V)ᴴ) + (c * star α) • ((E * V) * T * (E * V)ᴴ) =
      (c * c) • ((E * V) * T * (E * V)ᴴ) := by
    rw [← add_smul, ← mul_add, hsum]
  rw [h1, h2]
  calc (R - c • (E * V)) * T * (R - c • (E * V))ᴴ
      = (R - c • (E * V)) * T * (Rᴴ - c • (E * V)ᴴ) := by
        have hch : star c = c := by simp [c]
        rw [conjTranspose_sub, conjTranspose_smul, hch]
    _ = R * T * Rᴴ - c • ((E * V) * T * Rᴴ) - c • (R * T * (E * V)ᴴ) +
          (c * c) • ((E * V) * T * (E * V)ᴴ) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul]
        abel_nf
    _ = R * T * Rᴴ + (-c • (R * T * (E * V)ᴴ) + (c * α) • ((E * V) * T * (E * V)ᴴ)) +
          (-c • ((E * V) * T * Rᴴ) + (c * star α) • ((E * V) * T * (E * V)ᴴ)) := by
        rw [← hquad]
        simp only [neg_smul]
        abel_nf

/-- **Disproof of the printed complex double-step formula in low-rank Lyapunov ADI**:
1. For $\alpha_0 = -2 + i$ ($\mathrm{Im}(\alpha_0) = 1 \ne 0$, $\delta_0 = -2$), the printed
   radicand $2\delta_0 + 2 = -2$ is strictly negative.
2. Even when $2\delta_0 + 2 > 0$, for $A = -1, E = 1, R_0 = 1, T = 1$ on `Fin 1` and
   $\alpha_0 = -\tfrac{1}{2} + i$ ($\delta_0 = -\tfrac{1}{2}$, $2\delta_0 + 2 = 1 > 0$), the printed
   real factors
   $V_0 = \sqrt{2}(\mathrm{Re}(\hat{V}_0) + \delta_0 \mathrm{Im}(\hat{V}_0))$
   and $V_1^{\mathrm{paper}} = \sqrt{2\delta_0 + 2}\mathrm{Im}(\hat{V}_0)$ fail the
   two-step increment identity
   $(V_0 T V_0^{\mathrm{T}} +
     V_1^{\mathrm{paper}} T (V_1^{\mathrm{paper}})^{\mathrm{T}})_{\mathbb{C}}
   = \hat{V}_0 T_{\mathbb{C}} \hat{V}_0^{\mathrm{H}} +
   \tilde{V}_0 T_{\mathbb{C}} \tilde{V}_0^{\mathrm{H}}$. -/
theorem errata_alg3_complex_double_step_false :
    (let α₀ : ℂ := -2 + Complex.I
     let δ₀ : ℝ := α₀.re / α₀.im
     α₀.im ≠ 0 ∧ 2 * δ₀ + 2 < 0) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℝ := -1
     let E : Matrix (Fin 1) (Fin 1) ℝ := 1
     let R₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
     let T : Matrix (Fin 1) (Fin 1) ℝ := 1
     let α₀ : ℂ := -(1 / 2 : ℝ) + Complex.I
     let δ₀ : ℝ := α₀.re / α₀.im
     let Vhat : Matrix (Fin 1) (Fin 1) ℂ := ((-6 / 13 : ℝ) + (-4 / 13 : ℝ) * Complex.I) • 1
     let Vtilde : Matrix (Fin 1) (Fin 1) ℂ := ((-2 / 13 : ℝ) + (4 / 13 : ℝ) * Complex.I) • 1
     let V₀ : Matrix (Fin 1) (Fin 1) ℝ :=
       Real.sqrt 2 • (Vhat.map Complex.re + δ₀ • Vhat.map Complex.im)
     let V₁_paper : Matrix (Fin 1) (Fin 1) ℝ :=
       Real.sqrt (2 * δ₀ + 2) • Vhat.map Complex.im
     α₀.im ≠ 0 ∧ 0 < 2 * δ₀ + 2 ∧
       (A.map Complex.ofReal + α₀ • E.map Complex.ofReal) * Vhat = R₀.map Complex.ofReal ∧
       (A.map Complex.ofReal + star α₀ • E.map Complex.ofReal) * Vtilde =
         R₀.map Complex.ofReal - (2 * α₀.re : ℂ) • (E.map Complex.ofReal * Vhat) ∧
       (V₀ * T * V₀ᵀ + V₁_paper * T * V₁_paperᵀ).map Complex.ofReal ≠
         Vhat * T.map Complex.ofReal * Vhatᴴ + Vtilde * T.map Complex.ofReal * Vtildeᴴ) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    norm_num [Complex.add_re, Complex.add_im]
  · dsimp only
    set A : Matrix (Fin 1) (Fin 1) ℝ := -1
    set E : Matrix (Fin 1) (Fin 1) ℝ := 1
    set R₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    set T : Matrix (Fin 1) (Fin 1) ℝ := 1
    set α₀ : ℂ := -(1 / 2 : ℝ) + Complex.I
    set δ₀ : ℝ := α₀.re / α₀.im
    set Vhat : Matrix (Fin 1) (Fin 1) ℂ := ((-6 / 13 : ℝ) + (-4 / 13 : ℝ) * Complex.I) • 1
    set Vtilde : Matrix (Fin 1) (Fin 1) ℂ := ((-2 / 13 : ℝ) + (4 / 13 : ℝ) * Complex.I) • 1
    set V₀ : Matrix (Fin 1) (Fin 1) ℝ :=
      Real.sqrt 2 • (Vhat.map Complex.re + δ₀ • Vhat.map Complex.im)
    set V₁_paper : Matrix (Fin 1) (Fin 1) ℝ :=
      Real.sqrt (2 * δ₀ + 2) • Vhat.map Complex.im
    have hα_im : α₀.im ≠ 0 := by norm_num [α₀]
    have hδ₀ : δ₀ = -1 / 2 := by norm_num [δ₀, α₀]
    have hpos : 0 < 2 * δ₀ + 2 := by linarith
    have hVhat_eq : (A.map Complex.ofReal + α₀ • E.map Complex.ofReal) * Vhat =
        R₀.map Complex.ofReal := by
      ext i j; fin_cases i; fin_cases j
      simp only [A, E, R₀, Vhat, α₀, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      apply Complex.ext <;> norm_num
    have hVtilde_eq : (A.map Complex.ofReal + star α₀ • E.map Complex.ofReal) * Vtilde =
        R₀.map Complex.ofReal - (2 * α₀.re : ℂ) • (E.map Complex.ofReal * Vhat) := by
      ext i j; fin_cases i; fin_cases j
      simp only [A, E, R₀, Vhat, Vtilde, α₀, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.add_re, Complex.neg_re, Complex.div_ofNat, Complex.I_re,
        RCLike.star_def, map_add, map_neg, Complex.conj_I]
      apply Complex.ext <;> norm_num
    refine ⟨hα_im, hpos, hVhat_eq, hVtilde_eq, fun hfalse ↦ ?_⟩
    have h00 := congrArg Complex.re (congrFun (congrFun hfalse 0) 0)
    have hV0_00 : V₀ 0 0 = Real.sqrt 2 * (-4 / 13) := by
      simp only [V₀, Vhat, hδ₀, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im]
      ring
    have hV1_00 : V₁_paper 0 0 = -4 / 13 := by
      have hsqrt1 : Real.sqrt (2 * δ₀ + 2) = 1 := by
        rw [show 2 * δ₀ + 2 = 1 by linarith, Real.sqrt_one]
      simp only [V₁_paper, hsqrt1, Vhat, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, one_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re]
      norm_num
    have h_lhs : (((V₀ * T * V₀ᵀ + V₁_paper * T * V₁_paperᵀ).map Complex.ofReal) 0 0).re =
        48 / 169 := by
      simp only [T, Matrix.map_apply, Complex.ofReal_re, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, hV0_00, hV1_00]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2 * (-4 / 13)) * 1 * (Real.sqrt 2 * (-4 / 13)) + (-4 / 13) * 1 * (-4 / 13)
          = Real.sqrt 2 ^ 2 * (-4 / 13) ^ 2 + (-4 / 13) ^ 2 := by ring
        _ = 2 * (-4 / 13) ^ 2 + (-4 / 13) ^ 2 := by rw [hsq2]
        _ = 48 / 169 := by norm_num
    have h_rhs : ((Vhat * T.map Complex.ofReal * Vhatᴴ +
        Vtilde * T.map Complex.ofReal * Vtildeᴴ) 0 0).re = 72 / 169 := by
      simp only [T, Vhat, Vtilde, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_one,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, RCLike.star_def,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, map_add, map_mul, map_div₀,
        map_ofNat, Complex.conj_I]
      norm_num
    rw [h_lhs, h_rhs] at h00
    norm_num at h00

private lemma map_ofReal_add {n m : Type*} (A B : Matrix n m ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_sub {n m : Type*} (A B : Matrix n m ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_smul {n m : Type*} (c : ℝ) (A : Matrix n m ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_mul {n m p : Type*} [Fintype m] (A : Matrix n m ℝ) (B : Matrix m p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {n m : Type*} (A : Matrix n m ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j; simp

private lemma ofReal_add_I_smul_eq_ofReal_iff {n m : Type*} (P Q R : Matrix n m ℝ) :
    P.map Complex.ofReal + Complex.I • Q.map Complex.ofReal = R.map Complex.ofReal ↔
      P = R ∧ Q = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have hre := congrArg Complex.re (congrFun (congrFun h i) j)
      simpa using hre
    · ext i j
      have him := congrArg Complex.im (congrFun (congrFun h i) j)
      simpa using him
  · rintro ⟨rfl, rfl⟩
    ext i j; simp

/-- **Repaired complex conjugate double-step for low-rank Lyapunov ADI**:
for real matrices `A, E, R, T` and a complex shift `α` (`α.im ≠ 0`, `δ = α.re / α.im`) with
`(A_ℂ + α • E_ℂ) * Vhat = R_ℂ`, setting `V₀ = √2 • (Vhat_re + δ • Vhat_im)` and
`V₁ = √(2 * (δ ^ 2 + 1)) • Vhat_im` guarantees `0 < 2 * (δ ^ 2 + 1)`, recovers the real two-step
residual update `R₂ = R - (2 * √2 * α.re) • (E * V₀)`, and matches the exact complex two-step
increment sum `Vhat * (-2 * α.re • T_ℂ) * Vhatᴴ + Vtilde * (-2 * (star α).re • T_ℂ) * Vtildeᴴ`. -/
theorem alg3_complex_double_step_repaired {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A E : Matrix n n ℝ) (R : Matrix n m ℝ) (T : Matrix m m ℝ)
    {α : ℂ} (hα_im : α.im ≠ 0) {Vhat Vtilde : Matrix n m ℂ}
    (hVhat : (A.map Complex.ofReal + α • E.map Complex.ofReal) * Vhat = R.map Complex.ofReal)
    (hunit_conj : IsUnit (A.map Complex.ofReal + star α • E.map Complex.ofReal))
    (hVtilde : (A.map Complex.ofReal + star α • E.map Complex.ofReal) * Vtilde =
      R.map Complex.ofReal - (2 * α.re : ℂ) • (E.map Complex.ofReal * Vhat)) :
    let Vhat_re : Matrix n m ℝ := Vhat.map Complex.re
    let Vhat_im : Matrix n m ℝ := Vhat.map Complex.im
    let δ : ℝ := α.re / α.im
    let V₀ : Matrix n m ℝ := Real.sqrt 2 • (Vhat_re + δ • Vhat_im)
    let V₁ : Matrix n m ℝ := Real.sqrt (2 * (δ ^ 2 + 1)) • Vhat_im
    let R₂ : Matrix n m ℝ := R - (2 * Real.sqrt 2 * α.re) • (E * V₀)
    0 < 2 * (δ ^ 2 + 1) ∧
    Vtilde = (Vhat_re + (2 * δ) • Vhat_im).map Complex.ofReal -
      Complex.I • Vhat_im.map Complex.ofReal ∧
    R₂.map Complex.ofReal =
      (R.map Complex.ofReal - (2 * α.re : ℂ) • (E.map Complex.ofReal * Vhat)) -
        (2 * (star α).re : ℂ) • (E.map Complex.ofReal * Vtilde) ∧
    (V₀ * T * V₀ᵀ + V₁ * T * V₁ᵀ).map Complex.ofReal =
      Vhat * T.map Complex.ofReal * Vhatᴴ + Vtilde * T.map Complex.ofReal * Vtildeᴴ ∧
    ((-(2 * α.re)) • (V₀ * T * V₀ᵀ + V₁ * T * V₁ᵀ)).map Complex.ofReal =
      Vhat * ((-(2 * α.re : ℂ)) • T.map Complex.ofReal) * Vhatᴴ +
        Vtilde * ((-(2 * (star α).re : ℂ)) • T.map Complex.ofReal) * Vtildeᴴ := by
  dsimp only
  set Vhat_re : Matrix n m ℝ := Vhat.map Complex.re
  set Vhat_im : Matrix n m ℝ := Vhat.map Complex.im
  set δ : ℝ := α.re / α.im
  set V₀ : Matrix n m ℝ := Real.sqrt 2 • (Vhat_re + δ • Vhat_im)
  set V₁ : Matrix n m ℝ := Real.sqrt (2 * (δ ^ 2 + 1)) • Vhat_im
  set R₂ : Matrix n m ℝ := R - (2 * Real.sqrt 2 * α.re) • (E * V₀)
  let A_ℂ := A.map Complex.ofReal
  let E_ℂ := E.map Complex.ofReal
  let R_ℂ := R.map Complex.ofReal
  let T_ℂ := T.map Complex.ofReal
  let X := Vhat_re.map Complex.ofReal
  let Y := Vhat_im.map Complex.ofReal
  have hpos : 0 < 2 * (δ ^ 2 + 1) := by linarith [sq_nonneg δ]
  have hδ_mul : (δ : ℂ) * (α.im : ℂ) = (α.re : ℂ) := by
    exact_mod_cast div_mul_cancel₀ α.re hα_im
  have hVhat_decomp : Vhat = X + Complex.I • Y := by
    ext i j
    simp only [X, Y, Vhat_re, Vhat_im, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  have hα_decomp : α = (α.re : ℂ) + Complex.I * (α.im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hstar_α : star α = (α.re : ℂ) - Complex.I * (α.im : ℂ) := by
    nth_rw 1 [hα_decomp]
    rw [star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hsplit_eq :
      ((A + α.re • E) * Vhat_re - α.im • (E * Vhat_im)).map Complex.ofReal +
        Complex.I • ((A + α.re • E) * Vhat_im + α.im • (E * Vhat_re)).map Complex.ofReal =
      R.map Complex.ofReal := by
    simp only [map_ofReal_sub, map_ofReal_add, map_ofReal_mul, map_ofReal_smul]
    have hexp :
        (A_ℂ + α • E_ℂ) * Vhat =
          ((A_ℂ + (α.re : ℂ) • E_ℂ) * X - (α.im : ℂ) • (E_ℂ * Y)) +
            Complex.I • ((A_ℂ + (α.re : ℂ) • E_ℂ) * Y + (α.im : ℂ) • (E_ℂ * X)) := by
      nth_rw 1 [hα_decomp]
      rw [hVhat_decomp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul, add_smul]
      have hI2 : Complex.I * (Complex.I * (α.im : ℂ)) = -(α.im : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; ring
      rw [hI2, neg_smul]
      abel_nf
    exact hexp.symm.trans hVhat
  obtain ⟨h_re_raw, h_im_raw⟩ := (ofReal_add_I_smul_eq_ofReal_iff _ _ _).mp hsplit_eq
  have h_re : (A_ℂ + (α.re : ℂ) • E_ℂ) * X - (α.im : ℂ) • (E_ℂ * Y) = R_ℂ := by
    have h := congrArg (Matrix.map · Complex.ofReal) h_re_raw
    simpa only [map_ofReal_sub, map_ofReal_mul, map_ofReal_add, map_ofReal_smul] using h
  have h_im : (A_ℂ + (α.re : ℂ) • E_ℂ) * Y + (α.im : ℂ) • (E_ℂ * X) = 0 := by
    have h := congrArg (Matrix.map · Complex.ofReal) h_im_raw
    simp only [map_ofReal_add, map_ofReal_mul, map_ofReal_smul] at h
    exact h.trans (by ext; simp)
  let Vtilde_cand : Matrix n m ℂ :=
    (Vhat_re + (2 * δ) • Vhat_im).map Complex.ofReal - Complex.I • Vhat_im.map Complex.ofReal
  have hVtilde_cand_def : Vtilde_cand = X + (2 * (δ : ℂ)) • Y - Complex.I • Y := by
    simp only [Vtilde_cand, X, Y, map_ofReal_add, map_ofReal_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hVtilde_cand_eq : (A_ℂ + star α • E_ℂ) * Vtilde_cand =
      R_ℂ - (2 * α.re : ℂ) • (E_ℂ * Vhat) := by
    rw [hstar_α, hVtilde_cand_def, hVhat_decomp]
    have h1 : (A_ℂ + ((α.re : ℂ) - Complex.I * (α.im : ℂ)) • E_ℂ) *
        (X + (2 * (δ : ℂ)) • Y - Complex.I • Y) =
        ((A_ℂ + (α.re : ℂ) • E_ℂ) * X - (α.im : ℂ) • (E_ℂ * Y)) +
          (2 * (δ : ℂ)) • ((A_ℂ + (α.re : ℂ) • E_ℂ) * Y + (α.im : ℂ) • (E_ℂ * X)) -
          Complex.I • ((A_ℂ + (α.re : ℂ) • E_ℂ) * Y + (α.im : ℂ) • (E_ℂ * X)) -
          (2 * ((δ : ℂ) * (α.im : ℂ))) • (E_ℂ * X) -
          (Complex.I * (2 * ((δ : ℂ) * (α.im : ℂ)))) • (E_ℂ * Y) := by
      simp only [sub_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
      have hI_im : Complex.I * (Complex.I * (α.im : ℂ)) = -(α.im : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; ring
      have hI_im2 : (2 * (δ : ℂ)) * (Complex.I * (α.im : ℂ)) =
          Complex.I * (2 * ((δ : ℂ) * (α.im : ℂ))) := by ring
      have hδ_assoc : (2 * (δ : ℂ)) * (α.im : ℂ) = 2 * ((δ : ℂ) * (α.im : ℂ)) :=
        mul_assoc _ _ _
      rw [hI_im, hI_im2, hδ_assoc, neg_smul]
      abel_nf
    rw [h1, h_re, h_im, hδ_mul]
    simp only [smul_zero, add_zero, sub_zero, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    have hc3 : (2 * (α.re : ℂ)) * Complex.I = Complex.I * (2 * (α.re : ℂ)) := by ring
    rw [hc3]
    abel_nf
  have hVtilde_eq : Vtilde = Vtilde_cand := by
    have hdet := (A_ℂ + star α • E_ℂ).isUnit_iff_isUnit_det.mp hunit_conj
    change (A_ℂ + star α • E_ℂ) * Vtilde = _ at hVtilde
    have heq := congrArg ((A_ℂ + star α • E_ℂ)⁻¹ * ·) (hVtilde.trans hVtilde_cand_eq.symm)
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] using heq
  have hV₀_map : V₀.map Complex.ofReal = (Real.sqrt 2 : ℂ) • (X + (δ : ℂ) • Y) := by
    simp only [V₀, X, Y, map_ofReal_smul, map_ofReal_add]
  have hV₁_map : V₁.map Complex.ofReal = (Real.sqrt (2 * (δ ^ 2 + 1)) : ℂ) • Y := by
    simp only [V₁, Y, map_ofReal_smul]
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hsqδ : (Real.sqrt (2 * (δ ^ 2 + 1)) : ℂ) * (Real.sqrt (2 * (δ ^ 2 + 1)) : ℂ) =
      2 * ((δ : ℂ) ^ 2 + 1) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hV_sum : Vhat + Vtilde = (Real.sqrt 2 • V₀).map Complex.ofReal := by
    rw [hVtilde_eq, hVtilde_cand_def, hVhat_decomp, map_ofReal_smul, hV₀_map, smul_smul, hsq2]
    simp only [smul_add, smul_smul, two_smul]
    abel
  have hR₂ : R₂.map Complex.ofReal =
      (R_ℂ - (2 * α.re : ℂ) • (E_ℂ * Vhat)) - (2 * (star α).re : ℂ) • (E_ℂ * Vtilde) := by
    have hstar_re : (star α).re = α.re := by simp [RCLike.star_def]
    rw [hstar_re]
    have hrhs : (R_ℂ - (2 * α.re : ℂ) • (E_ℂ * Vhat)) - (2 * α.re : ℂ) • (E_ℂ * Vtilde) =
        R_ℂ - (2 * α.re : ℂ) • (E_ℂ * (Vhat + Vtilde)) := by
      rw [Matrix.mul_add, smul_add, sub_sub]
    rw [hrhs, hV_sum, map_ofReal_smul]
    have hsc : (2 * (Real.sqrt 2 : ℂ) * (α.re : ℂ)) = (2 * (α.re : ℂ)) * (Real.sqrt 2 : ℂ) := by
      ring
    simp only [R₂, R_ℂ, E_ℂ, map_ofReal_sub, map_ofReal_smul, map_ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [hsc, ← smul_smul, ← Matrix.mul_smul]
  have h_inc : (V₀ * T * V₀ᵀ + V₁ * T * V₁ᵀ).map Complex.ofReal =
      Vhat * T_ℂ * Vhatᴴ + Vtilde * T_ℂ * Vtildeᴴ := by
    have hV₀h : (V₀.map Complex.ofReal)ᴴ = (Real.sqrt 2 : ℂ) • (Xᴴ + (δ : ℂ) • Yᴴ) := by
      rw [hV₀_map, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, RCLike.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal]
    have hV₁h : (V₁.map Complex.ofReal)ᴴ = (Real.sqrt (2 * (δ ^ 2 + 1)) : ℂ) • Yᴴ := by
      rw [hV₁_map, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    have hVhath : Vhatᴴ = Xᴴ - Complex.I • Yᴴ := by
      rw [hVhat_decomp, conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    have hVtildeh : Vtildeᴴ = Xᴴ + (2 * (δ : ℂ)) • Yᴴ + Complex.I • Yᴴ := by
      rw [hVtilde_eq, hVtilde_cand_def]
      simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, RCLike.star_def,
        Complex.conj_I, Complex.conj_ofReal, map_mul, map_ofNat, neg_smul, sub_neg_eq_add]
    rw [map_ofReal_add, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_transpose, map_ofReal_transpose, hV₀h, hV₁h, hV₀_map, hV₁_map,
      hVhath, hVhat_decomp, hVtildeh, hVtilde_eq, hVtilde_cand_def]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2, hsqδ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hc_δ : (2 * (δ : ℂ) * (2 * (δ : ℂ))) =
        2 * ((δ : ℂ) * (δ : ℂ)) + 2 * ((δ : ℂ) ^ 2 + 1) - 2 := by
      ring
    have hc_Iδ : (2 * (δ : ℂ)) * Complex.I = Complex.I * (2 * (δ : ℂ)) := by ring
    change 2 • (X * T_ℂ * Xᴴ) + (2 * (δ : ℂ)) • (Y * T_ℂ * Xᴴ) +
        ((2 * (δ : ℂ)) • (X * T_ℂ * Yᴴ) + (2 * ((δ : ℂ) * (δ : ℂ))) • (Y * T_ℂ * Yᴴ)) +
        (2 * ((δ : ℂ) ^ 2 + 1)) • (Y * T_ℂ * Yᴴ) = _
    rw [hI2, neg_one_smul, sub_neg_eq_add, hc_δ, hc_Iδ, sub_smul, add_smul]
    simp only [two_smul]
    abel_nf
  have h_inc_scaled : ((-(2 * α.re)) • (V₀ * T * V₀ᵀ + V₁ * T * V₁ᵀ)).map Complex.ofReal =
      Vhat * ((-(2 * α.re : ℂ)) • T_ℂ) * Vhatᴴ +
        Vtilde * ((-(2 * (star α).re : ℂ)) • T_ℂ) * Vtildeᴴ := by
    have hstar_re : (star α).re = α.re := by simp [RCLike.star_def]
    rw [hstar_re, map_ofReal_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      h_inc, smul_add]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨hpos, hVtilde_eq, hR₂, h_inc, h_inc_scaled⟩

/-- Shifted-increment Lyapunov equation equivalence: for `X₀ = Z₀ * Y₀ * Z₀ᴴ`,
`lyapOp G S A (X₀ + Vhat) = (lyapResidualR G A Z₀ * lyapResidualT S Y₀ * (lyapResidualR G A Z₀)ᴴ) +
A * Vhat + Vhat * Aᴴ`. -/
theorem lyapOp_add_eq {n g z : Type*} [Fintype n] [Fintype g] [Fintype z]
    (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A : Matrix n n ℂ)
    (Z₀ : Matrix n z ℂ) (Y₀ : Matrix z z ℂ) (Vhat : Matrix n n ℂ) :
    lyapOp G S A (Z₀ * Y₀ * Z₀ᴴ + Vhat) =
      (lyapResidualR G A Z₀ * lyapResidualT S Y₀ * (lyapResidualR G A Z₀)ᴴ) +
        A * Vhat + Vhat * Aᴴ := by
  rw [lyapResidual_eq_lyapOp, lyapOp_def, lyapOp_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Solving `lyapOp G S A (Z₀ * Y₀ * Z₀ᴴ + Vhat) = 0` for the increment `Vhat` is equivalent to
solving `lyapOp (lyapResidualR G A Z₀) (lyapResidualT S Y₀) A Vhat = 0`. -/
theorem lyapOp_add_eq_zero_iff {n g z : Type*} [Fintype n] [Fintype g] [Fintype z]
    (G : Matrix n g ℂ) (S : Matrix g g ℂ) (A : Matrix n n ℂ)
    (Z₀ : Matrix n z ℂ) (Y₀ : Matrix z z ℂ) (Vhat : Matrix n n ℂ) :
    lyapOp G S A (Z₀ * Y₀ * Z₀ᴴ + Vhat) = 0 ↔
      lyapOp (lyapResidualR G A Z₀) (lyapResidualT S Y₀) A Vhat = 0 := by
  rw [lyapOp_add_eq, lyapOp_def]

end Algorithm3AndErrata

end Papers.arxiv_2406_13477
