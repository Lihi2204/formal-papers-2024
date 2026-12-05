module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06834.AlgebraicConnectivity

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Diagonal Preconditioners for Nonlocal Graph Laplacians

Formalization of Section 4.3.1 of Miniguano-Trujillo,
Pearson, and Goddard, *"Efficient nonlocal linear image denoising: Bilevel optimization with
Nonequispaced Fast Fourier Transform and matrix-free preconditioning"* (`arXiv:2407.06834v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_06834.genRayleigh`, `Papers.arxiv_2407_06834.diagPrecondSim`,
  `Papers.arxiv_2407_06834.inv_diagonal_mul_eq_similarityTransform`,
  `Papers.arxiv_2407_06834.spectrum_inv_diagonal_mul`
- `Papers.arxiv_2407_06834.jacobiPrecond` ($\mathsf{P}_a = \mathrm{diag}(A)$)
- `Papers.arxiv_2407_06834.rayleigh_jacobiPrecond_bounds`,
  `Papers.arxiv_2407_06834.jacobiPrecond_eig_bounds`,
  `Papers.arxiv_2407_06834.jacobiPrecond_inv_mul_spectrum_bounds`
- `Papers.arxiv_2407_06834.ell2DiagPrecond` ($\mathsf{P}_b$),
  `Papers.arxiv_2407_06834.ell2DiagPrecond_sq_eq`
- `Papers.arxiv_2407_06834.jacobi_le_ell2DiagPrecond`,
  `Papers.arxiv_2407_06834.ell2DiagPrecond_le_sqrt_two_jacobi`
- `Papers.arxiv_2407_06834.rayleigh_ell2DiagPrecond_bounds`,
  `Papers.arxiv_2407_06834.ell2DiagPrecond_eig_bounds`,
  `Papers.arxiv_2407_06834.ell2DiagPrecond_inv_mul_spectrum_bounds`
- `Papers.arxiv_2407_06834.pascal_simplex_sq_expansion`,
  `Papers.arxiv_2407_06834.anovaDiagPrecond`,
  `Papers.arxiv_2407_06834.anovaDiagPrecond_between`,
  `Papers.arxiv_2407_06834.rayleigh_anovaDiagPrecond_bounds`,
  `Papers.arxiv_2407_06834.anovaDiagPrecond_eig_bounds`,
  `Papers.arxiv_2407_06834.anovaDiagPrecond_inv_mul_spectrum_bounds`

## Source correspondence

- `\label{sec:Diagonal_Preconditioners}`,
  `\label{eq:Bounds_on_prec_jacobi_diagonal}` (`ex_article.tex:1379–1453`):
  `jacobiPrecond`, `rayleigh_jacobiPrecond_bounds`, `jacobiPrecond_eig_bounds`,
  `jacobiPrecond_inv_mul_spectrum_bounds`, `rayleigh_jacobiPrecond_le_one_add`.
- `\label{eq:Prec_rel_a_b}`, `\label{lem:Prec_Norm_2_Diag}`
  (`ex_article.tex:1456–1512`): `ell2DiagPrecond`, `ell2DiagPrecond_sq_eq`,
  `jacobi_le_ell2DiagPrecond`, `ell2DiagPrecond_le_sqrt_two_jacobi`,
  `rayleigh_ell2DiagPrecond_bounds`, `ell2DiagPrecond_eig_bounds`,
  `ell2DiagPrecond_inv_mul_spectrum_bounds`.
- `\label{eq:Pascal_simplex}`, `\label{eq:ANOVA_Norm_2_Prec}` (`ex_article.tex:1513–1542`):
  `pascal_simplex_sq_expansion`, `anovaDiagPrecond`, `anovaDiagPrecond_between`,
  `rayleigh_anovaDiagPrecond_bounds`, `anovaDiagPrecond_eig_bounds`,
  `anovaDiagPrecond_inv_mul_spectrum_bounds`.

## Formalization Notes

None for the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2407_06834

open scoped Matrix Finset

section DiagonalPreconditioners

variable {m : ℕ}

/-- Generalized Rayleigh quotient $\mathcal{R}(A, P, x) = \frac{x^\top A x}{x^\top P x}$. -/
noncomputable def genRayleigh {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (P *ᵥ x))

theorem genRayleigh_def {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    genRayleigh A P x = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (P *ᵥ x)) := by
  rfl

/-- Diagonal entry vector of the Jacobi preconditioner $\mathsf{P}_a = \mathrm{diag}(A) =
\lambda I + \mu \mathrm{diag}(\eta)$ (since $\Gamma_{ii} = 0$). -/
def jacobiPrecondDiag (G : GraphLaplacianKernel m) (lam μ : ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ lam + μ * G.etaVec i

@[simp, grind =]
theorem jacobiPrecondDiag_apply (G : GraphLaplacianKernel m) (lam μ : ℝ) (i : Fin (m + 1)) :
    jacobiPrecondDiag G lam μ i = lam + μ * G.etaVec i := by
  rfl

/-- Jacobi diagonal preconditioner $\mathsf{P}_a = \mathrm{diag}(A) = \lambda I + \mu
\mathrm{diag}(\eta)$. -/
def jacobiPrecond (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (jacobiPrecondDiag G lam μ)

theorem jacobiPrecond_def (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    jacobiPrecond G lam μ = Matrix.diagonal (jacobiPrecondDiag G lam μ) := by
  rfl

theorem jacobiPrecond_eq_diag_nonlocalSystem (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    jacobiPrecond G lam μ = Matrix.diagonal (Matrix.diag (nonlocalSystemMatrix lam μ G.mat)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [jacobiPrecond, jacobiPrecondDiag, nonlocalSystemMatrix_def, scaledLaplacian_def,
      laplacianMatrix_apply, G.diag_zero i, GraphLaplacianKernel.etaVec_apply, etaVec_apply]
  · simp [jacobiPrecond, hij]

theorem jacobiPrecondDiag_pos (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (i : Fin (m + 1)) :
    0 < jacobiPrecondDiag G lam μ i := by
  rw [jacobiPrecondDiag_apply]
  exact add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ (G.etaVec_pos i).le)

theorem jacobiPrecond_posDef (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (jacobiPrecond G lam μ).PosDef := by
  exact Matrix.PosDef.diagonal fun i ↦ jacobiPrecondDiag_pos G hlam hμ i

/-- Symmetric congruence $P^{-1/2} A P^{-1/2}$ for a positive diagonal matrix $P = \mathrm{diag}(d)$
with $d_i > 0$. -/
noncomputable def diagPrecondSim {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * A *
    Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)

theorem diagPrecondSim_def {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    diagPrecondSim d A =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * A *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  rfl

theorem diagPrecondSim_isHermitian {n : ℕ} (d : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (diagPrecondSim d A).IsHermitian := by
  have hD : (Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹)ᴴ =
      Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Matrix.IsHermitian, diagPrecondSim, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD,
    hA.eq, Matrix.mul_assoc]

theorem diagPrecondSim_quad {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    y ⬝ᵥ (diagPrecondSim d A *ᵥ y) =
      (fun i ↦ (Real.sqrt (d i))⁻¹ * y i) ⬝ᵥ (A *ᵥ fun i ↦ (Real.sqrt (d i))⁻¹ * y i) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hD_vec : D *ᵥ y = fun i ↦ (Real.sqrt (d i))⁻¹ * y i := by
    ext i; simp [D, Matrix.mulVec_diagonal]
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  calc
    y ⬝ᵥ (diagPrecondSim d A *ᵥ y)
        = y ⬝ᵥ (D *ᵥ (A *ᵥ (D *ᵥ y))) := by
          rw [diagPrecondSim, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (y ᵥ* D) ⬝ᵥ (A *ᵥ (D *ᵥ y)) := Matrix.dotProduct_mulVec y D _
    _ = (D *ᵥ y) ⬝ᵥ (A *ᵥ (D *ᵥ y)) := by
          nth_rw 1 [← hDT]
          rw [Matrix.vecMul_transpose]
    _ = (fun i ↦ (Real.sqrt (d i))⁻¹ * y i) ⬝ᵥ (A *ᵥ fun i ↦ (Real.sqrt (d i))⁻¹ * y i) := by
          rw [hD_vec]

theorem diagPrecondSim_eig_sandwich {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {lo hi : ℝ}
    (hray : ∀ x : Fin n → ℝ, x ≠ 0 →
      lo ≤ genRayleigh A (Matrix.diagonal d) x ∧ genRayleigh A (Matrix.diagonal d) x ≤ hi) :
    ∀ k : Fin (Fintype.card (Fin n)),
      lo ≤ (diagPrecondSim_isHermitian d hA).eigenvalues₀ k ∧
        (diagPrecondSim_isHermitian d hA).eigenvalues₀ k ≤ hi := by
  have hM := diagPrecondSim_isHermitian d hA
  intro k
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v := hM.eigenvectorBasis (e k)
  let y : Fin n → ℝ := WithLp.ofLp v
  have hv_norm : y ⬝ᵥ y = 1 := by
    have hn : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (e k)
    have h2 : y ⬝ᵥ y = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [y, dotProduct, sq]
    rw [h2, hn, one_pow]
  have hy_eig : diagPrecondSim d A *ᵥ y = hM.eigenvalues₀ k • y := by
    have h1 := hM.mulVec_eigenvectorBasis (e k)
    rw [hM.eigenvalues_apply_equivOfCardEq] at h1
    exact h1
  let x : Fin n → ℝ := fun i ↦ (Real.sqrt (d i))⁻¹ * y i
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hy0 : y = 0 := by
      ext i
      have hxi : (Real.sqrt (d i))⁻¹ * y i = 0 := congr_fun hx0 i
      have hsq_ne : (Real.sqrt (d i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (hd i))
      exact (mul_eq_zero.mp hxi).resolve_left hsq_ne
    rw [hy0, zero_dotProduct] at hv_norm
    norm_num at hv_norm
  have hden : x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = 1 := by
    rw [← hv_norm]
    simp only [dotProduct, Matrix.mulVec_diagonal, x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : Real.sqrt (d i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd i)
    field_simp
    rw [Real.sq_sqrt (hd i).le]
    ring
  have hnum : x ⬝ᵥ (A *ᵥ x) = hM.eigenvalues₀ k := by
    rw [← diagPrecondSim_quad d A y, hy_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have hq := hray x hx_ne
  rwa [genRayleigh, hnum, hden, div_one] at hq

private lemma helper_add_div_add_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (a + b) / (a + c) ≤ max 1 (b / c) := by
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos ha hc)]
  rcases le_total c b with hcb | hbc
  · have h1 : b / c ≤ max 1 (b / c) := le_max_right _ _
    have h2 : 1 ≤ b / c := (one_le_div hc).mpr hcb
    have hmul : a * 1 ≤ a * (b / c) := mul_le_mul_of_nonneg_left h2 ha
    calc a + b = a * 1 + c * (b / c) := by field_simp
      _ ≤ a * (b / c) + c * (b / c) := by linarith
      _ = (a + c) * (b / c) := by ring
      _ ≤ (a + c) * max 1 (b / c) :=
          mul_le_mul_of_nonneg_left h1 (add_pos_of_nonneg_of_pos ha hc).le
      _ = max 1 (b / c) * (a + c) := mul_comm _ _
  · have h1 : 1 ≤ max 1 (b / c) := le_max_left _ _
    calc a + b ≤ a + c := by linarith
      _ = (a + c) * 1 := (mul_one _).symm
      _ ≤ (a + c) * max 1 (b / c) :=
          mul_le_mul_of_nonneg_left h1 (add_pos_of_nonneg_of_pos ha hc).le
      _ = max 1 (b / c) * (a + c) := mul_comm _ _

/-- Generalized Rayleigh quotient bounds for the Jacobi preconditioner $\mathsf{P}_a$: for any
valid nonlocal graph Laplacian $A = \lambda I + \mu L$ with $\lambda > 0$, $\mu \ge 0$, and nonzero
$x \in \mathbb{R}^{m+1}$ ($m \ge 1$),
$$\frac{\lambda}{\lambda + \mu \max \eta} \le \mathcal{R}(A, \mathsf{P}_a, x) \le
\min\left\{2, \frac{n}{n-1}\frac{\rho(L)}{a(L)}\right\}.$$ -/
theorem rayleigh_jacobiPrecond_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    lam / (lam + μ * vecMax G.etaVec) ≤ genRayleigh (nonlocalSystemMatrix lam μ G.mat)
        (jacobiPrecond G lam μ) x ∧
      genRayleigh (nonlocalSystemMatrix lam μ G.mat) (jacobiPrecond G lam μ) x ≤
        min 2 (((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
            algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum : 0 < ∑ k : Fin (m + 1), x k ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsum
  have hP_pos : 0 < x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
    have hpd := (jacobiPrecond_posDef G hlam hμ).dotProduct_mulVec_pos hx
    simpa using hpd
  have hLx_nn : 0 ≤ x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) := by
    simpa using (laplacianMatrix_posSemidef G).dotProduct_mulVec_nonneg x
  have hP_eq :
      x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) =
        lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x)) := by
    simp only [jacobiPrecond, jacobiPrecondDiag, dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hA_eq :
      x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) =
        lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) := by
    rw [nonlocalSystemMatrix_def, scaledLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hη_min_pos : 0 < vecMin G.etaVec := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_vecMin G.etaVec
    rw [← hi₀]
    exact G.etaVec_pos i₀
  have hη_quad_ge : vecMin G.etaVec * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
    calc vecMin G.etaVec * (x i * x i) ≤ G.etaVec i * (x i * x i) :=
          mul_le_mul_of_nonneg_right (vecMin_le G.etaVec i) hxi2
      _ = x i * (G.etaVec i * x i) := by ring
  have hη_quad_le : x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x) ≤ vecMax G.etaVec * (x ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
    calc x i * (G.etaVec i * x i) = G.etaVec i * (x i * x i) := by ring
      _ ≤ vecMax G.etaVec * (x i * x i) :=
          mul_le_mul_of_nonneg_right (le_vecMax G.etaVec i) hxi2
  have hη_quad_pos : 0 < x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x) :=
    lt_of_lt_of_le (mul_pos hη_min_pos hxx_pos) hη_quad_ge
  have hL_quad_le : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) ≤
      2 * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x)) := by
    rw [dotProduct_laplacianMatrix_mulVec G x]
    have hsum :
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            G.mat i j * (2 * x i ^ 2 + 2 * x j ^ 2) := by
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (G.entry_nonneg i j)
      nlinarith [sq_nonneg (x i + x j)]
    have hrhs :
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            G.mat i j * (2 * x i ^ 2 + 2 * x j ^ 2) =
          2 * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x)) := by
      have hsplit :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * x i ^ 2 + 2 * x j ^ 2) =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * x i ^ 2)) +
              (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * x j ^ 2)) := by
        simp only [mul_add, Finset.sum_add_distrib]
      have h1 :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * x i ^ 2) =
            2 * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, ← G.etaVec_apply]
        ring
      have h2 :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * x j ^ 2) =
            2 * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x)) := by
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ i : Fin (m + 1), G.mat i j = G.etaVec j := by
          rw [G.etaVec_apply]
          exact Finset.sum_congr rfl fun i _ ↦ G.symm.apply j i
        rw [← Finset.sum_mul, hcol]
        ring
      rw [hsplit, h1, h2]
      ring
    exact hsum.trans_eq hrhs
  constructor
  · rw [genRayleigh, le_div_iff₀ hP_pos, hA_eq, hP_eq, div_mul_eq_mul_div,
      div_le_iff₀ (add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ (hη_min_pos.le.trans
        (vecMin_le G.etaVec 0 |>.trans (le_vecMax G.etaVec 0)))))]
    have h1 : lam * (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x))) ≤
        lam * (lam * (x ⬝ᵥ x) + μ * (vecMax G.etaVec * (x ⬝ᵥ x))) := by
      have hμ_le := mul_le_mul_of_nonneg_left hη_quad_le hμ
      nlinarith
    have h2 : lam * (lam * (x ⬝ᵥ x) + μ * (vecMax G.etaVec * (x ⬝ᵥ x))) =
        (lam * (x ⬝ᵥ x)) * (lam + μ * vecMax G.etaVec) := by ring
    have h3 : (lam * (x ⬝ᵥ x)) * (lam + μ * vecMax G.etaVec) ≤
        (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x))) *
          (lam + μ * vecMax G.etaVec) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hμ hLx_nn))
        (add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ (hη_min_pos.le.trans
          (vecMin_le G.etaVec 0 |>.trans (le_vecMax G.etaVec 0))))).le
    exact h1.trans (h2 ▸ h3)
  · rw [genRayleigh, hA_eq, hP_eq]
    have hle_2 : (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x))) /
        (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x))) ≤ 2 := by
      rw [div_le_iff₀ (by linarith [mul_pos hlam hxx_pos, mul_nonneg hμ hη_quad_pos.le])]
      linarith [mul_pos hlam hxx_pos, mul_le_mul_of_nonneg_left hL_quad_le hμ]
    have hle_ratio : (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x))) /
        (lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x))) ≤
          ((m + 1 : ℝ) / (m : ℝ)) *
            (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
              algebraicConnectivity (isHermitian_laplacianMatrix G)) := by
      have haL_le : algebraicConnectivity (isHermitian_laplacianMatrix G) ≤
          ((m + 1 : ℝ) / (m : ℝ)) * vecMin G.etaVec := algebraicConnectivity_le G
      have haL_pos : 0 < algebraicConnectivity (isHermitian_laplacianMatrix G) := by
        by_contra! haL_nonpos
        have haL_zero : algebraicConnectivity (isHermitian_laplacianMatrix G) = 0 := by
          refine le_antisymm haL_nonpos ((minEig_le_algebraicConnectivity _).trans' ?_)
          rw [minEig_def]
          exact (laplacianMatrix_posSemidef G).eigenvalues₀_nonneg _
        let hL := isHermitian_laplacianMatrix G
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
        let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
          finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
        let idxAlg : Fin (Fintype.card (Fin (m + 1))) :=
          finCongr (Fintype.card_fin (m + 1)).symm ⟨m - 1, by have := NeZero.pos m; omega⟩
        have hne_idx : e idxAlg ≠ e idxLast := by
          intro h
          have hv := congrArg Fin.val (e.injective h)
          simp [idxAlg, idxLast] at hv
          have := NeZero.pos m
          omega
        let w := hL.eigenvectorBasis (e idxAlg)
        have hLw : laplacianMatrix G.mat *ᵥ WithLp.ofLp w = 0 := by
          have h1 := hL.mulVec_eigenvectorBasis (e idxAlg)
          rw [hL.eigenvalues_apply_equivOfCardEq] at h1
          have ha : hL.eigenvalues₀ idxAlg = 0 := by
            rwa [algebraicConnectivity_def] at haL_zero
          rw [ha, zero_smul] at h1
          exact h1
        obtain ⟨c, hc⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp hLw
        have hLast0 : laplacianMatrix G.mat *ᵥ WithLp.ofLp (hL.eigenvectorBasis (e idxLast)) =
            0 := by
          have h1 := hL.mulVec_eigenvectorBasis (e idxLast)
          rw [hL.eigenvalues_apply_equivOfCardEq] at h1
          have hle0 : hL.eigenvalues₀ idxLast ≤ 0 := by
            have := (minEig_le_algebraicConnectivity hL).trans haL_zero.le
            rwa [minEig_def] at this
          have hge0 : 0 ≤ hL.eigenvalues₀ idxLast :=
            (laplacianMatrix_posSemidef G).eigenvalues₀_nonneg _
          rw [le_antisymm hle0 hge0, zero_smul] at h1
          exact h1
        obtain ⟨c₀, hc₀⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp hLast0
        have hc_ne : c ≠ 0 := by
          intro h0
          have hw0 : w = 0 := PiLp.ext fun k ↦ by simpa [h0] using congr_fun hc k
          have hn : ‖w‖ = 1 := hL.eigenvectorBasis.orthonormal.1 (e idxAlg)
          rw [hw0, norm_zero] at hn
          norm_num at hn
        have hc₀_ne : c₀ ≠ 0 := by
          intro h0
          have hw0 : hL.eigenvectorBasis (e idxLast) = 0 :=
            PiLp.ext fun k ↦ by simpa [h0] using congr_fun hc₀ k
          have hn := hL.eigenvectorBasis.orthonormal.1 (e idxLast)
          rw [hw0, norm_zero] at hn
          norm_num at hn
        have horth : inner ℝ w (hL.eigenvectorBasis (e idxLast)) = 0 :=
          hL.eigenvectorBasis.orthonormal.2 hne_idx
        rw [PiLp.inner_apply] at horth
        have hsum : ∑ i : Fin (m + 1),
            inner ℝ ((w i : ℝ)) ((hL.eigenvectorBasis (e idxLast) i : ℝ)) =
            c * c₀ * (m + 1 : ℝ) := by
          have h1 : ∀ i, (w.ofLp i) = c := fun i ↦ by simpa using congr_fun hc i
          have h2 : ∀ i, (hL.eigenvectorBasis (e idxLast)).ofLp i = c₀ :=
            fun i ↦ by simpa using congr_fun hc₀ i
          simp only [inner, h1, h2, RCLike.re_to_real, star_trivial, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        rw [hsum] at horth
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        exact absurd horth (mul_ne_zero (mul_ne_zero hc_ne hc₀_ne) hm1)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have h1_le : 1 ≤ ((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
            algebraicConnectivity (isHermitian_laplacianMatrix G)) := by
        have haL_le_ρ : algebraicConnectivity (isHermitian_laplacianMatrix G) ≤
            spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
          rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G),
            algebraicConnectivity_def]
          exact eigenvalues₀_le_maxEig _ _
        have hr1 : 1 ≤ spectralRadiusHerm (isHermitian_laplacianMatrix G) /
            algebraicConnectivity (isHermitian_laplacianMatrix G) :=
          (one_le_div haL_pos).mpr haL_le_ρ
        have hm1 : 1 ≤ (m + 1 : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (by linarith)
        exact one_le_mul_of_one_le_of_one_le hm1 hr1
      have hL_le_ρ : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) ≤
          spectralRadiusHerm (isHermitian_laplacianMatrix G) * (x ⬝ᵥ x) := by
        rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)]
        exact (minEig_mul_le_dotProduct_mulVec_le_maxEig (isHermitian_laplacianMatrix G) x).2
      have h_ratio_le :
          (μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x))) /
              (μ * (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x))) ≤
            ((m + 1 : ℝ) / (m : ℝ)) *
              (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
                algebraicConnectivity (isHermitian_laplacianMatrix G)) := by
        rcases eq_or_lt_of_le hμ with rfl | hμ_pos
        · simp only [zero_mul, div_zero]
          exact le_trans zero_le_one h1_le
        · rw [mul_div_mul_left _ _ hμ_pos.ne']
          calc (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ x))
                ≤ (spectralRadiusHerm (isHermitian_laplacianMatrix G) * (x ⬝ᵥ x)) /
                    (vecMin G.etaVec * (x ⬝ᵥ x)) :=
                  div_le_div₀ (mul_nonneg ((maxEig_nonneg_of_posSemidef
                    (laplacianMatrix_posSemidef G)).trans_eq
                    (spectralRadiusHerm_eq_maxEig_of_posSemidef
                      (laplacianMatrix_posSemidef G)).symm) hxx_pos.le)
                    hL_le_ρ (mul_pos hη_min_pos hxx_pos) hη_quad_ge
            _ = spectralRadiusHerm (isHermitian_laplacianMatrix G) / vecMin G.etaVec := by
                  rw [mul_div_mul_right _ _ hxx_pos.ne']
            _ ≤ ((m + 1 : ℝ) / (m : ℝ)) *
                  (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
                    algebraicConnectivity (isHermitian_laplacianMatrix G)) := by
                  have hdiv : algebraicConnectivity (isHermitian_laplacianMatrix G) /
                      ((m + 1 : ℝ) / (m : ℝ)) ≤ vecMin G.etaVec := by
                    rw [div_le_iff₀ (by positivity)]
                    linarith
                  calc spectralRadiusHerm (isHermitian_laplacianMatrix G) / vecMin G.etaVec
                        ≤ spectralRadiusHerm (isHermitian_laplacianMatrix G) /
                            (algebraicConnectivity (isHermitian_laplacianMatrix G) /
                              ((m + 1 : ℝ) / (m : ℝ))) :=
                          div_le_div_of_nonneg_left
                            ((maxEig_nonneg_of_posSemidef (laplacianMatrix_posSemidef G)).trans_eq
                              (spectralRadiusHerm_eq_maxEig_of_posSemidef
                                (laplacianMatrix_posSemidef G)).symm)
                            (div_pos haL_pos (by positivity)) hdiv
                    _ = ((m + 1 : ℝ) / (m : ℝ)) *
                          (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
                            algebraicConnectivity (isHermitian_laplacianMatrix G)) := by
                          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      rcases eq_or_lt_of_le hμ with rfl | hμ_pos
      · simp only [zero_mul, add_zero]
        rw [div_self (mul_pos hlam hxx_pos).ne']
        exact h1_le
      · have hsplit := helper_add_div_add_le (b := μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)))
          (mul_pos hlam hxx_pos).le (mul_pos hμ_pos hη_quad_pos)
        exact hsplit.trans (max_le h1_le h_ratio_le)
    exact le_min hle_2 hle_ratio

/-- Every eigenvalue of $\mathsf{P}_a^{-1/2} A \mathsf{P}_a^{-1/2}$ (equivalently
$\mathsf{P}_a^{-1} A$) lies in
$[\frac{\lambda}{\lambda + \mu \max \eta}, \min\{2, \frac{n}{n-1}\frac{\rho(L)}{a(L)}\}]$. -/
theorem jacobiPrecond_eig_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : Fin (Fintype.card (Fin (m + 1)))) :
    lam / (lam + μ * vecMax G.etaVec) ≤
        (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ∧
      (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ≤
        min 2 (((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
            algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  exact diagPrecondSim_eig_sandwich (fun i ↦ jacobiPrecondDiag_pos G hlam hμ i)
    (isHermitian_nonlocalSystemMatrix G lam μ)
    (fun _ hx ↦ rayleigh_jacobiPrecond_bounds G hlam hμ hx) k

/-- Upper bound $\mathcal{R}(A, \mathsf{P}_a, x) \le 1 + \frac{\mu}{\lambda}
\frac{\langle x, L x\rangle}{\langle x, x\rangle} \le 1 + \frac{2\mu}{\lambda} \max \eta$. -/
theorem rayleigh_jacobiPrecond_le_one_add (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    genRayleigh (nonlocalSystemMatrix lam μ G.mat) (jacobiPrecond G lam μ) x ≤
        1 + (μ / lam) * ((x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x)) ∧
      1 + (μ / lam) * ((x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x)) ≤
        1 + 2 * (μ / lam) * vecMax G.etaVec := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum : 0 < ∑ k : Fin (m + 1), x k ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsum
  have hP_ge : lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
    simp only [jacobiPrecond, jacobiPrecondDiag, dotProduct, Matrix.mulVec_diagonal,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
    nlinarith [mul_nonneg hμ (G.etaVec_pos i).le]
  have hA_eq :
      x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) =
        lam * (x ⬝ᵥ x) + μ * (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) := by
    rw [nonlocalSystemMatrix_def, scaledLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hLx_nn : 0 ≤ x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) := by
    simpa using (laplacianMatrix_posSemidef G).dotProduct_mulVec_nonneg x
  have hA_nn : 0 ≤ x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) := by
    rw [hA_eq]
    exact add_nonneg (mul_nonneg hlam.le hxx_pos.le) (mul_nonneg hμ hLx_nn)
  have h1 :
      genRayleigh (nonlocalSystemMatrix lam μ G.mat) (jacobiPrecond G lam μ) x ≤
        1 + (μ / lam) * ((x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x)) := by
    rw [genRayleigh]
    calc (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) /
            (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x))
          ≤ (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) / (lam * (x ⬝ᵥ x)) :=
            div_le_div_of_nonneg_left hA_nn (mul_pos hlam hxx_pos) hP_ge
      _ = 1 + (μ / lam) * ((x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x)) := by
            rw [hA_eq]
            field_simp [hlam.ne', hxx_pos.ne']
  have hL_le : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) ≤ 2 * vecMax G.etaVec * (x ⬝ᵥ x) := by
    have h1' := (minEig_mul_le_dotProduct_mulVec_le_maxEig (isHermitian_laplacianMatrix G) x).2
    rw [← spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_right (spectralRadius_laplacian_bounds G).2 hxx_pos.le)
  have h2 :
      1 + (μ / lam) * ((x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x)) ≤
        1 + 2 * (μ / lam) * vecMax G.etaVec := by
    have hdiv_le : (x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x)) / (x ⬝ᵥ x) ≤ 2 * vecMax G.etaVec :=
      (div_le_iff₀ hxx_pos).mpr hL_le
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hμ hlam.le)
    linarith
  exact ⟨h1, h2⟩

/-- Diagonal entry vector of the $\ell_2$-norm preconditioner
$\mathsf{P}_b = \mathrm{diag}([\sum_j A_{ij}^2]^{1/2})$. -/
noncomputable def ell2DiagPrecondDiag (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    Fin (m + 1) → ℝ :=
  fun i ↦ Real.sqrt (∑ j : Fin (m + 1), (nonlocalSystemMatrix lam μ G.mat i j) ^ 2)

/-- $\ell_2$-norm diagonal preconditioner $\mathsf{P}_b$. -/
noncomputable def ell2DiagPrecond (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (ell2DiagPrecondDiag G lam μ)

theorem ell2DiagPrecond_def (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    ell2DiagPrecond G lam μ = Matrix.diagonal (ell2DiagPrecondDiag G lam μ) := by
  rfl

/-- Exact squared-entry identity
$(\mathsf{P}_b)_{ii}^2 = \sum_j A_{ij}^2 = \mu^2 ((\Gamma \odot \Gamma) \mathbf{1}_n)_i +
(\mathsf{P}_a)_{ii}^2$. -/
theorem ell2DiagPrecond_sq_eq (G : GraphLaplacianKernel m) (lam μ : ℝ) (i : Fin (m + 1)) :
    (ell2DiagPrecondDiag G lam μ i) ^ 2 =
      μ ^ 2 * (((G.mat ⊙ G.mat) *ᵥ onesVec m) i) + (jacobiPrecondDiag G lam μ i) ^ 2 := by
  rw [ell2DiagPrecondDiag, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum :
      ∑ j : Fin (m + 1), (nonlocalSystemMatrix lam μ G.mat i j) ^ 2 =
        (nonlocalSystemMatrix lam μ G.mat i i) ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (nonlocalSystemMatrix lam μ G.mat i j) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : nonlocalSystemMatrix lam μ G.mat i i = jacobiPrecondDiag G lam μ i := by
    simp [nonlocalSystemMatrix_def, scaledLaplacian_def, laplacianMatrix_apply, G.diag_zero i,
      jacobiPrecondDiag, GraphLaplacianKernel.etaVec_apply, etaVec_apply]
  have hoff :
      ∑ j ∈ Finset.univ.erase i, (nonlocalSystemMatrix lam μ G.mat i j) ^ 2 =
        μ ^ 2 * (((G.mat ⊙ G.mat) *ᵥ onesVec m) i) := by
    have h0 : (G.mat ⊙ G.mat) i i * onesVec m i = 0 := by
      simp [G.diag_zero i]
    have hsum_erase :
        ((G.mat ⊙ G.mat) *ᵥ onesVec m) i =
          ∑ j ∈ Finset.univ.erase i, (G.mat i j) ^ 2 := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [hsum_erase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [nonlocalSystemMatrix_def, scaledLaplacian_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hji, laplacianMatrix_apply, hji, ↓reduceIte, zero_sub, smul_eq_mul,
      mul_neg]
    ring
  rw [hsum, hdiag, hoff, add_comm]

theorem ell2DiagPrecondDiag_pos (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (i : Fin (m + 1)) :
    0 < ell2DiagPrecondDiag G lam μ i := by
  have hsq : (jacobiPrecondDiag G lam μ i) ^ 2 ≤ (ell2DiagPrecondDiag G lam μ i) ^ 2 := by
    rw [ell2DiagPrecond_sq_eq]
    refine le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (G.mat i j)
  have hpa := jacobiPrecondDiag_pos G hlam hμ i
  have hnn : 0 ≤ ell2DiagPrecondDiag G lam μ i := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    rw [← h0] at hsq
    nlinarith [sq_pos_of_pos hpa]
  · exact hpos

theorem ell2DiagPrecond_posDef (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (ell2DiagPrecond G lam μ).PosDef := by
  exact Matrix.PosDef.diagonal fun i ↦ ell2DiagPrecondDiag_pos G hlam hμ i

/-- Entrywise and Loewner dominance $\mathsf{P}_a \preccurlyeq \mathsf{P}_b$. -/
theorem jacobi_le_ell2DiagPrecond (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (∀ i, jacobiPrecondDiag G lam μ i ≤ ell2DiagPrecondDiag G lam μ i) ∧
      (ell2DiagPrecond G lam μ - jacobiPrecond G lam μ).PosSemidef := by
  have hdiag : ∀ i, jacobiPrecondDiag G lam μ i ≤ ell2DiagPrecondDiag G lam μ i := by
    intro i
    have hsq : (jacobiPrecondDiag G lam μ i) ^ 2 ≤ (ell2DiagPrecondDiag G lam μ i) ^ 2 := by
      rw [ell2DiagPrecond_sq_eq]
      refine le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (G.mat i j)
    have h1 := (jacobiPrecondDiag_pos G hlam hμ i).le
    have h2 := (ell2DiagPrecondDiag_pos G hlam hμ i).le
    exact (sq_le_sq₀ h1 h2).mp hsq
  refine ⟨hdiag, ?_⟩
  have hsub : ell2DiagPrecond G lam μ - jacobiPrecond G lam μ =
      Matrix.diagonal (fun i ↦ ell2DiagPrecondDiag G lam μ i - jacobiPrecondDiag G lam μ i) := by
    ext i j; by_cases h : i = j <;> simp [ell2DiagPrecond_def, jacobiPrecond_def, h]
  rw [hsub]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hdiag i)

theorem ell2DiagPrecond_le_sqrt_two_jacobi (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (∀ i, ell2DiagPrecondDiag G lam μ i ≤ Real.sqrt 2 * jacobiPrecondDiag G lam μ i) ∧
      (Real.sqrt 2 • jacobiPrecond G lam μ - ell2DiagPrecond G lam μ).PosSemidef := by
  have hdiag : ∀ i, ell2DiagPrecondDiag G lam μ i ≤ Real.sqrt 2 * jacobiPrecondDiag G lam μ i := by
    intro i
    have hl2_le_l1 : ((G.mat ⊙ G.mat) *ᵥ onesVec m) i ≤ (G.etaVec i) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one,
        G.etaVec_apply]
      have hsq : (∑ j : Fin (m + 1), G.mat i j) ^ 2 =
          (∑ j : Fin (m + 1), G.mat i j ^ 2) +
            ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, G.mat i j * G.mat i k := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsplit : ∀ j : Fin (m + 1),
            ∑ k : Fin (m + 1), G.mat i j * G.mat i k =
              G.mat i j ^ 2 + ∑ k ∈ Finset.univ.erase j, G.mat i j * G.mat i k := by
          intro j
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sq]
        simp_rw [hsplit, Finset.sum_add_distrib]
      have hcross_nn : 0 ≤ ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
          G.mat i j * G.mat i k :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (G.entry_nonneg i j) (G.entry_nonneg i k)
      calc ∑ j : Fin (m + 1), G.mat i j * G.mat i j
            = ∑ j : Fin (m + 1), G.mat i j ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ (sq _).symm
        _ ≤ (∑ j : Fin (m + 1), G.mat i j) ^ 2 := by linarith
    have hsq : (ell2DiagPrecondDiag G lam μ i) ^ 2 ≤
        (Real.sqrt 2 * jacobiPrecondDiag G lam μ i) ^ 2 := by
      rw [ell2DiagPrecond_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : μ ^ 2 * ((G.mat ⊙ G.mat) *ᵥ onesVec m) i ≤ μ ^ 2 * (G.etaVec i) ^ 2 :=
        mul_le_mul_of_nonneg_left hl2_le_l1 (sq_nonneg _)
      have h2 : μ ^ 2 * (G.etaVec i) ^ 2 ≤ (jacobiPrecondDiag G lam μ i) ^ 2 := by
        rw [jacobiPrecondDiag_apply]
        have hle : μ * G.etaVec i ≤ lam + μ * G.etaVec i := le_add_of_nonneg_left hlam.le
        have hnn : 0 ≤ μ * G.etaVec i := mul_nonneg hμ (G.etaVec_pos i).le
        simpa [mul_pow] using sq_le_sq' (by linarith) hle
      linarith
    have h1 := (ell2DiagPrecondDiag_pos G hlam hμ i).le
    have h2 : 0 ≤ Real.sqrt 2 * jacobiPrecondDiag G lam μ i :=
      mul_nonneg (Real.sqrt_nonneg 2) (jacobiPrecondDiag_pos G hlam hμ i).le
    exact (sq_le_sq₀ h1 h2).mp hsq
  refine ⟨hdiag, ?_⟩
  have hsub : Real.sqrt 2 • jacobiPrecond G lam μ - ell2DiagPrecond G lam μ =
      Matrix.diagonal
        (fun i ↦ Real.sqrt 2 * jacobiPrecondDiag G lam μ i - ell2DiagPrecondDiag G lam μ i) := by
    ext i j; by_cases h : i = j <;> simp [ell2DiagPrecond_def, jacobiPrecond_def, h]
  rw [hsub]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hdiag i)

/-- Generalized Rayleigh quotient bounds for the $\ell_2$-norm diagonal preconditioner
$\mathsf{P}_b$: $2^{-1/2} \lambda_{\min}(\mathsf{P}_a^{-1} A) \le \mathcal{R}(A, \mathsf{P}_b, x)
\le \lambda_{\max}(\mathsf{P}_a^{-1} A)$ for every nonzero $x$. -/
theorem rayleigh_ell2DiagPrecond_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤
      genRayleigh (nonlocalSystemMatrix lam μ G.mat) (ell2DiagPrecond G lam μ) x ∧
    genRayleigh (nonlocalSystemMatrix lam μ G.mat) (ell2DiagPrecond G lam μ) x ≤
      maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  have hPa_pos : 0 < x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
    simpa using (jacobiPrecond_posDef G hlam hμ).dotProduct_mulVec_pos hx
  have hPb_pos : 0 < x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x) := by
    simpa using (ell2DiagPrecond_posDef G hlam hμ).dotProduct_mulVec_pos hx
  have hPa_le_Pb : x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) ≤ x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x) := by
    have hq := (jacobi_le_ell2DiagPrecond G hlam hμ).2.dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hq
    exact hq
  have hPb_le_Pa : x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x) ≤
      Real.sqrt 2 * (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x)) := by
    have hq := (ell2DiagPrecond_le_sqrt_two_jacobi G hlam hμ).2.dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hq
    exact hq
  let y : Fin (m + 1) → ℝ := fun i ↦ Real.sqrt (jacobiPrecondDiag G lam μ i) * x i
  have hyy : y ⬝ᵥ y = x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
    simp only [y, dotProduct, jacobiPrecond, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (jacobiPrecondDiag G lam μ i) *
        Real.sqrt (jacobiPrecondDiag G lam μ i) = jacobiPrecondDiag G lam μ i :=
      Real.mul_self_sqrt (jacobiPrecondDiag_pos G hlam hμ i).le
    calc (Real.sqrt (jacobiPrecondDiag G lam μ i) * x i) *
          (Real.sqrt (jacobiPrecondDiag G lam μ i) * x i)
        = (Real.sqrt (jacobiPrecondDiag G lam μ i) * Real.sqrt (jacobiPrecondDiag G lam μ i)) *
            (x i * x i) := by ring
      _ = x i * (jacobiPrecondDiag G lam μ i * x i) := by rw [hsq]; ring
  have hAx : x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) =
      y ⬝ᵥ (diagPrecondSim (jacobiPrecondDiag G lam μ)
        (nonlocalSystemMatrix lam μ G.mat) *ᵥ y) := by
    rw [diagPrecondSim_quad]
    have hfun : (fun i ↦ (Real.sqrt (jacobiPrecondDiag G lam μ i))⁻¹ * y i) = x := by
      ext i
      have hne : Real.sqrt (jacobiPrecondDiag G lam μ i) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (jacobiPrecondDiag_pos G hlam hμ i)
      dsimp only [y]
      exact inv_mul_cancel_left₀ hne (x i)
    rw [hfun]
  have hMa := minEig_mul_le_dotProduct_mulVec_le_maxEig
    (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
      (isHermitian_nonlocalSystemMatrix G lam μ)) y
  rw [← hAx, hyy] at hMa
  have hMa_nn : 0 ≤ minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
      (isHermitian_nonlocalSystemMatrix G lam μ)) := by
    rw [minEig_def]
    have hmin_le := (jacobiPrecond_eig_bounds G hlam hμ
      (finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m))).1
    have hpos : 0 ≤ lam / (lam + μ * vecMax G.etaVec) := by
      have hη_nn : 0 ≤ vecMax G.etaVec := (G.etaVec_pos 0).le.trans (le_vecMax G.etaVec 0)
      exact div_nonneg hlam.le (add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ hη_nn)).le
    exact hpos.trans hmin_le
  have hAx_nn : 0 ≤ x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) :=
    (mul_nonneg hMa_nn hPa_pos.le).trans hMa.1
  constructor
  · rw [genRayleigh]
    calc (Real.sqrt 2)⁻¹ * minEig _
          = (minEig _ * (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x))) /
              (Real.sqrt 2 * (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x))) := by
            field_simp [hPa_pos.ne']
      _ ≤ (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) /
            (Real.sqrt 2 * (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x))) :=
            div_le_div_of_nonneg_right hMa.1 (mul_pos (Real.sqrt_pos.mpr two_pos) hPa_pos).le
      _ ≤ (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) /
            (x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x)) :=
            div_le_div_of_nonneg_left hAx_nn hPb_pos hPb_le_Pa
  · rw [genRayleigh]
    calc (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) /
            (x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x))
          ≤ (x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x)) /
              (x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x)) :=
            div_le_div_of_nonneg_left hAx_nn hPa_pos hPa_le_Pb
      _ ≤ maxEig _ := by
            rw [div_le_iff₀ hPa_pos]
            exact hMa.2

/-- Every eigenvalue of $\mathsf{P}_b^{-1/2} A \mathsf{P}_b^{-1/2}$ lies in
$[2^{-1/2} \lambda_{\min}(\mathsf{P}_a^{-1} A), \lambda_{\max}(\mathsf{P}_a^{-1} A)]$. -/
theorem ell2DiagPrecond_eig_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : Fin (Fintype.card (Fin (m + 1)))) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤
      (diagPrecondSim_isHermitian (ell2DiagPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ∧
      (diagPrecondSim_isHermitian (ell2DiagPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ≤
        maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  exact diagPrecondSim_eig_sandwich (fun i ↦ ell2DiagPrecondDiag_pos G hlam hμ i)
    (isHermitian_nonlocalSystemMatrix G lam μ)
    (fun _ hx ↦ rayleigh_ell2DiagPrecond_bounds G hlam hμ hx) k

/-- Pascal's simplex squared expansion: for any composite average
$\Gamma = \frac{1}{L} \sum_{\ell=1}^L \Gamma_\ell$,
$\Gamma_{ij}^2 = \frac{1}{L^2} \sum_{\ell=1}^L (\Gamma_\ell)_{ij}^2 + \frac{2}{L^2}
\sum_{\ell < \kappa} (\Gamma_\ell)_{ij} (\Gamma_\kappa)_{ij}$. -/
theorem pascal_simplex_sq_expansion {L : ℕ} (a : Fin L → ℝ) :
    ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, a ℓ) ^ 2 =
      (L : ℝ)⁻¹ ^ 2 * ∑ ℓ : Fin L, (a ℓ) ^ 2 +
        2 * (L : ℝ)⁻¹ ^ 2 * ∑ p ∈ (Finset.univ.product Finset.univ).filter
          (fun p : Fin L × Fin L ↦ p.1 < p.2), a p.1 * a p.2 := by
  rw [mul_pow, sq (∑ ℓ : Fin L, a ℓ), Finset.sum_mul_sum]
  have hpart :
      ∑ ℓ : Fin L, ∑ κ : Fin L, a ℓ * a κ =
        (∑ ℓ : Fin L, (a ℓ) ^ 2) +
          2 * ∑ p ∈ (Finset.univ.product Finset.univ).filter
            (fun p : Fin L × Fin L ↦ p.1 < p.2), a p.1 * a p.2 := by
    have hprod :
        ∑ ℓ : Fin L, ∑ κ : Fin L, a ℓ * a κ =
          ∑ p ∈ Finset.univ.product (Finset.univ : Finset (Fin L)), a p.1 * a p.2 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    rw [hprod]
    have hsplit_eq :
        ∑ p ∈ Finset.univ.product (Finset.univ : Finset (Fin L)), a p.1 * a p.2 =
          (∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p ↦ p.1 = p.2), a p.1 * a p.2) +
            (∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p ↦ p.1 < p.2), a p.1 * a p.2) +
            (∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p ↦ p.2 < p.1), a p.1 * a p.2) := by
      have h1 := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.product (Finset.univ : Finset (Fin L)))
        (fun p : Fin L × Fin L ↦ p.1 = p.2) (fun p ↦ a p.1 * a p.2)
      have h2 := Finset.sum_filter_add_sum_filter_not
        ((Finset.univ.product (Finset.univ : Finset (Fin L))).filter
          (fun p : Fin L × Fin L ↦ ¬ p.1 = p.2))
        (fun p : Fin L × Fin L ↦ p.1 < p.2) (fun p ↦ a p.1 * a p.2)
      simp only [Finset.filter_filter] at h2
      have hf1 :
          (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p : Fin L × Fin L ↦ ¬ p.1 = p.2 ∧ p.1 < p.2) =
            (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p : Fin L × Fin L ↦ p.1 < p.2) := by
        refine Finset.filter_congr fun p _ ↦ ?_
        simp only [Fin.ext_iff, Fin.lt_def]
        omega
      have hf2 :
          (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p : Fin L × Fin L ↦ ¬ p.1 = p.2 ∧ ¬ p.1 < p.2) =
            (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
              (fun p : Fin L × Fin L ↦ p.2 < p.1) := by
        refine Finset.filter_congr fun p _ ↦ ?_
        simp only [Fin.ext_iff, Fin.lt_def]
        omega
      rw [hf1, hf2] at h2
      linarith
    have hdiag :
        ∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
            (fun p : Fin L × Fin L ↦ p.1 = p.2), a p.1 * a p.2 =
          ∑ ℓ : Fin L, (a ℓ) ^ 2 := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p _; simp
      · intro p hp q hq hpq
        simp only [Finset.mem_filter] at hp hq
        exact Prod.ext hpq (hp.2.symm.trans (hpq.trans hq.2))
      · intro ℓ _
        exact ⟨(ℓ, ℓ), by simp [Finset.product_eq_sprod], rfl⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hp.2, sq]
    have hgt :
        ∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
            (fun p : Fin L × Fin L ↦ p.2 < p.1), a p.1 * a p.2 =
          ∑ p ∈ (Finset.univ.product (Finset.univ : Finset (Fin L))).filter
            (fun p : Fin L × Fin L ↦ p.1 < p.2), a p.1 * a p.2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod] at hp ⊢
        exact ⟨by simp, hp.2⟩
      · intro p _ q _ hpq
        exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod] at hp
        exact ⟨(p.2, p.1), by simp [Finset.product_eq_sprod, hp.2], rfl⟩
      · intro p _; exact mul_comm _ _
    rw [hsplit_eq, hdiag, hgt]
    ring
  rw [hpart]
  ring

/-- ANOVA-adapted $\ell_2$ preconditioner diagonal $\mathsf{P}_{b'}$:
$(\mathsf{P}_{b'})_{ii} = \big[(\mu/L)^2 \sum_{\ell=1}^L (\Gamma_\ell^{\circ 2} \mathbf{1}_n)_i +
(\mathsf{P}_a)_{ii}^2\big]^{1/2}$. -/
noncomputable def anovaDiagPrecondDiag {L : ℕ} (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam μ : ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ Real.sqrt ((μ / L) ^ 2 * ∑ ℓ : Fin L, ((Γs ℓ ⊙ Γs ℓ) *ᵥ onesVec m) i +
    (jacobiPrecondDiag G lam μ i) ^ 2)

theorem ell2DiagPrecondDiag_def (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    ell2DiagPrecondDiag G lam μ =
      fun i ↦ Real.sqrt (∑ j : Fin (m + 1), (nonlocalSystemMatrix lam μ G.mat i j) ^ 2) := by
  rfl

theorem anovaDiagPrecondDiag_def {L : ℕ} (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam μ : ℝ) :
    anovaDiagPrecondDiag G Γs lam μ =
      fun i ↦ Real.sqrt ((μ / L) ^ 2 * ∑ ℓ : Fin L, ((Γs ℓ ⊙ Γs ℓ) *ᵥ onesVec m) i +
        (jacobiPrecondDiag G lam μ i) ^ 2) := by
  rfl

/-- ANOVA-adapted diagonal preconditioner $\mathsf{P}_{b'}$. -/
noncomputable def anovaDiagPrecond {L : ℕ} (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam μ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (anovaDiagPrecondDiag G Γs lam μ)

theorem anovaDiagPrecond_def {L : ℕ} (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam μ : ℝ) :
    anovaDiagPrecond G Γs lam μ = Matrix.diagonal (anovaDiagPrecondDiag G Γs lam μ) := by
  rfl

/-- Any decomposition $\Gamma = L^{-1} \sum_{\ell=1}^L \Gamma_\ell$ of a `GraphLaplacianKernel`
automatically forces $L > 0$ because every row of $\Gamma$ has a strictly positive entry. -/
theorem pos_of_mat_eq_inv_smul_sum {L : ℕ} (G : GraphLaplacianKernel m)
    {Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΓ_avg : G.mat = (L : ℝ)⁻¹ • ∑ ℓ : Fin L, Γs ℓ) : 0 < L := by
  refine Nat.pos_of_ne_zero fun hL ↦ ?_
  subst hL
  obtain ⟨j, _, hj⟩ := G.row_nonempty 0
  have h0 : G.mat 0 j = 0 := by simp [hΓ_avg]
  linarith

/-- When $\Gamma = \frac{1}{L}\sum_{\ell=1}^L \Gamma_\ell$ with nonnegative subkernels
$\Gamma_\ell$ (which forces $L \ge 1$), $(\mathsf{P}_a)_{ii} \le (\mathsf{P}_{b'})_{ii} \le
(\mathsf{P}_b)_{ii} \le \sqrt{2} (\mathsf{P}_a)_{ii}$. -/
theorem anovaDiagPrecond_between {L : ℕ} (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΓs_nn : ∀ ℓ i j, 0 ≤ Γs ℓ i j)
    (hΓ_avg : G.mat = (L : ℝ)⁻¹ • ∑ ℓ : Fin L, Γs ℓ)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (i : Fin (m + 1)) :
    jacobiPrecondDiag G lam μ i ≤ anovaDiagPrecondDiag G Γs lam μ i ∧
      anovaDiagPrecondDiag G Γs lam μ i ≤ ell2DiagPrecondDiag G lam μ i ∧
      ell2DiagPrecondDiag G lam μ i ≤ Real.sqrt 2 * jacobiPrecondDiag G lam μ i := by
  have hsq1 : (jacobiPrecondDiag G lam μ i) ^ 2 ≤ (anovaDiagPrecondDiag G Γs lam μ i) ^ 2 := by
    rw [anovaDiagPrecondDiag, Real.sq_sqrt]
    · refine le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun ℓ _ ↦ ?_))
      simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (Γs ℓ i j)
    · refine add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun ℓ _ ↦ ?_)) (sq_nonneg _)
      simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (Γs ℓ i j)
  have hsq2 : (anovaDiagPrecondDiag G Γs lam μ i) ^ 2 ≤ (ell2DiagPrecondDiag G lam μ i) ^ 2 := by
    rw [anovaDiagPrecondDiag, Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun ℓ _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
        exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)) (sq_nonneg _)),
      ell2DiagPrecond_sq_eq G lam μ i]
    have hsum_le :
        (L : ℝ)⁻¹ ^ 2 * ∑ ℓ : Fin L, ((Γs ℓ ⊙ Γs ℓ) *ᵥ onesVec m) i ≤
          ((G.mat ⊙ G.mat) *ᵥ onesVec m) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, onesVec_apply, mul_one]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hGij : G.mat i j = (L : ℝ)⁻¹ * ∑ ℓ : Fin L, Γs ℓ i j := by
        have := congr_fun (congr_fun hΓ_avg i) j
        simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using this
      simp_rw [← sq]
      rw [hGij, pascal_simplex_sq_expansion (fun ℓ ↦ Γs ℓ i j)]
      refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ?_)
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hΓs_nn p.1 i j) (hΓs_nn p.2 i j)
    have hmul : (μ / L) ^ 2 * ∑ ℓ : Fin L, ((Γs ℓ ⊙ Γs ℓ) *ᵥ onesVec m) i ≤
        μ ^ 2 * ((G.mat ⊙ G.mat) *ᵥ onesVec m) i := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg μ)
      simpa [div_eq_mul_inv, mul_pow, mul_assoc] using hm
    linarith
  have h1 := (jacobiPrecondDiag_pos G hlam hμ i).le
  have h2 : 0 ≤ anovaDiagPrecondDiag G Γs lam μ i := Real.sqrt_nonneg _
  have h3 := (ell2DiagPrecondDiag_pos G hlam hμ i).le
  refine ⟨(sq_le_sq₀ h1 h2).mp hsq1, (sq_le_sq₀ h2 h3).mp hsq2,
    (ell2DiagPrecond_le_sqrt_two_jacobi G hlam hμ).1 i⟩

/-- Similarity identity bridging the left-preconditioned matrix $(\mathrm{diag}\, d)^{-1} A$ and
its symmetric surrogate $D^{-1/2} A D^{-1/2} = \mathrm{diagPrecondSim}\, d\, A$ for $d > 0$. -/
theorem inv_diagonal_mul_eq_similarityTransform {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal d)⁻¹ * A =
      similarityTransform (Matrix.diagonal fun i ↦ Real.sqrt (d i)) (diagPrecondSim d A) := by
  let S := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  let Sinv := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hSinvS : Sinv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))]
    · simp [hij]
  have hS_inv : S⁻¹ = Sinv := Matrix.inv_eq_left_inv hSinvS
  have hD_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hd i).ne']
    · simp [hij]
  have hSinv_sq : Sinv * Sinv = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← mul_inv, Real.mul_self_sqrt (hd i).le]
    · simp [hij]
  rw [similarityTransform_def, diagPrecondSim_def]
  change (Matrix.diagonal d)⁻¹ * A = S⁻¹ * (Sinv * A * Sinv) * S
  rw [hS_inv, hD_inv]
  calc (Matrix.diagonal fun i ↦ (d i)⁻¹) * A
        = (Sinv * Sinv) * A * (Sinv * S) := by rw [hSinv_sq, hSinvS, Matrix.mul_one]
    _ = Sinv * (Sinv * A * Sinv) * S := by simp only [Matrix.mul_assoc]

/-- Characteristic-polynomial and real-spectrum equivalence between $(\mathrm{diag}\, d)^{-1} A$
and $\mathrm{diagPrecondSim}\, d\, A$ for $d > 0$ and symmetric $A$. -/
theorem spectrum_inv_diagonal_mul {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ((Matrix.diagonal d)⁻¹ * A).charpoly = (diagPrecondSim d A).charpoly ∧
      spectrum ℝ ((Matrix.diagonal d)⁻¹ * A) = spectrum ℝ (diagPrecondSim d A) ∧
      spectrum ℝ ((Matrix.diagonal d)⁻¹ * A) =
        Set.range (diagPrecondSim_isHermitian d hA).eigenvalues₀ := by
  let S := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  let Sinv := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hSSinv : S * Sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))]
    · simp [hij]
  have hS_unit : IsUnit S := IsUnit.of_mul_eq_one Sinv hSSinv
  have hsim := inv_diagonal_mul_eq_similarityTransform hd A
  have hchar : ((Matrix.diagonal d)⁻¹ * A).charpoly = (diagPrecondSim d A).charpoly := by
    rw [hsim, charpoly_similarityTransform hS_unit]
  have hspec : spectrum ℝ ((Matrix.diagonal d)⁻¹ * A) = spectrum ℝ (diagPrecondSim d A) := by
    rw [hsim, spectrum_similarityTransform hS_unit]
  refine ⟨hchar, hspec, ?_⟩
  rw [hspec, (diagPrecondSim_isHermitian d hA).spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  ext μEig
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨e.symm j, ?_⟩
    have h1 := (diagPrecondSim_isHermitian d hA).eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  · rintro ⟨k, rfl⟩
    exact ⟨e k, (diagPrecondSim_isHermitian d hA).eigenvalues_apply_equivOfCardEq k⟩

/-- Spectrum bounds directly on the left-preconditioned Jacobi operator $\mathsf{P}_a^{-1} A$. -/
theorem jacobiPrecond_inv_mul_spectrum_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    {μEig : ℝ}
    (hμEig : μEig ∈ spectrum ℝ ((jacobiPrecond G lam μ)⁻¹ * nonlocalSystemMatrix lam μ G.mat)) :
    lam / (lam + μ * vecMax G.etaVec) ≤ μEig ∧
      μEig ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
        (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
          algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  rw [jacobiPrecond_def, (spectrum_inv_diagonal_mul (jacobiPrecondDiag_pos G hlam hμ)
    (isHermitian_nonlocalSystemMatrix G lam μ)).2.2] at hμEig
  obtain ⟨k, rfl⟩ := hμEig
  exact jacobiPrecond_eig_bounds G hlam hμ k

/-- Spectrum bounds directly on the left-preconditioned $\ell_2$-norm operator
$\mathsf{P}_b^{-1} A$. -/
theorem ell2DiagPrecond_inv_mul_spectrum_bounds [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    {μEig : ℝ}
    (hμEig : μEig ∈ spectrum ℝ ((ell2DiagPrecond G lam μ)⁻¹ * nonlocalSystemMatrix lam μ G.mat)) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤ μEig ∧
      μEig ≤ maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  rw [ell2DiagPrecond_def, (spectrum_inv_diagonal_mul (ell2DiagPrecondDiag_pos G hlam hμ)
    (isHermitian_nonlocalSystemMatrix G lam μ)).2.2] at hμEig
  obtain ⟨k, rfl⟩ := hμEig
  exact ell2DiagPrecond_eig_bounds G hlam hμ k

/-- Generalized Rayleigh quotient bounds for the ANOVA-adapted diagonal preconditioner
$\mathsf{P}_{b'}$ when $\Gamma = \frac{1}{L}\sum_{\ell=1}^L \Gamma_\ell$ with $\Gamma_\ell \ge 0$.
-/
theorem rayleigh_anovaDiagPrecond_bounds {L : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΓs_nn : ∀ ℓ i j, 0 ≤ Γs ℓ i j)
    (hΓ_avg : G.mat = (L : ℝ)⁻¹ • ∑ ℓ : Fin L, Γs ℓ)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤
      genRayleigh (nonlocalSystemMatrix lam μ G.mat) (anovaDiagPrecond G Γs lam μ) x ∧
      genRayleigh (nonlocalSystemMatrix lam μ G.mat) (anovaDiagPrecond G Γs lam μ) x ≤
        maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  have hPa_pos : 0 < x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
    simpa using (jacobiPrecond_posDef G hlam hμ).dotProduct_mulVec_pos hx
  have hPa_le_Pb' : x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) ≤
      x ⬝ᵥ (anovaDiagPrecond G Γs lam μ *ᵥ x) := by
    simp only [dotProduct, jacobiPrecond_def, anovaDiagPrecond_def, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
    calc x i * (jacobiPrecondDiag G lam μ i * x i)
          = jacobiPrecondDiag G lam μ i * (x i * x i) := by ring
      _ ≤ anovaDiagPrecondDiag G Γs lam μ i * (x i * x i) :=
          mul_le_mul_of_nonneg_right (anovaDiagPrecond_between G Γs hΓs_nn hΓ_avg hlam hμ i).1 hxi2
      _ = x i * (anovaDiagPrecondDiag G Γs lam μ i * x i) := by ring
  have hPb'_le_Pb : x ⬝ᵥ (anovaDiagPrecond G Γs lam μ *ᵥ x) ≤
      x ⬝ᵥ (ell2DiagPrecond G lam μ *ᵥ x) := by
    simp only [dotProduct, anovaDiagPrecond_def, ell2DiagPrecond_def, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
    calc x i * (anovaDiagPrecondDiag G Γs lam μ i * x i)
          = anovaDiagPrecondDiag G Γs lam μ i * (x i * x i) := by ring
      _ ≤ ell2DiagPrecondDiag G lam μ i * (x i * x i) :=
          mul_le_mul_of_nonneg_right
            (anovaDiagPrecond_between G Γs hΓs_nn hΓ_avg hlam hμ i).2.1 hxi2
      _ = x i * (ell2DiagPrecondDiag G lam μ i * x i) := by ring
  have hPb'_pos : 0 < x ⬝ᵥ (anovaDiagPrecond G Γs lam μ *ᵥ x) := hPa_pos.trans_le hPa_le_Pb'
  have hAx_nn : 0 ≤ x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) := by
    simpa using (nonlocalSystemMatrix_posDef G hlam hμ).posSemidef.dotProduct_mulVec_nonneg x
  have hPb_bounds := rayleigh_ell2DiagPrecond_bounds G hlam hμ hx
  have hPa_max : genRayleigh (nonlocalSystemMatrix lam μ G.mat) (jacobiPrecond G lam μ) x ≤
      maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) := by
    let y : Fin (m + 1) → ℝ := fun i ↦ Real.sqrt (jacobiPrecondDiag G lam μ i) * x i
    have hyy : y ⬝ᵥ y = x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
      simp only [dotProduct, jacobiPrecond_def, Matrix.mulVec_diagonal, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc (Real.sqrt (jacobiPrecondDiag G lam μ i) * x i) *
            (Real.sqrt (jacobiPrecondDiag G lam μ i) * x i)
            = (Real.sqrt (jacobiPrecondDiag G lam μ i)) ^ 2 * (x i * x i) := by ring
        _ = x i * (jacobiPrecondDiag G lam μ i * x i) := by
              rw [Real.sq_sqrt (jacobiPrecondDiag_pos G hlam hμ i).le]; ring
    have hAx : x ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ x) =
        y ⬝ᵥ (diagPrecondSim (jacobiPrecondDiag G lam μ)
          (nonlocalSystemMatrix lam μ G.mat) *ᵥ y) := by
      rw [diagPrecondSim_quad]
      have hfun : (fun i ↦ (Real.sqrt (jacobiPrecondDiag G lam μ i))⁻¹ * y i) = x := by
        ext i
        dsimp only [y]
        exact inv_mul_cancel_left₀
          (Real.sqrt_ne_zero'.mpr (jacobiPrecondDiag_pos G hlam hμ i)) (x i)
      rw [hfun]
    have hMa := (minEig_mul_le_dotProduct_mulVec_le_maxEig
      (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) y).2
    rw [← hAx, hyy] at hMa
    rw [genRayleigh_def, div_le_iff₀ hPa_pos]
    exact hMa
  refine ⟨hPb_bounds.1.trans ?_, (?_ : _ ≤ genRayleigh _ (jacobiPrecond G lam μ) x).trans hPa_max⟩
  · rw [genRayleigh_def, genRayleigh_def]
    exact div_le_div_of_nonneg_left hAx_nn hPb'_pos hPb'_le_Pb
  · rw [genRayleigh_def, genRayleigh_def]
    exact div_le_div_of_nonneg_left hAx_nn hPa_pos hPa_le_Pb'

/-- Eigenvalue bounds for the symmetric ANOVA-adapted preconditioned system
$\mathsf{P}_{b'}^{-1/2} A \mathsf{P}_{b'}^{-1/2}$. -/
theorem anovaDiagPrecond_eig_bounds {L : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΓs_nn : ∀ ℓ i j, 0 ≤ Γs ℓ i j)
    (hΓ_avg : G.mat = (L : ℝ)⁻¹ • ∑ ℓ : Fin L, Γs ℓ)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : Fin (Fintype.card (Fin (m + 1)))) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤
      (diagPrecondSim_isHermitian (anovaDiagPrecondDiag G Γs lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ∧
      (diagPrecondSim_isHermitian (anovaDiagPrecondDiag G Γs lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)).eigenvalues₀ k ≤
        maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
          (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  have hd_pos : ∀ i, 0 < anovaDiagPrecondDiag G Γs lam μ i := fun i ↦
    (jacobiPrecondDiag_pos G hlam hμ i).trans_le
      (anovaDiagPrecond_between G Γs hΓs_nn hΓ_avg hlam hμ i).1
  exact diagPrecondSim_eig_sandwich hd_pos (isHermitian_nonlocalSystemMatrix G lam μ)
    (fun _ hx ↦ rayleigh_anovaDiagPrecond_bounds G Γs hΓs_nn hΓ_avg hlam hμ hx) k

/-- Spectrum bounds directly on the left-preconditioned ANOVA-adapted operator
$\mathsf{P}_{b'}^{-1} A$. -/
theorem anovaDiagPrecond_inv_mul_spectrum_bounds {L : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m)
    (Γs : Fin L → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΓs_nn : ∀ ℓ i j, 0 ≤ Γs ℓ i j)
    (hΓ_avg : G.mat = (L : ℝ)⁻¹ • ∑ ℓ : Fin L, Γs ℓ)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    {μEig : ℝ}
    (hμEig :
      μEig ∈ spectrum ℝ ((anovaDiagPrecond G Γs lam μ)⁻¹ * nonlocalSystemMatrix lam μ G.mat)) :
    (Real.sqrt 2)⁻¹ * minEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) ≤ μEig ∧
      μEig ≤ maxEig (diagPrecondSim_isHermitian (jacobiPrecondDiag G lam μ)
        (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  have hd_pos : ∀ i, 0 < anovaDiagPrecondDiag G Γs lam μ i := fun i ↦
    (jacobiPrecondDiag_pos G hlam hμ i).trans_le
      (anovaDiagPrecond_between G Γs hΓs_nn hΓ_avg hlam hμ i).1
  rw [anovaDiagPrecond_def, (spectrum_inv_diagonal_mul hd_pos
    (isHermitian_nonlocalSystemMatrix G lam μ)).2.2] at hμEig
  obtain ⟨k, rfl⟩ := hμEig
  exact anovaDiagPrecond_eig_bounds G Γs hΓs_nn hΓ_avg hlam hμ k

end DiagonalPreconditioners

end Papers.arxiv_2407_06834

end
