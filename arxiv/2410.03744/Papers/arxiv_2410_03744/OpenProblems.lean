module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Open Problems: Higher-Rank Numerical Ranges, 2-Normal Matrices, and Conjecture Disproof

Formalization of Section 5 ("Open problems") of Petr Blaschke's *Coval description of the boundary
of a numerical range and the secondary values of a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.higherRankNumericalRange`: rank-$k$ numerical range $\Lambda_k(A)$,
  together with `higherRankNumericalRange_one_eq_numericalRange` ($\Lambda_1(A) = W(A)$),
  `mem_higherRankNumericalRange_iff_exists_unitary`, and
  `higherRankNumericalRange_subset_liSze_halfspace` (Li–Sze half-space bound).
- `Papers.arxiv_2410_03744.IsTwoNormal`, `Papers.arxiv_2410_03744.IsBinormal`,
  `Papers.arxiv_2410_03744.isTwoNormal_of_isStarNormal`: 2-normal and binormal matrices.
- `Papers.arxiv_2410_03744.refereeMatrix`,
  `Papers.arxiv_2410_03744.refereeGamma₂` (`refereeGamma₂_def`),
  `Papers.arxiv_2410_03744.det_pedalMatrix_refereeMatrix`,
  `Papers.arxiv_2410_03744.refereeMatrix_sqrt_two_isTwoNormal_not_isBinormal`,
  `Papers.arxiv_2410_03744.refereeMatrix_zero_isTwoNormal_not_isBinormal`,
  `Papers.arxiv_2410_03744.example_Ab_erratum_disproof`: exact determinant identity for the
  referee example $A(b)$, non-binormal 2-normal witnesses at $b = \sqrt{2}$ and $b = 0$, and
  disproofs of the sign and $\gamma_2$ formulas in the source.
- `Papers.arxiv_2410_03744.turan_ineq_of_splits`,
  `Papers.arxiv_2410_03744.falseConjecture7Matrix`,
  `Papers.arxiv_2410_03744.falseConjecture_disproof`: Turán's inequality for split real
  polynomials and refutation of the greedy $n - 2$ matrix conjecture via the $7 \times 7$
  counterexample at $\theta = -\pi / 2$.

## Source correspondence

- `covalnumrange3rev.tex` §5 (`arXiv:2410.03744v1`):
  Higher-rank numerical ranges $\Lambda_k(A)$ (L2098–2111), Definition `\label{2normaldef}` and
  2-normal / binormal matrices (L2112–2140), referee example $A(b)$ (L2141–2162), and the false
  conjecture `\label{falsecon}` with $7 \times 7$ counterexample (L2163–2228).

## Formalization notes

- In Example $A(b)$ (`covalnumrange3rev.tex`, L2151, L2159, L2161), the remainder term in
  $\det(p(A(b)))$ has sign $+\gamma_2 / 16$ (not $-\gamma_2 / 16$), and the formula
  $\gamma_2 = 4 - (b + \bar{b})^2 + |b|^4$ only holds when
  $\mathrm{Re}(b)^2 - \mathrm{Im}(b)^2 \ge 2$; for $b = 0$ the true remainder vanishes (making
  $A(0)$ 2-normal despite $b \neq \pm\sqrt{2}$), and for $b = 1 + i$ the true remainder is
  $2 / 16 \neq 4 / 16$. Proved in `example_Ab_erratum_disproof` and
  `refereeMatrix_zero_isTwoNormal_not_isBinormal`. See `Papers/arxiv_2410_03744/README.md`
  (`## Formalization Notes`).
- In `covalnumrange3rev.tex` L2193, the $7 \times 7$ matrix identity writes
  $p(\lambda_1)\cdots p(\lambda_5)$ as a typo for $p(\lambda_1)\cdots p(\lambda_7)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Higher-Rank Numerical Ranges -/

section HigherRank

/-- The rank-`k` numerical range $\Lambda_k(A)$ of a complex square matrix $A$, defined via
isometric compressions $V^* V = I_k$ satisfying $V^* A V = \alpha I_k$. -/
def higherRankNumericalRange {n : Type*} [Fintype n] (k : ℕ) (A : Matrix n n ℂ) : Set ℂ :=
  {α : ℂ | ∃ V : Matrix n (Fin k) ℂ,
    Vᴴ * V = 1 ∧ Vᴴ * A * V = α • (1 : Matrix (Fin k) (Fin k) ℂ)}

/-- Definitional expansion of `higherRankNumericalRange`. -/
theorem higherRankNumericalRange_def {n : Type*} [Fintype n] (k : ℕ) (A : Matrix n n ℂ) :
    higherRankNumericalRange k A =
      {α : ℂ | ∃ V : Matrix n (Fin k) ℂ,
        Vᴴ * V = 1 ∧ Vᴴ * A * V = α • (1 : Matrix (Fin k) (Fin k) ℂ)} := by
  rfl

/-- Membership characterization for `higherRankNumericalRange`. -/
@[simp]
theorem mem_higherRankNumericalRange_iff {n : Type*} [Fintype n] {k : ℕ}
    {A : Matrix n n ℂ} {α : ℂ} :
    α ∈ higherRankNumericalRange k A ↔
      ∃ V : Matrix n (Fin k) ℂ,
        Vᴴ * V = 1 ∧ Vᴴ * A * V = α • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rfl

private lemma inner_toEuclideanLin_mul_self {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (V : Matrix m p ℂ) (M : Matrix m m ℂ) (x y : EuclideanSpace ℂ p) :
    ⟪V.toEuclideanLin x, M.toEuclideanLin (V.toEuclideanLin y)⟫_ℂ =
      star x.ofLp ⬝ᵥ (Vᴴ * M * V) *ᵥ y.ofLp := by
  have hxy (v : EuclideanSpace ℂ p) : (V.toEuclideanLin v).ofLp = V *ᵥ v.ofLp := rfl
  have hM (w : EuclideanSpace ℂ m) : (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, hxy, hM]
  have h0 : ∑ i : m, (M *ᵥ (V *ᵥ y.ofLp)) i * star ((V *ᵥ x.ofLp) i) =
      star (V *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (V *ᵥ y.ofLp)) := by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h0, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma inner_toEuclideanLin_mul {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (V : Matrix m p ℂ) (x y : EuclideanSpace ℂ p) :
    ⟪V.toEuclideanLin x, V.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ (Vᴴ * V) *ᵥ y.ofLp := by
  have hxy (v : EuclideanSpace ℂ p) : (V.toEuclideanLin v).ofLp = V *ᵥ v.ofLp := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, hxy]
  have h0 : ∑ i : m, (V *ᵥ y.ofLp) i * star ((V *ᵥ x.ofLp) i) =
      star (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ y.ofLp) := by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h0, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

private lemma dotProduct_star_self_eq_inner {p : Type*} [Fintype p] (x : EuclideanSpace ℂ p) :
    star x.ofLp ⬝ᵥ x.ofLp = ⟪x, x⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- If `α ∈ higherRankNumericalRange k A`, then `k ≤ Fintype.card n`. -/
theorem card_le_of_mem_higherRankNumericalRange {n : Type*} [Fintype n] {k : ℕ}
    {A : Matrix n n ℂ} {α : ℂ} (hα : α ∈ higherRankNumericalRange k A) :
    k ≤ Fintype.card n := by
  obtain ⟨V, hV1, -⟩ := (mem_higherRankNumericalRange_iff).mp hα
  let L : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ n := V.toEuclideanLin
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ⟪L x, L x⟫_ℂ = 0 := by rw [hx, inner_zero_left]
    have hnorm : ⟪x, x⟫_ℂ = 0 := by
      have hid := inner_toEuclideanLin_mul V x x
      rw [hV1, Matrix.one_mulVec, dotProduct_star_self_eq_inner] at hid
      rwa [hid] at h0
    exact inner_self_eq_zero.mp hnorm
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [finrank_euclideanSpace_fin, finrank_euclideanSpace] using hle

/-- If `Fintype.card n < k`, the rank-`k` numerical range is empty. -/
theorem higherRankNumericalRange_eq_empty_of_card_lt {n : Type*} [Fintype n] {k : ℕ}
    (hk : Fintype.card n < k) (A : Matrix n n ℂ) :
    higherRankNumericalRange k A = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hα
  exact absurd (card_le_of_mem_higherRankNumericalRange hα) (not_le_of_gt hk)

/-- Unitary block characterization of `higherRankNumericalRange k A` on `Fin N` when `k ≤ N`:
$\alpha \in \Lambda_k(A)$ iff some unitary $U$ has $(U^* A U)_{[k],[k]} = \alpha I_k$. -/
theorem mem_higherRankNumericalRange_iff_exists_unitary {N k : ℕ} (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) :
    α ∈ higherRankNumericalRange k A ↔
      ∃ U ∈ unitaryGroup (Fin N) ℂ,
        (Uᴴ * A * U).submatrix (Fin.castLE hk) (Fin.castLE hk) =
          α • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  constructor
  · rintro ⟨V, hV1, hVA⟩
    let s : Set (Fin N) := {j : Fin N | (j : ℕ) < k}
    let v : Fin N → EuclideanSpace ℂ (Fin N) := fun j ↦
      if hj : (j : ℕ) < k then WithLp.toLp 2 (fun i ↦ V i ⟨j, hj⟩) else 0
    have hv_orth : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : (a.1 : ℕ) < k := a.2
      have hb : (b.1 : ℕ) < k := b.2
      simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte]
      have hinner : ⟪WithLp.toLp 2 (fun i ↦ V i ⟨a.1, ha⟩),
          WithLp.toLp 2 (fun i ↦ V i ⟨b.1, hb⟩)⟫_ℂ =
          (Vᴴ * V) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Matrix.mul_apply,
          conjTranspose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner, hV1, Matrix.one_apply]
      have heq : (⟨a.1, ha⟩ : Fin k) = ⟨b.1, hb⟩ ↔ a = b := by
        simp [Fin.ext_iff, Subtype.ext_iff]
      simp [heq]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by simp) hv_orth
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b.toBasis
    have hU : U ∈ unitaryGroup (Fin N) ℂ :=
      (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary b
    have hU_sub (i : Fin N) (j : Fin k) : U i (Fin.castLE hk j) = V i j := by
      have hU_apply : U i (Fin.castLE hk j) = (b (Fin.castLE hk j)).ofLp i := by
        dsimp only [U]; rw [Module.Basis.toMatrix_apply]; rfl
      rw [hU_apply, hb (Fin.castLE hk j) j.isLt]
      simp [v, Fin.eta]
    refine ⟨U, hU, ?_⟩
    ext i j
    rw [submatrix_apply, ← hVA]
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hU_sub c i, hU_sub r j]
  · rintro ⟨U, hU, hblock⟩
    let V : Matrix (Fin N) (Fin k) ℂ := U.submatrix id (Fin.castLE hk)
    have hUU : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    refine ⟨V, ?_, ?_⟩
    · ext i j
      have hmul : (Vᴴ * V) i j = (Uᴴ * U) (Fin.castLE hk i) (Fin.castLE hk j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
      rw [hmul, hUU, Matrix.one_apply, Matrix.one_apply]
      simp [Fin.ext_iff]
    · ext i j
      have hij := congrArg (fun M ↦ M i j) hblock
      rw [submatrix_apply] at hij
      rw [← hij]
      dsimp only [V]
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, submatrix_apply, id_eq]

private lemma col_conjTranspose_mul_mul_col {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (v : n → ℂ) :
    (let V : Matrix n (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
    (Vᴴ * A * V) 0 0 = star v ⬝ᵥ A *ᵥ v) := by
  intro V
  simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- $\Lambda_1(A) = W(A)$: the rank-1 numerical range coincides with the classical numerical
range `Matrix.numericalRange`. -/
theorem higherRankNumericalRange_one_eq_numericalRange {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    higherRankNumericalRange 1 A = A.numericalRange := by
  ext α
  rw [mem_higherRankNumericalRange_iff, mem_numericalRange_iff_rayleighQuotient]
  constructor
  · rintro ⟨V, hV1, hVA⟩
    let u : n → ℂ := fun i ↦ V i 0
    have hVeq : V = Matrix.of fun i _ ↦ u i := by
      ext i j; fin_cases j; rfl
    have hdot1 : star u ⬝ᵥ u = 1 := by
      simpa [u, dotProduct, Matrix.mul_apply, conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hV1
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, star_zero, zero_dotProduct] at hdot1
      exact zero_ne_one hdot1
    have hdotA : star u ⬝ᵥ A *ᵥ u = α := by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hVA
      rw [hVeq, col_conjTranspose_mul_mul_col] at h00
      simpa using h00
    exact ⟨u, hu_ne, by rw [hdotA, hdot1, div_one]⟩
  · rintro ⟨u, hu_ne, hu_val⟩
    obtain ⟨x, hx1, hxdot⟩ := (mem_numericalRange_iff_exists_dotProduct).mp
      ((mem_numericalRange_iff_rayleighQuotient A α).mpr ⟨u, hu_ne, hu_val⟩)
    let V : Matrix n (Fin 1) ℂ := Matrix.of fun i _ ↦ x.ofLp i
    have hxx : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      rw [hsq, Complex.ofReal_one]
    refine ⟨V, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simpa [V, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hxx
    · ext i j; fin_cases i; fin_cases j
      simpa [V] using (col_conjTranspose_mul_mul_col A x.ofLp).trans hxdot

/-- The rotated Hermitian matrix $e^{i\theta} A + e^{-i\theta} A^*$ is Hermitian. -/
theorem isHermitian_exp_smul_add_conjTranspose {n : Type*} (A : Matrix n n ℂ)
    (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) • A +
      Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_conjTranspose]
  have h1 : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  have h2 : star (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    simpa using congrArg star h1.symm
  rw [h1, h2, add_comm]

/-- Li–Sze half-space inclusion for $\Lambda_k(A)$: every $\alpha \in \Lambda_k(A)$ ($k \ge 1$)
satisfies $\mathrm{Re}(e^{i\theta}\alpha + e^{-i\theta}\bar{\alpha}) \le \lambda_k(e^{i\theta} A +
e^{-i\theta} A^*)$. -/
theorem higherRankNumericalRange_subset_liSze_halfspace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {k : ℕ} (hk1 : 1 ≤ k) (hk : k - 1 < Fintype.card n) {α : ℂ}
    (hα : α ∈ higherRankNumericalRange k A) (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * α +
      Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤
      (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩ := by
  obtain ⟨V, hV1, hVA⟩ := (mem_higherRankNumericalRange_iff).mp hα
  let H := Complex.exp (Complex.I * (θ : ℂ)) • A +
    Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ
  have hH : H.IsHermitian := isHermitian_exp_smul_add_conjTranspose A θ
  have hT : H.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  let L : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ n := V.toEuclideanLin
  have hisom : ∀ x : EuclideanSpace ℂ (Fin k), ⟪L x, L x⟫_ℂ = ⟪x, x⟫_ℂ := fun x ↦ by
    rw [inner_toEuclideanLin_mul, hV1, Matrix.one_mulVec, dotProduct_star_self_eq_inner]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ⟪L x, L x⟫_ℂ = 0 := by rw [hx, inner_zero_left]
    rw [hisom] at h0
    exact inner_self_eq_zero.mp h0
  have hW_dim : Module.finrank ℂ (LinearMap.range L) = (k - 1) + 1 := by
    rw [← (LinearEquiv.ofInjective L hinj).finrank_eq, finrank_euclideanSpace_fin]
    omega
  obtain ⟨y, hyW, hy1, hyle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue
    finrank_euclideanSpace ⟨k - 1, hk⟩ (LinearMap.range L) hW_dim
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hyW
  have hx1 : ‖x‖ = 1 := by
    have hn : (‖L x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
      have h1 := hisom x
      rwa [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have hn' : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hn
    rw [hy1, one_pow] at hn'
    nlinarith [norm_nonneg x]
  have hxx : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    rw [hx1, RCLike.ofReal_one, one_pow, ← dotProduct_star_self_eq_inner] at h1
    exact h1
  have hVAV : Vᴴ * Aᴴ * V = star α • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    have hs := congrArg Matrix.conjTranspose hVA
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      conjTranspose_one] at hs
    rwa [← Matrix.mul_assoc] at hs
  have hVHV : Vᴴ * H * V =
      (Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α) •
        (1 : Matrix (Fin k) (Fin k) ℂ) := by
    simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hVA, hVAV,
      smul_smul, add_smul]
  have hquad : ⟪L x, H.toEuclideanLin (L x)⟫_ℂ =
      Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α := by
    rw [inner_toEuclideanLin_mul_self V H x x, hVHV, smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hxx, mul_one]
  have hyle' : RCLike.re ⟪L x, H.toEuclideanLin (L x)⟫_ℂ ≤ hH.eigenvalues₀ ⟨k - 1, hk⟩ := by
    rw [← hT (L x) (L x)]
    exact hyle
  rwa [hquad] at hyle'

end HigherRank

/-! ### 2-Normal Matrices and the Referee Example `A(b)` -/

section TwoNormal

/-- A square complex matrix $A$ is 2-normal if for some conjugate matrix $\bar{A}$,
$\det(p(A)) = \prod_{\lambda} p(\lambda) - \frac{t_1(A)}{4}\prod_{\chi} p(\chi)$ holds for all
$p, \theta \in \mathbb{R}$. -/
def IsTwoNormal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  ∃ Abar : Matrix n n ℂ, IsConjugateMatrix A Abar ∧
    ∀ p θ : ℝ,
      (pedalMatrix p θ A).det =
        (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
          (nonNormalityTrace 1 A Abar / 4) *
            ((secondaryPoly A Abar).roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod

theorem isTwoNormal_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsTwoNormal A =
      (∃ Abar : Matrix n n ℂ, IsConjugateMatrix A Abar ∧
        ∀ p θ : ℝ,
          (pedalMatrix p θ A).det =
            (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
              (nonNormalityTrace 1 A Abar / 4) *
                ((secondaryPoly A Abar).roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod) := by
  rfl

@[simp]
theorem isTwoNormal_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} :
    IsTwoNormal A ↔
      ∃ Abar : Matrix n n ℂ, IsConjugateMatrix A Abar ∧
        ∀ p θ : ℝ,
          (pedalMatrix p θ A).det =
            (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
              (nonNormalityTrace 1 A Abar / 4) *
                ((secondaryPoly A Abar).roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod := by
  rfl

/-- A square complex matrix $A$ is binormal if $A^* A$ and $A A^*$ commute. -/
def IsBinormal {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  Commute (Aᴴ * A) (A * Aᴴ)

theorem isBinormal_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    IsBinormal A = Commute (Aᴴ * A) (A * Aᴴ) := by
  rfl

@[simp]
theorem isBinormal_iff {n : Type*} [Fintype n] {A : Matrix n n ℂ} :
    IsBinormal A ↔ Commute (Aᴴ * A) (A * Aᴴ) := by
  rfl

/-- Every normal matrix (`IsStarNormal A`) is 2-normal, with $\bar{A} = A^*$ and $t_1(A) = 0$. -/
theorem isTwoNormal_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) [hA : IsStarNormal A] :
    IsTwoNormal A := by
  have hcomm : Commute Aᴴ A := star_comm_self' A
  refine ⟨Aᴴ, ?_, ?_⟩
  · refine (isConjugateMatrix_iff).mpr ⟨hcomm, fun v μ hv ↦ ?_⟩
    let B : Matrix n n ℂ := A - μ • (1 : Matrix n n ℂ)
    have hs : Bᴴ = Aᴴ - star μ • (1 : Matrix n n ℂ) := by
      simp [B, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    have hB_comm : Commute Bᴴ B := by
      rw [hs]
      exact (hcomm.sub_right ((Commute.one_right _).smul_right _)).sub_left
        ((Commute.one_left _).smul_left _)
    have hB_norm : IsStarNormal B := ⟨by simpa [star_eq_conjTranspose] using hB_comm⟩
    have hnorm_eq := (isStarNormal_iff_forall_norm_toEuclideanLin_eq B).mp hB_norm
      (WithLp.toLp 2 v)
    have hBv : B.toEuclideanLin (WithLp.toLp 2 v) = 0 := by
      apply WithLp.ofLp_injective 2
      change B *ᵥ v = 0
      rw [show B *ᵥ v = A *ᵥ v - μ • v by simp [B, sub_mulVec, smul_mulVec], hv, sub_self]
    rw [hBv, norm_zero] at hnorm_eq
    have hBstar_v : Bᴴ *ᵥ v = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp hnorm_eq.symm :
        Bᴴ.toEuclideanLin (WithLp.toLp 2 v) = 0)
    have hdiff : Bᴴ *ᵥ v = Aᴴ *ᵥ v - star μ • v := by
      simp [B, conjTranspose_sub, conjTranspose_smul, sub_mulVec, smul_mulVec]
    rw [hdiff] at hBstar_v
    exact sub_eq_zero.mp hBstar_v
  · intro p θ
    have ht1 : nonNormalityTrace 1 A Aᴴ = 0 := by
      rw [nonNormalityTrace_def, sub_self, Matrix.mul_zero, trace_zero]
    rw [ht1, zero_div, zero_mul, sub_zero]
    obtain ⟨U, hU, d, hAd⟩ :=
      (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hA
    have hUstar : star U * A * U = diagonal d := by
      rw [hAd]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU,
        Matrix.one_mul, Matrix.mul_one]
    have hdet : (pedalMatrix p θ A).det = ∏ i : n, (pedalCoord p θ (d i) : ℂ) := by
      rw [← det_pedalMatrix_conj_unitary hU p θ A, hUstar, pedalMatrix_diagonal, det_diagonal]
    have hchar : A.charpoly = (diagonal d).charpoly := by
      rw [← hUstar, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
    have hroots : A.charpoly.roots = Finset.univ.val.map d := by
      rw [hchar, charpoly_diagonal]
      have hprod : (∏ i : n, (X - C (d i))) =
          ((Finset.univ.val.map d).map fun z ↦ X - C z).prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
      rw [hprod, roots_multiset_prod_X_sub_C]
    rw [hdet, hroots, Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl

/-- The referee's $4 \times 4$ strictly upper-triangular Toeplitz matrix $A(b)$. -/
def refereeMatrix (b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, b, 1; 0, 0, 1, b; 0, 0, 0, 1; 0, 0, 0, 0]

theorem refereeMatrix_def (b : ℂ) :
    refereeMatrix b = !![0, 1, b, 1; 0, 0, 1, b; 0, 0, 0, 1; 0, 0, 0, 0] := by
  rfl

/-- Branch choice for $\sqrt{b^2 + \bar{b}^2 - 4} = \sqrt{2(\mathrm{Re}(b)^2 - \mathrm{Im}(b)^2
- 2)}$ used in the secondary roots of $A(b)$. -/
def refereeSqrtDisc (b : ℂ) : ℂ :=
  let Δ : ℝ := 2 * (b.re ^ 2 - b.im ^ 2 - 2)
  if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else (Real.sqrt (-Δ) : ℂ) * Complex.I

theorem refereeSqrtDisc_def (b : ℂ) :
    refereeSqrtDisc b =
      if 0 ≤ 2 * (b.re ^ 2 - b.im ^ 2 - 2) then
        (Real.sqrt (2 * (b.re ^ 2 - b.im ^ 2 - 2)) : ℂ)
      else
        (Real.sqrt (-(2 * (b.re ^ 2 - b.im ^ 2 - 2))) : ℂ) * Complex.I := by
  rfl

theorem refereeSqrtDisc_sq (b : ℂ) :
    refereeSqrtDisc b ^ 2 = b ^ 2 + (star b) ^ 2 - 4 := by
  have hΔ : ((2 * (b.re ^ 2 - b.im ^ 2 - 2) : ℝ) : ℂ) = b ^ 2 + (star b) ^ 2 - 4 := by
    apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat] <;>
      ring
  rw [← hΔ, refereeSqrtDisc_def]
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.I_sq]
    push_cast; ring

/-- First secondary root $\chi_+$ of `refereeMatrix b`. -/
def refereeSecondaryRootPos (b : ℂ) : ℂ :=
  (-(b + star b) + refereeSqrtDisc b) / (2 * (‖b‖ ^ 2 : ℂ) + 4)

theorem refereeSecondaryRootPos_def (b : ℂ) :
    refereeSecondaryRootPos b =
      (-(b + star b) + refereeSqrtDisc b) / (2 * (‖b‖ ^ 2 : ℂ) + 4) := by
  rfl

/-- Second secondary root $\chi_-$ of `refereeMatrix b`. -/
def refereeSecondaryRootNeg (b : ℂ) : ℂ :=
  (-(b + star b) - refereeSqrtDisc b) / (2 * (‖b‖ ^ 2 : ℂ) + 4)

theorem refereeSecondaryRootNeg_def (b : ℂ) :
    refereeSecondaryRootNeg b =
      (-(b + star b) - refereeSqrtDisc b) / (2 * (‖b‖ ^ 2 : ℂ) + 4) := by
  rfl

/-- Exact remainder coefficient $\gamma_2(b)$ for the determinant of $p(A(b))$, correcting the
piecewise formula when $\mathrm{Re}(b)^2 - \mathrm{Im}(b)^2 < 2$. -/
def refereeGamma₂ (b : ℂ) : ℝ :=
  if 2 ≤ b.re ^ 2 - b.im ^ 2 then
    4 - (2 * b.re) ^ 2 + ‖b‖ ^ 4
  else
    2 - (2 * b.re) ^ 2 + ‖b‖ ^ 4 + (6 * b.re ^ 2 - 2 * b.im ^ 2 - 4) / (2 + ‖b‖ ^ 2)

theorem refereeGamma₂_def (b : ℂ) :
    refereeGamma₂ b =
      if 2 ≤ b.re ^ 2 - b.im ^ 2 then
        4 - (2 * b.re) ^ 2 + ‖b‖ ^ 4
      else
        2 - (2 * b.re) ^ 2 + ‖b‖ ^ 4 + (6 * b.re ^ 2 - 2 * b.im ^ 2 - 4) / (2 + ‖b‖ ^ 2) := by
  rfl

private lemma refereeMatrix_isUpperTriangular (b : ℂ) :
    (refereeMatrix b).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [refereeMatrix_def]

private lemma refereeMatrix_pow_four (b : ℂ) : (refereeMatrix b) ^ 4 = 0 := by
  ext i j
  rw [pow_succ, pow_succ, pow_succ, pow_one]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, refereeMatrix_def]

/-- Zero is a valid conjugate matrix for `refereeMatrix b`. -/
theorem isConjugateMatrix_refereeMatrix_zero (b : ℂ) :
    IsConjugateMatrix (refereeMatrix b) 0 := by
  rw [isConjugateMatrix_iff]
  refine ⟨Commute.zero_left _, fun v μ hv ↦ ?_⟩
  rw [Matrix.zero_mulVec]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hpow : ∀ k : ℕ, (refereeMatrix b) ^ k *ᵥ v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, mul_comm (μ ^ k) μ,
            ← pow_succ']
    have h4 := hpow 4
    rw [refereeMatrix_pow_four, zero_mulVec] at h4
    have hμ4 : μ ^ 4 = 0 := by
      by_contra hne
      exact hv0 ((smul_eq_zero.mp h4.symm).resolve_left hne)
    have hμ : μ = 0 := eq_zero_of_pow_eq_zero hμ4
    simp [hμ]

private lemma norm_sq_eq_re_sq_add_im_sq (b : ℂ) : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma b_add_star_eq (b : ℂ) : b + star b = ((2 * b.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma b_mul_star_eq (b : ℂ) : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_eq_re_sq_add_im_sq]
  apply Complex.ext
  · simp [sq]
  · simp [sq]; ring

/-- $t_1(A(b)) = 2|b|^2 + 4$. -/
theorem nonNormalityTrace_refereeMatrix_zero (b : ℂ) :
    nonNormalityTrace 1 (refereeMatrix b) 0 = ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
  rw [nonNormalityTrace_def, pow_one, sub_zero]
  have htr : ∑ i : Fin 4, (refereeMatrix b * (refereeMatrix b)ᴴ) i i =
      2 * (b * star b) + 4 := by
    rw [Fin.sum_univ_four]
    simp [Matrix.mul_apply, Fin.sum_univ_four, refereeMatrix_def]
    ring
  change ∑ i : Fin 4, (refereeMatrix b * (refereeMatrix b)ᴴ) i i = _
  rw [htr, b_mul_star_eq]
  push_cast; ring

private lemma secondaryPoly_refereeMatrix_zero (b : ℂ) :
    secondaryPoly (refereeMatrix b) 0 =
      C ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) * X ^ 2 + C ((4 * b.re : ℝ) : ℂ) * X + 1 := by
  let P : Polynomial ℂ :=
    C ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) * X ^ 2 + C ((4 * b.re : ℝ) : ℂ) * X + 1
  have hS_eval (x : ℂ) (hx : x ≠ 0) :
      (secondaryPoly (refereeMatrix b) 0).eval x = P.eval x := by
    rw [eval_secondaryPoly, sub_zero]
    let M : Matrix (Fin 4) (Fin 4) ℂ := x • 1 - refereeMatrix b
    let N : Matrix (Fin 4) (Fin 4) ℂ :=
      !![x ^ 3, x ^ 2, b * x ^ 2 + x, x ^ 2 + 2 * b * x + 1;
         0, x ^ 3, x ^ 2, b * x ^ 2 + x;
         0, 0, x ^ 3, x ^ 2; 0, 0, 0, x ^ 3]
    have hMN : M * N = (x ^ 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, N, refereeMatrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hM_tri : M.BlockTriangular id := fun i j hij ↦ by
      change j < i at hij
      simp [M, hij.ne', refereeMatrix_isUpperTriangular b hij]
    have hdet : M.det = x ^ 4 := by
      rw [Matrix.det_of_isUpperTriangular hM_tri, Fin.prod_univ_four]
      simp [M, refereeMatrix_def]; ring
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdet]; simp [hx])
    have hadj : M.adjugate = N :=
      hunit.mul_left_cancel (by rw [Matrix.mul_adjugate, hdet, hMN])
    change ∑ i : Fin 4, (M.adjugate * (refereeMatrix b)ᴴ) i i = P.eval x
    have htr : ∑ i : Fin 4, (N * (refereeMatrix b)ᴴ) i i =
        (2 * (b * star b) + 4) * x ^ 2 + 2 * (b + star b) * x + 1 := by
      rw [Fin.sum_univ_four]
      simp [N, Matrix.mul_apply, Fin.sum_univ_four, refereeMatrix_def]
      ring
    rw [hadj, htr, b_mul_star_eq, b_add_star_eq]
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    push_cast; ring
  exact Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun x hx ↦
      hS_eval x (Set.mem_sdiff_singleton.mp hx).2)

/-- The roots of `secondaryPoly (refereeMatrix b) 0` are `{χ₊(b), χ₋(b)}`. -/
theorem roots_secondaryPoly_refereeMatrix_zero (b : ℂ) :
    (secondaryPoly (refereeMatrix b) 0).roots =
      {refereeSecondaryRootPos b, refereeSecondaryRootNeg b} := by
  have hden_pos : (0 : ℝ) < 2 * ‖b‖ ^ 2 + 4 := by positivity
  have hden_ne : ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hden_eq : (2 * (‖b‖ ^ 2 : ℂ) + 4 : ℂ) = ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hsum : refereeSecondaryRootPos b + refereeSecondaryRootNeg b =
      -((4 * b.re : ℝ) : ℂ) / ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
    rw [refereeSecondaryRootPos_def, refereeSecondaryRootNeg_def, hden_eq, b_add_star_eq]
    field_simp [hden_ne]
    push_cast; ring
  have hprod : refereeSecondaryRootPos b * refereeSecondaryRootNeg b =
      1 / ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
    rw [refereeSecondaryRootPos_def, refereeSecondaryRootNeg_def, hden_eq]
    have hnum : (-(b + star b) + refereeSqrtDisc b) * (-(b + star b) - refereeSqrtDisc b) =
        ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
      rw [show (-(b + star b) + refereeSqrtDisc b) * (-(b + star b) - refereeSqrtDisc b) =
          (b + star b) ^ 2 - refereeSqrtDisc b ^ 2 by ring, refereeSqrtDisc_sq,
        show (b + star b) ^ 2 - (b ^ 2 + (star b) ^ 2 - 4) = 2 * (b * star b) + 4 by ring,
        b_mul_star_eq]
      push_cast; ring
    field_simp [hden_ne]
    rw [hnum]
  have hfac : secondaryPoly (refereeMatrix b) 0 =
      C ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) *
        ((X - C (refereeSecondaryRootPos b)) * (X - C (refereeSecondaryRootNeg b))) := by
    rw [secondaryPoly_refereeMatrix_zero]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_one]
    have h1 : x ^ 2 - (refereeSecondaryRootPos b + refereeSecondaryRootNeg b) * x +
        refereeSecondaryRootPos b * refereeSecondaryRootNeg b =
        (x - refereeSecondaryRootPos b) * (x - refereeSecondaryRootNeg b) := by ring
    rw [← h1, hsum, hprod]
    field_simp [hden_ne]
    ring
  rw [hfac, roots_C_mul _ hden_ne,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma det_toeplitz_fin_four (p u u' b bs : ℂ) :
    (!![p, u, b * u, u; u', p, u, b * u;
       bs * u', u', p, u; u', bs * u', u', p] : Matrix (Fin 4) (Fin 4) ℂ).det =
      p ^ 4 - (2 * b * bs + 4) * (u * u') * p ^ 2 +
        2 * (b + bs) * (u * u') * (u + u') * p +
        (u * u') ^ 2 * (b ^ 2 * bs ^ 2 - b ^ 2 - bs ^ 2 - 2 * b * bs + 2) -
        (u * u') * (u ^ 2 + u' ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma det_pedalMatrix_refereeMatrix_poly (b : ℂ) (p θ : ℝ) :
    (pedalMatrix p θ (refereeMatrix b)).det =
      (p : ℂ) ^ 4 - ((2 * ‖b‖ ^ 2 + 4 : ℝ) / 4 : ℂ) * (p : ℂ) ^ 2 -
        (b.re : ℂ) * (p : ℂ) * (Real.sin θ : ℂ) +
        (((b.re ^ 4 + 2 * b.re ^ 2 * b.im ^ 2 - 4 * b.re ^ 2 + b.im ^ 4 : ℝ) / 16 : ℝ) : ℂ) +
        (((Real.cos θ) ^ 2 / 4 : ℝ) : ℂ) := by
  rw [pedalMatrix_eq_realPart_imagPart]
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  let u : ℂ := -(Complex.I * c + s) / 2
  let u' : ℂ := (Complex.I * c - s) / 2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcomb : c • imagPartMatrix (refereeMatrix b) - s • realPartMatrix (refereeMatrix b) =
      u • refereeMatrix b + u' • (refereeMatrix b)ᴴ := by
    rw [realPartMatrix_def, imagPartMatrix_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [u, u']
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hP : (p : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      c • imagPartMatrix (refereeMatrix b) - s • realPartMatrix (refereeMatrix b) =
      !![(p : ℂ), u, b * u, u; u', (p : ℂ), u, b * u;
         star b * u', u', (p : ℂ), u; u', star b * u', u', (p : ℂ)] := by
    have hmat : (p : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        u • refereeMatrix b + u' • (refereeMatrix b)ᴴ =
        !![(p : ℂ), u, u * b, u; u', (p : ℂ), u, u * b;
           u' * star b, u', (p : ℂ), u; u', u' * star b, u', (p : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [refereeMatrix_def]
    rw [add_sub_assoc, hcomb, ← add_assoc, hmat, mul_comm u b, mul_comm u' (star b)]
  have hu_prod : u * u' = 1 / 4 := by
    dsimp [u, u']
    rw [show (-(Complex.I * c + s) / 2) * ((Complex.I * c - s) / 2) =
        (s ^ 2 - Complex.I ^ 2 * c ^ 2) / 4 by ring, Complex.I_sq]
    linear_combination hcs / 4
  have hu_sum : u + u' = -s := by dsimp [u, u']; ring
  have hu_sq : u ^ 2 + u' ^ 2 = (1 - 2 * c ^ 2) / 2 := by
    dsimp [u, u']
    rw [show (-(Complex.I * c + s) / 2) ^ 2 + ((Complex.I * c - s) / 2) ^ 2 =
        (s ^ 2 + Complex.I ^ 2 * c ^ 2) / 2 by ring, Complex.I_sq]
    linear_combination hcs / 2
  have hb2_sum : b ^ 2 + (star b) ^ 2 = ((2 * (b.re ^ 2 - b.im ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq] <;> ring
  have hb_comb : b ^ 2 * (star b) ^ 2 - b ^ 2 - (star b) ^ 2 - 2 * b * star b + 2 =
      (((‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 - ((2 * (b.re ^ 2 - b.im ^ 2) : ℝ) : ℂ) -
        2 * ((‖b‖ ^ 2 : ℝ) : ℂ) + 2) := by
    have h1 : b ^ 2 * (star b) ^ 2 = (b * star b) ^ 2 := by ring
    rw [h1, b_mul_star_eq]
    linear_combination -hb2_sum - 2 * b_mul_star_eq b
  rw [hP, det_toeplitz_fin_four, hu_prod, hu_sum, hu_sq, hb_comb,
    show 2 * b * star b = 2 * (b * star b) by ring, b_add_star_eq, b_mul_star_eq,
    norm_sq_eq_re_sq_add_im_sq]
  dsimp only [c, s]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- Exact determinant formula for the referee matrix $A(b)$ across all $b \in \mathbb{C}$ and
$p, \theta \in \mathbb{R}$, with the corrected $+\gamma_2 / 16$ sign and piecewise $\gamma_2$. -/
theorem det_pedalMatrix_refereeMatrix (b : ℂ) (p θ : ℝ) :
    (pedalMatrix p θ (refereeMatrix b)).det =
      (p : ℂ) ^ 4 - ((2 * ‖b‖ ^ 2 + 4 : ℝ) / 4 : ℂ) *
          (pedalCoord p θ (refereeSecondaryRootPos b) : ℂ) *
          (pedalCoord p θ (refereeSecondaryRootNeg b) : ℂ) +
        (refereeGamma₂ b : ℂ) / 16 := by
  rw [det_pedalMatrix_refereeMatrix_poly]
  have hden_pos : (0 : ℝ) < 2 * ‖b‖ ^ 2 + 4 := by positivity
  have hden_ne : (2 * ‖b‖ ^ 2 + 4 : ℝ) ≠ 0 := hden_pos.ne'
  have hden2_ne : (2 + ‖b‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  have hnorm : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := norm_sq_eq_re_sq_add_im_sq b
  have hnorm4 : ‖b‖ ^ 4 = (b.re ^ 2 + b.im ^ 2) ^ 2 := by
    rw [show ‖b‖ ^ 4 = (‖b‖ ^ 2) ^ 2 by ring, hnorm]
  rw [refereeGamma₂_def, refereeSecondaryRootPos_def, refereeSecondaryRootNeg_def,
    refereeSqrtDisc_def, b_add_star_eq]
  have hden_c : (2 * (‖b‖ ^ 2 : ℂ) + 4 : ℂ) = ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hden_c]
  by_cases hcond : 2 ≤ b.re ^ 2 - b.im ^ 2
  · have hΔ : 0 ≤ 2 * (b.re ^ 2 - b.im ^ 2 - 2) := by linarith
    simp only [hcond, hΔ, ↓reduceIte]
    set sqd : ℝ := Real.sqrt (2 * (b.re ^ 2 - b.im ^ 2 - 2))
    have hsqd : sqd ^ 2 = 2 * (b.re ^ 2 - b.im ^ 2 - 2) := Real.sq_sqrt hΔ
    have hpos_real : (-(↑(2 * b.re) : ℂ) + (sqd : ℂ)) / ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) =
        (((-2 * b.re + sqd) / (2 * ‖b‖ ^ 2 + 4) : ℝ) : ℂ) := by push_cast; ring
    have hneg_real : (-(↑(2 * b.re) : ℂ) - (sqd : ℂ)) / ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) =
        (((-2 * b.re - sqd) / (2 * ‖b‖ ^ 2 + 4) : ℝ) : ℂ) := by push_cast; ring
    rw [hpos_real, hneg_real, pedalCoord_def, pedalCoord_def]
    simp only [Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat]
    refine congrArg Complex.ofReal ?_
    rw [hnorm, hnorm4]
    field_simp [hden_ne]
    ring_nf
    rw [hsqd, hcs]
    ring
  · have hΔ_neg : ¬ 0 ≤ 2 * (b.re ^ 2 - b.im ^ 2 - 2) := by linarith
    have hΔ_opp : 0 ≤ -(2 * (b.re ^ 2 - b.im ^ 2 - 2)) := by linarith
    simp only [hcond, hΔ_neg, ↓reduceIte]
    set sqd : ℝ := Real.sqrt (-(2 * (b.re ^ 2 - b.im ^ 2 - 2)))
    have hsqd : sqd ^ 2 = -(2 * (b.re ^ 2 - b.im ^ 2 - 2)) := Real.sq_sqrt hΔ_opp
    have hpos_c : (-(↑(2 * b.re) : ℂ) + (sqd : ℂ) * Complex.I) /
        ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) =
        ⟨-2 * b.re / (2 * ‖b‖ ^ 2 + 4), sqd / (2 * ‖b‖ ^ 2 + 4)⟩ := by
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp
      · rw [Complex.div_ofReal_im]; simp
    have hneg_c : (-(↑(2 * b.re) : ℂ) - (sqd : ℂ) * Complex.I) /
        ((2 * ‖b‖ ^ 2 + 4 : ℝ) : ℂ) =
        ⟨-2 * b.re / (2 * ‖b‖ ^ 2 + 4), -(sqd / (2 * ‖b‖ ^ 2 + 4))⟩ := by
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp
      · rw [Complex.div_ofReal_im]; simp; ring
    rw [hpos_c, hneg_c, pedalCoord_def, pedalCoord_def]
    dsimp only
    simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat]
    refine congrArg Complex.ofReal ?_
    rw [hnorm, hnorm4]
    field_simp [hden_ne, hden2_ne]
    ring_nf
    rw [hsqd, hcs]
    ring

private lemma refereeMatrix_isTwoNormal_of_gamma_eq_zero {b : ℂ} (hγ : refereeGamma₂ b = 0) :
    IsTwoNormal (refereeMatrix b) := by
  rw [isTwoNormal_iff]
  refine ⟨0, isConjugateMatrix_refereeMatrix_zero b, fun p θ ↦ ?_⟩
  have hchar : (refereeMatrix b).charpoly = X ^ 4 := by
    rw [charpoly_of_isUpperTriangular _ (refereeMatrix_isUpperTriangular b), Fin.prod_univ_four]
    simp [refereeMatrix_def]
    ring
  have hroots : (refereeMatrix b).charpoly.roots = {0, 0, 0, 0} := by
    rw [hchar, roots_X_pow]
    rfl
  have hleft : ((refereeMatrix b).charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod =
      (p : ℂ) ^ 4 := by
    rw [hroots]
    simp [pedalCoord_zero]
    ring
  have hsec : ((secondaryPoly (refereeMatrix b) 0).roots.map
      fun z ↦ (pedalCoord p θ z : ℂ)).prod =
      (pedalCoord p θ (refereeSecondaryRootPos b) : ℂ) *
        (pedalCoord p θ (refereeSecondaryRootNeg b) : ℂ) := by
    rw [roots_secondaryPoly_refereeMatrix_zero]
    simp
  rw [hleft, hsec, nonNormalityTrace_refereeMatrix_zero, det_pedalMatrix_refereeMatrix, hγ]
  simp
  ring

/-- The referee matrix $A(b)$ is never binormal for any $b \in \mathbb{C}$, because the
$(2, 0)$-entry of $[A(b)^* A(b), A(b) A(b)^*]$ has real part
$3\mathrm{Re}(b)^2 + \mathrm{Im}(b)^2 + 1 \ge 1$. -/
theorem not_isBinormal_refereeMatrix (b : ℂ) : ¬ IsBinormal (refereeMatrix b) := by
  rw [isBinormal_iff, commute_iff_eq]
  intro hcomm
  have h20 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ (M 2 0).re) hcomm
  have hlhs :
      (((refereeMatrix b)ᴴ * refereeMatrix b *
        (refereeMatrix b * (refereeMatrix b)ᴴ)) 2 0).re =
      3 * b.re ^ 2 + b.im ^ 2 + 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, refereeMatrix_def,
      of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three, star_zero, star_one]
    simp [sq]
    ring
  have hrhs :
      ((refereeMatrix b * (refereeMatrix b)ᴴ *
        ((refereeMatrix b)ᴴ * refereeMatrix b)) 2 0).re = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, refereeMatrix_def,
      of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three, star_zero, star_one]
    simp
  rw [hlhs, hrhs] at h20
  nlinarith [sq_nonneg b.re, sq_nonneg b.im]

/-- For $b = \sqrt{2}$, $A(\sqrt{2})$ is 2-normal and not binormal. -/
theorem refereeMatrix_sqrt_two_isTwoNormal_not_isBinormal :
    IsTwoNormal (refereeMatrix (Real.sqrt 2 : ℂ)) ∧
      ¬ IsBinormal (refereeMatrix (Real.sqrt 2 : ℂ)) := by
  refine ⟨refereeMatrix_isTwoNormal_of_gamma_eq_zero ?_, not_isBinormal_refereeMatrix _⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcond : 2 ≤ (Real.sqrt 2 : ℂ).re ^ 2 - (Real.sqrt 2 : ℂ).im ^ 2 := by
    simp only [Complex.ofReal_re, Complex.ofReal_im, hsq]; norm_num
  have hnorm : ‖(Real.sqrt 2 : ℂ)‖ ^ 4 = 4 := by
    rw [show (‖(Real.sqrt 2 : ℂ)‖ ^ 4 : ℝ) = (‖(Real.sqrt 2 : ℂ)‖ ^ 2) ^ 2 by ring,
      norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, hsq]; norm_num
  rw [refereeGamma₂_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  simp only [Complex.ofReal_re, mul_pow, hsq, hnorm]
  norm_num

/-- For $b = 0$, $A(0)$ is also 2-normal and not binormal, showing that 2-normality of $A(b)$ is
not restricted to $b = \pm \sqrt{2}$. -/
theorem refereeMatrix_zero_isTwoNormal_not_isBinormal :
    IsTwoNormal (refereeMatrix 0) ∧ ¬ IsBinormal (refereeMatrix 0) := by
  refine ⟨refereeMatrix_isTwoNormal_of_gamma_eq_zero ?_, not_isBinormal_refereeMatrix _⟩
  rw [refereeGamma₂_def]
  norm_num

/-- Disproof of the source sign and $\gamma_2$ formula errors for Example $A(b)$:
1. At $b = 2$, $p = 0$, $\theta = 0$, $\det(p(A(2))) = 1 / 4$, refuting the source
   $-\gamma_2 / 16$ formula ($-1 / 4$).
2. At $b = 0$ and $b = 1 + i$ ($p = 0$, $\theta = 0$), the source expression
   $(4 - (b + \bar{b})^2 + |b|^4) / 16$ equals $4 / 16$, whereas the true remainder equals $0$
   (for $b = 0$, making $A(0)$ 2-normal despite $0 \ne \pm\sqrt{2}$) and $2 / 16$
   (for $b = 1 + i$). -/
theorem example_Ab_erratum_disproof :
    (let b : ℂ := 2
      let paperGamma : ℝ := 4 - (2 * b.re) ^ 2 + ‖b‖ ^ 4
      (pedalMatrix 0 0 (refereeMatrix b)).det ≠
        (0 : ℂ) ^ 4 - ((2 * ‖b‖ ^ 2 + 4 : ℝ) / 4 : ℂ) *
          (pedalCoord 0 0 (refereeSecondaryRootPos b) : ℂ) *
          (pedalCoord 0 0 (refereeSecondaryRootNeg b) : ℂ) -
        (paperGamma : ℂ) / 16) ∧
    (let b0 : ℂ := 0
      let paperGamma0 : ℝ := 4 - (2 * b0.re) ^ 2 + ‖b0‖ ^ 4
      (pedalMatrix 0 0 (refereeMatrix b0)).det -
          ((0 : ℂ) ^ 4 - ((2 * ‖b0‖ ^ 2 + 4 : ℝ) / 4 : ℂ) *
            (pedalCoord 0 0 (refereeSecondaryRootPos b0) : ℂ) *
            (pedalCoord 0 0 (refereeSecondaryRootNeg b0) : ℂ)) = 0 ∧
        paperGamma0 / 16 ≠ 0 ∧
        IsTwoNormal (refereeMatrix b0) ∧ b0 ≠ (Real.sqrt 2 : ℂ) ∧ b0 ≠ -(Real.sqrt 2 : ℂ)) ∧
    (let b1 : ℂ := 1 + Complex.I
      let paperGamma1 : ℝ := 4 - (2 * b1.re) ^ 2 + ‖b1‖ ^ 4
      (pedalMatrix 0 0 (refereeMatrix b1)).det -
          ((0 : ℂ) ^ 4 - ((2 * ‖b1‖ ^ 2 + 4 : ℝ) / 4 : ℂ) *
            (pedalCoord 0 0 (refereeSecondaryRootPos b1) : ℂ) *
            (pedalCoord 0 0 (refereeSecondaryRootNeg b1) : ℂ)) = (2 : ℂ) / 16 ∧
        (paperGamma1 : ℂ) / 16 = (4 : ℂ) / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hgam : refereeGamma₂ 2 = 4 := by
      rw [refereeGamma₂_def]
      have hc : (2 : ℝ) ≤ (2 : ℂ).re ^ 2 - (2 : ℂ).im ^ 2 := by norm_num
      simp only [hc, ↓reduceIte]; norm_num
    have hpg : (4 - (2 * (2 : ℂ).re) ^ 2 + ‖(2 : ℂ)‖ ^ 4 : ℝ) = 4 := by norm_num
    rw [det_pedalMatrix_refereeMatrix, hgam, hpg]
    intro h
    simp only [Complex.ofReal_ofNat, Complex.ofReal_zero] at h
    have h14 : (1 / 4 : ℂ) = -(1 / 4 : ℂ) := by linear_combination h
    norm_num at h14
  · dsimp only
    refine ⟨?_, by norm_num, refereeMatrix_zero_isTwoNormal_not_isBinormal.1, ?_, ?_⟩
    · have hgam : refereeGamma₂ 0 = 0 := by rw [refereeGamma₂_def]; norm_num
      rw [det_pedalMatrix_refereeMatrix, hgam]; simp
    · intro h; have hre := congrArg Complex.re h; simp at hre
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    · intro h; have hre := congrArg Complex.re h; simp at hre
  · dsimp only
    have hnorm : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [norm_sq_eq_re_sq_add_im_sq]; norm_num
    have hnorm4 : ‖(1 + Complex.I : ℂ)‖ ^ 4 = 4 := by
      rw [show (‖(1 + Complex.I : ℂ)‖ ^ 4 : ℝ) = (‖(1 + Complex.I : ℂ)‖ ^ 2) ^ 2 by ring,
        hnorm]; norm_num
    have hgam : refereeGamma₂ (1 + Complex.I) = 2 := by
      rw [refereeGamma₂_def]
      have hc : ¬ (2 : ℝ) ≤ (1 + Complex.I).re ^ 2 - (1 + Complex.I).im ^ 2 := by norm_num
      simp only [hc, ↓reduceIte, hnorm, hnorm4]; norm_num
    refine ⟨?_, by rw [hnorm4]; norm_num⟩
    rw [det_pedalMatrix_refereeMatrix, hgam]; norm_num

end TwoNormal

/-! ### Turán's Inequality and Disproof of the False Conjecture -/

section FalseConjecture

/-- **Turán's inequality** for split real polynomials: if `P : ℝ[X]` splits over `ℝ`, then
$P'(x)^2 - P(x) P''(x) \ge 0$ for every $x \in \mathbb{R}$. -/
theorem turan_ineq_of_splits (P : Polynomial ℝ) (hP : P.Splits) (x : ℝ) :
    0 ≤ P.derivative.eval x ^ 2 - P.eval x * P.derivative.derivative.eval x := by
  have hmul_lin (r : ℝ) (Q : Polynomial ℝ) :
      ((X - C r) * Q).derivative.eval x ^ 2 -
        ((X - C r) * Q).eval x * ((X - C r) * Q).derivative.derivative.eval x =
        Q.eval x ^ 2 + (x - r) ^ 2 *
          (Q.derivative.eval x ^ 2 - Q.eval x * Q.derivative.derivative.eval x) := by
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hprod_nonneg : ∀ m : Multiset ℝ,
      0 ≤ (m.map (X - C ·)).prod.derivative.eval x ^ 2 -
        (m.map (X - C ·)).prod.eval x *
          (m.map (X - C ·)).prod.derivative.derivative.eval x := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons r m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, hmul_lin]
        nlinarith [sq_nonneg ((m.map (X - C ·)).prod.eval x), sq_nonneg (x - r)]
  rw [hP.eq_prod_roots]
  have hc (c : ℝ) (Q : Polynomial ℝ) :
      (C c * Q).derivative.eval x ^ 2 -
        (C c * Q).eval x * (C c * Q).derivative.derivative.eval x =
        c ^ 2 * (Q.derivative.eval x ^ 2 - Q.eval x * Q.derivative.derivative.eval x) := by
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    ring
  rw [hc]
  exact mul_nonneg (sq_nonneg _) (hprod_nonneg P.roots)

/-- At $\theta = -\pi / 2$, the pedal matrix reduces to $pI + \mathrm{Re}(B)$. -/
theorem pedalMatrix_neg_pi_div_two {m : Type*} [DecidableEq m] (p : ℝ) (B : Matrix m m ℂ) :
    pedalMatrix p (-Real.pi / 2) B = (p : ℂ) • (1 : Matrix m m ℂ) + realPartMatrix B := by
  rw [pedalMatrix_eq_realPart_imagPart]
  have harg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [harg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [sub_neg_eq_add]

/-- At $\theta = -\pi / 2$, the pedal coordinate reduces to $p + \mathrm{Re}(a)$. -/
theorem pedalCoord_neg_pi_div_two (p : ℝ) (a : ℂ) :
    pedalCoord p (-Real.pi / 2) a = p + a.re := by
  rw [pedalCoord_def]
  have harg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [harg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Real-coefficient characteristic polynomial of $-\mathrm{Re}(B)$ for any complex square matrix
$B$, built from the real eigenvalues of the Hermitian matrix $-\mathrm{Re}(B)$. -/
def hermitianNegRealPartCharpoly {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) : Polynomial ℝ :=
  ∏ i : m, (X - C ((isHermitian_realPartMatrix B).neg.eigenvalues i))

theorem hermitianNegRealPartCharpoly_def {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) :
    hermitianNegRealPartCharpoly B =
      ∏ i : m, (X - C ((isHermitian_realPartMatrix B).neg.eigenvalues i)) := by
  rfl

private lemma hermitianNegRealPartCharpoly_splits {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) : (hermitianNegRealPartCharpoly B).Splits :=
  Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _

private lemma hermitianNegRealPartCharpoly_monic {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) : (hermitianNegRealPartCharpoly B).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private lemma hermitianNegRealPartCharpoly_natDegree {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) : (hermitianNegRealPartCharpoly B).natDegree = Fintype.card m := by
  rw [hermitianNegRealPartCharpoly, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

private lemma ringHom_eval_polynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Polynomial R) (x : R) :
    (P.map f).eval (f x) = f (P.eval x) := by
  rw [Polynomial.eval_map, ← Polynomial.eval₂_id (p := P) (x := x), Polynomial.hom_eval₂]; rfl

private lemma ofReal_eval_polynomial (P : Polynomial ℝ) (p : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (p : ℂ) = ((P.eval p : ℝ) : ℂ) :=
  ringHom_eval_polynomial (algebraMap ℝ ℂ) P p

private lemma rat_eval_polynomial (Q : Polynomial ℚ) (q : ℚ) :
    (Q.map (algebraMap ℚ ℝ)).eval (q : ℝ) = ((Q.eval q : ℚ) : ℝ) :=
  ringHom_eval_polynomial (algebraMap ℚ ℝ) Q q

private lemma det_pedalMatrix_neg_pi_div_two_eq {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) (p : ℝ) :
    (pedalMatrix p (-Real.pi / 2) B).det =
      (((hermitianNegRealPartCharpoly B).eval p : ℝ) : ℂ) := by
  rw [pedalMatrix_neg_pi_div_two]
  have hH : (-realPartMatrix B).IsHermitian := (isHermitian_realPartMatrix B).neg
  have hmat : (p : ℂ) • (1 : Matrix m m ℂ) + realPartMatrix B =
      Matrix.scalar m (p : ℂ) - (-realPartMatrix B) := by
    rw [sub_neg_eq_add, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [hmat, ← Matrix.eval_charpoly (-realPartMatrix B) (p : ℂ)]
  have hcp : (-realPartMatrix B).charpoly =
      (hermitianNegRealPartCharpoly B).map (algebraMap ℝ ℂ) := by
    rw [hH.charpoly_eq, hermitianNegRealPartCharpoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hcp, ofReal_eval_polynomial]

/-- The explicit $7 \times 7$ upper-triangular rational counterexample matrix from Section 5 of
Blaschke (`arXiv:2410.03744v1`). -/
def falseConjecture7Matrix : Matrix (Fin 7) (Fin 7) ℂ :=
  !![ -27/10 + 46/15 * I, 14/15 + 89/30 * I, -67/30 + 27/10 * I, 23/30 + 17/30 * I,
      13/5 + 5/6 * I, -5/6 + 19/30 * I, -17/30 - 17/6 * I;
    0, -9/5 - 17/6 * I, 7/6 - 43/30 * I, -23/15 + 29/15 * I,
      2/3 + 34/15 * I, 17/10 - 3/2 * I, -2 + 83/30 * I;
    0, 0, 8/5 + 19/10 * I, 16/15 - 19/30 * I,
      13/30 - 17/6 * I, -37/15 + 5/2 * I, 13/15 - 79/30 * I;
    0, 0, 0, -7/6 - 12/5 * I,
      13/10 - 9/5 * I, 2/3 + 47/30 * I, 8/3 - 1/6 * I;
    0, 0, 0, 0,
      7/6 - 1/3 * I, 27/10 + 3/2 * I, 3/10 + 3/10 * I;
    0, 0, 0, 0, 0,
      -29/30 - 79/30 * I, -23/15 - 41/30 * I;
    0, 0, 0, 0, 0, 0,
      -1/15 + 3 * I ]

theorem falseConjecture7Matrix_def :
    falseConjecture7Matrix =
      !![ -27/10 + 46/15 * I, 14/15 + 89/30 * I, -67/30 + 27/10 * I, 23/30 + 17/30 * I,
          13/5 + 5/6 * I, -5/6 + 19/30 * I, -17/30 - 17/6 * I;
        0, -9/5 - 17/6 * I, 7/6 - 43/30 * I, -23/15 + 29/15 * I,
          2/3 + 34/15 * I, 17/10 - 3/2 * I, -2 + 83/30 * I;
        0, 0, 8/5 + 19/10 * I, 16/15 - 19/30 * I,
          13/30 - 17/6 * I, -37/15 + 5/2 * I, 13/15 - 79/30 * I;
        0, 0, 0, -7/6 - 12/5 * I,
          13/10 - 9/5 * I, 2/3 + 47/30 * I, 8/3 - 1/6 * I;
        0, 0, 0, 0,
          7/6 - 1/3 * I, 27/10 + 3/2 * I, 3/10 + 3/10 * I;
        0, 0, 0, 0, 0,
          -29/30 - 79/30 * I, -23/15 - 41/30 * I;
        0, 0, 0, 0, 0, 0,
          -1/15 + 3 * I ] := by
  rfl

private lemma falseConjecture7Matrix_isUpperTriangular :
    falseConjecture7Matrix.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [falseConjecture7Matrix_def]

private def falseConjecture7Scaled : Matrix (Fin 7) (Fin 7) GaussianInt :=
  !![ ⟨-81, 92⟩, ⟨28, 89⟩, ⟨-67, 81⟩, ⟨23, 17⟩, ⟨78, 25⟩, ⟨-25, 19⟩, ⟨-17, -85⟩;
    0, ⟨-54, -85⟩, ⟨35, -43⟩, ⟨-46, 58⟩, ⟨20, 68⟩, ⟨51, -45⟩, ⟨-60, 83⟩;
    0, 0, ⟨48, 57⟩, ⟨32, -19⟩, ⟨13, -85⟩, ⟨-74, 75⟩, ⟨26, -79⟩;
    0, 0, 0, ⟨-35, -72⟩, ⟨39, -54⟩, ⟨20, 47⟩, ⟨80, -5⟩;
    0, 0, 0, 0, ⟨35, -10⟩, ⟨81, 45⟩, ⟨9, 9⟩;
    0, 0, 0, 0, 0, ⟨-29, -79⟩, ⟨-46, -41⟩;
    0, 0, 0, 0, 0, 0, ⟨-2, 90⟩ ]

private lemma falseConjecture7Scaled_map :
    falseConjecture7Scaled.map GaussianInt.toComplex = (30 : ℂ) • falseConjecture7Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [falseConjecture7Scaled, falseConjecture7Matrix_def, GaussianInt.toComplex_def'] <;>
    ring

private def falseConjecture7HermInt : Matrix (Fin 7) (Fin 7) GaussianInt :=
  -(falseConjecture7Scaled + falseConjecture7Scaledᴴ)

private lemma falseConjecture7HermInt_map :
    falseConjecture7HermInt.map GaussianInt.toComplex =
      (60 : ℂ) • (-realPartMatrix falseConjecture7Matrix) := by
  have hstar : (falseConjecture7Scaledᴴ).map GaussianInt.toComplex =
      ((30 : ℂ) • falseConjecture7Matrix)ᴴ := by
    rw [← falseConjecture7Scaled_map]
    ext i j; simp [Matrix.conjTranspose_apply, GaussianInt.toComplex_star]
  ext i j
  have h1 := congrArg (fun M ↦ M i j) falseConjecture7Scaled_map
  have h2 := congrArg (fun M ↦ M i j) hstar
  simp only [falseConjecture7HermInt, Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply,
    GaussianInt.toComplex.map_neg, GaussianInt.toComplex.map_add, realPartMatrix_def,
    Matrix.smul_apply, conjTranspose_smul, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2, show star (30 : ℂ) = 30 by simp]
  ring

/-- `falseConjecture7Matrix` admits a conjugate matrix $\bar{A}$ (built by Lagrange interpolation
over its 7 distinct diagonal eigenvalues). -/
theorem exists_isConjugateMatrix_falseConjecture7Matrix :
    ∃ Abar : Matrix (Fin 7) (Fin 7) ℂ, IsConjugateMatrix falseConjecture7Matrix Abar := by
  let A := falseConjecture7Matrix
  let d : Fin 7 → ℂ := fun i ↦ A i i
  have hd_inj : Function.Injective d := fun i j hij ↦ by
    have hdiag_inj : ∀ a b : Fin 7, falseConjecture7Scaled a a = falseConjecture7Scaled b b →
        a = b := by decide
    refine hdiag_inj i j (GaussianInt.toComplex_inj.mp ?_)
    have h1 : GaussianInt.toComplex (falseConjecture7Scaled i i) = (30 : ℂ) * d i := by
      simpa [Matrix.map_apply, d, A] using congrArg (fun M ↦ M i i) falseConjecture7Scaled_map
    have h2 : GaussianInt.toComplex (falseConjecture7Scaled j j) = (30 : ℂ) * d j := by
      simpa [Matrix.map_apply, d, A] using congrArg (fun M ↦ M j j) falseConjecture7Scaled_map
    rw [h1, h2, hij]
  let q : Polynomial ℂ := Lagrange.interpolate Finset.univ d (fun i ↦ star (d i))
  refine ⟨Polynomial.aeval A q, (isConjugateMatrix_iff).mpr ⟨?_, ?_⟩⟩
  · rw [commute_iff_eq]
    simpa only [map_mul, Polynomial.aeval_X] using
      congrArg (Polynomial.aeval A) (mul_comm q X)
  · intro v μ hv
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = μ ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, mul_comm,
              ← pow_succ']
      have haeval_mulVec : ∀ p : Polynomial ℂ, (Polynomial.aeval A p) *ᵥ v = p.eval μ • v := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
            simp only [map_add, Matrix.add_mulVec, eval_add, add_smul, ih₁, ih₂]
        | monomial k c =>
            rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
              Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mulVec, hpow k, smul_smul, eval_mul, eval_C, eval_pow, eval_X]
      have hchar0 : A.charpoly.eval μ = 0 := by
        have hc : (A.charpoly.eval μ) • v = 0 := by
          rw [← haeval_mulVec A.charpoly, Matrix.aeval_self_charpoly, Matrix.zero_mulVec]
        by_contra hne
        exact hv0 ((smul_eq_zero.mp hc).resolve_left hne)
      rw [charpoly_of_isUpperTriangular A falseConjecture7Matrix_isUpperTriangular] at hchar0
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
        true_and] at hchar0
      obtain ⟨i, hi⟩ := hchar0
      have hμ : μ = d i := sub_eq_zero.mp hi
      rw [haeval_mulVec q, hμ]
      have hq : q.eval (d i) = star (d i) :=
        Lagrange.eval_interpolate_at_node _ hd_inj.injOn (Finset.mem_univ i)
      rw [hq]

private def faddeevMat {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (m : ℕ) : Matrix ι ι R :=
  ∑ k ∈ Finset.range (m + 1), A.charpolyRev.coeff k • A ^ (m - k)

private lemma faddeevMat_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : faddeevMat A 0 = 1 := by
  simp [faddeevMat, Matrix.coeff_charpolyRev_zero]

private lemma faddeevMat_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (m : ℕ) :
    faddeevMat A (m + 1) = A * faddeevMat A m + A.charpolyRev.coeff (m + 1) • 1 := by
  rw [faddeevMat, Finset.sum_range_succ, Nat.sub_self, pow_zero, faddeevMat, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < m + 1 := Finset.mem_range.mp hk
  rw [Matrix.mul_smul, show m + 1 - k = (m - k) + 1 by omega, pow_succ']

private lemma mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMat
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (A : Matrix ι ι R) (m : ℕ) :
    ((m + 1 : ℕ) : R) * A.charpolyRev.coeff (m + 1) = -(A * faddeevMat A m).trace := by
  rw [Matrix.mul_coeff_charpolyRev_eq_neg_sum]
  congr 1
  rw [faddeevMat, Finset.mul_sum, Matrix.trace_sum,
    ← Finset.sum_range_reflect (fun k ↦ (A * (A.charpolyRev.coeff k • A ^ (m - k))).trace) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < m + 1 := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    show m - (m - j) = j by omega, ← pow_succ', show m + 1 - (j + 1) = m - j by omega]

private lemma faddeev_step_gauss {m m' : ℕ} (hm : m + 1 = m')
    {Fm : Matrix (Fin 7) (Fin 7) GaussianInt}
    (hFm : faddeevMat falseConjecture7HermInt m = Fm) (c_next : GaussianInt)
    (hm0 : (m' : GaussianInt) ≠ 0)
    (htr : -(falseConjecture7HermInt * Fm).trace = (m' : GaussianInt) * c_next) :
    falseConjecture7HermInt.charpolyRev.coeff m' = c_next ∧
      faddeevMat falseConjecture7HermInt m' =
        falseConjecture7HermInt * Fm + c_next • 1 := by
  subst hm
  have hc : falseConjecture7HermInt.charpolyRev.coeff (m + 1) = c_next := by
    apply mul_left_cancel₀ hm0
    rw [mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMat, hFm, htr]
  exact ⟨hc, by rw [faddeevMat_succ, hFm, hc]⟩

private lemma falseConjecture7HermInt_charpoly :
    falseConjecture7HermInt.charpoly =
      X ^ 7 + C (-236 : GaussianInt) * X ^ 6 + C (-119592 : GaussianInt) * X ^ 5 +
        C (22243388 : GaussianInt) * X ^ 4 + C (3593731688 : GaussianInt) * X ^ 3 +
        C (-557753687540 : GaussianInt) * X ^ 2 +
        C (-29388054084361 : GaussianInt) * X + C (3936434051801330 : GaussianInt) := by
  have s1 := faddeev_step_gauss (m := 0) (m' := 1) rfl
    (faddeevMat_zero falseConjecture7HermInt) (-236) (by decide) (by decide)
  have s2 := faddeev_step_gauss (m := 1) (m' := 2) rfl s1.2 (-119592) (by decide) (by decide)
  have s3 := faddeev_step_gauss (m := 2) (m' := 3) rfl s2.2 22243388 (by decide) (by decide)
  have s4 := faddeev_step_gauss (m := 3) (m' := 4) rfl s3.2 3593731688 (by decide) (by decide)
  have s5 := faddeev_step_gauss (m := 4) (m' := 5) rfl s4.2 (-557753687540) (by decide) (by decide)
  have s6 := faddeev_step_gauss (m := 5) (m' := 6) rfl
    s5.2 (-29388054084361) (by decide) (by decide)
  have s7 := faddeev_step_gauss (m := 6) (m' := 7) rfl
    s6.2 3936434051801330 (by decide) (by decide)
  have hcoeff (m : ℕ) (hm : m ≤ 7) :
      falseConjecture7HermInt.charpoly.coeff (7 - m) =
        falseConjecture7HermInt.charpolyRev.coeff m := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect,
      Polynomial.revAt_le (by simpa using hm), Fintype.card_fin]
  ext1
  ext1 k
  rcases lt_or_ge k 7 with hk | hk
  · interval_cases k
    · rw [show (0 : ℕ) = 7 - 7 from rfl, hcoeff 7 (by omega), s7.1]; simp [coeff_X_pow, coeff_C]
    · rw [show (1 : ℕ) = 7 - 6 from rfl, hcoeff 6 (by omega), s6.1]; simp [coeff_X_pow, coeff_C]
    · rw [show (2 : ℕ) = 7 - 5 from rfl, hcoeff 5 (by omega), s5.1]; simp [coeff_X_pow]
    · rw [show (3 : ℕ) = 7 - 4 from rfl, hcoeff 4 (by omega), s4.1]; simp [coeff_X_pow]
    · rw [show (4 : ℕ) = 7 - 3 from rfl, hcoeff 3 (by omega), s3.1]; simp [coeff_X_pow]
    · rw [show (5 : ℕ) = 7 - 2 from rfl, hcoeff 2 (by omega), s2.1]; simp [coeff_X_pow]
    · rw [show (6 : ℕ) = 7 - 1 from rfl, hcoeff 1 (by omega), s1.1]; simp [coeff_X_pow]
  · rcases eq_or_lt_of_le hk with rfl | hgt
    · have hmon : falseConjecture7HermInt.charpoly.coeff
          falseConjecture7HermInt.charpoly.natDegree = 1 :=
        (Matrix.charpoly_monic falseConjecture7HermInt).leadingCoeff
      rw [Matrix.charpoly_natDegree_eq_dim falseConjecture7HermInt, Fintype.card_fin] at hmon
      rw [hmon]
      simp [coeff_X_pow]
    · have h0 : falseConjecture7HermInt.charpoly.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Matrix.charpoly_natDegree_eq_dim falseConjecture7HermInt).symm ▸ hgt)
      rw [h0]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hgt)

/-- Exact rational polynomial $f(-\pi / 2)$ from Section 5 (`covalnumrange3rev.tex`, L2222–2225)
for `falseConjecture7Matrix`. -/
def falseConjecture7Poly : Polynomial ℚ :=
  C (-1629 / 50 : ℚ) * X ^ 5 + C (525707 / 6000 : ℚ) * X ^ 4 +
    C (154689277 / 540000 : ℚ) * X ^ 3 - C (136887958013 / 194400000 : ℚ) * X ^ 2 -
    C (29907897828361 / 46656000000 : ℚ) * X + C (393834343927013 / 279936000000 : ℚ)

theorem falseConjecture7Poly_def :
    falseConjecture7Poly =
      C (-1629 / 50 : ℚ) * X ^ 5 + C (525707 / 6000 : ℚ) * X ^ 4 +
        C (154689277 / 540000 : ℚ) * X ^ 3 - C (136887958013 / 194400000 : ℚ) * X ^ 2 -
        C (29907897828361 / 46656000000 : ℚ) * X + C (393834343927013 / 279936000000 : ℚ) := by
  rfl

private def falseConjecture7HermRatPoly : Polynomial ℚ :=
  X ^ 7 + C (-236 : ℚ) * X ^ 6 + C (-119592 : ℚ) * X ^ 5 +
    C (22243388 : ℚ) * X ^ 4 + C (3593731688 : ℚ) * X ^ 3 +
    C (-557753687540 : ℚ) * X ^ 2 +
    C (-29388054084361 : ℚ) * X + C (3936434051801330 : ℚ)

private def falseConjecture7DiagReRat : Fin 7 → ℚ :=
  ![-27/10, -9/5, 8/5, -7/6, 7/6, -29/30, -1/15]

private lemma falseConjecture7Poly_rat_identity :
    C (1 / 60 ^ 7 : ℚ) * (falseConjecture7HermRatPoly.comp (C 60 * X)) -
      ∏ j : Fin 7, (X + C (falseConjecture7DiagReRat j)) = falseConjecture7Poly := by
  apply Polynomial.funext
  intro x
  rw [falseConjecture7Poly_def, Fin.prod_univ_seven]
  simp [falseConjecture7HermRatPoly, falseConjecture7DiagReRat]
  ring

/-- At $\theta = -\pi / 2$, `(pedalMatrix p (-π / 2) A).det - ∏ j, p(A_{jj})` for
`A = falseConjecture7Matrix` evaluates to `falseConjecture7Poly` at `p`. -/
theorem det_pedalMatrix_falseConjecture7Matrix_neg_pi_div_two (p : ℝ) :
    (pedalMatrix p (-Real.pi / 2) falseConjecture7Matrix).det -
        ∏ j : Fin 7, (pedalCoord p (-Real.pi / 2) (falseConjecture7Matrix j j) : ℂ) =
      (((falseConjecture7Poly.map (algebraMap ℚ ℝ)).eval p : ℝ) : ℂ) := by
  have hdet1 : (pedalMatrix p (-Real.pi / 2) falseConjecture7Matrix).det =
      (1 / 60 ^ 7 : ℂ) *
        (falseConjecture7HermInt.charpoly.map GaussianInt.toComplex).eval (60 * (p : ℂ)) := by
    rw [pedalMatrix_neg_pi_div_two]
    have hmat : (p : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) + realPartMatrix falseConjecture7Matrix =
        (1 / 60 : ℂ) • (Matrix.scalar (Fin 7) (60 * (p : ℂ)) -
          falseConjecture7HermInt.map GaussianInt.toComplex) := by
      rw [falseConjecture7HermInt_map, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      ext i j
      by_cases h : i = j
      · simp [h]; ring
      · simp [h]
    rw [hmat, det_smul, Fintype.card_fin, ← Matrix.eval_charpoly, ← Matrix.charpoly_map]
    norm_num
  have hherm_eval :
      (falseConjecture7HermInt.charpoly.map GaussianInt.toComplex).eval (60 * (p : ℂ)) =
        (((falseConjecture7HermRatPoly.map (algebraMap ℚ ℝ)).eval (60 * p) : ℝ) : ℂ) := by
    rw [falseConjecture7HermInt_charpoly]
    dsimp only [falseConjecture7HermRatPoly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      eval_add, eval_mul, eval_pow, eval_X, map_neg, map_ofNat]
    norm_num
  have hdiag : (∏ j : Fin 7, (pedalCoord p (-Real.pi / 2) (falseConjecture7Matrix j j) : ℂ)) =
      ((((∏ j : Fin 7, (X + C (falseConjecture7DiagReRat j))).map
        (algebraMap ℚ ℝ)).eval p : ℝ) : ℂ) := by
    simp only [pedalCoord_neg_pi_div_two]
    rw [Fin.prod_univ_seven, Fin.prod_univ_seven]
    simp [falseConjecture7Matrix_def, falseConjecture7DiagReRat]
  rw [hdet1, hherm_eval, hdiag]
  have hid := congrArg (fun P : Polynomial ℚ ↦ (((P.map (algebraMap ℚ ℝ)).eval p : ℝ) : ℂ))
    falseConjecture7Poly_rat_identity
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
    Polynomial.map_X, eval_sub, eval_mul, eval_C, Polynomial.eval_comp, eval_X,
    Complex.ofReal_sub, Complex.ofReal_mul] at hid
  rw [← hid]
  norm_num

/-- At $x = -2$, Turán's quadratic expression $P'(-2)^2 - P(-2) P''(-2)$ for
`P = falseConjecture7Poly` is strictly negative. -/
theorem falseConjecture7Poly_turan_neg_two_lt_zero :
    falseConjecture7Poly.derivative.eval (-2) ^ 2 -
      falseConjecture7Poly.eval (-2) *
        falseConjecture7Poly.derivative.derivative.eval (-2) < 0 := by
  rw [falseConjecture7Poly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
    derivative_X, zero_mul, zero_add, add_zero, eval_add, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X]
  norm_num

private lemma falseConjecture7Matrix_counterexample_core :
    ¬ ∃ (B : Matrix (Fin 5) (Fin 5) ℂ) (c : ℂ),
      ∀ p : ℝ,
        (pedalMatrix p (-Real.pi / 2) falseConjecture7Matrix).det =
          (falseConjecture7Matrix.charpoly.roots.map
            fun z ↦ (pedalCoord p (-Real.pi / 2) z : ℂ)).prod -
            (c / 4) * (pedalMatrix p (-Real.pi / 2) B).det := by
  rintro ⟨B, c, hB⟩
  have hroots : falseConjecture7Matrix.charpoly.roots =
      Finset.univ.val.map fun j : Fin 7 ↦ falseConjecture7Matrix j j := by
    rw [charpoly_of_isUpperTriangular _ falseConjecture7Matrix_isUpperTriangular]
    have hprod : (∏ i : Fin 7, (X - C (falseConjecture7Matrix i i))) =
        ((Finset.univ.val.map fun i : Fin 7 ↦ falseConjecture7Matrix i i).map
          fun z ↦ X - C z).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hprod, roots_multiset_prod_X_sub_C]
  have hreal_eq : ∀ p : ℝ,
      (((falseConjecture7Poly.map (algebraMap ℚ ℝ)).eval p : ℝ) : ℂ) =
        -(c / 4) * (((hermitianNegRealPartCharpoly B).eval p : ℝ) : ℂ) := by
    intro p
    have hp := hB p
    rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod] at hp
    have hdiff := congrArg (fun w ↦ w - ∏ j : Fin 7,
      (pedalCoord p (-Real.pi / 2) (falseConjecture7Matrix j j) : ℂ)) hp
    rw [det_pedalMatrix_falseConjecture7Matrix_neg_pi_div_two,
      det_pedalMatrix_neg_pi_div_two_eq] at hdiff
    simpa [sub_eq_add_neg] using hdiff
  let P_ℝ : Polynomial ℝ := falseConjecture7Poly.map (algebraMap ℚ ℝ)
  let Q_ℝ : Polynomial ℝ := hermitianNegRealPartCharpoly B
  have hpoly_ℂ : P_ℝ.map (algebraMap ℝ ℂ) = -(C (c / 4)) * Q_ℝ.map (algebraMap ℝ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite (Set.range ((↑) : ℝ → ℂ)) :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    refine hinf.mono ?_
    rintro z ⟨p, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_mul, eval_neg, eval_C]
    rw [ofReal_eval_polynomial, ofReal_eval_polynomial]
    exact hreal_eq p
  have hQ5 : Q_ℝ.coeff 5 = 1 := by
    have hdeg : Q_ℝ.natDegree = 5 := by
      simpa using hermitianNegRealPartCharpoly_natDegree B
    rw [← hdeg]
    exact (hermitianNegRealPartCharpoly_monic B).leadingCoeff
  have hP5 : P_ℝ.coeff 5 = (-1629 / 50 : ℝ) := by
    simp [P_ℝ, falseConjecture7Poly_def, coeff_C_mul, coeff_X_pow]
  have hc_val : c / 4 = -((-1629 / 50 : ℝ) : ℂ) := by
    have h5 := congrArg (fun R : Polynomial ℂ ↦ R.coeff 5) hpoly_ℂ
    rw [neg_mul, coeff_neg, coeff_C_mul] at h5
    have h5P : (P_ℝ.map (algebraMap ℝ ℂ)).coeff 5 = ((-1629 / 50 : ℝ) : ℂ) := by
      rw [coeff_map]
      change ((P_ℝ.coeff 5 : ℝ) : ℂ) = _
      rw [hP5]
    have h5Q : (Q_ℝ.map (algebraMap ℝ ℂ)).coeff 5 = 1 := by
      rw [coeff_map]
      change ((Q_ℝ.coeff 5 : ℝ) : ℂ) = _
      rw [hQ5, Complex.ofReal_one]
    rw [h5P, h5Q, mul_one] at h5
    exact neg_eq_iff_eq_neg.mp h5.symm
  have hpoly_ℝ : P_ℝ = C (-1629 / 50 : ℝ) * Q_ℝ := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [hpoly_ℂ, hc_val, neg_mul, Polynomial.map_mul, Polynomial.map_C]
    simp
  have hP_splits : P_ℝ.Splits := by
    rw [hpoly_ℝ]
    exact (hermitianNegRealPartCharpoly_splits B).C_mul (-1629 / 50)
  have hturan := turan_ineq_of_splits P_ℝ hP_splits (-2)
  have hlt : P_ℝ.derivative.eval (-2) ^ 2 -
      P_ℝ.eval (-2) * P_ℝ.derivative.derivative.eval (-2) < 0 := by
    have h2 : (-2 : ℝ) = ((-2 : ℚ) : ℝ) := by norm_num
    rw [h2]
    simp only [P_ℝ, Polynomial.derivative_map, rat_eval_polynomial]
    exact_mod_cast falseConjecture7Poly_turan_neg_two_lt_zero
  linarith

/-- **Disproof of the false conjecture** (`covalnumrange3rev.tex`,
L2166–2228): it is false that every $n \times n$ matrix ($n \ge 2$) admits an
$(n - 2) \times (n - 2)$ matrix $B$ satisfying
$\det(p(A)) = \prod_{\lambda} p(\lambda) - \frac{t_1(A)}{4}\det(p(B))$ for all conjugate
matrices $\bar{A}$ and all $p, \theta \in \mathbb{R}$. -/
theorem falseConjecture_disproof :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℂ),
      ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ,
        ∀ Abar : Matrix (Fin n) (Fin n) ℂ, IsConjugateMatrix A Abar →
          ∀ p θ : ℝ,
            (pedalMatrix p θ A).det =
              (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
                (nonNormalityTrace 1 A Abar / 4) * (pedalMatrix p θ B).det := by
  intro hall
  obtain ⟨B, hB⟩ := hall 7 (by norm_num) falseConjecture7Matrix
  obtain ⟨Abar, hAbar⟩ := exists_isConjugateMatrix_falseConjecture7Matrix
  exact falseConjecture7Matrix_counterexample_core
    ⟨B, nonNormalityTrace 1 falseConjecture7Matrix Abar, fun p ↦ hB Abar hAbar p (-Real.pi / 2)⟩

/-- Strong disproof on `falseConjecture7Matrix`: there does not even exist a single pair
`(B, Abar)` with `IsConjugateMatrix falseConjecture7Matrix Abar` satisfying the conjectured
determinant identity. -/
theorem falseConjecture_disproof_exists :
    ¬ ∃ (B : Matrix (Fin 5) (Fin 5) ℂ) (Abar : Matrix (Fin 7) (Fin 7) ℂ),
      IsConjugateMatrix falseConjecture7Matrix Abar ∧
        ∀ p θ : ℝ,
          (pedalMatrix p θ falseConjecture7Matrix).det =
            (falseConjecture7Matrix.charpoly.roots.map
              fun z ↦ (pedalCoord p θ z : ℂ)).prod -
              (nonNormalityTrace 1 falseConjecture7Matrix Abar / 4) *
                (pedalMatrix p θ B).det := by
  rintro ⟨B, Abar, _, hB⟩
  exact falseConjecture7Matrix_counterexample_core
    ⟨B, nonNormalityTrace 1 falseConjecture7Matrix Abar, fun p ↦ hB p (-Real.pi / 2)⟩

end FalseConjecture

end Papers.arxiv_2410_03744
