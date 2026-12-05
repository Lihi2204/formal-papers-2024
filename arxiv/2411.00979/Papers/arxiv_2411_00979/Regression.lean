module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2411_00979.SamplingAndVR

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Max

/-!
# Box-Constrained `ℓ_∞` Regression and Least Absolute Deviation (`arXiv:2411.00979`)

Formalizes Sections 4.3 and 4.4 of compiled `arXiv:2411.00979v1` under standard Lean axioms:
1. **Box-constrained `ℓ_∞` regression & box–simplex games (Section 4.3)**: discrepancy witnesses
   (`exists_boxSimplex_ne_linftyReg`, `exists_argmax_without_abs_gap_lt`,
   `exists_boxReg_literal_decomp_sum_ne`, `exists_boxRegBall_half_norm_counterexample`),
   Formulation A on `[-1, 1]^d × Δ^n` (`boxSimplexDom`, `boxRegDecomp`, `boxSimplexPrimalNorm`,
   `boxSimplexDualNorm`, `boxSimplexPot`, `‖σ‖_{2/5}`), and Formulation B on `[-1, 1]^d × B_1^n`
   (`boxRegBallDom`, `ℓ_∞` gap bridge, dimension-free Euclidean-dual Bregman bound `5 / 2`,
   `‖τ‖_{2/5}` and `√d ‖τ‖_{1/2}` bounds).
2. **Least absolute deviation (Section 4.4)**: saddle operator `ladOp` on `ℝ^d × [-1, 1]^n`
   (`ladDom`), `ℓ_1` gap bridge and `‖z_* - z_0‖_2^2 + n` identity, discrepancy witness
   `exists_lad_literal_decomp_sum_ne`, and repaired `nnz(A)` sparse decomposition `ladSummand`
   with component Lipschitz constants `|A_{ij}|` and `Lpq ≤ 4 ‖vec(A)‖_{1/2}` under `impProbQ`.

## Main declarations

- Section 4.3 core & discrepancy witnesses: `boxRegPrimal`, `boxRegDual`, `boxRegPair`,
  `boxSimplexDom`, `boxRegBallDom`, `boxRegOp`, `boxRegDecomp`, `isFiniteSumDecomp_boxRegDecomp`,
  `exists_boxSimplex_ne_linftyReg`, `exists_argmax_without_abs_gap_lt`,
  `exists_boxReg_literal_decomp_sum_ne`, `exists_boxRegBall_half_norm_counterexample`.
- Section 4.3 Formulations A & B: `boxSimplexPrimalNorm`, `boxSimplexDualNorm`,
  `isDualNormPair_boxSimplexNorm`, `boxSimplexPot`, `isStronglyConvexWrt_boxSimplexPot`,
  `bregmanDivergence_boxSimplexPot_le`, `boxRegColInfty`, `boxRegProb25`,
  `isLpqBound_and_Lpq_le_boxSimplex_r25`, `boxReg_linfty_gap_le_gmviGap`,
  `boxRegEuclidPrimalNorm`, `boxRegEuclidDualNorm`, `isDualNormPair_boxRegEuclidNorm`,
  `boxRegEuclidPot`, `bregmanDivergence_boxRegEuclidPot_eq_and_le`, `boxRegColL2`,
  `isLpqBound_and_Lpq_le_boxRegBall_r25`, `isLpqBound_and_Lpq_le_boxRegBall_half`.
- Section 4.4 LAD: `ladPrimal`, `ladDual`, `ladPair`, `ladDom`, `ladOp`, `ladSignDual`,
  `lad_l1_gap_le_gmviGap_and_dist_sq`, `exists_lad_literal_decomp_sum_ne`, `ladRowNnz`,
  `ladSupport`, `ladSummand`, `isFiniteSumDecomp_ladSummand`, `isCompLipschitz_ladSummand`,
  `isLpqBound_and_Lpq_le_ladSummand_impProbQ`, `exists_boxReg_and_lad_nonuniform_witness`.

## Source correspondence

Read against `main.tex` (lines 813–921, `arXiv:2411.00979v1`;
`\eqref{eq:infty-reg}`, `\eqref{eq:box-simplex}`, `\eqref{eq:sum-decomp-dense-sparse}`,
`\eqref{eq:box-simplex-arithmetic-complexity}`,
`\eqref{eq:least-abs-dev}`, `\eqref{eq:least-abs-dev-min-max}`).

## Formalization notes

In `arXiv:2411.00979v1`:
1. `main.tex:824, 871`: `\eqref{eq:box-simplex}` maximizes over `Δ^n` instead of `B_1^n`,
   mismatching `\eqref{eq:infty-reg}` when `A z - b < 0` and making
   `sign((A z̄ - b)_{i_*}) e_{i_*}` and `y_0 = 0` infeasible; `L871` omits `|·|` in `argmax`.
2. `main.tex:829, 834`: `\eqref{eq:sum-decomp-dense-sparse}` indexes `j ∈ {1,...,n}` instead of
   `d` and uses `-(A_{:j} z_j - b)`, summing `-b` `d` times (`d⁻¹ • b` repairs).
3. `main.tex:871`: weighted primal `‖z‖_p` with Euclidean dual `‖y‖_2` pairs with column `ℓ_2`
   norms `τ_j = ‖A_{:j}‖_2` (`Lpq ≤ ‖τ‖_{2/5}` for `p_j ∝ τ_j^{2/5}`; `≤ √d ‖τ‖_{1/2}` for
   `√τ_j`, while literal `Lpq ≤ ‖σ‖_{1/2}` and `Lpq ≤ ‖τ‖_{1/2}` both fail via
   `exists_boxRegBall_half_norm_counterexample`).
4. `main.tex:889–893`: `F_{ij}` sums `b_i` `nnz(A_{i:})` times (`b_i / nnz(A_{i:})` repairs).
-/

public section

open Matrix ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2411_00979

section SumSpaceHelpers

private lemma inner_sum_euclidean {d n : ℕ} (u v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ⟪u, v⟫_ℝ = dotProduct (fun j ↦ u (.inl j)) (fun j ↦ v (.inl j)) +
      dotProduct (fun i ↦ u (.inr i)) (fun i ↦ v (.inr i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [star_trivial, dotProduct, mul_comm]

private lemma norm_sq_sum_euclidean {d n : ℕ} (u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ‖u‖ ^ 2 = (∑ j : Fin d, u (.inl j) ^ 2) + ∑ i : Fin n, u (.inr i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_dotProduct_le_l1_mul_linfty {n : ℕ} (y w : Fin n → ℝ) :
    |dotProduct y w| ≤ GameTheory.l1NormVec y * linftyNormVec w := by
  rw [dotProduct, GameTheory.l1NormVec_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_linftyNormVec w i) (abs_nonneg _)

private lemma abs_dotProduct_le_weighted_l2 {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    (z u : Fin d → ℝ) : |dotProduct z u| ≤
      Real.sqrt (∑ j, p j * z j ^ 2) * Real.sqrt (∑ j, (p j)⁻¹ * u j ^ 2) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (hp j).le) (sq_nonneg _)), sq_abs]
  have hrew : dotProduct z u = ∑ j, (Real.sqrt (p j) * z j) * (Real.sqrt (p j)⁻¹ * u j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr (hp j)).ne']
  have hl : ∑ j, (Real.sqrt (p j) * z j) ^ 2 = ∑ j, p j * z j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hp j).le]
  have hr : ∑ j, (Real.sqrt (p j)⁻¹ * u j) ^ 2 = ∑ j, (p j)⁻¹ * u j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hp j).le)]
  rw [hrew, ← hl, ← hr]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

private lemma hasFDerivAt_weighted_half_sq {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ k, w k * u k ^ 2)
      (∑ k, (w k * x₀ k) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k) x₀ := by
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ∑ k, w k * u k ^ 2)
      (∑ k, (w k * (2 * x₀ k)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k) x₀ :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      simpa [smul_smul, mul_assoc] using ((hasDerivAt_pow 2 (x₀ k)).comp_hasFDerivAt x₀
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).hasFDerivAt).const_mul (w k)
  convert hsum.const_mul (1 / 2 : ℝ) using 1; ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k) v = v k from rfl]; ring

private lemma bregmanDivergence_weighted_half_sq {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (x x₀ : EuclideanSpace ℝ ι) :
    bregmanDivergence (fun u : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ k, w k * u k ^ 2) x x₀ =
      (1 / 2 : ℝ) * ∑ k, w k * (x k - x₀ k) ^ 2 := by
  rw [(hasFDerivAt_weighted_half_sq w x₀).bregmanDivergence_eq x]
  have hlin : (∑ k, (w k * x₀ k) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k) (x - x₀) =
      ∑ k, w k * x₀ k * (x k - x₀ k) := by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hlin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma skew_affine_inner_zero {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    let F : EuclideanSpace ℝ (Fin d ⊕ Fin n) → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun u ↦
      WithLp.toLp 2 (Sum.elim (Aᵀ *ᵥ fun i ↦ u (.inr i)) (-(A *ᵥ (fun j ↦ u (.inl j)) - b)))
    ⟪F x - F x', x - x'⟫_ℝ = 0 := by
  intro F; rw [inner_sum_euclidean]
  have h1 : (fun j ↦ (F x - F x') (.inl j)) = Aᵀ *ᵥ fun i ↦ (x - x') (.inr i) := by
    ext j; simp only [F, PiLp.sub_apply, Sum.elim_inl, mulVec, dotProduct, Matrix.transpose_apply,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (fun i ↦ (F x - F x') (.inr i)) = -(A *ᵥ fun j ↦ (x - x') (.inl j)) := by
    ext i; simp only [F, PiLp.sub_apply, Sum.elim_inr, Pi.neg_apply, Pi.sub_apply, mulVec,
      dotProduct, Finset.sum_sub_distrib, mul_sub]; ring
  rw [h1, h2, neg_dotProduct, dotProduct_comm (Aᵀ *ᵥ _), Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, add_neg_cancel]

private lemma gmviGap_skew_affine {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    let F : EuclideanSpace ℝ (Fin d ⊕ Fin n) → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun w ↦
      WithLp.toLp 2 (Sum.elim (Aᵀ *ᵥ fun i ↦ w (.inr i)) (-(A *ᵥ (fun j ↦ w (.inl j)) - b)))
    gmviGap F 0 xBar u = dotProduct (A *ᵥ (fun j ↦ xBar (.inl j)) - b) (fun i ↦ u (.inr i)) -
      dotProduct (A *ᵥ (fun j ↦ u (.inl j)) - b) (fun i ↦ xBar (.inr i)) := by
  intro F
  rw [gmviGap_apply, Pi.zero_apply, Pi.zero_apply, sub_zero, add_zero, inner_sum_euclidean]
  have hl : dotProduct (Aᵀ *ᵥ fun i ↦ u (.inr i)) (fun j ↦ xBar (.inl j) - u (.inl j)) =
      dotProduct (A *ᵥ fun j ↦ xBar (.inl j)) (fun i ↦ u (.inr i)) -
      dotProduct (A *ᵥ fun j ↦ u (.inl j)) (fun i ↦ u (.inr i)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      show (fun j ↦ xBar (.inl j) - u (.inl j)) =
        (fun j ↦ xBar (.inl j)) - (fun j ↦ u (.inl j)) from rfl,
      Matrix.mulVec_sub, sub_dotProduct]
  have hr : dotProduct (-(A *ᵥ (fun j ↦ u (.inl j)) - b)) (fun i ↦ xBar (.inr i) - u (.inr i)) =
      -dotProduct (A *ᵥ fun j ↦ u (.inl j)) (fun i ↦ xBar (.inr i)) +
      dotProduct b (fun i ↦ xBar (.inr i)) +
      dotProduct (A *ᵥ fun j ↦ u (.inl j)) (fun i ↦ u (.inr i)) -
      dotProduct b (fun i ↦ u (.inr i)) := by
    rw [neg_dotProduct, show (fun i ↦ xBar (.inr i) - u (.inr i)) =
      (fun i ↦ xBar (.inr i)) - (fun i ↦ u (.inr i)) from rfl,
      dotProduct_sub, sub_dotProduct, sub_dotProduct]; ring
  have h1 : (fun j ↦ F u (.inl j)) = Aᵀ *ᵥ fun i ↦ u (.inr i) := rfl
  have h2 : (fun i ↦ F u (.inr i)) = -(A *ᵥ (fun j ↦ u (.inl j)) - b) := rfl
  rw [h1, h2]; simp only [PiLp.sub_apply]; rw [hl, hr, sub_dotProduct, sub_dotProduct]; ring

private lemma weighted_l2_smul {k : ℕ} (w : Fin k → ℝ) (c : ℝ) (z : Fin k → ℝ) :
    Real.sqrt (∑ j, w j * (c • z) j ^ 2) = |c| * Real.sqrt (∑ j, w j * z j ^ 2) := by
  have heq : ∑ j, w j * (c • z) j ^ 2 = |c| ^ 2 * ∑ j, w j * z j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private lemma weighted_l2_dual_att {d : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j) (z : Fin d → ℝ) :
    ∃ u : Fin d → ℝ, Real.sqrt (∑ j, (p j)⁻¹ * u j ^ 2) ≤ 1 ∧
      dotProduct z u = Real.sqrt (∑ j, p j * z j ^ 2) := by
  set A := ∑ j, p j * z j ^ 2; set R := Real.sqrt A
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _)
  rcases (Real.sqrt_nonneg A).eq_or_lt with hR0 | hR_pos
  · exact ⟨0, by simp, by simp [R, ← hR0]⟩
  · refine ⟨fun j ↦ p j * z j / R, ?_, ?_⟩
    · have hsum : ∑ j, (p j)⁻¹ * (p j * z j / R) ^ 2 = A / R ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(hp j).ne', hR_pos.ne']
      rw [hsum, Real.sq_sqrt hA, div_self (by nlinarith [Real.sq_sqrt hA]), Real.sqrt_one]
    · have hdot : dotProduct z (fun j ↦ p j * z j / R) = A / R := by
        rw [dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, ← Real.sq_sqrt hA, sq, mul_div_cancel_right₀ _ hR_pos.ne']

private lemma linftyNormVec_smul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) :
    linftyNormVec (c • w) = |c| * linftyNormVec w := by
  rw [linftyNormVec_def, linftyNormVec_def]; split_ifs with hne
  · refine le_antisymm (Finset.sup'_le hne _ fun i hi ↦ ?_) ?_
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |w k|) hi) (abs_nonneg c)
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |w i|) hne
      rw [le_antisymm (Finset.sup'_le hne _ hmax) (Finset.le_sup' (fun i ↦ |w i|) hi₀), ← abs_mul]
      exact Finset.le_sup' (fun i ↦ |(c • w) i|) hi₀
  · simp

private lemma isDualNormPair_weighted_prod {d n : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j)
    {p₂ q₂ : (Fin n → ℝ) → ℝ} (hp₂0 : ∀ y, 0 ≤ p₂ y) (hq₂0 : ∀ w, 0 ≤ q₂ w)
    (hp₂s : ∀ c y, p₂ (c • y) = |c| * p₂ y) (hq₂s : ∀ c w, q₂ (c • w) = |c| * q₂ w)
    (hh₂ : ∀ y w, dotProduct y w ≤ p₂ y * q₂ w)
    (ha₂ : ∀ y, ∃ w, q₂ w ≤ 1 ∧ dotProduct y w = p₂ y)
    (hb₂ : ∀ w, ∃ y, p₂ y ≤ 1 ∧ dotProduct y w = q₂ w) :
    TauCeti.IsDualNormPair
      (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
        Real.sqrt ((∑ j, p j * x (.inl j) ^ 2) + p₂ (fun i ↦ x (.inr i)) ^ 2))
      (fun v : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
        Real.sqrt ((∑ j, (p j)⁻¹ * v (.inl j) ^ 2) + q₂ (fun i ↦ v (.inr i)) ^ 2)) := by
  let p₁ : (Fin d → ℝ) → ℝ := fun z ↦ Real.sqrt (∑ j, p j * z j ^ 2)
  let q₁ : (Fin d → ℝ) → ℝ := fun u ↦ Real.sqrt (∑ j, (p j)⁻¹ * u j ^ 2)
  have hp₁s : ∀ c z, p₁ (c • z) = |c| * p₁ z := weighted_l2_smul p
  have hq₁s : ∀ c u, q₁ (c • u) = |c| * q₁ u := weighted_l2_smul fun j ↦ (p j)⁻¹
  have hh₁ : ∀ z u, dotProduct z u ≤ p₁ z * q₁ u := fun z u ↦
    (le_abs_self _).trans (abs_dotProduct_le_weighted_l2 hp z u)
  have hb₁ : ∀ u, ∃ z, p₁ z ≤ 1 ∧ dotProduct u z = q₁ u := fun u ↦ by
    obtain ⟨z, hz, h⟩ := weighted_l2_dual_att (fun j ↦ inv_pos.mpr (hp j)) u
    refine ⟨z, ?_, h⟩; dsimp only [p₁]; simp_rw [inv_inv] at hz; exact hz
  have hatt : ∀ (f₁ g₁ : (Fin d → ℝ) → ℝ) (f₂ g₂ : (Fin n → ℝ) → ℝ),
      (∀ z, 0 ≤ f₁ z) → (∀ y, 0 ≤ f₂ y) → (∀ u, 0 ≤ g₁ u) → (∀ w, 0 ≤ g₂ w) →
      (∀ c u, g₁ (c • u) = |c| * g₁ u) → (∀ c w, g₂ (c • w) = |c| * g₂ w) →
      (∀ z, ∃ u, g₁ u ≤ 1 ∧ dotProduct z u = f₁ z) →
      (∀ y, ∃ w, g₂ w ≤ 1 ∧ dotProduct y w = f₂ y) →
      ∀ x : EuclideanSpace ℝ (Fin d ⊕ Fin n), ∃ v : EuclideanSpace ℝ (Fin d ⊕ Fin n),
        Real.sqrt (g₁ (fun j ↦ v (.inl j)) ^ 2 + g₂ (fun i ↦ v (.inr i)) ^ 2) ≤ 1 ∧ ⟪x, v⟫_ℝ =
          Real.sqrt (f₁ (fun j ↦ x (.inl j)) ^ 2 + f₂ (fun i ↦ x (.inr i)) ^ 2) := by
    intro f₁ g₁ f₂ g₂ hf₁ hf₂ hg₁ hg₂ hgs₁ hgs₂ hat₁ hat₂ x
    set a := f₁ (fun j ↦ x (.inl j)); set b := f₂ (fun i ↦ x (.inr i))
    set R := Real.sqrt (a ^ 2 + b ^ 2)
    rcases (Real.sqrt_nonneg (a ^ 2 + b ^ 2)).eq_or_lt with hR0 | hR_pos
    · refine ⟨0, ?_, by simp [R, ← hR0]⟩
      change Real.sqrt (g₁ 0 ^ 2 + g₂ 0 ^ 2) ≤ 1
      have h1 : g₁ 0 = 0 := by simpa using hgs₁ 0 0
      have h2 : g₂ 0 = 0 := by simpa using hgs₂ 0 0
      rw [h1, h2]; norm_num
    · obtain ⟨u, hu_le, hu_eq⟩ := hat₁ (fun j ↦ x (.inl j))
      obtain ⟨w, hw_le, hw_eq⟩ := hat₂ (fun i ↦ x (.inr i))
      have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨WithLp.toLp 2 (Sum.elim ((a / R) • u) ((b / R) • w)), ?_, ?_⟩
      · change Real.sqrt (g₁ ((a / R) • u) ^ 2 + g₂ ((b / R) • w) ^ 2) ≤ 1
        rw [hgs₁, hgs₂, abs_of_nonneg (div_nonneg (hf₁ _) hR_pos.le),
          abs_of_nonneg (div_nonneg (hf₂ _) hR_pos.le), mul_pow, mul_pow]
        refine Real.sqrt_le_one.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (hg₁ u) hu_le : g₁ u ^ 2 ≤ 1)
          (sq_nonneg (a / R))
        have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (hg₂ w) hw_le : g₂ w ^ 2 ≤ 1)
          (sq_nonneg (b / R))
        have hsum : (a / R) ^ 2 + (b / R) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hR_pos.ne')]
        linarith
      · rw [inner_sum_euclidean]
        change dotProduct _ ((a / R) • u) + dotProduct _ ((b / R) • w) = R
        rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_eq, hw_eq]
        calc (a / R) * a + (b / R) * b = (a ^ 2 + b ^ 2) / R := by ring
          _ = R := by rw [← hsq, sq, mul_div_cancel_right₀ _ hR_pos.ne']
  have hsmul : ∀ {f₁ : (Fin d → ℝ) → ℝ} {f₂ : (Fin n → ℝ) → ℝ},
      (∀ c z, f₁ (c • z) = |c| * f₁ z) → (∀ c y, f₂ (c • y) = |c| * f₂ y) →
      ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)),
        Real.sqrt (f₁ (fun j ↦ (c • x) (.inl j)) ^ 2 + f₂ (fun i ↦ (c • x) (.inr i)) ^ 2) =
        |c| * Real.sqrt (f₁ (fun j ↦ x (.inl j)) ^ 2 + f₂ (fun i ↦ x (.inr i)) ^ 2) :=
    fun hs₁ hs₂ c x ↦ by
      rw [show (fun j ↦ (c • x) (.inl j)) = c • (fun j ↦ x (.inl j)) from rfl,
        show (fun i ↦ (c • x) (.inr i)) = c • (fun i ↦ x (.inr i)) from rfl, hs₁, hs₂,
        mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have hp₁sq (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
      p₁ (fun j ↦ x (.inl j)) ^ 2 = ∑ j, p j * x (.inl j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _))
  have hq₁sq (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
      q₁ (fun j ↦ v (.inl j)) ^ 2 = ∑ j, (p j)⁻¹ * v (.inl j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hp j).le) (sq_nonneg _))
  simp_rw [← hp₁sq, ← hq₁sq]
  refine TauCeti.IsDualNormPair.of_exists_dual_eq (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) (hsmul hp₁s hp₂s) (hsmul hq₁s hq₂s) (fun x v ↦ ?_)
    (hatt p₁ q₁ p₂ q₂ (fun _ ↦ Real.sqrt_nonneg _) hp₂0 (fun _ ↦ Real.sqrt_nonneg _) hq₂0
      hq₁s hq₂s (weighted_l2_dual_att hp) ha₂) (fun v ↦ ?_)
  · rw [inner_sum_euclidean, ← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (add_le_add (hh₁ _ _) (hh₂ _ _)).trans <| Real.le_sqrt_of_sq_le <| by
      nlinarith [sq_nonneg (p₁ (fun j ↦ x (.inl j)) * q₂ (fun i ↦ v (.inr i)) -
        p₂ (fun i ↦ x (.inr i)) * q₁ (fun j ↦ v (.inl j)))]
  · obtain ⟨x, hx, heq⟩ := hatt q₁ p₁ q₂ p₂ (fun _ ↦ Real.sqrt_nonneg _) hq₂0
      (fun _ ↦ Real.sqrt_nonneg _) hp₂0 hp₁s hp₂s hb₁
      (fun w ↦ let ⟨y, hy, h⟩ := hb₂ w; ⟨y, hy, by rwa [dotProduct_comm]⟩) v
    exact ⟨x, hx, by rwa [real_inner_comm]⟩

private lemma box_half_sq_le {d : ℕ} {p z z₀ : Fin d → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j, p j = 1) (hz : ∀ j, |z j| ≤ 1) (hz₀ : ∀ j, |z₀ j| ≤ 1) :
    (1 / 2 : ℝ) * ∑ j, p j * (z j - z₀ j) ^ 2 ≤ 2 := by
  have hsq : ∀ j, (z j - z₀ j) ^ 2 ≤ 4 := fun j ↦ by
    have hab : |z j - z₀ j| ≤ 2 := (abs_sub _ _).trans (by linarith [hz j, hz₀ j])
    nlinarith [sq_abs (z j - z₀ j), abs_nonneg (z j - z₀ j)]
  calc (1 / 2 : ℝ) * ∑ j, p j * (z j - z₀ j) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ j, p j * 4 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsq j) (hp j)) (by norm_num)
    _ = 2 := by rw [← Finset.sum_mul, hp_sum]; ring

end SumSpaceHelpers

/-! ### 1. Section 4.3 — Box-Constrained `ℓ_∞` Regression and Box–Simplex Games -/

section BoxRegCore

/-- Primal projection `z ∈ ℝ^d` of a stacked point `x = (z, y)` for box-constrained regression. -/
def boxRegPrimal {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin d → ℝ :=
  fun j ↦ x (.inl j)
theorem boxRegPrimal_def {d n : ℕ} :
    boxRegPrimal (d := d) (n := n) = fun x j ↦ x (.inl j) := by rfl
@[grind =] theorem boxRegPrimal_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (j : Fin d) : boxRegPrimal x j = x (.inl j) := by rfl

/-- Dual projection `y ∈ ℝ^n` of a stacked point `x = (z, y)` for box-constrained regression. -/
def boxRegDual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin n → ℝ := fun i ↦ x (.inr i)
theorem boxRegDual_def {d n : ℕ} :
    boxRegDual (d := d) (n := n) = fun x i ↦ x (.inr i) := by rfl
@[grind =] theorem boxRegDual_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (i : Fin n) : boxRegDual x i = x (.inr i) := by rfl

/-- Stacked primal–dual constructor `(z, y) ∈ EuclideanSpace ℝ (Fin d ⊕ Fin n)`. -/
def boxRegPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim z y)
theorem boxRegPair_def {d n : ℕ} :
    boxRegPair (d := d) (n := n) = fun z y ↦ WithLp.toLp 2 (Sum.elim z y) := by rfl
@[simp, grind =] theorem boxRegPrimal_boxRegPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    boxRegPrimal (boxRegPair z y) = z := by rfl
@[simp, grind =] theorem boxRegDual_boxRegPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    boxRegDual (boxRegPair z y) = y := by rfl
@[simp, grind =] theorem boxRegPair_primal_dual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    boxRegPair (boxRegPrimal x) (boxRegDual x) = x := by ext (j | i) <;> rfl

/-- Box–simplex domain `[-1, 1]^d × Δ^n` (`eq:box-simplex`). -/
def boxSimplexDom (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) :=
  { x | (∀ j : Fin d, |boxRegPrimal x j| ≤ 1) ∧ IsProbDist (boxRegDual x) }
@[grind =] theorem mem_boxSimplexDom_iff {d n : ℕ} {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} :
    x ∈ boxSimplexDom d n ↔
      (∀ j : Fin d, |boxRegPrimal x j| ≤ 1) ∧ IsProbDist (boxRegDual x) := by rfl

/-- Box–`ℓ_1`-ball domain `[-1, 1]^d × B_1^n` realizing
`‖A z - b‖_∞ = max_{y ∈ B_1^n} ⟨A z - b, y⟩`. -/
def boxRegBallDom (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) :=
  { x | (∀ j : Fin d, |boxRegPrimal x j| ≤ 1) ∧ GameTheory.l1NormVec (boxRegDual x) ≤ 1 }
@[grind =] theorem mem_boxRegBallDom_iff {d n : ℕ} {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} :
    x ∈ boxRegBallDom d n ↔
      (∀ j : Fin d, |boxRegPrimal x j| ≤ 1) ∧ GameTheory.l1NormVec (boxRegDual x) ≤ 1 := by rfl

/-- Primal–dual saddle operator `F(z, y) = (Aᵀ y, -(A z - b))` for box-constrained regression. -/
def boxRegOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  boxRegPair (Aᵀ *ᵥ boxRegDual x) (-(A *ᵥ boxRegPrimal x - b))
theorem boxRegOp_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    boxRegOp A b = fun x ↦ boxRegPair (Aᵀ *ᵥ boxRegDual x) (-(A *ᵥ boxRegPrimal x - b)) := by rfl
@[grind =] theorem boxRegOp_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    boxRegOp A b x = boxRegPair (Aᵀ *ᵥ boxRegDual x) (-(A *ᵥ boxRegPrimal x - b)) := by rfl

/-- `boxRegOp A b` is monotone on any domain `s` (`boxSimplexDom`, `boxRegBallDom`, etc.). -/
theorem isMonotoneOperatorOn_boxRegOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n))) :
    GameTheory.IsMonotoneOperatorOn s (boxRegOp A b) :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ x' _ ↦
    le_of_eq (skew_affine_inner_zero A b x x').symm

/-- Exact primal–dual bilinear gap formula for `boxRegOp A b` with `g = 0`. -/
theorem gmviGap_boxRegOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : gmviGap (boxRegOp A b) 0 xBar u =
      dotProduct (A *ᵥ boxRegPrimal xBar - b) (boxRegDual u) -
      dotProduct (A *ᵥ boxRegPrimal u - b) (boxRegDual xBar) := gmviGap_skew_affine A b xBar u

/-- Repaired `d`-term column decomposition `F_j(z, y) = ((A_{:j}ᵀ y) e_j, -(z_j A_{:j} - d⁻¹ b))`
for `boxRegOp A b`. -/
noncomputable def boxRegDecomp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  boxRegPair ((dotProduct (fun i ↦ A i j) (boxRegDual x)) • Pi.single j 1)
    (-(boxRegPrimal x j • (fun i ↦ A i j) - (d : ℝ)⁻¹ • b))
@[grind =] theorem boxRegDecomp_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxRegDecomp A b j x =
      boxRegPair ((dotProduct (fun i ↦ A i j) (boxRegDual x)) • Pi.single j 1)
        (-(boxRegPrimal x j • (fun i ↦ A i j) - (d : ℝ)⁻¹ • b)) := by rfl

/-- Under `[NeZero d]`, `boxRegDecomp A b` is an exact finite-sum decomposition of `boxRegOp A b`
on any domain `s`. -/
theorem isFiniteSumDecomp_boxRegDecomp {d n : ℕ} [NeZero d] (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (s : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n))) :
    IsFiniteSumDecomp s (boxRegOp A b) (boxRegDecomp A b) := by
  rw [isFiniteSumDecomp_iff]; intro x _; ext (k | i)
  · simp [boxRegOp_apply, boxRegDecomp_apply, boxRegPair_def, Pi.single_apply, mulVec, dotProduct]
  · have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp only [boxRegOp_apply, boxRegDecomp_apply, boxRegPair_def, WithLp.ofLp_sum,
      Finset.sum_apply, Sum.elim_inr, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, mulVec,
      dotProduct]
    congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end BoxRegCore

/-! ### 2. Section 4.3 Statement-Discrepancy Counterexamples -/

section BoxRegDiscrepancies

/-- Statement-discrepancy witness for the literal simplex game vs. `ℓ_∞` regression: on
`d = 1, n = 1` with `A = 0` and `b = 1`, `‖A z - b‖_∞ = 1` for every `z ∈ [-1, 1]`, whereas
`⟨A z, y⟩ - ⟨b, y⟩ = -1 ≠ 1` for `y ∈ Δ^1`; neither `sign((A z - b)_0) e_0` nor `0` lies in
`Δ^1`. -/
theorem exists_boxSimplex_ne_linftyReg :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      (∀ z : Fin 1 → ℝ, (∀ j, |z j| ≤ 1) →
        linftyNormVec (A *ᵥ z - b) = 1 ∧
        (∀ y : Fin 1 → ℝ, IsProbDist y →
          dotProduct (A *ᵥ z) y - dotProduct b y = -1 ∧
          dotProduct (A *ᵥ z) y - dotProduct b y ≠ linftyNormVec (A *ᵥ z - b)) ∧
        ¬ IsProbDist (Real.sign ((A *ᵥ z - b) 0) • Pi.single (0 : Fin 1) (1 : ℝ))) ∧
      ¬ IsProbDist (0 : Fin 1 → ℝ) := by
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0; let b1 : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨A0, b1, fun z _ ↦ ?_, fun h0 ↦ by simpa using h0.sum_eq_one⟩
  have hres : A0 *ᵥ z - b1 = fun _ ↦ -1 := by ext i; simp [A0, b1]
  have hlinf : linftyNormVec (A0 *ᵥ z - b1) = 1 := by
    rw [hres]; exact le_antisymm (linftyNormVec_le_iff.mpr fun _ ↦ by norm_num)
      (by simpa using le_linftyNormVec (fun _ : Fin 1 ↦ (-1 : ℝ)) 0)
  refine ⟨hlinf, fun y hy ↦ ?_, fun hs ↦ ?_⟩
  · have hy0 : y 0 = 1 := by simpa using hy.sum_eq_one
    have hval : dotProduct (A0 *ᵥ z) y - dotProduct b1 y = -1 := by simp [A0, b1, dotProduct, hy0]
    exact ⟨hval, by rw [hval, hlinf]; norm_num⟩
  · have hneg : (Real.sign ((A0 *ᵥ z - b1) 0) • Pi.single (0 : Fin 1) (1 : ℝ)) 0 = -1 := by
      rw [hres, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; simp
    linarith [hs.nonneg 0]

/-- Statement-discrepancy witness for omitting `|·|` inside `argmax_i (A z̄ - b)_i`: on `n = 2`
with residual `(-2, 1)`, the unsigned maximizer is `i_* = 1`, giving `1 < 2 = ‖(-2, 1)‖_∞`. -/
theorem exists_argmax_without_abs_gap_lt :
    ∃ (r : Fin 2 → ℝ) (iStar : Fin 2), (∀ i : Fin 2, r i ≤ r iStar) ∧
      dotProduct r (Real.sign (r iStar) • Pi.single iStar (1 : ℝ)) < linftyNormVec r := by
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 1
  have hdot : dotProduct r (Real.sign (r 1) • Pi.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    simp [dotProduct, r, Real.sign_of_pos zero_lt_one]
  exact ⟨r, 1, fun i ↦ by fin_cases i <;> norm_num [r],
    by linarith [show (2 : ℝ) ≤ linftyNormVec r by simpa [r] using le_linftyNormVec r 0]⟩

/-- Statement-discrepancy witness for the literal unscaled `-b` summand: on `d = 2, n = 1` with
`b ≠ 0`, summing `-(z_j A_{:j} - b)` over `j : Fin 2` yields `-(A z - 2 b) ≠ -(A z - b)`. -/
theorem exists_boxReg_literal_decomp_sum_ne :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)),
      x ∈ boxSimplexDom 2 1 ∧
      (∑ j : Fin 2, boxRegPair ((dotProduct (fun i ↦ A i j) (boxRegDual x)) • Pi.single j 1)
        (-(boxRegPrimal x j • (fun i ↦ A i j) - b))) ≠ boxRegOp A b x := by
  let x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := boxRegPair 0 (fun _ ↦ 1)
  have hx : x ∈ boxSimplexDom 2 1 := mem_boxSimplexDom_iff.mpr
    ⟨fun _ ↦ by simp [x], isProbDist_iff.mpr ⟨fun _ ↦ by simp [x], by simp [x]⟩⟩
  refine ⟨0, fun _ ↦ 1, x, hx, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (.inr 0)) heq
  simp [x, boxRegOp_apply, boxRegPair_def] at h0

end BoxRegDiscrepancies

/-! ### 3. Section 4.3 Formulation A — Box–Simplex Norm, Entropy Potential, and `‖σ‖_{2/5}` -/

section BoxSimplexFormulation

/-- Weighted primal / `ℓ_1` dual norm `√(∑_j p_j z_j^2 + ‖y‖_1^2)` on `ℝ^d × ℝ^n`. -/
noncomputable def boxSimplexPrimalNorm {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + GameTheory.l1NormVec (boxRegDual x) ^ 2)
@[grind =] theorem boxSimplexPrimalNorm_apply {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxSimplexPrimalNorm p x = Real.sqrt
      ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) +
        GameTheory.l1NormVec (boxRegDual x) ^ 2) := by rfl

/-- Exact dual norm `√(∑_j p_j⁻¹ u_j^2 + ‖w‖_∞^2)` to `boxSimplexPrimalNorm p`. -/
noncomputable def boxSimplexDualNorm {d n : ℕ} (p : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt ((∑ j : Fin d, (p j)⁻¹ * boxRegPrimal v j ^ 2) + linftyNormVec (boxRegDual v) ^ 2)
@[grind =] theorem boxSimplexDualNorm_apply {d n : ℕ} (p : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxSimplexDualNorm p v = Real.sqrt
      ((∑ j : Fin d, (p j)⁻¹ * boxRegPrimal v j ^ 2) +
        linftyNormVec (boxRegDual v) ^ 2) := by rfl

private lemma boxRegDecomp_diff_primal {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (j : Fin d) (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    boxRegPrimal (boxRegDecomp A b j x - boxRegDecomp A b j x') =
      (dotProduct (fun i ↦ A i j) (boxRegDual (x - x'))) • Pi.single j 1 := by
  ext k; simp only [boxRegPrimal_apply, PiLp.sub_apply, boxRegDecomp_apply, boxRegPair_def,
    Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    dotProduct]
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [boxRegDual_apply, PiLp.sub_apply]; ring
  · simp

private lemma boxRegDecomp_diff_dual {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (j : Fin d) (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    boxRegDual (boxRegDecomp A b j x - boxRegDecomp A b j x') =
      (-boxRegPrimal (x - x') j) • (fun i ↦ A i j) := by
  ext i
  simp only [boxRegDual_apply, PiLp.sub_apply, boxRegDecomp_apply, boxRegPair_def,
    Sum.elim_inr, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, boxRegPrimal_apply]
  ring

/-- `(boxSimplexPrimalNorm p, boxSimplexDualNorm p)` is an exact dual-norm pair whenever
`∀ j, 0 < p j`. -/
theorem isDualNormPair_boxSimplexNorm {d n : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j) :
    TauCeti.IsDualNormPair (boxSimplexPrimalNorm (n := n) p) (boxSimplexDualNorm (n := n) p) := by
  have hl1_att : ∀ y : Fin n → ℝ, ∃ w : Fin n → ℝ,
      linftyNormVec w ≤ 1 ∧ dotProduct y w = GameTheory.l1NormVec y := fun y ↦ by
    refine ⟨fun i ↦ if 0 ≤ y i then 1 else -1, ?_, ?_⟩
    · rw [linftyNormVec_def]; split_ifs with hne
      · exact Finset.sup'_le hne _ fun i _ ↦ by split_ifs <;> norm_num
      · exact zero_le_one
    · rw [dotProduct, GameTheory.l1NormVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  have hlinf_att : ∀ w : Fin n → ℝ, ∃ y : Fin n → ℝ,
      GameTheory.l1NormVec y ≤ 1 ∧ dotProduct y w = linftyNormVec w := fun w ↦ by
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |w i|) hne
      have hB : linftyNormVec w = |w i₀| := by
        rw [linftyNormVec_def]; split_ifs
        exact le_antisymm (Finset.sup'_le hne _ hmax) (Finset.le_sup' (fun i ↦ |w i|) hi₀)
      let sgn : ℝ := if 0 ≤ w i₀ then 1 else -1
      have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      refine ⟨sgn • Pi.single i₀ 1, ?_, ?_⟩
      · rw [GameTheory.l1NormVec_apply]; simp [Pi.single_apply, apply_ite abs, hsgn]
      · rw [dotProduct, hB]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [sgn]; split_ifs with h <;>
          [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h)]]
    · refine ⟨0, by simp, ?_⟩; rw [linftyNormVec_def]; split_ifs; simp
  exact isDualNormPair_weighted_prod hp GameTheory.l1NormVec_nonneg linftyNormVec_nonneg
    GameTheory.l1NormVec_smul linftyNormVec_smul
    (fun y w ↦ (le_abs_self _).trans (abs_dotProduct_le_l1_mul_linfty y w)) hl1_att hlinf_att

/-- Quadratic-entropic distance-generating potential
`ψ(z, y) = (1/2) ∑_j p_j z_j^2 + shiftedNegEntropy y` for Formulation A. -/
noncomputable def boxSimplexPot {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin d, p j * boxRegPrimal x j ^ 2) +
    GameTheory.shiftedNegEntropy (boxRegDual x)
theorem boxSimplexPot_def {d n : ℕ} (p : Fin d → ℝ) :
    boxSimplexPot (n := n) p = fun x ↦ (1 / 2 : ℝ) *
      (∑ j : Fin d, p j * boxRegPrimal x j ^ 2) +
      GameTheory.shiftedNegEntropy (boxRegDual x) := by rfl
@[grind =] theorem boxSimplexPot_apply {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxSimplexPot p x = (1 / 2 : ℝ) *
      (∑ j : Fin d, p j * boxRegPrimal x j ^ 2) +
      GameTheory.shiftedNegEntropy (boxRegDual x) := by rfl

/-- `boxSimplexDom d n` is convex. -/
theorem convex_boxSimplexDom (d n : ℕ) : Convex ℝ (boxSimplexDom d n) := by
  intro x hx x' hx' a b ha hb hab
  refine ⟨fun j ↦ ?_, GameTheory.convex_isProbDist hx.2 hx'.2 ha hb hab⟩
  calc |a * boxRegPrimal x j + b * boxRegPrimal x' j|
        ≤ a * |boxRegPrimal x j| + b * |boxRegPrimal x' j| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) ha)
        (mul_le_mul_of_nonneg_left (hx'.1 j) hb)
    _ = 1 := by linarith

/-- `boxSimplexPot p` is `1`-strongly convex on `boxSimplexDom d n` with respect to
`boxSimplexPrimalNorm p`. -/
theorem isStronglyConvexWrt_boxSimplexPot {d n : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 ≤ p j) :
    TauCeti.IsStronglyConvexWrt (boxSimplexDom d n) (boxSimplexPrimalNorm p) 1
      (boxSimplexPot p) := by
  refine TauCeti.isStronglyConvexWrt_iff.mpr ⟨convex_boxSimplexDom d n,
    fun x hx x' hx' a b ha hb hab ↦ ?_⟩
  have hent := (TauCeti.isStronglyConvexWrt_iff.mp
    GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy).2 hx.2 hx'.2 ha hb hab
  have hquad : (1 / 2 : ℝ) * (∑ j, p j * (a * boxRegPrimal x j + b * boxRegPrimal x' j) ^ 2) =
      a * ((1 / 2 : ℝ) * ∑ j, p j * boxRegPrimal x j ^ 2) +
      b * ((1 / 2 : ℝ) * ∑ j, p j * boxRegPrimal x' j ^ 2) -
      a * b * ((1 / 2 : ℝ) * ∑ j, p j * (boxRegPrimal x j - boxRegPrimal x' j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha' : a ^ 2 = a - a * b := by nlinarith
    have hb' : b ^ 2 = b - a * b := by nlinarith
    have hcomb : (a * boxRegPrimal x j + b * boxRegPrimal x' j) ^ 2 =
        a * boxRegPrimal x j ^ 2 + b * boxRegPrimal x' j ^ 2 -
        a * b * (boxRegPrimal x j - boxRegPrimal x' j) ^ 2 := by nlinarith
    rw [hcomb]; ring
  have hnorm_sq : boxSimplexPrimalNorm p (x - x') ^ 2 =
      (∑ j, p j * (boxRegPrimal x j - boxRegPrimal x' j) ^ 2) +
        GameTheory.l1NormVec (boxRegDual x - boxRegDual x') ^ 2 := by
    rw [boxSimplexPrimalNorm_apply, Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)) (sq_nonneg _))]; rfl
  rw [boxSimplexPot_apply, boxSimplexPot_apply, boxSimplexPot_apply,
    show boxRegDual (a • x + b • x') = a • boxRegDual x + b • boxRegDual x' from rfl, hnorm_sq,
    show (∑ j, p j * boxRegPrimal (a • x + b • x') j ^ 2) =
      ∑ j, p j * (a * boxRegPrimal x j + b * boxRegPrimal x' j) ^ 2 from rfl, hquad]
  linarith

/-- Bregman diameter bounds for `boxSimplexPot p` centered at `x₀ = (z₀, n⁻¹ 1)` (`[NeZero n]`):
`D_1(z, z₀) ≤ 2`, `D_2(y, n⁻¹ 1) = shiftedNegEntropy y ≤ log n`, and
`bregmanDivergence (boxSimplexPot p) x x₀ ≤ 2 + log n`. -/
theorem bregmanDivergence_boxSimplexPot_le {d n : ℕ} [NeZero n] {p : Fin d → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin d, p j = 1)
    {z₀ : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1)
    {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hx : x ∈ boxSimplexDom d n) :
    let x₀ := boxRegPair z₀ (unifProb n)
    (1 / 2 : ℝ) * (∑ j : Fin d, p j * (boxRegPrimal x j - z₀ j) ^ 2) ≤ 2 ∧
    GameTheory.shiftedNegEntropy (boxRegDual x) ≤ Real.log (n : ℝ) ∧
    bregmanDivergence (boxSimplexPot p) x x₀ =
      (1 / 2 : ℝ) * (∑ j : Fin d, p j * (boxRegPrimal x j - z₀ j) ^ 2) +
        GameTheory.shiftedNegEntropy (boxRegDual x) ∧
    bregmanDivergence (boxSimplexPot p) x x₀ ≤ 2 + Real.log (n : ℝ) := by
  intro x₀
  have hD1 := box_half_sq_le hp hp_sum hx.1 hz₀
  have hD2 : GameTheory.shiftedNegEntropy (boxRegDual x) ≤ Real.log (n : ℝ) := by
    simpa [Fintype.card_fin] using GameTheory.shiftedNegEntropy_le_log_card hx.2
  have hu_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr (NeZero.pos n)).ne'
  let wp : Fin d ⊕ Fin n → ℝ := Sum.elim p 0
  have hent_deriv : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ GameTheory.shiftedNegEntropy (boxRegDual u))
      (∑ i : Fin n, (Real.log (n : ℝ)⁻¹ + 1) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) x₀ := by
    have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
          ∑ i : Fin n, u (.inr i) * Real.log (u (.inr i)))
        (∑ i : Fin n, (Real.log (n : ℝ)⁻¹ + 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) x₀ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hx₀i : x₀ (.inr i) = (n : ℝ)⁻¹ := by simp [x₀, boxRegPair_def, unifProb_apply]
      have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (n : ℝ)⁻¹ + 1)
          (x₀ (.inr i)) := by rw [hx₀i]; exact Real.hasDerivAt_mul_log hu_ne
      exact h1.comp_hasFDerivAt x₀
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)).hasFDerivAt
    rw [show (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
        GameTheory.shiftedNegEntropy (boxRegDual u)) = fun u ↦
        (∑ i : Fin n, u (.inr i) * Real.log (u (.inr i))) + Real.log (Fintype.card (Fin n) : ℝ) by
      ext u; simp [GameTheory.shiftedNegEntropy_apply, boxRegDual_apply]]
    exact hsum.add_const _
  have hpot_eq : bregmanDivergence (boxSimplexPot p) x x₀ =
      (1 / 2 : ℝ) * (∑ j, p j * (boxRegPrimal x j - z₀ j) ^ 2) +
        GameTheory.shiftedNegEntropy (boxRegDual x) := by
    have hpot_fn : boxSimplexPot p = fun u ↦
        ((1 / 2 : ℝ) * ∑ k, wp k * u k ^ 2) + GameTheory.shiftedNegEntropy (boxRegDual u) := by
      ext u; rw [boxSimplexPot_apply, Fintype.sum_sum_type]; simp [wp, boxRegPrimal_apply]
    rw [hpot_fn, bregmanDivergence_add (hasFDerivAt_weighted_half_sq wp x₀).differentiableAt
      hent_deriv.differentiableAt, bregmanDivergence_weighted_half_sq,
      hent_deriv.bregmanDivergence_eq]
    have hq_eval : (1 / 2 : ℝ) * ∑ k, wp k * (x k - x₀ k) ^ 2 =
        (1 / 2 : ℝ) * ∑ j, p j * (boxRegPrimal x j - z₀ j) ^ 2 := by
      rw [Fintype.sum_sum_type]; simp [wp, x₀, boxRegPair_def, boxRegPrimal_apply]
    have hux₀ : GameTheory.shiftedNegEntropy (boxRegDual x₀) = 0 := by
      have hx₀_unif : boxRegDual x₀ = fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ := by
        ext i; simp [x₀, unifProb_apply]
      rw [hx₀_unif]; exact GameTheory.shiftedNegEntropy_uniform
    have hlin0 : (∑ i : Fin n, (Real.log (n : ℝ)⁻¹ + 1) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) (x - x₀) = 0 := by
      have hrew : (∑ i : Fin n, (Real.log (n : ℝ)⁻¹ + 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) (x - x₀) =
          (Real.log (n : ℝ)⁻¹ + 1) *
            ((∑ i : Fin n, boxRegDual x i) - ∑ i : Fin n, boxRegDual x₀ i) := by
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_sub_distrib]; rfl
      have hx₀_sum : ∑ i : Fin n, boxRegDual x₀ i = 1 := by
        dsimp only [x₀]; rw [boxRegDual_boxRegPair]; exact sum_unifProb n
      rw [hrew, hx.2.sum_eq_one, hx₀_sum, sub_self, mul_zero]
    rw [hq_eval, hux₀, hlin0, sub_zero, sub_zero]
  exact ⟨hD1, hD2, hpot_eq, by linarith⟩

/-- Column `ℓ_∞`-norm vector `σ_j = ‖A_{:j}‖_∞` of `A : Matrix (Fin n) (Fin d) ℝ`. -/
def boxRegColInfty {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) : ℝ :=
  linftyNormVec (fun i ↦ A i j)
@[grind =] theorem boxRegColInfty_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (j : Fin d) : boxRegColInfty A j = linftyNormVec (fun i ↦ A i j) := by rfl

/-- `2/5`-power importance sampling distribution `p_j = w_j^{2/5} / ∑_{j'} w_{j'}^{2/5}`. -/
noncomputable def boxRegProb25 {d : ℕ} (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  w j ^ ((2 : ℝ) / 5) / ∑ j' : Fin d, w j' ^ ((2 : ℝ) / 5)
@[grind =] theorem boxRegProb25_apply {d : ℕ} (w : Fin d → ℝ) (j : Fin d) :
    boxRegProb25 w j = w j ^ ((2 : ℝ) / 5) / ∑ j' : Fin d, w j' ^ ((2 : ℝ) / 5) := by rfl

/-- Positivity, `≤ 1`, and probability-distribution properties of `boxRegProb25`. -/
theorem isProbDist_boxRegProb25 {d : ℕ} [NeZero d] {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) :
    IsProbDist (boxRegProb25 w) ∧ (∀ j, 0 < boxRegProb25 w j) ∧ (∀ j, boxRegProb25 w j ≤ 1) := by
  have htp : ∀ j, 0 < w j ^ ((2 : ℝ) / 5) := fun j ↦ Real.rpow_pos_of_pos (hw j) _
  have hC : 0 < ∑ j', w j' ^ ((2 : ℝ) / 5) :=
    Finset.sum_pos (fun j _ ↦ htp j) Finset.univ_nonempty
  have hpos : ∀ j, 0 < boxRegProb25 w j := fun j ↦ div_pos (htp j) hC
  refine ⟨isProbDist_iff.mpr ⟨fun j ↦ (hpos j).le, by
    simp only [boxRegProb25_apply, ← Finset.sum_div, div_self hC.ne']⟩, hpos, fun j ↦
    (div_le_one hC).mpr (Finset.single_le_sum (fun j' _ ↦ (htp j').le) (Finset.mem_univ j))⟩

private lemma rpow25_identity {d : ℕ} [NeZero d] {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) (j : Fin d) :
    w j ^ 2 / boxRegProb25 w j ^ 5 = lpQuasiNormVec ((2 : ℝ) / 5) w ^ 2 := by
  set C := ∑ j', w j' ^ ((2 : ℝ) / 5)
  have hC : 0 < C :=
    Finset.sum_pos (fun j' _ ↦ Real.rpow_pos_of_pos (hw j') _) Finset.univ_nonempty
  have h5 : (w j ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = w j ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (hw j).le]; norm_num
  have hqn : lpQuasiNormVec ((2 : ℝ) / 5) w ^ 2 = C ^ 5 := by
    have habs : ∑ j', |w j'| ^ ((2 : ℝ) / 5) = C :=
      Finset.sum_congr rfl fun j' _ ↦ by rw [abs_of_pos (hw j')]
    rw [lpQuasiNormVec_apply, habs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hC.le]; norm_num
  rw [hqn, boxRegProb25_apply, div_pow, h5, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (hw j).ne')]

private lemma sum_inv_single_sq {d : ℕ} (p : Fin d → ℝ) (j : Fin d) (c : ℝ) :
    ∑ k, (p k)⁻¹ * ((c • Pi.single j (1 : ℝ)) k) ^ 2 = (p j)⁻¹ * c ^ 2 := by
  rw [Finset.sum_congr rfl fun k _ ↦ show (p k)⁻¹ * ((c • Pi.single j (1 : ℝ)) k) ^ 2 =
    if k = j then (p j)⁻¹ * c ^ 2 else 0 from by by_cases h : k = j <;> simp [h]]; simp

private lemma r25_Lpq_of_dual_bound {d n : ℕ} [NeZero d]
    (domG : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n))) (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    (pNorm qNorm dPart : EuclideanSpace ℝ (Fin d ⊕ Fin n) → ℝ)
    (hpNorm : ∀ u, pNorm u ^ 2 = (∑ j, boxRegProb25 w j * boxRegPrimal u j ^ 2) + dPart u)
    (hqDual : ∀ j x x', qNorm (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 ≤
      (boxRegProb25 w j)⁻¹ * w j ^ 2 * dPart (x - x') + w j ^ 2 * boxRegPrimal (x - x') j ^ 2) :
    IsLpqBound domG pNorm qNorm (boxRegDecomp A b) (boxRegProb25 w) (boxRegProb25 w)
        (lpQuasiNormVec ((2 : ℝ) / 5) w) ∧
      Lpq domG pNorm qNorm (boxRegDecomp A b) (boxRegProb25 w) (boxRegProb25 w) ≤
        lpQuasiNormVec ((2 : ℝ) / 5) w := by
  set p := boxRegProb25 w; set L := lpQuasiNormVec ((2 : ℝ) / 5) w
  obtain ⟨hp_dist, hp_pos, hp_le⟩ := isProbDist_boxRegProb25 hw
  have hbound : IsLpqBound domG pNorm qNorm (boxRegDecomp A b) p p L := by
    refine isLpqBound_iff.mpr ⟨lpQuasiNormVec_nonneg _ _, fun x _ x' _ ↦ ?_⟩
    have hterm : ∀ j, (p j * p j ^ 2)⁻¹ *
          qNorm (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 ≤
        L ^ 2 * (p j * dPart (x - x') + p j * boxRegPrimal (x - x') j ^ 2) := fun j ↦ by
      have hpj := hp_pos j; have hratio := rpow25_identity hw j
      have hpj_sq_le : p j ^ 2 ≤ p j := by nlinarith [hp_le j]
      have hrew1 : (p j * p j ^ 2)⁻¹ * ((p j)⁻¹ * w j ^ 2 * dPart (x - x')) =
          p j * (w j ^ 2 / p j ^ 5) * dPart (x - x') := by field_simp [hpj.ne']
      have hrew2 : (p j * p j ^ 2)⁻¹ * (w j ^ 2 * boxRegPrimal (x - x') j ^ 2) =
          p j ^ 2 * (w j ^ 2 / p j ^ 5) * boxRegPrimal (x - x') j ^ 2 := by field_simp [hpj.ne']
      calc (p j * p j ^ 2)⁻¹ * qNorm (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2
            ≤ (p j * p j ^ 2)⁻¹ * ((p j)⁻¹ * w j ^ 2 * dPart (x - x') +
                w j ^ 2 * boxRegPrimal (x - x') j ^ 2) := mul_le_mul_of_nonneg_left
                  (hqDual j x x') (inv_nonneg.mpr (mul_nonneg hpj.le (sq_nonneg _)))
        _ = p j * L ^ 2 * dPart (x - x') + p j ^ 2 * L ^ 2 * boxRegPrimal (x - x') j ^ 2 := by
              rw [mul_add, hrew1, hrew2, hratio]
        _ ≤ p j * L ^ 2 * dPart (x - x') + p j * L ^ 2 * boxRegPrimal (x - x') j ^ 2 := by gcongr
        _ = L ^ 2 * (p j * dPart (x - x') + p j * boxRegPrimal (x - x') j ^ 2) := by ring
    calc ∑ j, (p j * p j ^ 2)⁻¹ * qNorm (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2
          ≤ ∑ j, L ^ 2 * (p j * dPart (x - x') + p j * boxRegPrimal (x - x') j ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ = L ^ 2 * pNorm (x - x') ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hp_dist.sum_eq_one,
            one_mul, hpNorm]; ring
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

/-- **Exact `‖σ‖_{2/5}` `Lpq` bound for box–simplex regression** (`main.tex:845–859`): with
`σ_j = ‖A_{:j}‖_∞ > 0` and `p_j = q_j ∝ σ_j^{2/5}`, `Lpq ≤ ‖σ‖_{2/5}` with constant `1`. -/
theorem isLpqBound_and_Lpq_le_boxSimplex_r25 {d n : ℕ} [NeZero d]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hσ : ∀ j : Fin d, 0 < boxRegColInfty A j) :
    let σ := boxRegColInfty A; let p := boxRegProb25 σ
    IsLpqBound (boxSimplexDom d n) (boxSimplexPrimalNorm p) (boxSimplexDualNorm p)
        (boxRegDecomp A b) p p (lpQuasiNormVec ((2 : ℝ) / 5) σ) ∧
      Lpq (boxSimplexDom d n) (boxSimplexPrimalNorm p) (boxSimplexDualNorm p)
        (boxRegDecomp A b) p p ≤ lpQuasiNormVec ((2 : ℝ) / 5) σ := by
  intro σ p; obtain ⟨_, hp_pos, _⟩ := isProbDist_boxRegProb25 hσ
  refine r25_Lpq_of_dual_bound (boxSimplexDom d n) A b σ hσ (boxSimplexPrimalNorm p)
    (boxSimplexDualNorm p) (fun u ↦ GameTheory.l1NormVec (boxRegDual u) ^ 2)
    (fun u ↦ Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (sq_nonneg _)) (sq_nonneg _)))
    fun j x x' ↦ ?_
  have hdual_sq : boxSimplexDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 =
      (p j)⁻¹ * dotProduct (fun i ↦ A i j) (boxRegDual (x - x')) ^ 2 +
        boxRegPrimal (x - x') j ^ 2 * σ j ^ 2 := by
    rw [boxSimplexDualNorm_apply, Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (hp_pos k).le) (sq_nonneg _))
      (sq_nonneg _)), boxRegDecomp_diff_primal, boxRegDecomp_diff_dual, sum_inv_single_sq,
      linftyNormVec_smul, abs_neg, mul_pow, sq_abs]; rfl
  have hdot_le : dotProduct (fun i ↦ A i j) (boxRegDual (x - x')) ^ 2 ≤
      σ j ^ 2 * GameTheory.l1NormVec (boxRegDual (x - x')) ^ 2 := by
    have h1 := abs_dotProduct_le_l1_mul_linfty (boxRegDual (x - x')) (fun i ↦ A i j)
    rw [dotProduct_comm] at h1
    simpa [sq_abs, mul_pow, mul_comm, σ, boxRegColInfty_apply] using
      pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [hdual_sq]; nlinarith [inv_nonneg.mpr (hp_pos j).le]

end BoxSimplexFormulation

/-! ### 4. Section 4.3 Formulation B — Box–`ℓ_1`-Ball `ℓ_∞` Regression and Euclidean Dual Norm -/

section BoxBallFormulation

/-- **Exact `ℓ_∞` regression optimality-gap bridge** (`main.tex:871` repaired on
`[-1, 1]^d × B_1^n`): for `xBar ∈ boxRegBallDom d n` and `zStar ∈ [-1, 1]^d`, taking
`yTest = sign((A zBar - b)_{i_*}) e_{i_*}` where `i_*` maximizes `|(A zBar - b)_i|` yields
`boxRegPair zStar yTest ∈ boxRegBallDom d n`, `‖yTest‖_2^2 ≤ 1`, and
`‖A zBar - b‖_∞ - ‖A zStar - b‖_∞ ≤ gmviGap (boxRegOp A b) 0 xBar (boxRegPair zStar yTest)`. -/
theorem boxReg_linfty_gap_le_gmviGap {d n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) {xBar : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hxBar : xBar ∈ boxRegBallDom d n)
    {zStar : Fin d → ℝ} (hzStar : ∀ j, |zStar j| ≤ 1) :
    ∃ (iStar : Fin n),
      let r := A *ᵥ boxRegPrimal xBar - b
      let yTest : Fin n → ℝ := Real.sign (r iStar) • Pi.single iStar 1
      boxRegPair zStar yTest ∈ boxRegBallDom d n ∧ (∑ i : Fin n, yTest i ^ 2) ≤ 1 ∧
      linftyNormVec r - linftyNormVec (A *ᵥ zStar - b) ≤
        gmviGap (boxRegOp A b) 0 xBar (boxRegPair zStar yTest) := by
  let r : Fin n → ℝ := A *ᵥ boxRegPrimal xBar - b
  obtain ⟨iStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ |r i|) Finset.univ_nonempty
  have hr_eq : linftyNormVec r = |r iStar| := le_antisymm
    (linftyNormVec_le_iff.mpr fun i ↦ hmax i (Finset.mem_univ i)) (le_linftyNormVec r iStar)
  let yTest : Fin n → ℝ := Real.sign (r iStar) • Pi.single iStar 1
  have hsgn_abs : |Real.sign (r iStar)| ≤ 1 := by
    rcases lt_trichotomy (r iStar) 0 with h | h | h <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hl1 : GameTheory.l1NormVec yTest ≤ 1 := by
    rw [GameTheory.l1NormVec_apply]; simpa [yTest, Pi.single_apply, apply_ite abs] using hsgn_abs
  have hl2 : ∑ i, yTest i ^ 2 ≤ 1 := by
    have hsq : Real.sign (r iStar) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (Real.sign (r iStar)), abs_nonneg (Real.sign (r iStar))]
    simpa [yTest, Pi.single_apply, mul_ite, sq, ite_mul] using hsq
  have hdot_r : dotProduct r yTest = linftyNormVec r := by
    rw [dotProduct, hr_eq]; simp only [yTest, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases lt_trichotomy (r iStar) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h, Real.sign_zero, abs_zero, mul_zero]
    · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]
  have hdot_s :
      dotProduct (A *ᵥ zStar - b) (boxRegDual xBar) ≤ linftyNormVec (A *ᵥ zStar - b) := by
    have h1 := (le_abs_self _).trans
      (abs_dotProduct_le_l1_mul_linfty (boxRegDual xBar) (A *ᵥ zStar - b))
    rw [dotProduct_comm] at h1
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hxBar.2 (linftyNormVec_nonneg _))
  refine ⟨iStar, ⟨hzStar, hl1⟩, hl2, ?_⟩
  rw [gmviGap_boxRegOp, boxRegPrimal_boxRegPair, boxRegDual_boxRegPair, hdot_r]; linarith

/-- Weighted primal / unweighted Euclidean dual norm `√(∑_j p_j z_j^2 + ‖y‖_2^2)`. -/
noncomputable def boxRegEuclidPrimalNorm {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + ∑ i : Fin n, boxRegDual x i ^ 2)
theorem boxRegEuclidPrimalNorm_def {d n : ℕ} (p : Fin d → ℝ) :
    boxRegEuclidPrimalNorm (n := n) p = fun x ↦ Real.sqrt
      ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + ∑ i : Fin n, boxRegDual x i ^ 2) := by rfl
@[grind =] theorem boxRegEuclidPrimalNorm_apply {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxRegEuclidPrimalNorm p x = Real.sqrt
      ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + ∑ i : Fin n, boxRegDual x i ^ 2) := by rfl

/-- Exact dual norm `√(∑_j p_j⁻¹ u_j^2 + ‖w‖_2^2)` to `boxRegEuclidPrimalNorm p`. -/
noncomputable def boxRegEuclidDualNorm {d n : ℕ} (p : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt ((∑ j : Fin d, (p j)⁻¹ * boxRegPrimal v j ^ 2) + ∑ i : Fin n, boxRegDual v i ^ 2)
theorem boxRegEuclidDualNorm_def {d n : ℕ} (p : Fin d → ℝ) :
    boxRegEuclidDualNorm (n := n) p = fun v ↦ Real.sqrt
      ((∑ j : Fin d, (p j)⁻¹ * boxRegPrimal v j ^ 2) +
        ∑ i : Fin n, boxRegDual v i ^ 2) := by rfl
@[grind =] theorem boxRegEuclidDualNorm_apply {d n : ℕ} (p : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxRegEuclidDualNorm p v = Real.sqrt
      ((∑ j : Fin d, (p j)⁻¹ * boxRegPrimal v j ^ 2) +
        ∑ i : Fin n, boxRegDual v i ^ 2) := by rfl

/-- `(boxRegEuclidPrimalNorm p, boxRegEuclidDualNorm p)` is an exact dual-norm pair whenever
`∀ j, 0 < p j`. -/
theorem isDualNormPair_boxRegEuclidNorm {d n : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 < p j) :
    TauCeti.IsDualNormPair (boxRegEuclidPrimalNorm (n := n) p)
      (boxRegEuclidDualNorm (n := n) p) := by
  have hunit_sq : ∀ y : Fin n → ℝ, Real.sqrt (∑ i, (1 : ℝ) * y i ^ 2) ^ 2 = ∑ i, y i ^ 2 :=
    fun _ ↦ by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp
  have hprod := isDualNormPair_weighted_prod hp
    (p₂ := fun y : Fin n → ℝ ↦ Real.sqrt (∑ i, (1 : ℝ) * y i ^ 2))
    (q₂ := fun w : Fin n → ℝ ↦ Real.sqrt (∑ i, (1 : ℝ) * w i ^ 2))
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (weighted_l2_smul fun _ ↦ 1) (weighted_l2_smul fun _ ↦ 1)
    (fun y w ↦ (le_abs_self _).trans (by
      simpa [inv_one] using abs_dotProduct_le_weighted_l2 (fun _ : Fin n ↦ zero_lt_one) y w))
    (fun y ↦ by simpa [inv_one] using weighted_l2_dual_att (fun _ : Fin n ↦ zero_lt_one) y)
    (fun w ↦ let ⟨y, hy, h⟩ := weighted_l2_dual_att (fun _ : Fin n ↦ zero_lt_one) w
      ⟨y, by simpa [inv_one] using hy, by rwa [dotProduct_comm]⟩)
  rw [boxRegEuclidPrimalNorm_def, boxRegEuclidDualNorm_def]
  simpa only [hunit_sq, boxRegPrimal_apply, boxRegDual_apply] using hprod

/-- Quadratic Euclidean-dual potential `(1/2) (∑_j p_j z_j^2 + ‖y‖_2^2)` for Formulation B. -/
noncomputable def boxRegEuclidPot {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + ∑ i : Fin n, boxRegDual x i ^ 2)
@[grind =] theorem boxRegEuclidPot_apply {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : boxRegEuclidPot p x = (1 / 2 : ℝ) *
      ((∑ j : Fin d, p j * boxRegPrimal x j ^ 2) + ∑ i : Fin n, boxRegDual x i ^ 2) := by rfl

/-- Exact Bregman divergence and dimension-free `5 / 2` bound for `boxRegEuclidPot p` centered at
`(z₀, 0)` on sparse `y` with `‖y‖_2^2 ≤ 1`. -/
theorem bregmanDivergence_boxRegEuclidPot_eq_and_le {d n : ℕ} {p : Fin d → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin d, p j = 1)
    {z₀ z : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) (hz : ∀ j, |z j| ≤ 1)
    {y : Fin n → ℝ} (hy : ∑ i : Fin n, y i ^ 2 ≤ 1) :
    bregmanDivergence (boxRegEuclidPot p) (boxRegPair z y) (boxRegPair z₀ 0) =
      (1 / 2 : ℝ) * boxRegEuclidPrimalNorm p (boxRegPair z y - boxRegPair z₀ 0) ^ 2 ∧
    bregmanDivergence (boxRegEuclidPot p) (boxRegPair z y) (boxRegPair z₀ 0) ≤ 5 / 2 := by
  let w : Fin d ⊕ Fin n → ℝ := Sum.elim p (fun _ ↦ 1)
  have hpot : boxRegEuclidPot (n := n) p =
      fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ (1 / 2 : ℝ) * ∑ k, w k * u k ^ 2 := by
    ext u; rw [boxRegEuclidPot_apply, Fintype.sum_sum_type]
    simp [w, boxRegPrimal_apply, boxRegDual_apply]
  have hbreg : bregmanDivergence (boxRegEuclidPot p) (boxRegPair z y) (boxRegPair z₀ 0) =
      (1 / 2 : ℝ) * ((∑ j, p j * (z j - z₀ j) ^ 2) + ∑ i, y i ^ 2) := by
    rw [hpot, bregmanDivergence_weighted_half_sq, Fintype.sum_sum_type]; simp [w, boxRegPair_def]
  have hnorm : boxRegEuclidPrimalNorm p (boxRegPair z y - boxRegPair z₀ 0) ^ 2 =
      (∑ j, p j * (z j - z₀ j) ^ 2) + ∑ i, y i ^ 2 := by
    rw [boxRegEuclidPrimalNorm_apply, Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    simp [boxRegPrimal_apply, boxRegDual_apply, boxRegPair_def]
  exact ⟨by rw [hbreg, hnorm], by rw [hbreg]; linarith [box_half_sq_le hp hp_sum hz hz₀]⟩

/-- Column `ℓ_2`-norm vector `τ_j = ‖A_{:j}‖_2` of `A : Matrix (Fin n) (Fin d) ℝ`. -/
noncomputable def boxRegColL2 {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) : ℝ :=
  l2NormVec (fun i ↦ A i j)
@[grind =] theorem boxRegColL2_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) :
    boxRegColL2 A j = l2NormVec (fun i ↦ A i j) := by rfl

private lemma boxRegDecomp_euclidDualNorm_sq_le {d n : ℕ} {p : Fin d → ℝ}
    (hp : ∀ j, 0 < p j) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (j : Fin d)
    (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 ≤
      (p j)⁻¹ * boxRegColL2 A j ^ 2 * (∑ i, boxRegDual (x - x') i ^ 2) +
        boxRegColL2 A j ^ 2 * boxRegPrimal (x - x') j ^ 2 := by
  have hsq : boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 =
      (p j)⁻¹ * dotProduct (fun i ↦ A i j) (boxRegDual (x - x')) ^ 2 +
        boxRegColL2 A j ^ 2 * boxRegPrimal (x - x') j ^ 2 := by
    rw [boxRegEuclidDualNorm_apply, Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (hp k).le) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), boxRegDecomp_diff_primal,
      boxRegDecomp_diff_dual, sum_inv_single_sq, boxRegColL2_apply, sq_l2NormVec]
    congr 1; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hcs : dotProduct (fun i ↦ A i j) (boxRegDual (x - x')) ^ 2 ≤
      boxRegColL2 A j ^ 2 * ∑ i, boxRegDual (x - x') i ^ 2 := by
    rw [boxRegColL2_apply, sq_l2NormVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A i j) (boxRegDual (x - x'))
  rw [hsq]; nlinarith [inv_nonneg.mpr (hp j).le]

/-- **Exact `‖τ‖_{2/5}` `Lpq` bound for Formulation B** (`boxRegBallDom` with weighted primal norm
and Euclidean dual norm): for `τ_j = ‖A_{:j}‖_2 > 0` and `p_j = q_j ∝ τ_j^{2/5}`,
`Lpq ≤ ‖τ‖_{2/5}` with constant `1`. -/
theorem isLpqBound_and_Lpq_le_boxRegBall_r25 {d n : ℕ} [NeZero d]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hτ : ∀ j : Fin d, 0 < boxRegColL2 A j) :
    let τ := boxRegColL2 A; let p := boxRegProb25 τ
    IsLpqBound (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
        (boxRegDecomp A b) p p (lpQuasiNormVec ((2 : ℝ) / 5) τ) ∧
      Lpq (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
        (boxRegDecomp A b) p p ≤ lpQuasiNormVec ((2 : ℝ) / 5) τ := by
  intro τ p; obtain ⟨_, hp_pos, _⟩ := isProbDist_boxRegProb25 hτ
  exact r25_Lpq_of_dual_bound (boxRegBallDom d n) A b τ hτ (boxRegEuclidPrimalNorm p)
    (boxRegEuclidDualNorm p) (fun u ↦ ∑ i, boxRegDual u i ^ 2)
    (fun u ↦ Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (fun j x x' ↦ boxRegDecomp_euclidDualNorm_sq_le hp_pos A b j x x')

/-- **Square-root sampling `Lpq` bound for Formulation B** (`p_j = q_j = impProbP τ j ∝ √τ_j`):
under weighted primal norm and Euclidean dual norm, `Lpq ≤ √d * ‖τ‖_{1/2}`. -/
theorem isLpqBound_and_Lpq_le_boxRegBall_half {d n : ℕ} [NeZero d]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hτ : ∀ j : Fin d, 0 < boxRegColL2 A j) :
    let τ := boxRegColL2 A; let p := impProbP τ
    IsLpqBound (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
        (boxRegDecomp A b) p p (Real.sqrt (d : ℝ) * lhalfNormVec τ) ∧
      Lpq (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
        (boxRegDecomp A b) p p ≤ Real.sqrt (d : ℝ) * lhalfNormVec τ := by
  intro τ p; have hp_pos := impProbP_pos hτ
  have hlhalf_eq : lhalfNormVec τ = (∑ j', Real.sqrt (τ j')) ^ 2 :=
    lhalfNormVec_of_nonneg fun j ↦ (hτ j).le
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hbound : IsLpqBound (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
      (boxRegDecomp A b) p p (Real.sqrt (d : ℝ) * lhalfNormVec τ) := by
    refine isLpqBound_iff.mpr
      ⟨mul_nonneg (Real.sqrt_nonneg _) (lhalfNormVec_nonneg _), fun x _ x' _ ↦ ?_⟩
    have hterm : ∀ j, (p j * p j ^ 2)⁻¹ *
          boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2 ≤
        lhalfNormVec τ ^ 2 * ((∑ i, boxRegDual (x - x') i ^ 2) +
          p j * boxRegPrimal (x - x') j ^ 2) := fun j ↦ by
      have hpj := hp_pos j
      have htau_sq : Real.sqrt (τ j) ^ 4 = τ j ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hτ j).le]
      have hratio : τ j ^ 2 / p j ^ 4 = lhalfNormVec τ ^ 2 := by
        rw [hlhalf_eq, show p j = Real.sqrt (τ j) / ∑ j', Real.sqrt (τ j') from
          impProbP_apply τ j, div_pow, htau_sq, div_div_eq_mul_div,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 (hτ j).ne')]; ring
      have hrew1 : (p j * p j ^ 2)⁻¹ * ((p j)⁻¹ * τ j ^ 2 * ∑ i, boxRegDual (x - x') i ^ 2) =
          (τ j ^ 2 / p j ^ 4) * ∑ i, boxRegDual (x - x') i ^ 2 := by field_simp [hpj.ne']
      have hrew2 : (p j * p j ^ 2)⁻¹ * (τ j ^ 2 * boxRegPrimal (x - x') j ^ 2) =
          p j * (τ j ^ 2 / p j ^ 4) * boxRegPrimal (x - x') j ^ 2 := by field_simp [hpj.ne']
      calc (p j * p j ^ 2)⁻¹ *
            boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2
            ≤ (p j * p j ^ 2)⁻¹ * ((p j)⁻¹ * τ j ^ 2 * (∑ i, boxRegDual (x - x') i ^ 2) +
                τ j ^ 2 * boxRegPrimal (x - x') j ^ 2) :=
              mul_le_mul_of_nonneg_left (boxRegDecomp_euclidDualNorm_sq_le hp_pos A b j x x')
                (inv_nonneg.mpr (mul_nonneg hpj.le (sq_nonneg _)))
        _ = lhalfNormVec τ ^ 2 * ((∑ i, boxRegDual (x - x') i ^ 2) +
            p j * boxRegPrimal (x - x') j ^ 2) := by rw [mul_add, hrew1, hrew2, hratio]; ring
    have hnorm_sq : boxRegEuclidPrimalNorm p (x - x') ^ 2 =
        (∑ j, p j * boxRegPrimal (x - x') j ^ 2) + ∑ i, boxRegDual (x - x') i ^ 2 :=
      Real.sq_sqrt (add_nonneg
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hwp_nn : 0 ≤ ∑ j, p j * boxRegPrimal (x - x') j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (sq_nonneg _)
    calc ∑ j, (p j * p j ^ 2)⁻¹ *
          boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j x') ^ 2
          ≤ ∑ j, lhalfNormVec τ ^ 2 * ((∑ i, boxRegDual (x - x') i ^ 2) +
              p j * boxRegPrimal (x - x') j ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = lhalfNormVec τ ^ 2 * ((d : ℝ) * (∑ i, boxRegDual (x - x') i ^ 2) +
            ∑ j, p j * boxRegPrimal (x - x') j ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ lhalfNormVec τ ^ 2 * ((d : ℝ) * ((∑ j, p j * boxRegPrimal (x - x') j ^ 2) +
            ∑ i, boxRegDual (x - x') i ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = (Real.sqrt (d : ℝ) * lhalfNormVec τ) ^ 2 * boxRegEuclidPrimalNorm p (x - x') ^ 2 := by
          rw [hnorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

private lemma lpq_ge_of_witness {d n : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {b : Fin n → ℝ}
    {p : Fin d → ℝ} {L₀ r : ℝ} (hL₀ : IsLpqBound (boxRegBallDom d n)
      (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p) (boxRegDecomp A b) p p L₀)
    {x y : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hx : x ∈ boxRegBallDom d n)
    (hy : y ∈ boxRegBallDom d n) (hpx : boxRegEuclidPrimalNorm p (x - y) ≠ 0)
    (hr : r = (∑ j : Fin d, (p j * p j ^ 2)⁻¹ *
      boxRegEuclidDualNorm p (boxRegDecomp A b j x - boxRegDecomp A b j y) ^ 2) /
      boxRegEuclidPrimalNorm p (x - y) ^ 2) :
    Real.sqrt r ≤ Lpq (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
      (boxRegDecomp A b) p p := by
  rw [Lpq_def]
  exact Real.sqrt_le_sqrt (le_csSup (bddAbove_lpqRatioSet_of_isLpqBound hL₀).1
    (mem_lpqRatioSet_iff.mpr ⟨x, hx, y, hy, hpx, hr⟩))

/-- **Statement-discrepancy counterexample for `main.tex:871`**: under the Euclidean dual norm
`boxRegEuclidDualNorm` and square-root weights `p = impProbP σ` / `impProbP τ`, literal
`Lpq ≤ ‖σ‖_{1/2}` fails already for `d = 1, n = 2` (`A₁ = [1; 1]ᵀ`, giving `1 < √2 ≤ Lpq`) and
even `Lpq ≤ ‖τ‖_{1/2}` fails for `d = 2, n = 1` (`A₂ = [1, 1]`, giving `4 < 4 √2 ≤ Lpq`). -/
theorem exists_boxRegBall_half_norm_counterexample :
    (∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ),
      (∀ j, 0 < boxRegColInfty A j) ∧ let σ := boxRegColInfty A; let p := impProbP σ
      lhalfNormVec σ < Real.sqrt 2 ∧ Real.sqrt 2 ≤ Lpq (boxRegBallDom 1 2)
        (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p) (boxRegDecomp A b) p p) ∧
    (∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ),
      (∀ j, 0 < boxRegColInfty A j) ∧ (∀ j, 0 < boxRegColL2 A j) ∧
      let σ := boxRegColInfty A; let τ := boxRegColL2 A; let p := impProbP τ
      lhalfNormVec σ = lhalfNormVec τ ∧ lhalfNormVec τ < 4 * Real.sqrt 2 ∧
        4 * Real.sqrt 2 ≤ Lpq (boxRegBallDom 2 1) (boxRegEuclidPrimalNorm p)
          (boxRegEuclidDualNorm p) (boxRegDecomp A b) p p) := by
  have hx0 : ∀ d n, (0 : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ∈ boxRegBallDom d n := fun _ _ ↦
    mem_boxRegBallDom_iff.mpr
      ⟨fun _ ↦ by simp [boxRegPrimal_apply], by simp [GameTheory.l1NormVec_def, boxRegDual_apply]⟩
  have h1_lt_sq2 : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨?_, ?_⟩
  · let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hσ₁ : ∀ j : Fin 1, boxRegColInfty A₁ j = 1 := fun j ↦ by
      rw [Subsingleton.elim j 0, boxRegColInfty_apply]
      exact le_antisymm (linftyNormVec_le_iff.mpr fun _ ↦ by norm_num [A₁])
        (by simpa [A₁] using le_linftyNormVec (fun i ↦ A₁ i 0) 0)
    have hσ_pos : ∀ j : Fin 1, 0 < boxRegColInfty A₁ j := fun j ↦ by rw [hσ₁ j]; exact zero_lt_one
    have hτ₁ : ∀ j : Fin 1, boxRegColL2 A₁ j = Real.sqrt 2 := fun j ↦ by
      rw [Subsingleton.elim j 0, boxRegColL2_apply, l2NormVec_apply]; simp [A₁]
    have hp₁ : ∀ j : Fin 1, impProbP (boxRegColInfty A₁) j = 1 := fun j ↦ by
      rw [Subsingleton.elim j 0, impProbP_apply, Fin.sum_univ_one]
      exact div_self (Real.sqrt_pos.mpr (hσ_pos 0)).ne'
    have hp₁_eq : impProbP (boxRegColInfty A₁) = impProbP (boxRegColL2 A₁) := by
      ext j; rw [Subsingleton.elim j 0, hp₁ 0, impProbP_apply, Fin.sum_univ_one]
      have hsq : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
      exact (div_self (by rw [hτ₁ 0]; exact hsq.ne')).symm
    let x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := boxRegPair (fun _ ↦ 1) 0
    have hx : x ∈ boxRegBallDom 1 2 := mem_boxRegBallDom_iff.mpr
      ⟨fun _ ↦ by simp [x], by simp [x, GameTheory.l1NormVec_apply]⟩
    have hpx : boxRegEuclidPrimalNorm (impProbP (boxRegColInfty A₁)) (x - 0) = 1 := by
      rw [sub_zero, boxRegEuclidPrimalNorm_apply, Fin.sum_univ_one, hp₁ 0]; simp [x]
    have hdx : boxRegEuclidDualNorm (impProbP (boxRegColInfty A₁))
        (boxRegDecomp A₁ 0 0 x - boxRegDecomp A₁ 0 0 0) ^ 2 = 2 := by
      rw [boxRegEuclidDualNorm_apply, boxRegDecomp_diff_primal, boxRegDecomp_diff_dual,
        Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun k _ ↦ by
          rw [Subsingleton.elim k 0, hp₁ 0]; positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        Fin.sum_univ_one, hp₁ 0]; simp [x, A₁, dotProduct]
    have hbdd := (isLpqBound_and_Lpq_le_boxRegBall_half A₁ 0
      (fun j ↦ by rw [hτ₁ j]; exact Real.sqrt_pos.mpr zero_lt_two)).1
    rw [← hp₁_eq] at hbdd
    refine ⟨A₁, 0, hσ_pos, ?_, lpq_ge_of_witness (r := 2) hbdd hx (hx0 1 2)
      (by rw [hpx]; exact one_ne_zero) (by rw [hpx, Fin.sum_univ_one, hp₁ 0, hdx]; norm_num)⟩
    rw [lhalfNormVec_of_nonneg (fun j ↦ (hσ_pos j).le), Fin.sum_univ_one, hσ₁ 0]
    simpa using h1_lt_sq2
  · let A₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    have hσ₂ : ∀ j : Fin 2, boxRegColInfty A₂ j = 1 := fun j ↦ by
      rw [boxRegColInfty_apply]
      exact le_antisymm (linftyNormVec_le_iff.mpr fun _ ↦ by norm_num [A₂])
        (by simpa [A₂] using le_linftyNormVec (fun i ↦ A₂ i j) 0)
    have hτ₂ : ∀ j : Fin 2, boxRegColL2 A₂ j = 1 := fun j ↦ by
      simp [boxRegColL2_apply, l2NormVec_apply, A₂]
    have hp₂ : ∀ j : Fin 2, impProbP (boxRegColL2 A₂) j = 1 / 2 := fun j ↦ by
      rw [impProbP_apply, Fin.sum_univ_two, hτ₂ 0, hτ₂ 1, hτ₂ j]; norm_num
    let x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := boxRegPair 0 (fun _ ↦ 1)
    have hx : x ∈ boxRegBallDom 2 1 := mem_boxRegBallDom_iff.mpr
      ⟨fun _ ↦ by simp [x], by simp [x, GameTheory.l1NormVec_apply]⟩
    have hpx : boxRegEuclidPrimalNorm (impProbP (boxRegColL2 A₂)) (x - 0) = 1 := by
      rw [sub_zero, boxRegEuclidPrimalNorm_apply]; simp [x]
    have hdx : ∀ j : Fin 2, boxRegEuclidDualNorm (impProbP (boxRegColL2 A₂))
        (boxRegDecomp A₂ 0 j x - boxRegDecomp A₂ 0 j 0) ^ 2 = 2 := fun j ↦ by
      rw [boxRegEuclidDualNorm_apply, boxRegDecomp_diff_primal, boxRegDecomp_diff_dual,
        Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (by
          rw [hp₂ k]; norm_num)) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        sum_inv_single_sq, hp₂ j]; simp [x, A₂, dotProduct]
    have hbdd := (isLpqBound_and_Lpq_le_boxRegBall_half A₂ 0
      (fun j ↦ by rw [hτ₂ j]; exact zero_lt_one)).1
    have hle := lpq_ge_of_witness (r := 32) hbdd hx (hx0 2 1) (by rw [hpx]; exact one_ne_zero)
      (by rw [hpx, Fin.sum_univ_two, hdx 0, hdx 1, hp₂ 0, hp₂ 1]; norm_num)
    have h32 : 4 * Real.sqrt 2 = Real.sqrt 32 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    refine ⟨A₂, 0, fun j ↦ by rw [hσ₂ j]; exact zero_lt_one,
      fun j ↦ by rw [hτ₂ j]; exact zero_lt_one,
      congrArg lhalfNormVec (funext fun j ↦ by rw [hσ₂ j, hτ₂ j]), ?_, h32 ▸ hle⟩
    rw [lhalfNormVec_of_nonneg (fun j ↦ by rw [hτ₂ j]; exact zero_le_one)]
    simp only [hτ₂, Real.sqrt_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; norm_num; linarith

end BoxBallFormulation

/-! ### 5. Section 4.4 — Least Absolute Deviation (`sec:apps-LAD`) -/

section LeastAbsoluteDeviation

/-- Primal projection `z ∈ ℝ^d` of a stacked LAD point `x = (z, y)`. -/
def ladPrimal {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin d → ℝ := fun j ↦ x (.inl j)
@[grind =] theorem ladPrimal_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (j : Fin d) : ladPrimal x j = x (.inl j) := by rfl

/-- Dual projection `y ∈ ℝ^n` of a stacked LAD point `x = (z, y)`. -/
def ladDual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin n → ℝ := fun i ↦ x (.inr i)
@[grind =] theorem ladDual_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (i : Fin n) : ladDual x i = x (.inr i) := by rfl

/-- Stacked primal–dual constructor `(z, y) ∈ EuclideanSpace ℝ (Fin d ⊕ Fin n)` for LAD. -/
def ladPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim z y)
theorem ladPair_def {d n : ℕ} :
    ladPair (d := d) (n := n) = fun z y ↦ WithLp.toLp 2 (Sum.elim z y) := by rfl
@[simp, grind =] theorem ladPrimal_ladPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    ladPrimal (ladPair z y) = z := by rfl
@[simp, grind =] theorem ladDual_ladPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    ladDual (ladPair z y) = y := by rfl
@[simp, grind =] theorem ladPair_primal_dual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ladPair (ladPrimal x) (ladDual x) = x := by ext (j | i) <;> rfl

/-- LAD primal–dual domain `ℝ^d × [-1, 1]^n` (`eq:least-abs-dev-min-max`). -/
def ladDom (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) :=
  { x | ∀ i : Fin n, |ladDual x i| ≤ 1 }
@[grind =] theorem mem_ladDom_iff {d n : ℕ} {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} :
    x ∈ ladDom d n ↔ ∀ i : Fin n, |ladDual x i| ≤ 1 := by rfl

/-- LAD saddle-point operator `F(z, y) = (Aᵀ y, -(A z - b))`. -/
def ladOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  ladPair (Aᵀ *ᵥ ladDual x) (-(A *ᵥ ladPrimal x - b))
@[grind =] theorem ladOp_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ladOp A b x = ladPair (Aᵀ *ᵥ ladDual x) (-(A *ᵥ ladPrimal x - b)) := by rfl

/-- `ladOp A b` is monotone on `ladDom d n`. -/
theorem isMonotoneOperatorOn_ladOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    GameTheory.IsMonotoneOperatorOn (ladDom d n) (ladOp A b) :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ x' _ ↦
    le_of_eq (skew_affine_inner_zero A b x x').symm

/-- Exact bilinear gap identity for `ladOp A b` with `g = 0`. -/
theorem gmviGap_ladOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (xBar u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : gmviGap (ladOp A b) 0 xBar u =
      dotProduct (A *ᵥ ladPrimal xBar - b) (ladDual u) -
      dotProduct (A *ᵥ ladPrimal u - b) (ladDual xBar) := gmviGap_skew_affine A b xBar u

/-- Sign dual vector `y_i ∈ {-1, 1}` matching the signs of `A zBar - b` (`main.tex:906`). -/
noncomputable def ladSignDual {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (zBar : Fin d → ℝ) (i : Fin n) : ℝ := if 0 ≤ (A *ᵥ zBar - b) i then 1 else -1
@[grind =] theorem ladSignDual_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (zBar : Fin d → ℝ) (i : Fin n) :
    ladSignDual A b zBar i = if 0 ≤ (A *ᵥ zBar - b) i then 1 else -1 := by rfl

/-- **LAD optimality-gap bridge and squared-distance identity** (`main.tex:906–917`): for
`xBar ∈ ladDom d n` and `zStar, z₀ ∈ ℝ^d`, setting `ySign = ladSignDual A b (ladPrimal xBar)`
gives `ladPair zStar ySign ∈ ladDom d n`,
`‖A zBar - b‖_1 - ‖A zStar - b‖_1 ≤ gmviGap (ladOp A b) 0 xBar (ladPair zStar ySign)`, and
`‖ladPair zStar ySign - ladPair z₀ 0‖^2 = ‖zStar - z₀‖_2^2 + n`. -/
theorem lad_l1_gap_le_gmviGap_and_dist_sq {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) {xBar : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hxBar : xBar ∈ ladDom d n)
    (zStar z₀ : Fin d → ℝ) :
    let ySign := ladSignDual A b (ladPrimal xBar)
    ladPair zStar ySign ∈ ladDom d n ∧
    GameTheory.l1NormVec (A *ᵥ ladPrimal xBar - b) - GameTheory.l1NormVec (A *ᵥ zStar - b) ≤
      gmviGap (ladOp A b) 0 xBar (ladPair zStar ySign) ∧
    ‖ladPair zStar ySign - ladPair z₀ 0‖ ^ 2 =
      ‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ) ∧
    bregmanDivergence (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (ladPair zStar ySign) (ladPair z₀ 0) =
      (1 / 2 : ℝ) * (‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ)) := by
  intro ySign
  have hy_abs : ∀ i, |ySign i| = 1 := fun i ↦ by
    dsimp only [ySign]; rw [ladSignDual_apply]; split_ifs <;> norm_num
  have hmem : ladPair zStar ySign ∈ ladDom d n :=
    mem_ladDom_iff.mpr fun i ↦ by rw [ladDual_ladPair, hy_abs i]
  have hdot1 : dotProduct (A *ᵥ ladPrimal xBar - b) ySign =
      GameTheory.l1NormVec (A *ᵥ ladPrimal xBar - b) := by
    rw [dotProduct, GameTheory.l1NormVec_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ySign]; rw [ladSignDual_apply]; split_ifs with h <;>
      [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (not_le.mp h)]]
  have hdot2 : dotProduct (A *ᵥ zStar - b) (ladDual xBar) ≤
      GameTheory.l1NormVec (A *ᵥ zStar - b) := by
    rw [dotProduct, GameTheory.l1NormVec_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (A *ᵥ zStar - b) i * ladDual xBar i
          ≤ |(A *ᵥ zStar - b) i| * |ladDual xBar i| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |(A *ᵥ zStar - b) i| * 1 := mul_le_mul_of_nonneg_left (hxBar i) (abs_nonneg _)
      _ = |(A *ᵥ zStar - b) i| := mul_one _
  have hdist : ‖ladPair zStar ySign - ladPair z₀ (0 : Fin n → ℝ)‖ ^ 2 =
      ‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ) := by
    let w : EuclideanSpace ℝ (Fin d ⊕ Fin n) := ladPair zStar ySign - ladPair z₀ (0 : Fin n → ℝ)
    change ‖w‖ ^ 2 = _; rw [norm_sq_sum_euclidean, EuclideanSpace.norm_sq_eq]
    have hp : ∑ j : Fin d, w (.inl j) ^ 2 =
        ∑ j : Fin d, ‖(WithLp.toLp 2 zStar - WithLp.toLp 2 z₀) j‖ ^ 2 := Finset.sum_congr rfl
      fun _ _ ↦ by
        simp only [w, PiLp.sub_apply, ladPair_def, Sum.elim_inl, Real.norm_eq_abs, sq_abs]
    have hd : ∑ i : Fin n, w (.inr i) ^ 2 = (n : ℝ) := by
      have h1 : ∀ i, w (.inr i) ^ 2 = 1 := fun i ↦ by
        have hw : w (.inr i) = ySign i := by simp [w, ladPair_def]
        rw [hw, ← sq_abs, hy_abs i, one_pow]
      simp [h1]
    rw [hp, hd]
  refine ⟨hmem, ?_, hdist, by rw [bregmanDivergence_half_norm_sq, hdist]⟩
  rw [gmviGap_ladOp, ladPrimal_ladPair, ladDual_ladPair, hdot1]; linarith

/-- Statement-discrepancy witness for the literal unscaled LAD summand (`main.tex:889–892`): on
`1 × 2` matrix `A = [1, 1]` and `b = [1]`, summing `(A_{ij} y_i e_j, -(A_{ij} z_j - b_i) e_i)`
over the two nonzero entries adds `b_0` twice (`2 ≠ 1`). -/
theorem exists_lad_literal_decomp_sum_ne :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)),
      x ∈ ladDom 2 1 ∧ (∀ i j, A i j ≠ 0) ∧
      (∑ i : Fin 1, ∑ j : Fin 2,
        ladPair ((A i j * ladDual x i) • Pi.single j 1)
          (-(A i j * ladPrimal x j - b i) • Pi.single i 1)) ≠ ladOp A b x := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1; let x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := ladPair 0 0
  refine ⟨A, b, x, mem_ladDom_iff.mpr fun _ ↦ by simp [x],
    fun _ _ ↦ by simp [A], fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (.inr 0)) heq
  simp [A, b, x, ladOp_apply, ladPair_def, mulVec, dotProduct,
    ladPrimal_apply, ladDual_apply] at h0

/-- Number of nonzero entries in row `i` of `A : Matrix (Fin n) (Fin d) ℝ`. -/
noncomputable def ladRowNnz {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin d ↦ A i j ≠ 0).card

/-- Nonzero support `{(i, j) | A i j ≠ 0}` of `A : Matrix (Fin n) (Fin d) ℝ` (`nnz(A)`). -/
noncomputable def ladSupport {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    Finset (Fin n × Fin d) := by
  classical exact Finset.univ.filter fun ij ↦ A ij.1 ij.2 ≠ 0
@[simp, grind =] theorem mem_ladSupport_iff {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (ij : Fin n × Fin d) : ij ∈ ladSupport A ↔ A ij.1 ij.2 ≠ 0 := by classical simp [ladSupport]

/-- Enumeration index `(i, j)` of the `idx`-th nonzero entry in `ladSupport A`. -/
noncomputable def ladSupportIdx {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin (ladSupport A).card) : Fin n × Fin d := ((ladSupport A).equivFin.symm idx).1
theorem ladSupportIdx_mem {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin (ladSupport A).card) : ladSupportIdx A idx ∈ ladSupport A :=
  ((ladSupport A).equivFin.symm idx).2

/-- Repaired `nnz(A)` sparse summand decomposition for LAD (`main.tex:889–895`): each nonzero
entry `(i, j)` contributes `(A_{ij} y_i e_j, -(A_{ij} z_j - b_i / nnz(A_{i:})) e_i)`. -/
noncomputable def ladSummand {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (idx : Fin (ladSupport A).card) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  let ij := ladSupportIdx A idx
  ladPair ((A ij.1 ij.2 * ladDual x ij.1) • Pi.single ij.2 1)
    (-(A ij.1 ij.2 * ladPrimal x ij.2 - b ij.1 / (ladRowNnz A ij.1 : ℝ)) • Pi.single ij.1 1)
@[grind =] theorem ladSummand_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (idx : Fin (ladSupport A).card) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ladSummand A b idx x = let ij := ladSupportIdx A idx
      ladPair ((A ij.1 ij.2 * ladDual x ij.1) • Pi.single ij.2 1)
        (-(A ij.1 ij.2 * ladPrimal x ij.2 - b ij.1 / (ladRowNnz A ij.1 : ℝ)) •
          Pi.single ij.1 1) := by rfl

/-- Vector of nonzero entry magnitudes `|A_{ij}|` indexed by `Fin (ladSupport A).card`. -/
noncomputable def ladLipVec {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin (ladSupport A).card) : ℝ := |A (ladSupportIdx A idx).1 (ladSupportIdx A idx).2|
@[grind =] theorem ladLipVec_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin (ladSupport A).card) :
    ladLipVec A idx = |A (ladSupportIdx A idx).1 (ladSupportIdx A idx).2| := by rfl

private lemma sum_ladSupportIdx {d n : ℕ} {M : Type*} [AddCommMonoid M]
    (A : Matrix (Fin n) (Fin d) ℝ) (f : Fin n × Fin d → M) :
    ∑ idx : Fin (ladSupport A).card, f (ladSupportIdx A idx) = ∑ ij ∈ ladSupport A, f ij := by
  rw [← Equiv.sum_comp (ladSupport A).equivFin (fun idx ↦ f (ladSupportIdx A idx))]
  simpa [ladSupportIdx] using Finset.sum_attach (ladSupport A) f

/-- Whenever every zero row `i` of `A` satisfies `b i = 0`, `ladSummand A b` is an exact
`nnz(A)`-term finite-sum decomposition of `ladOp A b` on `ladDom d n`. -/
theorem isFiniteSumDecomp_ladSummand {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, ladRowNnz A i = 0 → b i = 0) :
    IsFiniteSumDecomp (ladDom d n) (ladOp A b) (ladSummand A b) := by
  classical
  rw [isFiniteSumDecomp_iff]; intro x _; ext (k | r)
  · have h1 : (∑ idx, ladSummand A b idx x) (.inl k) = ∑ ij ∈ ladSupport A,
        ((A ij.1 ij.2 * ladDual x ij.1) • Pi.single ij.2 1) k := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_ladSupportIdx A fun ij ↦ ((A ij.1 ij.2 * ladDual x ij.1) • Pi.single ij.2 1) k
    have h2 := Finset.sum_subset (Finset.subset_univ (ladSupport A)) fun ij _ hij ↦ by
      simp [not_not.mp ((mem_ladSupport_iff A ij).not.mp hij)]
        (f := fun ij : Fin n × Fin d ↦ ((A ij.1 ij.2 * ladDual x ij.1) • Pi.single ij.2 (1 : ℝ)) k)
    rw [h1, h2, Fintype.sum_prod_type]
    simp [ladOp_apply, ladPair_def, mulVec, dotProduct, Pi.single_apply, mul_ite,
      Matrix.transpose_apply]
  · have h1 : (∑ idx, ladSummand A b idx x) (.inr r) = ∑ ij ∈ ladSupport A, (-(A ij.1 ij.2 *
        ladPrimal x ij.2 - b ij.1 / (ladRowNnz A ij.1 : ℝ)) • Pi.single ij.1 (1 : ℝ)) r := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; exact sum_ladSupportIdx A fun ij ↦
        (-(A ij.1 ij.2 * ladPrimal x ij.2 - b ij.1 / (ladRowNnz A ij.1 : ℝ)) • Pi.single ij.1 1) r
    have hsplit : ∑ ij ∈ ladSupport A, (-(A ij.1 ij.2 * ladPrimal x ij.2 - b ij.1 /
          (ladRowNnz A ij.1 : ℝ)) • Pi.single ij.1 (1 : ℝ)) r =
        (∑ ij ∈ ladSupport A, -(A ij.1 ij.2 * ladPrimal x ij.2) *
          (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r) + ∑ ij ∈ ladSupport A,
          (b ij.1 / (ladRowNnz A ij.1 : ℝ)) * (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hA : ∑ ij ∈ ladSupport A, -(A ij.1 ij.2 * ladPrimal x ij.2) *
        (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r = -(A *ᵥ ladPrimal x) r := by
      have hfull : ∑ ij ∈ ladSupport A, -(A ij.1 ij.2 * ladPrimal x ij.2) *
          (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r = ∑ ij : Fin n × Fin d,
            -(A ij.1 ij.2 * ladPrimal x ij.2) * (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r :=
        Finset.sum_subset (Finset.subset_univ _) fun ij _ hij ↦ by
          simp [not_not.mp ((mem_ladSupport_iff A ij).not.mp hij)]
      rw [hfull, Fintype.sum_prod_type]
      simp [mulVec, dotProduct, Pi.single_apply, mul_ite, Finset.sum_neg_distrib]
    have hb_part : ∑ ij ∈ ladSupport A, (b ij.1 / (ladRowNnz A ij.1 : ℝ)) *
        (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r = b r := by
      have hcard : (Finset.univ.filter fun j : Fin d ↦ A r j ≠ 0).card = ladRowNnz A r := rfl
      rw [show ∑ ij ∈ ladSupport A, (b ij.1 / (ladRowNnz A ij.1 : ℝ)) *
          (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r = ∑ ij : Fin n × Fin d, if ij ∈ ladSupport A then
          (b ij.1 / (ladRowNnz A ij.1 : ℝ)) * (Pi.single ij.1 (1 : ℝ) : Fin n → ℝ) r else 0
        from by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
        Fintype.sum_prod_type, Finset.sum_eq_single r _ fun hr ↦ absurd (Finset.mem_univ r) hr]
      · simp_rw [mem_ladSupport_iff, Pi.single_eq_same, mul_one, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, hcard]
        by_cases h0 : ladRowNnz A r = 0
        · rw [h0, hb r h0]; simp
        · exact mul_div_cancel₀ (b r) (Nat.cast_ne_zero.mpr h0)
      · intro i _ hir; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hir]
    rw [h1, hsplit, hA, hb_part]
    simp only [ladOp_apply, ladPair_def, Sum.elim_inr, Pi.neg_apply, Pi.sub_apply]; ring

/-- **Component Euclidean Lipschitzness of `ladSummand A b`** (`main.tex:897`): each
sparse summand `ladSummand A b idx` is `|A_{ij}|`-Lipschitz wrt the Euclidean norm. -/
theorem isCompLipschitz_ladSummand {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    IsCompLipschitz (ladDom d n) norm norm (ladSummand A b) (ladLipVec A) := by
  rw [isCompLipschitz_iff]; intro idx; set ij := ladSupportIdx A idx
  refine ⟨abs_nonneg _, fun x _ x' _ ↦ ?_⟩
  rw [ladLipVec_apply, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
    norm_sq_sum_euclidean, mul_pow, norm_sq_sum_euclidean]
  have hp : ∑ j, (ladSummand A b idx x - ladSummand A b idx x') (.inl j) ^ 2 =
      A ij.1 ij.2 ^ 2 * (x (.inr ij.1) - x' (.inr ij.1)) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ (by
      simp only [PiLp.sub_apply, ladSummand_apply, ladPair_def, Sum.elim_inl, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ladDual_apply]
      split_ifs <;> ring : (ladSummand A b idx x - ladSummand A b idx x') (.inl j) ^ 2 =
        if j = ij.2 then A ij.1 ij.2 ^ 2 * (x (.inr ij.1) - x' (.inr ij.1)) ^ 2 else 0)]; simp
  have hd : ∑ i, (ladSummand A b idx x - ladSummand A b idx x') (.inr i) ^ 2 =
      A ij.1 ij.2 ^ 2 * (x (.inl ij.2) - x' (.inl ij.2)) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      simp only [PiLp.sub_apply, ladSummand_apply, ladPair_def, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ladPrimal_apply]
      split_ifs <;> ring : (ladSummand A b idx x - ladSummand A b idx x') (.inr i) ^ 2 =
        if i = ij.1 then A ij.1 ij.2 ^ 2 * (x (.inl ij.2) - x' (.inl ij.2)) ^ 2 else 0)]; simp
  rw [hp, hd, sq_abs]
  have h1 := Finset.single_le_sum (f := fun j ↦ (x - x') (.inl j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ ij.2)
  have h2 := Finset.single_le_sum (f := fun i ↦ (x - x') (.inr i) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ ij.1)
  simp only [PiLp.sub_apply] at h1 h2 ⊢; dsimp only [ij] at h1 h2 hp hd ⊢
  nlinarith [sq_nonneg (A (ladSupportIdx A idx).1 (ladSupportIdx A idx).2)]

/-- `lhalfNormVec (ladLipVec A)` equals `‖vec(A)‖_{1/2} = (∑_{i, j} √|A_{ij}|)^2`. -/
theorem lad_lhalfNormVec_eq_vec {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    lhalfNormVec (ladLipVec A) = (∑ i : Fin n, ∑ j : Fin d, Real.sqrt |A i j|) ^ 2 := by
  rw [lhalfNormVec_apply]; congr 1
  calc ∑ idx, Real.sqrt |ladLipVec A idx|
        = ∑ idx, Real.sqrt |A (ladSupportIdx A idx).1 (ladSupportIdx A idx).2| :=
          Finset.sum_congr rfl fun idx _ ↦ by rw [ladLipVec_apply, abs_abs]
    _ = ∑ ij ∈ ladSupport A, Real.sqrt |A ij.1 ij.2| :=
          sum_ladSupportIdx A (fun ij ↦ Real.sqrt |A ij.1 ij.2|)
    _ = ∑ ij : Fin n × Fin d, Real.sqrt |A ij.1 ij.2| :=
          Finset.sum_subset (Finset.subset_univ _) fun ij _ hij ↦ by
            simp [not_not.mp ((mem_ladSupport_iff A ij).not.mp hij)]
    _ = ∑ i : Fin n, ∑ j : Fin d, Real.sqrt |A i j| := Fintype.sum_prod_type _

/-- **Importance-sampling `Lpq` bound for sparse LAD (`main.tex:897–901`)**: whenever `A` has at
least one nonzero entry, `Lpq ≤ 4 * ‖vec(A)‖_{1/2}` under `impProbQ (ladLipVec A)`. -/
theorem isLpqBound_and_Lpq_le_ladSummand_impProbQ {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (hA : ∃ i j, A i j ≠ 0) :
    let q := impProbQ (ladLipVec A)
    let vecHalf := (∑ i : Fin n, ∑ j : Fin d, Real.sqrt |A i j|) ^ 2
    IsLpqBound (ladDom d n) norm norm (ladSummand A b) q q (4 * vecHalf) ∧
      Lpq (ladDom d n) norm norm (ladSummand A b) q q ≤ 4 * vecHalf := by
  intro q vecHalf; obtain ⟨i₀, j₀, hne⟩ := hA
  let idx₀ : Fin (ladSupport A).card :=
    (ladSupport A).equivFin ⟨(i₀, j₀), (mem_ladSupport_iff A (i₀, j₀)).mpr hne⟩
  have hpos : ∃ idx, 0 < ladLipVec A idx :=
    ⟨idx₀, by rw [ladLipVec_apply, ladSupportIdx]; simpa [idx₀] using abs_pos.mpr hne⟩
  have hres := isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz
    TauCeti.isDualNormPair_norm hpos (isCompLipschitz_ladSummand A b)
  rwa [lad_lhalfNormVec_eq_vec A] at hres

/-- Joint intended-domain non-vacuity witness for Sections 4.3 and 4.4 on `A = diag(4, 1)`. -/
theorem exists_boxReg_and_lad_nonuniform_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      (∀ j : Fin 2, 0 < boxRegColInfty A j) ∧
      (∀ i : Fin 2, ladRowNnz A i = 0 → b i = 0) ∧ (∃ i j, A i j ≠ 0) ∧
      IsFiniteSumDecomp (boxSimplexDom 2 2) (boxRegOp A b) (boxRegDecomp A b) ∧
      Lpq (boxSimplexDom 2 2) (boxSimplexPrimalNorm (boxRegProb25 (boxRegColInfty A)))
        (boxSimplexDualNorm (boxRegProb25 (boxRegColInfty A))) (boxRegDecomp A b)
        (boxRegProb25 (boxRegColInfty A)) (boxRegProb25 (boxRegColInfty A)) ≤
        lpQuasiNormVec ((2 : ℝ) / 5) (boxRegColInfty A) ∧
      IsFiniteSumDecomp (ladDom 2 2) (ladOp A b) (ladSummand A b) ∧
      Lpq (ladDom 2 2) norm norm (ladSummand A b)
        (impProbQ (ladLipVec A)) (impProbQ (ladLipVec A)) ≤
        4 * (∑ i : Fin 2, ∑ j : Fin 2, Real.sqrt |A i j|) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 4 else 1) else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hσ : ∀ j : Fin 2, 0 < boxRegColInfty A j := fun j ↦ by
    fin_cases j
    · rw [boxRegColInfty_apply]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
        (by simpa [A] using le_linftyNormVec (fun i ↦ A i 0) 0)
    · rw [boxRegColInfty_apply]
      exact lt_of_lt_of_le zero_lt_one
        (by simpa [A] using le_linftyNormVec (fun i ↦ A i 1) 1)
  have hrow : ∀ i : Fin 2, ladRowNnz A i = 0 → b i = 0 := fun i hi ↦ by
    exfalso; classical
    have hpos : 0 < ladRowNnz A i := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by fin_cases i <;> simp [A]⟩⟩
    omega
  exact ⟨A, b, hσ, hrow, ⟨0, 0, by simp [A]⟩, isFiniteSumDecomp_boxRegDecomp A b _,
    (isLpqBound_and_Lpq_le_boxSimplex_r25 A b hσ).2, isFiniteSumDecomp_ladSummand A b hrow,
    (isLpqBound_and_Lpq_le_ladSummand_impProbQ A b ⟨0, 0, by simp [A]⟩).2⟩

end LeastAbsoluteDeviation

end Papers.arxiv_2411_00979
