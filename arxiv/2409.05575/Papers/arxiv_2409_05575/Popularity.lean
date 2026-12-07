module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Communication in Multiplex Transportation Networks", arXiv:2409.05575,
   https://arxiv.org/abs/2409.05575. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import Papers.arxiv_2409_05575.Multiplex
public import Papers.arxiv_2409_05575.Sensitivity

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Multiplex Total, Perron, and Structured Perron Communicability

This module formalizes the popularity approach to multiplex communication from Sections 1, 4, 4.2,
and 5.1 of Silvia Noschese and Lothar Reichel, *Communication in Multiplex Transportation
Networks* (`arXiv:2409.05575`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05575.expTail_one_real`,
  `Papers.arxiv_2409_05575.expTail_one_real_nonneg`,
  `Papers.arxiv_2409_05575.expTail_one_real_pos`,
  `Papers.arxiv_2409_05575.expTail_one_real_mono`,
  `Papers.arxiv_2409_05575.abs_expTail_one_real_le`: scalar `expTail 1` formula,
  nonnegativity, strict positivity, monotonicity, and absolute-value bound.
* `Papers.arxiv_2409_05575.totalComm`, `Papers.arxiv_2409_05575.perronComm`,
  `Papers.arxiv_2409_05575.structPerronComm`: multiplex total communicability, Perron
  communicability, and structured Perron communicability, with `totalComm_eq_tsum`, nonnegativity,
  and positivity.
* `Papers.arxiv_2409_05575.expTail_perronRoot_le_perronComm`,
  `Papers.arxiv_2409_05575.perronComm_le_mul_expTail_perronRoot`, and
  `Papers.arxiv_2409_05575.perronComm_bounds`: sharp bounds `exp_0(ρ) ≤ Pc_B(γ) ≤ NL exp_0(ρ)`.
* `Papers.arxiv_2409_05575.structPerronComm_le_perronComm` and
  `Papers.arxiv_2409_05575.structPerronComm_le_mul_structPerronCond_div`: structured
  communicability monotonicity and condition-number refinement.
* `Papers.arxiv_2409_05575.perronProj`,
  `Papers.arxiv_2409_05575.totalComm_sub_perronCond_mul_perronComm_eq`,
  `Papers.arxiv_2409_05575.abs_totalComm_sub_perronCond_mul_perronComm_le`,
  `Papers.arxiv_2409_05575.abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable`,
  `Papers.arxiv_2409_05575.abs_totalComm_sub_perronCond_mul_perronComm_div_le_of_diagonalizable`:
  rank-1 biorthogonal Perron projector decomposition and quantitative spectral-gap bounds.
* `Papers.arxiv_2409_05575.perronCond_supraAdj_eq_one_of_isSymm`,
  `Papers.arxiv_2409_05575.totalComm_eq_perronComm_add_sum_of_isSymm`,
  `Papers.arxiv_2409_05575.abs_totalComm_sub_perronComm_le_of_isSymm`,
  `Papers.arxiv_2409_05575.abs_totalComm_sub_perronComm_div_perronComm_le_of_isSymm`:
  undirected specialization `κ(ρ) = 1`, exact eigenbasis expansion, and sharp `(NL - 1)` bounds.
* `Papers.arxiv_2409_05575.totalComm_finOne`,
  `Papers.arxiv_2409_05575.perronRoot_supraAdj_finOne`,
  `Papers.arxiv_2409_05575.perronCond_supraAdj_finOne`,
  `Papers.arxiv_2409_05575.structPerronCond_supraAdj_finOne`,
  `Papers.arxiv_2409_05575.perronComm_finOne`,
  `Papers.arxiv_2409_05575.structPerronComm_finOne`: single-layer (`L = 1`) reduction.
* `Papers.arxiv_2409_05575.witnessA`, `Papers.arxiv_2409_05575.witnessA_properties`,
  `Papers.arxiv_2409_05575.witnessSymmA`, `Papers.arxiv_2409_05575.witnessSymmA_properties`:
  non-degenerate concrete 2-layer multiplex witnesses.

## Source correspondence

* Section 1 (lines 216–220 of `main.tex`) and Section 4 (lines
  631–642): `totalComm`, `totalComm_eq_tsum`, `perronComm`.
* Section 4, Proposition 9 (`t_appr`, lines 644–658): `perronProj`,
  `totalComm_sub_perronCond_mul_perronComm_eq`,
  `abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable`,
  `perronCond_supraAdj_eq_one_of_isSymm`, `totalComm_eq_perronComm_add_sum_of_isSymm`,
  `abs_totalComm_sub_perronComm_le_of_isSymm`, and relative-error corollaries.
* Section 4, Proposition 10 (`bou_p`, lines 659–668): `expTail_perronRoot_le_perronComm`,
  `perronComm_le_mul_expTail_perronRoot`, `perronComm_bounds`.
* Section 4.2, Propositions 11 and 12 (lines 724–758): `structPerronComm`,
  `structPerronComm_le_perronComm`, `structPerronComm_le_mul_structPerronCond_div`.
* Section 5.1 (lines 770–773): `totalComm_finOne`, `perronRoot_supraAdj_finOne`,
  `perronCond_supraAdj_finOne`, `structPerronCond_supraAdj_finOne`, `perronComm_finOne`,
  `structPerronComm_finOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_05575

open scoped Matrix InnerProductSpace

/-! ### 1. Scalar exponential-tail helpers and bilinear all-ones sums -/

section Helpers

private theorem dotProduct_one_mulVec_one {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ (fun _ ↦ 1)) = ∑ i : ι, ∑ j : ι, M i j := by
  simp [dotProduct, Matrix.mulVec]

private noncomputable def allOnesCLM (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun M ↦ (fun _ ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ (fun _ ↦ 1))
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  cont := by
    change Continuous (fun M : Matrix ι ι ℝ ↦ ∑ p : ι, 1 * ∑ q : ι, M p q * 1); fun_prop

private theorem hasSum_allOnesCLM_expTail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ *
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((M ^ (k + 1)) *ᵥ (fun _ ↦ 1))))
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 M *ᵥ (fun _ ↦ 1))) := by
  refine ((NormedSpace.matrix_hasSum_expTail 1 M).map (allOnesCLM ι)
    (allOnesCLM ι).continuous).congr_fun fun k ↦ ?_
  have hsmul : (((k + 1).factorial : ℚ)⁻¹) • M ^ (k + 1) =
      (((k + 1).factorial : ℝ)⁻¹) • M ^ (k + 1) := by ext i j; simp [Rat.smul_def]
  rw [Function.comp_apply, hsmul, (allOnesCLM ι).map_smul]; rfl

private theorem abs_dotProduct_one_mulVec_one_le_l2_opNorm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    |(fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ (fun _ ↦ 1))| ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hu_sq : ‖u‖ ^ 2 = (Fintype.card ι : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
  have hinner : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ (fun _ ↦ 1)) = ⟪u, M.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hinner]
  calc |⟪u, M.toEuclideanLin u⟫_ℝ| ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖M‖ * ‖u‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec u) (norm_nonneg u)
    _ = (Fintype.card ι : ℝ) * ‖M‖ := by rw [← hu_sq]; ring

/-- Formula for the first scalar exponential tail `expTail 1 r = Real.exp r - 1`. -/
theorem expTail_one_real (r : ℝ) : NormedSpace.expTail 1 r = Real.exp r - 1 := by
  rw [NormedSpace.expTail_eq_sub_sum ℝ 1 r, Finset.range_one, Finset.sum_singleton,
    Real.exp_eq_exp_ℝ]; simp

/-- Nonnegativity of `NormedSpace.expTail 1 r` for `0 ≤ r`. -/
theorem expTail_one_real_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ NormedSpace.expTail 1 r := by
  rw [expTail_one_real]; linarith [Real.one_le_exp hr]

/-- Strict positivity of `NormedSpace.expTail 1 r` for `0 < r`. -/
theorem expTail_one_real_pos {r : ℝ} (hr : 0 < r) : 0 < NormedSpace.expTail 1 r := by
  rw [expTail_one_real]; linarith [Real.one_lt_exp_iff.mpr hr]

/-- Monotonicity of `NormedSpace.expTail 1` on `ℝ`. -/
theorem expTail_one_real_mono {r s : ℝ} (hrs : r ≤ s) :
    NormedSpace.expTail 1 r ≤ NormedSpace.expTail 1 s := by
  rw [expTail_one_real, expTail_one_real]; linarith [Real.exp_le_exp.mpr hrs]

/-- Scalar absolute-value bound `|expTail 1 t| ≤ expTail 1 |t|` on `ℝ`. -/
theorem abs_expTail_one_real_le (t : ℝ) :
    |NormedSpace.expTail 1 t| ≤ NormedSpace.expTail 1 |t| := by
  rw [expTail_one_real, expTail_one_real, abs_le]
  refine ⟨?_, sub_le_sub_right (Real.exp_le_exp.mpr (le_abs_self t)) 1⟩
  have hdiv : 0 ≤ ((Real.exp |t| - 1) ^ 2) / Real.exp |t| :=
    div_nonneg (sq_nonneg _) (Real.exp_pos |t|).le
  have hid : ((Real.exp |t| - 1) ^ 2) / Real.exp |t| =
      Real.exp |t| + Real.exp (-|t|) - 2 := by rw [Real.exp_neg]; field_simp; ring
  linarith [Real.exp_le_exp.mpr (neg_abs_le t)]

private theorem norm_expTail_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) : ‖NormedSpace.expTail 1 a‖ ≤ NormedSpace.expTail 1 ‖a‖ := by
  have hle (k : ℕ) : ‖(((k + 1).factorial : ℚ)⁻¹) • a ^ (k + 1)‖ ≤
      ‖a‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' a (Nat.succ_pos k)) (Nat.cast_nonneg _)
  have hnsum : Summable fun k : ℕ ↦ ‖(((k + 1).factorial : ℚ)⁻¹) • a ^ (k + 1)‖ :=
    (Real.summable_pow_div_factorial_add ‖a‖ 1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hreal : NormedSpace.expTail 1 ‖a‖ =
      ∑' k : ℕ, ‖a‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [NormedSpace.expTail_eq_tsum_of_algebra ℝ 1 ‖a‖]
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, inv_mul_eq_div]
  calc ‖NormedSpace.expTail 1 a‖
      = ‖∑' k : ℕ, (((k + 1).factorial : ℚ)⁻¹) • a ^ (k + 1)‖ := by
          rw [NormedSpace.expTail_eq_tsum 1 a]
    _ ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℚ)⁻¹) • a ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, ‖a‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          hnsum.tsum_le_tsum hle (Real.summable_pow_div_factorial_add ‖a‖ 1)
    _ = NormedSpace.expTail 1 ‖a‖ := hreal.symm

private theorem one_le_sum_of_nonneg_unit {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz_nn : ∀ i, 0 ≤ z i) (hz_norm : z ⬝ᵥ z = 1) : 1 ≤ ∑ i : ι, z i := by
  have hsq_le : (1 : ℝ) ^ 2 ≤ (∑ i : ι, z i) ^ 2 := by
    calc (1 : ℝ) ^ 2 = ∑ i : ι, z i * z i := by rw [one_pow, ← hz_norm]; rfl
      _ ≤ ∑ i : ι, z i * ∑ j : ι, z j := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hz_nn j)
            (Finset.mem_univ i)) (hz_nn i)
      _ = (∑ i : ι, z i) ^ 2 := by rw [sq, Finset.sum_mul]
  exact (sq_le_sq₀ zero_le_one (Finset.sum_nonneg fun i _ ↦ hz_nn i)).mp hsq_le

private theorem sum_sq_le_card_of_unit {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz_norm : z ⬝ᵥ z = 1) : (∑ i : ι, z i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) z
  have hzz : ∑ i : ι, z i ^ 2 = 1 := by simpa [dotProduct, sq] using hz_norm
  simpa [hzz] using hcs

end Helpers

/-! ### 2. Multiplex total, Perron, and structured Perron communicabilities -/

section Definitions

/-- Multiplex total communicability `tc_B(γ) = 1ᵀ exp_0(B(γ)) 1`. -/
noncomputable def totalComm {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : ℝ :=
  (fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 (supraAdj A γ) *ᵥ (fun _ ↦ 1))

/-- Definitional unfolding of `totalComm`. -/
theorem totalComm_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    totalComm A γ =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 (supraAdj A γ) *ᵥ (fun _ ↦ 1)) := by rfl

/-- Entrywise sum formula for `totalComm A γ`. -/
theorem totalComm_eq_sum {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    totalComm A γ =
      ∑ p : Fin L × Fin N, ∑ q : Fin L × Fin N, NormedSpace.expTail 1 (supraAdj A γ) p q := by
  rw [totalComm_def, dotProduct_one_mulVec_one]

/-- Infinite factorial walk-count series expansion of `totalComm A γ`:
`tc_B(γ) = ∑_{k=0}^∞ ((k + 1)!)⁻¹ (1ᵀ B(γ)^{k+1} 1)`. -/
theorem totalComm_eq_tsum {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    totalComm A γ = ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((supraAdj A γ ^ (k + 1)) *ᵥ (fun _ ↦ 1))) := by
  rw [totalComm_def, (hasSum_allOnesCLM_expTail (supraAdj A γ)).tsum_eq]

private theorem pow_apply_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

/-- For a nonnegative multiplex network with `0 ≤ γ`, `0 ≤ totalComm A γ`. -/
theorem totalComm_nonneg {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 ≤ γ) : 0 ≤ totalComm A γ := by
  rw [totalComm_eq_tsum]; refine tsum_nonneg fun k ↦ mul_nonneg (by positivity) ?_
  rw [dotProduct_one_mulVec_one]; exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    pow_apply_nonneg_of_nonneg (supraAdj_nonneg hA hγ) (k + 1) p q

/-- For an irreducible nonnegative multiplex network with `0 < N`, `0 < L`, and `0 < γ`,
`0 < totalComm A γ`. -/
theorem totalComm_pos {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    0 < totalComm A γ := by
  let p₀ : Fin L × Fin N := (⟨0, hL⟩, ⟨0, hN⟩)
  have : Nonempty (Fin L × Fin N) := ⟨p₀⟩
  let B := supraAdj A γ; have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hnn (k : ℕ) : 0 ≤ ((k + 1).factorial : ℝ)⁻¹ *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((B ^ (k + 1)) *ᵥ (fun _ ↦ 1))) := by
    refine mul_nonneg (by positivity) ?_; rw [dotProduct_one_mulVec_one]
    exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      pow_apply_nonneg_of_nonneg hBirr.nonneg (k + 1) p q
  obtain ⟨m, hm0, hmpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hBirr.nonneg).mp hBirr p₀ p₀
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'; rw [hk] at hmpos
  have hkpos : 0 < ((k + 1).factorial : ℝ)⁻¹ *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((B ^ (k + 1)) *ᵥ (fun _ ↦ 1))) := by
    refine mul_pos (by positivity) ?_; rw [dotProduct_one_mulVec_one]
    have h1 := Finset.single_le_sum (fun q _ ↦ pow_apply_nonneg_of_nonneg hBirr.nonneg
      (k + 1) p₀ q) (Finset.mem_univ p₀)
    refine lt_of_lt_of_le hmpos (h1.trans ?_)
    exact Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      pow_apply_nonneg_of_nonneg hBirr.nonneg (k + 1) p q) (Finset.mem_univ p₀)
  rw [totalComm_eq_tsum]
  exact lt_of_lt_of_le hkpos ((hasSum_allOnesCLM_expTail B).summable.le_tsum k fun j _ ↦ hnn j)

/-- Multiplex Perron communicability `Pc_B(γ) = exp_0(ρ) (1ᵀ W_{NL} 1)`. -/
noncomputable def perronComm {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : ℝ :=
  NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) *
    ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.wilkinsonMatrix (supraAdj A γ) *ᵥ (fun _ ↦ 1)))

/-- Definitional unfolding of `perronComm`. -/
theorem perronComm_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronComm A γ = NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.wilkinsonMatrix (supraAdj A γ) *ᵥ (fun _ ↦ 1))) := by rfl

/-- Factorization `Pc_B(γ) = exp_0(ρ) (∑ y_p) (∑ x_q)` in terms of unit Perron eigenvectors. -/
theorem perronComm_eq_expTail_mul_sum {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronComm A γ = NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) *
      ((∑ p : Fin L × Fin N, Matrix.perronVec (supraAdj A γ)ᵀ p) *
        (∑ q : Fin L × Fin N, Matrix.perronVec (supraAdj A γ) q)) := by
  rw [perronComm_def, dotProduct_one_mulVec_one]
  congr 1; simp only [Matrix.wilkinsonMatrix_apply, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Nonnegativity of `perronComm A γ`. -/
theorem perronComm_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    0 ≤ perronComm A γ := by
  rw [perronComm_def, dotProduct_one_mulVec_one]
  exact mul_nonneg (expTail_one_real_nonneg (Matrix.perronRoot_nonneg _)) (Finset.sum_nonneg
    fun p _ ↦ Finset.sum_nonneg fun q _ ↦ Matrix.wilkinsonMatrix_nonneg (supraAdj A γ) p q)

/-- Structured multiplex Perron communicability `Pc_B^{struct}(γ) = exp_0(ρ) (1ᵀ W_{NL}|_S 1)`
projected onto the intra-layer support pattern `S = (blockDiagMatrix A).supportPattern`. -/
noncomputable def structPerronComm {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : ℝ :=
  let B := supraAdj A γ
  let _ : DecidablePred (· ∈ (blockDiagMatrix A).supportPattern) := Classical.decPred _
  NormedSpace.expTail 1 (Matrix.perronRoot B) * ((fun _ ↦ (1 : ℝ)) ⬝ᵥ
    (Matrix.sparsityProj (blockDiagMatrix A).supportPattern
      (Matrix.wilkinsonMatrix B) *ᵥ (fun _ ↦ 1)))

/-- Definitional unfolding of `structPerronComm` for any `DecidablePred` instance. -/
theorem structPerronComm_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)] :
    structPerronComm A γ = NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.sparsityProj (blockDiagMatrix A).supportPattern
        (Matrix.wilkinsonMatrix (supraAdj A γ)) *ᵥ (fun _ ↦ 1))) := by
  dsimp only [structPerronComm]; rw [dotProduct_one_mulVec_one, dotProduct_one_mulVec_one]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp [Matrix.sparsityProj_apply]

/-- Nonnegativity of `structPerronComm A γ`. -/
theorem structPerronComm_nonneg {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    0 ≤ structPerronComm A γ := by
  classical
  rw [structPerronComm_def, dotProduct_one_mulVec_one]
  exact mul_nonneg (expTail_one_real_nonneg (Matrix.perronRoot_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sparsityProj_nonneg
      (blockDiagMatrix A).supportPattern (Matrix.wilkinsonMatrix_nonneg (supraAdj A γ)) p q)

end Definitions

/-! ### 3. Bounds on Perron and structured Perron communicabilities -/

section Bounds

private theorem perronRoot_isEmpty_eq_zero {ι : Type*} [Fintype ι] [IsEmpty ι]
    (M : Matrix ι ι ℝ) : Matrix.perronRoot M = 0 := by
  rw [Matrix.perronRoot_def, spectralRadius_eq_of_unital]
  have hspec : spectrum ℂ (M.map Complex.ofReal) = ∅ := by
    ext z; simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false]
    intro hnot
    let x := (algebraMap ℂ (Matrix ι ι ℂ)) z - M.map Complex.ofReal
    exact hnot ⟨⟨x, x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  rw [hspec]; simp

/-- Lower bound `exp_0(ρ) ≤ Pc_B(γ)` for nonnegative irreducible multiplexes with `γ > 0`. -/
theorem expTail_perronRoot_le_perronComm {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {γ : ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) ≤ perronComm A γ := by
  let B := supraAdj A γ
  rcases isEmpty_or_nonempty (Fin L × Fin N) with hE | hNE
  · rw [perronComm_def, perronRoot_isEmpty_eq_zero B, expTail_one_real, Real.exp_zero, sub_self,
      zero_mul]
  · have hBirr := isIrreducible_supraAdj hA hγ hirr
    have hy1 := one_le_sum_of_nonneg_unit (Matrix.perronVec_nonneg Bᵀ)
      (Matrix.perronVec_dotProduct_self hBirr.transpose)
    have hx1 := one_le_sum_of_nonneg_unit (Matrix.perronVec_nonneg B)
      (Matrix.perronVec_dotProduct_self hBirr)
    rw [perronComm_eq_expTail_mul_sum]
    exact le_mul_of_one_le_right (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))
      (by nlinarith)

/-- Upper bound `Pc_B(γ) ≤ NL exp_0(ρ)`. -/
theorem perronComm_le_mul_expTail_perronRoot {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronComm A γ ≤ (N * L : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) := by
  let B := supraAdj A γ
  rcases isEmpty_or_nonempty (Fin L × Fin N) with hE | hNE
  · rw [perronComm_eq_expTail_mul_sum]; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))
  · by_cases hBirr : B.IsIrreducible
    · have hysq : (∑ p : Fin L × Fin N, Matrix.perronVec Bᵀ p) ^ 2 ≤ (L * N : ℝ) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          sum_sq_le_card_of_unit (Matrix.perronVec_dotProduct_self hBirr.transpose)
      have hxsq : (∑ q : Fin L × Fin N, Matrix.perronVec B q) ^ 2 ≤ (L * N : ℝ) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          sum_sq_le_card_of_unit (Matrix.perronVec_dotProduct_self hBirr)
      have hprod_le : (∑ p : Fin L × Fin N, Matrix.perronVec Bᵀ p) *
          (∑ q : Fin L × Fin N, Matrix.perronVec B q) ≤ (N * L : ℝ) := by
        refine (sq_le_sq₀ (mul_nonneg (Finset.sum_nonneg fun p _ ↦ Matrix.perronVec_nonneg Bᵀ p)
          (Finset.sum_nonneg fun q _ ↦ Matrix.perronVec_nonneg B q)) (by positivity)).mp ?_
        rw [mul_pow]; nlinarith [mul_le_mul hysq hxsq (sq_nonneg _) (by positivity)]
      rw [perronComm_eq_expTail_mul_sum, mul_comm (N * L : ℝ)]
      exact mul_le_mul_of_nonneg_left hprod_le
        (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))
    · rw [perronComm_eq_expTail_mul_sum, Matrix.perronVec_of_not_isIrreducible hBirr]
      simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))

/-- Two-sided Perron communicability bounds `exp_0(ρ) ≤ Pc_B(γ) ≤ NL exp_0(ρ)`. -/
theorem perronComm_bounds {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) ≤ perronComm A γ ∧
      perronComm A γ ≤ (N * L : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) :=
  ⟨expTail_perronRoot_le_perronComm hA hγ hirr, perronComm_le_mul_expTail_perronRoot A γ⟩

/-- Monotonicity between structured and unstructured Perron communicability:
`Pc_B^{struct}(γ) ≤ Pc_B(γ)`. -/
theorem structPerronComm_le_perronComm {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    structPerronComm A γ ≤ perronComm A γ := by
  classical
  let B := supraAdj A γ
  rw [structPerronComm_def, perronComm_def, dotProduct_one_mulVec_one, dotProduct_one_mulVec_one]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
    (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))
  rw [Matrix.sparsityProj_apply]; split_ifs
  · exact le_rfl
  · exact Matrix.wilkinsonMatrix_nonneg B p q

/-- Refined upper bound on structured Perron communicability:
`Pc_B^{struct}(γ) ≤ NL exp_0(ρ) (κ^{struct}(ρ) / κ(ρ))`. -/
theorem structPerronComm_le_mul_structPerronCond_div {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)] :
    structPerronComm A γ ≤
      (N * L : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ)) *
        (structPerronCond (supraAdj A γ) (blockDiagMatrix A).supportPattern /
          perronCond (supraAdj A γ)) := by
  open scoped Matrix.Norms.Frobenius in
  let B := supraAdj A γ; let S := (blockDiagMatrix A).supportPattern
  let W_S := Matrix.sparsityProj S (Matrix.wilkinsonMatrix B)
  rcases isEmpty_or_nonempty (Fin L × Fin N) with hE | hNE
  · rw [structPerronComm_def, dotProduct_one_mulVec_one]
    simp [structPerronCond_def, perronCond_def]
  · by_cases hBirr : B.IsIrreducible
    · have hratio : structPerronCond B S / perronCond B = ‖W_S‖ := by
        rw [structPerronCond_eq_perronCond_mul, mul_div_cancel_left₀ _ (perronCond_pos hBirr).ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : (Fin L × Fin N) × (Fin L × Fin N) ↦ (1 : ℝ)) (fun x ↦ W_S x.1 x.2)
      have hW_sq : ∑ x : (Fin L × Fin N) × (Fin L × Fin N), W_S x.1 x.2 ^ 2 = ‖W_S‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; exact Fintype.sum_prod_type _
      have hsum_eq : ∑ x : (Fin L × Fin N) × (Fin L × Fin N), 1 * W_S x.1 x.2 =
          ∑ p, ∑ q, W_S p q := by simp_rw [one_mul]; exact Fintype.sum_prod_type _
      have hcard_eq : ∑ _ : (Fin L × Fin N) × (Fin L × Fin N), (1 : ℝ) ^ 2 = (N * L : ℝ) ^ 2 := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      rw [hsum_eq, hcard_eq, hW_sq] at hcs
      have hsum_le : ∑ p, ∑ q, W_S p q ≤ (N * L : ℝ) * ‖W_S‖ :=
        (sq_le_sq₀ (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
          sparsityProj_nonneg S (Matrix.wilkinsonMatrix_nonneg B) p q)
          (mul_nonneg (by positivity) (norm_nonneg _))).mp (by rwa [mul_pow])
      rw [structPerronComm_def, dotProduct_one_mulVec_one, hratio]
      calc NormedSpace.expTail 1 (Matrix.perronRoot B) * ∑ p, ∑ q, W_S p q
          ≤ NormedSpace.expTail 1 (Matrix.perronRoot B) * ((N * L : ℝ) * ‖W_S‖) :=
            mul_le_mul_of_nonneg_left hsum_le (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))
        _ = (N * L : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot B) * ‖W_S‖ := by ring
    · have hW0 : Matrix.wilkinsonMatrix B = 0 := by
        ext p q; simp [Matrix.wilkinsonMatrix_apply, Matrix.perronVec_of_not_isIrreducible hBirr]
      rw [structPerronComm_def, hW0, dotProduct_one_mulVec_one]
      have hzero : ∑ p : Fin L × Fin N, ∑ q : Fin L × Fin N,
          Matrix.sparsityProj S (0 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ) p q = 0 := by
        simp [Matrix.sparsityProj_apply]
      rw [hzero, mul_zero, perronCond_def]; exact mul_nonneg (mul_nonneg (by positivity)
        (expTail_one_real_nonneg (Matrix.perronRoot_nonneg B))) (div_nonneg
          (structPerronCond_nonneg B S) (div_nonneg zero_le_one (Finset.sum_nonneg fun p _ ↦
            mul_nonneg (Matrix.perronVec_nonneg Bᵀ p) (Matrix.perronVec_nonneg B p))))

end Bounds

/-! ### 4. Perron approximation of total communicability (general and undirected) -/

section PerronApproximation

/-- The rank-1 biorthogonal Perron spectral projector
`P_0 = κ(ρ) W_{NL}^T = (1 / (y ⬝ᵥ x)) x yᵀ` of the supra-adjacency matrix `B(γ)`. -/
noncomputable def perronProj {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  perronCond (supraAdj A γ) • (Matrix.wilkinsonMatrix (supraAdj A γ))ᵀ

/-- Definitional unfolding of `perronProj`. -/
theorem perronProj_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronProj A γ = perronCond (supraAdj A γ) • (Matrix.wilkinsonMatrix (supraAdj A γ))ᵀ := by rfl

/-- Entrywise formula for `perronProj A γ`. -/
@[simp, grind =]
theorem perronProj_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (p q : Fin L × Fin N) :
    perronProj A γ p q = perronCond (supraAdj A γ) *
      (Matrix.perronVec (supraAdj A γ) p * Matrix.perronVec (supraAdj A γ)ᵀ q) := by
  rw [perronProj_def, Matrix.smul_apply, Matrix.transpose_apply, Matrix.wilkinsonMatrix_apply,
    smul_eq_mul, mul_comm (Matrix.perronVec (supraAdj A γ)ᵀ q)]

private theorem perronProj_mul_perronProj {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    perronProj A γ * perronProj A γ = perronProj A γ := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  let B := supraAdj A γ; have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hyx_ne := (Matrix.dotProduct_perronVec_transpose_pos hBirr).ne'
  ext p q; rw [Matrix.mul_apply, perronProj_apply]
  have hterm (r : Fin L × Fin N) : perronProj A γ p r * perronProj A γ r q =
      (perronCond B * perronCond B * (Matrix.perronVec B p * Matrix.perronVec Bᵀ q)) *
        (Matrix.perronVec Bᵀ r * Matrix.perronVec B r) := by
    rw [perronProj_apply, perronProj_apply]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum]
  change (perronCond B * perronCond B * (Matrix.perronVec B p * Matrix.perronVec Bᵀ q)) *
      (Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B) =
    perronCond B * (Matrix.perronVec B p * Matrix.perronVec Bᵀ q)
  rw [perronCond_def]; field_simp

private theorem supraAdj_mul_perronProj {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    supraAdj A γ * perronProj A γ = Matrix.perronRoot (supraAdj A γ) • perronProj A γ := by
  let B := supraAdj A γ; have hBirr := isIrreducible_supraAdj hA hγ hirr
  ext p q; rw [Matrix.mul_apply, Matrix.smul_apply, perronProj_apply, smul_eq_mul]
  have hterm (r : Fin L × Fin N) : supraAdj A γ p r * perronProj A γ r q =
      perronCond B * Matrix.perronVec Bᵀ q * (B p r * Matrix.perronVec B r) := by
    rw [perronProj_apply]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum]
  have hp : ∑ r : Fin L × Fin N, B p r * Matrix.perronVec B r =
      Matrix.perronRoot B * Matrix.perronVec B p := by
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrFun (Matrix.mulVec_perronVec hBirr) p
  rw [hp]; ring

private theorem perronProj_mul_supraAdj {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    perronProj A γ * supraAdj A γ = Matrix.perronRoot (supraAdj A γ) • perronProj A γ := by
  let B := supraAdj A γ; have hBirr := isIrreducible_supraAdj hA hγ hirr
  ext p q; rw [Matrix.mul_apply, Matrix.smul_apply, perronProj_apply, smul_eq_mul]
  have hterm (r : Fin L × Fin N) : perronProj A γ p r * supraAdj A γ r q =
      perronCond B * Matrix.perronVec B p * (Matrix.perronVec Bᵀ r * B r q) := by
    rw [perronProj_apply]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum]
  have hq : ∑ r : Fin L × Fin N, Matrix.perronVec Bᵀ r * B r q =
      Matrix.perronRoot B * Matrix.perronVec Bᵀ q := by
    simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrFun (Matrix.vecMul_perronVec_transpose hBirr) q
  rw [hq]; ring

private theorem expTail_supraAdj_eq_add {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    let B := supraAdj A γ; let ρ := Matrix.perronRoot B
    let P := perronProj A γ; let R := B - ρ • P
    NormedSpace.expTail 1 B = NormedSpace.expTail 1 ρ • P + NormedSpace.expTail 1 R := by
  intro B ρ P R
  have hPP := perronProj_mul_perronProj hN hL hA hγ hirr
  have hBP := supraAdj_mul_perronProj hA hγ hirr; have hPB := perronProj_mul_supraAdj hA hγ hirr
  have hPR : P * R = 0 := by dsimp [R]; rw [Matrix.mul_sub, hPB, Matrix.mul_smul, hPP, sub_self]
  have hRP : R * P = 0 := by dsimp [R]; rw [Matrix.sub_mul, hBP, Matrix.smul_mul, hPP, sub_self]
  have hpow (k : ℕ) : B ^ (k + 1) = ρ ^ (k + 1) • P + R ^ (k + 1) := by
    induction k with
    | zero => simp [R]
    | succ k ih =>
      rw [pow_succ, ih, show B = ρ • P + R by dsimp [R]; abel, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add]
      have h1 : R ^ (k + 1) * (ρ • P) = 0 := by
        rw [pow_succ, Matrix.mul_assoc, Matrix.mul_smul, hRP, smul_zero, Matrix.mul_zero]
      have h2 : (ρ ^ (k + 1) • P) * R = 0 := by rw [Matrix.smul_mul, hPR, smul_zero]
      rw [smul_mul_assoc, Matrix.mul_smul, hPP, smul_smul, h1, h2, add_zero, zero_add,
        ← pow_succ, ← pow_succ]
  have hsumρ : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ * ρ ^ (k + 1)) • P)
      (NormedSpace.expTail 1 ρ • P) :=
    ((NormedSpace.hasSum_expTail 1 ρ).smul_const P).congr_fun fun k ↦ by
      rw [Rat.smul_def]; push_cast; rfl
  have hsum_add := hsumρ.add (NormedSpace.matrix_hasSum_expTail 1 R)
  have hcongr : (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ * ρ ^ (k + 1)) • P +
        (((k + 1).factorial : ℚ)⁻¹) • R ^ (k + 1)) =
      fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • B ^ (k + 1) := by
    funext k; rw [hpow k, smul_add]; congr 1
    rw [← smul_assoc, Rat.smul_def]; push_cast; rfl
  rw [hcongr] at hsum_add; exact (NormedSpace.matrix_hasSum_expTail 1 B).unique hsum_add

/-- Exact biorthogonal rank-1 Perron spectral projector decomposition for total communicability:
`tc_B(γ) - κ(ρ) Pc_B(γ) = 1ᵀ exp_0(B(γ) - ρ P_0) 1`. -/
theorem totalComm_sub_perronCond_mul_perronComm_eq {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    let B := supraAdj A γ; let R := B - Matrix.perronRoot B • perronProj A γ
    totalComm A γ - perronCond B * perronComm A γ =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 R *ᵥ (fun _ ↦ 1)) := by
  intro B R
  have hexp := expTail_supraAdj_eq_add hN hL hA hγ hirr; dsimp only at hexp
  have hP_sum : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (perronProj A γ *ᵥ (fun _ ↦ 1)) =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.wilkinsonMatrix B *ᵥ (fun _ ↦ 1)) * perronCond B := by
    rw [dotProduct_one_mulVec_one, dotProduct_one_mulVec_one]
    simp only [perronProj_apply, Matrix.wilkinsonMatrix_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [totalComm_def, hexp, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hP_sum, perronComm_def]; ring

/-- General operator-norm residual bound for Proposition 9 (without diagonalizability):
`|tc_B(γ) - κ(ρ) Pc_B(γ)| ≤ NL exp_0(‖B(γ) - ρ P_0‖_{2→2})`. -/
theorem abs_totalComm_sub_perronCond_mul_perronComm_le {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    open scoped Matrix.Norms.L2Operator in
    let B := supraAdj A γ; let R := B - Matrix.perronRoot B • perronProj A γ
    |totalComm A γ - perronCond B * perronComm A γ| ≤ (N * L : ℝ) * NormedSpace.expTail 1 ‖R‖ := by
  open scoped Matrix.Norms.L2Operator in
  intro B R
  let _ : NormedAlgebra ℝ (Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [totalComm_sub_perronCond_mul_perronComm_eq hN hL hA hγ hirr]
  have h1 := abs_dotProduct_one_mulVec_one_le_l2_opNorm (NormedSpace.expTail 1 R)
  have hcard : (Fintype.card (Fin L × Fin N) : ℝ) = (N * L : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcard] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_expTail_one_le R) (by positivity))

private theorem expTail_one_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (NormedSpace.expTail 1 M).map Complex.ofReal =
      NormedSpace.expTail 1 (M.map Complex.ofReal) := by
  let f : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := fun X ↦ X.map Complex.ofReal
      map_add' := fun X Y ↦ by ext i j; simp
      map_smul' := fun c X ↦ by ext i j; simp
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)) }
  have hpow (k : ℕ) : (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  have hsum : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • (M.map Complex.ofReal) ^ (k + 1))
      ((NormedSpace.expTail 1 M).map Complex.ofReal) :=
    ((NormedSpace.matrix_hasSum_expTail 1 M).map f f.continuous).congr_fun fun k ↦ by
      rw [Function.comp_apply, f.map_smul_of_tower, hpow (k + 1)]; rfl
  exact hsum.unique (NormedSpace.matrix_hasSum_expTail 1 (M.map Complex.ofReal))

private theorem expTail_one_diagonal {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → 𝕜) :
    NormedSpace.expTail 1 (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ NormedSpace.expTail 1 (d i)) := by
  ext i j; by_cases hij : i = j <;>
    simp [hij, NormedSpace.expTail_eq_sub_sum 𝕜 1, Finset.range_one, Matrix.exp_diagonal]

private theorem expTail_one_conj {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : Matrix ι ι 𝕜} (hU : IsUnit U) (M : Matrix ι ι 𝕜) :
    NormedSpace.expTail 1 (U * M * U⁻¹) = U * NormedSpace.expTail 1 M * U⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
  simp only [NormedSpace.expTail_eq_sub_sum 𝕜 1, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
  rw [Matrix.exp_conj U M hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv U hdet]

private theorem l2_opNorm_le_l2_opNorm_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in ‖M‖ ≤ ‖M.map Complex.ofReal‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hz_norm : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [z]
  have hmul : ‖M.toEuclideanLin x‖ = ‖(M.map Complex.ofReal).toEuclideanLin z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((M.map Complex.ofReal).toEuclideanLin z).ofLp i =
        (((M.toEuclideanLin x).ofLp i : ℝ) : ℂ) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, z]
    rw [hcoord, Complex.norm_real]
  change ‖M.toEuclideanLin x‖ ≤ ‖M.map Complex.ofReal‖ * ‖x‖
  rw [hmul, ← hz_norm]; exact (M.map Complex.ofReal).l2_opNorm_mulVec z

private theorem existsUnique_perronIndex_of_diagonalizable {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsIrreducible)
    {V : Matrix ι ι ℂ} {lam : ι → ℂ} (hV : IsUnit V)
    (hdiag : V⁻¹ * B.map Complex.ofReal * V = Matrix.diagonal lam) :
    ∃! j₀ : ι, lam j₀ = (Matrix.perronRoot B : ℂ) := by
  let ρ := Matrix.perronRoot B
  have hmult := hB.rootMultiplicity_charpoly_eq_one (Matrix.perronVec_pos hB)
    (Matrix.mulVec_perronVec hB)
  have hne0 := B.charpoly_monic.ne_zero
  obtain ⟨Q, hQ⟩ : Polynomial.X - Polynomial.C ρ ∣ B.charpoly := by
    simpa [pow_one] using (Polynomial.le_rootMultiplicity_iff hne0).mp (le_of_eq hmult.symm)
  have hndvd2 : ¬ (Polynomial.X - Polynomial.C ρ) ^ 2 ∣ B.charpoly := by
    rw [← Polynomial.le_rootMultiplicity_iff hne0, hmult]; omega
  have hQ_eval : Q.eval ρ ≠ 0 := fun hQ0 ↦ by
    obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0; exact hndvd2 ⟨Q', by rw [hQ]; ring⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hB_eq : B.map Complex.ofReal = V * (Matrix.diagonal lam * V⁻¹) := by
    calc B.map Complex.ofReal = (V * V⁻¹) * B.map Complex.ofReal * (V * V⁻¹) := by
          rw [Matrix.mul_nonsing_inv V hdet, Matrix.one_mul, Matrix.mul_one]
      _ = V * ((V⁻¹ * B.map Complex.ofReal * V) * V⁻¹) := by simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal lam * V⁻¹) := by rw [hdiag]
  have hchar : (∏ j : ι, (Polynomial.X - Polynomial.C (lam j))) =
      (Polynomial.X - Polynomial.C (ρ : ℂ)) * Q.map (algebraMap ℝ ℂ) := by
    calc ∏ j : ι, (Polynomial.X - Polynomial.C (lam j))
        = (Matrix.diagonal lam).charpoly := (Matrix.charpoly_diagonal lam).symm
      _ = ((Matrix.diagonal lam * V⁻¹) * V).charpoly := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdet, Matrix.mul_one]
      _ = (B.map Complex.ofReal).charpoly := by rw [Matrix.charpoly_mul_comm, ← hB_eq]
      _ = B.charpoly.map (algebraMap ℝ ℂ) := by simpa using Matrix.charpoly_map B (algebraMap ℝ ℂ)
      _ = (Polynomial.X - Polynomial.C (ρ : ℂ)) * Q.map (algebraMap ℝ ℂ) := by
          rw [hQ, Polynomial.map_mul]; simp
  obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp <| by
    simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval (ρ : ℂ)) hchar
  have hj₀' : lam j₀ = (ρ : ℂ) := (sub_eq_zero.mp hj₀).symm
  refine ⟨j₀, hj₀', fun j₁ hj₁ ↦ ?_⟩; change lam j₁ = (ρ : ℂ) at hj₁; by_contra hne
  have hdvd_sq : (Polynomial.X - Polynomial.C (ρ : ℂ)) ^ 2 ∣
      ∏ j : ι, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩), hj₀', hj₁, sq, ← mul_assoc]
    exact dvd_mul_right _ _
  rw [hchar, sq] at hdvd_sq
  have heval0 := Polynomial.dvd_iff_isRoot.mp
    ((mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero (ρ : ℂ))).mp hdvd_sq)
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at heval0
  change Polynomial.aeval (algebraMap ℝ ℂ ρ) Q = 0 at heval0
  rw [Polynomial.aeval_algebraMap_apply] at heval0; exact hQ_eval (Complex.ofReal_eq_zero.mp heval0)

private theorem perronProj_conj_diagonalizable {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsIrreducible)
    {V : Matrix ι ι ℂ} {lam : ι → ℂ} (hV : IsUnit V)
    (hdiag : V⁻¹ * B.map Complex.ofReal * V = Matrix.diagonal lam) (j₀ : ι)
    (hj₀_uniq : ∀ j, lam j = (Matrix.perronRoot B : ℂ) → j = j₀) :
    V⁻¹ * (perronCond B • (Matrix.wilkinsonMatrix B)ᵀ).map Complex.ofReal * V =
      Matrix.diagonal (fun j ↦ if j = j₀ then (1 : ℂ) else 0) := by
  let ρ := Matrix.perronRoot B; have hdet := (Matrix.isUnit_iff_isUnit_det V).mp hV
  let xC : ι → ℂ := fun p ↦ (Matrix.perronVec B p : ℂ)
  let yC : ι → ℂ := fun p ↦ (Matrix.perronVec Bᵀ p : ℂ)
  let u := V⁻¹ *ᵥ xC; let w := yC ᵥ* V
  have hBx : B.map Complex.ofReal *ᵥ xC = (ρ : ℂ) • xC := by
    ext p; have hp := congrFun (Matrix.mulVec_perronVec hB) p
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, xC] at hp ⊢
    exact_mod_cast hp
  have hyB : yC ᵥ* B.map Complex.ofReal = (ρ : ℂ) • yC := by
    ext q; have hq := congrFun (Matrix.vecMul_perronVec_transpose hB) q
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, yC] at hq ⊢
    exact_mod_cast hq
  have hu_eig : Matrix.diagonal lam *ᵥ u = (ρ : ℂ) • u := by
    dsimp only [u]
    rw [← hdiag, Matrix.mulVec_mulVec, Matrix.mul_assoc (V⁻¹ * B.map Complex.ofReal),
      Matrix.mul_nonsing_inv V hdet, Matrix.mul_one, ← Matrix.mulVec_mulVec, hBx,
      Matrix.mulVec_smul]
  have hw_eig : w ᵥ* Matrix.diagonal lam = (ρ : ℂ) • w := by
    dsimp only [w]
    rw [← hdiag, Matrix.mul_assoc V⁻¹, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul yC V V⁻¹,
      Matrix.mul_nonsing_inv V hdet, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hyB,
      Matrix.smul_vecMul]
  have hu0 (j : ι) (hj : j ≠ j₀) : u j = 0 := by
    have hc := congrFun hu_eig j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_zero.mp (by linear_combination hc)).resolve_left
      (sub_ne_zero.mpr fun hlam ↦ hj (hj₀_uniq j hlam))
  have hw0 (j : ι) (hj : j ≠ j₀) : w j = 0 := by
    have hc := congrFun hw_eig j
    simp only [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_zero.mp (by linear_combination hc)).resolve_left
      (sub_ne_zero.mpr fun hlam ↦ hj (hj₀_uniq j hlam))
  have hwu : w j₀ * u j₀ = ((Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B : ℝ) : ℂ) := by
    have hdot : w ⬝ᵥ u = w j₀ * u j₀ := Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [hu0 j hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)
    rw [← hdot]
    calc (yC ᵥ* V) ⬝ᵥ (V⁻¹ *ᵥ xC) = ((yC ᵥ* V) ᵥ* V⁻¹) ⬝ᵥ xC := Matrix.dotProduct_mulVec _ _ _
      _ = (yC ᵥ* (V * V⁻¹)) ⬝ᵥ xC := by rw [Matrix.vecMul_vecMul]
      _ = ((Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B : ℝ) : ℂ) := by
          rw [Matrix.mul_nonsing_inv V hdet, Matrix.vecMul_one]
          simp only [dotProduct, xC, yC]; push_cast; rfl
  ext i j
  have hLHS : (V⁻¹ * (perronCond B • (Matrix.wilkinsonMatrix B)ᵀ).map Complex.ofReal * V) i j =
      (perronCond B : ℂ) * u i * w j := by
    rw [Matrix.mul_apply]
    have hterm (b : ι) :
        (V⁻¹ * (perronCond B • (Matrix.wilkinsonMatrix B)ᵀ).map Complex.ofReal) i b * V b j =
          (perronCond B : ℂ) * u i * (yC b * V b j) := by
      rw [Matrix.mul_apply]
      have ha (a : ι) :
          V⁻¹ i a * ((perronCond B • (Matrix.wilkinsonMatrix B)ᵀ).map Complex.ofReal) a b =
            ((perronCond B : ℂ) * yC b) * (V⁻¹ i a * xC a) := by
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.wilkinsonMatrix_apply, smul_eq_mul, xC, yC]; push_cast; ring
      simp_rw [ha, ← Finset.mul_sum]; change (perronCond B : ℂ) * yC b * u i * V b j = _; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  rw [hLHS, Matrix.diagonal_apply]
  by_cases hi : i = j₀
  · by_cases hj : j = j₀
    · rw [hi, hj]; simp only [ite_true]
      rw [mul_assoc, mul_comm (u j₀) (w j₀), hwu, perronCond_def]
      have hyx_c : ((Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Matrix.dotProduct_perronVec_transpose_pos hB).ne'
      push_cast; field_simp
    · simp [hi, Ne.symm hj, hw0 j hj]
  · simp [hi, hu0 i hi]

/-- **Proposition 9 (general diagonalizable multiplex)**: if `B(γ)` is complex-diagonalizable via
`V⁻¹ B_ℂ V = diag(λ)` and every subdominant eigenvalue satisfies `‖λ_j‖ ≤ μ`, then
`|tc_B(γ) - κ(ρ) Pc_B(γ)| ≤ NL (‖V‖_{2→2} ‖V⁻¹‖_{2→2}) exp_0(μ)`. -/
theorem abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible)
    {V : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ} {lam : Fin L × Fin N → ℂ}
    (hV : IsUnit V) (hdiag : V⁻¹ * (supraAdj A γ).map Complex.ofReal * V = Matrix.diagonal lam)
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ j, lam j ≠ (Matrix.perronRoot (supraAdj A γ) : ℂ) → ‖lam j‖ ≤ μ) :
    open scoped Matrix.Norms.L2Operator in
    |totalComm A γ - perronCond (supraAdj A γ) * perronComm A γ| ≤
      (N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ := by
  open scoped Matrix.Norms.L2Operator in
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  let B := supraAdj A γ; let ρ := Matrix.perronRoot B
  let P := perronProj A γ; let R := B - ρ • P
  have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hdet := (Matrix.isUnit_iff_isUnit_det V).mp hV
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := existsUnique_perronIndex_of_diagonalizable hBirr hV hdiag
  have hP_diag : V⁻¹ * P.map Complex.ofReal * V =
      Matrix.diagonal (fun j ↦ if j = j₀ then (1 : ℂ) else 0) := by
    simpa [P, perronProj_def] using perronProj_conj_diagonalizable hBirr hV hdiag j₀ hj₀_uniq
  let lamR : Fin L × Fin N → ℂ := fun j ↦ if j = j₀ then 0 else lam j
  have hR_conj : V⁻¹ * R.map Complex.ofReal * V = Matrix.diagonal lamR := by
    have hmapR : R.map Complex.ofReal = B.map Complex.ofReal - (ρ : ℂ) • P.map Complex.ofReal := by
      ext a b; simp [R]
    rw [hmapR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hdiag, hP_diag]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = j₀
      · dsimp only [B, ρ] at *; simp [lamR, hi, hj₀]
      · simp [lamR, hi]
    · simp [hij]
  have hR_diag : R.map Complex.ofReal = V * Matrix.diagonal lamR * V⁻¹ := by
    calc R.map Complex.ofReal = (V * V⁻¹) * R.map Complex.ofReal * (V * V⁻¹) := by
          rw [Matrix.mul_nonsing_inv V hdet, Matrix.one_mul, Matrix.mul_one]
      _ = V * ((V⁻¹ * R.map Complex.ofReal * V) * V⁻¹) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lamR * V⁻¹ := by rw [hR_conj, Matrix.mul_assoc]
  have hexpR : (NormedSpace.expTail 1 R).map Complex.ofReal =
      V * Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (lamR j)) * V⁻¹ := by
    rw [expTail_one_map_ofReal, hR_diag, expTail_one_conj hV, expTail_one_diagonal]
  have hdiag_norm : ‖Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (lamR j))‖ ≤
      NormedSpace.expTail 1 μ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (expTail_one_real_nonneg hμ0)).2 fun j ↦ ?_
    by_cases hj : j = j₀
    · simp [lamR, hj, expTail_one_real_nonneg hμ0]
    · simpa [lamR, hj] using (norm_expTail_one_le (lam j)).trans
        (expTail_one_real_mono (hμ j fun hlam ↦ hj (hj₀_uniq j hlam)))
  have hnormR : ‖NormedSpace.expTail 1 R‖ ≤ (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ :=
    (l2_opNorm_le_l2_opNorm_map_ofReal _).trans <| by
      rw [hexpR]; exact (norm_mul_le _ _).trans <| by
        calc ‖V * Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (lamR j))‖ * ‖V⁻¹‖
            ≤ (‖V‖ * ‖Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (lamR j))‖) * ‖V⁻¹‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖V‖ * NormedSpace.expTail 1 μ) * ‖V⁻¹‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _))
                (norm_nonneg _)
          _ = (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ := by ring
  rw [totalComm_sub_perronCond_mul_perronComm_eq hN hL hA hγ hirr]
  have h1 := abs_dotProduct_one_mulVec_one_le_l2_opNorm (NormedSpace.expTail 1 R)
  have hcard : (Fintype.card (Fin L × Fin N) : ℝ) = (N * L : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcard] at h1
  calc |(fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 R *ᵥ (fun _ ↦ 1))|
      ≤ (N * L : ℝ) * ‖NormedSpace.expTail 1 R‖ := h1
    _ ≤ (N * L : ℝ) * ((‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ) :=
        mul_le_mul_of_nonneg_left hnormR (by positivity)
    _ = (N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ := by ring

/-- Relative-error form of Proposition 9 for a general diagonalizable multiplex network. -/
theorem abs_totalComm_sub_perronCond_mul_perronComm_div_le_of_diagonalizable {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible)
    {V : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ} {lam : Fin L × Fin N → ℂ}
    (hV : IsUnit V) (hdiag : V⁻¹ * (supraAdj A γ).map Complex.ofReal * V = Matrix.diagonal lam)
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ j, lam j ≠ (Matrix.perronRoot (supraAdj A γ) : ℂ) → ‖lam j‖ ≤ μ) :
    open scoped Matrix.Norms.L2Operator in
    |totalComm A γ - perronCond (supraAdj A γ) * perronComm A γ| /
        (perronCond (supraAdj A γ) * perronComm A γ) ≤
      (N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) *
        (NormedSpace.expTail 1 μ / NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ))) := by
  open scoped Matrix.Norms.L2Operator in
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  let B := supraAdj A γ; have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hexp_pos := expTail_one_real_pos (Matrix.perronRoot_pos_of_isIrreducible hBirr)
  have hden_ge : NormedSpace.expTail 1 (Matrix.perronRoot B) ≤ perronCond B * perronComm A γ := by
    simpa using mul_le_mul (one_le_perronCond hBirr) (expTail_perronRoot_le_perronComm hA hγ hirr)
      hexp_pos.le (zero_le_one.trans (one_le_perronCond hBirr))
  have hnum_nn : 0 ≤ (N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ :=
    mul_nonneg (by positivity) (expTail_one_real_nonneg hμ0)
  calc |totalComm A γ - perronCond B * perronComm A γ| / (perronCond B * perronComm A γ)
      ≤ ((N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) * NormedSpace.expTail 1 μ) /
          NormedSpace.expTail 1 (Matrix.perronRoot B) :=
        div_le_div₀ hnum_nn (abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable
          hN hL hA hγ hirr hV hdiag hμ0 hμ) hexp_pos hden_ge
    _ = (N * L : ℝ) * (‖V‖ * ‖V⁻¹‖) *
          (NormedSpace.expTail 1 μ / NormedSpace.expTail 1 (Matrix.perronRoot B)) := by ring

/-- Undirected specialization: if every layer adjacency matrix `A ℓ` is symmetric, `κ(ρ) = 1`. -/
theorem perronCond_supraAdj_eq_one_of_isSymm {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hsymm : ∀ ℓ, (A ℓ).IsSymm)
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    perronCond (supraAdj A γ) = 1 := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  exact perronCond_eq_one_of_isSymm (isIrreducible_supraAdj hA hγ hirr) (supraAdj_isSymm hsymm)

private theorem expTail_one_isHermitian_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ (NormedSpace.expTail 1 B *ᵥ v) =
      ∑ j : ι, NormedSpace.expTail 1 (hB.eigenvalues j) *
        (v ⬝ᵥ ⇑(hB.eigenvectorBasis j)) ^ 2 := by
  let U : Matrix ι ι ℝ := hB.eigenvectorUnitary
  have hU_inv : U⁻¹ = Uᵀ := by
    have h := Matrix.inv_eq_right_inv hB.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hB_spec : B = U * Matrix.diagonal hB.eigenvalues * U⁻¹ := by
    rw [hU_inv]; simpa [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
      RCLike.ofReal_real_eq_id, Function.comp_id] using hB.spectral_theorem
  have hexp : NormedSpace.expTail 1 B =
      U * Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (hB.eigenvalues j)) * Uᵀ := by
    conv_lhs => rw [hB_spec]
    rw [expTail_one_conj Unitary.isUnit_coe, expTail_one_diagonal, hU_inv]
  have hvU : v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (hB.eigenvalues j)) *ᵥ
      (Uᵀ *ᵥ v))) =
      (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun j ↦ NormedSpace.expTail 1 (hB.eigenvalues j)) *ᵥ
      (Uᵀ *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec]
    have hvU' : v ᵥ* U = Uᵀ *ᵥ v := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvU']
  rw [hexp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvU]
  simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (Uᵀ *ᵥ v) j = v ⬝ᵥ ⇑(hB.eigenvectorBasis j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcoord]; change (v ⬝ᵥ ⇑(hB.eigenvectorBasis j)) *
      (NormedSpace.expTail 1 (hB.eigenvalues j) * (v ⬝ᵥ ⇑(hB.eigenvectorBasis j))) =
    NormedSpace.expTail 1 (hB.eigenvalues j) * (v ⬝ᵥ ⇑(hB.eigenvectorBasis j)) ^ 2; ring

private theorem eigenvectorBasis_zero_dot_one_sq {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hsymm : ∀ ℓ, (A ℓ).IsSymm)
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    let B := supraAdj A γ
    let hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm hsymm)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin L × Fin N)))
    let k₀ : Fin (Fintype.card (Fin L × Fin N)) :=
      ⟨0, by have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩; exact Fintype.card_pos⟩
    ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k₀))) ^ 2 =
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ Matrix.perronVec B) ^ 2 := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  intro B hB e k₀; have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hk0 : k₀ = ⟨0, Fintype.card_pos⟩ := rfl
  have h0_eig : B *ᵥ ⇑(hB.eigenvectorBasis (e k₀)) =
      Matrix.perronRoot B • ⇑(hB.eigenvectorBasis (e k₀)) := by
    have heig := hB.mulVec_eigenvectorBasis (e k₀)
    have h0_val : hB.eigenvalues₀ k₀ = Matrix.perronRoot B := by
      simpa [hk0] using hB.eigenvalues₀_zero_eq_perronRoot hBirr.nonneg
    have heigval : hB.eigenvalues (e k₀) = Matrix.perronRoot B := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using h0_val
    rwa [heigval] at heig
  obtain ⟨c, hc⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hBirr h0_eig
  have hc_sq : c ^ 2 = 1 := by
    have h1 : ⟪hB.eigenvectorBasis (e k₀), hB.eigenvectorBasis (e k₀)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.1 (e k₀), one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    have hnorm : (⇑(hB.eigenvectorBasis (e k₀)) : Fin L × Fin N → ℝ) ⬝ᵥ
        ⇑(hB.eigenvectorBasis (e k₀)) = 1 := by simpa only [Pi.star_def, star_trivial] using h1
    rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Matrix.perronVec_dotProduct_self hBirr, mul_one] at hnorm
    linarith [sq c]
  rw [hc, dotProduct_smul, smul_eq_mul, mul_pow, hc_sq, one_mul]

private theorem finset_erase_zero_eq_filter_pos {n : ℕ} (hn : 0 < n) :
    Finset.univ.erase (⟨0, hn⟩ : Fin n) = Finset.univ.filter (fun k : Fin n ↦ 0 < k.val) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  exact ⟨fun h ↦ Nat.pos_of_ne_zero fun hk0 ↦ h (Fin.ext hk0), fun h hk ↦ by subst hk; simp at h⟩

/-- **Exact undirected spectral expansion**: for a symmetric, nonnegative, irreducible multiplex,
`tc_B(γ) = Pc_B(γ) + ∑_{k > 0} exp_0(λ_k) (1 ⬝ᵥ v_k)^2`, where `λ_k` are the ordered eigenvalues
of `B(γ)` and `v_k` are the corresponding orthonormal eigenvectors. -/
theorem totalComm_eq_perronComm_add_sum_of_isSymm {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hsymm : ∀ ℓ, (A ℓ).IsSymm)
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible) :
    let B := supraAdj A γ
    let hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm hsymm)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin L × Fin N)))
    totalComm A γ = perronComm A γ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin L × Fin N)) ↦ 0 < k.val),
        NormedSpace.expTail 1 (hB.eigenvalues₀ k) *
          ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 := by
  intro B hB e; have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  have hBirr := isIrreducible_supraAdj hA hγ hirr
  let k₀ : Fin (Fintype.card (Fin L × Fin N)) := ⟨0, Fintype.card_pos⟩
  have htot : totalComm A γ = ∑ k : Fin (Fintype.card (Fin L × Fin N)),
      NormedSpace.expTail 1 (hB.eigenvalues₀ k) *
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 := by
    rw [totalComm_def, expTail_one_isHermitian_bilinear hB]
    exact (Fintype.sum_equiv e _ _ fun k ↦ by simp [Matrix.IsHermitian.eigenvalues, e]).symm
  have hPc : perronComm A γ = NormedSpace.expTail 1 (hB.eigenvalues₀ k₀) *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k₀))) ^ 2 := by
    rw [hB.eigenvalues₀_zero_eq_perronRoot hBirr.nonneg,
      eigenvectorBasis_zero_dot_one_sq hN hL hsymm hA hγ hirr, perronComm_eq_expTail_mul_sum,
      (supraAdj_isSymm hsymm).eq]
    congr 1; simp only [dotProduct, one_mul, sq]
  rw [htot, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hPc,
    finset_erase_zero_eq_filter_pos Fintype.card_pos]

/-- **Undirected Proposition 9 (absolute spectral-gap bound)**: for a symmetric, nonnegative,
irreducible multiplex whose non-Perron eigenvalues satisfy `|λ_k| ≤ μ` (`k > 0`),
`|tc_B(γ) - Pc_B(γ)| ≤ (NL - 1) exp_0(μ)`. -/
theorem abs_totalComm_sub_perronComm_le_of_isSymm {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hsymm : ∀ ℓ, (A ℓ).IsSymm)
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (hirr : (aggMatrix A).IsIrreducible)
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : let B := supraAdj A γ
      let hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm hsymm)
      ∀ k : Fin (Fintype.card (Fin L × Fin N)), 0 < k.val → |hB.eigenvalues₀ k| ≤ μ) :
    |totalComm A γ - perronComm A γ| ≤ ((N * L : ℝ) - 1) * NormedSpace.expTail 1 μ := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  let B := supraAdj A γ
  let hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm hsymm)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin L × Fin N)))
  let k₀ : Fin (Fintype.card (Fin L × Fin N)) := ⟨0, Fintype.card_pos⟩
  let S := Finset.univ.filter (fun k : Fin (Fintype.card (Fin L × Fin N)) ↦ 0 < k.val)
  have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hparseval : ∑ k : Fin (Fintype.card (Fin L × Fin N)),
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 = (N * L : ℝ) := by
    let u : EuclideanSpace ℝ (Fin L × Fin N) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hsum_sq := hB.eigenvectorBasis.sum_sq_norm_inner_right u
    have hnorm_u : ‖u‖ ^ 2 = (N * L : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, Fintype.card_prod, Fintype.card_fin]; ring
    have hterm (j : Fin L × Fin N) : ‖⟪hB.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 =
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis j)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp_rw [hterm, hnorm_u] at hsum_sq; rw [← hsum_sq]; exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have h0_ge : 1 ≤ ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k₀))) ^ 2 := by
    rw [eigenvectorBasis_zero_dot_one_sq hN hL hsymm hA hγ hirr]
    have h1 := one_le_sum_of_nonneg_unit (Matrix.perronVec_nonneg B)
      (Matrix.perronVec_dotProduct_self hBirr)
    have hdot : (fun _ ↦ (1 : ℝ)) ⬝ᵥ Matrix.perronVec B = ∑ p, Matrix.perronVec B p := by
      simp [dotProduct]
    rw [hdot]; simpa using pow_le_pow_left₀ zero_le_one h1 2
  have hS_weights : ∑ k ∈ S, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 ≤
      (N * L : ℝ) - 1 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k : Fin (Fintype.card (Fin L × Fin N)) ↦
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2) (Finset.mem_univ k₀)
    rw [hparseval, finset_erase_zero_eq_filter_pos Fintype.card_pos] at hadd; linarith
  rw [totalComm_eq_perronComm_add_sum_of_isSymm hN hL hsymm hA hγ hirr, add_sub_cancel_left]
  calc |∑ k ∈ S, NormedSpace.expTail 1 (hB.eigenvalues₀ k) *
          ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2|
      ≤ ∑ k ∈ S, |NormedSpace.expTail 1 (hB.eigenvalues₀ k)| *
          ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg
            ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))))])
    _ ≤ ∑ k ∈ S, NormedSpace.expTail 1 μ *
          ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          ((abs_expTail_one_real_le (hB.eigenvalues₀ k)).trans
            (expTail_one_real_mono (hμ k (Finset.mem_filter.mp hk).2))) (sq_nonneg _)
    _ = NormedSpace.expTail 1 μ *
          ∑ k ∈ S, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((N * L : ℝ) - 1) * NormedSpace.expTail 1 μ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS_weights (expTail_one_real_nonneg hμ0)

/-- **Undirected Proposition 9 (relative spectral-gap bound)**:
`|tc_B(γ) - Pc_B(γ)| / Pc_B(γ) ≤ (NL - 1) (exp_0(μ) / exp_0(ρ))`. -/
theorem abs_totalComm_sub_perronComm_div_perronComm_le_of_isSymm {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hsymm : ∀ ℓ, (A ℓ).IsSymm) (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ)
    (hirr : (aggMatrix A).IsIrreducible) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : let B := supraAdj A γ
      let hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm hsymm)
      ∀ k : Fin (Fintype.card (Fin L × Fin N)), 0 < k.val → |hB.eigenvalues₀ k| ≤ μ) :
    |totalComm A γ - perronComm A γ| / perronComm A γ ≤
      ((N * L : ℝ) - 1) *
        (NormedSpace.expTail 1 μ / NormedSpace.expTail 1 (Matrix.perronRoot (supraAdj A γ))) := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  let B := supraAdj A γ; have hexp_pos := expTail_one_real_pos
    (Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_supraAdj hA hγ hirr))
  have h1 : (1 : ℝ) ≤ N * L := by exact_mod_cast Nat.mul_pos hN hL
  calc |totalComm A γ - perronComm A γ| / perronComm A γ
      ≤ (((N * L : ℝ) - 1) * NormedSpace.expTail 1 μ) /
          NormedSpace.expTail 1 (Matrix.perronRoot B) :=
        div_le_div₀ (mul_nonneg (by linarith) (expTail_one_real_nonneg hμ0))
          (abs_totalComm_sub_perronComm_le_of_isSymm hN hL hsymm hA hγ hirr hμ0 hμ) hexp_pos
          (expTail_perronRoot_le_perronComm hA hγ hirr)
    _ = ((N * L : ℝ) - 1) *
          (NormedSpace.expTail 1 μ / NormedSpace.expTail 1 (Matrix.perronRoot B)) := by ring

end PerronApproximation

/-! ### 5. Single-layer (`L = 1`) reduction for popularity -/

section SingleLayer

private theorem isIrreducible_of_equiv {α β : Type*} (e : α ≃ β) {M₁ : Matrix α α ℝ}
    {M₂ : Matrix β β ℝ} (hM : ∀ i j, M₂ (e i) (e j) = M₁ i j) (h₁ : M₁.IsIrreducible) :
    M₂.IsIrreducible := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa [← hM] using h₁.nonneg (e.symm i) (e.symm j)
  · obtain ⟨p, hp⟩ := h₁.connected (e.symm i) (e.symm j)
    have hmap : ∀ {a b : α} (q : @Quiver.Path α M₁.toQuiver a b),
        ∃ r : @Quiver.Path β M₂.toQuiver (e a) (e b),
          @Quiver.Path.length β M₂.toQuiver _ _ r = @Quiver.Path.length α M₁.toQuiver _ _ q := by
      intro a b q; induction q with
      | nil => exact ⟨@Quiver.Path.nil β M₂.toQuiver _, rfl⟩
      | @cons c d _ edge ih =>
        obtain ⟨r, hr⟩ := ih
        have hedge : 0 < M₂ (e c) (e d) := by simpa [hM] using edge.down
        exact ⟨@Quiver.Path.cons β M₂.toQuiver _ _ _ r (PLift.up hedge),
          by rw [@Quiver.Path.length_cons β M₂.toQuiver _ _ _ r _, hr]; rfl⟩
    obtain ⟨r, hr⟩ := hmap p
    have hcast : ∀ {x y : β} (_ : x = i) (_ : y = j) (r : @Quiver.Path β M₂.toQuiver x y),
        0 < @Quiver.Path.length β M₂.toQuiver _ _ r →
          ∃ r' : @Quiver.Path β M₂.toQuiver i j,
            0 < @Quiver.Path.length β M₂.toQuiver _ _ r' := by
      rintro _ _ rfl rfl r h'; exact ⟨r, h'⟩
    exact hcast (e.apply_symm_apply i) (e.apply_symm_apply j) r (hr.symm ▸ hp)

private theorem isIrreducible_reindex {α β : Type*} (e : α ≃ β) {M : Matrix α α ℝ} :
    (M.submatrix e.symm e.symm).IsIrreducible ↔ M.IsIrreducible :=
  ⟨isIrreducible_of_equiv e.symm (fun i j ↦ by simp [Matrix.submatrix_apply]),
    isIrreducible_of_equiv e (fun i j ↦ by simp [Matrix.submatrix_apply])⟩

/-- For `L = 1`, irreducibility of `supraAdj A γ` is equivalent to irreducibility of `A 0`. -/
theorem isIrreducible_supraAdj_finOne_iff {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : (supraAdj A γ).IsIrreducible ↔ (A 0).IsIrreducible := by
  rw [← supraAdj_finOne_submatrix A γ]; exact (isIrreducible_reindex (finOneProdEquiv N)).symm

private theorem submatrix_pow_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) (k : ℕ) :
    (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv (M ^ k) M e e e]

/-- For `L = 1`, `totalComm A γ` equals `1ᵀ exp_0(A 0) 1`, independent of `γ`. -/
theorem totalComm_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    totalComm A γ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.expTail 1 (A 0) *ᵥ (fun _ ↦ 1)) := by
  have hsub : supraAdj A γ = (A 0).submatrix (finOneProdEquiv N) (finOneProdEquiv N) := by
    ext p q; simp [Subsingleton.elim p.1 0, Subsingleton.elim q.1 0]
  have hsumB := hasSum_allOnesCLM_expTail (supraAdj A γ)
  have hterm_eq (k : ℕ) :
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((supraAdj A γ ^ (k + 1)) *ᵥ (fun _ ↦ 1))) =
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (((A 0) ^ (k + 1)) *ᵥ (fun _ ↦ 1))) := by
    rw [hsub, submatrix_pow_equiv, dotProduct_one_mulVec_one, dotProduct_one_mulVec_one]
    exact Fintype.sum_equiv (finOneProdEquiv N) _ _ fun p ↦
      Fintype.sum_equiv (finOneProdEquiv N) _ _ fun q ↦ rfl
  simp_rw [hterm_eq] at hsumB; rw [totalComm_def]
  exact hsumB.unique (hasSum_allOnesCLM_expTail (A 0))

/-- For `L = 1`, `perronRoot (supraAdj A γ) = perronRoot (A 0)`. -/
theorem perronRoot_supraAdj_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    Matrix.perronRoot (supraAdj A γ) = Matrix.perronRoot (A 0) := by
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ (finOneProdEquiv N)
  have hmap : Φ ((supraAdj A γ).map Complex.ofReal) = (A 0).map Complex.ofReal := by
    ext i j; simp [Φ, Matrix.reindexAlgEquiv, supraAdj_apply]
  have hspec : spectrum ℂ ((supraAdj A γ).map Complex.ofReal) =
      spectrum ℂ ((A 0).map Complex.ofReal) := by rw [← hmap, AlgEquiv.spectrum_eq]
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- For `L = 1`, `perronVec (supraAdj A γ) = perronVec (A 0) ∘ finOneProdEquiv N`. -/
theorem perronVec_supraAdj_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    Matrix.perronVec (supraAdj A γ) = Matrix.perronVec (A 0) ∘ finOneProdEquiv N := by
  by_cases hirr : (A 0).IsIrreducible
  · have hBirr := (isIrreducible_supraAdj_finOne_iff A γ).mpr hirr
    rcases isEmpty_or_nonempty (Fin N) with hE | hNE
    · exact funext fun p ↦ isEmptyElim p.2
    · let v := Matrix.perronVec (A 0) ∘ finOneProdEquiv N
      have hv_norm : v ⬝ᵥ v = 1 :=
        (Fintype.sum_equiv (finOneProdEquiv N) _ _ fun _ ↦ rfl).trans
          (Matrix.perronVec_dotProduct_self hirr)
      have hv_eig : supraAdj A γ *ᵥ v = Matrix.perronRoot (A 0) • v := by
        ext p; have hp : p = (0, p.2) := Prod.ext (Subsingleton.elim p.1 0) rfl
        have hsum : (supraAdj A γ *ᵥ v) p = ∑ j : Fin N, A 0 p.2 j * Matrix.perronVec (A 0) j := by
          change ∑ q : Fin 1 × Fin N, supraAdj A γ p q * v q = _
          refine Fintype.sum_equiv (finOneProdEquiv N) _ _ fun q ↦ ?_
          have hq : q = (0, q.2) := Prod.ext (Subsingleton.elim q.1 0) rfl
          rw [hp, hq, supraAdj_apply_same_layer]; simp [v]
        rw [hsum, Pi.smul_apply, smul_eq_mul]
        simpa [Matrix.mulVec, dotProduct, v] using congrFun (Matrix.mulVec_perronVec hirr) p.2
      exact (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hBirr
        (fun p ↦ Matrix.perronVec_nonneg (A 0) (finOneProdEquiv N p)) hv_norm hv_eig).symm
  · rw [Matrix.perronVec_of_not_isIrreducible (by rwa [isIrreducible_supraAdj_finOne_iff]),
      Matrix.perronVec_of_not_isIrreducible hirr]; rfl

/-- For `L = 1`, `perronCond (supraAdj A γ) = perronCond (A 0)`. -/
theorem perronCond_supraAdj_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronCond (supraAdj A γ) = perronCond (A 0) := by
  rw [perronCond_def, perronCond_def, supraAdj_transpose, perronVec_supraAdj_finOne,
    perronVec_supraAdj_finOne]
  congr 1; exact Fintype.sum_equiv (finOneProdEquiv N) _ _ fun p ↦ rfl

/-- For `L = 1`, `structPerronCond (supraAdj A γ) (blockDiagMatrix A).supportPattern` equals
`structPerronCond (A 0) (A 0).supportPattern`. -/
theorem structPerronCond_supraAdj_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)]
    [DecidablePred (· ∈ (A 0).supportPattern)] :
    structPerronCond (supraAdj A γ) (blockDiagMatrix A).supportPattern =
      structPerronCond (A 0) (A 0).supportPattern := by
  open scoped Matrix.Norms.Frobenius in
  rw [structPerronCond_eq_perronCond_mul, structPerronCond_eq_perronCond_mul,
    perronCond_supraAdj_finOne]
  congr 1; rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  refine Fintype.sum_equiv (finOneProdEquiv N) _ _ fun p ↦
    Fintype.sum_equiv (finOneProdEquiv N) _ _ fun q ↦ ?_
  simp only [Matrix.sparsityProj_apply, mem_supportPattern_blockDiagMatrix_finOne_iff,
    Matrix.wilkinsonMatrix_apply, supraAdj_transpose, perronVec_supraAdj_finOne]
  split_ifs <;> simp [Function.comp_apply]

/-- For `L = 1`, `perronComm A γ` reduces to the single-layer Perron communicability of `A 0`. -/
theorem perronComm_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    perronComm A γ = NormedSpace.expTail 1 (Matrix.perronRoot (A 0)) *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.wilkinsonMatrix (A 0) *ᵥ (fun _ ↦ 1))) := by
  rw [perronComm_def, perronRoot_supraAdj_finOne, dotProduct_one_mulVec_one,
    dotProduct_one_mulVec_one]
  congr 1; refine Fintype.sum_equiv (finOneProdEquiv N) _ _ fun p ↦
    Fintype.sum_equiv (finOneProdEquiv N) _ _ fun q ↦ ?_
  simp [Matrix.wilkinsonMatrix_apply, supraAdj_transpose, perronVec_supraAdj_finOne]

/-- For `L = 1`, `structPerronComm A γ` reduces to the single-layer structured Perron
communicability of `A 0`. -/
theorem structPerronComm_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    [DecidablePred (· ∈ (A 0).supportPattern)] :
    structPerronComm A γ = NormedSpace.expTail 1 (Matrix.perronRoot (A 0)) *
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.sparsityProj (A 0).supportPattern
        (Matrix.wilkinsonMatrix (A 0)) *ᵥ (fun _ ↦ 1))) := by
  classical
  rw [structPerronComm_def, perronRoot_supraAdj_finOne, dotProduct_one_mulVec_one,
    dotProduct_one_mulVec_one]
  congr 1; refine Fintype.sum_equiv (finOneProdEquiv N) _ _ fun p ↦
    Fintype.sum_equiv (finOneProdEquiv N) _ _ fun q ↦ ?_
  simp only [Matrix.sparsityProj_apply, mem_supportPattern_blockDiagMatrix_finOne_iff,
    Matrix.wilkinsonMatrix_apply, supraAdj_transpose, perronVec_supraAdj_finOne]
  split_ifs <;> rfl

end SingleLayer

/-! ### 6. Non-degenerate concrete multiplex witnesses -/

section Witnesses

/-- Asymmetric 2-layer, 2-vertex multiplex witness: layer `0` has directed edge `0 → 1` of weight
`2` and layer `1` has directed edge `1 → 0` of weight `1`. Neither layer is individually
irreducible, while `aggMatrix witnessA` and `supraAdj witnessA 1` are irreducible. -/
def witnessA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun ℓ ↦ if ℓ = 0 then Matrix.of ![![0, 2], ![0, 0]] else Matrix.of ![![0, 0], ![1, 0]]

private lemma witnessA_nonneg (ℓ i j : Fin 2) : 0 ≤ witnessA ℓ i j := by
  fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> norm_num [witnessA]

private lemma not_isIrreducible_of_sq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2)
    (h1 : M i j = 0) (h2 : M ^ 2 = 0) : ¬ M.IsIrreducible := by
  intro h; obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).mp h i j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases m with
  | zero => simp [h1] at hpos
  | succ m =>
    have hpow : M ^ (m + 1 + 1) = 0 := by
      rw [show m + 1 + 1 = 2 + m by omega, pow_add, h2, Matrix.zero_mul]
    simp [hpow] at hpos

private lemma witnessA_zero_not_isIrreducible : ¬ (witnessA 0).IsIrreducible :=
  not_isIrreducible_of_sq_zero 1 0 (by simp [witnessA])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, witnessA])

private lemma witnessA_one_not_isIrreducible : ¬ (witnessA 1).IsIrreducible :=
  not_isIrreducible_of_sq_zero 0 1 (by simp [witnessA])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, witnessA])

private lemma aggMatrix_witnessA_isIrreducible : (aggMatrix witnessA).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (aggMatrix_nonneg witnessA_nonneg)]
  intro i j; fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by norm_num [pow_two, Matrix.mul_apply, aggMatrix_apply, witnessA,
      Fin.sum_univ_two]⟩
  · exact ⟨1, by omega, by norm_num [aggMatrix_apply, witnessA, Fin.sum_univ_two]⟩
  · exact ⟨1, by omega, by norm_num [aggMatrix_apply, witnessA, Fin.sum_univ_two]⟩
  · exact ⟨2, by omega, by norm_num [pow_two, Matrix.mul_apply, aggMatrix_apply, witnessA,
      Fin.sum_univ_two]⟩

private lemma frobenius_norm_pos_of_apply_pos {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {i : m} {j : n} (hij : 0 < M i j) :
    open scoped Matrix.Norms.Frobenius in 0 < ‖M‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; refine Real.sqrt_pos.mpr ?_
  have h1 : ‖M i j‖ ^ (2 : ℝ) ≤ ∑ q : n, ‖M i q‖ ^ (2 : ℝ) :=
    Finset.single_le_sum (fun q _ ↦ Real.rpow_nonneg (norm_nonneg (M i q)) (2 : ℝ))
      (Finset.mem_univ j)
  have h2 : ∑ q : n, ‖M i q‖ ^ (2 : ℝ) ≤ ∑ p : m, ∑ q : n, ‖M p q‖ ^ (2 : ℝ) :=
    Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg
      fun q _ ↦ Real.rpow_nonneg (norm_nonneg (M p q)) (2 : ℝ)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hij.ne') (2 : ℝ)) (h1.trans h2)

private lemma supraAdj_witnessA_mulVec_00 (v : Fin 2 × Fin 2 → ℝ) :
    (supraAdj witnessA 1 *ᵥ v) (0, 0) = 2 * v (0, 1) + v (1, 0) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [Matrix.mulVec, dotProduct, supraAdj_apply, witnessA, Fintype.sum_prod_type, h01]

private lemma supraAdj_witnessA_transpose_mulVec_00 (v : Fin 2 × Fin 2 → ℝ) :
    ((supraAdj witnessA 1)ᵀ *ᵥ v) (0, 0) = v (1, 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [Matrix.mulVec, dotProduct, supraAdj_apply, witnessA, Fintype.sum_prod_type, h10]

private lemma supraAdj_witnessA_mulVec_10 (v : Fin 2 × Fin 2 → ℝ) :
    (supraAdj witnessA 1 *ᵥ v) (1, 0) = v (0, 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [Matrix.mulVec, dotProduct, supraAdj_apply, witnessA, Fintype.sum_prod_type, h10]

/-- Joint intended-domain non-vacuity and strict separation properties for `witnessA` at `γ = 1`. -/
theorem witnessA_properties [DecidablePred (· ∈ (blockDiagMatrix witnessA).supportPattern)] :
    let B := supraAdj witnessA 1; let S := (blockDiagMatrix witnessA).supportPattern
    (∀ ℓ i j, 0 ≤ witnessA ℓ i j) ∧ ¬ (witnessA 0).IsIrreducible ∧ ¬ (witnessA 1).IsIrreducible ∧
    (aggMatrix witnessA).IsIrreducible ∧ B.IsIrreducible ∧ ¬ B.IsSymm ∧ 1 < perronCond B ∧
    0 < structPerronCond B S ∧ structPerronCond B S < perronCond B ∧
    NormedSpace.expTail 1 (Matrix.perronRoot B) < perronComm witnessA 1 ∧
    perronComm witnessA 1 < (2 * 2 : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot B) ∧
    0 < structPerronComm witnessA 1 ∧ structPerronComm witnessA 1 < perronComm witnessA 1 ∧
    structPerronComm witnessA 1 ≤ (2 * 2 : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot B) *
      (structPerronCond B S / perronCond B) ∧
    0 < totalComm witnessA 1 := by
  intro B S
  have hirr := aggMatrix_witnessA_isIrreducible
  have hBirr := isIrreducible_supraAdj witnessA_nonneg one_pos hirr
  have hnotSymm : ¬ B.IsSymm := fun hsym ↦ by
    have h01 := hsym.apply (0, 1) (0, 0); simp [B, supraAdj_apply, witnessA] at h01
  have hκ_gt : 1 < perronCond B := by
    refine lt_of_le_of_ne (one_le_perronCond hBirr) fun heq ↦ ?_
    have hyx : Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B = 1 :=
      ((perronCond_def B ▸ div_eq_one_iff_eq
        (Matrix.dotProduct_perronVec_transpose_pos hBirr).ne').mp heq.symm).symm
    have hdiff_sq : (Matrix.perronVec Bᵀ - Matrix.perronVec B) ⬝ᵥ
        (Matrix.perronVec Bᵀ - Matrix.perronVec B) = 0 := by
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,
        Matrix.perronVec_dotProduct_self hBirr.transpose, Matrix.perronVec_dotProduct_self hBirr,
        dotProduct_comm (Matrix.perronVec B), hyx]; ring
    have hy_eq_x : Matrix.perronVec Bᵀ = Matrix.perronVec B := by
      ext p; exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun q _ ↦ mul_self_nonneg (Matrix.perronVec Bᵀ q - Matrix.perronVec B q)).mp
        hdiff_sq p (Finset.mem_univ p)))
    have hBx := congrFun (Matrix.mulVec_perronVec hBirr) (0, 0)
    have hBtx := congrFun (Matrix.mulVec_perronVec hBirr.transpose) (0, 0)
    rw [hy_eq_x, supraAdj_witnessA_transpose_mulVec_00] at hBtx
    rw [supraAdj_witnessA_mulVec_00] at hBx
    have h00_eq : 2 * Matrix.perronVec B (0, 1) + Matrix.perronVec B (1, 0) =
        Matrix.perronVec B (1, 0) := by rw [hBx, hBtx, Matrix.perronRoot_transpose]
    linarith [Matrix.perronVec_pos hBirr (0, 1)]
  have hexp_pos := expTail_one_real_pos (Matrix.perronRoot_pos_of_isIrreducible hBirr)
  have hmemS : ((0, 0), (0, 1)) ∈ S := by
    rw [mem_supportPattern_blockDiagMatrix_iff, Matrix.mem_supportPattern_iff]; norm_num [witnessA]
  have hnotS : ((0, 0), (1, 0)) ∉ S := by rw [mem_supportPattern_blockDiagMatrix_iff]; simp
  have hW_pos_in : 0 < Matrix.sparsityProj S (Matrix.wilkinsonMatrix B) (0, 0) (0, 1) := by
    rw [Matrix.sparsityProj_apply, ite_eq_left hmemS]; exact Matrix.wilkinsonMatrix_pos hBirr _ _
  have hproj_pos : 0 < (open scoped Matrix.Norms.Frobenius in
      ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix B)‖) :=
    frobenius_norm_pos_of_apply_pos hW_pos_in
  have hcompl_pos : 0 < (open scoped Matrix.Norms.Frobenius in
      ‖Matrix.sparsityComplProj S (Matrix.wilkinsonMatrix B)‖) :=
    frobenius_norm_pos_of_apply_pos (by
      rw [Matrix.sparsityComplProj_apply, ite_eq_right hnotS]
      exact Matrix.wilkinsonMatrix_pos hBirr _ _)
  have hproj_lt : (open scoped Matrix.Norms.Frobenius in
      ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix B)‖) < 1 := by
    open scoped Matrix.Norms.Frobenius in
    have hpyth := Matrix.frobenius_norm_sq_add_sparsityComplProj S (Matrix.wilkinsonMatrix B)
    rw [frobenius_norm_wilkinsonMatrix_eq_one hBirr, one_pow] at hpyth
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_pos_of_pos hcompl_pos])
  have hκs_pos : 0 < structPerronCond B S := by
    rw [structPerronCond_eq_perronCond_mul]; exact mul_pos (perronCond_pos hBirr) hproj_pos
  have hκs_lt : structPerronCond B S < perronCond B := by
    rw [structPerronCond_eq_perronCond_mul]
    exact mul_lt_of_lt_one_right (perronCond_pos hBirr) hproj_lt
  have hsum_gt1 {z : Fin 2 × Fin 2 → ℝ} (hz : ∀ p, 0 < z p) (hz1 : z ⬝ᵥ z = 1) : 1 < ∑ p, z p := by
    have hsq_lt : (1 : ℝ) ^ 2 < (∑ p : Fin 2 × Fin 2, z p) ^ 2 := by
      have h01 := mul_pos (hz (0, 0)) (hz (0, 1)); have hnn := fun p ↦ (hz p).le
      rw [sq]; simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hz1 ⊢
      nlinarith [mul_nonneg (hnn (0, 0)) (hnn (1, 0)), mul_nonneg (hnn (0, 0)) (hnn (1, 1)),
        mul_nonneg (hnn (0, 1)) (hnn (1, 0)), mul_nonneg (hnn (0, 1)) (hnn (1, 1)),
        mul_nonneg (hnn (1, 0)) (hnn (1, 1))]
    exact (sq_lt_sq₀ zero_le_one (Finset.sum_nonneg fun p _ ↦ (hz p).le)).mp hsq_lt
  have hy_gt1 := hsum_gt1 (Matrix.perronVec_pos hBirr.transpose)
    (Matrix.perronVec_dotProduct_self hBirr.transpose)
  have hx_gt1 := hsum_gt1 (Matrix.perronVec_pos hBirr) (Matrix.perronVec_dotProduct_self hBirr)
  have hPc_gt : NormedSpace.expTail 1 (Matrix.perronRoot B) < perronComm witnessA 1 := by
    rw [perronComm_eq_expTail_mul_sum]; exact lt_mul_of_one_lt_right hexp_pos (by nlinarith)
  have hx_sq_lt : (∑ p : Fin 2 × Fin 2, Matrix.perronVec B p) ^ 2 < 4 := by
    have hdiff : (∑ p : Fin 2 × Fin 2, Matrix.perronVec B p) ^ 2 +
        (Matrix.perronVec B (0, 0) - Matrix.perronVec B (0, 1)) ^ 2 +
        (Matrix.perronVec B (0, 0) - Matrix.perronVec B (1, 0)) ^ 2 ≤
        4 * (Matrix.perronVec B ⬝ᵥ Matrix.perronVec B) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      nlinarith [sq_nonneg (Matrix.perronVec B (0, 0) - Matrix.perronVec B (1, 1)),
        sq_nonneg (Matrix.perronVec B (0, 1) - Matrix.perronVec B (1, 0)),
        sq_nonneg (Matrix.perronVec B (0, 1) - Matrix.perronVec B (1, 1)),
        sq_nonneg (Matrix.perronVec B (1, 0) - Matrix.perronVec B (1, 1))]
    have hne_const : ¬ (Matrix.perronVec B (0, 0) = Matrix.perronVec B (0, 1) ∧
        Matrix.perronVec B (0, 0) = Matrix.perronVec B (1, 0)) := by
      rintro ⟨h1, h2⟩; have h00 := congrFun (Matrix.mulVec_perronVec hBirr) (0, 0)
      have h10 := congrFun (Matrix.mulVec_perronVec hBirr) (1, 0)
      rw [supraAdj_witnessA_mulVec_00] at h00; rw [supraAdj_witnessA_mulVec_10] at h10
      simp only [Pi.smul_apply, smul_eq_mul] at h00 h10
      rw [← h1] at h00; rw [← h2] at h00 h10; linarith [Matrix.perronVec_pos hBirr (0, 0)]
    rw [Matrix.perronVec_dotProduct_self hBirr] at hdiff
    by_cases h1 : Matrix.perronVec B (0, 0) = Matrix.perronVec B (0, 1)
    · have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne_const ⟨h1, h⟩); nlinarith
    · have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr h1); nlinarith
  have hy_sq_le : (∑ p : Fin 2 × Fin 2, Matrix.perronVec Bᵀ p) ^ 2 ≤ 4 := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      sum_sq_le_card_of_unit (Matrix.perronVec_dotProduct_self hBirr.transpose)
  have hPc_lt : perronComm witnessA 1 <
      (2 * 2 : ℝ) * NormedSpace.expTail 1 (Matrix.perronRoot B) := by
    have hprod_lt : (∑ p, Matrix.perronVec Bᵀ p) * (∑ q, Matrix.perronVec B q) < 4 :=
      (sq_lt_sq₀ (mul_nonneg (by linarith) (by linarith)) (by norm_num)).mp <| by
        rw [mul_pow]; nlinarith [sq_nonneg (∑ p, Matrix.perronVec Bᵀ p),
          sq_nonneg (∑ q, Matrix.perronVec B q)]
    rw [perronComm_eq_expTail_mul_sum, mul_comm (2 * 2 : ℝ)]
    exact mul_lt_mul_of_pos_left (by linarith) hexp_pos
  have hPcs_pos : 0 < structPerronComm witnessA 1 := by
    rw [structPerronComm_def, dotProduct_one_mulVec_one]
    refine mul_pos hexp_pos (lt_of_lt_of_le hW_pos_in ?_)
    exact (Finset.single_le_sum (fun q _ ↦
      sparsityProj_nonneg S (Matrix.wilkinsonMatrix_nonneg B) (0, 0) q)
        (Finset.mem_univ (0, 1))).trans
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        sparsityProj_nonneg S (Matrix.wilkinsonMatrix_nonneg B) p q) (Finset.mem_univ (0, 0)))
  have hPcs_lt : structPerronComm witnessA 1 < perronComm witnessA 1 := by
    rw [structPerronComm_def, perronComm_def, dotProduct_one_mulVec_one, dotProduct_one_mulVec_one]
    refine mul_lt_mul_of_pos_left ?_ hexp_pos
    have hsum_lt : ∑ q : Fin 2 × Fin 2, Matrix.sparsityProj S (Matrix.wilkinsonMatrix B) (0, 0) q <
        ∑ q : Fin 2 × Fin 2, Matrix.wilkinsonMatrix B (0, 0) q := by
      refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨(1, 0), Finset.mem_univ _, ?_⟩
      · rw [Matrix.sparsityProj_apply]; split_ifs
        · exact le_rfl
        · exact Matrix.wilkinsonMatrix_nonneg B (0, 0) q
      · rw [Matrix.sparsityProj_apply, ite_eq_right hnotS]
        exact Matrix.wilkinsonMatrix_pos hBirr _ _
    exact Finset.sum_lt_sum (fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
      rw [Matrix.sparsityProj_apply]; split_ifs
      · exact le_rfl
      · exact Matrix.wilkinsonMatrix_nonneg B p q) ⟨(0, 0), Finset.mem_univ _, hsum_lt⟩
  exact ⟨witnessA_nonneg, witnessA_zero_not_isIrreducible, witnessA_one_not_isIrreducible,
    hirr, hBirr, hnotSymm, hκ_gt, hκs_pos, hκs_lt, hPc_gt, hPc_lt, hPcs_pos, hPcs_lt,
    structPerronComm_le_mul_structPerronCond_div witnessA 1,
    totalComm_pos (by omega) (by omega) witnessA_nonneg one_pos hirr⟩

/-- Undirected 2-layer, 2-vertex multiplex witness: layer `0` is a symmetric 2-cycle and layer `1`
has only a self-loop at vertex `0` (hence is reducible), while `aggMatrix witnessSymmA` and
`supraAdj witnessSymmA 1` are symmetric and irreducible. -/
def witnessSymmA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun ℓ ↦ if ℓ = 0 then Matrix.of ![![0, 1], ![1, 0]] else Matrix.of ![![1, 0], ![0, 0]]

/-- Symmetry of every layer adjacency matrix in `witnessSymmA`. -/
theorem witnessSymmA_isSymm (ℓ : Fin 2) : (witnessSymmA ℓ).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp [witnessSymmA]

private lemma witnessSymmA_nonneg (ℓ i j : Fin 2) : 0 ≤ witnessSymmA ℓ i j := by
  fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> norm_num [witnessSymmA]

private lemma aggMatrix_witnessSymmA_isIrreducible : (aggMatrix witnessSymmA).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (aggMatrix_nonneg witnessSymmA_nonneg)]
  intro i j; refine ⟨2, by omega, ?_⟩; fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, aggMatrix_apply, witnessSymmA, Fin.sum_univ_two]

/-- Joint intended-domain properties for the undirected witness `witnessSymmA` at `γ = 1`. -/
theorem witnessSymmA_properties :
    let B := supraAdj witnessSymmA 1
    let hB : B.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (supraAdj_isSymm witnessSymmA_isSymm)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
    (∀ ℓ, (witnessSymmA ℓ).IsSymm) ∧ (aggMatrix witnessSymmA).IsIrreducible ∧ perronCond B = 1 ∧
    totalComm witnessSymmA 1 = perronComm witnessSymmA 1 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin 2 × Fin 2)) ↦ 0 < k.val),
        NormedSpace.expTail 1 (hB.eigenvalues₀ k) *
          ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(hB.eigenvectorBasis (e k))) ^ 2 ∧
    0 < perronComm witnessSymmA 1 ∧ 0 < totalComm witnessSymmA 1 := by
  have hirr := aggMatrix_witnessSymmA_isIrreducible
  have hBirr := isIrreducible_supraAdj witnessSymmA_nonneg one_pos hirr
  exact ⟨witnessSymmA_isSymm, hirr,
    perronCond_supraAdj_eq_one_of_isSymm (by omega) (by omega)
      witnessSymmA_isSymm witnessSymmA_nonneg one_pos hirr,
    totalComm_eq_perronComm_add_sum_of_isSymm (by omega) (by omega)
      witnessSymmA_isSymm witnessSymmA_nonneg one_pos hirr,
    lt_of_lt_of_le (expTail_one_real_pos (Matrix.perronRoot_pos_of_isIrreducible hBirr))
      (expTail_perronRoot_le_perronComm witnessSymmA_nonneg one_pos hirr),
    totalComm_pos (by omega) (by omega) witnessSymmA_nonneg one_pos hirr⟩

end Witnesses

end Papers.arxiv_2409_05575
