module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11744.BlockEncoding
public import Papers.arxiv_2407_11744.QSVTTransform
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Grid Loading and Multivariate Polynomial Block Encodings

This module formalizes Section 3.1 (`main.tex:316-446`) of Nghiem–Sukeno–Zhang–Wei
(`arXiv:2407.11744`):

1. **Controlled-rotation diagonal loading** (`eqn: rotation`, `eq:rotation`, `main.tex:326-338`):
   `controlledRotUnitary` and `controlledRot_diagBlockEncoding_exact`, producing an exact block
   encoding of `(1 / √|ι|) diag(f)` for any bounded real function `|f(j)| ≤ 1` on a finite grid `ι`.
2. **Lemma `lemma: uniformloading`** (`main.tex:317-360`): `uniformGridMatrix`,
   `lemma_uniformloading_exact`, and `lemma_uniformloading` (using `lemma_amp_amp` with
   `γ = √N`, `δ = 1 / 4 ∈ (0, 1 / 2)` — repairing the `δ = 1 / 2` boundary point at `j = 0` in
   `main.tex:358`, documented in `uniformGrid_delta_half_boundary`).
3. **Lemma `lemma: linearloading`** (`main.tex:364-367`, González-Conde et al. 2024):
   `linearNormConst`, `linearGridMatrix`, and `lemma_linearloading`.
4. **Bivariate polynomial construction** (`main.tex:373-428`): `bivariateExample_blockEncoding`
   realizing `(1 / 2) diag(x_i^3 + x_i y_j^2)` on a `2 × 2` grid.
5. **Lemma `lemma: gridpoly`** (`main.tex:442-445`): `paddedIterBlockEncoding`,
   `lemma_tensorproduct_approx`, `gridPolyMatrix`, `polyL1Norm`, `lemma_gridpoly`, and
   `lemma_gridpoly_scaled`, block-encoding any multivariate polynomial `f : MvPolynomial (Fin d) ℝ`
   on a `d`-dimensional grid via padded monomial powers, tensor products, and weighted LCU.
-/

public section

namespace Papers.arxiv_2407_11744

open Matrix Finset MvPolynomial
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Operator Norm Bound for Diagonal Matrices -/

/-- The `ℓ²`-operator norm of a diagonal matrix is bounded by the supremum of the norms of its
diagonal entries. -/
theorem l2_opNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i, ‖d i‖ ≤ B) :
    ‖Matrix.diagonal d‖ ≤ B := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.ofLp_toEuclideanCLM, mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) v),
    mul_nonneg hB (norm_nonneg v)]

/-! ### Controlled-Rotation Diagonal Loading (`eqn: rotation`, `eq:rotation`) -/

/-- Controlled-rotation unitary mapping `|0⟩|j⟩ ↦ (f(j) |0⟩ + √(1 - f(j)²) |1⟩)|j⟩`
(`eqn: rotation`, `main.tex:327, 558, 576, 592`). -/
noncomputable def controlledRotUnitary {ι : Type*} [DecidableEq ι] (f : ι → ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun p q ↦
    if p.2 = q.2 then
      match p.1, q.1 with
      | false, false => (f p.2 : ℂ)
      | false, true  => (Real.sqrt (1 - (f p.2) ^ 2) : ℂ)
      | true,  false => (Real.sqrt (1 - (f p.2) ^ 2) : ℂ)
      | true,  true  => -(f p.2 : ℂ)
    else 0

theorem controlledRotUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    controlledRotUnitary f ∈ unitaryGroup (Bool × ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    have h1f : 0 ≤ 1 - (f i) ^ 2 := by
      have hsq : (f i) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hf i, abs_nonneg (f i)]
      linarith
    have hsq_c : ((Real.sqrt (1 - (f i) ^ 2) : ℂ) * (Real.sqrt (1 - (f i) ^ 2) : ℂ)) =
        1 - (f i : ℂ) ^ 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1f]; push_cast; rfl
    have hterm : ∀ b : Bool,
        ∑ k : ι, controlledRotUnitary f (b₁, i) (b, k) *
            star (controlledRotUnitary f (b₂, i) (b, k)) =
          controlledRotUnitary f (b₁, i) (b, i) *
            star (controlledRotUnitary f (b₂, i) (b, i)) := fun b ↦ by
      rw [Finset.sum_eq_single i]
      · intro k _ hk; simp [controlledRotUnitary, Ne.symm hk]
      · simp
    rw [hterm true, hterm false]
    cases b₁ <;> cases b₂ <;> simp only [controlledRotUnitary, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, star_neg, Complex.star_def, Complex.conj_ofReal]
    · linear_combination hsq_c
    · ring
    · ring
    · linear_combination hsq_c
  · simp only [hij, and_false, ↓reduceIte]
    have hzero : ∀ b : Bool,
        ∑ k : ι, controlledRotUnitary f (b₁, i) (b, k) *
            star (controlledRotUnitary f (b₂, j) (b, k)) = 0 := fun b ↦ by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [controlledRotUnitary, Ne.symm hij]
      · simp [controlledRotUnitary, hik]
    rw [hzero true, hzero false, add_zero]

/-- **Controlled-rotation diagonal block encoding** (`main.tex:326-338`):
for any finite index type `ι` with basepoint `i₀ : ι` and any real function `f : ι → ℝ` with
`|f j| ≤ 1`, combining uniform state preparation, `controlledRotUnitary f`, and `lemma_diagonal_fin`
produces an exact unitary block encoding of `(1 / √|ι|) · diag(f)`. -/
theorem controlledRot_diagBlockEncoding_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {f : ι → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    ∃ W : Matrix (((Bool × ι) × Bool) × ι) (((Bool × ι) × Bool) × ι) ℂ,
      IsExactBlockEncoding ((false, i₀), false)
        (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℂ) • Matrix.diagonal (fun j ↦ (f j : ℂ))) W := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_rpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard_pos
  -- Uniform state preparation unitary on ι
  let v_unif : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun _ : ι ↦ (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ))
  have hv_norm : ‖v_unif‖ = 1 := by
    have hsq : ‖v_unif‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : ι, ‖v_unif.ofLp j‖ ^ 2 = ((Fintype.card ι : ℝ))⁻¹ := fun j ↦ by
        simp only [v_unif, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt hcard_rpos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hcard_rpos)
    nlinarith [norm_nonneg v_unif]
  obtain ⟨U_unif, hU_unif_unit, hU_unif_col⟩ := exists_unitary_col_eq i₀ hv_norm
  -- Combined preparation unitary V = R_f * (I_Bool ⊗ U_unif)
  let V : Matrix (Bool × ι) (Bool × ι) ℂ :=
    controlledRotUnitary f * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_unif)
  have hV_unit : V ∈ unitaryGroup (Bool × ι) ℂ :=
    mul_mem (controlledRotUnitary_mem_unitaryGroup hf)
      (kronecker_mem_unitary (one_mem _) hU_unif_unit)
  have hV_col : ∀ j : ι,
      V (false, j) (false, i₀) = ((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℂ) * (f j : ℂ) := by
    intro j
    simp only [V, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
      Matrix.one_apply, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, one_mul]
    rw [Finset.sum_eq_single j]
    · simp only [controlledRotUnitary, ↓reduceIte, hU_unif_col j, v_unif, Complex.ofReal_inv]
      ring
    · intro k _ hk; simp [controlledRotUnitary, Ne.symm hk]
    · simp
  -- Transport to Fin N via an equivalence mapping (false, i₀) ↦ 0 and invoke lemma_diagonal_fin
  let N : ℕ := Fintype.card (Bool × ι)
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨(false, i₀)⟩
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN_pos⟩
  let e₀ : Bool × ι ≃ Fin N := Fintype.equivFin (Bool × ι)
  let e : Bool × ι ≃ Fin N := e₀.trans (Equiv.swap (e₀ (false, i₀)) 0)
  have he0 : e (false, i₀) = 0 := by simp [e]
  have he_symm0 : e.symm 0 = (false, i₀) := by rw [← he0, Equiv.symm_apply_apply]
  let V_fin : Matrix (Fin N) (Fin N) ℂ := V.submatrix e.symm e.symm
  have hV_fin_unit : V_fin ∈ unitaryGroup (Fin N) ℂ := submatrix_equiv_mem_unitary.mpr hV_unit
  have hdiag := (isExactBlockEncoding_iff _ _ _).mp (lemma_diagonal_fin hV_fin_unit)
  let e_tot : ((Bool × ι) × Bool) × ι ≃ Fin N × Fin N :=
    (Equiv.prodAssoc (Bool × ι) Bool ι).trans (Equiv.prodCongr e e)
  let W : Matrix (((Bool × ι) × Bool) × ι) (((Bool × ι) × Bool) × ι) ℂ :=
    (diagonalBlockEncodingFin V_fin).submatrix e_tot e_tot
  refine ⟨W, (isExactBlockEncoding_iff _ _ _).mpr
    ⟨submatrix_equiv_mem_unitary.mpr hdiag.1, ?_⟩⟩
  ext i j
  have htop : topLeftBlock ((false, i₀), false) W i j =
      topLeftBlock (0 : Fin N) (diagonalBlockEncodingFin V_fin) (e (false, i)) (e (false, j)) := by
    simp only [topLeftBlock_apply, W, submatrix_apply, e_tot, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply, he0]
  rw [htop, hdiag.2]
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, V_fin, submatrix_apply, Equiv.symm_apply_apply, he_symm0, hV_col i]
  · have hne : e (false, i) ≠ e (false, j) := fun h ↦ hij (by simpa using e.injective h)
    simp [hij, hne]

/-! ### Lemma `lemma: uniformloading` (`main.tex:317-360`) -/

/-- Centered uniform grid coordinate `(j - N / 2) / N` (`main.tex:321`). -/
noncomputable def uniformGridPt (N : ℕ) (j : Fin N) : ℝ :=
  ((j : ℝ) - (N : ℝ) / 2) / (N : ℝ)

/-- Centered uniform 1D grid diagonal matrix `A = (1 / N) ∑_{j=0}^{N-1} (j - N / 2) |j⟩⟨j|`
(`main.tex:321`). -/
noncomputable def uniformGridMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun j : Fin N ↦ (uniformGridPt N j : ℂ))

theorem uniformGridMatrix_eq_diagonal (N : ℕ) :
    uniformGridMatrix N = Matrix.diagonal (fun j : Fin N ↦ (uniformGridPt N j : ℂ)) := by rfl

theorem uniformGridMatrix_entry_abs_le_half {N : ℕ} (hN : 0 < N) (j : Fin N) :
    |uniformGridPt N j| ≤ 1 / 2 := by
  unfold uniformGridPt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast le_of_lt j.isLt
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hNpos]; linarith
  · rw [div_le_iff₀ hNpos]; linarith

/-- Boundary note for `main.tex:358`: at `j = 0`, the pre-amplification singular value
`|(2 j - N) / (2 N √N)|` equals `1 / (2 √N)`, hitting the boundary of `δ = 1 / 2` (which also
lies outside the open interval `(0, 1 / 2)` required by `lemma: amp_amp`). Choosing
`δ = 1 / 4 ∈ (0, 1 / 2)` keeps every singular value strictly inside `[0, (1 - δ) / √N]`. -/
theorem uniformGrid_delta_half_boundary {N : ℕ} (hN : 0 < N) :
    |((0 : ℝ) - (N : ℝ) / 2) / ((N : ℝ) * Real.sqrt (N : ℝ))| =
      1 / (2 * Real.sqrt (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [zero_sub, neg_div, abs_neg, abs_of_pos (by positivity)]
  field_simp [ne_of_gt hNpos, ne_of_gt hsq]

/-- Pre-amplification step of `lemma: uniformloading` (`main.tex:333-338`): exact block encoding of
`(1 / √N) · uniformGridMatrix N`. -/
theorem lemma_uniformloading_exact {N : ℕ} [NeZero N] :
    ∃ W : Matrix (((Bool × Fin N) × Bool) × Fin N) (((Bool × Fin N) × Bool) × Fin N) ℂ,
      IsExactBlockEncoding ((false, (0 : Fin N)), false)
        (((Real.sqrt (N : ℝ))⁻¹ : ℂ) • uniformGridMatrix N) W := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : ∀ j : Fin N, |uniformGridPt N j| ≤ 1 := fun j ↦
    (uniformGridMatrix_entry_abs_le_half hNpos j).trans (by norm_num)
  obtain ⟨W, hW⟩ := controlledRot_diagBlockEncoding_exact (0 : Fin N) hf
  refine ⟨W, ?_⟩
  simpa only [Fintype.card_fin, uniformGridMatrix] using hW

/-- **Lemma `lemma: uniformloading`** (`main.tex:317-360`):
for any `N ≥ 2` and `ε ∈ (0, 1 / 2)`, combining `lemma_uniformloading_exact` with singular-value
amplification (`lemma_amp_amp`, `γ = √N`, `δ = 1 / 4 ∈ (0, 1 / 2)`) yields a `(1, ε)`-block-encoding
of `uniformGridMatrix N = (1 / N) ∑_{j=0}^{N-1} (j - N / 2) |j⟩⟨j|` using an odd QSVT circuit of
degree `d ≤ 4800 √N log(32 √N / ε) + 21` (`O(√N log(N / ε))` calls to the pre-amplified unitary). -/
theorem lemma_uniformloading {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    have : NeZero N := ⟨by omega⟩
    ∃ (W : Matrix (((Bool × Fin N) × Bool) × Fin N) (((Bool × Fin N) × Bool) × Fin N) ℂ)
      (d : ℕ) (Ψ : Fin (d + 1) → ℝ),
      Odd d ∧
      (d : ℝ) ≤ 4800 * Real.sqrt (N : ℝ) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 ∧
      IsBlockEncoding (false, ((false, (0 : Fin N)), false)) 1 ε (uniformGridMatrix N)
        (qsvtRealUnitary ((false, (0 : Fin N)), false) W d Ψ) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hγ : 1 < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hγ_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  obtain ⟨W, hW⟩ := lemma_uniformloading_exact (N := N)
  have hAnorm : ‖((Real.sqrt (N : ℝ))⁻¹ : ℂ) • uniformGridMatrix N‖ ≤
      (1 - (1 / 4 : ℝ)) / Real.sqrt (N : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have hdiag : ‖uniformGridMatrix N‖ ≤ 1 / 2 := by
      refine l2_opNorm_diagonal_le _ (by norm_num) fun j ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact uniformGridMatrix_entry_abs_le_half hNpos j
    calc (Real.sqrt (N : ℝ))⁻¹ * ‖uniformGridMatrix N‖
        ≤ (Real.sqrt (N : ℝ))⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hγ_pos.le)
      _ ≤ (1 - 1 / 4) / Real.sqrt (N : ℝ) := by
          rw [show (1 - (1 / 4 : ℝ)) / Real.sqrt (N : ℝ) =
              (Real.sqrt (N : ℝ))⁻¹ * (1 - 1 / 4) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hγ_pos.le)
  obtain ⟨d, Ψ, hd_odd, hd_le, hamp⟩ :=
    lemma_amp_amp hγ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      hε0 hε1 hAnorm hW
  have hscale : ((Real.sqrt (N : ℝ) : ℂ) • (((Real.sqrt (N : ℝ))⁻¹ : ℂ) • uniformGridMatrix N)) =
      uniformGridMatrix N := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hγ_pos)), one_smul]
  rw [hscale] at hamp
  refine ⟨W, d, Ψ, hd_odd, ?_, hamp⟩
  have h4800 :
      1200 * (Real.sqrt (N : ℝ) / (1 / 4 : ℝ)) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 =
      4800 * Real.sqrt (N : ℝ) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 := by ring
  linarith

/-! ### Lemma `lemma: linearloading` (`main.tex:364-367`, González-Conde et al. 2024) -/

/-- Exact sum-of-squares identity `∑_{j=0}^{N-1} j² = (2N - 1)(N - 1)N / 6`. -/
theorem sum_sq_fin (N : ℕ) :
    ∑ j : Fin N, ((j : ℝ) ^ 2) =
      ((2 * (N : ℝ) - 1) * ((N : ℝ) - 1) * (N : ℝ)) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Normalization constant `C = √((2N - 1)(N - 1)N / 6)` from `lemma: linearloading`
(`main.tex:366`). -/
noncomputable def linearNormConst (N : ℕ) : ℝ :=
  Real.sqrt (((2 * (N : ℝ) - 1) * ((N : ℝ) - 1) * (N : ℝ)) / 6)

/-- Linearly weighted diagonal matrix `A = (1 / C) ∑_{j=0}^{N-1} j |j⟩⟨j|` (`main.tex:366`). -/
noncomputable def linearGridMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun j : Fin N ↦ (((j : ℝ) / linearNormConst N) : ℂ))

/-- **Lemma `lemma: linearloading`** (`main.tex:364-367`, González-Conde et al. 2024):
for any `N ≥ 2`, there exists a state-preparation unitary `U ∈ U(N)` such that
`diagonalBlockEncodingFin U` is an exact block encoding of `linearGridMatrix N`. -/
theorem lemma_linearloading {N : ℕ} (hN : 2 ≤ N) :
    have : NeZero N := ⟨by omega⟩
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      U ∈ unitaryGroup (Fin N) ℂ ∧
      IsExactBlockEncoding (0 : Fin N) (linearGridMatrix N) (diagonalBlockEncodingFin U) := by
  have : NeZero N := ⟨by omega⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hCsq_pos : 0 < ((2 * (N : ℝ) - 1) * ((N : ℝ) - 1) * (N : ℝ)) / 6 := by
    have h1 : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (N : ℝ) := by linarith
    positivity
  have hCsq : (linearNormConst N) ^ 2 = ((2 * (N : ℝ) - 1) * ((N : ℝ) - 1) * (N : ℝ)) / 6 :=
    Real.sq_sqrt hCsq_pos.le
  let v : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 (fun j : Fin N ↦ (((j : ℝ) / linearNormConst N) : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin N, ‖v.ofLp j‖ ^ 2 = (j : ℝ) ^ 2 / (linearNormConst N) ^ 2 := fun j ↦ by
        change ‖((j : ℝ) / linearNormConst N : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      simp_rw [hterm, ← Finset.sum_div, sum_sq_fin, hCsq]
      exact div_self (ne_of_gt hCsq_pos)
    nlinarith [norm_nonneg v]
  obtain ⟨U, hU_unit, hU_col⟩ := exists_unitary_col_eq (0 : Fin N) hv_norm
  refine ⟨U, hU_unit, ?_⟩
  have hdiag := lemma_diagonal_fin hU_unit
  have heq : Matrix.diagonal (fun j : Fin N ↦ U j 0) = linearGridMatrix N := by
    ext i j
    simp only [diagonal_apply, linearGridMatrix, hU_col i, v]
  rwa [heq] at hdiag

/-! ### Bivariate Polynomial Example (`main.tex:373-428`) -/

/-- **Bivariate polynomial example** (`main.tex:373-428`): given exact block encodings `U_X` and
`U_Y` of `2 × 2` diagonal matrices `X = diag(x)` and `Y = diag(y)`, combining `lemma_tensorproduct`,
`isBlockEncoding_iteratedProduct`, and `lemma_sumencoding` constructs an exact block encoding of
`(1 / 2) ((X ⊗ I₂)³ + X ⊗ Y²) = (1 / 2) diag(x_i³ + x_i y_j²)`. -/
theorem bivariateExample_blockEncoding {κ : Type*} [Fintype κ] [DecidableEq κ]
    {z₀ : κ} {x y : Fin 2 → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    {U_X U_Y : Matrix (κ × Fin 2) (κ × Fin 2) ℂ}
    (hUX : IsExactBlockEncoding z₀ (Matrix.diagonal fun i ↦ (x i : ℂ)) U_X)
    (hUY : IsExactBlockEncoding z₀ (Matrix.diagonal fun j ↦ (y j : ℂ)) U_Y) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (z' : κ')
      (U_f : Matrix (κ' × (Fin 2 × Fin 2)) (κ' × (Fin 2 × Fin 2)) ℂ),
      IsExactBlockEncoding z'
        ((1 / 2 : ℂ) • Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
          ((x p.1 ^ 3 + x p.1 * y p.2 ^ 2 : ℝ) : ℂ)) U_f := by
  -- Use Fin (Fintype.card κ) so κ' lives in Type 0 cleanly
  let Nκ : ℕ := Fintype.card κ
  let e : κ ≃ Fin Nκ := Fintype.equivFin κ
  let e_sys : Fin Nκ × Fin 2 ≃ κ × Fin 2 := Equiv.prodCongr e.symm (Equiv.refl _)
  let UX' : Matrix (Fin Nκ × Fin 2) (Fin Nκ × Fin 2) ℂ := U_X.submatrix e_sys e_sys
  let UY' : Matrix (Fin Nκ × Fin 2) (Fin Nκ × Fin 2) ℂ := U_Y.submatrix e_sys e_sys
  have hUX' : IsExactBlockEncoding (e z₀) (Matrix.diagonal fun i ↦ (x i : ℂ)) UX' := by
    rw [isExactBlockEncoding_iff] at hUX ⊢
    refine ⟨submatrix_equiv_mem_unitary.mpr hUX.1, ?_⟩
    ext i j
    simpa [topLeftBlock_apply, UX', e_sys] using congrFun (congrFun hUX.2 i) j
  have hUY' : IsExactBlockEncoding (e z₀) (Matrix.diagonal fun j ↦ (y j : ℂ)) UY' := by
    rw [isExactBlockEncoding_iff] at hUY ⊢
    refine ⟨submatrix_equiv_mem_unitary.mpr hUY.1, ?_⟩
    ext i j
    simpa [topLeftBlock_apply, UY', e_sys] using congrFun (congrFun hUY.2 i) j
  have hXnorm : ‖Matrix.diagonal fun i : Fin 2 ↦ (x i : ℂ)‖ ≤ 1 :=
    l2_opNorm_diagonal_le _ zero_le_one fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx i
  have hYnorm : ‖Matrix.diagonal fun j : Fin 2 ↦ (y j : ℂ)‖ ≤ 1 :=
    l2_opNorm_diagonal_le _ zero_le_one fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hy j
  -- Term 1: (X ⊗ I₂)³ via tensorBlockEncoding and 3-fold iterated product
  let U_I : Matrix (Fin Nκ × Fin 2) (Fin Nκ × Fin 2) ℂ :=
    (1 : Matrix (Fin Nκ) (Fin Nκ) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hUI : IsExactBlockEncoding (e z₀) (1 : Matrix (Fin 2) (Fin 2) ℂ) U_I := by
    rw [isExactBlockEncoding_iff]
    refine ⟨kronecker_mem_unitary (one_mem _) (one_mem _), ?_⟩
    ext i j; simp [topLeftBlock_apply, U_I, Matrix.one_apply]
  have hXI : IsExactBlockEncoding (e z₀, e z₀)
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (tensorBlockEncoding UX' U_I) := lemma_tensorproduct_two hUX' hUI
  have hXI_be : IsBlockEncoding (e z₀, e z₀) 1 0
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (tensorBlockEncoding UX' U_I) := by
    have h := (isExactBlockEncoding_iff _ _ _).mp hXI
    exact (isBlockEncoding_iff _ _ _ _ _).mpr ⟨h.1, by simp [h.2]⟩
  have hXI_norm : ‖Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
    calc _ ≤ ‖Matrix.diagonal fun i ↦ (x i : ℂ)‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
          l2_opNorm_kronecker_le _ _
      _ ≤ 1 * 1 := mul_le_mul hXnorm (l2_opNorm_le_one_of_mem_unitaryGroup (one_mem _))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hXI3 : IsBlockEncoding (iterAncZero (e z₀, e z₀) 3) 1 0
      ((Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 3)
      (iteratedProductBlockEncoding (tensorBlockEncoding UX' U_I) 3) := by
    simpa using isBlockEncoding_iteratedProduct hXI_norm le_rfl hXI_be 3
  -- Term 2: X ⊗ Y² padded to the same ancilla type IterAnc (Fin Nκ × Fin Nκ) 3
  have hY2 : IsExactBlockEncoding (e z₀, e z₀)
      (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ)))
      (productBlockEncoding UY' UY') := lemma_product_exact hUY' hUY'
  have hXY2_raw : IsExactBlockEncoding (e z₀, (e z₀, e z₀))
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ
        (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ))))
      (tensorBlockEncoding UX' (productBlockEncoding UY' UY')) :=
    lemma_tensorproduct_two hUX' hY2
  have hXY2_be : IsBlockEncoding (e z₀, (e z₀, e z₀)) 1 0
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ
        (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ))))
      (tensorBlockEncoding UX' (productBlockEncoding UY' UY')) := by
    have h := (isExactBlockEncoding_iff _ _ _).mp hXY2_raw
    exact (isBlockEncoding_iff _ _ _ _ _).mpr ⟨h.1, by simp [h.2]⟩
  -- Pad both terms to a common ancilla type via isBlockEncoding_pad
  let κ1 := IterAnc (Fin Nκ × Fin Nκ) 3
  let κ2 := Fin Nκ × (Fin Nκ × Fin Nκ)
  let U1_raw := ((1 : Matrix κ2 κ2 ℂ) ⊗ₖ
    iteratedProductBlockEncoding (tensorBlockEncoding UX' U_I) 3).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  let U1 := U1_raw.submatrix
    (Equiv.prodCongr (Equiv.prodComm κ1 κ2) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.prodComm κ1 κ2) (Equiv.refl _))
  have hT1 : IsExactBlockEncoding (iterAncZero (e z₀, e z₀) 3, (e z₀, (e z₀, e z₀)))
      ((Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 3) U1 := by
    have hp := isBlockEncoding_pad (μ := κ2) (e z₀, (e z₀, e z₀)) hXI3
    rw [isBlockEncoding_iff] at hp
    rw [isExactBlockEncoding_iff]
    refine ⟨submatrix_equiv_mem_unitary.mpr hp.1, ?_⟩
    have h0 : (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 3 -
        topLeftBlock ((e z₀, (e z₀, e z₀)), iterAncZero (e z₀, e z₀) 3) U1_raw = 0 :=
      norm_le_zero_iff.mp (by simpa only [Complex.ofReal_one, one_smul] using hp.2)
    have heq := sub_eq_zero.mp h0
    ext i j
    simpa [topLeftBlock_apply, U1, submatrix_apply] using (congrFun (congrFun heq i) j).symm
  let U2 := ((1 : Matrix κ1 κ1 ℂ) ⊗ₖ
    tensorBlockEncoding UX' (productBlockEncoding UY' UY')).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  have hT2 : IsExactBlockEncoding (iterAncZero (e z₀, e z₀) 3, (e z₀, (e z₀, e z₀)))
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ
        (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ)))) U2 := by
    have hp := isBlockEncoding_pad (μ := κ1) (iterAncZero (e z₀, e z₀) 3) hXY2_be
    rw [isBlockEncoding_iff] at hp
    rw [isExactBlockEncoding_iff]
    refine ⟨hp.1, ?_⟩
    have h0 := norm_le_zero_iff.mp (by simpa only [Complex.ofReal_one, one_smul] using hp.2)
    exact (sub_eq_zero.mp h0).symm
  let U_pair : Fin 2 → Matrix ((κ1 × κ2) × (Fin 2 × Fin 2)) ((κ1 × κ2) × (Fin 2 × Fin 2)) ℂ :=
    fun t ↦ if t = 0 then U1 else U2
  let M_pair : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun t ↦ if t = 0 then
      (Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 3
    else
      Matrix.diagonal (fun i ↦ (x i : ℂ)) ⊗ₖ
        (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ)))
  have hpair : ∀ t : Fin 2,
      IsExactBlockEncoding (iterAncZero (e z₀, e z₀) 3, (e z₀, (e z₀, e z₀)))
        (M_pair t) (U_pair t) := fun t ↦ by
    fin_cases t
    · simpa [M_pair, U_pair] using hT1
    · simpa [M_pair, U_pair] using hT2
  obtain ⟨W_sum, hsum⟩ :=
    lemma_sumencoding (m := 2) (by norm_num) (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun _ ↦ Or.inl rfl) hpair
  refine ⟨Fin 2 × (κ1 × κ2), inferInstance, inferInstance,
    (⟨0, by norm_num⟩, (iterAncZero (e z₀, e z₀) 3, (e z₀, (e z₀, e z₀)))), W_sum, ?_⟩
  have htarget :
      (1 / 2 : ℂ) • Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦
        ((x p.1 ^ 3 + x p.1 * y p.2 ^ 2 : ℝ) : ℂ)) =
      (((2 : ℕ) : ℂ)⁻¹) • ∑ t : Fin 2, ((1 : ℤ) : ℂ) • M_pair t := by
    have hdiag1 : Matrix.diagonal (fun i : Fin 2 ↦ (x i : ℂ)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ (x p.1 : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
    have hpow3 : (Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ (x p.1 : ℂ))) ^ 3 =
        Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ ((x p.1 : ℂ) ^ 3)) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext p q; simp only [diagonal_apply]; split_ifs <;> ring
    have hdiag2 : Matrix.diagonal (fun i : Fin 2 ↦ (x i : ℂ)) ⊗ₖ
        (Matrix.diagonal (fun j ↦ (y j : ℂ)) * Matrix.diagonal (fun j ↦ (y j : ℂ))) =
        Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ (x p.1 : ℂ) * (y p.2 : ℂ) ^ 2) := by
      rw [diagonal_mul_diagonal]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [kroneckerMap_apply, diagonal_apply, Prod.mk.injEq]
      by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2, sq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two]
    simp only [M_pair, ↓reduceIte, h10, Int.cast_one, one_smul, hdiag1, hpow3, hdiag2,
      Nat.cast_ofNat]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [htarget]
  exact hsum

/-! ### Lemma `lemma: gridpoly` (`main.tex:442-445`) -/

/-- Distinguished zero ancilla state in `IterAnc κ D`. -/
def paddedAncZero.{u} {κ : Type u} (z₀ : κ) : (D : ℕ) → IterAnc κ D
  | 0 => PUnit.unit
  | D + 1 => (z₀, paddedAncZero z₀ D)

/-- Padded `m`-th power block encoding on fixed ancilla `IterAnc κ D` (`m ≤ D`): multiplies `m`
copies of `U` and `D - m` copies of the trivial identity block encoding `1_κ ⊗ 1_ι` so that every
exponent `m ≤ D` shares the exact same ancilla register `IterAnc κ D`. -/
def paddedIterBlockEncoding.{u, v} {κ : Type u} {ι : Type v} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (U : Matrix (κ × ι) (κ × ι) ℂ) :
    (D m : ℕ) → Matrix (IterAnc κ D × ι) (IterAnc κ D × ι) ℂ
  | 0, _ => (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)
  | D + 1, 0 =>
      productBlockEncoding ((1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ))
        (paddedIterBlockEncoding U D 0)
  | D + 1, m + 1 =>
      productBlockEncoding U (paddedIterBlockEncoding U D m)

/-- For every `m ≤ D`, `paddedIterBlockEncoding U D m` is a `(1, m * ε)`-block-encoding of `A^m`
on the fixed ancilla `IterAnc κ D`. -/
theorem isBlockEncoding_paddedIter.{u, v} {κ : Type u} {ι : Type v} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hA : ‖A‖ ≤ 1) (hε : 0 ≤ ε)
    (hU : IsBlockEncoding z₀ 1 ε A U) :
    ∀ (D m : ℕ), m ≤ D →
      IsBlockEncoding (paddedAncZero z₀ D) 1 (m * ε) (A ^ m) (paddedIterBlockEncoding U D m)
  | 0, 0, _ => by
      simp only [Nat.cast_zero, zero_mul, pow_zero, paddedAncZero, paddedIterBlockEncoding]
      change IsBlockEncoding (PUnit.unit : PUnit.{u + 1}) 1 0 (1 : Matrix ι ι ℂ)
        ((1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) ⊗ₖ (1 : Matrix ι ι ℂ))
      have h := (isExactBlockEncoding_iff _ _ _).mp
        (isExactBlockEncoding_self (one_mem (unitaryGroup ι ℂ)))
      refine (isBlockEncoding_iff _ _ _ _ _).mpr ⟨h.1, ?_⟩
      rw [Complex.ofReal_one, one_smul, h.2, sub_self, norm_zero]
  | 0, m + 1, h => by omega
  | D + 1, 0, _ => by
      have h1 : IsBlockEncoding z₀ 1 0 (1 : Matrix ι ι ℂ)
          ((1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
        rw [isBlockEncoding_iff]
        refine ⟨kronecker_mem_unitary (one_mem _) (one_mem _), ?_⟩
        have htop : topLeftBlock z₀ ((1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) = 1 := by
          ext i j; simp [topLeftBlock_apply, Matrix.one_apply]
        rw [Complex.ofReal_one, one_smul, htop, sub_self, norm_zero]
      have ih := isBlockEncoding_paddedIter hA hε hU D 0 (Nat.zero_le D)
      have hprod := lemma_product (α₁ := 1) (α₂ := 1) zero_le_one h1 ih
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, mul_zero, add_zero] at hprod ⊢
      rw [isBlockEncoding_iff] at hprod ⊢
      exact hprod
  | D + 1, m + 1, h => by
      have ih := isBlockEncoding_paddedIter hA hε hU D m (by omega)
      have hprod := lemma_product (α₁ := 1) (α₂ := 1) zero_le_one hU ih
      simp only [one_mul, Nat.cast_add, Nat.cast_one, pow_succ', paddedAncZero,
        paddedIterBlockEncoding] at hprod ⊢
      refine (hprod.mono_eps ?_)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hε]

/-- Approximate `m`-fold tensor product block encoding (`lemma: tensorproduct`,
`main.tex:670-673`): if each `U r` is a `(1, ε r)`-block-encoding of `M r` with `‖M r‖ ≤ 1`, then
`piTensorBlockEncoding U` is a `(1, ∑ r, ε r)`-block-encoding of `piKronecker M`. -/
theorem lemma_tensorproduct_approx {m : ℕ} {κ ι : Fin m → Type*}
    [∀ r, Fintype (κ r)] [∀ r, Fintype (ι r)]
    [∀ r, DecidableEq (κ r)] [∀ r, DecidableEq (ι r)]
    {z₀ : ∀ r : Fin m, κ r} {ε : Fin m → ℝ}
    {M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ}
    {U : ∀ r : Fin m, Matrix (κ r × ι r) (κ r × ι r) ℂ}
    (hM : ∀ r, ‖M r‖ ≤ 1)
    (hU : ∀ r, IsBlockEncoding (z₀ r) 1 (ε r) (M r) (U r)) :
    IsBlockEncoding z₀ 1 (∑ r : Fin m, ε r) (piKronecker M) (piTensorBlockEncoding U) := by
  have hunit : ∀ r, U r ∈ unitaryGroup (κ r × ι r) ℂ := fun r ↦
    ((isBlockEncoding_iff _ _ _ _ _).mp (hU r)).1
  have hexact : IsExactBlockEncoding z₀ (piKronecker (fun r ↦ topLeftBlock (z₀ r) (U r)))
      (piTensorBlockEncoding U) :=
    lemma_tensorproduct fun r ↦ (isExactBlockEncoding_iff _ _ _).mpr ⟨hunit r, rfl⟩
  rw [isBlockEncoding_iff]
  refine ⟨((isExactBlockEncoding_iff _ _ _).mp hexact).1, ?_⟩
  rw [Complex.ofReal_one, one_smul, topLeftBlock_piTensorBlockEncoding]
  have hB : ∀ r, ‖topLeftBlock (z₀ r) (U r)‖ ≤ 1 := fun r ↦
    (l2_opNorm_topLeftBlock_le (z₀ r) (U r)).trans (l2_opNorm_le_one_of_mem_unitaryGroup (hunit r))
  refine (l2_opNorm_piKronecker_sub_le hM hB).trans ?_
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := ((isBlockEncoding_iff _ _ _ _ _).mp (hU r)).2
  simpa only [Complex.ofReal_one, one_smul] using hr

/-- Diagonal matrix storing the multivariate polynomial values `f(x₁(j₁), ..., x_d(j_d))` on a
`d`-dimensional product grid (`lemma: gridpoly`, `main.tex:442-445`). -/
noncomputable def gridPolyMatrix {d : ℕ} {ι : Fin d → Type*} [∀ r, DecidableEq (ι r)]
    (x : ∀ r : Fin d, ι r → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    Matrix (∀ r : Fin d, ι r) (∀ r : Fin d, ι r) ℂ :=
  Matrix.diagonal (fun idx ↦ ((MvPolynomial.eval (fun r ↦ x r (idx r)) f : ℝ) : ℂ))

theorem gridPolyMatrix_eq_diagonal {d : ℕ} {ι : Fin d → Type*} [∀ r, DecidableEq (ι r)]
    (x : ∀ r : Fin d, ι r → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    gridPolyMatrix x f =
      Matrix.diagonal (fun idx ↦ ((MvPolynomial.eval (fun r ↦ x r (idx r)) f : ℝ) : ℂ)) := by rfl

/-- Coefficient `ℓ¹`-norm `‖f‖₁ = ∑_{μ ∈ supp(f)} |c_μ|` of a multivariate polynomial `f`. -/
noncomputable def polyL1Norm {d : ℕ} (f : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ μ ∈ f.support, |f.coeff μ|

theorem polyL1Norm_pos {d : ℕ} {f : MvPolynomial (Fin d) ℝ} (hf : f ≠ 0) :
    0 < polyL1Norm f := by
  unfold polyL1Norm
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hpos : 0 < |f.coeff μ₀| := abs_pos.mpr (MvPolynomial.mem_support_iff.mp hμ₀)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun μ ↦ |f.coeff μ|)
    (fun _ _ ↦ abs_nonneg _) hμ₀)

/-- **Lemma `lemma: gridpoly` (normalized LCU form)** (`main.tex:442-445`):
given `(1, ε)`-block-encodings `U r` of the `d` coordinate diagonal matrices
`X_r = diag(x_r)` (`|x_r(j)| ≤ 1`) and any nonzero multivariate polynomial
`f : MvPolynomial (Fin d) ℝ`, combining padded monomial powers (`IterAnc (κ r) f.totalDegree`),
`d`-fold tensor products (`lemma_tensorproduct_approx`), and weighted LCU
(`lemma_sumencoding_weighted` over `f.support`, of cardinality `t(f)`) yields a
`(1, f.totalDegree * ε)`-block-encoding of `(1 / ‖f‖₁) · gridPolyMatrix x f`. -/
theorem lemma_gridpoly {d : ℕ} {κ ι : Fin d → Type*}
    [∀ r, Fintype (κ r)] [∀ r, Fintype (ι r)]
    [∀ r, DecidableEq (κ r)] [∀ r, DecidableEq (ι r)]
    {z₀ : ∀ r : Fin d, κ r} {ε : ℝ} (hε : 0 ≤ ε)
    {x : ∀ r : Fin d, ι r → ℝ} (hx : ∀ r j, |x r j| ≤ 1)
    {U : ∀ r : Fin d, Matrix (κ r × ι r) (κ r × ι r) ℂ}
    (hU : ∀ r, IsBlockEncoding (z₀ r) 1 ε (Matrix.diagonal fun j ↦ (x r j : ℂ)) (U r))
    {f : MvPolynomial (Fin d) ℝ} (hf : f ≠ 0) :
    ∃ (μ₀ : f.support)
      (W : Matrix ((f.support × (∀ r : Fin d, IterAnc (κ r) f.totalDegree)) × (∀ r : Fin d, ι r))
        ((f.support × (∀ r : Fin d, IterAnc (κ r) f.totalDegree)) × (∀ r : Fin d, ι r)) ℂ),
      IsBlockEncoding (μ₀, fun r ↦ paddedAncZero (z₀ r) f.totalDegree) 1
        ((f.totalDegree : ℝ) * ε)
        (((polyL1Norm f : ℝ)⁻¹ : ℂ) • gridPolyMatrix x f) W := by
  let D : ℕ := f.totalDegree
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨μ₀_val, hμ₀_mem⟩ := hne
  let μ₀ : f.support := ⟨μ₀_val, hμ₀_mem⟩
  -- Each coordinate diagonal matrix has operator norm ≤ 1
  have hXnorm : ∀ r : Fin d, ‖Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)‖ ≤ 1 := fun r ↦
    l2_opNorm_diagonal_le _ zero_le_one fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx r j
  -- For each monomial μ ∈ f.support, total degree ∑ r, μ r ≤ D
  have hdeg_sum : ∀ μ : f.support, (∑ r : Fin d, μ.1 r) ≤ D := fun μ ↦ by
    have hsup : μ.1.sum (fun _ e ↦ e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) μ.2
    have hsum_eq : μ.1.sum (fun _ e ↦ e) = ∑ r : Fin d, μ.1 r :=
      Finsupp.sum_fintype μ.1 (fun _ e ↦ e) (fun _ ↦ rfl)
    exact hsum_eq ▸ hsup
  have hdeg_each : ∀ (μ : f.support) (r : Fin d), μ.1 r ≤ D := fun μ r ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)) (hdeg_sum μ)
  -- Block encoding of each monomial tensor product ⨂ r, X_r ^ (μ r)
  let M_mon : f.support → Matrix (∀ r : Fin d, ι r) (∀ r : Fin d, ι r) ℂ :=
    fun μ ↦ piKronecker (fun r ↦ (Matrix.diagonal fun j ↦ (x r j : ℂ)) ^ (μ.1 r))
  let U_mon : f.support →
      Matrix ((∀ r : Fin d, IterAnc (κ r) D) × (∀ r : Fin d, ι r))
        ((∀ r : Fin d, IterAnc (κ r) D) × (∀ r : Fin d, ι r)) ℂ :=
    fun μ ↦ piTensorBlockEncoding (fun r ↦ paddedIterBlockEncoding (U r) D (μ.1 r))
  have hU_mon : ∀ μ : f.support,
      IsBlockEncoding (fun r ↦ paddedAncZero (z₀ r) D) 1 ((D : ℝ) * ε) (M_mon μ) (U_mon μ) := by
    intro μ
    have hpow_norm : ∀ r : Fin d,
        ‖(Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)) ^ (μ.1 r)‖ ≤ 1 := fun r ↦ by
      calc ‖(Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)) ^ (μ.1 r)‖
          ≤ ‖Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)‖ ^ (μ.1 r) := by
            induction μ.1 r with
            | zero =>
              simpa only [pow_zero] using l2_opNorm_le_one_of_mem_unitaryGroup
                (one_mem (unitaryGroup (ι r) ℂ))
            | succ k ih =>
              rw [pow_succ, pow_succ]
              exact (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        _ ≤ 1 ^ (μ.1 r) := pow_le_pow_left₀ (norm_nonneg _) (hXnorm r) _
        _ = 1 := one_pow _
    have hpow_be : ∀ r : Fin d,
        IsBlockEncoding (paddedAncZero (z₀ r) D) 1 ((μ.1 r : ℝ) * ε)
          ((Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)) ^ (μ.1 r))
          (paddedIterBlockEncoding (U r) D (μ.1 r)) := fun r ↦
      isBlockEncoding_paddedIter (hXnorm r) hε (hU r) D (μ.1 r) (hdeg_each μ r)
    have htens := lemma_tensorproduct_approx hpow_norm hpow_be
    refine htens.mono_eps ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_sum μ) hε
  -- Weighted LCU over μ ∈ f.support with weights y μ = f.coeff μ
  let y : f.support → ℂ := fun μ ↦ (f.coeff μ.1 : ℂ)
  have hy_norm_sum : ∑ μ : f.support, ‖y μ‖ = polyL1Norm f := by
    simp only [y, Complex.norm_real, Real.norm_eq_abs, polyL1Norm]
    exact Finset.sum_coe_sort f.support (fun μ ↦ |f.coeff μ|)
  have hα_pos : 0 < ∑ μ : f.support, ‖y μ‖ := by rw [hy_norm_sum]; exact polyL1Norm_pos hf
  obtain ⟨P_L, P_R, _, _, hlcu⟩ := lemma_sumencoding_weighted μ₀ y hα_pos hU_mon
  refine ⟨μ₀, lcuBlockEncoding P_L P_R U_mon, ?_⟩
  have hmat_eq :
      ∑ μ : f.support, (y μ / ((∑ s : f.support, ‖y s‖ : ℝ) : ℂ)) • M_mon μ =
      (((polyL1Norm f : ℝ)⁻¹ : ℂ) • gridPolyMatrix x f) := by
    have hdiag_pow : ∀ (r : Fin d) (k : ℕ),
        (Matrix.diagonal fun j : ι r ↦ (x r j : ℂ)) ^ k =
        Matrix.diagonal (fun j : ι r ↦ (x r j : ℂ) ^ k) := fun r k ↦ by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply, diagonal_apply]
      | succ k ih =>
        rw [pow_succ, ih, diagonal_mul_diagonal]
        ext i j; simp only [diagonal_apply, pow_succ]
    have hM_diag : ∀ μ : f.support,
        M_mon μ = Matrix.diagonal (fun idx : ∀ r : Fin d, ι r ↦
          ∏ r : Fin d, (x r (idx r) : ℂ) ^ (μ.1 r)) := fun μ ↦ by
      simp only [M_mon, hdiag_pow]
      exact piKronecker_diagonal (fun r j ↦ (x r j : ℂ) ^ (μ.1 r))
    rw [hy_norm_sum]
    ext idx₁ idx₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM_diag, diagonal_apply,
      gridPolyMatrix, y, div_eq_inv_mul]
    by_cases hidx : idx₁ = idx₂
    · subst hidx
      simp only [↓reduceIte, MvPolynomial.eval_eq]
      rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_coe_sort f.support]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
      have hprod_eq : ∏ r : Fin d, (x r (idx₁ r) : ℂ) ^ (μ.1 r) =
          ∏ r ∈ μ.1.support, (x r (idx₁ r) : ℂ) ^ (μ.1 r) := by
        symm
        exact Finset.prod_subset (Finset.subset_univ _) fun r _ hr ↦ by
          simp [Finsupp.notMem_support_iff.mp hr]
      rw [hprod_eq, mul_assoc]
    · simp [hidx]
  rwa [hmat_eq] at hlcu

/-- **Lemma `lemma: gridpoly` (rescaled `(‖f‖₁, ‖f‖₁ · deg(f) · ε)` form)** (`main.tex:442-445`):
block-encodes `gridPolyMatrix x f` directly with subnormalization factor `α = polyL1Norm f`. -/
theorem lemma_gridpoly_scaled {d : ℕ} {κ ι : Fin d → Type*}
    [∀ r, Fintype (κ r)] [∀ r, Fintype (ι r)]
    [∀ r, DecidableEq (κ r)] [∀ r, DecidableEq (ι r)]
    {z₀ : ∀ r : Fin d, κ r} {ε : ℝ} (hε : 0 ≤ ε)
    {x : ∀ r : Fin d, ι r → ℝ} (hx : ∀ r j, |x r j| ≤ 1)
    {U : ∀ r : Fin d, Matrix (κ r × ι r) (κ r × ι r) ℂ}
    (hU : ∀ r, IsBlockEncoding (z₀ r) 1 ε (Matrix.diagonal fun j ↦ (x r j : ℂ)) (U r))
    {f : MvPolynomial (Fin d) ℝ} (hf : f ≠ 0) :
    ∃ (μ₀ : f.support)
      (W : Matrix ((f.support × (∀ r : Fin d, IterAnc (κ r) f.totalDegree)) × (∀ r : Fin d, ι r))
        ((f.support × (∀ r : Fin d, IterAnc (κ r) f.totalDegree)) × (∀ r : Fin d, ι r)) ℂ),
      IsBlockEncoding (μ₀, fun r ↦ paddedAncZero (z₀ r) f.totalDegree)
        (polyL1Norm f) (polyL1Norm f * ((f.totalDegree : ℝ) * ε))
        (gridPolyMatrix x f) W := by
  obtain ⟨μ₀, W, hW⟩ := lemma_gridpoly hε hx hU hf
  have hα_pos : 0 < polyL1Norm f := polyL1Norm_pos hf
  rw [isBlockEncoding_iff] at hW
  refine ⟨μ₀, W, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hW.1, ?_⟩⟩
  have hrew : gridPolyMatrix x f - (polyL1Norm f : ℂ) •
      topLeftBlock (μ₀, fun r ↦ paddedAncZero (z₀ r) f.totalDegree) W =
      (polyL1Norm f : ℂ) • (((polyL1Norm f : ℝ)⁻¹ : ℂ) • gridPolyMatrix x f -
        (1 : ℂ) • topLeftBlock (μ₀, fun r ↦ paddedAncZero (z₀ r) f.totalDegree) W) := by
    simp only [smul_sub, smul_smul, one_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos))]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
  exact mul_le_mul_of_nonneg_left (by simpa only [Complex.ofReal_one] using hW.2) hα_pos.le

end Papers.arxiv_2407_11744
