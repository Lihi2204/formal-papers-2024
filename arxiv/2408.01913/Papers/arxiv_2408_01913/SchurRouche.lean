module

public import Papers.arxiv_2408_01913.BlockEnlargement
public import Papers.arxiv_2408_01913.Parameters
public import Papers.arxiv_2408_01913.SchurAnalytic

/-!
# Schur Resolvent Comparison and Step-1 Root-Tracking Foundations

Formalizes the Schur-complement resolvent perturbation estimates, Hadamard–Cramer block-inverse
bounds, diagonal-supremum `0`-Sobolev matrix norms, and symmetry / real-translation equivalences
underlying the multiscale Schur-complement analysis of Yunfeng Shi and Li Wen, *Green's function
estimates for quasi-periodic operators on `ℤ^d` with power-law long-range hopping*
(`arXiv:2408.01913v2`).

## Main declarations

- **Resonant density, parameter sums, and block-inverse bounds**:
  `exists_mem_resonantSet_of_abs_im_lt`, `resolvent_decay_bound_five`, `sum_deltaSeq_le_two_mul`,
  `step1_schur_inv_and_block_inv`, `supDiagZeroNorm`, `matZeroNorm_le_supDiagZeroNorm`,
  `supDiagZeroNorm_add_le_of_diagSup`, `det_unionFromBlocks_directSum`.
- **Symmetry, periodicity, and real-translation equivalences**:
  `blockOpMat_two_mul_center_sub_props`, `exists_int_shift_mem_ball_of_torusComplexNorm_lt`,
  `realTranslateEquiv`, `schurComplement_blockOpMat_translate`,
  `supDiagZeroNorm_directSum_translate_le`.
- **Schur resolvent-comparison toolkit**: `rectMatZeroNorm_block12_21_le`,
  `schurComplement_single_block_diff_le`, `schurComplement_two_block_directSum_diff_le`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 4.2 (lines 904–1195) and
Section 4.3 (lines 1696–2292: single-block Schur perturbation lines 1785–1826 and two-block
direct-sum Schur perturbation lines 2044–2129).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Resonant Density, Parameter Sums, Cramer–Schur Bound, and `supDiagZeroNorm` -/

section Step1Foundations

/-- Existence of a resonant lattice site in `resonantSet L ω θ θ₀ δ` whenever `|θ₀.im| < δ`. -/
theorem exists_mem_resonantSet_of_abs_im_lt {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (L : Fin d → ℤ) (θ : ℝ) (θ₀ : ℂ) {δ : ℝ}
    (him : |θ₀.im| < δ) : ∃ k : Fin d → ℝ, k ∈ resonantSet L ω θ θ₀ δ := by
  have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) him
  have him_sq : θ₀.im ^ 2 < δ ^ 2 := by
    simpa only [← sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg θ₀.im) him
  obtain ⟨m, hm⟩ := dense_dotOmega_of_isDiophantine hd hγ hω
    (θ + realDotOmega (fun i ↦ (L i : ℝ) / 2) ω + θ₀.re) (Real.sqrt_pos.mpr (sub_pos.mpr him_sq))
  let k : Fin d → ℝ := (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2)
  refine ⟨k, mem_resonantSet.mpr ⟨mem_shiftedLattice.mpr ⟨m, rfl⟩, ?_⟩⟩
  have hre : (((θ + realDotOmega k ω : ℝ) : ℂ) + θ₀).re =
      θ + realDotOmega (fun i ↦ (L i : ℝ) / 2) ω + θ₀.re + dotOmega m ω := by
    simp only [Complex.add_re, Complex.ofReal_re, k, realDotOmega_add, realDotOmega_intCast]; ring
  rw [torusComplexNorm_def, hre]; simp only [Complex.add_im, Complex.ofReal_im, zero_add]
  have h0 := torusRealNorm_nonneg
    (θ + realDotOmega (fun i ↦ (L i : ℝ) / 2) ω + θ₀.re + dotOmega m ω)
  exact (Real.sqrt_lt' hδpos).mpr (by nlinarith [Real.sq_sqrt (sub_pos.mpr him_sq).le])

/-- Sharpened resolvent decay inequality giving `< δ_{s+1}^5` across all scales `s : ℕ`. -/
theorem resolvent_decay_bound_five {τ γ α₁ C : ℝ} (hτ : 0 < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-(3 * α₁)) * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(19 : ℝ) / 18) < (deltaSeq γ ε₀ (s + 1)) ^ (5 : ℝ) := by
  have hexp : (3 * α₁) / (27000 * τ) + (-(3 * α₁)) / (900 * τ) + (0 : ℝ) / (30 * τ) -
      (-(109 : ℝ) / 18) - 30 * 0 < 0 := by
    rw [show (3 * α₁) / (27000 * τ) + (-(3 * α₁)) / (900 * τ) + (0 : ℝ) / (30 * τ) -
      (-(109 : ℝ) / 18) - 30 * 0 = (-29 * α₁ + 54500 * τ) / (9000 * τ) by field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq_succ (C := C) hτ hγ hC (by linarith) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have hs := (h ε₀ hε₀ hle).2 s; rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hds := deltaSeq_pos hγ hε₀ (s + 1)
  rw [show (deltaSeq γ ε₀ (s + 1)) ^ (-(109 : ℝ) / 18) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(19 : ℝ) / 18) / (deltaSeq γ ε₀ (s + 1)) ^ (5 : ℝ) by
    rw [← Real.rpow_sub hds]; congr 1; norm_num,
    ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds _)] at hs
  linarith

/-- Geometric sum bound `∑ l ∈ Finset.range s, δ_l ≤ 2 * δ_0` when `2 ≤ γ / δ_0`. -/
theorem sum_deltaSeq_le_two_mul {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h2 : 2 ≤ γ / deltaSeq γ ε₀ 0) (s : ℕ) :
    ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l ≤ 2 * deltaSeq γ ε₀ 0 := by
  have hstep (l : ℕ) : deltaSeq γ ε₀ (l + 1) ≤ (1 / 2) * deltaSeq γ ε₀ l := by
    have hdl := deltaSeq_pos hγ hε₀ l
    have hle_half : deltaSeq γ ε₀ l / γ ≤ 1 / 2 := (div_le_iff₀ hγ).mpr
      (by linarith [(le_div_iff₀ hdl).mp (h2.trans (ratio_zero_le_ratio_deltaSeq hγ hε₀
        (by linarith) l))])
    rw [deltaSeq_succ, show (deltaSeq γ ε₀ l / γ) ^ (30 : ℕ) =
        (deltaSeq γ ε₀ l / γ) ^ (29 : ℕ) * (deltaSeq γ ε₀ l / γ) by ring]
    have hpow : (deltaSeq γ ε₀ l / γ) ^ (29 : ℕ) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (div_pos hdl hγ).le (hle_half.trans (by norm_num))
        (by omega : 1 ≤ 29)).trans (by simpa using hle_half)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (div_pos hdl hγ).le)
      hγ.le).trans_eq (by field_simp [hγ.ne'])
  have hpow_le (l : ℕ) : deltaSeq γ ε₀ l ≤ (1 / 2 : ℝ) ^ l * deltaSeq γ ε₀ 0 := by
    induction l with
    | zero => simp
    | succ l ih => exact (hstep l).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ']; ring))
  calc ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l
      ≤ (∑ l ∈ Finset.range s, (1 / 2 : ℝ) ^ l) * deltaSeq γ ε₀ 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ ↦ hpow_le l
    _ ≤ 2 * deltaSeq γ ε₀ 0 := by
        rw [show ∑ l ∈ Finset.range s, (1 / 2 : ℝ) ^ l = 2 * (1 - (1 / 2 : ℝ) ^ s) by
          rw [geom_sum_eq (by norm_num)]; ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) s]) (deltaSeq_pos hγ hε₀ 0).le

/-- Unified Schur-complement, Hadamard, and Cramer inverse bound for a `2 × 2` block matrix. -/
theorem step1_schur_inv_and_block_inv {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Y A_set : Finset (Fin d → ℝ)} (hdisj : Disjoint Y A_set)
    (M : Matrix ↥(Y ∪ A_set) ↥(Y ∪ A_set) ℂ) (hY : IsUnit (block11 M).det)
    {A_bd S_bd m_det : ℝ} (hm : 0 < m_det) (hYinv : matZeroNorm (block11 M)⁻¹ ≤ A_bd)
    (hB : rectMatZeroNorm (block12 M) ≤ 1) (hC : rectMatZeroNorm (block21 M) ≤ 1)
    (hS0 : matZeroNorm (schurComplement M) ≤ S_bd) {k : ℕ} (hcard : A_set.card ≤ k)
    (hSbd : 1 ≤ S_bd) {z θ₁ : ℂ}
    (hdetS : m_det * torusComplexNorm (z - θ₁) * torusComplexNorm (z + θ₁) ≤
      ‖(schurComplement M).det‖)
    (ht1 : torusComplexNorm (z - θ₁) ≠ 0) (ht2 : torusComplexNorm (z + θ₁) ≠ 0) :
    IsUnit M.det ∧ matZeroNorm M⁻¹ < 4 * (1 + A_bd) ^ 2 *
      (1 + ((k : ℝ) ^ 2 * S_bd ^ k / m_det) *
        (torusComplexNorm (z - θ₁))⁻¹ * (torusComplexNorm (z + θ₁))⁻¹) := by
  set S := schurComplement M
  have ht1_pos : 0 < torusComplexNorm (z - θ₁) :=
    lt_of_le_of_ne (torusComplexNorm_nonneg _) ht1.symm
  have ht2_pos : 0 < torusComplexNorm (z + θ₁) :=
    lt_of_le_of_ne (torusComplexNorm_nonneg _) ht2.symm
  have hS_unit : IsUnit S.det :=
    isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdetS))
  obtain ⟨_, hMinv_lt⟩ := matZeroNorm_schur_inv_le_and_block_inv_lt hdisj M hY hS_unit hB hC
  have hsmul : matZeroNorm ((S.det)⁻¹ • S.adjugate) = ‖S.det‖⁻¹ * matZeroNorm S.adjugate := by
    simpa only [norm_inv] using rectMatZeroNorm_smul (S.det)⁻¹ S.adjugate
  have hSinv_norm : matZeroNorm S⁻¹ ≤ ((k : ℝ) ^ 2 * S_bd ^ k / m_det) *
      (torusComplexNorm (z - θ₁))⁻¹ * (torusComplexNorm (z + θ₁))⁻¹ := by
    rw [show S⁻¹ = (S.det)⁻¹ • S.adjugate by rw [Matrix.inv_def, Ring.inverse_eq_inv], hsmul]
    have hadj : matZeroNorm S.adjugate ≤ (k : ℝ) ^ 2 * S_bd ^ k :=
      (matZeroNorm_adjugate_le S).trans <|
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) 2)
          (pow_le_pow_left₀ (rectMatZeroNorm_nonneg _) hS0 _)
          (pow_nonneg (rectMatZeroNorm_nonneg _) _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSbd ((Nat.sub_le _ _).trans hcard))
          (sq_nonneg _))
    exact (mul_le_mul (inv_anti₀ (by positivity) hdetS) hadj (rectMatZeroNorm_nonneg _)
      (by positivity)).trans_eq (by rw [mul_inv, mul_inv]; ring)
  refine ⟨(isUnit_det_block_iff_schur hdisj M hY).mpr hS_unit, hMinv_lt.trans_le ?_⟩
  have hY_nn : 0 ≤ matZeroNorm (block11 M)⁻¹ := rectMatZeroNorm_nonneg _
  have hS_nn : 0 ≤ matZeroNorm S⁻¹ := rectMatZeroNorm_nonneg _
  gcongr

/-- Diagonal-wise supremum `0`-Sobolev norm of a matrix family `F : ℂ → Matrix Λ Λ ℂ` over `U`. -/
def supDiagZeroNorm {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    (U : Set ℂ) {Λ : Finset ι} (F : ℂ → Matrix Λ Λ ℂ) : ℝ :=
  ∑ k ∈ diffFinset Λ Λ, sSup ((fun w ↦ (rectMatDiagSup (F w) k : ℝ)) '' U)

theorem supDiagZeroNorm_def {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    (U : Set ℂ) {Λ : Finset ι} (F : ℂ → Matrix Λ Λ ℂ) :
    supDiagZeroNorm U F =
      ∑ k ∈ diffFinset Λ Λ, sSup ((fun w ↦ (rectMatDiagSup (F w) k : ℝ)) '' U) := by rfl

/-- Pointwise `matZeroNorm (F z) ≤ supDiagZeroNorm U F` whenever `z ∈ U` and `F` is bounded on
`U`. -/
theorem matZeroNorm_le_supDiagZeroNorm {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {U : Set ℂ} {Λ : Finset ι} {F : ℂ → Matrix Λ Λ ℂ} {B : ℝ}
    (hB : ∀ w ∈ U, matZeroNorm (F w) ≤ B) {z : ℂ} (hz : z ∈ U) :
    matZeroNorm (F z) ≤ supDiagZeroNorm U F := by
  change rectMatZeroNorm (F z) ≤ supDiagZeroNorm U F; rw [rectMatZeroNorm_def, supDiagZeroNorm_def]
  refine Finset.sum_le_sum fun k hk ↦ le_csSup ⟨B, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (by rw [rectMatZeroNorm_def]
            exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hk :
    (rectMatDiagSup (F w) k : ℝ) ≤ rectMatZeroNorm (F w)).trans (hB w hw)

private lemma card_diffFinset_le_sq {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (Λ : Finset ι) :
    (diffFinset Λ Λ).card ≤ Λ.card ^ 2 := by
  rw [diffFinset_def]; exact Finset.card_image_le.trans (by simp [sq])

private lemma supDiagZeroNorm_le_sum_of_pointwise {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {U : Set ℂ} {Λ : Finset ι} (F : ℂ → Matrix Λ Λ ℂ) (d : ι → ℝ)
    (hd0 : ∀ k ∈ diffFinset Λ Λ, 0 ≤ d k)
    (hle : ∀ w ∈ U, ∀ k ∈ diffFinset Λ Λ, (rectMatDiagSup (F w) k : ℝ) ≤ d k) :
    supDiagZeroNorm U F ≤ ∑ k ∈ diffFinset Λ Λ, d k := by
  rw [supDiagZeroNorm_def]; refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hU : U.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hU
    exact csSup_le ⟨_, ⟨w₀, hw₀, rfl⟩⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hle w hw k hk)
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.image_empty, Real.sSup_empty]; exact hd0 k hk

/-- Perturbation bound `supDiagZeroNorm U₁ G ≤ supDiagZeroNorm U₂ F + (#Λ)^2 * E_bd` from uniform
diagonal-difference control on `U₁ ⊆ U₂`. -/
theorem supDiagZeroNorm_add_le_of_diagSup {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {U₁ U₂ : Set ℂ} (hU : U₁ ⊆ U₂) {Λ : Finset ι} (F G : ℂ → Matrix Λ Λ ℂ) {B E_bd : ℝ}
    (hE0 : 0 ≤ E_bd) (hB : ∀ w ∈ U₂, matZeroNorm (F w) ≤ B)
    (hdiff : ∀ z ∈ U₁, ∀ u, (rectMatDiagSup (G z - F z) u : ℝ) ≤ E_bd) :
    supDiagZeroNorm U₁ G ≤ supDiagZeroNorm U₂ F + (Λ.card : ℝ) ^ 2 * E_bd := by
  have hsSup_nn (k : ι) : 0 ≤ sSup ((fun w ↦ (rectMatDiagSup (F w) k : ℝ)) '' U₂) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact NNReal.coe_nonneg _)
  have hle : supDiagZeroNorm U₁ G ≤ ∑ k ∈ diffFinset Λ Λ,
      (sSup ((fun w ↦ (rectMatDiagSup (F w) k : ℝ)) '' U₂) + E_bd) := by
    refine supDiagZeroNorm_le_sum_of_pointwise G _ (fun k _ ↦ add_nonneg (hsSup_nn k) hE0)
      fun z hz k hk ↦ ?_
    have htri : (rectMatDiagSup (G z) k : ℝ) ≤
        (rectMatDiagSup (F z) k : ℝ) + (rectMatDiagSup (G z - F z) k : ℝ) := by
      have h := rectMatDiagSup_add_le (F z) (G z - F z) k
      rw [add_sub_cancel] at h; exact_mod_cast h
    have hF_sup : (rectMatDiagSup (F z) k : ℝ) ≤
        sSup ((fun w ↦ (rectMatDiagSup (F w) k : ℝ)) '' U₂) := by
      refine le_csSup ⟨B, ?_⟩ ⟨z, hU hz, rfl⟩; rintro _ ⟨w, hw, rfl⟩
      exact (by rw [rectMatZeroNorm_def]
                exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hk :
        (rectMatDiagSup (F w) k : ℝ) ≤ rectMatZeroNorm (F w)).trans (hB w hw)
    exact htri.trans (add_le_add hF_sup (hdiff z hz k))
  rw [Finset.sum_add_distrib, ← supDiagZeroNorm_def, Finset.sum_const, nsmul_eq_mul] at hle
  exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_diffFinset_le_sq Λ) hE0))

/-- Determinant of a block-diagonal `unionFromBlocks hdisj A 0 0 D` equals `A.det * D.det`. -/
theorem det_unionFromBlocks_directSum {ι : Type*} [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}
    (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    (unionFromBlocks hdisj A 0 0 D).det = A.det * D.det := by
  rw [unionFromBlocks_def, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

end Step1Foundations

/-! ### 2. Symmetry, Periodicity, and Real-Translation Equivalences for `schurComplement` -/

section SymmetryAndShift

private def negEquiv {d : ℕ} {Λ : Finset (Fin d → ℝ)} (hΛ : ∀ x, x ∈ Λ ↔ -x ∈ Λ) : ↥Λ ≃ ↥Λ where
  toFun m := ⟨-m.1, (hΛ m.1).mp m.2⟩
  invFun m := ⟨-m.1, (hΛ m.1).mp m.2⟩
  left_inv m := Subtype.ext (neg_neg m.1)
  right_inv m := Subtype.ext (neg_neg m.1)

private lemma rectMatDiagSup_transpose_submatrix_negEquiv {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Λ : Finset (Fin d → ℝ)} (hΛ : ∀ x, x ∈ Λ ↔ -x ∈ Λ) (K : Matrix Λ Λ ℂ) (u : Fin d → ℝ) :
    rectMatDiagSup ((K.submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose) u =
      rectMatDiagSup K u := by
  have hle (M : Matrix Λ Λ ℂ) :
      rectMatDiagSup ((M.submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose) u ≤
        rectMatDiagSup M u := by
    rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_; split_ifs with hp
    · rw [Matrix.transpose_apply, Matrix.submatrix_apply]
      have hdiff : (negEquiv hΛ p.2).1 - (negEquiv hΛ p.1).1 = u := by
        change -p.2.1 - -p.1.1 = u; rw [← hp]; abel
      exact hdiff ▸ nnnorm_entry_le_rectMatDiagSup M (negEquiv hΛ p.2) (negEquiv hΛ p.1)
    · exact bot_le
  have h2 := hle ((K.submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose)
  rw [show (((K.submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose).submatrix
      (negEquiv hΛ) (negEquiv hΛ)).transpose = K by ext i j; simp [negEquiv]] at h2
  exact le_antisymm (hle K) h2

private lemma matZeroNorm_transpose_submatrix_negEquiv {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Λ : Finset (Fin d → ℝ)} (hΛ : ∀ x, x ∈ Λ ↔ -x ∈ Λ) (K : Matrix Λ Λ ℂ) :
    matZeroNorm ((K.submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose) = matZeroNorm K := by
  change rectMatZeroNorm _ = rectMatZeroNorm K
  simp only [rectMatZeroNorm_def, rectMatDiagSup_transpose_submatrix_negEquiv hΛ]

private lemma blockOpMat_neg_eq_transpose_submatrix {d : ℕ} {Λ : Finset (Fin d → ℝ)}
    (hΛ : ∀ x, x ∈ Λ ↔ -x ∈ Λ) {R : ℝ} {v : ℂ → ℂ} (heven : ∀ z ∈ complexStrip R, v (-z) = v z)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) {z : ℂ} (hz : z ∈ complexStrip R) :
    blockOpMat Λ v ω E ε φ (-z) =
      ((blockOpMat Λ v ω E ε φ z).submatrix (negEquiv hΛ) (negEquiv hΛ)).transpose := by
  classical
  ext m n; rw [Matrix.transpose_apply, Matrix.submatrix_apply, blockOpMat_apply, blockOpMat_apply,
    show m.1 - n.1 = (negEquiv hΛ n).1 - (negEquiv hΛ m).1 by change m.1 - n.1 = -n.1 - -m.1; abel]
  by_cases hmn : m = n
  · subst hmn
    have harg : -z + ((∑ i, m.1 i * ω i : ℝ) : ℂ) =
        -(z + ((∑ i, (negEquiv hΛ m).1 i * ω i : ℝ) : ℂ)) := by
      rw [show (∑ i, m.1 i * ω i : ℝ) = -(∑ i, (negEquiv hΛ m).1 i * ω i : ℝ) by
        change ∑ i, m.1 i * ω i = -(∑ i, (-m.1 i) * ω i); simp [neg_mul, Finset.sum_neg_distrib],
        Complex.ofReal_neg]; ring
    simp only [↓reduceIte, harg]
    rw [heven _ (by simpa [mem_complexStrip] using mem_complexStrip.mp hz)]
  · simp [hmn, show negEquiv hΛ n ≠ negEquiv hΛ m from fun h ↦ hmn ((negEquiv hΛ).injective h).symm]

private lemma schurComplement_blockOpMat_neg_eq {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Y A : Finset (Fin d → ℝ)} (hY : ∀ x, x ∈ Y ↔ -x ∈ Y) (hA : ∀ x, x ∈ A ↔ -x ∈ A)
    {R : ℝ} {v : ℂ → ℂ} (heven : ∀ z ∈ complexStrip R, v (-z) = v z)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) {z : ℂ} (hz : z ∈ complexStrip R) :
    schurComplement (blockOpMat (Y ∪ A) v ω E ε φ (-z)) =
      ((schurComplement (blockOpMat (Y ∪ A) v ω E ε φ z)).submatrix
        (negEquiv hA) (negEquiv hA)).transpose := by
  let M := blockOpMat (Y ∪ A) v ω E ε φ
  have hYA : ∀ x, x ∈ Y ∪ A ↔ -x ∈ Y ∪ A := fun x ↦ by simp only [Finset.mem_union, hY x, hA x]
  have hMneg := blockOpMat_neg_eq_transpose_submatrix hYA heven ω E ε φ hz
  have h11 : block11 (M (-z)) =
      ((block11 (M z)).submatrix (negEquiv hY) (negEquiv hY)).transpose := by
    ext i j; dsimp only [M]; simp [block11_apply, hMneg, negEquiv]
  have h12 : block12 (M (-z)) =
      ((block21 (M z)).submatrix (negEquiv hA) (negEquiv hY)).transpose := by
    ext i j; dsimp only [M]; simp [block12_apply, block21_apply, hMneg, negEquiv]
  have h21 : block21 (M (-z)) =
      ((block12 (M z)).submatrix (negEquiv hY) (negEquiv hA)).transpose := by
    ext i j; dsimp only [M]; simp [block21_apply, block12_apply, hMneg, negEquiv]
  have h22 : block22 (M (-z)) =
      ((block22 (M z)).submatrix (negEquiv hA) (negEquiv hA)).transpose := by
    ext i j; dsimp only [M]; simp [block22_apply, hMneg, negEquiv]
  have h11_inv : (block11 (M (-z)))⁻¹ =
      (((block11 (M z))⁻¹).submatrix (negEquiv hY) (negEquiv hY)).transpose := by
    rw [h11, ← Matrix.transpose_nonsing_inv, Matrix.inv_submatrix_equiv]
  change schurComplement (M (-z)) = ((schurComplement (M z)).submatrix _ _).transpose
  rw [schurComplement_def, schurComplement_def, h22, h21, h11_inv, h12,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; rfl

/-- Reflection invariance of determinants and diagonal-supremum norms of `block11` and
`schurComplement` under `z ↦ 2 * c - z` (`c = 0` or `c = 1 / 2`) for `1`-periodic even potentials
on origin-symmetric index sets `Y` and `A`. -/
theorem blockOpMat_two_mul_center_sub_props {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Y A : Finset (Fin d → ℝ)} (hY : ∀ x, x ∈ Y ↔ -x ∈ Y) (hA : ∀ x, x ∈ A ↔ -x ∈ A)
    {R : ℝ} {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z) (heven : ∀ z ∈ complexStrip R, v (-z) = v z)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) {c z : ℂ}
    (hc : c = 0 ∨ c = 1 / 2) (hz : z ∈ complexStrip R) :
    let M := blockOpMat (Y ∪ A) v ω E ε φ
    (block11 (M (2 * c - z))).det = (block11 (M z)).det ∧
      matZeroNorm (block11 (M (2 * c - z)))⁻¹ = matZeroNorm (block11 (M z))⁻¹ ∧
      (schurComplement (M (2 * c - z))).det = (schurComplement (M z)).det ∧
      (∀ u, rectMatDiagSup (schurComplement (M (2 * c - z))) u =
        rectMatDiagSup (schurComplement (M z)) u) ∧
      matZeroNorm (schurComplement (M (2 * c - z))) = matZeroNorm (M z |> schurComplement) := by
  intro M
  have hneg_all (w : ℂ) (hw : w ∈ complexStrip R) :
      (block11 (M (-w))).det = (block11 (M w)).det ∧
      matZeroNorm (block11 (M (-w)))⁻¹ = matZeroNorm (block11 (M w))⁻¹ ∧
      (schurComplement (M (-w))).det = (schurComplement (M w)).det ∧
      (∀ u, rectMatDiagSup (schurComplement (M (-w))) u =
        rectMatDiagSup (schurComplement (M w)) u) ∧
      matZeroNorm (schurComplement (M (-w))) = matZeroNorm (schurComplement (M w)) := by
    have hS := schurComplement_blockOpMat_neg_eq hY hA heven ω E ε φ hw
    have h11 : block11 (M (-w)) =
        ((block11 (M w)).submatrix (negEquiv hY) (negEquiv hY)).transpose := by
      dsimp only [M]; rw [block11_blockOpMat_union, block11_blockOpMat_union]
      exact blockOpMat_neg_eq_transpose_submatrix hY heven ω E ε φ hw
    have h11_inv : (block11 (M (-w)))⁻¹ =
        (((block11 (M w))⁻¹).submatrix (negEquiv hY) (negEquiv hY)).transpose := by
      rw [h11, ← Matrix.transpose_nonsing_inv, Matrix.inv_submatrix_equiv]
    exact ⟨by rw [h11, Matrix.det_transpose, Matrix.det_submatrix_equiv_self],
      by rw [h11_inv, matZeroNorm_transpose_submatrix_negEquiv],
      by rw [hS, Matrix.det_transpose, Matrix.det_submatrix_equiv_self],
      fun u ↦ by rw [hS, rectMatDiagSup_transpose_submatrix_negEquiv],
      by rw [hS, matZeroNorm_transpose_submatrix_negEquiv]⟩
  rcases hc with rfl | rfl
  · simpa using hneg_all z hz
  · have h2c : (2 * (1 / 2 : ℂ) - z) = -(z + ((-1 : ℤ) : ℂ)) := by push_cast; ring
    have hperM : M (z + ((-1 : ℤ) : ℂ)) = M z := blockOpMat_add_int _ hper ω E ε φ z (-1)
    rw [h2c]
    simpa only [hperM] using hneg_all (z + ((-1 : ℤ) : ℂ)) (add_int_mem_complexStrip hz (-1))

/-- Every `z : ℂ` with `torusComplexNorm (z - w) < r` admits an integer shift `z - m ∈ ball w r`
realizing `‖(z - m) - w‖ = torusComplexNorm (z - w)`. -/
theorem exists_int_shift_mem_ball_of_torusComplexNorm_lt {z w : ℂ} {r : ℝ}
    (h : torusComplexNorm (z - w) < r) :
    ∃ m : ℤ, z - (m : ℂ) ∈ ball w r ∧ ‖(z - (m : ℂ)) - w‖ = torusComplexNorm (z - w) := by
  obtain ⟨m, hm⟩ := exists_int_sub_norm_eq_torusComplexNorm (z - w)
  have hsub : (z - (m : ℂ)) - w = (z - w) - (m : ℂ) := by ring
  exact ⟨m, by rw [mem_ball, dist_eq_norm, hsub, hm]; exact h, by rw [hsub, hm]⟩

/-- Equivalence `↥(Λ.image (· + δ_shift)) ≃ ↥Λ` sending `x ↦ x - δ_shift`. -/
def realTranslateEquiv {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (δ_shift : Fin d → ℝ) (Λ : Finset (Fin d → ℝ)) : ↥(Λ.image (· + δ_shift)) ≃ ↥Λ :=
  Equiv.ofBijective
    (fun x ↦ ⟨x.1 - δ_shift, by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.2; rwa [← hyx, add_sub_cancel_right]⟩)
    ⟨fun _ _ h ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val h)),
      fun y ↦ ⟨⟨y.1 + δ_shift, Finset.mem_image_of_mem _ y.2⟩,
        Subtype.ext (add_sub_cancel_right y.1 δ_shift)⟩⟩

@[simp] theorem realTranslateEquiv_apply_val {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (δ_shift : Fin d → ℝ) (Λ : Finset (Fin d → ℝ)) (x : ↥(Λ.image (· + δ_shift))) :
    (realTranslateEquiv δ_shift Λ x).1 = x.1 - δ_shift := by rfl

/-- Translating finite index sets `Y, A ⊂ ℝ^d` by `δ_shift` shifts the spectral parameter `z` of
`schurComplement (blockOpMat ...)` to `z + realDotOmega δ_shift ω`. -/
theorem schurComplement_blockOpMat_translate {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (δ_shift : Fin d → ℝ) (Y A : Finset (Fin d → ℝ))
    (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (z : ℂ) :
    let Y' := Y.image (· + δ_shift); let A' := A.image (· + δ_shift)
    (block11 (blockOpMat (Y' ∪ A') v ω E ε φ z)).det =
        (block11 (blockOpMat (Y ∪ A) v ω E ε φ (z + (realDotOmega δ_shift ω : ℂ)))).det ∧
      schurComplement (blockOpMat (Y' ∪ A') v ω E ε φ z) =
        (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ
          (z + (realDotOmega δ_shift ω : ℂ)))).submatrix
            (realTranslateEquiv δ_shift A) (realTranslateEquiv δ_shift A) := by
  intro Y' A'; let w := z + (realDotOmega δ_shift ω : ℂ)
  have hblk (S : Finset (Fin d → ℝ)) : blockOpMat (S.image (· + δ_shift)) v ω E ε φ z =
      (blockOpMat S v ω E ε φ w).submatrix
        (realTranslateEquiv δ_shift S) (realTranslateEquiv δ_shift S) := by
    ext p q; rw [Matrix.submatrix_apply, blockOpMat_apply, blockOpMat_apply,
      show p.1 - q.1 = (realTranslateEquiv δ_shift S p).1 - (realTranslateEquiv δ_shift S q).1 by
        simp only [realTranslateEquiv_apply_val]; abel]
    by_cases hpq : p = q
    · subst hpq
      have harg : z + ((∑ i, p.1 i * ω i : ℝ) : ℂ) =
          w + ((∑ i, (p.1 - δ_shift) i * ω i : ℝ) : ℂ) := by
        rw [show (∑ i, (p.1 - δ_shift) i * ω i : ℝ) =
            (∑ i, p.1 i * ω i : ℝ) - realDotOmega δ_shift ω by
          simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, realDotOmega_def],
          Complex.ofReal_sub]; dsimp only [w]; ring
      simp only [↓reduceIte, realTranslateEquiv_apply_val, harg]
    · simp [hpq, (realTranslateEquiv δ_shift S).injective.ne hpq]
  have h11 : block11 (blockOpMat (Y' ∪ A') v ω E ε φ z) =
      (block11 (blockOpMat (Y ∪ A) v ω E ε φ w)).submatrix
        (realTranslateEquiv δ_shift Y) (realTranslateEquiv δ_shift Y) := by
    dsimp only [Y']; rw [block11_blockOpMat_union, block11_blockOpMat_union, hblk Y]
  refine ⟨by rw [h11, Matrix.det_submatrix_equiv_self], ?_⟩
  have hYA_eq : Y' ∪ A' = (Y ∪ A).image (· + δ_shift) := (Finset.image_union _ _).symm
  have h12 : block12 (blockOpMat (Y' ∪ A') v ω E ε φ z) = (block12 (blockOpMat (Y ∪ A) v ω E ε φ w)
      ).submatrix (realTranslateEquiv δ_shift Y) (realTranslateEquiv δ_shift A) := by
    ext p q
    simpa [blockOpMat_apply, Matrix.submatrix_apply] using congrFun (congrFun (hblk (Y ∪ A))
      ⟨p.1, hYA_eq ▸ Finset.mem_union_left A' p.2⟩) ⟨q.1, hYA_eq ▸ Finset.mem_union_right Y' q.2⟩
  have h21 : block21 (blockOpMat (Y' ∪ A') v ω E ε φ z) = (block21 (blockOpMat (Y ∪ A) v ω E ε φ w)
      ).submatrix (realTranslateEquiv δ_shift A) (realTranslateEquiv δ_shift Y) := by
    ext p q
    simpa [blockOpMat_apply, Matrix.submatrix_apply] using congrFun (congrFun (hblk (Y ∪ A))
      ⟨p.1, hYA_eq ▸ Finset.mem_union_right Y' p.2⟩) ⟨q.1, hYA_eq ▸ Finset.mem_union_left A' q.2⟩
  have h22 : block22 (blockOpMat (Y' ∪ A') v ω E ε φ z) = (block22 (blockOpMat (Y ∪ A) v ω E ε φ w)
      ).submatrix (realTranslateEquiv δ_shift A) (realTranslateEquiv δ_shift A) := by
    dsimp only [A']; rw [block22_blockOpMat_union, block22_blockOpMat_union, hblk A]
  change schurComplement (blockOpMat (Y' ∪ A') v ω E ε φ z) =
    (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ w)).submatrix _ _
  rw [schurComplement_def, schurComplement_def, h22, h21, show (block11 (blockOpMat (Y' ∪ A')
    v ω E ε φ z))⁻¹ = ((block11 (blockOpMat (Y ∪ A) v ω E ε φ w))⁻¹).submatrix _ _ by
      rw [h11, Matrix.inv_submatrix_equiv],
    h12, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; rfl

private lemma rectMatDiagSup_submatrix_realTranslateEquiv {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (δ_shift : Fin d → ℝ) (A : Finset (Fin d → ℝ)) (K : Matrix A A ℂ) (u : Fin d → ℝ) :
    rectMatDiagSup (K.submatrix (realTranslateEquiv δ_shift A) (realTranslateEquiv δ_shift A)) u =
      rectMatDiagSup K u := by
  refine le_antisymm ?_ ?_
  · rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_; split_ifs with hp
    · rw [Matrix.submatrix_apply]
      have hdiff :
          (realTranslateEquiv δ_shift A p.1).1 - (realTranslateEquiv δ_shift A p.2).1 = u := by
        simp only [realTranslateEquiv_apply_val]; rw [← hp]; abel
      exact hdiff ▸ nnnorm_entry_le_rectMatDiagSup K _ _
    · exact bot_le
  · rw [rectMatDiagSup_def]; refine Finset.sup_le fun q _ ↦ ?_; split_ifs with hq
    · let p₁ := (realTranslateEquiv δ_shift A).symm q.1
      let p₂ := (realTranslateEquiv δ_shift A).symm q.2
      have h1 : realTranslateEquiv δ_shift A p₁ = q.1 :=
        (realTranslateEquiv δ_shift A).apply_symm_apply q.1
      have h2 : realTranslateEquiv δ_shift A p₂ = q.2 :=
        (realTranslateEquiv δ_shift A).apply_symm_apply q.2
      have hp : p₁.1 - p₂.1 = u := by
        have h1v := congrArg Subtype.val h1; have h2v := congrArg Subtype.val h2
        simp only [realTranslateEquiv_apply_val] at h1v h2v; rw [← hq, ← h1v, ← h2v]; abel
      simpa [Matrix.submatrix_apply, h1, h2, hp] using nnnorm_entry_le_rectMatDiagSup
        (K.submatrix (realTranslateEquiv δ_shift A) (realTranslateEquiv δ_shift A)) p₁ p₂
    · exact bot_le

/-- Diagonal-supremum `0`-Sobolev norm of a direct sum of `±h`-translated copies of `S` over `U₁`
is bounded by `supDiagZeroNorm U₂ S` whenever `z + (±h)·ω ∈ U₂` for all `z ∈ U₁`. -/
theorem supDiagZeroNorm_directSum_translate_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (h : Fin d → ℝ) (A : Finset (Fin d → ℝ))
    (hdisj : Disjoint (A.image (· + (-h))) (A.image (· + h)))
    {U₁ U₂ : Set ℂ} {S : ℂ → Matrix A A ℂ} {ω : Fin d → ℝ} {B : ℝ}
    (hB : ∀ w ∈ U₂, matZeroNorm (S w) ≤ B)
    (hshift : ∀ z ∈ U₁, z + (realDotOmega (-h) ω : ℂ) ∈ U₂ ∧ z + (realDotOmega h ω : ℂ) ∈ U₂) :
    let D := fun z ↦ unionFromBlocks hdisj
      ((S (z + (realDotOmega (-h) ω : ℂ))).submatrix
        (realTranslateEquiv (-h) A) (realTranslateEquiv (-h) A)) 0 0
      ((S (z + (realDotOmega h ω : ℂ))).submatrix
        (realTranslateEquiv h A) (realTranslateEquiv h A))
    supDiagZeroNorm U₁ D ≤ supDiagZeroNorm U₂ S ∧
      ∀ z ∈ U₁, matZeroNorm (D z) ≤ supDiagZeroNorm U₂ S := by
  intro D
  have hD_diag (z : ℂ) (hz : z ∈ U₁) (u : Fin d → ℝ) : (rectMatDiagSup (D z) u : ℝ) ≤
      if u ∈ diffFinset A A then sSup ((fun w ↦ (rectMatDiagSup (S w) u : ℝ)) '' U₂) else 0 := by
    let Sm := (S (z + (realDotOmega (-h) ω : ℂ))).submatrix
      (realTranslateEquiv (-h) A) (realTranslateEquiv (-h) A)
    let Sp := (S (z + (realDotOmega h ω : ℂ))).submatrix
      (realTranslateEquiv h A) (realTranslateEquiv h A)
    have hd := rectMatDiagSup_unionFromBlocks_directSum_le hdisj Sm Sp u
    dsimp only [Sm, Sp] at hd
    rw [rectMatDiagSup_submatrix_realTranslateEquiv,
      rectMatDiagSup_submatrix_realTranslateEquiv] at hd
    by_cases hu : u ∈ diffFinset A A
    · simp only [hu, ↓reduceIte]
      have hsup (w : ℂ) (hw : w ∈ U₂) :
          (rectMatDiagSup (S w) u : ℝ) ≤ sSup ((fun w' ↦ (rectMatDiagSup (S w') u : ℝ)) '' U₂) := by
        refine le_csSup ⟨B, ?_⟩ ⟨w, hw, rfl⟩; rintro _ ⟨w', hw', rfl⟩
        exact (by rw [rectMatZeroNorm_def]
                  exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hu :
          (rectMatDiagSup (S w') u : ℝ) ≤ rectMatZeroNorm (S w')).trans (hB w' hw')
      exact hd.trans (max_le (hsup _ (hshift z hz).1) (hsup _ (hshift z hz).2))
    · simp only [hu, ↓reduceIte, rectMatDiagSup_eq_zero_of_not_mem _ hu, NNReal.coe_zero,
        max_self] at hd ⊢; exact hd
  have hsum_le : (∑ u ∈ diffFinset (A.image (· + (-h)) ∪ A.image (· + h))
        (A.image (· + (-h)) ∪ A.image (· + h)),
      if u ∈ diffFinset A A then sSup ((fun w ↦ (rectMatDiagSup (S w) u : ℝ)) '' U₂) else 0) ≤
      supDiagZeroNorm U₂ S := by
    rw [← Finset.sum_filter, supDiagZeroNorm_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      fun _ _ _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact NNReal.coe_nonneg _)
  have hnn (u : Fin d → ℝ) : 0 ≤
      if u ∈ diffFinset A A then sSup ((fun w ↦ (rectMatDiagSup (S w) u : ℝ)) '' U₂) else 0 := by
    split_ifs
    · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact NNReal.coe_nonneg _)
    · exact le_rfl
  refine ⟨(supDiagZeroNorm_le_sum_of_pointwise D _ (fun u _ ↦ hnn u)
      fun z hz u _ ↦ hD_diag z hz u).trans hsum_le, fun z hz ↦ ?_⟩
  change rectMatZeroNorm (D z) ≤ supDiagZeroNorm U₂ S
  rw [rectMatZeroNorm_def]; exact (Finset.sum_le_sum fun u _ ↦ hD_diag z hz u).trans hsum_le

end SymmetryAndShift

/-! ### 3. Schur Resolvent-Comparison Toolkit (Single-Block and Two-Block Direct-Sum) -/

section SchurComparison

/-- Rectangular `0`-Sobolev norm bound `≤ ‖ε‖ * W_norm` on the off-diagonal blocks `block12` and
`block21` of `blockOpMat` on `Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k)`. -/
theorem rectMatZeroNorm_block12_21_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Y_int A_int : Finset (Fin d → ℤ)} (hdisj : Disjoint Y_int A_int) (k : Fin d → ℝ)
    (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℤ) → ℂ) (z : ℂ)
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {W_norm : ℝ} (hW0 : 0 ≤ W_norm)
    (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm) :
    let M := blockOpMat (Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))
      v ω E ε (liftHopping φ) z
    rectMatZeroNorm (block12 M) ≤ ‖ε‖ * W_norm ∧ rectMatZeroNorm (block21 M) ≤ ‖ε‖ * W_norm := by
  let U := Y_int ∪ A_int; let U_r := U.image (shiftToReal k)
  have hUr_eq : U_r = Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k) :=
    Finset.image_union _ _
  let H_int : Matrix U U ℂ := toSubMatrix (ε • hoppingOp φ) U
  have hH_norm : matZeroNorm H_int ≤ ‖ε‖ * W_norm := by
    have hsub : sobolevNorm 0 (restrictSub (ε • hoppingOp φ) (U : Set (Fin d → ℤ))) ≤
        ENNReal.ofReal (‖ε‖ * W_norm) := (sobolevNorm_restrictSub_le 0 _ _).trans <| by
      rw [sobolevNorm_smul]; exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq <| by
        rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    rw [sobolevNorm_zero_restrictSub_eq_matZeroNorm] at hsub
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) hW0)).mp hsub
  let H_r : Matrix U_r U_r ℂ := H_int.submatrix (shiftEquiv k U).symm (shiftEquiv k U).symm
  have hHr_norm : matZeroNorm H_r ≤ ‖ε‖ * W_norm := by
    have heq := matZeroNorm_submatrix_shiftEquiv k U H_r
    rw [show H_r.submatrix (shiftEquiv k U) (shiftEquiv k U) = H_int by
      ext a b; simp [H_r, Matrix.submatrix_apply]] at heq; rwa [← heq]
  have hH_entry (a b : U_r) : H_r a b = ε * liftHopping φ (a.1 - b.1) := by
    let a' := (shiftEquiv k U).symm a; let b' := (shiftEquiv k U).symm b
    have ha : (shiftEquiv k U a').1 = a.1 :=
      congrArg Subtype.val ((shiftEquiv k U).apply_symm_apply a)
    have hb : (shiftEquiv k U b').1 = b.1 :=
      congrArg Subtype.val ((shiftEquiv k U).apply_symm_apply b)
    simp only [H_r, H_int, Matrix.submatrix_apply, toSubMatrix_apply]
    rw [opEntry_smul, opEntry_hoppingOp hφ, show a.1 - b.1 = fun i ↦ ((a'.1 - b'.1) i : ℝ) by
      rw [← ha, ← hb]; ext i; simp [shiftEquiv_apply_val, shiftToReal_def], liftHopping_intCast]
  have hdisj_r : Disjoint (Y_int.image (shiftToReal k)) (A_int.image (shiftToReal k)) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy
      exact Finset.disjoint_left.mp hdisj ha (shiftToReal_injective k hab ▸ hb)
  let fY : ↥(Y_int.image (shiftToReal k)) → ↥U_r :=
    fun x ↦ ⟨x.1, hUr_eq ▸ Finset.mem_union_left _ x.2⟩
  let fA : ↥(A_int.image (shiftToReal k)) → ↥U_r :=
    fun y ↦ ⟨y.1, hUr_eq ▸ Finset.mem_union_right _ y.2⟩
  have h12_eq : block12 (blockOpMat (Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))
      v ω E ε (liftHopping φ) z) = H_r.submatrix fY fA := by
    ext m n
    have hne : (⟨m.1, Finset.mem_union_left _ m.2⟩ :
        ↥(Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))) ≠
        ⟨n.1, Finset.mem_union_right _ n.2⟩ := fun h ↦
      Finset.disjoint_left.mp hdisj_r m.2 (congrArg Subtype.val h ▸ n.2)
    rw [block12_apply, blockOpMat_apply, Matrix.submatrix_apply, hH_entry,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  have h21_eq : block21 (blockOpMat (Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))
      v ω E ε (liftHopping φ) z) = H_r.submatrix fA fY := by
    ext m n
    have hne : (⟨m.1, Finset.mem_union_right _ m.2⟩ :
        ↥(Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))) ≠
        ⟨n.1, Finset.mem_union_left _ n.2⟩ := fun h ↦
      Finset.disjoint_right.mp hdisj_r m.2 (congrArg Subtype.val h ▸ n.2)
    rw [block21_apply, blockOpMat_apply, Matrix.submatrix_apply, hH_entry,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  exact ⟨h12_eq ▸ (rectMatZeroNorm_submatrix_le H_r fY fA
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans hHr_norm,
    h21_eq ▸ (rectMatZeroNorm_submatrix_le H_r fA fY
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans hHr_norm⟩

private lemma sum_opEntry_finset_le_zero {d : ℕ} (G : L2Op d) (m : Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hG : sobolevNorm 0 G ≤ ENNReal.ofReal B₀) :
    ∑ n ∈ S, ‖opEntry G m n‖ ≤ B₀ := by
  have hsum_enn : ∑ n ∈ S, (‖opEntry G m n‖₊ : ℝ≥0∞) ≤ sobolevNorm 0 G := by
    calc ∑ n ∈ S, (‖opEntry G m n‖₊ : ℝ≥0∞)
        ≤ ∑ n ∈ S, ⨆ l : Fin d → ℤ, (‖opEntry G ((m - n) + l) l‖₊ : ℝ≥0∞) :=
          Finset.sum_le_sum fun n _ ↦ by
            simpa only [sub_add_cancel] using
              le_iSup (fun l : Fin d → ℤ ↦ (‖opEntry G ((m - n) + l) l‖₊ : ℝ≥0∞)) n
      _ = ∑ k ∈ S.image (fun n ↦ m - n), ⨆ l : Fin d → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞) :=
          (Finset.sum_image (f := fun k ↦ ⨆ l : Fin d → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞))
            (g := fun n ↦ m - n) fun _ _ _ _ h ↦ sub_right_injective h).symm
      _ ≤ ∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞) := sum_le_tsum _
      _ = sobolevNorm 0 G := by simp [sobolevNorm_def]
  refine (ENNReal.ofReal_le_ofReal_iff hB₀).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact (Finset.sum_congr rfl fun _ _ ↦ by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]).trans_le (hsum_enn.trans hG)

private lemma sum_opEntry_finset_le_dist {d : ℕ} (G : L2Op d) (m : Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) {α₁ R_sep B_α : ℝ} (hα₁ : 0 ≤ α₁) (hR : 0 < R_sep) (hB : 0 ≤ B_α)
    (hdist : ∀ n ∈ S, R_sep ≤ ‖m - n‖) (hG : sobolevNorm α₁ G ≤ ENNReal.ofReal B_α) :
    ∑ n ∈ S, ‖opEntry G m n‖ ≤ 100 ^ α₁ * R_sep ^ (-α₁) * B_α := by
  have h100 := sum_opEntry_le_of_dist_ge (M := G) (Λ' := (S : Set (Fin d → ℤ))) (n := m) hα₁
    (by positivity : 0 < 100 * R_sep) (fun n hn ↦ by simpa [mul_div_cancel_left₀] using hdist n hn)
  have hsum_enn : ∑ n ∈ S, (‖opEntry G m n‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (100 ^ α₁ * (100 * R_sep) ^ (-α₁) * B_α) := by
    calc ∑ n ∈ S, (‖opEntry G m n‖₊ : ℝ≥0∞)
        = ∑' n : (S : Set (Fin d → ℤ)), (‖opEntry G m n.1‖₊ : ℝ≥0∞) := by
          rw [tsum_fintype]; exact Finset.sum_bij (fun n hn ↦ ⟨n, hn⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, b.2, rfl⟩) (fun _ _ ↦ rfl)
      _ ≤ ENNReal.ofReal (100 ^ α₁ * (100 * R_sep) ^ (-α₁)) * sobolevNorm α₁ G := h100
      _ ≤ ENNReal.ofReal (100 ^ α₁ * (100 * R_sep) ^ (-α₁)) * ENNReal.ofReal B_α := by gcongr
      _ = ENNReal.ofReal (100 ^ α₁ * (100 * R_sep) ^ (-α₁) * B_α) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hle : ∑ n ∈ S, ‖opEntry G m n‖ ≤ 100 ^ α₁ * (100 * R_sep) ^ (-α₁) * B_α := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact (Finset.sum_congr rfl fun _ _ ↦ by
      rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]).trans_le hsum_enn
  have hrp : (100 * R_sep) ^ (-α₁) ≤ R_sep ^ (-α₁) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hR.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow hR.le (by linarith) hα₁)
  exact hle.trans (by gcongr)

private lemma sum_opEntry_shiftedOp_le_zero {d : ℕ} (T : L2Op d) {φ : (Fin d → ℤ) → ℂ} (ε : ℂ)
    {W_norm : ℝ} (hW0 : 0 ≤ W_norm) (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hT_ne : ∀ {a b : Fin d → ℤ}, a ≠ b → opEntry T a b = ε * φ (a - b))
    (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (a : Fin d → ℤ) (S : Finset (Fin d → ℤ)) (ha : a ∉ S) :
    ∑ b ∈ S, ‖opEntry T a b‖ ≤ ‖ε‖ * W_norm := by
  have hop : sobolevNorm 0 (ε • hoppingOp φ) ≤ ENNReal.ofReal (‖ε‖ * W_norm) := by
    rw [sobolevNorm_smul]; exact (mul_le_mul_of_nonneg_left hW0_bd (by positivity)).trans_eq <| by
      rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [show ∑ b ∈ S, ‖opEntry T a b‖ = ∑ b ∈ S, ‖opEntry (ε • hoppingOp φ) a b‖ from
    Finset.sum_congr rfl fun b hb ↦ by
      rw [hT_ne (fun h ↦ by subst h; exact ha hb), opEntry_smul, opEntry_hoppingOp hφ]]
  exact sum_opEntry_finset_le_zero _ a S (mul_nonneg (norm_nonneg _) hW0) hop

private lemma sum_opEntry_shiftedOp_le_dist {d : ℕ} (T : L2Op d) {φ : (Fin d → ℤ) → ℂ} (ε : ℂ)
    {α₁ W_norm r : ℝ} (hα₁ : 0 ≤ α₁) (hr : 0 < r) (hW0 : 0 ≤ W_norm)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hT_ne : ∀ {a b : Fin d → ℤ}, a ≠ b → opEntry T a b = ε * φ (a - b))
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (a : Fin d → ℤ) (S : Finset (Fin d → ℤ)) (ha : a ∉ S) (hS : ∀ b ∈ S, r ≤ ‖a - b‖) :
    ∑ b ∈ S, ‖opEntry T a b‖ ≤ 100 ^ α₁ * r ^ (-α₁) * (‖ε‖ * W_norm) := by
  have hop : sobolevNorm α₁ (ε • hoppingOp φ) ≤ ENNReal.ofReal (‖ε‖ * W_norm) := by
    rw [sobolevNorm_smul]; exact (mul_le_mul_of_nonneg_left hWα_bd (by positivity)).trans_eq <| by
      rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [show ∑ b ∈ S, ‖opEntry T a b‖ = ∑ b ∈ S, ‖opEntry (ε • hoppingOp φ) a b‖ from
    Finset.sum_congr rfl fun b hb ↦ by
      rw [hT_ne (fun h ↦ by subst h; exact ha hb), opEntry_smul, opEntry_hoppingOp hφ]]
  exact sum_opEntry_finset_le_dist _ a S hα₁ hr (mul_nonneg (norm_nonneg _) hW0) hS hop

private lemma shiftedOp_offDiag_eq {d : ℕ} {R : ℝ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} (ε w E : ℂ) (hper : ∀ z, v (z + 1) = v z)
    (hcont : ContinuousOn v (complexStrip R)) (hw : w ∈ complexStrip R)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) {a b : Fin d → ℤ} (hab : a ≠ b) :
    opEntry (shiftedOp v ω φ ε w E) a b = ε * φ (a - b) := by
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (w + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hcont
        (by simpa [mem_complexStrip] using mem_complexStrip.mp hw)⟩
  rw [opEntry_shiftedOp ε w E hφ hvb, ite_eq_right_iff.mpr (fun h ↦ absurd h hab), add_zero]

private lemma schurComplement_blockOpMat_shift_apply {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Y_int A_int : Finset (Fin d → ℤ)} (hdisj : Disjoint Y_int A_int) (k : Fin d → ℝ)
    {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (E ε : ℂ)
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {z : ℂ}
    (hz : z ∈ complexStrip R) (hY_inv : IsInvertibleOn (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) (i j : A_int) :
    schurComplement (blockOpMat (Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))
        v ω E ε (liftHopping φ) z) (shiftEquiv k A_int i) (shiftEquiv k A_int j) =
      opEntry (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E) i.1 j.1 -
        ∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E) i.1 m *
          opEntry (greenOp (Y_int : Set (Fin d → ℤ))
            (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) m n *
          opEntry (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E) n j.1 := by
  let z' := z - (realDotOmega k ω : ℂ); let T := shiftedOp v ω φ ε z' E
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hz' : z' ∈ complexStrip R := by simpa [z', mem_complexStrip] using mem_complexStrip.mp hz
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (z' + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, fun _ ⟨n, h⟩ ↦ h ▸ norm_le_stripSupNorm hper hv.continuousOn
      (by simpa [mem_complexStrip] using mem_complexStrip.mp hz')⟩
  have hz_eq : z' + (realDotOmega k ω : ℂ) = z := by simp [z']
  let M := blockOpMat (Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k))
    v ω E ε (liftHopping φ) z
  change schurComplement M (shiftEquiv k A_int i) (shiftEquiv k A_int j) = opEntry T i.1 j.1 -
    ∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry T i.1 m *
      opEntry (greenOp (Y_int : Set (Fin d → ℤ)) T) m n * opEntry T n j.1
  have h11 : block11 M =
      (toSubMatrix T Y_int).submatrix (shiftEquiv k Y_int).symm (shiftEquiv k Y_int).symm := by
    dsimp only [M]; rw [block11_blockOpMat_union,
      toSubMatrix_shiftedOp_eq_submatrix_blockOpMat k Y_int v ω ε z' E hφ hvb, hz_eq]
    ext a b; simp [Matrix.submatrix_apply]
  have h11_inv : (block11 M)⁻¹ = (toSubMatrix (greenOp (Y_int : Set (Fin d → ℤ)) T) Y_int).submatrix
      (shiftEquiv k Y_int).symm (shiftEquiv k Y_int).symm := by
    rw [h11, Matrix.inv_submatrix_equiv, toSubMatrix_greenOp_eq_inv hY_inv]
  have h22 : block22 M (shiftEquiv k A_int i) (shiftEquiv k A_int j) = opEntry T i.1 j.1 := by
    dsimp only [M]; rw [block22_blockOpMat_union]
    have hto := congrFun (congrFun
      (toSubMatrix_shiftedOp_eq_submatrix_blockOpMat k A_int v ω ε z' E hφ hvb) i) j
    rw [toSubMatrix_apply, Matrix.submatrix_apply, hz_eq] at hto; exact hto.symm
  have hoff {a b : Fin d → ℤ} (hab : a ≠ b)
      (pa pb : ↥(Y_int.image (shiftToReal k) ∪ A_int.image (shiftToReal k)))
      (hpa : pa.1 = shiftToReal k a) (hpb : pb.1 = shiftToReal k b) : M pa pb = opEntry T a b := by
    have hne : pa ≠ pb := fun h ↦
      hab (shiftToReal_injective k (by rw [← hpa, ← hpb, congrArg Subtype.val h]))
    dsimp only [M, T]; rw [blockOpMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add,
      show pa.1 - pb.1 = fun idx ↦ ((a - b) idx : ℝ) by
        rw [hpa, hpb]; ext idx; simp [shiftToReal_def],
      liftHopping_intCast, shiftedOp_offDiag_eq ε z' E hper hv.continuousOn hz' hφ hab]
  have h21 (m : Y_int) :
      block21 M (shiftEquiv k A_int i) (shiftEquiv k Y_int m) = opEntry T i.1 m.1 := by
    rw [block21_apply]
    exact hoff (fun h : i.1 = m.1 ↦ Finset.disjoint_right.mp hdisj i.2 (by rw [h]; exact m.2))
      _ _ (shiftEquiv_apply_val k A_int i) (shiftEquiv_apply_val k Y_int m)
  have h12 (n : Y_int) :
      block12 M (shiftEquiv k Y_int n) (shiftEquiv k A_int j) = opEntry T n.1 j.1 := by
    rw [block12_apply]
    exact hoff (fun h : n.1 = j.1 ↦ Finset.disjoint_left.mp hdisj n.2 (by rw [h]; exact j.2))
      _ _ (shiftEquiv_apply_val k Y_int n) (shiftEquiv_apply_val k A_int j)
  rw [schurComplement_def, Matrix.sub_apply, h22]; congr 1
  rw [Matrix.mul_apply, ← (shiftEquiv k Y_int).sum_comp]
  have hinner (n : Y_int) :
      (block21 M * (block11 M)⁻¹) (shiftEquiv k A_int i) (shiftEquiv k Y_int n) =
        ∑ m : Y_int, opEntry T i.1 m.1 * opEntry (greenOp (Y_int : Set (Fin d → ℤ)) T) m.1 n.1 := by
    rw [Matrix.mul_apply, ← (shiftEquiv k Y_int).sum_comp]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [h21 m, h11_inv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, toSubMatrix_apply]
  simp_rw [hinner, h12, Finset.sum_mul]; rw [Finset.sum_comm]; simp only [Finset.univ_eq_attach]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_attach Y_int
    (fun x ↦ opEntry T i.1 y.1 * opEntry (greenOp (Y_int : Set (Fin d → ℤ)) T) y.1 x *
      opEntry T x j.1)]
  exact Finset.sum_attach Y_int (fun m ↦ ∑ n ∈ Y_int,
    opEntry T i.1 m * opEntry (greenOp (Y_int : Set (Fin d → ℤ)) T) m n * opEntry T n j.1)

private lemma sum_triple_prod_le {α : Type*} (S₁ S₂ : Finset α) (S₃ : α → Finset α)
    (a : α → ℝ) (b c : α → α → ℝ) (A B C : ℝ) (ha0 : ∀ x ∈ S₁, 0 ≤ a x) (hb0 : ∀ x y, 0 ≤ b x y)
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hA : ∑ x ∈ S₁, a x ≤ A)
    (hB : ∀ x ∈ S₁, ∑ y ∈ S₂, b x y ≤ B) (hC : ∀ y ∈ S₂, ∑ z ∈ S₃ y, c y z ≤ C) :
    ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃ y, a x * b x y * c y z ≤ A * B * C := by
  have hinner (x : α) (hx : x ∈ S₁) :
      ∑ y ∈ S₂, ∑ z ∈ S₃ y, a x * b x y * c y z ≤ a x * (B * C) := by
    rw [show ∑ y ∈ S₂, ∑ z ∈ S₃ y, a x * b x y * c y z =
        a x * ∑ y ∈ S₂, b x y * ∑ z ∈ S₃ y, c y z by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 x hx)
    exact (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hC y hy) (hb0 x y)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hB x hx) hC0))
  exact (by rw [Finset.sum_mul]; exact Finset.sum_le_sum hinner :
      _ ≤ (∑ x ∈ S₁, a x) * (B * C)).trans
    ((mul_le_mul_of_nonneg_right hA (mul_nonneg hB0 hC0)).trans_eq (mul_assoc _ _ _).symm)

private lemma norm_double_sum_mul_le {α : Type*} (S₁ S₂ : Finset α)
    (f₁ : α → ℂ) (f₂ : α → α → ℂ) (f₃ : α → ℂ) {A B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : ∑ x ∈ S₁, ‖f₁ x‖ ≤ A) (hB : ∀ x ∈ S₁, ∑ y ∈ S₂, ‖f₂ x y‖ ≤ B)
    (hC : ∀ y ∈ S₂, ‖f₃ y‖ ≤ C) :
    ‖∑ x ∈ S₁, ∑ y ∈ S₂, f₁ x * f₂ x y * f₃ y‖ ≤ A * B * C := by
  refine (by simp only [Finset.sum_singleton]
             exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans_eq
               (Finset.sum_congr rfl fun _ _ ↦ by simp only [norm_mul])) :
    _ ≤ ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ _ ∈ ({x} : Finset α), ‖f₁ x‖ * ‖f₂ x y‖ * ‖f₃ y‖).trans ?_
  exact sum_triple_prod_le S₁ S₂ (fun x ↦ {x}) (fun x ↦ ‖f₁ x‖) (fun x y ↦ ‖f₂ x y‖)
    (fun y _ ↦ ‖f₃ y‖) A B C (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    hB0 hC0 hA hB (fun y hy ↦ by simpa using hC y hy)

private lemma triple_hop_green_diff_sum_le {d : ℕ} {X_int Y_int : Finset (Fin d → ℤ)}
    (hXY : X_int ⊆ Y_int) (T GX : L2Op d) {φ : (Fin d → ℤ) → ℂ} (ε : ℂ)
    {α₁ W_norm BX0 BXα R_sep : ℝ}
    (hα₁ : 0 ≤ α₁) (hW0 : 0 ≤ W_norm) (hBX0 : 0 ≤ BX0) (hBXα : 0 ≤ BXα) (hR_sep : 0 < R_sep)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hT_ne : ∀ {a b : Fin d → ℤ}, a ≠ b → opEntry T a b = ε * φ (a - b))
    (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hBX0_bd : sobolevNorm 0 GX ≤ ENNReal.ofReal BX0)
    (hBXα_bd : sobolevNorm α₁ GX ≤ ENNReal.ofReal BXα)
    {i : Fin d → ℤ} (hi : i ∉ Y_int) (hdist : ∀ y ∈ Y_int \ X_int, R_sep ≤ ‖i - y‖) :
    ∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
        ‖opEntry T i m‖ * ‖opEntry GX m l‖ * ‖opEntry T l l'‖ ≤
      300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * (2 * BX0 + BXα) := by
  have hr3 : 0 < R_sep / 3 := by positivity
  have h300 : 100 ^ α₁ * (R_sep / 3) ^ (-α₁) = 300 ^ α₁ * R_sep ^ (-α₁) := by
    rw [Real.rpow_neg hr3.le, Real.div_rpow hR_sep.le (by norm_num), inv_div, div_eq_mul_inv,
      Real.rpow_neg hR_sep.le, ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hsplit_3 : (∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
        ‖opEntry T i m‖ * ‖opEntry GX m l‖ * ‖opEntry T l l'‖) ≤
      (∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
        (if R_sep / 3 ≤ ‖i - m‖ then ‖opEntry T i m‖ else 0) *
          ‖opEntry GX m l‖ * ‖opEntry T l l'‖) +
      (∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
        ‖opEntry T i m‖ * (if R_sep / 3 ≤ ‖m - l‖ then ‖opEntry GX m l‖ else 0) *
          ‖opEntry T l l'‖) +
      (∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
        ‖opEntry T i m‖ * ‖opEntry GX m l‖ *
          (if R_sep / 3 ≤ ‖l - l'‖ then ‖opEntry T l l'‖ else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun l' hl' ↦ ?_
    have hcov : R_sep / 3 ≤ ‖i - m‖ ∨ R_sep / 3 ≤ ‖m - l‖ ∨ R_sep / 3 ≤ ‖l - l'‖ := by
      by_contra hnot; push Not at hnot
      have htri : ‖i - l'‖ ≤ ‖i - m‖ + ‖m - l‖ + ‖l - l'‖ :=
        (by abel_nf : ‖i - l'‖ = ‖(i - m) + (m - l) + (l - l')‖).trans_le
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      linarith [hdist l' hl']
    have ht1 : 0 ≤ (if R_sep / 3 ≤ ‖i - m‖ then ‖opEntry T i m‖ else 0) *
        ‖opEntry GX m l‖ * ‖opEntry T l l'‖ := by split_ifs <;> positivity
    have ht2 : 0 ≤ ‖opEntry T i m‖ * (if R_sep / 3 ≤ ‖m - l‖ then ‖opEntry GX m l‖ else 0) *
        ‖opEntry T l l'‖ := by split_ifs <;> positivity
    have ht3 : 0 ≤ ‖opEntry T i m‖ * ‖opEntry GX m l‖ *
        (if R_sep / 3 ≤ ‖l - l'‖ then ‖opEntry T l l'‖ else 0) := by split_ifs <;> positivity
    rcases hcov with h | h | h <;> simp only [h, ↓reduceIte] at ht1 ht2 ht3 ⊢ <;> linarith
  have hT1 := (sum_triple_prod_le X_int X_int (fun _ ↦ Y_int \ X_int)
      (fun m ↦ if R_sep / 3 ≤ ‖i - m‖ then ‖opEntry T i m‖ else 0)
      (fun m l ↦ ‖opEntry GX m l‖) (fun l l' ↦ ‖opEntry T l l'‖)
      (100 ^ α₁ * (R_sep / 3) ^ (-α₁) * (‖ε‖ * W_norm)) BX0 (‖ε‖ * W_norm)
      (fun m _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ norm_nonneg _)
      hBX0 (by positivity)
      (by rw [← Finset.sum_filter]; exact sum_opEntry_shiftedOp_le_dist T ε hα₁ hr3 hW0 hφ hT_ne
            hWα_bd i _ (fun h ↦ hi (hXY (Finset.mem_filter.mp h).1))
            (fun _ hm ↦ (Finset.mem_filter.mp hm).2))
      (fun m _ ↦ sum_opEntry_finset_le_zero GX m X_int hBX0 hBX0_bd)
      (fun l hl ↦ sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd l (Y_int \ X_int)
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hl))).trans_eq (by rw [h300])
  have hT2 := (sum_triple_prod_le X_int X_int (fun _ ↦ Y_int \ X_int) (fun m ↦ ‖opEntry T i m‖)
      (fun m l ↦ if R_sep / 3 ≤ ‖m - l‖ then ‖opEntry GX m l‖ else 0) (fun l l' ↦ ‖opEntry T l l'‖)
      (‖ε‖ * W_norm) (100 ^ α₁ * (R_sep / 3) ^ (-α₁) * BXα) (‖ε‖ * W_norm)
      (fun _ _ ↦ norm_nonneg _) (fun m l ↦ by split_ifs <;> positivity)
      (by positivity) (by positivity)
      (sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd i X_int (fun h ↦ hi (hXY h)))
      (fun m _ ↦ by rw [← Finset.sum_filter]; exact sum_opEntry_finset_le_dist GX m _ hα₁ hr3 hBXα
                      (fun _ hl ↦ (Finset.mem_filter.mp hl).2) hBXα_bd)
      (fun l hl ↦ sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd l (Y_int \ X_int)
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hl))).trans_eq (by rw [h300])
  have hT3 := (sum_triple_prod_le X_int X_int (fun _ ↦ Y_int \ X_int) (fun m ↦ ‖opEntry T i m‖)
      (fun m l ↦ ‖opEntry GX m l‖)
      (fun l l' ↦ if R_sep / 3 ≤ ‖l - l'‖ then ‖opEntry T l l'‖ else 0)
      (‖ε‖ * W_norm) BX0 (100 ^ α₁ * (R_sep / 3) ^ (-α₁) * (‖ε‖ * W_norm))
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      hBX0 (by positivity)
      (sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd i X_int (fun h ↦ hi (hXY h)))
      (fun m _ ↦ sum_opEntry_finset_le_zero GX m X_int hBX0 hBX0_bd)
      (fun l hl ↦ by
        rw [← Finset.sum_filter]
        exact sum_opEntry_shiftedOp_le_dist T ε hα₁ hr3 hW0 hφ hT_ne hWα_bd l _
          (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hl)
          (fun _ hl' ↦ (Finset.mem_filter.mp hl').2))).trans_eq (by rw [h300])
  exact hsplit_3.trans ((add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by ring))

private lemma schur_resolvent_diff_row {d : ℕ} {X_int Y_int : Finset (Fin d → ℤ)}
    (hXY : X_int ⊆ Y_int) {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} (ε w E : ℂ)
    {R α₁ W_norm BX0 BXα BY0 R_sep : ℝ} (hα₁ : 0 ≤ α₁) (hW0 : 0 ≤ W_norm) (hBX0 : 0 ≤ BX0)
    (hBXα : 0 ≤ BXα) (hBY0 : 0 ≤ BY0) (hR_sep : 0 < R_sep) (hper : ∀ z, v (z + 1) = v z)
    (hcont : ContinuousOn v (complexStrip R)) (hw : w ∈ complexStrip R)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hX_inv : IsInvertibleOn (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E))
    (hY_inv : IsInvertibleOn (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E))
    (hBX0_bd : sobolevNorm 0 (greenOp (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
      ENNReal.ofReal BX0)
    (hBXα_bd : sobolevNorm α₁ (greenOp (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
      ENNReal.ofReal BXα)
    (hBY0_bd : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
      ENNReal.ofReal BY0) {i j : Fin d → ℤ} (hi : i ∉ Y_int) (hj : j ∉ Y_int)
    (hdist : ∀ y ∈ Y_int \ X_int, R_sep ≤ ‖i - y‖) :
    ‖(∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry (shiftedOp v ω φ ε w E) i m *
        opEntry (greenOp (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
        opEntry (shiftedOp v ω φ ε w E) n j) -
      (∑ m ∈ X_int, ∑ n ∈ X_int, opEntry (shiftedOp v ω φ ε w E) i m *
        opEntry (greenOp (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
        opEntry (shiftedOp v ω φ ε w E) n j)‖ ≤
      300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 *
        (1 + 2 * ‖ε‖ * W_norm * BX0 + ‖ε‖ * W_norm * BXα) := by
  let T := shiftedOp v ω φ ε w E
  let GX := greenOp (X_int : Set (Fin d → ℤ)) T; let GY := greenOp (Y_int : Set (Fin d → ℤ)) T
  have hT_ne {a b : Fin d → ℤ} (hab : a ≠ b) : opEntry T a b = ε * φ (a - b) :=
    shiftedOp_offDiag_eq ε w E hper hcont hw hφ hab
  have hT_entry_le {a b : Fin d → ℤ} (hab : a ≠ b) : ‖opEntry T a b‖ ≤ ‖ε‖ * W_norm := by
    simpa using sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd a {b} (by simpa using hab)
  have hsplit_Y : (∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry T i m * opEntry GY m n * opEntry T n j) -
      (∑ m ∈ X_int, ∑ n ∈ X_int, opEntry T i m * opEntry GX m n * opEntry T n j) =
      (∑ m ∈ Y_int \ X_int, ∑ n ∈ Y_int, opEntry T i m * opEntry GY m n * opEntry T n j) +
      ∑ m ∈ X_int, ∑ n ∈ Y_int, opEntry T i m *
        (opEntry GY m n - if n ∈ X_int then opEntry GX m n else 0) * opEntry T n j := by
    have hY_part := (Finset.sum_sdiff hXY (f := fun m ↦ ∑ n ∈ Y_int,
      opEntry T i m * opEntry GY m n * opEntry T n j)).symm
    have hX_eq : (∑ m ∈ X_int, ∑ n ∈ X_int, opEntry T i m * opEntry GX m n * opEntry T n j) =
        ∑ m ∈ X_int, ∑ n ∈ Y_int, opEntry T i m *
          (if n ∈ X_int then opEntry GX m n else 0) * opEntry T n j :=
      Finset.sum_congr rfl fun m _ ↦ by
        symm
        rw [← Finset.sum_sdiff hXY,
          Finset.sum_eq_zero fun n hn ↦ by simp [(Finset.mem_sdiff.mp hn).2], zero_add]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [hY_part, hX_eq, add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit_Y]
  have h1_bd :
      ‖∑ m ∈ Y_int \ X_int, ∑ n ∈ Y_int, opEntry T i m * opEntry GY m n * opEntry T n j‖ ≤
        100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 :=
    (norm_double_sum_mul_le (Y_int \ X_int) Y_int (fun m ↦ opEntry T i m)
      (fun m n ↦ opEntry GY m n) (fun n ↦ opEntry T n j) hBY0 (by positivity)
      (sum_opEntry_shiftedOp_le_dist T ε hα₁ hR_sep hW0 hφ hT_ne hWα_bd i (Y_int \ X_int)
        (fun h ↦ hi (Finset.sdiff_subset h)) hdist)
      (fun m _ ↦ sum_opEntry_finset_le_zero GY m Y_int hBY0 hBY0_bd)
      (fun n hn ↦ hT_entry_le (fun h : n = j ↦ hj (h ▸ hn)))).trans_eq (by ring)
  have h2_eq : (∑ m ∈ X_int, ∑ n ∈ Y_int, opEntry T i m *
        (opEntry GY m n - if n ∈ X_int then opEntry GX m n else 0) * opEntry T n j) =
      -∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int, ∑ n ∈ Y_int,
        opEntry T i m * opEntry GX m l * opEntry T l l' * opEntry GY l' n * opEntry T n j := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsub (n : Fin d → ℤ) : opEntry T i m *
        (opEntry GY m n - if n ∈ X_int then opEntry GX m n else 0) * opEntry T n j =
        -∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
          opEntry T i m * opEntry GX m l * opEntry T l l' * opEntry GY l' n * opEntry T n j := by
      rw [greenOp_sub_entry_eq hXY hX_inv hY_inv hm]
      simp_rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsub, Finset.sum_neg_distrib]; rw [neg_add_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum_n (l' : Fin d → ℤ) :
      ∑ n ∈ Y_int, ‖opEntry GY l' n‖ * ‖opEntry T n j‖ ≤ BY0 * (‖ε‖ * W_norm) :=
    (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_left (hT_entry_le (fun h : n = j ↦ hj (h ▸ hn))) (norm_nonneg _) :
      _ ≤ (∑ n ∈ Y_int, ‖opEntry GY l' n‖) * (‖ε‖ * W_norm)).trans
      (mul_le_mul_of_nonneg_right (sum_opEntry_finset_le_zero GY l' Y_int hBY0 hBY0_bd)
        (by positivity))
  have h3 := triple_hop_green_diff_sum_le hXY T GX ε hα₁ hW0 hBX0 hBXα hR_sep hφ hT_ne
    hW0_bd hWα_bd hBX0_bd hBXα_bd hi hdist
  have h2_bd : ‖∑ m ∈ X_int, ∑ n ∈ Y_int, opEntry T i m *
        (opEntry GY m n - if n ∈ X_int then opEntry GX m n else 0) * opEntry T n j‖ ≤
      300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 *
        (2 * ‖ε‖ * W_norm * BX0 + ‖ε‖ * W_norm * BXα) := by
    rw [h2_eq, norm_neg]
    calc ‖∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int, ∑ n ∈ Y_int,
          opEntry T i m * opEntry GX m l * opEntry T l l' * opEntry GY l' n * opEntry T n j‖
        ≤ ∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
            (‖opEntry T i m‖ * ‖opEntry GX m l‖ * ‖opEntry T l l'‖) * (BY0 * (‖ε‖ * W_norm)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ (norm_sum_le _ _).trans ?_)))
          rw [show ∑ n ∈ Y_int, ‖opEntry T i m * opEntry GX m l * opEntry T l l' *
              opEntry GY l' n * opEntry T n j‖ = (‖opEntry T i m‖ * ‖opEntry GX m l‖ *
              ‖opEntry T l l'‖) * ∑ n ∈ Y_int, ‖opEntry GY l' n‖ * ‖opEntry T n j‖ by
            simp only [norm_mul, mul_assoc, ← Finset.mul_sum]]
          exact mul_le_mul_of_nonneg_left (hsum_n l') (by positivity)
      _ = (BY0 * (‖ε‖ * W_norm)) * ∑ m ∈ X_int, ∑ l ∈ X_int, ∑ l' ∈ Y_int \ X_int,
            ‖opEntry T i m‖ * ‖opEntry GX m l‖ * ‖opEntry T l l'‖ := by
          simp_rw [← Finset.sum_mul, mul_comm _ (BY0 * (‖ε‖ * W_norm))]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  have h1_le : 100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 ≤
      300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 := by gcongr; norm_num
  exact (norm_add_le _ _).trans ((add_le_add h1_bd h2_bd).trans (by linarith))

private lemma schur_cross_entry_le {d : ℕ} (X_int : Finset (Fin d → ℤ))
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} (ε w E : ℂ) {R α₁ W_norm BX0 R_sep : ℝ}
    (hα₁ : 0 ≤ α₁) (hW0 : 0 ≤ W_norm) (hBX0 : 0 ≤ BX0) (hR_sep : 0 < R_sep)
    (hper : ∀ z, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip R))
    (hw : w ∈ complexStrip R) (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hBX0_bd : sobolevNorm 0 (greenOp (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
      ENNReal.ofReal BX0) {i j : Fin d → ℤ} (hi : i ∉ X_int) (hij : i ≠ j)
    (hdist : ∀ n ∈ insert i X_int, R_sep ≤ ‖n - j‖) :
    ‖opEntry (shiftedOp v ω φ ε w E) i j -
      ∑ m ∈ X_int, ∑ n ∈ X_int, opEntry (shiftedOp v ω φ ε w E) i m *
        opEntry (greenOp (X_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
        opEntry (shiftedOp v ω φ ε w E) n j‖ ≤
      100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) * (1 + ‖ε‖ * W_norm * BX0) := by
  let T := shiftedOp v ω φ ε w E; let GX := greenOp (X_int : Set (Fin d → ℤ)) T
  have hT_ne {a b : Fin d → ℤ} (hab : a ≠ b) : opEntry T a b = ε * φ (a - b) :=
    shiftedOp_offDiag_eq ε w E hper hcont hw hφ hab
  have hTij : ‖opEntry T i j‖ ≤ 100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) := by
    simpa using sum_opEntry_shiftedOp_le_dist T ε hα₁ hR_sep hW0 hφ hT_ne hWα_bd i {j}
      (by simpa using hij) (fun n hn ↦ by
        rw [Finset.mem_singleton] at hn; subst hn; exact hdist i (Finset.mem_insert_self _ _))
  have hTnj (n : Fin d → ℤ) (hn : n ∈ X_int) :
      ‖opEntry T n j‖ ≤ 100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) := by
    have hnj : n ≠ j := fun h ↦ by
      have h0 := hdist n (Finset.mem_insert_of_mem hn); rw [h, sub_self, norm_zero] at h0; linarith
    simpa using sum_opEntry_shiftedOp_le_dist T ε hα₁ hR_sep hW0 hφ hT_ne hWα_bd n {j}
      (by simpa using hnj) (fun b hb ↦ by
        rw [Finset.mem_singleton] at hb; subst hb; exact hdist n (Finset.mem_insert_of_mem hn))
  have hsum_bd := norm_double_sum_mul_le X_int X_int (fun m ↦ opEntry T i m)
    (fun m n ↦ opEntry GX m n) (fun n ↦ opEntry T n j) hBX0 (by positivity)
    (sum_opEntry_shiftedOp_le_zero T ε hW0 hφ hT_ne hW0_bd i X_int hi)
    (fun m _ ↦ sum_opEntry_finset_le_zero GX m X_int hBX0 hBX0_bd) hTnj
  exact (norm_sub_le _ _).trans ((add_le_add hTij hsum_bd).trans_eq (by ring))

private lemma rectMatDiagSup_and_zeroNorm_le_of_entry {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {Λ : Finset ι} (D : Matrix Λ Λ ℂ) {E_bd : ℝ} (hE0 : 0 ≤ E_bd)
    (hent : ∀ p q : Λ, ‖D p q‖ ≤ E_bd) :
    (∀ u, (rectMatDiagSup D u : ℝ) ≤ E_bd) ∧ matZeroNorm D ≤ (Λ.card : ℝ) ^ 2 * E_bd := by
  refine ⟨fun u ↦ ?_, (rectMatZeroNorm_le_sum_norm D).trans
    ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j).trans_eq
      (by simp [sq, mul_assoc]))⟩
  suffices rectMatDiagSup D u ≤ Real.toNNReal E_bd by
    exact (NNReal.coe_le_coe.mpr this).trans_eq (Real.coe_toNNReal E_bd hE0)
  rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_; split_ifs
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal E_bd hE0]; exact hent p.1 p.2
  · exact bot_le

private lemma schurComplement_congr_right {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (Y A₁ A₂ : Finset (Fin d → ℝ)) (hA : A₁ = A₂)
    (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (z : ℂ)
    (p₁ q₁ : A₁) (p₂ q₂ : A₂) (hp : p₁.1 = p₂.1) (hq : q₁.1 = q₂.1) :
    schurComplement (blockOpMat (Y ∪ A₁) v ω E ε φ z) p₁ q₁ =
      schurComplement (blockOpMat (Y ∪ A₂) v ω E ε φ z) p₂ q₂ := by
  subst hA; congr 1; exacts [Subtype.ext hp, Subtype.ext hq]

/-- **Single-block Schur complement perturbation**: bounds the diagonal-supremum and `0`-Sobolev
matrix norm of the Schur-complement difference on `A_int` when enlarging the complement block from
`X_int` to `Y_int` (`X_int ⊆ Y_int`, `dist(A_int, Y_int \ X_int) ≥ R_sep`). -/
theorem schurComplement_single_block_diff_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {X_int Y_int A_int : Finset (Fin d → ℤ)} (hXY : X_int ⊆ Y_int)
    (hdisj : Disjoint Y_int A_int) (k : Fin d → ℝ) {R κ₁ κ₂ α₁ W_norm BX0 BXα BY0 R_sep : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (E ε : ℂ)
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hα₁ : 0 ≤ α₁) (hW0 : 0 ≤ W_norm) (hBX0 : 0 ≤ BX0) (hBXα : 0 ≤ BXα) (hBY0 : 0 ≤ BY0)
    (hR_sep : 0 < R_sep) (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {z : ℂ} (hz : z ∈ complexStrip R)
    (hX_inv : IsInvertibleOn (X_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hY_inv : IsInvertibleOn (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hBX0_bd : sobolevNorm 0 (greenOp (X_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BX0)
    (hBXα_bd : sobolevNorm α₁ (greenOp (X_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BXα)
    (hBY0_bd : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BY0)
    (hdist : ∀ i ∈ A_int, ∀ y ∈ Y_int \ X_int, R_sep ≤ ‖i - y‖) :
    let Y_big_r := Y_int.image (shiftToReal k); let Y_small_r := X_int.image (shiftToReal k)
    let A_r := A_int.image (shiftToReal k)
    let S_big := schurComplement (blockOpMat (Y_big_r ∪ A_r) v ω E ε (liftHopping φ) z)
    let S_small := schurComplement (blockOpMat (Y_small_r ∪ A_r) v ω E ε (liftHopping φ) z)
    let E_one := 300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 *
      (1 + 2 * ‖ε‖ * W_norm * BX0 + ‖ε‖ * W_norm * BXα)
    (∀ u, (rectMatDiagSup (S_big - S_small) u : ℝ) ≤ E_one) ∧
      matZeroNorm (S_big - S_small) ≤ (A_r.card : ℝ) ^ 2 * E_one := by
  intro Y_big_r Y_small_r A_r S_big S_small E_one
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hdisjX : Disjoint X_int A_int := Disjoint.mono_left hXY hdisj
  refine rectMatDiagSup_and_zeroNorm_le_of_entry (S_big - S_small) (by positivity) fun p q ↦ ?_
  let i := (shiftEquiv k A_int).symm p; let j := (shiftEquiv k A_int).symm q
  rw [← (shiftEquiv k A_int).apply_symm_apply p, ← (shiftEquiv k A_int).apply_symm_apply q,
    Matrix.sub_apply]
  dsimp only [S_big, S_small, Y_big_r, Y_small_r, A_r]
  rw [schurComplement_blockOpMat_shift_apply hdisj k hv ω E ε hφ hz hY_inv i j,
    schurComplement_blockOpMat_shift_apply hdisjX k hv ω E ε hφ hz hX_inv i j,
    sub_sub_sub_cancel_left, ← neg_sub, norm_neg]
  exact schur_resolvent_diff_row hXY ε _ E hα₁ hW0 hBX0 hBXα hBY0 hR_sep hper hv.continuousOn
    (by simpa [mem_complexStrip] using mem_complexStrip.mp hz)
    hφ hW0_bd hWα_bd hX_inv hY_inv hBX0_bd hBXα_bd hBY0_bd
    (Finset.disjoint_right.mp hdisj i.2) (Finset.disjoint_right.mp hdisj j.2) (hdist i.1 i.2)

/-- **Two-block direct-sum Schur complement perturbation**: bounds the diagonal-supremum and
`0`-Sobolev matrix norm between the Schur complement on `A_minus_int ∪ A_plus_int` inside `Y_int`
and the block-diagonal direct sum of local Schur complements inside `X_minus_int` and
`X_plus_int`. -/
theorem schurComplement_two_block_directSum_diff_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {X_minus_int X_plus_int Y_int A_minus_int A_plus_int : Finset (Fin d → ℤ)}
    (hX_minus : X_minus_int ⊆ Y_int) (hX_plus : X_plus_int ⊆ Y_int)
    (hdisj_YA : Disjoint Y_int (A_minus_int ∪ A_plus_int)) (k : Fin d → ℝ)
    (hdisj_A : Disjoint (A_minus_int.image (shiftToReal k)) (A_plus_int.image (shiftToReal k)))
    {R κ₁ κ₂ α₁ W_norm BX0 BXα BY0 R_sep : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (E ε : ℂ)
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤)
    (hα₁ : 0 ≤ α₁) (hW0 : 0 ≤ W_norm) (hBX0 : 0 ≤ BX0) (hBXα : 0 ≤ BXα) (hBY0 : 0 ≤ BY0)
    (hR_sep : 0 < R_sep) (hW0_bd : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hWα_bd : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {z : ℂ} (hz : z ∈ complexStrip R)
    (hXm_inv : IsInvertibleOn (X_minus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hXp_inv : IsInvertibleOn (X_plus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hY_inv : IsInvertibleOn (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hBXm0 : sobolevNorm 0 (greenOp (X_minus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BX0)
    (hBXmα : sobolevNorm α₁ (greenOp (X_minus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BXα)
    (hBXp0 : sobolevNorm 0 (greenOp (X_plus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BX0)
    (hBXpα : sobolevNorm α₁ (greenOp (X_plus_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BXα)
    (hBY0_bd : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal BY0)
    (hdist_m : ∀ i ∈ A_minus_int, ∀ y ∈ Y_int \ X_minus_int, R_sep ≤ ‖i - y‖)
    (hdist_p : ∀ i ∈ A_plus_int, ∀ y ∈ Y_int \ X_plus_int, R_sep ≤ ‖i - y‖)
    (hcross : ∀ u ∈ X_minus_int ∪ A_minus_int, ∀ w ∈ X_plus_int ∪ A_plus_int, R_sep ≤ ‖u - w‖) :
    let Y_r := Y_int.image (shiftToReal k); let Xm_r := X_minus_int.image (shiftToReal k)
    let Xp_r := X_plus_int.image (shiftToReal k); let Am_r := A_minus_int.image (shiftToReal k)
    let Ap_r := A_plus_int.image (shiftToReal k)
    let S_big := schurComplement (blockOpMat (Y_r ∪ (Am_r ∪ Ap_r)) v ω E ε (liftHopping φ) z)
    let S_minus := schurComplement (blockOpMat (Xm_r ∪ Am_r) v ω E ε (liftHopping φ) z)
    let S_plus := schurComplement (blockOpMat (Xp_r ∪ Ap_r) v ω E ε (liftHopping φ) z)
    let E_two := 300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) * ((1 + ‖ε‖ * W_norm * BX0) +
      (‖ε‖ * W_norm) * BY0 * (1 + 2 * ‖ε‖ * W_norm * BX0 + ‖ε‖ * W_norm * BXα))
    (∀ u, (rectMatDiagSup (S_big - unionFromBlocks hdisj_A S_minus 0 0 S_plus) u : ℝ) ≤ E_two) ∧
      matZeroNorm (S_big - unionFromBlocks hdisj_A S_minus 0 0 S_plus) ≤
        ((Am_r ∪ Ap_r).card : ℝ) ^ 2 * E_two := by
  intro Y_r Xm_r Xp_r Am_r Ap_r S_big S_minus S_plus E_two
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  let w := z - (realDotOmega k ω : ℂ)
  have hw : w ∈ complexStrip R := by simpa [w, mem_complexStrip] using mem_complexStrip.mp hz
  have h100_le_300 : 100 ^ α₁ ≤ (300 : ℝ) ^ α₁ := Real.rpow_le_rpow (by norm_num) (by norm_num) hα₁
  let E_diag := 300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) ^ 2 * BY0 *
    (1 + 2 * ‖ε‖ * W_norm * BX0 + ‖ε‖ * W_norm * BXα)
  let E_cr := 100 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) * (1 + ‖ε‖ * W_norm * BX0)
  have hEd_le : E_diag ≤ E_two := by
    have hnn : 0 ≤ 300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) * (1 + ‖ε‖ * W_norm * BX0) := by
      positivity
    dsimp only [E_diag, E_two]; linarith
  have hEcr_add_le : E_cr + E_diag ≤ E_two := by
    have hcr_le : E_cr ≤ 300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W_norm) * (1 + ‖ε‖ * W_norm * BX0) := by
      dsimp only [E_cr]; gcongr
    dsimp only [E_diag, E_two]; linarith
  have hAmAp_eq : (A_minus_int ∪ A_plus_int).image (shiftToReal k) = Am_r ∪ Ap_r :=
    Finset.image_union _ _
  have hdiag_m := schurComplement_single_block_diff_le hX_minus
    (Disjoint.mono_right Finset.subset_union_left hdisj_YA) k hv ω E ε hφ hα₁ hW0 hBX0 hBXα
    hBY0 hR_sep hW0_bd hWα_bd hz hXm_inv hY_inv hBXm0 hBXmα hBY0_bd hdist_m
  have hdiag_p := schurComplement_single_block_diff_le hX_plus
    (Disjoint.mono_right Finset.subset_union_right hdisj_YA) k hv ω E ε hφ hα₁ hW0 hBX0 hBXα
    hBY0 hR_sep hW0_bd hWα_bd hz hXp_inv hY_inv hBXp0 hBXpα hBY0_bd hdist_p
  have hoff_bd (X_sub A_src A_dst : Finset (Fin d → ℤ)) (hX_sub : X_sub ⊆ Y_int)
      (hX_inv : IsInvertibleOn (X_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E))
      (hBX0_s : sobolevNorm 0 (greenOp (X_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
        ENNReal.ofReal BX0)
      (hBXα_s : sobolevNorm α₁ (greenOp (X_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
        ENNReal.ofReal BXα)
      (hdist_s : ∀ i ∈ A_src, ∀ y ∈ Y_int \ X_sub, R_sep ≤ ‖i - y‖)
      (hcr_s : ∀ u ∈ X_sub ∪ A_src, ∀ v' ∈ A_dst, R_sep ≤ ‖u - v'‖)
      (i j : Fin d → ℤ) (hiA : i ∈ A_src) (hjA : j ∈ A_dst) (hiY : i ∉ Y_int) (hjY : j ∉ Y_int) :
      ‖opEntry (shiftedOp v ω φ ε w E) i j -
        ∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry (shiftedOp v ω φ ε w E) i m *
          opEntry (greenOp (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
          opEntry (shiftedOp v ω φ ε w E) n j‖ ≤ E_two := by
    let SX := ∑ m ∈ X_sub, ∑ n ∈ X_sub, opEntry (shiftedOp v ω φ ε w E) i m *
      opEntry (greenOp (X_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
      opEntry (shiftedOp v ω φ ε w E) n j
    let SY := ∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry (shiftedOp v ω φ ε w E) i m *
      opEntry (greenOp (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
      opEntry (shiftedOp v ω φ ε w E) n j
    change ‖opEntry (shiftedOp v ω φ ε w E) i j - SY‖ ≤ E_two
    rw [show opEntry (shiftedOp v ω φ ε w E) i j - SY =
      (opEntry (shiftedOp v ω φ ε w E) i j - SX) - (SY - SX) by ring]
    have hij_ne : i ≠ j := fun h ↦ by
      have h0 := hcr_s i (Finset.mem_union_right _ hiA) j hjA
      rw [h, sub_self, norm_zero] at h0; linarith
    have hcr := schur_cross_entry_le X_sub ε w E hα₁ hW0 hBX0 hR_sep hper hv.continuousOn
      hw hφ hW0_bd hWα_bd hBX0_s (fun h ↦ hiY (hX_sub h)) hij_ne fun n hn ↦ by
        rcases Finset.mem_insert.mp hn with rfl | hnX
        · exact hcr_s n (Finset.mem_union_right _ hiA) j hjA
        · exact hcr_s n (Finset.mem_union_left _ hnX) j hjA
    have hrd := schur_resolvent_diff_row hX_sub ε w E hα₁ hW0 hBX0 hBXα hBY0 hR_sep hper
      hv.continuousOn hw hφ hW0_bd hWα_bd hX_inv hY_inv hBX0_s hBXα_s hBY0_bd hiY hjY
      (hdist_s i hiA)
    exact (norm_sub_le _ _).trans ((add_le_add hcr hrd).trans hEcr_add_le)
  refine rectMatDiagSup_and_zeroNorm_le_of_entry _ (by positivity) fun p q ↦ ?_
  have hp_mem : p.1 ∈ (A_minus_int ∪ A_plus_int).image (shiftToReal k) := hAmAp_eq.symm ▸ p.2
  have hq_mem : q.1 ∈ (A_minus_int ∪ A_plus_int).image (shiftToReal k) := hAmAp_eq.symm ▸ q.2
  let ip := (shiftEquiv k (A_minus_int ∪ A_plus_int)).symm ⟨p.1, hp_mem⟩
  let jq := (shiftEquiv k (A_minus_int ∪ A_plus_int)).symm ⟨q.1, hq_mem⟩
  have hip_eq : (shiftEquiv k (A_minus_int ∪ A_plus_int) ip).1 = p.1 :=
    congrArg Subtype.val ((shiftEquiv k _).apply_symm_apply ⟨p.1, hp_mem⟩)
  have hjq_eq : (shiftEquiv k (A_minus_int ∪ A_plus_int) jq).1 = q.1 :=
    congrArg Subtype.val ((shiftEquiv k _).apply_symm_apply ⟨q.1, hq_mem⟩)
  have hip_val : shiftToReal k ip.1 = p.1 := (shiftEquiv_apply_val k _ ip).symm.trans hip_eq
  have hjq_val : shiftToReal k jq.1 = q.1 := (shiftEquiv_apply_val k _ jq).symm.trans hjq_eq
  have hip_notY : ip.1 ∉ Y_int := Finset.disjoint_right.mp hdisj_YA ip.2
  have hjq_notY : jq.1 ∉ Y_int := Finset.disjoint_right.mp hdisj_YA jq.2
  have hS_big_pq : S_big p q = opEntry (shiftedOp v ω φ ε w E) ip.1 jq.1 -
      ∑ m ∈ Y_int, ∑ n ∈ Y_int, opEntry (shiftedOp v ω φ ε w E) ip.1 m *
        opEntry (greenOp (Y_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) m n *
        opEntry (shiftedOp v ω φ ε w E) n jq.1 :=
    (schurComplement_congr_right Y_r (Am_r ∪ Ap_r) _ hAmAp_eq.symm v ω E ε (liftHopping φ) z p q
      (shiftEquiv k _ ip) (shiftEquiv k _ jq) hip_eq.symm hjq_eq.symm).trans
      (schurComplement_blockOpMat_shift_apply hdisj_YA k hv ω E ε hφ hz hY_inv ip jq)
  rcases Finset.mem_union.mp ip.2 with hipm | hipp <;>
    rcases Finset.mem_union.mp jq.2 with hjqm | hjqp
  · let pm : Am_r := ⟨p.1, hip_val ▸ Finset.mem_image_of_mem _ hipm⟩
    let qm : Am_r := ⟨q.1, hjq_val ▸ Finset.mem_image_of_mem _ hjqm⟩
    have hp' : p = (unionEquivSum hdisj_A).symm (Sum.inl pm) := by ext; simp [pm]
    have hq' : q = (unionEquivSum hdisj_A).symm (Sum.inl qm) := by ext; simp [qm]
    have hdir : unionFromBlocks hdisj_A S_minus 0 0 S_plus p q = S_minus pm qm := by
      rw [hp', hq', unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj_A).apply_symm_apply, (unionEquivSum hdisj_A).apply_symm_apply]; rfl
    have hbig_m : S_big p q =
        schurComplement (blockOpMat (Y_r ∪ Am_r) v ω E ε (liftHopping φ) z) pm qm :=
      hS_big_pq.trans <| (schurComplement_blockOpMat_shift_apply
        (Disjoint.mono_right Finset.subset_union_left hdisj_YA) k hv ω E ε hφ hz hY_inv
        ⟨ip.1, hipm⟩ ⟨jq.1, hjqm⟩).symm.trans (congrArg₂ _
          (Subtype.ext ((shiftEquiv_apply_val k A_minus_int ⟨ip.1, hipm⟩).trans hip_val))
          (Subtype.ext ((shiftEquiv_apply_val k A_minus_int ⟨jq.1, hjqm⟩).trans hjq_val)))
    rw [Matrix.sub_apply, hbig_m, hdir, ← Matrix.sub_apply]
    exact ((NNReal.coe_le_coe.mpr (nnnorm_entry_le_rectMatDiagSup _ pm qm)).trans
      (hdiag_m.1 _)).trans hEd_le
  · have hp' : p = (unionEquivSum hdisj_A).symm
        (Sum.inl ⟨p.1, hip_val ▸ Finset.mem_image_of_mem _ hipm⟩) := by ext; simp
    have hq' : q = (unionEquivSum hdisj_A).symm
        (Sum.inr ⟨q.1, hjq_val ▸ Finset.mem_image_of_mem _ hjqp⟩) := by ext; simp
    rw [Matrix.sub_apply, hS_big_pq, show unionFromBlocks hdisj_A S_minus 0 0 S_plus p q = 0 by
      rw [hp', hq', unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj_A).apply_symm_apply, (unionEquivSum hdisj_A).apply_symm_apply]; simp,
      sub_zero]
    exact hoff_bd X_minus_int A_minus_int A_plus_int hX_minus hXm_inv hBXm0 hBXmα hdist_m
      (fun u hu v' hv' ↦ hcross u hu v' (Finset.mem_union_right _ hv'))
      ip.1 jq.1 hipm hjqp hip_notY hjq_notY
  · have hp' : p = (unionEquivSum hdisj_A).symm
        (Sum.inr ⟨p.1, hip_val ▸ Finset.mem_image_of_mem _ hipp⟩) := by ext; simp
    have hq' : q = (unionEquivSum hdisj_A).symm
        (Sum.inl ⟨q.1, hjq_val ▸ Finset.mem_image_of_mem _ hjqm⟩) := by ext; simp
    rw [Matrix.sub_apply, hS_big_pq, show unionFromBlocks hdisj_A S_minus 0 0 S_plus p q = 0 by
      rw [hp', hq', unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj_A).apply_symm_apply, (unionEquivSum hdisj_A).apply_symm_apply]; simp,
      sub_zero]
    exact hoff_bd X_plus_int A_plus_int A_minus_int hX_plus hXp_inv hBXp0 hBXpα hdist_p
      (fun u hu v' hv' ↦ norm_sub_rev u v' ▸ hcross v' (Finset.mem_union_right _ hv') u hu)
      ip.1 jq.1 hipp hjqm hip_notY hjq_notY
  · let pp : Ap_r := ⟨p.1, hip_val ▸ Finset.mem_image_of_mem _ hipp⟩
    let qp : Ap_r := ⟨q.1, hjq_val ▸ Finset.mem_image_of_mem _ hjqp⟩
    have hp' : p = (unionEquivSum hdisj_A).symm (Sum.inr pp) := by ext; simp [pp]
    have hq' : q = (unionEquivSum hdisj_A).symm (Sum.inr qp) := by ext; simp [qp]
    have hdir : unionFromBlocks hdisj_A S_minus 0 0 S_plus p q = S_plus pp qp := by
      rw [hp', hq', unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj_A).apply_symm_apply, (unionEquivSum hdisj_A).apply_symm_apply]; rfl
    have hbig_p : S_big p q =
        schurComplement (blockOpMat (Y_r ∪ Ap_r) v ω E ε (liftHopping φ) z) pp qp :=
      hS_big_pq.trans <| (schurComplement_blockOpMat_shift_apply
        (Disjoint.mono_right Finset.subset_union_right hdisj_YA) k hv ω E ε hφ hz hY_inv
        ⟨ip.1, hipp⟩ ⟨jq.1, hjqp⟩).symm.trans (congrArg₂ _
          (Subtype.ext ((shiftEquiv_apply_val k A_plus_int ⟨ip.1, hipp⟩).trans hip_val))
          (Subtype.ext ((shiftEquiv_apply_val k A_plus_int ⟨jq.1, hjqp⟩).trans hjq_val)))
    rw [Matrix.sub_apply, hbig_p, hdir, ← Matrix.sub_apply]
    exact ((NNReal.coe_le_coe.mpr (nnnorm_entry_le_rectMatDiagSup _ pp qp)).trans
      (hdiag_p.1 _)).trans hEd_le

end SchurComparison

end Papers.arxiv_2408_01913
