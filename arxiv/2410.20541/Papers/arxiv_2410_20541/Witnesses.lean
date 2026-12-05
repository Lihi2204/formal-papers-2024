module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20541.ControllabilityStabilizability
public import Papers.arxiv_2410_20541.SystemIdAndStability

/-!
# Non-Degenerate Joint Witnesses and Errata Counterexamples

This module provides:
1. **Non-degenerate `r = 2` joint non-vacuity witnesses** on genuine third-order tensors
   `TubalTensor.Tensor3 ℝ n lh 2` (`r = 2` nontrivial circular mode-3 coupling):
   - `autonomous_r2_joint_nonvacuity`: a `2 × 2 × 2` autonomous TPDS jointly satisfying
     `IsDataConsistentAutonomous`, `IsInformativeForSystemIdentification`, and
     `IsInformativeForStability`, accompanied by explicit `TEigenDecomp` and `RealTSVD` witnesses.
   - `controlled_r2_joint_nonvacuity`: a `2 × 3 × 2` controlled TPDS (`n = 2, m = 1, lh = 3, r = 2`)
     jointly satisfying `IsDataConsistentControlled`, `IsInformativeForControllability`, and
     `IsInformativeForStabilizability`.
2. **Compiling genuine-carrier counterexamples** for `README.md#formalization-notes`:
   - `erratum_missing_data_consistency_counterexample`: without `IsDataConsistentAutonomous`,
     `IsInformativeForStability` holds vacuously while `(bcirc X₀).rank < n * r`.
   - `erratum_partial_nonzero_singular_tuple_counterexample`: a Fourier singular tuple containing
     one nonzero entry and one zero entry fails `IsInformativeForSystemIdentification`.
   - `erratum_marginal_stability_counterexample`: eigenvalues on the unit circle (`‖μ‖ ≤ 1`)
     satisfy `IsMarginalStableTPDS` but fail strict Schur stability `IsInformativeForStability`.
   - `erratum_coro_con2_missing_unit_circle_bound_counterexample`: data informative for
     stabilizability fail the Corollary 6 rank equality at `lam = 1/2` when
     `1 ≤ ‖lam‖` is omitted.

## Main declarations

- `Papers.arxiv_2410_20541.autonomous_r2_joint_nonvacuity`,
  `Papers.arxiv_2410_20541.controlled_r2_joint_nonvacuity`.
- `Papers.arxiv_2410_20541.erratum_missing_data_consistency_counterexample`,
  `Papers.arxiv_2410_20541.erratum_partial_nonzero_singular_tuple_counterexample`,
  `Papers.arxiv_2410_20541.erratum_marginal_stability_counterexample`,
  `Papers.arxiv_2410_20541.erratum_coro_con2_missing_unit_circle_bound_counterexample`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- Propositions 1–3 and
  Corollaries 1–6.

## Formalization Notes

Constructive witnesses verifying each item documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_20541

open TubalTensor

section Helpers

private lemma dftMatrix_apply (m : ℕ) (i j : Fin m) :
    dftMatrix m i j = Complex.exp (-2 * Real.pi * Complex.I * (i : ℕ) * (j : ℕ) / m) := rfl

private lemma tProd_apply {R : Type*} [Semiring R] {n m h r : ℕ} [NeZero r]
    (A : Tensor3 R n m r) (B : Tensor3 R m h r) (i : Fin n) (j : Fin h) (k : Fin r) :
    tProd A B i j k = ∑ s : Fin r, ∑ p : Fin m, A i p (k - s) * B p j s := by
  rw [tProd_eq_fold_bcirc_mul_unfold, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bcirc_apply, unfold_apply]

private lemma tEye_apply (R : Type*) [Zero R] [One R] {m r : ℕ}
    (i j : Fin m) (k : Fin r) :
    (tEye R m : Tensor3 R m m r) i j k = if i = j ∧ (k : ℕ) = 0 then 1 else 0 := rfl

/-- Evaluate `fourierSlice T k i j` for `r = 2` directly as `T i j 0 + (-1)^(k*1) * T i j 1`. -/
private lemma fourierSlice_fin2_apply {n m : ℕ} (T : Tensor3 ℝ n m 2)
    (k : Fin 2) (i : Fin n) (j : Fin m) :
    fourierSlice T k i j =
      (T i j 0 : ℂ) + (if k = 0 then 1 else -1) * (T i j 1 : ℂ) := by
  rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
    mode3Prod_apply, Fin.sum_univ_two]
  simp only [ofRealTensor_apply, dftMatrix_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Nat.mod_succ, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one]
  fin_cases k
  · simp
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I / (2 : ℕ)) = -1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = -(Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]; ring

/-- Evaluate `fourierSlice T 0 i j` for `r = 1` directly as `(T i j 0 : ℂ)`. -/
private lemma fourierSlice_fin1_apply {n m : ℕ} (T : Tensor3 ℝ n m 1)
    (i : Fin n) (j : Fin m) :
    fourierSlice T 0 i j = (T i j 0 : ℂ) := by
  rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
    mode3Prod_apply, Fin.sum_univ_one]
  simp [ofRealTensor_apply, dftMatrix_apply]

/-- Any `1 × 1` complex matrix `(fun _ _ ↦ z)` with `z ≠ 0` has rank `1`. -/
private lemma rank_matrix_fin1_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Matrix.rank (fun (_ _ : Fin 1) ↦ z) = 1 := by
  let M : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ z
  have hle : M.rank ≤ 1 := by simpa using M.rank_le_card_height
  have hne : M.rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range (Matrix.mulVecLin M) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hv : M.mulVec 1 = 0 := by
      have hm : M.mulVec 1 ∈ LinearMap.range (Matrix.mulVecLin M) := ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm
      exact hm
    have h00 : z = 0 := by simpa [M, Matrix.mulVec, dotProduct] using congrFun hv 0
    exact hz h00
  change M.rank = 1
  omega

/-- Any `2 × 2` diagonal complex matrix `Matrix.diagonal d` with nonzero entries has rank `2`. -/
private lemma rank_diagonal_fin2_of_ne_zero {d : Fin 2 → ℂ} (hd0 : d 0 ≠ 0) (hd1 : d 1 ≠ 0) :
    (Matrix.diagonal d).rank = 2 := by
  have hinj : Function.Injective (Matrix.diagonal d).mulVec := by
    intro v w hvw
    ext i
    have hi := congrFun hvw i
    simp only [Matrix.mulVec_diagonal] at hi
    fin_cases i
    · exact mul_left_cancel₀ hd0 hi
    · exact mul_left_cancel₀ hd1 hi
  have hker0 : Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Matrix.diagonal d))) = 0 := by
    rw [LinearMap.ker_eq_bot_of_injective hinj, finrank_bot]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.diagonal d))
  simpa [hker0, Matrix.rank] using hrk

/-- Any `2 × 3` complex matrix whose second and third columns are `![1, -lam]` and `![0, b]`
with `b ≠ 0` has rank `2`. -/
private lemma rank_fin2_fin3_pencil {a b lam : ℂ} (hb : b ≠ 0) :
    Matrix.rank (![![a, 1, 0], ![0, -lam, b]] : Matrix (Fin 2) (Fin 3) ℂ) = 2 := by
  let M : Matrix (Fin 2) (Fin 3) ℂ := ![![a, 1, 0], ![0, -lam, b]]
  have hM01 : M 0 1 = 1 := rfl
  have hM11 : M 1 1 = -lam := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM12 : M 1 2 = b := rfl
  have hinj : Function.Injective (Matrix.transpose M).mulVec := by
    intro w₁ w₂ hw
    have h1 := congrFun hw 1
    have h2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      hM01, hM11, hM02, hM12] at h1 h2
    have hw1 : w₁ 1 = w₂ 1 := mul_right_cancel₀ hb (by linear_combination h2)
    have hw0 : w₁ 0 = w₂ 0 := by linear_combination h1 + lam * hw1
    ext i; fin_cases i <;> assumption
  have hker0 : Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Matrix.transpose M))) = 0 := by
    rw [LinearMap.ker_eq_bot_of_injective hinj, finrank_bot]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.transpose M))
  simp only [hker0, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
  change (Matrix.transpose M).rank = 2 at hrk
  rw [Matrix.rank_transpose] at hrk
  exact hrk

/-- Any spectral value of a `2 × 2` diagonal complex matrix equals one of its diagonal entries. -/
private lemma mem_spectrum_diagonal_fin2 {d₀ d₁ μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (Matrix.diagonal ![d₀, d₁])) :
    μ = d₀ ∨ μ = d₁ := by
  by_contra hne
  push Not at hne
  rw [spectrum.mem_iff] at hμ
  apply hμ
  refine IsUnit.of_mul_eq_one (Matrix.diagonal ![(μ - d₀)⁻¹, (μ - d₁)⁻¹]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one,
      mul_inv_cancel₀ (sub_ne_zero.mpr hne.1), mul_inv_cancel₀ (sub_ne_zero.mpr hne.2)]

end Helpers

/-! ### 1. Non-Degenerate `r = 2` Joint Non-Vacuity Witnesses -/

section JointNonVacuity

/-- Non-degenerate `2 × 2 × 2` autonomous transition tensor with distinct nonzero frontal
slices `diag(1/2, 1/4)` at `k = 0` and `diag(1/4, 0)` at `k = 1`. -/
noncomputable def witnessAutonomousA : Tensor3 ℝ 2 2 2 :=
  fun i j k ↦
    if i = j then
      if k = 0 then (if i = 0 then 1 / 2 else 1 / 4)
      else (if i = 0 then 1 / 4 else 0)
    else 0

/-- Non-degenerate `2 × 2 × 2` autonomous state data tensor `X₀` with distinct nonzero frontal
slices `diag(2, 3)` at `k = 0` and `diag(1, 1)` at `k = 1`. -/
def witnessAutonomousX₀ : Tensor3 ℝ 2 2 2 :=
  fun i j k ↦
    if i = j then
      if k = 0 then (if i = 0 then 2 else 3) else 1
    else 0

/-- Next-step autonomous state data tensor `X₁ = witnessAutonomousA ⋆ witnessAutonomousX₀`. -/
noncomputable def witnessAutonomousX₁ : Tensor3 ℝ 2 2 2 :=
  tProd witnessAutonomousA witnessAutonomousX₀

private lemma fourierSlice_witnessAutonomousA_zero :
    fourierSlice witnessAutonomousA 0 = Matrix.diagonal ![3 / 4, 1 / 4] := by
  ext i j
  rw [fourierSlice_fin2_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessAutonomousA]; norm_num

private lemma fourierSlice_witnessAutonomousA_one :
    fourierSlice witnessAutonomousA 1 = Matrix.diagonal ![1 / 4, 1 / 4] := by
  ext i j
  rw [fourierSlice_fin2_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessAutonomousA]; norm_num

private lemma fourierSlice_witnessAutonomousX₀_zero :
    fourierSlice witnessAutonomousX₀ 0 = Matrix.diagonal ![3, 4] := by
  ext i j
  rw [fourierSlice_fin2_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessAutonomousX₀] <;> norm_num

private lemma fourierSlice_witnessAutonomousX₀_one :
    fourierSlice witnessAutonomousX₀ 1 = Matrix.diagonal ![1, 2] := by
  ext i j
  rw [fourierSlice_fin2_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessAutonomousX₀] <;> norm_num

/-- **Joint non-vacuity witness for autonomous TPDSs (`n = 2, lh = 2, r = 2`)**:
The non-degenerate `2 × 2 × 2` data `(witnessAutonomousX₀, witnessAutonomousX₁)` with distinct
nonzero frontal slices simultaneously satisfies:
1. `IsDataConsistentAutonomous`,
2. `IsInformativeForSystemIdentification`,
3. `IsInformativeForStability`,
4. non-trivial `TEigenDecomp 2 2 witnessAutonomousA` and `RealTSVD 2 2 2 witnessAutonomousX₀`. -/
theorem autonomous_r2_joint_nonvacuity :
    IsDataConsistentAutonomous witnessAutonomousX₀ witnessAutonomousX₁ ∧
      IsInformativeForSystemIdentification witnessAutonomousX₀ witnessAutonomousX₁ ∧
      IsInformativeForStability witnessAutonomousX₀ witnessAutonomousX₁ ∧
      Nonempty (TEigenDecomp 2 2 witnessAutonomousA) ∧
      Nonempty (RealTSVD 2 2 2 witnessAutonomousX₀) := by
  have hcons : IsDataConsistentAutonomous witnessAutonomousX₀ witnessAutonomousX₁ :=
    ⟨witnessAutonomousA, rfl⟩
  have hrank_sum :
      ∑ k : Fin 2, (fourierSlice witnessAutonomousX₀ k).rank = 2 * 2 := by
    rw [Fin.sum_univ_two, fourierSlice_witnessAutonomousX₀_zero,
      fourierSlice_witnessAutonomousX₀_one]
    rw [rank_diagonal_fin2_of_ne_zero (by norm_num) (by norm_num),
      rank_diagonal_fin2_of_ne_zero (by norm_num) (by norm_num)]
  have hid : IsInformativeForSystemIdentification witnessAutonomousX₀ witnessAutonomousX₁ :=
    (corollary_2_systemIdentification_fourierRank hcons).mpr hrank_sum
  have hstab : IsInformativeForStability witnessAutonomousX₀ witnessAutonomousX₁ := by
    rw [corollary_4_stability_fourierSlices hcons]
    refine ⟨hrank_sum, fun X₀_dag hdag k μ hμ ↦ ?_⟩
    have heq : tProd witnessAutonomousX₁ X₀_dag = witnessAutonomousA := by
      rw [witnessAutonomousX₁, tProd_assoc, hdag, tProd_tEye]
    rw [heq] at hμ
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at hμ
    · rw [fourierSlice_witnessAutonomousA_zero] at hμ
      rcases mem_spectrum_diagonal_fin2 hμ with rfl | rfl <;> norm_num
    · rw [fourierSlice_witnessAutonomousA_one] at hμ
      rcases mem_spectrum_diagonal_fin2 hμ with rfl | rfl <;> norm_num
  have hIt : tTranspose (tEye ℝ 2 : Tensor3 ℝ 2 2 2) = tEye ℝ 2 := by
    apply bcirc_injective
    simp
  have heig : TEigenDecomp 2 2 witnessAutonomousA :=
    { U := tEye ℝ 2
      uInv := tEye ℝ 2
      D := witnessAutonomousA
      isTInverse_U := ⟨tProd_tEye _, tEye_tProd _⟩
      fdiag_D := fun i j _ hij ↦ by simp [witnessAutonomousA, Fin.ext_iff, hij]
      eq_tProd := by rw [tProd_tEye, tEye_tProd] }
  have htsvd : RealTSVD 2 2 2 witnessAutonomousX₀ :=
    { U := tEye ℝ 2
      S := witnessAutonomousX₀
      V := tEye ℝ 2
      orth_U := ⟨by rw [hIt, tProd_tEye], by rw [hIt, tProd_tEye]⟩
      orth_V := ⟨by rw [hIt, tProd_tEye], by rw [hIt, tProd_tEye]⟩
      fdiag_S := fun i j _ hij ↦ by simp [witnessAutonomousX₀, Fin.ext_iff, hij]
      eq_tProd := by rw [hIt, tProd_tEye, tEye_tProd]
      fourier_diag_re := fun j k ↦ by
        change 0 ≤ (fourierSlice witnessAutonomousX₀ k j j).re
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [fourierSlice_witnessAutonomousX₀_zero]; fin_cases j <;> simp
        · rw [fourierSlice_witnessAutonomousX₀_one]; fin_cases j <;> simp }
  exact ⟨hcons, hid, hstab, ⟨heig⟩, ⟨htsvd⟩⟩

/-- Non-degenerate `2 × 2 × 2` controlled state-transition tensor `A_ctrl` with nonzero Jordan
coupling at slice `0` and diagonal coupling at slice `1`. -/
noncomputable def witnessControlledA : Tensor3 ℝ 2 2 2 :=
  fun i j k ↦
    if k = 0 then (if i = 0 ∧ j = 1 then 1 else 0)
    else (if i = 0 ∧ j = 0 then 1 / 4 else 0)

/-- Non-degenerate `2 × 1 × 2` controlled input tensor `B_ctrl` with distinct nonzero entries
`1` at slice `0` and `1/2` at slice `1`. -/
noncomputable def witnessControlledB : Tensor3 ℝ 2 1 2 :=
  fun i _ k ↦
    if i = 1 then (if k = 0 then 1 else 1 / 2) else 0

/-- State data tensor `X₀_ctrl : Tensor3 ℝ 2 3 2` placing `[I₂ | 0]` at frontal slice `0`. -/
def witnessControlledX₀ : Tensor3 ℝ 2 3 2 :=
  fun i j k ↦ if k = 0 ∧ (i : ℕ) = (j : ℕ) then 1 else 0

/-- Input data tensor `U₀_ctrl : Tensor3 ℝ 1 3 2` placing `[0, 0, 1]` at frontal slice `0`. -/
def witnessControlledU₀ : Tensor3 ℝ 1 3 2 :=
  fun _ j k ↦ if k = 0 ∧ (j : ℕ) = 2 then 1 else 0

/-- Next-step controlled state data tensor
`X₁_ctrl = witnessControlledA ⋆ witnessControlledX₀ + witnessControlledB ⋆ witnessControlledU₀`. -/
noncomputable def witnessControlledX₁ : Tensor3 ℝ 2 3 2 :=
  tProd witnessControlledA witnessControlledX₀ + tProd witnessControlledB witnessControlledU₀

private lemma fourierSlice_witnessControlled_pencil_zero (lam : ℂ) :
    fourierSlice witnessControlledX₁ 0 - lam • fourierSlice witnessControlledX₀ 0 =
      ![![1 / 4 - lam, 1, 0], ![0, -lam, 3 / 2]] := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fourierSlice_fin2_apply, fourierSlice_fin2_apply]
  simp only [witnessControlledX₁, Pi.add_apply, tProd_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;>
    simp [witnessControlledX₀, witnessControlledA, witnessControlledB, witnessControlledU₀]; ring

private lemma fourierSlice_witnessControlled_pencil_one (lam : ℂ) :
    fourierSlice witnessControlledX₁ 1 - lam • fourierSlice witnessControlledX₀ 1 =
      ![![-(1 / 4) - lam, 1, 0], ![0, -lam, 1 / 2]] := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fourierSlice_fin2_apply, fourierSlice_fin2_apply]
  simp only [witnessControlledX₁, Pi.add_apply, tProd_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;>
    simp [witnessControlledX₀, witnessControlledA, witnessControlledB, witnessControlledU₀]; ring

/-- **Joint non-vacuity witness for controlled TPDSs (`n = 2, m = 1, lh = 3, r = 2`)**:
The non-degenerate third-order dataset `(witnessControlledU₀, witnessControlledX₀,
witnessControlledX₁)` simultaneously satisfies:
1. `IsDataConsistentControlled`,
2. `IsInformativeForControllability`,
3. `IsInformativeForStabilizability`. -/
theorem controlled_r2_joint_nonvacuity :
    IsDataConsistentControlled witnessControlledU₀ witnessControlledX₀ witnessControlledX₁ ∧
      IsInformativeForControllability witnessControlledU₀ witnessControlledX₀
        witnessControlledX₁ ∧
      IsInformativeForStabilizability witnessControlledU₀ witnessControlledX₀
        witnessControlledX₁ := by
  have hcons :
      IsDataConsistentControlled witnessControlledU₀ witnessControlledX₀ witnessControlledX₁ :=
    ⟨witnessControlledA, witnessControlledB, rfl⟩
  have hrank : ∀ lam : ℂ,
      ∑ k : Fin 2,
        (fourierSlice witnessControlledX₁ k - lam • fourierSlice witnessControlledX₀ k).rank =
        2 * 2 := by
    intro lam
    rw [Fin.sum_univ_two, fourierSlice_witnessControlled_pencil_zero,
      fourierSlice_witnessControlled_pencil_one]
    rw [rank_fin2_fin3_pencil (b := 3 / 2) (by norm_num),
      rank_fin2_fin3_pencil (b := 1 / 2) (by norm_num)]
  have hctrl :
      IsInformativeForControllability witnessControlledU₀ witnessControlledX₀
        witnessControlledX₁ :=
    (corollary_5_controllability_fourierSlices hcons).mpr hrank
  have hstab :
      IsInformativeForStabilizability witnessControlledU₀ witnessControlledX₀
        witnessControlledX₁ :=
    (corollary_6_stabilizability_fourierSlices hcons).mpr fun lam _ ↦ hrank lam
  exact ⟨hcons, hctrl, hstab⟩

end JointNonVacuity

/-! ### 2. Compiling Genuine-Carrier Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample**: Without `IsDataConsistentAutonomous X₀ X₁`, taking `X₀ = 0` and
`X₁ = tEye ℝ 1` makes `IsInformativeForStability X₀ X₁` hold vacuously even though
`(bcirc X₀).rank = 0 ≠ 1 * 1`. -/
theorem erratum_missing_data_consistency_counterexample :
    ∃ (X₀ X₁ : Tensor3 ℝ 1 1 1),
      ¬ IsDataConsistentAutonomous X₀ X₁ ∧
      IsInformativeForStability X₀ X₁ ∧
      (bcirc X₀).rank ≠ 1 * 1 := by
  refine ⟨0, tEye ℝ 1, ?_, ?_, ?_⟩
  · rintro ⟨A, hA⟩
    have h0 := congrFun (congrFun (congrFun hA 0) 0) 0
    rw [tProd_apply, Fin.sum_univ_one] at h0
    simp [tEye_apply] at h0
  · intro A hA
    exfalso
    have h0 := congrFun (congrFun (congrFun hA 0) 0) 0
    rw [tProd_apply, Fin.sum_univ_one] at h0
    simp [tEye_apply] at h0
  · have hb0 : bcirc (0 : Tensor3 ℝ 1 1 1) = 0 := by ext p q; simp
    rw [hb0, Matrix.rank_zero]
    norm_num

/-- **Erratum 2 counterexample**: A `2 × 2 × 1` tensor `X₀ = diag(1, 0)` has a Fourier singular
tuple containing a nonzero entry (`fourierSingularValue X₀ 0 0 ≠ 0`), yet `(X₀, 0)` is NOT
informative for system identification (`∃! A, tProd A X₀ = 0` fails). -/
theorem erratum_partial_nonzero_singular_tuple_counterexample :
    ∃ (X₀ X₁ : Tensor3 ℝ 2 2 1),
      IsDataConsistentAutonomous X₀ X₁ ∧
      fourierSingularValue X₀ 0 0 ≠ 0 ∧
      ¬ IsInformativeForSystemIdentification X₀ X₁ := by
  let X₀ : Tensor3 ℝ 2 2 1 := fun i j _ ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨X₀, 0, ⟨0, by ext i j k; rw [tProd_apply]; simp⟩, ?_, ?_⟩
  · intro h0
    rw [fourierSingularValue_def, fourierComplexSingularValue_def] at h0
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range] at h0
    have hbot : LinearMap.range (Matrix.toEuclideanLin (fourierSlice X₀ 0)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv : Matrix.toEuclideanLin (fourierSlice X₀ 0) v = 0 := by
      have hm : Matrix.toEuclideanLin (fourierSlice X₀ 0) v ∈
          LinearMap.range (Matrix.toEuclideanLin (fourierSlice X₀ 0)) := ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm
      exact hm
    have h00 := congrFun (congrArg WithLp.ofLp hv) 0
    simp [v, Matrix.toEuclideanLin, fourierSlice_fin1_apply, X₀, Matrix.mulVec, dotProduct] at h00
  · rintro ⟨A, _, huniq⟩
    let A₁ : Tensor3 ℝ 2 2 1 := fun i j _ ↦ if i = 1 ∧ j = 1 then 1 else 0
    have hA₀ : tProd (0 : Tensor3 ℝ 2 2 1) X₀ = 0 := by
      ext i j k; rw [tProd_apply]; simp
    have hA₁ : tProd A₁ X₀ = 0 := by
      ext i j k
      rw [tProd_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A₁, X₀]
    have heq := (huniq 0 hA₀).trans (huniq A₁ hA₁).symm
    have h11 := congrFun (congrFun (congrFun heq 1) 1) 0
    simp [A₁] at h11

/-- **Erratum 3 counterexample**: `X₀ = X₁ = tEye ℝ 1` uniquely identifies `A = tEye ℝ 1`, which
is marginally stable (`IsMarginalStableTPDS`, eigenvalue modulus `‖1‖ ≤ 1`), yet fails strict
open-unit-disk Schur stability (`¬ IsInformativeForStability X₀ X₁`). -/
theorem erratum_marginal_stability_counterexample :
    ∃ (X₀ X₁ : Tensor3 ℝ 1 1 1),
      IsDataConsistentAutonomous X₀ X₁ ∧
      (∀ X₀_dag : Tensor3 ℝ 1 1 1,
        IsRightTInverse X₀ X₀_dag → IsMarginalStableTPDS (tProd X₁ X₀_dag)) ∧
      ¬ IsInformativeForStability X₀ X₁ := by
  refine ⟨tEye ℝ 1, tEye ℝ 1, ⟨tEye ℝ 1, tProd_tEye _⟩, ?_, ?_⟩
  · intro X₀_dag hdag
    rw [isRightTInverse_iff, tEye_tProd] at hdag
    rw [tEye_tProd, hdag]
    intro μ hμ
    rw [mem_spectrum_bcirc_iff_exists_fourierSlice] at hμ
    rcases hμ with ⟨k, hμk⟩
    fin_cases k; simp only [Fin.zero_eta] at hμk
    have hslice : fourierSlice (tEye ℝ 1 : Tensor3 ℝ 1 1 1) 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; rw [fourierSlice_fin1_apply]; simp [tEye_apply]
    rw [hslice, spectrum.one_eq, Set.mem_singleton_iff] at hμk
    simp [hμk]
  · intro hstab
    have h1 : IsStableTPDS (tEye ℝ 1 : Tensor3 ℝ 1 1 1) := hstab (tEye ℝ 1) (tProd_tEye _)
    rw [isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one] at h1
    have hslice : fourierSlice (tEye ℝ 1 : Tensor3 ℝ 1 1 1) 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; rw [fourierSlice_fin1_apply]; simp [tEye_apply]
    have hmem : (1 : ℂ) ∈ spectrum ℂ (fourierSlice (tEye ℝ 1 : Tensor3 ℝ 1 1 1) 0) := by
      rw [hslice, spectrum.one_eq]; exact Set.mem_singleton 1
    have hlt := h1 0 1 hmem
    simp at hlt

/-- **Erratum 4 counterexample**: For `n = m = lh = r = 1` with `U₀ = 0`, `X₀ = tEye ℝ 1`, and
`X₁ = (1/2) • tEye ℝ 1`, the data are informative for stabilizability (since the unique consistent
`A = (1/2) I` is already Schur stable), yet at `lam = 1/2` (outside `1 ≤ ‖lam‖` omitted in
Corollary 6 `\label{coro:con2}`) the Fourier slice rank is `0 ≠ 1 * 1`. -/
theorem erratum_coro_con2_missing_unit_circle_bound_counterexample :
    ∃ (U₀ X₀ X₁ : Tensor3 ℝ 1 1 1),
      IsDataConsistentControlled U₀ X₀ X₁ ∧
      IsInformativeForStabilizability U₀ X₀ X₁ ∧
      ∃ lam : ℂ, ∑ k : Fin 1, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank ≠ 1 * 1 := by
  let A₀ : Tensor3 ℝ 1 1 1 := fun _ _ _ ↦ 1 / 2
  let X₀ : Tensor3 ℝ 1 1 1 := tEye ℝ 1
  let X₁ : Tensor3 ℝ 1 1 1 := A₀
  have hdata : tProd A₀ X₀ + tProd (0 : Tensor3 ℝ 1 1 1) (0 : Tensor3 ℝ 1 1 1) = X₁ := by
    have hz : tProd (0 : Tensor3 ℝ 1 1 1) (0 : Tensor3 ℝ 1 1 1) = 0 := by
      ext i j k; rw [tProd_apply]; simp
    rw [hz, add_zero, tProd_tEye]
  refine ⟨0, X₀, X₁, ⟨A₀, 0, hdata⟩, ?_, 1 / 2, ?_⟩
  · rw [corollary_6_stabilizability_fourierSlices ⟨A₀, 0, hdata⟩]
    intro lam hlam
    rw [Fin.sum_univ_one]
    have hmat : fourierSlice X₁ 0 - lam • fourierSlice X₀ 0 =
        fun (_ _ : Fin 1) ↦ ((1 / 2 : ℂ) - lam) := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [fourierSlice_fin1_apply, fourierSlice_fin1_apply]
      simp [X₁, X₀, A₀, tEye_apply]
    rw [hmat]
    refine rank_matrix_fin1_of_ne_zero fun h0 ↦ ?_
    have hlam_eq : lam = 1 / 2 := sub_eq_zero.mp h0 |>.symm
    rw [hlam_eq] at hlam
    norm_num at hlam
  · rw [Fin.sum_univ_one]
    have hmat : fourierSlice X₁ 0 - ((1 / 2 : ℂ)) • fourierSlice X₀ 0 = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      rw [fourierSlice_fin1_apply, fourierSlice_fin1_apply]
      simp [X₁, X₀, A₀, tEye_apply]
    rw [hmat, Matrix.rank_zero]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2410_20541
