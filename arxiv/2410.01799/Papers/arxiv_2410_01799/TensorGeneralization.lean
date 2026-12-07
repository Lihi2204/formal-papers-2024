module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2410_01799.MatrixAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Tensor Signed Cut Norms and Algorithms 12–14 (Section 5)

This module formalizes Section 5 of Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`), generalizing signed cut norms
and Algorithms 4–6 from matrices to arbitrary-order tensors `a ∈ ℝ^{⊗ n}`.

## Main definitions and results

- `RgbShape`, `RgbScalarsDecomp`, `rgbSignsToRgbScalars`, `rgbScalars_optimal_le_rgbSigns`:
  Section 5 comparison of RGB-signs (`∑ c_j s_j ⊗ t_j ⊗ k_j`) and RGB-scalars
  (`∑ s_j ⊗ t_j ⊗ c_j`) approximations for `m × n × 3` image tensors.
- `rankOneSignTensor_tightFrame`, `span_rankOneSignTensor_eq_top`: `σ(n)` is a
  `2^{∑ n_i}`-element tight frame spanning `ℝ^{⊗ n}` (Section 5.1).
- `tensorSignedCutNorm_nonneg`, `norm_le_tensorSignedCutNorm`, `tensorSignedCutNorm_eq_zero_iff`,
  `tensorSignedCutNorm_le_sqrt_prod_mul_norm`, `tensorSignedCutNorm_add_le`,
  `tensorSignedCutNorm_smul`, `tensorSignedCutNorm_order_zero_neg`: norm properties, sharp
  bounds, and the order-0 boundary case.
- `matrixTensorEquiv`, `tensorSignedCutNorm_fin2_eq_matrix`: order-2 isometric bridge back to
  matrix signed cut norms.
- `tensorSignedCutNorm_eq_axialCut`: equivalence of `TensorSgnCut(a)` and `AxialCut_i(a)` for
  every mode `i` (Section 5.1).
- `axialGreedySweep`, `axialGreedyIter`, `axialGreedyStopTime`, `axialGreedyCut`: Algorithm 12
  with monotonicity, finite termination, `axialGreedyCut_last_mode_optimal`,
  `axialGreedyCut_prev_mode0_and_last_optimal`,
  `axialGreedyCut_output_multi_axial_optimal_of_nonzero`, and specialization to Algorithm 4 at
  order 2.
- `tensorGreedyStep`, `tensorGreedyResidual`, `tensorGreedyDecomp`: Algorithm 13 with
  orthogonality, Pythagorean decay, telescoping formula, and exponential convergence
  (Section 5.2).
- `tensorGram`, `tensorRhs`: Algorithm 14 with orthogonal residual characterization, normal
  equations, existence, monotonicity, and equivalence with Algorithm 13 on single-variable
  updates and pairwise-orthogonal sign tensors (Section 5.3).
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 5: RGB-Signs vs. RGB-Scalars Image Tensor Approximations -/

/-- Embed any width-`w` RGB-signs decomposition `∑ j, c_j · s_j ⊗ t_j ⊗ k_j` into an
RGB-scalars decomposition of the same width `w` by setting `c_j^{\mathrm{rgb}} = c_j · k_j`
(Section 5). -/
def rgbSignsToRgbScalars {m n w : ℕ} (D : TensorSignedCutDecomp (RgbShape m n) w) :
    RgbScalarsDecomp m n w where
  leftSigns j := D.factors j 0
  rightSigns j := D.factors j 1
  channelCoeffs j r := D.coeffs j * signBitToReal (D.factors j 2 r)

/-- Every RGB-signs decomposition represents the exact same `m × n × 3` tensor as its embedded
RGB-scalars decomposition. -/
theorem rgbSignsToRgbScalars_approxTensor {m n w : ℕ}
    (D : TensorSignedCutDecomp (RgbShape m n) w) :
    (rgbSignsToRgbScalars D).approxTensor = D.approxTensor := by
  ext α
  rw [RgbScalarsDecomp.approxTensor_apply, TensorSignedCutDecomp.approxTensor_eq_sum]
  change (∑ j : Fin w,
      signBitToReal (D.factors j 0 (α 0)) *
        signBitToReal (D.factors j 1 (α 1)) *
        (D.coeffs j * signBitToReal (D.factors j 2 (α 2)))) =
    (∑ j : Fin w, D.coeffs j • rankOneSignTensor (D.factors j)).ofLp α
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    rankOneSignTensor_apply, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Consequently, width-`w` RGB-scalars decompositions can always match or beat any width-`w`
RGB-signs approximation in `L²` error (Section 5). -/
theorem rgbScalars_optimal_le_rgbSigns {m n w : ℕ} (a : Tensor (RgbShape m n))
    (D : TensorSignedCutDecomp (RgbShape m n) w) :
    ∃ D' : RgbScalarsDecomp m n w, ‖a - D'.approxTensor‖ ≤ ‖D.residual a‖ :=
  ⟨rgbSignsToRgbScalars D, by
    rw [rgbSignsToRgbScalars_approxTensor, TensorSignedCutDecomp.residual_eq_sub]⟩

/-! ### Section 5.1: Tight Frame, Spanning, and Tensor Signed Cut Norm -/

/-- Tight-frame (Parseval) identity for the `2^{∑ n_i}`-element sign-tensor family `σ(n)`:
`∑_{s ∈ σ(n)} ⟨s, a⟩² = 2^{∑ n_i} · ‖a‖₂²` (Section 5.1). -/
theorem rankOneSignTensor_tightFrame {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) :
    ∑ s : SignTensorFactors n, ⟪rankOneSignTensor s, a⟫ ^ 2 =
      (2 : ℝ) ^ (∑ i : Fin k, n i) * ‖a‖ ^ 2 := by
  have hexpand : ∀ s : SignTensorFactors n,
      ⟪rankOneSignTensor s, a⟫ ^ 2 =
        ∑ α : TensorIndex n, ∑ β : TensorIndex n,
          (∏ i : Fin k, signBitToReal (s i (α i)) * signBitToReal (s i (β i))) *
            (a.ofLp α * a.ofLp β) := by
    intro s
    have hinner : ⟪rankOneSignTensor s, a⟫ =
        ∑ α : TensorIndex n, (∏ i : Fin k, signBitToReal (s i (α i))) * a.ofLp α := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [rankOneSignTensor_apply, mul_comm]
    rw [hinner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ α : TensorIndex n, ∑ s : SignTensorFactors n, ∑ β : TensorIndex n,
          (∏ i : Fin k, signBitToReal (s i (α i)) * signBitToReal (s i (β i))) *
            (a.ofLp α * a.ofLp β)) =
      ∑ α : TensorIndex n, ∑ β : TensorIndex n,
        (∑ s : SignTensorFactors n,
          ∏ i : Fin k, signBitToReal (s i (α i)) * signBitToReal (s i (β i))) *
          (a.ofLp α * a.ofLp β) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have horth : ∀ α β : TensorIndex n,
      (∑ s : SignTensorFactors n,
        ∏ i : Fin k, signBitToReal (s i (α i)) * signBitToReal (s i (β i))) =
      if α = β then (2 : ℝ) ^ (∑ i : Fin k, n i) else 0 := by
    intro α β
    have hfact :
        (∑ s : SignTensorFactors n,
          ∏ i : Fin k, signBitToReal (s i (α i)) * signBitToReal (s i (β i))) =
        ∏ i : Fin k, ∑ si : SignBitset (n i),
          signVecToReal si (α i) * signVecToReal si (β i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp [signVecToReal_apply]
    rw [hfact]
    simp_rw [sum_signBitset_mul]
    by_cases hαβ : α = β
    · subst hαβ
      simp [Finset.prod_pow_eq_pow_sum]
    · simp only [hαβ, ↓reduceIte]
      have hex : ∃ i : Fin k, α i ≠ β i := Function.ne_iff.mp hαβ
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  simp_rw [horth]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hβ : (∑ β : TensorIndex n,
      (if α = β then (2 : ℝ) ^ (∑ i : Fin k, n i) else 0) * (a.ofLp α * a.ofLp β)) =
      (2 : ℝ) ^ (∑ i : Fin k, n i) * (a.ofLp α * a.ofLp α) := by
    simp [ite_mul]
  rw [hβ, sq]

/-- Section 5.1: the rank-1 sign tensor frame `σ(n)` spans the entire tensor space `ℝ^{⊗ n}`. -/
theorem span_rankOneSignTensor_eq_top {k : ℕ} (n : Fin k → ℕ) :
    Submodule.span ℝ (Set.range (@rankOneSignTensor k n)) = ⊤ := by
  set K := Submodule.span ℝ (Set.range (@rankOneSignTensor k n))
  rw [eq_top_iff]
  intro a _
  set r := Kᗮ.starProjection a
  have hr_orth : r ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ a
  have hinner_zero : ∀ s : SignTensorFactors n, ⟪rankOneSignTensor s, r⟫ = 0 := by
    intro s
    have hsK : rankOneSignTensor s ∈ K := Submodule.subset_span ⟨s, rfl⟩
    exact hr_orth _ hsK
  have hframe := rankOneSignTensor_tightFrame r
  simp_rw [hinner_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at hframe
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (∑ i : Fin k, n i) := by positivity
  have hr0 : r = 0 := by
    have hnorm0 : ‖r‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg r])
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K) a
  have ha_eq : K.starProjection a = a := by
    change K.starProjection a + r = a at hsum
    rw [hr0, add_zero] at hsum
    exact hsum
  rw [← ha_eq]
  exact Submodule.starProjection_apply_mem K a

/-- Flipping the signs along mode `i` negates a rank-1 sign tensor. -/
theorem rankOneSignTensor_flipMode {k : ℕ} {n : Fin k → ℕ} (s : SignTensorFactors n)
    (i : Fin k) :
    rankOneSignTensor (Function.update s i (fun r ↦ !(s i r))) = -rankOneSignTensor s := by
  ext α
  simp only [WithLp.ofLp_neg, Pi.neg_apply, rankOneSignTensor_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase :
      (∏ j ∈ Finset.univ.erase i, signBitToReal (Function.update s i (fun r ↦ !(s i r)) j (α j))) =
      ∏ j ∈ Finset.univ.erase i, signBitToReal (s j (α j)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, Function.update_self, signBitToReal_not, neg_mul]

/-- For positive order `k > 0`, `|⟨s, a⟩| ≤ ‖a‖_■` for every `s ∈ σ(n)`. -/
theorem abs_inner_le_tensorSignedCutNorm {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k)
    (a : Tensor n) (s : SignTensorFactors n) :
    |⟪rankOneSignTensor s, a⟫| ≤ tensorSignedCutNorm a := by
  rw [abs_le]
  constructor
  · have h := inner_rankOneSignTensor_le_tensorSignedCutNorm a
      (Function.update s ⟨0, hk⟩ (fun r ↦ !(s ⟨0, hk⟩ r)))
    rw [rankOneSignTensor_flipMode, inner_neg_left] at h
    linarith
  · exact inner_rankOneSignTensor_le_tensorSignedCutNorm a s

/-- For positive order `k > 0`, `tensorSignedCutNorm a ≥ 0`. -/
theorem tensorSignedCutNorm_nonneg {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k) (a : Tensor n) :
    0 ≤ tensorSignedCutNorm a :=
  le_trans (abs_nonneg _)
    (abs_inner_le_tensorSignedCutNorm hk a (fun _ _ ↦ false))

/-- `‖0‖_■ = 0` for tensors of any order. -/
@[simp]
theorem tensorSignedCutNorm_zero {k : ℕ} (n : Fin k → ℕ) :
    tensorSignedCutNorm (0 : Tensor n) = 0 := by
  apply le_antisymm
  · refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
    simp
  · have h := inner_rankOneSignTensor_le_tensorSignedCutNorm (0 : Tensor n) (fun _ _ ↦ false)
    simpa using h

/-- For positive order `k > 0`, `‖-a‖_■ = ‖a‖_■`. -/
@[simp]
theorem tensorSignedCutNorm_neg {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k) (a : Tensor n) :
    tensorSignedCutNorm (-a) = tensorSignedCutNorm a := by
  apply le_antisymm
  · refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
    rw [inner_neg_right]
    linarith [(abs_le.mp (abs_inner_le_tensorSignedCutNorm hk a s)).1]
  · refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
    have h := (abs_le.mp (abs_inner_le_tensorSignedCutNorm hk (-a) s)).1
    rw [inner_neg_right] at h
    linarith

/-- For positive order `k > 0`, `‖c • a‖_■ = |c| * ‖a‖_■`. -/
theorem tensorSignedCutNorm_smul {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k)
    (c : ℝ) (a : Tensor n) :
    tensorSignedCutNorm (c • a) = |c| * tensorSignedCutNorm a := by
  apply le_antisymm
  · refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
    rw [real_inner_smul_right]
    calc
      c * ⟪rankOneSignTensor s, a⟫ ≤ |c * ⟪rankOneSignTensor s, a⟫| := le_abs_self _
      _ = |c| * |⟪rankOneSignTensor s, a⟫| := abs_mul _ _
      _ ≤ |c| * tensorSignedCutNorm a :=
        mul_le_mul_of_nonneg_left (abs_inner_le_tensorSignedCutNorm hk a s) (abs_nonneg c)
  · obtain ⟨s, hs⟩ := exists_eq_tensorSignedCutNorm a
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc, ← hs]
      have h := inner_rankOneSignTensor_le_tensorSignedCutNorm (c • a) s
      simpa [real_inner_smul_right] using h
    · rw [abs_of_nonpos hc, ← hs]
      have h := inner_rankOneSignTensor_le_tensorSignedCutNorm (c • a)
        (Function.update s ⟨0, hk⟩ (fun r ↦ !(s ⟨0, hk⟩ r)))
      rw [rankOneSignTensor_flipMode, inner_neg_left, real_inner_smul_right] at h
      linarith

/-- Triangle inequality for the tensor signed cut norm: `‖a + b‖_■ ≤ ‖a‖_■ + ‖b‖_■`. -/
theorem tensorSignedCutNorm_add_le {k : ℕ} {n : Fin k → ℕ} (a b : Tensor n) :
    tensorSignedCutNorm (a + b) ≤ tensorSignedCutNorm a + tensorSignedCutNorm b := by
  refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
  rw [inner_add_right]
  exact add_le_add (inner_rankOneSignTensor_le_tensorSignedCutNorm a s)
    (inner_rankOneSignTensor_le_tensorSignedCutNorm b s)

/-- Sharp lower bound for positive-order tensors: `‖a‖₂ ≤ ‖a‖_■`. -/
theorem norm_le_tensorSignedCutNorm {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k) (a : Tensor n) :
    ‖a‖ ≤ tensorSignedCutNorm a := by
  have hframe := rankOneSignTensor_tightFrame a
  have hub :
      ∑ s : SignTensorFactors n, ⟪rankOneSignTensor s, a⟫ ^ 2 ≤
        (2 : ℝ) ^ (∑ i : Fin k, n i) * (tensorSignedCutNorm a) ^ 2 := by
    calc
      ∑ s : SignTensorFactors n, ⟪rankOneSignTensor s, a⟫ ^ 2
        ≤ ∑ _s : SignTensorFactors n, (tensorSignedCutNorm a) ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h := abs_inner_le_tensorSignedCutNorm hk a s
          have := mul_self_le_mul_self (abs_nonneg _) h
          simpa [sq, sq_abs] using this
      _ = (2 : ℝ) ^ (∑ i : Fin k, n i) * (tensorSignedCutNorm a) ^ 2 := by
          simp [Finset.prod_pow_eq_pow_sum]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (∑ i : Fin k, n i) := by positivity
  have hsq : ‖a‖ ^ 2 ≤ (tensorSignedCutNorm a) ^ 2 := by nlinarith
  nlinarith [norm_nonneg a, tensorSignedCutNorm_nonneg hk a]

/-- Definiteness of `tensorSignedCutNorm` for positive order `k > 0`: `‖a‖_■ = 0 ↔ a = 0`. -/
theorem tensorSignedCutNorm_eq_zero_iff {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k) (a : Tensor n) :
    tensorSignedCutNorm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle := norm_le_tensorSignedCutNorm hk a
    exact norm_eq_zero.mp (le_antisymm (h ▸ hle) (norm_nonneg a))
  · rintro rfl
    exact tensorSignedCutNorm_zero n

/-- Upper bound `‖a‖_■ ≤ √(∏_i n_i) · ‖a‖₂` via Cauchy–Schwarz. -/
theorem tensorSignedCutNorm_le_sqrt_prod_mul_norm {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) :
    tensorSignedCutNorm a ≤ Real.sqrt (∏ i : Fin k, (n i : ℝ)) * ‖a‖ := by
  obtain ⟨s, hs⟩ := exists_eq_tensorSignedCutNorm a
  rw [← hs]
  have hcs := real_inner_le_norm (rankOneSignTensor s) a
  have hnorm_s : ‖rankOneSignTensor s‖ = Real.sqrt (∏ i : Fin k, (n i : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), rankOneSignTensor_norm_sq]
  simpa [hnorm_s] using hcs

/-- Boundary observation at order `k = 0`: the empty tensor product `σ(())` contains only `+1`
and is not centrally symmetric, so `max_{s ∈ σ(())} ⟨s, a⟩` can be negative (witnessed by
`a = -1`, where `tensorSignedCutNorm a = -1 < 0`). -/
theorem tensorSignedCutNorm_order_zero_neg :
    let n0 : Fin 0 → ℕ := Fin.elim0
    let a : Tensor n0 := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    tensorSignedCutNorm a = -1 := by
  intro n0 a
  let α0 : TensorIndex n0 := fun i ↦ i.elim0
  let s0 : SignTensorFactors n0 := fun i ↦ i.elim0
  have huniv : (Finset.univ : Finset (TensorIndex n0)) = {α0} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact i.elim0
  have hle : tensorSignedCutNorm a ≤ -1 := by
    refine tensorSignedCutNorm_le_of_forall _ fun s ↦ ?_
    rw [PiLp.inner_apply, huniv]
    simp [a, rankOneSignTensor_apply]
  have hge : -1 ≤ tensorSignedCutNorm a := by
    have h := inner_rankOneSignTensor_le_tensorSignedCutNorm a s0
    rw [PiLp.inner_apply, huniv] at h
    simpa [a, rankOneSignTensor_apply] using h
  linarith

/-! ### Order-2 Bridge Between Matrices and Order-2 Tensors -/

/-- Helper constructing a dependent pair `(r : Fin 2) → α r` from `α 0` and `α 1`. -/
def fin2Pair {α : Fin 2 → Type*} (x : α 0) (y : α 1) : (r : Fin 2) → α r
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Canonical linear equivalence identifying `Matrix (Fin m) (Fin n) ℝ` with order-2 tensors
`Tensor ![m, n]`. -/
def matrixTensorEquiv (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Tensor ![m, n] where
  toFun A := WithLp.toLp 2 fun α : TensorIndex ![m, n] ↦ A (α 0) (α 1)
  invFun a := Matrix.of fun i j ↦ a.ofLp (fin2Pair i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    rfl
  right_inv a := by
    ext α
    have hα : (fin2Pair (α 0) (α 1) : TensorIndex ![m, n]) = α := by
      funext r
      fin_cases r <;> rfl
    change a.ofLp (fin2Pair (α 0) (α 1)) = a.ofLp α
    rw [hα]

/-- Pair of sign bitsets `(s, t)` packaged as order-2 `SignTensorFactors ![m, n]`. -/
def signPairToFactors {m n : ℕ} (s : SignBitset m) (t : SignBitset n) :
    SignTensorFactors ![m, n] :=
  fin2Pair (α := fun r ↦ SignBitset (![m, n] r)) s t

/-- On order-2 tensors, `⟨s ⊗ t, matrixTensorEquiv A⟩ = ⟨s, A t⟩`. -/
theorem inner_matrixTensorEquiv_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) :
    ⟪rankOneSignTensor (signPairToFactors s t), matrixTensorEquiv m n A⟫ =
      signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) := by
  let e : Fin m × Fin n ≃ TensorIndex ![m, n] :=
    { toFun := fun p ↦ fin2Pair (α := fun r ↦ Fin (![m, n] r)) p.1 p.2
      invFun := fun α ↦ (α 0, α 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun α ↦ by
        funext r
        fin_cases r <;> rfl }
  rw [PiLp.inner_apply, ← Fintype.sum_equiv e (fun p ↦
    ⟪(rankOneSignTensor (signPairToFactors s t)).ofLp (e p),
      (matrixTensorEquiv m n A).ofLp (e p)⟫) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, RCLike.inner_apply, conj_trivial,
    rankOneSignTensor_apply, Fin.prod_univ_two, signVecToReal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change A i j * (signBitToReal (s i) * signBitToReal (t j)) =
    signBitToReal (s i) * (A i j * signBitToReal (t j))
  ring

/-- The order-2 tensor signed cut norm agrees identically with the matrix signed cut norm
(Sections 2.2 and 5.1). -/
theorem tensorSignedCutNorm_fin2_eq_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    tensorSignedCutNorm (matrixTensorEquiv m n A) = signedCutNorm A := by
  apply le_antisymm
  · refine tensorSignedCutNorm_le_of_forall _ fun f ↦ ?_
    let s : SignBitset m := f 0
    let t : SignBitset n := f 1
    have hf : f = signPairToFactors s t := by
      funext r
      fin_cases r <;> rfl
    rw [hf, inner_matrixTensorEquiv_eq]
    exact dotProduct_mulVec_le_signedCutNorm A s t
  · refine signedCutNorm_le_of_forall _ fun s t ↦ ?_
    rw [← inner_matrixTensorEquiv_eq]
    exact inner_rankOneSignTensor_le_tensorSignedCutNorm _ _

/-! ### Section 5.1: `TensorSgnCut` = `AxialCut_i` and Algorithm 12 -/

/-- Section 5.1 program equivalence: for every order `k`, shape `n : Fin k → ℕ`, and axis
`i : Fin k`, `TensorSgnCut(a) = AxialCut_i(a) = max_{s ∈ σ((n_j)_{j ≠ i})} ‖a ×_i s‖₁`. -/
theorem tensorSignedCutNorm_eq_axialCut {k : ℕ} {n : Fin k → ℕ}
    (a : Tensor n) (i : Fin k) :
    tensorSignedCutNorm a =
      Finset.univ.sup' Finset.univ_nonempty
        fun s : (j : { j : Fin k // j ≠ i }) → SignBitset (n j.1) ↦
          l1Norm (modeContractExcept a i s) := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_eq_tensorSignedCutNorm a
    rw [← hs, ← modeContract_dotProduct a i s, ← modeContractExcept_eq_modeContract a i s]
    calc
      signVecToReal (s i) ⬝ᵥ modeContractExcept a i (fun j ↦ s j.1)
        ≤ l1Norm (modeContractExcept a i (fun j ↦ s j.1)) :=
          dotProduct_signVecToReal_le_l1Norm (s i) _
      _ ≤ _ := Finset.le_sup'
          (f := fun s' : (j : { j : Fin k // j ≠ i }) → SignBitset (n j.1) ↦
            l1Norm (modeContractExcept a i s'))
          (Finset.mem_univ (fun j : { j : Fin k // j ≠ i } ↦ s j.1))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    let sFull : SignTensorFactors n := fun j ↦
      if h : j = i then
        h ▸ signBitsetOfVec (modeContractExcept a i s)
      else s ⟨j, h⟩
    have hsi : sFull i = signBitsetOfVec (modeContractExcept a i s) := by
      simp [sFull]
    have hcongr : modeContract a i sFull = modeContractExcept a i s := by
      rw [← modeContractExcept_eq_modeContract a i sFull]
      congr 1
      funext j
      simp [sFull, j.2]
    calc
      l1Norm (modeContractExcept a i s)
        = signVecToReal (sFull i) ⬝ᵥ modeContract a i sFull := by
          rw [hsi, hcongr, dotProduct_signBitsetOfVec]
      _ = ⟪rankOneSignTensor sFull, a⟫ := modeContract_dotProduct a i sFull
      _ ≤ tensorSignedCutNorm a := inner_rankOneSignTensor_le_tensorSignedCutNorm a sFull

/-- Single-axis greedy update in Algorithm 12: replace the `i`-th factor by
`sgn(a ×_i s_{\neq i})`. -/
noncomputable def axialUpdateMode {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (i : Fin k) (s : SignTensorFactors n) : SignTensorFactors n :=
  Function.update s i (signBitsetOfVec (modeContract a i s))

/-- Each single-axis update raises `⟨s, a⟩` to `‖a ×_i s_{\neq i}‖₁ ≥ ⟨s, a⟩`. -/
theorem axialUpdateMode_eq_l1Norm_and_ge {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (i : Fin k) (s : SignTensorFactors n) :
    ⟪rankOneSignTensor (axialUpdateMode a i s), a⟫ = l1Norm (modeContract a i s) ∧
      ⟪rankOneSignTensor s, a⟫ ≤ ⟪rankOneSignTensor (axialUpdateMode a i s), a⟫ := by
  have hcongr : modeContract a i (axialUpdateMode a i s) = modeContract a i s := by
    apply modeContract_congr
    intro j hj
    exact Function.update_of_ne hj _ s
  have heq : ⟪rankOneSignTensor (axialUpdateMode a i s), a⟫ = l1Norm (modeContract a i s) := by
    rw [← modeContract_dotProduct a i (axialUpdateMode a i s), hcongr]
    have hi : axialUpdateMode a i s i = signBitsetOfVec (modeContract a i s) :=
      Function.update_self i _ s
    rw [hi, dotProduct_signBitsetOfVec]
  refine ⟨heq, ?_⟩
  rw [heq, ← modeContract_dotProduct a i s]
  exact dotProduct_signVecToReal_le_l1Norm (s i) (modeContract a i s)

/-- Prefix sweep updating modes `0, 1, ..., m - 1` sequentially in Algorithm 12. -/
noncomputable def axialGreedySweepPrefix {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) :
    (m : ℕ) → m ≤ k → SignTensorFactors n → SignTensorFactors n
  | 0, _, s => s
  | m + 1, hm, s =>
    axialUpdateMode a ⟨m, hm⟩ (axialGreedySweepPrefix a m (Nat.le_of_succ_le hm) s)

/-- One full sweep across all `k` axes `i = 0, ..., k - 1` in Algorithm 12 (Section 5.1). -/
noncomputable def axialGreedySweep {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s : SignTensorFactors n) : SignTensorFactors n :=
  axialGreedySweepPrefix a k le_rfl s

/-- Every prefix sweep is nondecreasing in `⟨s, a⟩`. -/
theorem axialGreedySweepPrefix_ge {k : ℕ} {n : Fin k → ℕ} (a : Tensor n) :
    ∀ (m : ℕ) (hm : m ≤ k) (s : SignTensorFactors n),
      ⟪rankOneSignTensor s, a⟫ ≤ ⟪rankOneSignTensor (axialGreedySweepPrefix a m hm s), a⟫
  | 0, _, _ => le_rfl
  | m + 1, hm, s =>
    le_trans (axialGreedySweepPrefix_ge a m (Nat.le_of_succ_le hm) s)
      (axialUpdateMode_eq_l1Norm_and_ge a ⟨m, hm⟩ _).2

/-- One full sweep of Algorithm 12 never decreases `⟨s, a⟩`. -/
theorem axialGreedySweep_ge {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s : SignTensorFactors n) :
    ⟪rankOneSignTensor s, a⟫ ≤ ⟪rankOneSignTensor (axialGreedySweep a s), a⟫ :=
  axialGreedySweepPrefix_ge a k le_rfl s

/-- For positive order `k > 0`, every sweep of Algorithm 12 achieves a nonnegative objective
value `⟨s_j, a⟩ ≥ 0`. -/
theorem axialGreedySweep_nonneg {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k)
    (a : Tensor n) (s : SignTensorFactors n) :
    0 ≤ ⟪rankOneSignTensor (axialGreedySweep a s), a⟫ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change 0 ≤ ⟪rankOneSignTensor (axialUpdateMode a ⟨k', Nat.lt_succ_self k'⟩ _), a⟫
  rw [(axialUpdateMode_eq_l1Norm_and_ge a ⟨k', Nat.lt_succ_self k'⟩ _).1]
  exact l1Norm_nonneg _

/-- The `(j + 1)`-th iterate `s_{j+1}` of Algorithm 12 starting from `s₀ ∈ σ(n)`. -/
noncomputable def axialGreedyIter {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) : ℕ → SignTensorFactors n
  | 0 => axialGreedySweep a s₀
  | j + 1 => axialGreedySweep a (axialGreedyIter a s₀ j)

/-- The sequence of cut values `c_j = ⟨s_j, a⟩` in Algorithm 12 is monotonically
nondecreasing. -/
theorem axialGreedyIter_monotone {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) :
    Monotone fun j ↦ ⟪rankOneSignTensor (axialGreedyIter a s₀ j), a⟫ :=
  monotone_nat_of_le_succ fun j ↦ axialGreedySweep_ge a (axialGreedyIter a s₀ j)

/-- Algorithm 12 always terminates: there exists `j` with `c_{j+1} ≤ c_j`. -/
theorem exists_axialGreedy_stop {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) :
    ∃ j : ℕ,
      ⟪rankOneSignTensor (axialGreedyIter a s₀ (j + 1)), a⟫ ≤
        ⟪rankOneSignTensor (axialGreedyIter a s₀ j), a⟫ := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono fun j ↦ ⟪rankOneSignTensor (axialGreedyIter a s₀ j), a⟫ :=
    strictMono_nat_of_lt_succ hno
  let N := 2 ^ (∑ i : Fin k, n i)
  let f : Fin (N + 1) → SignTensorFactors n := fun j ↦ axialGreedyIter a s₀ j.1
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hval : ⟪rankOneSignTensor (axialGreedyIter a s₀ u.1), a⟫ =
        ⟪rankOneSignTensor (axialGreedyIter a s₀ v.1), a⟫ :=
      congrArg (fun t ↦ ⟪rankOneSignTensor t, a⟫) huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (hstrict hlt) hval
    · exact ne_of_gt (hstrict hgt) hval
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, card_signTensorFactors] at hcard
  omega

/-- The first stopping sweep index of Algorithm 12. -/
noncomputable def axialGreedyStopTime {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) : ℕ := by
  classical exact Nat.find (exists_axialGreedy_stop a s₀)

/-- Algorithm 12 terminates within `2^{∑ n_i}` sweeps. -/
theorem axialGreedyStopTime_lt {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) :
    axialGreedyStopTime a s₀ < 2 ^ (∑ i : Fin k, n i) := by
  classical
  set N := 2 ^ (∑ i : Fin k, n i)
  by_contra hge
  push Not at hge
  have hstrict : ∀ j < N,
      ⟪rankOneSignTensor (axialGreedyIter a s₀ j), a⟫ <
        ⟪rankOneSignTensor (axialGreedyIter a s₀ (j + 1)), a⟫ := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min (exists_axialGreedy_stop a s₀) (lt_of_lt_of_le hj hge))
  have hmono_lt : ∀ u v : Fin (N + 1), u.1 < v.1 →
      ⟪rankOneSignTensor (axialGreedyIter a s₀ u.1), a⟫ <
        ⟪rankOneSignTensor (axialGreedyIter a s₀ v.1), a⟫ := by
    intro u v huv
    induction hdiff : v.1 - u.1 generalizing u v with
    | zero => omega
    | succ d ih =>
      by_cases hd : d = 0
      · have hv : v.1 = u.1 + 1 := by omega
        rw [hv]
        exact hstrict u.1 (by omega)
      · let mid : Fin (N + 1) := ⟨u.1 + d, by omega⟩
        exact lt_trans (ih u mid (by dsimp [mid]; omega) (by dsimp [mid]; omega))
          (by
            have hv : v.1 = mid.1 + 1 := by dsimp [mid]; omega
            rw [hv]
            exact hstrict mid.1 (by dsimp [mid]; omega))
  let f : Fin (N + 1) → SignTensorFactors n := fun j ↦ axialGreedyIter a s₀ j.1
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hval : ⟪rankOneSignTensor (axialGreedyIter a s₀ u.1), a⟫ =
        ⟪rankOneSignTensor (axialGreedyIter a s₀ v.1), a⟫ :=
      congrArg (fun t ↦ ⟪rankOneSignTensor t, a⟫) huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (hmono_lt u v hlt) hval
    · exact ne_of_gt (hmono_lt v u hgt) hval
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, card_signTensorFactors] at hcard
  omega

/-- Algorithm 12 (`axial_greedy_cut`, Section 5.1): returns `(c_{j*}, s_{j*})` at termination. -/
noncomputable def axialGreedyCut {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) : ℝ × SignTensorFactors n :=
  let j := axialGreedyStopTime a s₀
  let s := axialGreedyIter a s₀ (j + 1)
  (⟪rankOneSignTensor s, a⟫, s)

/-- Any fixed point `axialGreedySweep a s = s` of Algorithm 12 is simultaneously optimal along
every axis `i : Fin k` (provided intermediate prefix iterates agree with `s`). More generally,
if no mode improves during a sweep (`axialUpdateMode a i s = s` for all `i`), then
`⟨s, a⟩ = ‖a ×_i s_{\neq i}‖₁` for every axis `i`. -/
theorem axialGreedy_multi_axial_optimal {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s : SignTensorFactors n) (hfix : ∀ i : Fin k, axialUpdateMode a i s = s) :
    ∀ i : Fin k, ⟪rankOneSignTensor s, a⟫ = l1Norm (modeContract a i s) := by
  intro i
  have h := (axialUpdateMode_eq_l1Norm_and_ge a i s).1
  rw [hfix i] at h
  exact h

/-- If a single-axis update does not improve `⟨s, a⟩` and `a ×_i s_{\neq i}` has no zero
entries, then mode `i` of `s` is already at its fixed point `axialUpdateMode a i s = s`. -/
private theorem axialUpdateMode_eq_self_of_inner_eq_l1Norm_of_nonzero {k : ℕ} {n : Fin k → ℕ}
    (a : Tensor n) (i : Fin k) (s : SignTensorFactors n)
    (heq : ⟪rankOneSignTensor s, a⟫ = l1Norm (modeContract a i s))
    (hnz : ∀ r : Fin (n i), modeContract a i s r ≠ 0) :
    axialUpdateMode a i s = s := by
  have hdot : signVecToReal (s i) ⬝ᵥ modeContract a i s = l1Norm (modeContract a i s) := by
    rw [modeContract_dotProduct]
    exact heq
  have hdiff_zero :
      ∑ r : Fin (n i), (|modeContract a i s r| -
        signVecToReal (s i) r * modeContract a i s r) = 0 := by
    rw [Finset.sum_sub_distrib, ← l1Norm_eq_sum]
    change l1Norm (modeContract a i s) - signVecToReal (s i) ⬝ᵥ modeContract a i s = 0
    linarith
  have hle_all : ∀ r ∈ (Finset.univ : Finset (Fin (n i))),
      signVecToReal (s i) r * modeContract a i s r ≤ |modeContract a i s r| := by
    intro r _
    rw [signVecToReal_apply]
    exact signBitToReal_mul_le_abs (s i r) _
  funext j
  by_cases hj : j = i
  · subst hj
    rw [axialUpdateMode, Function.update_self]
    ext r
    rw [signBitsetOfVec_apply]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      sub_nonneg.mpr (hle_all r hr)).mp hdiff_zero r (Finset.mem_univ r)
    have hterm_eq : signVecToReal (s j) r * modeContract a j s r = |modeContract a j s r| := by
      linarith
    set v := modeContract a j s r
    have hv : v ≠ 0 := hnz r
    cases hs : s j r
    · simp only [signVecToReal_apply, hs, signBitToReal_false, one_mul] at hterm_eq
      have hv_nonneg : 0 ≤ v := by
        by_contra hlt
        push Not at hlt
        rw [abs_of_neg hlt] at hterm_eq
        linarith
      exact signBitOfReal_of_nonneg hv_nonneg
    · simp only [signVecToReal_apply, hs, signBitToReal_true, neg_one_mul] at hterm_eq
      have hv_neg : v < 0 := by
        by_contra hge
        push Not at hge
        rw [abs_of_nonneg hge] at hterm_eq
        exact hv (by linarith)
      exact signBitOfReal_of_neg hv_neg
  · exact Function.update_of_ne hj _ s

/-- At the stopping sweep `j = axialGreedyStopTime a s₀`, the pre-termination iterate
`p = axialGreedyIter a s₀ j` attains the exact cut value returned by `axialGreedyCut a s₀`. -/
theorem axialGreedy_stop_val_eq {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (s₀ : SignTensorFactors n) :
    let j := axialGreedyStopTime a s₀
    let p := axialGreedyIter a s₀ j
    ⟪rankOneSignTensor p, a⟫ = (axialGreedyCut a s₀).1 := by
  classical
  intro j p
  have hstop :
      ⟪rankOneSignTensor (axialGreedyIter a s₀ (j + 1)), a⟫ ≤ ⟪rankOneSignTensor p, a⟫ :=
    Nat.find_spec (exists_axialGreedy_stop a s₀)
  have hge : ⟪rankOneSignTensor p, a⟫ ≤ ⟪rankOneSignTensor (axialGreedyIter a s₀ (j + 1)), a⟫ :=
    axialGreedySweep_ge a p
  exact le_antisymm hge hstop

/-- For positive tensor order `k > 0`, the last mode `k - 1` of the output of Algorithm 12
(`axialGreedyCut a s₀`) is always unconditionally optimal. -/
theorem axialGreedyCut_last_mode_optimal {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k)
    (a : Tensor n) (s₀ : SignTensorFactors n) :
    let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    (axialGreedyCut a s₀).1 = l1Norm (modeContract a iLast (axialGreedyCut a s₀).2) := by
  intro iLast
  have hsweep_last : ∀ s : SignTensorFactors n,
      ⟪rankOneSignTensor (axialGreedySweep a s), a⟫ =
        l1Norm (modeContract a iLast (axialGreedySweep a s)) := by
    intro s
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    let hm_succ : k' + 1 ≤ k := hk'.symm ▸ le_rfl
    have hprefix : axialGreedySweepPrefix a (k' + 1) hm_succ s = axialGreedySweep a s := by
      unfold axialGreedySweep
      subst hk'
      rfl
    let u := axialGreedySweepPrefix a k' (Nat.le_of_succ_le hm_succ) s
    have hupd : axialGreedySweep a s = axialUpdateMode a iLast u := by
      rw [← hprefix]
      have hi : (⟨k', hm_succ⟩ : Fin k) = iLast := by
        ext
        simp [iLast, hk']
      simp only [axialGreedySweepPrefix, hi, u]
    have hcongr : modeContract a iLast (axialGreedySweep a s) = modeContract a iLast u := by
      rw [hupd]
      apply modeContract_congr
      intro j hj
      exact Function.update_of_ne hj _ u
    rw [hcongr, hupd]
    exact (axialUpdateMode_eq_l1Norm_and_ge a iLast u).1
  exact hsweep_last (axialGreedyIter a s₀ (axialGreedyStopTime a s₀))

/-- At termination of Algorithm 12 (`k > 0`), the pre-termination iterate
`p = axialGreedyIter a s₀ (axialGreedyStopTime a s₀)` is optimal along both the first mode `0`
and the last mode `k - 1`, mirroring `greedySignedCut_prev_bimaximal` at order `2`. -/
theorem axialGreedyCut_prev_mode0_and_last_optimal {k : ℕ} {n : Fin k → ℕ} (hk : 0 < k)
    (a : Tensor n) (s₀ : SignTensorFactors n) :
    let j := axialGreedyStopTime a s₀
    let p := axialGreedyIter a s₀ j
    let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    ⟪rankOneSignTensor p, a⟫ = (axialGreedyCut a s₀).1 ∧
      ⟪rankOneSignTensor p, a⟫ = l1Norm (modeContract a ⟨0, hk⟩ p) ∧
      ⟪rankOneSignTensor p, a⟫ = l1Norm (modeContract a iLast p) := by
  intro j p iLast
  have hval := axialGreedy_stop_val_eq a s₀
  have hmode0 : ⟪rankOneSignTensor p, a⟫ = l1Norm (modeContract a ⟨0, hk⟩ p) := by
    have h1 : ⟪rankOneSignTensor p, a⟫ ≤
        ⟪rankOneSignTensor (axialUpdateMode a ⟨0, hk⟩ p), a⟫ :=
      (axialUpdateMode_eq_l1Norm_and_ge a ⟨0, hk⟩ p).2
    have h2 : ⟪rankOneSignTensor (axialUpdateMode a ⟨0, hk⟩ p), a⟫ ≤
        ⟪rankOneSignTensor (axialGreedySweep a p), a⟫ := by
      have hpf : axialUpdateMode a ⟨0, hk⟩ p = axialGreedySweepPrefix a 1 hk p := rfl
      rw [hpf]
      clear hpf
      have hind : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ k),
          ⟪rankOneSignTensor (axialGreedySweepPrefix a 1 hk p), a⟫ ≤
            ⟪rankOneSignTensor (axialGreedySweepPrefix a m hm p), a⟫ := by
        intro m hm1 hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; rfl
          · have hprev := ih (Nat.pos_of_ne_zero hm0) (Nat.le_of_succ_le hm)
            exact le_trans hprev (axialUpdateMode_eq_l1Norm_and_ge a ⟨m, hm⟩ _).2
      exact hind k hk le_rfl
    have h3 : ⟪rankOneSignTensor (axialGreedySweep a p), a⟫ = ⟪rankOneSignTensor p, a⟫ := by
      exact hval.symm
    have heq : ⟪rankOneSignTensor (axialUpdateMode a ⟨0, hk⟩ p), a⟫ =
        ⟪rankOneSignTensor p, a⟫ := by linarith
    rw [← heq]
    exact (axialUpdateMode_eq_l1Norm_and_ge a ⟨0, hk⟩ p).1
  have hlast : ⟪rankOneSignTensor p, a⟫ = l1Norm (modeContract a iLast p) := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    let hm_succ : k' + 1 ≤ k := hk'.symm ▸ le_rfl
    have hsweep_last : ∀ s : SignTensorFactors n,
        ⟪rankOneSignTensor (axialGreedySweep a s), a⟫ =
          l1Norm (modeContract a iLast (axialGreedySweep a s)) := by
      intro s
      have hprefix : axialGreedySweepPrefix a (k' + 1) hm_succ s = axialGreedySweep a s := by
        unfold axialGreedySweep
        subst hk'
        rfl
      let u := axialGreedySweepPrefix a k' (Nat.le_of_succ_le hm_succ) s
      have hupd : axialGreedySweep a s = axialUpdateMode a iLast u := by
        rw [← hprefix]
        have hi : (⟨k', hm_succ⟩ : Fin k) = iLast := by
          ext
          simp [iLast, hk']
        simp only [axialGreedySweepPrefix, hi, u]
      have hcongr : modeContract a iLast (axialGreedySweep a s) = modeContract a iLast u := by
        rw [hupd]
        apply modeContract_congr
        intro r hr
        exact Function.update_of_ne hr _ u
      rw [hcongr, hupd]
      exact (axialUpdateMode_eq_l1Norm_and_ge a iLast u).1
    dsimp only [p]
    cases hj : j with
    | zero =>
      exact hsweep_last s₀
    | succ j' =>
      exact hsweep_last (axialGreedyIter a s₀ j')
  exact ⟨hval, hmode0, hlast⟩

/-- Connection of `axialGreedy_multi_axial_optimal` to termination of Algorithm 12
(`axialGreedyCut a s₀`): if at the stopping sweep `j = axialGreedyStopTime a s₀`, the mode
contractions `a ×_i p_{\neq i}` of `p = axialGreedyIter a s₀ j` have no zero entries, then
`axialGreedySweep a p = p`, the returned output `(axialGreedyCut a s₀).2` equals `p` and is a
fixed point of `axialUpdateMode a i` for every axis `i`, and is multi-axially optimal in every
mode `i : Fin k`. -/
theorem axialGreedyCut_output_multi_axial_optimal_of_nonzero {k : ℕ} {n : Fin k → ℕ}
    (a : Tensor n) (s₀ : SignTensorFactors n)
    (hnz : ∀ (i : Fin k) (r : Fin (n i)),
      modeContract a i (axialGreedyIter a s₀ (axialGreedyStopTime a s₀)) r ≠ 0) :
    let p := axialGreedyIter a s₀ (axialGreedyStopTime a s₀)
    (axialGreedyCut a s₀).2 = p ∧
      (∀ i : Fin k, axialUpdateMode a i (axialGreedyCut a s₀).2 = (axialGreedyCut a s₀).2) ∧
      (∀ i : Fin k, (axialGreedyCut a s₀).1 = l1Norm (modeContract a i (axialGreedyCut a s₀).2)) ∧
      (∀ (i : Fin k) (sᵢ : SignBitset (n i)),
        ⟪rankOneSignTensor (Function.update (axialGreedyCut a s₀).2 i sᵢ), a⟫ ≤
          (axialGreedyCut a s₀).1) := by
  classical
  intro p
  have hstop :
      ⟪rankOneSignTensor (axialGreedySweep a p), a⟫ ≤ ⟪rankOneSignTensor p, a⟫ :=
    Nat.find_spec (exists_axialGreedy_stop a s₀)
  have hprefix_eq : ∀ (m : ℕ) (hm : m ≤ k), axialGreedySweepPrefix a m hm p = p := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      rw [axialGreedySweepPrefix, ih hm_le]
      have hge1 : ⟪rankOneSignTensor p, a⟫ ≤
          ⟪rankOneSignTensor (axialUpdateMode a ⟨m, hm⟩ p), a⟫ :=
        (axialUpdateMode_eq_l1Norm_and_ge a ⟨m, hm⟩ p).2
      have hge2 :
          ⟪rankOneSignTensor (axialUpdateMode a ⟨m, hm⟩ p), a⟫ ≤
            ⟪rankOneSignTensor (axialGreedySweep a p), a⟫ := by
        have hstep : ∀ (t : ℕ) (ht0 : m + 1 ≤ t) (ht : t ≤ k),
            ⟪rankOneSignTensor (axialGreedySweepPrefix a (m + 1) hm p), a⟫ ≤
              ⟪rankOneSignTensor (axialGreedySweepPrefix a t ht p), a⟫ := by
          intro t ht0 ht
          induction t with
          | zero => omega
          | succ t ih_t =>
            by_cases htm : t = m
            · subst htm
              exact le_rfl
            · have ht_ge : m + 1 ≤ t := by omega
              exact le_trans (ih_t ht_ge (Nat.le_of_succ_le ht))
                (axialUpdateMode_eq_l1Norm_and_ge a ⟨t, ht⟩ _).2
        have hle := hstep k hm le_rfl
        rw [axialGreedySweepPrefix, ih hm_le] at hle
        exact hle
      have heq_upd :
          ⟪rankOneSignTensor (axialUpdateMode a ⟨m, hm⟩ p), a⟫ = ⟪rankOneSignTensor p, a⟫ := by
        linarith
      have heq_l1 : ⟪rankOneSignTensor p, a⟫ = l1Norm (modeContract a ⟨m, hm⟩ p) := by
        rw [← heq_upd]
        exact (axialUpdateMode_eq_l1Norm_and_ge a ⟨m, hm⟩ p).1
      exact axialUpdateMode_eq_self_of_inner_eq_l1Norm_of_nonzero a ⟨m, hm⟩ p heq_l1
        (hnz ⟨m, hm⟩)
  have hsweep_eq : axialGreedySweep a p = p := hprefix_eq k le_rfl
  have hfix : ∀ i : Fin k, axialUpdateMode a i p = p := by
    intro i
    have h1 := hprefix_eq (i.1 + 1) i.2
    rw [axialGreedySweepPrefix, hprefix_eq i.1 (Nat.le_of_succ_le i.2)] at h1
    exact h1
  have hout : (axialGreedyCut a s₀).2 = p := by
    change axialGreedySweep a p = p
    exact hsweep_eq
  have hval : (axialGreedyCut a s₀).1 = ⟪rankOneSignTensor p, a⟫ := by
    rw [axialGreedyCut]
    dsimp only
    rw [show axialGreedyIter a s₀ (axialGreedyStopTime a s₀ + 1) = axialGreedySweep a p from rfl,
      hsweep_eq]
  have hopt : ∀ i : Fin k,
      (axialGreedyCut a s₀).1 = l1Norm (modeContract a i (axialGreedyCut a s₀).2) := by
    intro i
    rw [hout, hval]
    exact axialGreedy_multi_axial_optimal a p hfix i
  refine ⟨hout, ?_, hopt, ?_⟩
  · intro i
    rw [hout]
    exact hfix i
  · intro i sᵢ
    rw [hopt i]
    have hcongr :
        modeContract a i (Function.update (axialGreedyCut a s₀).2 i sᵢ) =
          modeContract a i (axialGreedyCut a s₀).2 := by
      apply modeContract_congr
      intro j hj
      exact Function.update_of_ne hj _ _
    rw [← modeContract_dotProduct a i (Function.update (axialGreedyCut a s₀).2 i sᵢ),
      hcongr, Function.update_self]
    exact dotProduct_signVecToReal_le_l1Norm sᵢ _


/-- Order-2 specialization: Algorithm 12's sweep on `matrixTensorEquiv m n A` coincides
identically with Algorithm 4's `greedyCutStep A`. -/
theorem axialGreedySweep_fin2_eq_greedyCutStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s₀ : SignBitset m) (t₀ : SignBitset n) :
    axialGreedySweep (matrixTensorEquiv m n A) (signPairToFactors s₀ t₀) =
      signPairToFactors (greedyCutStep A t₀).1 (greedyCutStep A t₀).2 := by
  let e : Fin m × Fin n ≃ TensorIndex ![m, n] :=
    { toFun := fun p ↦ fin2Pair (α := fun r ↦ Fin (![m, n] r)) p.1 p.2
      invFun := fun α ↦ (α 0, α 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun α ↦ by funext j; fin_cases j <;> rfl }
  have hmode0 : modeContract (matrixTensorEquiv m n A) (0 : Fin 2) (signPairToFactors s₀ t₀) =
      A *ᵥ signVecToReal t₀ := by
    ext r
    let r' : Fin m := r
    rw [modeContract_apply]
    rw [← Fintype.sum_equiv e (fun p ↦
      if e p 0 = r then
        (matrixTensorEquiv m n A).ofLp (e p) *
          ∏ j ∈ Finset.univ.erase (0 : Fin 2), signBitToReal (signPairToFactors s₀ t₀ j (e p j))
      else 0) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [herase0, Finset.prod_singleton, Matrix.mulVec, dotProduct, signVecToReal_apply]
    change (∑ i : Fin m, ∑ j : Fin n,
        if i = r' then A i j * signBitToReal (t₀ j) else 0) =
      ∑ j : Fin n, A r' j * signBitToReal (t₀ j)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hstep1 :
      axialUpdateMode (matrixTensorEquiv m n A) (0 : Fin 2) (signPairToFactors s₀ t₀) =
        signPairToFactors (greedyCutStep A t₀).1 t₀ := by
    funext j
    fin_cases j
    · change signBitsetOfVec
        (modeContract (matrixTensorEquiv m n A) (0 : Fin 2) (signPairToFactors s₀ t₀)) =
        (greedyCutStep A t₀).1
      rw [hmode0, greedyCutStep_fst]
      rfl
    · rfl
  have hmode1 :
      modeContract (matrixTensorEquiv m n A) (1 : Fin 2)
        (signPairToFactors (greedyCutStep A t₀).1 t₀) =
      Aᵀ *ᵥ signVecToReal (greedyCutStep A t₀).1 := by
    ext c
    let c' : Fin n := c
    rw [modeContract_apply]
    rw [← Fintype.sum_equiv e (fun p ↦
      if e p 1 = c then
        (matrixTensorEquiv m n A).ofLp (e p) *
          ∏ j ∈ Finset.univ.erase (1 : Fin 2),
            signBitToReal (signPairToFactors (greedyCutStep A t₀).1 t₀ j (e p j))
      else 0) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [herase1, Finset.prod_singleton, Matrix.mulVec, dotProduct, signVecToReal_apply]
    change (∑ i : Fin m, ∑ j : Fin n,
        if j = c' then A i j * signBitToReal ((greedyCutStep A t₀).1 i) else 0) =
      ∑ i : Fin m, A i c' * signBitToReal ((greedyCutStep A t₀).1 i)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  change axialUpdateMode (matrixTensorEquiv m n A) (1 : Fin 2)
      (axialUpdateMode (matrixTensorEquiv m n A) (0 : Fin 2) (signPairToFactors s₀ t₀)) = _
  rw [hstep1]
  funext j
  fin_cases j
  · rfl
  · change signBitsetOfVec
      (modeContract (matrixTensorEquiv m n A) (1 : Fin 2)
        (signPairToFactors (greedyCutStep A t₀).1 t₀)) = (greedyCutStep A t₀).2
    rw [hmode1, greedyCutStep_snd]
    rfl

/-! ### Section 5.2: Algorithm 13 (Tensor Greedy Decomposition) -/

/-- One rank-1 orthogonal projection step of Algorithm 13 on tensor remainder `r`:
`r' = r - (⟨s, r⟩ / ∏_i n_i) · s`. -/
noncomputable def tensorGreedyStep {k : ℕ} {n : Fin k → ℕ} (r : Tensor n)
    (s : SignTensorFactors n) : Tensor n :=
  r - (⟪rankOneSignTensor s, r⟫ / ∏ i : Fin k, (n i : ℝ)) • rankOneSignTensor s

/-- Unfolding formula for `tensorGreedyStep`. -/
theorem tensorGreedyStep_def {k : ℕ} {n : Fin k → ℕ} (r : Tensor n) (s : SignTensorFactors n) :
    tensorGreedyStep r s =
      r - (⟪rankOneSignTensor s, r⟫ / ∏ i : Fin k, (n i : ℝ)) • rankOneSignTensor s := by
  rfl

/-- Algorithm 13 orthogonality: the updated remainder `r_{k+1}` is orthogonal to `s_{k+1}`. -/
theorem tensorGreedyStep_orthogonal {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (r : Tensor n) (s : SignTensorFactors n) :
    ⟪tensorGreedyStep r s, rankOneSignTensor s⟫ = 0 := by
  have hprod : ∏ i : Fin k, (n i : ℝ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn i))
  unfold tensorGreedyStep
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm r (rankOneSignTensor s),
    real_inner_self_eq_norm_sq, rankOneSignTensor_norm_sq]
  field_simp [hprod]
  ring

/-- Algorithm 13 Pythagorean residual identity:
`‖r_{k+1}‖₂² = ‖r_k‖₂² - c_{k+1}² / ∏_i n_i` (Section 5.2). -/
theorem tensorGreedyStep_norm_sq {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (r : Tensor n) (s : SignTensorFactors n) :
    ‖tensorGreedyStep r s‖ ^ 2 =
      ‖r‖ ^ 2 - ⟪rankOneSignTensor s, r⟫ ^ 2 / ∏ i : Fin k, (n i : ℝ) := by
  have hprod : ∏ i : Fin k, (n i : ℝ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn i))
  unfold tensorGreedyStep
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm r (rankOneSignTensor s), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, rankOneSignTensor_norm_sq]
  field_simp [hprod]
  ring

/-- Sequence of tensor remainders `r_k` in Algorithm 13 given a sign-tensor oracle. -/
noncomputable def tensorGreedyResidual {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) : ℕ → Tensor n
  | 0 => a
  | j + 1 =>
    let r := tensorGreedyResidual a oracle j
    tensorGreedyStep r (oracle r)

/-- Initial remainder of Algorithm 13 equals the input tensor `a`. -/
theorem tensorGreedyResidual_zero {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) :
    tensorGreedyResidual a oracle 0 = a := by rfl

/-- Width-`w` tensor signed cut decomposition produced by Algorithm 13 (Section 5.2). -/
noncomputable def tensorGreedyDecomp {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) : TensorSignedCutDecomp n w where
  coeffs j :=
    let r := tensorGreedyResidual a oracle j.1
    ⟪rankOneSignTensor (oracle r), r⟫ / ∏ i : Fin k, (n i : ℝ)
  factors j := oracle (tensorGreedyResidual a oracle j.1)

/-- Sign tensor factor `j` produced by Algorithm 13 equals `oracle (r_j)`. -/
theorem tensorGreedyDecomp_factors {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) (j : Fin w) :
    (tensorGreedyDecomp a oracle w).factors j = oracle (tensorGreedyResidual a oracle j.1) := by
  rfl

/-- Algorithm 13 decomposition invariant: `a - ∑_{j < w} (c_j / ∏ n_i) s_j = r_w`. -/
theorem tensorGreedyDecomp_residual_eq {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) :
    (tensorGreedyDecomp a oracle w).residual a = tensorGreedyResidual a oracle w := by
  induction w with
  | zero =>
    rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum]
    simp [tensorGreedyResidual]
  | succ m ih =>
    have hsum :
        (tensorGreedyDecomp a oracle (m + 1)).approxTensor =
          (tensorGreedyDecomp a oracle m).approxTensor +
            (⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle m)),
              tensorGreedyResidual a oracle m⟫ / ∏ i : Fin k, (n i : ℝ)) •
              rankOneSignTensor (oracle (tensorGreedyResidual a oracle m)) := by
      rw [TensorSignedCutDecomp.approxTensor_eq_sum, TensorSignedCutDecomp.approxTensor_eq_sum,
        Fin.sum_univ_castSucc]
      rfl
    rw [TensorSignedCutDecomp.residual_eq_sub, hsum, sub_add_eq_sub_sub,
      ← TensorSignedCutDecomp.residual_eq_sub, ih]
    rfl

/-- Telescoping `L²` residual norm identity for Algorithm 13:
`‖r_w‖₂² = ‖a‖₂² - (∑_{j < w} c_{j+1}²) / ∏_i n_i`. -/
theorem tensorGreedyDecomp_norm_sq {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n) (w : ℕ) :
    ‖tensorGreedyResidual a oracle w‖ ^ 2 =
      ‖a‖ ^ 2 -
        (∑ j : Fin w,
          ⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j.1)),
            tensorGreedyResidual a oracle j.1⟫ ^ 2) / ∏ i : Fin k, (n i : ℝ) := by
  induction w with
  | zero => simp [tensorGreedyResidual]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, add_div]
    change ‖tensorGreedyStep (tensorGreedyResidual a oracle m)
      (oracle (tensorGreedyResidual a oracle m))‖ ^ 2 = _
    rw [tensorGreedyStep_norm_sq hn, ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Exponential convergence of Algorithm 13: if `|c_{j+1}| ≥ α ‖r_j‖₂` for all `j < w`, then
`‖r_w‖₂² ≤ (1 - α² / ∏_i n_i)^w ‖a‖₂²` (Section 5.2). -/
theorem tensorGreedyDecomp_exp_decay {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n)
    (w : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hprop : ∀ j < w,
      α * ‖tensorGreedyResidual a oracle j‖ ≤
        |⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j)),
          tensorGreedyResidual a oracle j⟫|) :
    ‖tensorGreedyResidual a oracle w‖ ^ 2 ≤
      (1 - α ^ 2 / ∏ i : Fin k, (n i : ℝ)) ^ w * ‖a‖ ^ 2 := by
  set P : ℝ := ∏ i : Fin k, (n i : ℝ)
  have hPpos : 0 < P :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hn i)
  refine geometricDecay_of_step (f := fun j ↦ ‖tensorGreedyResidual a oracle j‖ ^ 2)
    (fun j ↦ sq_nonneg _) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
  · change ‖tensorGreedyStep (tensorGreedyResidual a oracle j)
        (oracle (tensorGreedyResidual a oracle j))‖ ^ 2 ≤ _
    rw [tensorGreedyStep_norm_sq hn]
    have hnn : 0 ≤ ⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j)),
        tensorGreedyResidual a oracle j⟫ ^ 2 / P := by positivity
    linarith
  · change ‖tensorGreedyStep (tensorGreedyResidual a oracle j)
        (oracle (tensorGreedyResidual a oracle j))‖ ^ 2 ≤ _
    rw [tensorGreedyStep_norm_sq hn]
    have hsq : (α * ‖tensorGreedyResidual a oracle j‖) ^ 2 ≤
        ⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j)),
          tensorGreedyResidual a oracle j⟫ ^ 2 := by
      simpa [sq, sq_abs] using mul_self_le_mul_self (mul_nonneg hα (norm_nonneg _)) (hprop j hj)
    have hdiv : (α * ‖tensorGreedyResidual a oracle j‖) ^ 2 / P ≤
        ⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j)),
          tensorGreedyResidual a oracle j⟫ ^ 2 / P :=
      div_le_div_of_nonneg_right hsq (le_of_lt hPpos)
    have hrhs : ‖tensorGreedyResidual a oracle j‖ ^ 2 -
        (α * ‖tensorGreedyResidual a oracle j‖) ^ 2 / P =
        (1 - α ^ 2 / P) * ‖tensorGreedyResidual a oracle j‖ ^ 2 := by ring
    linarith

/-- Unconditional exponential decay for Algorithm 13 under a `γ`-approximate tensor signed cut
oracle (for `k > 0` and positive mode sizes `n_i > 0`). -/
theorem approxCut_tensorGreedyDecomp_exp_decay {k : ℕ} {n : Fin k → ℕ}
    (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n)
    (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (happrox : ∀ j < w,
      γ * tensorSignedCutNorm (tensorGreedyResidual a oracle j) ≤
        |⟪rankOneSignTensor (oracle (tensorGreedyResidual a oracle j)),
          tensorGreedyResidual a oracle j⟫|) :
    ‖tensorGreedyResidual a oracle w‖ ^ 2 ≤
      (1 - γ ^ 2 / ∏ i : Fin k, (n i : ℝ)) ^ w * ‖a‖ ^ 2 :=
  tensorGreedyDecomp_exp_decay hn a oracle w hγ fun j hj ↦
    le_trans (mul_le_mul_of_nonneg_left (norm_le_tensorSignedCutNorm hk _) hγ) (happrox j hj)

/-! ### Section 5.3: Algorithm 14 (Tensor Least Squares Decomposition) -/

/-- The `w × w` Gram matrix `S_wᵀ S_w` for rank-1 sign tensors `s₁, ..., s_w ∈ σ(n)`, with
`(a, b)`-entry `∏_i ⟨s_{a, i}, s_{b, i}⟩` (Section 5.3). -/
def tensorGram {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (factors : Fin w → SignTensorFactors n) : Matrix (Fin w) (Fin w) ℝ :=
  Matrix.of fun a b ↦ ∏ i : Fin k, (signVecToReal (factors a i) ⬝ᵥ signVecToReal (factors b i))

/-- Entrywise formula for `tensorGram`. -/
theorem tensorGram_apply {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (factors : Fin w → SignTensorFactors n) (a b : Fin w) :
    tensorGram factors a b =
      ∏ i : Fin k, (signVecToReal (factors a i) ⬝ᵥ signVecToReal (factors b i)) := by rfl

/-- The right-hand side vector `S_wᵀ a ∈ ℝ^w` with `j`-th entry `⟨s_j, a⟩` (Section 5.3). -/
noncomputable def tensorRhs {k : ℕ} {n : Fin k → ℕ} {w : ℕ} (a : Tensor n)
    (factors : Fin w → SignTensorFactors n) : Fin w → ℝ :=
  fun j ↦ ⟪rankOneSignTensor (factors j), a⟫

/-- Normal-equation identity for Algorithm 14:
`((S_wᵀ S_w) c - S_wᵀ a)_j = -⟨s_j, a - ∑_l c_l s_l⟩`. -/
theorem tensorGram_mulVec_sub_rhs {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (factors : Fin w → SignTensorFactors n) (c : Fin w → ℝ) (j : Fin w) :
    (tensorGram factors *ᵥ c) j - tensorRhs a factors j =
      -⟪rankOneSignTensor (factors j), (TensorSignedCutDecomp.mk c factors).residual a⟫ := by
  rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum,
    inner_sub_right, inner_sum]
  have hsum :
      (∑ l : Fin w, ⟪rankOneSignTensor (factors j), c l • rankOneSignTensor (factors l)⟫) =
        ∑ l : Fin w,
          (∏ i : Fin k, (signVecToReal (factors j i) ⬝ᵥ signVecToReal (factors l i))) * c l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_right, rankOneSignTensor_inner]
    ring
  rw [hsum]
  have hgram :
      (tensorGram factors *ᵥ c) j =
        ∑ l : Fin w,
          (∏ i : Fin k, (signVecToReal (factors j i) ⬝ᵥ signVecToReal (factors l i))) * c l := rfl
  rw [hgram]
  change _ - ⟪rankOneSignTensor (factors j), a⟫ = _
  ring

/-- Algorithm 14 orthogonality characterization: `c*` minimizes `‖a - S_w · c‖₂` if and only if
the residual `r = a - S_w · c*` is orthogonal to every `s_j` (Section 5.3). -/
theorem tensorLeastSquares_iff_orthogonal {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (factors : Fin w → SignTensorFactors n) (cOpt : Fin w → ℝ) :
    (∀ c : Fin w → ℝ,
        ‖(TensorSignedCutDecomp.mk cOpt factors).residual a‖ ≤
          ‖(TensorSignedCutDecomp.mk c factors).residual a‖) ↔
      (∀ j : Fin w,
        ⟪rankOneSignTensor (factors j),
          (TensorSignedCutDecomp.mk cOpt factors).residual a⟫ = 0) := by
  set r := (TensorSignedCutDecomp.mk cOpt factors).residual a
  constructor
  · intro hmin j
    by_contra hne
    set u := rankOneSignTensor (factors j)
    set α := ⟪u, r⟫
    have hα : α ≠ 0 := hne
    have hupos : 0 < ‖u‖ ^ 2 := by
      have hu0 : ‖u‖ ^ 2 ≠ 0 := by
        intro hz
        have hueq : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
        apply hα
        dsimp only [α]
        rw [hueq, inner_zero_left]
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu0)
    let δ : ℝ := α / ‖u‖ ^ 2
    let c' : Fin w → ℝ := Function.update cOpt j (cOpt j + δ)
    have hres' : (TensorSignedCutDecomp.mk c' factors).residual a = r - δ • u := by
      rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum]
      have hdiff :
          (∑ l : Fin w, c' l • rankOneSignTensor (factors l)) -
          (∑ l : Fin w, cOpt l • rankOneSignTensor (factors l)) = δ • u := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ l : Fin w,
            c' l • rankOneSignTensor (factors l) - cOpt l • rankOneSignTensor (factors l) =
              if l = j then δ • u else 0 := by
          intro l
          by_cases hl : l = j
          · subst hl; simp [c', u, add_smul]
          · simp [c', hl]
        simp_rw [hterm]
        simp
      have hsum' :
          (∑ l : Fin w, c' l • rankOneSignTensor (factors l)) =
          (∑ l : Fin w, cOpt l • rankOneSignTensor (factors l)) + δ • u := by
        rw [← hdiff, add_sub_cancel]
      rw [hsum', sub_add_eq_sub_sub, ← TensorSignedCutDecomp.approxTensor_eq_sum
        (TensorSignedCutDecomp.mk cOpt factors), ← TensorSignedCutDecomp.residual_eq_sub]
    have hsq' : ‖(TensorSignedCutDecomp.mk c' factors).residual a‖ ^ 2 =
        ‖r‖ ^ 2 - α ^ 2 / ‖u‖ ^ 2 := by
      rw [hres', ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_comm u r, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      dsimp only [δ, α]
      have hneu : ‖u‖ ^ 2 ≠ 0 := ne_of_gt hupos
      field_simp [hneu]
      ring
    have hlt : ‖(TensorSignedCutDecomp.mk c' factors).residual a‖ ^ 2 < ‖r‖ ^ 2 := by
      rw [hsq']
      have hpos : 0 < α ^ 2 / ‖u‖ ^ 2 := div_pos (sq_pos_of_ne_zero hα) hupos
      linarith
    have hle := hmin c'
    nlinarith [norm_nonneg r, norm_nonneg ((TensorSignedCutDecomp.mk c' factors).residual a)]
  · intro horth c
    let diff : Tensor n :=
      (TensorSignedCutDecomp.mk cOpt factors).approxTensor -
        (TensorSignedCutDecomp.mk c factors).approxTensor
    have hsplit : (TensorSignedCutDecomp.mk c factors).residual a = r + diff := by
      rw [TensorSignedCutDecomp.residual_eq_sub]
      dsimp only [r, diff]
      rw [TensorSignedCutDecomp.residual_eq_sub]
      abel
    have hinner0 : ⟪r, diff⟫ = 0 := by
      have hdiff_eq : diff =
          ∑ j : Fin w, (cOpt j - c j) • rankOneSignTensor (factors j) := by
        dsimp only [diff]
        rw [TensorSignedCutDecomp.approxTensor_eq_sum, TensorSignedCutDecomp.approxTensor_eq_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      rw [hdiff_eq, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm, horth j, mul_zero]
    have hsq : ‖(TensorSignedCutDecomp.mk c factors).residual a‖ ^ 2 = ‖r‖ ^ 2 + ‖diff‖ ^ 2 := by
      rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm r diff, hinner0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    nlinarith [norm_nonneg r, norm_nonneg ((TensorSignedCutDecomp.mk c factors).residual a),
      sq_nonneg ‖diff‖]

/-- Algorithm 14 normal-equation characterization: `c*` solves the tensor least-squares step
if and only if `(S_wᵀ S_w) c* = S_wᵀ a` (Section 5.3). -/
theorem tensorLeastSquares_iff_normal_eq {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (factors : Fin w → SignTensorFactors n) (cOpt : Fin w → ℝ) :
    (∀ c : Fin w → ℝ,
        ‖(TensorSignedCutDecomp.mk cOpt factors).residual a‖ ≤
          ‖(TensorSignedCutDecomp.mk c factors).residual a‖) ↔
      tensorGram factors *ᵥ cOpt = tensorRhs a factors := by
  rw [tensorLeastSquares_iff_orthogonal]
  constructor
  · intro horth
    ext j
    have h := tensorGram_mulVec_sub_rhs a factors cOpt j
    rw [horth j, neg_zero] at h
    linarith
  · intro hnorm j
    have h := tensorGram_mulVec_sub_rhs a factors cOpt j
    have hj : (tensorGram factors *ᵥ cOpt) j = tensorRhs a factors j := congrFun hnorm j
    linarith

/-- Existence of a tensor least-squares minimizer `c* ∈ ℝ^w` realizing the orthogonal
projection onto `range(S_w)ᗮ` (Section 5.3). -/
theorem exists_tensorLeastSquares_minimizer {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (factors : Fin w → SignTensorFactors n) :
    ∃ cOpt : Fin w → ℝ,
      (∀ c : Fin w → ℝ,
        ‖(TensorSignedCutDecomp.mk cOpt factors).residual a‖ ≤
          ‖(TensorSignedCutDecomp.mk c factors).residual a‖) ∧
      (TensorSignedCutDecomp.mk cOpt factors).residual a =
        (LinearMap.range (tensorDesignOp factors))ᗮ.starProjection a := by
  set X := tensorDesignOp factors
  set K := LinearMap.range X
  obtain ⟨cVec, hcVec⟩ := LinearMap.mem_range.mp (Submodule.starProjection_apply_mem K a)
  refine ⟨cVec.ofLp, ?_, ?_⟩
  · rw [tensorLeastSquares_iff_orthogonal]
    intro j
    have horth_K : a - K.starProjection a ∈ Kᗮ :=
      Submodule.sub_starProjection_mem_orthogonal a
    have huj : rankOneSignTensor (factors j) ∈ K := by
      refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), ?_⟩
      rw [tensorDesignOp_apply]
      change ∑ i : Fin w, (Pi.single j (1 : ℝ) : Fin w → ℝ) i • _ = _
      simp [Pi.single_apply]
    have hres_eq :
        (TensorSignedCutDecomp.mk cVec.ofLp factors).residual a = a - K.starProjection a := by
      rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum,
        ← tensorDesignOp_apply factors cVec, hcVec]
    rw [hres_eq]
    exact horth_K _ huj
  · have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K) a
    rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum,
      ← tensorDesignOp_apply factors cVec, hcVec]
    exact (eq_sub_of_add_eq' hsum).symm

/-- Monotonicity of Algorithm 14 residual error as the width grows from `w` to `w + 1`. -/
theorem tensorLeastSquares_residual_monotone {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (factors : Fin (w + 1) → SignTensorFactors n)
    (cPrev : Fin w → ℝ) (cNext : Fin (w + 1) → ℝ)
    (hmin : ∀ c : Fin (w + 1) → ℝ,
      ‖(TensorSignedCutDecomp.mk cNext factors).residual a‖ ≤
        ‖(TensorSignedCutDecomp.mk c factors).residual a‖) :
    ‖(TensorSignedCutDecomp.mk cNext factors).residual a‖ ≤
      ‖(TensorSignedCutDecomp.mk cPrev (fun j ↦ factors j.castSucc)).residual a‖ := by
  let cPad : Fin (w + 1) → ℝ := Fin.snoc cPrev 0
  have hpad :
      (TensorSignedCutDecomp.mk cPad factors).residual a =
        (TensorSignedCutDecomp.mk cPrev (fun j ↦ factors j.castSucc)).residual a := by
    rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.residual_eq_sub,
      TensorSignedCutDecomp.approxTensor_eq_sum, TensorSignedCutDecomp.approxTensor_eq_sum,
      Fin.sum_univ_castSucc]
    simp [cPad]
  rw [← hpad]
  exact hmin cPad

/-- Single-variable equivalence: fixing previous coefficients `c₁, ..., c_m` and varying only
`c_{m+1}` in Algorithm 14 recovers the exact step of Algorithm 13. -/
theorem tensorLeastSquares_single_var_eq_greedy {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    {m : ℕ} (a : Tensor n) (prev : TensorSignedCutDecomp n m) (s : SignTensorFactors n) :
    let r := prev.residual a
    let αOpt := ⟪rankOneSignTensor s, r⟫ / ∏ i : Fin k, (n i : ℝ)
    (∀ α : ℝ, ‖tensorGreedyStep r s‖ ≤ ‖r - α • rankOneSignTensor s‖) ∧
      r - αOpt • rankOneSignTensor s = tensorGreedyStep r s := by
  intro r αOpt
  refine ⟨fun α ↦ ?_, rfl⟩
  have hsplit : r - α • rankOneSignTensor s =
      tensorGreedyStep r s + (αOpt - α) • rankOneSignTensor s := by
    unfold tensorGreedyStep
    dsimp only [αOpt]
    rw [sub_smul]
    abel
  have horth : ⟪tensorGreedyStep r s, (αOpt - α) • rankOneSignTensor s⟫ = 0 := by
    rw [real_inner_smul_right, tensorGreedyStep_orthogonal hn r s, mul_zero]
  have hsq : ‖r - α • rankOneSignTensor s‖ ^ 2 =
      ‖tensorGreedyStep r s‖ ^ 2 + ‖(αOpt - α) • rankOneSignTensor s‖ ^ 2 := by
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (tensorGreedyStep r s) ((αOpt - α) • rankOneSignTensor s), horth,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  nlinarith [norm_nonneg (tensorGreedyStep r s), norm_nonneg (r - α • rankOneSignTensor s),
    sq_nonneg ‖(αOpt - α) • rankOneSignTensor s‖]

/-- Algorithm 14 never has larger `L²` residual norm than Algorithm 13 on the same sign
tensor factors. -/
theorem tensorLeastSquares_le_greedy {k : ℕ} {n : Fin k → ℕ} {w : ℕ}
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n) (cOpt : Fin w → ℝ)
    (hmin : ∀ c : Fin w → ℝ,
      ‖(TensorSignedCutDecomp.mk cOpt (tensorGreedyDecomp a oracle w).factors).residual a‖ ≤
        ‖(TensorSignedCutDecomp.mk c (tensorGreedyDecomp a oracle w).factors).residual a‖) :
    ‖(TensorSignedCutDecomp.mk cOpt (tensorGreedyDecomp a oracle w).factors).residual a‖ ≤
      ‖tensorGreedyResidual a oracle w‖ := by
  rw [← tensorGreedyDecomp_residual_eq a oracle w]
  exact hmin (tensorGreedyDecomp a oracle w).coeffs

/-- Pairwise-orthogonal equivalence: when the rank-1 sign tensors `s₁, ..., s_w` produced by
Algorithm 13 are pairwise orthogonal, Algorithm 13 and Algorithm 14 yield the exact same
coefficients and residual (Section 5.3). -/
theorem tensorLeastSquares_eq_greedy_of_pairwise_orthogonal {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) {w : ℕ} (a : Tensor n) (oracle : Tensor n → SignTensorFactors n)
    (horth : ∀ i j : Fin w, i ≠ j →
      ⟪rankOneSignTensor ((tensorGreedyDecomp a oracle w).factors i),
        rankOneSignTensor ((tensorGreedyDecomp a oracle w).factors j)⟫ = 0) :
    let D := tensorGreedyDecomp a oracle w
    (∀ j : Fin w, D.coeffs j = ⟪rankOneSignTensor (D.factors j), a⟫ / ∏ i : Fin k, (n i : ℝ)) ∧
    (∀ c : Fin w → ℝ,
      ‖D.residual a‖ ≤ ‖(TensorSignedCutDecomp.mk c D.factors).residual a‖) := by
  intro D
  have hcoeff : ∀ j : Fin w,
      D.coeffs j = ⟪rankOneSignTensor (D.factors j), a⟫ / ∏ i : Fin k, (n i : ℝ) := by
    intro j
    have hres_j : tensorGreedyResidual a oracle j.1 =
        a - ∑ l : Fin j.1,
          D.coeffs ⟨l.1, lt_trans l.2 j.2⟩ •
            rankOneSignTensor (D.factors ⟨l.1, lt_trans l.2 j.2⟩) := by
      rw [← tensorGreedyDecomp_residual_eq a oracle j.1, TensorSignedCutDecomp.residual_eq_sub,
        TensorSignedCutDecomp.approxTensor_eq_sum]
      rfl
    have hinner_eq :
        ⟪rankOneSignTensor (D.factors j), tensorGreedyResidual a oracle j.1⟫ =
          ⟪rankOneSignTensor (D.factors j), a⟫ := by
      rw [hres_j, inner_sub_right, inner_sum]
      have hzero :
          (∑ l : Fin j.1,
            ⟪rankOneSignTensor (D.factors j),
              D.coeffs ⟨l.1, lt_trans l.2 j.2⟩ •
                rankOneSignTensor (D.factors ⟨l.1, lt_trans l.2 j.2⟩)⟫) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [real_inner_smul_right]
        have hne : j ≠ ⟨l.1, lt_trans l.2 j.2⟩ := fun heq ↦
          ne_of_gt l.2 (congrArg Fin.val heq)
        rw [horth j ⟨l.1, lt_trans l.2 j.2⟩ hne, mul_zero]
      linarith
    change ⟪rankOneSignTensor (D.factors j), tensorGreedyResidual a oracle j.1⟫ /
      ∏ i : Fin k, (n i : ℝ) = _
    rw [hinner_eq]
  refine ⟨hcoeff, ?_⟩
  have hDmk : D = TensorSignedCutDecomp.mk D.coeffs D.factors := rfl
  rw [hDmk, tensorLeastSquares_iff_normal_eq]
  ext i
  change ∑ j : Fin w,
      (∏ r : Fin k, (signVecToReal (D.factors i r) ⬝ᵥ signVecToReal (D.factors j r))) *
        D.coeffs j = ⟪rankOneSignTensor (D.factors i), a⟫
  have hdiag : ∀ j : Fin w,
      (∏ r : Fin k, (signVecToReal (D.factors i r) ⬝ᵥ signVecToReal (D.factors j r))) *
        D.coeffs j =
      if j = i then ⟪rankOneSignTensor (D.factors i), a⟫ else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hprod : ∏ r : Fin k, (n r : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn r))
      simp only [↓reduceIte, dotProduct_signVecToReal_self]
      rw [hcoeff j]
      field_simp [hprod]
    · simp only [hji, ↓reduceIte]
      have h0 := horth i j (Ne.symm hji)
      rw [rankOneSignTensor_inner] at h0
      rw [h0, zero_mul]
  simp_rw [hdiag]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

end Papers.arxiv_2410_01799
