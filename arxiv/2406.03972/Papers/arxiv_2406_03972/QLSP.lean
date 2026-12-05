module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2406_03972.MainTheorems
public import Papers.arxiv_2406_03972.EigenstateFiltering
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Application: Quantum Linear Systems Problem (Section 4.2 & Appendix C.2)

This module formalizes Section 4.2 (`main.tex:403-446`) and Appendix C.2 (`main.tex:660-697`) of
Cunningham and Roland (`arXiv:2406.03972`): the HHL Hermitian dilation preserving condition number
`κ`, the linear interpolation Hamiltonian `H(s)` of Subaşı–Somma–Orsucci, exact `0`-eigenspace and
spectral gap lower bound `Δ(s) = √((1 - s)² + (s / κ)²)`, derivative bound `|Δ'(s)| ≤ √(1 + κ⁻²)`,
**Lemma 10**, and constant-rate `O(κ log κ)`, adaptive-rate `O(ε⁻¹ κ)`,
and eigenstate-filtered `O(κ log(ε⁻¹))` complexity corollaries.

## Main definitions

* `Papers.arxiv_2406_03972.hhlDilation`: HHL Hermitian block dilation `[[0, A], [Aᴴ, 0]]`.
* `Papers.arxiv_2406_03972.qlspGap`: QLSP spectral gap lower bound `√((1 - s)² + (s / κ)²)`.
* `Papers.arxiv_2406_03972.qlspHam`: QLSP interpolation Hamiltonian `H(s) = (1 - s)H₀ + sH₁`.

## Main results

* `Papers.arxiv_2406_03972.lemma_QLSP_gt_one`, `lemma_QLSP_one`, `lemma_QLSP_isBigO` (Lemma 10).
* `Papers.arxiv_2406_03972.qlsp_constantRate_complexity`, `qlsp_adaptiveRate_complexity`,
  `qlsp_eigenstateFiltered_complexity`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators Kronecker
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

/-! ### Helper lemmas for elementary `rpow` and `1/u` integrals -/

section IntegralHelpers

private lemma integral_one_div_rpow_le {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 1 < p) :
    ∫ u in a..b, 1 / u ^ p ≤ (1 / (p - 1)) * a ^ (1 - p) := by
  have hcongr : ∀ u ∈ Set.uIcc a b, 1 / u ^ p = u ^ (-p) := fun u _ => by
    rw [one_div, Real.rpow_neg (by
      rw [Set.uIcc_of_le hab] at *; exact le_trans (le_of_lt ha) ‹u ∈ Set.Icc a b›.1)]
  rw [intervalIntegral.integral_congr hcongr]
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
  have hne : (-p : ℝ) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, h0_not_mem⟩)]
  have hneg : -p + 1 = -(p - 1) := by ring
  have hpos_b : 0 ≤ b ^ (1 - p) := Real.rpow_nonneg (le_trans (le_of_lt ha) hab) _
  have hpos_den : 0 < p - 1 := sub_pos.mpr hp
  calc
    (b ^ (-p + 1) - a ^ (-p + 1)) / (-p + 1)
        = (a ^ (1 - p) - b ^ (1 - p)) / (p - 1) := by
          rw [show -p + 1 = 1 - p by ring, show (1 - p : ℝ) = -(p - 1) by ring, div_neg,
            ← neg_div, neg_sub]
    _ ≤ a ^ (1 - p) / (p - 1) := by
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos_den)
    _ = (1 / (p - 1)) * a ^ (1 - p) := by ring

private lemma integral_one_div_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / u = Real.log (b / a) := by
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
  simp_rw [one_div]
  exact integral_inv h0_not_mem

private lemma contDiffOn_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) :
    ContDiffOn ℝ 2 (fun s : ℝ => ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ => (1 - s : ℝ) • H₀ + s • H₁) := by
    have ha : ContDiff ℝ 2 (fun s : ℝ => (1 - s : ℝ)) := contDiff_const.sub contDiff_id
    have hb : ContDiff ℝ 2 (fun s : ℝ => s) := contDiff_id
    exact (ha.smul contDiff_const).add (hb.smul contDiff_const)
  have heq : (fun s : ℝ => ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁) =
      fun s : ℝ => (1 - s : ℝ) • H₀ + s • H₁ := by
    funext s; ext i j; simp [Complex.real_smul]
  rw [heq]
  exact h1.contDiffOn

private lemma pathDeriv_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathDeriv (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) s = H₁ - H₀ := by
  have heq : (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) =
      fun t : ℝ => (1 - t : ℝ) • H₀ + t • H₁ := by
    funext t; ext i j; simp [Complex.real_smul]
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ => (1 - t : ℝ) • H₀) ((0 - 1 : ℝ) • H₀) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const H₀
  have hd2 : HasDerivAt (fun t : ℝ => t • H₁) ((1 : ℝ) • H₁) s :=
    (hasDerivAt_id s).smul_const H₁
  have hd : HasDerivAt (fun t : ℝ => (1 - t : ℝ) • H₀ + t • H₁) (H₁ - H₀) s := by
    convert hd1.add hd2 using 1
    simp [sub_eq_add_neg, add_comm]
  exact pathDeriv_eq_of_hasDerivAt hs hd

private lemma pathDeriv₂_linear_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ H₁ : Matrix ι ι ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathDeriv₂ (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁) s = 0 := by
  have hd : HasDerivWithinAt
      (pathDeriv (fun t : ℝ => ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁)) 0 (Set.Icc (0 : ℝ) 1) s :=
    (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (H₁ - H₀)).congr
      (fun t ht => pathDeriv_linear_interp H₀ H₁ ht) (pathDeriv_linear_interp H₀ H₁ hs)
  exact pathDeriv₂_eq_of_hasDerivWithinAt hs hd

end IntegralHelpers

/-! ### Section 4.2 & Appendix C.2: Quantum Linear Systems Problem (QLSP) -/

section QLSP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HHL Hermitian block dilation `[[0, A], [Aᴴ, 0]]` on `ι ⊕ ι` (`main.tex:406`). -/
@[expose] public def hhlDilation (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

omit [Fintype ι] [DecidableEq ι] in
/-- The HHL dilation `[[0, A], [Aᴴ, 0]]` is always Hermitian. -/
public theorem hhlDilation_isHermitian (A : Matrix ι ι ℂ) : (hhlDilation A).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [hhlDilation, Matrix.conjTranspose_apply]

/-- Inverse of the HHL dilation: if `A * B = 1` and `B * A = 1`, then
`hhlDilation A * hhlDilation Bᴴ = 1` and `hhlDilation Bᴴ * hhlDilation A = 1` (`main.tex:406`). -/
public theorem hhlDilation_mul_inv {A B : Matrix ι ι ℂ} (hAB : A * B = 1) (hBA : B * A = 1) :
    hhlDilation A * hhlDilation Bᴴ = 1 ∧ hhlDilation Bᴴ * hhlDilation A = 1 := by
  have hB'A' : Bᴴ * Aᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hAB
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h
  have hA'B' : Aᴴ * Bᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hBA
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h
  constructor
  · simp [hhlDilation, Matrix.fromBlocks_multiply, Matrix.conjTranspose_conjTranspose, hAB, hA'B',
      Matrix.fromBlocks_one]
  · simp [hhlDilation, Matrix.fromBlocks_multiply, Matrix.conjTranspose_conjTranspose, hBA, hB'A',
      Matrix.fromBlocks_one]

/-- The HHL dilation preserves the `ℓ²` operator norm: `‖hhlDilation A‖ = ‖A‖` (`main.tex:406`). -/
public theorem hhlDilation_opNorm_eq (A : Matrix ι ι ℂ) : ‖hhlDilation A‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v (Sum.inl i))
    let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v (Sum.inr i))
    have hv_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x, y]
    have hAv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Matrix.ofLp_toEuclideanCLM]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp [hhlDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp [hhlDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x]
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ≤ ‖A‖ * ‖y‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM A]; exact ContinuousLinearMap.le_opNorm _ y
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ x‖ ≤ ‖A‖ * ‖x‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose A, ← Matrix.l2_opNorm_toEuclideanCLM Aᴴ]
      exact ContinuousLinearMap.le_opNorm _ x
    have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
      rw [hAv_sq, mul_pow, hv_sq, mul_add]
      have h1' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖y‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) h1
        rw [← sq, ← sq, mul_pow] at this; exact this
      have h2' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) h2
        rw [← sq, ← sq, mul_pow] at this; exact this
      linarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg (norm_nonneg A) (norm_nonneg v))
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hhlDilation A)) fun y => ?_
    let v : EuclideanSpace ℂ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim 0 (fun i => y i))
    have hv_norm : ‖v‖ = ‖y‖ := by
      have hsq : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v]
      nlinarith [norm_nonneg v, norm_nonneg y]
    have hAv_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Matrix.ofLp_toEuclideanCLM]
        have h1 : ∀ i : ι, ((hhlDilation A) *ᵥ v.ofLp) (Sum.inl i) = (A *ᵥ y.ofLp) i := fun i => by
          simp [hhlDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v]
        simp_rw [h1]
        have hnn : 0 ≤ ∑ x : ι, ‖((hhlDilation A) *ᵥ v.ofLp) (Sum.inr x)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A y),
        norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v)]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hhlDilation A) v‖ := hAv_le
      _ ≤ ‖hhlDilation A‖ * ‖v‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM (hhlDilation A)]
            exact ContinuousLinearMap.le_opNorm _ v
      _ = ‖hhlDilation A‖ * ‖y‖ := by rw [hv_norm]

/-- The HHL dilation preserves the condition number `κ = ‖A‖ * ‖A⁻¹‖` and maps `(0, A⁻¹ b)` to
`(b, 0)` (`main.tex:406`). -/
public theorem hhlDilation_cond_and_solution {A B : Matrix ι ι ℂ}
    (hAB : A * B = 1) (b : ι → ℂ) :
    ‖hhlDilation A‖ * ‖hhlDilation Bᴴ‖ = ‖A‖ * ‖B‖ ∧
    (hhlDilation A).mulVec (Sum.elim 0 (B.mulVec b)) = Sum.elim b 0 := by
  refine ⟨by rw [hhlDilation_opNorm_eq, hhlDilation_opNorm_eq, Matrix.l2_opNorm_conjTranspose], ?_⟩
  ext x
  cases x with
  | inl i =>
    have hmul : (A.mulVec (B.mulVec b)) i = b i := by
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    simpa [hhlDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hmul
  | inr i =>
    simp [hhlDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- QLSP spectral gap lower bound (`main.tex:416`, `\eqref{LinSysGap}`):
`Δ(s) = √((1 - s)² + (s / κ)²)` for condition number `κ ≥ 1`. -/
@[expose] public noncomputable def qlspGap (κ s : ℝ) : ℝ :=
  Real.sqrt ((1 - s) ^ 2 + (s / κ) ^ 2)

/-- Lower bound `1 / √(κ² + 1) ≤ qlspGap κ s` for all `κ > 0` and `s : ℝ` (`main.tex:417`). -/
public lemma qlspGap_ge_inv_sqrt {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    1 / Real.sqrt (κ ^ 2 + 1) ≤ qlspGap κ s := by
  have hκ2_pos : 0 < κ ^ 2 + 1 := by positivity
  have hrad : 1 / (κ ^ 2 + 1) ≤ (1 - s) ^ 2 + (s / κ) ^ 2 := by
    rw [div_le_iff₀ hκ2_pos]
    have hid : ((1 - s) ^ 2 + (s / κ) ^ 2) * (κ ^ 2 + 1) =
        1 + ((κ + κ⁻¹) * s - κ) ^ 2 := by
      field_simp [ne_of_gt hκ]; ring
    rw [hid]
    linarith [sq_nonneg ((κ + κ⁻¹) * s - κ)]
  unfold qlspGap
  calc
    1 / Real.sqrt (κ ^ 2 + 1) = Real.sqrt (1 / (κ ^ 2 + 1)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ Real.sqrt ((1 - s) ^ 2 + (s / κ) ^ 2) := Real.sqrt_le_sqrt hrad

/-- Lower bound `1 / (2 κ) ≤ 1 / √(κ² + 1) ≤ qlspGap κ s` for all `κ ≥ 1` (`main.tex:417`). -/
public lemma qlspGap_ge_inv_two_kappa {κ : ℝ} (hκ : 1 ≤ κ) (s : ℝ) :
    1 / (2 * κ) ≤ qlspGap κ s := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hle : Real.sqrt (κ ^ 2 + 1) ≤ 2 * κ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle).trans
    (qlspGap_ge_inv_sqrt hκ_pos s)

/-- Upper bound `qlspGap κ s ≤ 1` for `κ ≥ 1` and `s ∈ [0, 1]`. -/
public lemma qlspGap_le_one {κ s : ℝ} (hκ : 1 ≤ κ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    qlspGap κ s ≤ 1 := by
  unfold qlspGap
  rw [Real.sqrt_le_one]
  have hs_div : (s / κ) ^ 2 ≤ s ^ 2 := by
    have h1 : 0 ≤ s / κ := div_nonneg hs.1 (by linarith)
    have h2 : s / κ ≤ s := div_le_self hs.1 hκ
    nlinarith
  have h0 : 0 ≤ 2 * s * (1 - s) := by have := hs.1; have := hs.2; nlinarith
  nlinarith

/-- Continuity of `qlspGap κ` on `ℝ`. -/
public lemma qlspGap_continuous (κ : ℝ) : Continuous (qlspGap κ) := by
  unfold qlspGap
  fun_prop

/-- Exact derivative and bound `|Δ'(s)| ≤ √(1 + κ⁻²)` for `qlspGap κ` (`main.tex:437-443`). -/
public theorem qlspGap_deriv_abs_le {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |pathDeriv (qlspGap κ) s| ≤ Real.sqrt (1 + 1 / κ ^ 2) := by
  have hΔ_pos : 0 < qlspGap κ s :=
    lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
      (qlspGap_ge_inv_sqrt hκ s)
  have hrad_pos : 0 < (1 - s) ^ 2 + (s / κ) ^ 2 := by
    have h1 : 0 < 1 / (κ ^ 2 + 1) := by positivity
    have h2 := qlspGap_ge_inv_sqrt hκ s
    have hsq : qlspGap κ s ^ 2 = (1 - s) ^ 2 + (s / κ) ^ 2 := by
      unfold qlspGap; exact Real.sq_sqrt (by positivity)
    nlinarith
  have hg : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 + (t / κ) ^ 2)
      (2 * (s - 1 + s / κ ^ 2)) s := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - s) * (-1)) s :=
      (((hasDerivAt_id s).const_sub (1 : ℝ)).pow 2).congr_deriv (by dsimp only [id_eq]; ring)
    have h2 : HasDerivAt (fun t : ℝ => (t / κ) ^ 2) (2 * (s / κ) * (1 / κ)) s :=
      (((hasDerivAt_id s).div_const κ).pow 2).congr_deriv (by dsimp only [id_eq]; ring)
    exact (h1.add h2).congr_deriv (by field_simp [ne_of_gt hκ]; ring)
  have hd : HasDerivAt (qlspGap κ) ((s - 1 + s / κ ^ 2) / qlspGap κ s) s := by
    unfold qlspGap
    exact (hg.sqrt (ne_of_gt hrad_pos)).congr_deriv (by ring)
  have hpd : pathDeriv (qlspGap κ) s = (s - 1 + s / κ ^ 2) / qlspGap κ s :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)
  rw [hpd, abs_div, abs_of_pos hΔ_pos, div_le_iff₀ hΔ_pos]
  have hsq_le : (s - 1 + s / κ ^ 2) ^ 2 ≤ (Real.sqrt (1 + 1 / κ ^ 2) * qlspGap κ s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hΔsq : qlspGap κ s ^ 2 = (1 - s) ^ 2 + (s / κ) ^ 2 := by
      unfold qlspGap; exact Real.sq_sqrt (by positivity)
    rw [hΔsq]
    have hdiff : (1 + 1 / κ ^ 2) * ((1 - s) ^ 2 + (s / κ) ^ 2) - (s - 1 + s / κ ^ 2) ^ 2 =
        1 / κ ^ 2 := by field_simp [ne_of_gt hκ]; ring
    have hnn : 0 ≤ 1 / κ ^ 2 := by positivity
    linarith
  nlinarith [sq_abs (s - 1 + s / κ ^ 2), abs_nonneg (s - 1 + s / κ ^ 2),
    mul_nonneg (Real.sqrt_nonneg (1 + 1 / κ ^ 2)) (le_of_lt hΔ_pos)]

/-- **Lemma 10 (`p > 1` case)** (`\label{lemma:QLSP}`, `main.tex:420-424, 664-697`):
For all `p > 1` and `κ ≥ 1`,
`∫₀¹ Δ(s)^{-p} ds ≤ (2^{p/2} + 1 / (p - 1)) * κ^{p - 1}`. -/
public theorem lemma_QLSP_gt_one {κ p : ℝ} (hκ : 1 ≤ κ) (hp : 1 < p) :
    ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s ^ p ≤ (2 ^ (p / 2) + 1 / (p - 1)) * κ ^ (p - 1) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hΔ_pos : ∀ s : ℝ, 0 < qlspGap κ s := fun s =>
    lt_of_lt_of_le (by positivity) (qlspGap_ge_inv_two_kappa hκ s)
  have hf_cont : Continuous (fun s : ℝ => 1 / qlspGap κ s ^ p) :=
    continuous_const.div ((qlspGap_continuous κ).rpow_const fun s => Or.inl (ne_of_gt (hΔ_pos s)))
      fun s => ne_of_gt (Real.rpow_pos_of_pos (hΔ_pos s) _)
  let c : ℝ := 1 - 1 / κ
  have hc0 : 0 ≤ c := sub_nonneg.mpr (div_le_one_of_le₀ hκ (le_of_lt hκ_pos))
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith [div_pos zero_lt_one hκ_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 c) (hf_cont.intervalIntegrable c 1)]
  -- Piece 1 on `[0, 1 - 1/κ]`: `qlspGap κ s ≥ 1 - s ≥ 1/κ`
  have hI1 : ∫ s in (0 : ℝ)..c, 1 / qlspGap κ s ^ p ≤ (1 / (p - 1)) * κ ^ (p - 1) := by
    have h1s_pos_of_mem : ∀ s ∈ Set.Icc (0 : ℝ) c, 0 < 1 - s := fun s hs => by
      have h1 : 1 / κ ≤ 1 - s := by dsimp only [c] at hs; linarith [hs.2]
      exact lt_of_lt_of_le (div_pos zero_lt_one hκ_pos) h1
    have hu_cont : ContinuousOn (fun s : ℝ => 1 / (1 - s) ^ p) (Set.Icc 0 c) :=
      continuousOn_const.div
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
          Or.inl (ne_of_gt (h1s_pos_of_mem s hs)))
        fun s hs => ne_of_gt (Real.rpow_pos_of_pos (h1s_pos_of_mem s hs) _)
    have hle1 : ∫ s in (0 : ℝ)..c, 1 / qlspGap κ s ^ p ≤
        ∫ s in (0 : ℝ)..c, 1 / (1 - s) ^ p := by
      refine intervalIntegral.integral_mono_on hc0 (hf_cont.intervalIntegrable _ _)
        ((hu_cont.mono (by rw [Set.uIcc_of_le hc0])).intervalIntegrable) fun s hs => ?_
      have h1s_pos : 0 < 1 - s := h1s_pos_of_mem s hs
      have hge : 1 - s ≤ qlspGap κ s := by
        unfold qlspGap
        calc
          1 - s = Real.sqrt ((1 - s) ^ 2) := (Real.sqrt_sq (le_of_lt h1s_pos)).symm
          _ ≤ Real.sqrt ((1 - s) ^ 2 + (s / κ) ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg (s / κ)])
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1s_pos _) ?_
      exact Real.rpow_le_rpow (le_of_lt h1s_pos) hge (by linarith)
    have hsub : ∫ s in (0 : ℝ)..c, 1 / (1 - s) ^ p = ∫ u in (1 / κ)..1, 1 / u ^ p := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => 1 / u ^ p) (1 : ℝ) (a := (0 : ℝ)) (b := c)
      simpa [c] using h
    have hbound := integral_one_div_rpow_le (div_pos zero_lt_one hκ_pos)
      (div_le_one_of_le₀ hκ (le_of_lt hκ_pos)) hp
    have hpow : (1 / κ) ^ (1 - p) = κ ^ (p - 1) := by
      rw [one_div, Real.inv_rpow (le_of_lt hκ_pos), ← Real.rpow_neg (le_of_lt hκ_pos)]
      congr 1; ring
    rw [hsub] at hle1
    rw [hpow] at hbound
    exact hle1.trans hbound
  -- Piece 2 on `[1 - 1/κ, 1]` (length `1/κ`): `qlspGap κ s ≥ 1 / (√2 κ)`
  have hI2 : ∫ s in c..1, 1 / qlspGap κ s ^ p ≤ 2 ^ (p / 2) * κ ^ (p - 1) := by
    have hlow : ∀ s : ℝ, 1 / (Real.sqrt 2 * κ) ≤ qlspGap κ s := fun s => by
      have hle : Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt 2 * κ := by
        calc
          Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt (2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = Real.sqrt 2 * κ := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hκ_pos)]
      exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle).trans
        (qlspGap_ge_inv_sqrt hκ_pos s)
    have hpos_m : 0 < 1 / (Real.sqrt 2 * κ) := by positivity
    calc
      ∫ s in c..1, 1 / qlspGap κ s ^ p
          ≤ ∫ _ in c..1, 1 / (1 / (Real.sqrt 2 * κ)) ^ p := by
            refine intervalIntegral.integral_mono_on hc1 (hf_cont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun s _ => ?_
            refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos_m _) ?_
            exact Real.rpow_le_rpow (le_of_lt hpos_m) (hlow s) (by linarith)
      _ = (1 - c) * (1 / (1 / (Real.sqrt 2 * κ)) ^ p) := by simp
      _ = 2 ^ (p / 2) * κ ^ (p - 1) := by
            have h1c : 1 - c = κ⁻¹ := by dsimp only [c]; rw [sub_sub_cancel, one_div]
            rw [h1c, one_div, one_div, Real.inv_rpow (by positivity), inv_inv,
              Real.mul_rpow (Real.sqrt_nonneg 2) (le_of_lt hκ_pos),
              Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (1 / 2 : ℝ) * p = p / 2 by ring]
            have hκp : κ⁻¹ * κ ^ p = κ ^ (p - 1) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hκ_pos]; congr 1; ring
            calc
              κ⁻¹ * (2 ^ (p / 2) * κ ^ p) = 2 ^ (p / 2) * (κ⁻¹ * κ ^ p) := by ring
              _ = 2 ^ (p / 2) * κ ^ (p - 1) := by rw [hκp]
  linarith

/-- **Lemma 10 (`p = 1` case)** (`\label{lemma:QLSP}`, `main.tex:425-428, 669-672`):
For all `κ ≥ 1`, `∫₀¹ Δ(s)⁻¹ ds ≤ √2 + log κ`. -/
public theorem lemma_QLSP_one {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s ≤ Real.sqrt 2 + Real.log κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hΔ_pos : ∀ s : ℝ, 0 < qlspGap κ s := fun s =>
    lt_of_lt_of_le (by positivity) (qlspGap_ge_inv_two_kappa hκ s)
  have hf_cont : Continuous (fun s : ℝ => 1 / qlspGap κ s) :=
    continuous_const.div (qlspGap_continuous κ) fun s => ne_of_gt (hΔ_pos s)
  let c : ℝ := 1 - 1 / κ
  have hc0 : 0 ≤ c := sub_nonneg.mpr (div_le_one_of_le₀ hκ (le_of_lt hκ_pos))
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith [div_pos zero_lt_one hκ_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 c) (hf_cont.intervalIntegrable c 1)]
  have hI1 : ∫ s in (0 : ℝ)..c, 1 / qlspGap κ s ≤ Real.log κ := by
    have h1s_pos_of_mem : ∀ s ∈ Set.Icc (0 : ℝ) c, 0 < 1 - s := fun s hs => by
      have h1 : 1 / κ ≤ 1 - s := by dsimp only [c] at hs; linarith [hs.2]
      exact lt_of_lt_of_le (div_pos zero_lt_one hκ_pos) h1
    have hu_cont : ContinuousOn (fun s : ℝ => 1 / (1 - s)) (Set.Icc 0 c) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs =>
        ne_of_gt (h1s_pos_of_mem s hs)
    have hle1 : ∫ s in (0 : ℝ)..c, 1 / qlspGap κ s ≤ ∫ s in (0 : ℝ)..c, 1 / (1 - s) := by
      refine intervalIntegral.integral_mono_on hc0 (hf_cont.intervalIntegrable _ _)
        ((hu_cont.mono (by rw [Set.uIcc_of_le hc0])).intervalIntegrable) fun s hs => ?_
      have h1s_pos : 0 < 1 - s := h1s_pos_of_mem s hs
      have hge : 1 - s ≤ qlspGap κ s := by
        unfold qlspGap
        calc
          1 - s = Real.sqrt ((1 - s) ^ 2) := (Real.sqrt_sq (le_of_lt h1s_pos)).symm
          _ ≤ Real.sqrt ((1 - s) ^ 2 + (s / κ) ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg (s / κ)])
      exact one_div_le_one_div_of_le h1s_pos hge
    have hsub : ∫ s in (0 : ℝ)..c, 1 / (1 - s) = ∫ u in (1 / κ)..1, 1 / u := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => 1 / u) (1 : ℝ) (a := (0 : ℝ)) (b := c)
      rw [sub_zero, show 1 - c = 1 / κ by dsimp only [c]; ring] at h
      exact h
    rw [hsub, integral_one_div_eq_log (div_pos zero_lt_one hκ_pos)
      (div_le_one_of_le₀ hκ (le_of_lt hκ_pos)), one_div_one_div] at hle1
    exact hle1
  have hI2 : ∫ s in c..1, 1 / qlspGap κ s ≤ Real.sqrt 2 := by
    have hlow : ∀ s : ℝ, 1 / (Real.sqrt 2 * κ) ≤ qlspGap κ s := fun s => by
      have hle : Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt 2 * κ := by
        calc
          Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt (2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = Real.sqrt 2 * κ := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hκ_pos)]
      exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle).trans
        (qlspGap_ge_inv_sqrt hκ_pos s)
    calc
      ∫ s in c..1, 1 / qlspGap κ s
          ≤ ∫ _ in c..1, Real.sqrt 2 * κ := by
            refine intervalIntegral.integral_mono_on hc1 (hf_cont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun s _ => ?_
            have h1 := one_div_le_one_div_of_le (by positivity) (hlow s)
            rwa [one_div_one_div] at h1
      _ = (1 - c) * (Real.sqrt 2 * κ) := by simp; ring
      _ = Real.sqrt 2 := by
            have h1c : 1 - c = κ⁻¹ := by dsimp only [c]; rw [sub_sub_cancel, one_div]
            rw [h1c]; field_simp [ne_of_gt hκ_pos]
  linarith

/-- Asymptotic `IsBigO` formulation of **Lemma 10** as `κ → ∞` (`main.tex:423, 427`). -/
public theorem lemma_QLSP_isBigO :
    (∀ p : ℝ, 1 < p →
      (fun κ : ℝ => ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s ^ p) =O[atTop]
        fun κ : ℝ => κ ^ (p - 1)) ∧
    ((fun κ : ℝ => ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s) =O[atTop]
      fun κ : ℝ => Real.log κ) := by
  constructor
  · intro p hp
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 ^ (p / 2) + 1 / (p - 1), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s ^ p :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ =>
        div_nonneg zero_le_one (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact lemma_QLSP_gt_one hκ hp
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt 2 + 1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with κ hκ
    have hge1 : 1 ≤ κ := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hκ
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ =>
        div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hlog_ge1 : 1 ≤ Real.log κ := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log κ := Real.log_le_log (Real.exp_pos 1) hκ
    have hle := lemma_QLSP_one hge1
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by linarith)]
    nlinarith [Real.sqrt_nonneg 2]

/-- Pauli-`X` matrix `σ_x = !![0, 1; 1, 0]` (`main.tex:408`). -/
@[expose] public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli-`Z` matrix `σ_z = !![1, 0; 0, -1]` (`main.tex:408`). -/
@[expose] public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Raising operator `σ_+ = (σ_x + i σ_y) / 2 = !![0, 1; 0, 0]` (`main.tex:408`). -/
@[expose] public def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Lowering operator `σ_- = (σ_x - i σ_y) / 2 = !![0, 0; 1, 0]` (`main.tex:408`). -/
@[expose] public def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `pauliZ` is Hermitian. -/
public lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- `pauliZ` is unitary (`pauliZ * pauliZᴴ = 1`). -/
public lemma pauliZ_mul_conjTranspose : pauliZ * pauliZᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Interpolated Hermitian operator `A(s) = (1 - s) (σ_z ⊗ 𝟙) + s (σ_x ⊗ A)` (`main.tex:408`). -/
@[expose] public noncomputable def qlspA (A : Matrix ι ι ℂ) (s : ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  ((1 - s : ℝ) : ℂ) • (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) + (s : ℂ) • (pauliX ⊗ₖ A)

/-- Normalized ket `|+⟩ ⊗ |b⟩` on `Fin 2 × ι` (`main.tex:408`). -/
@[expose] public noncomputable def qlspPlusKet (b : ι → ℂ) : Fin 2 × ι → ℂ :=
  fun p => ((1 / Real.sqrt 2 : ℝ) : ℂ) * b p.2

/-- Orthogonal projector `Q_{b,+} = 𝟙 - (|+⟩|b⟩)(⟨+|⟨b|)` (`main.tex:408`). -/
@[expose] public noncomputable def qlspProjQ (b : ι → ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  1 - Matrix.vecMulVec (qlspPlusKet b) (star (qlspPlusKet b))

/-- Initial QLSP Hamiltonian `H₀` (`main.tex:410`). -/
@[expose] public noncomputable def qlspH0 (b : ι → ℂ) :
    Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ :=
  pauliPlus ⊗ₖ ((pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b) +
  pauliMinus ⊗ₖ (qlspProjQ b * (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)))

/-- Final QLSP Hamiltonian `H₁` (`main.tex:411`). -/
@[expose] public noncomputable def qlspH1 (A : Matrix ι ι ℂ) (b : ι → ℂ) :
    Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ :=
  pauliPlus ⊗ₖ ((pauliX ⊗ₖ A) * qlspProjQ b) +
  pauliMinus ⊗ₖ (qlspProjQ b * (pauliX ⊗ₖ A))

/-- Interpolated QLSP Hamiltonian `H(s) = (1 - s) H₀ + s H₁` (`main.tex:408-412`). -/
@[expose] public noncomputable def qlspHam (A : Matrix ι ι ℂ) (b : ι → ℂ) (s : ℝ) :
    Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ :=
  ((1 - s : ℝ) : ℂ) • qlspH0 b + (s : ℂ) • qlspH1 A b

/-- Helper: `‖pauliPlus ⊗ₖ X + pauliMinus ⊗ₖ Xᴴ‖ ≤ ‖X‖` (same block structure as HHL dilation). -/
private lemma opNorm_pauliPlusMinus_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℂ) :
    ‖pauliPlus ⊗ₖ X + pauliMinus ⊗ₖ Xᴴ‖ ≤ ‖X‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v => ?_
  let x : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => v (0, i))
  let y : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => v (1, i))
  have hv_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, x, y]
  have hMv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliPlus ⊗ₖ X + pauliMinus ⊗ₖ Xᴴ) v‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X y‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Xᴴ x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.ofLp_toEuclideanCLM]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp [pauliPlus, pauliMinus, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, y]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp [pauliPlus, pauliMinus, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, x]
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X y‖ ≤ ‖X‖ * ‖y‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM X]; exact ContinuousLinearMap.le_opNorm _ y
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Xᴴ x‖ ≤ ‖X‖ * ‖x‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose X, ← Matrix.l2_opNorm_toEuclideanCLM Xᴴ]
    exact ContinuousLinearMap.le_opNorm _ x
  have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliPlus ⊗ₖ X + pauliMinus ⊗ₖ Xᴴ) v‖ ^ 2 ≤
      (‖X‖ * ‖v‖) ^ 2 := by
    rw [hMv_sq, mul_pow, hv_sq, mul_add]
    have h1' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖y‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq, mul_pow] at this; exact this
    have h2' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Xᴴ x‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖x‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) h2
      rw [← sq, ← sq, mul_pow] at this; exact this
    linarith
  exact le_of_sq_le_sq hsq_le (mul_nonneg (norm_nonneg X) (norm_nonneg v))

/-- `qlspProjQ b` is an orthogonal projector whenever `∑ i, ‖b i‖² = 1`. -/
public theorem qlspProjQ_isOrthogonalProjector {b : ι → ℂ} (hb : ∑ i : ι, ‖b i‖ ^ 2 = 1) :
    IsOrthogonalProjector (qlspProjQ b) := by
  have hnorm : dotProduct (star (qlspPlusKet b)) (qlspPlusKet b) = 1 := by
    simp only [dotProduct, qlspPlusKet, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hterm : ∀ i : ι,
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ (b i) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * b i) =
        ((1 / 2 : ℝ) : ℂ) * ((‖b i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      have hbb : starRingEnd ℂ (b i) * b i = ((‖b i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ (b i) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * b i)
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (starRingEnd ℂ (b i) * b i) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * ((‖b i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hbb]
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, hb]
    norm_num
  have hP_herm : (Matrix.vecMulVec (qlspPlusKet b) (star (qlspPlusKet b))).IsHermitian := by
    ext p q
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP_idem : Matrix.vecMulVec (qlspPlusKet b) (star (qlspPlusKet b)) *
      Matrix.vecMulVec (qlspPlusKet b) (star (qlspPlusKet b)) =
      Matrix.vecMulVec (qlspPlusKet b) (star (qlspPlusKet b)) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hfac : ∑ r : Fin 2 × ι,
        (qlspPlusKet b p * star (qlspPlusKet b) r) * (qlspPlusKet b r * star (qlspPlusKet b) q) =
        qlspPlusKet b p * (dotProduct (star (qlspPlusKet b)) (qlspPlusKet b)) *
          star (qlspPlusKet b) q := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfac, hnorm, mul_one]
  exact ({ isHermitian := hP_herm, mul_self := hP_idem } : IsOrthogonalProjector _).complement

/-- Exact `0`-eigenspace, spectral gap `Δ(s) = qlspGap κ s`, `SpectralAssumptions`, and norm bounds
for the QLSP Hamiltonian path `qlspHam A b` (`main.tex:408-445`). -/
public theorem qlspHam_spectralAssumptions {A B : Matrix ι ι ℂ} (hA_herm : A.IsHermitian)
    (hA_norm : ‖A‖ ≤ 1) (hAB : A * B = 1) (hBA : B * A = 1)
    {κ : ℝ} (hκ : 1 ≤ κ) (hB_norm : ‖B‖ ≤ κ)
    {b : ι → ℂ} (hb : ∑ i : ι, ‖b i‖ ^ 2 = 1) :
    SpectralAssumptions (qlspHam A b) (fun _ => 0) (qlspGap κ) (1 / (2 * κ)) ∧
    ‖qlspHam A b 1‖ ≤ 1 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pathDeriv (qlspHam A b) s‖ ≤ 2) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv₂ (qlspHam A b) s = 0) ∧
    (qlspHam A b 1).mulVec (fun p =>
      if p.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (B.mulVec b) p.2.2 else 0) = 0 := by
  have hQ_proj := qlspProjQ_isOrthogonalProjector hb
  have hA_s_herm : ∀ s : ℝ, (qlspA A s).IsHermitian := fun s => by
    ext p q
    rcases p with ⟨a, i⟩; rcases q with ⟨c, j⟩
    have hAi : star (A j i) = A i j := by
      have := congrFun (congrFun hA_herm.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    fin_cases a <;> fin_cases c <;>
      simp [qlspA, pauliZ, pauliX, Matrix.conjTranspose_apply, Matrix.one_apply, hAi, eq_comm] <;>
      split_ifs <;> simp
  have hH_eq : ∀ s : ℝ, qlspHam A b s =
      pauliPlus ⊗ₖ (qlspA A s * qlspProjQ b) + pauliMinus ⊗ₖ (qlspProjQ b * qlspA A s) := by
    intro s
    ext p q
    rcases p with ⟨a, ⟨c, i⟩⟩; rcases q with ⟨a', ⟨c', j⟩⟩
    fin_cases a <;> fin_cases a' <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp [qlspHam, qlspH0, qlspH1, pauliPlus, pauliMinus]
    · simp only [qlspHam, qlspH0, qlspH1, qlspA, pauliPlus, pauliMinus, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, smul_eq_mul, one_mul,
        zero_mul, Fin.isValue, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp only [qlspHam, qlspH0, qlspH1, qlspA, pauliPlus, pauliMinus, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, smul_eq_mul, one_mul,
        zero_mul, Fin.isValue, zero_add]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp [qlspHam, qlspH0, qlspH1, pauliPlus, pauliMinus]
  have hherm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (qlspHam A b s).IsHermitian := fun s _ => by
    rw [hH_eq s]
    have h1 : (pauliPlus ⊗ₖ (qlspA A s * qlspProjQ b))ᴴ =
        pauliMinus ⊗ₖ (qlspProjQ b * qlspA A s) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, (hA_s_herm s).eq,
        hQ_proj.isHermitian.eq]
      congr 1; ext a c; fin_cases a <;> fin_cases c <;>
        simp [pauliPlus, pauliMinus, Matrix.conjTranspose_apply]
    have h2 : (pauliMinus ⊗ₖ (qlspProjQ b * qlspA A s))ᴴ =
        pauliPlus ⊗ₖ (qlspA A s * qlspProjQ b) := by
      rw [← h1, Matrix.conjTranspose_conjTranspose]
    change (pauliPlus ⊗ₖ (qlspA A s * qlspProjQ b) +
      pauliMinus ⊗ₖ (qlspProjQ b * qlspA A s))ᴴ = _
    rw [Matrix.conjTranspose_add, h1, h2, add_comm]
  -- `A(s)² = (1 - s)² • 1 + s² • (1 ⊗ A²)` since `σ_z` and `σ_x` anticommute
  have hA_sq : ∀ s : ℝ, qlspA A s * qlspA A s =
      (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) +
      ((s ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (A * A)) := fun s => by
    have hZ2 : pauliZ * pauliZ = 1 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    have hX2 : pauliX * pauliX = 1 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hanti : pauliZ * pauliX + pauliX * pauliZ = 0 := by
      ext a c; fin_cases a <;> fin_cases c <;>
        simp [pauliZ, pauliX]
    unfold qlspA
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hZ2, hX2,
      smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.one_kronecker_one]
    have hcross : (((1 - s : ℝ) : ℂ) * (s : ℂ)) • ((pauliZ * pauliX) ⊗ₖ A) +
        ((s : ℂ) * ((1 - s : ℝ) : ℂ)) • ((pauliX * pauliZ) ⊗ₖ A) = 0 := by
      rw [mul_comm (s : ℂ), ← smul_add, ← Matrix.add_kronecker, hanti, Matrix.zero_kronecker,
        smul_zero]
    have hsq1 : ((1 - s : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ) = (((1 - s) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hsq2 : (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq1, hsq2]
    have hrearr :
        (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) +
            (((1 - s : ℝ) : ℂ) * (s : ℂ)) • ((pauliZ * pauliX) ⊗ₖ A) +
            (((s : ℂ) * ((1 - s : ℝ) : ℂ)) • ((pauliX * pauliZ) ⊗ₖ A) +
              ((s ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (A * A))) =
          (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) +
            ((s ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (A * A)) +
            ((((1 - s : ℝ) : ℂ) * (s : ℂ)) • ((pauliZ * pauliX) ⊗ₖ A) +
              ((s : ℂ) * ((1 - s : ℝ) : ℂ)) • ((pauliX * pauliZ) ⊗ₖ A)) := by abel
    rw [hrearr, hcross, add_zero]
  -- Lower bound `⟨v, A(s)² v⟩ ≥ Δ(s)² ‖v‖²` for every vector `v : Fin 2 × ι → ℂ`
  have hA_sq_lower : ∀ (s : ℝ) (v : Fin 2 × ι → ℂ),
      qlspGap κ s ^ 2 * ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 ≤
        (dotProduct (star v) ((qlspA A s * qlspA A s).mulVec v)).re := by
    intro s v
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    have hA_lower_slice : ∀ c : Fin 2,
        (1 / κ ^ 2) * ∑ i : ι, ‖v (c, i)‖ ^ 2 ≤
          (dotProduct (star fun i => v (c, i)) ((A * A).mulVec fun i => v (c, i))).re := by
      intro c
      let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v (c, i))
      let Aw : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) A w
      have hw_le : ‖w‖ ≤ κ * ‖Aw‖ := by
        have hBAw : Matrix.toEuclideanCLM (𝕜 := ℂ) B Aw = w := by
          apply WithLp.ofLp_injective 2
          rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hBA,
            Matrix.one_mulVec]
        calc
          ‖w‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B Aw‖ := by rw [hBAw]
          _ ≤ ‖B‖ * ‖Aw‖ := by
                rw [← Matrix.l2_opNorm_toEuclideanCLM B]; exact ContinuousLinearMap.le_opNorm _ Aw
          _ ≤ κ * ‖Aw‖ := mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)
      have hsq_le : ‖w‖ ^ 2 ≤ κ ^ 2 * ‖Aw‖ ^ 2 := by
        nlinarith [norm_nonneg w, norm_nonneg Aw]
      have hAw_sq : (dotProduct (star fun i => v (c, i))
          ((A * A).mulVec fun i => v (c, i))).re = ‖Aw‖ ^ 2 := by
        have hinner : dotProduct (star fun i => v (c, i))
            ((A * A).mulVec fun i => v (c, i)) =
            dotProduct (star (A.mulVec fun i => v (c, i))) (A.mulVec fun i => v (c, i)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have hst : star (A.mulVec fun i => v (c, i)) = (star fun i => v (c, i)) ᵥ* A := by
            rw [Matrix.star_mulVec, hA_herm.eq]
          rw [hst]
        rw [hinner]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, EuclideanSpace.norm_sq_eq,
          Aw, Matrix.ofLp_toEuclideanCLM, w]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (starRingEnd ℂ (A.mulVec (fun j => v (c, j)) i) *
            A.mulVec (fun j => v (c, j)) i) =
            ((‖A.mulVec (fun j => v (c, j)) i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, Complex.ofReal_re]
      rw [hAw_sq, show (∑ i : ι, ‖v (c, i)‖ ^ 2) = ‖w‖ ^ 2 by
        simp [EuclideanSpace.norm_sq_eq, w]]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hsplit : (dotProduct (star v) ((qlspA A s * qlspA A s).mulVec v)).re =
        (1 - s) ^ 2 * (∑ p : Fin 2 × ι, ‖v p‖ ^ 2) +
        s ^ 2 * ∑ c : Fin 2,
          (dotProduct (star fun i => v (c, i)) ((A * A).mulVec fun i => v (c, i))).re := by
      rw [hA_sq s, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re]
      have hre1 : ((((1 - s) ^ 2 : ℝ) : ℂ) • dotProduct (star v) v).re =
          (1 - s) ^ 2 * ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 := by
        rw [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : starRingEnd ℂ (v p) * v p = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, Complex.ofReal_re]
      have hre2 : (((s ^ 2 : ℝ) : ℂ) • dotProduct (star v)
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (A * A)).mulVec v)).re =
          s ^ 2 * ∑ c : Fin 2,
            (dotProduct (star fun i => v (c, i)) ((A * A).mulVec fun i => v (c, i))).re := by
        rw [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        simp only [dotProduct, Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [Ne.symm hdc]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      rw [hre1, hre2]
    rw [hsplit]
    have hΔsq : qlspGap κ s ^ 2 = (1 - s) ^ 2 + (s / κ) ^ 2 := by
      unfold qlspGap; exact Real.sq_sqrt (by positivity)
    rw [hΔsq, add_mul]
    have hsum_ge : (1 / κ ^ 2) * ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 ≤
        ∑ c : Fin 2,
          (dotProduct (star fun i => v (c, i)) ((A * A).mulVec fun i => v (c, i))).re := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hA_lower_slice c
    have hs2_ge := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg s)
    have hrew : s ^ 2 * ((1 / κ ^ 2) * ∑ p : Fin 2 × ι, ‖v p‖ ^ 2) =
        (s / κ) ^ 2 * ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 := by rw [div_pow]; ring
    linarith
  -- Construct `0`-eigenvector `|1⟩ ⊗ |+⟩|b⟩`
  have hQ_ket : (qlspProjQ b).mulVec (qlspPlusKet b) = 0 := by
    have hnorm : dotProduct (star (qlspPlusKet b)) (qlspPlusKet b) = 1 := by
      have h1 := hQ_proj.mul_self
      -- Recompute directly
      simp only [dotProduct, qlspPlusKet, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      have hterm : ∀ i : ι,
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ (b i) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * b i) =
          ((1 / 2 : ℝ) : ℂ) * ((‖b i‖ ^ 2 : ℝ) : ℂ) := fun i => by
        have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
            ((1 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        have hbb : starRingEnd ℂ (b i) * b i = ((‖b i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ (b i) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * b i)
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (starRingEnd ℂ (b i) * b i) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) * ((‖b i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hbb]
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, hb]; norm_num
    rw [qlspProjQ, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext p
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hfac : ∑ r : Fin 2 × ι, qlspPlusKet b p * star (qlspPlusKet b) r * qlspPlusKet b r =
        qlspPlusKet b p * dotProduct (star (qlspPlusKet b)) (qlspPlusKet b) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfac, hnorm, mul_one, sub_self]
  have hzero_eig : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      ∃ i : Fin 2 × (Fin 2 × ι), (hherm s hs).eigenvalues i = 0 := by
    intro s hs
    let e0 : Fin 2 × (Fin 2 × ι) → ℂ := fun p => if p.1 = 1 then qlspPlusKet b p.2 else 0
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : ι, ‖b i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun h0 (1, (0, i))
        simp only [e0, ↓reduceIte, qlspPlusKet, Pi.zero_apply] at hi
        have hc_ne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by positivity
        have hbi : b i = 0 := (mul_eq_zero.mp hi).resolve_left hc_ne
        simp [hbi]
      linarith
    have hHe0 : (qlspHam A b s).mulVec e0 = 0 := by
      rw [hH_eq s, Matrix.add_mulVec]
      ext ⟨a, p⟩
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.kroneckerMap_apply, pauliPlus, pauliMinus, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, Finset.sum_const_zero,
          zero_add, add_zero, e0, ↓reduceIte, Fin.isValue, Pi.zero_apply]
        have hsum_eq : ∑ x : ι, (qlspA A s * qlspProjQ b) p (0, x) * qlspPlusKet b (0, x) +
            ∑ x : ι, (qlspA A s * qlspProjQ b) p (1, x) * qlspPlusKet b (1, x) =
            ((qlspA A s).mulVec ((qlspProjQ b).mulVec (qlspPlusKet b))) p := by
          rw [Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [hsum_eq, hQ_ket, Matrix.mulVec_zero, Pi.zero_apply]
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliPlus, pauliMinus, e0]
    by_contra hno0
    push Not at hno0
    -- If no eigenvalue is 0, `H(s)` is invertible, contradicting `H e0 = 0`
    let U : Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ := (hherm s hs).eigenvectorUnitary
    have hspec := (hherm s hs).spectral_theorem
    have hD_inv : Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)⁻¹) *
        Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hno0 i))]
      · simp [hij]
    have hHinv : (U * Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)⁻¹) * Uᴴ) *
        qlspHam A b s = 1 := by
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (hherm s hs).eigenvectorUnitary.2
      have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hherm s hs).eigenvectorUnitary.2
      have hHs : qlspHam A b s =
          U * Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hspec
      conv_lhs => arg 2; rw [hHs]
      calc
        U * Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)⁻¹) * Uᴴ *
            (U * Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)⁻¹) * (Uᴴ * U) *
                Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ))) * Uᴴ := by
                simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU'U, Matrix.mul_one, hD_inv, Matrix.mul_one, hUU']
    have h1 : e0 = 0 := by
      calc
        e0 = (1 : Matrix _ _ ℂ).mulVec e0 := (Matrix.one_mulVec e0).symm
        _ = ((U * Matrix.diagonal (fun i => ((hherm s hs).eigenvalues i : ℂ)⁻¹) * Uᴴ) *
              qlspHam A b s).mulVec e0 := by rw [hHinv]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hHe0, Matrix.mulVec_zero]
    exact he0_ne h1
  -- Spectral gap proof: every nonzero eigenvalue `ω` satisfies `|ω| ≥ qlspGap κ s`
  have hgap : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ i : Fin 2 × (Fin 2 × ι),
      |(hherm s hs).eigenvalues i - 0| < qlspGap κ s → (hherm s hs).eigenvalues i = 0 := by
    intro s hs i hlt
    rw [sub_zero] at hlt
    by_contra hne0
    let ω : ℝ := (hherm s hs).eigenvalues i
    let e : Fin 2 × (Fin 2 × ι) → ℂ := fun p => (hherm s hs).eigenvectorBasis i p
    let u : Fin 2 × ι → ℂ := fun p => e (0, p)
    let v : Fin 2 × ι → ℂ := fun p => e (1, p)
    have he_ne : e ≠ 0 := by
      intro h0
      have hnorm := (hherm s hs).eigenvectorBasis.orthonormal.1 i
      have : ‖(hherm s hs).eigenvectorBasis i‖ = 0 := by
        rw [show (hherm s hs).eigenvectorBasis i = WithLp.toLp 2 e from rfl, h0]; simp
      linarith
    have hHe : (qlspHam A b s).mulVec e = (ω : ℂ) • e := by
      ext p; simpa [e, ω, RCLike.real_smul_eq_coe_mul] using
        congrFun ((hherm s hs).mulVec_eigenvectorBasis i) p
    have h1 : (qlspA A s * qlspProjQ b).mulVec v = (ω : ℂ) • u := by
      ext p
      have hcomp := congrFun hHe (0, p)
      rw [hH_eq s] at hcomp
      simpa [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        pauliPlus, pauliMinus, u, v] using hcomp
    have h2 : (qlspProjQ b * qlspA A s).mulVec u = (ω : ℂ) • v := by
      ext p
      have hcomp := congrFun hHe (1, p)
      rw [hH_eq s] at hcomp
      simpa [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        pauliPlus, pauliMinus, u, v] using hcomp
    have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hu0 : u = 0 := by
        rw [hv0, Matrix.mulVec_zero] at h1
        ext p; exact (mul_eq_zero.mp (congrFun h1.symm p)).resolve_left hω_c
      apply he_ne
      ext ⟨a, p⟩; fin_cases a
      · exact congrFun hu0 p
      · exact congrFun hv0 p
    have hQv : (qlspProjQ b).mulVec v = v := by
      have h3 : (qlspProjQ b).mulVec ((ω : ℂ) • v) = (ω : ℂ) • v := by
        rw [← h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ_proj.mul_self]
      rw [Matrix.mulVec_smul] at h3
      ext p; exact mul_left_cancel₀ hω_c (congrFun h3 p)
    have hAv2 : (qlspProjQ b * (qlspA A s * qlspA A s) * qlspProjQ b).mulVec v =
        ((ω ^ 2 : ℝ) : ℂ) • v := by
      calc
        (qlspProjQ b * (qlspA A s * qlspA A s) * qlspProjQ b).mulVec v
            = ((qlspProjQ b * qlspA A s) * (qlspA A s * qlspProjQ b)).mulVec v := by
              simp [Matrix.mul_assoc]
        _ = (qlspProjQ b * qlspA A s).mulVec ((qlspA A s * qlspProjQ b).mulVec v) :=
              (Matrix.mulVec_mulVec v _ _).symm
        _ = (qlspProjQ b * qlspA A s).mulVec ((ω : ℂ) • u) := by rw [h1]
        _ = (ω : ℂ) • ((ω : ℂ) • v) := by rw [Matrix.mulVec_smul, h2]
        _ = ((ω ^ 2 : ℝ) : ℂ) • v := by rw [smul_smul, ← sq, Complex.ofReal_pow]
    have hinner : dotProduct (star v) ((qlspA A s * qlspA A s).mulVec v) =
        ((ω ^ 2 : ℝ) : ℂ) * dotProduct (star v) v := by
      have hQ1 : dotProduct (star v) ((qlspA A s * qlspA A s).mulVec v) =
          dotProduct (star v) ((qlspProjQ b * (qlspA A s * qlspA A s) * qlspProjQ b).mulVec v) := by
        conv_rhs =>
          rw [← Matrix.mulVec_mulVec, hQv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hst : star v ᵥ* qlspProjQ b = star v := by
          rw [← hQ_proj.isHermitian.eq, ← Matrix.star_mulVec, hQv]
        rw [hst]
      rw [hQ1, hAv2, dotProduct_smul, smul_eq_mul]
    have hvv_re : (dotProduct (star v) v).re = ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : starRingEnd ℂ (v p) * v p = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, Complex.ofReal_re]
    have hvv_pos : 0 < ∑ p : Fin 2 × ι, ‖v p‖ ^ 2 := by
      obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p, Finset.mem_univ p, by positivity⟩
    have hlow := hA_sq_lower s v
    rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hvv_re] at hlow
    have hsq_ge : qlspGap κ s ^ 2 ≤ ω ^ 2 := le_of_mul_le_mul_right hlow hvv_pos
    have hΔ_pos : 0 < qlspGap κ s :=
      lt_of_lt_of_le (by positivity) (qlspGap_ge_inv_two_kappa hκ s)
    nlinarith [sq_abs ω, abs_nonneg ω]
  -- Norm bounds `‖qlspH0 b‖ ≤ 1`, `‖qlspH1 A b‖ ≤ 1`
  have hQ_norm : ‖qlspProjQ b‖ ≤ 1 := by
    rw [l2_opNorm_hermitian_le_iff hQ_proj.isHermitian zero_le_one]
    intro p
    have h01 : hQ_proj.isHermitian.eigenvalues p = 0 ∨ hQ_proj.isHermitian.eigenvalues p = 1 := by
      have hv := hQ_proj.isHermitian.mulVec_eigenvectorBasis p
      have hv_ne : (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) ≠ 0 := by
        intro h0
        have hnorm := hQ_proj.isHermitian.eigenvectorBasis.orthonormal.1 p
        have : ‖hQ_proj.isHermitian.eigenvectorBasis p‖ = 0 := by
          rw [show hQ_proj.isHermitian.eigenvectorBasis p =
            WithLp.toLp 2 (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) from rfl, h0]; simp
        linarith
      have hv' : (qlspProjQ b).mulVec (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) =
          (hQ_proj.isHermitian.eigenvalues p : ℂ) •
            (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) := by
        ext k; simpa [RCLike.real_smul_eq_coe_mul] using congrFun hv k
      have hv2 : ((qlspProjQ b) * (qlspProjQ b)).mulVec
          (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) =
          ((hQ_proj.isHermitian.eigenvalues p : ℂ) ^ 2) •
            (fun k => hQ_proj.isHermitian.eigenvectorBasis p k) := by
        rw [← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, hv', smul_smul, sq]
      rw [hQ_proj.mul_self, hv'] at hv2
      obtain ⟨k, hk⟩ : ∃ k, hQ_proj.isHermitian.eigenvectorBasis p k ≠ 0 := Function.ne_iff.mp hv_ne
      have hcomp := congrFun hv2 k
      simp only [Pi.smul_apply, smul_eq_mul] at hcomp
      have heq_r : hQ_proj.isHermitian.eigenvalues p = hQ_proj.isHermitian.eigenvalues p ^ 2 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using mul_right_cancel₀ hk hcomp)
      rcases mul_eq_zero.mp (by linarith :
        hQ_proj.isHermitian.eigenvalues p * (hQ_proj.isHermitian.eigenvalues p - 1) = 0) with
        h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases h01 with h | h <;> simp [h]
  have hH0_norm : ‖qlspH0 b‖ ≤ 1 := by
    have hZ_herm : (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)).IsHermitian := by
      ext ⟨a, i⟩ ⟨c, j⟩
      fin_cases a <;> fin_cases c <;> by_cases hij : i = j <;>
        simp [pauliZ, Matrix.conjTranspose_apply, hij, eq_comm]
    have hZ_norm : ‖pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) v‖ ^ 2 =
          ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.ofLp_toEuclideanCLM]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ,
            Matrix.one_apply]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) v),
        norm_nonneg v]
    have hrew : qlspH0 b =
        pauliPlus ⊗ₖ ((pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b) +
        pauliMinus ⊗ₖ ((pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b)ᴴ := by
      unfold qlspH0
      rw [Matrix.conjTranspose_mul, hQ_proj.isHermitian.eq, hZ_herm.eq]
    rw [hrew]
    calc
      ‖pauliPlus ⊗ₖ ((pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b) +
          pauliMinus ⊗ₖ ((pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b)ᴴ‖
          ≤ ‖(pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * qlspProjQ b‖ := opNorm_pauliPlusMinus_le _
      _ ≤ ‖pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)‖ * ‖qlspProjQ b‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hZ_norm hQ_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hH1_norm : ‖qlspH1 A b‖ ≤ 1 := by
    have hXA_herm : (pauliX ⊗ₖ A).IsHermitian := by
      ext ⟨a, i⟩ ⟨c, j⟩
      have hAi : star (A j i) = A i j := by
        have := congrFun (congrFun hA_herm.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      fin_cases a <;> fin_cases c <;> simp [pauliX, Matrix.conjTranspose_apply, hAi]
    have hXA_norm : ‖pauliX ⊗ₖ A‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v (0, i))
      let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v (1, i))
      have hv_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, x, y]
      have hMv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ A) v‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.ofLp_toEuclideanCLM]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> congr 1 <;>
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pauliX, x, y]
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ ≤ ‖y‖ := by
        have := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) y
        rw [Matrix.l2_opNorm_toEuclideanCLM] at this; nlinarith [norm_nonneg y]
      have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ≤ ‖x‖ := by
        have := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) x
        rw [Matrix.l2_opNorm_toEuclideanCLM] at this; nlinarith [norm_nonneg x]
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ A) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hMv_sq, hv_sq]
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A y),
          norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x), norm_nonneg x, norm_nonneg y]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ A) v), norm_nonneg v]
    have hrew : qlspH1 A b =
        pauliPlus ⊗ₖ ((pauliX ⊗ₖ A) * qlspProjQ b) +
        pauliMinus ⊗ₖ ((pauliX ⊗ₖ A) * qlspProjQ b)ᴴ := by
      unfold qlspH1
      rw [Matrix.conjTranspose_mul, hQ_proj.isHermitian.eq, hXA_herm.eq]
    rw [hrew]
    calc
      ‖pauliPlus ⊗ₖ ((pauliX ⊗ₖ A) * qlspProjQ b) +
          pauliMinus ⊗ₖ ((pauliX ⊗ₖ A) * qlspProjQ b)ᴴ‖
          ≤ ‖(pauliX ⊗ₖ A) * qlspProjQ b‖ := opNorm_pauliPlusMinus_le _
      _ ≤ ‖pauliX ⊗ₖ A‖ * ‖qlspProjQ b‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hXA_norm hQ_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hH1_eq : qlspHam A b 1 = qlspH1 A b := by simp [qlspHam]
  have hSA : SpectralAssumptions (qlspHam A b) (fun _ => 0) (qlspGap κ) (1 / (2 * κ)) := {
    hermitian := hherm
    contDiff_H := contDiffOn_linear_interp (qlspH0 b) (qlspH1 A b)
    continuous_ω₀ := continuousOn_const
    Δ_m_pos := by positivity
    Δ_ge := fun s _ => qlspGap_ge_inv_two_kappa hκ s
    Δ_le_one := fun _ hs => qlspGap_le_one hκ hs
    isEigenvalue := hzero_eig
    gap_isolated := hgap
  }
  have hsol : (qlspHam A b 1).mulVec (fun p =>
      if p.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (B.mulVec b) p.2.2 else 0) = 0 := by
    rw [hH1_eq, qlspH1, Matrix.add_mulVec]
    have hABb : (pauliX ⊗ₖ A).mulVec (fun p : Fin 2 × ι =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (B.mulVec b) p.2) = qlspPlusKet b := by
      ext ⟨c, i⟩
      have hmul : (A.mulVec (B.mulVec b)) i = b i := by
        rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [qlspPlusKet, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliX, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, Finset.sum_const_zero,
          zero_add, Fin.isValue]
        rw [← hmul]
        change ∑ x, A i x * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (B.mulVec b) x) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∑ x, A i x * (B.mulVec b) x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · simp only [qlspPlusKet, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          pauliX, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, Finset.sum_const_zero,
          add_zero, Fin.isValue]
        rw [← hmul]
        change ∑ x, A i x * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (B.mulVec b) x) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∑ x, A i x * (B.mulVec b) x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    ext ⟨a, p⟩
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        pauliPlus, pauliMinus]
    · set w : ι → ℂ := B.mulVec b
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, pauliPlus, pauliMinus, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, Finset.sum_const_zero,
        zero_add, add_zero, ↓reduceIte, Fin.isValue, Pi.zero_apply]
      have hsum_eq : ∑ x : ι,
            (qlspProjQ b * (pauliX ⊗ₖ A)) p (0, x) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * w x) +
          ∑ x : ι,
            (qlspProjQ b * (pauliX ⊗ₖ A)) p (1, x) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * w x) =
          ((qlspProjQ b).mulVec ((pauliX ⊗ₖ A).mulVec fun r : Fin 2 × ι =>
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * w r.2)) p := by
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hsum_eq, hABb, hQ_ket, Pi.zero_apply]
  refine ⟨hSA, by rw [hH1_eq]; exact hH1_norm, ?_, ?_, hsol⟩
  · intro s hs
    have hpd : pathDeriv (qlspHam A b) s = qlspH1 A b - qlspH0 b :=
      pathDeriv_linear_interp (qlspH0 b) (qlspH1 A b) hs
    rw [hpd]
    calc
      ‖qlspH1 A b - qlspH0 b‖ ≤ ‖qlspH1 A b‖ + ‖qlspH0 b‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hH1_norm hH0_norm
      _ = 2 := by norm_num
  · intro s hs
    exact pathDeriv₂_linear_interp (qlspH0 b) (qlspH1 A b) hs

/-- **QLSP constant-rate complexity** (`main.tex:432`):
Applying Theorem 4 and Lemma 10 gives fidelity `≥ 1 - ε` in expected time
`T ≤ 104 ε⁻¹ κ (√2 + log κ)` (`O(ε⁻¹ κ log κ)`). -/
public theorem qlsp_constantRate_complexity {A B : Matrix ι ι ℂ} (hA_herm : A.IsHermitian)
    (hA_norm : ‖A‖ ≤ 1) (hAB : A * B = 1) (hBA : B * A = 1)
    {κ ε : ℝ} (hκ : 1 ≤ κ) (hB_norm : ‖B‖ ≤ κ) (hε : 0 < ε)
    {b : ι → ℂ} (hb : ∑ i : ι, ‖b i‖ ^ 2 = 1)
    {ρ : ℝ → Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ}
    (hODE : SatisfiesPhaseRandomisationODE (qlspHam A b) (fun _ => 0) (qlspGap κ) (1 / (2 * κ))
      (qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1
      (fun _ => ε⁻¹ * constantRateBound (qlspHam A b) (qlspGap κ)) ρ) :
    1 - ε ≤ (Matrix.trace
      ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.projector 1 *
        ρ 1)).re ∧
    expectedTime (fun _ => ε⁻¹ * constantRateBound (qlspHam A b) (qlspGap κ)) (qlspGap κ) ≤
      104 * ε⁻¹ * κ * (Real.sqrt 2 + Real.log κ) := by
  have ⟨hSA, _, hH'_le, hH''_eq, _⟩ :=
    qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb
  have hΔ_cont : ContinuousOn (qlspGap κ) (Set.Icc 0 1) := (qlspGap_continuous κ).continuousOn
  have hthm := theorem_constantRate hSA hΔ_cont hε le_rfl hODE
  refine ⟨hthm.1, ?_⟩
  rw [hthm.2]
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hB_le : constantRateBound (qlspHam A b) (qlspGap κ) ≤ 104 * κ := by
    rw [constantRateBound_eq]
    have hΔ0 : qlspGap κ 0 = 1 := by simp [qlspGap]
    have hΔ1 : qlspGap κ 1 = 1 / κ := by
      rw [qlspGap]; simp [Real.sqrt_sq (le_of_lt hκ_pos)]
    have h0 : ‖pathDeriv (qlspHam A b) 0‖ / qlspGap κ 0 ≤ 2 * κ := by
      rw [hΔ0, div_one]; linarith [hH'_le 0 ⟨le_refl 0, zero_le_one⟩]
    have h1 : ‖pathDeriv (qlspHam A b) 1‖ / qlspGap κ 1 ≤ 2 * κ := by
      rw [hΔ1, one_div, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (hH'_le 1 ⟨zero_le_one, le_refl 1⟩) (le_of_lt hκ_pos)
    have hint_le : ∫ s in (0 : ℝ)..1,
        (4 * ‖pathDeriv (qlspHam A b) s‖ ^ 2 / qlspGap κ s ^ 2 +
          ‖pathDeriv₂ (qlspHam A b) s‖ / qlspGap κ s) ≤ 48 * κ := by
      have hH1_cd : ContDiffOn ℝ 1 (pathDeriv (qlspHam A b)) (Set.Icc 0 1) :=
        hSA.contDiff_H.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
      have hH_cont : ContinuousOn (pathDeriv (qlspHam A b)) (Set.Icc 0 1) := hH1_cd.continuousOn
      have hH2_cont : ContinuousOn (pathDeriv₂ (qlspHam A b)) (Set.Icc 0 1) :=
        hH1_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
      have hI1 : IntervalIntegrable (fun s =>
          4 * ‖pathDeriv (qlspHam A b) s‖ ^ 2 / qlspGap κ s ^ 2 +
            ‖pathDeriv₂ (qlspHam A b) s‖ / qlspGap κ s) volume 0 1 := by
        refine (ContinuousOn.mono (ContinuousOn.add ?_ ?_)
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        · exact (continuousOn_const.mul (hH_cont.norm.pow 2)).div (hΔ_cont.pow 2)
            fun s hs => pow_ne_zero 2 (ne_of_gt (hSA.Δ_pos hs))
        · exact hH2_cont.norm.div hΔ_cont fun s hs => ne_of_gt (hSA.Δ_pos hs)
      have hI2 : IntervalIntegrable (fun s => 16 * (1 / qlspGap κ s ^ (2 : ℝ))) volume 0 1 := by
        have hc : Continuous (fun s => 16 * (1 / qlspGap κ s ^ (2 : ℝ))) :=
          continuous_const.mul (continuous_const.div
            ((qlspGap_continuous κ).rpow_const fun s =>
              Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) (qlspGap_ge_inv_two_kappa hκ s))))
            fun s => ne_of_gt (Real.rpow_pos_of_pos
              (lt_of_lt_of_le (by positivity) (qlspGap_ge_inv_two_kappa hκ s)) _))
        exact hc.intervalIntegrable _ _
      have hle1 : ∫ s in (0 : ℝ)..1,
          (4 * ‖pathDeriv (qlspHam A b) s‖ ^ 2 / qlspGap κ s ^ 2 +
            ‖pathDeriv₂ (qlspHam A b) s‖ / qlspGap κ s) ≤
          ∫ s in (0 : ℝ)..1, 16 * (1 / qlspGap κ s ^ (2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun s hs => ?_
        rw [hH''_eq s hs, norm_zero, zero_div, add_zero, Real.rpow_two, mul_one_div]
        have hsq : ‖pathDeriv (qlspHam A b) s‖ ^ 2 ≤ 4 := by
          have := hH'_le s hs; nlinarith [norm_nonneg (pathDeriv (qlspHam A b) s)]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hle1
      have hL10 := lemma_QLSP_gt_one hκ (by norm_num : (1 : ℝ) < 2)
      simp_rw [Real.rpow_two] at hle1 hL10
      have hpow : (2 : ℝ) ^ ((2 : ℝ) / 2) + 1 / ((2 : ℝ) - 1) = 3 := by norm_num
      have hκ1 : κ ^ ((2 : ℝ) - 1) = κ := by norm_num
      rw [hpow, hκ1] at hL10
      linarith
    linarith
  have hL10_1 := lemma_QLSP_one hκ
  have hinv_eq : ∫ s in (0 : ℝ)..1, (qlspGap κ s)⁻¹ = ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s := by
    simp_rw [one_div]
  rw [hinv_eq]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ =>
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
  calc
    ε⁻¹ * constantRateBound (qlspHam A b) (qlspGap κ) * ∫ s in (0 : ℝ)..1, 1 / qlspGap κ s
        ≤ (ε⁻¹ * (104 * κ)) * (Real.sqrt 2 + Real.log κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr (le_of_lt hε))) hL10_1
            hint_nn (mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (by positivity))
    _ = 104 * ε⁻¹ * κ * (Real.sqrt 2 + Real.log κ) := by ring

/-- **QLSP adaptive-rate complexity** (`main.tex:434-444`):
For every `0 < q < 1`, applying Corollary 5.1 and Lemma 10 gives an instance-independent constant
`K_q ≥ 0` such that the gap-adaptive schedule achieves fidelity `≥ 1 - ε` in expected time
`T ≤ K_q ε⁻¹ κ` (`O(ε⁻¹ κ)`). -/
public theorem qlsp_adaptiveRate_complexity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧
      ∀ {A B : Matrix ι ι ℂ} (hA_herm : A.IsHermitian) (hA_norm : ‖A‖ ≤ 1)
        (hAB : A * B = 1) (hBA : B * A = 1)
        {κ ε : ℝ} (hκ : 1 ≤ κ) (hB_norm : ‖B‖ ≤ κ), 0 < ε →
        ∀ {b : ι → ℂ} (hb : ∑ i : ι, ‖b i‖ ^ 2 = 1)
        {ρ : ℝ → Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ},
        SatisfiesPhaseRandomisationODE (qlspHam A b) (fun _ => 0) (qlspGap κ) (1 / (2 * κ))
          (qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1
          (adaptiveRate (qlspHam A b) (qlspGap κ) (1 / (2 * κ)) q
            (2 ^ (1 - (2 - q)) * (2 ^ ((2 - q) / 2) + 1 / (2 - q - 1))) ε) ρ →
        1 - ε ≤ (Matrix.trace
          ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.projector 1 *
            ρ 1)).re ∧
        expectedTime
          (adaptiveRate (qlspHam A b) (qlspGap κ) (1 / (2 * κ)) q
            (2 ^ (1 - (2 - q)) * (2 ^ ((2 - q) / 2) + 1 / (2 - q - 1))) ε)
          (qlspGap κ) ≤ Kq * ε⁻¹ * κ := by
  let Inst := { x : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ℂ) × ℝ //
    x.1.IsHermitian ∧ ‖x.1‖ ≤ 1 ∧ x.1 * x.2.1 = 1 ∧ x.2.1 * x.1 = 1 ∧
    1 ≤ x.2.2.2 ∧ ‖x.2.1‖ ≤ x.2.2.2 ∧ ∑ i : ι, ‖x.2.2.1 i‖ ^ 2 = 1 }
  have hcor := corollary_adaptiveRate (α := Inst) (ι := fun _ => Fin 2 × (Fin 2 × ι))
    (fun a => qlspHam a.1.1 a.1.2.2.1)
    (fun _ _ => 0)
    (fun a => qlspGap a.1.2.2.2)
    (fun a => 1 / (2 * a.1.2.2.2))
    (fun a => (qlspHam_spectralAssumptions a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2).1)
    (fun a => (qlspGap_continuous a.1.2.2.2).continuousOn)
    (K := fun p => 2 ^ (1 - p) * (2 ^ (p / 2) + 1 / (p - 1)))
    (fun p hp a => by
      have hκ : 1 ≤ a.1.2.2.2 := a.2.2.2.2.2.1
      have hκ_pos : 0 < a.1.2.2.2 := lt_of_lt_of_le zero_lt_one hκ
      have h1 := lemma_QLSP_gt_one hκ hp
      have hrew : (1 / (2 * a.1.2.2.2)) ^ (1 - p) = 2 ^ (p - 1) * a.1.2.2.2 ^ (p - 1) := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          Real.mul_rpow (by norm_num) (le_of_lt hκ_pos)]
        congr 1 <;> congr 1 <;> ring
      have h2 : 2 ^ (1 - p) * 2 ^ (p - 1) = (1 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 1 - p + (p - 1) = 0 by ring,
          Real.rpow_zero]
      calc
        ∫ s in (0 : ℝ)..1, 1 / qlspGap a.1.2.2.2 s ^ p
            ≤ (2 ^ (p / 2) + 1 / (p - 1)) * a.1.2.2.2 ^ (p - 1) := h1
        _ = (2 ^ (1 - p) * (2 ^ (p / 2) + 1 / (p - 1))) *
              (2 ^ (p - 1) * a.1.2.2.2 ^ (p - 1)) := by
              calc
                (2 ^ (p / 2) + 1 / (p - 1)) * a.1.2.2.2 ^ (p - 1)
                    = (2 ^ (1 - p) * 2 ^ (p - 1)) *
                        ((2 ^ (p / 2) + 1 / (p - 1)) * a.1.2.2.2 ^ (p - 1)) := by rw [h2, one_mul]
                _ = _ := by ring
        _ = (2 ^ (1 - p) * (2 ^ (p / 2) + 1 / (p - 1))) * (1 / (2 * a.1.2.2.2)) ^ (1 - p) := by
              rw [hrew])
    (MΔ := Real.sqrt 2) (M₁ := 2) (M₂ := 0) (Real.sqrt_nonneg 2) (by norm_num) (le_refl 0)
    (fun a s hs => by
      have hκ : 1 ≤ a.1.2.2.2 := a.2.2.2.2.2.1
      have h1 := qlspGap_deriv_abs_le (lt_of_lt_of_le zero_lt_one hκ) hs
      have h2 : Real.sqrt (1 + 1 / a.1.2.2.2 ^ 2) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt (by
          have : 1 / a.1.2.2.2 ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith)
      exact h1.trans h2)
    (fun a s hs => (qlspHam_spectralAssumptions a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2).2.2.1 s hs)
    (fun a s hs => by
      rw [(qlspHam_spectralAssumptions a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2).2.2.2.1 s hs, norm_zero])
    hq0 hq1
  rcases hcor with ⟨Kq, hKq_nn, hKq⟩
  refine ⟨2 * Kq, by linarith, ?_⟩
  intro A B hA_herm hA_norm hAB hBA κ ε hκ hB_norm hε b hb ρ hODE
  have hres := hKq ⟨⟨A, B, b, κ⟩, hA_herm, hA_norm, hAB, hBA, hκ, hB_norm, hb⟩ hε hODE
  refine ⟨hres.1, ?_⟩
  have hinv : (1 / (2 * κ))⁻¹ = 2 * κ := by rw [one_div, inv_inv]
  rw [hinv] at hres
  linarith [hres.2]

/-- **QLSP with eigenstate filtering** (`main.tex:444-445`):
Combining the adaptive-rate QLSP traversal at constant error `ε₀ = 1/4` (which produces a state
with fidelity `≥ 3/4 > 1/2` in expected time `O(κ)`) with Theorem 6 (`theorem_eigenstateFiltering`)
at `s = 1` (eigenvalue `0`, gap `1/κ`, `‖H(1)‖ ≤ 1`) prepares a target state with fidelity `≥ 1 - ε`
in expected cost `O(κ log(1 / ε))`. -/
public theorem qlsp_eigenstateFiltered_complexity {A B : Matrix ι ι ℂ} (hA_herm : A.IsHermitian)
    (hA_norm : ‖A‖ ≤ 1) (hAB : A * B = 1) (hBA : B * A = 1)
    {κ T₀ ε : ℝ} (hκ : 1 ≤ κ) (hB_norm : ‖B‖ ≤ κ) (hT₀ : 0 ≤ T₀) (hε : 0 < ε)
    {b : ι → ℂ} (hb : ∑ i : ι, ‖b i‖ ^ 2 = 1)
    {ρ ρ₀ ρ₁ : Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hρ_block : ρ =
      eigenprojector (qlspHam A b 1)
        ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
          ⟨zero_le_one, le_refl 1⟩) 0 * ρ₀ *
      eigenprojector (qlspHam A b 1)
        ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
          ⟨zero_le_one, le_refl 1⟩) 0 +
      eigenprojectorCompl (qlspHam A b 1)
        ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
          ⟨zero_le_one, le_refl 1⟩) 0 * ρ₁ *
      eigenprojectorCompl (qlspHam A b 1)
        ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
          ⟨zero_le_one, le_refl 1⟩) 0)
    (hfid0 : 1 / 2 < (Matrix.trace (eigenprojector (qlspHam A b 1)
      ((qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
        ⟨zero_le_one, le_refl 1⟩) 0 * ρ₀)).re) :
    let hH1 := (qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb).1.hermitian 1
      ⟨zero_le_one, le_refl 1⟩
    let P := eigenprojector (qlspHam A b 1) hH1 0
    ∃ (n : ℕ) (a : ℤ → ℂ) (ρ₂ : Matrix (Fin 2 × (Fin 2 × ι)) (Fin 2 × (Fin 2 × ι)) ℂ),
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1) ∧
      let K := lcuOp n a 1 (qlspHam A b 1)
      let pSucc := (Matrix.trace (K * ρ * Kᴴ)).re
      0 < pSucc ∧
      (Matrix.trace (P * ρ₀)).re ≤ pSucc ∧
      ρ₂ = ((pSucc : ℝ)⁻¹ : ℂ) • (K * ρ * Kᴴ) ∧
      Cslib.Quantum.IsDensityMatrix ρ₂ ∧
      1 - ε ≤ (Matrix.trace (P * ρ₂)).re ∧
      (T₀ + 3 * (n : ℝ)) / pSucc ≤ 2 * T₀ + 3 * κ * Real.log (4 / min ε 1) + 6 := by
  have ⟨hSA, hH1_norm, _, _, _⟩ :=
    qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA hκ hB_norm hb
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hΔ1 : qlspGap κ 1 = 1 / κ := by
    rw [qlspGap]; simp [Real.sqrt_sq (le_of_lt hκ_pos)]
  have hres := theorem_eigenstateFiltering
    (hSA.hermitian 1 ⟨zero_le_one, le_refl 1⟩) hH1_norm
    (Δ := 1 / κ) (div_pos zero_lt_one hκ_pos)
    (fun i hlt => by
      have := hSA.gap_isolated 1 ⟨zero_le_one, le_refl 1⟩ i
      rw [sub_zero, hΔ1] at this
      exact this hlt)
    hρ hρ_block hfid0 hT₀ hε
  simpa [one_div, div_inv_eq_mul] using hres

end QLSP

end Papers.arxiv_2406_03972
