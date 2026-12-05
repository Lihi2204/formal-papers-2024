module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.BorelBasic
public import Papers.arxiv_2405_19713.BorelHardy
public import Papers.arxiv_2405_19713.BorelEuler

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Section 4.3 (Part IV): Borel Summability of Neumann Series and Union of Euler Discs

Formalization of Proposition 4.19 and the union-of-Euler-discs remark of Section 4.3 of
Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.borelSummable_neumann_tfae`,
  `Papers.arxiv_2405_19713.weakBorelSummable_neumann_iff`,
  `Papers.arxiv_2405_19713.strongBorelSummable_neumann_iff`: characterization of weak and
  strong Borel summability of the Neumann series `∑ X^k` via `spectrum ℂ X ⊆ {z | z.re < 1}`
  (Proposition 4.19).
* `Papers.arxiv_2405_19713.iUnion_eulerDisc_eq_re_lt_one`: union of Euler convergence discs
  equals the open half-plane `{z : ℂ | z.re < 1}`.

## Source correspondence

Corresponds to Section 4.3 (Proposition 4.19 and lines 1004–1045) of
`arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal ComplexOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private theorem norm_matrix_pow_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    ‖B ^ k‖ ≤ ‖B‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem norm_matrix_exp_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) :
    ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  have hsumm : Summable (fun k : ℕ ↦ ‖(k.factorial⁻¹ : ℝ) • B ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial ‖B‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_matrix_pow_le B k) (Nat.cast_nonneg _)
  have heq : NormedSpace.exp B = ∑' k : ℕ, (k.factorial⁻¹ : ℝ) • B ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  rw [heq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum (fun k ↦ ?_)
    (Real.summable_pow_div_factorial ‖B‖))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_matrix_pow_le B k) (Nat.cast_nonneg _)

private theorem matrix_mul_tsum_left {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    {f : ℕ → Matrix (Fin d) (Fin d) ℂ} (hf : Summable f) :
    C * ∑' n : ℕ, f n = ∑' n : ℕ, C * f n := by
  have h := (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) C).map_tsum hf
  simpa only [ContinuousLinearMap.mul_apply'] using h

private theorem matrix_exp_smul_eq_tsum {d : ℕ} (x : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp ((x : ℂ) • B) =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • B ^ k := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

private theorem matrix_exp_ofReal_smul_one {d : ℕ} (x : ℝ) :
    NormedSpace.exp ((x : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((Real.exp x : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [matrix_exp_smul_eq_tsum x 1]
  simp only [one_pow]
  have hf := Complex.ofRealCLM.summable (Real.summable_pow_div_factorial x)
  have hts : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (∑' k : ℕ, Complex.ofRealCLM (x ^ k / (k.factorial : ℝ))) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa using hf.tsum_smul_const (1 : Matrix (Fin d) (Fin d) ℂ)
  rw [hts, ← Complex.ofRealCLM.map_tsum (Real.summable_pow_div_factorial x),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

private theorem summable_pow_div_factorial_smul {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (x : ℝ) :
    Summable (fun k : ℕ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|x| * ‖X‖)) fun k ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
    mul_comm (|x| ^ k / (k.factorial : ℝ))]
  calc ‖X ^ k‖ * (|x| ^ k / (k.factorial : ℝ))
      ≤ ‖X‖ ^ k * (|x| ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (norm_matrix_pow_le X k) (by positivity)
    _ = (|x| * ‖X‖) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

/-! ### Proposition 4.19: Borel summability of the Neumann series -/

private theorem mulVec_pow_of_eigenvector {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    {μ : ℂ} {v : Fin d → ℂ} (hv : X *ᵥ v = μ • v) (k : ℕ) :
    (X ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ',
      mul_comm]

private theorem neumann_strongBorelTransform_eq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    strongBorelTransform (fun k ↦ X ^ k) t = NormedSpace.exp ((t : ℂ) • X) := by
  have hsumm := summable_pow_div_factorial_smul X t
  rw [strongBorelTransform_def, ConvSummable.hasSum_eq_convSum hsumm.hasSum,
    matrix_exp_smul_eq_tsum t X]

private theorem norm_exp_of_re_lt_zero_tendsto {d : ℕ} [Nonempty (Fin d)]
    {A : Matrix (Fin d) (Fin d) ℂ} (hspec : spectrum ℂ A ⊆ {z : ℂ | z.re < 0}) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp ((x : ℂ) • A)) atTop (𝓝 0) := by
  obtain ⟨U, hU_mem, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin d) (Fin d) ℂ := star U * A * U
  have hU_mul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hstar_mul_U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨U, star U, hU_mul_star, hstar_mul_U⟩
  have hT_char : A.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (T i i)) :=
    Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU_mem hT_tri
  have hT_diag_re : ∀ i : Fin d, (T i i).re < 0 := fun i ↦ by
    have hroot : A.charpoly.IsRoot (T i i) := by
      rw [hT_char, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hmem : T i i ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
    exact hspec hmem
  let B : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp A
  have hB_conj : star U * B * U = NormedSpace.exp T := by
    change u⁻¹ * NormedSpace.exp A * u = NormedSpace.exp (u⁻¹ * A * u)
    exact (Matrix.exp_units_conj' u A).symm
  have hB_tri : (star U * B * U).IsUpperTriangular := by
    rw [hB_conj]
    exact Matrix.BlockTriangular.exp hT_tri
  have hB_char : B.charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (Complex.exp (T i i))) := by
    have h := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU_mem hB_tri
    refine h.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [hB_conj, Matrix.IsUpperTriangular.exp_apply_diag hT_tri i, Complex.exp_eq_exp_ℂ]
  have hB_spec_lt : ∀ z ∈ spectrum ℂ B, ‖z‖₊ < (1 : ℝ≥0) := fun z hz ↦ by
    have hroot : B.charpoly.IsRoot z := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    rw [hB_char, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨i, _, hi⟩ := hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi, ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_exp, NNReal.coe_one,
      Real.exp_lt_one_iff]
    exact hT_diag_re i
  have hsr_lt : spectralRadius ℂ B < (1 : ℝ≥0∞) := by
    simpa using spectrum.spectralRadius_lt_of_forall_lt B hB_spec_lt
  let ρ : ℝ := (1 + (spectralRadius ℂ B).toReal) / 2
  have hsr_ne_top : spectralRadius ℂ B ≠ ⊤ := hsr_lt.ne_top
  have hsr_toReal_lt : (spectralRadius ℂ B).toReal < 1 := by
    rw [← ENNReal.ofReal_one] at hsr_lt
    exact ENNReal.toReal_lt_of_lt_ofReal hsr_lt
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  have hsr_lt_ρ : spectralRadius ℂ B < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_toReal hsr_ne_top, ENNReal.ofReal_lt_ofReal_iff (by
      have : 0 ≤ (spectralRadius ℂ B).toReal := ENNReal.toReal_nonneg
      dsimp [ρ]; linarith)]
    dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by
    have : 0 ≤ (spectralRadius ℂ B).toReal := ENNReal.toReal_nonneg
    dsimp [ρ]; linarith
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
  have hev_lt : ∀ᶠ n : ℕ in atTop, ‖B ^ n‖ ≤ ρ ^ n := by
    have hev1 := hgelf.eventually (Iio_mem_nhds hsr_lt_ρ)
    filter_upwards [hev1, eventually_ge_atTop (1 : ℕ)] with n hn h1n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast h1n
    have hpow_lt : ‖B ^ n‖ ^ (1 / (n : ℝ)) < ρ := by
      have h1 : ENNReal.ofReal (‖B ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal ρ := hn
      rwa [ENNReal.ofReal_lt_ofReal_iff hρ_pos] at h1
    have hle : (‖B ^ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) ≤ ρ ^ (n : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow_lt.le (by positivity)
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hle
    exact hle
  have hB_pow_tendsto : Tendsto (fun n : ℕ ↦ ‖B ^ n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_lt
  have hfloor : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun _ hx ↦ Nat.le_floor hx⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hB_pow_tendsto.comp hfloor).mul_const (Real.exp ‖A‖))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  let n : ℕ := Nat.floor x
  let r : ℝ := x - (n : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx)
  have hr1 : r ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le
  have hsplit_x : (x : ℂ) • A = (n : ℕ) • A + (r : ℂ) • A := by
    have hx_eq : x = (n : ℝ) + r := by dsimp [r]; ring
    conv_lhs => rw [hx_eq, Complex.ofReal_add, add_smul]
    congr 1
    ext i j
    simp [Matrix.smul_apply]
  have hcomm : Commute ((n : ℕ) • A) ((r : ℂ) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  have hexp_split : NormedSpace.exp ((x : ℂ) • A) =
      B ^ n * NormedSpace.exp ((r : ℂ) • A) := by
    rw [hsplit_x, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_nsmul]
  have hfract_bd : ‖NormedSpace.exp ((r : ℂ) • A)‖ ≤ Real.exp ‖A‖ := by
    refine (norm_matrix_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  rw [hexp_split]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hfract_bd (norm_nonneg _))

/-- **Proposition 4.19 (Borel summability of the Neumann series)**: for `X ∈ ℂ^{d × d}`, weak
Borel summability to `(I - X)⁻¹`, strong Borel summability to `(I - X)⁻¹`, and having all
eigenvalues in `{z ∈ ℂ : Re(z) < 1}` are equivalent. -/
theorem borelSummable_neumann_tfae {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    List.TFAE
      [WeakBorelSummable (fun k ↦ X ^ k) (1 - X)⁻¹,
       StrongBorelSummable (fun k ↦ X ^ k) (1 - X)⁻¹,
       spectrum ℂ X ⊆ {z : ℂ | z.re < 1}] := by
  tfae_have 1 → 2 := strongBorelSummable_of_weakBorelSummable
  tfae_have 2 → 3 := by
    intro hSB μ hμ
    have hnotUnit : ¬ IsUnit (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - X) := by
      have h := spectrum.mem_iff.mp hμ
      rwa [Algebra.algebraMap_eq_smul_one] at h
    have hdet : (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - X).det = 0 := by
      by_contra hne
      exact hnotUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hXv : X *ᵥ v = μ • v := by
      have h1 : (μ • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v - X *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    simp only [Pi.zero_apply] at hi₀
    let evalV : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (M *ᵥ v) i₀
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
    have heval_exp : ∀ t : ℝ,
        evalV (((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform (fun k ↦ X ^ k) t) =
          Complex.exp ((t : ℂ) * (μ - 1)) * v i₀ := fun t ↦ by
      rw [neumann_strongBorelTransform_eq X t, map_smul, smul_eq_mul]
      have hexp_v : evalV (NormedSpace.exp ((t : ℂ) • X)) = Complex.exp ((t : ℂ) * μ) * v i₀ := by
        have hsumm : Summable (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((t : ℂ) • X) ^ k) := by
          refine (summable_pow_div_factorial_smul X t).congr fun k ↦ ?_
          rw [smul_pow, smul_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
            div_eq_mul_inv, mul_comm]
        rw [NormedSpace.exp_eq_tsum ℂ, evalV.map_tsum hsumm]
        have hterm : (fun k : ℕ ↦ evalV ((k.factorial : ℂ)⁻¹ • ((t : ℂ) • X) ^ k)) =
            fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ k) * v i₀ := by
          ext k
          have heval_apply : ∀ M : Matrix (Fin d) (Fin d) ℂ, evalV M = (M *ᵥ v) i₀ := fun _ ↦ rfl
          rw [heval_apply, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec,
            mulVec_pow_of_eigenvector hXv k]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hterm, tsum_mul_right, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [div_eq_mul_inv, mul_comm]
      rw [hexp_v, Complex.ofReal_exp, Complex.ofReal_neg]
      calc Complex.exp (-(t : ℂ)) * (Complex.exp ((t : ℂ) * μ) * v i₀)
          = (Complex.exp (-(t : ℂ)) * Complex.exp ((t : ℂ) * μ)) * v i₀ := by ring
        _ = Complex.exp (-(t : ℂ) + (t : ℂ) * μ) * v i₀ := by rw [← Complex.exp_add]
        _ = Complex.exp ((t : ℂ) * (μ - 1)) * v i₀ := by congr 2; ring
    have hint_v : ∀ x : ℝ,
        evalV (∫ t in (0 : ℝ)..x,
          ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform (fun k ↦ X ^ k) t) =
        (∫ t in (0 : ℝ)..x, Complex.exp ((t : ℂ) * (μ - 1))) * v i₀ := fun x ↦ by
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform (fun k ↦ X ^ k) t)
          volume 0 x := by
        have hcont : Continuous
            (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform (fun k ↦ X ^ k) t) := by
          have hsb : (fun t : ℝ ↦
              ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform (fun k ↦ X ^ k) t) =
              fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) • NormedSpace.exp ((t : ℂ) • X) := by
            ext t
            rw [neumann_strongBorelTransform_eq X]
          rw [hsb]
          have hsmul : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • X)) =
              fun t : ℝ ↦ NormedSpace.exp (@HSMul.hSMul ℝ (Matrix (Fin d) (Fin d) ℂ) _ _ t X) := by
            ext t a b; congr 2
          refine (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).smul ?_
          rw [hsmul]
          exact Differentiable.continuous fun t ↦
            (hasDerivAt_exp_smul_const' X t).differentiableAt
        exact hcont.intervalIntegrable 0 x
      rw [← evalV.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact heval_exp t
    rw [strongBorelSummable_iff] at hSB
    have hlim_int : Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Complex.exp ((t : ℂ) * (μ - 1)))
        atTop (𝓝 (evalV (1 - X)⁻¹ / v i₀)) := by
      have h1 := ((evalV.continuous.tendsto _).comp hSB.2).div_const (v i₀)
      refine h1.congr fun x ↦ ?_
      dsimp only [Function.comp_def]
      rw [hint_v x, mul_div_cancel_right₀ _ hi₀]
    by_cases hμ1 : μ = 1
    · subst hμ1
      have hid : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Complex.exp ((t : ℂ) * (1 - 1))) =
          fun x : ℝ ↦ (x : ℂ) := by
        ext x; simp
      rw [hid] at hlim_int
      have hnorm : Tendsto (fun x : ℝ ↦ ‖(x : ℂ)‖) atTop (𝓝 ‖evalV (1 - X)⁻¹ / v i₀‖) :=
        hlim_int.norm
      have hnorm_id : ∀ᶠ x : ℝ in atTop, ‖(x : ℂ)‖ = x := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      have hdiv : Tendsto (fun x : ℝ ↦ ‖(x : ℂ)‖) atTop atTop :=
        tendsto_id.congr' (hnorm_id.mono fun _ h ↦ h.symm)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (tendsto_atTop.mp hdiv (‖evalV (1 - X)⁻¹ / v i₀‖ + 1))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hnorm 1 one_pos
      let x := max N₁ N₂
      have h1 := hN₁ x (le_max_left _ _)
      have h2 := hN₂ x (le_max_right _ _)
      rw [Real.dist_eq, abs_lt] at h2
      linarith
    · have hw : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
      have hint_exp : ∀ x : ℝ,
          ∫ t in (0 : ℝ)..x, Complex.exp ((t : ℂ) * (μ - 1)) =
            (Complex.exp ((x : ℂ) * (μ - 1)) - 1) / (μ - 1) := fun x ↦ by
        have hderiv : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * (μ - 1)) / (μ - 1))
            (Complex.exp ((t : ℂ) * (μ - 1))) t := fun t ↦ by
          have hlin : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * (μ - 1)) (μ - 1) t := by
            have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) t :=
              (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).congr_deriv
                (by simp)
            simpa using h1.mul_const (μ - 1)
          have hexp := (Complex.hasDerivAt_exp _).comp t hlin
          refine (hexp.div_const (μ - 1)).congr_deriv ?_
          field_simp [hw]
        have hcont : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (μ - 1))) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
          (hcont.intervalIntegrable 0 x)]
        simp [sub_div]
      have hexp_lim : Tendsto (fun x : ℝ ↦ Complex.exp ((x : ℂ) * (μ - 1)))
          atTop (𝓝 ((evalV (1 - X)⁻¹ / v i₀) * (μ - 1) + 1)) := by
        have h1 := (hlim_int.mul_const (μ - 1)).add_const (1 : ℂ)
        refine h1.congr fun x ↦ ?_
        rw [hint_exp x, div_mul_cancel₀ _ hw, sub_add_cancel]
      by_contra hre_ge
      have hw_re_nn : 0 ≤ (μ - 1).re := by
        have h1 : 1 ≤ μ.re := not_lt.mp hre_ge
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      rcases hw_re_nn.eq_or_lt with hw_re_zero | hw_re_pos
      · have hw_im_ne : (μ - 1).im ≠ 0 := by
          intro him
          apply hw
          apply Complex.ext <;> simp [← hw_re_zero, him]
        let b : ℝ := (μ - 1).im
        have hb_pos : 0 < |b| := abs_pos.mpr hw_im_ne
        have hxn_tendsto : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ)) / |b|) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_div_const hb_pos
        have hyn_tendsto : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ) + Real.pi) / |b|)
            atTop atTop :=
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add
            tendsto_const_nhds).atTop_div_const hb_pos
        have hw_eq_im : μ - 1 = (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [b, ← hw_re_zero]
        have hval_x : ∀ n : ℕ,
            Complex.exp ((((2 * Real.pi * (n : ℝ)) / |b| : ℝ) : ℂ) * (μ - 1)) = 1 := fun n ↦ by
          rw [hw_eq_im]
          have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_im_ne
          rcases abs_choice b with h | h
          · have heq : (((2 * Real.pi * (n : ℝ)) / |b| : ℝ) : ℂ) * ((b : ℂ) * Complex.I) =
                (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
              rw [h]
              push_cast
              field_simp [hb_c]
            rw [heq, Complex.exp_nat_mul_two_pi_mul_I]
          · have heq : (((2 * Real.pi * (n : ℝ)) / |b| : ℝ) : ℂ) * ((b : ℂ) * Complex.I) =
                -((n : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
              rw [h]
              push_cast
              field_simp [hb_c]
            rw [heq, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
        have hval_y : ∀ n : ℕ,
            Complex.exp ((((2 * Real.pi * (n : ℝ) + Real.pi) / |b| : ℝ) : ℂ) * (μ - 1)) = -1 :=
          fun n ↦ by
            rw [hw_eq_im]
            have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_im_ne
            rcases abs_choice b with h | h
            · have heq : (((2 * Real.pi * (n : ℝ) + Real.pi) / |b| : ℝ) : ℂ) *
                  ((b : ℂ) * Complex.I) =
                  (n : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
                rw [h]
                push_cast
                field_simp [hb_c]
              rw [heq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I,
                one_mul]
            · have heq : (((2 * Real.pi * (n : ℝ) + Real.pi) / |b| : ℝ) : ℂ) *
                  ((b : ℂ) * Complex.I) =
                  -((n : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I) := by
                rw [h]
                push_cast
                field_simp [hb_c]
              rw [heq, Complex.exp_neg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
                Complex.exp_pi_mul_I, one_mul, inv_neg, inv_one]
        have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop
            (𝓝 ((evalV (1 - X)⁻¹ / v i₀) * (μ - 1) + 1)) :=
          (hexp_lim.comp hxn_tendsto).congr fun n ↦ hval_x n
        have hlim2 : Tendsto (fun _ : ℕ ↦ (-1 : ℂ)) atTop
            (𝓝 ((evalV (1 - X)⁻¹ / v i₀) * (μ - 1) + 1)) :=
          (hexp_lim.comp hyn_tendsto).congr fun n ↦ hval_y n
        have heq12 : (1 : ℂ) = -1 :=
          (tendsto_nhds_unique hlim1 tendsto_const_nhds).symm.trans
            (tendsto_nhds_unique hlim2 tendsto_const_nhds)
        norm_num at heq12
      · have hnorm_lim := hexp_lim.norm
        have hnorm_eq : (fun x : ℝ ↦ ‖Complex.exp ((x : ℂ) * (μ - 1))‖) =
            fun x : ℝ ↦ Real.exp (x * (μ - 1).re) := by
          ext x
          rw [Complex.norm_exp]
          simp
        rw [hnorm_eq] at hnorm_lim
        have hdiv : Tendsto (fun x : ℝ ↦ Real.exp (x * (μ - 1).re)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hw_re_pos)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          (tendsto_atTop.mp hdiv (‖(evalV (1 - X)⁻¹ / v i₀) * (μ - 1) + 1‖ + 1))
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hnorm_lim 1 one_pos
        let x := max N₁ N₂
        have h1 := hN₁ x (le_max_left _ _)
        have h2 := hN₂ x (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at h2
        linarith
  tfae_have 3 → 1 := by
    intro hspec
    by_cases hd : d = 0
    · subst hd
      rw [weakBorelSummable_iff]
      refine ⟨fun x _ ↦ ⟨0, by
        rw [convSummable_iff]
        exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      have hzero : (fun x : ℝ ↦
          ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform (fun k ↦ X ^ k) x) =
          fun _ ↦ (0 : Matrix (Fin 0) (Fin 0) ℂ) := by
        ext x i
        exact Fin.elim0 i
      have hS0 : (1 - X)⁻¹ = 0 := Subsingleton.elim _ _
      rw [hzero, hS0]
      exact tendsto_const_nhds
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have h1X_not_mem : (1 : ℂ) ∉ spectrum ℂ X := fun h1 ↦ by
      have hre := hspec h1
      simp at hre
    have h1X_unit : IsUnit (1 - X) := by
      have h := spectrum.mem_iff.not.mp h1X_not_mem
      simpa using h
    have h1X_det : IsUnit (1 - X).det := (Matrix.isUnit_iff_isUnit_det _).mp h1X_unit
    have hmul_inv : (1 - X)⁻¹ * (1 - X) = 1 := Matrix.nonsing_inv_mul _ h1X_det
    have hpart_eq : ∀ k : ℕ, partialSum (fun j ↦ X ^ j) k = (1 - X)⁻¹ * (1 - X ^ (k + 1)) :=
      fun k ↦ by
        have hgeom : (1 - X) * partialSum (fun j ↦ X ^ j) k = 1 - X ^ (k + 1) := by
          rw [partialSum_def, Finset.mul_sum]
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, sub_mul, one_mul, pow_succ' X (k + 1)]
            abel
        calc partialSum (fun j ↦ X ^ j) k
            = ((1 - X)⁻¹ * (1 - X)) * partialSum (fun j ↦ X ^ j) k := by rw [hmul_inv, one_mul]
          _ = (1 - X)⁻¹ * ((1 - X) * partialSum (fun j ↦ X ^ j) k) := by rw [mul_assoc]
          _ = (1 - X)⁻¹ * (1 - X ^ (k + 1)) := by rw [hgeom]
    have hA_spec : spectrum ℂ (X - 1) ⊆ {z : ℂ | z.re < 0} := fun z hz ↦ by
      have hz1 : z + 1 ∈ spectrum ℂ X := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
        have heq : (z + 1) • (1 : Matrix (Fin d) (Fin d) ℂ) - X =
            z • (1 : Matrix (Fin d) (Fin d) ℂ) - (X - 1) := by
          rw [add_smul, one_smul]; abel
        rwa [heq]
      have hre := hspec hz1
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hre ⊢
      linarith
    have hexp_decay : Tendsto (fun x : ℝ ↦ NormedSpace.exp ((x : ℂ) • (X - 1))) atTop (𝓝 0) :=
      norm_exp_of_re_lt_zero_tendsto hA_spec
    have hsumm_pow : ∀ x : ℝ, Summable (fun k : ℕ ↦
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k) := summable_pow_div_factorial_smul X
    have hsumm_one : ∀ x : ℝ, Summable (fun k : ℕ ↦
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := fun x ↦
      (Complex.ofRealCLM.summable (Real.summable_pow_div_factorial x)).smul_const _
    have hsumm_part : ∀ x : ℝ, Summable (fun k : ℕ ↦
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum (fun j ↦ X ^ j) k) := fun x ↦ by
      have hterm : (fun k : ℕ ↦
          ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum (fun j ↦ X ^ j) k) =
          fun k ↦ (1 - X)⁻¹ *
            (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
              X * (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k)) := by
        ext k i j
        rw [hpart_eq k, ← Matrix.mul_smul, smul_sub, pow_succ', Matrix.mul_smul]
      rw [hterm]
      have h1 := (hsumm_one x).sub
        (((ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) X)).summable (hsumm_pow x))
      exact (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) (1 - X)⁻¹).summable h1
    have hwb_id : ∀ x : ℝ,
        ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform (fun k ↦ X ^ k) x =
          (1 - X)⁻¹ - (1 - X)⁻¹ * X * NormedSpace.exp ((x : ℂ) • (X - 1)) := fun x ↦ by
      rw [weakBorelTransform_def, ConvSummable.hasSum_eq_convSum (hsumm_part x).hasSum]
      have hpart_sum : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
            partialSum (fun j ↦ X ^ j) k) =
          (1 - X)⁻¹ * (((Real.exp x : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            X * NormedSpace.exp ((x : ℂ) • X)) := by
        have h1 : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (Fin d) (Fin d) ℂ)) =
            ((Real.exp x : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [← matrix_exp_ofReal_smul_one x, matrix_exp_smul_eq_tsum x 1]
          simp
        have h2 : (∑' k : ℕ, X * (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k)) =
            X * NormedSpace.exp ((x : ℂ) • X) := by
          rw [← matrix_mul_tsum_left X (hsumm_pow x), matrix_exp_smul_eq_tsum x X]
        have hXsumm : Summable
            (fun k : ℕ ↦ X * (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k)) :=
          (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) X).summable (hsumm_pow x)
        have hterm : (fun k : ℕ ↦
            ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum (fun j ↦ X ^ j) k) =
            fun k ↦ (1 - X)⁻¹ * (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (Fin d) (Fin d) ℂ) -
              X * (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k)) := by
          ext k i j
          rw [hpart_eq k, ← Matrix.mul_smul, smul_sub, pow_succ', Matrix.mul_smul]
        rw [hterm, ← matrix_mul_tsum_left (1 - X)⁻¹ ((hsumm_one x).sub hXsumm),
          (hsumm_one x).tsum_sub hXsumm, h1, h2]
      have hexp_shift : ((Real.exp (-x) : ℝ) : ℂ) • NormedSpace.exp ((x : ℂ) • X) =
          NormedSpace.exp ((x : ℂ) • (X - 1)) := by
        have hcomm : Commute ((-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) ((x : ℂ) • X) :=
          ((Commute.one_left X).smul_left _).smul_right _
        have hsum_arg : (-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) + (x : ℂ) • X =
            (x : ℂ) • (X - 1) := by
          rw [smul_sub, neg_smul]; abel
        calc ((Real.exp (-x) : ℝ) : ℂ) • NormedSpace.exp ((x : ℂ) • X)
            = (((Real.exp (-x) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
                NormedSpace.exp ((x : ℂ) • X) := by rw [smul_mul_assoc, one_mul]
          _ = NormedSpace.exp ((-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
                NormedSpace.exp ((x : ℂ) • X) := by
              rw [← Complex.ofReal_neg, matrix_exp_ofReal_smul_one (-x)]
          _ = NormedSpace.exp ((x : ℂ) • (X - 1)) := by
              rw [← Matrix.exp_add_of_commute _ _ hcomm, hsum_arg]
      rw [hpart_sum, ← Matrix.mul_smul, smul_sub, smul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul,
        ← Matrix.mul_smul, hexp_shift, mul_sub, mul_one, mul_assoc]
    rw [weakBorelSummable_iff]
    refine ⟨fun x _ ↦ ⟨_, ConvSummable.of_hasSum (hsumm_part x).hasSum⟩, ?_⟩
    simp_rw [hwb_id]
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 - X)⁻¹ * X)).mul hexp_decay)
  tfae_finish

/-- **Proposition 4.19 (Weak Borel summability of the Neumann series)**. -/
theorem weakBorelSummable_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    WeakBorelSummable (fun k ↦ X ^ k) (1 - X)⁻¹ ↔
      spectrum ℂ X ⊆ {z : ℂ | z.re < 1} :=
  (borelSummable_neumann_tfae X).out 1 3

/-- **Proposition 4.19 (Strong Borel summability of the Neumann series)**. -/
theorem strongBorelSummable_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    StrongBorelSummable (fun k ↦ X ^ k) (1 - X)⁻¹ ↔
      spectrum ℂ X ⊆ {z : ℂ | z.re < 1} :=
  (borelSummable_neumann_tfae X).out 2 3

/-! ### Union of Euler convergence discs -/

/-- The union over all `ρ > 0` of the Euler convergence discs `{z : ℂ | ‖z + ρ‖ < 1 + ρ}` equals
the open half-plane `{z : ℂ | z.re < 1}`. -/
theorem iUnion_eulerDisc_eq_re_lt_one :
    (⋃ ρ : {r : ℝ // 0 < r}, {z : ℂ | ‖z + (ρ.1 : ℂ)‖ < 1 + ρ.1}) = {z : ℂ | z.re < 1} := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨ρ, _, hρ⟩
    have hre : z.re + ρ ≤ ‖z + (ρ : ℂ)‖ := by
      have h1 : (z + (ρ : ℂ)).re ≤ ‖z + (ρ : ℂ)‖ := Complex.re_le_norm _
      simpa using h1
    linarith
  · intro hz
    have hden : 0 < 2 * (1 - z.re) := by linarith
    refine ⟨(‖z‖ ^ 2 + 1) / (2 * (1 - z.re)), by positivity, ?_⟩
    let ρ : ℝ := (‖z‖ ^ 2 + 1) / (2 * (1 - z.re))
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have h2ρ : 2 * (1 - z.re) * ρ = ‖z‖ ^ 2 + 1 := by
      dsimp [ρ]
      field_simp [hden.ne']
    have hsq : ‖z + (ρ : ℂ)‖ ^ 2 < (1 + ρ) ^ 2 := by
      have hnorm_sq : ‖z + (ρ : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re * ρ + ρ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        ring
      rw [hnorm_sq]
      linarith
    have h1ρ : 0 ≤ 1 + ρ := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 h1ρ hsq

end Papers.arxiv_2405_19713
