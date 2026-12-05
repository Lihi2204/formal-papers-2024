module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.UnitaryGroups
public import Papers.arxiv_2411_04247.UnitaryGroupsCounterexample
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Refutation of Uncompleted Theorem `uf53` on `JumpSpace`

Proof that `jumpGroup` on `JumpSpace := C([0, 1], ℂ) × C([0, 1], ℂ)` admits no invariant
fundamental decomposition (`jumpGroup_no_invariant_decomp`), yielding a complete formal disproof
(`disproof_uf53_incomplete`) of the literal uncompleted conclusion of Theorem `\ref{uf53}`
(`main.tex:938-952, 983-986`).

## Main declarations

- `jumpGroup_no_invariant_decomp`: no `jumpGroup`-invariant fundamental decomposition of
  `JumpSpace` exists.
- `disproof_uf53_incomplete`: formal negation of the uncompleted Theorem `\ref{uf53}` statement.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, L938--952, L983--986).
-/

public section

noncomputable section

open Complex MeasureTheory

open scoped ComplexConjugate

namespace Papers.arxiv_2411_04247

section JumpImpossibility

private noncomputable def T200 : ℝ := 200

private instance fact_T200_pos : Fact (0 < T200) := ⟨by norm_num [T200]⟩

private def cVal (z : AddCircle T200) : ℝ := (@fourier T200 1 z).re

private def sVal (z : AddCircle T200) : ℝ := (@fourier T200 1 z).im

private def bumpPlusReal (ε : ℝ) (z : AddCircle T200) : ℝ :=
  max 0 (min (sVal z) (Real.sin (Real.pi * ε / 100) - sVal z)) * max 0 (cVal z - 1 / 2)

private def bumpPlus (ε : ℝ) : C(AddCircle T200, ℂ) where
  toFun z := (bumpPlusReal ε z : ℂ)
  continuous_toFun := by
    refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
    · have hs : Continuous sVal := Complex.continuous_im.comp (@fourier T200 1).continuous
      exact continuous_const.max (hs.min (continuous_const.sub hs))
    · have hc : Continuous cVal := Complex.continuous_re.comp (@fourier T200 1).continuous
      exact continuous_const.max (hc.sub continuous_const)

private def bumpMinus (ε : ℝ) : C(AddCircle T200, ℂ) :=
  (bumpPlus ε).comp (ContinuousMap.mk Neg.neg continuous_neg)

private lemma fourier_T200_one_coe (θ : ℝ) :
    @fourier T200 1 (θ : AddCircle T200) =
      Complex.exp (((Real.pi * θ / 100 : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  dsimp only [T200]
  push_cast
  ring

private lemma sVal_coe (θ : ℝ) : sVal (θ : AddCircle T200) = Real.sin (Real.pi * θ / 100) := by
  rw [sVal, fourier_T200_one_coe, Complex.exp_ofReal_mul_I_im]

private lemma cVal_coe (θ : ℝ) : cVal (θ : AddCircle T200) = Real.cos (Real.pi * θ / 100) := by
  rw [cVal, fourier_T200_one_coe, Complex.exp_ofReal_mul_I_re]

private lemma bumpPlus_eq_zero_of_Icc_neg (ε : ℝ) {θ : ℝ} (hθ1 : -50 ≤ θ) (hθ2 : θ ≤ 0) :
    bumpPlus ε (θ : AddCircle T200) = 0 := by
  change (bumpPlusReal ε (θ : AddCircle T200) : ℂ) = 0
  have hs : sVal (θ : AddCircle T200) ≤ 0 := by
    rw [sVal_coe]
    have hlo : -(Real.pi / 2) ≤ Real.pi * θ / 100 := by nlinarith [Real.pi_pos]
    have hhi : Real.pi * θ / 100 ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hθ2)
        (by norm_num)
    simpa only [Real.sin_zero] using
      Real.strictMonoOn_sin.monotoneOn ⟨hlo, by nlinarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by positivity⟩ hhi
  have hmin : min (sVal (θ : AddCircle T200))
      (Real.sin (Real.pi * ε / 100) - sVal (θ : AddCircle T200)) ≤ 0 :=
    (min_le_left _ _).trans hs
  simp [bumpPlusReal, max_eq_left hmin]

private lemma bumpPlus_eq_zero_of_Icc_pos (ε : ℝ) (hε0 : 0 < ε) {θ : ℝ} (hθ1 : ε ≤ θ)
    (hθ2 : θ ≤ 50) : bumpPlus ε (θ : AddCircle T200) = 0 := by
  change (bumpPlusReal ε (θ : AddCircle T200) : ℂ) = 0
  have hs : Real.sin (Real.pi * ε / 100) ≤ sVal (θ : AddCircle T200) := by
    rw [sVal_coe]
    have h1 : -(Real.pi / 2) ≤ Real.pi * ε / 100 := by
      have : 0 ≤ Real.pi * ε / 100 := by positivity
      linarith [Real.pi_pos]
    have h2 : Real.pi * ε / 100 ≤ Real.pi * θ / 100 := by nlinarith [Real.pi_pos]
    have h3 : Real.pi * θ / 100 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    exact Real.strictMonoOn_sin.monotoneOn ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have hsub : Real.sin (Real.pi * ε / 100) - sVal (θ : AddCircle T200) ≤ 0 := sub_nonpos.mpr hs
  have hmin : min (sVal (θ : AddCircle T200))
      (Real.sin (Real.pi * ε / 100) - sVal (θ : AddCircle T200)) ≤ 0 :=
    (min_le_right _ _).trans hsub
  simp [bumpPlusReal, max_eq_left hmin]

private lemma bumpPlus_integral_sq_pos (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < ∫ y in (0 : ℝ)..ε, ‖bumpPlus ε (y : AddCircle T200)‖ ^ 2 := by
  refine intervalIntegral.integral_pos hε0 ?_ (fun _ _ ↦ sq_nonneg _) ⟨ε / 2, ?_, ?_⟩
  · exact (((bumpPlus ε).continuous.comp
      (AddCircle.continuous_mk' T200)).norm.pow 2).continuousOn
  · constructor <;> linarith
  · refine sq_pos_iff.mpr (norm_ne_zero_iff.mpr ?_)
    change (bumpPlusReal ε ((ε / 2 : ℝ) : AddCircle T200) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    refine ne_of_gt (mul_pos ?_ ?_)
    · refine lt_max_iff.mpr (Or.inr (lt_min ?_ ?_))
      · rw [sVal_coe]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      · rw [sVal_coe, sub_pos]
        exact Real.strictMonoOn_sin
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos])
    · refine lt_max_iff.mpr (Or.inr (sub_pos.mpr ?_))
      rw [cVal_coe, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos])

private lemma bumpMinus_eq_zero_of_Icc_pos (ε : ℝ) {θ : ℝ} (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ 50) :
    bumpMinus ε (θ : AddCircle T200) = 0 := by
  change bumpPlus ε ((-θ : ℝ) : AddCircle T200) = 0
  exact bumpPlus_eq_zero_of_Icc_neg ε (by linarith) (by linarith)

private lemma bumpMinus_eq_zero_of_Icc_neg (ε : ℝ) (hε0 : 0 < ε) {θ : ℝ} (hθ1 : -50 ≤ θ)
    (hθ2 : θ ≤ -ε) : bumpMinus ε (θ : AddCircle T200) = 0 := by
  change bumpPlus ε ((-θ : ℝ) : AddCircle T200) = 0
  exact bumpPlus_eq_zero_of_Icc_pos ε hε0 (by linarith) (by linarith)

private lemma sum_jumpSpace_fst (F : Finset ℤ) (g : ℤ → JumpSpace) (p : Set.Icc (0 : ℝ) 1) :
    (∑ k ∈ F, g k).1 p = ∑ k ∈ F, (g k).1 p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_jumpSpace_snd (F : Finset ℤ) (g : ℤ → JumpSpace) (p : Set.Icc (0 : ℝ) 1) :
    (∑ k ∈ F, g k).2 p = ∑ k ∈ F, (g k).2 p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma trigPoly_eval_left (F : Finset ℤ) (c : ℤ → ℂ) (f : JumpSpace) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f).1 (proj01 x) =
      (∑ k ∈ F, c k • @fourier T200 k ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)) *
        f.1 (proj01 x)) ∧
    ((∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f).2 (proj01 x) =
      (∑ k ∈ F, c k • @fourier T200 k (((1 / 2 - x : ℝ) : AddCircle T200))) *
        f.2 (proj01 x)) := by
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hpx : (proj01 x).1 ≤ 1 / 2 := by rw [proj01_of_mem hx01]; exact hx.2
  have hpx_val : (proj01 x).1 = x := by rw [proj01_of_mem hx01]
  constructor
  · rw [sum_jumpSpace_fst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul,
      (jumpGroup_apply_left (-2 * Real.pi * (k : ℝ) / T200) f hpx).1, hpx_val, smul_eq_mul,
      fourier_coe_apply, mul_assoc (c k)]
    refine congrArg (fun z ↦ c k * (z * f.1 (proj01 x))) (congrArg Complex.exp ?_)
    dsimp only [T200]; push_cast; ring
  · rw [sum_jumpSpace_snd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul,
      (jumpGroup_apply_left (-2 * Real.pi * (k : ℝ) / T200) f hpx).2, hpx_val, smul_eq_mul,
      fourier_coe_apply, mul_assoc (c k)]
    refine congrArg (fun z ↦ c k * (z * f.2 (proj01 x))) (congrArg Complex.exp ?_)
    dsimp only [T200]; push_cast; ring

private def uFst (f : JumpSpace) (x : ℝ) : ℂ :=
  (5 / 4 : ℂ) * f.1 (proj01 x) - (3 / 4 : ℂ) * f.2 (proj01 x)

private def uSnd (f : JumpSpace) (x : ℝ) : ℂ :=
  -(3 / 4 : ℂ) * f.1 (proj01 x) + (5 / 4 : ℂ) * f.2 (proj01 x)

private lemma continuous_uFst (f : JumpSpace) : Continuous (uFst f) :=
  (continuous_const.mul (f.1.continuous.comp continuous_proj01)).sub
    (continuous_const.mul (f.2.continuous.comp continuous_proj01))

private lemma continuous_uSnd (f : JumpSpace) : Continuous (uSnd f) :=
  (continuous_const.mul (f.1.continuous.comp continuous_proj01)).add
    (continuous_const.mul (f.2.continuous.comp continuous_proj01))

private lemma norm_sq_eq_mul_conj_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma trigPoly_eval_right_norm_sq (F : Finset ℤ) (c : ℤ → ℂ) (f : JumpSpace) {x : ℝ}
    (hx : x ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    let w := ∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f
    let P : C(AddCircle T200, ℂ) := ∑ k ∈ F, c k • @fourier T200 k
    ‖w.1 (proj01 x)‖ ^ 2 - ‖w.2 (proj01 x)‖ ^ 2 =
      ‖P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
        ‖P ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2 := by
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(by linarith [hx.1]), hx.2⟩
  have hpx_gt : ¬ (proj01 x).1 ≤ 1 / 2 := by
    rw [proj01_of_mem hx01]
    exact not_le_of_gt hx.1
  have hpx_val : (proj01 x).1 = x := by rw [proj01_of_mem hx01]
  set P : C(AddCircle T200, ℂ) := ∑ k ∈ F, c k • @fourier T200 k
  set v1 : ℂ := P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200) * uFst f x
  set v2 : ℂ := P ((-(x - 1 / 2) : ℝ) : AddCircle T200) * uSnd f x
  have hP_eval : ∀ θ : ℝ, P (θ : AddCircle T200) =
      ∑ k ∈ F, c k * @fourier T200 k (θ : AddCircle T200) := by
    intro θ
    simp only [P, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hw1 : (∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f).1 (proj01 x) =
      (5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2 := by
    rw [sum_jumpSpace_fst]
    simp only [v1, v2, hP_eval, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul,
      (jumpGroup_apply_right (-2 * Real.pi * (k : ℝ) / T200) f hpx_gt).1, hpx_val,
      fourier_coe_apply, fourier_coe_apply]
    dsimp only [uFst, uSnd, T200]
    have he1 : Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) *
        ((-2 * Real.pi * (k : ℝ) / 200 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * ((-100 * (x - 1 / 2) : ℝ) : ℂ) / 200) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) *
        ((-2 * Real.pi * (k : ℝ) / 200 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * ((-(x - 1 / 2) : ℝ) : ℂ) / 200) := by
      congr 1; push_cast; ring
    rw [he1, he2]; push_cast; ring
  have hw2 : (∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f).2 (proj01 x) =
      (3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2 := by
    rw [sum_jumpSpace_snd]
    simp only [v1, v2, hP_eval, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul,
      (jumpGroup_apply_right (-2 * Real.pi * (k : ℝ) / T200) f hpx_gt).2, hpx_val,
      fourier_coe_apply, fourier_coe_apply]
    dsimp only [uFst, uSnd, T200]
    have he1 : Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) *
        ((-2 * Real.pi * (k : ℝ) / 200 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * ((-100 * (x - 1 / 2) : ℝ) : ℂ) / 200) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) *
        ((-2 * Real.pi * (k : ℝ) / 200 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * ((-(x - 1 / 2) : ℝ) : ℂ) / 200) := by
      congr 1; push_cast; ring
    rw [he1, he2]; push_cast; ring
  have hS : ((5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2) * conj ((5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2) -
      ((3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2) * conj ((3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2) =
      v1 * conj v1 - v2 * conj v2 := by
    simp only [map_add, map_mul, map_div₀, map_ofNat]
    ring
  dsimp only
  rw [show ‖P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
      ‖P ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2 = ‖v1‖ ^ 2 - ‖v2‖ ^ 2 by
    simp only [v1, v2, norm_mul, mul_pow]]
  rw [hw1, hw2, norm_sq_eq_mul_conj_re, norm_sq_eq_mul_conj_re, norm_sq_eq_mul_conj_re v1,
    norm_sq_eq_mul_conj_re v2, ← Complex.sub_re, ← Complex.sub_re, hS]

private def evalDiff (f : JumpSpace) (φ : C(AddCircle T200, ℂ)) : ℝ :=
  (∫ x in (0 : ℝ)..(1 / 2),
      (‖φ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 -
        ‖φ (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2)) +
    (∫ x in (1 / 2 : ℝ)..1,
      (‖φ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
        ‖φ ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2))

private lemma evalDiff_eq_jumpForm (F : Finset ℤ) (c : ℤ → ℂ) (f : JumpSpace) :
    evalDiff f (∑ k ∈ F, c k • @fourier T200 k) =
      (jumpForm (∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f)
        (∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f)).re := by
  set w := ∑ k ∈ F, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) f
  set P : C(AddCircle T200, ℂ) := ∑ k ∈ F, c k • @fourier T200 k
  rw [jumpForm_self_re_eq w]
  have hw1 : Continuous (fun x ↦ ‖w.1 (proj01 x)‖ ^ 2) :=
    (w.1.continuous.comp continuous_proj01).norm.pow 2
  have hw2 : Continuous (fun x ↦ ‖w.2 (proj01 x)‖ ^ 2) :=
    (w.2.continuous.comp continuous_proj01).norm.pow 2
  have hsub :
      (∫ x in (0 : ℝ)..1, ‖w.1 (proj01 x)‖ ^ 2) - (∫ x in (0 : ℝ)..1, ‖w.2 (proj01 x)‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, (‖w.1 (proj01 x)‖ ^ 2 - ‖w.2 (proj01 x)‖ ^ 2) :=
    (intervalIntegral.integral_sub (hw1.intervalIntegrable 0 1) (hw2.intervalIntegrable 0 1)).symm
  have hsplit : (∫ x in (0 : ℝ)..1, (‖w.1 (proj01 x)‖ ^ 2 - ‖w.2 (proj01 x)‖ ^ 2)) =
      (∫ x in (0 : ℝ)..(1 / 2), (‖w.1 (proj01 x)‖ ^ 2 - ‖w.2 (proj01 x)‖ ^ 2)) +
        (∫ x in (1 / 2 : ℝ)..1, (‖w.1 (proj01 x)‖ ^ 2 - ‖w.2 (proj01 x)‖ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hw1.sub hw2).intervalIntegrable 0 (1 / 2))
      ((hw1.sub hw2).intervalIntegrable (1 / 2) 1)).symm
  rw [hsub, hsplit, evalDiff]
  congr 1
  · refine (intervalIntegral.integral_congr fun x hx ↦ ?_).symm
    rw [Set.uIcc_of_le (by norm_num)] at hx
    obtain ⟨hl, hr⟩ := trigPoly_eval_left F c f hx
    have h1 : P ((100 * (1 / 2 - x) : ℝ) : AddCircle T200) =
        ∑ k ∈ F, c k • @fourier T200 k ((100 * (1 / 2 - x) : ℝ) : AddCircle T200) := by
      simp [P]
    have h2 : P (((1 / 2 - x : ℝ) : AddCircle T200)) =
        ∑ k ∈ F, c k • @fourier T200 k (((1 / 2 - x : ℝ) : AddCircle T200)) := by
      simp [P]
    rw [hl, hr, h1, h2, norm_mul, norm_mul, mul_pow, mul_pow]
  · rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine (setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_).symm
    exact trigPoly_eval_right_norm_sq F c f hx

private lemma continuous_evalDiff_term1 (f : JumpSpace) (φ : C(AddCircle T200, ℂ)) :
    Continuous fun x : ℝ ↦
      ‖φ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 := by
  have h1 : Continuous fun x : ℝ ↦ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200) :=
    (AddCircle.continuous_mk' T200).comp (continuous_const.mul (continuous_const.sub continuous_id))
  exact ((φ.continuous.comp h1).norm.pow 2).mul ((f.1.continuous.comp continuous_proj01).norm.pow 2)

private lemma continuous_evalDiff_term2 (f : JumpSpace) (φ : C(AddCircle T200, ℂ)) :
    Continuous fun x : ℝ ↦
      ‖φ (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2 := by
  have h1 : Continuous fun x : ℝ ↦ ((1 / 2 - x : ℝ) : AddCircle T200) :=
    (AddCircle.continuous_mk' T200).comp (continuous_const.sub continuous_id)
  exact ((φ.continuous.comp h1).norm.pow 2).mul ((f.2.continuous.comp continuous_proj01).norm.pow 2)

private lemma continuous_evalDiff_term3 (f : JumpSpace) (φ : C(AddCircle T200, ℂ)) :
    Continuous fun x : ℝ ↦
      ‖φ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 := by
  have h1 : Continuous fun x : ℝ ↦ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200) :=
    (AddCircle.continuous_mk' T200).comp (continuous_const.mul (continuous_id.sub continuous_const))
  exact ((φ.continuous.comp h1).norm.pow 2).mul ((continuous_uFst f).norm.pow 2)

private lemma continuous_evalDiff_term4 (f : JumpSpace) (φ : C(AddCircle T200, ℂ)) :
    Continuous fun x : ℝ ↦
      ‖φ ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2 := by
  have h1 : Continuous fun x : ℝ ↦ ((-(x - 1 / 2) : ℝ) : AddCircle T200) :=
    (AddCircle.continuous_mk' T200).comp (continuous_id.sub continuous_const).neg
  exact ((φ.continuous.comp h1).norm.pow 2).mul ((continuous_uSnd f).norm.pow 2)

private lemma abs_evalDiff_sub_le (f : JumpSpace) (P φ : C(AddCircle T200, ℂ)) :
    |evalDiff f P - evalDiff f φ| ≤
      (‖f.1‖ ^ 2 + ‖f.2‖ ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) *
        (‖P - φ‖ * (‖P - φ‖ + 2 * ‖φ‖)) := by
  have hnorm_sq_diff : ∀ z : AddCircle T200,
      |‖P z‖ ^ 2 - ‖φ z‖ ^ 2| ≤ ‖P - φ‖ * (‖P - φ‖ + 2 * ‖φ‖) := fun z ↦ by
    have hd : |‖P z‖ - ‖φ z‖| ≤ ‖P - φ‖ :=
      (abs_norm_sub_norm_le (P z) (φ z)).trans ((P - φ).norm_coe_le_norm z)
    have hs : ‖P z‖ + ‖φ z‖ ≤ ‖P - φ‖ + 2 * ‖φ‖ := by
      have h1 : ‖P z‖ ≤ ‖P - φ‖ + ‖φ‖ := by
        calc ‖P z‖ = ‖(P - φ) z + φ z‖ := by simp
          _ ≤ ‖(P - φ) z‖ + ‖φ z‖ := norm_add_le _ _
          _ ≤ ‖P - φ‖ + ‖φ‖ := add_le_add ((P - φ).norm_coe_le_norm z) (φ.norm_coe_le_norm z)
      linarith [φ.norm_coe_le_norm z]
    calc |‖P z‖ ^ 2 - ‖φ z‖ ^ 2|
        = |‖P z‖ - ‖φ z‖| * (‖P z‖ + ‖φ z‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm]
      _ ≤ ‖P - φ‖ * (‖P - φ‖ + 2 * ‖φ‖) :=
          mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  set M := ‖P - φ‖ * (‖P - φ‖ + 2 * ‖φ‖)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (by positivity))
  have hf1 : ∀ x : ℝ, ‖f.1 (proj01 x)‖ ^ 2 ≤ ‖f.1‖ ^ 2 := fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) (f.1.norm_coe_le_norm _) 2
  have hf2 : ∀ x : ℝ, ‖f.2 (proj01 x)‖ ^ 2 ≤ ‖f.2‖ ^ 2 := fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) (f.2.norm_coe_le_norm _) 2
  have hu1 : ∀ x : ℝ, ‖uFst f x‖ ^ 2 ≤ (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 := fun x ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖uFst f x‖
        ≤ ‖(5 / 4 : ℂ) * f.1 (proj01 x)‖ + ‖(3 / 4 : ℂ) * f.2 (proj01 x)‖ := norm_sub_le _ _
      _ ≤ (5 / 4 : ℝ) * ‖f.1‖ + (3 / 4 : ℝ) * ‖f.2‖ := by
          rw [norm_mul, norm_mul]; norm_num
          exact add_le_add (mul_le_mul_of_nonneg_left (f.1.norm_coe_le_norm _) (by norm_num))
            (mul_le_mul_of_nonneg_left (f.2.norm_coe_le_norm _) (by norm_num))
      _ ≤ 2 * (‖f.1‖ + ‖f.2‖) := by linarith [norm_nonneg f.1, norm_nonneg f.2]
  have hu2 : ∀ x : ℝ, ‖uSnd f x‖ ^ 2 ≤ (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 := fun x ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖uSnd f x‖
        ≤ ‖-(3 / 4 : ℂ) * f.1 (proj01 x)‖ + ‖(5 / 4 : ℂ) * f.2 (proj01 x)‖ := norm_add_le _ _
      _ ≤ (3 / 4 : ℝ) * ‖f.1‖ + (5 / 4 : ℝ) * ‖f.2‖ := by
          rw [norm_mul, norm_mul, norm_neg]; norm_num
          exact add_le_add (mul_le_mul_of_nonneg_left (f.1.norm_coe_le_norm _) (by norm_num))
            (mul_le_mul_of_nonneg_left (f.2.norm_coe_le_norm _) (by norm_num))
      _ ≤ 2 * (‖f.1‖ + ‖f.2‖) := by linarith [norm_nonneg f.1, norm_nonneg f.2]
  let aP : ℝ → ℝ := fun x ↦
    ‖P ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 -
      ‖P (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2
  let aφ : ℝ → ℝ := fun x ↦
    ‖φ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 -
      ‖φ (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2
  let bP : ℝ → ℝ := fun x ↦
    ‖P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
      ‖P ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2
  let bφ : ℝ → ℝ := fun x ↦
    ‖φ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
      ‖φ ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2
  have haP : IntervalIntegrable aP volume 0 (1 / 2) :=
    (continuous_evalDiff_term1 f P).sub (continuous_evalDiff_term2 f P) |>.intervalIntegrable _ _
  have haφ : IntervalIntegrable aφ volume 0 (1 / 2) :=
    (continuous_evalDiff_term1 f φ).sub (continuous_evalDiff_term2 f φ) |>.intervalIntegrable _ _
  have hbP : IntervalIntegrable bP volume (1 / 2) 1 :=
    (continuous_evalDiff_term3 f P).sub (continuous_evalDiff_term4 f P) |>.intervalIntegrable _ _
  have hbφ : IntervalIntegrable bφ volume (1 / 2) 1 :=
    (continuous_evalDiff_term3 f φ).sub (continuous_evalDiff_term4 f φ) |>.intervalIntegrable _ _
  have hI1 : |(∫ x in (0 : ℝ)..(1 / 2), aP x) - (∫ x in (0 : ℝ)..(1 / 2), aφ x)| ≤
      (1 / 2 : ℝ) * ((‖f.1‖ ^ 2 + ‖f.2‖ ^ 2) * M) := by
    rw [← intervalIntegral.integral_sub haP haφ]
    refine (intervalIntegral.abs_integral_le_integral_abs (a := 0) (b := 1 / 2)
      (by norm_num)).trans ?_
    have hconst : (1 / 2 : ℝ) * ((‖f.1‖ ^ 2 + ‖f.2‖ ^ 2) * M) =
        ∫ _ in (0 : ℝ)..(1 / 2), (‖f.1‖ ^ 2 + ‖f.2‖ ^ 2) * M := by simp; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (haP.sub haφ).abs
      intervalIntegrable_const fun x _ ↦ ?_
    calc |aP x - aφ x|
        = |(‖P ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2) * ‖f.1 (proj01 x)‖ ^ 2 -
            (‖P (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 -
              ‖φ (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2) * ‖f.2 (proj01 x)‖ ^ 2| := by
            dsimp only [aP, aφ]; ring_nf
      _ ≤ |‖P ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2| * ‖f.1 (proj01 x)‖ ^ 2 +
            |‖P (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 -
              ‖φ (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2| * ‖f.2 (proj01 x)‖ ^ 2 := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖f.1 (proj01 x)‖),
              abs_of_nonneg (sq_nonneg ‖f.2 (proj01 x)‖)]
      _ ≤ M * ‖f.1‖ ^ 2 + M * ‖f.2‖ ^ 2 :=
            add_le_add (mul_le_mul (hnorm_sq_diff _) (hf1 x) (sq_nonneg _) hM)
              (mul_le_mul (hnorm_sq_diff _) (hf2 x) (sq_nonneg _) hM)
      _ = (‖f.1‖ ^ 2 + ‖f.2‖ ^ 2) * M := by ring
  have hI2 : |(∫ x in (1 / 2 : ℝ)..1, bP x) - (∫ x in (1 / 2 : ℝ)..1, bφ x)| ≤
      (1 / 2 : ℝ) * (((2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) * M) := by
    rw [← intervalIntegral.integral_sub hbP hbφ]
    refine (intervalIntegral.abs_integral_le_integral_abs (a := 1 / 2) (b := 1)
      (by norm_num)).trans ?_
    have hconst : (1 / 2 : ℝ) * (((2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) * M) =
        ∫ _ in (1 / 2 : ℝ)..1,
          ((2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) * M := by
      simp [intervalIntegral.integral_const]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (hbP.sub hbφ).abs
      intervalIntegrable_const fun x _ ↦ ?_
    calc |bP x - bφ x|
        = |(‖P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2) * ‖uFst f x‖ ^ 2 -
            (‖P ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2) * ‖uSnd f x‖ ^ 2| := by
            dsimp only [bP, bφ]; ring_nf
      _ ≤ |‖P ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2| * ‖uFst f x‖ ^ 2 +
            |‖P ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 -
              ‖φ ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2| * ‖uSnd f x‖ ^ 2 := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖uFst f x‖),
              abs_of_nonneg (sq_nonneg ‖uSnd f x‖)]
      _ ≤ M * (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + M * (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 :=
            add_le_add (mul_le_mul (hnorm_sq_diff _) (hu1 x) (sq_nonneg _) hM)
              (mul_le_mul (hnorm_sq_diff _) (hu2 x) (sq_nonneg _) hM)
      _ = ((2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) * M := by ring
  change |(∫ x in (0 : ℝ)..(1 / 2), aP x) + (∫ x in (1 / 2 : ℝ)..1, bP x) -
      ((∫ x in (0 : ℝ)..(1 / 2), aφ x) + (∫ x in (1 / 2 : ℝ)..1, bφ x))| ≤ _
  rw [show (∫ x in (0 : ℝ)..(1 / 2), aP x) + (∫ x in (1 / 2 : ℝ)..1, bP x) -
        ((∫ x in (0 : ℝ)..(1 / 2), aφ x) + (∫ x in (1 / 2 : ℝ)..1, bφ x)) =
      ((∫ x in (0 : ℝ)..(1 / 2), aP x) - (∫ x in (0 : ℝ)..(1 / 2), aφ x)) +
        ((∫ x in (1 / 2 : ℝ)..1, bP x) - (∫ x in (1 / 2 : ℝ)..1, bφ x)) by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add hI1 hI2)
  have hpos1 : 0 ≤ (‖f.1‖ ^ 2 + ‖f.2‖ ^ 2) * M := by positivity
  have hpos2 : 0 ≤ ((2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2) * M := by positivity
  linarith

private lemma sign_evalDiff_nonneg_of_span (f : JumpSpace) (s : ℝ)
    (hs : ∀ P ∈ Submodule.span ℂ (Set.range (@fourier T200)), 0 ≤ s * evalDiff f P)
    (φ : C(AddCircle T200, ℂ)) : 0 ≤ s * evalDiff f φ := by
  by_contra hlt
  push Not at hlt
  set η := -(s * evalDiff f φ)
  have hη : 0 < η := neg_pos.mpr hlt
  set C := ‖f.1‖ ^ 2 + ‖f.2‖ ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2 + (2 * (‖f.1‖ + ‖f.2‖)) ^ 2
  have hC : 0 ≤ C := by positivity
  set δ := min (1 : ℝ) (η / ((|s| + 1) * (C + 1) * (1 + 2 * ‖φ‖)))
  have hδ : 0 < δ := by positivity
  have hcl : φ ∈ closure (Submodule.span ℂ (Set.range (@fourier T200)) :
      Set C(AddCircle T200, ℂ)) := by
    have hmem : φ ∈ (Submodule.span ℂ (Set.range (@fourier T200))).topologicalClosure := by
      rw [span_fourier_closure_eq_top (T := T200)]
      exact Submodule.mem_top
    simpa only [Submodule.topologicalClosure_coe] using SetLike.mem_coe.mpr hmem
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  rw [dist_comm, dist_eq_norm] at hP_dist
  have hP1 : ‖P - φ‖ < 1 := hP_dist.trans_le (min_le_left _ _)
  have hP2 : ‖P - φ‖ < η / ((|s| + 1) * (C + 1) * (1 + 2 * ‖φ‖)) :=
    hP_dist.trans_le (min_le_right _ _)
  have hdiff : |s * evalDiff f P - s * evalDiff f φ| < η := by
    rw [← mul_sub, abs_mul]
    calc |s| * |evalDiff f P - evalDiff f φ|
        ≤ |s| * (C * (‖P - φ‖ * (‖P - φ‖ + 2 * ‖φ‖))) :=
          mul_le_mul_of_nonneg_left (abs_evalDiff_sub_le f P φ) (abs_nonneg s)
      _ ≤ (|s| + 1) * ((C + 1) * (‖P - φ‖ * (1 + 2 * ‖φ‖))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = ((|s| + 1) * (C + 1) * (1 + 2 * ‖φ‖)) * ‖P - φ‖ := by ring
      _ < ((|s| + 1) * (C + 1) * (1 + 2 * ‖φ‖)) *
            (η / ((|s| + 1) * (C + 1) * (1 + 2 * ‖φ‖))) :=
          mul_lt_mul_of_pos_left hP2 (by positivity)
      _ = η := by field_simp
  have hSP := hs P hP_mem
  have habs := abs_lt.mp hdiff
  linarith

private lemma evalDiff_bumpPlus (f : JumpSpace) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    evalDiff f (bumpPlus ε) =
      (100 : ℝ)⁻¹ * (∫ z in (0 : ℝ)..ε,
          ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 (1 / 2 - z / 100))‖ ^ 2) -
        (∫ z in (0 : ℝ)..ε,
          ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖f.2 (proj01 (1 / 2 - z))‖ ^ 2) := by
  rw [evalDiff]
  have hI2 : (∫ x in (1 / 2 : ℝ)..1,
      (‖bumpPlus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
        ‖bumpPlus ε ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2)) = 0 := by
    have hz : ∫ x in (1 / 2 : ℝ)..1,
        (‖bumpPlus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2 -
          ‖bumpPlus ε ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2) =
        ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [bumpPlus_eq_zero_of_Icc_neg ε (by linarith [hx.1, hx.2]) (by linarith [hx.1]),
        bumpPlus_eq_zero_of_Icc_neg ε (by linarith [hx.1, hx.2]) (by linarith [hx.1])]
      simp
    rwa [intervalIntegral.integral_zero] at hz
  rw [hI2, add_zero, intervalIntegral.integral_sub
    ((continuous_evalDiff_term1 f (bumpPlus ε)).intervalIntegrable 0 (1 / 2))
    ((continuous_evalDiff_term2 f (bumpPlus ε)).intervalIntegrable 0 (1 / 2))]
  congr 1
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_evalDiff_term1 f (bumpPlus ε)).intervalIntegrable 0 (1 / 2 - ε / 100))
      ((continuous_evalDiff_term1 f (bumpPlus ε)).intervalIntegrable (1 / 2 - ε / 100) (1 / 2))]
    have hzero : (∫ x in (0 : ℝ)..(1 / 2 - ε / 100),
        ‖bumpPlus ε ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 *
          ‖f.1 (proj01 x)‖ ^ 2) = 0 := by
      have hz : (∫ x in (0 : ℝ)..(1 / 2 - ε / 100),
          ‖bumpPlus ε ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2) =
          ∫ _ in (0 : ℝ)..(1 / 2 - ε / 100), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [bumpPlus_eq_zero_of_Icc_pos ε hε0 (by linarith [hx.2]) (by linarith [hx.1])]
        simp
      rwa [intervalIntegral.integral_zero] at hz
    rw [hzero, zero_add]
    have hsub : (∫ x in (1 / 2 - ε / 100)..(1 / 2 : ℝ),
        ‖bumpPlus ε ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2) =
        ∫ y in (0 : ℝ)..(ε / 100),
          ‖bumpPlus ε ((100 * y : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 (1 / 2 - y))‖ ^ 2 := by
      have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ ↦
        ‖bumpPlus ε ((100 * y : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 (1 / 2 - y))‖ ^ 2)
        (1 / 2 : ℝ) (a := 1 / 2 - ε / 100) (b := 1 / 2)
      simpa [sub_sub_cancel] using hc
    rw [hsub]
    have hmul := intervalIntegral.integral_comp_mul_left (f := fun z : ℝ ↦
      ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 (1 / 2 - z / 100))‖ ^ 2)
      (c := (100 : ℝ)) (by norm_num) (a := 0) (b := ε / 100)
    have hfun : (fun x : ℝ ↦
        ‖bumpPlus ε ((100 * x : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 (1 / 2 - x))‖ ^ 2) =
        fun x : ℝ ↦
          ‖bumpPlus ε ((100 * x : ℝ) : AddCircle T200)‖ ^ 2 *
            ‖f.1 (proj01 (1 / 2 - 100 * x / 100))‖ ^ 2 := by
      ext x; ring_nf
    rw [hfun]
    simpa [mul_zero, mul_div_cancel₀ _ (by norm_num : (100 : ℝ) ≠ 0)] using hmul
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_evalDiff_term2 f (bumpPlus ε)).intervalIntegrable 0 (1 / 2 - ε))
      ((continuous_evalDiff_term2 f (bumpPlus ε)).intervalIntegrable (1 / 2 - ε) (1 / 2))]
    have hzero : (∫ x in (0 : ℝ)..(1 / 2 - ε),
        ‖bumpPlus ε (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2) = 0 := by
      have hz : (∫ x in (0 : ℝ)..(1 / 2 - ε),
          ‖bumpPlus ε (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2) =
          ∫ _ in (0 : ℝ)..(1 / 2 - ε), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [bumpPlus_eq_zero_of_Icc_pos ε hε0 (by linarith [hx.2]) (by linarith [hx.1])]
        simp
      rwa [intervalIntegral.integral_zero] at hz
    rw [hzero, zero_add]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun z : ℝ ↦
      ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖f.2 (proj01 (1 / 2 - z))‖ ^ 2)
      (1 / 2 : ℝ) (a := 1 / 2 - ε) (b := 1 / 2)
    simpa [sub_sub_cancel] using hc

private lemma evalDiff_bumpMinus (f : JumpSpace) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    evalDiff f (bumpMinus ε) =
      (100 : ℝ)⁻¹ * (∫ z in (0 : ℝ)..ε,
          ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖uFst f (1 / 2 + z / 100)‖ ^ 2) -
        (∫ z in (0 : ℝ)..ε,
          ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖uSnd f (1 / 2 + z)‖ ^ 2) := by
  rw [evalDiff]
  have hI1 : (∫ x in (0 : ℝ)..(1 / 2),
      (‖bumpMinus ε ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 -
        ‖bumpMinus ε (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2)) = 0 := by
    have hz : (∫ x in (0 : ℝ)..(1 / 2),
        (‖bumpMinus ε ((100 * (1 / 2 - x) : ℝ) : AddCircle T200)‖ ^ 2 * ‖f.1 (proj01 x)‖ ^ 2 -
          ‖bumpMinus ε (((1 / 2 - x : ℝ) : AddCircle T200))‖ ^ 2 * ‖f.2 (proj01 x)‖ ^ 2)) =
        ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [bumpMinus_eq_zero_of_Icc_pos ε (by linarith [hx.2]) (by linarith [hx.1]),
        bumpMinus_eq_zero_of_Icc_pos ε (by linarith [hx.2]) (by linarith [hx.1])]
      simp
    rwa [intervalIntegral.integral_zero] at hz
  rw [hI1, zero_add, intervalIntegral.integral_sub
    ((continuous_evalDiff_term3 f (bumpMinus ε)).intervalIntegrable (1 / 2) 1)
    ((continuous_evalDiff_term4 f (bumpMinus ε)).intervalIntegrable (1 / 2) 1)]
  congr 1
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_evalDiff_term3 f (bumpMinus ε)).intervalIntegrable (1 / 2) (1 / 2 + ε / 100))
      ((continuous_evalDiff_term3 f (bumpMinus ε)).intervalIntegrable (1 / 2 + ε / 100) 1)]
    have hzero : (∫ x in (1 / 2 + ε / 100)..1,
        ‖bumpMinus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2) = 0 := by
      have hz : (∫ x in (1 / 2 + ε / 100)..1,
          ‖bumpMinus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2) =
          ∫ _ in (1 / 2 + ε / 100)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [bumpMinus_eq_zero_of_Icc_neg ε hε0 (by linarith [hx.2]) (by linarith [hx.1])]
        simp
      rwa [intervalIntegral.integral_zero] at hz
    rw [hzero, add_zero]
    have hsub : (∫ x in (1 / 2 : ℝ)..(1 / 2 + ε / 100),
        ‖bumpMinus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f x‖ ^ 2) =
        ∫ y in (0 : ℝ)..(ε / 100),
          ‖bumpPlus ε ((100 * y : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f (1 / 2 + y)‖ ^ 2 := by
      have hcongr : ∀ x : ℝ,
          bumpMinus ε ((-100 * (x - 1 / 2) : ℝ) : AddCircle T200) =
            bumpPlus ε ((100 * (x - 1 / 2) : ℝ) : AddCircle T200) := fun x ↦ by
        change bumpPlus ε ((-(-100 * (x - 1 / 2)) : ℝ) : AddCircle T200) = _
        ring_nf
      rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hcongr x]]
      have hcomp := intervalIntegral.integral_comp_sub_right (f := fun y : ℝ ↦
        ‖bumpPlus ε ((100 * y : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f (1 / 2 + y)‖ ^ 2)
        (1 / 2 : ℝ) (a := 1 / 2) (b := 1 / 2 + ε / 100)
      simpa using hcomp
    rw [hsub]
    have hmul := intervalIntegral.integral_comp_mul_left (f := fun z : ℝ ↦
      ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖uFst f (1 / 2 + z / 100)‖ ^ 2)
      (c := (100 : ℝ)) (by norm_num) (a := 0) (b := ε / 100)
    have hfun : (fun x : ℝ ↦
        ‖bumpPlus ε ((100 * x : ℝ) : AddCircle T200)‖ ^ 2 * ‖uFst f (1 / 2 + x)‖ ^ 2) =
        fun x : ℝ ↦
          ‖bumpPlus ε ((100 * x : ℝ) : AddCircle T200)‖ ^ 2 *
            ‖uFst f (1 / 2 + 100 * x / 100)‖ ^ 2 := by
      ext x; ring_nf
    rw [hfun]
    simpa [mul_zero, mul_div_cancel₀ _ (by norm_num : (100 : ℝ) ≠ 0)] using hmul
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_evalDiff_term4 f (bumpMinus ε)).intervalIntegrable (1 / 2) (1 / 2 + ε))
      ((continuous_evalDiff_term4 f (bumpMinus ε)).intervalIntegrable (1 / 2 + ε) 1)]
    have hzero : (∫ x in (1 / 2 + ε)..1,
        ‖bumpMinus ε ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2) = 0 := by
      have hz : (∫ x in (1 / 2 + ε)..1,
          ‖bumpMinus ε ((-(x - 1 / 2) : ℝ) : AddCircle T200)‖ ^ 2 * ‖uSnd f x‖ ^ 2) =
          ∫ _ in (1 / 2 + ε)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [bumpMinus_eq_zero_of_Icc_neg ε hε0 (by linarith [hx.2]) (by linarith [hx.1])]
        simp
      rwa [intervalIntegral.integral_zero] at hz
    rw [hzero, add_zero]
    have hcongr : ∀ x : ℝ,
        bumpMinus ε ((-(x - 1 / 2) : ℝ) : AddCircle T200) =
          bumpPlus ε (((x - 1 / 2 : ℝ) : AddCircle T200)) := fun x ↦ by
      change bumpPlus ε ((-(-(x - 1 / 2)) : ℝ) : AddCircle T200) = _
      ring_nf
    rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hcongr x]]
    have hcomp := intervalIntegral.integral_comp_sub_right (f := fun z : ℝ ↦
      ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖uSnd f (1 / 2 + z)‖ ^ 2)
      (1 / 2 : ℝ) (a := 1 / 2) (b := 1 / 2 + ε)
    simpa using hcomp

private lemma ten_norm_le_of_weighted_integral {a b : ℝ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hineq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖b z‖ ^ 2) ≤
        (100 : ℝ)⁻¹ * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖a z‖ ^ 2)) :
    10 * ‖b 0‖ ≤ ‖a 0‖ := by
  have hsq : (10 * ‖b 0‖) ^ 2 ≤ ‖a 0‖ ^ 2 := by
    suffices h : ‖b 0‖ ^ 2 ≤ (100 : ℝ)⁻¹ * ‖a 0‖ ^ 2 by nlinarith
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (‖b 0‖ ^ 2 - (100 : ℝ)⁻¹ * ‖a 0‖ ^ 2) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have ha_cont : ContinuousAt (fun z ↦ ‖a z‖ ^ 2) 0 := (ha.norm.pow 2).continuousAt
    have hb_cont : ContinuousAt (fun z ↦ ‖b z‖ ^ 2) 0 := (hb.norm.pow 2).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp ha_cont δ hδ
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hb_cont δ hδ
    set ε := min (1 / 2 : ℝ) ((min δ₁ δ₂) / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos (lt_min hδ₁ hδ₂))
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε_bound : ε < min δ₁ δ₂ := by
      have := min_le_right (1 / 2 : ℝ) ((min δ₁ δ₂) / 2)
      linarith [lt_min hδ₁ hδ₂]
    have hIpos : 0 < ∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 :=
      bumpPlus_integral_sq_pos ε hε0 hε1
    have hbump_cont : Continuous fun z : ℝ ↦ ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 :=
      ((bumpPlus ε).continuous.comp (AddCircle.continuous_mk' T200)).norm.pow 2
    have hlow : (‖b 0‖ ^ 2 - δ) * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2) ≤
        ∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖b z‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hε0.le
        ((hbump_cont.const_mul _).intervalIntegrable 0 ε)
        ((hbump_cont.mul (hb.norm.pow 2)).intervalIntegrable 0 ε) fun z hz ↦ ?_
      have hdist : dist z 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
        exact hz.2.trans_lt (hε_bound.trans_le (min_le_right _ _))
      have hb_diff := h2 hdist
      rw [Real.dist_eq, abs_lt] at hb_diff
      nlinarith [hb_diff.1, sq_nonneg ‖bumpPlus ε (z : AddCircle T200)‖]
    have hhigh : (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 * ‖a z‖ ^ 2) ≤
        (‖a 0‖ ^ 2 + δ) * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hε0.le
        ((hbump_cont.mul (ha.norm.pow 2)).intervalIntegrable 0 ε)
        ((hbump_cont.const_mul _).intervalIntegrable 0 ε) fun z hz ↦ ?_
      have hdist : dist z 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
        exact hz.2.trans_lt (hε_bound.trans_le (min_le_left _ _))
      have ha_diff := h1 hdist
      rw [Real.dist_eq, abs_lt] at ha_diff
      nlinarith [ha_diff.2, sq_nonneg ‖bumpPlus ε (z : AddCircle T200)‖]
    have hineq_ε := hineq ε hε0 hε1
    have hcmp : (‖b 0‖ ^ 2 - δ) * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2) ≤
        (100 : ℝ)⁻¹ * (‖a 0‖ ^ 2 + δ) *
          (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2) := by
      linarith
    have hcancel := le_of_mul_le_mul_right hcmp hIpos
    dsimp only [δ] at hcancel
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- No fundamental decomposition `M` of `(JumpSpace, jumpForm)` has `jumpGroup`-invariant
subspaces `M.posSub` and `M.negSub` (`main.tex:943-951, 983-986`). -/
theorem jumpGroup_no_invariant_decomp :
    ¬ ∃ M : FundamentalDecomp jumpForm,
      ∀ t : ℝ,
        Submodule.map (jumpGroup t : JumpSpace →ₗ[ℂ] JumpSpace) M.posSub ≤ M.posSub ∧
          Submodule.map (jumpGroup t : JumpSpace →ₗ[ℂ] JumpSpace) M.negSub ≤ M.negSub := by
  rintro ⟨M, hM⟩
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hproj_half : proj01 (1 / 2 : ℝ) = half := proj01_of_mem ⟨by norm_num, by norm_num⟩
  have hpos_eval_nonneg : ∀ p ∈ M.posSub, ∀ φ : C(AddCircle T200, ℂ), 0 ≤ evalDiff p φ := by
    intro p hp φ
    have h1 := sign_evalDiff_nonneg_of_span p 1 (fun P hP ↦ ?_) φ
    · simpa only [one_mul] using h1
    · rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hP with ⟨c, rfl⟩
      change 0 ≤ 1 * evalDiff p (∑ k ∈ c.support, c k • @fourier T200 k)
      rw [one_mul, evalDiff_eq_jumpForm]
      have hw : (∑ k ∈ c.support, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) p) ∈
          M.posSub := by
        refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
        exact (hM _).1 ⟨p, hp, rfl⟩
      by_cases hw0 :
          (∑ k ∈ c.support, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) p) = 0
      · rw [hw0]; simp only [map_zero, Complex.zero_re, le_refl]
      · exact ((isPositiveSubspace_iff.mp M.pos_pos) _ hw hw0).le
  have hneg_eval_nonpos : ∀ n ∈ M.negSub, ∀ φ : C(AddCircle T200, ℂ), evalDiff n φ ≤ 0 := by
    intro n hn φ
    have h1 := sign_evalDiff_nonneg_of_span n (-1) (fun P hP ↦ ?_) φ
    · linarith
    · rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hP with ⟨c, rfl⟩
      change 0 ≤ -1 * evalDiff n (∑ k ∈ c.support, c k • @fourier T200 k)
      rw [evalDiff_eq_jumpForm]
      have hw : (∑ k ∈ c.support, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) n) ∈
          M.negSub := by
        refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
        exact (hM _).2 ⟨n, hn, rfl⟩
      by_cases hw0 :
          (∑ k ∈ c.support, c k • jumpGroup (-2 * Real.pi * (k : ℝ) / T200) n) = 0
      · rw [hw0]; simp only [map_zero, Complex.zero_re, mul_zero, le_refl]
      · linarith [(isNegativeSubspace_iff.mp M.neg_neg) _ hw hw0]
  have hp_vanish : ∀ p ∈ M.posSub, p.1 half = 0 ∧ p.2 half = 0 := by
    intro p hp
    have hleft : 10 * ‖p.2 half‖ ≤ ‖p.1 half‖ := by
      have hten := ten_norm_le_of_weighted_integral
        (a := fun z ↦ p.1 (proj01 (1 / 2 - z / 100)))
        (b := fun z ↦ p.2 (proj01 (1 / 2 - z)))
        (p.1.continuous.comp (continuous_proj01.comp
          (continuous_const.sub (continuous_id.div_const 100))))
        (p.2.continuous.comp (continuous_proj01.comp (continuous_const.sub continuous_id)))
        fun ε hε0 hε1 ↦ ?_
      · rw [zero_div, sub_zero, hproj_half] at hten; exact hten
      · have hev := hpos_eval_nonneg p hp (bumpPlus ε)
        rw [evalDiff_bumpPlus p hε0 hε1] at hev
        linarith
    have hright : 10 * ‖uSnd p (1 / 2)‖ ≤ ‖uFst p (1 / 2)‖ := by
      have hten := ten_norm_le_of_weighted_integral
        (a := fun z ↦ uFst p (1 / 2 + z / 100))
        (b := fun z ↦ uSnd p (1 / 2 + z))
        ((continuous_uFst p).comp (continuous_const.add (continuous_id.div_const 100)))
        ((continuous_uSnd p).comp (continuous_const.add continuous_id)) fun ε hε0 hε1 ↦ ?_
      · simpa using hten
      · have hev := hpos_eval_nonneg p hp (bumpMinus ε)
        rw [evalDiff_bumpMinus p hε0 hε1] at hev
        linarith
    have hrev : (3 / 4 : ℝ) * ‖p.1 half‖ - (5 / 4 : ℝ) * ‖p.2 half‖ ≤ ‖uSnd p (1 / 2)‖ := by
      simp only [uSnd, hproj_half]
      calc (3 / 4 : ℝ) * ‖p.1 half‖ - (5 / 4 : ℝ) * ‖p.2 half‖
          = ‖-(3 / 4 : ℂ) * p.1 half‖ - ‖(5 / 4 : ℂ) * p.2 half‖ := by
            rw [norm_mul, norm_mul, norm_neg]; norm_num
        _ ≤ ‖-(3 / 4 : ℂ) * p.1 half + (5 / 4 : ℂ) * p.2 half‖ := by
            have := norm_sub_le (-(3 / 4 : ℂ) * p.1 half + (5 / 4 : ℂ) * p.2 half)
              ((5 / 4 : ℂ) * p.2 half)
            simp only [add_sub_cancel_right] at this
            linarith
    have hufst : ‖uFst p (1 / 2)‖ ≤ (5 / 4 : ℝ) * ‖p.1 half‖ + (3 / 4 : ℝ) * ‖p.2 half‖ := by
      simp only [uFst, hproj_half]
      calc ‖(5 / 4 : ℂ) * p.1 half - (3 / 4 : ℂ) * p.2 half‖
          ≤ ‖(5 / 4 : ℂ) * p.1 half‖ + ‖(3 / 4 : ℂ) * p.2 half‖ := norm_sub_le _ _
        _ = (5 / 4 : ℝ) * ‖p.1 half‖ + (3 / 4 : ℝ) * ‖p.2 half‖ := by
            rw [norm_mul, norm_mul]; norm_num
    have hp1_zero : ‖p.1 half‖ = 0 := by
      have : ‖p.1 half‖ ≤ 0 := by linarith
      exact le_antisymm this (norm_nonneg _)
    have hp2_zero : ‖p.2 half‖ = 0 := by
      have : ‖p.2 half‖ ≤ 0 := by linarith [norm_nonneg (p.2 half)]
      exact le_antisymm this (norm_nonneg _)
    exact ⟨norm_eq_zero.mp hp1_zero, norm_eq_zero.mp hp2_zero⟩
  have hn_bound : ∀ n ∈ M.negSub, ‖n.1 half‖ ≤ 10 * ‖n.2 half‖ := by
    intro n hn
    have hten := ten_norm_le_of_weighted_integral
      (a := fun z ↦ (100 : ℂ) * n.2 (proj01 (1 / 2 - z)))
      (b := fun z ↦ n.1 (proj01 (1 / 2 - z / 100)))
      (continuous_const.mul
        (n.2.continuous.comp (continuous_proj01.comp (continuous_const.sub continuous_id))))
      (n.1.continuous.comp
        (continuous_proj01.comp (continuous_const.sub (continuous_id.div_const 100))))
      fun ε hε0 hε1 ↦ ?_
    · simp only [sub_zero, zero_div, hproj_half, norm_mul,
        show ‖(100 : ℂ)‖ = 100 by norm_num] at hten
      linarith
    · have hev := hneg_eval_nonpos n hn (bumpPlus ε)
      rw [evalDiff_bumpPlus n hε0 hε1] at hev
      have hscale :
          (100 : ℝ)⁻¹ * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 *
              ‖(100 : ℂ) * n.2 (proj01 (1 / 2 - z))‖ ^ 2) =
            100 * (∫ z in (0 : ℝ)..ε, ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 *
              ‖n.2 (proj01 (1 / 2 - z))‖ ^ 2) := by
        have hfun : (fun z : ℝ ↦ ‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 *
              ‖(100 : ℂ) * n.2 (proj01 (1 / 2 - z))‖ ^ 2) =
            fun z : ℝ ↦ 10000 * (‖bumpPlus ε (z : AddCircle T200)‖ ^ 2 *
              ‖n.2 (proj01 (1 / 2 - z))‖ ^ 2) := by
          ext z
          rw [norm_mul, show ‖(100 : ℂ)‖ = 100 by norm_num]
          ring
        rw [hfun, intervalIntegral.integral_const_mul]
        ring
      rw [hscale]
      linarith
  let e1 : JumpSpace := (1, 0)
  have hsum : M.posProj e1 + M.negProj e1 = e1 := M.posProj_add_negProj e1
  have hp_mem := hp_vanish (M.posProj e1) (M.posProj_mem e1)
  have hn_mem := hn_bound (M.negProj e1) (M.negProj_mem e1)
  have h1 : (M.negProj e1).1 half = 1 := by
    have hs := congrArg (fun f : JumpSpace ↦ f.1 half) hsum
    change (M.posProj e1).1 half + (M.negProj e1).1 half = 1 at hs
    rw [hp_mem.1, zero_add] at hs
    exact hs
  have h2 : (M.negProj e1).2 half = 0 := by
    have hs := congrArg (fun f : JumpSpace ↦ f.2 half) hsum
    change (M.posProj e1).2 half + (M.negProj e1).2 half = 0 at hs
    rw [hp_mem.2, zero_add] at hs
    exact hs
  rw [h1, h2, norm_one, norm_zero, mul_zero] at hn_mem
  linarith

/-- Formal refutation of the literal uncompleted conclusion of Theorem `\ref{uf53}`
(`main.tex:938-952, 983-986`): there exist a non-Hilbert indefinite inner product space
`(JumpSpace, jumpForm)` with a fundamental decomposition `jumpDecomp` and a `jumpForm`-unitary
group `jumpGroup` whose evolved symmetries `J_t` are uniformly bounded (`c = 16`), yet no
`jumpGroup`-invariant fundamental decomposition `M` of `JumpSpace` exists. -/
theorem disproof_uf53_incomplete :
    ¬ ∀ (H : Type) [AddCommGroup H] [Module ℂ H] (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
      (_hB : B.IsSymm) (L : FundamentalDecomp B)
      (U : ℝ → H ≃ₗ[ℂ] H) (_hU0 : U 0 = 1) (_hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
      (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
      (_hbd : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ f : H,
        L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f),
      ∃ M : FundamentalDecomp B,
        ∀ t : ℝ,
          Submodule.map (U t : H →ₗ[ℂ] H) M.posSub ≤ M.posSub ∧
            Submodule.map (U t : H →ₗ[ℂ] H) M.negSub ≤ M.negSub := by
  intro hall
  exact jumpGroup_no_invariant_decomp
    (hall JumpSpace jumpForm jumpForm_isSymm jumpDecomp jumpGroup jumpGroup_zero jumpGroup_add
      jumpGroup_isFormUnitary ⟨16, by norm_num, jumpGroup_evolvedSymm_uniform_bound⟩)

end JumpImpossibility

end Papers.arxiv_2411_04247

end
