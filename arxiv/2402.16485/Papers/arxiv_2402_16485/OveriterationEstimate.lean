module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_16485.ContractionLimit
public import Papers.arxiv_2402_16485.MultivariateZhuk

/-!
# Quantitative Overiteration Estimates for Univariate and Tensor-Product Bernstein Operators

Formalization of Section 4 (together with the quantitative univariate estimate `(1.1)` from
Section 1 and statement-discrepancy counterexamples for Sections 2 and 4) of Ana-Maria Acu and
Heiner Gonska, *Overiteration of $d$-variate tensor product Bernstein operators: a quantitative
result* (`arXiv:2402.16485v1`):

1. **Univariate quantitative overiteration estimates**: exact quadratic second-moment discrepancy
   `ContinuousMap.bernsteinCLM_sub_iterate_sq`, the sharp `9 / 4` pointwise second-modulus bound
   `ContinuousMap.abs_bernsteinCLM_iterate_sub_one_le` via Zhuk's $C^1$ Steklov smoothing and
   convex secant domination, the `9 / 2` historical bound
   `ContinuousMap.abs_bernsteinCLM_iterate_sub_one_le_nine_halves`, and the uniform norm corollary
   `ContinuousMap.norm_bernsteinCLM_iterate_sub_one_le`.
2. **Multivariate and bivariate quantitative overiteration estimates**: telescoping decomposition
   `ContinuousMap.mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_eq_sum` of multi-iterated tensor
   products, pointwise and uniform $d$-variate partial second-modulus bounds
   `ContinuousMap.abs_mvBernsteinIterOp_sub_mvLimitOp_le`,
   `ContinuousMap.abs_mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_le`,
   `ContinuousMap.mvBernsteinIterOp_const_sub_mvBernsteinIterOp_ones_eq`,
   `ContinuousMap.abs_mvBernsteinOp_iterate_sub_mvLimitOp_le`, and
   `ContinuousMap.norm_mvBernsteinOp_iterate_sub_mvLimitOp_le`, together with the bivariate bound
   `ContinuousMap.abs_bivBernsteinOp_iterate_sub_bivLimitOp_le`.
3. **Counterexamples for statement discrepancies**: concrete witnesses on canonical hypercube
   function spaces (`ContinuousMap.exists_mvBernsteinIterOp_sub_ne_mvParametricComp_sub`,
   `ContinuousMap.exists_bivBernsteinOp_sub_ne_comp_sub`, and
   `ContinuousMap.exists_mem_vertexFiber_norm_mul_contraction_not_lt_one`).

## Main declarations

- Univariate estimates: `ContinuousMap.bernsteinCLM_sub_iterate_sq`,
  `ContinuousMap.abs_bernsteinCLM_iterate_sub_one_le`,
  `ContinuousMap.abs_bernsteinCLM_iterate_sub_one_le_nine_halves`,
  `ContinuousMap.norm_bernsteinCLM_iterate_sub_one_le`.
- Multivariate and bivariate estimates:
  `ContinuousMap.mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_eq_sum`,
  `ContinuousMap.abs_mvBernsteinIterOp_sub_mvLimitOp_le`,
  `ContinuousMap.abs_mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_le`,
  `ContinuousMap.mvBernsteinIterOp_const_sub_mvBernsteinIterOp_ones_eq`,
  `ContinuousMap.abs_mvBernsteinOp_iterate_sub_mvLimitOp_le`,
  `ContinuousMap.norm_mvBernsteinOp_iterate_sub_mvLimitOp_le`,
  `ContinuousMap.abs_bivBernsteinOp_iterate_sub_bivLimitOp_le`.
- Statement-discrepancy witnesses:
  `ContinuousMap.exists_mvBernsteinIterOp_sub_ne_mvParametricComp_sub`,
  `ContinuousMap.exists_bivBernsteinOp_sub_ne_comp_sub`,
  `ContinuousMap.exists_mem_vertexFiber_norm_mul_contraction_not_lt_one`.

## Source correspondence

From `Acu_Gonska.tex` (`arXiv:2402.16485v1`):
- Section 1, `(1.1)` (lines 99–106): `abs_bernsteinCLM_iterate_sub_one_le_nine_halves`,
  `norm_bernsteinCLM_iterate_sub_one_le`.
- Section 2 (line 169): `exists_mem_vertexFiber_norm_mul_contraction_not_lt_one`.
- Section 4 (lines 263–287): `bernsteinCLM_sub_iterate_sq`, `abs_bernsteinCLM_iterate_sub_one_le`,
  `abs_bivBernsteinOp_iterate_sub_bivLimitOp_le`, `abs_mvBernsteinOp_iterate_sub_mvLimitOp_le`,
  `norm_mvBernsteinOp_iterate_sub_mvLimitOp_le`,
  `mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_eq_sum`,
  `abs_mvBernsteinIterOp_sub_mvLimitOp_le`,
  `abs_mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_le`,
  `mvBernsteinIterOp_const_sub_mvBernsteinIterOp_ones_eq`,
  `exists_mvBernsteinIterOp_sub_ne_mvParametricComp_sub`, `exists_bivBernsteinOp_sub_ne_comp_sub`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace Papers.arxiv_2402_16485

open ContinuousMap

/-! ### Univariate quantitative overiteration estimates -/

section UnivariateEstimate

private lemma bernsteinCLM_id {l : ℕ} (hl : 1 ≤ l) :
    bernsteinCLM l (ContinuousMap.subtypeVal unitInterval) =
      ContinuousMap.subtypeVal unitInterval := by
  have heq : ContinuousMap.subtypeVal unitInterval =
      (1 : ℝ) • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ 0 := by
    ext t; simp
  rw [heq, bernsteinCLM_affine hl 1 0]

private lemma bernsteinCLM_iterate_id {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ((bernsteinCLM l)^[n]) (ContinuousMap.subtypeVal unitInterval) =
      ContinuousMap.subtypeVal unitInterval := by
  have heq : ContinuousMap.subtypeVal unitInterval =
      (1 : ℝ) • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ 0 := by
    ext t; simp
  rw [heq, bernsteinCLM_iterate_affine hl n 1 0]

private lemma bernsteinCLM_quadDiff {l : ℕ} (hl : 1 ≤ l) :
    bernsteinCLM l (ContinuousMap.subtypeVal unitInterval -
      ContinuousMap.subtypeVal unitInterval ^ 2) =
      (1 - 1 / (l : ℝ)) • (ContinuousMap.subtypeVal unitInterval -
        ContinuousMap.subtypeVal unitInterval ^ 2) := by
  ext x
  rw [map_sub, ContinuousMap.sub_apply, bernsteinCLM_id hl, bernsteinCLM_sq hl x]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.pow_apply,
    ContinuousMap.subtypeVal_apply, smul_eq_mul]
  ring

/-- Exact second-moment overiteration identity: for `1 ≤ l`, `n : ℕ`, and `x ∈ [0, 1]`,
`B_1(e_2)(x) - (B_l^n e_2)(x) = x (1 - x) (1 - 1 / l)^n`, where `e_2(t) = t^2`. -/
theorem bernsteinCLM_sub_iterate_sq {l : ℕ} (hl : 1 ≤ l) (n : ℕ) (x : unitInterval) :
    bernsteinCLM 1 (ContinuousMap.subtypeVal unitInterval ^ 2) x -
      ((bernsteinCLM l)^[n] (ContinuousMap.subtypeVal unitInterval ^ 2)) x =
      (x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n := by
  let idMap : C(unitInterval, ℝ) := ContinuousMap.subtypeVal unitInterval
  let q : C(unitInterval, ℝ) := idMap - idMap ^ 2
  have hiter_q : ((bernsteinCLM l)^[n] q) = ((1 - 1 / (l : ℝ)) ^ n) • q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, bernsteinCLM_quadDiff hl, smul_smul,
        ← pow_succ]
  have hsq_eq : idMap ^ 2 = idMap - q := by dsimp [q]; abel
  have h1 : bernsteinCLM 1 (idMap ^ 2) x = (x : ℝ) := by
    rw [bernsteinCLM_one_apply]
    simp [idMap]
  have hn_eval : ((bernsteinCLM l)^[n] (idMap ^ 2)) x =
      (x : ℝ) - (1 - 1 / (l : ℝ)) ^ n * ((x : ℝ) - (x : ℝ) ^ 2) := by
    rw [hsq_eq, ← FunLike.coe_pow_eq_iterate, map_sub, ContinuousMap.sub_apply,
      FunLike.coe_pow_eq_iterate, bernsteinCLM_iterate_id hl n, hiter_q]
    simp [idMap, q]
  change bernsteinCLM 1 (idMap ^ 2) x - ((bernsteinCLM l)^[n] (idMap ^ 2)) x = _
  rw [h1, hn_eval]
  ring

private lemma norm_bernsteinCLM_iterate_le (l n : ℕ) (u : C(unitInterval, ℝ)) :
    ‖(bernsteinCLM l)^[n] u‖ ≤ ‖u‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖bernsteinCLM l ((bernsteinCLM l)^[n] u)‖
        ≤ ‖bernsteinCLM l‖ * ‖(bernsteinCLM l)^[n] u‖ := (bernsteinCLM l).le_opNorm _
      _ ≤ 1 * ‖(bernsteinCLM l)^[n] u‖ :=
          mul_le_mul_of_nonneg_right (norm_bernsteinCLM_le_one l) (norm_nonneg _)
      _ ≤ ‖u‖ := by linarith

private lemma bernsteinCLM_one_sub_iterate_nonneg {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    {φ : C(unitInterval, ℝ)} (hsec : 0 ≤ bernsteinCLM 1 φ - φ) :
    0 ≤ bernsteinCLM 1 φ - (bernsteinCLM l)^[n] φ := by
  have hfix : bernsteinCLM l (bernsteinCLM 1 φ) = bernsteinCLM 1 φ := by
    have haff : bernsteinCLM 1 φ =
        (φ 1 - φ 0) • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ (φ 0) := by
      ext t; rw [bernsteinCLM_one_apply]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.subtypeVal_apply, ContinuousMap.const_apply, smul_eq_mul]
      ring
    rw [haff, bernsteinCLM_affine hl]
  induction n with
  | zero => simpa using hsec
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hfix, ← map_sub]
    exact bernsteinCLM_nonneg l ih

private lemma convex_secant_zhukSmooth {h : ℝ} (hh0 : 0 < h) (hhb' : h ≤ ((1 : ℝ) - 0) / 2)
    (f : C(unitInterval, ℝ)) {s : ℝ} (hs : |s| ≤ 1) :
    let M := (eLpNorm (derivWithin (derivWithin (zhukSmoothFn hh0 hhb' f) unitInterval)
      unitInterval) ⊤ (volume.restrict unitInterval)).toReal
    let φ : C(unitInterval, ℝ) :=
      ((1 / 2) * M) • (ContinuousMap.subtypeVal unitInterval ^ 2) + s • zhukSmooth hh0 hhb' f
    0 ≤ bernsteinCLM 1 φ - φ := by
  intro M φ
  let G : ℝ → ℝ := zhukSmoothFn hh0 hhb' f
  have hG_diff : Differentiable ℝ G :=
    (contDiff_one_iff_deriv.mp (contDiff_one_zhukSmoothFn hh0 hhb' f)).1
  have hG_derivWithin : ∀ {u : ℝ}, u ∈ unitInterval → derivWithin G unitInterval u = deriv G u :=
    fun {u} hu ↦ (hG_diff u).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu)
  let ψ : ℝ → ℝ := fun u ↦ (1 / 2) * M * u ^ 2 + s * G u
  have hψ_hasDeriv : ∀ u : ℝ, HasDerivAt ψ (M * u + s * deriv G u) u := fun u ↦ by
    have h2 : HasDerivAt (fun v : ℝ ↦ v * v) (1 * u + u * 1) u :=
      (hasDerivAt_id u).mul (hasDerivAt_id u)
    have hd1 : HasDerivAt (fun v : ℝ ↦ (1 / 2) * M * v ^ 2) (M * u) u := by
      rw [show (fun v : ℝ ↦ (1 / 2) * M * v ^ 2) = fun v ↦ (1 / 2) * M * (v * v) from
        funext fun v ↦ by rw [sq]]
      exact (h2.const_mul ((1 / 2) * M)).congr_deriv (by ring)
    exact hd1.add (((hG_diff u).hasDerivAt).const_mul s)
  have hψ_diff : Differentiable ℝ ψ := fun u ↦ (hψ_hasDeriv u).differentiableAt
  have hφ_eval : ∀ t : unitInterval, φ t = ψ (t : ℝ) := fun t ↦ by
    simp [φ, ψ, G]
  refine ContinuousMap.le_def.mpr fun t ↦ ?_
  rw [ContinuousMap.zero_apply, ContinuousMap.sub_apply, bernsteinCLM_one_apply,
    hφ_eval 0, hφ_eval 1, hφ_eval t, Set.Icc.coe_zero, Set.Icc.coe_one]
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · rw [← ht0]; ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · rw [ht1]; ring_nf; exact le_rfl
    · obtain ⟨c₁, hc₁, hslope₁⟩ :=
        exists_deriv_eq_slope ψ ht0 hψ_diff.continuous.continuousOn hψ_diff.differentiableOn
      obtain ⟨c₂, hc₂, hslope₂⟩ :=
        exists_deriv_eq_slope ψ ht1 hψ_diff.continuous.continuousOn hψ_diff.differentiableOn
      rw [sub_zero] at hslope₁
      have h1 : ψ 0 = ψ (t : ℝ) - deriv ψ c₁ * (t : ℝ) := by
        linarith only [(eq_div_iff ht0.ne').mp hslope₁]
      have h2 : ψ 1 = ψ (t : ℝ) + deriv ψ c₂ * (1 - (t : ℝ)) := by
        linarith only [(eq_div_iff (sub_pos.mpr ht1).ne').mp hslope₂]
      have hc₁_mem : c₁ ∈ unitInterval := ⟨hc₁.1.le, hc₁.2.le.trans t.2.2⟩
      have hc₂_mem : c₂ ∈ unitInterval := ⟨t.2.1.trans hc₂.1.le, hc₂.2.le⟩
      have hc_lt : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hlip := abs_derivWithin_zhukSmoothFn_sub_le_eLpNorm hh0 hhb' f hc₁_mem hc₂_mem
      rw [hG_derivWithin hc₁_mem, hG_derivWithin hc₂_mem, abs_of_pos (sub_pos.mpr hc_lt)] at hlip
      have hs_lip : |s * (deriv G c₂ - deriv G c₁)| ≤ M * (c₂ - c₁) := by
        rw [abs_mul]
        calc |s| * |deriv G c₂ - deriv G c₁|
            ≤ 1 * (M * (c₂ - c₁)) :=
              mul_le_mul hs hlip (abs_nonneg _) zero_le_one
          _ = M * (c₂ - c₁) := one_mul _
      have hmono : 0 ≤ deriv ψ c₂ - deriv ψ c₁ := by
        rw [(hψ_hasDeriv c₂).deriv, (hψ_hasDeriv c₁).deriv]
        linarith only [(abs_le.mp hs_lip).1]
      have hid : (1 - (t : ℝ)) * ψ 0 + (t : ℝ) * ψ 1 - ψ (t : ℝ) =
          (t : ℝ) * (1 - (t : ℝ)) * (deriv ψ c₂ - deriv ψ c₁) := by
        rw [h1, h2]; ring
      rw [hid]
      exact mul_nonneg (mul_nonneg ht0.le (sub_pos.mpr ht1).le) hmono

/-- Univariate quantitative overiteration estimate: for `1 ≤ l`, `n : ℕ`, `f ∈ C([0, 1], ℝ)`, and
`x ∈ [0, 1]`,
`|(B_l^n f)(x) - (B_1 f)(x)| ≤ (9 / 4) ω_2(f; √(x (1 - x) (1 - 1 / l)^n))`. -/
theorem abs_bernsteinCLM_iterate_sub_one_le {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    |((bernsteinCLM l)^[n] f) x - bernsteinCLM 1 f x| ≤
      (9 / 4) * f.secondModulusOfContinuity
        (Real.sqrt ((x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n)) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have h1l_le : 1 / (l : ℝ) ≤ 1 := (div_le_one hl_pos).mpr (Nat.one_le_cast.mpr hl)
  have hbase_nn : 0 ≤ 1 - 1 / (l : ℝ) := sub_nonneg.mpr h1l_le
  have hbase_le : 1 - 1 / (l : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hpow_nn : 0 ≤ (1 - 1 / (l : ℝ)) ^ n := pow_nonneg hbase_nn n
  have hpow_le : (1 - 1 / (l : ℝ)) ^ n ≤ 1 := pow_le_one₀ hbase_nn hbase_le
  have hxx_nn : 0 ≤ (x : ℝ) * (1 - x) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  have hxx_le : (x : ℝ) * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
  set r : ℝ := (x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n
  have hr_nn : 0 ≤ r := mul_nonneg hxx_nn hpow_nn
  have hr_le : r ≤ 1 / 4 := by
    calc r ≤ (1 / 4) * 1 := mul_le_mul hxx_le hpow_le hpow_nn (by norm_num)
      _ = 1 / 4 := mul_one _
  set h : ℝ := Real.sqrt r
  rcases eq_or_lt_of_le (Real.sqrt_nonneg r) with hh_zero | hh0
  · have hr_zero : r = 0 := by rw [← Real.sq_sqrt hr_nn, ← hh_zero]; ring
    have hzero_lhs : ((bernsteinCLM l)^[n] f) x - bernsteinCLM 1 f x = 0 := by
      rcases mul_eq_zero.mp hr_zero with hxx0 | hpow0
      · rcases mul_eq_zero.mp hxx0 with hx0 | hx1
        · have hxeq : x = 0 := Subtype.ext hx0
          rw [hxeq, bernsteinCLM_iterate_eval_zero, bernsteinCLM_eval_zero, sub_self]
        · have hxeq : x = 1 := Subtype.ext (show (x : ℝ) = 1 by linarith)
          rw [hxeq, bernsteinCLM_iterate_eval_one hl, bernsteinCLM_eval_one le_rfl, sub_self]
      · by_cases hn0 : n = 0
        · rw [hn0, pow_zero] at hpow0; norm_num at hpow0
        · have hbase0 : 1 - 1 / (l : ℝ) = 0 := eq_zero_of_pow_eq_zero hpow0
          have hl1_cast : (l : ℝ) = 1 :=
            ((div_eq_one_iff_eq hl_pos.ne').mp (by linarith only [hbase0])).symm
          have hl1 : l = 1 := Nat.cast_eq_one.mp hl1_cast
          rw [hl1, bernsteinCLM_one_iterate (Nat.one_le_iff_ne_zero.mpr hn0), sub_self]
    rw [hzero_lhs, abs_zero]
    exact mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg h)
  · have hhb : h ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hr_le]⟩
    have hhb' : h ≤ ((1 : ℝ) - 0) / 2 := by linarith only [hhb]
    let g : C(unitInterval, ℝ) := zhukSmooth hh0 hhb' f
    let M : ℝ := (eLpNorm (derivWithin (derivWithin (zhukSmoothFn hh0 hhb' f) unitInterval)
      unitInterval) ⊤ (volume.restrict unitInterval)).toReal
    have hrem : |((bernsteinCLM l)^[n] (f - g)) x - bernsteinCLM 1 (f - g) x| ≤
        (3 / 2) * f.secondModulusOfContinuity h := by
      have hb1 : |((bernsteinCLM l)^[n] (f - g)) x| ≤ ‖f - g‖ :=
        le_trans (by simpa [Real.norm_eq_abs] using
          ((bernsteinCLM l)^[n] (f - g)).norm_coe_le_norm x)
          (norm_bernsteinCLM_iterate_le l n (f - g))
      have hb2 : |bernsteinCLM 1 (f - g) x| ≤ ‖f - g‖ :=
        le_trans (by simpa [Real.norm_eq_abs] using (bernsteinCLM 1 (f - g)).norm_coe_le_norm x)
          (by simpa using norm_bernsteinCLM_iterate_le 1 1 (f - g))
      have htri := abs_sub ((bernsteinCLM l)^[n] (f - g) x) (bernsteinCLM 1 (f - g) x)
      have hzg := norm_sub_zhukSmooth_unitInterval_le hh0 hhb f
      change ‖f - g‖ ≤ (3 / 4) * f.secondModulusOfContinuity h at hzg
      linarith only [hb1, hb2, htri, hzg]
    have hsmooth : |((bernsteinCLM l)^[n] g) x - bernsteinCLM 1 g x| ≤
        (3 / 4) * f.secondModulusOfContinuity h := by
      let q₂ : C(unitInterval, ℝ) := ContinuousMap.subtypeVal unitInterval ^ 2
      have hpos := ContinuousMap.le_def.mp (bernsteinCLM_one_sub_iterate_nonneg hl n
        (convex_secant_zhukSmooth hh0 hhb' f (s := 1) (by norm_num))) x
      have hneg := ContinuousMap.le_def.mp (bernsteinCLM_one_sub_iterate_nonneg hl n
        (convex_secant_zhukSmooth hh0 hhb' f (s := -1) (by norm_num))) x
      simp only [ContinuousMap.zero_apply, ContinuousMap.sub_apply, map_add, map_smul,
        neg_smul, one_smul, map_neg, ← FunLike.coe_pow_eq_iterate,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
        smul_eq_mul] at hpos hneg
      rw [FunLike.coe_pow_eq_iterate] at hpos hneg
      change 0 ≤ (1 / 2) * M * bernsteinCLM 1 q₂ x + bernsteinCLM 1 g x -
        ((1 / 2) * M * ((bernsteinCLM l)^[n] q₂) x + ((bernsteinCLM l)^[n] g) x) at hpos
      change 0 ≤ (1 / 2) * M * bernsteinCLM 1 q₂ x + -(bernsteinCLM 1 g x) -
        ((1 / 2) * M * ((bernsteinCLM l)^[n] q₂) x + -(((bernsteinCLM l)^[n] g) x)) at hneg
      have hmr : (1 / 2) * M * (bernsteinCLM 1 q₂ x - ((bernsteinCLM l)^[n] q₂) x) =
          (1 / 2) * M * r :=
        congrArg ((1 / 2) * M * ·) (bernsteinCLM_sub_iterate_sq hl n x)
      have habs_g : |((bernsteinCLM l)^[n] g) x - bernsteinCLM 1 g x| ≤ (1 / 2) * M * r :=
        abs_le.mpr ⟨by linarith only [hneg, hmr], by linarith only [hpos, hmr]⟩
      have hr_sq : r = h ^ 2 := (Real.sq_sqrt hr_nn).symm
      have hM_bound : M ≤ (3 / 2) * h⁻¹ ^ 2 * f.secondModulusOfContinuity h :=
        eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le hh0 hhb f
      have hinv : h⁻¹ ^ 2 * h ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hh0.ne', one_pow]
      calc |((bernsteinCLM l)^[n] g) x - bernsteinCLM 1 g x|
          ≤ (1 / 2) * M * h ^ 2 := by rw [← hr_sq]; exact habs_g
        _ ≤ (1 / 2) * ((3 / 2) * h⁻¹ ^ 2 * f.secondModulusOfContinuity h) * h ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_bound (by norm_num)) (sq_nonneg h)
        _ = (3 / 4) * (h⁻¹ ^ 2 * h ^ 2) * f.secondModulusOfContinuity h := by ring
        _ = (3 / 4) * f.secondModulusOfContinuity h := by rw [hinv, mul_one]
    have hsplit : ((bernsteinCLM l)^[n] f) x - bernsteinCLM 1 f x =
        (((bernsteinCLM l)^[n] (f - g)) x - bernsteinCLM 1 (f - g) x) +
          (((bernsteinCLM l)^[n] g) x - bernsteinCLM 1 g x) := by
      have hfg : f = (f - g) + g := (sub_add_cancel f g).symm
      conv_lhs => rw [hfg, ← FunLike.coe_pow_eq_iterate, map_add, map_add,
        FunLike.coe_pow_eq_iterate]
      simp only [ContinuousMap.add_apply]
      ring
    rw [hsplit]
    have htri_all := abs_add_le (((bernsteinCLM l)^[n] (f - g)) x - bernsteinCLM 1 (f - g) x)
      (((bernsteinCLM l)^[n] g) x - bernsteinCLM 1 g x)
    linarith only [htri_all, hrem, hsmooth]

/-- Univariate overiteration estimate with constant `9 / 2` (`1 ≤ l`, `n : ℕ`,
`f ∈ C([0, 1], ℝ)`, `x ∈ [0, 1]`):
`|(B_l^n f)(x) - (B_1 f)(x)| ≤ (9 / 2) ω_2(f; √(x (1 - x) (1 - 1 / l)^n))`. -/
theorem abs_bernsteinCLM_iterate_sub_one_le_nine_halves {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    |((bernsteinCLM l)^[n] f) x - bernsteinCLM 1 f x| ≤
      (9 / 2) * f.secondModulusOfContinuity
        (Real.sqrt ((x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n)) :=
  (abs_bernsteinCLM_iterate_sub_one_le hl n f x).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (f.secondModulusOfContinuity_nonneg _))

private lemma sqrt_mul_one_sub_mul_pow_le {l : ℕ} (hl : 1 ≤ l) (n : ℕ) (x : unitInterval) :
    Real.sqrt ((x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n) ≤
      (1 / 2) * Real.sqrt ((1 - 1 / (l : ℝ)) ^ n) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hpow_nn : 0 ≤ (1 - 1 / (l : ℝ)) ^ n :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one hl_pos).mpr (Nat.one_le_cast.mpr hl))) n
  have hxx_le : (x : ℝ) * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hpow_nn]
  calc (x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n
      ≤ (1 / 4) * (1 - 1 / (l : ℝ)) ^ n := mul_le_mul_of_nonneg_right hxx_le hpow_nn
    _ = (1 / 2 : ℝ) ^ 2 * (1 - 1 / (l : ℝ)) ^ n := by ring

/-- Uniform norm overiteration estimate for univariate Bernstein operators (`1 ≤ l`):
`‖B_l^n f - B_1 f‖ ≤ (9 / 4) ω_2(f; (1 / 2) √((1 - 1 / l)^n))`. -/
theorem norm_bernsteinCLM_iterate_sub_one_le {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (f : C(unitInterval, ℝ)) :
    ‖(bernsteinCLM l)^[n] f - bernsteinCLM 1 f‖ ≤
      (9 / 4) * f.secondModulusOfContinuity ((1 / 2) * Real.sqrt ((1 - 1 / (l : ℝ)) ^ n)) := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg _))).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  exact (abs_bernsteinCLM_iterate_sub_one_le hl n f x).trans
    (mul_le_mul_of_nonneg_left
      (f.secondModulusOfContinuity_mono (sqrt_mul_one_sub_mul_pow_le hl n x)) (by norm_num))

end UnivariateEstimate

/-! ### Multivariate and bivariate quantitative overiteration estimates -/

section MultivariateEstimate

private lemma bernsteinCLM_pow_nonneg (m k : ℕ) {u : C(unitInterval, ℝ)} (hu : 0 ≤ u) :
    0 ≤ ((bernsteinCLM m) ^ k) u := by
  rw [FunLike.coe_pow_eq_iterate]
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact bernsteinCLM_nonneg m ih

private lemma bernsteinCLM_pow_one (m k : ℕ) : ((bernsteinCLM m) ^ k) 1 = 1 := by
  rw [FunLike.coe_pow_eq_iterate]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, bernsteinCLM_one]

/-- Telescoping decomposition of `mvBernsteinIterOp l n - mvBernsteinIterOp (fun _ ↦ 1) n`
when `∀ δ, 1 ≤ n δ`. -/
theorem mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_eq_sum {d : ℕ} (l : Fin d → ℕ)
    {n : Fin d → ℕ} (hn : ∀ δ, 1 ≤ n δ) :
    mvBernsteinIterOp l n - mvBernsteinIterOp (fun _ ↦ 1) n =
      ∑ δ : Fin d, mvParametricComp (fun j ↦
        if j < δ then bernsteinCLM 1
        else if j = δ then (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1
        else (bernsteinCLM (l j)) ^ n j) := by
  rw [mvBernsteinIterOp_ones hn, mvLimitOp_def, mvBernsteinOp_def, mvBernsteinIterOp_def,
    mvParametricComp_sub_mvParametricComp]

/-- Pointwise quantitative overiteration estimate for multi-iterated $d$-variate tensor-product
Bernstein operators (`∀ δ, 1 ≤ l δ`):
`|((B_{l_1}^{n_1} ⊗ ⋯ ⊗ B_{l_d}^{n_d}) f)(x) - (L f)(x)| ≤ (9 / 4) ∑ δ, ω_2(f; e_δ h_δ(x_δ))`. -/
theorem abs_mvBernsteinIterOp_sub_mvLimitOp_le {d : ℕ} {l : Fin d → ℕ} (hl : ∀ δ, 1 ≤ l δ)
    (n : Fin d → ℕ) (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    |mvBernsteinIterOp l n f x - mvLimitOp d f x| ≤
      (9 / 4) * ∑ δ : Fin d, mvSecondModulus f
        (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) := by
  let T : Fin d → Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) := fun δ j ↦
    if j < δ then bernsteinCLM 1
    else if j = δ then (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1
    else (bernsteinCLM (l j)) ^ n j
  have htel : mvBernsteinIterOp l n f x - mvLimitOp d f x =
      ∑ δ : Fin d, mvParametricComp (T δ) f x := by
    have hop : mvBernsteinIterOp l n - mvLimitOp d = ∑ δ : Fin d, mvParametricComp (T δ) := by
      rw [mvBernsteinIterOp_def, mvLimitOp_def, mvBernsteinOp_def,
        mvParametricComp_sub_mvParametricComp]
    simpa [_root_.sub_apply, _root_.sum_apply, ContinuousMap.coe_sum]
      using congrArg (fun A : C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) ↦ A f x)
        hop
  rw [htel, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ ↦ ?_)
  let A : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1
  have hT_upd : T δ = Function.update (T δ) δ A := by
    ext j u t
    by_cases hj : j = δ
    · subst hj; simp [T, A]
    · simp [hj]
  have hsplit : mvParametricComp (T δ) f x =
      mvParametricComp (Function.update (T δ) δ (ContinuousLinearMap.id ℝ _))
        (parametricLift δ A f) x := by
    conv_lhs => rw [hT_upd, mvParametricComp_update_split (T δ) δ A]
    rfl
  rw [hsplit]
  have hT_markov : ∀ j ≠ δ,
      (∀ u : C(unitInterval, ℝ), 0 ≤ u → 0 ≤ T δ j u) ∧ T δ j 1 = 1 := fun j hj ↦ by
    by_cases hlt : j < δ
    · simp only [T, hlt, ↓reduceIte]
      exact ⟨fun _ hu ↦ bernsteinCLM_nonneg 1 hu, bernsteinCLM_one 1⟩
    · simp only [T, hlt, hj, ↓reduceIte]
      exact ⟨fun _ hu ↦ bernsteinCLM_pow_nonneg (l j) (n j) hu,
        bernsteinCLM_pow_one (l j) (n j)⟩
  let φ : unitInterval → ℝ := fun t ↦
    (9 / 4) * mvSecondModulus f
      (Pi.single δ (Real.sqrt ((t : ℝ) * (1 - t) * (1 - 1 / (l δ : ℝ)) ^ n δ)))
  refine abs_mvParametricComp_update_id_le hT_markov (φ := φ) (fun y ↦ ?_) x
  rw [parametricLift_apply]
  have heval : A (coordSlice f δ y) (y δ) =
      ((bernsteinCLM (l δ))^[n δ] (coordSlice f δ y)) (y δ) -
        bernsteinCLM 1 (coordSlice f δ y) (y δ) := by
    simp [A, FunLike.coe_pow_eq_iterate]
  rw [heval]
  exact (abs_bernsteinCLM_iterate_sub_one_le (hl δ) (n δ) (coordSlice f δ y) (y δ)).trans
    (mul_le_mul_of_nonneg_left
      (secondModulusOfContinuity_le_mvSecondModulus_single f δ y (fun _ ↦ rfl) _)
      (by norm_num))

/-- Pointwise quantitative bound for
`mvBernsteinIterOp l n f x - mvBernsteinIterOp (fun _ ↦ 1) n f x`
when `∀ δ, 1 ≤ l δ` and `∀ δ, 1 ≤ n δ`. -/
theorem abs_mvBernsteinIterOp_sub_mvBernsteinIterOp_ones_le {d : ℕ} {l n : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (hn : ∀ δ, 1 ≤ n δ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    |mvBernsteinIterOp l n f x - mvBernsteinIterOp (fun _ ↦ 1) n f x| ≤
      (9 / 4) * ∑ δ : Fin d, mvSecondModulus f
        (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n δ))) := by
  rw [mvBernsteinIterOp_ones hn]
  exact abs_mvBernsteinIterOp_sub_mvLimitOp_le hl n f x

/-- Specialization of `mvBernsteinIterOp l n - mvBernsteinIterOp (fun _ ↦ 1) n` to equal
exponents `n_1 = ⋯ = n_d = n` (`1 ≤ n`), recovering `(mvBernsteinOp l)^[n] f - mvLimitOp d f`. -/
theorem mvBernsteinIterOp_const_sub_mvBernsteinIterOp_ones_eq {d : ℕ} (l : Fin d → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (f : C(Fin d → unitInterval, ℝ)) :
    mvBernsteinIterOp l (fun _ ↦ n) f - mvBernsteinIterOp (fun _ ↦ 1) (fun _ ↦ n) f =
      (mvBernsteinOp l)^[n] f - mvLimitOp d f := by
  rw [mvBernsteinOp_iterate_eq_mvBernsteinIterOp l n, mvBernsteinIterOp_ones (fun _ ↦ hn)]

/-- Pointwise quantitative overiteration estimate for $d$-variate tensor-product Bernstein
operators (`∀ δ, 1 ≤ l δ`):
`|((B_{l_1} ⊗ ⋯ ⊗ B_{l_d})^n f)(x) - (L f)(x)| ≤ (9 / 4) ∑ δ, ω_2(f; e_δ h_δ(x_δ))`. -/
theorem abs_mvBernsteinOp_iterate_sub_mvLimitOp_le {d : ℕ} {l : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (n : ℕ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    |((mvBernsteinOp l)^[n] f) x - mvLimitOp d f x| ≤
      (9 / 4) * ∑ δ : Fin d, mvSecondModulus f
        (Pi.single δ (Real.sqrt ((x δ : ℝ) * (1 - x δ) * (1 - 1 / (l δ : ℝ)) ^ n))) := by
  rw [mvBernsteinOp_iterate_eq_mvBernsteinIterOp l n]
  exact abs_mvBernsteinIterOp_sub_mvLimitOp_le hl (fun _ ↦ n) f x

/-- Uniform norm quantitative overiteration estimate for $d$-variate tensor-product Bernstein
operators (`∀ δ, 1 ≤ l δ`):
`‖(B_{l_1} ⊗ ⋯ ⊗ B_{l_d})^n f - L f‖ ≤ (9 / 4) ∑ δ, ω_2(f; (1 / 2) √((1 - 1 / l_δ)^n) e_δ)`. -/
theorem norm_mvBernsteinOp_iterate_sub_mvLimitOp_le {d : ℕ} {l : Fin d → ℕ}
    (hl : ∀ δ, 1 ≤ l δ) (n : ℕ) (f : C(Fin d → unitInterval, ℝ)) :
    ‖(mvBernsteinOp l)^[n] f - mvLimitOp d f‖ ≤
      (9 / 4) * ∑ δ : Fin d, mvSecondModulus f
        (Pi.single δ ((1 / 2) * Real.sqrt ((1 - 1 / (l δ : ℝ)) ^ n))) := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun δ _ ↦ mvSecondModulus_nonneg f _))).mpr
    fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  refine (abs_mvBernsteinOp_iterate_sub_mvLimitOp_le hl n f x).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ ↦ mvSecondModulus_mono f fun j ↦ ?_)
      (by norm_num))
  by_cases hj : j = δ
  · subst hj
    simpa using sqrt_mul_one_sub_mul_pow_le (hl j) n (x j)
  · simp [hj]

/-- Pointwise quantitative overiteration estimate for bivariate tensor-product Bernstein operators
(`1 ≤ l`, `1 ≤ m`):
`|((B_l ⊗ B_m)^n f)(x, y) - (L f)(x, y)|` is bounded by `(9 / 4)` times the sum of partial
second-order moduli `ω_2(f; √(x (1 - x) (1 - 1 / l)^n), 0)` and
`ω_2(f; 0, √(y (1 - y) (1 - 1 / m)^n))`. -/
theorem abs_bivBernsteinOp_iterate_sub_bivLimitOp_le {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (n : ℕ) (f : C(unitInterval × unitInterval, ℝ)) (x y : unitInterval) :
    |((bivBernsteinOp l m)^[n] f) (x, y) - bivLimitOp f (x, y)| ≤
      (9 / 4) * (bivSecondModulus f
          (Real.sqrt ((x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n)) 0 +
        bivSecondModulus f 0
          (Real.sqrt ((y : ℝ) * (1 - y) * (1 - 1 / (m : ℝ)) ^ n))) := by
  let F : C(Fin 2 → unitInterval, ℝ) := bivLinearIsometryEquiv f
  have hiter : ∀ k : ℕ,
      bivLinearIsometryEquiv (((bivBernsteinOp l m)^[k] f)) =
        ((mvBernsteinOp ![l, m])^[k]) F := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        bivLinearIsometryEquiv_bivBernsteinOp, ih]
  have hlim : bivLimitOp f (x, y) = mvLimitOp 2 F ![x, y] := by
    have hones : (![1, 1] : Fin 2 → ℕ) = fun _ : Fin 2 ↦ 1 := by ext δ; fin_cases δ <;> rfl
    calc bivLimitOp f (x, y)
        = bivLinearIsometryEquiv (bivLimitOp f) ![x, y] := rfl
      _ = mvBernsteinOp ![1, 1] F ![x, y] := by
          rw [bivLimitOp_def, bivLinearIsometryEquiv_bivBernsteinOp]
      _ = mvLimitOp 2 F ![x, y] := by rw [hones, mvLimitOp_def]
  have hlhs : ((bivBernsteinOp l m)^[n] f) (x, y) =
      (((mvBernsteinOp ![l, m])^[n]) F) ![x, y] := by
    change bivLinearIsometryEquiv (((bivBernsteinOp l m)^[n] f)) ![x, y] = _
    rw [hiter n]
  have hhl : ∀ δ : Fin 2, 1 ≤ (![l, m] : Fin 2 → ℕ) δ := fun δ ↦ by
    fin_cases δ
    · exact hl
    · exact hm
  have hb := abs_mvBernsteinOp_iterate_sub_mvLimitOp_le hhl n F ![x, y]
  rw [hlhs, hlim]
  refine hb.trans_eq ?_
  rw [Fin.sum_univ_two]
  have hs0 : Pi.single (0 : Fin 2)
      (Real.sqrt (((![x, y] : Fin 2 → unitInterval) 0 : ℝ) *
        (1 - (![x, y] : Fin 2 → unitInterval) 0) *
        (1 - 1 / ((![l, m] : Fin 2 → ℕ) 0 : ℝ)) ^ n)) =
      ![Real.sqrt ((x : ℝ) * (1 - x) * (1 - 1 / (l : ℝ)) ^ n), 0] := by
    ext i; fin_cases i <;> simp
  have hs1 : Pi.single (1 : Fin 2)
      (Real.sqrt (((![x, y] : Fin 2 → unitInterval) 1 : ℝ) *
        (1 - (![x, y] : Fin 2 → unitInterval) 1) *
        (1 - 1 / ((![l, m] : Fin 2 → ℕ) 1 : ℝ)) ^ n)) =
      ![0, Real.sqrt ((y : ℝ) * (1 - y) * (1 - 1 / (m : ℝ)) ^ n)] := by
    ext i; fin_cases i <;> simp
  rw [hs0, hs1,
    ← bivSecondModulus_eq_mvSecondModulus f F (fun _ _ ↦ rfl),
    ← bivSecondModulus_eq_mvSecondModulus f F (fun _ _ ↦ rfl)]

end MultivariateEstimate

/-! ### Counterexamples for statement discrepancies -/

section Counterexamples

private lemma mvParametricComp_two_apply
    (T : Fin 2 → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)))
    (g : C(Fin 2 → unitInterval, ℝ)) (x : Fin 2 → unitInterval) :
    mvParametricComp T g x = parametricLift 0 (T 0) (parametricLift 1 (T 1) g) x := by
  rw [mvParametricComp_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- Concrete two-variable witness (`d = 2`, `l = (2, 2)`, `n = (1, 1)`) showing that
`|(B_{l_1}^{n_1} ⊗ B_{l_2}^{n_2}) f(x) - (B_1^{n_1} ⊗ B_1^{n_2}) f(x)|` is equal neither to
`((B_{l_1}^{n_1} - B_1) ⊗ (B_{l_2}^{n_2} - B_1)) f(x)` nor to its absolute value. -/
theorem exists_mvBernsteinIterOp_sub_ne_mvParametricComp_sub :
    ∃ (l n : Fin 2 → ℕ) (f : C(Fin 2 → unitInterval, ℝ)) (x : Fin 2 → unitInterval),
      (∀ δ, 1 ≤ l δ) ∧ (∀ δ, 1 ≤ n δ) ∧
      |mvBernsteinIterOp l n f x - mvBernsteinIterOp (fun _ ↦ 1) n f x| ≠
        mvParametricComp (fun δ ↦ (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1) f x ∧
      |mvBernsteinIterOp l n f x - mvBernsteinIterOp (fun _ ↦ 1) n f x| ≠
        |mvParametricComp (fun δ ↦ (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1) f x| := by
  let l : Fin 2 → ℕ := ![2, 2]
  let n : Fin 2 → ℕ := ![1, 1]
  let sqMap : C(unitInterval, ℝ) := ContinuousMap.subtypeVal unitInterval ^ 2
  let f : C(Fin 2 → unitInterval, ℝ) :=
    ⟨fun y ↦ sqMap (y 0), sqMap.continuous.comp (continuous_apply 0)⟩
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let x : Fin 2 → unitInterval := ![half, half]
  refine ⟨l, n, f, x, fun δ ↦ by fin_cases δ <;> decide, fun δ ↦ by fin_cases δ <;> decide, ?_⟩
  have hslice1 : ∀ y : Fin 2 → unitInterval, coordSlice f 1 y = (sqMap (y 0)) • 1 := fun y ↦ by
    ext t; simp [f]
  have hlift_b : ∀ m : ℕ, parametricLift 1 (bernsteinCLM m) f = f := fun m ↦ by
    ext y; rw [parametricLift_apply, hslice1 y, map_smul, bernsteinCLM_one]; simp [f]
  have hslice0 : coordSlice f 0 x = sqMap := by ext t; simp [f]
  have hval_iter : mvBernsteinIterOp l n f x = 3 / 8 := by
    rw [mvBernsteinIterOp_def, mvParametricComp_two_apply]
    simp only [l, n, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    rw [hlift_b 2, parametricLift_apply, hslice0, bernsteinCLM_sq (by decide : 1 ≤ 2)]
    simp only [x, half, Matrix.cons_val_zero]
    norm_num
  have hval_ones : mvBernsteinIterOp (fun _ ↦ 1) n f x = 1 / 2 := by
    rw [mvBernsteinIterOp_def, mvParametricComp_two_apply]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    rw [hlift_b 1, parametricLift_apply, hslice0, bernsteinCLM_one_apply]
    simp [sqMap, x, half]
  have hval_sub : mvParametricComp (fun δ ↦ (bernsteinCLM (l δ)) ^ n δ - bernsteinCLM 1) f x =
      0 := by
    rw [mvParametricComp_two_apply]
    have hzero_lift : parametricLift 1 ((bernsteinCLM (l 1)) ^ n 1 - bernsteinCLM 1) f = 0 := by
      ext y
      rw [parametricLift_apply, hslice1 y, _root_.sub_apply, map_smul, map_smul]
      simp [l, n, bernsteinCLM_one]
    rw [hzero_lift, map_zero, ContinuousMap.zero_apply]
  rw [hval_iter, hval_ones, hval_sub]
  constructor <;> norm_num

/-- Bivariate witness on `C([0, 1] × [0, 1], ℝ)` (`l = m = 2`, `n = 1`) showing that
`|((B_l ⊗ B_m)^n f)(x, y) - (B_1 ⊗ B_1) f(x, y)|` differs from
`|((B_l^n - B_1) ⊗ (B_m^n - B_1)) f(x, y)|`. -/
theorem exists_bivBernsteinOp_sub_ne_comp_sub :
    ∃ (l m n : ℕ) (f : C(unitInterval × unitInterval, ℝ)) (x y : unitInterval),
      1 ≤ l ∧ 1 ≤ m ∧ 1 ≤ n ∧
      |((bivBernsteinOp l m)^[n] f) (x, y) - bivLimitOp f (x, y)| ≠
        |bivLinearIsometryEquiv.symm (mvParametricComp
          ![(bernsteinCLM l) ^ n - bernsteinCLM 1, (bernsteinCLM m) ^ n - bernsteinCLM 1]
          (bivLinearIsometryEquiv f)) (x, y)| := by
  let f : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p ↦ (p.1 : ℝ) ^ 2, (continuous_subtype_val.comp continuous_fst).pow 2⟩
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨2, 2, 1, f, half, half, by decide, by decide, by decide, ?_⟩
  let F : C(Fin 2 → unitInterval, ℝ) := bivLinearIsometryEquiv f
  have hslice1 : ∀ y : Fin 2 → unitInterval, coordSlice F 1 y = ((y 0 : ℝ) ^ 2) • 1 := fun y ↦ by
    ext t; simp [F, f]
  have hlift_b : ∀ k : ℕ, parametricLift 1 (bernsteinCLM k) F = F := fun k ↦ by
    ext y; rw [parametricLift_apply, hslice1 y, map_smul, bernsteinCLM_one]; simp [F, f]
  have hslice0 : coordSlice F 0 ![half, half] = ContinuousMap.subtypeVal unitInterval ^ 2 := by
    ext t; simp [F, f]
  have hval_biv : ((bivBernsteinOp 2 2)^[1] f) (half, half) = 3 / 8 := by
    rw [Function.iterate_one]
    change bivLinearIsometryEquiv (bivBernsteinOp 2 2 f) ![half, half] = 3 / 8
    rw [bivLinearIsometryEquiv_bivBernsteinOp, mvBernsteinOp_def, mvParametricComp_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hlift_b 2, parametricLift_apply, hslice0, bernsteinCLM_sq (by decide : 1 ≤ 2)]
    simp only [half]
    norm_num
  have hval_lim : bivLimitOp f (half, half) = 1 / 2 := by
    rw [bivLimitOp_apply_bilinear]
    simp [f, half]
  have hval_rhs : bivLinearIsometryEquiv.symm (mvParametricComp
      ![(bernsteinCLM 2) ^ 1 - bernsteinCLM 1, (bernsteinCLM 2) ^ 1 - bernsteinCLM 1] F)
      (half, half) = 0 := by
    rw [bivLinearIsometryEquiv_symm_apply, mvParametricComp_two_apply]
    have hzero : parametricLift 1 ((bernsteinCLM 2) ^ 1 - bernsteinCLM 1) F = 0 := by
      ext y
      rw [parametricLift_apply, hslice1 y, _root_.sub_apply, pow_one, map_smul,
        map_smul, bernsteinCLM_one, bernsteinCLM_one, sub_self]
      rfl
    have hc1 : (![(bernsteinCLM 2) ^ 1 - bernsteinCLM 1,
        (bernsteinCLM 2) ^ 1 - bernsteinCLM 1] : Fin 2 → _) 1 =
        (bernsteinCLM 2) ^ 1 - bernsteinCLM 1 := rfl
    rw [hc1, hzero, map_zero, ContinuousMap.zero_apply]
  rw [hval_biv, hval_lim, hval_rhs]
  norm_num

/-- Concrete witness (`d = 1`, `l_0 = 2`) of two functions `f, g` in the same vertex fiber
`vertexFiber α` such that `‖f - g‖ * (1 - (∏ δ, 2 ^ (l δ - 1))⁻¹) ≥ 1`. -/
theorem exists_mem_vertexFiber_norm_mul_contraction_not_lt_one :
    ∃ (l : Fin 1 → ℕ) (α : (Fin 1 → unitInterval) → ℝ)
      (f g : C(Fin 1 → unitInterval, ℝ)),
      (∀ δ, 1 ≤ l δ) ∧ f ∈ vertexFiber α ∧ g ∈ vertexFiber α ∧
      ¬ (‖f - g‖ * (1 - (∏ δ : Fin 1, (2 : ℝ) ^ (l δ - 1))⁻¹) < 1) := by
  let l : Fin 1 → ℕ := fun _ ↦ 2
  let α : (Fin 1 → unitInterval) → ℝ := fun _ ↦ 0
  let f : C(Fin 1 → unitInterval, ℝ) :=
    ⟨fun x ↦ 8 * (x 0 : ℝ) * (1 - (x 0 : ℝ)),
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).mul
        (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))))⟩
  refine ⟨l, α, f, 0, fun _ ↦ by decide, ?_, ?_, ?_⟩
  · rw [mem_vertexFiber_iff]
    intro v hv
    rcases (mem_cubeVertices_iff.mp hv) 0 with h0 | h1
    · simp [f, α, h0]
    · simp [f, α, h1]
  · rw [mem_vertexFiber_iff]; intro _ _; rfl
  · let half : Fin 1 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    have hnorm_ge : (2 : ℝ) ≤ ‖f - 0‖ := by
      have hle := (f - 0).norm_coe_le_norm half
      have heval : ‖(f - 0) half‖ = 2 := by
        change |8 * ((half 0 : unitInterval) : ℝ) * (1 - ((half 0 : unitInterval) : ℝ)) - 0| = 2
        simp only [half]
        norm_num
      linarith
    have hprod : (∏ δ : Fin 1, (2 : ℝ) ^ (l δ - 1))⁻¹ = (1 / 2 : ℝ) := by
      simp [l]
    rw [hprod]
    linarith

end Counterexamples

end Papers.arxiv_2402_16485
