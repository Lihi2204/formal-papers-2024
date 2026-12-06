module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2410_00530.ViscosityPerron

/-!
# L^∞-Stability and Unilateral Stability of Perron Solutions

This module formalizes Section 5.1 of Lê and Tapia-García (`arXiv:2410.00530v1`) under standard
Lean axioms: the unbounded-line counterexample `ℓ_n → 0` uniformly whose Perron solutions diverge
to `+∞` uniformly on bounded sets (Example 5.1), automatic validity of `(H₀)` and the universal
supersolution `v(x) = ℓ(x) diam(X)` generating the Perron solution via `T^∞` on bounded metric
spaces (Proposition 5.2), quantitative unilateral and symmetric supremum-norm stability estimates
(Lemma 5.3 and Remark 5.5), and uniform stability of Perron solutions with respect to uniform
convergence of bounded data on bounded metric spaces (Theorem 5.4).

## Main declarations

- `Papers.«arxiv-2410.00530».unstableData`, `Papers.«arxiv-2410.00530».unstableSol`,
  `Papers.«arxiv-2410.00530».tendstoUniformly_unstableData`,
  `Papers.«arxiv-2410.00530».isPerronSolution_unstableSol`,
  `Papers.«arxiv-2410.00530».isPerronSolution_zero_zero`,
  `Papers.«arxiv-2410.00530».eventually_le_unstableSol_on_closedBall`,
  `Papers.«arxiv-2410.00530».unstableData_instability_counterexample`: Example 5.1 on `ℝ`.
- `Papers.«arxiv-2410.00530».hasCriticalDecaySeq_of_isBounded`,
  `Papers.«arxiv-2410.00530».isRealSupersolution_mul_diam`,
  `Papers.«arxiv-2410.00530».le_mul_diam_of_isRealSubsolution`,
  `Papers.«arxiv-2410.00530».isPerronSolution_laxOleinikInfty_mul_diam`,
  `Papers.«arxiv-2410.00530».laxOleinikInfty_mul_diam_eq_perronSolution`: `(H₀)` on bounded metric
  spaces and Proposition 5.2.
- `Papers.«arxiv-2410.00530».posSupNorm`, `Papers.«arxiv-2410.00530».supNorm`,
  `Papers.«arxiv-2410.00530».perronSolution_sub_le_posSupNorm`,
  `Papers.«arxiv-2410.00530».perronSolution_sub_le_supNorm`,
  `Papers.«arxiv-2410.00530».posSupNorm_perronSolution_sub_le`: Remark 5.5 and Lemma 5.3.
- `Papers.«arxiv-2410.00530».tendstoUniformly_perronSolution_of_filter`,
  `Papers.«arxiv-2410.00530».tendstoUniformly_perronSolution`: Theorem 5.4.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 5.1:
Example 5.1 (lines 1301–1307), Proposition 5.2 (`\label{prop: perron bounded}`), bounded-space
`(H₀)` observation (line 1338), Lemma 5.3 (`\label{lem: stability2}`), Theorem 5.4
(`\label{thm: stability2}`), and Remark 5.5 (lines 1425–1437).

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section InstabilityExample

/-! ### Example 5.1: Instability of the Perron solution on unbounded `ℝ` -/

/-- Data sequence on `ℝ` vanishing at `(n + 1) ^ 2` and equal to `(n + 1)⁻¹` elsewhere. -/
noncomputable def unstableData (n : ℕ) (x : ℝ) : ℝ :=
  if x = ((n : ℝ) + 1) ^ 2 then 0 else ((n : ℝ) + 1)⁻¹

theorem unstableData_def (n : ℕ) (x : ℝ) :
    unstableData n x = if x = ((n : ℝ) + 1) ^ 2 then 0 else ((n : ℝ) + 1)⁻¹ := by rfl

@[simp]
theorem unstableData_self (n : ℕ) : unstableData n (((n : ℝ) + 1) ^ 2) = 0 := by
  simp [unstableData_def]

theorem unstableData_of_ne {n : ℕ} {x : ℝ} (hx : x ≠ ((n : ℝ) + 1) ^ 2) :
    unstableData n x = ((n : ℝ) + 1)⁻¹ := by
  rw [unstableData_def, ite_eq_right hx]

theorem unstableData_eq_mul_pointIndicatorData (n : ℕ) (x : ℝ) :
    unstableData n x = ((n : ℝ) + 1)⁻¹ * pointIndicatorData (((n : ℝ) + 1) ^ 2) x := by
  by_cases hx : x = ((n : ℝ) + 1) ^ 2
  · subst hx; simp
  · rw [unstableData_of_ne hx, pointIndicatorData_of_ne hx, mul_one]

theorem unstableData_nonneg (n : ℕ) (x : ℝ) : 0 ≤ unstableData n x := by
  rw [unstableData_def]
  split_ifs
  · exact le_rfl
  · positivity

theorem unstableData_le (n : ℕ) (x : ℝ) : unstableData n x ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [unstableData_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem lowerSemicontinuous_unstableData (n : ℕ) : LowerSemicontinuous (unstableData n) := by
  have hfun : unstableData n =
      fun x ↦ ((n : ℝ) + 1)⁻¹ * pointIndicatorData (((n : ℝ) + 1) ^ 2) x :=
    funext (unstableData_eq_mul_pointIndicatorData n)
  rw [hfun]
  exact (continuous_const.mul continuous_id).comp_lowerSemicontinuous
    (lowerSemicontinuous_pointIndicatorData _)
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity)

theorem isGLB_unstableData (n : ℕ) : IsGLB (range (unstableData n)) 0 :=
  ⟨by rintro _ ⟨x, rfl⟩; exact unstableData_nonneg n x,
    fun _ hb ↦ (hb (mem_range_self (((n : ℝ) + 1) ^ 2))).trans_eq (unstableData_self n)⟩

/-- Explicit Perron solution `x ↦ (n + 1)⁻¹ * |x - (n + 1) ^ 2|` associated with
`unstableData n`. -/
noncomputable def unstableSol (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * |x - ((n : ℝ) + 1) ^ 2|

theorem unstableSol_def (n : ℕ) (x : ℝ) :
    unstableSol n x = ((n : ℝ) + 1)⁻¹ * |x - ((n : ℝ) + 1) ^ 2| := by rfl

/-- `unstableData` converges uniformly to `0` on `ℝ` as `n → ∞`. -/
theorem tendstoUniformly_unstableData : TendstoUniformly unstableData 0 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn x
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (unstableData_nonneg n x)]
  exact (unstableData_le n x).trans_lt (by simpa [one_div] using hn)

/-- For every `n : ℕ`, `unstableSol n` is the Perron solution at discount `0` associated with
`unstableData n`. -/
theorem isPerronSolution_unstableSol (n : ℕ) :
    IsPerronSolution 0 (unstableData n) (unstableSol n) := by
  let x₀ : ℝ := ((n : ℝ) + 1) ^ 2
  let c : ℝ := ((n : ℝ) + 1)⁻¹
  have hc : 0 < c := by positivity
  have hsol_ind := isRealSolution_zero_dist_pointIndicatorData x₀
  have hsol_eq := (isRealSolution_iff_eq.1 hsol_ind).2.2
  have hu_eq (x : ℝ) : unstableSol n x = c * dist x x₀ := by
    rw [unstableSol_def, Real.dist_eq]
  have hu_cont : Continuous (unstableSol n) := by
    rw [funext hu_eq]; exact continuous_const.mul (continuous_id.dist continuous_const)
  have hu_glb : IsGLB (range (unstableSol n)) 0 :=
    ⟨by rintro _ ⟨x, rfl⟩; rw [hu_eq]; positivity,
      fun _ hb ↦ by simpa [unstableSol_def, x₀] using hb (mem_range_self x₀)⟩
  have hu_sol : IsRealSolution 0 (unstableData n) (unstableSol n) := by
    rw [isRealSolution_iff_eq]
    refine ⟨hu_cont.lowerSemicontinuous, hu_glb, fun x ↦ ?_⟩
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
    have hfun : (fun y : ℝ ↦ (unstableSol n y : EReal)) =
        fun y : ℝ ↦ ((c * dist y x₀ : ℝ) : EReal) :=
      funext fun y ↦ by rw [hu_eq]
    have hsl_x := hsol_eq x
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at hsl_x
    rw [hfun, globalSlope_const_mul hc.le (fun y ↦ dist y x₀) x, hsl_x,
      ← ENNReal.ofReal_mul hc.le, ← unstableData_eq_mul_pointIndicatorData]
  refine isPerronSolution_iff.2 ⟨hu_sol, fun v hv x ↦ ?_⟩
  have hv_sub := (isRealSolution_iff.1 hv).1
  have hv0 : v x₀ = 0 := hv_sub.eq_zero_of_eq_zero (unstableData_self n)
  have hsl_v : globalSlope (fun y ↦ (v y : EReal)) x ≤ ENNReal.ofReal c := by
    have h1 := (isRealSubsolution_iff.1 hv_sub).2 x
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (unstableData_le n x))
  have hlip := (globalSlope_coe_le_iff hc.le).1 hsl_v x₀
  rw [hv0, sub_zero] at hlip
  exact hlip.trans_eq (hu_eq x).symm

/-- On `ℝ`, the zero function is the Perron solution at discount `0` for zero right-hand side. -/
theorem isPerronSolution_zero_zero : IsPerronSolution 0 (0 : ℝ → ℝ) 0 := by
  have hsol : IsRealSolution 0 (0 : ℝ → ℝ) 0 := by
    rw [isRealSolution_iff_eq]
    refine ⟨continuous_const.lowerSemicontinuous,
      ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun _ hb ↦ hb (mem_range_self (0 : ℝ))⟩, fun x ↦ ?_⟩
    simpa using globalSlope_const_coe (0 : ℝ) x
  refine isPerronSolution_iff.2 ⟨hsol, fun v hv x ↦ ?_⟩
  rw [((isRealSolution_iff.1 hv).1).eq_zero_of_eq_zero rfl, Pi.zero_apply]

@[simp]
theorem unstableSol_zero (n : ℕ) : unstableSol n 0 = (n : ℝ) + 1 := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [unstableSol_def, zero_sub, abs_neg, abs_of_pos (pow_pos hpos 2)]
  field_simp [hpos.ne']

theorem tendsto_unstableSol_zero : Tendsto (fun n ↦ unstableSol n 0) atTop atTop := by
  simp only [unstableSol_zero]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem not_tendsto_unstableSol_zero :
    ¬ Tendsto (fun n ↦ unstableSol n 0) atTop (𝓝 0) := fun h ↦ by
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_unstableSol_zero.eventually_gt_atTop 1).and
    (h.eventually (Metric.ball_mem_nhds 0 zero_lt_one))).exists
  rw [Real.dist_eq, sub_zero] at hn2
  linarith [le_abs_self (unstableSol n 0)]

/-- Uniform divergence of `unstableSol n` to `+∞` on every bounded ball `closedBall 0 R` in `ℝ`. -/
theorem eventually_le_unstableSol_on_closedBall {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : ℝ) R, M ≤ unstableSol n x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 0 + R + 1)
  refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  have hx_le : x ≤ R := (le_abs_self x).trans hx
  have hn_ge : max M 0 + R + 1 ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    linarith
  have hM0 : M ≤ max M 0 := le_max_left M 0
  have h0M : 0 ≤ max M 0 := le_max_right M 0
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ (n : ℝ) + 1 := by linarith
  have hsub_pos : 0 ≤ ((n : ℝ) + 1) ^ 2 - x := by nlinarith
  rw [unstableSol_def, abs_sub_comm, abs_of_nonneg hsub_pos, inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

/-- Instability of Perron solutions on unbounded `ℝ`: `unstableData n` converges uniformly to `0`,
`unstableSol n` and `0` are the corresponding undiscounted Perron solutions, yet
`unstableSol n 0 = n + 1` and `unstableSol n` diverges uniformly to `+∞` on every closed ball. -/
theorem unstableData_instability_counterexample :
    TendstoUniformly unstableData 0 atTop ∧
      (∀ n, IsPerronSolution 0 (unstableData n) (unstableSol n)) ∧
      IsPerronSolution 0 (0 : ℝ → ℝ) 0 ∧
      (∀ n, unstableSol n 0 = (n : ℝ) + 1) ∧
      ¬ Tendsto (fun n ↦ unstableSol n 0) atTop (𝓝 0) ∧
      ∀ R > 0, ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : ℝ) R, M ≤ unstableSol n x :=
  ⟨tendstoUniformly_unstableData, isPerronSolution_unstableSol, isPerronSolution_zero_zero,
    unstableSol_zero, not_tendsto_unstableSol_zero, fun _ hR M ↦
      eventually_le_unstableSol_on_closedBall hR M⟩

end InstabilityExample

section BoundedPerron

variable {X : Type*} [MetricSpace X]

/-! ### Bounded metric space `(H₀)` and Proposition 5.2 -/

private lemma ofReal_le_of_forall_pos_lt_sub {a : ℝ} {S : ℝ≥0∞} (ha : 0 < a)
    (h : ∀ ε, 0 < ε → ε < a → ENNReal.ofReal (a - ε) ≤ S) : ENNReal.ofReal a ≤ S := by
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  · rw [← ENNReal.ofReal_toReal hS]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    let ε : ℝ := min ((a - S.toReal) / 2) (a / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (half_pos ha)
    have hε_lt : ε < a := (min_le_right _ _).trans_lt (half_lt_self ha)
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      ((h ε hε_pos hε_lt).trans_eq (ENNReal.ofReal_toReal hS).symm)
    have hε_le : ε ≤ (a - S.toReal) / 2 := min_le_left _ _
    linarith

private lemma sum_half_pow_le_two (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have heq (m : ℕ) : (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]; have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- On a bounded metric space, any `ℓ : X → ℝ` with `IsGLB (range ℓ) 0` satisfies
`HasCriticalDecaySeq ℓ`. -/
theorem hasCriticalDecaySeq_of_isBounded (hbdd : Bornology.IsBounded (univ : Set X)) {ℓ : X → ℝ}
    (hℓ_glb : IsGLB (range ℓ) 0) : HasCriticalDecaySeq ℓ := by
  have hℓ0 (y : X) : 0 ≤ ℓ y := hℓ_glb.1 (mem_range_self y)
  have hex (n : ℕ) : ∃ y : X, ℓ y < (1 / 2 : ℝ) ^ n := by
    by_contra! hall
    have hlb : (1 / 2 : ℝ) ^ n ∈ lowerBounds (range ℓ) := by rintro _ ⟨y, rfl⟩; exact hall y
    linarith [hℓ_glb.2 hlb, show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
  choose z hz using hex
  let D : ℝ := Metric.diam (univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  rw [hasCriticalDecaySeq_iff]
  refine ⟨z, ?_, squeeze_zero (fun n ↦ hℓ0 (z n)) (fun n ↦ (hz n).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  refine (iSup_le fun N ↦ ?_).trans_lt (ENNReal.ofReal_lt_top : ENNReal.ofReal (2 * D) < ⊤)
  have hterm (k : ℕ) : ENNReal.ofReal (ℓ (z k)) * edist (z k) (z (k + 1)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k * D) := by
    rw [edist_dist, ← ENNReal.ofReal_mul (hℓ0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (hz k).le (Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _))
      dist_nonneg (by positivity)
  calc (∑ k ∈ Finset.range N, ENNReal.ofReal (ℓ (z k)) * edist (z k) (z (k + 1)))
      ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ k * D) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * D) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    _ ≤ ENNReal.ofReal (2 * D) := by
        rw [← Finset.sum_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (sum_half_pow_le_two N) hD)

/-- On a bounded metric space, for lower semicontinuous `ℓ : X → ℝ` with `IsGLB (range ℓ) 0`,
`x ↦ ℓ x * Metric.diam (univ : Set X)` is a real-valued supersolution at discount `lam`. -/
theorem isRealSupersolution_mul_diam (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    IsRealSupersolution lam ℓ (fun x ↦ ℓ x * Metric.diam (univ : Set X)) := by
  let D : ℝ := Metric.diam (univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hℓ0 (y : X) : 0 ≤ ℓ y := hℓ_glb.1 (mem_range_self y)
  have hne : Nonempty X := by
    by_contra! hemp
    linarith [hℓ_glb.2 (by rintro _ ⟨x, _⟩; exact hemp.elim x : (1 : ℝ) ∈ lowerBounds (range ℓ))]
  let v : X → ℝ := fun x ↦ ℓ x * D
  have hv_lsc : LowerSemicontinuous v :=
    (continuous_id.mul continuous_const).comp_lowerSemicontinuous hℓ_lsc
      fun _ _ h ↦ mul_le_mul_of_nonneg_right h hD
  have hv_glb : IsGLB (range v) 0 := by
    refine ⟨by rintro _ ⟨x, rfl⟩; exact mul_nonneg (hℓ0 x) hD, fun b hb ↦ ?_⟩
    rcases eq_or_lt_of_le hD with hD0 | hD_pos
    · obtain ⟨x₀⟩ := hne; simpa [v, ← hD0] using hb (mem_range_self x₀)
    · have hdiv : b / D ≤ 0 := hℓ_glb.2 (by
        rintro _ ⟨x, rfl⟩; exact (div_le_iff₀ hD_pos).2 (hb (mem_range_self x)))
      have hmul := mul_le_mul_of_nonneg_right hdiv hD_pos.le
      rwa [div_mul_cancel₀ b hD_pos.ne', zero_mul] at hmul
  refine isRealSupersolution_iff.2 ⟨hv_lsc, hv_glb, fun x ↦ ?_⟩
  rcases eq_or_lt_of_le (hℓ0 x) with hℓx0 | hℓx_pos
  · rw [← hℓx0, ENNReal.ofReal_zero]; exact bot_le
  · refine (ofReal_le_of_forall_pos_lt_sub hℓx_pos fun ε _ hε_lt ↦ ?_).trans le_add_self
    have hex_y : ∃ y : X, ℓ y < ε := by
      by_contra! hall
      linarith [hℓ_glb.2 (by rintro _ ⟨y, rfl⟩; exact hall y : ε ∈ lowerBounds (range ℓ))]
    obtain ⟨y, hy⟩ := hex_y
    have hyx : y ≠ x := fun heq ↦ by rw [heq] at hy; linarith
    have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
    have hd_le : dist x y ≤ D := Metric.dist_le_diam_of_mem hbdd (mem_univ x) (mem_univ y)
    have hD_pos : 0 < D := hd_pos.trans_le hd_le
    have hquot : ℓ x - ε ≤ (v x - v y) / dist x y := by
      rw [le_div_iff₀ hd_pos]
      have h1 := mul_le_mul_of_nonneg_left hd_le (sub_pos.2 hε_lt).le
      have h2 : (ℓ x - ε) * D ≤ (ℓ x - ℓ y) * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD_pos.le
      dsimp [v]; linarith
    have hdiv := div_edist_le_globalSlope (fun z ↦ (v z : EReal)) hyx
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
      ← ENNReal.ofReal_div_of_pos hd_pos] at hdiv
    exact (ENNReal.ofReal_le_ofReal hquot).trans hdiv

/-- On a bounded metric space, for nonnegative `ℓ`, every real-valued subsolution `w` at discount
`lam` satisfies `w x ≤ ℓ x * Metric.diam (univ : Set X)` everywhere. -/
theorem le_mul_diam_of_isRealSubsolution (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    {ℓ w : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (hw : IsRealSubsolution lam ℓ w) (x : X) :
    w x ≤ ℓ x * Metric.diam (univ : Set X) := by
  obtain ⟨hw_glb, hw_ineq⟩ := isRealSubsolution_iff.1 hw
  have hlip := (globalSlope_coe_le_iff (hℓ x)).1 (le_add_self.trans (hw_ineq x))
  have hlb : w x - ℓ x * Metric.diam (univ : Set X) ∈ lowerBounds (range w) := by
    rintro _ ⟨y, rfl⟩
    have hd := Metric.dist_le_diam_of_mem hbdd (mem_univ x) (mem_univ y)
    linarith [hlip y, mul_le_mul_of_nonneg_left hd (hℓ x)]
  linarith [hw_glb.2 hlb]

/-- On a bounded metric space, for `0 ≤ lam` and lower semicontinuous `ℓ : X → ℝ` with
`IsGLB (range ℓ) 0`, `laxOleinikInfty lam ℓ (fun x ↦ ℓ x * Metric.diam (univ : Set X))` is the
Perron solution at discount `lam`. -/
theorem isPerronSolution_laxOleinikInfty_mul_diam (hbdd : Bornology.IsBounded (univ : Set X))
    {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) :
    IsPerronSolution lam ℓ
      (laxOleinikInfty lam ℓ (fun x ↦ ℓ x * Metric.diam (univ : Set X))) := by
  have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
  exact isPerronSolution_iff.2
    ⟨isRealSolution_laxOleinikInfty_of_isRealSupersolution hlam hℓ_lsc hℓ0
        (isRealSupersolution_mul_diam hbdd hℓ_lsc hℓ_glb),
      fun w hw ↦ le_laxOleinikInfty_of_isRealSubsolution_of_le hlam hℓ0 (isRealSolution_iff.1 hw).1
        (le_mul_diam_of_isRealSubsolution hbdd hℓ0 (isRealSolution_iff.1 hw).1)⟩

/-- On a bounded metric space, for all `0 ≤ lam`, `T^∞(ℓ · diam(X))` coincides with the canonical
`perronSolution lam ℓ`. -/
theorem laxOleinikInfty_mul_diam_eq_perronSolution (hbdd : Bornology.IsBounded (univ : Set X))
    {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) :
    laxOleinikInfty lam ℓ (fun x ↦ ℓ x * Metric.diam (univ : Set X)) = perronSolution lam ℓ := by
  have hP := isPerronSolution_laxOleinikInfty_mul_diam hbdd hlam hℓ_lsc hℓ_glb
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact hP.unique (isPerronSolution_perronSolution_zero hℓ_lsc
      (fun x ↦ hℓ_glb.1 (mem_range_self x)) (hasCriticalDecaySeq_of_isBounded hbdd hℓ_glb))
  · exact hP.unique (isPerronSolution_perronSolution_of_pos hlam_pos hℓ_lsc hℓ_glb)

/-- Unified existence of `perronSolution lam ℓ` on bounded metric spaces for all `0 ≤ lam`. -/
theorem isPerronSolution_perronSolution_of_isBounded (hbdd : Bornology.IsBounded (univ : Set X))
    {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) :
    IsPerronSolution lam ℓ (perronSolution lam ℓ) := by
  rw [← laxOleinikInfty_mul_diam_eq_perronSolution hbdd hlam hℓ_lsc hℓ_glb]
  exact isPerronSolution_laxOleinikInfty_mul_diam hbdd hlam hℓ_lsc hℓ_glb

end BoundedPerron

section SupNorms

variable {X : Type*}

/-! ### Unilateral and symmetric supremum norms -/

/-- Asymmetric (unilateral) supremum seminorm `sup_{x ∈ X} max(f(x), 0)`. -/
noncomputable def posSupNorm (f : X → ℝ) : ℝ := sSup (range fun x ↦ max (f x) 0)
theorem posSupNorm_def (f : X → ℝ) : posSupNorm f = sSup (range fun x ↦ max (f x) 0) := by rfl

/-- Symmetric supremum seminorm `‖f‖_∞ := sup_{x ∈ X} |f(x)|`. -/
noncomputable def supNorm (f : X → ℝ) : ℝ := sSup (range fun x ↦ |f x|)
theorem supNorm_def (f : X → ℝ) : supNorm f = sSup (range fun x ↦ |f x|) := by rfl

theorem posSupNorm_nonneg (f : X → ℝ) : 0 ≤ posSupNorm f := by
  rw [posSupNorm_def]; exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact le_max_right _ _)

theorem supNorm_nonneg (f : X → ℝ) : 0 ≤ supNorm f := by
  rw [supNorm_def]; exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

theorem max_le_posSupNorm {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ max (f x) 0)) (x : X) :
    max (f x) 0 ≤ posSupNorm f := by
  rw [posSupNorm_def]; exact le_csSup hbdd (mem_range_self x)

theorem le_posSupNorm {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ max (f x) 0)) (x : X) :
    f x ≤ posSupNorm f :=
  (le_max_left (f x) 0).trans (max_le_posSupNorm hbdd x)

theorem posSupNorm_le {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ c) :
    posSupNorm f ≤ c := by
  rw [posSupNorm_def]
  by_cases hne : Nonempty X
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact max_le (h x) hc)
  · rw [not_nonempty_iff] at hne; simp [range_eq_empty, hc]

theorem abs_le_supNorm {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ |f x|)) (x : X) :
    |f x| ≤ supNorm f := by
  rw [supNorm_def]; exact le_csSup hbdd (mem_range_self x)

theorem le_supNorm {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ |f x|)) (x : X) :
    f x ≤ supNorm f :=
  (le_abs_self (f x)).trans (abs_le_supNorm hbdd x)

theorem supNorm_le {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c) :
    supNorm f ≤ c := by
  rw [supNorm_def]
  by_cases hne : Nonempty X
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  · rw [not_nonempty_iff] at hne; simp [range_eq_empty, hc]

theorem supNorm_sub_comm (f g : X → ℝ) :
    supNorm (fun x ↦ f x - g x) = supNorm (fun x ↦ g x - f x) := by
  simp only [supNorm_def, abs_sub_comm]

theorem bddAbove_max_of_bddAbove_abs {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ |f x|)) :
    BddAbove (range fun x ↦ max (f x) 0) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0, ?_⟩; rintro _ ⟨x, rfl⟩
  exact max_le (((le_abs_self (f x)).trans (hB (mem_range_self x))).trans (le_max_left B 0))
    (le_max_right B 0)

theorem posSupNorm_le_supNorm {f : X → ℝ} (hbdd : BddAbove (range fun x ↦ |f x|)) :
    posSupNorm f ≤ supNorm f :=
  posSupNorm_le (supNorm_nonneg f) fun x ↦ le_supNorm hbdd x

end SupNorms

section UnilateralAndSupStability

variable {X : Type*} [MetricSpace X]

/-! ### Lemma 5.3, Theorem 5.4, and Remark 5.5 -/

/-- Quantitative unilateral stability estimate on a bounded metric space: for `0 ≤ lam`, lower
semicontinuous `ℓ, k : X → ℝ` with `IsGLB (range ℓ) 0` and `IsGLB (range k) 0`, bounded positive
difference `max (k - ℓ) 0`, `ρ > 0`, and Perron solutions `u, v` associated with `ℓ, k`, one has
`v x - u x ≤ (ρ + posSupNorm (fun z ↦ k z - ℓ z)) * diam(X) + posSupNorm (fun z ↦ k z - ℓ z) *
(u x / ρ)`. -/
theorem perronSolution_sub_le_posSupNorm (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ k u v : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hk_lsc : LowerSemicontinuous k) (hℓ_glb : IsGLB (range ℓ) 0) (hk_glb : IsGLB (range k) 0)
    (hdiff_bdd : BddAbove (range fun z ↦ max (k z - ℓ z) 0)) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IsPerronSolution lam ℓ u) (hv : IsPerronSolution lam k v) (x : X) :
    v x - u x ≤ (ρ + posSupNorm (fun z ↦ k z - ℓ z)) * Metric.diam (univ : Set X) +
      posSupNorm (fun z ↦ k z - ℓ z) * (u x / ρ) := by
  classical
  let D : ℝ := Metric.diam (univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let N : ℝ := posSupNorm (fun z ↦ k z - ℓ z)
  have hN : 0 ≤ N := posSupNorm_nonneg _
  have hℓ0 (z : X) : 0 ≤ ℓ z := hℓ_glb.1 (mem_range_self z)
  have hk0 (z : X) : 0 ≤ k z := hk_glb.1 (mem_range_self z)
  have hk_le (z : X) : k z ≤ ℓ z + N := by
    have := le_posSupNorm hdiff_bdd z; dsimp [N]; linarith
  have hu_eq : u = laxOleinikInfty lam ℓ (fun z ↦ ℓ z * D) :=
    hu.unique (isPerronSolution_laxOleinikInfty_mul_diam hbdd hlam hℓ_lsc hℓ_glb)
  have hv_eq : v = laxOleinikInfty lam k (fun z ↦ k z * D) :=
    hv.unique (isPerronSolution_laxOleinikInfty_mul_diam hbdd hlam hk_lsc hk_glb)
  have hv_le_diam : v x ≤ k x * D :=
    le_mul_diam_of_isRealSubsolution hbdd hk0 hv.isRealSubsolution x
  have hux_nn : 0 ≤ u x := hu.nonneg x
  by_cases hℓx : ℓ x ≤ ρ
  · have hv_bound : v x ≤ (ρ + N) * D :=
      hv_le_diam.trans (mul_le_mul_of_nonneg_right (by linarith [hk_le x]) hD)
    have hterm_nn : 0 ≤ N * (u x / ρ) := mul_nonneg hN (div_nonneg hux_nn hρ.le)
    change v x - u x ≤ (ρ + N) * D + N * (u x / ρ)
    linarith
  · push Not at hℓx
    change v x - u x ≤ (ρ + N) * D + N * (u x / ρ)
    suffices hall : ∀ ε > 0, v x - u x ≤ ε + (ρ + N) * D + N * ((u x + ε) / ρ) by
      by_contra! hgt
      let c : ℝ := 1 + N / ρ
      have hc_pos : 0 < c := by positivity
      let ε : ℝ := (v x - u x - ((ρ + N) * D + N * (u x / ρ))) / (2 * c)
      have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
      have hstep := hall ε hε_pos
      have hexp : ε + (ρ + N) * D + N * ((u x + ε) / ρ) =
          ((ρ + N) * D + N * (u x / ρ)) + c * ε := by dsimp [c]; ring
      have hcε : c * ε = (v x - u x - ((ρ + N) * D + N * (u x / ρ))) / 2 := by
        dsimp [ε]; field_simp [hc_pos.ne']
      linarith
    intro ε hε
    have hU_nn (z : X) : 0 ≤ ℓ z * D := mul_nonneg (hℓ0 z) hD
    have hK_nn (z : X) : 0 ≤ k z * D := mul_nonneg (hk0 z) hD
    have hlim := tendsto_iterate_laxOleinik hlam hℓ0 hU_nn x
    rw [← hu_eq] at hlim
    obtain ⟨n, hn_lt⟩ := (hlim.eventually (gt_mem_nhds
      (show u x < u x + ε / 2 by linarith))).exists
    rw [iterate_laxOleinik_eq_iInf hlam hℓ0 hU_nn n x] at hn_lt
    have hcost_bdd : BddBelow (range fun γ : {γ : ℕ → X // γ 0 = x} ↦
        laxStepCost lam ℓ (fun z ↦ ℓ z * D) n γ.1) := by
      refine ⟨0, ?_⟩; rintro _ ⟨γ, rfl⟩
      dsimp only
      rw [laxStepCost_def]
      exact add_nonneg (div_nonneg (hU_nn _) (discountProd_pos hlam γ.1 n).le)
        (Finset.sum_nonneg fun j _ ↦
          div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (discountProd_pos hlam γ.1 (j + 1)).le)
    have : Nonempty {γ : ℕ → X // γ 0 = x} := ⟨⟨fun _ ↦ x, rfl⟩⟩
    obtain ⟨γs, hγs⟩ := (ciInf_lt_iff hcost_bdd).1 hn_lt
    let γ : ℕ → X := γs.1
    have hγ0 : γ 0 = x := γs.2
    have hγ_le : laxStepCost lam ℓ (fun z ↦ ℓ z * D) n γ ≤ u x + ε := by dsimp [γ]; linarith
    rw [laxStepCost_def] at hγ_le
    by_cases hex : ∃ j, j ≤ n ∧ ℓ (γ j) < ρ
    · let m : ℕ := Nat.find hex
      obtain ⟨hm_le, hℓm_lt⟩ := Nat.find_spec hex
      have hm_ge_ρ : ∀ i ∈ Finset.range m, ρ ≤ ℓ (γ i) := fun i hi ↦ by
        have hi_lt : i < m := Finset.mem_range.1 hi
        have hnot := Nat.find_min hex hi_lt
        push Not at hnot
        exact hnot (hi_lt.le.trans hm_le)
      have hsum_m_le : (∑ i ∈ Finset.range m,
          ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤ u x + ε := by
        have hsub : (∑ i ∈ Finset.range m,
            ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤
            ∑ i ∈ Finset.range n,
              ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le) fun j _ _ ↦
            div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (discountProd_pos hlam γ (j + 1)).le
        have hterm0 : 0 ≤ ℓ (γ n) * D / discountProd lam γ n :=
          div_nonneg (hU_nn _) (discountProd_pos hlam γ n).le
        linarith
      have hlen_le : (∑ i ∈ Finset.range m,
          dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤ (u x + ε) / ρ := by
        rw [le_div_iff₀' hρ, Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hsum_m_le
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hm_ge_ρ i hi) dist_nonneg)
          (discountProd_pos hlam γ (i + 1)).le
      have hv_step : v x ≤ laxStepCost lam k (fun z ↦ k z * D) m γ := by
        rw [hv_eq]; exact laxOleinikInfty_le_laxStepCost hlam hk0 hK_nn m hγ0
      rw [laxStepCost_def] at hv_step
      have hterm_m : k (γ m) * D / discountProd lam γ m ≤ (ρ + N) * D := by
        have hk_m : k (γ m) * D ≤ (ρ + N) * D :=
          mul_le_mul_of_nonneg_right (by linarith [hk_le (γ m)]) hD
        exact (div_le_self (hK_nn _) (one_le_discountProd hlam γ m)).trans hk_m
      have hsum_k : (∑ i ∈ Finset.range m,
          k (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤
          (∑ i ∈ Finset.range m,
            ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) +
            N * ∑ i ∈ Finset.range m, dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : k (γ i) * dist (γ i) (γ (i + 1)) ≤
            ℓ (γ i) * dist (γ i) (γ (i + 1)) + N * dist (γ i) (γ (i + 1)) := by
          have := mul_le_mul_of_nonneg_right (hk_le (γ i))
            (dist_nonneg (x := γ i) (y := γ (i + 1)))
          linarith
        have h2 := div_le_div_of_nonneg_right h1 (discountProd_pos hlam γ (i + 1)).le
        rwa [add_div, mul_div_assoc N] at h2
      linarith [mul_le_mul_of_nonneg_left hlen_le hN]
    · push Not at hex
      have hlen_full : D / discountProd lam γ n +
          (∑ i ∈ Finset.range n, dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤
          (u x + ε) / ρ := by
        rw [le_div_iff₀' hρ, mul_add, Finset.mul_sum]
        have ht1 : ρ * (D / discountProd lam γ n) ≤ ℓ (γ n) * D / discountProd lam γ n := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hex n le_rfl) hD)
            (discountProd_pos hlam γ n).le
        have ht2 : (∑ i ∈ Finset.range n,
            ρ * (dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1))) ≤
            ∑ i ∈ Finset.range n,
              ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hex i (Nat.le_of_lt (Finset.mem_range.1 hi))) dist_nonneg)
            (discountProd_pos hlam γ (i + 1)).le
        linarith
      have hv_step : v x ≤ laxStepCost lam k (fun z ↦ k z * D) n γ := by
        rw [hv_eq]; exact laxOleinikInfty_le_laxStepCost hlam hk0 hK_nn n hγ0
      rw [laxStepCost_def] at hv_step
      have hterm_n : k (γ n) * D / discountProd lam γ n ≤
          ℓ (γ n) * D / discountProd lam γ n + N * (D / discountProd lam γ n) := by
        have h1 : k (γ n) * D ≤ ℓ (γ n) * D + N * D := by
          have := mul_le_mul_of_nonneg_right (hk_le (γ n)) hD; linarith
        have h2 := div_le_div_of_nonneg_right h1 (discountProd_pos hlam γ n).le
        rwa [add_div, mul_div_assoc N] at h2
      have hsum_k : (∑ i ∈ Finset.range n,
          k (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) ≤
          (∑ i ∈ Finset.range n,
            ℓ (γ i) * dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1)) +
            N * ∑ i ∈ Finset.range n, dist (γ i) (γ (i + 1)) / discountProd lam γ (i + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : k (γ i) * dist (γ i) (γ (i + 1)) ≤
            ℓ (γ i) * dist (γ i) (γ (i + 1)) + N * dist (γ i) (γ (i + 1)) := by
          have := mul_le_mul_of_nonneg_right (hk_le (γ i))
            (dist_nonneg (x := γ i) (y := γ (i + 1)))
          linarith
        have h2 := div_le_div_of_nonneg_right h1 (discountProd_pos hlam γ (i + 1)).le
        rwa [add_div, mul_div_assoc N] at h2
      have hdiam_nn : 0 ≤ (ρ + N) * D := mul_nonneg (by positivity) hD
      linarith [mul_le_mul_of_nonneg_left hlen_full hN]

/-- Symmetric supremum-norm quantitative stability estimate for Perron solutions on a bounded
metric space. -/
theorem perronSolution_sub_le_supNorm (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ k u v : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hk_lsc : LowerSemicontinuous k) (hℓ_glb : IsGLB (range ℓ) 0) (hk_glb : IsGLB (range k) 0)
    (hdiff_bdd : BddAbove (range fun z ↦ |k z - ℓ z|)) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IsPerronSolution lam ℓ u) (hv : IsPerronSolution lam k v) (x : X) :
    v x - u x ≤ (ρ + supNorm (fun z ↦ k z - ℓ z)) * Metric.diam (univ : Set X) +
      supNorm (fun z ↦ k z - ℓ z) * (u x / ρ) := by
  have h1 := perronSolution_sub_le_posSupNorm hbdd hlam hℓ_lsc hk_lsc hℓ_glb hk_glb
    (bddAbove_max_of_bddAbove_abs hdiff_bdd) hρ hu hv x
  have hle := posSupNorm_le_supNorm hdiff_bdd
  have hux_div : 0 ≤ u x / ρ := div_nonneg (hu.nonneg x) hρ.le
  linarith [mul_le_mul_of_nonneg_right hle (Metric.diam_nonneg : 0 ≤ Metric.diam (univ : Set X)),
    mul_le_mul_of_nonneg_right hle hux_div]

/-- Two-sided pointwise absolute-value stability bound for Perron solutions on a bounded metric
space. -/
theorem abs_perronSolution_sub_le_supNorm (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ k u v : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hk_lsc : LowerSemicontinuous k) (hℓ_glb : IsGLB (range ℓ) 0) (hk_glb : IsGLB (range k) 0)
    (hdiff_bdd : BddAbove (range fun z ↦ |k z - ℓ z|)) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IsPerronSolution lam ℓ u) (hv : IsPerronSolution lam k v) (x : X) :
    |v x - u x| ≤ (ρ + supNorm (fun z ↦ k z - ℓ z)) * Metric.diam (univ : Set X) +
      supNorm (fun z ↦ k z - ℓ z) * (max (u x) (v x) / ρ) := by
  have hdiff_symm : BddAbove (range fun z ↦ |ℓ z - k z|) := by
    simpa only [abs_sub_comm] using hdiff_bdd
  have hvu := perronSolution_sub_le_supNorm hbdd hlam hℓ_lsc hk_lsc hℓ_glb hk_glb
    hdiff_bdd hρ hu hv x
  have huv := perronSolution_sub_le_supNorm hbdd hlam hk_lsc hℓ_lsc hk_glb hℓ_glb
    hdiff_symm hρ hv hu x
  rw [supNorm_sub_comm ℓ k] at huv
  have hS : 0 ≤ supNorm (fun z ↦ k z - ℓ z) := supNorm_nonneg _
  have hm1 : u x / ρ ≤ max (u x) (v x) / ρ := div_le_div_of_nonneg_right (le_max_left _ _) hρ.le
  have hm2 : v x / ρ ≤ max (u x) (v x) / ρ := div_le_div_of_nonneg_right (le_max_right _ _) hρ.le
  rw [abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hm2 hS],
    by linarith [mul_le_mul_of_nonneg_left hm1 hS]⟩

/-- Global unilateral supremum-norm stability estimate for Perron solutions when `ℓ` is bounded
above on a bounded metric space. -/
theorem posSupNorm_perronSolution_sub_le (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ k u v : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hk_lsc : LowerSemicontinuous k) (hℓ_glb : IsGLB (range ℓ) 0) (hk_glb : IsGLB (range k) 0)
    (hℓ_bdd : BddAbove (range ℓ)) (hdiff_bdd : BddAbove (range fun z ↦ max (k z - ℓ z) 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hu : IsPerronSolution lam ℓ u) (hv : IsPerronSolution lam k v) :
    posSupNorm (fun x ↦ v x - u x) ≤
      (ρ + posSupNorm (fun z ↦ k z - ℓ z)) * Metric.diam (univ : Set X) +
        posSupNorm (fun z ↦ k z - ℓ z) *
          (supNorm ℓ * Metric.diam (univ : Set X) / ρ) := by
  have hℓ0 (z : X) : 0 ≤ ℓ z := hℓ_glb.1 (mem_range_self z)
  have hℓ_abs_bdd : BddAbove (range fun z ↦ |ℓ z|) := by
    obtain ⟨M, hM⟩ := hℓ_bdd
    refine ⟨M, ?_⟩; rintro _ ⟨z, rfl⟩
    dsimp only; rw [abs_of_nonneg (hℓ0 z)]; exact hM (mem_range_self z)
  let D : ℝ := Metric.diam (univ : Set X)
  let N : ℝ := posSupNorm (fun z ↦ k z - ℓ z)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hN : 0 ≤ N := posSupNorm_nonneg _
  have hSℓ : 0 ≤ supNorm ℓ := supNorm_nonneg ℓ
  refine posSupNorm_le (by positivity) fun x ↦ ?_
  have hpt := perronSolution_sub_le_posSupNorm hbdd hlam hℓ_lsc hk_lsc hℓ_glb hk_glb
    hdiff_bdd hρ hu hv x
  have hux : u x ≤ supNorm ℓ * D :=
    (le_mul_diam_of_isRealSubsolution hbdd hℓ0 hu.isRealSubsolution x).trans
      (mul_le_mul_of_nonneg_right (le_supNorm hℓ_abs_bdd x) hD)
  have hdiv : u x / ρ ≤ supNorm ℓ * D / ρ := div_le_div_of_nonneg_right hux hρ.le
  exact hpt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv hN))

/-- Filter-generalized uniform stability of Perron solutions on bounded metric spaces: if `ℓSeq`
converges uniformly to a bounded `ℓ` along a filter `F` and `uSeq i`, `u` are eventually the
respective Perron solutions at discount `lam`, then `uSeq` converges uniformly to `u` along `F`. -/
theorem tendstoUniformly_perronSolution_of_filter {ι : Type*} {F : Filter ι}
    (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : X → ℝ} {ℓSeq : ι → X → ℝ} {u : X → ℝ} {uSeq : ι → X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ))
    (hu : IsPerronSolution lam ℓ u)
    (hev : ∀ᶠ i in F, LowerSemicontinuous (ℓSeq i) ∧ IsGLB (range (ℓSeq i)) 0 ∧
      IsPerronSolution lam (ℓSeq i) (uSeq i))
    (hunif : TendstoUniformly ℓSeq ℓ F) :
    TendstoUniformly uSeq u F := by
  obtain ⟨M₀, hM₀⟩ := hℓ_bdd
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hℓ_le_M (z : X) : ℓ z ≤ M - 1 := by
    have := hM₀ (mem_range_self z); have := le_max_left M₀ 0; dsimp [M]; linarith
  let D : ℝ := Metric.diam (univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hℓ0 (z : X) : 0 ≤ ℓ z := hℓ_glb.1 (mem_range_self z)
  have hu_le (z : X) : u z ≤ M * D :=
    (le_mul_diam_of_isRealSubsolution hbdd hℓ0 hu.isRealSubsolution z).trans
      (mul_le_mul_of_nonneg_right (by linarith [hℓ_le_M z]) hD)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let ρ : ℝ := ε / (2 * (D + 1))
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hρD : ρ * D < ε / 2 := by
    have h1 : ρ * D < ρ * (D + 1) := mul_lt_mul_of_pos_left (lt_add_one D) hρ
    have h2 : ρ * (D + 1) = ε / 2 := by dsimp [ρ]; field_simp [show D + 1 ≠ 0 by positivity]
    linarith
  let C : ℝ := D + M * D / ρ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := min 1 ((ε / 2) / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hC)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : δ * (D + M * D / ρ) < ε / 2 := by
    calc δ * (D + M * D / ρ) ≤ ((ε / 2) / C) * (D + M * D / ρ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ((ε / 2) / C) * C := mul_lt_mul_of_pos_left (by dsimp [C]; linarith)
          (div_pos (half_pos hε) hC)
      _ = ε / 2 := div_mul_cancel₀ _ hC.ne'
  filter_upwards [hev, (Metric.tendstoUniformly_iff.1 hunif) δ hδ] with
    i ⟨hi_lsc, hi_glb, hi_P⟩ hδi
  intro x
  have hdiff_le (z : X) : |ℓSeq i z - ℓ z| ≤ δ := by
    have hz := hδi z; rw [Real.dist_eq, abs_sub_comm] at hz; exact hz.le
  have hdiff_bdd : BddAbove (range fun z ↦ |ℓSeq i z - ℓ z|) :=
    ⟨δ, by rintro _ ⟨z, rfl⟩; exact hdiff_le z⟩
  have hS_le : supNorm (fun z ↦ ℓSeq i z - ℓ z) ≤ δ := supNorm_le hδ.le hdiff_le
  have hi_le_M (z : X) : ℓSeq i z ≤ M := by
    have h1 : ℓSeq i z - ℓ z ≤ δ := (le_abs_self _).trans (hdiff_le z)
    linarith [hℓ_le_M z]
  have hui_le : uSeq i x ≤ M * D :=
    (le_mul_diam_of_isRealSubsolution hbdd (fun z ↦ hi_glb.1 (mem_range_self z))
      hi_P.isRealSubsolution x).trans (mul_le_mul_of_nonneg_right (hi_le_M x) hD)
  have habs := abs_perronSolution_sub_le_supNorm hbdd hlam hℓ_lsc hi_lsc hℓ_glb hi_glb
    hdiff_bdd hρ hu hi_P x
  have hmax_le : max (u x) (uSeq i x) / ρ ≤ M * D / ρ :=
    div_le_div_of_nonneg_right (max_le (hu_le x) hui_le) hρ.le
  have hS_nn : 0 ≤ supNorm (fun z ↦ ℓSeq i z - ℓ z) := supNorm_nonneg _
  rw [Real.dist_eq, abs_sub_comm]
  calc |uSeq i x - u x|
      ≤ (ρ + supNorm (fun z ↦ ℓSeq i z - ℓ z)) * D +
          supNorm (fun z ↦ ℓSeq i z - ℓ z) * (M * D / ρ) :=
        habs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax_le hS_nn))
    _ = ρ * D + supNorm (fun z ↦ ℓSeq i z - ℓ z) * (D + M * D / ρ) := by ring
    _ ≤ ρ * D + δ * (D + M * D / ρ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hS_le (by positivity))
    _ < ε / 2 + ε / 2 := add_lt_add hρD hδC
    _ = ε := add_halves ε

/-- Uniform stability of Perron solutions on a bounded metric space: if `0 ≤ lam`, `ℓ` is bounded
above, `ℓ` and `ℓSeq n` are lower semicontinuous with infimum `0`, `u` and `uSeq n` are their
Perron solutions, and `ℓSeq → ℓ` uniformly, then `uSeq → u` uniformly. -/
theorem tendstoUniformly_perronSolution (hbdd : Bornology.IsBounded (univ : Set X)) {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ : X → ℝ} {ℓSeq : ℕ → X → ℝ} {u : X → ℝ} {uSeq : ℕ → X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓSeq_lsc : ∀ n, LowerSemicontinuous (ℓSeq n))
    (hℓ_glb : IsGLB (range ℓ) 0) (hℓSeq_glb : ∀ n, IsGLB (range (ℓSeq n)) 0)
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsPerronSolution lam ℓ u)
    (huSeq : ∀ n, IsPerronSolution lam (ℓSeq n) (uSeq n))
    (hunif : TendstoUniformly ℓSeq ℓ atTop) :
    TendstoUniformly uSeq u atTop :=
  tendstoUniformly_perronSolution_of_filter hbdd hlam hℓ_lsc hℓ_glb hℓ_bdd hu
    (Eventually.of_forall fun n ↦ ⟨hℓSeq_lsc n, hℓSeq_glb n, huSeq n⟩) hunif

end UnilateralAndSupStability

end Papers.arxiv_2410_00530
