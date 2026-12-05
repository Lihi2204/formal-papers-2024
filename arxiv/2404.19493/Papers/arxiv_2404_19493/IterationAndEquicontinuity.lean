module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.ContractionEstimate
public import Papers.arxiv_2404_19493.MetricRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Linearized Iteration Convergence, Characteristic Separation, and Third Metric Derivative

Defines the linearized iteration sequence `linearizedIterSeq h₀` and establishes:
- uniform `X`-norm boundedness and `Y`-norm Cauchy convergence to `iterLimit h₀ ∈ InSpaceY ε`,
- the uniform incoming characteristic separation bound `(704)` (`abs_incomingChar_sub_r1_le`),
- the third radial derivative identity and two-regime bound `\eqref{bg3}` for `metricQ`, and
- uniform `u`- and `r`-derivative bounds and equicontinuity of `{linearizedIterSeq h₀ n}`,

inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `linearizedIterSeq`, `linearizedIterSeq_zero`, `linearizedIterSeq_succ`, `iterLimit`,
  `iterLimit_def`
- `linearizedIterSeq_inSpaceX_le`, `isLinearizedSeq_linearizedIterSeq`,
  `yNorm_linearizedIterSeq_succ_sub_le`, `exists_inSpaceY_limit_of_linearizedIterSeq`
- `abs_incomingChar_sub_r1_le`, `metricQThirdDerivFormula`, `metricQThirdDerivFormula_def`,
  `hasDerivAt_metricQSecondDerivFormula`, `abs_metricQThirdDerivFormula_le`
- `abs_derivWithin_linearizedStep_u_le`, `lipschitz_linearizedIterSeq`,
  `equicontinuousOn_linearizedIterSeq`

## Source correspondence

Formalizes Section 3 (`\eqref{3-13}`–`\eqref{bg3}`, lines 660–762) of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

## Formalization notes

None (note that line 691 of the source tex has a minor typo `|h_{n-1} - \bar h_{n-1}|` in place
of `|h_n - \bar h_{n-1}|` when bounding `|∂_u h_n|`, while the resulting uniform bound
`≤ (x + c c₁ x³) / 2` remains true because `|h_n - \bar h_{n-1}| ≤ 2 x / (1 - ε) ≤ c x`).
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Linearized iteration sequence and uniform `X`-bound -/

/-- The canonical linearized iteration sequence `{h_n}` starting from `h_0(u, r) = h₀(u + r)`. -/
noncomputable def linearizedIterSeq (h₀ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun u r ↦ h₀ (u + r)
  | n + 1 => linearizedStepFormula h₀ (linearizedIterSeq h₀ n)

/-- Base step of `linearizedIterSeq`. -/
@[simp] theorem linearizedIterSeq_zero (h₀ : ℝ → ℝ) (u r : ℝ) :
    linearizedIterSeq h₀ 0 u r = h₀ (u + r) := by simp [linearizedIterSeq]

/-- Inductive step of `linearizedIterSeq`. -/
@[simp] theorem linearizedIterSeq_succ (h₀ : ℝ → ℝ) (n : ℕ) :
    linearizedIterSeq h₀ (n + 1) = linearizedStepFormula h₀ (linearizedIterSeq h₀ n) := by
  rw [linearizedIterSeq]

/-- Pointwise limit `h(u, r) = lim_{n → ∞} linearizedIterSeq h₀ n u r`. -/
noncomputable def iterLimit (h₀ : ℝ → ℝ) (u r : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ linearizedIterSeq h₀ n u r)

/-- Unconditional defining equation for `iterLimit`. -/
theorem iterLimit_def (h₀ : ℝ → ℝ) (u r : ℝ) :
    iterLimit h₀ u r = limUnder atTop (fun n ↦ linearizedIterSeq h₀ n u r) := by rw [iterLimit]

private lemma one_le_iterStepConst {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    1 ≤ iterStepConst ε := by
  rw [iterStepConst_eq_estCMain, estCMain_def]
  have hc2 := one_le_estC2 hε₀ hε₁ 1
  have h1 : 1 ≤ estC2 ε 1 ^ 2 := by nlinarith
  have h2 := h1.trans (le_max_right (estC5 ε 1) (estC2 ε 1 ^ 2))
  linarith

/-- For `C ≥ 1` and `x ≥ 0`, `barrierPhi C x ≤ x`. -/
theorem barrierPhi_le_self {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x) : barrierPhi C x ≤ x := by
  rw [barrierPhi_def]
  have hden : 1 ≤ C * (2 + x ^ 2) := by nlinarith [sq_nonneg x]
  have h1 : x * Real.exp (-C * x ^ 2) / (C * (2 + x ^ 2)) ≤ x :=
    (div_le_self (mul_nonneg hx (Real.exp_pos _).le) hden).trans
      (mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
  nlinarith [pow_nonneg hx 3]

/-- If `h₀` is `C¹` on `[0, ∞)` with `‖h₀‖_{X,1} ≤ d`, then `(u, r) ↦ h₀ (u + r)` belongs to
`InSpaceX ε` with `X`-norm at most `d`. -/
theorem inSpaceX_zero_ext {ε d : ℝ} {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) :
    InSpaceX ε (fun u r ↦ h₀ (u + r)) ∧ xNorm ε (fun u r ↦ h₀ (u + r)) ≤ d := by
  have heq : (fun u r ↦ h₀ (u + r)) = fun u r ↦ h₀ (1 * (u + r)) := by simp
  rw [heq, xNorm_comp_mul_eq_initScaleNorm one_pos hh₀]
  exact ⟨inSpaceX_comp_mul_of_bddAbove one_pos hh₀ hbdd₀, hd⟩

/-- Uniform `X`-norm boundedness along `linearizedIterSeq`: for `x ∈ (0, xTilde ε)` with
`d ≤ barrierPhi (iterStepConst ε) x`, every iterate satisfies `InSpaceX ε` and `xNorm ≤ x`. -/
theorem linearizedIterSeq_inSpaceX_le {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    ∀ n : ℕ, InSpaceX ε (linearizedIterSeq h₀ n) ∧ xNorm ε (linearizedIterSeq h₀ n) ≤ x := by
  have hx1 : x ≤ 1 := hx.2.le.trans (xTilde_le_one ε)
  have hC1 : 1 ≤ iterStepConst ε := one_le_iterStepConst hε₀ hε₁
  have hC_pos : 0 < iterStepConst ε := iterStepConst_pos hε₀ hε₁
  intro n; induction n with
  | zero =>
    obtain ⟨hin, hle⟩ := inSpaceX_zero_ext hh₀ hbdd₀ hd
    exact ⟨hin, hle.trans (hphi.trans (barrierPhi_le_self hC1 hx.1.le))⟩
  | succ n ih =>
    have hstep := isLinearizedStep_linearizedStepFormula hε₀ hε₁ hh₀ ih.1
    obtain ⟨hin, hbd⟩ := lemma_2_1_of_le_one hε₀ hε₁ hh₀ hbdd₀ hd ih.1 ih.2 hx1 hstep
    rw [← iterStepConst_eq_estCMain] at hbd
    exact ⟨hin, hbd.trans (step_bound_le_of_le_barrierPhi hC_pos hphi)⟩

/-- Under the uniform `X`-bound hypotheses, `linearizedIterSeq h₀` satisfies `IsLinearizedSeq`. -/
theorem isLinearizedSeq_linearizedIterSeq {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    IsLinearizedSeq h₀ (linearizedIterSeq h₀) :=
  ⟨fun _ _ ↦ by simp, fun n ↦ isLinearizedStep_linearizedStepFormula hε₀ hε₁ hh₀
    (linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi n).1⟩

/-! ### Geometric `Y`-norm contraction and Cauchy convergence in `Y` -/

/-- Geometric contraction along consecutive linearized iterates:
`‖h_{n+1} - h_n‖_Y ≤ (contractionFactor ε x) ^ n * ‖h_1 - h_0‖_Y`. -/
theorem yNorm_linearizedIterSeq_succ_sub_le {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    ∀ n : ℕ, InSpaceY ε (linearizedIterSeq h₀ (n + 1) - linearizedIterSeq h₀ n) ∧
      yNorm ε (linearizedIterSeq h₀ (n + 1) - linearizedIterSeq h₀ n) ≤
        contractionFactor ε x ^ n *
          yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0) := by
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hseq := isLinearizedSeq_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hF := contractionFactor_mem_Ioo_of_mem_Ioo_xTilde hε₀ hε₁ hx
  intro n; induction n with
  | zero =>
    exact ⟨inSpaceY_sub (hX 1).1.inSpaceY (hX 0).1.inSpaceY, by simp⟩
  | succ n ih =>
    obtain ⟨_, _, hY, hle⟩ := lemma_3_1 hε₀ hε₁ hx.1 hx.2 (hX n).1 (hX (n + 1)).1
      (hX n).2 (hX (n + 1)).2 (hseq.2 n) (hseq.2 (n + 1))
    refine ⟨hY, hle.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hF.1.le

private lemma yNorm_iter_diff_le {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) (n k : ℕ) :
    InSpaceY ε (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) ∧
      yNorm ε (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) ≤
        2 * contractionFactor ε x ^ n *
          yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0) := by
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hF := contractionFactor_mem_Ioo_of_mem_Ioo_xTilde hε₀ hε₁ hx
  have hgeom := yNorm_linearizedIterSeq_succ_sub_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  let F := contractionFactor ε x
  let D₀ := yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0)
  have hD0 : 0 ≤ D₀ := yNorm_nonneg ε _
  have hsum : ∀ k : ℕ, InSpaceY ε (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) ∧
      yNorm ε (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) ≤
        2 * F ^ n * (1 - F ^ k) * D₀ := by
    intro k; induction k with
    | zero =>
      refine ⟨inSpaceY_sub (hX n).1.inSpaceY (hX n).1.inSpaceY, ?_⟩
      simp only [Nat.add_zero, sub_self, pow_zero, mul_zero, zero_mul]
      have h0 : yNorm ε (0 : ℝ → ℝ → ℝ) = 0 := by
        have hz : (0 : ℝ → ℝ → ℝ) = (0 : ℝ) • (0 : ℝ → ℝ → ℝ) := by simp
        rw [hz, yNorm_smul, abs_zero, zero_mul]
      exact h0.le
    | succ k ih =>
      have hrew : linearizedIterSeq h₀ (n + (k + 1)) - linearizedIterSeq h₀ n =
          (linearizedIterSeq h₀ (n + k + 1) - linearizedIterSeq h₀ (n + k)) +
            (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) := by
        ext u r; simp only [Pi.sub_apply, Pi.add_apply, ← Nat.add_assoc]; ring
      have hin : InSpaceY ε (linearizedIterSeq h₀ (n + (k + 1)) - linearizedIterSeq h₀ n) :=
        inSpaceY_sub (hX (n + (k + 1))).1.inSpaceY (hX n).1.inSpaceY
      refine ⟨hin, ?_⟩
      have htri : yNorm ε (linearizedIterSeq h₀ (n + (k + 1)) - linearizedIterSeq h₀ n) ≤
          yNorm ε (linearizedIterSeq h₀ (n + k + 1) - linearizedIterSeq h₀ (n + k)) +
            yNorm ε (linearizedIterSeq h₀ (n + k) - linearizedIterSeq h₀ n) := by
        rw [hrew]; exact yNorm_add_le (hgeom (n + k)).1 ih.1
      have hstep := htri.trans (add_le_add (hgeom (n + k)).2 ih.2)
      have hgeo : F ^ (n + k) * D₀ + 2 * F ^ n * (1 - F ^ k) * D₀ ≤
          2 * F ^ n * (1 - F ^ (k + 1)) * D₀ := by
        rw [pow_add, pow_succ' F k]
        nlinarith [mul_nonneg (pow_nonneg hF.1.le n) (mul_nonneg (pow_nonneg hF.1.le k) hD0),
          hF.2]
      exact hstep.trans hgeo
  obtain ⟨hin, hbd⟩ := hsum k
  refine ⟨hin, hbd.trans ?_⟩
  have h1k : 1 - F ^ k ≤ 1 := by linarith [pow_nonneg hF.1.le k]
  nlinarith [mul_nonneg (pow_nonneg hF.1.le n) hD0]

/-- Uniform and `Y`-norm convergence of `linearizedIterSeq h₀` to `iterLimit h₀ ∈ InSpaceY ε`. -/
theorem exists_inSpaceY_limit_of_linearizedIterSeq {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    InSpaceY ε (iterLimit h₀) ∧ yNorm ε (iterLimit h₀) ≤ x ∧
      (∀ n : ℕ, InSpaceY ε (linearizedIterSeq h₀ n - iterLimit h₀) ∧
        yNorm ε (linearizedIterSeq h₀ n - iterLimit h₀) ≤
          2 * contractionFactor ε x ^ n *
            yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0)) ∧
      Tendsto (fun n ↦ yNorm ε (linearizedIterSeq h₀ n - iterLimit h₀)) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2)
        (uncurry (iterLimit h₀)) atTop (Ici 0 ×ˢ Ici 0) := by
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hF := contractionFactor_mem_Ioo_of_mem_Ioo_xTilde hε₀ hε₁ hx
  let F := contractionFactor ε x
  let D₀ := yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0)
  have hD0 : 0 ≤ D₀ := yNorm_nonneg ε _
  have hdiff_pt : ∀ n k : ℕ, ∀ u ≥ 0, ∀ r ≥ 0,
      (1 + u + r) ^ ε * |linearizedIterSeq h₀ (n + k) u r - linearizedIterSeq h₀ n u r| ≤
        2 * F ^ n * D₀ := fun n k u hu r hr ↦ by
    obtain ⟨hY, hle⟩ := yNorm_iter_diff_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi n k
    have hpt := mul_le_mul_of_nonneg_left (abs_apply_le_of_inSpaceY hY hu hr)
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u + r) ε)
    simp only [Pi.sub_apply] at hpt
    have hur_p := Real.rpow_pos_of_pos (by linarith : 0 < 1 + u + r) ε
    refine (hpt.trans_eq ?_).trans hle
    field_simp [hur_p.ne']
  have hlim_pt : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun n ↦ linearizedIterSeq h₀ n u r) atTop (𝓝 (iterLimit h₀ u r)) := by
    intro u hu r hr
    have hcauchy : CauchySeq (fun n ↦ linearizedIterSeq h₀ n u r) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      have htend : Tendsto (fun n ↦ 2 * F ^ n * D₀) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hF.1.le
          (by linarith [hF.2] : F < 1)).const_mul 2).mul_const D₀
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      wlog hnm : n ≤ m generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hur1 : 1 ≤ (1 + u + r) ^ ε := Real.one_le_rpow (by linarith) hε₀.le
      have h1 : dist (linearizedIterSeq h₀ (n + k) u r) (linearizedIterSeq h₀ n u r) ≤
          2 * F ^ n * D₀ := by
        rw [Real.dist_eq]
        exact (le_mul_of_one_le_left (abs_nonneg _) hur1).trans (hdiff_pt n k u hu r hr)
      exact h1.trans_lt (hN n hn)
    exact hcauchy.tendsto_limUnder
  have hlim_diff : ∀ n : ℕ, ∀ u ≥ 0, ∀ r ≥ 0,
      yPointwise ε (linearizedIterSeq h₀ n - iterLimit h₀) u r ≤ 2 * F ^ n * D₀ := by
    intro n u hu r hr
    have htend : Tendsto (fun k ↦ (1 + u + r) ^ ε *
        |linearizedIterSeq h₀ (n + k) u r - linearizedIterSeq h₀ n u r|) atTop
        (𝓝 ((1 + u + r) ^ ε * |iterLimit h₀ u r - linearizedIterSeq h₀ n u r|)) := by
      refine tendsto_const_nhds.mul (Tendsto.abs ((?_: Tendsto _ atTop _).sub_const _))
      exact ((hlim_pt u hu r hr).comp (tendsto_add_atTop_nat n)).congr fun k ↦ by
        dsimp; rw [add_comm]
    have hle := le_of_tendsto htend (Eventually.of_forall fun k ↦ hdiff_pt n k u hu r hr)
    simp only [yPointwise_def, Pi.sub_apply]
    rwa [abs_sub_comm]
  have hunif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2)
      (uncurry (iterLimit h₀)) atTop (Ici 0 ×ˢ Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have htend : Tendsto (fun n ↦ 2 * F ^ n * D₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hF.1.le
        (by linarith [hF.2] : F < 1)).const_mul 2).mul_const D₀
    filter_upwards [htend.eventually (gt_mem_nhds hη)] with n hn p hp
    have hp1 : 0 ≤ p.1 := hp.1
    have hp2 : 0 ≤ p.2 := hp.2
    have hur1 : 1 ≤ (1 + p.1 + p.2) ^ ε := Real.one_le_rpow (by linarith) hε₀.le
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := hlim_diff n p.1 hp1 p.2 hp2
    rw [yPointwise_def, Pi.sub_apply] at h1
    exact ((le_mul_of_one_le_left (abs_nonneg _) hur1).trans h1).trans_lt hn
  have hcont : ContinuousOn (uncurry (iterLimit h₀)) (Ici 0 ×ˢ Ici 0) :=
    hunif.continuousOn ((Eventually.of_forall fun n ↦ (hX n).1.1.continuousOn).frequently)
  have hpt_x : ∀ u ≥ 0, ∀ r ≥ 0, yPointwise ε (iterLimit h₀) u r ≤ x := by
    intro u hu r hr
    have htend : Tendsto (fun n ↦ (1 + u + r) ^ ε * |linearizedIterSeq h₀ n u r|) atTop
        (𝓝 ((1 + u + r) ^ ε * |iterLimit h₀ u r|)) :=
      tendsto_const_nhds.mul (hlim_pt u hu r hr).abs
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hur_p := Real.rpow_pos_of_pos (by linarith : 0 < 1 + u + r) ε
    have h1 : (1 + u + r) ^ ε * |linearizedIterSeq h₀ n u r| ≤ xNorm ε (linearizedIterSeq h₀ n) :=
      (mul_le_mul_of_nonneg_left (abs_apply_le_of_inSpaceX (hX n).1 hu hr) hur_p.le).trans_eq
        (by field_simp [hur_p.ne'])
    exact h1.trans (hX n).2
  have hinY : InSpaceY ε (iterLimit h₀) :=
    ⟨hcont, ⟨x, fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt_x u hu r hr⟩⟩
  have hy_x : yNorm ε (iterLimit h₀) ≤ x :=
    csSup_le ⟨yPointwise ε (iterLimit h₀) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩
      fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt_x u hu r hr
  have hdiffY : ∀ n : ℕ, InSpaceY ε (linearizedIterSeq h₀ n - iterLimit h₀) ∧
      yNorm ε (linearizedIterSeq h₀ n - iterLimit h₀) ≤ 2 * F ^ n * D₀ := fun n ↦
    ⟨inSpaceY_sub (hX n).1.inSpaceY hinY,
      csSup_le ⟨yPointwise ε (linearizedIterSeq h₀ n - iterLimit h₀) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩
        fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hlim_diff n u hu r hr⟩
  have htendY : Tendsto (fun n ↦ yNorm ε (linearizedIterSeq h₀ n - iterLimit h₀)) atTop (𝓝 0) := by
    have htend : Tendsto (fun n ↦ 2 * F ^ n * D₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hF.1.le
        (by linarith [hF.2] : F < 1)).const_mul 2).mul_const D₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun n ↦ yNorm_nonneg ε _) (fun n ↦ (hdiffY n).2)
  exact ⟨hinY, hy_x, hdiffY, htendY, hunif⟩

/-! ### Characteristic separation `(704)` and third radial derivative `\eqref{bg3}` -/

/-- Characteristic separation estimate `(704)`:
`|incomingChar h u₁ r₂ u - incomingChar h u₁ r₁ u| ≤ charSepConst ε x * |r₂ - r₁|`
for `0 ≤ u ≤ u₁` and `r₁, r₂ ≥ 0` when `‖h‖_X ≤ x`. -/
theorem abs_incomingChar_sub_r1_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hx : xNorm ε h ≤ x)
    {u u₁ r₁ r₂ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |incomingChar h u₁ r₂ u - incomingChar h u₁ r₁ u| ≤ charSepConst ε x * |r₂ - r₁| := by
  have hsub : uIcc r₁ r₂ ⊆ Ici (0 : ℝ) := fun _ hr' ↦ (le_inf hr₁ hr₂).trans hr'.1
  have hbd : ∀ r' ∈ uIcc r₁ r₂, ‖charSensitivity h u₁ r' u‖ ≤ charSepConst ε x := fun r' hr' ↦ by
    have hr'0 : 0 ≤ r' := hsub hr'
    have hcs_eq : charSensitivity h u₁ r' u =
        Real.exp (∫ θ in u..u₁, charCoeffP h θ (incomingChar h u₁ r' θ)) := by
      rw [charSensitivity_def]; congr 1
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hu₁] at hθ
      have hθ0 := hu.trans hθ.1
      have hχ0 := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr'0
      rw [charVecFieldDeriv_def, max_eq_left hθ0, max_eq_left hχ0,
        ← charCoeffP_eq_derivWithin hε₀ hε₁ hh hθ0 hχ0, neg_neg]
    rw [hcs_eq, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := exp_integral_charCoeffP_le hε₀ hε₁ hh hx hu hu₁ hr'0
    rwa [← diffConstC1_eq_estC1, ← charSepConst_def] at h1
  simpa [Real.norm_eq_abs] using (convex_uIcc r₁ r₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r' ↦ incomingChar h u₁ r' u) (f' := fun r' ↦ charSensitivity h u₁ r' u)
    (fun r' _ ↦ (hasDerivAt_incomingChar_r1 hε₀ hε₁ hh u₁ r' u).hasDerivWithinAt)
    hbd left_mem_uIcc right_mem_uIcc

/-- Explicit third radial derivative formula `(746)` for `metricQ h` on `r > 0`. -/
noncomputable def metricQThirdDerivFormula (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  6 * (metricG h u r - metricQ h u r) / r ^ 3 -
    16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 +
    8 * Real.pi * (h u r - radialAvg (h u) r) * metricG h u r *
      (derivWithin (h u) (Ici 0) r - (h u r - radialAvg (h u) r) / r) / r ^ 2 +
    16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3

/-- Unconditional defining equation for `metricQThirdDerivFormula`. -/
theorem metricQThirdDerivFormula_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricQThirdDerivFormula h u r =
      6 * (metricG h u r - metricQ h u r) / r ^ 3 -
        16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 +
        8 * Real.pi * (h u r - radialAvg (h u) r) * metricG h u r *
          (derivWithin (h u) (Ici 0) r - (h u r - radialAvg (h u) r) / r) / r ^ 2 +
        16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 := by
  rw [metricQThirdDerivFormula]

private lemma metricQSecondDerivFormula_of_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    metricQSecondDerivFormula h u s =
      4 * Real.pi * ((h u s - radialAvg (h u) s) / s) ^ 2 * metricG h u s -
        2 * (metricG h u s - metricQ h u s) / s ^ 2 := by
  have hd1 := derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hs.le
  have hd2 := derivWithin_metricQ_eq_integral hε₀ hε₁ hh hu hs.le
  rw [divRadius_of_ne_zero hs.ne'] at hd1
  have hQ_int : 8 * Real.pi * metricQQuadIntegral h u s =
      2 * (metricG h u s - metricQ h u s) / s ^ 2 := by
    have h4 : 4 * Real.pi * s * metricQQuadIntegral h u s = (metricG h u s - metricQ h u s) / s :=
      hd2.symm.trans hd1
    field_simp [hs.ne'] at h4 ⊢; linarith
  have hslope : radialSlope h u s = (h u s - radialAvg (h u) s) / s := by
    have h1 := (hasDerivWithinAt_radialAvg_Ici (contDiffOn_slice_of_inSpaceX hh hu)
      hs.le).derivWithin (uniqueDiffOn_Ici 0 s hs.le)
    have h2 := (hasDerivWithinAt_radialAvg_eq_integral (contDiffOn_slice_of_inSpaceX hh hu)
      hs.le).derivWithin (uniqueDiffOn_Ici 0 s hs.le)
    simp only [hs.ne', ↓reduceIte] at h1
    rw [← radialSlope_def] at h2
    exact h2.symm.trans h1
  rw [metricQSecondDerivFormula_def, hslope, hQ_int]

private lemma hasDerivAt_metricG_of_pos_from_metricQ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    HasDerivAt (metricG h u) (4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r)
      r := by
  have hq_d : HasDerivAt (metricQ h u) ((metricG h u r - metricQ h u r) / r) r := by
    rw [metricQ_eq_radialAvg]; simpa [← metricQ_def] using hasDerivAt_radialAvg_of_pos hr
      (contDiffOn_metricG_Ici hε₀ hε₁ hh hu).continuousOn
  have hqp_d : HasDerivAt (fun s ↦ derivWithin (metricQ h u) (Ici 0) s)
      (metricQSecondDerivFormula h u r) r :=
    (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh hu hr.le).hasDerivAt (Ici_mem_nhds hr)
  have hsum := hq_d.add ((hasDerivAt_id' r).mul hqp_d)
  have hev : (fun s ↦ metricQ h u s + s * derivWithin (metricQ h u) (Ici 0) s) =ᶠ[𝓝 r]
      metricG h u := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    rw [derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hs.le, divRadius_of_ne_zero hs.ne']
    field_simp [hs.ne']; ring
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hr.le, divRadius_of_ne_zero hr.ne',
    metricQSecondDerivFormula_of_pos hε₀ hε₁ hh hu hr]
  simp only [one_mul]
  field_simp [hr.ne']; ring

/-- For `h ∈ InSpaceX ε` and `u ≥ 0, r > 0`, `metricQSecondDerivFormula h u` has two-sided
derivative `metricQThirdDerivFormula h u r` at `r`. -/
theorem hasDerivAt_metricQSecondDerivFormula {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    HasDerivAt (metricQSecondDerivFormula h u) (metricQThirdDerivFormula h u r) r := by
  have hslice := contDiffOn_slice_of_inSpaceX hh hu
  have hh_d : HasDerivAt (h u) (derivWithin (h u) (Ici 0) r) r :=
    (hslice.differentiableOn one_ne_zero r hr.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hr)
  have hhbar_d : HasDerivAt (radialAvg (h u)) ((h u r - radialAvg (h u) r) / r) r :=
    hasDerivAt_radialAvg_of_pos hr hslice.continuousOn
  have hg_d := hasDerivAt_metricG_of_pos_from_metricQ hε₀ hε₁ hh hu hr
  have hq_d : HasDerivAt (metricQ h u) ((metricG h u r - metricQ h u r) / r) r := by
    rw [metricQ_eq_radialAvg]; simpa [← metricQ_def] using hasDerivAt_radialAvg_of_pos hr
      (contDiffOn_metricG_Ici hε₀ hε₁ hh hu).continuousOn
  have hslope_d : HasDerivAt (fun s ↦ (h u s - radialAvg (h u) s) / s)
      (((derivWithin (h u) (Ici 0) r - (h u r - radialAvg (h u) r) / r) * r -
        (h u r - radialAvg (h u) r) * 1) / r ^ 2) r :=
    (hh_d.fun_sub hhbar_d).fun_div (hasDerivAt_id' r) hr.ne'
  have ht1 : HasDerivAt (fun s ↦ 4 * Real.pi * ((h u s - radialAvg (h u) s) / s) ^ 2 *
      metricG h u s)
      (4 * Real.pi * (2 * ((h u r - radialAvg (h u) r) / r) ^ (2 - 1) *
        (((derivWithin (h u) (Ici 0) r - (h u r - radialAvg (h u) r) / r) * r -
          (h u r - radialAvg (h u) r) * 1) / r ^ 2)) * metricG h u r +
        4 * Real.pi * ((h u r - radialAvg (h u) r) / r) ^ 2 *
          (4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r)) r :=
    ((hslope_d.fun_pow 2).const_mul (4 * Real.pi)).fun_mul hg_d
  have ht2 : HasDerivAt (fun s ↦ 2 * (metricG h u s - metricQ h u s) / s ^ 2)
      ((2 * (4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r -
        (metricG h u r - metricQ h u r) / r) * r ^ 2 -
        2 * (metricG h u r - metricQ h u r) * (2 * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2) r :=
    ((hg_d.fun_sub hq_d).const_mul 2).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne')
  have hev : (fun s ↦ 4 * Real.pi * ((h u s - radialAvg (h u) s) / s) ^ 2 * metricG h u s -
      2 * (metricG h u s - metricQ h u s) / s ^ 2) =ᶠ[𝓝 r] metricQSecondDerivFormula h u := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    exact (metricQSecondDerivFormula_of_pos hε₀ hε₁ hh hu hs).symm
  refine ((ht1.fun_sub ht2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [metricQThirdDerivFormula_def]
  simp only [Nat.add_one_sub_one, pow_one, mul_one]
  field_simp [hr.ne']; ring

/-- Third radial derivative estimate `\eqref{bg3}` for `metricQ h` on `u ≥ 0, r > 0`. -/
theorem abs_metricQThirdDerivFormula_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hx : xNorm ε h ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    let K3 := (6 * diffConstC1 ε + 32 * Real.pi * diffConstC ε ^ 2) * x ^ 2 +
      16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4
    if r ≤ 1 + u then |metricQThirdDerivFormula h u r| ≤ K3 / (r * (1 + u) ^ (2 * ε + 1))
    else |metricQThirdDerivFormula h u r| ≤ K3 / (1 + u) ^ (2 * ε + 2) := by
  intro K3
  have hx0 : 0 ≤ x := (xNorm_nonneg ε h).trans hx
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc_ge : 1 ≤ diffConstC ε := by linarith [diffConstC_ge_twenty hε₀ hε₁]
  have hu1 : 0 < 1 + u := by linarith
  have hur : 0 < 1 + u + r := by linarith
  have h1_le_u : 1 ≤ 1 + u := by linarith
  have hu_le_ur : 1 + u ≤ 1 + u + r := by linarith
  have hx_sq : xNorm ε h ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε h) hx 2
  have hg_nn : 0 ≤ metricG h u r := (metricG_pos h u r).le
  have hg_le : metricG h u r ≤ 1 := metricG_le_one h u hr.le
  have hgq_nn : 0 ≤ metricG h u r - metricQ h u r :=
    sub_nonneg.mpr (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu)
      hr.le)
  have hpi := Real.pi_pos.le
  have htri : |metricQThirdDerivFormula h u r| ≤
      6 * (metricG h u r - metricQ h u r) / r ^ 3 +
        16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 +
        8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
          (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 +
        16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 := by
    rw [metricQThirdDerivFormula_def]
    have ha : |6 * (metricG h u r - metricQ h u r) / r ^ 3| =
        6 * (metricG h u r - metricQ h u r) / r ^ 3 := abs_of_nonneg (by positivity)
    have hb : |16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3| =
        16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 :=
      abs_of_nonneg (by positivity)
    have hd : |16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3| =
        16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 :=
      abs_of_nonneg (by positivity)
    have hc : |8 * Real.pi * (h u r - radialAvg (h u) r) * metricG h u r *
        (derivWithin (h u) (Ici 0) r - (h u r - radialAvg (h u) r) / r) / r ^ 2| ≤
        8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
          (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hr), abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 8 * Real.pi), abs_of_nonneg hg_nn]
      gcongr; refine (abs_sub _ _).trans ?_; rw [abs_div, abs_of_pos hr]
    have h4 := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha.le hb.le)) hc)) hd.le)
    exact h4
  obtain ⟨hr1, hr2⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hh hu hr.le
  obtain ⟨hgq1, hgq2⟩ := metricG_sub_metricQ_le_two_regime hε₀ hε₁ hh hu hr.le
  rw [← diffConstC_eq_estC] at hr1 hr2
  rw [← diffConstC1_eq_estC1] at hgq1 hgq2
  have hdr_h : |derivWithin (h u) (Ici 0) r| ≤ x / (1 + u + r) ^ (1 + ε) :=
    (abs_derivWithin_le_of_inSpaceX hh hu hr.le).trans (by gcongr)
  split_ifs with hru
  · have hden_pos : 0 < r * (1 + u) ^ (2 * ε + 1) := by positivity
    have hΔ : |h u r - radialAvg (h u) r| ≤
        diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2 :=
      (hr1 hru).trans (by gcongr)
    have hgq : metricG h u r - metricQ h u r ≤
        diffConstC1 ε * x ^ 2 * r ^ 2 / ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3) :=
      (hgq1 hru).trans (by gcongr)
    have ht1 : 6 * (metricG h u r - metricQ h u r) / r ^ 3 ≤
        6 * diffConstC1 ε * x ^ 2 / (r * (1 + u) ^ (2 * ε + 1)) := by
      have hsub : 6 * (metricG h u r - metricQ h u r) / r ^ 3 ≤
          6 * diffConstC1 ε * x ^ 2 / (r * (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgq (by positivity))
          (pow_pos hr 3).le).trans_eq (by field_simp [hr.ne'])
      refine hsub.trans (div_le_div_of_nonneg_left (by positivity) hden_pos ?_)
      have hu2 : (1 + u) ^ 2 ≤ (1 + u) ^ 3 := by nlinarith
      have h3 : (1 + u) ^ 3 ≤ (1 + u + r) ^ 3 := pow_le_pow_left₀ hu1.le hu_le_ur 3
      have hpow : (1 + u) ^ (2 * ε + 1) = (1 + u) ^ (2 * ε - 1) * (1 + u) ^ 2 := by
        rw [← Real.rpow_natCast (1 + u) 2, ← Real.rpow_add hu1]; congr 1; push_cast; ring
      rw [hpow]
      nlinarith [mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hu1.le (2 * ε - 1)))
        (by positivity : (0 : ℝ) ≤ 1)]
    have hΔ_sq : (h u r - radialAvg (h u) r) ^ 2 ≤
        (diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    have h2e_diff : (1 + u) ^ (2 * ε + 1) * ((1 + u) ^ (1 - ε)) ^ 2 ≤ (1 + u + r) ^ 4 := by
      have h1 : ((1 + u) ^ (1 - ε)) ^ 2 = (1 + u) ^ (2 - 2 * ε) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu1.le]; congr 1; push_cast; ring
      have h2 : (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (2 - 2 * ε) = (1 + u) ^ 3 := by
        rw [← Real.rpow_add hu1, ← Real.rpow_natCast (1 + u) 3]; congr 1; push_cast; ring
      have h3 : (1 + u) ^ 3 ≤ (1 + u) ^ 4 := by nlinarith [pow_nonneg hu1.le 3]
      have h4 : (1 + u) ^ 4 ≤ (1 + u + r) ^ 4 := pow_le_pow_left₀ hu1.le hu_le_ur 4
      rw [h1, h2]; exact h3.trans h4
    have ht2 : 16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 ≤
        16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (r * (1 + u) ^ (2 * ε + 1)) := by
      have h1 : 16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 ≤
          16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * ((1 + u) ^ (1 - ε)) ^ 2 /
            (r * (1 + u + r) ^ 4) := by
        refine ((div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_sq
          (by positivity)) hg_le hg_nn (by positivity)) (pow_pos hr 3).le).trans_eq ?_)
        rw [mul_one, div_pow]; field_simp [hr.ne']
      refine h1.trans ?_; rw [div_le_div_iff₀ (by positivity) hden_pos]
      calc 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * ((1 + u) ^ (1 - ε)) ^ 2 *
            (r * (1 + u) ^ (2 * ε + 1))
          = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 *
              (r * ((1 + u) ^ (2 * ε + 1) * ((1 + u) ^ (1 - ε)) ^ 2)) := by ring
        _ ≤ 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (r * (1 + u + r) ^ 4) := by gcongr
        _ = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (r * (1 + u + r) ^ 4) := rfl
    have hΔ_div_r : |h u r - radialAvg (h u) r| / r ≤
        diffConstC ε * x * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2 := by
      exact (div_le_div_of_nonneg_right hΔ hr.le).trans_eq (by field_simp [hr.ne'])
    have hdr_sum : |derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r ≤
        2 * diffConstC ε * x / (1 + u + r) ^ (1 + ε) := by
      have hdr1 : |derivWithin (h u) (Ici 0) r| ≤ diffConstC ε * x / (1 + u + r) ^ (1 + ε) :=
        hdr_h.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx0 hc_ge)
          (Real.rpow_pos_of_pos hur _).le)
      have hpow_le : (1 + u) ^ (1 - ε) * (1 + u + r) ^ (1 + ε) ≤ (1 + u + r) ^ 2 := by
        have hle := Real.rpow_le_rpow hu1.le hu_le_ur (sub_nonneg.mpr hε₁.le)
        calc (1 + u) ^ (1 - ε) * (1 + u + r) ^ (1 + ε)
            ≤ (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ (1 + ε) := by gcongr
          _ = (1 + u + r) ^ 2 := by
              rw [← Real.rpow_add hur, show (1 - ε) + (1 + ε) = (2 : ℝ) from by ring,
                Real.rpow_two]
      have hdr2 : |h u r - radialAvg (h u) r| / r ≤ diffConstC ε * x / (1 + u + r) ^ (1 + ε) := by
        refine hΔ_div_r.trans ?_
        rw [div_le_div_iff₀ (sq_pos_of_pos hur) (Real.rpow_pos_of_pos hur _)]
        calc diffConstC ε * x * (1 + u) ^ (1 - ε) * (1 + u + r) ^ (1 + ε)
            = diffConstC ε * x * ((1 + u) ^ (1 - ε) * (1 + u + r) ^ (1 + ε)) := by ring
          _ ≤ diffConstC ε * x * (1 + u + r) ^ 2 := by gcongr
      exact (add_le_add hdr1 hdr2).trans_eq (by ring)
    have ht3 : 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
        (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 ≤
        16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (r * (1 + u) ^ (2 * ε + 1)) := by
      have h1 : 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
          (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 ≤
          16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (1 + u) ^ (1 - ε) /
            (r * (1 + u + r) ^ (3 + ε)) := by
        have hp : (1 + u + r) ^ 2 * (1 + u + r) ^ (1 + ε) = (1 + u + r) ^ (3 + ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hur]; congr 1; push_cast; ring
        calc 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
              (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2
            ≤ 8 * Real.pi * (diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) *
                1 * (2 * diffConstC ε * x / (1 + u + r) ^ (1 + ε)) / r ^ 2 := by
              gcongr
          _ = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (1 + u) ^ (1 - ε) /
                (r * ((1 + u + r) ^ 2 * (1 + u + r) ^ (1 + ε))) := by
              field_simp [hr.ne']; ring
          _ = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (1 + u) ^ (1 - ε) /
                (r * (1 + u + r) ^ (3 + ε)) := by rw [hp]
      refine h1.trans ?_; rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hden_ge : (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (1 - ε) ≤ (1 + u + r) ^ (3 + ε) := by
        have hadd : (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (1 - ε) = (1 + u) ^ (2 + ε) := by
          rw [← Real.rpow_add hu1]; congr 1; ring
        have hle1 : (1 + u) ^ (2 + ε) ≤ (1 + u) ^ (3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_u (by linarith)
        have hle2 : (1 + u) ^ (3 + ε) ≤ (1 + u + r) ^ (3 + ε) :=
          Real.rpow_le_rpow hu1.le hu_le_ur (by linarith)
        rw [hadd]; exact hle1.trans hle2
      calc 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (1 + u) ^ (1 - ε) *
            (r * (1 + u) ^ (2 * ε + 1))
          = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 *
              (r * ((1 + u) ^ (2 * ε + 1) * (1 + u) ^ (1 - ε))) := by ring
        _ ≤ 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 * (r * (1 + u + r) ^ (3 + ε)) := by gcongr
    have ht4 : 16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 ≤
        16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 / (r * (1 + u) ^ (2 * ε + 1)) := by
      have hΔ4 : (h u r - radialAvg (h u) r) ^ 4 ≤
          (diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) ^ 4 := by
        calc (h u r - radialAvg (h u) r) ^ 4
            = ((h u r - radialAvg (h u) r) ^ 2) ^ 2 := by ring
          _ = (|h u r - radialAvg (h u) r| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |h u r - radialAvg (h u) r| ^ 4 := by ring
          _ ≤ (diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) hΔ 4
      have h1 : 16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 ≤
          16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * r * ((1 + u) ^ (1 - ε)) ^ 4 /
            (1 + u + r) ^ 8 := by
        refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ4
          (by positivity)) hg_le hg_nn (by positivity)) (pow_pos hr 3).le).trans_eq ?_
        rw [mul_one, div_pow]; field_simp [hr.ne']
      refine h1.trans ?_; rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hp4 : ((1 + u) ^ (1 - ε)) ^ 4 = (1 + u) ^ (4 - 4 * ε) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hu1.le]; congr 1; push_cast; ring
      have hr2_le : r ^ 2 ≤ (1 + u + r) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
      have hpow_ge : (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (4 - 4 * ε) ≤ (1 + u + r) ^ 6 := by
        have ha : (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (4 - 4 * ε) = (1 + u) ^ (5 - 2 * ε) := by
          rw [← Real.rpow_add hu1]; congr 1; ring
        have hb : (1 + u) ^ (5 - 2 * ε) ≤ (1 + u) ^ (6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_u (by linarith)
        have hc : (1 + u) ^ (6 : ℝ) ≤ (1 + u + r) ^ 6 := by
          simpa using Real.rpow_le_rpow hu1.le hu_le_ur (by norm_num : (0 : ℝ) ≤ 6)
        rw [ha]; exact hb.trans hc
      have htot : r ^ 2 * ((1 + u) ^ (2 * ε + 1) * ((1 + u) ^ (1 - ε)) ^ 4) ≤
          (1 + u + r) ^ 8 := by
        rw [hp4]
        calc r ^ 2 * ((1 + u) ^ (2 * ε + 1) * (1 + u) ^ (4 - 4 * ε))
            ≤ (1 + u + r) ^ 2 * (1 + u + r) ^ 6 := by gcongr
          _ = (1 + u + r) ^ 8 := by ring
      calc 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * r * ((1 + u) ^ (1 - ε)) ^ 4 *
            (r * (1 + u) ^ (2 * ε + 1))
          = 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 *
              (r ^ 2 * ((1 + u) ^ (2 * ε + 1) * ((1 + u) ^ (1 - ε)) ^ 4)) := by ring
        _ ≤ 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * (1 + u + r) ^ 8 := by gcongr
    exact (htri.trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans_eq
      (by dsimp [K3]; ring)
  · have hru_ge : 1 + u ≤ r := le_of_not_ge hru
    have hden_pos : 0 < (1 + u) ^ (2 * ε + 2) := by positivity
    have hΔ : |h u r - radialAvg (h u) r| ≤ diffConstC ε * x * r / (1 + u + r) ^ (1 + ε) :=
      (hr2 hru_ge).trans (by gcongr)
    have hgq : metricG h u r - metricQ h u r ≤ diffConstC1 ε * x ^ 2 * r /
        ((1 + u) ^ (2 * ε) * (1 + u + r)) :=
      (hgq2 hru_ge).trans (by gcongr)
    have ht1 : 6 * (metricG h u r - metricQ h u r) / r ^ 3 ≤
        6 * diffConstC1 ε * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
      have h1 : 6 * (metricG h u r - metricQ h u r) / r ^ 3 ≤
          6 * diffConstC1 ε * x ^ 2 / ((1 + u) ^ (2 * ε) * (1 + u + r) * r ^ 2) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgq (by positivity))
          (pow_pos hr 3).le).trans_eq (by field_simp [hr.ne'])
      refine h1.trans (div_le_div_of_nonneg_left (by positivity) hden_pos ?_)
      have hpow : (1 + u) ^ (2 * ε + 2) = (1 + u) ^ (2 * ε) * (1 + u) ^ 2 := by
        rw [← Real.rpow_natCast (1 + u) 2, ← Real.rpow_add hu1]; congr 1
      have hur_ge : 1 ≤ 1 + u + r := by linarith
      have hr2_ge : (1 + u) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hu1.le hru_ge 2
      rw [hpow]
      calc (1 + u) ^ (2 * ε) * (1 + u) ^ 2
          = (1 + u) ^ (2 * ε) * 1 * (1 + u) ^ 2 := by ring
        _ ≤ (1 + u) ^ (2 * ε) * (1 + u + r) * r ^ 2 := by gcongr
    have hΔ_sq : (h u r - radialAvg (h u) r) ^ 2 ≤
        (diffConstC ε * x * r / (1 + u + r) ^ (1 + ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    have hden_23 : (1 + u) ^ (2 * ε + 2) ≤ r * (1 + u + r) ^ (2 + 2 * ε) := by
      have ha : (1 + u) ^ (2 + 2 * ε) ≤ (1 + u + r) ^ (2 + 2 * ε) :=
        Real.rpow_le_rpow hu1.le hu_le_ur (by positivity)
      have hb : (1 + u) ^ (2 * ε + 2) ≤ (1 + u) * (1 + u) ^ (2 + 2 * ε) := by
        rw [add_comm 2 (2 * ε)]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hu1.le _) h1_le_u
      exact hb.trans (mul_le_mul hru_ge ha (Real.rpow_nonneg hu1.le _) hr.le)
    have ht2 : 16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 ≤
        16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
      have h1 : 16 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 * metricG h u r / r ^ 3 ≤
          16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (r * (1 + u + r) ^ (2 + 2 * ε)) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_sq
          (by positivity)) hg_le hg_nn (by positivity)) (pow_pos hr 3).le).trans_eq ?_
        have hp : ((1 + u + r) ^ (1 + ε)) ^ 2 = (1 + u + r) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hur.le]; congr 1; push_cast; ring
        rw [mul_one, div_pow, hp]; field_simp [hr.ne']
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_23)
    have hdr_sum : |derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r ≤
        2 * diffConstC ε * x / (1 + u + r) ^ (1 + ε) := by
      have hdr1 : |derivWithin (h u) (Ici 0) r| ≤ diffConstC ε * x / (1 + u + r) ^ (1 + ε) :=
        hdr_h.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx0 hc_ge)
          (Real.rpow_nonneg hur.le _))
      have hdr2 : |h u r - radialAvg (h u) r| / r ≤ diffConstC ε * x / (1 + u + r) ^ (1 + ε) :=
        (div_le_div_of_nonneg_right hΔ hr.le).trans_eq (by field_simp [hr.ne'])
      exact (add_le_add hdr1 hdr2).trans_eq (by ring)
    have ht3 : 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
        (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 ≤
        16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
      have h1 : 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
          (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2 ≤
          16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (r * (1 + u + r) ^ (2 + 2 * ε)) := by
        have hp : (1 + u + r) ^ (1 + ε) * (1 + u + r) ^ (1 + ε) = (1 + u + r) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_add hur]; congr 1; ring
        calc 8 * Real.pi * |h u r - radialAvg (h u) r| * metricG h u r *
              (|derivWithin (h u) (Ici 0) r| + |h u r - radialAvg (h u) r| / r) / r ^ 2
            ≤ 8 * Real.pi * (diffConstC ε * x * r / (1 + u + r) ^ (1 + ε)) * 1 *
                (2 * diffConstC ε * x / (1 + u + r) ^ (1 + ε)) / r ^ 2 := by gcongr
          _ = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 /
                (r * ((1 + u + r) ^ (1 + ε) * (1 + u + r) ^ (1 + ε))) := by
              field_simp [hr.ne']; ring
          _ = 16 * Real.pi * diffConstC ε ^ 2 * x ^ 2 / (r * (1 + u + r) ^ (2 + 2 * ε)) := by
              rw [hp]
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_23)
    have ht4 : 16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 ≤
        16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 / (1 + u) ^ (2 * ε + 2) := by
      have hΔ4 : (h u r - radialAvg (h u) r) ^ 4 ≤
          (diffConstC ε * x * r / (1 + u + r) ^ (1 + ε)) ^ 4 := by
        calc (h u r - radialAvg (h u) r) ^ 4
            = ((h u r - radialAvg (h u) r) ^ 2) ^ 2 := by ring
          _ = (|h u r - radialAvg (h u) r| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |h u r - radialAvg (h u) r| ^ 4 := by ring
          _ ≤ (diffConstC ε * x * r / (1 + u + r) ^ (1 + ε)) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) hΔ 4
      have h1 : 16 * Real.pi ^ 2 * (h u r - radialAvg (h u) r) ^ 4 * metricG h u r / r ^ 3 ≤
          16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * r / (1 + u + r) ^ (4 + 4 * ε) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hΔ4
          (by positivity)) hg_le hg_nn (by positivity)) (pow_pos hr 3).le).trans_eq ?_
        have hp : ((1 + u + r) ^ (1 + ε)) ^ 4 = (1 + u + r) ^ (4 + 4 * ε) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hur.le]; congr 1; push_cast; ring
        rw [mul_one, div_pow, hp]; field_simp [hr.ne']
      refine h1.trans ?_; rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hur _) hden_pos]
      have hpow_ge : r * (1 + u) ^ (2 * ε + 2) ≤ (1 + u + r) ^ (4 + 4 * ε) := by
        have h2 : (1 + u) ^ (2 * ε + 2) ≤ (1 + u + r) ^ (3 + 4 * ε) :=
          (Real.rpow_le_rpow_of_exponent_le h1_le_u (by linarith)).trans
            (Real.rpow_le_rpow hu1.le hu_le_ur (by positivity))
        calc r * (1 + u) ^ (2 * ε + 2)
            ≤ (1 + u + r) * (1 + u + r) ^ (3 + 4 * ε) := by gcongr; linarith
          _ = (1 + u + r) ^ (1 : ℝ) * (1 + u + r) ^ (3 + 4 * ε) := by rw [Real.rpow_one]
          _ = (1 + u + r) ^ (4 + 4 * ε) := by
              rw [← Real.rpow_add hur]; congr 1; ring
      calc 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * r * (1 + u) ^ (2 * ε + 2)
          = 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * (r * (1 + u) ^ (2 * ε + 2)) := by ring
        _ ≤ 16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4 * (1 + u + r) ^ (4 + 4 * ε) := by gcongr
    exact (htri.trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans_eq
      (by dsimp [K3]; ring)

/-! ### Uniform `u`-derivative bound and equicontinuity of `{h_n}` -/

/-- Time-derivative estimate for each linearized step `h_{n+1}` (`line 691`):
`|∂_u h_{n+1}(u, r)| ≤ (x + c * c₁ * x³) / 2` whenever `‖h_n‖_X ≤ x` and `‖h_{n+1}‖_X ≤ x`. -/
theorem abs_derivWithin_linearizedStep_u_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hhn1 : InSpaceX ε hn1)
    (hxn : xNorm ε hn ≤ x) (hxn1 : xNorm ε hn1 ≤ x)
    (hstep : IsLinearizedStep h₀ hn hn1) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |derivWithin (fun u' ↦ hn1 u' r) (Ici 0) u| ≤
      (x + diffConstC ε * diffConstC1 ε * x ^ 3) / 2 := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hpde := ((isLinearizedStep_iff _ _ _).mp hstep).2.2 u hu r hr
  rw [incomingDeriv_def] at hpde
  have hdu : derivWithin (fun u' ↦ hn1 u' r) (Ici 0) u =
      (metricQ hn u r / 2) * derivWithin (hn1 u) (Ici 0) r +
        (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
          (hn1 u r - radialAvg (hn u) r) := by linarith
  have hq_nn : 0 ≤ metricQ hn u r :=
    (estK_pos ε (xNorm ε hn)).le.trans (metricQ_ge_estK hε₀ hε₁ hhn hu hr)
  have hq_le1 : metricQ hn u r ≤ 1 :=
    (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu) hr).trans
      (metricG_le_one hn u hr)
  have ht1 : |(metricQ hn u r / 2) * derivWithin (hn1 u) (Ici 0) r| ≤ x / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hdr : |derivWithin (hn1 u) (Ici 0) r| ≤ x :=
      (abs_derivWithin_le_of_inSpaceX hhn1 hu hr).trans <|
        (div_le_div_of_nonneg_right hxn1 (Real.rpow_nonneg (by linarith) _)).trans
          (div_le_self hx0 (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + u + r)
            (by linarith : (0 : ℝ) ≤ 1 + ε)))
    exact (mul_le_mul (div_le_div_of_nonneg_right hq_le1 zero_le_two) hdr (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  have hdiv : |divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2| ≤
      diffConstC1 ε * x ^ 2 / 2 := by
    have hnn := sub_nonneg.mpr
      (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu) hr)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [divRadius_zero, zero_div, abs_zero]; positivity
    · rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_div,
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hr_pos, abs_of_nonneg hnn]
      have hgq := metricG_sub_metricQ_le hε₀ hε₁ hhn hu hr
      rw [← diffConstC1_eq_estC1] at hgq
      have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
      have h1 : metricG hn u r - metricQ hn u r ≤ diffConstC1 ε * x ^ 2 * r :=
        hgq.trans ((div_le_self (by positivity)
          (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + u) (by positivity))).trans (by gcongr))
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hr_pos.le)
        zero_le_two).trans_eq (by field_simp [hr_pos.ne'])
  have hdiff : |hn1 u r - radialAvg (hn u) r| ≤ diffConstC ε * x := by
    have hur1 : 1 ≤ (1 + u + r) ^ ε := Real.one_le_rpow (by linarith) hε₀.le
    have h1 : |hn1 u r| ≤ x / (1 - ε) :=
      ((abs_apply_le_of_inSpaceX hhn1 hu hr).trans <|
        (div_le_self (xNorm_nonneg ε hn1) hur1).trans hxn1).trans
        (le_div_self hx0 h1e (by linarith))
    have h2 : |radialAvg (hn u) r| ≤ x / (1 - ε) :=
      (abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hhn hu hr).trans <|
        (div_le_div_of_nonneg_right hxn (by positivity)).trans <|
        div_le_div_of_nonneg_left hx0 h1e (le_mul_of_one_le_right h1e.le hur1)
    have h2c : 2 / (1 - ε) ≤ diffConstC ε := by
      rw [diffConstC_def, div_le_div_iff₀ h1e (mul_pos hε₀ h1e)]
      nlinarith [mul_le_mul_of_nonneg_right hε₁.le h1e.le]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    exact (by ring : x / (1 - ε) + x / (1 - ε) = (2 / (1 - ε)) * x).le.trans (by gcongr)
  have ht2 : |(divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
      (hn1 u r - radialAvg (hn u) r)| ≤ diffConstC ε * diffConstC1 ε * x ^ 3 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hdiv hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hdu]; exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- Global uniform Lipschitz bound on `linearizedIterSeq h₀` on `[0, ∞) × [0, ∞)` (first half of
`Lemma 3.2`). -/
theorem lipschitz_linearizedIterSeq {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    let L := max x ((x + diffConstC ε * diffConstC1 ε * x ^ 3) / 2)
    0 ≤ L ∧ ∀ n : ℕ, ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), ∀ q ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
      |linearizedIterSeq h₀ n p.1 p.2 - linearizedIterSeq h₀ n q.1 q.2| ≤
        L * (|p.1 - q.1| + |p.2 - q.2|) := by
  intro L
  have hL0 : 0 ≤ L := hx.1.le.trans (le_max_left _ _)
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hseq := isLinearizedSeq_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  refine ⟨hL0, fun n p hp q hq ↦ ?_⟩
  have hpu := partialUR_hasDerivWithinAt_and_continuousOn (hX n).1.1
  have hdr_bd : ∀ u ≥ 0, ∀ r ≥ 0, |derivWithin (linearizedIterSeq h₀ n u) (Ici 0) r| ≤ L := by
    intro u hu r hr
    have h1 : |derivWithin (linearizedIterSeq h₀ n u) (Ici 0) r| ≤ x :=
      (abs_derivWithin_le_of_inSpaceX (hX n).1 hu hr).trans <|
        (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith) (by linarith))).trans
          (hX n).2
    exact h1.trans (le_max_left _ _)
  have hdu_bd : ∀ u ≥ 0, ∀ r ≥ 0,
      |derivWithin (fun u' ↦ linearizedIterSeq h₀ n u' r) (Ici 0) u| ≤ L := by
    intro u hu r hr
    cases n with
    | zero =>
      have hderiv_u : derivWithin (fun u' ↦ h₀ (u' + r)) (Ici 0) u =
          derivWithin h₀ (Ici 0) (u + r) := by
        have hg : HasDerivWithinAt (fun u' : ℝ ↦ u' + r) 1 (Ici 0) u := by
          simpa using ((hasDerivAt_id u).add_const r).hasDerivWithinAt
        have hf : HasDerivWithinAt h₀ (derivWithin h₀ (Ici 0) (u + r)) (Ici 0) (u + r) :=
          (hh₀.differentiableOn one_ne_zero _ (add_nonneg hu hr)).hasDerivWithinAt
        exact ((hf.comp u hg fun _ hu' ↦ add_nonneg hu' hr).congr_deriv (mul_one _)).derivWithin
          (uniqueDiffOn_Ici 0 u hu)
      have hderiv_r : derivWithin (fun r' ↦ h₀ (u + r')) (Ici 0) r =
          derivWithin h₀ (Ici 0) (u + r) := by
        have hg : HasDerivWithinAt (fun r' : ℝ ↦ u + r') 1 (Ici 0) r := by
          simpa using ((hasDerivAt_id r).const_add u).hasDerivWithinAt
        have hf : HasDerivWithinAt h₀ (derivWithin h₀ (Ici 0) (u + r)) (Ici 0) (u + r) :=
          (hh₀.differentiableOn one_ne_zero _ (add_nonneg hu hr)).hasDerivWithinAt
        exact ((hf.comp r hg fun _ hr' ↦ add_nonneg hu hr').congr_deriv (mul_one _)).derivWithin
          (uniqueDiffOn_Ici 0 r hr)
      have h0r : |derivWithin (fun r' ↦ h₀ (u + r')) (Ici 0) r| ≤ L := hdr_bd u hu r hr
      rw [hderiv_r] at h0r
      have h0u : derivWithin (fun u' ↦ linearizedIterSeq h₀ 0 u' r) (Ici 0) u =
          derivWithin h₀ (Ici 0) (u + r) := by
        simpa only [linearizedIterSeq_zero] using hderiv_u
      rwa [h0u]
    | succ n =>
      exact (abs_derivWithin_linearizedStep_u_le hε₀ hε₁ (hX n).1 (hX (n + 1)).1 (hX n).2
        (hX (n + 1)).2 (hseq.2 n) hu hr).trans (le_max_right _ _)
  have hu_mv : |linearizedIterSeq h₀ n p.1 p.2 - linearizedIterSeq h₀ n q.1 p.2| ≤
      L * |p.1 - q.1| := by
    have hsub : uIcc p.1 q.1 ⊆ Ici (0 : ℝ) := fun _ hs ↦ (le_inf hp.1 hq.1).trans hs.1
    have hf := (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u' ↦ linearizedIterSeq h₀ n u' p.2)
      (f' := fun u' ↦ derivWithin (fun t ↦ linearizedIterSeq h₀ n t p.2) (Ici 0) u')
      (fun u' hu' ↦ (hpu.1 u' (hsub hu') p.2 hp.2).mono hsub)
      (fun u' hu' ↦ by rw [Real.norm_eq_abs]; exact hdu_bd u' (hsub hu') p.2 hp.2)
      right_mem_uIcc left_mem_uIcc
    simpa [Real.norm_eq_abs] using hf
  have hr_mv : |linearizedIterSeq h₀ n q.1 p.2 - linearizedIterSeq h₀ n q.1 q.2| ≤
      L * |p.2 - q.2| := by
    have hsub : uIcc p.2 q.2 ⊆ Ici (0 : ℝ) := fun _ hs ↦ (le_inf hp.2 hq.2).trans hs.1
    have hslice := contDiffOn_slice_of_inSpaceX (hX n).1 hq.1
    have hf := (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := linearizedIterSeq h₀ n q.1)
      (f' := derivWithin (linearizedIterSeq h₀ n q.1) (Ici 0))
      (fun r' hr' ↦ ((hslice.differentiableOn one_ne_zero r' (hsub hr')).hasDerivWithinAt).mono
        hsub)
      (fun r' hr' ↦ by rw [Real.norm_eq_abs]; exact hdr_bd q.1 hq.1 r' (hsub hr'))
      right_mem_uIcc left_mem_uIcc
    simpa [Real.norm_eq_abs] using hf
  calc |linearizedIterSeq h₀ n p.1 p.2 - linearizedIterSeq h₀ n q.1 q.2|
      ≤ |linearizedIterSeq h₀ n p.1 p.2 - linearizedIterSeq h₀ n q.1 p.2| +
          |linearizedIterSeq h₀ n q.1 p.2 - linearizedIterSeq h₀ n q.1 q.2| :=
        abs_sub_le _ _ _
    _ ≤ L * |p.1 - q.1| + L * |p.2 - q.2| := add_le_add hu_mv hr_mv
    _ = L * (|p.1 - q.1| + |p.2 - q.2|) := by ring

/-- Uniform equicontinuity of `{linearizedIterSeq h₀ n}` on `[0, ∞) × [0, ∞)` (`Lemma 3.2`). -/
theorem equicontinuousOn_linearizedIterSeq {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    EquicontinuousOn (fun n (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  obtain ⟨hL0, hlip⟩ := lipschitz_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  let L := max x ((x + diffConstC ε * diffConstC1 ε * x ^ 3) / 2)
  let Lnn : ℝ≥0 := ⟨2 * L, by positivity⟩
  have hLip : ∀ n : ℕ, LipschitzOnWith Lnn
      (fun (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2) (Ici 0 ×ˢ Ici 0) := fun n ↦
    lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ by
      rw [Real.dist_eq]
      have h1 : |p.1 - q.1| ≤ dist p q := by
        simp [Prod.dist_eq, Real.dist_eq]
      have h2 : |p.2 - q.2| ≤ dist p q := by
        simp [Prod.dist_eq, Real.dist_eq]
      calc |linearizedIterSeq h₀ n p.1 p.2 - linearizedIterSeq h₀ n q.1 q.2|
          ≤ L * (|p.1 - q.1| + |p.2 - q.2|) := hlip n p hp q hq
        _ ≤ L * (dist p q + dist p q) := by gcongr
        _ = (Lnn : ℝ) * dist p q := by rw [show (Lnn : ℝ) = 2 * L from rfl]; ring
  exact (LipschitzOnWith.uniformEquicontinuousOn _ Lnn hLip).equicontinuousOn

end Papers.arxiv_2404_19493
