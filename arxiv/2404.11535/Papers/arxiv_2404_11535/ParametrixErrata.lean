module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v2),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11535.DiracParametrix

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Necessity of Uniform $L^1(\theta)$ and Local-in-Time Bounds in Section 4

This module formalizes compiling counterexamples on the integer line graph $\mathbb{Z}$ with unit
edge and vertex weights (satisfying `(G1)`, `(G2)`, and `(G3')`) demonstrating the necessity of the
strengthened hypotheses in Section 4 (`main.tex:591–628`) of `arXiv:2404.11535v2`:

- **Section 4, Definition 6 (`main.tex:591–615`)**: `IsLiteralParametrix`, `erratumDef6Kernel`,
  and `erratumDef6_counterexample` (showing that a smooth kernel satisfying every literal
  condition of Definition 6, plus uniform $L^1(\theta)$ bounds on $H(x, \cdot; s)$ and
  $L_{G,x} H(\cdot, y; s)$, can fail local integrability of $L_{G,x} H$ in Lemma 7 without a
  local $L^1(\theta)$ bound on $\partial_t H(x, \cdot; s)$).
- **Section 4, Lemma 7 (`main.tex:619–628`)**: `erratumLemma7Parametrix`, `erratumLemma7F`, and
  `erratumLemma7_counterexample` (showing that for a valid `IsParametrix`, a time-continuous
  kernel $f$ that is uniformly bounded on $V \times V$ for each fixed $t > 0$ can fail
  interval-integrability of $r \mapsto \langle H(0, \cdot; t - r), f(\cdot, 0; r) \rangle_\theta$
  without a local-in-time uniform bound on $V \times V \times (0, t_0)$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v2`), documented in
`README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. Section 4, Definition 6 (`main.tex:591–615`): Necessity of Local $L^1(\theta)$ Bound on
$\partial_t H$ -/

section Def6Counterexample

/-- Literal Definition 6 (`main.tex:591–615`) without the uniform $L^1(\theta)$ bounds
(`l1_right_bdd`, `deriv_l1_bdd`, `heatOp_l1_left_bdd`). -/
@[expose] def IsLiteralParametrix {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (k : ℕ)
    (H : V → V → ℝ → ℝ) : Prop :=
  (∀ x y : V, ContinuousOn (fun t ↦ H x y t) (Set.Ici 0)) ∧
  (∀ x y : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ H x y t) (Set.Ioi 0)) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun y ↦ H x y t)) ∧
  (∀ y : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun x ↦ H x y t)) ∧
  (∀ x y : V, H x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0) ∧
  (∀ x y : V, ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t → g t = heatOp w θ H x y t) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    InLpTheta θ 1 (fun y ↦ graphWeightLaplacian w θ (fun z ↦ H z y t) x)) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    InLpTheta θ 1 (fun y ↦ deriv (fun s ↦ H x y s) t)) ∧
  (∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
    |heatOp w θ H x y s| ≤ C * s ^ k)

/-- Smooth bump function $\psi : \mathbb{R} \to [0, 1]$ supported in $[1, 3]$ with $\psi(2) = 1$. -/
noncomputable def erratumSmoothBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u - 1) * Real.smoothTransition (3 - u)

private lemma erratumSmoothBump_nonneg (u : ℝ) : 0 ≤ erratumSmoothBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma erratumSmoothBump_le_one (u : ℝ) : erratumSmoothBump u ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (u - 1)
  have h2 := Real.smoothTransition.le_one (3 - u)
  have h0 := Real.smoothTransition.nonneg (u - 1)
  have h3 := Real.smoothTransition.nonneg (3 - u)
  dsimp only [erratumSmoothBump]
  nlinarith

private lemma erratumSmoothBump_eq_zero_of_le_one {u : ℝ} (hu : u ≤ 1) :
    erratumSmoothBump u = 0 := by
  dsimp only [erratumSmoothBump]
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), zero_mul]

private lemma erratumSmoothBump_eq_zero_of_three_le {u : ℝ} (hu : 3 ≤ u) :
    erratumSmoothBump u = 0 := by
  dsimp only [erratumSmoothBump]
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), mul_zero]

private lemma erratumSmoothBump_two : erratumSmoothBump 2 = 1 := by
  dsimp only [erratumSmoothBump]
  norm_num

private lemma contDiff_erratumSmoothBump : ContDiff ℝ (⊤ : ℕ∞) erratumSmoothBump := by
  unfold erratumSmoothBump
  fun_prop

/-- Block index $\lfloor \log_4 y \rfloor$ for $y \ge 4$. -/
def erratumDef6Block (y : ℤ) : ℕ := Nat.log 4 y.toNat

/-- Smooth counterexample kernel on $\mathbb{Z}$ with $\theta \equiv 1$:
$H(x, y; t) = \delta_{x=y} + \mathbf{1}_{x=0, y \ge 4} \, 4^{-k(y)} \psi(4^{k(y)} t)$. -/
noncomputable def erratumDef6Kernel (x y : ℤ) (t : ℝ) : ℝ :=
  diracKernel (fun _ : ℤ ↦ 1) x y t +
    if x = 0 ∧ 4 ≤ y then
      (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
        erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t)
    else 0

private lemma graphWeightLaplacian_intLine_eq (f : ℤ → ℝ) (x : ℤ) :
    graphWeightLaplacian (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (fun _ : ℤ ↦ 1) f x = 2 * f x - f (x - 1) - f (x + 1) := by
  rw [graphWeightLaplacian_real, inv_one, one_mul]
  rw [tsum_eq_sum (s := ({x - 1, x + 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega : x - 1 ≠ x + 1)]
    have hadj_sub : SimpleGraph.intLineGraph.Adj x (x - 1) :=
      (SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub x (x - 1)).mpr (Or.inr rfl)
    have hadj_add : SimpleGraph.intLineGraph.Adj x (x + 1) :=
      (SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub x (x + 1)).mpr (Or.inl rfl)
    rw [WeightedGraph.simpleGraphWeight_of_adj hadj_sub,
      WeightedGraph.simpleGraphWeight_of_adj hadj_add]
    ring
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hnadj : ¬ SimpleGraph.intLineGraph.Adj x y := by
      rw [SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub]
      tauto
    rw [WeightedGraph.simpleGraphWeight_of_not_adj hnadj, zero_mul]

private lemma erratumDef6Kernel_eq_dirac_of_not (x y : ℤ) (t : ℝ) (h : ¬(x = 0 ∧ 4 ≤ y)) :
    erratumDef6Kernel x y t = diracKernel (fun _ : ℤ ↦ 1) x y t := by
  simp [erratumDef6Kernel, h]

private lemma erratumDef6Kernel_abs_le (x y : ℤ) (t : ℝ) :
    |erratumDef6Kernel x y t| ≤ 2 := by
  dsimp only [erratumDef6Kernel]
  have h1 : |diracKernel (fun _ : ℤ ↦ 1) x y t| ≤ 1 := by
    by_cases h : x = y
    · subst h; rw [diracKernel_self, inv_one, abs_one]
    · rw [diracKernel_ne _ h, abs_zero]; norm_num
  have h2 : |if x = 0 ∧ 4 ≤ y then
      (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
        erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t) else 0| ≤ 1 := by
    split_ifs
    · rw [abs_mul, abs_of_pos (by positivity),
        abs_of_nonneg (erratumSmoothBump_nonneg _), zpow_neg, zpow_natCast]
      have ha : ((4 : ℝ) ^ erratumDef6Block y)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hb : erratumSmoothBump ((4 : ℝ) ^ erratumDef6Block y * t) ≤ 1 :=
        erratumSmoothBump_le_one _
      nlinarith [erratumSmoothBump_nonneg ((4 : ℝ) ^ erratumDef6Block y * t)]
    · norm_num
  exact (abs_add_le _ _).trans (by linarith [h1, h2])

private lemma erratumDef6Kernel_contDiff (x y : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ erratumDef6Kernel x y t) := by
  have hfun : (fun t : ℝ ↦ erratumDef6Kernel x y t) = fun t : ℝ ↦
      diracKernel (fun _ : ℤ ↦ 1) x y 0 +
        if x = 0 ∧ 4 ≤ y then
          (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
            erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t)
        else 0 := funext fun _ ↦ by dsimp only [erratumDef6Kernel]; simp only [diracKernel_def]
  rw [hfun]
  split_ifs
  · exact contDiff_const.add (contDiff_const.mul
      (contDiff_erratumSmoothBump.comp (contDiff_const.mul contDiff_id)))
  · exact contDiff_const.add contDiff_const

private lemma deriv_erratumDef6Kernel_eq (x y : ℤ) (t : ℝ) :
    deriv (fun s : ℝ ↦ erratumDef6Kernel x y s) t =
      if x = 0 ∧ 4 ≤ y then
        deriv erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t)
      else 0 := by
  have hfun : (fun s : ℝ ↦ erratumDef6Kernel x y s) = fun s : ℝ ↦
      diracKernel (fun _ : ℤ ↦ 1) x y 0 +
        if x = 0 ∧ 4 ≤ y then
          (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
            erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * s)
        else 0 := funext fun _ ↦ by dsimp only [erratumDef6Kernel]; simp only [diracKernel_def]
  rw [hfun, deriv_const_add']
  split_ifs
  · have h1 : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ (erratumDef6Block y) * s)
        ((4 : ℝ) ^ (erratumDef6Block y)) t := by
      simpa using (hasDerivAt_id' t).const_mul ((4 : ℝ) ^ (erratumDef6Block y))
    have h2 : HasDerivAt erratumSmoothBump
        (deriv erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t))
        ((4 : ℝ) ^ (erratumDef6Block y) * t) :=
      (contDiff_erratumSmoothBump.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
          erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * s))
        ((4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
          (deriv erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t) *
            (4 : ℝ) ^ (erratumDef6Block y))) t := by
      simpa [Function.comp_def] using
        (h2.comp t h1).const_mul ((4 : ℝ) ^ (-(erratumDef6Block y : ℤ)))
    rw [h3.deriv, zpow_neg, zpow_natCast]
    have hne : (4 : ℝ) ^ (erratumDef6Block y) ≠ 0 := by positivity
    field_simp
  · simp

private lemma erratumDef6Kernel_tail_zero_of_large {t : ℝ} (ht : 0 < t) (Y : ℕ)
    (hY : 3 / t < (Y : ℝ)) {y : ℤ} (hy : (4 * Y : ℤ) ≤ y) :
    4 ≤ y ∧ 3 ≤ (4 : ℝ) ^ (erratumDef6Block y) * t := by
  have h1Y : 1 ≤ Y := by
    by_contra h
    have hY0 : Y = 0 := by omega
    subst hY0; simp at hY
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) ht]
  have hy4 : 4 ≤ y := by omega
  have hlt_pow : y.toNat < 4 ^ (erratumDef6Block y + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hY_lt : Y < 4 ^ erratumDef6Block y := by
    rw [pow_succ'] at hlt_pow
    omega
  have hYr : (Y : ℝ) < (4 : ℝ) ^ (erratumDef6Block y) := by exact_mod_cast hY_lt
  exact ⟨hy4, ((div_lt_iff₀ ht).mp (hY.trans hYr)).le⟩

/-- **Counterexample to literal Definition 6 (`main.tex:591–615`) without a local
$L^1(\theta)$ bound on $\partial_t H$**: on $G = \mathbb{Z}$ with unit weights (satisfying
`(G1)`, `(G2)`, and `(G3')`), `erratumDef6Kernel` satisfies `IsLiteralParametrix` of order $0$,
uniform `l1_right_bdd`, and uniform `heatOp_l1_left_bdd`, yet
$t \mapsto \sum_{z \in \mathbb{Z}} L_{G,x} H(0, z; t)$ is not interval-integrable on $[0, 1]$. -/
theorem erratumDef6_counterexample :
    let w := WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph
    let θ : ℤ → ℝ := fun _ ↦ 1
    IsLiteralParametrix w θ 0 erratumDef6Kernel ∧
    (∀ t₀ : ℝ, 0 < t₀ → ∃ M_r : ℝ, ∀ (x : ℤ), ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun y ↦ erratumDef6Kernel x y s) ≤ M_r) ∧
    (∀ t₀ : ℝ, 0 < t₀ → ∃ M_L : ℝ, ∀ (y : ℤ), ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      InLpTheta θ 1 (fun z ↦ heatOp w θ erratumDef6Kernel z y s) ∧
        lpThetaNorm θ 1 (fun z ↦ heatOp w θ erratumDef6Kernel z y s) ≤ M_L) ∧
    ¬ IntervalIntegrable
        (fun t : ℝ ↦ ∑' z : ℤ, heatOp w θ erratumDef6Kernel 0 z t)
        MeasureTheory.volume 0 1 := by
  classical
  dsimp only
  let w := WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph
  let θ : ℤ → ℝ := fun _ ↦ 1
  have hderiv_bdd : ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ u : ℝ, |deriv erratumSmoothBump u| ≤ C_d := by
    have hc : Continuous (fun u : ℝ ↦ |deriv erratumSmoothBump u|) :=
      (contDiff_erratumSmoothBump.continuous_deriv (by simp)).abs
    obtain ⟨u₀, _, hu₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 3)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) hc.continuousOn
    refine ⟨|deriv erratumSmoothBump u₀|, abs_nonneg _, fun u ↦ ?_⟩
    by_cases h1 : u < 1
    · have hev : erratumSmoothBump =ᶠ[nhds u] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun v hv ↦
          erratumSmoothBump_eq_zero_of_le_one hv.le
      rw [hev.deriv_eq]
      simp [abs_nonneg]
    · by_cases h3 : 3 < u
      · have hev : erratumSmoothBump =ᶠ[nhds u] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds h3) fun v hv ↦
            erratumSmoothBump_eq_zero_of_three_le hv.le
        rw [hev.deriv_eq]
        simp [abs_nonneg]
      · exact hu₀ ⟨not_lt.mp h1, not_lt.mp h3⟩
  obtain ⟨C_d, hCd_nn, hCd_spec⟩ := hderiv_bdd
  have hfin_supp_y : ∀ (x : ℤ) {t : ℝ}, 0 < t → ∃ S : Finset ℤ,
      ∀ y ∉ S, erratumDef6Kernel x y t = 0 ∧
        erratumDef6Kernel (x - 1) y t = 0 ∧
        erratumDef6Kernel (x + 1) y t = 0 ∧
        deriv (fun s : ℝ ↦ erratumDef6Kernel x y s) t = 0 ∧
        graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y t) x = 0 := by
    intro x t ht
    obtain ⟨Y, hY⟩ := exists_nat_gt (3 / t)
    let lo : ℤ := min (-2) (x - 1)
    let hi : ℤ := max (4 * Y : ℤ) (x + 1)
    refine ⟨Finset.Icc lo hi, fun y hy ↦ ?_⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy
    have hy_gt : (4 * Y : ℤ) < y ∨ y < -2 := by
      rcases hy with h | h
      · exact Or.inr (h.trans_le (min_le_left _ _))
      · exact Or.inl ((le_max_left _ _).trans_lt h)
    have hx_ne : x ≠ y := by
      intro h; subst h; rcases hy with h | h <;> simp only [lo, hi] at h <;> omega
    have hxm_ne : x - 1 ≠ y := by
      intro h; rcases hy with h' | h' <;> simp only [lo, hi] at h' <;> omega
    have hxp_ne : x + 1 ≠ y := by
      intro h; rcases hy with h' | h' <;> simp only [lo, hi] at h' <;> omega
    have h_van : ∀ u : ℤ, u ≠ y → erratumDef6Kernel u y t = 0 := by
      intro u huy
      rcases hy_gt with h_hi | h_lo
      · obtain ⟨_, h3⟩ := erratumDef6Kernel_tail_zero_of_large ht Y hY h_hi.le
        dsimp only [erratumDef6Kernel]
        rw [diracKernel_ne θ huy, zero_add]
        split_ifs
        · rw [erratumSmoothBump_eq_zero_of_three_le h3, mul_zero]
        · rfl
      · rw [erratumDef6Kernel_eq_dirac_of_not u y t (fun h ↦ by omega), diracKernel_ne θ huy]
    have hux := h_van x hx_ne
    have huxm := h_van (x - 1) hxm_ne
    have huxp := h_van (x + 1) hxp_ne
    have hderiv : deriv (fun s : ℝ ↦ erratumDef6Kernel x y s) t = 0 := by
      rw [deriv_erratumDef6Kernel_eq]
      split_ifs with h0
      · rcases hy_gt with h_hi | h_lo
        · obtain ⟨_, h3⟩ := erratumDef6Kernel_tail_zero_of_large ht Y hY h_hi.le
          have hev : erratumSmoothBump =ᶠ[nhds ((4 : ℝ) ^ (erratumDef6Block y) * t)] 0 := by
            have h3_lt : 3 < (4 : ℝ) ^ (erratumDef6Block y) * t := by
              have h4Y : 1 ≤ Y := by
                by_contra h
                have hY0 : Y = 0 := by omega
                subst hY0; simp at hY
                linarith [div_pos (by norm_num : (0 : ℝ) < 3) ht]
              have hlt_pow : y.toNat < 4 ^ (erratumDef6Block y + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hY_lt : Y < 4 ^ erratumDef6Block y := by rw [pow_succ'] at hlt_pow; omega
              have hYr : (Y : ℝ) < (4 : ℝ) ^ (erratumDef6Block y) := by exact_mod_cast hY_lt
              exact (div_lt_iff₀ ht).mp (hY.trans hYr)
            exact Filter.eventually_of_mem (Ioi_mem_nhds h3_lt) fun v hv ↦
              erratumSmoothBump_eq_zero_of_three_le hv.le
          exact hev.deriv_eq.trans (by simp)
        · omega
      · rfl
    have hlap : graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y t) x = 0 := by
      rw [graphWeightLaplacian_intLine_eq, hux, huxm, huxp]
      ring
    exact ⟨hux, huxm, huxp, hderiv, hlap⟩
  have h_lap_abs : ∀ (x y : ℤ) (t : ℝ),
      |graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y t) x| ≤ 8 := by
    intro x y t
    rw [graphWeightLaplacian_intLine_eq]
    have h1 := erratumDef6Kernel_abs_le x y t
    have h2 := erratumDef6Kernel_abs_le (x - 1) y t
    have h3 := erratumDef6Kernel_abs_le (x + 1) y t
    have hsub : |2 * erratumDef6Kernel x y t - erratumDef6Kernel (x - 1) y t| ≤
        2 * |erratumDef6Kernel x y t| + |erratumDef6Kernel (x - 1) y t| := by
      simpa [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using
        abs_sub (2 * erratumDef6Kernel x y t) (erratumDef6Kernel (x - 1) y t)
    have htri := abs_sub (2 * erratumDef6Kernel x y t - erratumDef6Kernel (x - 1) y t)
      (erratumDef6Kernel (x + 1) y t)
    linarith
  have h_heatOp_abs : ∀ (x y : ℤ) (t : ℝ), |heatOp w θ erratumDef6Kernel x y t| ≤ 8 + C_d := by
    intro x y t
    rw [heatOp_def]
    refine (abs_add_le _ _).trans (add_le_add (h_lap_abs x y t) ?_)
    rw [deriv_erratumDef6Kernel_eq]
    split_ifs
    · exact hCd_spec _
    · rw [abs_zero]; exact hCd_nn
  have h_summ_tail : ∀ t : ℝ, 0 < t →
      (∑' y : ℤ, if (4 ≤ y) then
        (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
          erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t) else 0) ≤ 3 := by
    intro t ht
    let φ : ℤ → ℝ := fun y ↦ if 4 ≤ y then
      (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
        erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * t) else 0
    have hφ_nn : ∀ y : ℤ, 0 ≤ φ y := fun y ↦ by
      dsimp only [φ]
      split_ifs
      · exact mul_nonneg (by positivity) (erratumSmoothBump_nonneg _)
      · exact le_rfl
    by_cases hex : ∃ y : ℤ, φ y ≠ 0
    · obtain ⟨y₀, hy₀⟩ := hex
      have hy₀_4 : 4 ≤ y₀ := by
        by_contra h
        exact hy₀ (by simp [φ, h])
      let k₀ : ℕ := erratumDef6Block y₀
      have harg_range : 1 < (4 : ℝ) ^ k₀ * t ∧ (4 : ℝ) ^ k₀ * t < 3 := by
        have hnz : erratumSmoothBump ((4 : ℝ) ^ k₀ * t) ≠ 0 := by
          intro hz
          apply hy₀
          simp [φ, hy₀_4, k₀, hz]
        constructor
        · by_contra hle
          push Not at hle
          exact hnz (erratumSmoothBump_eq_zero_of_le_one hle)
        · by_contra hge
          push Not at hge
          exact hnz (erratumSmoothBump_eq_zero_of_three_le hge)
      let S₀ : Finset ℤ := Finset.Ico ((4 : ℤ) ^ k₀) ((4 : ℤ) ^ (k₀ + 1))
      have h_zero_outside : ∀ y ∉ S₀, φ y = 0 := by
        intro y hy
        dsimp only [φ]
        split_ifs with hy4
        · have hk_ne : erratumDef6Block y ≠ k₀ := by
            intro hkeq
            apply hy
            simp only [S₀, Finset.mem_Ico]
            have h1 : 4 ^ erratumDef6Block y ≤ y.toNat :=
              Nat.pow_log_le_self 4 (by omega)
            have h2 : y.toNat < 4 ^ (erratumDef6Block y + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            rw [hkeq] at h1 h2
            have hy_toNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
            have h4k_eq : ((4 ^ k₀ : ℕ) : ℤ) = (4 : ℤ) ^ k₀ := by push_cast; rfl
            have h4k1_eq : ((4 ^ (k₀ + 1) : ℕ) : ℤ) = (4 : ℤ) ^ (k₀ + 1) := by push_cast; rfl
            rw [← h4k_eq, ← h4k1_eq, ← hy_toNat]
            exact ⟨Int.ofNat_le.mpr h1, Int.ofNat_lt.mpr h2⟩
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hle : (4 : ℝ) ^ (erratumDef6Block y) * t ≤ 1 := by
              have h4le : (4 : ℝ) ^ (erratumDef6Block y) * 4 ≤ (4 : ℝ) ^ k₀ := by
                have hnat : 4 ^ (erratumDef6Block y) * 4 ≤ 4 ^ k₀ := by
                  rw [← pow_succ]
                  exact Nat.pow_le_pow_right (by norm_num) hlt
                exact_mod_cast hnat
              nlinarith [harg_range.2]
            rw [erratumSmoothBump_eq_zero_of_le_one hle, mul_zero]
          · have hge : 3 ≤ (4 : ℝ) ^ (erratumDef6Block y) * t := by
              have h4ge : (4 : ℝ) ^ k₀ * 4 ≤ (4 : ℝ) ^ (erratumDef6Block y) := by
                have hnat : 4 ^ k₀ * 4 ≤ 4 ^ (erratumDef6Block y) := by
                  rw [← pow_succ]
                  exact Nat.pow_le_pow_right (by norm_num) hgt
                exact_mod_cast hnat
              nlinarith [harg_range.1]
            rw [erratumSmoothBump_eq_zero_of_three_le hge, mul_zero]
        · rfl
      rw [tsum_eq_sum h_zero_outside]
      have hle_term : ∀ y ∈ S₀, φ y ≤ (4 : ℝ) ^ (-(k₀ : ℤ)) := fun y hy ↦ by
        simp only [S₀, Finset.mem_Ico] at hy
        have h4k_pos : (1 : ℤ) ≤ (4 : ℤ) ^ k₀ := by
          exact_mod_cast Nat.one_le_pow k₀ 4 (by norm_num)
        have hy4 : 4 ≤ y := by
          have hy_nn : 0 ≤ y := by linarith [hy.1]
          have h4k_eq : ((4 ^ k₀ : ℕ) : ℤ) = (4 : ℤ) ^ k₀ := by push_cast; rfl
          have hk1 : 1 ≤ k₀ := by
            dsimp only [k₀, erratumDef6Block]
            exact Nat.le_log_of_pow_le (by norm_num) (by omega)
          have h41 : (4 : ℤ) ^ 1 ≤ (4 : ℤ) ^ k₀ := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk1
          omega
        have hk_eq : erratumDef6Block y = k₀ := by
          dsimp only [erratumDef6Block]
          have hy_toNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
          have h4k_eq : ((4 ^ k₀ : ℕ) : ℤ) = (4 : ℤ) ^ k₀ := by push_cast; rfl
          have h4k1_eq : ((4 ^ (k₀ + 1) : ℕ) : ℤ) = (4 : ℤ) ^ (k₀ + 1) := by push_cast; rfl
          have hlo : 4 ^ k₀ ≤ y.toNat := Int.ofNat_le.mp (by rw [hy_toNat, h4k_eq]; exact hy.1)
          have hhi : y.toNat < 4 ^ (k₀ + 1) :=
            Int.ofNat_lt.mp (by rw [hy_toNat, h4k1_eq]; exact hy.2)
          exact le_antisymm
            (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi))
            (Nat.le_log_of_pow_le (by norm_num) hlo)
        dsimp only [φ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy4 h), hk_eq]
        exact mul_le_of_le_one_right (by positivity) (erratumSmoothBump_le_one _)
      refine (Finset.sum_le_sum hle_term).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico]
      have hsub : (4 : ℤ) ^ (k₀ + 1) - (4 : ℤ) ^ k₀ = ((3 * 4 ^ k₀ : ℕ) : ℤ) := by
        rw [pow_succ']
        push_cast
        ring
      rw [hsub, Int.toNat_natCast]
      push_cast
      rw [zpow_neg, zpow_natCast]
      have hne : (4 : ℝ) ^ k₀ ≠ 0 := by positivity
      calc (3 : ℝ) * (4 : ℝ) ^ k₀ * ((4 : ℝ) ^ k₀)⁻¹
          = 3 * ((4 : ℝ) ^ k₀ * ((4 : ℝ) ^ k₀)⁻¹) := by ring
        _ = 3 := by rw [mul_inv_cancel₀ hne, mul_one]
    · push Not at hex
      simp only [φ] at hex
      simp_rw [hex]
      norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y; exact (erratumDef6Kernel_contDiff x y).continuous.continuousOn
    · intro x y; exact (erratumDef6Kernel_contDiff x y).contDiffOn
    · intro x t ht
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      obtain ⟨S, hS⟩ := hfin_supp_y x ht
      refine summable_of_ne_finset_zero (s := S) fun y hy ↦ ?_
      rw [(hS y hy).1, norm_zero, zero_mul]
    · intro y t _
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      refine summable_of_ne_finset_zero (s := {0, y}) fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [erratumDef6Kernel_eq_dirac_of_not x y t (fun h ↦ hx.1 h.1),
        diracKernel_ne θ hx.2, norm_zero, zero_mul]
    · intro x y
      dsimp only [erratumDef6Kernel]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_right (by omega), add_zero, diracKernel_self, ite_eq_left rfl]
      · rw [ite_eq_right hxy]
        split_ifs
        · rw [mul_zero, erratumSmoothBump_eq_zero_of_le_one zero_le_one, mul_zero, add_zero,
            diracKernel_ne _ hxy]
        · rw [add_zero, diracKernel_ne _ hxy]
    · intro x y
      refine ⟨fun t ↦ heatOp w θ erratumDef6Kernel x y t, ?_, fun _ _ ↦ rfl⟩
      have hc_lap : Continuous (fun t : ℝ ↦
          graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y t) x) := by
        have h_rw : (fun t : ℝ ↦
            graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y t) x) =
            fun t : ℝ ↦ 2 * erratumDef6Kernel x y t -
              erratumDef6Kernel (x - 1) y t - erratumDef6Kernel (x + 1) y t :=
          funext fun t ↦ graphWeightLaplacian_intLine_eq _ x
        rw [h_rw]
        exact ((erratumDef6Kernel_contDiff x y).continuous.const_mul 2).sub
          (erratumDef6Kernel_contDiff (x - 1) y).continuous |>.sub
          (erratumDef6Kernel_contDiff (x + 1) y).continuous
      have hc_der : Continuous (fun t : ℝ ↦ deriv (fun s ↦ erratumDef6Kernel x y s) t) := by
        simp_rw [deriv_erratumDef6Kernel_eq]
        split_ifs
        · exact (contDiff_erratumSmoothBump.continuous_deriv (by simp)).comp
            (continuous_const.mul continuous_id)
        · exact continuous_const
      simp_rw [heatOp_def]
      exact (hc_lap.add hc_der).continuousOn
    · intro x t ht
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      obtain ⟨S, hS⟩ := hfin_supp_y x ht
      refine summable_of_ne_finset_zero (s := S) fun y hy ↦ ?_
      rw [(hS y hy).2.2.2.2, norm_zero, zero_mul]
    · intro x t ht
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      obtain ⟨S, hS⟩ := hfin_supp_y x ht
      refine summable_of_ne_finset_zero (s := S) fun y hy ↦ ?_
      rw [(hS y hy).2.2.2.1, norm_zero, zero_mul]
    · intro _ _
      exact ⟨8 + C_d, fun x y s _ ↦ by simpa using h_heatOp_abs x y s⟩
  · intro _ _
    refine ⟨4, fun x s hs ↦ ?_⟩
    rw [lpThetaNorm_one_eq_tsum (fun _ ↦ zero_le_one)]
    obtain ⟨S, hS⟩ := hfin_supp_y x hs.1
    have hsumm : Summable (fun y : ℤ ↦ ‖erratumDef6Kernel x y s‖ * θ y) :=
      summable_of_ne_finset_zero (s := S) fun y hy ↦ by rw [(hS y hy).1, norm_zero, zero_mul]
    obtain ⟨S₀, hS₀⟩ := hfin_supp_y 0 hs.1
    have htail_summ : Summable (fun y : ℤ ↦ if 4 ≤ y then
        (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
          erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * s) else 0) := by
      refine summable_of_ne_finset_zero (s := S₀) fun y hy ↦ ?_
      split_ifs with hy4
      · have h0y : (0 : ℤ) ≠ y := by omega
        have hk0 := (hS₀ y hy).1
        dsimp only [erratumDef6Kernel] at hk0
        rw [diracKernel_ne θ h0y, zero_add] at hk0
        simpa [hy4] using hk0
      · rfl
    have h_dirac_summ : Summable (fun y : ℤ ↦ if x = y then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {x}) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.notMem_singleton.mp hy)
    have hle_pt : ∀ y : ℤ, ‖erratumDef6Kernel x y s‖ * θ y ≤
        (if x = y then (1 : ℝ) else 0) +
          (if 4 ≤ y then (4 : ℝ) ^ (-(erratumDef6Block y : ℤ)) *
            erratumSmoothBump ((4 : ℝ) ^ (erratumDef6Block y) * s) else 0) := fun y ↦ by
      dsimp only [θ]
      rw [mul_one, Real.norm_eq_abs]
      dsimp only [erratumDef6Kernel]
      rw [diracKernel_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> norm_num
      · split_ifs with hxy hy4
        · rw [abs_of_nonneg (mul_nonneg (by positivity) (erratumSmoothBump_nonneg _))]
        · exfalso; exact hy4 hxy.2
        · rw [abs_zero]
          exact mul_nonneg (by positivity) (erratumSmoothBump_nonneg _)
        · rw [abs_zero]
    refine (hsumm.tsum_le_tsum hle_pt (h_dirac_summ.add htail_summ)).trans ?_
    rw [h_dirac_summ.tsum_add htail_summ, tsum_ite_eq']
    linarith [h_summ_tail s hs.1]
  · intro _ _
    refine ⟨6 * (8 + C_d), fun y s hs ↦ ?_⟩
    let S₁ : Finset ℤ := {y - 1, y, y + 1, -1, 0, 1}
    have h_zero_out : ∀ z ∉ S₁, heatOp w θ erratumDef6Kernel z y s = 0 := by
      intro z hz
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hyz : z ≠ y := hz.2.1
      have hyzm : z - 1 ≠ y := fun h ↦ hz.2.2.1 (by omega)
      have hyzp : z + 1 ≠ y := fun h ↦ hz.1 (by omega)
      have hz0 : z ≠ 0 := hz.2.2.2.2.1
      have hzm0 : z - 1 ≠ 0 := fun h ↦ hz.2.2.2.2.2 (by omega)
      have hzp0 : z + 1 ≠ 0 := fun h ↦ hz.2.2.2.1 (by omega)
      have hlap_z : graphWeightLaplacian w θ (fun u ↦ erratumDef6Kernel u y s) z = 0 := by
        rw [graphWeightLaplacian_intLine_eq,
          erratumDef6Kernel_eq_dirac_of_not z y s (fun h ↦ hz0 h.1),
          erratumDef6Kernel_eq_dirac_of_not (z - 1) y s (fun h ↦ hzm0 h.1),
          erratumDef6Kernel_eq_dirac_of_not (z + 1) y s (fun h ↦ hzp0 h.1),
          diracKernel_ne θ hyz, diracKernel_ne θ hyzm, diracKernel_ne θ hyzp]
        ring
      have hder_z : deriv (fun τ : ℝ ↦ erratumDef6Kernel z y τ) s = 0 := by
        rw [deriv_erratumDef6Kernel_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hz0)]
      rw [heatOp_def, hlap_z, hder_z, zero_add]
    have hsumm : Summable (fun z : ℤ ↦ ‖heatOp w θ erratumDef6Kernel z y s‖ * θ z) := by
      refine summable_of_ne_finset_zero (s := S₁) fun z hz ↦ ?_
      rw [h_zero_out z hz, norm_zero, zero_mul]
    refine ⟨(inLpTheta_one_iff (fun _ ↦ zero_le_one) _).mpr hsumm, ?_⟩
    rw [lpThetaNorm_one_eq_tsum (fun _ ↦ zero_le_one),
      (tsum_eq_sum (s := S₁) fun z hz ↦ by rw [h_zero_out z hz, norm_zero, zero_mul])]
    have hle_sum : ∑ z ∈ S₁, ‖heatOp w θ erratumDef6Kernel z y s‖ * θ z ≤
        ∑ _z ∈ S₁, (8 + C_d) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      dsimp only [θ]
      rw [mul_one, Real.norm_eq_abs]
      exact h_heatOp_abs z y s
    refine hle_sum.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : S₁.card ≤ 6 := by
      dsimp only [S₁]
      linarith [Finset.card_insert_le (y - 1) {y, y + 1, -1, 0, 1},
        Finset.card_insert_le y {y + 1, -1, 0, 1},
        Finset.card_insert_le (y + 1) {-1, 0, 1},
        Finset.card_insert_le (-1 : ℤ) {0, 1},
        Finset.card_insert_le (0 : ℤ) {1},
        (by decide : ({1} : Finset ℤ).card = 1)]
    have hcard_r : (S₁.card : ℝ) ≤ 6 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcard_r (by linarith)
  · intro h_int
    let F_sum : ℝ → ℝ := fun t ↦ ∑' z : ℤ, heatOp w θ erratumDef6Kernel 0 z t
    have h_int_abs : MeasureTheory.IntegrableOn (fun t ↦ |F_sum t|) (Set.Ioc 0 1)
        MeasureTheory.volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h_int).abs
    let C_abs : ℝ := ∫ t in (0 : ℝ)..1, |F_sum t|
    let a : ℕ → ℝ := fun k ↦ (4 : ℝ) ^ (-(k : ℤ))
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp only [a]; positivity
    have h_block_lower : ∀ k : ℕ, 1 ≤ k →
        3 ≤ ∫ t in (a k)..(2 * a k), |F_sum t| := by
      intro k hk
      let B_k : Finset ℤ := Finset.Ico ((4 : ℤ) ^ k) ((4 : ℤ) ^ (k + 1))
      have hB_card : B_k.card = 3 * 4 ^ k := by
        dsimp only [B_k]
        rw [Int.card_Ico]
        have hsub : (4 : ℤ) ^ (k + 1) - (4 : ℤ) ^ k = ((3 * 4 ^ k : ℕ) : ℤ) := by
          rw [pow_succ']
          push_cast
          ring
        rw [hsub, Int.toNat_natCast]
      have hB_ge4 : ∀ z ∈ B_k, 4 ≤ z ∧ erratumDef6Block z = k := by
        intro z hz
        simp only [B_k, Finset.mem_Ico] at hz
        have hk1 : (4 : ℤ) ^ 1 ≤ (4 : ℤ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
        have hz4 : 4 ≤ z := by linarith [hz.1, hk1]
        have hz_toNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
        have h4k_eq : ((4 ^ k : ℕ) : ℤ) = (4 : ℤ) ^ k := by push_cast; rfl
        have h4k1_eq : ((4 ^ (k + 1) : ℕ) : ℤ) = (4 : ℤ) ^ (k + 1) := by push_cast; rfl
        have hlo : 4 ^ k ≤ z.toNat := Int.ofNat_le.mp (by rw [hz_toNat, h4k_eq]; exact hz.1)
        have hhi : z.toNat < 4 ^ (k + 1) := Int.ofNat_lt.mp (by rw [hz_toNat, h4k1_eq]; exact hz.2)
        refine ⟨hz4, le_antisymm
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi))
          (Nat.le_log_of_pow_le (by norm_num) hlo)⟩
      let g_k : ℝ → ℝ := fun t ↦ ∑ z ∈ B_k,
        (2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) +
          deriv erratumSmoothBump ((4 : ℝ) ^ k * t))
      have hg_eq : ∀ t ∈ Set.Ioo (a k) (2 * a k), F_sum t = g_k t := by
        intro t ht
        let S_k : Finset ℤ := {-1, 0, 1} ∪ B_k
        have hdisj : Disjoint ({-1, 0, 1} : Finset ℤ) B_k := by
          rw [Finset.disjoint_left]
          intro z hz hzB
          have hz4 := (hB_ge4 z hzB).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          omega
        have h_zero_out : ∀ z ∉ S_k, heatOp w θ erratumDef6Kernel 0 z t = 0 := by
          intro z hz
          simp only [S_k, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hz_ne0 : z ≠ 0 := hz.1.2.1
          have hz_ne_m1 : z ≠ -1 := hz.1.1
          have hz_ne_1 : z ≠ 1 := hz.1.2.2
          have hz_not_B : z ∉ B_k := hz.2
          by_cases hz4 : 4 ≤ z
          · let j := erratumDef6Block z
            have hj_ne : j ≠ k := by
              intro hj
              apply hz_not_B
              simp only [B_k, Finset.mem_Ico]
              have h1 : 4 ^ j ≤ z.toNat := Nat.pow_log_le_self 4 (by omega)
              have h2 : z.toNat < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
              rw [hj] at h1 h2
              have hz_toNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
              have h4k_eq : ((4 ^ k : ℕ) : ℤ) = (4 : ℤ) ^ k := by push_cast; rfl
              have h4k1_eq : ((4 ^ (k + 1) : ℕ) : ℤ) = (4 : ℤ) ^ (k + 1) := by push_cast; rfl
              rw [← hz_toNat, ← h4k_eq, ← h4k1_eq]
              exact ⟨Int.ofNat_le.mpr h1, Int.ofNat_lt.mpr h2⟩
            have ha_mul : (4 : ℝ) ^ k * a k = 1 := by
              dsimp only [a]; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
            have h_ev_bump : erratumSmoothBump =ᶠ[nhds ((4 : ℝ) ^ j * t)] 0 := by
              rcases lt_or_gt_of_ne hj_ne with hlt | hgt
              · have h_arg_lt : (4 : ℝ) ^ j * t < 1 := by
                  have h4le : (4 : ℝ) ^ j * 4 ≤ (4 : ℝ) ^ k := by
                    have hnat : 4 ^ j * 4 ≤ 4 ^ k := by
                      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
                    exact_mod_cast hnat
                  have ht_pos : 0 < t := (ha_pos k).trans ht.1
                  have ht_bound : (4 : ℝ) ^ k * t < 2 := by
                    calc (4 : ℝ) ^ k * t < (4 : ℝ) ^ k * (2 * a k) :=
                          mul_lt_mul_of_pos_left ht.2 (by positivity)
                      _ = 2 := by linear_combination 2 * ha_mul
                  have hmul : (4 : ℝ) ^ j * 4 * t ≤ (4 : ℝ) ^ k * t :=
                    mul_le_mul_of_nonneg_right h4le ht_pos.le
                  linarith
                exact Filter.eventually_of_mem (Iio_mem_nhds h_arg_lt) fun v hv ↦
                  erratumSmoothBump_eq_zero_of_le_one hv.le
              · have h_arg_gt : 3 < (4 : ℝ) ^ j * t := by
                  have h4ge : (4 : ℝ) ^ k * 4 ≤ (4 : ℝ) ^ j := by
                    have hnat : 4 ^ k * 4 ≤ 4 ^ j := by
                      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
                    exact_mod_cast hnat
                  have ht_pos : 0 < t := (ha_pos k).trans ht.1
                  have ht_bound : 1 < (4 : ℝ) ^ k * t := by
                    calc (1 : ℝ) = (4 : ℝ) ^ k * a k := ha_mul.symm
                      _ < (4 : ℝ) ^ k * t := mul_lt_mul_of_pos_left ht.1 (by positivity)
                  have hmul : (4 : ℝ) ^ k * 4 * t ≤ (4 : ℝ) ^ j * t :=
                    mul_le_mul_of_nonneg_right h4ge ht_pos.le
                  linarith
                exact Filter.eventually_of_mem (Ioi_mem_nhds h_arg_gt) fun v hv ↦
                  erratumSmoothBump_eq_zero_of_three_le hv.le
            have h_bump0 : erratumSmoothBump ((4 : ℝ) ^ j * t) = 0 := h_ev_bump.eq_of_nhds
            have h_dbump0 : deriv erratumSmoothBump ((4 : ℝ) ^ j * t) = 0 :=
              h_ev_bump.deriv_eq.trans (by simp)
            have h0z : erratumDef6Kernel 0 z t = 0 := by
              dsimp only [erratumDef6Kernel]
              rw [diracKernel_ne θ hz_ne0.symm, zero_add]
              split_ifs
              · simp [j, h_bump0]
              · rfl
            have hm1z : erratumDef6Kernel (-1) z t = 0 := by
              rw [erratumDef6Kernel_eq_dirac_of_not (-1) z t (by omega),
                diracKernel_ne θ (by omega)]
            have hp1z : erratumDef6Kernel 1 z t = 0 := by
              rw [erratumDef6Kernel_eq_dirac_of_not 1 z t (by omega),
                diracKernel_ne θ (by omega)]
            have hder0 : deriv (fun τ ↦ erratumDef6Kernel 0 z τ) t = 0 := by
              rw [deriv_erratumDef6Kernel_eq]
              split_ifs
              · exact h_dbump0
              · rfl
            rw [heatOp_def, graphWeightLaplacian_intLine_eq]
            simp only [zero_sub, zero_add]
            rw [h0z, hm1z, hp1z, hder0]
            ring
          · have h_dir : ∀ u : ℤ, erratumDef6Kernel u z t = diracKernel θ u z t := fun u ↦
              erratumDef6Kernel_eq_dirac_of_not u z t (fun h ↦ hz4 h.2)
            rw [heatOp_def, graphWeightLaplacian_intLine_eq]
            simp only [zero_sub, zero_add]
            rw [h_dir 0, h_dir (-1), h_dir 1,
              diracKernel_ne θ hz_ne0.symm, diracKernel_ne θ (by omega),
              diracKernel_ne θ (by omega), deriv_erratumDef6Kernel_eq,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hz4)]
            ring
        dsimp only [F_sum, g_k]
        rw [tsum_eq_sum h_zero_out, Finset.sum_union hdisj]
        have h_near_sum :
            (∑ z ∈ ({-1, 0, 1} : Finset ℤ), heatOp w θ erratumDef6Kernel 0 z t) = 0 := by
          have h_dir : ∀ z ∈ ({-1, 0, 1} : Finset ℤ), ∀ u : ℤ,
              erratumDef6Kernel u z t = diracKernel θ u z t := fun z hz u ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            exact erratumDef6Kernel_eq_dirac_of_not u z t fun h ↦ by
              rcases hz with rfl | rfl | rfl <;> omega
          have h_der : ∀ z ∈ ({-1, 0, 1} : Finset ℤ),
              deriv (fun τ ↦ erratumDef6Kernel 0 z τ) t = 0 := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [deriv_erratumDef6Kernel_eq, ite_eq_right_iff.mpr (fun h ↦ by
              rcases hz with rfl | rfl | rfl <;> omega)]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          rw [heatOp_def, graphWeightLaplacian_intLine_eq]
          simp only [zero_sub, zero_add]
          rw [h_dir (-1) (by simp) 0, h_dir (-1) (by simp) (-1), h_dir (-1) (by simp) 1,
            h_der (-1) (by simp)]
          rw [heatOp_def, graphWeightLaplacian_intLine_eq]
          simp only [zero_sub, zero_add]
          rw [h_dir 0 (by simp) 0, h_dir 0 (by simp) (-1), h_dir 0 (by simp) 1,
            h_der 0 (by simp)]
          rw [heatOp_def, graphWeightLaplacian_intLine_eq]
          simp only [zero_sub, zero_add]
          rw [h_dir 1 (by simp) 0, h_dir 1 (by simp) (-1), h_dir 1 (by simp) 1,
            h_der 1 (by simp)]
          norm_num [diracKernel_def, θ]
        rw [h_near_sum, zero_add]
        refine Finset.sum_congr rfl fun z hzB ↦ ?_
        obtain ⟨hz4, hblk⟩ := hB_ge4 z hzB
        rw [heatOp_def, graphWeightLaplacian_intLine_eq]
        simp only [zero_sub, zero_add]
        rw [erratumDef6Kernel_eq_dirac_of_not (-1) z t (by omega),
          erratumDef6Kernel_eq_dirac_of_not 1 z t (by omega),
          diracKernel_ne θ (by omega), diracKernel_ne θ (by omega)]
        have h0z_eq : erratumDef6Kernel 0 z t =
            (4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t) := by
          dsimp only [erratumDef6Kernel]
          rw [diracKernel_ne θ (by omega), zero_add,
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hz4⟩ h), hblk]
        rw [h0z_eq, deriv_erratumDef6Kernel_eq,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hz4⟩ h), hblk]
        ring
      have hg_const : g_k = fun t : ℝ ↦ (B_k.card : ℝ) *
          (2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) +
            deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) := funext fun t ↦ by
        dsimp only [g_k]
        rw [Finset.sum_const, nsmul_eq_mul]
      have hg_term_cont : Continuous (fun t : ℝ ↦
          2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) +
            deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) := by
        refine Continuous.add ?_ ?_
        · exact (contDiff_erratumSmoothBump.continuous.comp
            (continuous_const.mul continuous_id)).const_mul _ |>.const_mul 2
        · exact (contDiff_erratumSmoothBump.continuous_deriv (by simp)).comp
            (continuous_const.mul continuous_id)
      have hg_cont : Continuous g_k := by
        rw [hg_const]
        exact continuous_const.mul hg_term_cont
      have ha_le : a k ≤ 2 * a k := by linarith [ha_pos k]
      have h_int_gk : IntervalIntegrable g_k MeasureTheory.volume (a k) (2 * a k) :=
        hg_cont.intervalIntegrable (a k) (2 * a k)
      have h_int_eq : (∫ t in (a k)..(2 * a k), F_sum t) =
          ∫ t in (a k)..(2 * a k), g_k t := by
        rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le ha_le]
        refine MeasureTheory.integral_congr_ae ?_
        rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall hg_eq
      have h_gk_ge : 3 ≤ ∫ t in (a k)..(2 * a k), g_k t := by
        rw [hg_const, intervalIntegral.integral_const_mul]
        have hterm : (4 : ℝ) ^ (-(k : ℤ)) ≤ ∫ t in (a k)..(2 * a k),
            (2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) +
              deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) := by
          have hc1 : Continuous (fun t : ℝ ↦
              2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t))) :=
            ((contDiff_erratumSmoothBump.continuous.comp
              (continuous_const.mul continuous_id)).const_mul _).const_mul 2
          have hc2 : Continuous (fun t : ℝ ↦ deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) :=
            (contDiff_erratumSmoothBump.continuous_deriv (by simp)).comp
              (continuous_const.mul continuous_id)
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
            (hc2.intervalIntegrable _ _)]
          have hnn_int : 0 ≤ ∫ t in (a k)..(2 * a k),
              2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) :=
            intervalIntegral.integral_nonneg ha_le fun t _ ↦
              mul_nonneg zero_le_two (mul_nonneg (by positivity) (erratumSmoothBump_nonneg _))
          have h_ftc : (∫ t in (a k)..(2 * a k), deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) =
              (4 : ℝ) ^ (-(k : ℤ)) := by
            have hd : ∀ t ∈ Set.uIcc (a k) (2 * a k),
                HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ (-(k : ℤ)) *
                    erratumSmoothBump ((4 : ℝ) ^ k * s))
                  (deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) t := fun t _ ↦ by
              have h1 : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ k * s) ((4 : ℝ) ^ k) t := by
                simpa using (hasDerivAt_id' t).const_mul ((4 : ℝ) ^ k)
              have h2 : HasDerivAt erratumSmoothBump
                  (deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) ((4 : ℝ) ^ k * t) :=
                (contDiff_erratumSmoothBump.differentiable (by simp)).differentiableAt.hasDerivAt
              have h3 := (h2.comp t h1).const_mul ((4 : ℝ) ^ (-(k : ℤ)))
              refine h3.congr_deriv ?_
              rw [zpow_neg, zpow_natCast]
              have hne : (4 : ℝ) ^ k ≠ 0 := by positivity
              field_simp
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _)]
            have ha1 : (4 : ℝ) ^ k * a k = 1 := by
              dsimp only [a]; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
            have ha2 : (4 : ℝ) ^ k * (2 * a k) = 2 := by
              calc (4 : ℝ) ^ k * (2 * a k) = 2 * ((4 : ℝ) ^ k * a k) := by ring
                _ = 2 := by rw [ha1, mul_one]
            rw [ha2, ha1, erratumSmoothBump_two, erratumSmoothBump_eq_zero_of_le_one le_rfl]
            ring
          linarith
        calc (3 : ℝ) = (B_k.card : ℝ) * (4 : ℝ) ^ (-(k : ℤ)) := by
              rw [hB_card]
              push_cast
              rw [zpow_neg, zpow_natCast]
              have hne : (4 : ℝ) ^ k ≠ 0 := by positivity
              field_simp
          _ ≤ (B_k.card : ℝ) * ∫ t in (a k)..(2 * a k),
                (2 * ((4 : ℝ) ^ (-(k : ℤ)) * erratumSmoothBump ((4 : ℝ) ^ k * t)) +
                  deriv erratumSmoothBump ((4 : ℝ) ^ k * t)) :=
              mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
      have h_abs_bd :=
        intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := F_sum) ha_le
      rw [h_int_eq] at h_abs_bd
      exact h_gk_ge.trans ((le_abs_self _).trans h_abs_bd)
    let M : ℕ := ⌊|C_abs| / 3⌋₊ + 1
    have hM : |C_abs| < 3 * (M : ℝ) := by
      have hlt : |C_abs| / 3 < (M : ℝ) := by
        push_cast [M]
        exact Nat.lt_floor_add_one _
      linarith
    let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (a k) (2 * a k)
    have hI_sub : ∀ k ∈ Finset.Icc 1 M, I k ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro k hk t ht
      rw [Finset.mem_Icc] at hk
      have hak_le : a k ≤ (4 : ℝ)⁻¹ := by
        dsimp only [a]; rw [zpow_neg, zpow_natCast]
        exact inv_anti₀ (by norm_num) (by
          simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk.1))
      exact ⟨(ha_pos k).trans ht.1, ht.2.trans (by linarith)⟩
    have hI_disj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) I := by
      have h_lt_disj : ∀ {i j : ℕ}, i < j → Disjoint (I i) (I j) := by
        intro i j hlt
        rw [Set.disjoint_iff]
        intro t ⟨ht1, ht2⟩
        have h4le : 4 * a j ≤ a i := by
          dsimp only [a]
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          have hpow : (4 : ℝ) ^ i * 4 ≤ (4 : ℝ) ^ j := by
            have hnat : 4 ^ i * 4 ≤ 4 ^ j := by
              rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
            exact_mod_cast hnat
          have h1 : 0 < (4 : ℝ) ^ i := by positivity
          calc 4 * ((4 : ℝ) ^ j)⁻¹ ≤ 4 * (4 * (4 : ℝ) ^ i)⁻¹ := by
                gcongr; linarith [hpow]
            _ = ((4 : ℝ) ^ i)⁻¹ := by field_simp
        linarith [ht1.1, ht2.2, ha_pos j]
      intro k₁ _ k₂ _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact h_lt_disj h
      · exact (h_lt_disj h).symm
    have h_union_sub : (⋃ k ∈ Finset.Icc 1 M, I k) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.iUnion₂_subset hI_sub
    have h_sum_eq : (∑ k ∈ Finset.Icc 1 M, ∫ t in I k, |F_sum t|) =
        ∫ t in (⋃ k ∈ Finset.Icc 1 M, I k), |F_sum t| := by
      rw [MeasureTheory.integral_biUnion_finset (Finset.Icc 1 M)
        (fun _ _ ↦ measurableSet_Ioc) hI_disj
        (fun k hk ↦ h_int_abs.mono_set (hI_sub k hk))]
    have h_mono : (∫ t in (⋃ k ∈ Finset.Icc 1 M, I k), |F_sum t|) ≤ C_abs := by
      dsimp only [C_abs]
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.setIntegral_mono_set h_int_abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ h_union_sub hx)
    have h_sum_ge : 3 * (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, ∫ t in I k, |F_sum t| := by
      have hterm : ∀ k ∈ Finset.Icc 1 M, 3 ≤ ∫ t in I k, |F_sum t| := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        dsimp only [I]
        rw [← intervalIntegral.integral_of_le (by linarith [ha_pos k])]
        exact h_block_lower k hk.1
      calc 3 * (M : ℝ) = ∑ _k ∈ Finset.Icc 1 M, (3 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : M + 1 - 1 = M := by omega
            rw [this, mul_comm]
        _ ≤ ∑ k ∈ Finset.Icc 1 M, ∫ t in I k, |F_sum t| := Finset.sum_le_sum hterm
    linarith [le_abs_self C_abs]

end Def6Counterexample

/-! ### 2. Section 4, Lemma 7 (`main.tex:619–628`): Necessity of Local-in-Time Uniform
Boundedness of $f$ -/

section Lemma7Counterexample

private lemma summable_int_abs_add_one_inv_sq :
    Summable (fun z : ℤ ↦ ((|(z : ℝ)| + 1) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h0 := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
    refine h0.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    rw [one_div]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n ↦ ?_, hnat.congr fun n ↦ ?_⟩ <;> simp

/-- A valid parametrix of order $k = 0$ on $\mathbb{Z}$ with unit weights:
$H(x, y; t) = \delta_{x=y} + \frac{t}{(|x| + 1)^2 (|y| + 1)^2}$. -/
noncomputable def erratumLemma7Parametrix (x y : ℤ) (t : ℝ) : ℝ :=
  diracKernel (fun _ : ℤ ↦ 1) x y t +
    t * ((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹

private lemma erratumLemma7Parametrix_q_le_one (x : ℤ) :
    ((|(x : ℝ)| + 1) ^ 2)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (|(x : ℝ)| + 1) ^ 2 := by nlinarith [abs_nonneg (x : ℝ)]
  exact inv_le_one_of_one_le₀ h1

private lemma deriv_erratumLemma7Parametrix (x y : ℤ) (t : ℝ) :
    deriv (fun s : ℝ ↦ erratumLemma7Parametrix x y s) t =
      ((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹ := by
  have hfun : (fun s : ℝ ↦ erratumLemma7Parametrix x y s) = fun s : ℝ ↦
      diracKernel (fun _ : ℤ ↦ 1) x y 0 +
        s * (((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹) := by
    ext s
    simp only [erratumLemma7Parametrix, diracKernel_def]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ diracKernel (fun _ : ℤ ↦ 1) x y 0 +
      s * (((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹))
      (((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹) t := by
    have h1 := ((hasDerivAt_id' t).mul_const
      (((|(x : ℝ)| + 1) ^ 2)⁻¹ * ((|(y : ℝ)| + 1) ^ 2)⁻¹)).const_add
      (diracKernel (fun _ : ℤ ↦ 1) x y 0)
    simpa using h1
  exact hd.deriv

/-- A kernel $f(z, y; r) := |z|^3 \max(0, 1 - |z r - 2|)$ on $\mathbb{Z}$ that is continuous in
$r \in \mathbb{R}$, interval-integrable on $[0, t_0]$, and uniformly bounded on
$\mathbb{Z} \times \mathbb{Z}$ for each fixed $r > 0$, yet fails local-in-time uniform
boundedness on $\mathbb{Z} \times \mathbb{Z} \times (0, t_0)$. -/
noncomputable def erratumLemma7F (z _y : ℤ) (r : ℝ) : ℝ :=
  |(z : ℝ)| ^ 3 * max 0 (1 - |(z : ℝ) * r - 2|)

/-- **Counterexample to literal Lemma 7 (`main.tex:619–628`)**: on $G = \mathbb{Z}$ with unit
weights (satisfying `(G1)`, `(G2)`, and `(G3')`), `erratumLemma7Parametrix` is a valid
`IsParametrix` of order $0$, and `erratumLemma7F` satisfies every literal hypothesis of Lemma 7
($t$-continuity, interval-integrability, and pointwise-in-$t$ uniform boundedness on
$\mathbb{Z} \times \mathbb{Z}$), yet the convolution integrand
$r \mapsto \langle H(0, \cdot; 1 - r), f(\cdot, 0; r) \rangle_\theta$ is bounded below by
$(16 r)^{-1}$ on $(0, 1/2)$ and fails to be interval-integrable on $[0, 1]$. -/
theorem erratumLemma7_counterexample :
    let w := WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph
    let θ : ℤ → ℝ := fun _ ↦ 1
    IsParametrix w θ 0 erratumLemma7Parametrix ∧
    (∀ z y : ℤ, Continuous (fun r : ℝ ↦ erratumLemma7F z y r)) ∧
    (∀ r : ℝ, 0 < r → ∃ B_f : ℝ, ∀ z y : ℤ, |erratumLemma7F z y r| ≤ B_f) ∧
    ¬ IntervalIntegrable
        (fun r : ℝ ↦ thetaInner θ
          (fun z ↦ erratumLemma7Parametrix 0 z (1 - r))
          (fun z ↦ erratumLemma7F z 0 r))
        MeasureTheory.volume 0 1 := by
  classical
  dsimp only
  let w := WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph
  let θ : ℤ → ℝ := fun _ ↦ 1
  let q : ℤ → ℝ := fun x ↦ ((|(x : ℝ)| + 1) ^ 2)⁻¹
  have hq_pos : ∀ x : ℤ, 0 < q x := fun x ↦ by dsimp only [q]; positivity
  have hq_le : ∀ x : ℤ, q x ≤ 1 := erratumLemma7Parametrix_q_le_one
  have hq_sum : Summable q := summable_int_abs_add_one_inv_sq
  let S_q : ℝ := ∑' x : ℤ, q x
  have hSq_nn : 0 ≤ S_q := tsum_nonneg fun x ↦ (hq_pos x).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      dsimp only [erratumLemma7Parametrix]
      simp_rw [diracKernel_def]
      exact (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const))
        |>.continuousOn
    · intro x y
      dsimp only [erratumLemma7Parametrix]
      simp_rw [diracKernel_def]
      exact (contDiff_const.add ((contDiff_id.mul contDiff_const).mul contDiff_const))
        |>.contDiffOn
    · intro x t _
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      have h1 : Summable (fun y : ℤ ↦ |diracKernel θ x y t|) :=
        summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by
          rw [diracKernel_ne θ (Finset.notMem_singleton.mp hy).symm, abs_zero]
      have h2 : Summable (fun y : ℤ ↦ |t| * q x * q y) := hq_sum.mul_left (|t| * q x)
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one)
        (fun y ↦ ?_) (h1.add h2)
      dsimp only [θ]
      rw [mul_one, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hq_pos x), abs_of_pos (hq_pos y)]
    · intro y t _
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      have h1 : Summable (fun x : ℤ ↦ |diracKernel θ x y t|) :=
        summable_of_ne_finset_zero (s := {y}) fun x hy ↦ by
          rw [diracKernel_ne θ (Finset.notMem_singleton.mp hy), abs_zero]
      have h2 : Summable (fun x : ℤ ↦ |t| * q y * q x) := hq_sum.mul_left (|t| * q y)
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one)
        (fun x ↦ ?_) (h1.add h2)
      dsimp only [θ]
      rw [mul_one, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hq_pos x), abs_of_pos (hq_pos y)]
      exact le_of_eq (by ring)
    · intro t₀ ht₀
      refine ⟨1 + t₀ * S_q, fun x s hs ↦ ?_⟩
      rw [lpThetaNorm_one_eq_tsum (fun _ ↦ zero_le_one)]
      have h1 : Summable (fun y : ℤ ↦ |diracKernel θ x y s|) :=
        summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by
          rw [diracKernel_ne θ (Finset.notMem_singleton.mp hy).symm, abs_zero]
      have h2 : Summable (fun y : ℤ ↦ t₀ * q y) := hq_sum.mul_left t₀
      have h_le : ∀ y : ℤ, ‖erratumLemma7Parametrix x y s‖ * θ y ≤
          |diracKernel θ x y s| + t₀ * q y := fun y ↦ by
        dsimp only [θ]
        rw [mul_one, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos (hq_pos x), abs_of_pos (hq_pos y)]
        calc s * q x * q y ≤ t₀ * 1 * q y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hs.2.le (hq_le x) (hq_pos x).le ht₀.le) (hq_pos y).le
          _ = t₀ * q y := by ring
      have hs_sum : Summable (fun y : ℤ ↦ ‖erratumLemma7Parametrix x y s‖ * θ y) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one) h_le (h1.add h2)
      refine (hs_sum.tsum_le_tsum h_le (h1.add h2)).trans ?_
      dsimp only [θ]
      rw [h1.tsum_add h2, tsum_eq_single x (fun y hy ↦ by simp [diracKernel_ne _ hy.symm]),
        diracKernel_self, inv_one, abs_one, tsum_mul_left]
    · intro x y
      simp [erratumLemma7Parametrix, diracKernel_def]
    · intro x y
      refine ⟨fun t ↦ heatOp w θ erratumLemma7Parametrix x y t, ?_, fun _ _ ↦ rfl⟩
      have h_lap_cont : Continuous (fun t : ℝ ↦
          graphWeightLaplacian w θ (fun u ↦ erratumLemma7Parametrix u y t) x) := by
        have h_rw : (fun t : ℝ ↦
            graphWeightLaplacian w θ (fun u ↦ erratumLemma7Parametrix u y t) x) =
            fun t : ℝ ↦ 2 * erratumLemma7Parametrix x y t -
              erratumLemma7Parametrix (x - 1) y t - erratumLemma7Parametrix (x + 1) y t :=
          funext fun t ↦ graphWeightLaplacian_intLine_eq _ x
        rw [h_rw]
        have hc0 : Continuous (fun t : ℝ ↦ erratumLemma7Parametrix x y t) := by
          dsimp only [erratumLemma7Parametrix]
          simp_rw [diracKernel_def]
          exact continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
        have hcm : Continuous (fun t : ℝ ↦ erratumLemma7Parametrix (x - 1) y t) := by
          dsimp only [erratumLemma7Parametrix]
          simp_rw [diracKernel_def]
          exact continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
        have hcp : Continuous (fun t : ℝ ↦ erratumLemma7Parametrix (x + 1) y t) := by
          dsimp only [erratumLemma7Parametrix]
          simp_rw [diracKernel_def]
          exact continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
        exact ((hc0.const_mul 2).sub hcm).sub hcp
      have h_der_cont : Continuous (fun t : ℝ ↦
          deriv (fun s ↦ erratumLemma7Parametrix x y s) t) := by
        simp_rw [deriv_erratumLemma7Parametrix]
        exact continuous_const
      simp_rw [heatOp_def]
      exact (h_lap_cont.add h_der_cont).continuousOn
    · intro x t _
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      have h_rw : ∀ y : ℤ, graphWeightLaplacian w θ (fun u ↦ erratumLemma7Parametrix u y t) x =
          graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y t) x +
            t * (2 * q x - q (x - 1) - q (x + 1)) * q y := fun y ↦ by
        rw [graphWeightLaplacian_intLine_eq, graphWeightLaplacian_intLine_eq]
        dsimp only [erratumLemma7Parametrix, q]
        ring
      have h_eq_fn : (fun y : ℤ ↦
          ‖graphWeightLaplacian w θ (fun u ↦ erratumLemma7Parametrix u y t) x‖ * (1 : ℝ)) =
          fun y : ℤ ↦ ‖graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y t) x +
            t * (2 * q x - q (x - 1) - q (x + 1)) * q y‖ * (1 : ℝ) :=
        funext fun y ↦ by rw [h_rw y]
      rw [h_eq_fn]
      have h1 : Summable (fun y : ℤ ↦
          |graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y t) x|) :=
        summable_of_ne_finset_zero (s := {x - 1, x, x + 1}) fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          rw [graphWeightLaplacian_intLine_eq, diracKernel_ne θ (by omega),
            diracKernel_ne θ (by omega), diracKernel_ne θ (by omega)]
          norm_num
      have h2 : Summable (fun y : ℤ ↦ |t * (2 * q x - q (x - 1) - q (x + 1))| * q y) :=
        hq_sum.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one)
        (fun y ↦ ?_) (h1.add h2)
      rw [mul_one, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (hq_pos y)]
    · intro x t _
      rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
      simp_rw [deriv_erratumLemma7Parametrix]
      exact (hq_sum.mul_left (q x)).congr fun y ↦ by
        dsimp only [q]
        rw [mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos (hq_pos x) (hq_pos y))]
    · intro x _ _
      refine ⟨S_q, fun s _ ↦ ?_⟩
      rw [lpThetaNorm_one_eq_tsum (fun _ ↦ zero_le_one)]
      simp_rw [deriv_erratumLemma7Parametrix]
      have h_eq : (∑' y : ℤ, ‖q x * q y‖ * (1 : ℝ)) = q x * S_q := by
        dsimp only [S_q]
        have h_congr : (fun y : ℤ ↦ ‖q x * q y‖ * 1) = fun y : ℤ ↦ q x * q y := funext fun y ↦ by
          rw [mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos (hq_pos x) (hq_pos y))]
        rw [h_congr, tsum_mul_left]
      rw [h_eq]
      exact mul_le_of_le_one_left hSq_nn (hq_le x)
    · intro t₀ ht₀
      refine ⟨4 + (12 * t₀ + 1) * S_q, fun y s hs ↦ ?_⟩
      have h_rw : ∀ z : ℤ, heatOp w θ erratumLemma7Parametrix z y s =
          graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y s) z +
            (s * (2 * q z - q (z - 1) - q (z + 1)) + q z) * q y := fun z ↦ by
        rw [heatOp_def, graphWeightLaplacian_intLine_eq, graphWeightLaplacian_intLine_eq,
          deriv_erratumLemma7Parametrix]
        dsimp only [erratumLemma7Parametrix, q]
        ring
      have h_dir_sum : Summable (fun z : ℤ ↦
          |graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y s) z|) :=
        summable_of_ne_finset_zero (s := {y - 1, y, y + 1}) fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rw [graphWeightLaplacian_intLine_eq, diracKernel_ne θ (by omega),
            diracKernel_ne θ (by omega), diracKernel_ne θ (by omega)]
          norm_num
      have h_q_dom : Summable (fun z : ℤ ↦
          (4 * t₀ + 1) * (q z + q (z - 1) + q (z + 1))) := by
        have hqm : Summable (fun z : ℤ ↦ q (z - 1)) :=
          hq_sum.comp_injective (fun a b h ↦ by omega)
        have hqp : Summable (fun z : ℤ ↦ q (z + 1)) :=
          hq_sum.comp_injective (fun a b h ↦ by omega)
        exact ((hq_sum.add hqm).add hqp).mul_left (4 * t₀ + 1)
      have h_le : ∀ z : ℤ, ‖heatOp w θ erratumLemma7Parametrix z y s‖ * θ z ≤
          |graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y s) z| +
            ((4 * t₀ * q z + 4 * t₀ * q (z - 1) + 4 * t₀ * q (z + 1)) + q z) := fun z ↦ by
        dsimp only [θ]
        rw [mul_one, Real.norm_eq_abs, h_rw z]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos (hq_pos y)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (hq_le y)).trans ?_
        have hlap_bd : |2 * q z - q (z - 1) - q (z + 1)| ≤ 2 * q z + q (z - 1) + q (z + 1) := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
          · rw [abs_mul, abs_of_pos zero_lt_two, abs_of_pos (hq_pos z), abs_of_pos (hq_pos (z - 1))]
          · rw [abs_of_pos (hq_pos (z + 1))]
        calc |s * (2 * q z - q (z - 1) - q (z + 1)) + q z|
            ≤ |s * (2 * q z - q (z - 1) - q (z + 1))| + |q z| := abs_add_le _ _
          _ = s * |2 * q z - q (z - 1) - q (z + 1)| + q z := by
              rw [abs_mul, abs_of_pos hs.1, abs_of_pos (hq_pos z)]
          _ ≤ t₀ * (2 * q z + q (z - 1) + q (z + 1)) + q z := by
              gcongr
              exact hs.2.le
          _ ≤ (4 * t₀ * q z + 4 * t₀ * q (z - 1) + 4 * t₀ * q (z + 1)) + q z := by
              nlinarith [ht₀.le, hq_pos z, hq_pos (z - 1), hq_pos (z + 1)]
      have h_dom2 : Summable (fun z : ℤ ↦
          (4 * t₀ * q z + 4 * t₀ * q (z - 1) + 4 * t₀ * q (z + 1)) + q z) := by
        have hqm : Summable (fun z : ℤ ↦ q (z - 1)) :=
          hq_sum.comp_injective (fun a b h ↦ by omega)
        have hqp : Summable (fun z : ℤ ↦ q (z + 1)) :=
          hq_sum.comp_injective (fun a b h ↦ by omega)
        exact (((hq_sum.mul_left (4 * t₀)).add (hqm.mul_left (4 * t₀))).add
          (hqp.mul_left (4 * t₀))).add hq_sum
      have hs_sum : Summable (fun z : ℤ ↦ ‖heatOp w θ erratumLemma7Parametrix z y s‖ * θ z) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) zero_le_one) h_le
          (h_dir_sum.add h_dom2)
      refine ⟨(inLpTheta_one_iff (fun _ ↦ zero_le_one) _).mpr hs_sum, ?_⟩
      rw [lpThetaNorm_one_eq_tsum (fun _ ↦ zero_le_one)]
      refine (hs_sum.tsum_le_tsum h_le (h_dir_sum.add h_dom2)).trans ?_
      rw [h_dir_sum.tsum_add h_dom2]
      have h_dir_le :
          (∑' z : ℤ, |graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y s) z|) ≤ 4 := by
        let S : Finset ℤ := {y - 1, y, y + 1}
        rw [tsum_eq_sum (s := S) fun z hz ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rw [graphWeightLaplacian_intLine_eq, diracKernel_ne θ (by omega),
            diracKernel_ne θ (by omega), diracKernel_ne θ (by omega)]
          norm_num]
        have h_exact :
            (∑ z ∈ S, |graphWeightLaplacian w θ (fun u ↦ diracKernel θ u y s) z|) = 4 := by
          have hne1 : y - 1 ∉ ({y, y + 1} : Finset ℤ) := by simp; omega
          have hne2 : y ∉ ({y + 1} : Finset ℤ) := by simp
          have hdk : ∀ u : ℤ, u ≠ y → diracKernel θ u y s = 0 := fun u hu ↦ diracKernel_ne θ hu s
          dsimp only [S]
          rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
          rw [graphWeightLaplacian_intLine_eq, graphWeightLaplacian_intLine_eq,
            graphWeightLaplacian_intLine_eq]
          rw [hdk (y - 1) (by omega), hdk (y - 1 - 1) (by omega),
            show (y - 1) + 1 = y by omega,
            hdk (y + 1) (by omega), show (y + 1) - 1 = y by omega,
            hdk (y + 1 + 1) (by omega)]
          simp only [diracKernel_self]
          dsimp only [θ]
          norm_num
        exact h_exact.le
      have h_q_tsum :
          (∑' z : ℤ, ((4 * t₀ * q z + 4 * t₀ * q (z - 1) + 4 * t₀ * q (z + 1)) + q z)) =
          (12 * t₀ + 1) * S_q := by
        have hqm : Summable (fun z : ℤ ↦ q (z - 1)) := hq_sum.comp_injective (fun a b h ↦ by omega)
        have hqp : Summable (fun z : ℤ ↦ q (z + 1)) := hq_sum.comp_injective (fun a b h ↦ by omega)
        have h_eqm : (∑' z : ℤ, q (z - 1)) = S_q :=
          (Equiv.subRight (1 : ℤ)).tsum_eq q
        have h_eqp : (∑' z : ℤ, q (z + 1)) = S_q :=
          (Equiv.addRight (1 : ℤ)).tsum_eq q
        rw [(((hq_sum.mul_left (4 * t₀)).add (hqm.mul_left (4 * t₀))).add
          (hqp.mul_left (4 * t₀))).tsum_add hq_sum,
          ((hq_sum.mul_left (4 * t₀)).add (hqm.mul_left (4 * t₀))).tsum_add
            (hqp.mul_left (4 * t₀)),
          (hq_sum.mul_left (4 * t₀)).tsum_add (hqm.mul_left (4 * t₀)),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, h_eqm, h_eqp]
        dsimp only [S_q]
        ring
      rw [h_q_tsum]
      exact add_le_add h_dir_le le_rfl
    · intro t₀ ht₀
      refine ⟨4 + 4 * t₀ + 1, fun x y s hs ↦ ?_⟩
      rw [pow_zero, mul_one, heatOp_def, graphWeightLaplacian_intLine_eq,
        deriv_erratumLemma7Parametrix]
      have h_lap_bd : |2 * erratumLemma7Parametrix x y s - erratumLemma7Parametrix (x - 1) y s -
          erratumLemma7Parametrix (x + 1) y s| ≤ 4 + 4 * t₀ := by
        simp only [erratumLemma7Parametrix]
        have hd_bd : |2 * diracKernel θ x y s - diracKernel θ (x - 1) y s -
            diracKernel θ (x + 1) y s| ≤ 4 := by
          have h1 : |diracKernel θ x y s| ≤ 1 := by
            by_cases h : x = y
            · subst h; rw [diracKernel_self]; norm_num [θ]
            · rw [diracKernel_ne θ h, abs_zero]; norm_num
          have h2 : |diracKernel θ (x - 1) y s| ≤ 1 := by
            by_cases h : x - 1 = y
            · rw [h, diracKernel_self]; norm_num [θ]
            · rw [diracKernel_ne θ h, abs_zero]; norm_num
          have h3 : |diracKernel θ (x + 1) y s| ≤ 1 := by
            by_cases h : x + 1 = y
            · rw [h, diracKernel_self]; norm_num [θ]
            · rw [diracKernel_ne θ h, abs_zero]; norm_num
          have hsub : |2 * diracKernel θ x y s - diracKernel θ (x - 1) y s| ≤
              2 * |diracKernel θ x y s| + |diracKernel θ (x - 1) y s| := by
            simpa [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using
              abs_sub (2 * diracKernel θ x y s) (diracKernel θ (x - 1) y s)
          calc |2 * diracKernel θ x y s - diracKernel θ (x - 1) y s - diracKernel θ (x + 1) y s|
              ≤ |2 * diracKernel θ x y s - diracKernel θ (x - 1) y s| +
                  |diracKernel θ (x + 1) y s| := abs_sub _ _
            _ ≤ 2 * |diracKernel θ x y s| + |diracKernel θ (x - 1) y s| +
                  |diracKernel θ (x + 1) y s| := by linarith
            _ ≤ 4 := by linarith
        have hq_bd : |s * (2 * q x - q (x - 1) - q (x + 1)) * q y| ≤ 4 * t₀ := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos (hq_pos y)]
          refine (mul_le_of_le_one_right (mul_nonneg hs.1.le (abs_nonneg _)) (hq_le y)).trans ?_
          have h4q : |2 * q x - q (x - 1) - q (x + 1)| ≤ 4 := by
            have h1 := hq_le x
            have h2 := hq_le (x - 1)
            have h3 := hq_le (x + 1)
            have hsub : |2 * q x - q (x - 1)| ≤ 2 * |q x| + |q (x - 1)| := by
              simpa [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using
                abs_sub (2 * q x) (q (x - 1))
            calc |2 * q x - q (x - 1) - q (x + 1)|
                ≤ |2 * q x - q (x - 1)| + |q (x + 1)| := abs_sub _ _
              _ ≤ 2 * |q x| + |q (x - 1)| + |q (x + 1)| := by linarith
              _ = 2 * q x + q (x - 1) + q (x + 1) := by
                  rw [abs_of_pos (hq_pos x), abs_of_pos (hq_pos (x - 1)),
                    abs_of_pos (hq_pos (x + 1))]
              _ ≤ 4 := by linarith
          calc s * |2 * q x - q (x - 1) - q (x + 1)| ≤ t₀ * 4 :=
                mul_le_mul hs.2.le h4q (abs_nonneg _) ht₀.le
            _ = 4 * t₀ := by ring
        calc |2 * (diracKernel θ x y s + s * q x * q y) -
                (diracKernel θ (x - 1) y s + s * q (x - 1) * q y) -
                (diracKernel θ (x + 1) y s + s * q (x + 1) * q y)|
            = |(2 * diracKernel θ x y s - diracKernel θ (x - 1) y s - diracKernel θ (x + 1) y s) +
                s * (2 * q x - q (x - 1) - q (x + 1)) * q y| := by
                dsimp only [q]; ring_nf
          _ ≤ |2 * diracKernel θ x y s - diracKernel θ (x - 1) y s - diracKernel θ (x + 1) y s| +
                |s * (2 * q x - q (x - 1) - q (x + 1)) * q y| := abs_add_le _ _
          _ ≤ 4 + 4 * t₀ := add_le_add hd_bd hq_bd
      have h_der_bd : |q x * q y| ≤ 1 := by
        rw [abs_of_pos (mul_pos (hq_pos x) (hq_pos y))]
        nlinarith [hq_le x, hq_pos y, hq_le y]
      exact (abs_add_le _ _).trans (add_le_add h_lap_bd h_der_bd)
  · intro z _
    dsimp only [erratumLemma7F]
    fun_prop
  · intro r hr
    refine ⟨(3 / r) ^ 3, fun z _ ↦ ?_⟩
    dsimp only [erratumLemma7F]
    rw [abs_mul, abs_pow, abs_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    by_cases hzm : |(z : ℝ)| ≤ 3 / r
    · have hpow : |(z : ℝ)| ^ 3 ≤ (3 / r) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzm 3
      have hmax : max (0 : ℝ) (1 - |(z : ℝ) * r - 2|) ≤ 1 :=
        max_le zero_le_one (by linarith [abs_nonneg ((z : ℝ) * r - 2)])
      calc |(z : ℝ)| ^ 3 * max 0 (1 - |(z : ℝ) * r - 2|)
          ≤ |(z : ℝ)| ^ 3 * 1 := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ ≤ (3 / r) ^ 3 := by simpa using hpow
    · push Not at hzm
      have hzr : 3 < |(z : ℝ) * r| := by
        rw [abs_mul, abs_of_pos hr]
        exact (div_lt_iff₀ hr).mp hzm
      have hzr2 : 1 ≤ |(z : ℝ) * r - 2| := by
        have htri := abs_sub_abs_le_abs_sub ((z : ℝ) * r) 2
        rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at htri
        linarith
      have hmax : max (0 : ℝ) (1 - |(z : ℝ) * r - 2|) = 0 := max_eq_left (by linarith)
      rw [hmax, mul_zero]
      positivity
  · intro h_int
    have h_int_half : IntervalIntegrable (fun r : ℝ ↦ thetaInner θ
        (fun z ↦ erratumLemma7Parametrix 0 z (1 - r))
        (fun z ↦ erratumLemma7F z 0 r)) MeasureTheory.volume 0 (1 / 2) :=
      h_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))
    have h_inv_int : IntervalIntegrable (fun r : ℝ ↦ (16 * r)⁻¹)
        MeasureTheory.volume 0 (1 / 2) := by
      have hae : ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)),
          ‖(16 * r)⁻¹‖ ≤ thetaInner θ
            (fun z ↦ erratumLemma7Parametrix 0 z (1 - r))
            (fun z ↦ erratumLemma7F z 0 r) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        have hr0 : 0 < r := hr.1
        have hr_half : r ≤ 1 / 2 := hr.2
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) hr0))]
        let n : ℕ := ⌊2 / r⌋₊
        have h2r_ge : 4 ≤ 2 / r := by
          rw [le_div_iff₀ hr0]
          linarith
        have hn_ge4 : 4 ≤ n := Nat.le_floor h2r_ge
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_le : (n : ℝ) ≤ 2 / r := Nat.floor_le (div_nonneg zero_le_two hr0.le)
        have hn_lt : 2 / r < (n : ℝ) + 1 := Nat.lt_floor_add_one (2 / r)
        have hnr_le : (n : ℝ) * r ≤ 2 := (le_div_iff₀ hr0).mp hn_le
        have hnr_gt : 2 < ((n : ℝ) + 1) * r := (div_lt_iff₀ hr0).mp hn_lt
        have habs_nr : |(n : ℝ) * r - 2| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith
        have hf_ge : ((n : ℝ) ^ 3 / 2) ≤ erratumLemma7F (n : ℤ) 0 r := by
          dsimp only [erratumLemma7F]
          rw [Int.cast_natCast, abs_of_nonneg hn_pos.le]
          have h12 : (1 / 2 : ℝ) ≤ max 0 (1 - |(n : ℝ) * r - 2|) :=
            le_max_of_le_right (by linarith)
          exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq' (by ring)
        have hH_ge : 1 / (8 * (n : ℝ) ^ 2) ≤ erratumLemma7Parametrix 0 (n : ℤ) (1 - r) := by
          have h1r : 1 / 2 ≤ 1 - r := by linarith
          have h_dir_nn : 0 ≤ diracKernel θ 0 (n : ℤ) (1 - r) := by
            by_cases h0 : (0 : ℤ) = (n : ℤ) <;> simp [θ, h0]
          have hn1 : |(n : ℝ)| + 1 ≤ 2 * (n : ℝ) := by
            rw [abs_of_nonneg hn_pos.le]
            have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
            linarith
          have hq0 : q (0 : ℤ) = 1 := by dsimp only [q]; norm_num
          have hqn : 1 / (4 * (n : ℝ) ^ 2) ≤ q (n : ℤ) := by
            dsimp only [q]
            rw [Int.cast_natCast, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            have hsq : (|(n : ℝ)| + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
              nlinarith [hn1, abs_nonneg (n : ℝ), hn_pos]
            linarith
          dsimp only [erratumLemma7Parametrix]
          change diracKernel θ 0 (n : ℤ) (1 - r) + (1 - r) * q 0 * q (n : ℤ) ≥ _
          rw [hq0, mul_one]
          have hmul : 1 / (8 * (n : ℝ) ^ 2) ≤ (1 - r) * q (n : ℤ) := by
            calc 1 / (8 * (n : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) := by ring
              _ ≤ (1 - r) * q (n : ℤ) :=
                  mul_le_mul h1r hqn (by positivity) (by positivity)
          linarith
        have h_term_ge : (16 * r)⁻¹ ≤ erratumLemma7Parametrix 0 (n : ℤ) (1 - r) *
            erratumLemma7F (n : ℤ) 0 r * θ (n : ℤ) := by
          dsimp only [θ]
          have hn_r_ge : 1 / r ≤ (n : ℝ) := by
            have h2r : 2 / r = 2 * (1 / r) := by ring
            have h4r : 2 ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith)
            linarith
          have hprod : (n : ℝ) / 16 ≤
              erratumLemma7Parametrix 0 (n : ℤ) (1 - r) * erratumLemma7F (n : ℤ) 0 r := by
            have hH_nn : 0 ≤ erratumLemma7Parametrix 0 (n : ℤ) (1 - r) :=
              le_trans (by positivity) hH_ge
            have hmul := mul_le_mul hH_ge hf_ge (by positivity) hH_nn
            refine hmul.trans_eq' ?_
            field_simp [hn_pos.ne']
            ring
          calc (16 * r)⁻¹ = (1 / r) / 16 := by ring
            _ ≤ (n : ℝ) / 16 := div_le_div_of_nonneg_right hn_r_ge (by norm_num)
            _ ≤ erratumLemma7Parametrix 0 (n : ℤ) (1 - r) * erratumLemma7F (n : ℤ) 0 r * 1 := by
                linarith
        have h_summ : Summable (fun z : ℤ ↦
            erratumLemma7Parametrix 0 z (1 - r) * erratumLemma7F z 0 r * θ z) := by
          obtain ⟨N, hN⟩ := exists_nat_gt (3 / r)
          refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun z hz ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
          have hzr : 3 < |(z : ℝ) * r| := by
            rw [abs_mul, abs_of_pos hr0, ← div_lt_iff₀ hr0]
            have hN_lt : (N : ℝ) < |(z : ℝ)| := by
              rcases hz with h | h
              · have h1 : (z : ℝ) < -(N : ℝ) := by exact_mod_cast h
                rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
              · have h1 : (N : ℝ) < (z : ℝ) := by exact_mod_cast h
                rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
            exact hN.trans hN_lt
          have hzr2 : 1 ≤ |(z : ℝ) * r - 2| := by
            have htri := abs_sub_abs_le_abs_sub ((z : ℝ) * r) 2
            rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at htri
            linarith
          have hf0 : erratumLemma7F z 0 r = 0 := by
            dsimp only [erratumLemma7F]
            rw [max_eq_left (by linarith), mul_zero]
          simp [hf0]
        have h_nn : ∀ z : ℤ, 0 ≤ erratumLemma7Parametrix 0 z (1 - r) *
            erratumLemma7F z 0 r * θ z := fun z ↦ by
          dsimp only [θ, erratumLemma7Parametrix, erratumLemma7F]
          have hHnn : 0 ≤ diracKernel θ 0 z (1 - r) + (1 - r) * q 0 * q z := by
            have hd : 0 ≤ diracKernel θ 0 z (1 - r) := by
              by_cases h0 : (0 : ℤ) = z <;> simp [θ, h0]
            exact add_nonneg hd (mul_nonneg (mul_nonneg (by linarith) (hq_pos 0).le) (hq_pos z).le)
          have hfnn : 0 ≤ |(z : ℝ)| ^ 3 * max 0 (1 - |(z : ℝ) * r - 2|) :=
            mul_nonneg (by positivity) (le_max_left _ _)
          exact mul_nonneg (mul_nonneg hHnn hfnn) zero_le_one
        rw [thetaInner_def]
        exact h_term_ge.trans (h_summ.le_tsum (n : ℤ) fun z _ ↦ h_nn z)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h_int_half ⊢
      exact h_int_half.mono' (Measurable.aestronglyMeasurable (by fun_prop)) hae
    have h_inv_only : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) MeasureTheory.volume 0 (1 / 2) := by
      have heq : (fun r : ℝ ↦ 16 * (16 * r)⁻¹) = fun r : ℝ ↦ r⁻¹ := funext fun r ↦ by
        by_cases hr0 : r = 0
        · simp [hr0]
        · field_simp
      rw [← heq]
      exact h_inv_int.const_mul (16 : ℝ)
    rw [intervalIntegrable_inv_iff, Set.uIcc_of_le (by norm_num)] at h_inv_only
    rcases h_inv_only with h0 | hnotmem
    · norm_num at h0
    · exact hnotmem (Set.left_mem_Icc.mpr (by norm_num))

end Lemma7Counterexample

end Papers.arxiv_2404_11535
