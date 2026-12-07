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

public import Papers.arxiv_2404_11535.Parametrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Uniqueness and Parametrix Construction of the Heat Kernel (Theorem 1 / Theorem 8)

This module formalizes heat kernel uniqueness and the main parametrix construction theorem of
`arXiv:2404.11535v2`:

- **Uniqueness of the heat kernel (`main.tex:397–424`)**: `heatKernel_eq_of_isHeatKernel`,
  proved via boundedness of $\Delta_G$ on $L^\infty(\theta)$ and iterated Grönwall integration on
  $[0, T]$.
- **Theorem 1 / Theorem 8 (`main.tex:174–195, 673–694`)**:
  `parametrixNeumannSeries`, `parametrixHeatKernel`,
  `tendstoUniformlyOn_parametrixNeumannSeries_of_isCompact` (uniform convergence on compact subsets
  of $V \times V \times [0, \infty)$), `abs_parametrixNeumannSeries_le`,
  `abs_graphConv_parametrixNeumannSeries_le` ($O(t^{k+1})$ remainder bound),
  `isHeatKernel_parametrixHeatKernel`, and `heatKernel_eq_parametrixHeatKernel` ($H_G = H + H * F$).
- **Section 1.2.2 & Section 1.2.5**: `parametrixHeatKernel_eq_of_isParametrix`,
  `edgeWeightPerturbation_heatKernel_formula`, `vertexWeightRescaledKernel`, and
  `vertexWeightRescaledKernel_heatKernel_formula`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v2`):
- Section 1.2.2 & Section 1.2.5: uniqueness across parametrices and varying weights.
- Section 2 (`main.tex:333–424`): heat kernel uniqueness under `(G1)`.
- Section 4 (`main.tex:571–737`): Theorem 1 / Theorem 8 (`main.tex:174–195, 673–694`).
-/

public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-! ### 1. Uniqueness of the Bounded Heat Kernel under `(G1)` -/

section HeatKernelUniqueness

/-- **Uniqueness of the heat kernel** (`main.tex:397–424`): on any infinite weighted graph
satisfying `(G1)`, there is at most one bounded solution $H_G$ to
$(\Delta_{G,x} + \partial_t) H_G(x, y; t) = 0$ with initial condition
$H_G(x, y; 0) = \theta(x)^{-1} \delta_{x=y}$. -/
theorem heatKernel_eq_of_isHeatKernel {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M]
    {H₁ H₂ : V → V → ℝ → ℝ} (hH₁ : IsHeatKernel w θ H₁) (hH₂ : IsHeatKernel w θ H₂)
    (x y : V) {t : ℝ} (ht : 0 ≤ t) : H₁ x y t = H₂ x y t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [hH₁.2.2.2.1 x y, hH₂.2.2.2.1 x y]
  · obtain ⟨T, hT, hT_eq⟩ : ∃ T : ℝ, 0 < T ∧ T = t + 1 := ⟨t + 1, by linarith, rfl⟩
    obtain ⟨B₁, hB₁⟩ := hH₁.2.2.2.2.2 T hT
    obtain ⟨B₂, hB₂⟩ := hH₂.2.2.2.2.2 T hT
    obtain ⟨B, hB, hB_eq⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = max B₁ 0 + max B₂ 0 :=
      ⟨max B₁ 0 + max B₂ 0, add_nonneg (le_max_right _ _) (le_max_right _ _), rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ u : V → ℝ → ℝ, u = fun z s ↦ H₁ z y s - H₂ z y s := ⟨_, rfl⟩
    have hu_zero : ∀ z : V, u z 0 = 0 := fun z ↦ by
      rw [hu_def]
      dsimp only
      rw [hH₁.2.2.2.1 z y, hH₂.2.2.2.1 z y, sub_self]
    have hu_bdd : ∀ z : V, ∀ s ∈ Set.Icc (0 : ℝ) T, |u z s| ≤ B := fun z s hs ↦ by
      rw [hu_def, hB_eq]
      exact (abs_sub _ _).trans (add_le_add
        ((hB₁ z y s hs).trans (le_max_left _ _))
        ((hB₂ z y s hs).trans (le_max_left _ _)))
    have hu_cont : ∀ z : V, ContinuousOn (fun s : ℝ ↦ u z s) (Set.Icc 0 T) := fun z ↦ by
      rw [hu_def]
      exact ((hH₁.1 z y).sub (hH₂.1 z y)).mono Set.Icc_subset_Ici_self
    have hu_deriv_eq : ∀ z : V, ∀ s ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt (fun τ : ℝ ↦ u z τ) (-graphWeightLaplacian w θ (fun v ↦ u v s) z) s := by
      intro z s hs
      have hd1 := (hH₁.2.1 z y s hs.1).hasDerivAt
      have hd2 := (hH₂.2.1 z y s hs.1).hasDerivAt
      have heq1 := hH₁.2.2.1 z y s hs.1
      have heq2 := hH₂.2.2.1 z y s hs.1
      rw [heatOp_def] at heq1 heq2
      have hb1 : ∀ v : V, ‖H₁ v y s‖ ≤ B₁ := fun v ↦ by
        rw [Real.norm_eq_abs]; exact hB₁ v y s ⟨hs.1.le, hs.2.le⟩
      have hb2 : ∀ v : V, ‖H₂ v y s‖ ≤ B₂ := fun v ↦ by
        rw [Real.norm_eq_abs]; exact hB₂ v y s ⟨hs.1.le, hs.2.le⟩
      have h_s1 : Summable (fun v : V ↦ w z v • (H₁ z y s - H₁ v y s)) :=
        summable_graphWeightLaplacian_terms hG.graphWeight hb1 z
      have h_s2 : Summable (fun v : V ↦ w z v • (H₂ z y s - H₂ v y s)) :=
        summable_graphWeightLaplacian_terms hG.graphWeight hb2 z
      have hlap_sub := graphWeightLaplacian_sub (w := w) (E := ℝ)
        (f := fun v ↦ H₁ v y s) (g := fun v ↦ H₂ v y s) θ z h_s1 h_s2
      have hu_slice : (fun v ↦ u v s) = (fun v ↦ H₁ v y s) - (fun v ↦ H₂ v y s) :=
        funext fun v ↦ congrFun (congrFun hu_def v) s
      have hu_fun : (fun τ : ℝ ↦ u z τ) = fun τ : ℝ ↦ H₁ z y τ - H₂ z y τ :=
        funext fun τ ↦ congrFun (congrFun hu_def z) τ
      have hval : deriv (fun τ : ℝ ↦ H₁ z y τ) s - deriv (fun τ : ℝ ↦ H₂ z y τ) s =
          -graphWeightLaplacian w θ ((fun v ↦ H₁ v y s) - (fun v ↦ H₂ v y s)) z := by
        rw [hlap_sub]; linarith
      rw [hu_fun, hu_slice, ← hval]
      exact hd1.sub hd2
    have hu_deriv_bdd : ∀ z : V, ∀ s ∈ Set.Ioo (0 : ℝ) T,
        |deriv (fun τ : ℝ ↦ u z τ) s| ≤ 2 * M * B := by
      intro z s hs
      rw [(hu_deriv_eq z s hs).deriv, abs_neg]
      have hb_u : ∀ v : V, ‖u v s‖ ≤ B := fun v ↦ by
        rw [Real.norm_eq_abs]; exact hu_bdd v s ⟨hs.1.le, hs.2.le⟩
      simpa [Real.norm_eq_abs] using
        norm_graphWeightLaplacian_le hG.graphWeight hG.weight_pos (f := fun v ↦ u v s) hb_u z
    have h_gronwall : ∀ n : ℕ, ∀ z : V, ∀ s ∈ Set.Icc (0 : ℝ) t,
        |u z s| ≤ B * ((2 * M * s) ^ n / (n.factorial : ℝ)) := by
      intro n
      induction n with
      | zero =>
        intro z s hs
        simpa using hu_bdd z s ⟨hs.1, hs.2.trans (by linarith [hT_eq])⟩
      | succ n ih =>
        intro z s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [hu_zero z, abs_zero]
          have := hbd.bound_pos
          positivity
        · have hsT : s < T := hs.2.trans_lt (by linarith [hT_eq])
          have h_int_d : IntervalIntegrable (fun τ : ℝ ↦ deriv (fun r ↦ u z r) τ)
              MeasureTheory.volume 0 s := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs0.le]
            refine MeasureTheory.Integrable.of_bound
              (aestronglyMeasurable_deriv (fun τ : ℝ ↦ u z τ) _) (2 * M * B) ?_
            refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
              (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
            rw [Real.norm_eq_abs]
            exact hu_deriv_bdd z τ ⟨hτ.1, hτ.2.trans hsT⟩
          have h_ftc_s : u z s = ∫ τ in (0 : ℝ)..s, deriv (fun r ↦ u z r) τ := by
            refine tendsto_nhds_unique (f := fun ε : ℝ ↦ u z s - u z ε)
              (l := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_
            · have h0 : Filter.Tendsto (fun ε : ℝ ↦ u z ε) (nhdsWithin 0 (Set.Ioi 0))
                  (nhds (u z 0)) :=
                ((hu_cont z).continuousWithinAt ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin
                  (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Set.Ioo_subset_Icc_self)
              rw [hu_zero z] at h0
              simpa using tendsto_const_nhds.sub h0
            · have h_eq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) s,
                  u z s - u z ε = ∫ τ in ε..s, deriv (fun r ↦ u z r) τ := by
                intro ε hε
                refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (f := fun r ↦ u z r) (f' := fun r ↦ deriv (fun τ ↦ u z τ) r)
                  (fun τ hτ ↦ ?_) ?_).symm
                · rw [Set.uIcc_of_le hε.2.le] at hτ
                  exact (hu_deriv_eq z τ ⟨lt_of_lt_of_le hε.1 hτ.1, hτ.2.trans_lt hsT⟩)
                    |>.differentiableAt.hasDerivAt
                · exact h_int_d.mono_set (by
                    rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hs0.le]
                    exact Set.Icc_subset_Icc hε.1.le le_rfl)
              refine Filter.Tendsto.congr'
                (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs0) fun ε hε ↦ (h_eq_eps ε hε).symm) ?_
              have h_cont_indef : ContinuousOn (fun a : ℝ ↦ ∫ τ in a..s, deriv (fun r ↦ u z r) τ)
                  (Set.Icc 0 s) := by
                have h_prim : ContinuousOn (fun a : ℝ ↦ ∫ τ in (0 : ℝ)..a, deriv (fun r ↦ u z r) τ)
                    (Set.Icc 0 s) :=
                  (intervalIntegral.continuousOn_primitive_Icc
                    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs0.le).mp h_int_d)).congr
                    fun a ha ↦ by
                      dsimp only
                      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                        ← intervalIntegral.integral_of_le ha.1]
                refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..s, deriv (fun r ↦ u z r) τ)).sub
                  h_prim).congr fun a ha ↦ ?_
                have h_add := intervalIntegral.integral_add_adjacent_intervals
                  (h_int_d.mono_set (by
                    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hs0.le]
                    exact Set.Icc_subset_Icc le_rfl ha.2))
                  (h_int_d.mono_set (by
                    rw [Set.uIcc_of_le ha.2, Set.uIcc_of_le hs0.le]
                    exact Set.Icc_subset_Icc ha.1 le_rfl))
                dsimp only [Pi.sub_apply]
                linarith
              exact (h_cont_indef.continuousWithinAt ⟨le_rfl, hs0.le⟩).mono_of_mem_nhdsWithin
                (Filter.mem_of_superset (Ioo_mem_nhdsGT hs0) Set.Ioo_subset_Icc_self)
          rw [h_ftc_s, intervalIntegral.integral_of_le hs0.le, ← Real.norm_eq_abs]
          let μs : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 s)
          have h_dom_int : MeasureTheory.Integrable
              (fun τ : ℝ ↦ 2 * M * B * ((2 * M * τ) ^ n / (n.factorial : ℝ))) μs := by
            have hc_cont : Continuous
                (fun τ : ℝ ↦ 2 * M * B * ((2 * M * τ) ^ n / (n.factorial : ℝ))) := by fun_prop
            exact (hc_cont.intervalIntegrable 0 s).1
          refine (MeasureTheory.norm_integral_le_of_norm_le h_dom_int ?_).trans ?_
          · dsimp only [μs]
            rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
              MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
            refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
            have hτt : τ ∈ Set.Icc (0 : ℝ) t := ⟨hτ.1.le, hτ.2.le.trans hs.2⟩
            have hih_τ : ∀ v : V, ‖u v τ‖ ≤ B * ((2 * M * τ) ^ n / (n.factorial : ℝ)) :=
              fun v ↦ by rw [Real.norm_eq_abs]; exact ih v τ hτt
            rw [Real.norm_eq_abs, (hu_deriv_eq z τ ⟨hτ.1, hτ.2.trans hsT⟩).deriv, abs_neg]
            calc |graphWeightLaplacian w θ (fun v ↦ u v τ) z|
                ≤ 2 * M * (B * ((2 * M * τ) ^ n / (n.factorial : ℝ))) := by
                  simpa [Real.norm_eq_abs] using
                    norm_graphWeightLaplacian_le hG.graphWeight hG.weight_pos
                      (f := fun v ↦ u v τ) hih_τ z
              _ = 2 * M * B * ((2 * M * τ) ^ n / (n.factorial : ℝ)) := by ring
          · rw [← intervalIntegral.integral_of_le hs0.le]
            have h_rw : (fun τ : ℝ ↦ 2 * M * B * ((2 * M * τ) ^ n / (n.factorial : ℝ))) =
                fun τ : ℝ ↦ (B * (2 * M) ^ (n + 1) / (n.factorial : ℝ)) * τ ^ n := funext fun τ ↦ by
              rw [pow_succ, mul_pow]; ring
            have h_deriv_pow : ∀ (m : ℕ) (τ : ℝ),
                HasDerivAt (fun r : ℝ ↦ r ^ (m + 1)) (((m : ℝ) + 1) * τ ^ m) τ := by
              intro m
              induction m with
              | zero =>
                intro τ
                simpa using hasDerivAt_id' τ
              | succ m ihm =>
                intro τ
                have h_mul := (hasDerivAt_id' τ).mul (ihm τ)
                convert h_mul using 1
                · ext r; simp only [Pi.mul_apply]; ring
                · push_cast; ring
            have h_int_pow : (∫ τ in (0 : ℝ)..s, τ ^ n) = s ^ (n + 1) / ((n : ℝ) + 1) := by
              have hd_pow : ∀ τ ∈ Set.uIcc (0 : ℝ) s,
                  HasDerivAt (fun r : ℝ ↦ r ^ (n + 1) / ((n : ℝ) + 1)) (τ ^ n) τ := by
                intro τ _
                have h1 := (h_deriv_pow n τ).div_const ((n : ℝ) + 1)
                have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
                convert h1 using 1
                field_simp
              have hc_pow : IntervalIntegrable (fun τ : ℝ ↦ τ ^ n) MeasureTheory.volume 0 s :=
                (by fun_prop : Continuous fun τ : ℝ ↦ τ ^ n).intervalIntegrable 0 s
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_pow hc_pow,
                zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
            rw [h_rw, intervalIntegral.integral_const_mul, h_int_pow, Nat.factorial_succ]
            push_cast
            have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            rw [mul_pow, mul_pow]
            field_simp
            exact le_of_eq (by ring)
    have h_tend_zero : Filter.Tendsto (fun n : ℕ ↦ B * ((2 * M * t) ^ n / (n.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using ((Real.summable_pow_div_factorial (2 * M * t)).tendsto_atTop_zero).const_mul B
    have h_le_zero : |u x t| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds h_tend_zero fun n ↦
        h_gronwall n x t ⟨ht, le_rfl⟩
    have hux : u x t = 0 := abs_nonpos_iff.mp h_le_zero
    rw [hu_def] at hux
    exact sub_eq_zero.mp hux

end HeatKernelUniqueness

/-! ### 2. Theorem 1 / Theorem 8: Parametrix Construction of the Heat Kernel -/

section ParametrixTheorem

/-- The alternating Neumann series
$F(x, y; t) = \sum_{\ell=1}^\infty (-1)^\ell (L_{G,x} H)^{*\ell}(x, y; t)$
associated to a parametrix $H$ (Eq. (14), `main.tex:676`). -/
noncomputable def parametrixNeumannSeries {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  neumannConvSeries θ (heatOp w θ H) x y t

lemma parametrixNeumannSeries_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    parametrixNeumannSeries w θ H x y t = neumannConvSeries θ (heatOp w θ H) x y t := by rfl

/-- The parametrix heat kernel candidate
$\tilde{H}(x, y; t) := H(x, y; t) + (H * F)(x, y; t)$ for $t > 0$ and
$\tilde{H}(x, y; 0) := H(x, y; 0)$ (Eq. (15), `main.tex:684`). -/
noncomputable def parametrixHeatKernel {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  if t ≤ 0 then H x y 0 else H x y t + graphConv θ H (parametrixNeumannSeries w θ H) x y t

lemma parametrixHeatKernel_of_pos {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) {t : ℝ} (ht : 0 < t) :
    parametrixHeatKernel w θ H x y t =
      H x y t + graphConv θ H (parametrixNeumannSeries w θ H) x y t :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

lemma parametrixHeatKernel_zero {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) :
    parametrixHeatKernel w θ H x y 0 = H x y 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h

private lemma factorial_div_add_factorial_le_inv_factorial_pt (k n : ℕ) :
    (k.factorial : ℝ) / ((k + n).factorial : ℝ) ≤ 1 / (n.factorial : ℝ) := by
  have hmul : k.factorial * n.factorial ≤ (k + n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n)
    rw [Nat.add_sub_cancel_left] at h
    have hpos := Nat.choose_pos (Nat.le_add_right k n)
    nlinarith
  have hcast : (k.factorial : ℝ) * (n.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
    exact_mod_cast hmul
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hcast

/-- **Theorem 1 / Theorem 8 (Uniform convergence on compact subsets of $V \times V \times
[0, \infty)$)**: for any parametrix $H$ of order $k \ge 0$, the alternating Neumann series
$F(x, y; t) = \sum_{\ell=1}^\infty (-1)^\ell (L_{G,x} H)^{*\ell}(x, y; t)$ converges
absolutely and uniformly on every compact subset $K \subseteq V \times V \times [0, \infty)$. -/
theorem tendstoUniformlyOn_parametrixNeumannSeries_of_isCompact {V : Type*}
    [TopologicalSpace V] {w : V → V → ℝ} {θ : V → ℝ} {k : ℕ}
    [hG : IsInfiniteWeightedGraph V w θ] {H : V → V → ℝ → ℝ}
    (hH : IsParametrix w θ k H) {K : Set (V × V × ℝ)}
    (hK_sub : K ⊆ Set.univ ×ˢ (Set.univ ×ˢ Set.Ici (0 : ℝ))) (hK_comp : IsCompact K) :
    TendstoUniformlyOn
      (fun N (p : V × V × ℝ) ↦
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n p.1 p.2.1 p.2.2)
      (fun p : V × V × ℝ ↦ parametrixNeumannSeries w θ H p.1 p.2.1 p.2.2)
      Filter.atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  · have hc : Countable V := hG.countable
    have hθ : ∀ z, 0 < θ z := hG.weight_pos
    have ht_bdd : BddAbove ((fun p : V × V × ℝ ↦ p.2.2) '' K) :=
      (hK_comp.image (continuous_snd.comp continuous_snd)).bddAbove
    let t₁ : ℝ := sSup ((fun p : V × V × ℝ ↦ p.2.2) '' K)
    let t₀ : ℝ := max t₁ 1 + 1
    have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith [le_max_right t₁ 1]
    obtain ⟨M₁, hM₁_spec⟩ := hH.heatOp_l1_left_bdd ht₀
    obtain ⟨C, hC_spec⟩ := hH.heatOp_bound ht₀
    obtain ⟨p₀, hp₀⟩ := hKne
    have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ heatOp w θ H z p₀.2.1 (t₀ / 2))).trans
      (hM₁_spec p₀.2.1 (t₀ / 2) ⟨by linarith, by linarith⟩).2
    have hC : 0 ≤ C := by
      have h0 := (abs_nonneg (heatOp w θ H p₀.1 p₀.2.1 (t₀ / 2))).trans
        (hC_spec p₀.1 p₀.2.1 (t₀ / 2) ⟨by linarith, by linarith⟩)
      have hpow : 0 < (t₀ / 2) ^ k := pow_pos (by linarith) k
      nlinarith
    let B : ℝ := C * t₀ ^ k
    let maj : ℕ → ℝ := fun m ↦ B * ((t₀ * M₁) ^ (m + 1) / ((m + 1).factorial : ℝ))
    have hsumm_maj : Summable maj :=
      ((summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable (t₀ * M₁))).mul_left B
    let u : ℕ → V × V × ℝ → ℝ := fun n p ↦
      (-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n p.1 p.2.1 p.2.2
    have hu_tail_le : ∀ m : ℕ, ∀ p ∈ K, ‖u (m + 1) p‖ ≤ maj m := by
      intro m p hp
      have hp0 : 0 ≤ p.2.2 := (hK_sub hp).2.2
      rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
      · have h_it0 : iterConv θ (heatOp w θ H) (m + 1) p.1 p.2.1 p.2.2 = 0 := by
          rw [← hp_zero, iterConv_succ, graphConv_def, intervalIntegral.integral_same]
        dsimp only [u, maj]
        rw [h_it0, mul_zero, norm_zero]
        positivity
      · have hle_t₁ : p.2.2 ≤ t₁ := le_csSup ht_bdd ⟨p, hp, rfl⟩
        have hlt_t₀ : p.2.2 < t₀ := by dsimp [t₀]; linarith [le_max_left t₁ 1]
        dsimp only [u, maj]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |iterConv θ (heatOp w θ H) (m + 1) p.1 p.2.1 p.2.2|
            ≤ C * M₁ ^ (m + 1) * ((k.factorial : ℝ) / ((k + (m + 1)).factorial : ℝ)) *
                p.2.2 ^ (k + (m + 1)) :=
              abs_iterConv_le hθ (fun y s hs ↦ (hM₁_spec y s hs).1)
                (fun y s hs ↦ (hM₁_spec y s hs).2) hC_spec
                (fun a b ↦ (hH.continuousOn_heatOp a b).mono fun _ hs ↦ hs.1)
                (m + 1) p.1 p.2.1 ⟨hp_pos, hlt_t₀⟩
          _ ≤ C * M₁ ^ (m + 1) * (1 / ((m + 1).factorial : ℝ)) * t₀ ^ (k + (m + 1)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (factorial_div_add_factorial_le_inv_factorial_pt k (m + 1)) (by positivity))
                (pow_le_pow_left₀ hp_pos.le hlt_t₀.le _) (by positivity) (by positivity)
          _ = B * ((t₀ * M₁) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              dsimp only [B]
              rw [pow_add, mul_pow]
              ring
    have hunif_tail :=
      Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hsumm_maj hu_tail_le)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_tail ε hε)
    refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 2, fun N hN p hp ↦ ?_⟩
    have h_summ_tail : Summable (fun m : ℕ ↦ u (m + 1) p) :=
      Summable.of_norm_bounded hsumm_maj fun m ↦ hu_tail_le m p hp
    have h_summ : Summable (fun n : ℕ ↦ u n p) := (summable_nat_add_iff 1).mp h_summ_tail
    have h_sum_eq : (∑ n ∈ Finset.range N, u n p) =
        (∑ m ∈ Finset.range (N - 1), u (m + 1) p) + u 0 p := by
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← hN1, Finset.sum_range_succ']
    have h_tsum_eq : parametrixNeumannSeries w θ H p.1 p.2.1 p.2.2 =
        u 0 p + ∑' m : ℕ, u (m + 1) p := by
      rw [parametrixNeumannSeries_def, neumannConvSeries_def]
      exact h_summ.tsum_eq_zero_add
    have h_dist_eq : dist (parametrixNeumannSeries w θ H p.1 p.2.1 p.2.2)
          (∑ n ∈ Finset.range N, u n p) =
        dist (∑' m : ℕ, u (m + 1) p) (∑ m ∈ Finset.range (N - 1), u (m + 1) p) := by
      rw [h_sum_eq, h_tsum_eq, Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    rw [h_dist_eq]
    refine hs₀ (Finset.range (N - 1)) (fun m hm ↦ Finset.mem_range.mpr ?_) p hp
    have hle := Finset.le_sup (f := id) hm
    dsimp only [id] at hle
    omega

/-- Uniform pointwise bound $|F(x, y; t)| \le C \exp(M_1 t_0) t^k$
on $V \times V \times (0, t_0)$. -/
theorem abs_parametrixNeumannSeries_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      |parametrixNeumannSeries w θ H x y t| ≤ C₂ * t ^ k := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  obtain ⟨M₁, hM₁_spec⟩ := hH.heatOp_l1_left_bdd ht₀
  obtain ⟨C, hC_spec⟩ := hH.heatOp_bound ht₀
  let x₀ : V := hG.infinite.nonempty.some
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ heatOp w θ H z x₀ (t₀ / 2))).trans
    (hM₁_spec x₀ (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩).2
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (heatOp w θ H x₀ x₀ (t₀ / 2))).trans
      (hC_spec x₀ x₀ (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩)
    have hpow : 0 < (t₀ / 2) ^ k := pow_pos (half_pos ht₀) k
    nlinarith
  refine ⟨C * Real.exp (M₁ * t₀), by positivity, fun u v s hs ↦ ?_⟩
  rw [parametrixNeumannSeries_def, neumannConvSeries_def]
  have hsumm := summable_norm_iterConv hθ
    (fun y' τ hτ ↦ (hM₁_spec y' τ hτ).1) (fun y' τ hτ ↦ (hM₁_spec y' τ hτ).2)
    hC_spec (fun a b ↦ (hH.continuousOn_heatOp a b).mono fun _ h ↦ h.1) u v hs
  have hts := tsum_abs_iterConv_le hθ
    (fun y' τ hτ ↦ (hM₁_spec y' τ hτ).1) (fun y' τ hτ ↦ (hM₁_spec y' τ hτ).2)
    hC_spec (fun a b ↦ (hH.continuousOn_heatOp a b).mono fun _ h ↦ h.1) u v hs
  have h_norm_eq : (∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n u v s‖) =
      ∑' n : ℕ, |iterConv θ (heatOp w θ H) n u v s| :=
    tsum_congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n u v s|
      ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n u v s‖ :=
        norm_tsum_le_tsum_norm
          (f := fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * iterConv θ (heatOp w θ H) n u v s)
          (hsumm.congr fun n ↦ by simp [Real.norm_eq_abs])
    _ = ∑' n : ℕ, |iterConv θ (heatOp w θ H) n u v s| := h_norm_eq
    _ ≤ C * s ^ k * Real.exp (M₁ * s) := hts
    _ ≤ C * Real.exp (M₁ * t₀) * s ^ k := by
        have hexp : Real.exp (M₁ * s) ≤ Real.exp (M₁ * t₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hM₁)
        calc C * s ^ k * Real.exp (M₁ * s)
            ≤ C * s ^ k * Real.exp (M₁ * t₀) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (pow_nonneg hs.1.le k))
          _ = C * Real.exp (M₁ * t₀) * s ^ k := by ring

/-- **Small-time asymptotic bound** (Eq. (15), `main.tex:684`): for a parametrix $H$
of order $k \ge 0$, $|(H * F)(x, y; t)| \le C' t^{k+1} = O(t^{k+1})$ as $t \to 0^+$. -/
theorem abs_graphConv_parametrixNeumannSeries_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y : V, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      |graphConv θ H (parametrixNeumannSeries w θ H) x y t| ≤ C' * t ^ (k + 1) := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  obtain ⟨M_H, hM_H_spec⟩ := hH.l1_right_bdd ht₀
  obtain ⟨C₂, hC₂, hF_pt⟩ := abs_parametrixNeumannSeries_le hH ht₀
  let x₀ : V := hG.infinite.nonempty.some
  have hM_H : 0 ≤ M_H := (lpThetaNorm_nonneg θ 1 (fun z ↦ H x₀ z (t₀ / 2))).trans
    (hM_H_spec x₀ (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩)
  refine ⟨M_H * C₂ * ((0 : ℕ).factorial * k.factorial / ((0 + k + 1).factorial : ℝ)),
    by positivity, fun x y t ht ↦ ?_⟩
  have h_le := abs_graphConv_le (p := 1) (q := ∞) (fun z ↦ (hθ z).le)
    (F₁ := H) (F₂ := parametrixNeumannSeries w θ H) (t₀ := t₀) (C₁ := M_H) (C₂ := C₂)
    (k := 0) (l := k)
    (fun u s hs ↦ hH.inLpTheta_right u hs.1)
    (fun v s hs ↦ inLpTheta_top_of_bdd hθ (B := C₂ * s ^ k)
      (fun z ↦ by rw [Real.norm_eq_abs]; exact hF_pt z v s hs))
    (fun u s hs ↦ by simpa using hM_H_spec u s hs)
    (fun v s hs ↦ lpThetaNorm_top_le hθ (mul_nonneg hC₂ (pow_nonneg hs.1.le k))
      (fun z ↦ by rw [Real.norm_eq_abs]; exact hF_pt z v s hs))
    (x := x) (y := y) ht.1 ht.2
  simpa only [zero_add] using h_le

private lemma heatOp_parametrixHeatKernel_eq_zero {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {M : ℝ} {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H) (x y : V) {t : ℝ} (ht : 0 < t) :
    heatOp w θ (parametrixHeatKernel w θ H) x y t = 0 := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  have hF_cont : ∀ u v : V,
      ContinuousOn (fun s ↦ parametrixNeumannSeries w θ H u v s) (Set.Ioi 0) :=
    fun u v ↦ continuousOn_neumannConvSeries hθ
      (fun w' s hs ↦ (hH.heatOp_l1_left_bdd (t₀ := s + 1) (by linarith)).choose_spec w' s
        ⟨hs, by linarith⟩ |>.1)
      (fun t₀ ht₀ ↦ let ⟨M₁, hM₁⟩ := hH.heatOp_l1_left_bdd ht₀; ⟨M₁, fun w' s hs ↦ (hM₁ w' s hs).2⟩)
      (fun t₀ ht₀ ↦ hH.heatOp_bound ht₀)
      (fun a b ↦ hH.continuousOn_heatOp a b) u v
  have hF_bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B_f : ℝ, ∀ u v : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |parametrixNeumannSeries w θ H u v s| ≤ B_f := by
    intro t₀ ht₀
    obtain ⟨C₂, hC₂, hF_pt⟩ := abs_parametrixNeumannSeries_le hH ht₀
    refine ⟨C₂ * t₀ ^ k, fun u v s hs ↦ (hF_pt u v s hs).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le k) hC₂
  rw [heatOp_def]
  have h_slice : (fun z ↦ parametrixHeatKernel w θ H z y t) =
      (fun z ↦ H z y t) + (fun z ↦ graphConv θ H (parametrixNeumannSeries w θ H) z y t) :=
    funext fun z ↦ parametrixHeatKernel_of_pos w θ H z y ht
  have h_ev : (fun s ↦ parametrixHeatKernel w θ H x y s) =ᶠ[nhds t]
      fun s ↦ H x y s + graphConv θ H (parametrixNeumannSeries w θ H) x y s :=
    Filter.eventually_of_mem
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (show t ∈ Set.Ioi (0 : ℝ) from ht))
      fun s hs ↦ parametrixHeatKernel_of_pos w θ H x y hs
  have h_lap : graphWeightLaplacian w θ (fun z ↦ parametrixHeatKernel w θ H z y t) x =
      graphWeightLaplacian w θ (fun z ↦ H z y t) x +
        graphWeightLaplacian w θ
          (fun z ↦ graphConv θ H (parametrixNeumannSeries w θ H) z y t) x := by
    rw [h_slice]
    have h_summ_H : Summable (fun z : V ↦ w x z • (H x y t - H z y t)) := by
      have hw := hG.graphWeight
      have hl1_y := (inLpTheta_one_iff hθ_nn (fun z ↦ H z y t)).mp (hH.inLpTheta_left y ht)
      have hw_x : Summable (fun z : V ↦ w x z * |H x y t|) :=
        (hw.summable x).mul_right |H x y t|
      have hw_z : Summable (fun z : V ↦ w x z * |H z y t|) :=
        Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hw.nonneg x z) (abs_nonneg _))
          (fun z ↦ calc w x z * |H z y t|
              ≤ (M * θ z) * |H z y t| :=
                mul_le_mul_of_nonneg_right (weight_le_mul_theta_right M hw hθ x z) (abs_nonneg _)
            _ = M * (‖H z y t‖ * θ z) := by rw [Real.norm_eq_abs]; ring)
          (hl1_y.mul_left M)
      refine Summable.of_norm_bounded (hw_x.add hw_z) fun z ↦ ?_
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x z)]
      exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.nonneg x z)).trans_eq (by ring)
    obtain ⟨C', _, hC'⟩ :=
      abs_graphConv_parametrixNeumannSeries_le hH (t₀ := t + 1) (by linarith)
    refine graphWeightLaplacian_add (w := w) (E := ℝ)
      (f := fun z ↦ H z y t)
      (g := fun z ↦ graphConv θ H (parametrixNeumannSeries w θ H) z y t) θ x
      h_summ_H
      (summable_graphWeightLaplacian_terms hG.graphWeight
        (f := fun z ↦ graphConv θ H (parametrixNeumannSeries w θ H) z y t)
        (B := C' * t ^ (k + 1))
        (fun z ↦ by rw [Real.norm_eq_abs]; exact hC' z y t ⟨ht, by linarith⟩) x)
  have h_deriv : deriv (fun s ↦ parametrixHeatKernel w θ H x y s) t =
      deriv (fun s ↦ H x y s) t +
        deriv (fun s ↦ graphConv θ H (parametrixNeumannSeries w θ H) x y s) t := by
    rw [Filter.EventuallyEq.deriv_eq h_ev]
    exact deriv_add (hH.differentiableAt x y ht)
      (hasDerivAt_graphConv_parametrix hH hF_cont hF_bdd x y ht).differentiableAt
  have h_L : graphWeightLaplacian w θ (fun z ↦ parametrixHeatKernel w θ H z y t) x +
      deriv (fun s ↦ parametrixHeatKernel w θ H x y s) t =
      heatOp w θ H x y t + heatOp w θ (graphConv θ H (parametrixNeumannSeries w θ H)) x y t := by
    rw [h_lap, h_deriv, heatOp_def, heatOp_def]
    exact add_add_add_comm _ _ _ _
  rw [h_L, heatOp_graphConv (M := M) hH hF_cont hF_bdd x y ht]
  let K : V → V → ℝ → ℝ := heatOp w θ H
  have h_conv_neumann : graphConv θ K (parametrixNeumannSeries w θ H) x y t =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ K (n + 1) x y t :=
    graphConv_neumannConvSeries_eq (k := k) hθ
      (fun v s hs ↦ (hH.heatOp_l1_left_bdd (t₀ := s + 1) (by linarith)).choose_spec v s
        ⟨hs, by linarith⟩ |>.1)
      (fun t₀ ht₀ ↦ let ⟨M₁, hM₁⟩ := hH.heatOp_l1_left_bdd ht₀; ⟨M₁, fun v s hs ↦ (hM₁ v s hs).2⟩)
      (fun t₀ ht₀ ↦ hH.heatOp_bound ht₀)
      (fun a b ↦ hH.continuousOn_heatOp a b) x y ht
  have h_summ_F : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * iterConv θ K n x y t) := by
    obtain ⟨M₁, hM₁⟩ := hH.heatOp_l1_left_bdd (t₀ := t + 1) (by linarith)
    obtain ⟨C, hC⟩ := hH.heatOp_bound (t₀ := t + 1) (by linarith)
    have hsumm := summable_norm_iterConv (k := k) hθ
      (fun v s hs ↦ (hM₁ v s hs).1)
      (fun v s hs ↦ (hM₁ v s hs).2)
      hC
      (fun a b ↦ (hH.continuousOn_heatOp a b).mono fun _ h ↦ h.1)
      x y ⟨ht, by linarith⟩
    exact Summable.of_norm (hsumm.congr fun n ↦ by dsimp only [K]; simp [Real.norm_eq_abs])
  have h_F_split : parametrixNeumannSeries w θ H x y t =
      -K x y t - ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ K (n + 1) x y t := by
    rw [parametrixNeumannSeries_def, neumannConvSeries_def, h_summ_F.tsum_eq_zero_add]
    have h0 : (-1 : ℝ) ^ (0 + 1) * iterConv θ K 0 x y t = -K x y t := by
      rw [iterConv_zero]; ring
    have h_tail : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1 + 1) * iterConv θ K (n + 1) x y t) =
        -(∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ K (n + 1) x y t) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ]; ring
    rw [h0, h_tail]; ring
  rw [h_conv_neumann, h_F_split]
  dsimp only [K]
  ring

/-- **Verification of the heat kernel criteria** (Theorem 1 / Theorem 8): under `(G1)` and `(G2)`,
for any parametrix $H$, $\tilde{H} = H + H * F$ satisfies `IsHeatKernel w θ`. -/
theorem isHeatKernel_parametrixHeatKernel {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {M η : ℝ} {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    [HasVertexWeightLowerBound θ η]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H) :
    IsHeatKernel w θ (parametrixHeatKernel w θ H) := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hF_cont : ∀ x y : V,
      ContinuousOn (fun s ↦ parametrixNeumannSeries w θ H x y s) (Set.Ioi 0) :=
    fun x y ↦ continuousOn_neumannConvSeries hθ
      (fun v s hs ↦ (hH.heatOp_l1_left_bdd (t₀ := s + 1) (by linarith)).choose_spec v s
        ⟨hs, by linarith⟩ |>.1)
      (fun t₀ ht₀ ↦ let ⟨M₁, hM₁⟩ := hH.heatOp_l1_left_bdd ht₀; ⟨M₁, fun v s hs ↦ (hM₁ v s hs).2⟩)
      (fun t₀ ht₀ ↦ hH.heatOp_bound ht₀)
      (fun a b ↦ hH.continuousOn_heatOp a b) x y
  have hF_bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B_f : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |parametrixNeumannSeries w θ H x y s| ≤ B_f := by
    intro t₀ ht₀
    obtain ⟨C₂, hC₂, hF_pt⟩ := abs_parametrixNeumannSeries_le hH ht₀
    refine ⟨C₂ * t₀ ^ k, fun x y s hs ↦ (hF_pt x y s hs).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le k) hC₂
  have h_diff : ∀ x y : V, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ parametrixHeatKernel w θ H x y s) t := by
    intro x y t ht
    have h_ev : (fun s ↦ parametrixHeatKernel w θ H x y s) =ᶠ[nhds t]
        fun s ↦ H x y s + graphConv θ H (parametrixNeumannSeries w θ H) x y s :=
      Filter.eventually_of_mem
        ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (show t ∈ Set.Ioi (0 : ℝ) from ht))
        fun s hs ↦ parametrixHeatKernel_of_pos w θ H x y hs
    exact ((hH.differentiableAt x y ht).add
      (hasDerivAt_graphConv_parametrix hH hF_cont hF_bdd x y ht).differentiableAt)
      |>.congr_of_eventuallyEq h_ev
  have h_cont_zero : ∀ x y : V,
      ContinuousWithinAt (fun s : ℝ ↦ parametrixHeatKernel w θ H x y s) (Set.Ici 0) 0 := by
    intro x y
    have h_rem_zero : ContinuousWithinAt
        (fun s : ℝ ↦ parametrixHeatKernel w θ H x y s - H x y s) (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, parametrixHeatKernel_zero, sub_self, Metric.tendsto_nhdsWithin_nhds]
      obtain ⟨C', hC', hC'_spec⟩ := abs_graphConv_parametrixNeumannSeries_le hH zero_lt_one
      intro ε hε
      let δ : ℝ := min 1 (ε / (C' + 1))
      refine ⟨δ, lt_min zero_lt_one (div_pos hε (by linarith)), fun s hs hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      rcases eq_or_lt_of_le hs with rfl | hs0
      · simp [parametrixHeatKernel_zero, hε]
      · have hs_lt_δ : s < δ := by simpa [abs_of_pos hs0] using hdist
        have hs_lt_1 : s < 1 := (lt_min_iff.mp hs_lt_δ).1
        have hs_lt_eps : s < ε / (C' + 1) := (lt_min_iff.mp hs_lt_δ).2
        rw [parametrixHeatKernel_of_pos w θ H x y hs0, add_sub_cancel_left]
        calc |graphConv θ H (parametrixNeumannSeries w θ H) x y s|
            ≤ C' * s ^ (k + 1) := hC'_spec x y s ⟨hs0, hs_lt_1⟩
          _ ≤ C' * s ^ 1 := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hs0.le hs_lt_1.le (Nat.le_add_left 1 k)) hC'
          _ = C' * s := by ring
          _ < (C' + 1) * (ε / (C' + 1)) := by nlinarith
          _ = ε := mul_div_cancel₀ ε (by linarith)
    have h_sum := (hH.continuousOn x y 0 le_rfl).add h_rem_zero
    exact h_sum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (add_sub_cancel _ _).symm)
      (add_sub_cancel _ _).symm
  refine ⟨?_, h_diff, ?_, ?_, ?_, ?_⟩
  · intro x y t ht
    rcases eq_or_lt_of_le ht with rfl | ht0
    · exact h_cont_zero x y
    · exact ((h_diff x y t ht0).continuousAt).continuousWithinAt
  · intro x y t ht
    exact heatOp_parametrixHeatKernel_eq_zero (M := M) hH x y ht
  · intro x y
    rw [parametrixHeatKernel_zero, hH.at_zero x y]
  · intro x y
    rw [← hH.at_zero x y, ← parametrixHeatKernel_zero w θ H x y]
    exact (h_cont_zero x y).mono Set.Ioi_subset_Ici_self
  · intro T hT
    obtain ⟨B_H, hB_H⟩ := hH.pt_bdd (η := η) (T := T) hT
    obtain ⟨C', hC', hC'_spec⟩ :=
      abs_graphConv_parametrixNeumannSeries_le hH (t₀ := T + 1) (by linarith)
    refine ⟨max B_H 0 + C' * T ^ (k + 1), fun x y t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [parametrixHeatKernel_zero]
      have hb0 := (hB_H x y 0 ⟨le_rfl, hT.le⟩).trans (le_max_left B_H 0)
      have hc0 : 0 ≤ C' * T ^ (k + 1) := by positivity
      linarith
    · rw [parametrixHeatKernel_of_pos w θ H x y ht0]
      have hb := (hB_H x y t ht).trans (le_max_left B_H 0)
      have hc := (hC'_spec x y t ⟨ht0, by linarith [ht.2]⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 (k + 1)) hC')
      exact (abs_add_le _ _).trans (add_le_add hb hc)

/-- **Main Theorem (Theorem 1 / Theorem 8, `main.tex:174–195, 673–694`)**:
under `(G1)` and `(G2)`, let $H$ be a parametrix of order $k \ge 0$ for
$L_G = \Delta_G + \partial_t$, and let
$F(x, y; t) = \sum_{\ell=1}^\infty (-1)^\ell (L_{G,x} H)^{*\ell}(x, y; t)$. Then the heat kernel
$H_G$ on $G$ is given by $H_G(x, y; t) = H(x, y; t) + (H * F)(x, y; t)$ for all $t > 0$
(and $H_G(x, y; 0) = H(x, y; 0)$). -/
theorem heatKernel_eq_parametrixHeatKernel {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {M η : ℝ} {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    [HasVertexWeightLowerBound θ η]
    {H H_G : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H) (hHG : IsHeatKernel w θ H_G)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    H_G x y t = H x y t + graphConv θ H (parametrixNeumannSeries w θ H) x y t := by
  rw [← parametrixHeatKernel_of_pos w θ H x y ht]
  exact heatKernel_eq_of_isHeatKernel (M := M) hHG
    (isHeatKernel_parametrixHeatKernel (M := M) (η := η) hH) x y ht.le

end ParametrixTheorem

/-! ### 3. Section 1.2.2 & Section 1.2.5: Parametrix Independence and Varying Weights -/

section Applications

/-- **Section 1.2.2 (Uniqueness across parametrices)**: under `(G1)` and `(G2)`, any two
parametrices $H_1$ and $H_2$ for the same weighted graph $(V, w, \theta)$ produce the exact same
heat kernel. -/
theorem parametrixHeatKernel_eq_of_isParametrix {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {M η : ℝ} {k₁ k₂ : ℕ} [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    [HasVertexWeightLowerBound θ η]
    {H₁ H₂ : V → V → ℝ → ℝ} (hH₁ : IsParametrix w θ k₁ H₁) (hH₂ : IsParametrix w θ k₂ H₂)
    (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    parametrixHeatKernel w θ H₁ x y t = parametrixHeatKernel w θ H₂ x y t :=
  heatKernel_eq_of_isHeatKernel (M := M)
    (isHeatKernel_parametrixHeatKernel (M := M) (η := η) hH₁)
    (isHeatKernel_parametrixHeatKernel (M := M) (η := η) hH₂) x y ht

/-- **Section 1.2.5 (Varying edge weights)**: when $H_{G,w}$ is a parametrix of order $k$ for
the perturbed edge weights $w'$, the difference of heat kernels satisfies
$H_{G,w'}(x, y; t) - H_{G,w}(x, y; t) = (H_{G,w} * F_{w'})(x, y; t)$. -/
theorem edgeWeightPerturbation_heatKernel_formula {V : Type*} {w' : V → V → ℝ} {θ : V → ℝ}
    {M' η : ℝ} {k : ℕ} [hG' : IsInfiniteWeightedGraph V w' θ] [IsLaplacianBounded w' θ M']
    [HasVertexWeightLowerBound θ η]
    {H_w H_w' : V → V → ℝ → ℝ}
    (hHw_param : IsParametrix w' θ k H_w) (hHw' : IsHeatKernel w' θ H_w')
    (x y : V) {t : ℝ} (ht : 0 < t) :
    H_w' x y t - H_w x y t =
      graphConv θ H_w (parametrixNeumannSeries w' θ H_w) x y t := by
  have h := heatKernel_eq_parametrixHeatKernel (M := M') (η := η) hHw_param hHw' x y ht
  linarith

/-- **Section 1.2.5 (Vertex-weight rescaled kernel)**: for vertex weights $\theta, \theta' > 0$,
the rescaled seed $\tilde{H}(x, y; t) := \sqrt{\frac{\theta(x)\theta(y)}{\theta'(x)\theta'(y)}}
H_{G,\theta}(x, y; t)$ (`main.tex:315`). -/
noncomputable def vertexWeightRescaledKernel {V : Type*} (θ θ' : V → ℝ)
    (H : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  Real.sqrt ((θ x * θ y) / (θ' x * θ' y)) * H x y t

lemma vertexWeightRescaledKernel_zero {V : Type*} {θ θ' : V → ℝ}
    (hθ : ∀ x, 0 < θ x) (hθ' : ∀ x, 0 < θ' x)
    {H : V → V → ℝ → ℝ}
    (hH0 : ∀ x y : V, H x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0)
    (x y : V) :
    vertexWeightRescaledKernel θ θ' H x y 0 =
      by classical exact if x = y then (θ' x)⁻¹ else 0 := by
  classical
  dsimp only [vertexWeightRescaledKernel]
  rw [hH0 x y]
  split_ifs with hxy
  · subst hxy
    have h1 : 0 < θ x := hθ x
    have h2 : 0 < θ' x := hθ' x
    have h_sq : (θ x * θ x) / (θ' x * θ' x) = (θ x / θ' x) ^ 2 := by ring
    rw [h_sq, Real.sqrt_sq (div_nonneg h1.le h2.le)]
    field_simp [h1.ne', h2.ne']
  · simp

theorem vertexWeightRescaledKernel_heatKernel_formula {V : Type*} {w : V → V → ℝ}
    {θ θ' : V → ℝ} {M' η' : ℝ} {k : ℕ}
    [hG' : IsInfiniteWeightedGraph V w θ'] [IsLaplacianBounded w θ' M']
    [HasVertexWeightLowerBound θ' η']
    {H_θ H_θ' : V → V → ℝ → ℝ}
    (h_rescaled_param : IsParametrix w θ' k (vertexWeightRescaledKernel θ θ' H_θ))
    (hHθ' : IsHeatKernel w θ' H_θ')
    (x y : V) {t : ℝ} (ht : 0 < t) :
    H_θ' x y t = vertexWeightRescaledKernel θ θ' H_θ x y t +
      graphConv θ' (vertexWeightRescaledKernel θ θ' H_θ)
        (parametrixNeumannSeries w θ' (vertexWeightRescaledKernel θ θ' H_θ)) x y t :=
  heatKernel_eq_parametrixHeatKernel (M := M') (η := η') h_rescaled_param hHθ' x y ht

end Applications

end Papers.arxiv_2404_11535
