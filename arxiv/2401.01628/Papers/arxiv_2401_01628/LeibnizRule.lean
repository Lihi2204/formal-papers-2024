module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Lebesgue Measure Leibniz Rule

Formalization of Theorem 2.1 (`\label{th:Leibniz rule}`, eq. `\ref{th:lebesgue}`) from Sajal
Chakroborty, Ram Iyer, and A. Alexandre Trindade, *On the use of the M-quantiles for outlier
detection in multivariate data* (`arXiv:2401.01628`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01628.lebesgue_leibniz_rule`: almost-everywhere differentiability of
  `s ↦ ∫ x in h(s)..g(s), f(s, x)` on `(α, β)` with derivative
  `f(s, g(s)) * g'(s) - f(s, h(s)) * h'(s) + ∫ x in h(s)..g(s), ∂f(s, x)/∂s`.
- `Papers.arxiv_2401_01628.lebesgue_leibniz_rule_setIntegral`: equivalent formulation when
  `h(s) ≤ g(s)` almost everywhere on `(α, β)`, writing the third term as the Lebesgue set
  integral over `[h(s), g(s)] \ E₀`.
- `Papers.arxiv_2401_01628.lebesgue_leibniz_rule_lipschitzOn`,
  `Papers.arxiv_2401_01628.lebesgue_leibniz_rule_lipschitzOn_setIntegral`: domain-faithful
  versions where `g` and `h` are only assumed Lipschitz on `[α, β]`.

## Source correspondence

- `Main.tex` (`arXiv:2401.01628`), Section 2, Theorem 2.1
  (`\label{th:Leibniz rule}`, eq. `\ref{th:lebesgue}`), and Section 5 (proof of Theorem 2.1).
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

private lemma lipschitzOn_sub_of_deriv_le {α β K : ℝ} {φ : ℝ → ℝ}
    (hf_diff : ∀ s ∈ Set.Ioo α β, DifferentiableAt ℝ φ s)
    (hfs_bdd : ∀ s ∈ Set.Ioo α β, |deriv φ s| ≤ K)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo α β) (hs₂ : s₂ ∈ Set.Ioo α β) :
    |φ s₂ - φ s₁| ≤ K * |s₂ - s₁| := by
  have h1 : ∀ s ∈ Set.Ioo α β, HasDerivWithinAt φ (deriv φ s) (Set.Ioo α β) s :=
    fun s hs ↦ (hf_diff s hs).hasDerivAt.hasDerivWithinAt
  have h2 : ∀ s ∈ Set.Ioo α β, ‖deriv φ s‖ ≤ K := fun s hs ↦ by
    simpa [Real.norm_eq_abs] using hfs_bdd s hs
  simpa [Real.norm_eq_abs] using
    (convex_Ioo α β).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 hs₁ hs₂

private lemma abs_intervalIntegral_le_of_ae_le {u v C : ℝ} (hC : 0 ≤ C) {E₀ : Set ℝ}
    (hE₀_null : volume E₀ = 0) {ψ : ℝ → ℝ}
    (hψ : ∀ x ∈ Set.uIoc u v \ E₀, |ψ x| ≤ C) :
    |∫ x in u..v, ψ x| ≤ C * |v - u| := by
  classical
  let ψ' : ℝ → ℝ := fun x ↦ if x ∈ E₀ then 0 else ψ x
  have hae : ∀ᵐ x, x ∈ Set.uIoc u v → ψ x = ψ' x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE₀_null] with x hx _
    simp [ψ', hx]
  rw [intervalIntegral.integral_congr_ae hae]
  have hbound : ∀ x ∈ Set.uIoc u v, ‖ψ' x‖ ≤ C := by
    intro x hx
    by_cases hxE : x ∈ E₀
    · simp [ψ', hxE, hC]
    · simp only [ψ', hxE, ↓reduceIte, Real.norm_eq_abs]
      exact hψ x ⟨hx, hxE⟩
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma tendsto_boundary_diff_zero {α β a b K : ℝ} (hK : 0 ≤ K)
    {f : ℝ → ℝ → ℝ} {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g : ℝ → ℝ} {Lg : ℝ≥0} (hg_lip : LipschitzWith Lg g)
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Ioo α β) :
    Tendsto (fun δ ↦ δ⁻¹ * ∫ x in g s..g (s + δ), (f (s + δ) x - f s x)) (𝓝[≠] 0) (𝓝 0) := by
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), s + δ ∈ Set.Ioo α β := by
    have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hcont : ContinuousAt (fun δ : ℝ ↦ s + δ) 0 := continuousAt_const.add continuousAt_id
    rw [ContinuousAt, add_zero] at hcont
    exact nhdsWithin_le_nhds (hcont hnhds)
  have hlim0 : Tendsto (fun δ : ℝ ↦ K * (Lg : ℝ) * |δ|) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ K * (Lg : ℝ) * |δ|) (𝓝 0) (𝓝 (K * (Lg : ℝ) * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt
    rw [abs_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hsδ hδ0
  have hgs : g s ∈ Set.Icc a b := hg_maps (Ioo_subset_Icc_self hs)
  have hgsδ : g (s + δ) ∈ Set.Icc a b := hg_maps (Ioo_subset_Icc_self hsδ)
  have huIoc_sub : Set.uIoc (g s) (g (s + δ)) ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hgs hgsδ)
  have hint_le : |∫ x in g s..g (s + δ), (f (s + δ) x - f s x)| ≤
      (K * |δ|) * |g (s + δ) - g s| := by
    refine abs_intervalIntegral_le_of_ae_le (mul_nonneg hK (abs_nonneg δ)) hE₀_null ?_
    intro x hx
    have hmv := lipschitzOn_sub_of_deriv_le
      (fun t ht ↦ hf_diff t ht x ⟨huIoc_sub hx.1, hx.2⟩)
      (fun t ht ↦ hfs_bdd t ht x ⟨huIoc_sub hx.1, hx.2⟩) hs hsδ
    simpa [add_sub_cancel_left] using hmv
  have hlip_g : |g (s + δ) - g s| ≤ (Lg : ℝ) * |δ| := by
    have hdist := hg_lip.dist_le_mul (s + δ) s
    simpa [Real.dist_eq, add_sub_cancel_left] using hdist
  rw [Real.norm_eq_abs, abs_mul, abs_inv]
  calc
    |δ|⁻¹ * |∫ x in g s..g (s + δ), (f (s + δ) x - f s x)|
      ≤ |δ|⁻¹ * ((K * |δ|) * ((Lg : ℝ) * |δ|)) := by
        exact mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_left hlip_g (by positivity)))
          (inv_nonneg.mpr (abs_nonneg δ))
    _ = K * (Lg : ℝ) * |δ| := by
        field_simp [abs_ne_zero.mpr hδ0]

private lemma tendsto_interior_deriv {α β a b K : ℝ}
    {f : ℝ → ℝ → ℝ}
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g h : ℝ → ℝ}
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    (hh_maps : Set.MapsTo h (Set.Icc α β) (Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Ioo α β) :
    Tendsto (fun δ ↦ δ⁻¹ * ∫ x in h s..g s, (f (s + δ) x - f s x)) (𝓝[≠] 0)
      (𝓝 (∫ x in h s..g s, deriv (fun t ↦ f t x) s)) := by
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), s + δ ∈ Set.Ioo α β := by
    have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hcont : ContinuousAt (fun δ : ℝ ↦ s + δ) 0 := continuousAt_const.add continuousAt_id
    rw [ContinuousAt, add_zero] at hcont
    exact nhdsWithin_le_nhds (hcont hnhds)
  have huIcc_sub : Set.uIcc (h s) (g s) ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc (hh_maps (Ioo_subset_Icc_self hs)) (hg_maps (Ioo_subset_Icc_self hs))
  have hint_fn : ∀ t ∈ Set.Icc α β, IntervalIntegrable (f t) volume (h s) (g s) := by
    intro t ht
    refine (hf_int t ht).mono_set ?_
    rcases le_total a b with hab | hba
    · rwa [Set.uIcc_of_le hab]
    · exact huIcc_sub.trans Set.Icc_subset_uIcc
  have hdom : Tendsto (fun δ : ℝ ↦ ∫ x in h s..g s, δ⁻¹ * (f (s + δ) x - f s x)) (𝓝[≠] 0)
      (𝓝 (∫ x in h s..g s, deriv (fun t ↦ f t x) s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hev] with δ hsδ
      rw [Set.uIoc_eq_union]
      have h1 := hint_fn (s + δ) (Ioo_subset_Icc_self hsδ)
      have h2 := hint_fn s (Ioo_subset_Icc_self hs)
      exact ((h1.1.union h1.2).aestronglyMeasurable.sub
        (h2.1.union h2.2).aestronglyMeasurable).const_smul δ⁻¹
    · filter_upwards [hev, self_mem_nhdsWithin] with δ hsδ hδ0
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE₀_null] with x hxE hxab
      have hxIcc : x ∈ Set.Icc a b := huIcc_sub (Set.uIoc_subset_uIcc hxab)
      have hmv := lipschitzOn_sub_of_deriv_le
        (fun t ht ↦ hf_diff t ht x ⟨hxIcc, hxE⟩)
        (fun t ht ↦ hfs_bdd t ht x ⟨hxIcc, hxE⟩) hs hsδ
      rw [add_sub_cancel_left] at hmv
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      calc
        |δ|⁻¹ * |f (s + δ) x - f s x| ≤ |δ|⁻¹ * (K * |δ|) := by gcongr
        _ = K := by field_simp [abs_ne_zero.mpr hδ0]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hE₀_null] with x hxE hxab
      have hxIcc : x ∈ Set.Icc a b := huIcc_sub (Set.uIoc_subset_uIcc hxab)
      have hd : HasDerivAt (fun t ↦ f t x) (deriv (fun t ↦ f t x) s) s :=
        (hf_diff s hs x ⟨hxIcc, hxE⟩).hasDerivAt
      refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun δ ↦ ?_
      simp
  refine hdom.congr fun δ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]

private lemma ae_notMem_of_differentiableAt_deriv_ne_zero (g : ℝ → ℝ) {N : Set ℝ}
    (hN : volume N = 0) :
    ∀ᵐ s, DifferentiableAt ℝ g s → deriv g s ≠ 0 → g s ∉ N := by
  let S : Set ℝ := {s | DifferentiableAt ℝ g s ∧ deriv g s ≠ 0 ∧ g s ∈ N}
  suffices hS : volume S = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with s hs hdiff hne hmem
    exact hs ⟨hdiff, hne, hmem⟩
  let A : ℕ → ℕ → ℤ → Set ℝ := fun n m k ↦
    {s ∈ S | 1 / ((m : ℝ) + 1) ≤ |deriv g s| ∧
      ∀ y, |y - s| < 1 / ((n : ℝ) + 1) →
        (1 / (2 * ((m : ℝ) + 1))) * |y - s| ≤ |g y - g s|} ∩
      Set.Icc ((k : ℝ) / (2 * ((n : ℝ) + 1))) (((k : ℝ) + 1) / (2 * ((n : ℝ) + 1)))
  have hScover : S ⊆ ⋃ (n : ℕ) (m : ℕ) (k : ℤ), A n m k := by
    intro s hs
    rcases hs with ⟨hdiff, hne, hmem⟩
    have hd_pos : 0 < |deriv g s| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd_pos
    have hm1 : 1 / ((m : ℝ) + 1) ≤ |deriv g s| := le_of_lt hm
    have hc_pos : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    have hlo : (fun y ↦ g y - g s - deriv g s * (y - s)) =o[𝓝 s] (fun y ↦ y - s) := by
      simpa [smul_eq_mul, mul_comm] using hasDerivAt_iff_isLittleO.mp hdiff.hasDerivAt
    have hev_ball : ∀ᶠ y in 𝓝 s,
        |g y - g s - deriv g s * (y - s)| ≤ (1 / (2 * ((m : ℝ) + 1))) * |y - s| := by
      simpa [Real.norm_eq_abs] using hlo.bound hc_pos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
    let k : ℤ := ⌊s * (2 * ((n : ℝ) + 1))⌋
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
      ⟨k, ⟨⟨⟨hdiff, hne, hmem⟩, hm1, fun y hy ↦ ?_⟩, ?_⟩⟩⟩⟩
    · have hy_ball : y ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hy.trans hn
      have hbound := hball y hy_ball
      have htri : |deriv g s| * |y - s| ≤
          |g y - g s - deriv g s * (y - s)| + |g y - g s| := by
        calc
          |deriv g s| * |y - s| = |deriv g s * (y - s)| := (abs_mul _ _).symm
          _ = |(deriv g s * (y - s) - (g y - g s)) + (g y - g s)| := by ring_nf
          _ ≤ |deriv g s * (y - s) - (g y - g s)| + |g y - g s| := abs_add_le _ _
          _ = |g y - g s - deriv g s * (y - s)| + |g y - g s| := by rw [abs_sub_comm]
      have hsplit_m : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      have hhalf : (1 / (2 * ((m : ℝ) + 1))) * |y - s| ≤
          (|deriv g s| - 1 / (2 * ((m : ℝ) + 1))) * |y - s| := by
        have : 1 / (2 * ((m : ℝ) + 1)) ≤ |deriv g s| - 1 / (2 * ((m : ℝ) + 1)) := by linarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      linarith
    · have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      rw [Set.mem_Icc, div_le_iff₀ hden, le_div_iff₀ hden]
      exact ⟨Int.floor_le _, by linarith [Int.lt_floor_add_one (s * (2 * ((n : ℝ) + 1)))]⟩
  refine measure_mono_null hScover (measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦
    measure_iUnion_null fun k ↦ ?_)
  let B : Set ℝ := g '' A n m k
  have hB_null : volume B = 0 := by
    refine measure_mono_null ?_ hN
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.1.2.2
  have hinv_lip : ∀ x ∈ A n m k, ∀ y ∈ A n m k,
      |x - y| ≤ (2 * ((m : ℝ) + 1)) * |g x - g y| := by
    intro x hx y hy
    have hxy_lt : |y - x| < 1 / ((n : ℝ) + 1) := by
      have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hle : |y - x| ≤ 1 / (2 * ((n : ℝ) + 1)) := by
        rw [abs_sub_le_iff]
        have hx1 := hx.2.1
        have hx2 := hx.2.2
        have hy1 := hy.2.1
        have hy2 := hy.2.2
        have hdiff_eq : ((k : ℝ) + 1) / (2 * ((n : ℝ) + 1)) -
            (k : ℝ) / (2 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by ring
        constructor <;> linarith
      have hlt : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hle.trans_lt hlt
    have hlow := hx.1.2.2 y hxy_lt
    have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    rw [abs_sub_comm] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hm_pos.le
    have hcancel : 2 * ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1)) * |x - y|) = |x - y| := by
      field_simp [hm_pos.ne']
    rw [abs_sub_comm (g y) (g x)] at hmul
    linarith
  have hinj : Set.InjOn g (A n m k) := by
    intro x hx y hy hgx
    have h0 := hinv_lip x hx y hy
    rw [hgx, sub_self, abs_zero, mul_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  classical
  let ψ : ℝ → ℝ := Function.invFunOn g (A n m k)
  let C : ℝ≥0 := ⟨2 * ((m : ℝ) + 1), by positivity⟩
  have hψ_lip : LipschitzOnWith C ψ B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    dsimp only [ψ]
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, Real.dist_eq, Real.dist_eq]
    exact hinv_lip x hx y hy
  have hA_sub : A n m k ⊆ ψ '' B := by
    intro x hx
    refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
    dsimp only [ψ]
    exact hinj.leftInvOn_invFunOn hx
  exact measure_mono_null hA_sub (hψ_lip.addHaar_image_eq_zero volume volume le_rfl hB_null)

private lemma ae_tendsto_boundary_main {α β a b M K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∀ s ∈ Set.Icc α β, ∀ x ∈ Set.Icc a b, |f s x| ≤ M)
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g : ℝ → ℝ} {Lg : ℝ≥0} (hg_lip : LipschitzWith Lg g)
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b)) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo α β),
      Tendsto (fun δ ↦ δ⁻¹ * ∫ x in g s..g (s + δ), f s x) (𝓝[≠] 0)
        (𝓝 (f s (g s) * deriv g s)) := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ ∫ x in a..y, f t x
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo α β
  have hD_count : D.Countable := (Set.countable_range _).mono Set.inter_subset_left
  have hD_dense : ∀ s ∈ Set.Ioo α β, ∀ η : ℝ, 0 < η → ∃ q ∈ D, |s - q| < η := by
    intro s hs η hη
    have hopen : IsOpen (Set.Ioo α β ∩ Metric.ball s η) := isOpen_Ioo.inter Metric.isOpen_ball
    have hne : (Set.Ioo α β ∩ Metric.ball s η).Nonempty := ⟨s, hs, Metric.mem_ball_self hη⟩
    obtain ⟨w, ⟨hrIoo, hrball⟩, r, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ hopen hne
    refine ⟨(r : ℝ), ⟨⟨r, rfl⟩, hrIoo⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hrball
    exact hrball
  let Nq : ℝ → Set ℝ := fun q ↦ {y | ¬ (y ∈ Set.Icc a b → HasDerivAt (F q) (f q y) y)}
  have hNq_null : ∀ q ∈ D, volume (Nq q) = 0 := by
    intro q hq
    rw [measure_eq_zero_iff_ae_notMem]
    have hae := (hf_int q (Ioo_subset_Icc_self hq.2)).ae_hasDerivAt_integral
    filter_upwards [hae] with y hy hyN
    apply hyN
    intro hyIcc
    have hyu : y ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ hyIcc
    have hau : a ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ Set.left_mem_Icc.mpr hab
    exact hy hyu a hau
  let N : Set ℝ := ⋃ q ∈ D, Nq q
  have hN_null : volume N = 0 := (measure_biUnion_null_iff hD_count).mpr hNq_null
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg_lip.ae_differentiableAt (μ := volume),
    ae_notMem_of_differentiableAt_deriv_ne_zero g hE₀_null,
    ae_notMem_of_differentiableAt_deriv_ne_zero g hN_null] with s hdiff_g hgE₀ hgN hsIoo
  by_cases hdg0 : deriv g s = 0
  · rw [hdg0, mul_zero]
    have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), s + δ ∈ Set.Ioo α β := by
      have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsIoo
      have hcont : ContinuousAt (fun δ : ℝ ↦ s + δ) 0 := continuousAt_const.add continuousAt_id
      rw [ContinuousAt, add_zero] at hcont
      exact nhdsWithin_le_nhds (hcont hnhds)
    have hslope_g : Tendsto (fun δ : ℝ ↦ M * |δ⁻¹ * (g (s + δ) - g s)|) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (g (s + δ) - g s)) (𝓝[≠] 0) (𝓝 0) := by
        have hd := hdiff_g.hasDerivAt
        rw [hdg0] at hd
        refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun δ ↦ ?_
        simp
      simpa using tendsto_const_nhds.mul h1.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hslope_g)
    filter_upwards [hev] with δ hsδ
    have huIoc : Set.uIoc (g s) (g (s + δ)) ⊆ Set.Icc a b :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc
        (hg_maps (Ioo_subset_Icc_self hsIoo)) (hg_maps (Ioo_subset_Icc_self hsδ)))
    have hbound : ∀ x ∈ Set.uIoc (g s) (g (s + δ)), ‖f s x‖ ≤ M := by
      intro x hx
      rw [Real.norm_eq_abs]
      exact hf_bdd s (Ioo_subset_Icc_self hsIoo) x (huIoc hx)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_le ⊢
    rw [abs_mul, abs_mul, abs_inv]
    calc
      |δ|⁻¹ * |∫ x in g s..g (s + δ), f s x| ≤ |δ|⁻¹ * (M * |g (s + δ) - g s|) := by gcongr
      _ = M * (|δ|⁻¹ * |g (s + δ) - g s|) := by ring
  · have hgsE₀ : g s ∉ E₀ := hgE₀ hdiff_g hdg0
    have hgsN : g s ∉ N := hgN hdiff_g hdg0
    have hgsIcc : g s ∈ Set.Icc a b := hg_maps (Ioo_subset_Icc_self hsIoo)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let denom : ℝ := K * ((Lg : ℝ) + |deriv g s|) + 1
    have hdenom : 0 < denom := by positivity
    let η : ℝ := (ε / 3) / denom
    have hη : 0 < η := div_pos (by linarith) hdenom
    obtain ⟨q, hqD, hsq⟩ := hD_dense s hsIoo η hη
    have hq_not_Nq : g s ∉ Nq q := fun hmem ↦ hgsN (Set.mem_biUnion hqD hmem)
    have hFq_deriv : HasDerivAt (F q) (f q (g s)) (g s) := by
      by_contra hnot
      exact hq_not_Nq (fun himp ↦ hnot (himp hgsIcc))
    have hcomp : HasDerivAt (fun r ↦ F q (g r)) (f q (g s) * deriv g s) s :=
      hFq_deriv.comp s hdiff_g.hasDerivAt
    have hcomp_lim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (F q (g (s + δ)) - F q (g s)))
        (𝓝[≠] 0) (𝓝 (f q (g s) * deriv g s)) := by
      refine (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).congr fun δ ↦ ?_
      simp
    have hev_comp : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
        |δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f q (g s) * deriv g s| < ε / 3 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hcomp_lim (ε / 3) (by linarith))
    have hev_Ioo : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), s + δ ∈ Set.Ioo α β := by
      have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsIoo
      have hcont : ContinuousAt (fun δ : ℝ ↦ s + δ) 0 := continuousAt_const.add continuousAt_id
      rw [ContinuousAt, add_zero] at hcont
      exact nhdsWithin_le_nhds (hcont hnhds)
    filter_upwards [hev_comp, hev_Ioo, self_mem_nhdsWithin] with δ hδ_comp hsδ hδ0
    have hgsδIcc : g (s + δ) ∈ Set.Icc a b := hg_maps (Ioo_subset_Icc_self hsδ)
    have hFq_sub : F q (g (s + δ)) - F q (g s) = ∫ x in g s..g (s + δ), f q x := by
      dsimp [F]
      have hint_q := hf_int q (Ioo_subset_Icc_self hqD.2)
      have h1 : IntervalIntegrable (f q) volume a (g s) :=
        hint_q.mono_set (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab) hgsIcc)
      have h2 : IntervalIntegrable (f q) volume (g s) (g (s + δ)) :=
        hint_q.mono_set (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc hgsIcc hgsδIcc)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hterm1 : |δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)| < ε / 3 := by
      have huIoc : Set.uIoc (g s) (g (s + δ)) ⊆ Set.Icc a b :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hgsIcc hgsδIcc)
      have hint_le : |∫ x in g s..g (s + δ), (f s x - f q x)| ≤
          (K * |s - q|) * |g (s + δ) - g s| := by
        refine abs_intervalIntegral_le_of_ae_le (mul_nonneg hK (abs_nonneg _)) hE₀_null ?_
        intro x hx
        exact lipschitzOn_sub_of_deriv_le
          (fun t ht ↦ hf_diff t ht x ⟨huIoc hx.1, hx.2⟩)
          (fun t ht ↦ hfs_bdd t ht x ⟨huIoc hx.1, hx.2⟩) hqD.2 hsIoo
      have hlip_g : |g (s + δ) - g s| ≤ (Lg : ℝ) * |δ| := by
        have hdist := hg_lip.dist_le_mul (s + δ) s
        simpa [Real.dist_eq, add_sub_cancel_left] using hdist
      rw [abs_mul, abs_inv]
      have hle1 : |δ|⁻¹ * |∫ x in g s..g (s + δ), (f s x - f q x)| ≤ K * (Lg : ℝ) * η := by
        calc
          |δ|⁻¹ * |∫ x in g s..g (s + δ), (f s x - f q x)|
            ≤ |δ|⁻¹ * ((K * |s - q|) * ((Lg : ℝ) * |δ|)) := by
              exact mul_le_mul_of_nonneg_left
                (hint_le.trans (mul_le_mul_of_nonneg_left hlip_g (by positivity)))
                (inv_nonneg.mpr (abs_nonneg δ))
          _ = K * (Lg : ℝ) * |s - q| := by field_simp [abs_ne_zero.mpr hδ0]
          _ ≤ K * (Lg : ℝ) * η := by gcongr
      have hle2 : K * (Lg : ℝ) * η < ε / 3 := by
        rw [show η = (ε / 3) / denom from rfl, mul_div_assoc']
        rw [div_lt_iff₀ hdenom]
        have h1 : K * (Lg : ℝ) < denom := by
          dsimp [denom]
          nlinarith [Lg.coe_nonneg, abs_nonneg (deriv g s)]
        nlinarith [show 0 < ε / 3 by linarith]
      exact hle1.trans_lt hle2
    have hterm3 : |(f q (g s) - f s (g s)) * deriv g s| < ε / 3 := by
      have hmv : |f q (g s) - f s (g s)| ≤ K * |q - s| :=
        lipschitzOn_sub_of_deriv_le
          (fun t ht ↦ hf_diff t ht (g s) ⟨hgsIcc, hgsE₀⟩)
          (fun t ht ↦ hfs_bdd t ht (g s) ⟨hgsIcc, hgsE₀⟩) hsIoo hqD.2
      rw [abs_sub_comm q s] at hmv
      rw [abs_mul]
      have hle1 : |f q (g s) - f s (g s)| * |deriv g s| ≤ K * |deriv g s| * η := by
        calc
          |f q (g s) - f s (g s)| * |deriv g s| ≤ (K * |s - q|) * |deriv g s| := by gcongr
          _ = K * |deriv g s| * |s - q| := by ring
          _ ≤ K * |deriv g s| * η := by gcongr
      have hle2 : K * |deriv g s| * η < ε / 3 := by
        rw [show η = (ε / 3) / denom from rfl, mul_div_assoc']
        rw [div_lt_iff₀ hdenom]
        have h1 : K * |deriv g s| < denom := by
          dsimp [denom]
          nlinarith [Lg.coe_nonneg, abs_nonneg (deriv g s)]
        nlinarith [show 0 < ε / 3 by linarith]
      exact hle1.trans_lt hle2
    have hsplit_int : ∫ x in g s..g (s + δ), f s x =
        (∫ x in g s..g (s + δ), (f s x - f q x)) + ∫ x in g s..g (s + δ), f q x := by
      have hint_s : IntervalIntegrable (f s) volume (g s) (g (s + δ)) :=
        (hf_int s (Ioo_subset_Icc_self hsIoo)).mono_set
          (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc hgsIcc hgsδIcc)
      have hint_q : IntervalIntegrable (f q) volume (g s) (g (s + δ)) :=
        (hf_int q (Ioo_subset_Icc_self hqD.2)).mono_set
          (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc hgsIcc hgsδIcc)
      rw [intervalIntegral.integral_sub hint_s hint_q]
      ring
    rw [Real.dist_eq, hsplit_int, mul_add, ← hFq_sub]
    have hdecomp : (δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)) +
        δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f s (g s) * deriv g s =
        (δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)) +
        (δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f q (g s) * deriv g s) +
        (f q (g s) - f s (g s)) * deriv g s := by ring
    rw [hdecomp]
    calc
      |(δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)) +
          (δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f q (g s) * deriv g s) +
          (f q (g s) - f s (g s)) * deriv g s|
        ≤ |(δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)) +
            (δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f q (g s) * deriv g s)| +
          |(f q (g s) - f s (g s)) * deriv g s| := abs_add_le _ _
      _ ≤ |δ⁻¹ * ∫ x in g s..g (s + δ), (f s x - f q x)| +
          |δ⁻¹ * (F q (g (s + δ)) - F q (g s)) - f q (g s) * deriv g s| +
          |(f q (g s) - f s (g s)) * deriv g s| := by gcongr; exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- **Theorem 2.1 (`\label{th:Leibniz rule}`, eq. `\ref{th:lebesgue}`)**: Lebesgue Measure
Leibniz Rule. If `f(s, x)` is uniformly bounded on `[a, b]`, integrable in `x` on `[a, b]` for
every `s ∈ [α, β]`, differentiable in `s` on `(α, β)` for every `x ∈ [a, b] \ E₀` with
`volume E₀ = 0` and uniformly bounded partial derivative `∂f/∂s`, and `g, h : ℝ → ℝ` are
Lipschitz maps sending `[α, β]` into `[a, b]`, then for almost every `s ∈ (α, β)`, the function
`φ(s) = ∫ x in h(s)..g(s), f(s, x)` is differentiable at `s` with derivative
`f(s, g(s)) * g'(s) - f(s, h(s)) * h'(s) + ∫ x in h(s)..g(s), ∂f(s, x)/∂s`. -/
theorem lebesgue_leibniz_rule {α β a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc α β, ∀ x ∈ Set.Icc a b, |f s x| ≤ M)
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∃ K : ℝ, ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g h : ℝ → ℝ} {Lg Lh : ℝ≥0}
    (hg_lip : LipschitzWith Lg g) (hh_lip : LipschitzWith Lh h)
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    (hh_maps : Set.MapsTo h (Set.Icc α β) (Set.Icc a b)) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo α β),
      HasDerivAt (fun t ↦ ∫ x in h t..g t, f t x)
        (f s (g s) * deriv g s - f s (h s) * deriv h s +
          ∫ x in h s..g s, deriv (fun t ↦ f t x) s) s := by
  obtain ⟨M, hM_bdd⟩ := hf_bdd
  obtain ⟨K₀, hK₀_bdd⟩ := hfs_bdd
  let K : ℝ := max K₀ 0
  have hK : 0 ≤ K := le_max_right K₀ 0
  have hK_bdd : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀, |deriv (fun t ↦ f t x) s| ≤ K :=
    fun s hs x hx ↦ (hK₀_bdd s hs x hx).trans (le_max_left K₀ 0)
  have hg_main := ae_tendsto_boundary_main hab hK hM_bdd hf_int hE₀_null hf_diff hK_bdd
    hg_lip hg_maps
  have hh_main := ae_tendsto_boundary_main hab hK hM_bdd hf_int hE₀_null hf_diff hK_bdd
    hh_lip hh_maps
  filter_upwards [hg_main, hh_main, ae_restrict_mem measurableSet_Ioo] with s hgs_lim hhs_lim hsIoo
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), s + δ ∈ Set.Ioo α β := by
    have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsIoo
    have hcont : ContinuousAt (fun δ : ℝ ↦ s + δ) 0 := continuousAt_const.add continuousAt_id
    rw [ContinuousAt, add_zero] at hcont
    exact nhdsWithin_le_nhds (hcont hnhds)
  have h1 := tendsto_boundary_diff_zero hK hE₀_null hf_diff hK_bdd hg_lip hg_maps hsIoo
  have h3 := tendsto_boundary_diff_zero hK hE₀_null hf_diff hK_bdd hh_lip hh_maps hsIoo
  have h5 := tendsto_interior_deriv hf_int hE₀_null hf_diff hK_bdd hg_maps hh_maps hsIoo
  have hcomb : Tendsto (fun δ : ℝ ↦
      (δ⁻¹ * ∫ x in g s..g (s + δ), (f (s + δ) x - f s x)) +
      (δ⁻¹ * ∫ x in g s..g (s + δ), f s x) -
      (δ⁻¹ * ∫ x in h s..h (s + δ), (f (s + δ) x - f s x)) -
      (δ⁻¹ * ∫ x in h s..h (s + δ), f s x) +
      (δ⁻¹ * ∫ x in h s..g s, (f (s + δ) x - f s x))) (𝓝[≠] 0)
      (𝓝 (0 + f s (g s) * deriv g s - 0 - f s (h s) * deriv h s +
        ∫ x in h s..g s, deriv (fun t ↦ f t x) s)) :=
    (((h1.add hgs_lim).sub h3).sub hhs_lim).add h5
  rw [zero_add, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hev] with δ hsδ
  have hsIcc := Ioo_subset_Icc_self hsIoo
  have hsδIcc := Ioo_subset_Icc_self hsδ
  have hint_s : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      IntervalIntegrable (f s) volume u v := fun u v hu hv ↦
    (hf_int s hsIcc).mono_set (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc hu hv)
  have hint_sδ : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      IntervalIntegrable (f (s + δ)) volume u v := fun u v hu hv ↦
    (hf_int (s + δ) hsδIcc).mono_set (Set.uIcc_of_le hab ▸ Set.uIcc_subset_Icc hu hv)
  have hgs := hg_maps hsIcc
  have hgsδ := hg_maps hsδIcc
  have hhs := hh_maps hsIcc
  have hhsδ := hh_maps hsδIcc
  have hadj1 : ∫ x in h (s + δ)..g (s + δ), f (s + δ) x =
      (∫ x in h (s + δ)..h s, f (s + δ) x) + ∫ x in h s..g (s + δ), f (s + δ) x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_sδ _ _ hhsδ hhs) (hint_sδ _ _ hhs hgsδ)).symm
  have hadj2 : ∫ x in h s..g (s + δ), f (s + δ) x =
      (∫ x in h s..g s, f (s + δ) x) + ∫ x in g s..g (s + δ), f (s + δ) x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_sδ _ _ hhs hgs) (hint_sδ _ _ hgs hgsδ)).symm
  have hsymm : ∫ x in h (s + δ)..h s, f (s + δ) x = -∫ x in h s..h (s + δ), f (s + δ) x :=
    intervalIntegral.integral_symm _ _
  have hsplit_g : ∫ x in g s..g (s + δ), f (s + δ) x =
      (∫ x in g s..g (s + δ), (f (s + δ) x - f s x)) + ∫ x in g s..g (s + δ), f s x := by
    rw [intervalIntegral.integral_sub (hint_sδ _ _ hgs hgsδ) (hint_s _ _ hgs hgsδ)]
    ring
  have hsplit_h : ∫ x in h s..h (s + δ), f (s + δ) x =
      (∫ x in h s..h (s + δ), (f (s + δ) x - f s x)) + ∫ x in h s..h (s + δ), f s x := by
    rw [intervalIntegral.integral_sub (hint_sδ _ _ hhs hhsδ) (hint_s _ _ hhs hhsδ)]
    ring
  have hsplit_int : (∫ x in h s..g s, f (s + δ) x) - ∫ x in h s..g s, f s x =
      ∫ x in h s..g s, (f (s + δ) x - f s x) :=
    (intervalIntegral.integral_sub (hint_sδ _ _ hhs hgs) (hint_s _ _ hhs hgs)).symm
  simp only [smul_eq_mul]
  rw [hadj1, hadj2, hsymm, hsplit_g, hsplit_h]
  linear_combination -δ⁻¹ * hsplit_int

/-- Set-integral form of Theorem 2.1 (`\label{th:Leibniz rule}`, eq. `\ref{th:lebesgue}`): when
`h s ≤ g s` for almost every `s ∈ (α, β)`, the third term in the derivative formula equals the
Lebesgue set integral over `[h(s), g(s)] \ E₀`. -/
theorem lebesgue_leibniz_rule_setIntegral {α β a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc α β, ∀ x ∈ Set.Icc a b, |f s x| ≤ M)
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∃ K : ℝ, ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g h : ℝ → ℝ} {Lg Lh : ℝ≥0}
    (hg_lip : LipschitzWith Lg g) (hh_lip : LipschitzWith Lh h)
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    (hh_maps : Set.MapsTo h (Set.Icc α β) (Set.Icc a b))
    (h_le : ∀ᵐ s ∂volume.restrict (Set.Ioo α β), h s ≤ g s) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo α β),
      HasDerivAt (fun t ↦ ∫ x in h t..g t, f t x)
        (f s (g s) * deriv g s - f s (h s) * deriv h s +
          ∫ x in Set.Icc (h s) (g s) \ E₀, deriv (fun t ↦ f t x) s) s := by
  have hmain := lebesgue_leibniz_rule hab hf_bdd hf_int hE₀_null hf_diff hfs_bdd
    hg_lip hh_lip hg_maps hh_maps
  filter_upwards [hmain, h_le] with s hs hs_le
  have hset : Set.Ioc (h s) (g s) =ᵐ[volume] Set.Icc (h s) (g s) \ E₀ :=
    Ioc_ae_eq_Icc.trans (sdiff_null_ae_eq_self hE₀_null).symm
  rwa [intervalIntegral.integral_of_le hs_le, setIntegral_congr_set hset] at hs

private lemma lipschitzWith_clamp (α β : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ max α (min β x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hmin : |min β x - min β y| ≤ |x - y| := by
    rcases le_total β x with hbx | hxb <;> rcases le_total β y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_le]
      constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
    · rw [min_eq_right hxb, min_eq_left hby, abs_le]
      constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
    · simp [min_eq_right hxb, min_eq_right hyb]
  have hmax : |max α (min β x) - max α (min β y)| ≤ |min β x - min β y| := by
    rcases le_total α (min β x) with hax | hxa <;>
      rcases le_total α (min β y) with hay | hya
    · simp [max_eq_right hax, max_eq_right hay]
    · rw [max_eq_right hax, max_eq_left hya, abs_le]
      constructor <;>
        linarith [neg_le_abs (min β x - min β y), le_abs_self (min β x - min β y)]
    · rw [max_eq_left hxa, max_eq_right hay, abs_le]
      constructor <;>
        linarith [neg_le_abs (min β x - min β y), le_abs_self (min β x - min β y)]
    · simp [max_eq_left hxa, max_eq_left hya]
  exact hmax.trans hmin

/-- Domain-faithful form of **Theorem 2.1 (`\label{th:Leibniz rule}`, eq. `\ref{th:lebesgue}`)**:
only assumes `g` and `h` are Lipschitz on `[α, β]` (`LipschitzOnWith Lg g (Set.Icc α β)` and
`LipschitzOnWith Lh h (Set.Icc α β)`). -/
theorem lebesgue_leibniz_rule_lipschitzOn {α β a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc α β, ∀ x ∈ Set.Icc a b, |f s x| ≤ M)
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∃ K : ℝ, ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g h : ℝ → ℝ} {Lg Lh : ℝ≥0}
    (hg_lip : LipschitzOnWith Lg g (Set.Icc α β))
    (hh_lip : LipschitzOnWith Lh h (Set.Icc α β))
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    (hh_maps : Set.MapsTo h (Set.Icc α β) (Set.Icc a b)) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo α β),
      HasDerivAt (fun t ↦ ∫ x in h t..g t, f t x)
        (f s (g s) * deriv g s - f s (h s) * deriv h s +
          ∫ x in h s..g s, deriv (fun t ↦ f t x) s) s := by
  by_cases hαβ : α < β
  · let clamp : ℝ → ℝ := fun x ↦ max α (min β x)
    have hclamp_mem : ∀ x, clamp x ∈ Set.Icc α β := fun x ↦
      ⟨le_max_left α _, max_le hαβ.le (min_le_left β x)⟩
    have hclamp_eq : ∀ x ∈ Set.Icc α β, clamp x = x := fun x hx ↦ by
      dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hclamp_lip : LipschitzWith 1 clamp := lipschitzWith_clamp α β
    let g₁ : ℝ → ℝ := fun x ↦ g (clamp x)
    let h₁ : ℝ → ℝ := fun x ↦ h (clamp x)
    have hg₁_lip : LipschitzWith Lg g₁ := fun x y ↦ by
      have hcl := hclamp_lip x y
      simp only [ENNReal.coe_one, one_mul] at hcl
      exact (hg_lip (hclamp_mem x) (hclamp_mem y)).trans (by gcongr)
    have hh₁_lip : LipschitzWith Lh h₁ := fun x y ↦ by
      have hcl := hclamp_lip x y
      simp only [ENNReal.coe_one, one_mul] at hcl
      exact (hh_lip (hclamp_mem x) (hclamp_mem y)).trans (by gcongr)
    have hg₁_maps : Set.MapsTo g₁ (Set.Icc α β) (Set.Icc a b) := fun x hx ↦ by
      dsimp [g₁]; rw [hclamp_eq x hx]; exact hg_maps hx
    have hh₁_maps : Set.MapsTo h₁ (Set.Icc α β) (Set.Icc a b) := fun x hx ↦ by
      dsimp [h₁]; rw [hclamp_eq x hx]; exact hh_maps hx
    have hmain := lebesgue_leibniz_rule hab hf_bdd hf_int hE₀_null hf_diff hfs_bdd
      hg₁_lip hh₁_lip hg₁_maps hh₁_maps
    filter_upwards [hmain, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hnhds : Set.Ioo α β ∈ 𝓝 s := isOpen_Ioo.mem_nhds hsIoo
    have hg_ev : g₁ =ᶠ[𝓝 s] g :=
      Filter.eventually_of_mem hnhds fun t ht ↦ by
        dsimp [g₁]; rw [hclamp_eq t (Ioo_subset_Icc_self ht)]
    have hh_ev : h₁ =ᶠ[𝓝 s] h :=
      Filter.eventually_of_mem hnhds fun t ht ↦ by
        dsimp [h₁]; rw [hclamp_eq t (Ioo_subset_Icc_self ht)]
    have hint_ev : (fun t ↦ ∫ x in h₁ t..g₁ t, f t x) =ᶠ[𝓝 s]
        (fun t ↦ ∫ x in h t..g t, f t x) :=
      Filter.eventually_of_mem hnhds fun t ht ↦ by
        dsimp [g₁, h₁]; rw [hclamp_eq t (Ioo_subset_Icc_self ht)]
    have hgs : g₁ s = g s := hg_ev.eq_of_nhds
    have hhs : h₁ s = h s := hh_ev.eq_of_nhds
    have hd_g : deriv g₁ s = deriv g s := hg_ev.deriv_eq
    have hd_h : deriv h₁ s = deriv h s := hh_ev.deriv_eq
    rw [hgs, hhs, hd_g, hd_h] at hs
    exact hs.congr_of_eventuallyEq hint_ev.symm
  · have hEmpty : Set.Ioo α β = ∅ := Set.Ioo_eq_empty (by linarith)
    simp [hEmpty]

/-- Domain-faithful set-integral form of Theorem 2.1 (`\label{th:Leibniz rule}`,
eq. `\ref{th:lebesgue}`): assumes `g` and `h` are Lipschitz on `[α, β]` and `h s ≤ g s` almost
everywhere on `(α, β)`. -/
theorem lebesgue_leibniz_rule_lipschitzOn_setIntegral {α β a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc α β, ∀ x ∈ Set.Icc a b, |f s x| ≤ M)
    (hf_int : ∀ s ∈ Set.Icc α β, IntervalIntegrable (f s) volume a b)
    {E₀ : Set ℝ} (hE₀_null : volume E₀ = 0)
    (hf_diff : ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      DifferentiableAt ℝ (fun t ↦ f t x) s)
    (hfs_bdd : ∃ K : ℝ, ∀ s ∈ Set.Ioo α β, ∀ x ∈ Set.Icc a b \ E₀,
      |deriv (fun t ↦ f t x) s| ≤ K)
    {g h : ℝ → ℝ} {Lg Lh : ℝ≥0}
    (hg_lip : LipschitzOnWith Lg g (Set.Icc α β))
    (hh_lip : LipschitzOnWith Lh h (Set.Icc α β))
    (hg_maps : Set.MapsTo g (Set.Icc α β) (Set.Icc a b))
    (hh_maps : Set.MapsTo h (Set.Icc α β) (Set.Icc a b))
    (h_le : ∀ᵐ s ∂volume.restrict (Set.Ioo α β), h s ≤ g s) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo α β),
      HasDerivAt (fun t ↦ ∫ x in h t..g t, f t x)
        (f s (g s) * deriv g s - f s (h s) * deriv h s +
          ∫ x in Set.Icc (h s) (g s) \ E₀, deriv (fun t ↦ f t x) s) s := by
  have hmain := lebesgue_leibniz_rule_lipschitzOn hab hf_bdd hf_int hE₀_null hf_diff hfs_bdd
    hg_lip hh_lip hg_maps hh_maps
  filter_upwards [hmain, h_le] with s hs hs_le
  have hset : Set.Ioc (h s) (g s) =ᵐ[volume] Set.Icc (h s) (g s) \ E₀ :=
    Ioc_ae_eq_Icc.trans (sdiff_null_ae_eq_self hE₀_null).symm
  rwa [intervalIntegral.integral_of_le hs_le, setIntegral_congr_set hset] at hs

end Papers.arxiv_2401_01628

end
