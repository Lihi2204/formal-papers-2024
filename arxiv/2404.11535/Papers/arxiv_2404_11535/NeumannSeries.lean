module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.Convolution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Convergence and Convolution Interchange for the Alternating Neumann Series

This module proves Lemma 3 (`\label{lem:convergence of the series}`) of `arXiv:2404.11535v1`:
absolute summability, uniform convergence on compact subsets of $V \times V \times \mathbb{R}_{>0}$,
small-time $O(t^k)$ asymptotics, and convolution interchange for the alternating Neumann series
$\sum_{\ell=1}^\infty (-1)^\ell (f)^{*\ell}(x, y; t)$.

## Main declarations

- `neumannConvSeries`, `neumannConvSeries_def`: the alternating Neumann convolution series
  $\sum_{n=0}^\infty (-1)^{n+1} \mathrm{iterConv}\,\theta\,f\,n\,x\,y\,t$.
- `summable_norm_iterConv`, `tsum_abs_iterConv_le`: absolute summability and the explicit bound
  $\sum_{\ell=1}^\infty |(f)^{*\ell}(x, y; t)| \le C t^k \exp(M_1 t) = O(t^k)$.
- `tendstoUniformlyOn_neumannConvSeries_of_isCompact`: uniform convergence on compact subsets of
  $V \times V \times \mathbb{R}_{>0}$.
- `continuousOn_neumannConvSeries`: continuity in $t \in (0, \infty)$.
- `graphConv_neumannConvSeries_eq`: convolution-series interchange
  $\left(f * \sum_{\ell=1}^\infty (-1)^\ell (f)^{*\ell}\right)(x, y; t) =
  \sum_{\ell=1}^\infty (-1)^\ell (f)^{*(\ell+1)}(x, y; t)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 3 (`\label{sec: conv on a graph}`): Lemma 3 (`\label{lem:convergence of the series}`,
  `\eqref{eq: series over ell}`, `\eqref{eq: convolution with inf sum}`, `\eqref{eq:series_bound}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-- The alternating Neumann convolution series
$\sum_{\ell=1}^\infty (-1)^\ell (f)^{*\ell}(x, y; t) =
\sum_{n=0}^\infty (-1)^{n+1} \mathrm{iterConv}\,\theta\,f\,n\,x\,y\,t$. -/
noncomputable def neumannConvSeries {V : Type*} (θ : V → ℝ) (f : V → V → ℝ → ℝ)
    (x y : V) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ f n x y t

lemma neumannConvSeries_def {V : Type*} (θ : V → ℝ) (f : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    neumannConvSeries θ f x y t = ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ f n x y t := rfl

private lemma factorial_div_add_factorial_le_inv_factorial (k n : ℕ) :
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

/-- Absolute summability and small-time bound $\sum_{\ell=1}^\infty |(f)^{*\ell}(x, y; t)| \le
C t^k \exp(M_1 t) = O(t^k)$ for $t \in (0, t_0)$. -/
theorem summable_norm_iterConv_and_tsum_le {V : Type*} [Countable V] {θ : V → ℝ}
    (hθ : ∀ x, 0 < θ x) {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (x y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    Summable (fun n : ℕ ↦ ‖iterConv θ f n x y t‖) ∧
      (∑' n : ℕ, |iterConv θ f n x y t|) ≤ C * t ^ k * Real.exp (M₁ * t) := by
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ f z y t)).trans (hf_l1_bd y t ht)
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (f x y t)).trans (hf_pt_bd x y t ht)
    have hpow : 0 < t ^ k := pow_pos ht.1 k
    nlinarith
  have hmajor_term : ∀ n : ℕ,
      |iterConv θ f n x y t| ≤ C * t ^ k * ((M₁ * t) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    calc |iterConv θ f n x y t|
        ≤ C * M₁ ^ n * ((k.factorial : ℝ) / ((k + n).factorial : ℝ)) * t ^ (k + n) :=
          abs_iterConv_le hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n x y ht
      _ ≤ C * M₁ ^ n * (1 / (n.factorial : ℝ)) * t ^ (k + n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (factorial_div_add_factorial_le_inv_factorial k n)
              (mul_nonneg hC (pow_nonneg hM₁ n)))
            (pow_nonneg ht.1.le _)
      _ = C * t ^ k * ((M₁ * t) ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, mul_pow]
          ring
  have hexp_sum : Summable (fun n : ℕ ↦ C * t ^ k * ((M₁ * t) ^ n / (n.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_summable (M₁ * t)).mul_left (C * t ^ k)
  have hsumm : Summable (fun n : ℕ ↦ ‖iterConv θ f n x y t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs]; exact hmajor_term n) hexp_sum
  refine ⟨hsumm, ?_⟩
  have h_eq_norm : (∑' n : ℕ, |iterConv θ f n x y t|) = ∑' n : ℕ, ‖iterConv θ f n x y t‖ :=
    tsum_congr fun n ↦ (Real.norm_eq_abs _).symm
  rw [h_eq_norm]
  refine (hsumm.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hmajor_term n)
    hexp_sum).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem summable_norm_iterConv {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (x y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    Summable (fun n : ℕ ↦ ‖iterConv θ f n x y t‖) :=
  (summable_norm_iterConv_and_tsum_le hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont x y ht).1

theorem tsum_abs_iterConv_le {V : Type*} [Countable V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (x y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) t₀) :
    (∑' n : ℕ, |iterConv θ f n x y t|) ≤ C * t ^ k * Real.exp (M₁ * t) :=
  (summable_norm_iterConv_and_tsum_le hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont x y ht).2

/-- **Uniform convergence on compact subsets** (Lemma 3, part 1): the Neumann convolution series
$\sum_{\ell=1}^\infty (-1)^\ell (f)^{*\ell}(x, y; t)$ converges absolutely and uniformly on every
compact subset $K \subseteq V \times V \times \mathbb{R}_{>0}$ (in particular for discrete $V$). -/
theorem tendstoUniformlyOn_neumannConvSeries_of_isCompact {V : Type*} [Countable V]
    [TopologicalSpace V] {θ : V → ℝ} (hθ : ∀ x, 0 < θ x)
    {f : V → V → ℝ → ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s : ℝ, 0 < s → InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    {K : Set (V × V × ℝ)} (hK_sub : K ⊆ Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hK_comp : IsCompact K) :
    TendstoUniformlyOn
      (fun N (p : V × V × ℝ) ↦
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * iterConv θ f n p.1 p.2.1 p.2.2)
      (fun p : V × V × ℝ ↦ neumannConvSeries θ f p.1 p.2.1 p.2.2)
      Filter.atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  · have ht_bdd : BddAbove ((fun p : V × V × ℝ ↦ p.2.2) '' K) :=
      (hK_comp.image (continuous_snd.comp continuous_snd)).bddAbove
    let t₁ : ℝ := sSup ((fun p : V × V × ℝ ↦ p.2.2) '' K)
    let t₀ : ℝ := max t₁ 1 + 1
    have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith [le_max_right t₁ 1]
    obtain ⟨M₁, hM₁_spec⟩ := hf_l1_bd t₀ ht₀
    obtain ⟨C, hC_spec⟩ := hf_pt_bd t₀ ht₀
    obtain ⟨p₀, hp₀⟩ := hKne
    have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ f z p₀.2.1 (t₀ / 2))).trans
      (hM₁_spec p₀.2.1 (t₀ / 2) ⟨by linarith, by linarith⟩)
    have hC : 0 ≤ C := by
      have h0 := (abs_nonneg (f p₀.1 p₀.2.1 (t₀ / 2))).trans
        (hC_spec p₀.1 p₀.2.1 (t₀ / 2) ⟨by linarith, by linarith⟩)
      have hpow : 0 < (t₀ / 2) ^ k := pow_pos (by linarith) k
      nlinarith
    let B : ℝ := C * t₀ ^ k
    have hsumm_u : Summable (fun n : ℕ ↦ B * ((t₀ * M₁) ^ n / (n.factorial : ℝ))) :=
      (NormedSpace.expSeries_div_summable (t₀ * M₁)).mul_left B
    have hu_le : ∀ n : ℕ, ∀ p ∈ K,
        ‖(-1 : ℝ) ^ (n + 1) * iterConv θ f n p.1 p.2.1 p.2.2‖ ≤
          B * ((t₀ * M₁) ^ n / (n.factorial : ℝ)) := fun n p hp ↦ by
      have hp0 : 0 < p.2.2 := (hK_sub hp).2.2
      have hle_t₁ : p.2.2 ≤ t₁ := le_csSup ht_bdd ⟨p, hp, rfl⟩
      have hlt_t₀ : p.2.2 < t₀ := by dsimp [t₀]; linarith [le_max_left t₁ 1]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |iterConv θ f n p.1 p.2.1 p.2.2|
          ≤ C * M₁ ^ n * ((k.factorial : ℝ) / ((k + n).factorial : ℝ)) * p.2.2 ^ (k + n) :=
            abs_iterConv_le hθ (fun y s hs ↦ hf_l1 y s hs.1) hM₁_spec hC_spec
              (fun u v ↦ (hf_cont u v).mono fun _ hs ↦ hs.1) n p.1 p.2.1 ⟨hp0, hlt_t₀⟩
        _ ≤ C * M₁ ^ n * (1 / (n.factorial : ℝ)) * t₀ ^ (k + n) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (factorial_div_add_factorial_le_inv_factorial k n)
                (by positivity))
              (pow_le_pow_left₀ hp0.le hlt_t₀.le _)
              (by positivity)
              (by positivity)
        _ = B * ((t₀ * M₁) ^ n / (n.factorial : ℝ)) := by
            dsimp only [B]
            rw [pow_add, mul_pow]
            ring
    have hunif_finset := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hsumm_u hu_le)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_finset ε hε)
    refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN p hp ↦ ?_⟩
    refine hs₀ (Finset.range N) (fun n hn ↦ Finset.mem_range.mpr ?_) p hp
    exact Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) hN

/-- Continuity of $t \mapsto \mathrm{neumannConvSeries}\,\theta\,f\,x\,y\,t$ on $(0, \infty)$. -/
theorem continuousOn_neumannConvSeries {V : Type*} [Countable V] {θ : V → ℝ}
    (hθ : ∀ x, 0 < θ x) {f : V → V → ℝ → ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s : ℝ, 0 < s → InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    (x y : V) :
    ContinuousOn (fun t ↦ neumannConvSeries θ f x y t) (Set.Ioi 0) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  intro t₀ ht₀
  let K : Set (V × V × ℝ) := {x} ×ˢ ({y} ×ˢ Set.Icc (t₀ / 2) (t₀ + 1))
  have hK_comp : IsCompact K :=
    isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have hK_sub : K ⊆ Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    rintro ⟨a, b, s⟩ ⟨_, _, hs⟩
    exact ⟨trivial, trivial, lt_of_lt_of_le (half_pos ht₀) hs.1⟩
  have hunif := tendstoUniformlyOn_neumannConvSeries_of_isCompact hθ hf_l1 hf_l1_bd hf_pt_bd
    hf_cont hK_sub hK_comp
  have hunif_t : TendstoUniformlyOn
      (fun N (s : ℝ) ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * iterConv θ f n x y s)
      (fun s : ℝ ↦ neumannConvSeries θ f x y s) Filter.atTop (Set.Icc (t₀ / 2) (t₀ + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    refine (hunif ε hε).mono fun N hN s hs ↦ hN (x, y, s) ⟨rfl, rfl, hs⟩
  have hcont_cc :
      ContinuousOn (fun s ↦ neumannConvSeries θ f x y s) (Set.Icc (t₀ / 2) (t₀ + 1)) := by
    refine hunif_t.continuousOn (Filter.Eventually.of_forall fun N ↦ ?_).frequently
    induction N with
    | zero => simp [continuousOn_const]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add (ContinuousOn.mul continuousOn_const ?_)
      exact (continuousOn_iterConv hθ (fun y' s hs ↦ hf_l1 y' s hs.1)
        (Classical.choose_spec (hf_l1_bd (t₀ + 2) (by have : 0 < t₀ := ht₀; linarith)))
        (Classical.choose_spec (hf_pt_bd (t₀ + 2) (by have : 0 < t₀ := ht₀; linarith)))
        (fun a b ↦ (hf_cont a b).mono fun _ hs ↦ hs.1) N x y).mono fun s hs ↦
        ⟨lt_of_lt_of_le (half_pos ht₀) hs.1, by linarith [hs.2]⟩
  exact (hcont_cc.continuousAt (Icc_mem_nhds (half_lt_self ht₀) (by linarith))).continuousWithinAt

private lemma swap_thetaInner_neumannConvSeries {V : Type*} [Countable V] {θ : V → ℝ}
    (hθ : ∀ x, 0 < θ x) {f : V → V → ℝ → ℝ} {t₀ M₁ C : ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioo 0 t₀))
    (x y : V) {t r : ℝ} (hr0 : 0 < r) (hrt : r < t) (htt₀ : t < t₀) :
    thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ neumannConvSeries θ f z y r) =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
        thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ iterConv θ f n z y r) := by
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  have hsr_mem : t - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by linarith⟩
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr0, hrt.trans htt₀⟩
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ f z y r)).trans (hf_l1_bd y r hr_mem)
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (f x y r)).trans (hf_pt_bd x y r hr_mem)
    have hpow : 0 < r ^ k := pow_pos hr0 k
    nlinarith
  let a : ℕ → V → ℝ := fun n z ↦
    f x z (t - r) * ((-1 : ℝ) ^ (n + 1) * iterConv θ f n z y r) * θ z
  have h_norm_a : ∀ n z, ‖a n z‖ = |f x z (t - r)| * |iterConv θ f n z y r| * θ z := fun n z ↦ by
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (hθ_nn z)]
  have h_le_z_term : ∀ n z, ‖a n z‖ ≤ C * t₀ ^ k * (|iterConv θ f n z y r| * θ z) := fun n z ↦ by
    rw [h_norm_a]
    have hfb : |f x z (t - r)| ≤ C * t₀ ^ k :=
      (hf_pt_bd x z (t - r) hsr_mem).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hC)
    calc |f x z (t - r)| * |iterConv θ f n z y r| * θ z
        ≤ (C * t₀ ^ k) * |iterConv θ f n z y r| * θ z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfb (abs_nonneg _)) (hθ_nn z)
      _ = C * t₀ ^ k * (|iterConv θ f n z y r| * θ z) := by ring
  have hsumm_norm_a : Summable (Function.uncurry a) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ ?_, ?_⟩)
    · have hgl1 := (inLpTheta_one_iff hθ_nn (fun z ↦ iterConv θ f n z y r)).mp
        (inLpTheta_one_iterConv hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n y hr_mem)
      have hgl1' : Summable (fun z : V ↦ |iterConv θ f n z y r| * θ z) :=
        hgl1.congr fun z ↦ by simp [Real.norm_eq_abs]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h_le_z_term n) (hgl1'.mul_left _)
    · have h_le_n : ∀ n : ℕ,
          (∑' z : V, ‖Function.uncurry a (n, z)‖) ≤
            (C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)) := by
        intro n
        have hgl1 := (inLpTheta_one_iff hθ_nn (fun z ↦ iterConv θ f n z y r)).mp
          (inLpTheta_one_iterConv hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n y hr_mem)
        have hgl1' : Summable (fun z : V ↦ |iterConv θ f n z y r| * θ z) :=
          hgl1.congr fun z ↦ by simp [Real.norm_eq_abs]
        have h_summ_z : Summable (fun z : V ↦ ‖a n z‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h_le_z_term n) (hgl1'.mul_left _)
        refine (h_summ_z.tsum_le_tsum (h_le_z_term n) (hgl1'.mul_left _)).trans ?_
        rw [tsum_mul_left]
        have h_norm_eq : (∑' z : V, |iterConv θ f n z y r| * θ z) =
            lpThetaNorm θ 1 (fun z ↦ iterConv θ f n z y r) := by
          rw [lpThetaNorm_one_eq_tsum hθ_nn]
          exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
        rw [h_norm_eq]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hC (pow_nonneg (hr0.trans (hrt.trans htt₀)).le k))
        refine (lpThetaNorm_one_iterConv_le hθ hf_l1 hf_l1_bd hf_pt_bd hf_cont n y hr_mem).trans ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_mem.2.le n) (pow_nonneg hM₁ _))
          (by positivity)
      have h_exp : Summable (fun n : ℕ ↦
          (C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ))) := by
        have h_rw : (fun n : ℕ ↦ (C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ))) =
            fun n : ℕ ↦ (C * t₀ ^ k * M₁) * ((M₁ * t₀) ^ n / (n.factorial : ℝ)) := funext fun n ↦ by
          rw [pow_succ, mul_pow]; ring
        rw [h_rw]
        exact (NormedSpace.expSeries_div_summable (M₁ * t₀)).mul_left _
      exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) h_le_n h_exp
  calc thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ neumannConvSeries θ f z y r)
      = ∑' z : V, ∑' n : ℕ, a n z := by
          rw [thetaInner_def]
          refine tsum_congr fun z ↦ ?_
          rw [neumannConvSeries_def, ← tsum_mul_left, ← tsum_mul_right]
    _ = ∑' n : ℕ, ∑' z : V, a n z := hsumm_norm_a.tsum_comm
    _ = ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
          thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ iterConv θ f n z y r) := by
          refine tsum_congr fun n ↦ ?_
          rw [thetaInner_def, ← tsum_mul_left]
          exact tsum_congr fun z ↦ by dsimp only [a]; ring

/-- **Convolution interchange with the Neumann series** (Lemma 3, eq. 6):
$\left(f * \sum_{\ell=1}^\infty (-1)^\ell (f)^{*\ell}\right)(x, y; t) =
\sum_{\ell=1}^\infty (-1)^\ell (f)^{*(\ell+1)}(x, y; t)$ for all $x, y \in V$ and $t > 0$. -/
theorem graphConv_neumannConvSeries_eq {V : Type*} [Countable V] {θ : V → ℝ}
    (hθ : ∀ x, 0 < θ x) {f : V → V → ℝ → ℝ} {k : ℕ}
    (hf_l1 : ∀ y : V, ∀ s : ℝ, 0 < s → InLpTheta θ 1 (fun z ↦ f z y s))
    (hf_l1_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun z ↦ f z y s) ≤ M₁)
    (hf_pt_bd : ∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ C * s ^ k)
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    (x y : V) {t : ℝ} (ht : 0 < t) :
    graphConv θ f (neumannConvSeries θ f) x y t =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * iterConv θ f (n + 1) x y t := by
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  let t₀ : ℝ := t + 1
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  obtain ⟨M₁, hM₁_spec⟩ := hf_l1_bd t₀ ht₀
  obtain ⟨C, hC_spec⟩ := hf_pt_bd t₀ ht₀
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ f z y (t / 2))).trans
    (hM₁_spec y (t / 2) ⟨by linarith, by linarith⟩)
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (f x y (t / 2))).trans (hC_spec x y (t / 2) ⟨by linarith, by linarith⟩)
    have hpow : 0 < (t / 2) ^ k := pow_pos (by linarith) k
    nlinarith
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 t)
  have hae_ioo : MeasureTheory.volume.restrict (Set.Ioo 0 t) = μI :=
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  let g : ℕ → ℝ → ℝ := fun n r ↦
    (-1 : ℝ) ^ (n + 1) * thetaInner θ (fun z ↦ f x z (t - r)) (fun z ↦ iterConv θ f n z y r)
  have hg_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (g n) μI := fun n ↦ by
    rw [← hae_ioo]
    refine MeasureTheory.AEStronglyMeasurable.const_mul
      (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable _
    have hcf : ContinuousOn (fun r : ℝ ↦ f x z (t - r)) (Set.Ioo 0 t) :=
      (hf_cont x z).comp (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]
    have hcg : ContinuousOn (fun r : ℝ ↦ iterConv θ f n z y r) (Set.Ioo 0 t) :=
      (continuousOn_iterConv hθ (fun y' s hs ↦ hf_l1 y' s hs.1) hM₁_spec hC_spec
        (fun u v ↦ (hf_cont u v).mono fun _ hs ↦ hs.1) n z y).mono
        fun r hr ↦ ⟨hr.1, by dsimp [t₀]; linarith [hr.2]⟩
    exact (((hcf.mul hcg).mul continuousOn_const).aestronglyMeasurable
      measurableSet_Ioo).aemeasurable
  have hg_bound : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) t,
      ‖g n r‖ ≤ (C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)) := by
    rintro n r ⟨hr0, hrt⟩
    have hsr_mem : t - r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨by linarith, by dsimp [t₀]; linarith⟩
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) t₀ := ⟨hr0, by dsimp [t₀]; linarith⟩
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, thetaInner_def]
    have hfb : ∀ z : V, ‖f x z (t - r)‖ ≤ C * t₀ ^ k := fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (hC_spec x z (t - r) hsr_mem).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hC)
    have htop := inLpTheta_top_of_bdd hθ hfb
    have htop_bd := lpThetaNorm_top_le hθ (by positivity) hfb
    have hl1 := inLpTheta_one_iterConv hθ (fun y' s hs ↦ hf_l1 y' s hs.1) hM₁_spec hC_spec
      (fun u v ↦ (hf_cont u v).mono fun _ hs ↦ hs.1) n y hr_mem
    have hl1_bd : lpThetaNorm θ 1 (fun z ↦ iterConv θ f n z y r) ≤
        M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ) :=
      (lpThetaNorm_one_iterConv_le hθ (fun y' s hs ↦ hf_l1 y' s hs.1) hM₁_spec hC_spec
        (fun u v ↦ (hf_cont u v).mono fun _ hs ↦ hs.1) n y hr_mem).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_mem.2.le n) (pow_nonneg hM₁ _))
          (by positivity))
    calc |∑' z : V, f x z (t - r) * iterConv θ f n z y r * θ z|
        ≤ lpThetaNorm θ ∞ (fun z ↦ f x z (t - r)) *
            lpThetaNorm θ 1 (fun z ↦ iterConv θ f n z y r) :=
          abs_tsum_mul_theta_le hθ_nn htop hl1
      _ ≤ (C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)) :=
          mul_le_mul htop_bd hl1_bd (lpThetaNorm_nonneg _ _ _) (by positivity)
  have hg_lint_ne_top : (∑' n : ℕ, MeasureTheory.lintegral μI (fun r ↦ ‖g n r‖ₑ)) ≠ ⊤ := by
    have h_each : ∀ n : ℕ,
        MeasureTheory.lintegral μI (fun r ↦ ‖g n r‖ₑ) ≤
          ENNReal.ofReal (t * ((C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)))) := by
      intro n
      rw [ENNReal.ofReal_mul ht.le, ← hae_ioo]
      simp_rw [← ofReal_norm]
      refine (MeasureTheory.setLIntegral_mono'
        (g := fun _ ↦ ENNReal.ofReal ((C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ))))
        measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal (hg_bound n r hr)).trans ?_
      rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, mul_comm]
    have h_exp : Summable (fun n : ℕ ↦
        t * ((C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)))) := by
      have h_rw : (fun n : ℕ ↦ t * ((C * t₀ ^ k) * (M₁ ^ (n + 1) * t₀ ^ n / (n.factorial : ℝ)))) =
          fun n : ℕ ↦ (t * (C * t₀ ^ k) * M₁) * ((M₁ * t₀) ^ n / (n.factorial : ℝ)) :=
        funext fun n ↦ by rw [pow_succ, mul_pow]; ring
      rw [h_rw]
      exact (NormedSpace.expSeries_div_summable (M₁ * t₀)).mul_left _
    have h_sum_lt : (∑' n : ℕ, MeasureTheory.lintegral μI (fun r ↦ ‖g n r‖ₑ)) < ∞ := by
      refine (tsum_le_tsum h_each).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) h_exp]
      exact ENNReal.ofReal_lt_top
    exact h_sum_lt.ne
  rw [graphConv_def, intervalIntegral.integral_of_le ht.le]
  have hae_swap : (fun r : ℝ ↦ thetaInner θ (fun z ↦ f x z (t - r))
      (fun z ↦ neumannConvSeries θ f z y r)) =ᵐ[μI] fun r : ℝ ↦ ∑' n : ℕ, g n r := by
    rw [← hae_ioo]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr ?_
    exact Filter.Eventually.of_forall fun r ⟨hr0, hrt⟩ ↦
      swap_thetaInner_neumannConvSeries hθ (fun y' s hs ↦ hf_l1 y' s hs.1) hM₁_spec hC_spec
        (fun u v ↦ (hf_cont u v).mono fun _ hs ↦ hs.1) x y hr0 hrt (by dsimp [t₀]; linarith)
  rw [MeasureTheory.integral_congr_ae hae_swap,
    MeasureTheory.integral_tsum hg_meas hg_lint_ne_top]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, iterConv_succ, graphConv_def,
    intervalIntegral.integral_of_le ht.le]

end Papers.arxiv_2404_11535
