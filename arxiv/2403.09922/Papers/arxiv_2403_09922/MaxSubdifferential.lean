module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich

import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2403_09922.SubdifferentialCalculus
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mordukhovich Subdifferential Finite-Maximum Calculus Rule

Formalization of the Mordukhovich limiting subdifferential finite-maximum calculus rule with
complementary slackness (`\cite[Theorem 3.46]{Morduk}`) and its binary specialization for
G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho,
*A Refined Proximal Algorithm for Nonconvex Multiobjective Optimization in Hilbert Spaces*,
`arXiv:2403.09922v1` (https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 2 (`main.tex` lines 301–305).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Binary and finite maximum rules with complementary slackness (`\cite[Theorem 3.46]{Morduk}`)**:
  `hilbertMordukhovichSubdiffReal_sup'_subset`,
  `hilbertMordukhovichSubdiffReal_max_subset`.

## Source correspondence

- `main.tex` lines 301–305 (`\cite[Theorem 3.46]{Morduk}`):
  `hilbertMordukhovichSubdiffReal_sup'_subset`, `hilbertMordukhovichSubdiffReal_max_subset`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Log-sum-exp smooth approximation bounds -/

section MaxRules

private lemma logSumExp_sub_ge_sum_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) (y₀ y : ι → ℝ) :
    let S₀ := ∑ j ∈ s, Real.exp (t * y₀ j)
    let μ := fun k ↦ Real.exp (t * y₀ k) / S₀
    ∑ k ∈ s, μ k * (y k - y₀ k) ≤
      (1 / t) * Real.log (∑ k ∈ s, Real.exp (t * y k)) -
        (1 / t) * Real.log (∑ j ∈ s, Real.exp (t * y₀ j)) := by
  intro S₀ μ
  have hS₀_pos : 0 < S₀ := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hμ_nn : ∀ k ∈ s, 0 ≤ μ k := fun k _ ↦ by dsimp [μ]; positivity
  have hμ_sum : ∑ k ∈ s, μ k = 1 := by
    dsimp [μ]; rw [← Finset.sum_div, div_self hS₀_pos.ne']
  have hjensen := ConvexOn.map_sum_le convexOn_exp hμ_nn hμ_sum
    (fun k _ ↦ Set.mem_univ (t * (y k - y₀ k)))
  have hterm : ∀ k ∈ s, μ k * Real.exp (t * (y k - y₀ k)) = Real.exp (t * y k) / S₀ := fun k _ ↦ by
    dsimp [μ]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  have hrhs_eq : ∑ k ∈ s, μ k * Real.exp (t * (y k - y₀ k)) =
      (∑ k ∈ s, Real.exp (t * y k)) / S₀ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  simp only [smul_eq_mul] at hjensen
  rw [hrhs_eq] at hjensen
  have hS_pos : 0 < ∑ k ∈ s, Real.exp (t * y k) := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, Real.log_div hS_pos.ne' hS₀_pos.ne'] at hlog
  have hmul : ∑ k ∈ s, μ k * (t * (y k - y₀ k)) = t * ∑ k ∈ s, μ k * (y k - y₀ k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul] at hlog
  rw [← mul_sub, one_div, inv_mul_eq_div, le_div_iff₀ ht]
  linarith

private lemma logSumExp_sub_le_sum_mul_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) (y₀ y : ι → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hy_diff : ∀ k ∈ s, |y k - y₀ k| ≤ B) (htB : 2 * (t * B) ≤ 1 / 2) :
    (1 / t) * Real.log (∑ k ∈ s, Real.exp (t * y k)) -
      (1 / t) * Real.log (∑ j ∈ s, Real.exp (t * y₀ j)) ≤
      (∑ k ∈ s, (Real.exp (t * y₀ k) / ∑ j ∈ s, Real.exp (t * y₀ j)) * (y k - y₀ k)) +
        4 * t * B ^ 2 := by
  let S₀ : ℝ := ∑ j ∈ s, Real.exp (t * y₀ j)
  let S₁ : ℝ := ∑ j ∈ s, Real.exp (t * y j)
  let μ₀ : ι → ℝ := fun k ↦ Real.exp (t * y₀ k) / S₀
  let μ₁ : ι → ℝ := fun k ↦ Real.exp (t * y k) / S₁
  have hS₀_pos : 0 < S₀ := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hS₁_pos : 0 < S₁ := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hrev := logSumExp_sub_ge_sum_mul s hs ht y y₀
  have hL_le : (1 / t) * Real.log S₁ - (1 / t) * Real.log S₀ ≤ ∑ k ∈ s, μ₁ k * (y k - y₀ k) := by
    have hneg := neg_le_neg hrev
    have hsum_neg : -(∑ k ∈ s, μ₁ k * (y₀ k - y k)) = ∑ k ∈ s, μ₁ k * (y k - y₀ k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp [S₀, S₁, μ₁] at hsum_neg ⊢
    linarith [hneg, hsum_neg]
  let u : ℝ := 2 * (t * B)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_half : u ≤ 1 / 2 := htB
  have hexp_u_le : Real.exp u ≤ 1 + 2 * u := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at h1
    have hpos : 0 < 1 - u := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rw [inv_mul_cancel₀ (Real.exp_pos u).ne'] at h2
    have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    exact (mul_le_mul_iff_right₀ hpos).1 (h2.trans hquad)
  have hexp_negu_ge : 1 - 2 * u ≤ Real.exp (-u) := by
    linarith [Real.add_one_le_exp (-u)]
  have hexp_term_le : ∀ k ∈ s, Real.exp (t * y k) ≤ Real.exp (t * B) * Real.exp (t * y₀ k) :=
    fun k hk ↦ by
      have h1 : t * y k ≤ t * B + t * y₀ k := by
        have := (abs_le.1 (hy_diff k hk)).2
        nlinarith
      calc Real.exp (t * y k) ≤ Real.exp (t * B + t * y₀ k) := Real.exp_le_exp.2 h1
        _ = Real.exp (t * B) * Real.exp (t * y₀ k) := Real.exp_add _ _
  have hexp_term_ge : ∀ k ∈ s, Real.exp (-(t * B)) * Real.exp (t * y₀ k) ≤ Real.exp (t * y k) :=
    fun k hk ↦ by
      have h1 : -(t * B) + t * y₀ k ≤ t * y k := by
        have := (abs_le.1 (hy_diff k hk)).1
        nlinarith
      calc Real.exp (-(t * B)) * Real.exp (t * y₀ k) = Real.exp (-(t * B) + t * y₀ k) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (t * y k) := Real.exp_le_exp.2 h1
  have hS₁_le : S₁ ≤ Real.exp (t * B) * S₀ := by
    dsimp [S₁, S₀]; rw [Finset.mul_sum]; exact Finset.sum_le_sum hexp_term_le
  have hS₁_ge : Real.exp (-(t * B)) * S₀ ≤ S₁ := by
    dsimp [S₁, S₀]; rw [Finset.mul_sum]; exact Finset.sum_le_sum hexp_term_ge
  have hμ_diff : ∀ k ∈ s, |μ₁ k - μ₀ k| ≤ 2 * u * μ₀ k := fun k hk ↦ by
    have hμ₀_nn : 0 ≤ μ₀ k := by dsimp [μ₀]; positivity
    have hupper : μ₁ k ≤ Real.exp u * μ₀ k := by
      dsimp [μ₁, μ₀]
      calc Real.exp (t * y k) / S₁
          ≤ (Real.exp (t * B) * Real.exp (t * y₀ k)) / (Real.exp (-(t * B)) * S₀) :=
            div_le_div₀ (by positivity) (hexp_term_le k hk) (by positivity) hS₁_ge
        _ = (Real.exp (t * B) / Real.exp (-(t * B))) * (Real.exp (t * y₀ k) / S₀) := by ring
        _ = Real.exp u * (Real.exp (t * y₀ k) / S₀) := by
            rw [← Real.exp_sub]; congr 2; dsimp [u]; ring
    have hlower : Real.exp (-u) * μ₀ k ≤ μ₁ k := by
      dsimp [μ₁, μ₀]
      calc Real.exp (-u) * (Real.exp (t * y₀ k) / S₀)
          = (Real.exp (-(t * B)) / Real.exp (t * B)) * (Real.exp (t * y₀ k) / S₀) := by
            rw [← Real.exp_sub]; congr 2; dsimp [u]; ring
        _ = (Real.exp (-(t * B)) * Real.exp (t * y₀ k)) / (Real.exp (t * B) * S₀) := by ring
        _ ≤ Real.exp (t * y k) / S₁ :=
            div_le_div₀ (by positivity) (hexp_term_ge k hk) hS₁_pos hS₁_le
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hexp_negu_ge hμ₀_nn
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hexp_u_le hμ₀_nn
      linarith
  have hsum_diff : ∑ k ∈ s, μ₁ k * (y k - y₀ k) - ∑ k ∈ s, μ₀ k * (y k - y₀ k) ≤ 4 * t * B ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k ∈ s, (μ₁ k * (y k - y₀ k) - μ₀ k * (y k - y₀ k))
        ≤ ∑ k ∈ s, (4 * t * B ^ 2) * μ₀ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h1 : μ₁ k * (y k - y₀ k) - μ₀ k * (y k - y₀ k) ≤
              |μ₁ k - μ₀ k| * |y k - y₀ k| := by
            have heq : μ₁ k * (y k - y₀ k) - μ₀ k * (y k - y₀ k) =
                (μ₁ k - μ₀ k) * (y k - y₀ k) := by ring
            rw [heq, ← abs_mul]; exact le_abs_self _
          have h2 : |μ₁ k - μ₀ k| * |y k - y₀ k| ≤ (2 * u * μ₀ k) * B :=
            mul_le_mul (hμ_diff k hk) (hy_diff k hk) (abs_nonneg _) (by positivity)
          have h3 : (2 * u * μ₀ k) * B = (4 * t * B ^ 2) * μ₀ k := by dsimp [u]; ring
          linarith
      _ = (4 * t * B ^ 2) * ∑ k ∈ s, μ₀ k := by rw [← Finset.mul_sum]
      _ = 4 * t * B ^ 2 := by
          have hsum1 : ∑ k ∈ s, μ₀ k = 1 := by
            dsimp [μ₀]; rw [← Finset.sum_div, div_self hS₀_pos.ne']
          rw [hsum1, mul_one]
  dsimp [S₀, S₁, μ₀] at hL_le hsum_diff
  linarith

private lemma sup'_le_logSumExp {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    s.sup' hs y ≤ (1 / t) * Real.log (∑ k ∈ s, Real.exp (t * y k)) := by
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hs y
  rw [hmax]
  have hS_pos : 0 < ∑ k ∈ s, Real.exp (t * y k) := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hle : Real.exp (t * y k₀) ≤ ∑ k ∈ s, Real.exp (t * y k) :=
    Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (t * y j)).le) hk₀
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
  linarith

private lemma logSumExp_le_sup'_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    (1 / t) * Real.log (∑ k ∈ s, Real.exp (t * y k)) ≤
      s.sup' hs y + Real.log (s.card : ℝ) / t := by
  have hS_pos : 0 < ∑ k ∈ s, Real.exp (t * y k) := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hle : ∑ k ∈ s, Real.exp (t * y k) ≤ (s.card : ℝ) * Real.exp (t * s.sup' hs y) := by
    calc ∑ k ∈ s, Real.exp (t * y k) ≤ ∑ _k ∈ s, Real.exp (t * s.sup' hs y) :=
          Finset.sum_le_sum fun k hk ↦
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.le_sup' y hk) ht.le)
      _ = (s.card : ℝ) * Real.exp (t * s.sup' hs y) := by simp
  have hlog := Real.log_le_log hS_pos hle
  rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [one_div, inv_mul_eq_div, div_le_iff₀ ht]
  have hmul : (s.sup' hs y + Real.log (s.card : ℝ) / t) * t =
      t * s.sup' hs y + Real.log (s.card : ℝ) := by
    field_simp [ht.ne']
  linarith

/-! ### 2. Finite-maximum and binary-maximum subdifferential rules (`\cite[Theorem 3.46]{Morduk}`)
-/

private lemma tendsto_finset_sum_local {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum_local {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {S : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma mem_hilbertMordukhovichSubdiffReal_of_mem_const_mul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {x : H} {c : ℝ} (hc : 0 < c) {w : H}
    (hcg_cont : ContinuousAt g x)
    (hw : w ∈ hilbertMordukhovichSubdiffReal (fun z ↦ c * g z) x) :
    c⁻¹ • w ∈ hilbertMordukhovichSubdiffReal g x := by
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with
    ⟨aSeq, bSeq, hbSeq, haSeq, _, hbWeak⟩
  refine mem_hilbertMordukhovichSubdiffReal_iff.2
    ⟨aSeq, fun m ↦ c⁻¹ • bSeq m, fun m ↦ ?_, haSeq, hcg_cont.tendsto.comp haSeq, ?_⟩
  · rw [mem_hilbertFrechetSubdiffReal_iff_eventually]; intro ε hε
    obtain ⟨δ', hδ', hb'⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 (hbSeq m)) (c * ε) (mul_pos hc hε))
    refine Metric.eventually_nhds_iff.2 ⟨δ', hδ', fun z hz ↦ ?_⟩
    have h1 := hb' hz
    have hdiv := (div_le_div_iff_of_pos_right hc).2 h1
    have heq : (c * g (aSeq m) + ⟪bSeq m, z - aSeq m⟫_ℝ - c * ε * ‖z - aSeq m‖) / c =
        g (aSeq m) + ⟪c⁻¹ • bSeq m, z - aSeq m⟫_ℝ - ε * ‖z - aSeq m‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    have heq2 : (c * g z) / c = g z := mul_div_cancel_left₀ _ hc.ne'
    rwa [heq, heq2] at hdiv
  · refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ ?_
    have hL_uk : L (c⁻¹ • w) = c⁻¹ * L w := by rw [map_smul, smul_eq_mul]
    rw [hL_uk]
    simpa only [map_smul, smul_eq_mul] using
      (tendsto_const_nhds (x := c⁻¹)).mul
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hbWeak L)

/-- **Finite-maximum Mordukhovich subdifferential rule with complementary slackness**
(`\cite[Theorem 3.46]{Morduk}`, `main.tex` line 301): for a nonempty finite family `h : ι → H → ℝ`
of functions locally Lipschitz around `xBar`, every `w ∈ ∂^M (max_{k ∈ s} h_k)(xBar)` lies in the
convex hull of `⋃_{k ∈ I(xBar)} ∂^M h_k(xBar)`, i.e., there exist `μ : ι → ℝ` and `u : ι → H`
such that `0 ≤ μ k`, `∑ k ∈ s, μ k = 1`, `μ k * (h k xBar - s.sup' hs (fun j ↦ h j xBar)) = 0`,
`u k ∈ hilbertMordukhovichSubdiffReal (h k) xBar`, and `∑ k ∈ s, μ k • u k = w`. -/
theorem hilbertMordukhovichSubdiffReal_sup'_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (hs : s.Nonempty)
    {h : ι → H → ℝ} {xBar : H}
    (hLip : ∀ k ∈ s, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xBar ∧ LipschitzOnWith K (h k) U) :
    hilbertMordukhovichSubdiffReal (fun z ↦ s.sup' hs (fun k ↦ h k z)) xBar ⊆
      {w : H | ∃ (μ : ι → ℝ) (u : ι → H),
        (∀ k ∈ s, 0 ≤ μ k) ∧ ∑ k ∈ s, μ k = 1 ∧
        (∀ k ∈ s, μ k * (h k xBar - s.sup' hs (fun j ↦ h j xBar)) = 0) ∧
        (∀ k ∈ s, u k ∈ hilbertMordukhovichSubdiffReal (h k) xBar) ∧
        ∑ k ∈ s, μ k • u k = w} := by
  classical
  intro w hw
  choose K_fn U_fn hU_fn hLip_fn using hLip
  have hball_ex : ∀ (k : ι) (hk : k ∈ s), ∃ r > 0, Metric.closedBall xBar r ⊆ U_fn k hk :=
    fun k hk ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hU_fn k hk)
      exact ⟨r / 2, half_pos hr,
        fun z hz ↦ hsub ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hr))⟩
  let r₀ : ℝ := s.inf' hs fun k ↦ if hk : k ∈ s then Classical.choose (hball_ex k hk) else 1
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs).2 fun k hk ↦ by
    simp only [hk, ↓reduceDIte]; exact (Classical.choose_spec (hball_ex k hk)).1
  let K : ℝ≥0 := s.sup' hs fun k ↦ if hk : k ∈ s then K_fn k hk else 0
  have hLip_all : ∀ k ∈ s, LipschitzOnWith K (h k) (Metric.closedBall xBar r₀) := fun k hk ↦ by
    have hK_le : K_fn k hk ≤ K := by
      have h1 := Finset.le_sup' (fun j ↦ if hj : j ∈ s then K_fn j hj else 0) hk
      simp only [hk, ↓reduceDIte] at h1; exact h1
    have hr_le : r₀ ≤ Classical.choose (hball_ex k hk) := by
      have h1 := Finset.inf'_le
        (fun j ↦ if hj : j ∈ s then Classical.choose (hball_ex j hj) else 1) hk
      simp only [hk, ↓reduceDIte] at h1; exact h1
    exact ((hLip_fn k hk).mono ((Metric.closedBall_subset_closedBall hr_le).trans
      (Classical.choose_spec (hball_ex k hk)).2)).weaken hK_le
  let M : H → ℝ := fun z ↦ s.sup' hs (fun k ↦ h k z)
  have hM_Lip : LipschitzOnWith K M (Metric.closedBall xBar r₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [Real.dist_eq, abs_sub_le_iff]
    have hdir : ∀ x y, x ∈ Metric.closedBall xBar r₀ → y ∈ Metric.closedBall xBar r₀ →
        M x - M y ≤ (K : ℝ) * dist x y := fun x y hx hy ↦ by
      obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun k ↦ h k x)
      dsimp [M]; rw [hmax]
      have h1 : h k₀ x - h k₀ y ≤ (K : ℝ) * dist x y := by
        have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hLip_all k₀ hk₀)) x hx y hy
        rw [Real.dist_eq] at hd; exact (le_abs_self _).trans hd
      linarith [Finset.le_sup' (fun k ↦ h k y) hk₀]
    exact ⟨hdir a b ha hb, by rw [dist_comm a b]; exact hdir b a hb ha⟩
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨zSeq, wSeq, hwSeq, hzSeq, _, hwWeak⟩
  obtain ⟨Mw, hMw⟩ := isBounded_iff_forall_norm_le.mp hwWeak.isBounded_range_of_toWeakSpace
  let Mw' : ℝ := max Mw 0
  have hMw'_nn : 0 ≤ Mw' := le_max_right Mw 0
  let sAct : Finset ι := s.filter (fun k ↦ h k xBar = M xBar)
  have hsAct_sub : sAct ⊆ s := Finset.filter_subset _ _
  have hsAct_ne : sAct.Nonempty := by
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun k ↦ h k xBar)
    exact ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hmax.symm⟩⟩
  have hM_eq_act : ∀ᶠ z in 𝓝 xBar, M z = sAct.sup' hsAct_ne (fun k ↦ h k z) := by
    have hcont_M : ContinuousAt M xBar :=
      hM_Lip.continuousOn.continuousAt (Metric.closedBall_mem_nhds xBar hr₀)
    have hall_inact : ∀ k ∈ s, k ∉ sAct → ∀ᶠ z in 𝓝 xBar, h k z < M z := fun k hk hnot ↦ by
      have hneq : h k xBar ≠ M xBar := fun heq ↦ hnot (Finset.mem_filter.2 ⟨hk, heq⟩)
      have hlt : h k xBar < M xBar := lt_of_le_of_ne (Finset.le_sup' (fun j ↦ h j xBar) hk) hneq
      have hcont_k : ContinuousAt (h k) xBar :=
        (hLip_all k hk).continuousOn.continuousAt (Metric.closedBall_mem_nhds xBar hr₀)
      exact ((tendsto_order.1 (hcont_k.tendsto.sub hcont_M.tendsto)).2 0 (sub_neg.2 hlt)).mono
        fun z hz ↦ sub_neg.1 hz
    have hfin : ∀ᶠ z in 𝓝 xBar, ∀ k ∈ s, k ∉ sAct → h k z < M z := by
      have h1 : ∀ k ∈ s, ∀ᶠ z in 𝓝 xBar, k ∉ sAct → h k z < M z := fun k hk ↦ by
        by_cases hmem : k ∈ sAct
        · exact Eventually.of_forall fun _ hnot ↦ (hnot hmem).elim
        · exact (hall_inact k hk hmem).mono fun _ hlt _ ↦ hlt
      exact (eventually_all_finset s).2 h1
    filter_upwards [hfin] with z hz
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun k ↦ h k z)
      by_cases hk₀_act : k₀ ∈ sAct
      · dsimp [M]; rw [hmax]; exact Finset.le_sup' (fun k ↦ h k z) hk₀_act
      · exact absurd ((hz k₀ hk₀ hk₀_act).trans_eq hmax) (lt_irrefl _)
    · obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hsAct_ne (fun k ↦ h k z)
      rw [hmax]; exact Finset.le_sup' (fun k ↦ h k z) (hsAct_sub hk₀)
  obtain ⟨r_act, hr_act, hball_act⟩ := Metric.mem_nhds_iff.1 hM_eq_act
  let r₁ : ℝ := min (r₀ / 2) (r_act / 2)
  have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hr_act)
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun _ ↦ by dsimp [δ]; positivity
  have hex_idx : ∀ (n m : ℕ), ∃ k ≥ m, ‖zSeq k - xBar‖ < min (r₁ / 2) (δ n / 4) := fun n m ↦ by
    have hz_ev : ∀ᶠ k in atTop, ‖zSeq k - xBar‖ < min (r₁ / 2) (δ n / 4) := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hzSeq (min (r₁ / 2) (δ n / 4))
        (lt_min (half_pos hr₁) (by positivity))
    obtain ⟨k, hk_ge, hk_z⟩ := ((eventually_ge_atTop m).and hz_ev).exists
    exact ⟨k, hk_ge, hk_z⟩
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_idx 0 0))
    (fun n prev ↦ Classical.choose (hex_idx (n + 1) (prev + 1)))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex_idx (n + 1) (idx n + 1))).1
  have hidx_z : ∀ n, ‖zSeq (idx n) - xBar‖ < min (r₁ / 2) (δ n / 4) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex_idx 0 0)).2
    | succ n => exact (Classical.choose_spec (hex_idx (n + 1) (idx n + 1))).2
  have hstep_n : ∀ n : ℕ, ∃ (z'' : H) (μ : ι → ℝ) (u : ι → H),
      ‖z'' - xBar‖ < δ n ∧ z'' ∈ Metric.ball xBar r₀ ∧
      (∀ k ∈ s, 0 ≤ μ k) ∧ ∑ k ∈ s, μ k = 1 ∧ (∀ k ∈ s, k ∉ sAct → μ k = 0) ∧
      (∀ k ∈ s, u k ∈ hilbertMordukhovichSubdiffReal (h k) z'') ∧
      (∀ k ∈ s, ‖u k‖ ≤ K) ∧ ‖(∑ k ∈ s, μ k • u k) - wSeq (idx n)‖ ≤ 5 * δ n := fun n ↦ by
    let z₀ := zSeq (idx n)
    let v₀ := wSeq (idx n)
    have hv₀ := hwSeq (idx n)
    obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv₀) (δ n / 4) (by positivity))
    let r_loc : ℝ := min (r₁ / 2) (min (ρ₀ / 2) (δ n / 4))
    have hr_loc : 0 < r_loc := lt_min (half_pos hr₁) (lt_min (half_pos hρ₀) (by positivity))
    have hball_in_r₀ : ∀ z ∈ Metric.closedBall z₀ r_loc, z ∈ Metric.ball xBar r₀ := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z - xBar‖ ≤ ‖z - z₀‖ + ‖z₀ - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hr₁_le : r₁ ≤ r₀ / 2 := min_le_left _ _
      linarith [hz.trans (min_le_left _ _), (hidx_z n).trans_le (min_le_left _ _)]
    have hball_in_act : ∀ z ∈ Metric.closedBall z₀ r_loc, z ∈ Metric.ball xBar r_act :=
      fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have htri : ‖z - xBar‖ ≤ ‖z - z₀‖ + ‖z₀ - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hr₁_le : r₁ ≤ r_act / 2 := min_le_right _ _
        linarith [hz.trans (min_le_left _ _), (hidx_z n).trans_le (min_le_left _ _)]
    let ε_lse : ℝ := (δ n / 4) * (r_loc / 2)
    have hε_lse : 0 < ε_lse := by dsimp [ε_lse]; positivity
    let lamBP : ℝ := r_loc / 2
    have hlamBP : 0 < lamBP := half_pos hr_loc
    let t : ℝ := ((sAct.card : ℝ) + 1) / ε_lse
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hlog_le : Real.log (sAct.card : ℝ) / t ≤ ε_lse := by
      have hcard_pos : (0 : ℝ) < sAct.card := Nat.cast_pos.2 hsAct_ne.card_pos
      have hlog1 : Real.log (sAct.card : ℝ) ≤ (sAct.card : ℝ) :=
        (Real.log_le_sub_one_of_pos hcard_pos).trans (by linarith)
      rw [div_le_iff₀ ht_pos]
      have hcalc : ε_lse * t = (sAct.card : ℝ) + 1 := by
        dsimp [t]; field_simp [hε_lse.ne']
      linarith
    let L : H → ℝ := fun z ↦ (1 / t) * Real.log (∑ k ∈ sAct, Real.exp (t * h k z))
    let baseL : H → ℝ := fun z ↦ L z - ⟪v₀, z - z₀⟫_ℝ + (δ n / 4) * ‖z - z₀‖
    let Φ : H → EReal := fun z ↦ if z ∈ Metric.closedBall z₀ r_loc then (baseL z : EReal) else ⊤
    have hL_cont : ContinuousOn L (Metric.closedBall z₀ r_loc) := by
      refine continuousOn_const.mul (ContinuousOn.log ?_ fun z _ ↦
        (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) hsAct_ne).ne')
      exact continuousOn_finset_sum_local sAct fun k hk ↦
        Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((hLip_all k (hsAct_sub hk)).continuousOn.mono
            fun z hz ↦ Metric.ball_subset_closedBall (hball_in_r₀ z hz)))
    have hbaseL_cont : ContinuousOn baseL (Metric.closedBall z₀ r_loc) :=
      (hL_cont.sub (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn).add
        (continuousOn_const.mul (continuous_id.sub continuous_const).norm.continuousOn)
    have hΦ_lsc : LowerSemicontinuous Φ := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
      cases a using EReal.rec with
      | bot =>
        have hempty : Φ ⁻¹' Iic (⊥ : EReal) = ∅ := by
          ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, Φ]; split_ifs <;> simp
        rw [hempty]; exact isClosed_empty
      | top => simp
      | coe a =>
        have heq : Φ ⁻¹' Iic (a : EReal) = Metric.closedBall z₀ r_loc ∩ baseL ⁻¹' Iic a := by
          ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Φ]
          split_ifs with hz
          · simp only [Set.mem_Iic, EReal.coe_le_coe_iff, hz, true_and]
          · simp [hz]
        rw [heq]
        exact hbaseL_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
    have hz₀_mem : z₀ ∈ Metric.closedBall z₀ r_loc := Metric.mem_closedBall_self hr_loc.le
    have hΦ_z₀ : Φ z₀ = (baseL z₀ : EReal) := by simp only [Φ, hz₀_mem, ↓reduceIte]
    have hΦ_min : ∀ z : H, Φ z₀ ≤ Φ z + (ε_lse : EReal) := fun z ↦ by
      rw [hΦ_z₀]; dsimp [Φ]; split_ifs with hz
      · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        have hM_z₀ : M z₀ = sAct.sup' hsAct_ne (fun k ↦ h k z₀) :=
          hball_act (hball_in_act z₀ hz₀_mem)
        have hM_z : M z = sAct.sup' hsAct_ne (fun k ↦ h k z) :=
          hball_act (hball_in_act z hz)
        have hL₀ : L z₀ ≤ M z₀ + ε_lse := by
          rw [hM_z₀]; linarith [logSumExp_le_sup'_add sAct hsAct_ne ht_pos (fun k ↦ h k z₀)]
        have hLz : M z ≤ L z := by
          rw [hM_z]; exact sup'_le_logSumExp sAct hsAct_ne ht_pos (fun k ↦ h k z)
        have hfrech : M z₀ + ⟪v₀, z - z₀⟫_ℝ - (δ n / 4) * ‖z - z₀‖ ≤ M z := by
          apply hball₀
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          rw [dist_eq_norm]; exact hz.trans_lt ((min_le_right _ _).trans_lt
            (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)))
        have hbase0 : baseL z₀ = L z₀ := by simp [baseL]
        rw [hbase0]; dsimp [baseL]; linarith
      · simp
    have hΦ_bdd : ∃ m : ℝ, ∀ z : H, (m : EReal) ≤ Φ z := by
      refine ⟨L z₀ - ε_lse, fun z ↦ ?_⟩
      have h1 := hΦ_min z
      rw [hΦ_z₀] at h1
      dsimp [Φ]; split_ifs with hz
      · simp only [Φ, hz, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hbase0 : baseL z₀ = L z₀ := by simp [baseL]
        rw [hbase0] at h1; linarith
      · exact le_top
    obtain ⟨z', ψ, gBP, hz'_lam, _, _, hΦ_min', hψ_deriv, hgBP_norm⟩ :=
      exists_borwein_preiss_min zero_lt_one zero_lt_one
        (fun y ↦ ⟨by rw [one_mul], by rw [one_mul]⟩) norm_zero norm_neg norm_add_le
        (fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt)
        hΦ_lsc hΦ_bdd hε_lse hlamBP (by rw [hΦ_z₀]; exact EReal.coe_ne_top _) hΦ_min
    have hz'_dist : ‖z' - z₀‖ ≤ r_loc / 2 := hz'_lam
    have hz'_ball : z' ∈ Metric.ball z₀ r_loc := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hz'_dist.trans_lt (half_lt_self hr_loc)
    have hz'_closed : z' ∈ Metric.closedBall z₀ r_loc := Metric.ball_subset_closedBall hz'_ball
    have hΦ_z' : Φ z' = (baseL z' : EReal) := by simp only [Φ, hz'_closed, ↓reduceIte]
    let S' : ℝ := ∑ j ∈ sAct, Real.exp (t * h j z')
    have hS'_pos : 0 < S' := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hsAct_ne
    let μ : ι → ℝ := fun k ↦ if k ∈ sAct then Real.exp (t * h k z') / S' else 0
    have hμ_nn : ∀ k ∈ s, 0 ≤ μ k := fun k _ ↦ by
      dsimp [μ]; split_ifs <;> positivity
    have hμ_inact : ∀ k ∈ s, k ∉ sAct → μ k = 0 := fun k _ hnot ↦ by simp [μ, hnot]
    have hμ_sum : ∑ k ∈ s, μ k = 1 := by
      have hsAct_eq : s.filter (· ∈ sAct) = sAct :=
        Finset.ext fun k ↦ ⟨fun hk ↦ (Finset.mem_filter.1 hk).2,
          fun hk ↦ Finset.mem_filter.2 ⟨hsAct_sub hk, hk⟩⟩
      have heq : ∑ k ∈ s, μ k = ∑ k ∈ sAct, Real.exp (t * h k z') / S' := by
        calc ∑ k ∈ s, (if k ∈ sAct then Real.exp (t * h k z') / S' else 0)
            = ∑ k ∈ s.filter (· ∈ sAct), Real.exp (t * h k z') / S' :=
              (Finset.sum_filter (· ∈ sAct) _).symm
          _ = ∑ k ∈ sAct, Real.exp (t * h k z') / S' := by rw [hsAct_eq]
      rw [heq, ← Finset.sum_div, div_self hS'_pos.ne']
    let linObj : H → ℝ := fun z ↦ ∑ k ∈ sAct, (Real.exp (t * h k z') / S') * h k z
    have hlin_cont : ContinuousOn linObj (Metric.closedBall z₀ r_loc) :=
      continuousOn_finset_sum_local sAct fun k hk ↦
        continuousOn_const.mul ((hLip_all k (hsAct_sub hk)).continuousOn.mono
          fun z hz ↦ Metric.ball_subset_closedBall (hball_in_r₀ z hz))
    obtain ⟨ρ_ψ, hρ_ψ, hball_ψ⟩ := Metric.mem_nhds_iff.1
      (hψ_deriv.isLittleO.bound (by positivity : (0 : ℝ) < δ n / 4))
    let r_u : ℝ := min (r_loc - ‖z' - z₀‖)
      (min (ρ_ψ / 2) ((δ n / 4) / (16 * (t + 1) * ((K : ℝ) + 1) ^ 2)))
    have hden_pos : 0 < 16 * (t + 1) * ((K : ℝ) + 1) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (by linarith [ht_pos]))
        (sq_pos_of_pos (by linarith [K.coe_nonneg]))
    have hr_u : 0 < r_u :=
      lt_min (by linarith) (lt_min (half_pos hρ_ψ) (div_pos (by linarith [hδ_pos n]) hden_pos))
    let v_lin : H := v₀ - (InnerProductSpace.toDual ℝ H).symm gBP
    have hlin_approx : ∀ z ∈ Metric.closedBall z' r_u,
        linObj z' + ⟪v_lin, z - z'⟫_ℝ - (3 * δ n / 4) * ‖z - z'‖ ≤ linObj z := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz_loc : z ∈ Metric.closedBall z₀ r_loc := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖z - z₀‖ ≤ ‖z - z'‖ + ‖z' - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [hz.trans (min_le_left _ _)]
      have h1 := hΦ_min' z
      simp only [hΦ_z', Φ, hz_loc, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      have hlin_diff : linObj z - linObj z' =
          ∑ k ∈ sAct, (Real.exp (t * h k z') / S') * (h k z - h k z') := by
        dsimp [linObj]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hz_r_quad : ‖z - z'‖ ≤ (δ n / 4) / (16 * (t + 1) * ((K : ℝ) + 1) ^ 2) :=
        hz.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hδ_le_one : δ n ≤ 1 := by
        dsimp [δ]; rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hquad_bound : 4 * (t + 1) * ((K : ℝ) + 1) ^ 2 * ‖z - z'‖ ≤ δ n / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hz_r_quad hden_pos.le
        have heq : 16 * (t + 1) * ((K : ℝ) + 1) ^ 2 *
            ((δ n / 4) / (16 * (t + 1) * ((K : ℝ) + 1) ^ 2)) = δ n / 4 :=
          mul_div_cancel₀ _ hden_pos.ne'
        rw [heq] at hmul
        have hnn_term : 0 ≤ (t + 1) * ((K : ℝ) + 1) ^ 2 * ‖z - z'‖ :=
          mul_nonneg (mul_nonneg (by linarith [ht_pos]) (sq_nonneg _)) (norm_nonneg _)
        linarith
      have hK_le_sq : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
        have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
        have hsq : ((K : ℝ) + 1) ^ 2 = (K : ℝ) ^ 2 + 2 * (K : ℝ) + 1 := by ring
        have hsq_nn : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg _
        linarith
      have hKsq_le : (K : ℝ) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by
        have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
        have hsq : ((K : ℝ) + 1) ^ 2 = (K : ℝ) ^ 2 + 2 * (K : ℝ) + 1 := by ring
        linarith
      have htB : 2 * (t * ((K : ℝ) * ‖z - z'‖)) ≤ 1 / 2 := by
        have htk : t * (K : ℝ) ≤ (t + 1) * ((K : ℝ) + 1) ^ 2 :=
          mul_le_mul (by linarith) hK_le_sq K.coe_nonneg (by linarith [ht_pos])
        have ha : t * ((K : ℝ) * ‖z - z'‖) ≤ (t + 1) * ((K : ℝ) + 1) ^ 2 * ‖z - z'‖ := by
          calc t * ((K : ℝ) * ‖z - z'‖) = (t * (K : ℝ)) * ‖z - z'‖ := by ring
            _ ≤ ((t + 1) * ((K : ℝ) + 1) ^ 2) * ‖z - z'‖ :=
              mul_le_mul_of_nonneg_right htk (norm_nonneg _)
        have hnn_a : 0 ≤ t * ((K : ℝ) * ‖z - z'‖) :=
          mul_nonneg ht_pos.le (mul_nonneg K.coe_nonneg (norm_nonneg _))
        linarith [ha, hnn_a, hquad_bound, hδ_le_one]
      have hjens_raw := logSumExp_sub_le_sum_mul_add sAct hsAct_ne ht_pos
        (fun k ↦ h k z') (fun k ↦ h k z) (mul_nonneg K.coe_nonneg (norm_nonneg _))
        (fun k hk ↦ by
          have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hLip_all k (hsAct_sub hk))) z
            (Metric.ball_subset_closedBall (hball_in_r₀ z hz_loc)) z'
            (Metric.ball_subset_closedBall (hball_in_r₀ z' hz'_closed))
          rwa [Real.dist_eq, dist_eq_norm] at hd)
        htB
      have hquad_le : 4 * t * ((K : ℝ) * ‖z - z'‖) ^ 2 ≤ (δ n / 4) * ‖z - z'‖ := by
        have htk : 4 * t * (K : ℝ) ^ 2 ≤ 4 * (t + 1) * ((K : ℝ) + 1) ^ 2 :=
          mul_le_mul (by linarith) hKsq_le (sq_nonneg _) (by linarith [ht_pos])
        calc 4 * t * ((K : ℝ) * ‖z - z'‖) ^ 2 =
              (4 * t * (K : ℝ) ^ 2) * ‖z - z'‖ * ‖z - z'‖ := by ring
          _ ≤ (4 * (t + 1) * ((K : ℝ) + 1) ^ 2) * ‖z - z'‖ * ‖z - z'‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right htk (norm_nonneg _)) (norm_nonneg _)
          _ = (4 * (t + 1) * ((K : ℝ) + 1) ^ 2 * ‖z - z'‖) * ‖z - z'‖ := by ring
          _ ≤ (δ n / 4) * ‖z - z'‖ :=
              mul_le_mul_of_nonneg_right hquad_bound (norm_nonneg _)
      rw [← hlin_diff] at hjens_raw
      change L z - L z' ≤ (linObj z - linObj z') + 4 * t * ((K : ℝ) * ‖z - z'‖) ^ 2 at hjens_raw
      have hjens_ub : L z - L z' ≤ (linObj z - linObj z') + (δ n / 4) * ‖z - z'‖ := by
        generalize L z = aLz, L z' = aLz', linObj z = aLin, linObj z' = aLin' at hjens_raw ⊢
        linarith [hjens_raw, hquad_le]
      have htri_z₀ : ‖z - z₀‖ - ‖z' - z₀‖ ≤ ‖z - z'‖ := by
        have : z - z₀ = (z' - z₀) + (z - z') := by abel
        rw [this]; linarith [norm_add_le (z' - z₀) (z - z')]
      have hψ_le : ψ z - ψ z' ≤
          ⟪(InnerProductSpace.toDual ℝ H).symm gBP, z - z'⟫_ℝ + (δ n / 4) * ‖z - z'‖ := by
        have hz_ρψ : dist z z' < ρ_ψ := by
          rw [dist_eq_norm]
          linarith [hz.trans ((min_le_right _ _).trans (min_le_left _ _)), half_lt_self hρ_ψ]
        have hrem : ‖ψ z - ψ z' - gBP (z - z')‖ ≤ (δ n / 4) * ‖z - z'‖ := by
          simpa [Real.norm_eq_abs] using hball_ψ hz_ρψ
        have heval : gBP (z - z') = ⟪(InnerProductSpace.toDual ℝ H).symm gBP, z - z'⟫_ℝ := by
          have h2 : InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm gBP) = gBP :=
            (InnerProductSpace.toDual ℝ H).apply_symm_apply gBP
          exact (DFunLike.congr_fun h2 (z - z')).symm.trans
            (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ))
        rw [← heval]; linarith [(le_abs_self (ψ z - ψ z' - gBP (z - z'))).trans hrem]
      have hv_lin_inner : ⟪v_lin, z - z'⟫_ℝ =
          ⟪v₀, z - z'⟫_ℝ - ⟪(InnerProductSpace.toDual ℝ H).symm gBP, z - z'⟫_ℝ := by
        dsimp [v_lin]; rw [inner_sub_left]
      have hv₀_split : ⟪v₀, z - z₀⟫_ℝ - ⟪v₀, z' - z₀⟫_ℝ = ⟪v₀, z - z'⟫_ℝ := by
        have : (z - z₀) - (z' - z₀) = z - z' := by abel
        rw [← inner_sub_right, this]
      dsimp [baseL] at h1
      have heps_mul := mul_le_mul_of_nonneg_left htri_z₀ (by positivity : 0 ≤ δ n / 4)
      rw [mul_sub] at heps_mul
      have h34 : (3 * δ n / 4) * ‖z - z'‖ = 3 * ((δ n / 4) * ‖z - z'‖) := by ring
      generalize L z = aLz, L z' = aLz', linObj z = aLin, linObj z' = aLin' at h1 hjens_ub ⊢
      linarith [h1, hjens_ub, hψ_le, heps_mul, hv_lin_inner, hv₀_split, h34]
    obtain ⟨z'', v'', hz''_ball_z', hz''_dist, hv''_frech, hv''_diff⟩ :=
      exists_mem_hilbertFrechetSubdiffReal_near_of_approx
        hr_u (by positivity : (0 : ℝ) < 3 * δ n / 4)
        (hlin_cont.mono fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
          have htri : ‖z - z₀‖ ≤ ‖z - z'‖ + ‖z' - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          linarith [hz.trans (min_le_left _ _)])
        hlin_approx
    have hz''_closed_z₀ : z'' ∈ Metric.closedBall z₀ r_loc := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖z'' - z'‖ < r_u := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 hz''_ball_z'
      have htri : ‖z'' - z₀‖ ≤ ‖z'' - z'‖ + ‖z' - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [h1.le.trans (min_le_left _ _)]
    have hz''_ball : z'' ∈ Metric.ball xBar r₀ := hball_in_r₀ z'' hz''_closed_z₀
    have hz''_xBar : ‖z'' - xBar‖ < δ n := by
      have h1 : ‖z'' - z'‖ ≤ 3 * δ n / 8 := by linarith [hz''_dist]
      have hr_loc_δ : r_loc ≤ δ n / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : ‖z' - z₀‖ ≤ δ n / 8 := by linarith [hz'_dist, hr_loc_δ]
      have hz₀_xBar : ‖z₀ - xBar‖ < δ n / 4 := (hidx_z n).trans_le (min_le_right _ _)
      have htri : ‖z'' - xBar‖ ≤ ‖z'' - z'‖ + (‖z' - z₀‖ + ‖z₀ - xBar‖) := by
        calc ‖z'' - xBar‖ ≤ ‖z'' - z'‖ + ‖z' - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖z'' - z'‖ + (‖z' - z₀‖ + ‖z₀ - xBar‖) := by
            linarith [norm_sub_le_norm_sub_add_norm_sub z' z₀ xBar]
      linarith [h1, h2, hz₀_xBar, htri]
    have hlin_eq_s : linObj = fun z ↦ ∑ k ∈ s, μ k * h k z := by
      ext z; dsimp [linObj, μ]
      have hsAct_eq : s.filter (· ∈ sAct) = sAct :=
        (Finset.filter_mem_eq_inter (s := s) (t := sAct)).trans (Finset.inter_eq_right.2 hsAct_sub)
      calc ∑ k ∈ sAct, (Real.exp (t * h k z') / S') * h k z
          = ∑ k ∈ s.filter (· ∈ sAct), (Real.exp (t * h k z') / S') * h k z := by rw [hsAct_eq]
        _ = ∑ k ∈ s, if k ∈ sAct then (Real.exp (t * h k z') / S') * h k z else 0 :=
            Finset.sum_filter (· ∈ sAct) _
        _ = ∑ k ∈ s, (if k ∈ sAct then Real.exp (t * h k z') / S' else 0) * h k z :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hv''_mord : v'' ∈ hilbertMordukhovichSubdiffReal (fun z ↦ ∑ k ∈ s, μ k * h k z) z'' := by
      rw [← hlin_eq_s]
      exact hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal linObj z'' hv''_frech
    have hLip_scaled : ∀ k ∈ s, ∃ (Kk : ℝ≥0) (Uk : Set H), Uk ∈ 𝓝 z'' ∧
        LipschitzOnWith Kk (fun z ↦ μ k * h k z) Uk := fun k hk ↦ by
      refine ⟨Real.toNNReal (μ k) * K, Metric.ball xBar r₀,
        Metric.isOpen_ball.mem_nhds hz''_ball, ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (hμ_nn k hk), Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (hμ_nn k hk), mul_assoc]
      have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hLip_all k hk)) a
        (Metric.ball_subset_closedBall ha) b (Metric.ball_subset_closedBall hb)
      rw [Real.dist_eq] at hd
      exact mul_le_mul_of_nonneg_left hd (hμ_nn k hk)
    obtain ⟨w_k, hw_k_mem, hw_k_sum⟩ :=
      hilbertMordukhovichSubdiffReal_sum_subset s hLip_scaled hv''_mord
    have hu_ex : ∀ k ∈ s, ∃ uk ∈ hilbertMordukhovichSubdiffReal (h k) z'',
        ‖uk‖ ≤ K ∧ μ k • uk = w_k k := fun k hk ↦ by
      have hz''_nhds : Metric.closedBall xBar r₀ ∈ 𝓝 z'' :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz''_ball) Metric.ball_subset_closedBall
      by_cases hμ0 : μ k = 0
      · obtain ⟨uk, huk⟩ := nonempty_hilbertMordukhovichSubdiffReal_of_lipschitzOnWith
          hz''_nhds (hLip_all k hk)
        have huk_norm := norm_le_of_mem_hilbertMordukhovichSubdiffReal hz''_nhds (hLip_all k hk) huk
        have hwk0 : w_k k = 0 := by
          have hmem0 := hw_k_mem k hk
          simp only [hμ0, zero_mul] at hmem0
          have hzero : hilbertMordukhovichSubdiffReal (fun _ : H ↦ (0 : ℝ)) z'' = {0} := by
            have hstrict : HasStrictFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) z'' := by
              rw [map_zero]; exact hasStrictFDerivAt_const 0 z''
            exact hstrict.hilbertMordukhovichSubdiffReal_eq_singleton
          rwa [hzero, mem_singleton_iff] at hmem0
        exact ⟨uk, huk, huk_norm, by simp [hμ0, hwk0]⟩
      · have hμ_pos : 0 < μ k := lt_of_le_of_ne (hμ_nn k hk) (Ne.symm hμ0)
        have huk_mem := mem_hilbertMordukhovichSubdiffReal_of_mem_const_mul hμ_pos
          ((hLip_all k hk).continuousOn.continuousAt hz''_nhds) (hw_k_mem k hk)
        have huk_norm := norm_le_of_mem_hilbertMordukhovichSubdiffReal hz''_nhds
          (hLip_all k hk) huk_mem
        exact ⟨(μ k)⁻¹ • w_k k, huk_mem, huk_norm, smul_inv_smul₀ hμ_pos.ne' (w_k k)⟩
    let u : ι → H := fun k ↦ if hk : k ∈ s then Classical.choose (hu_ex k hk) else 0
    have hu_mem : ∀ k ∈ s, u k ∈ hilbertMordukhovichSubdiffReal (h k) z'' := fun k hk ↦ by
      simp only [u, hk, ↓reduceDIte]; exact (Classical.choose_spec (hu_ex k hk)).1
    have hu_norm : ∀ k ∈ s, ‖u k‖ ≤ K := fun k hk ↦ by
      simp only [u, hk, ↓reduceDIte]; exact (Classical.choose_spec (hu_ex k hk)).2.1
    have hu_smul : ∑ k ∈ s, μ k • u k = v'' := by
      calc ∑ k ∈ s, μ k • u k = ∑ k ∈ s, w_k k :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp only [u, hk, ↓reduceDIte]; exact (Classical.choose_spec (hu_ex k hk)).2.2
        _ = v'' := hw_k_sum
    have hv''_v₀ : ‖v'' - v₀‖ ≤ 5 * δ n := by
      have hsplit : v'' - v₀ = (v'' - v_lin) - (InnerProductSpace.toDual ℝ H).symm gBP := by
        dsimp [v_lin]; abel
      rw [hsplit]
      have h1 : ‖(v'' - v_lin) - (InnerProductSpace.toDual ℝ H).symm gBP‖ ≤
          ‖v'' - v_lin‖ + ‖(InnerProductSpace.toDual ℝ H).symm gBP‖ := norm_sub_le _ _
      have h2 : ‖v'' - v_lin‖ ≤ 3 * δ n / 2 := by linarith [hv''_diff]
      have h3 : ‖(InnerProductSpace.toDual ℝ H).symm gBP‖ ≤ 3 * δ n := by
        rw [LinearIsometryEquiv.norm_map]
        have hcalc : (32 * 1 * ε_lse) / (3 * (r_loc / 2)) = 8 * δ n / 3 := by
          dsimp [ε_lse]; field_simp [hr_loc.ne']; ring
        linarith [(hδ_pos n).le]
      linarith [(hδ_pos n).le]
    exact ⟨z'', μ, u, hz''_xBar, hz''_ball, hμ_nn, hμ_sum, hμ_inact, hu_mem, hu_norm,
      by rwa [hu_smul]⟩
  choose z'' μSeq uSeq hz''_xBar hz''_ball hμ_nn hμ_sum hμ_inact hu_mem hu_norm hcomb_diff
    using hstep_n
  obtain ⟨φ₁, μ, hφ₁, hμ_lim_nn, _, hμ_lim⟩ :=
    exists_subseq_tendsto_Icc_finset s hμ_nn fun n k hk ↦ by
      have hle := Finset.single_le_sum (fun j hj ↦ hμ_nn n j hj) hk
      linarith [hμ_sum n]
  obtain ⟨φ₂, u, hφ₂, _, hu_weak⟩ :=
    exists_subseq_tendsto_weak_finset s K.coe_nonneg fun n k hk ↦ hu_norm (φ₁ n) k hk
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz''_lim : Tendsto (fun n ↦ z'' (φ n)) atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hδn := hN (φ n) (hn.trans (hφ.id_le n))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
    exact (hz''_xBar (φ n)).trans hδn
  have hμ_lim_sum : ∑ k ∈ s, μ k = 1 := by
    have hlim : Tendsto (fun n ↦ ∑ k ∈ s, μSeq (φ n) k) atTop (𝓝 (∑ k ∈ s, μ k)) :=
      tendsto_finset_sum_local s fun k hk ↦ (hμ_lim k hk).comp hφ₂.tendsto_atTop
    have hconst : (fun n ↦ ∑ k ∈ s, μSeq (φ n) k) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hμ_sum (φ n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hμ_slack : ∀ k ∈ s, μ k * (h k xBar - s.sup' hs (fun j ↦ h j xBar)) = 0 := by
    intro k hk
    by_cases hact : k ∈ sAct
    · have heq := (Finset.mem_filter.1 hact).2
      dsimp [M] at heq; rw [heq, sub_self, mul_zero]
    · have hlim : Tendsto (fun n ↦ μSeq (φ n) k) atTop (𝓝 (μ k)) :=
        (hμ_lim k hk).comp hφ₂.tendsto_atTop
      have hzero : (fun n ↦ μSeq (φ n) k) = fun _ ↦ (0 : ℝ) :=
        funext fun n ↦ hμ_inact (φ n) k hk hact
      rw [hzero] at hlim
      have hμ0 : μ k = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
      rw [hμ0, zero_mul]
  have hu_lim_mem : ∀ k ∈ s, u k ∈ hilbertMordukhovichSubdiffReal (h k) xBar := fun k hk ↦
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak
      (Metric.closedBall_mem_nhds xBar hr₀) (hLip_all k hk) hz''_lim
      (fun n ↦ hu_mem (φ n) k hk) (hu_weak k hk)
  let lhsVec : H := ∑ k ∈ s, μ k • u k
  have hcomb_eq : lhsVec = w := by
    have hcomb_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k))
        atTop (𝓝 (toWeakSpace ℝ H lhsVec)) := by
      dsimp [lhsVec]
      simp only [map_sum]
      refine tendsto_finset_sum_local s fun k hk ↦ ?_
      have hμk : Tendsto (fun n ↦ μSeq (φ n) k) atTop (𝓝 (μ k)) :=
        (hμ_lim k hk).comp hφ₂.tendsto_atTop
      have hsmul := hμk.smul (hu_weak k hk)
      exact hsmul
    have hdiff_zero : Tendsto
        (fun n ↦ toWeakSpace ℝ H ((∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k) - wSeq (idx (φ n))))
        atTop (𝓝 (toWeakSpace ℝ H 0)) := by
      refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ ?_
      rw [map_zero, Metric.tendsto_atTop]; intro ε hε
      have hL : 0 < ‖L‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim (ε / (5 * (‖L‖ + 1))) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hδn := hN (φ n) (hn.trans (hφ.id_le n))
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
      let diffVec : H := (∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k) - wSeq (idx (φ n))
      calc |L diffVec|
          ≤ ‖L‖ * ‖diffVec‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (5 * δ (φ n)) :=
          mul_le_mul_of_nonneg_left (hcomb_diff (φ n)) (norm_nonneg L)
        _ ≤ (‖L‖ + 1) * (5 * δ (φ n)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (‖L‖ + 1) * (5 * (ε / (5 * (‖L‖ + 1)))) :=
          mul_lt_mul_of_pos_left (by linarith) hL
        _ = ε := by field_simp [hL.ne']
    have hw_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (wSeq (idx (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ H w)) :=
      hwWeak.comp (hidx_mono.comp hφ).tendsto_atTop
    have hsub_add : ∀ n, toWeakSpace ℝ H
        (((∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k) - wSeq (idx (φ n))) + wSeq (idx (φ n))) =
        toWeakSpace ℝ H (∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k) := fun n ↦ by
      rw [sub_add_cancel]
    have hcomb_weak' : Tendsto (fun n ↦ toWeakSpace ℝ H (∑ k ∈ s, μSeq (φ n) k • uSeq (φ n) k))
        atTop (𝓝 (toWeakSpace ℝ H w)) := by
      have hadd := hdiff_zero.add hw_sub
      simp only [← map_add, hsub_add, zero_add] at hadd
      exact hadd
    exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hcomb_weak hcomb_weak')
  exact ⟨μ, u, hμ_lim_nn, hμ_lim_sum, hμ_slack, hu_lim_mem, hcomb_eq⟩

/-- **Binary Mordukhovich limiting subdifferential maximum rule with complementary slackness**
(`\cite[Theorem 3.46]{Morduk}`): for `f, g : H → ℝ` locally Lipschitz around `xBar`, every
`w ∈ hilbertMordukhovichSubdiffReal (fun z ↦ max (f z) (g z)) xBar` has the form
`t • u + (1 - t) • v` with `0 ≤ t ≤ 1`, `u ∈ ∂^M f(xBar)`, `v ∈ ∂^M g(xBar)`,
`t * (f xBar - max (f xBar) (g xBar)) = 0`, and `(1 - t) * (g xBar - max (f xBar) (g xBar)) = 0`. -/
theorem hilbertMordukhovichSubdiffReal_max_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {xBar : H}
    {Uf Ug : Set H} {Kf Kg : ℝ≥0} (hUf : Uf ∈ 𝓝 xBar) (hLipf : LipschitzOnWith Kf f Uf)
    (hUg : Ug ∈ 𝓝 xBar) (hLipg : LipschitzOnWith Kg g Ug) :
    hilbertMordukhovichSubdiffReal (fun z ↦ max (f z) (g z)) xBar ⊆
      {w : H | ∃ (t : ℝ) (u v : H), 0 ≤ t ∧ t ≤ 1 ∧
        t * (f xBar - max (f xBar) (g xBar)) = 0 ∧
        (1 - t) * (g xBar - max (f xBar) (g xBar)) = 0 ∧
        u ∈ hilbertMordukhovichSubdiffReal f xBar ∧
        v ∈ hilbertMordukhovichSubdiffReal g xBar ∧
        t • u + (1 - t) • v = w} := by
  intro w hw
  let h : Bool → H → ℝ := fun b z ↦ bif b then f z else g z
  let sBool : Finset Bool := {true, false}
  have hsBool_ne : sBool.Nonempty := ⟨true, by simp [sBool]⟩
  have hsup_eq : (fun z ↦ sBool.sup' hsBool_ne (fun b ↦ h b z)) =
      fun z ↦ max (f z) (g z) := by
    ext z; simp [sBool, h]
  rw [← hsup_eq] at hw
  obtain ⟨μ, u, hμ_nn, hμ_sum, hμ_slack, hu_mem, hcomb⟩ :=
    hilbertMordukhovichSubdiffReal_sup'_subset sBool hsBool_ne
      (fun b _ ↦ by
        cases b with
        | false => exact ⟨Kg, Ug, hUg, hLipg⟩
        | true => exact ⟨Kf, Uf, hUf, hLipf⟩) hw
  have hne_tf : (true : Bool) ≠ false := by decide
  simp only [sBool, Finset.sum_pair hne_tf] at hμ_sum hcomb
  have h1t : μ false = 1 - μ true := by linarith
  have hsup_bool : sBool.sup' hsBool_ne (fun b ↦ h b xBar) = max (f xBar) (g xBar) :=
    congrFun hsup_eq xBar
  have hslack_t := hμ_slack true (by simp [sBool])
  have hslack_f := hμ_slack false (by simp [sBool])
  rw [hsup_bool] at hslack_t hslack_f
  dsimp [h] at hslack_t hslack_f
  refine ⟨μ true, u true, u false, hμ_nn true (by simp [sBool]),
    by linarith [hμ_nn false (by simp [sBool])],
    hslack_t,
    by rw [← h1t]; exact hslack_f,
    hu_mem true (by simp [sBool]),
    hu_mem false (by simp [sBool]),
    by rw [← h1t]; exact hcomb⟩

end MaxRules

end Papers.arxiv_2403_09922
