module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Appendix Technical Inequalities, Power Derivatives, and Sequence Ratio Lemma

This module formalizes the real-analytic power inequalities, signed-power continuity and
differentiability lemmas for exponent `ν > 1`, and the scalar sequence ratio lemma from the
appendices of Brilli, Custódio, Liuzzi, and Silva (`arXiv:2407.21634`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2407_21634.lemma2_appendix`: subadditivity `(a + b) ^ p ≤ a ^ p + b ^ p` for
  `0 ≤ a`, `0 ≤ b`, and `0 < p ≤ 1`.
* `Papers.arxiv_2407_21634.lemma3_appendix_abs`: Hölder continuity bound
  `|(|a| ^ p) - |b| ^ p| ≤ |a - b| ^ p` for `0 < p ≤ 1`.
* `Papers.arxiv_2407_21634.lemma3_appendix_max`: Hölder continuity bound
  `|(max a 0) ^ p - (max b 0) ^ p| ≤ |a - b| ^ p` for `0 < p ≤ 1`.
* `Papers.arxiv_2407_21634.abs_signedRpow_sub_le`: signed-power Hölder bound
  `|Real.sign a * |a| ^ p - Real.sign b * |b| ^ p| ≤ 2 * |a - b| ^ p` for `0 < p ≤ 1`.
* `Papers.arxiv_2407_21634.continuous_realSign_mul_abs_rpow`: continuity of
  `t ↦ Real.sign t * |t| ^ p` for `0 < p`.
* `Papers.arxiv_2407_21634.hasDerivAt_abs_rpow`: derivative of `x ↦ |x| ^ ν` for `1 < ν`.
* `Papers.arxiv_2407_21634.hasDerivAt_max_zero_rpow`: derivative of `x ↦ (max x 0) ^ ν` for
  `1 < ν`.
* `Papers.arxiv_2407_21634.lemma1_appendix`: scalar sequence ratio lemma extracting either
  convergence of all sequences to zero or a convergent normalized subsequence with bounded limits
  and normalizing coordinate `|z s| = 1`.

## Source correspondence

* Appendix A, first lemma (`lemma2_appendix`): `lemma2_appendix`.
* Appendix A, second lemma (`lemma3_appendix`): `lemma3_appendix_abs` and `lemma3_appendix_max`.
* Derivative support for `|h x| ^ ν` and `(max (h x) 0) ^ ν` with `ν ∈ (1, 2]`:
  `abs_signedRpow_sub_le`, `continuous_realSign_mul_abs_rpow`, `hasDerivAt_abs_rpow`,
  `hasDerivAt_max_zero_rpow`.
* Appendix B, scalar sequence ratio lemma (`lemma1_appendix`): `lemma1_appendix`.

## Formalization Notes

None for the appendix lemmas formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_21634

/-- Subadditivity of `x ↦ x ^ p` on nonnegative reals for `p ∈ (0, 1]`. -/
theorem lemma2_appendix {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p :=
  Real.rpow_add_le_add_rpow ha hb hp0.le hp1

/-- Difference of `p`-th powers of absolute values is bounded by `|a - b| ^ p` for `p ∈ (0, 1]`. -/
theorem lemma3_appendix_abs {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |(|a| ^ p) - |b| ^ p| ≤ |a - b| ^ p := by
  have h1 : |a| ^ p ≤ |a - b| ^ p + |b| ^ p := by
    have htri : |a| ≤ |a - b| + |b| := by
      simpa [sub_add_cancel] using abs_add_le (a - b) b
    calc
      |a| ^ p ≤ (|a - b| + |b|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg a) htri hp0.le
      _ ≤ |a - b| ^ p + |b| ^ p :=
        lemma2_appendix (abs_nonneg _) (abs_nonneg _) hp0 hp1
  have h2 : |b| ^ p ≤ |a - b| ^ p + |a| ^ p := by
    have htri : |b| ≤ |a - b| + |a| := by
      rw [abs_sub_comm]
      simpa [sub_add_cancel] using abs_add_le (b - a) a
    calc
      |b| ^ p ≤ (|a - b| + |a|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg b) htri hp0.le
      _ ≤ |a - b| ^ p + |a| ^ p :=
        lemma2_appendix (abs_nonneg _) (abs_nonneg _) hp0 hp1
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 h1, sub_le_iff_le_add.2 h2⟩

/-- Difference of `p`-th powers of positive parts is bounded by `|a - b| ^ p` for `p ∈ (0, 1]`. -/
theorem lemma3_appendix_max {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |(max a 0) ^ p - (max b 0) ^ p| ≤ |a - b| ^ p := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, Real.zero_rpow hp0.ne', sub_self, abs_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · rw [max_eq_right ha, max_eq_left hb.le, Real.zero_rpow hp0.ne', zero_sub, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hb.le _)]
    exact Real.rpow_le_rpow hb.le (le_trans (by linarith) (le_abs_self (b - a))) hp0.le |>.trans_eq
      (by rw [abs_sub_comm])
  · rw [max_eq_left ha.le, max_eq_right hb, Real.zero_rpow hp0.ne', sub_zero,
      abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    exact Real.rpow_le_rpow ha.le (le_trans (by linarith) (le_abs_self (a - b))) hp0.le
  · rw [max_eq_left ha.le, max_eq_left hb.le]
    simpa [abs_of_pos ha, abs_of_pos hb] using lemma3_appendix_abs (a := a) (b := b) hp0 hp1

private theorem realSign_mul_abs_rpow_of_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 < p) :
    Real.sign x * |x| ^ p = |x| ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  · rw [Real.sign_of_pos hx_pos, one_mul]

private theorem realSign_mul_abs_rpow_of_nonpos {x p : ℝ} (hx : x ≤ 0) (hp0 : 0 < p) :
    Real.sign x * |x| ^ p = -(|x| ^ p) := by
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp [Real.zero_rpow hp0.ne']
  · rw [Real.sign_of_neg hx_neg, neg_one_mul]

/-- Signed-power Hölder bound: `|Real.sign a * |a| ^ p - Real.sign b * |b| ^ p| ≤ 2 * |a - b| ^ p`
for `p ∈ (0, 1]`. -/
theorem abs_signedRpow_sub_le {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |Real.sign a * |a| ^ p - Real.sign b * |b| ^ p| ≤ 2 * |a - b| ^ p := by
  have hnonneg : 0 ≤ |a - b| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [realSign_mul_abs_rpow_of_nonneg ha hp0, realSign_mul_abs_rpow_of_nonneg hb hp0]
    exact (lemma3_appendix_abs hp0 hp1).trans (le_mul_of_one_le_left hnonneg one_le_two)
  · rw [realSign_mul_abs_rpow_of_nonneg ha hp0, realSign_mul_abs_rpow_of_nonpos hb hp0,
      sub_neg_eq_add, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    have ha_le : |a| ≤ |a - b| := by
      rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    have hb_le : |b| ≤ |a - b| := by
      rw [abs_of_nonpos hb, abs_of_nonneg (by linarith)]
      linarith
    calc
      |a| ^ p + |b| ^ p ≤ |a - b| ^ p + |a - b| ^ p :=
        add_le_add (Real.rpow_le_rpow (abs_nonneg _) ha_le hp0.le)
          (Real.rpow_le_rpow (abs_nonneg _) hb_le hp0.le)
      _ = 2 * |a - b| ^ p := by ring
  · have hsum_neg : -(|a| ^ p) - |b| ^ p = -(|a| ^ p + |b| ^ p) := by ring
    rw [realSign_mul_abs_rpow_of_nonpos ha hp0, realSign_mul_abs_rpow_of_nonneg hb hp0,
      hsum_neg, abs_neg, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    have ha_le : |a| ≤ |a - b| := by
      rw [abs_of_nonpos ha, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hb_le : |b| ≤ |a - b| := by
      rw [abs_of_nonneg hb, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    calc
      |a| ^ p + |b| ^ p ≤ |a - b| ^ p + |a - b| ^ p :=
        add_le_add (Real.rpow_le_rpow (abs_nonneg _) ha_le hp0.le)
          (Real.rpow_le_rpow (abs_nonneg _) hb_le hp0.le)
      _ = 2 * |a - b| ^ p := by ring
  · rw [realSign_mul_abs_rpow_of_nonpos ha hp0, realSign_mul_abs_rpow_of_nonpos hb hp0,
      neg_sub_neg, abs_sub_comm]
    exact (lemma3_appendix_abs hp0 hp1).trans (le_mul_of_one_le_left hnonneg one_le_two)

/-- Continuity of the signed power function `t ↦ Real.sign t * |t| ^ p` for `0 < p`. -/
theorem continuous_realSign_mul_abs_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ ↦ Real.sign t * |t| ^ p) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun x : ℝ ↦ Real.sign x * |x| ^ p) =ᶠ[nhds t] (fun x : ℝ ↦ -(|x| ^ p)) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      rw [Real.sign_of_neg hx, neg_one_mul]
    exact (continuousAt_id.abs.rpow_const (Or.inr hp.le)).neg.congr h_ev.symm
  · have h_abs : Filter.Tendsto (fun x : ℝ ↦ |x| ^ p) (nhds 0) (nhds 0) := by
      have htend := ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const (Or.inr hp.le)).tendsto
      rw [id_eq, abs_zero, Real.zero_rpow hp.ne'] at htend
      exact htend
    have h_zero : Filter.Tendsto (fun x : ℝ ↦ Real.sign x * |x| ^ p) (nhds 0) (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_abs
        (fun x ↦ abs_nonneg _) (fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      have hsign : |Real.sign x| ≤ 1 := by
        rcases Real.sign_apply_eq x with hs | hs | hs <;> simp [hs]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg x) _) hsign
    simpa [ContinuousAt, Real.sign_zero] using h_zero
  · have h_ev : (fun x : ℝ ↦ Real.sign x * |x| ^ p) =ᶠ[nhds t] (fun x : ℝ ↦ |x| ^ p) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [Real.sign_of_pos hx, one_mul]
    exact (continuousAt_id.abs.rpow_const (Or.inr hp.le)).congr h_ev.symm

/-- Derivative of `x ↦ |x| ^ ν` at `t` for `1 < ν`. -/
theorem hasDerivAt_abs_rpow {ν : ℝ} (hν : 1 < ν) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ ν) (ν * Real.sign t * |t| ^ (ν - 1)) t := by
  have hne : ∀ x ≠ (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ |y| ^ ν) (ν * Real.sign x * |x| ^ (ν - 1)) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have h_ev : (fun y : ℝ ↦ |y| ^ ν) =ᶠ[nhds x] (fun y : ℝ ↦ (-y) ^ ν) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y hy
        rw [abs_of_neg hy]
      have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ ν) (ν * (-x) ^ (ν - 1) * (-1)) x :=
        (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 hx_neg).ne')).comp x (hasDerivAt_neg x)
      have hderiv_eq : ν * (-x) ^ (ν - 1) * (-1) = ν * Real.sign x * |x| ^ (ν - 1) := by
        rw [Real.sign_of_neg hx_neg, abs_of_neg hx_neg]
        ring
      exact (hderiv_eq ▸ hd).congr_of_eventuallyEq h_ev
    · have h_ev : (fun y : ℝ ↦ |y| ^ ν) =ᶠ[nhds x] (fun y : ℝ ↦ y ^ ν) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        rw [abs_of_pos hy]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * x ^ (ν - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have hderiv_eq : ν * x ^ (ν - 1) = ν * Real.sign x * |x| ^ (ν - 1) := by
        rw [Real.sign_of_pos hx_pos, abs_of_pos hx_pos]
        ring
      exact (hderiv_eq ▸ hd).congr_of_eventuallyEq h_ev
  rcases eq_or_ne t 0 with rfl | ht
  · have hf_cont : ContinuousAt (fun y : ℝ ↦ |y| ^ ν) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (zero_le_one.trans hν.le))
    have hf'_cont : ContinuousAt (fun y : ℝ ↦ ν * Real.sign y * |y| ^ (ν - 1)) 0 := by
      have h : ContinuousAt (fun y : ℝ ↦ ν * (Real.sign y * |y| ^ (ν - 1))) 0 :=
        continuousAt_const.mul (continuous_realSign_mul_abs_rpow (sub_pos.2 hν)).continuousAt
      simpa [mul_assoc] using h
    exact hasDerivAt_of_hasDerivAt_of_ne hne hf_cont hf'_cont
  · exact hne t ht

/-- Derivative of `x ↦ (max x 0) ^ ν` at `t` for `1 < ν`. -/
theorem hasDerivAt_max_zero_rpow {ν : ℝ} (hν : 1 < ν) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ ν) (ν * (max t 0) ^ (ν - 1)) t := by
  have hν_sub : 0 < ν - 1 := sub_pos.2 hν
  have hne : ∀ x ≠ (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ (max y 0) ^ ν) (ν * (max x 0) ^ (ν - 1)) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have h_ev : (fun y : ℝ ↦ (max y 0) ^ ν) =ᶠ[nhds x] (fun _ : ℝ ↦ (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y hy
        rw [max_eq_right hy.le, Real.zero_rpow (zero_lt_one.trans hν).ne']
      have hderiv_eq : (0 : ℝ) = ν * (max x 0) ^ (ν - 1) := by
        rw [max_eq_right hx_neg.le, Real.zero_rpow hν_sub.ne', mul_zero]
      exact hderiv_eq ▸ (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
    · have h_ev : (fun y : ℝ ↦ (max y 0) ^ ν) =ᶠ[nhds x] (fun y : ℝ ↦ y ^ ν) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        rw [max_eq_left hy.le]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * x ^ (ν - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have hd' : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * (max x 0) ^ (ν - 1)) x := by
        simpa [max_eq_left hx_pos.le] using hd
      exact hd'.congr_of_eventuallyEq h_ev
  rcases eq_or_ne t 0 with rfl | ht
  · have hf_cont : ContinuousAt (fun y : ℝ ↦ (max y 0) ^ ν) 0 :=
      (continuousAt_id.max continuousAt_const).rpow_const (Or.inr (zero_le_one.trans hν.le))
    have hf'_cont : ContinuousAt (fun y : ℝ ↦ ν * (max y 0) ^ (ν - 1)) 0 :=
      continuousAt_const.mul ((continuousAt_id.max continuousAt_const).rpow_const
        (Or.inr hν_sub.le))
    exact hasDerivAt_of_hasDerivAt_of_ne hne hf_cont hf'_cont
  · exact hne t ht

/-- Scalar sequence ratio lemma: given finitely many real sequences `a i`, either all sequences
converge to zero, or there exist an index `s`, a strictly increasing subsequence `φ`, and limits
`z i` of `a i (φ k) / |a s (φ k)|` with `a s (φ k) ≠ 0`, `|z s| = 1`, and `|z i| ≤ 1` for all
`i`. -/
theorem lemma1_appendix {l : ℕ} (a : Fin l → ℕ → ℝ) :
    (∀ i, Filter.Tendsto (a i) Filter.atTop (nhds 0)) ∨
      ∃ (s : Fin l) (φ : ℕ → ℕ) (z : Fin l → ℝ),
        StrictMono φ ∧
        (∀ i, Filter.Tendsto (fun k ↦ a i (φ k) / |a s (φ k)|) Filter.atTop (nhds (z i))) ∧
        (∀ k, a s (φ k) ≠ 0) ∧ |z s| = 1 ∧ (∀ i, |z i| ≤ 1) := by
  by_cases h0 : ∀ i, Filter.Tendsto (a i) Filter.atTop (nhds 0)
  · exact Or.inl h0
  · right
    push Not at h0
    obtain ⟨i₀, hi₀⟩ := h0
    rw [Metric.tendsto_atTop] at hi₀
    push Not at hi₀
    obtain ⟨ε, hε, hfreq⟩ := hi₀
    have hfreq' : ∃ᶠ k in Filter.atTop, ε ≤ |a i₀ k| := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hdist⟩ := hfreq N
      exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
    obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq'
    have hmax : ∀ k : ℕ, ∃ s_k : Fin l, ∀ i : Fin l, |a i (ψ k)| ≤ |a s_k (ψ k)| := fun k ↦ by
      obtain ⟨s_k, -, hs_k⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ |a i (ψ k)|) ⟨i₀, Finset.mem_univ _⟩
      exact ⟨s_k, fun i ↦ hs_k i (Finset.mem_univ i)⟩
    choose s_seq hs_seq using hmax
    obtain ⟨s, hs_inf⟩ := Finite.exists_infinite_fiber s_seq
    have hs_freq : ∃ᶠ k in Filter.atTop, s_seq k = s :=
      Filter.frequently_atTop.2 fun N ↦
        let ⟨k, hk, hNk⟩ := (Set.infinite_coe_iff.1 hs_inf).exists_gt N
        ⟨k, hNk.le, hk⟩
    obtain ⟨η, hη_mono, hη⟩ := Filter.extraction_of_frequently_atTop hs_freq
    let φ₀ : ℕ → ℕ := ψ ∘ η
    have hφ₀_mono : StrictMono φ₀ := hψ_mono.comp hη_mono
    have hφ₀_max : ∀ k i, |a i (φ₀ k)| ≤ |a s (φ₀ k)| := fun k i ↦ by
      simpa [φ₀, hη k] using hs_seq (η k) i
    have hφ₀_lb : ∀ k, ε ≤ |a s (φ₀ k)| := fun k ↦ (hψ (η k)).trans (hφ₀_max k i₀)
    have hφ₀_ne : ∀ k, a s (φ₀ k) ≠ 0 := fun k hk ↦ by
      have := hφ₀_lb k
      rw [hk, abs_zero] at this
      linarith
    let K : Set (Fin l → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let u : ℕ → (Fin l → ℝ) := fun k i ↦ a i (φ₀ k) / |a s (φ₀ k)|
    have hu_mem : ∀ k, u k ∈ K := fun k i _ ↦ by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_abs]
      exact div_le_one_of_le₀ (hφ₀_max k i) (abs_nonneg _)
    obtain ⟨z, hzK, θ, hθ_mono, hz_lim⟩ := hK_compact.tendsto_subseq hu_mem
    let φ : ℕ → ℕ := φ₀ ∘ θ
    refine ⟨s, φ, z, hφ₀_mono.comp hθ_mono, ?_, fun k ↦ hφ₀_ne (θ k), ?_, fun i ↦ ?_⟩
    · intro i
      exact (tendsto_pi_nhds.1 hz_lim) i
    · have h_abs_const : ∀ k : ℕ, |u (θ k) s| = 1 := fun k ↦ by
        simp only [u]
        rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (hφ₀_ne (θ k)))]
      have h_lim_abs : Filter.Tendsto (fun k ↦ |u (θ k) s|) Filter.atTop (nhds |z s|) :=
        ((tendsto_pi_nhds.1 hz_lim) s).abs
      have h_lim_one : Filter.Tendsto (fun k ↦ |u (θ k) s|) Filter.atTop (nhds 1) := by
        simp_rw [h_abs_const]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h_lim_abs h_lim_one
    · exact abs_le.2 (hzK i (Set.mem_univ i))

end Papers.arxiv_2407_21634
