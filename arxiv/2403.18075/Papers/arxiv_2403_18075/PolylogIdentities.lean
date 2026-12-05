module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.TripleValues
public import PaperLib.NumberTheory.MultipleZeta.Duality

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Polylogarithmic Identities and $\zeta(\overline{2}, 1)$ Evaluation

This module establishes the dilogarithm and trilogarithm functional equations (including Landen's
trilogarithm identity at $1/2$), logarithmic integrals, and the exact evaluation
$\zeta(\overline{2}, 1) = \frac{1}{8}\zeta(3)$ used in the proof of **Proposition 3.9**
(`prop:tripSMTV`, `main.tex` lines 678--719) of Jianqiang Zhao, *Finite and Symmetric Euler Sums
and Finite and Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024,
13(4), 210).

## Main declarations

- `integral_Ioo_of_hasDerivAt_of_tendsto`: improper FTC on $(a, b)$ for nonnegative derivatives
- `hasDerivAt_polylog_three`: derivative of $\mathrm{Li}_3(x)$ on $(-1, 1) \setminus \{0\}$
- `polylog_three_one`: $\mathrm{Li}_3(1) = \zeta(3)$
- `polylog_three_one_half`: Landen's trilogarithm evaluation at $1/2$
- `integral_Ioo_log_one_add_mul_log_one_sub_div_self`:
  $\int_0^1 \frac{\log(1 + x)\log(1 - x)}{x}\,dx = -\frac{5}{8}\zeta(3)$
- `eulerSum_neg_two_pos_one_val`: $\zeta(\overline{2}, 1) = \frac{1}{8}\zeta(3)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Section 3):
- `lines 678--719`: Proposition 3.9 (`prop:tripSMTV`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 1: Dilogarithm and Trilogarithm Identities -/

section PolylogIdentities

private lemma eq_of_hasDerivAt_const_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro x hx
    exact congrArg f (le_antisymm hx.2 hx.1)
  · have hconst_oo : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y :=
      fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hderiv z hz).deriv) hx hy
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
    have hconst_cc : ∀ x ∈ Icc a b, f x = f m := by
      intro x hx
      have hxcl : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hlt.ne]
      have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
      have ht1 : Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) :=
        (hcont x hx).tendsto.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
      have ht2 : Tendsto f (𝓝[Ioo a b] x) (𝓝 (f m)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hconst_oo y hy m hm).symm)
      exact tendsto_nhds_unique ht1 ht2
    intro x hx
    exact (hconst_cc x hx).trans (hconst_cc a (left_mem_Icc.mpr hlt.le)).symm

/-- Improper fundamental theorem of calculus on $(a, b)$ when $F$ is continuous on $[a, b)$,
differentiable on $(a, b)$ with nonnegative derivative $f'$, and has left limit $L$ at $b$. -/
lemma integral_Ioo_of_hasDerivAt_of_tendsto {F f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Ico a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f' x) x)
    (hlim : Tendsto F (𝓝[<] b) (𝓝 L))
    (hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    (∫ x in Ioo a b, f' x) = L - F a := by
  classical
  let u : ℕ → ℝ := fun n ↦ b - (b - a) / (n + 1 : ℝ)
  have hu0 : u 0 = a := by simp [u]
  have hu_mem : ∀ n : ℕ, u n ∈ Ico a b := by
    intro n
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hdiv_le : (b - a) / ((n : ℝ) + 1) ≤ b - a := div_le_self hpos.le hn1
    have hdiv_pos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hpos (by positivity)
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hu_lt : ∀ n : ℕ, u n < u (n + 1) := by
    intro n
    have hpos : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 < (n : ℝ) + 1 + 1 := by linarith
    have hdiv : (b - a) / (((n : ℕ) + 1 : ℝ) + 1) < (b - a) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left hpos h1 h2
    dsimp only [u]; push_cast; linarith
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun n ↦ (hu_lt n).le
  have hu_tend : Tendsto u atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hu_mem n).2⟩
    have hinv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [u] using tendsto_const_nhds.sub hinv
  have hsub_int : ∀ k : ℕ, IntegrableOn f' (Ioc (u k) (u (k + 1))) := by
    intro k
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (hcont.mono fun x hx ↦ ⟨(hu_mem k).1.trans hx.1, hx.2.trans_lt (hu_mem (k + 1)).2⟩)
      (fun x hx ↦ hderiv x ⟨(hu_mem k).1.trans_lt hx.1, hx.2.trans (hu_mem (k + 1)).2⟩)
      (fun x hx ↦ hf_nn x ⟨(hu_mem k).1.trans_lt hx.1, hx.2.trans (hu_mem (k + 1)).2⟩)
  have hsub_val : ∀ k : ℕ,
      (∫ x in Ioc (u k) (u (k + 1)), f' x) = F (u (k + 1)) - F (u k) := by
    intro k
    rw [← intervalIntegral.integral_of_le (hu_lt k).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hu_lt k).le
      (hcont.mono fun x hx ↦ ⟨(hu_mem k).1.trans hx.1, hx.2.trans_lt (hu_mem (k + 1)).2⟩)
      (fun x hx ↦ hderiv x ⟨(hu_mem k).1.trans_lt hx.1, hx.2.trans (hu_mem (k + 1)).2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_lt k).le).mpr (hsub_int k))
  have hsub_norm : ∀ k : ℕ,
      (∫ x in Ioc (u k) (u (k + 1)), ‖f' x‖) = F (u (k + 1)) - F (u k) := by
    intro k
    rw [integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun x ↦ ‖f' x‖) f' (Ioo (u k) (u (k + 1))) := by
      intro x hx
      exact Real.norm_of_nonneg
        (hf_nn x ⟨(hu_mem k).1.trans_lt hx.1, hx.2.trans (hu_mem (k + 1)).2⟩)
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo, hsub_val k]
  have hFu_mono : Monotone (F ∘ u) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hnn : 0 ≤ F (u (k + 1)) - F (u k) := by
      rw [← hsub_norm k]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    dsimp only [Function.comp_apply]
    linarith
  have hFu_le : ∀ n : ℕ, F (u n) ≤ L := fun n ↦
    isClosed_Ici.mem_of_tendsto (hlim.comp hu_tend)
      (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦ hFu_mono hm⟩)
  have hsum_range : ∀ N : ℕ,
      (∑ k ∈ range N, ∫ x in Ioc (u k) (u (k + 1)), ‖f' x‖) = F (u N) - F a := by
    intro N
    induction N with
    | zero => simp [hu0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hsub_norm N]
      ring
  have hsumm : Summable fun k : ℕ ↦ ∫ x in Ioc (u k) (u (k + 1)), ‖f' x‖ :=
    summable_of_sum_range_le (c := L - F a)
      (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (fun N ↦ by rw [hsum_range N]; linarith [hFu_le N])
  have hunion : (⋃ k : ℕ, Ioc (u k) (u (k + 1))) = Set.Ioo a b := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨(hu_mem k).1.trans_lt h1, h2.trans_lt (hu_mem (k + 1)).2⟩
    · rintro ⟨hx0, hx1⟩
      have hev : ∀ᶠ n in atTop, x < u n :=
        ((tendsto_nhdsWithin_iff.mp hu_tend).1).eventually (lt_mem_nhds hx1)
      obtain ⟨n, hn⟩ := hev.exists
      let m := Nat.find (⟨n, hn.le⟩ : ∃ m : ℕ, x ≤ u m)
      have hm_spec : x ≤ u m := Nat.find_spec (⟨n, hn.le⟩ : ∃ m : ℕ, x ≤ u m)
      have hm_ne : m ≠ 0 := by
        intro h0
        rw [h0, hu0] at hm_spec
        linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_lt : u k < x := lt_of_not_ge
        (Nat.find_min (⟨n, hn.le⟩ : ∃ m : ℕ, x ≤ u m) (m := k) (by dsimp only [m] at hk_eq; omega))
      exact ⟨k, hk_lt, by change x ≤ u k.succ; rwa [← hk_eq]⟩
  have hint_oo : IntegrableOn f' (Set.Ioo a b) := by
    rw [← hunion]
    exact integrableOn_iUnion_of_summable_integral_norm hsub_int hsumm
  have hint_iv : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint_oo
  have ha_lim : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact (hcont a (left_mem_Ico.mpr hab)).tendsto.mono_left (nhdsWithin_mono a Ioo_subset_Ico_self)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hint_iv ha_lim hlim

/-- Derivative of $\mathrm{Li}_3(x)$ on $(-1, 1) \setminus \{0\}$. -/
lemma hasDerivAt_polylog_three {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    HasDerivAt (polylog 3) (polylog 2 x / x) x := by
  have hd_C := hasDerivAt_multiplePolylog_ofReal_cons_replicate_one (k := 2) (by decide) 0 hx1 hx0
  simp only [List.replicate_zero, multiplePolylog_singleton_ofReal] at hd_C
  have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_C)
  have hfn : (⇑Complex.reCLM ∘ fun t : ℝ ↦ (polylog (2 + 1) t : ℂ)) = polylog 3 := by
    funext u; simp [Complex.reCLM_apply]
  rw [hfn, Complex.reCLM_apply, ← Complex.ofReal_div, Complex.ofReal_re] at hd_re
  exact hd_re

private lemma landen_dilog_identity {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    polylog 2 x + polylog 2 (-x / (1 - x)) = -(Real.log (1 - x)) ^ 2 / 2 := by
  have h1x_pos : 0 < 1 - x := by linarith
  let f : ℝ → ℝ := fun t ↦ polylog 2 t + polylog 2 (-t / (1 - t)) + (Real.log (1 - t)) ^ 2 / 2
  have hc1 : ContinuousOn (polylog 2) (Icc 0 x) :=
    (continuousOn_polylog_of_two_le le_rfl).mono
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hdiv : ContinuousOn (fun t : ℝ ↦ -t / (1 - t)) (Icc 0 x) :=
    continuousOn_id.neg.div ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
      (fun t ht ↦ by change 1 - t ≠ 0; linarith [ht.2])
  have hc2 : ContinuousOn (fun t : ℝ ↦ polylog 2 (-t / (1 - t))) (Icc 0 x) :=
    (continuousOn_polylog_of_two_le le_rfl).comp hdiv fun t ht ↦ by
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      exact ⟨by rw [le_div_iff₀ ht1]; linarith [ht.1, ht.2],
        by rw [div_le_iff₀ ht1]; linarith [ht.1]⟩
  have hc3 : ContinuousOn (fun t : ℝ ↦ (Real.log (1 - t)) ^ 2 / 2) (Icc 0 x) :=
    ((ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
      (fun t ht ↦ by change 1 - t ≠ 0; linarith [ht.2])).pow 2).div_const 2
  have hf_cont : ContinuousOn f (Icc 0 x) := (hc1.add hc2).add hc3
  have hf_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt f 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht_half : t < 1 / 2 := ht.2.trans hx1
    have ht1 : t < 1 := by linarith
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (polylog 2) (-Real.log (1 - t) / t) t :=
      hasDerivAt_polylog_two ht0.ne' (abs_lt.mpr ⟨by linarith, ht1⟩)
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ -s / (1 - s)) (-1 / ((1 - t) ^ 2)) t := by
      refine (((hasDerivAt_id' t).neg).div ((hasDerivAt_id' t).const_sub (1 : ℝ))
        h1t.ne').congr_deriv ?_
      dsimp only [Pi.neg_apply, id_eq]
      field_simp [h1t.ne']; ring
    have hu_abs : |-t / (1 - t)| < 1 := by
      rw [abs_lt]; constructor
      · rw [lt_div_iff₀ h1t]; linarith
      · rw [div_lt_iff₀ h1t]; linarith
    have hu_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0.ne') h1t.ne'
    have hd2 := (hasDerivAt_polylog_two hu_ne hu_abs).comp t hu_deriv
    have hlog_arg : 1 - (-t / (1 - t)) = 1 / (1 - t) := by field_simp [h1t.ne']; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ (Real.log (1 - s)) ^ 2 / 2)
        (-Real.log (1 - t) / (1 - t)) t := by
      have h1 := (((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t.ne').pow 2
      refine (h1.div_const 2).congr_deriv ?_
      field_simp [h1t.ne']; ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    rw [hlog_arg, one_div, Real.log_inv]
    field_simp [ht0.ne', h1t.ne']; ring
  have h0x := eq_of_hasDerivAt_const_of_le hx0.le hf_cont hf_deriv
  have hf0 : f 0 = 0 := by simp [f, polylog_def]
  have hfx : f x = 0 := (h0x x ⟨hx0.le, le_rfl⟩).trans hf0
  dsimp only [f] at hfx
  linarith

/-- Evaluation of the trilogarithm at $1$: $\mathrm{Li}_3(1) = \zeta(3)$. -/
lemma polylog_three_one : polylog 3 1 = multipleZeta [3] := by
  rw [polylog_def, multipleZeta_singleton]; simp

private lemma polylog_three_neg_one : polylog 3 (-1) = -(3 / 4 : ℝ) * multipleZeta [3] := by
  have h := eulerSum_neg_of_two_le (s := 3) (by decide)
  rw [SignedIndex.ofNeg_def] at h
  norm_num at h
  have h' : eulerSum [.neg 3] = -(3 / 4 : ℝ) * multipleZeta [3] := by
    simpa using h
  have hli : polylog 3 (-1) = eulerSum [.neg 3] := by
    rw [polylog_def, eulerSum_eq_tsum (by simp)]
    simp_rw [eulerSumTerm_def]
    dsimp only [List.length_singleton]
    rw [← strictAntiFinOneEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Fin.prod_univ_one]; simp
  rw [hli]; exact h'

/-- Landen's trilogarithm identity evaluated at $1/2$. -/
lemma polylog_three_one_half :
    polylog 3 (1 / 2) =
      (7 / 8 : ℝ) * multipleZeta [3] - (Real.pi ^ 2 / 12) * Real.log 2 +
        (1 / 6 : ℝ) * (Real.log 2) ^ 3 := by
  let H : ℝ → ℝ := fun x ↦
    polylog 3 x + polylog 3 (1 - x) + polylog 3 (-x / (1 - x)) -
      (Real.pi ^ 2 / 6) * Real.log (1 - x) - (1 / 6 : ℝ) * (Real.log (1 - x)) ^ 3 +
      (1 / 2 : ℝ) * Real.log x * (Real.log (1 - x)) ^ 2
  have hH_const : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt H 0 x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx_half : x < 1 / 2 := hx.2
    have hx1 : x < 1 := by linarith
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_lt1 : 1 - x < 1 := by linarith
    have hd1 : HasDerivAt (polylog 3) (polylog 2 x / x) x :=
      hasDerivAt_polylog_three hx0.ne' (abs_lt.mpr ⟨by linarith, hx1⟩)
    have hd2 : HasDerivAt (fun t : ℝ ↦ polylog 3 (1 - t)) (-polylog 2 (1 - x) / (1 - x)) x := by
      have h := (hasDerivAt_polylog_three h1x.ne'
        (abs_lt.mpr ⟨by linarith, h1x_lt1⟩)).comp x ((hasDerivAt_id' x).const_sub (1 : ℝ))
      refine h.congr_deriv ?_
      ring
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ -t / (1 - t)) (-1 / ((1 - x) ^ 2)) x := by
      refine (((hasDerivAt_id' x).neg).div ((hasDerivAt_id' x).const_sub (1 : ℝ))
        h1x.ne').congr_deriv ?_
      dsimp only [Pi.neg_apply, id_eq]
      field_simp [h1x.ne']; ring
    have hu_abs : |-x / (1 - x)| < 1 := by
      rw [abs_lt]; constructor
      · rw [lt_div_iff₀ h1x]; linarith
      · rw [div_lt_iff₀ h1x]; linarith
    have hu_ne : -x / (1 - x) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0.ne') h1x.ne'
    have hd3 : HasDerivAt (fun t : ℝ ↦ polylog 3 (-t / (1 - t)))
        (polylog 2 (-x / (1 - x)) / (x * (1 - x))) x := by
      have h := (hasDerivAt_polylog_three hu_ne hu_abs).comp x hu_deriv
      refine h.congr_deriv ?_
      field_simp [hx0.ne', h1x.ne']
    have hlog1x : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id' x).const_sub (1 : ℝ)).log h1x.ne'
      refine h.congr_deriv ?_
      ring
    have hd4 : HasDerivAt (fun t : ℝ ↦ (Real.pi ^ 2 / 6) * Real.log (1 - t))
        (-(Real.pi ^ 2 / 6) / (1 - x)) x := by
      refine (hlog1x.const_mul (Real.pi ^ 2 / 6)).congr_deriv ?_
      ring
    have hd5 : HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3)
        (-(1 / 2 : ℝ) * (Real.log (1 - x)) ^ 2 / (1 - x)) x := by
      refine ((hlog1x.pow 3).const_mul (1 / 6 : ℝ)).congr_deriv ?_
      ring
    have hd6 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * (Real.log (1 - t)) ^ 2)
        ((Real.log (1 - x)) ^ 2 / (2 * x) -
          Real.log x * Real.log (1 - x) / (1 - x)) x := by
      have ha := ((hasDerivAt_id' x).log hx0.ne').const_mul (1 / 2 : ℝ)
      have hb := hlog1x.pow 2
      refine (ha.mul hb).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      field_simp [hx0.ne', h1x.ne']; ring
    have heuler := polylog_two_add_polylog_two_one_sub hx0 hx1
    have hlanden := landen_dilog_identity hx0 hx_half
    refine (((((hd1.add hd2).add hd3).sub hd4).sub hd5).add hd6).congr_deriv ?_
    have hcomb :
        polylog 2 x / x + -polylog 2 (1 - x) / (1 - x) +
          polylog 2 (-x / (1 - x)) / (x * (1 - x)) -
          -(Real.pi ^ 2 / 6) / (1 - x) -
          -(1 / 2 : ℝ) * (Real.log (1 - x)) ^ 2 / (1 - x) +
          ((Real.log (1 - x)) ^ 2 / (2 * x) - Real.log x * Real.log (1 - x) / (1 - x)) =
        (polylog 2 x + polylog 2 (-x / (1 - x)) + (Real.log (1 - x)) ^ 2 / 2) / (x * (1 - x)) -
          (polylog 2 x + polylog 2 (1 - x) + Real.log x * Real.log (1 - x) -
            Real.pi ^ 2 / 6) / (1 - x) := by
      field_simp [hx0.ne', h1x.ne']; ring
    rw [hcomb]
    have h1 : polylog 2 x + polylog 2 (-x / (1 - x)) + (Real.log (1 - x)) ^ 2 / 2 = 0 := by
      linarith
    have h2 : polylog 2 x + polylog 2 (1 - x) + Real.log x * Real.log (1 - x) -
        Real.pi ^ 2 / 6 = 0 := by
      linarith
    rw [h1, h2]
    ring
  have hH_eq : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), H x = H (1 / 2) := by
    intro x hx
    have hc1 : ContinuousOn (polylog 3) (Icc x (1 / 2)) :=
      (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).mono
        (fun t ht ↦ ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩)
    have hc2 : ContinuousOn (fun t : ℝ ↦ polylog 3 (1 - t)) (Icc x (1 / 2)) :=
      (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).comp
        ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hx.1]⟩)
    have hdiv : ContinuousOn (fun t : ℝ ↦ -t / (1 - t)) (Icc x (1 / 2)) :=
      continuousOn_id.neg.div ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        (fun t ht ↦ by change 1 - t ≠ 0; linarith [ht.2])
    have hc3 : ContinuousOn (fun t : ℝ ↦ polylog 3 (-t / (1 - t))) (Icc x (1 / 2)) :=
      (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).comp hdiv fun t ht ↦ by
        have ht1 : 0 < 1 - t := by linarith [ht.2]
        exact ⟨by rw [le_div_iff₀ ht1]; linarith [ht.1, ht.2, hx.1],
          by rw [div_le_iff₀ ht1]; linarith [ht.1, hx.1]⟩
    have hc1m : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Icc x (1 / 2)) :=
      ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        (fun t ht ↦ by linarith [ht.2])
    have hc4 : ContinuousOn (fun t : ℝ ↦ (Real.pi ^ 2 / 6) * Real.log (1 - t)) (Icc x (1 / 2)) :=
      hc1m.const_mul _
    have hc5 : ContinuousOn (fun t : ℝ ↦ (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3) (Icc x (1 / 2)) :=
      (hc1m.pow 3).const_mul _
    have hc6 : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * (Real.log (1 - t)) ^ 2)
        (Icc x (1 / 2)) :=
      ((ContinuousOn.log continuousOn_id
        (fun t ht ↦ by change t ≠ 0; linarith [ht.1, hx.1])).const_mul _).mul (hc1m.pow 2)
    have hcont : ContinuousOn H (Icc x (1 / 2)) :=
      ((((hc1.add hc2).add hc3).sub hc4).sub hc5).add hc6
    exact (eq_of_hasDerivAt_const_of_le hx.2.le hcont
      (fun t ht ↦ hH_const t ⟨lt_trans hx.1 ht.1, ht.2⟩)
      (1 / 2) ⟨hx.2.le, le_rfl⟩).symm
  have hlog_small : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), |Real.log (1 - x)| ≤ 2 * x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hneg : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith [hx.1])
    rw [abs_of_nonpos hneg]
    have hinv : 1 / (1 - x) - 1 ≤ 2 * x := by
      rw [div_sub_one h1x.ne', div_le_iff₀ h1x]; nlinarith [hx.1, hx.2]
    rw [one_div] at hinv
    have hlog_inv := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x)
    rw [one_div, Real.log_inv] at hlog_inv
    linarith
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 (multipleZeta [3])) := by
    have h1 : Tendsto (polylog 3) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (polylog 3) 0 :=
        (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).continuousAt
          (Icc_mem_nhds (by norm_num) (by norm_num))
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [polylog_def])
    have h2 : Tendsto (fun x : ℝ ↦ polylog 3 (1 - x)) (𝓝[>] 0) (𝓝 (multipleZeta [3])) := by
      have hc : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[Ioo (0 : ℝ) (1 / 2)] 0)
          (𝓝[Set.Icc (-1) 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have ht0 : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 := by fun_prop
          simpa using ht0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have h := (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3) 1 (by norm_num)).tendsto.comp hc
      rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num)] at h
      change Tendsto (fun x : ℝ ↦ polylog 3 (1 - x)) (𝓝[>] 0) (𝓝 (polylog 3 1)) at h
      rwa [polylog_three_one] at h
    have h3 : Tendsto (fun x : ℝ ↦ polylog 3 (-x / (1 - x))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ ↦ -x / (1 - x)) (𝓝[Ioo (0 : ℝ) (1 / 2)] 0)
          (𝓝[Set.Icc (-1) 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have ht0 : ContinuousAt (fun x : ℝ ↦ -x / (1 - x)) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
          simpa using ht0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht1 : 0 < 1 - t := by linarith [ht.2]
          exact ⟨by rw [le_div_iff₀ ht1]; linarith [ht.1, ht.2],
            by rw [div_le_iff₀ ht1]; linarith [ht.1]⟩
      have h := (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3) 0 (by norm_num)).tendsto.comp hc
      rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num)] at h
      change Tendsto (fun x : ℝ ↦ polylog 3 (-x / (1 - x))) (𝓝[>] 0) (𝓝 (polylog 3 0)) at h
      have h0 : polylog 3 0 = 0 := by simp [polylog_def]
      rwa [h0] at h
    have h4 : Tendsto (fun x : ℝ ↦ (Real.pi ^ 2 / 6) * Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 - x)) 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x) (Real.continuousAt_log (by norm_num))
          (by fun_prop)
      simpa using (hlog.tendsto.mono_left nhdsWithin_le_nhds).const_mul (Real.pi ^ 2 / 6)
    have h5 : Tendsto (fun x : ℝ ↦ (1 / 6 : ℝ) * (Real.log (1 - x)) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 - x)) 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x) (Real.continuousAt_log (by norm_num))
          (by fun_prop)
      simpa using ((hlog.pow 3).tendsto.mono_left nhdsWithin_le_nhds).const_mul (1 / 6 : ℝ)
    have h6 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x * (Real.log (1 - x)) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul_log : Tendsto (fun x : ℝ ↦ -2 * x * (x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
        have hml : Continuous (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log
        have hc : ContinuousAt (fun x : ℝ ↦ -2 * x * (x * Real.log x)) 0 :=
          (by fun_prop : Continuous fun x : ℝ ↦ -2 * x).continuousAt.mul hml.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul_log)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsq : |Real.log (1 - x)| ^ 2 ≤ (2 * x) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hlog_small x hx) 2
      have hlog_le0 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le (by linarith [hx.2])
      have hlog_neg : |Real.log x| = -Real.log x := abs_of_nonpos hlog_le0
      calc (1 / 2 : ℝ) * |Real.log x| * |Real.log (1 - x)| ^ 2
          ≤ (1 / 2 : ℝ) * (-Real.log x) * (2 * x) ^ 2 := by
              rw [hlog_neg]
              exact mul_le_mul_of_nonneg_left hsq
                (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog_le0))
        _ = -2 * x * (x * Real.log x) := by ring
    simpa [H] using (((((h1.add h2).add h3).sub h4).sub h5).add h6)
  have hconst_val : H (1 / 2) = multipleZeta [3] := by
    have hev : H =ᶠ[𝓝[>] 0] fun _ ↦ H (1 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      exact hH_eq x hx
    exact tendsto_nhds_unique tendsto_const_nhds (hlim0.congr' hev)
  dsimp only [H] at hconst_val
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hdivhalf : -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 := by norm_num
  rw [hdivhalf, h1half, polylog_three_neg_one, one_div, Real.log_inv] at hconst_val
  linarith

end PolylogIdentities

/-! ### Section 2: Logarithmic Integrals and $\zeta(\overline{2}, 1)$ -/

section LogarithmicIntegrals

private lemma deriv_trilog_dilog_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun v : ℝ ↦ polylog 3 v - Real.log v * polylog 2 v -
        (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v))
      ((Real.log t) ^ 2 / (2 * (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hd1 : HasDerivAt (polylog 3) (polylog 2 t / t) t :=
    hasDerivAt_polylog_three ht0.ne' habs
  have hd2 : HasDerivAt (fun v : ℝ ↦ Real.log v * polylog 2 v)
      (1 / t * polylog 2 t + Real.log t * (-Real.log (1 - t) / t)) t := by
    refine (((hasDerivAt_id' t).log ht0.ne').mul
      (hasDerivAt_polylog_two ht0.ne' habs)).congr_deriv ?_
    simp
  have hd3 : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v))
      (Real.log t / t * Real.log (1 - t) - (Real.log t) ^ 2 / (2 * (1 - t))) t := by
    have ha := ((((hasDerivAt_id' t).log ht0.ne').pow 2).const_mul (1 / 2 : ℝ))
    have hb := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t.ne'
    refine (ha.mul hb).congr_deriv ?_
    dsimp only [Pi.pow_apply]
    field_simp [ht0.ne', h1t.ne']; ring
  refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
  ring

private lemma tendsto_trilog_dilog_log_one :
    Tendsto (fun v : ℝ ↦ polylog 3 v - Real.log v * polylog 2 v -
      (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v)) (𝓝[<] 1) (𝓝 (multipleZeta [3])) := by
  have h1 : Tendsto (polylog 3) (𝓝[<] 1) (𝓝 (multipleZeta [3])) := by
    have hli : ContinuousWithinAt (polylog 3) (Icc (-1) 1) 1 :=
      continuousOn_polylog_of_two_le (by decide : 2 ≤ 3) 1 (by norm_num)
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
    have h := hli.tendsto.mono_left
      (nhdsWithin_mono (1 : ℝ) (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩ :
        Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1) 1))
    simpa [polylog_three_one] using h
  have h2 : Tendsto (fun v : ℝ ↦ Real.log v * polylog 2 v) (𝓝[<] 1) (𝓝 0) := by
    have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hli : ContinuousWithinAt (polylog 2) (Icc (-1) 1) 1 :=
      continuousOn_polylog_of_two_le le_rfl 1 (by norm_num)
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
    simpa using (hlog.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hli.tendsto.mono_left
        (nhdsWithin_mono (1 : ℝ) (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩ :
          Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1) 1)))
  have h3 : Tendsto (fun v : ℝ ↦ (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v))
      (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun v : ℝ ↦ 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun v : ℝ ↦ 1 - v) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact sub_pos.mpr hv
    have hmul_log : Tendsto (fun u : ℝ ↦ -2 * u * (u * Real.log u)) (𝓝[>] 0) (𝓝 0) := by
      have hml : Continuous (fun u : ℝ ↦ u * Real.log u) := Real.continuous_mul_log
      have hc : ContinuousAt (fun u : ℝ ↦ -2 * u * (u * Real.log u)) 0 :=
        (by fun_prop : Continuous fun u : ℝ ↦ -2 * u).continuousAt.mul hml.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hmul_log.comp hsub))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    rw [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlogv_neg : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv.2.le
    have hlogv_bound : |Real.log v| ≤ 2 * (1 - v) := by
      rw [abs_of_nonpos hlogv_neg]
      have hinv : v⁻¹ - 1 ≤ 2 * (1 - v) := by
        rw [← one_div, div_sub_one hv0.ne', div_le_iff₀ hv0]; nlinarith [hv.1, hv.2]
      have hli := Real.log_le_sub_one_of_pos (one_div_pos.mpr hv0)
      rw [one_div, Real.log_inv] at hli; linarith
    have hlog1v_neg : |Real.log (1 - v)| = -Real.log (1 - v) :=
      abs_of_nonpos (Real.log_nonpos h1v.le (by linarith))
    calc (1 / 2 : ℝ) * |Real.log v| ^ 2 * |Real.log (1 - v)|
        ≤ (1 / 2 : ℝ) * (2 * (1 - v)) ^ 2 * (-Real.log (1 - v)) := by
            rw [hlog1v_neg]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlogv_bound 2)
                (by norm_num))
              (by linarith [Real.log_neg h1v (by linarith : 1 - v < 1)])
      _ = -2 * (1 - v) * ((1 - v) * Real.log (1 - v)) := by ring
  simpa using (h1.sub h2).sub h3

private lemma integral_Ioo_log_sq_div_one_sub_half :
    (∫ v in Ioo (1 / 2 : ℝ) 1, (Real.log v) ^ 2 / (2 * (1 - v))) =
      (1 / 8 : ℝ) * multipleZeta [3] - (1 / 6 : ℝ) * (Real.log 2) ^ 3 := by
  let G : ℝ → ℝ := fun v ↦ polylog 3 v - Real.log v * polylog 2 v -
    (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v)
  have hG_cont : ContinuousOn G (Ico (1 / 2) 1) := by
    have hc1 : ContinuousOn (polylog 3) (Ico (1 / 2) 1) :=
      (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).mono
        (fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have hlogv : ContinuousOn Real.log (Ico (1 / 2) 1) :=
      ContinuousOn.log continuousOn_id (fun v hv ↦ by linarith [hv.1])
    have hc2 : ContinuousOn (fun v : ℝ ↦ Real.log v * polylog 2 v) (Ico (1 / 2) 1) :=
      hlogv.mul ((continuousOn_polylog_of_two_le le_rfl).mono
        (fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩))
    have hc3 : ContinuousOn (fun v : ℝ ↦ (1 / 2 : ℝ) * (Real.log v) ^ 2 * Real.log (1 - v))
        (Ico (1 / 2) 1) :=
      (((hlogv.pow 2).const_mul _).mul
        (ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
          (fun v hv ↦ by linarith [hv.2])))
    exact (hc1.sub hc2).sub hc3
  have hftc := integral_Ioo_of_hasDerivAt_of_tendsto (by norm_num : (1 / 2 : ℝ) < 1)
    hG_cont (fun v hv ↦ deriv_trilog_dilog_log (by linarith [hv.1]) hv.2)
    tendsto_trilog_dilog_log_one (fun v hv ↦ div_nonneg (sq_nonneg _) (by linarith [hv.2]))
  rw [hftc]
  dsimp only [G]
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog_half : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [h1half, hlog_half, polylog_three_one_half, polylog_two_one_half]
  ring

/-- $\zeta(\overline{2}, 1) = \frac{1}{8}\zeta(3)$. -/
theorem eulerSum_neg_two_pos_one_val :
    eulerSum [.neg 2, .pos 1] = (1 / 8 : ℝ) * multipleZeta [3] := by
  let φ : ℝ → ℝ := fun t ↦ (multiplePolylog [2, 1] (-t : ℂ)).re
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    have hc := continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl 1
    simp only [List.replicate_one] at hc
    have hof : Continuous (fun t : ℝ ↦ (-t : ℂ)) :=
      continuous_neg.comp Complex.continuous_ofReal
    exact Complex.continuous_re.continuousOn.comp
      (hc.comp hof.continuousOn fun t ht ↦ by
        rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact ht.2)
      (fun _ _ ↦ Set.mem_univ _)
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ ((Real.log (1 + t)) ^ 2 / (2 * t)) t := by
    intro t ht
    have ht_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht.1]; exact ht.2
    have hnt_ne : -t ≠ 0 := neg_ne_zero.mpr ht.1.ne'
    have hd_C := (hasDerivAt_multiplePolylog_ofReal_cons_replicate_one (k := 1) le_rfl 1
      ht_abs hnt_ne).scomp t (hasDerivAt_neg t)
    simp only [List.replicate_one] at hd_C
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_C
    have hφ_eq :
        (⇑Complex.reCLM ∘ (fun t : ℝ ↦ multiplePolylog [1 + 1, 1] (t : ℂ)) ∘ Neg.neg) = φ := by
      funext u; simp [φ, Complex.ofReal_neg, Complex.reCLM_apply]
    rw [hφ_eq] at hd_re
    refine hd_re.congr_deriv ?_
    have hnorm : ‖(-t : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    rw [Complex.reCLM_apply, ← List.replicate_one, ← List.replicate_succ,
      show (1 + 1 : ℕ) = 2 from rfl, Complex.ofReal_neg, multiplePolylog_replicate_one 2 hnorm]
    have h1t_pos : 0 < 1 + t := by linarith [ht.1]
    have hlog : Complex.log (1 - (-t : ℂ)) = (Real.log (1 + t) : ℂ) := by
      rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_log h1t_pos.le]
    rw [hlog, Nat.factorial_two, Nat.cast_ofNat, Complex.real_smul]
    have hc : ((-1 : ℝ) : ℂ) * (((-(Real.log (1 + t) : ℂ)) ^ 2 / 2) / -(t : ℂ)) =
        (((Real.log (1 + t)) ^ 2 / (2 * t) : ℝ) : ℂ) := by
      push_cast; field_simp [ht.1.ne']
    rw [hc, Complex.ofReal_re]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log (1 + t)) ^ 2 / (2 * t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log (1 + t)) ^ 2 / (2 * t))
        (volume.restrict (Ioo 0 1)) :=
      ContinuousOn.aestronglyMeasurable (fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have h1t : 0 < 1 + t := by linarith
        exact (((ContinuousAt.comp (f := fun x : ℝ ↦ 1 + x)
          (Real.continuousAt_log h1t.ne') (by fun_prop)).pow 2).div
          (by fun_prop) (by positivity)).continuousWithinAt) measurableSet_Ioo
    refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (C := (1 : ℝ))).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 + t := by linarith
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1t]
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (Real.log (1 + t)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ht.1, ht.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
    hφ_deriv hint1
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = eulerSum [.neg 2, .pos 1] := by
    dsimp only [φ]
    rw [Complex.ofReal_one, eulerSum_eq_tsum (by simp), multiplePolylog_cons]
    have hsum_eq :
        (∑' k : {k : Fin ([2, 1] : List ℕ).length → ℕ // StrictAnti k},
          (-1 : ℂ) ^ (k.1 0 + 1) *
            ∏ i : Fin ([2, 1] : List ℕ).length, (1 / ((k.1 i + 1 : ℂ) ^ ([2, 1] : List ℕ)[i]))) =
        ((∑' k : {k : Fin ([.neg 2, .pos 1] : List SignedIndex).length → ℕ // StrictAnti k},
          eulerSumTerm [.neg 2, .pos 1] k : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      dsimp only [List.length_cons, List.length_nil]
      rw [Fin.prod_univ_two, eulerSumTerm_def]
      dsimp only [List.length_cons, List.length_nil]
      rw [Fin.prod_univ_two]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ, SignedIndex.neg_sgn, SignedIndex.neg_abs, SignedIndex.pos_sgn,
        SignedIndex.pos_abs, PNat.val_ofNat, one_pow, one_div]
      push_cast; ring
    rw [hsum_eq, Complex.ofReal_re]
  rw [hφ0, hφ1, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have himg : (fun v : ℝ ↦ (1 - v) / v) '' Ioo (1 / 2 : ℝ) 1 = Set.Ioo 0 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨v, ⟨hv1, hv2⟩, ht⟩ ↦ ?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    · have hv0 : 0 < v := by linarith
      rw [← ht]
      refine ⟨div_pos (sub_pos.mpr hv2) hv0, ?_⟩
      rw [div_lt_one hv0]; linarith
    · have h1t : 0 < 1 + t := by linarith
      refine ⟨1 / (1 + t), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ h1t]; linarith
      · rw [div_lt_one h1t]; linarith
      · field_simp [h1t.ne']; ring
  have hd_sub : ∀ v ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ (1 - x) / x) (-1 / (v ^ 2)) (Ioo (1 / 2) 1) v := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    refine ((((hasDerivAt_id' v).const_sub (1 : ℝ)).div (hasDerivAt_id' v) hv0).congr_deriv
      ?_).hasDerivWithinAt
    field_simp [hv0]; ring
  rw [← hftc, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sub
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have hv10 : v₁ ≠ 0 := by linarith [hv₁.1]
        have hv20 : v₂ ≠ 0 := by linarith [hv₂.1]
        rw [div_eq_div_iff hv10 hv20] at h; linarith)]
  have hcongr : EqOn
      (fun v : ℝ ↦ |-1 / v ^ 2| •
        ((Real.log (1 + (1 - v) / v)) ^ 2 / (2 * ((1 - v) / v))))
      (fun v : ℝ ↦ (Real.log v) ^ 2 / (2 * v) + (Real.log v) ^ 2 / (2 * (1 - v)))
      (Ioo (1 / 2) 1) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    simp only [smul_eq_mul, abs_div, abs_neg, abs_one, abs_pow, abs_of_pos hv0]
    have h1plus : 1 + (1 - v) / v = 1 / v := by field_simp [hv0.ne']; ring
    rw [h1plus, Real.log_div one_ne_zero hv0.ne', Real.log_one, zero_sub, neg_sq]
    field_simp [hv0.ne', h1v.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint_v : IntegrableOn (fun v : ℝ ↦ (Real.log v) ^ 2 / (2 * v)) (Ioo (1 / 2) 1) := by
    refine ContinuousOn.integrableOn_Icc (fun v hv ↦ ?_) |>.mono_set Ioo_subset_Icc_self
    have hv0 : 0 < v := by linarith [hv.1]
    exact (((ContinuousAt.log continuousAt_id hv0.ne').pow 2).div
      (by fun_prop) (by positivity)).continuousWithinAt
  have hint_1v : IntegrableOn (fun v : ℝ ↦ (Real.log v) ^ 2 / (2 * (1 - v))) (Ioo (1 / 2) 1) := by
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ (Real.log v) ^ 2 / (2 * (1 - v)))
        (volume.restrict (Ioo (1 / 2) 1)) :=
      ContinuousOn.aestronglyMeasurable (fun v hv ↦ by
        have hv0 : 0 < v := by linarith [hv.1]
        have h1v : 0 < 1 - v := sub_pos.mpr hv.2
        exact (((ContinuousAt.log continuousAt_id hv0.ne').pow 2).div
          (by fun_prop) (by positivity)).continuousWithinAt) measurableSet_Ioo
    refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (C := (2 : ℝ))).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_)
    have hv0 : 0 < v := by linarith [hv.1]
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hlog_neg : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv.2.le
    have hinv : v⁻¹ - 1 ≤ 2 * (1 - v) := by
      rw [← one_div, div_sub_one hv0.ne', div_le_iff₀ hv0]; nlinarith [hv.1, hv.2]
    have hli := Real.log_le_sub_one_of_pos (one_div_pos.mpr hv0)
    rw [one_div, Real.log_inv] at hli
    have hbound : |Real.log v| ≤ 2 * (1 - v) := by rw [abs_of_nonpos hlog_neg]; linarith
    have hsq : (Real.log v) ^ 2 ≤ (2 * (1 - v)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
    nlinarith [hv.2]
  rw [integral_add hint_v hint_1v, integral_Ioo_log_sq_div_one_sub_half]
  have hint_v_val : (∫ v in Ioo (1 / 2 : ℝ) 1, (Real.log v) ^ 2 / (2 * v)) =
      (1 / 6 : ℝ) * (Real.log 2) ^ 3 := by
    have hcont : ContinuousOn (fun v : ℝ ↦ (Real.log v) ^ 3 / 6) (Icc (1 / 2) 1) := fun v hv ↦ by
      have hv0 : 0 < v := by linarith [hv.1]
      exact (((ContinuousAt.log continuousAt_id hv0.ne').pow 3).div_const 6).continuousWithinAt
    have hd : ∀ v ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 3 / 6) ((Real.log v) ^ 2 / (2 * v)) v := by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      refine ((((hasDerivAt_id' v).log hv0).pow 3).div_const 6).congr_deriv ?_
      field_simp [hv0]; ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hcont hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_v)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.log_one,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one] at h1
    rw [h1]; ring
  rw [hint_v_val]
  ring

private lemma integrableOn_Ioo_log_one_sub_sq_div_two_self :
    IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u)) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u)) (Ioo 0 (1 / 2)) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u))
        (volume.restrict (Ioo 0 (1 / 2))) :=
      ContinuousOn.aestronglyMeasurable (fun u hu ↦ by
        have hu0 : 0 < u := hu.1
        have h1u : 0 < 1 - u := by linarith [hu.2]
        exact (((ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x)
          (Real.continuousAt_log h1u.ne') (by fun_prop)).pow 2).div
          (by fun_prop) (by positivity)).continuousWithinAt) measurableSet_Ioo
    refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (C := (1 : ℝ))).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith [hu.1])
    have hinv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [← one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]; nlinarith [hu.1, hu.2]
    have hli := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u)
    rw [one_div, Real.log_inv] at hli
    have hbound : |Real.log (1 - u)| ≤ 2 * u := by rw [abs_of_nonpos hlog_neg]; linarith
    have hsq : (Real.log (1 - u)) ^ 2 ≤ (2 * u) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
    nlinarith [hu.1, hu.2]
  have h2 : IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u)) (Ioo (1 / 2) 1) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u))
        (volume.restrict (Ioo (1 / 2) 1)) :=
      ContinuousOn.aestronglyMeasurable (fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        have h1u : 0 < 1 - u := sub_pos.mpr hu.2
        exact (((ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x)
          (Real.continuousAt_log h1u.ne') (by fun_prop)).pow 2).div
          (by fun_prop) (by positivity)).continuousWithinAt) measurableSet_Ioo
    have hsq : IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2) (Set.Ioo 0 1) := by
      have himg : (fun w : ℝ ↦ Real.exp (-w)) '' Ioi (0 : ℝ) = Set.Ioo 0 1 := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
          fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
            by rw [neg_neg, Real.exp_log h0]⟩⟩
      have hd2 : ∀ w ∈ Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) (Ioi 0) w :=
        fun w _ ↦ (((hasDerivAt_neg w).exp).congr_deriv
          (g' := -Real.exp (-w)) (by ring)).hasDerivWithinAt
      have h0 : IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ 2) (Set.Ioo 0 1) := by
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          hd2 (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
        have hgam : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) * w ^ (2 : ℝ)) (Ioi 0) := by
          simpa only [add_sub_cancel_right] using
            Real.GammaIntegral_convergent (s := (2 : ℝ) + 1) (by positivity)
        refine hgam.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
        simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-w)), Real.log_exp, neg_neg]
        norm_cast
      have himg1 : (fun t : ℝ ↦ 1 - t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext u; simp only [Set.mem_image, Set.mem_Ioo]
        exact ⟨fun ⟨t, ⟨ht0, ht1⟩, hu⟩ ↦ hu ▸ ⟨by linarith, by linarith⟩,
          fun ⟨hu0, hu1⟩ ↦ ⟨1 - u, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hd1m : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) (Ioo 0 1) t :=
        fun t _ ↦ (((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv
          (g' := (-1 : ℝ)) (by ring)).hasDerivWithinAt
      rw [← himg1, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hd1m (fun _ _ _ _ h ↦ by linarith)] at h0
      refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      simp only [smul_eq_mul, abs_neg, abs_one, one_mul, neg_sq]
    refine (hsq.mono_set (Ioo_subset_Ioo_left (by norm_num))).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (by linarith [hu.1])
  have h2_ioc : IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u)) (Ioc (1 / 2) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h2
  have h1_ioc : IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / (2 * u)) (Ioc 0 (1 / 2)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h1
  exact ((h1_ioc.union h2_ioc).mono_set (by
    intro u hu
    rcases le_or_gt u (1 / 2) with hle | hgt
    · exact Or.inl ⟨hu.1, hle⟩
    · exact Or.inr ⟨hgt, hu.2.le⟩))

private lemma integral_Ioo_log_one_sub_sq_div_two_self :
    (∫ u in Ioo (0 : ℝ) 1, (Real.log (1 - u)) ^ 2 / (2 * u)) = multipleZeta [3] := by
  let φ : ℝ → ℝ := fun u ↦ (multiplePolylog [2, 1] (u : ℂ)).re
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    have hc := continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl 1
    simp only [List.replicate_one] at hc
    exact Complex.continuous_re.continuousOn.comp
      (hc.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact hu.2)
      (fun _ _ ↦ Set.mem_univ _)
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ ((Real.log (1 - u)) ^ 2 / (2 * u)) u := by
    intro u hu
    have hu_abs : |u| < 1 := by rw [abs_of_pos hu.1]; exact hu.2
    have hd_C := hasDerivAt_multiplePolylog_ofReal_cons_replicate_one (k := 1) le_rfl 1
      hu_abs hu.1.ne'
    simp only [List.replicate_one] at hd_C
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd_C
    refine hd_re.congr_deriv ?_
    have hnorm : ‖(u : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
    rw [Complex.reCLM_apply, ← List.replicate_one, ← List.replicate_succ,
      multiplePolylog_replicate_one 2 hnorm]
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hlog : Complex.log (1 - (u : ℂ)) = (Real.log (1 - u) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1u_pos.le]
    rw [hlog, Nat.factorial_two, Nat.cast_ofNat]
    have hc : (-(Real.log (1 - u) : ℂ)) ^ 2 / 2 / (u : ℂ) =
        (((Real.log (1 - u)) ^ 2 / (2 * u) : ℝ) : ℂ) := by
      push_cast; field_simp [hu.1.ne']
    rw [hc, Complex.ofReal_re]
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    integrableOn_Ioo_log_one_sub_sq_div_two_self
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv hint
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = multipleZeta [3] := by
    dsimp only [φ]
    rw [Complex.ofReal_one, multiplePolylog_one, Complex.ofReal_re, multipleZeta_two_one_eq_three]
  rw [hφ0, hφ1, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

private lemma integral_Ioo_log_one_sub_sq_div_self :
    IntegrableOn (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / u) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, (Real.log (1 - u)) ^ 2 / u) = 2 * multipleZeta [3] := by
  have hi : IntegrableOn (fun u : ℝ ↦ 2 * ((Real.log (1 - u)) ^ 2 / (2 * u))) (Ioo 0 1) :=
    integrableOn_Ioo_log_one_sub_sq_div_two_self.const_mul 2
  have heq : (fun u : ℝ ↦ 2 * ((Real.log (1 - u)) ^ 2 / (2 * u))) =
      (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / u) := by
    funext u; ring
  rw [heq] at hi
  refine ⟨hi, ?_⟩
  rw [← heq, integral_const_mul, integral_Ioo_log_one_sub_sq_div_two_self]

private lemma integral_Ioo_log_sq_div_one_sub :
    IntegrableOn (fun s : ℝ ↦ (Real.log s) ^ 2 / (1 - s)) (Ioo 0 1) ∧
      (∫ s in Ioo (0 : ℝ) 1, (Real.log s) ^ 2 / (1 - s)) = 2 * multipleZeta [3] := by
  have himg : (fun u : ℝ ↦ 1 - u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hs⟩ ↦ hs ▸ ⟨by linarith, by linarith⟩,
      fun ⟨hs0, hs1⟩ ↦ ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) (Ioo 0 1) u :=
    fun u _ ↦ (((hasDerivAt_id' u).const_sub (1 : ℝ)).congr_deriv
      (g' := (-1 : ℝ)) (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ 1 - x) (Ioo 0 1) := fun _ _ _ _ h ↦ by linarith
  have hcongr : EqOn (fun u : ℝ ↦ |(-1 : ℝ)| • ((Real.log (1 - u)) ^ 2 / (1 - (1 - u))))
      (fun u : ℝ ↦ (Real.log (1 - u)) ^ 2 / u) (Ioo 0 1) := by
    intro u _; simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]
  have hi : IntegrableOn (fun s : ℝ ↦ (Real.log s) ^ 2 / (1 - s)) (Ioo 0 1) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
    exact integral_Ioo_log_one_sub_sq_div_self.1.congr_fun hcongr.symm measurableSet_Ioo
  refine ⟨hi, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    setIntegral_congr_fun measurableSet_Ioo hcongr, integral_Ioo_log_one_sub_sq_div_self.2]

/-- Logarithmic integral $\int_0^1 \frac{\log(1+x)\log(1-x)}{x}\,dx = -\frac{5}{8}\zeta(3)$. -/
lemma integral_Ioo_log_one_add_mul_log_one_sub_div_self :
    (∫ x in Ioo (0 : ℝ) 1, Real.log (1 + x) * Real.log (1 - x) / x) =
      -(5 / 8 : ℝ) * multipleZeta [3] := by
  have himg_sq : (fun x : ℝ ↦ x ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hu⟩ ↦ hu ▸ ⟨sq_pos_of_pos hx0, by nlinarith⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0,
        (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hu1)⟩, Real.sq_sqrt hu0.le⟩⟩
  have hd_sq : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Ioo 0 1) x :=
    fun x _ ↦ ((hasDerivAt_pow 2 x).congr_deriv (g' := 2 * x) (by ring)).hasDerivWithinAt
  have hinj_sq : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo 0 1) := fun x₁ hx₁ x₂ hx₂ h ↦ by
    have : x₁ ^ 2 - x₂ ^ 2 = 0 := sub_eq_zero.mpr h
    have hfac : (x₁ - x₂) * (x₁ + x₂) = 0 := by
      linarith [show (x₁ - x₂) * (x₁ + x₂) = x₁ ^ 2 - x₂ ^ 2 by ring]
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · linarith
    · linarith [hx₁.1, hx₂.1]
  have hcongr_sq : EqOn (fun x : ℝ ↦ |2 * x| • ((Real.log (1 - x ^ 2)) ^ 2 / x ^ 2))
      (fun x : ℝ ↦ 2 * ((Real.log (1 - x ^ 2)) ^ 2 / x)) (Ioo 0 1) := by
    intro x hx
    simp only [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx.1]
    field_simp [hx.1.ne']
  have hi_sq2 : IntegrableOn (fun x : ℝ ↦ 2 * ((Real.log (1 - x ^ 2)) ^ 2 / x)) (Ioo 0 1) := by
    have h := integral_Ioo_log_one_sub_sq_div_self.1
    rw [← himg_sq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hd_sq hinj_sq] at h
    exact h.congr_fun hcongr_sq measurableSet_Ioo
  have hi_sq : IntegrableOn (fun x : ℝ ↦ (Real.log (1 - x ^ 2)) ^ 2 / x) (Ioo 0 1) := by
    have hi_sq' : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (2 * ((Real.log (1 - x ^ 2)) ^ 2 / x)))
        (Ioo 0 1) := hi_sq2.const_mul (1 / 2 : ℝ)
    exact hi_sq'.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
  have hint_sq : (∫ x in Ioo (0 : ℝ) 1, (Real.log (1 - x ^ 2)) ^ 2 / x) = multipleZeta [3] := by
    have h := integral_Ioo_log_one_sub_sq_div_self.2
    rw [← himg_sq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sq hinj_sq,
      setIntegral_congr_fun measurableSet_Ioo hcongr_sq, integral_const_mul] at h
    linarith
  have himg_mob : (fun s : ℝ ↦ (1 - s) / (1 + s)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨s, ⟨hs0, hs1⟩, hx⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    · have h1s : 0 < 1 + s := by linarith
      rw [← hx]
      refine ⟨div_pos (sub_pos.mpr hs1) h1s, ?_⟩
      rw [div_lt_one h1s]; linarith
    · have h1x : 0 < 1 + x := by linarith
      refine ⟨(1 - x) / (1 + x), ⟨div_pos (sub_pos.mpr hx1) h1x, ?_⟩, ?_⟩
      · rw [div_lt_one h1x]; linarith
      · field_simp [h1x.ne']; ring
  have hd_mob : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ (1 - t) / (1 + t)) (-2 / ((1 + s) ^ 2)) (Ioo 0 1) s := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith [hs.1]
    refine ((((hasDerivAt_id' s).const_sub (1 : ℝ)).div
      ((hasDerivAt_id' s).const_add (1 : ℝ)) h1s).congr_deriv ?_).hasDerivWithinAt
    field_simp [h1s]; ring
  have hinj_mob : InjOn (fun t : ℝ ↦ (1 - t) / (1 + t)) (Ioo 0 1) := by
    intro s₁ hs₁ s₂ hs₂ h
    have h1s₁ : 1 + s₁ ≠ 0 := by linarith [hs₁.1]
    have h1s₂ : 1 + s₂ ≠ 0 := by linarith [hs₂.1]
    rw [div_eq_div_iff h1s₁ h1s₂] at h; linarith
  have hi_s1 : IntegrableOn (fun s : ℝ ↦ 2 * ((Real.log s) ^ 2 / (1 - s))) (Ioo 0 1) :=
    integral_Ioo_log_sq_div_one_sub.1.const_mul 2
  have hi_s2_4 :
      IntegrableOn (fun s : ℝ ↦ 4 * (2 * s * (Real.log s) ^ 2 / (1 - s ^ 2))) (Ioo 0 1) := by
    have hcongr_s2 : EqOn
        (fun s : ℝ ↦ |2 * s| • ((Real.log (s ^ 2)) ^ 2 / (1 - s ^ 2)))
        (fun s : ℝ ↦ 4 * (2 * s * (Real.log s) ^ 2 / (1 - s ^ 2))) (Ioo 0 1) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      simp only [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs0,
        Real.log_pow, Nat.cast_ofNat]
      field_simp [h1s2]; ring
    have h := integral_Ioo_log_sq_div_one_sub.1
    rw [← himg_sq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hd_sq hinj_sq] at h
    exact h.congr_fun hcongr_s2 measurableSet_Ioo
  have hi_s2 : IntegrableOn (fun s : ℝ ↦ 2 * s * (Real.log s) ^ 2 / (1 - s ^ 2)) (Ioo 0 1) := by
    have hi_s2' : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * (4 * (2 * s * (Real.log s) ^ 2 /
        (1 - s ^ 2)))) (Ioo 0 1) := hi_s2_4.const_mul (1 / 4 : ℝ)
    exact hi_s2'.congr_fun (fun s _ ↦ by ring) measurableSet_Ioo
  have hint_s2 :
      (∫ s in Ioo (0 : ℝ) 1, 2 * s * (Real.log s) ^ 2 / (1 - s ^ 2)) =
        (1 / 2 : ℝ) * multipleZeta [3] := by
    have hcongr_s2 : EqOn
        (fun s : ℝ ↦ |2 * s| • ((Real.log (s ^ 2)) ^ 2 / (1 - s ^ 2)))
        (fun s : ℝ ↦ 4 * (2 * s * (Real.log s) ^ 2 / (1 - s ^ 2))) (Ioo 0 1) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      simp only [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs0,
        Real.log_pow, Nat.cast_ofNat]
      field_simp [h1s2]; ring
    have h := integral_Ioo_log_sq_div_one_sub.2
    rw [← himg_sq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sq hinj_sq,
      setIntegral_congr_fun measurableSet_Ioo hcongr_s2, integral_const_mul] at h
    linarith
  have hcongr_mob : EqOn
      (fun s : ℝ ↦ |-2 / (1 + s) ^ 2| •
        ((Real.log ((1 - ((1 - s) / (1 + s))) / (1 + ((1 - s) / (1 + s))))) ^ 2 /
          ((1 - s) / (1 + s))))
      (fun s : ℝ ↦ 2 * ((Real.log s) ^ 2 / (1 - s)) -
        2 * s * (Real.log s) ^ 2 / (1 - s ^ 2)) (Ioo 0 1) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have h1s : 0 < 1 + s := by linarith
    have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
    have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have harg : (1 - (1 - s) / (1 + s)) / (1 + (1 - s) / (1 + s)) = s := by
      field_simp [h1s.ne']; ring
    dsimp only
    rw [harg]
    simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_of_pos h1s]
    field_simp [h1s.ne', h1ms.ne', h1ms2]; ring
  have hi_mob : IntegrableOn
      (fun x : ℝ ↦ (Real.log ((1 - x) / (1 + x))) ^ 2 / x) (Ioo 0 1) := by
    rw [← himg_mob, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hd_mob hinj_mob]
    exact (hi_s1.sub hi_s2).congr_fun hcongr_mob.symm measurableSet_Ioo
  have hint_mob :
      (∫ x in Ioo (0 : ℝ) 1, (Real.log ((1 - x) / (1 + x))) ^ 2 / x) =
        (7 / 2 : ℝ) * multipleZeta [3] := by
    rw [← himg_mob, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_mob hinj_mob,
      setIntegral_congr_fun measurableSet_Ioo hcongr_mob, integral_sub hi_s1 hi_s2,
      integral_const_mul, integral_Ioo_log_sq_div_one_sub.2, hint_s2]
    ring
  have hsplit : EqOn
      (fun x : ℝ ↦ Real.log (1 + x) * Real.log (1 - x) / x)
      (fun x : ℝ ↦ (1 / 4 : ℝ) * ((Real.log (1 - x ^ 2)) ^ 2 / x) -
        (1 / 4 : ℝ) * ((Real.log ((1 - x) / (1 + x))) ^ 2 / x)) (Ioo 0 1) := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hprod : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    dsimp only
    rw [hprod, Real.log_mul h1px.ne' h1mx.ne', Real.log_div h1mx.ne' h1px.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
    integral_sub (hi_sq.const_mul _) (hi_mob.const_mul _),
    integral_const_mul, integral_const_mul, hint_sq, hint_mob]
  ring

end LogarithmicIntegrals

end Papers.arxiv_2403_18075
