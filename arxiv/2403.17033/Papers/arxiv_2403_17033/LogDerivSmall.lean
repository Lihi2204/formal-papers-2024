module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Saha, Amit Kumar Pal, Soumon Roy,
   "Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions",
   arXiv:2403.17033, https://arxiv.org/abs/2403.17033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.CodiscreteAlgebra
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.RationalFunction
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Codiscrete Constancy, Rational-Transcendental Dichotomy, and Logarithmic Derivative Smallness

This module establishes foundational value-distribution results under standard Lean axioms for
arbitrary non-constant meromorphic functions on `ℂ`, supporting the uniqueness and weighted
value-sharing arguments of Saha, Pal, and Roy (`arXiv:2403.17033v1`):

1. **Codiscrete constancy and derivative kernel**: a meromorphic function `f : ℂ → ℂ` has
   codiscretely vanishing derivative if and only if it agrees codiscretely with a constant; hence
   every non-constant meromorphic function `f` has finite meromorphic order and codiscrete
   nonvanishing for both `f - a` and `deriv f`.
2. **Meromorphic rational-vs-transcendental dichotomy**: every meromorphic function on `ℂ` either
   agrees codiscretely with a ratio `p.eval / q.eval` of complex polynomials (`q ≠ 0`) or is
   transcendental in the Nevanlinna sense (`ValueDistribution.IsTranscendental`).
3. **Logarithmic derivative proximity smallness**: for every non-constant meromorphic function `f`
   on `ℂ` (both rational and transcendental), the proximity functions of `f' / (f - a)`, `f' / f`,
   and `f'' / f'` are `o(T(r, f))` as `r → +∞` outside a subset `E ⊆ (0, ∞)` of finite Lebesgue
   measure.

## Main declarations

* `Papers.«arxiv-2403.17033».deriv_eventuallyEq_zero_iff_exists_const`
* `Papers.«arxiv-2403.17033».deriv_not_eventuallyEq_zero`
* `Papers.«arxiv-2403.17033».meromorphicOrderAt_sub_const_ne_top`
* `Papers.«arxiv-2403.17033».meromorphicOrderAt_deriv_ne_top`
* `Papers.«arxiv-2403.17033».eventually_ne_const_codiscrete`
* `Papers.«arxiv-2403.17033».eventually_deriv_ne_zero_codiscrete`
* `Papers.«arxiv-2403.17033».exists_poly_div_or_isTranscendental`
* `Papers.«arxiv-2403.17033».eventually_proximity_poly_div_eq_zero`
* `Papers.«arxiv-2403.17033».eventually_proximity_logDeriv_of_poly_div`
* `Papers.«arxiv-2403.17033».exists_volume_lt_top_proximity_logDeriv_sub_const`
* `Papers.«arxiv-2403.17033».exists_volume_lt_top_proximity_logDeriv`
* `Papers.«arxiv-2403.17033».exists_volume_lt_top_proximity_deriv_logDeriv`

## Source correspondence

* `main.tex`, Section 1 (standing small-error convention
  `S(r, h) = o(T(r, h))` as `r → ∞` outside a finite-measure subset `E ⊆ (0, ∞)` for any
  non-constant meromorphic function `h` on `ℂ`) and Sections 3–4 (smallness of logarithmic
  derivative proximity terms `m(r, f' / (f - a))`, `m(r, f' / f)`, and `m(r, f'' / f')`, together
  with nonvanishing of `f'` and `f - a` for non-constant meromorphic functions).
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Codiscrete Constancy and Derivative Kernel -/

/-- A meromorphic function `f : ℂ → ℂ` has derivative vanishing on a codiscrete subset of `ℂ` if
and only if `f` agrees with a constant on a codiscrete subset of `ℂ`. -/
theorem deriv_eventuallyEq_zero_iff_exists_const {f : ℂ → ℂ} (hf : Meromorphic f) :
    (deriv f =ᶠ[Filter.codiscrete ℂ] 0) ↔
      ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  have h := TauCeti.meromorphicCodiscrete.derivation_eq_zero_iff_exists_algebraMap
    (U := (Set.univ : Set ℂ)) isOpen_univ isConnected_univ
    (Φ := TauCeti.meromorphicCodiscrete.mk f (hf.meromorphicOn (s := Set.univ)))
  rw [TauCeti.meromorphicCodiscrete.derivation_mk, ← TauCeti.meromorphicCodiscrete.mk_zero,
    TauCeti.meromorphicCodiscrete.mk_eq_mk_iff] at h
  refine h.trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← TauCeti.meromorphicCodiscrete.mk_const,
      TauCeti.meromorphicCodiscrete.mk_eq_mk_iff] at hc
    exact hc.symm
  · rw [← TauCeti.meromorphicCodiscrete.mk_const, TauCeti.meromorphicCodiscrete.mk_eq_mk_iff]
    exact hc.symm

/-- If a meromorphic function `f : ℂ → ℂ` is not codiscretely constant, then its complex
derivative `deriv f` does not vanish on a codiscrete subset of `ℂ`. -/
theorem deriv_not_eventuallyEq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) :
    ¬ (deriv f =ᶠ[Filter.codiscrete ℂ] 0) :=
  mt (deriv_eventuallyEq_zero_iff_exists_const hf).mp hf_nc

/-- For any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant and any `a z : ℂ`,
the shifted function `w ↦ f w - a` has finite meromorphic order at `z`. -/
theorem meromorphicOrderAt_sub_const_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) (a : ℂ) (z : ℂ) :
    meromorphicOrderAt (f · - a) z ≠ ⊤ := by
  intro htop
  have hg : Meromorphic (f · - a) := hf.sub (Meromorphic.const a)
  have hzero : (f · - a) =ᶠ[Filter.codiscrete ℂ] 0 :=
    hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
  exact hf_nc ⟨a, hzero.mono fun _ hw ↦ sub_eq_zero.mp hw⟩

/-- For any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant and any `z : ℂ`,
its derivative `deriv f` has finite meromorphic order at `z`. -/
theorem meromorphicOrderAt_deriv_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) (z : ℂ) :
    meromorphicOrderAt (deriv f) z ≠ ⊤ := by
  intro htop
  exact deriv_not_eventuallyEq_zero hf hf_nc
    (hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

/-- Any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant avoids every value
`a : ℂ` on a codiscrete subset of `ℂ`. -/
theorem eventually_ne_const_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) (a : ℂ) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z ≠ a := by
  have hg : Meromorphic (f · - a) := hf.sub (Meromorphic.const a)
  have hev := (hg.meromorphicOn (s := Set.univ)).eventually_codiscreteWithin_apply_ne_zero
    fun z _ ↦ meromorphicOrderAt_sub_const_ne_top hf hf_nc a z
  exact hev.mono fun _ hz ↦ sub_ne_zero.mp hz

/-- For any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant, `deriv f` is
nonzero on a codiscrete subset of `ℂ`. -/
theorem eventually_deriv_ne_zero_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, deriv f z ≠ 0 :=
  (hf.deriv.meromorphicOn (s := Set.univ)).eventually_codiscreteWithin_apply_ne_zero
    fun z _ ↦ meromorphicOrderAt_deriv_ne_top hf hf_nc z

/-! ### Section 2: Meromorphic Rational-vs-Transcendental Dichotomy -/

private lemma false_of_codiscrete_false (h : ∀ᶠ _ : ℂ in Filter.codiscrete ℂ, False) : False :=
  (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h (0 : ℂ))).elim fun _ hf ↦ hf

private lemma finite_poly_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    exact hz

private lemma poly_eval_ne_zero_codiscrete {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma analyticAt_poly_eval (p : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ p.eval w) z :=
  p.differentiable.analyticAt z

private lemma meromorphic_poly_eval (p : Polynomial ℂ) : Meromorphic fun w ↦ p.eval w :=
  fun z ↦ (analyticAt_poly_eval p z).meromorphicAt

private lemma meromorphicOrderAt_poly_ne_top {p : Polynomial ℂ} (hp : p ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ p.eval w) z ≠ ⊤ := by
  intro htop
  have h0 : (fun w ↦ p.eval w) =ᶠ[Filter.codiscrete ℂ] 0 :=
    (meromorphic_poly_eval p).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
  exact false_of_codiscrete_false <| by
    filter_upwards [h0, poly_eval_ne_zero_codiscrete hp] with w hw hne
    exact hne hw

private lemma exists_frequently_characteristic_le_mul_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hnt : ¬ ValueDistribution.IsTranscendental f) :
    ∃ M : ℝ, 0 < M ∧ ∀ R₀ : ℝ, ∃ R ≥ R₀,
      ValueDistribution.characteristic f ⊤ R ≤ M * Real.log R := by
  have hpos : ∀ᶠ r in atTop, 0 < ValueDistribution.characteristic f ⊤ r :=
    (ValueDistribution.tendsto_characteristic_top_atTop hf hf_nc).eventually_gt_atTop 0
  have hnot_lim :
      ¬ Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic f ⊤ r) atTop (𝓝 0) :=
    fun hlim ↦ hnt ((ValueDistribution.isTranscendental_def f).mpr ⟨hf, hpos, hlim⟩)
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨δ, hδ, hfreq⟩ := hnot_lim
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
  have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
  have hT_pos : 0 < ValueDistribution.characteristic f ⊤ R := hR₁ R hRR₁
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
    le_div_iff₀ hT_pos] at hdist
  exact ⟨R, hR₀, (le_inv_mul_iff₀ hδ).mpr (by linarith)⟩

private lemma finite_poles_of_frequently_characteristic_le_mul_log {f : ℂ → ℂ} {M : ℝ}
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, ValueDistribution.characteristic f ⊤ R ≤ M * Real.log R) :
    {z : ℂ | 0 < (MeromorphicOn.divisor f Set.univ)⁻ z}.Finite := by
  by_contra hinf_not
  have hinf : {z : ℂ | 0 < (MeromorphicOn.divisor f Set.univ)⁻ z}.Infinite := hinf_not
  let N : ℕ := ⌊M⌋₊ + 2
  have hMN : M + 1 < (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [Nat.lt_floor_add_one M]
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq N
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; dsimp [N]; omega)
  let ρ : ℝ := max 1 (S.sup' hS_ne (‖·‖))
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  let D := (MeromorphicOn.divisor f Set.univ)⁻
  have hD_nn : 0 ≤ D := negPart_nonneg _
  have hfin_supp : (D.toClosedBall ρ).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall (0 : ℂ) |ρ|)
  let T : Finset ℂ := hfin_supp.toFinset
  have hS_sub_T : S ⊆ T := fun u hu ↦ by
    have hu_cb : u ∈ closedBall (0 : ℂ) |ρ| := by
      rw [mem_closedBall_zero_iff, abs_of_pos hρ0]
      exact (Finset.le_sup' (f := (‖·‖)) hu).trans (le_max_right _ _)
    have hu_pos : 0 < D u := hS_sub hu
    rw [hfin_supp.mem_toFinset, Function.mem_support,
      Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu_cb]
    omega
  have hsum_ge : (N : ℝ) ≤ ∑ᶠ z, (D.toClosedBall ρ z : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun z hz ↦ by
      dsimp only [T]
      rw [Finset.mem_coe, hfin_supp.mem_toFinset]
      exact fun h0 ↦ hz (by simp [h0])]
    have hT_nn : ∀ z ∈ T, z ∉ S → (0 : ℝ) ≤ (D.toClosedBall ρ z : ℝ) := fun z _ _ ↦ by
      have hz0 : 0 ≤ D.toClosedBall ρ z :=
        (map_nonneg (Function.locallyFinsuppWithin.toClosedBall ρ) hD_nn) z
      exact_mod_cast hz0
    calc (N : ℝ)
        = ∑ _u ∈ S, (1 : ℝ) := by simp [hS_card]
      _ ≤ ∑ u ∈ S, (D.toClosedBall ρ u : ℝ) := Finset.sum_le_sum fun u hu ↦ by
          have hu_cb : u ∈ closedBall (0 : ℂ) |ρ| := by
            rw [mem_closedBall_zero_iff, abs_of_pos hρ0]
            exact (Finset.le_sup' (f := (‖·‖)) hu).trans (le_max_right _ _)
          rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu_cb]
          have hu_pos : 1 ≤ D u := hS_sub hu
          exact_mod_cast hu_pos
      _ ≤ ∑ z ∈ T, (D.toClosedBall ρ z : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hS_sub_T hT_nn
  obtain ⟨R, hR_ge, hTR⟩ := hfreq (max (ρ + 1) (Real.exp ((N : ℝ) * Real.log ρ + 1)))
  have hρR : ρ < R := lt_of_lt_of_le (lt_add_one ρ) ((le_max_left _ _).trans hR_ge)
  have hR_exp : Real.exp ((N : ℝ) * Real.log ρ + 1) ≤ R := (le_max_right _ _).trans hR_ge
  have hR1 : 1 ≤ R := hρ1.trans hρR.le
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hlog_R : (N : ℝ) * Real.log ρ + 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hR_exp
  have hlog_div_pos : 0 < Real.log (R / ρ) :=
    Real.log_pos ((one_lt_div hρ0).mpr hρR)
  have hcount := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting hD_nn hρ1 hρR
  have hN_le_T : D.logCounting R ≤ ValueDistribution.characteristic f ⊤ R := by
    have hm : 0 ≤ ValueDistribution.proximity f ⊤ R := ValueDistribution.proximity_nonneg R
    have hD_eq : D.logCounting R = ValueDistribution.logCounting f ⊤ R := by
      rw [ValueDistribution.logCounting_top]
    rw [hD_eq]
    change ValueDistribution.logCounting f ⊤ R ≤
      ValueDistribution.proximity f ⊤ R + ValueDistribution.logCounting f ⊤ R
    linarith
  have hmul_le : (N : ℝ) * (Real.log R - Real.log ρ) ≤ M * Real.log R := by
    rw [← Real.log_div hR0.ne' hρ0.ne']
    exact ((mul_le_mul_of_nonneg_right hsum_ge hlog_div_pos.le).trans hcount).trans
      (hN_le_T.trans hTR)
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
  nlinarith

private lemma one_le_meromorphicOrderAt_sub_self (z : ℂ) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w : ℂ ↦ w - z) z := by
  have hm : MeromorphicAt (fun w : ℂ ↦ w - z) z :=
    (MeromorphicAt.id z).fun_sub (MeromorphicAt.const z z)
  have hcont : ContinuousAt (fun w : ℂ ↦ w - z) z := continuousAt_id.sub continuousAt_const
  have htend : Tendsto (fun w : ℂ ↦ w - z) (𝓝[≠] z) (𝓝 0) := by
    simpa [sub_self] using hcont.continuousWithinAt.tendsto
  have hpos : 0 < meromorphicOrderAt (fun w : ℂ ↦ w - z) z :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hm).mp htend
  cases hord : meromorphicOrderAt (fun w : ℂ ↦ w - z) z with
  | top => exact le_top
  | coe n =>
    rw [hord] at hpos
    have hn : 0 < n := WithTop.coe_pos.mp hpos
    exact WithTop.coe_le_coe.mpr (by omega)

private lemma meromorphicOrderAt_clear_poles_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    (S : Finset ℂ)
    (hS : ∀ z : ℂ, z ∈ S ↔ 0 < (MeromorphicOn.divisor f Set.univ)⁻ z) (z : ℂ) :
    let q : Polynomial ℂ :=
      ∏ u ∈ S, (Polynomial.X - Polynomial.C u) ^ ((MeromorphicOn.divisor f Set.univ)⁻ u).toNat
    0 ≤ meromorphicOrderAt (fun w ↦ q.eval w * f w) z := by
  intro q
  change 0 ≤ meromorphicOrderAt ((fun w ↦ q.eval w) * f) z
  rw [meromorphicOrderAt_mul (meromorphic_poly_eval q z) (hf z)]
  by_cases hz : z ∈ S
  · let m : ℂ → ℕ := fun u ↦ ((MeromorphicOn.divisor f Set.univ)⁻ u).toNat
    have hsub : MeromorphicAt (fun w : ℂ ↦ w - z) z :=
      (MeromorphicAt.id z).fun_sub (MeromorphicAt.const z z)
    have hq_eval : (fun w : ℂ ↦ q.eval w) =
        ((fun w : ℂ ↦ (w - z) ^ m z) * fun w : ℂ ↦ ∏ u ∈ S.erase z, (w - u) ^ m u) := by
      ext w
      dsimp only [q, Pi.mul_apply]
      rw [Polynomial.eval_prod]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact (Finset.mul_prod_erase S (fun u ↦ (w - u) ^ m u) hz).symm
    have hrem_an : AnalyticAt ℂ (fun w : ℂ ↦ ∏ u ∈ S.erase z, (w - u) ^ m u) z :=
      Finset.analyticAt_fun_prod (S.erase z) fun u _ ↦
        (analyticAt_id.sub analyticAt_const).pow (m u)
    have hpow_ge : ((m z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w : ℂ ↦ (w - z) ^ m z) z := by
      change ((m z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt ((fun w : ℂ ↦ w - z) ^ m z) z
      rw [meromorphicOrderAt_pow hsub]
      have h1 := one_le_meromorphicOrderAt_sub_self z
      cases hord : meromorphicOrderAt (fun w : ℂ ↦ w - z) z with
      | top =>
        by_cases hm0 : m z = 0 <;> simp [hm0]
      | coe k =>
        rw [hord] at h1
        have hk : 1 ≤ k := WithTop.coe_le_coe.mp h1
        rw [show (m z : WithTop ℤ) = ((m z : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_mul]
        exact WithTop.coe_le_coe.mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) hk)
    have hq_ge : ((m z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ q.eval w) z := by
      rw [hq_eval, meromorphicOrderAt_mul (hsub.fun_pow (m z)) hrem_an.meromorphicAt]
      exact (add_zero ((m z : ℤ) : WithTop ℤ)).symm.trans_le
        (add_le_add hpow_ge hrem_an.meromorphicOrderAt_nonneg)
    cases hford : meromorphicOrderAt f z with
    | top => simp
    | coe k =>
      have hpos : 0 < (MeromorphicOn.divisor f Set.univ)⁻ z := (hS z).mp hz
      have hdiv : (MeromorphicOn.divisor f Set.univ)⁻ z = max (-k) 0 := by
        rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
          MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z), hford, WithTop.untop₀_coe]
      have hm_eq : (m z : ℤ) = -k := by
        dsimp only [m]
        rw [hdiv] at hpos ⊢
        omega
      calc (0 : WithTop ℤ)
          = (((m z : ℤ) + k : ℤ) : WithTop ℤ) := by rw [hm_eq]; simp
        _ = ((m z : ℤ) : WithTop ℤ) + (k : WithTop ℤ) := WithTop.coe_add _ _
        _ ≤ meromorphicOrderAt (fun w ↦ q.eval w) z + (k : WithTop ℤ) :=
            add_le_add_left hq_ge _
  · have hnp : (MeromorphicOn.divisor f Set.univ)⁻ z ≤ 0 :=
      le_of_not_gt (mt (hS z).mpr hz)
    have hf_nn : 0 ≤ meromorphicOrderAt f z := by
      cases hford : meromorphicOrderAt f z with
      | top => exact le_top
      | coe k =>
        rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
          MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z), hford,
          WithTop.untop₀_coe] at hnp
        exact WithTop.coe_nonneg.mpr (by omega)
    exact add_nonneg (analyticAt_poly_eval q z).meromorphicOrderAt_nonneg hf_nn

/-- **Meromorphic rational-vs-transcendental dichotomy on `ℂ`**: every meromorphic function
`f : ℂ → ℂ` either agrees on a codiscrete subset of `ℂ` with a quotient `p.eval / q.eval` of
complex polynomials (`q ≠ 0`) or is transcendental (`ValueDistribution.IsTranscendental f`). -/
theorem exists_poly_div_or_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f) :
    (∃ p q : Polynomial ℂ, q ≠ 0 ∧ f =ᶠ[Filter.codiscrete ℂ] fun z ↦ p.eval z / q.eval z) ∨
      ValueDistribution.IsTranscendental f := by
  by_cases hf_c : ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c
  · obtain ⟨c, hc⟩ := hf_c
    refine Or.inl ⟨Polynomial.C c, 1, one_ne_zero, hc.mono fun z hz ↦ ?_⟩
    simp [hz]
  by_cases ht : ValueDistribution.IsTranscendental f
  · exact Or.inr ht
  left
  obtain ⟨M, hM, hfreq⟩ := exists_frequently_characteristic_le_mul_log hf hf_c ht
  have hP_fin := finite_poles_of_frequently_characteristic_le_mul_log hfreq
  let S_poles : Finset ℂ := hP_fin.toFinset
  let q : Polynomial ℂ :=
    ∏ u ∈ S_poles,
      (Polynomial.X - Polynomial.C u) ^ ((MeromorphicOn.divisor f Set.univ)⁻ u).toNat
  have hq_ne : q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u)
  let h : ℂ → ℂ := fun z ↦ q.eval z * f z
  have hh_mero : Meromorphic h := (meromorphic_poly_eval q).mul hf
  have hh_ord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z :=
    meromorphicOrderAt_clear_poles_nonneg hf S_poles (fun z ↦ hP_fin.mem_toFinset)
  let g : ℂ → ℂ := toMeromorphicNFOn h Set.univ
  have hg_nf : MeromorphicNFOn g Set.univ := meromorphicNFOn_toMeromorphicNFOn h Set.univ
  have hh_eq : h =ᶠ[Filter.codiscrete ℂ] g :=
    toMeromorphicNFOn_eqOn_codiscrete hh_mero.meromorphicOn
  have hg_diff : Differentiable ℂ g := fun z ↦ by
    have han : AnalyticAt ℂ g z := by
      rw [← (hg_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hh_mero.meromorphicOn (mem_univ z)]
      exact hh_ord z
    exact han.differentiableAt
  have hq_bigO : ValueDistribution.characteristic (fun z ↦ q.eval z) ⊤ =O[atTop] Real.log := by
    have heq : (fun z ↦ q.eval z) =
        ValueDistribution.evalRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) :=
      funext fun z ↦ (ValueDistribution.evalRatFunc_algebraMap q z).symm
    rw [heq]
    exact ValueDistribution.isBigO_characteristic_evalRatFunc_log _
  obtain ⟨Cq, hCq_ev⟩ := hq_bigO.bound
  obtain ⟨Rq, hRq⟩ := eventually_atTop.mp hCq_ev
  let M' : ℝ := max Cq 0 + M
  have hM'_pos : 0 < M' := add_pos_of_nonneg_of_pos (le_max_right _ _) hM
  have hg_not_trans : ¬ ValueDistribution.IsTranscendental g := by
    intro htg
    obtain ⟨hmero_g, hpos_g, hlim_g⟩ := (ValueDistribution.isTranscendental_def g).mp htg
    obtain ⟨Rg₁, hRg₁⟩ := eventually_atTop.mp hpos_g
    obtain ⟨Rg₂, hRg₂⟩ :=
      (Metric.tendsto_atTop.mp hlim_g) (2 * M')⁻¹ (inv_pos.mpr (by positivity))
    obtain ⟨R, hR_ge, hTR⟩ := hfreq (max (max Rg₁ Rg₂) (max Rq (Real.exp 1)))
    have hRRg₁ : Rg₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_ge
    have hRRg₂ : Rg₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR_ge
    have hRRq : Rq ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
    have hRexp : Real.exp 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
    have hR1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hRexp
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hlog_ge1 : 1 ≤ Real.log R := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hRexp
    have hlog_pos : 0 < Real.log R := zero_lt_one.trans_le hlog_ge1
    have hTq_le : ValueDistribution.characteristic (fun z ↦ q.eval z) ⊤ R ≤
        max Cq 0 * Real.log R := by
      have hb := hRq R hRRq
      rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hR1),
        Real.norm_of_nonneg hlog_pos.le] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)
    have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z ↦ by
      simpa [sub_zero] using meromorphicOrderAt_sub_const_ne_top hf hf_c 0 z
    have hTg_le : ValueDistribution.characteristic g ⊤ R ≤ M' * Real.log R := by
      rw [ValueDistribution.characteristic_congr_codiscrete hh_eq.symm hR0.ne']
      have hmul := ValueDistribution.characteristic_mul_top_le hR1
        (meromorphic_poly_eval q) (meromorphicOrderAt_poly_ne_top hq_ne) hf hf_ntop
      dsimp only [Pi.add_apply] at hmul
      have hmul' : ValueDistribution.characteristic h ⊤ R ≤
          ValueDistribution.characteristic (fun z ↦ q.eval z) ⊤ R +
            ValueDistribution.characteristic f ⊤ R := hmul
      dsimp only [M']
      linarith
    have hTg_pos : 0 < ValueDistribution.characteristic g ⊤ R := hRg₁ R hRRg₁
    have hdist := hRg₂ R hRRg₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hTg_pos.le)] at hdist
    have hlow : M'⁻¹ ≤ Real.log R / ValueDistribution.characteristic g ⊤ R := by
      rw [inv_eq_one_div, div_le_div_iff₀ hM'_pos hTg_pos, one_mul]
      linarith
    have hhalf : (2 * M')⁻¹ = M'⁻¹ / 2 := by rw [mul_inv, mul_comm, div_eq_mul_inv]
    linarith [inv_pos.mpr hM'_pos]
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hg_diff with
    ⟨p, hp⟩ | htg
  · refine ⟨p, q, hq_ne, ?_⟩
    filter_upwards [hh_eq, poly_eval_ne_zero_codiscrete hq_ne] with z hhz hqz
    have hmul_eq : q.eval z * f z = p.eval z := by
      simpa [h, hp] using hhz
    rw [eq_div_iff hqz, mul_comm]
    exact hmul_eq
  · exact absurd htg hg_not_trans

/-! ### Section 3: Logarithmic Derivative Proximity Smallness -/

/-- If `A B : Polynomial ℂ` satisfy `B ≠ 0` and `A.degree < B.degree`, then the Nevanlinna
proximity function `proximity (fun z ↦ A.eval z / B.eval z) ⊤ r` vanishes for all sufficiently
large radii `r`. -/
theorem eventually_proximity_poly_div_eq_zero {A B : Polynomial ℂ} (hB : B ≠ 0)
    (hdeg : A.degree < B.degree) :
    ∀ᶠ r : ℝ in Filter.atTop,
      ValueDistribution.proximity (fun z ↦ A.eval z / B.eval z) ⊤ r = 0 := by
  by_cases hA : A = 0
  · subst hA
    refine Filter.Eventually.of_forall fun r ↦ ?_
    simp [zero_div]
  · have hd_lt : A.natDegree < B.natDegree := Polynomial.natDegree_lt_natDegree hA hdeg
    let a := A.leadingCoeff
    let b := B.leadingCoeff
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB)
    have heqA : A.eval ~[Bornology.cobounded ℂ] fun z : ℂ ↦ a * z ^ A.natDegree :=
      Polynomial.isEquivalent_cobounded_leading_monomial
    have heqB : B.eval ~[Bornology.cobounded ℂ] fun z : ℂ ↦ b * z ^ B.natDegree :=
      Polynomial.isEquivalent_cobounded_leading_monomial
    obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
      (heqA.isLittleO.bound (by norm_num : (0 : ℝ) < 2⁻¹))
    obtain ⟨R₂, -, hR₂⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
      (heqB.isLittleO.bound (by norm_num : (0 : ℝ) < 2⁻¹))
    let R₀ : ℝ := max 1 (max (max R₁ R₂) (4 * ‖a‖ / ‖b‖))
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrR₁ : R₁ ≤ r :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hr
    have hrR₂ : R₂ ≤ r :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hr
    have hr_ab : 4 * ‖a‖ / ‖b‖ ≤ r :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hr
    rw [ValueDistribution.proximity_top]
    refine circleAverage_const_on_circle fun z hz ↦ ?_
    have hz_norm : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
    have hdA := hR₁ (hz_norm.symm ▸ hrR₁)
    have hdB := hR₂ (hz_norm.symm ▸ hrR₂)
    dsimp only [Pi.sub_apply] at hdA hdB
    have hnormA : ‖A.eval z‖ ≤ 2 * ‖a‖ * r ^ A.natDegree := by
      have htri := norm_add_le (A.eval z - a * z ^ A.natDegree) (a * z ^ A.natDegree)
      rw [sub_add_cancel] at htri
      rw [norm_mul, norm_pow, hz_norm] at hdA htri
      linarith [mul_nonneg (norm_nonneg a) (pow_nonneg hr_pos.le A.natDegree)]
    have hnormB : 2⁻¹ * ‖b‖ * r ^ B.natDegree ≤ ‖B.eval z‖ := by
      have htri := norm_add_le (B.eval z) (b * z ^ B.natDegree - B.eval z)
      rw [add_sub_cancel, norm_sub_rev] at htri
      rw [norm_mul, norm_pow, hz_norm] at hdB htri
      linarith
    have hpow_le : r ^ (A.natDegree + 1) ≤ r ^ B.natDegree :=
      pow_le_pow_right₀ hr1 hd_lt
    have hab_le : 4 * ‖a‖ ≤ r * ‖b‖ := (div_le_iff₀ hb_pos).mp hr_ab
    have hAB_le : ‖A.eval z‖ ≤ ‖B.eval z‖ := by
      have hstep1 : 2 * ‖a‖ * r ^ A.natDegree ≤ 2⁻¹ * ‖b‖ * r ^ (A.natDegree + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg hr_pos.le A.natDegree]
      have hstep2 : 2⁻¹ * ‖b‖ * r ^ (A.natDegree + 1) ≤ 2⁻¹ * ‖b‖ * r ^ B.natDegree :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    have hB_pos : 0 < ‖B.eval z‖ := lt_of_lt_of_le (by positivity) hnormB
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (norm_nonneg _), norm_div]
    exact (div_le_one hB_pos).mpr hAB_le

private lemma degree_derivative_mul_lt {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p.derivative * q).degree < (p * q).degree := by
  by_cases hpd : p.derivative = 0
  · rw [hpd, zero_mul, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (mul_ne_zero hp hq))
  · have hp_deg : p.natDegree ≠ 0 := fun h0 ↦
      hpd (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hpd hq),
      Polynomial.degree_eq_natDegree (mul_ne_zero hp hq)]
    exact WithBot.coe_lt_coe.mpr <| by
      rw [Polynomial.natDegree_mul hpd hq, Polynomial.natDegree_mul hp hq]
      exact Nat.add_lt_add_right (Polynomial.natDegree_derivative_lt hp_deg) _

/-- For any meromorphic function `h : ℂ → ℂ` that agrees on a codiscrete subset of `ℂ` with a
nonzero rational quotient `u.eval / q.eval` (`u ≠ 0`, `q ≠ 0`), the logarithmic derivative
proximity function `proximity (fun z ↦ deriv h z / h z) ⊤ r` vanishes for all sufficiently large
radii `r`. -/
theorem eventually_proximity_logDeriv_of_poly_div {h : ℂ → ℂ} (hh : Meromorphic h)
    {u q : Polynomial ℂ} (hu : u ≠ 0) (hq : q ≠ 0)
    (hh_eq : h =ᶠ[Filter.codiscrete ℂ] fun z ↦ u.eval z / q.eval z) :
    ∀ᶠ r : ℝ in Filter.atTop,
      ValueDistribution.proximity (fun z ↦ deriv h z / h z) ⊤ r = 0 := by
  let R_fn : ℂ → ℂ := fun z ↦ u.eval z / q.eval z
  have hR_mero : Meromorphic R_fn := (meromorphic_poly_eval u).div (meromorphic_poly_eval q)
  have hdh : deriv h =ᶠ[Filter.codiscrete ℂ] deriv R_fn :=
    (hh.meromorphicOn (s := Set.univ)).deriv_eventuallyEq_codiscreteWithin
      (hR_mero.meromorphicOn (s := Set.univ)) hh_eq
  let A : Polynomial ℂ := u.derivative * q - u * q.derivative
  let B : Polynomial ℂ := u * q
  have hB : B ≠ 0 := mul_ne_zero hu hq
  have hdeg1 : (u.derivative * q).degree < B.degree := degree_derivative_mul_lt hu hq
  have hdeg2 : (u * q.derivative).degree < B.degree := by
    rw [mul_comm u q.derivative, show B = q * u from mul_comm u q]
    exact degree_derivative_mul_lt hq hu
  have hdeg : A.degree < B.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg1 hdeg2)
  have hcod_ld : (fun z ↦ deriv h z / h z) =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ A.eval z / B.eval z := by
    filter_upwards [hh_eq, hdh, poly_eval_ne_zero_codiscrete hu,
      poly_eval_ne_zero_codiscrete hq] with z hhz hdhz huz hqz
    have hdR : deriv R_fn z =
        (u.derivative.eval z * q.eval z - u.eval z * q.derivative.eval z) / (q.eval z) ^ 2 :=
      ((u.hasDerivAt z).div (q.hasDerivAt z) hqz).deriv
    rw [hdhz, hhz, hdR]
    dsimp only [A, B]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    field_simp [huz, hqz]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_proximity_poly_div_eq_zero hB hdeg] with r hr hprox
  rw [ValueDistribution.proximity_congr_codiscrete hcod_ld (zero_lt_one.trans_le hr).ne']
  exact hprox

private lemma tendsto_posLog_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.posLog x / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hx)]; exact hx)]

private lemma tendsto_linear_log_characteristic_div_zero {f : ℂ → ℂ}
    (ht : ValueDistribution.IsTranscendental f) (C K : ℝ) :
    Tendsto (fun r : ℝ ↦
      C * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + K) /
        ValueDistribution.characteristic f ⊤ r) atTop (𝓝 0) := by
  have hT_top := ht.tendsto_characteristic_top_atTop
  have h1 : Tendsto (fun r : ℝ ↦
      Real.posLog (ValueDistribution.characteristic f ⊤ r) /
        ValueDistribution.characteristic f ⊤ r) atTop (𝓝 0) :=
    tendsto_posLog_div_atTop.comp hT_top
  have h2 : Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic f ⊤ r)
      atTop (𝓝 0) := ht.2.2
  have h3 : Tendsto (fun r : ℝ ↦ K / ValueDistribution.characteristic f ⊤ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT_top
  have hsum : Tendsto (fun r : ℝ ↦ C *
      (Real.posLog (ValueDistribution.characteristic f ⊤ r) /
          ValueDistribution.characteristic f ⊤ r +
        Real.log r / ValueDistribution.characteristic f ⊤ r +
        K / ValueDistribution.characteristic f ⊤ r)) atTop (𝓝 0) := by
    simpa using ((h1.add h2).add h3).const_mul C
  exact hsum.congr fun r ↦ by ring

private lemma posLog_add_le_add_log_two (x y : ℝ) :
    Real.posLog (x + y) ≤ Real.posLog x + Real.posLog y + Real.log 2 := by
  simpa [Fin.sum_univ_two, add_assoc, add_comm, add_left_comm] using
    Real.posLog_sum Finset.univ ![x, y]

/-- For every non-constant meromorphic function `f : ℂ → ℂ` and every `a : ℂ`, there exists a set
`E ⊆ (0, ∞)` of finite Lebesgue measure outside which `proximity (fun z ↦ deriv f z / (f z - a)) ⊤`
is `o(characteristic f ⊤)` as `r → +∞`. -/
theorem exists_volume_lt_top_proximity_logDeriv_sub_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) (a : ℂ) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop, r ∉ E →
        ValueDistribution.proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r ≤
          ε * ValueDistribution.characteristic f ⊤ r := by
  rcases exists_poly_div_or_isTranscendental hf with ⟨p, q, hq, hfq⟩ | ht
  · refine ⟨∅, Set.empty_subset _, by simp, fun ε hε ↦ ?_⟩
    let g : ℂ → ℂ := fun z ↦ f z - a
    have hg : Meromorphic g := hf.sub (Meromorphic.const a)
    have hg_rat : g =ᶠ[Filter.codiscrete ℂ]
        fun z ↦ (p - Polynomial.C a * q).eval z / q.eval z := by
      filter_upwards [hfq, poly_eval_ne_zero_codiscrete hq] with z hfz hqz
      dsimp only [g]
      rw [hfz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [hqz]
    have hu : p - Polynomial.C a * q ≠ 0 := fun hu0 ↦
      false_of_codiscrete_false <| by
        filter_upwards [hg_rat, eventually_ne_const_codiscrete hf hf_nc a] with z hgz hne
        exact sub_ne_zero.mpr hne (by simpa [g, hu0] using hgz)
    have hdg_eq : (fun z ↦ deriv f z / (f z - a)) = fun z ↦ deriv g z / g z := by
      ext z
      dsimp only [g]
      rw [deriv_sub_const]
    rw [hdg_eq]
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_proximity_logDeriv_of_poly_div hg hu hq hg_rat] with r hr hprox _
    rw [hprox]
    exact mul_nonneg hε.le (ValueDistribution.characteristic_nonneg hr)
  · let g : ℂ → ℂ := fun z ↦ f z - a
    have hg : Meromorphic g := hf.sub (Meromorphic.const a)
    obtain ⟨E₀, _, _, hE₀_lt, C, hC1, hEC⟩ :=
      ValueDistribution.exists_measurableSet_volume_lt_top_proximity_logDeriv_le hg
    let E : Set ℝ := E₀ ∩ Set.Ioi 0
    have hE_sub : E ⊆ Set.Ioi 0 := Set.inter_subset_right
    have hE_lt : MeasureTheory.volume E < ⊤ :=
      (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt hE₀_lt
    let Ka : ℝ := Real.posLog ‖a‖ + Real.log 2
    let K : ℝ := 1 + Real.posLog Ka + Real.log 2
    refine ⟨E, hE_sub, hE_lt, fun ε hε ↦ ?_⟩
    have hlim := tendsto_linear_log_characteristic_div_zero ht C K
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.2.1,
      hlim.eventually (Iio_mem_nhds hε)] with r hr1 hT_pos hdiv_lt hrE
    have hrE₀ : r ∉ E₀ := fun h ↦ hrE ⟨h, zero_lt_one.trans_le hr1⟩
    have hprox_g := (hEC hr1 hrE₀).1
    have hld_eq : logDeriv g = fun z ↦ deriv f z / (f z - a) := by
      ext z
      dsimp only [g]
      rw [logDeriv_apply, deriv_sub_const]
    rw [hld_eq] at hprox_g
    have hTg_le : ValueDistribution.characteristic g ⊤ r ≤
        ValueDistribution.characteristic f ⊤ r + Ka := by
      have habs := ValueDistribution.abs_characteristic_sub_characteristic_shift_le
        (a₀ := a) (r := r) hf
      dsimp only [g, Ka]
      linarith [neg_abs_le (ValueDistribution.characteristic f ⊤ r -
        ValueDistribution.characteristic (f · - a) ⊤ r)]
    have hTg_nn : 0 ≤ ValueDistribution.characteristic g ⊤ r :=
      ValueDistribution.characteristic_nonneg hr1
    have hposLog_Tg : Real.posLog (ValueDistribution.characteristic g ⊤ r) ≤
        Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.posLog Ka + Real.log 2 :=
      (Real.posLog_le_posLog (neg_one_lt_zero.le.trans hTg_nn) hTg_le).trans
        (posLog_add_le_add_log_two _ _)
    have hC_pos : 0 ≤ C := zero_le_one.trans hC1
    have hstep1 : C * (Real.posLog (ValueDistribution.characteristic g ⊤ r) + Real.log r + 1) ≤
        C * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + K) := by
      dsimp only [K]
      nlinarith
    have hstep2 : C * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + K) ≤
        ε * ValueDistribution.characteristic f ⊤ r :=
      ((div_lt_iff₀ hT_pos).mp hdiv_lt).le
    exact hprox_g.trans (hstep1.trans hstep2)

/-- For every non-constant meromorphic function `f : ℂ → ℂ`, there exists a set `E ⊆ (0, ∞)` of
finite Lebesgue measure outside which `proximity (fun z ↦ deriv f z / f z) ⊤` is
`o(characteristic f ⊤)` as `r → +∞`. -/
theorem exists_volume_lt_top_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop, r ∉ E →
        ValueDistribution.proximity (fun z ↦ deriv f z / f z) ⊤ r ≤
          ε * ValueDistribution.characteristic f ⊤ r := by
  simpa only [sub_zero] using exists_volume_lt_top_proximity_logDeriv_sub_const hf hf_nc 0

/-- For every non-constant meromorphic function `f : ℂ → ℂ`, there exists a set `E ⊆ (0, ∞)` of
finite Lebesgue measure outside which `proximity (fun z ↦ deriv (deriv f) z / deriv f z) ⊤` is
`o(characteristic f ⊤)` as `r → +∞`. -/
theorem exists_volume_lt_top_proximity_deriv_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop, r ∉ E →
        ValueDistribution.proximity (fun z ↦ deriv (deriv f) z / deriv f z) ⊤ r ≤
          ε * ValueDistribution.characteristic f ⊤ r := by
  rcases exists_poly_div_or_isTranscendental hf with ⟨p, q, hq, hfq⟩ | ht
  · refine ⟨∅, Set.empty_subset _, by simp, fun ε hε ↦ ?_⟩
    let R_fn : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
    have hR_mero : Meromorphic R_fn := (meromorphic_poly_eval p).div (meromorphic_poly_eval q)
    have hdf_eq : deriv f =ᶠ[Filter.codiscrete ℂ] deriv R_fn :=
      (hf.meromorphicOn (s := Set.univ)).deriv_eventuallyEq_codiscreteWithin
        (hR_mero.meromorphicOn (s := Set.univ)) hfq
    have hdf_rat : deriv f =ᶠ[Filter.codiscrete ℂ]
        fun z ↦ (p.derivative * q - p * q.derivative).eval z / (q ^ 2).eval z := by
      filter_upwards [hdf_eq, poly_eval_ne_zero_codiscrete hq] with z hdfz hqz
      have hdR : deriv R_fn z =
          (p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) / (q.eval z) ^ 2 :=
        ((p.hasDerivAt z).div (q.hasDerivAt z) hqz).deriv
      rw [hdfz, hdR]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    have hu : p.derivative * q - p * q.derivative ≠ 0 := fun hu0 ↦
      deriv_not_eventuallyEq_zero hf hf_nc
        (hdf_rat.mono fun z hz ↦ by simpa [hu0] using hz)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_proximity_logDeriv_of_poly_div hf.deriv hu (pow_ne_zero 2 hq) hdf_rat]
      with r hr hprox _
    rw [hprox]
    exact mul_nonneg hε.le (ValueDistribution.characteristic_nonneg hr)
  · obtain ⟨E₁, _, _, hE₁_lt, C₁, _, hEC₁⟩ :=
      ValueDistribution.exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf
    obtain ⟨E₂, _, _, hE₂_lt, C₂, hC₂_ge1, hEC₂⟩ :=
      ValueDistribution.exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf.deriv
    let E : Set ℝ := (E₁ ∪ E₂) ∩ Set.Ioi 0
    have hE_sub : E ⊆ Set.Ioi 0 := Set.inter_subset_right
    have hE_lt : MeasureTheory.volume E < ⊤ :=
      ((MeasureTheory.measure_mono Set.inter_subset_left).trans
        (MeasureTheory.measure_union_le E₁ E₂)).trans_lt (ENNReal.add_lt_top.mpr ⟨hE₁_lt, hE₂_lt⟩)
    let K : ℝ := 1 + Real.posLog 3
    have hlim₁ := tendsto_linear_log_characteristic_div_zero ht C₁ 1
    refine ⟨E, hE_sub, hE_lt, fun ε hε ↦ ?_⟩
    have hlim₂ := tendsto_linear_log_characteristic_div_zero ht C₂ K
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.2.1,
      hlim₁.eventually (Iio_mem_nhds zero_lt_one),
      hlim₂.eventually (Iio_mem_nhds hε)] with r hr1 hT_pos hdiv₁ hdiv₂ hrE
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrE₁ : r ∉ E₁ := fun h ↦ hrE ⟨Or.inl h, hr_pos⟩
    have hrE₂ : r ∉ E₂ := fun h ↦ hrE ⟨Or.inr h, hr_pos⟩
    have herr₁ : C₁ * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + 1) ≤
        ValueDistribution.characteristic f ⊤ r := by
      have hlt := (div_lt_iff₀ hT_pos).mp hdiv₁
      linarith
    have hTdf_le : ValueDistribution.characteristic (deriv f) ⊤ r ≤
        3 * ValueDistribution.characteristic f ⊤ r := by
      linarith [(hEC₁ hr1 hrE₁).2]
    have hTdf_nn : 0 ≤ ValueDistribution.characteristic (deriv f) ⊤ r :=
      ValueDistribution.characteristic_nonneg hr1
    have hposLog_Tdf : Real.posLog (ValueDistribution.characteristic (deriv f) ⊤ r) ≤
        Real.posLog 3 + Real.posLog (ValueDistribution.characteristic f ⊤ r) :=
      (Real.posLog_le_posLog (neg_one_lt_zero.le.trans hTdf_nn) hTdf_le).trans Real.posLog_mul
    have hprox₂ := (hEC₂ hr1 hrE₂).1
    have hld_eq : logDeriv (deriv f) = fun z ↦ deriv (deriv f) z / deriv f z :=
      funext fun z ↦ logDeriv_apply (deriv f) z
    rw [hld_eq] at hprox₂
    have hC₂_nn : 0 ≤ C₂ := zero_le_one.trans hC₂_ge1
    have hstep1 :
        C₂ * (Real.posLog (ValueDistribution.characteristic (deriv f) ⊤ r) + Real.log r + 1) ≤
          C₂ * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + K) := by
      dsimp only [K]
      nlinarith
    have hstep2 :
        C₂ * (Real.posLog (ValueDistribution.characteristic f ⊤ r) + Real.log r + K) ≤
          ε * ValueDistribution.characteristic f ⊤ r :=
      ((div_lt_iff₀ hT_pos).mp hdiv₂).le
    exact hprox₂.trans (hstep1.trans hstep2)

end Papers.arxiv_2403_17033
