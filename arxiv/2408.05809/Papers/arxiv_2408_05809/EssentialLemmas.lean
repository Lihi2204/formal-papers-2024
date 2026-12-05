/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisha Bohra, Gopal Datt, Ritesh Pal,
   "Lappan's five-point theorem for {\phi}-Normal Harmonic Mappings", arXiv:2408.05809,
   https://arxiv.org/abs/2408.05809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05809.Defs

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Essential Lemmas for Bohra–Datt–Pal (`arXiv:2408.05809`)

This module formalizes all five lemmas in Section 2 ("Essential Lemmas") of Bohra, Datt, and Pal
(*Lappan's five-point theorem for $\varphi$-Normal Harmonic Mappings*, `arXiv:2408.05809`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_05809.lemma_2_1_suff`: Deng–Ponnusamy–Qiao sufficient Marty criterion for
  harmonic mappings on `unitDisc` (`main.tex:267-270`).
* `Papers.arxiv_2408_05809.lemma_2_1_converse_of_re_nonneg`: authors' partial converse to
  Lemma 2.1 under canonical decomposition `g_n(z₀) = 0` and `Re(h_n g_n) ≥ 0` on `unitDisc`
  (`main.tex:271-287`), proved via the holomorphic open mapping theorem and holomorphic Marty
  necessity.
* `Papers.arxiv_2408_05809.lemma_2_2`: Duren's harmonic Hurwitz theorem (`\label{L: Hurwitz}`,
  `main.tex:290-294`).
* `Papers.arxiv_2408_05809.lemma_2_3`: at most four values `a : ℂ` (in fact at most two) for
  which all zeros of `f - a` are multiple, for sense-preserving harmonic `f` on `ℂ`
  (`\label{L: multiple sol}`, `main.tex:297-300`).
* `Papers.arxiv_2408_05809.lemma_2_4`, `Papers.arxiv_2408_05809.lemma_2_4_sharp`: at most
  three values `a : ℂ` (sharp bound `≤ 2`) for which every zero of non-constant entire `f - a` has
  multiplicity at least `3` (`\label{L: f z hol}`, `main.tex:306-309`).
* `Papers.arxiv_2408_05809.lemma_2_5`: at most three values `a : ℂ` (sharp bound `≤ 2`) for
  which all zeros of sense-preserving harmonic `f - a` on `ℂ` have multiplicity at least `3`
  (`\label{L: four zeros}`, `main.tex:323-328`).

## Source correspondence

* `main.tex:267-287`: `lemma_2_1_suff`, `lemma_2_1_converse_of_re_nonneg`.
* `main.tex:290-294`: `lemma_2_2`.
* `main.tex:297-300`: `lemma_2_3`, `lemma_2_3_of_decomp`.
* `main.tex:306-309`: `lemma_2_4`, `lemma_2_4_sharp`.
* `main.tex:323-328`: `lemma_2_5`.

## Formalization Notes

* `main.tex:275-287` sketches the partial converse of Lemma 2.1 by asserting that the component
  holomorphic families `H_F` and `G_F` are individually normal; the sound proof derives
  `h_n g_n ≡ 0` from the standing canonical normalization `g_n(z₀) = 0` and the open mapping
  theorem for `Re(h_n g_n) ≥ 0`, reducing each `f_n` to `h_n` or `conj ∘ g_n`.
* `main.tex:307, 325` state `≤ 3` in Lemmas 2.4 and 2.5 (and `main.tex:299` states `≤ 4` in
  Lemma 2.3), which hold since `Complex.ncard_totallyRamifiedValues_le_two_of_differentiable`
  establishes the sharper entire bound `≤ 2`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2408_05809

/-! ### Lemma 2.1: Harmonic Marty criterion and partial converse -/

/-- Sufficient Marty criterion on `unitDisc`: if `f n` are harmonic on `unitDisc` and their harmonic
spherical derivatives are uniformly bounded on compact subsets of `unitDisc`, then `f` is a
harmonic normal family on `unitDisc`. -/
theorem lemma_2_1_suff {f : ℕ → ℂ → ℂ} (hf : ∀ n, HarmonicOnNhd (f n) unitDisc)
    (hbd : ∀ K ⊆ unitDisc, IsCompact K →
      ∃ M : ℝ, ∀ n, ∀ z ∈ K, Complex.harmonicSphericalDeriv (f n) z ≤ M) :
    Complex.IsHarmonicNormalFamilyOn f unitDisc :=
  Complex.isHarmonicNormalFamilyOn_of_bounded_harmonicSphericalDeriv isOpen_unitDisc hf hbd

private lemma eqOn_zero_or_eqOn_zero_of_re_nonneg {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h unitDisc) (hg : AnalyticOnNhd ℂ g unitDisc)
    (hcanon : ∃ z₀ ∈ unitDisc, g z₀ = 0) (hre : ∀ z ∈ unitDisc, 0 ≤ (h z * g z).re) :
    (∀ z ∈ unitDisc, h z = 0) ∨ (∀ z ∈ unitDisc, g z = 0) := by
  obtain ⟨z₀, hz₀, hgz₀⟩ := hcanon
  let P : ℂ → ℂ := fun z ↦ h z * g z
  have hP_an : AnalyticOnNhd ℂ P unitDisc := hh.mul hg
  have hP0 : P z₀ = 0 := by simp [P, hgz₀]
  have hP_zero : ∀ z ∈ unitDisc, P z = 0 := by
    rcases hP_an.is_constant_or_isOpen isPreconnected_unitDisc with ⟨w, hw⟩ | hopen
    · intro z hz
      rw [hw z hz, ← hw z₀ hz₀, hP0]
    · exfalso
      have him_open : IsOpen (P '' unitDisc) := hopen unitDisc Subset.rfl isOpen_unitDisc
      have h0_mem : (0 : ℂ) ∈ P '' unitDisc := ⟨z₀, hz₀, hP0⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp him_open 0 h0_mem
      have hneg_mem : -((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        linarith
      obtain ⟨z, hz, hz_eq⟩ := hball hneg_mem
      have hre_z : 0 ≤ (P z).re := hre z hz
      rw [hz_eq] at hre_z
      simp only [Complex.neg_re, Complex.ofReal_re] at hre_z
      linarith
  by_cases hh0 : ∀ z ∈ unitDisc, h z = 0
  · exact Or.inl hh0
  · right
    push Not at hh0
    obtain ⟨z₁, hz₁, hhz₁⟩ := hh0
    have hcont : ContinuousAt h z₁ := (hh z₁ hz₁).continuousAt
    have hev_ne : ∀ᶠ z in 𝓝 z₁, h z ≠ 0 :=
      hcont.eventually_ne hhz₁
    have hev_g0 : ∀ᶠ z in 𝓝 z₁, g z = 0 := by
      filter_upwards [hev_ne, isOpen_unitDisc.mem_nhds hz₁] with z hz_ne hzU
      exact (mul_eq_zero.mp (hP_zero z hzU)).resolve_left hz_ne
    have hfreq : ∃ᶠ z in 𝓝[≠] z₁, g z = 0 :=
      (hev_g0.filter_mono nhdsWithin_le_nhds).frequently
    have heq := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_unitDisc hz₁ hfreq
    exact fun z hz ↦ heq hz

private lemma bddAbove_harmonicSphericalDeriv_on_compact {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h unitDisc) (hg : AnalyticOnNhd ℂ g unitDisc)
    (hdecomp : ∀ z ∈ unitDisc, f z = h z + conj (g z))
    {K : Set ℂ} (hKU : K ⊆ unitDisc) (hK : IsCompact K) :
    ∃ B : ℝ, ∀ z ∈ K, Complex.harmonicSphericalDeriv f z ≤ B := by
  have hf_cont : ContinuousOn (fun z ↦ ‖deriv h z‖ + ‖deriv g z‖) K :=
    ((hh.deriv.continuousOn.norm).add (hg.deriv.continuousOn.norm)).mono hKU
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf_cont
  refine ⟨max B 0, fun z hz ↦ ?_⟩
  have hzU : z ∈ unitDisc := hKU hz
  have hev_eq : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (isOpen_unitDisc.mem_nhds hzU) hdecomp
  have h1 : Complex.planarWirtingerDeriv f z =
      Complex.planarWirtingerDeriv (fun w ↦ h w + conj (g w)) z := by
    rw [Complex.planarWirtingerDeriv_eq_fderiv, hev_eq.fderiv_eq,
      ← Complex.planarWirtingerDeriv_eq_fderiv]
  have h2 : Complex.planarWirtingerDerivBar f z =
      Complex.planarWirtingerDerivBar (fun w ↦ h w + conj (g w)) z := by
    rw [Complex.planarWirtingerDerivBar_eq_fderiv, hev_eq.fderiv_eq,
      ← Complex.planarWirtingerDerivBar_eq_fderiv]
  have hdh := (hh z hzU).differentiableAt
  have hdg := (hg z hzU).differentiableAt
  rw [Complex.harmonicSphericalDeriv_apply, Complex.maxDirectionalStretch_apply,
    h1, h2, Complex.planarWirtingerDeriv_add_conj hdh hdg,
    Complex.planarWirtingerDerivBar_add_conj hdh hdg, Complex.norm_conj]
  have hden : (1 : ℝ) ≤ 1 + ‖f z‖ ^ 2 := by linarith [sq_nonneg ‖f z‖]
  have hdiv_le : (‖deriv h z‖ + ‖deriv g z‖) / (1 + ‖f z‖ ^ 2) ≤ ‖deriv h z‖ + ‖deriv g z‖ :=
    div_le_self (by positivity) hden
  exact hdiv_le.trans (((le_abs_self _).trans (hB z hz)).trans (le_max_left B 0))

/-- Partial converse to the harmonic Marty criterion: if each `f n` admits a canonical
decomposition `h n + conj (g n)` on `unitDisc` with `g n` vanishing at some `z₀ ∈ unitDisc` and
`Re(h n z * g n z) ≥ 0` on `unitDisc`, and `f` is a harmonic normal family on `unitDisc`, then the
harmonic spherical derivatives of `f n` are uniformly bounded on every compact `K ⊆ unitDisc`. -/
theorem lemma_2_1_converse_of_re_nonneg {f h g : ℕ → ℂ → ℂ}
    (hh : ∀ n, AnalyticOnNhd ℂ (h n) unitDisc)
    (hg : ∀ n, AnalyticOnNhd ℂ (g n) unitDisc)
    (hdecomp : ∀ n, ∀ z ∈ unitDisc, f n z = h n z + conj (g n z))
    (hcanon : ∀ n, ∃ z₀ ∈ unitDisc, g n z₀ = 0)
    (hre : ∀ n, ∀ z ∈ unitDisc, 0 ≤ (h n z * g n z).re)
    (hnorm : Complex.IsHarmonicNormalFamilyOn f unitDisc) :
    ∀ K ⊆ unitDisc, IsCompact K →
      ∃ M : ℝ, ∀ n, ∀ z ∈ K, Complex.harmonicSphericalDeriv (f n) z ≤ M := by
  intro K hKU hK
  by_contra hunb
  have hstep : ∀ N : ℕ, ∀ M : ℝ,
      ∃ n ≥ N, ∃ z ∈ K, M ≤ Complex.harmonicSphericalDeriv (f n) z := by
    intro N M
    have hbound : ∀ n : ℕ, ∃ B : ℝ, ∀ z ∈ K, Complex.harmonicSphericalDeriv (f n) z ≤ B :=
      fun n ↦ bddAbove_harmonicSphericalDeriv_on_compact (hh n) (hg n) (hdecomp n) hKU hK
    choose B hB using hbound
    let M₀ : ℝ := max M (∑ n ∈ Finset.range N, max (B n) 0)
    by_contra hnone
    push Not at hnone
    apply hunb
    refine ⟨M₀, fun n z hz ↦ ?_⟩
    by_cases hn : n < N
    · have hsum : B n ≤ ∑ m ∈ Finset.range N, max (B m) 0 :=
        (le_max_left _ _).trans <| Finset.single_le_sum (f := fun m ↦ max (B m) 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hn)
      exact (hB n z hz).trans (hsum.trans (le_max_right M _))
    · exact (hnone n (Nat.le_of_not_lt hn) z hz).le.trans (le_max_left _ _)
  let build : ℕ → Σ' _n : ℕ, ℂ := Nat.rec
    ⟨(hstep 0 1).choose, (hstep 0 1).choose_spec.2.choose⟩
    (fun k prev ↦
      let hk := hstep (prev.1 + 1) ((k : ℝ) + 2)
      ⟨hk.choose, hk.choose_spec.2.choose⟩)
  let ψ : ℕ → ℕ := fun k ↦ (build k).1
  let zseq : ℕ → ℂ := fun k ↦ (build k).2
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.1
  have hzK : ∀ k, zseq k ∈ K := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 1).choose_spec.2.choose_spec.1
    | succ k => exact (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.2.choose_spec.1
  have hsph_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ Complex.harmonicSphericalDeriv (f (ψ k)) (zseq k) :=
    fun k ↦ by
      cases k with
      | zero => simpa [ψ, zseq, build] using (hstep 0 1).choose_spec.2.choose_spec.2
      | succ k =>
        push_cast
        have h' := (hstep ((build k).1 + 1) ((k : ℝ) + 2)).choose_spec.2.choose_spec.2
        dsimp only [ψ, zseq, build] at h' ⊢
        linarith
  have hsplit : ∀ k : ℕ, (∀ z ∈ unitDisc, h (ψ k) z = 0) ∨ (∀ z ∈ unitDisc, g (ψ k) z = 0) :=
    fun k ↦ eqOn_zero_or_eqOn_zero_of_re_nonneg (hh (ψ k)) (hg (ψ k)) (hcanon (ψ k)) (hre (ψ k))
  by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, ∀ z ∈ unitDisc, g (ψ k) z = 0
  · let τ : ℕ → ℕ := Nat.rec (hinf 0).choose fun _ prev ↦ (hinf (prev + 1)).choose
    have hτ : StrictMono τ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hinf (τ j + 1)).choose_spec.1
    have hτ_g0 : ∀ j, ∀ z ∈ unitDisc, g (ψ (τ j)) z = 0 := fun j ↦ by
      cases j with
      | zero => exact (hinf 0).choose_spec.2
      | succ j => exact (hinf (τ j + 1)).choose_spec.2
    let F : ℕ → ℂ → ℂ := fun j ↦ f (ψ (τ j))
    have hF_diff : ∀ j, DifferentiableOn ℂ (F j) unitDisc := fun j z hz ↦ by
      have hcon : F j =ᶠ[𝓝 z] h (ψ (τ j)) := by
        filter_upwards [isOpen_unitDisc.mem_nhds hz] with w hw
        dsimp [F]
        rw [hdecomp _ w hw, hτ_g0 j w hw, map_zero, add_zero]
      exact (hcon.differentiableAt_iff.mpr
        ((hh (ψ (τ j)) z hz).differentiableAt)).differentiableWithinAt
    have hF_norm : Complex.IsHarmonicNormalFamilyOn F unitDisc :=
      hnorm.comp_strictMono (hψ.comp hτ)
    obtain ⟨M, hM⟩ :=
      Complex.bounded_harmonicSphericalDeriv_of_isHarmonicNormalFamilyOn_of_differentiableOn
        isOpen_unitDisc hF_diff hF_norm K hKU hK
    obtain ⟨j, hj⟩ := exists_nat_gt M
    have hle1 : M < (j : ℝ) + 1 := by linarith
    have hle2 : (j : ℝ) + 1 ≤ (Nat.cast (τ j) : ℝ) + 1 := by
      have hτ_le : (j : ℝ) ≤ Nat.cast (τ j) := Nat.cast_le.mpr (hτ.id_le j)
      linarith
    have hle3 : Complex.harmonicSphericalDeriv (F j) (zseq (τ j)) ≤ M := hM j _ (hzK (τ j))
    linarith [hsph_ge (τ j)]
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hh0 : ∀ j : ℕ, ∀ z ∈ unitDisc, h (ψ (j + N)) z = 0 := fun j ↦
      (hsplit (j + N)).resolve_right fun hg0 ↦
        let ⟨z, hz, hne⟩ := hN (j + N) (Nat.le_add_left N j)
        hne (hg0 z hz)
    let G : ℕ → ℂ → ℂ := fun j z ↦ conj (f (ψ (j + N)) z)
    have hG_diff : ∀ j, DifferentiableOn ℂ (G j) unitDisc := fun j z hz ↦ by
      have hcon : G j =ᶠ[𝓝 z] g (ψ (j + N)) := by
        filter_upwards [isOpen_unitDisc.mem_nhds hz] with w hw
        dsimp [G]
        rw [hdecomp _ w hw, hh0 j w hw, zero_add, Complex.conj_conj]
      exact (hcon.differentiableAt_iff.mpr ((hg _ z hz).differentiableAt)).differentiableWithinAt
    have hsub_norm : Complex.IsHarmonicNormalFamilyOn (fun j ↦ f (ψ (j + N))) unitDisc :=
      hnorm.comp_strictMono (hψ.comp fun a b hab ↦ Nat.add_lt_add_right hab N)
    have hG_norm : Complex.IsHarmonicNormalFamilyOn G unitDisc :=
      Complex.isHarmonicNormalFamilyOn_conj_iff.mpr hsub_norm
    obtain ⟨M, hM⟩ :=
      Complex.bounded_harmonicSphericalDeriv_of_isHarmonicNormalFamilyOn_of_differentiableOn
        isOpen_unitDisc hG_diff hG_norm K hKU hK
    obtain ⟨j, hj⟩ := exists_nat_gt M
    have hfz_eq : G j = fun z ↦ conj (f (ψ (j + N)) z) := rfl
    have hz_diff : DifferentiableAt ℝ (f (ψ (j + N))) (zseq (j + N)) := by
      have hzU : zseq (j + N) ∈ unitDisc := hKU (hzK (j + N))
      have hharm : HarmonicOnNhd (f (ψ (j + N))) unitDisc := by
        intro w hw
        have hcon : f (ψ (j + N)) =ᶠ[𝓝 w] fun t ↦ h (ψ (j + N)) t + conj (g (ψ (j + N)) t) :=
          Filter.eventually_of_mem (isOpen_unitDisc.mem_nhds hw) (hdecomp (ψ (j + N)))
        exact (harmonicAt_congr_nhds hcon.symm).mp
          ((hh (ψ (j + N)) w hw).harmonicAt.add (hg (ψ (j + N)) w hw).harmonicAt_conj)
      exact (hharm (zseq (j + N)) hzU).1.differentiableAt two_ne_zero
    have hconj_eq : Complex.harmonicSphericalDeriv (G j) (zseq (j + N)) =
        Complex.harmonicSphericalDeriv (f (ψ (j + N))) (zseq (j + N)) :=
      Complex.harmonicSphericalDeriv_conj hz_diff
    have hle1 : M < (j : ℝ) + 1 := by linarith
    have hle2 : (j : ℝ) + 1 ≤ ((j + N : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_add_right j N)
    have hle3 : Complex.harmonicSphericalDeriv (G j) (zseq (j + N)) ≤ M := hM j _ (hzK (j + N))
    linarith [hsph_ge (j + N)]

/-! ### Lemma 2.2: Harmonic Hurwitz theorem -/

/-- Harmonic Hurwitz theorem: if `f n` are sense-preserving harmonic mappings on `unitDisc`
converging locally uniformly on `unitDisc` to a sense-preserving harmonic mapping `g`, then
`z₀ ∈ unitDisc` is a zero of `g` iff `z₀` is a cluster point of zeros of `(f n)` in `unitDisc`. -/
theorem lemma_2_2 {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_harm : ∀ n, HarmonicOnNhd (f n) unitDisc)
    (hf_sp : ∀ n, Complex.IsSensePreservingOn (f n) unitDisc)
    (hg_harm : HarmonicOnNhd g unitDisc)
    (hg_sp : Complex.IsSensePreservingOn g unitDisc)
    (hconv : TendstoLocallyUniformlyOn f g Filter.atTop unitDisc)
    {z₀ : ℂ} (hz₀ : z₀ ∈ unitDisc) :
    g z₀ = 0 ↔
      ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono φ ∧ (∀ k, z k ∈ unitDisc ∧ f (φ k) (z k) = 0) ∧
        Filter.Tendsto z Filter.atTop (𝓝 z₀) :=
  Complex.hurwitz_iff_clusterPt_zero_of_isSensePreservingOn isOpen_unitDisc
    hf_harm hf_sp hg_harm hg_sp hconv hz₀

/-! ### Lemma 2.4: Totally ramified values of multiplicity ≥ 3 for entire functions -/

/-- For any non-constant entire function `f : ℂ → ℂ`, the set of values `a : ℂ` for which every
zero of `f - a` has multiplicity at least `3` is finite and has cardinality at most `2`. -/
theorem lemma_2_4_sharp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.ncard ≤ 2 := by
  let S : Set ℂ := {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}
  have hsub : S ⊆ Complex.totallyRamifiedValues f := by
    intro a ha
    rw [Complex.mem_totallyRamifiedValues]
    intro z hfz
    exact deriv_eq_zero_of_isHarmonicZeroOrderAtLeast_of_differentiableOn isOpen_univ
      hf.differentiableOn (mem_univ z) (by omega) (ha z hfz)
  have hfin : (Complex.totallyRamifiedValues f).Finite :=
    Complex.finite_totallyRamifiedValues_of_differentiable hf hnc
  refine ⟨hfin.subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub hfin).trans
    (Complex.ncard_totallyRamifiedValues_le_two_of_differentiable hf hnc)

/-- For any non-constant entire function `f : ℂ → ℂ`, there are at most three values `a : ℂ` for
which each zero of `f - a` has multiplicity at least `3`. -/
theorem lemma_2_4 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.ncard ≤ 3 :=
  let ⟨hfin, hcard⟩ := lemma_2_4_sharp hf hnc
  ⟨hfin, hcard.trans (by omega)⟩

/-! ### Lemmas 2.3 and 2.5: Multiple-zero and order-3 bounds for entire sense-preserving maps -/

private lemma exists_univ_add_conj_of_harmonicOnNhd {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ) :
    ∃ h g : ℂ → ℂ, Differentiable ℂ h ∧ Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z : ℂ, f z = h z + conj (g z) := by
  obtain ⟨U, hU_an, hU_re⟩ := (hf.comp_CLM Complex.reCLM).exists_analyticOnNhd_univ_re_eq
  obtain ⟨V, hV_an, hV_re⟩ := (hf.comp_CLM Complex.imCLM).exists_analyticOnNhd_univ_re_eq
  have hU_diff : Differentiable ℂ U := fun z ↦ (hU_an z (mem_univ z)).differentiableAt
  have hV_diff : Differentiable ℂ V := fun z ↦ (hV_an z (mem_univ z)).differentiableAt
  let a : ℂ := (U 0 - Complex.I * V 0) / 2
  let h : ℂ → ℂ := fun z ↦ (U z + Complex.I * V z) / 2 + conj a
  let g : ℂ → ℂ := fun z ↦ (U z - Complex.I * V z) / 2 - a
  have hre_half (w : ℂ) : (w + conj w) / 2 = (w.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hh_diff : Differentiable ℂ h :=
    ((hU_diff.add ((differentiable_const Complex.I).mul hV_diff)).div_const 2).add
      (differentiable_const (conj a))
  have hg_diff : Differentiable ℂ g :=
    ((hU_diff.sub ((differentiable_const Complex.I).mul hV_diff)).div_const 2).sub
      (differentiable_const a)
  have hdeq : ∀ z : ℂ, f z = h z + conj (g z) := fun z ↦ by
    have hUz : (U z).re = (f z).re := congrFun hU_re z
    have hVz : (V z).re = (f z).im := congrFun hV_re z
    have hsum : h z + conj (g z) =
        ((U z + conj (U z)) / 2) + Complex.I * ((V z + conj (V z)) / 2) := by
      simp only [h, g, map_sub, map_div₀, map_mul, Complex.conj_I, map_ofNat]
      ring
    rw [hsum, hre_half (U z), hre_half (V z), hUz, hVz, mul_comm Complex.I, Complex.re_add_im]
  exact ⟨h, g, hh_diff, hg_diff, sub_self a, hdeq⟩

private lemma lemma_2_3_and_2_5_aux {f h g : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hg : Differentiable ℂ g) (hdecomp : ∀ z : ℂ, f z = h z + conj (g z))
    (hsp : Complex.IsSensePreservingOn f Set.univ) (m : ℕ) (hm : 2 ≤ m) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z m}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z m}.ncard ≤ 2 := by
  have hJ_pos : ∀ z : ℂ, 0 < ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := fun z ↦ by
    have hJ := (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsp) z (mem_univ z)
    have hfeq : f = fun w ↦ h w + conj (g w) := funext hdecomp
    rw [hfeq, Complex.complexJacobian_add_conj (hh z) (hg z)] at hJ
    exact hJ
  have hnorm_lt : ∀ z : ℂ, ‖deriv g z‖ < ‖deriv h z‖ := fun z ↦ by
    have hpos := hJ_pos z
    nlinarith [norm_nonneg (deriv h z), norm_nonneg (deriv g z)]
  have hdh_ne : ∀ z : ℂ, deriv h z ≠ 0 := fun z hz ↦ by
    have hlt := hnorm_lt z
    rw [hz, norm_zero] at hlt
    linarith [norm_nonneg (deriv g z)]
  have hdh_diff : Differentiable ℂ (deriv h) := fun z ↦
    (hh.analyticAt z).deriv.differentiableAt
  have hdg_diff : Differentiable ℂ (deriv g) := fun z ↦
    (hg.analyticAt z).deriv.differentiableAt
  let ω : ℂ → ℂ := fun z ↦ deriv g z / deriv h z
  have hω_diff : Differentiable ℂ ω := fun z ↦ (hdg_diff z).div (hdh_diff z) (hdh_ne z)
  have hω_bd : Bornology.IsBounded (Set.range ω) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    dsimp [ω]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hdh_ne z))).mpr (hnorm_lt z).le
  let α : ℂ := ω 0
  have hω_eq : ∀ z : ℂ, ω z = α := fun z ↦ hω_diff.apply_eq_apply_of_bounded hω_bd z 0
  have hα_lt : ‖α‖ < 1 := by
    dsimp [α, ω]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hdh_ne 0))]
    exact hnorm_lt 0
  have hdg_eq : ∀ z : ℂ, deriv g z = α * deriv h z := fun z ↦
    (div_eq_iff (hdh_ne z)).mp (hω_eq z)
  let c : ℂ := g 0 - α * h 0
  have hconst_sub : ∀ z : ℂ, g z - α * h z = c := fun z ↦ by
    have hdiff_sub : Differentiable ℂ (fun w ↦ g w - α * h w) := hg.sub (hh.const_mul α)
    have hder0 : ∀ w : ℂ, deriv (fun t ↦ g t - α * h t) w = 0 := fun w ↦ by
      have hhas : HasDerivAt (fun t ↦ g t - α * h t) (deriv g w - α * deriv h w) w :=
        (hg w).hasDerivAt.sub ((hh w).hasDerivAt.const_mul α)
      rw [hhas.deriv, hdg_eq w, sub_self]
    exact is_const_of_deriv_eq_zero hdiff_sub hder0 z 0
  let T : ℂ → ℂ := fun w ↦ w + conj α * conj w + conj c
  let den : ℝ := 1 - ‖α‖ ^ 2
  have hden_pos : 0 < den := by dsimp [den]; nlinarith [norm_nonneg α]
  let Tinv : ℂ → ℂ := fun a ↦ (a - conj c - conj α * conj (a - conj c)) / (den : ℂ)
  have hfT : ∀ z : ℂ, f z = T (h z) := fun z ↦ by
    have hgz : g z = α * h z + c := by linear_combination hconst_sub z
    rw [hdecomp z, hgz, map_add, map_mul]
    dsimp [T]
    ring
  have hTinv_T : ∀ w : ℂ, Tinv (T w) = w := fun w ↦ by
    simp only [Tinv, T]
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hden_eq : (den : ℂ) = 1 - α * conj α := by
      dsimp [den]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hden_ne : (1 - α * conj α : ℂ) ≠ 0 := hden_eq ▸ hden_c
    have hden_ne' : (1 - conj α * α : ℂ) ≠ 0 := by rwa [mul_comm α] at hden_ne
    have hsub : w + conj α * conj w + conj c - conj c = w + conj α * conj w := by ring
    rw [hsub, map_add, map_mul, Complex.conj_conj, Complex.conj_conj, hden_eq]
    field_simp [hden_ne, hden_ne']
    ring
  have hT_Tinv : ∀ a : ℂ, T (Tinv a) = a := fun a ↦ by
    simp only [T, Tinv]
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hden_eq : (den : ℂ) = 1 - α * conj α := by
      dsimp [den]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hden_ne : (1 - α * conj α : ℂ) ≠ 0 := hden_eq ▸ hden_c
    have hden_ne' : (1 - conj α * α : ℂ) ≠ 0 := by rwa [mul_comm α] at hden_ne
    have hdiv :
        conj ((a - conj c - conj α * conj (a - conj c)) / (den : ℂ)) =
          conj (a - conj c - conj α * conj (a - conj c)) / (den : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal]
    have hconj_inner : ∀ x y z : ℂ,
        conj (x - conj y - conj z * conj (x - conj y)) = conj x - y - z * (x - conj y) :=
      fun x y z ↦ by simp only [map_sub, map_mul, Complex.conj_conj]
    have hconj_sub : ∀ x y : ℂ, conj (x - conj y) = conj x - y :=
      fun x y ↦ by simp only [map_sub, Complex.conj_conj]
    rw [hdiv, hconj_inner a c α, hconj_sub a c, hden_eq]
    field_simp [hden_ne, hden_ne']
    ring
  have hTinv_inj : Function.Injective Tinv := fun a₁ a₂ h ↦ by
    have := congrArg T h
    rwa [hT_Tinv, hT_Tinv] at this
  have hnc : ∃ z w : ℂ, h z ≠ h w := by
    by_contra hc
    push Not at hc
    have hfun : h = fun _ ↦ h 0 := funext fun z ↦ hc z 0
    have hder0 : deriv h 0 = 0 := by rw [hfun]; simp
    exact hdh_ne 0 hder0
  let S : Set ℂ := {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z m}
  have hsub : Tinv '' S ⊆ Complex.totallyRamifiedValues h := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Complex.mem_totallyRamifiedValues]
    intro z hhz
    have hfz : f z = a := by rw [hfT z, hhz, hT_Tinv a]
    have hord := ha z hfz
    have h1 := (isHarmonicZeroOrderAtLeast_iff.mp hord).2 1 (le_refl 1) (by omega)
    have hfeq : f = fun w ↦ h w + conj (g w) := funext hdecomp
    have hdz : Complex.planarWirtingerDeriv f z = deriv h z := by
      rw [hfeq]
      exact Complex.planarWirtingerDeriv_add_conj (hh z) (hg z)
    simpa [hdz] using h1.1
  have hfin_ram : (Complex.totallyRamifiedValues h).Finite :=
    Complex.finite_totallyRamifiedValues_of_differentiable hh hnc
  have hfin_img : (Tinv '' S).Finite := hfin_ram.subset hsub
  have hfin_S : S.Finite := hfin_img.of_finite_image hTinv_inj.injOn
  refine ⟨hfin_S, ?_⟩
  rw [← hTinv_inj.injOn.ncard_image]
  exact (Set.ncard_le_ncard hsub hfin_ram).trans
    (Complex.ncard_totallyRamifiedValues_le_two_of_differentiable hh hnc)

/-- For a sense-preserving harmonic mapping `f = h + conj g` on `ℂ` with entire analytic
components `h, g`, the set of values `a : ℂ` for which every zero of `f - a` is multiple is finite
and has cardinality at most `4` (in fact at most `2`). -/
theorem lemma_2_3_of_decomp {f h g : ℂ → ℂ} (hh : Differentiable ℂ h) (hg : Differentiable ℂ g)
    (hdecomp : ∀ z : ℂ, f z = h z + conj (g z))
    (hsp : Complex.IsSensePreservingOn f Set.univ) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsMultipleHarmonicZero f a z}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsMultipleHarmonicZero f a z}.ncard ≤ 4 := by
  have hres := lemma_2_3_and_2_5_aux hh hg hdecomp hsp 2 (le_refl 2)
  simp_rw [isMultipleHarmonicZero_def]
  exact ⟨hres.1, hres.2.trans (by omega)⟩

/-- For any sense-preserving harmonic mapping `f` on `ℂ`, there are at most four values `a : ℂ`
(in fact at most two) for which every zero of `f - a` is multiple. -/
theorem lemma_2_3 {f : ℂ → ℂ} (hf : HarmonicOnNhd f Set.univ)
    (hsp : Complex.IsSensePreservingOn f Set.univ) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsMultipleHarmonicZero f a z}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsMultipleHarmonicZero f a z}.ncard ≤ 4 := by
  obtain ⟨h, g, hh, hg, _, hdecomp⟩ := exists_univ_add_conj_of_harmonicOnNhd hf
  exact lemma_2_3_of_decomp hh hg hdecomp hsp

/-- For any sense-preserving harmonic mapping `f` on `ℂ`, there are at most three values `a : ℂ`
(in fact at most two) for which every zero of `f - a` has multiplicity at least `3`. -/
theorem lemma_2_5 {f : ℂ → ℂ} (hf : HarmonicOnNhd f Set.univ)
    (hsp : Complex.IsSensePreservingOn f Set.univ) :
    {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.Finite ∧
      {a : ℂ | ∀ z : ℂ, f z = a → IsHarmonicZeroOrderAtLeast f a z 3}.ncard ≤ 3 := by
  obtain ⟨h, g, hh, hg, _, hdecomp⟩ := exists_univ_add_conj_of_harmonicOnNhd hf
  have hres := lemma_2_3_and_2_5_aux hh hg hdecomp hsp 3 (by omega)
  exact ⟨hres.1, hres.2.trans (by omega)⟩

end Papers.arxiv_2408_05809
