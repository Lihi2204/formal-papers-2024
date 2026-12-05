module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Fernanda M.
   Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators", arXiv:2407.19091,
   https://arxiv.org/abs/2407.19091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19091.C0Shifts
public import Papers.arxiv_2407_19091.LpWeightedComp
public import PaperLib.Analysis.SequenceSpace.ShiftHypercyclicity
public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Li--Yorke Chaotic Weighted Shifts on $\ell^p(\mathbb{N})$ and $\ell^p(\mathbb{Z})$

This module formalizes the unilateral and bilateral weighted backward shift corollaries and the
zero-weight bilateral remark on $\ell^p$ spaces from Section `\ref{Section3}` of Bernardes and
Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators" (`arXiv:2407.19091`), using only
standard Lean axioms:

- `Papers.arxiv_2407_19091.lpEquivLpCount`: canonical linear isometric equivalence
  $\ell^p(J, \mathbb{K}) \simeq_{\ell i} L^p(J, \mathrm{count}; \mathbb{K})$ for countable
  discrete index sets $J$.
- `Papers.arxiv_2407_19091.lpUniShiftOp`, `Papers.arxiv_2407_19091.lpBiShiftOp`: bounded
  unilateral and bilateral weighted backward shifts on $\ell^p(\mathbb{N}, \mathbb{K})$ and
  $\ell^p(\mathbb{Z}, \mathbb{K})$, conjugated to `weightedCompLpOp` on counting measure.
- `Papers.arxiv_2407_19091.corLY2`, `Papers.arxiv_2407_19091.corLY2_ennreal`:
  characterization of Li--Yorke chaos for unilateral weighted shifts on $\ell^p(\mathbb{N})$.
- `Papers.arxiv_2407_19091.corLY3`, `Papers.arxiv_2407_19091.corLY3_real`:
  characterization of Li--Yorke chaos for bilateral weighted shifts on $\ell^p(\mathbb{Z})$ with
  nonzero weights.
- `Papers.arxiv_2407_19091.remarkLY3`: full characterization of Li--Yorke chaos for bilateral
  weighted shifts on $\ell^p(\mathbb{Z})$ without nonvanishing assumptions on the weights, together
  with positive, negative, and zero-weight separation witnesses.

## Source correspondence

Corresponds to `main.tex` lines 698--830 (`\ref{CorLY2}`,
`\ref{CorLY3}`, and `\ref{RemarkLY3}`):
- `\ref{CorLY2}` (`\eqref{EqLY4}`): `corLY2`, `corLY2_ennreal`.
- `\ref{CorLY3}`: `corLY3`, `corLY3_real`.
- `\ref{RemarkLY3}` (`\eqref{NotesLY1}`, `\eqref{NotesLY3}`): `remarkLY3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19091

open Dynamics Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

section Helpers

private lemma nat_succ_iterate_lp (m k : ℕ) : (Nat.succ)^[m] k = k + m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; omega

private lemma int_add_one_iterate_lp (m : ℕ) (x : ℤ) :
    ((fun n : ℤ ↦ n + 1))^[m] x = x + (m : ℤ) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih]; omega

private lemma prod_range_nat_eq_prod_Icc_lp {M : Type*} [CommMonoid M] (u : ℕ → M) (x m : ℕ) :
    ∏ k ∈ Finset.range (m + 1), u (x + k) = ∏ r ∈ Finset.Icc x (x + m), u r :=
  Finset.prod_nbij' (fun k ↦ x + k) (fun r ↦ r - x)
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right x _, by
      have := Finset.mem_range.mp hk; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun _ _ ↦ Nat.add_sub_cancel_left _ _)
    (fun _ hr ↦ Nat.add_sub_cancel' (Finset.mem_Icc.mp hr).1) (fun _ _ ↦ rfl)

private lemma prod_range_int_eq_prod_Ico_lp {M : Type*} [CommMonoid M] (u : ℤ → M) (x : ℤ)
    (m : ℕ) :
    ∏ k ∈ Finset.range m, u (x + (k : ℤ)) = ∏ r ∈ Finset.Ico x (x + (m : ℤ)), u r :=
  Finset.prod_nbij' (fun k ↦ x + (k : ℤ)) (fun r ↦ (r - x).toNat)
    (fun _ hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
    (fun _ _ ↦ by omega) (fun _ hr ↦ by have := Finset.mem_Ico.mp hr; omega) (fun _ _ ↦ rfl)

private lemma int_Ico_eq_Icc_sub_one_lp (a b : ℤ) :
    Finset.Ico a b = Finset.Icc a (b - 1) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma prod_Icc_int_split_lp {M : Type*} [CommMonoid M] (u : ℤ → M) {a m b : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (∏ r ∈ Finset.Icc a m, u r) * (∏ r ∈ Finset.Icc (m + 1) b, u r) =
      ∏ r ∈ Finset.Icc a b, u r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Icc] at hx₁ hx₂; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma prod_Ico_int_split_lp {M : Type*} [CommMonoid M] (u : ℤ → M) {a m b : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (∏ r ∈ Finset.Ico a m, u r) * (∏ r ∈ Finset.Ico m b, u r) = ∏ r ∈ Finset.Ico a b, u r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Ico] at hx₁ hx₂; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega

private lemma ofReal_prod_norm_eq_lp {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → E) : ENNReal.ofReal (∏ r ∈ s, ‖f r‖) = ∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma prod_ennreal_coe_lt_top_lp {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → E) : (∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞)) < ⊤ :=
  ENNReal.prod_lt_top fun _ _ ↦ ENNReal.coe_lt_top

private lemma prod_ennreal_coe_pos_lp {ι 𝕜 : Type*} [NormedRing 𝕜]
    (s : Finset ι) {f : ι → 𝕜} (hf : ∀ r ∈ s, f r ≠ 0) :
    0 < ∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofNNReal_finsetProd, ENNReal.coe_pos]
  exact Finset.prod_pos fun r hr ↦ nnNorm_pos.mpr (hf r hr)

private lemma enorm_wIterLp_int_Ico {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (m : ℕ) (x : ℤ) :
    ‖wIterLp w (fun y : ℤ ↦ y + 1) m x‖ₑ =
      ∏ r ∈ Finset.Ico x (x + (m : ℤ)), (‖w r‖₊ : ℝ≥0∞) := by
  rw [wIterLp_def, ← ofReal_norm, norm_prod]
  have hp : ∏ r ∈ Finset.range m, w (((fun y : ℤ ↦ y + 1)^[r]) x) =
      ∏ r ∈ Finset.Ico x (x + (m : ℤ)), w r := by
    simpa only [int_add_one_iterate_lp] using prod_range_int_eq_prod_Ico_lp w x m
  rw [← norm_prod, hp, norm_prod, ofReal_prod_norm_eq_lp]

private lemma enorm_wIterLp_int_Icc {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (m : ℕ) (x : ℤ) :
    ‖wIterLp w (fun y : ℤ ↦ y + 1) (m + 1) x‖ₑ =
      ∏ r ∈ Finset.Icc x (x + (m : ℤ)), (‖w r‖₊ : ℝ≥0∞) := by
  rw [enorm_wIterLp_int_Ico, int_Ico_eq_Icc_sub_one_lp]; congr 2; omega

private lemma enorm_wIterLp_nat_Icc {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜) (m x : ℕ) :
    ‖wIterLp w Nat.succ (m + 1) x‖ₑ = ∏ r ∈ Finset.Icc x (x + m), (‖w r‖₊ : ℝ≥0∞) := by
  rw [wIterLp_def, ← ofReal_norm, norm_prod]
  have hp : ∏ r ∈ Finset.range (m + 1), w (Nat.succ^[r] x) = ∏ r ∈ Finset.Icc x (x + m), w r := by
    simpa only [nat_succ_iterate_lp] using prod_range_nat_eq_prod_Icc_lp w x m
  rw [← norm_prod, hp, norm_prod, ofReal_prod_norm_eq_lp]

private lemma weightedMeasure_count_int_singleton {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (p : ℝ≥0∞)
    (m : ℕ) (a : ℤ) :
    weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) m
        ((fun x : ℤ ↦ x + 1)^[m] ⁻¹' ({a} : Set ℤ)) =
      (∏ r ∈ Finset.Ico (a - (m : ℤ)) a, (‖w r‖₊ : ℝ≥0∞)) ^ p.toReal := by
  have hpre : (fun x : ℤ ↦ x + 1)^[m] ⁻¹' ({a} : Set ℤ) = {a - (m : ℤ)} := by
    ext x; simp only [Set.mem_preimage, int_add_one_iterate_lp, Set.mem_singleton_iff]; omega
  rw [hpre, weightedMeasure_apply _ _ _ _ _ (measurableSet_singleton _),
    lintegral_singleton, Measure.count_singleton, mul_one, enorm_wIterLp_int_Ico, sub_add_cancel]

private lemma weightedMeasure_count_mono_prod_bound {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {p : ℝ≥0∞} {w : X → 𝕜} {f : X → X} (hf : Measurable f)
    {n : ℕ} {B : Set X} (hB : MeasurableSet B) {C : ℝ≥0∞}
    (hC : ∀ x ∈ f^[n] ⁻¹' B, ‖wIterLp w f n x‖ₑ ≤ C) (hp : 0 ≤ p.toReal) :
    weightedMeasure (Measure.count : Measure X) p w f n (f^[n] ⁻¹' B) ≤
      C ^ p.toReal * Measure.count (f^[n] ⁻¹' B) := by
  rw [weightedMeasure_apply _ _ _ _ _ ((hf.iterate n) hB), ← setLIntegral_const]
  exact setLIntegral_mono' ((hf.iterate n) hB) fun x hx ↦ ENNReal.rpow_le_rpow (hC x hx) hp

private lemma tendsto_ennreal_rpow_zero_iff {u : ℕ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ u n ^ r) atTop (nhds 0) ↔ Tendsto u atTop (nhds 0) := by
  constructor
  · intro hu
    have hcomp : Tendsto (fun n ↦ (u n ^ r) ^ r⁻¹) atTop (nhds ((0 : ℝ≥0∞) ^ r⁻¹)) :=
      ((ENNReal.continuous_rpow_const (y := r⁻¹)).continuousAt.tendsto).comp hu
    rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)] at hcomp
    refine hcomp.congr fun n ↦ ?_; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
  · intro hu
    have hcomp : Tendsto (fun n ↦ u n ^ r) atTop (nhds ((0 : ℝ≥0∞) ^ r)) :=
      ((ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto).comp hu
    rwa [ENNReal.zero_rpow_of_pos hr] at hcomp

private lemma tendsto_ennreal_mul_const_zero_lp {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Tendsto u atTop (nhds 0)) (hc : c < ⊤) :
    Tendsto (fun n ↦ u n * c) atTop (nhds 0) := by
  simpa only [zero_mul] using ENNReal.Tendsto.mul hu (Or.inr hc.ne) tendsto_const_nhds
    (Or.inr ENNReal.zero_ne_top)

private lemma tendsto_ennreal_of_mul_const_zero_lp {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : Tendsto (fun n ↦ u n * c) atTop (nhds 0)) (hc0 : 0 < c) (hc : c < ⊤) :
    Tendsto u atTop (nhds 0) :=
  (tendsto_ennreal_mul_const_zero_lp h (ENNReal.inv_lt_top.mpr hc0)).congr fun n ↦ by
    rw [mul_assoc, ENNReal.mul_inv_cancel hc0.ne' hc.ne, mul_one]

private lemma liminf_ennreal_eq_zero_iff_lp {u : ℕ → ℝ≥0∞} :
    Filter.liminf u atTop = 0 ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ n in atTop, u n < ε := by
  refine ⟨fun h ε hε ↦ Filter.frequently_lt_of_liminf_lt (h := h ▸ hε), fun h ↦ ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  exact Filter.liminf_le_of_frequently_le ((h (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)).mono
    fun _ hn ↦ hn.le)

private lemma liminf_ennreal_mul_const_zero_lp {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Filter.liminf u atTop = 0) (hc : c < ⊤) :
    Filter.liminf (fun n ↦ u n * c) atTop = 0 := by
  rw [liminf_ennreal_eq_zero_iff_lp] at hu ⊢; intro ε hε
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Filter.Frequently.of_forall fun _ ↦ by simpa using hε
  · refine (hu (ε / c) (ENNReal.div_pos hε.ne' hc.ne)).mono fun n hn ↦ ?_
    calc u n * c = c * u n := mul_comm _ _
      _ < c * (ε / c) := ENNReal.mul_lt_mul_right hc0 hc.ne hn
      _ ≤ ε := ENNReal.mul_div_le

private lemma liminf_ennreal_of_mul_const_zero_lp {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Filter.liminf (fun n ↦ u n * c) atTop = 0) (hc0 : 0 < c) (hc : c < ⊤) :
    Filter.liminf u atTop = 0 := by
  have h1 := liminf_ennreal_mul_const_zero_lp hu (ENNReal.inv_lt_top.mpr hc0)
  rwa [Filter.liminf_congr (Filter.Eventually.of_forall fun n ↦ by
    rw [mul_assoc, ENNReal.mul_inv_cancel hc0.ne' hc.ne, mul_one])] at h1

private lemma liminf_ennreal_eq_zero_of_subseq_lp {u : ℕ → ℝ≥0∞} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hu : Tendsto (fun j ↦ u (m j)) atTop (nhds 0)) :
    Filter.liminf u atTop = 0 := by
  rw [liminf_ennreal_eq_zero_iff_lp]; intro ε hε
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hu.eventually (Iio_mem_nhds hε))
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hm.eventually (Filter.eventually_ge_atTop N))
  exact ⟨m (max J K), hK _ (le_max_right J K), hJ _ (le_max_left J K)⟩

private lemma clm_conj_pow {𝕜 E F : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) (n : ℕ) :
    ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) ^ n =
      (e : E →L[𝕜] F).comp ((T ^ n).comp (e.symm : F →L[𝕜] E)) := by
  induction n with
  | zero =>
      ext y; simp [pow_zero]
  | succ m ih =>
      rw [pow_succ', pow_succ']
      ext y
      change ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E)))
          ((((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) ^ m) y) =
        e ((T.comp (T ^ m)) (e.symm y))
      rw [ih]
      simp

private lemma isLiYorkePair_conj {𝕜 E F : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) (y₁ y₂ : F) :
    IsLiYorkePair ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) y₁ y₂ ↔
      IsLiYorkePair T (e.symm y₁) (e.symm y₂) := by
  let S : F →L[𝕜] F := (e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))
  have hdiff (n : ℕ) : (S ^ n) y₁ - (S ^ n) y₂ =
      e ((T ^ n) (e.symm y₁) - (T ^ n) (e.symm y₂)) := by
    rw [clm_conj_pow e T n]
    simp [map_sub]
  rw [isLiYorkePair_iff, isLiYorkePair_iff]
  constructor
  · rintro ⟨h1, U, hU, h2⟩
    refine ⟨fun V hV ↦ ?_, (e : E → F) ⁻¹' U, ?_, ?_⟩
    · have hV' : (e.symm : F → E) ⁻¹' V ∈ nhds (0 : F) := by
        simpa only [map_zero] using
          e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
      obtain ⟨n, hn, hmem⟩ := h1 ((e.symm : F → E) ⁻¹' V) hV'
      refine ⟨n, hn, ?_⟩
      rwa [Set.mem_preimage, hdiff, e.symm_apply_apply] at hmem
    · simpa only [map_zero] using e.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    · refine h2.mono fun n hn hmem ↦ hn ?_
      rw [hdiff]; exact hmem
  · rintro ⟨h1, U, hU, h2⟩
    refine ⟨fun V hV ↦ ?_, (e.symm : F → E) ⁻¹' U, ?_, ?_⟩
    · have hV' : e ⁻¹' V ∈ nhds (0 : E) := by
        simpa only [map_zero] using e.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
      obtain ⟨n, hn, hmem⟩ := h1 (e ⁻¹' V) hV'
      exact ⟨n, hn, by rw [hdiff]; exact hmem⟩
    · simpa only [map_zero] using
        e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    · refine h2.mono fun n hn hmem ↦ hn ?_
      rw [hdiff, Set.mem_preimage, e.symm_apply_apply] at hmem; exact hmem

/-- Linear-topological conjugacy preserves `Dynamics.IsLiYorkeChaotic`. -/
theorem isLiYorkeChaotic_conj_clm {𝕜 E F : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    IsLiYorkeChaotic ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) ↔
      IsLiYorkeChaotic T := by
  constructor
  · rintro ⟨S, hS_unc, hS_pair⟩
    refine ⟨e.symm '' S, fun hcnt ↦ hS_unc ?_, fun x hx y hy hxy ↦ ?_⟩
    · have hS : S = e '' (e.symm '' S) := by
        ext y; exact ⟨fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩,
          by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy⟩
      rw [hS]; exact hcnt.image e
    · rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (h ▸ rfl)
      exact (isLiYorkePair_conj e T u v).mp (hS_pair hu hv huv)
  · rintro ⟨S, hS_unc, hS_pair⟩
    refine ⟨e '' S, fun hcnt ↦ hS_unc ?_, fun y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩
    · have hS : S = e.symm '' (e '' S) := by
        ext x; exact ⟨fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩,
          by rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx⟩
      rw [hS]; exact hcnt.image e.symm
    · rcases hy₁ with ⟨x₁, hx₁, rfl⟩; rcases hy₂ with ⟨x₂, hx₂, rfl⟩
      have hx : x₁ ≠ x₂ := fun h ↦ hy (h ▸ rfl)
      rw [isLiYorkePair_conj, e.symm_apply_apply, e.symm_apply_apply]
      exact hS_pair hx₁ hx₂ hx

end Helpers

section LpCountBridge

/-- On a discrete measurable space with measurable singletons, a.e. equality for counting measure
coincides with pointwise equality. -/
private lemma ae_count_iff_forall {J E : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    {f g : J → E} : f =ᵐ[Measure.count] g ↔ f = g := by
  constructor
  · intro h; ext j; by_contra hne
    have hsub : ({j} : Set J) ⊆ {x : J | f x ≠ g x} := fun _ hx ↦ hx ▸ hne
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = Measure.count ({j} : Set J) := (Measure.count_singleton j).symm
        _ ≤ Measure.count {x : J | f x ≠ g x} := measure_mono hsub
        _ = 0 := ae_iff.mp h
    exact one_ne_zero (le_antisymm h1 bot_le)
  · intro h; subst h; exact EventuallyEq.rfl

private lemma memLp_count_of_lp {𝕜 J : Type*} [RCLike 𝕜] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : lp (fun _ : J ↦ 𝕜) p) :
    MemLp (⇑x) p (Measure.count : Measure J) := by
  change eLpNorm (⇑x) p Measure.count < ⊤
  rw [lp.eLpNorm_count]; exact eNorm_lt_top

private lemma memℓp_of_Lp_count {𝕜 J : Type*} [RCLike 𝕜] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (φ : Lp 𝕜 p (Measure.count : Measure J)) : Memℓp (fun j : J ↦ (φ : J → 𝕜) j) p :=
  (MeasureTheory.memℓp_iff_eLpNorm_count_lt_top hp0).mpr (by
    rw [← Lp.eNorm_def]; exact eNorm_lt_top)

/-- Canonical linear isometric equivalence
$\ell^p(J, \mathbb{K}) \simeq_{\ell i} L^p(J, \mathrm{count}; \mathbb{K})$ for a countable discrete
index set $J$. -/
noncomputable def lpEquivLpCount (𝕜 J : Type*) [RCLike 𝕜] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] :
    lp (fun _ : J ↦ 𝕜) p ≃ₗᵢ[𝕜] Lp 𝕜 p (Measure.count : Measure J) where
  toFun x := (memLp_count_of_lp x).toLp (⇑x)
  invFun φ := ⟨fun j ↦ (φ : J → 𝕜) j,
    memℓp_of_Lp_count (zero_lt_one.trans_le hp1.out).ne' φ⟩
  left_inv x := lp.ext (funext fun j ↦
    congrFun (ae_count_iff_forall.mp (MemLp.coeFn_toLp (memLp_count_of_lp x))) j)
  right_inv φ := Lp.ext (MemLp.coeFn_toLp _)
  map_add' x y := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_count_of_lp (x + y)),
      MemLp.coeFn_toLp (memLp_count_of_lp x), MemLp.coeFn_toLp (memLp_count_of_lp y),
      Lp.coeFn_add ((memLp_count_of_lp x).toLp (⇑x)) ((memLp_count_of_lp y).toLp (⇑y))]
      with j h1 h2 h3 hadd
    change ((memLp_count_of_lp (x + y)).toLp (⇑(x + y)) : J → 𝕜) j =
      (((memLp_count_of_lp x).toLp (⇑x) + (memLp_count_of_lp y).toLp (⇑y) :
        Lp 𝕜 p (Measure.count : Measure J)) : J → 𝕜) j
    rw [h1, hadd, Pi.add_apply, h2, h3]; rfl
  map_smul' c x := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_count_of_lp (c • x)),
      MemLp.coeFn_toLp (memLp_count_of_lp x),
      Lp.coeFn_smul c ((memLp_count_of_lp x).toLp (⇑x))] with j h1 h2 hs
    change ((memLp_count_of_lp (c • x)).toLp (⇑(c • x)) : J → 𝕜) j =
      ((RingHom.id 𝕜 c • (memLp_count_of_lp x).toLp (⇑x) :
        Lp 𝕜 p (Measure.count : Measure J)) : J → 𝕜) j
    simp only [RingHom.id_apply]
    rw [h1, hs, Pi.smul_apply, smul_eq_mul, h2]; rfl
  norm_map' x := by
    change ‖(memLp_count_of_lp x).toLp (⇑x)‖ = ‖x‖
    rw [MeasureTheory.Lp.norm_toLp, lp.eLpNorm_count, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Pointwise evaluation of `lpEquivLpCount` agrees everywhere with the sequence. -/
@[simp] theorem lpEquivLpCount_apply (𝕜 J : Type*) [RCLike 𝕜] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : J ↦ 𝕜) p) (j : J) :
    (lpEquivLpCount 𝕜 J p x : J → 𝕜) j = x j :=
  congrFun (ae_count_iff_forall.mp (MemLp.coeFn_toLp (memLp_count_of_lp x))) j

/-- Pointwise evaluation of `(lpEquivLpCount).symm` agrees with `φ`. -/
@[simp] theorem lpEquivLpCount_symm_apply (𝕜 J : Type*) [RCLike 𝕜] [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : Lp 𝕜 p (Measure.count : Measure J)) (j : J) :
    (lpEquivLpCount 𝕜 J p).symm φ j = (φ : J → 𝕜) j := by
  unfold lpEquivLpCount; rfl

end LpCountBridge

section LpShiftOperators

private lemma isBimeasurable_of_countable {J : Type*} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (σ : J → J) : IsBimeasurable σ :=
  isBimeasurable_iff.mpr ⟨measurable_of_countable σ, fun A _ ↦ by
    rw [← Set.biUnion_of_singleton (σ '' A)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_singleton _⟩

private lemma lpBoundednessCondition_count_of_bddAbove {𝕜 J : Type*} [RCLike 𝕜]
    [MeasurableSpace J] [MeasurableSingletonClass J] {p : ℝ≥0∞} (_hp_top : p ≠ ⊤)
    {w : J → 𝕜} (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖))
    {σ : J → J} (hσ : Function.Injective σ) :
    LpBoundednessCondition (Measure.count : Measure J) p w σ := by
  classical
  by_cases hne : Nonempty J
  · obtain ⟨M₀, hM₀⟩ := hwb
    let M : ℝ := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right M₀ 1
    let c : ℝ := M ^ p.toReal
    refine lpBoundednessCondition_iff.mpr ⟨c, Real.rpow_pos_of_pos (by linarith) _, fun A hA ↦ ?_⟩
    rw [Measure.count_injective_image hσ, ← setLIntegral_const A (ENNReal.ofReal c)]
    refine setLIntegral_mono' hA fun j _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
      ((hM₀ ⟨j, rfl⟩).trans (le_max_left M₀ 1)) ENNReal.toReal_nonneg)
  · refine lpBoundednessCondition_iff.mpr ⟨1, zero_lt_one, fun A _ ↦ ?_⟩
    have hA_eq : A = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ hne ⟨x⟩
    subst hA_eq; simp

private lemma memℓp_comp_weighted_of_bdd {𝕜 J : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    {w : J → 𝕜} (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖)) {σ : J → J}
    (hσ : Function.Injective σ) (x : lp (fun _ : J ↦ 𝕜) p) :
    Memℓp (fun j : J ↦ w j * x (σ j)) p := by
  classical
  obtain ⟨M₀, hM₀⟩ := hwb
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hw_le (j : J) : ‖w j‖ ≤ M := (hM₀ ⟨j, rfl⟩).trans (le_max_left M₀ 0)
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨B, hB⟩ := x.2.bddAbove
    refine memℓp_infty ⟨M * max B 0, by
      rintro _ ⟨j, rfl⟩
      dsimp only; rw [norm_mul]
      exact mul_le_mul (hw_le j) ((hB ⟨σ j, rfl⟩).trans (le_max_left B 0))
        (norm_nonneg _) hM0⟩
  · have hr_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_top
    refine memℓp_gen ((((x.2.summable hr_pos).comp_injective hσ).mul_left
      (M ^ p.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_)
    calc ‖w j * x (σ j)‖ ^ p.toReal
        = (‖w j‖ * ‖x (σ j)‖) ^ p.toReal := by rw [norm_mul]
      _ ≤ (M * ‖x (σ j)‖) ^ p.toReal :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right (hw_le j) (norm_nonneg _)) hr_pos.le
      _ = M ^ p.toReal * ‖x (σ j)‖ ^ p.toReal := Real.mul_rpow hM0 (norm_nonneg _)

private lemma norm_lp_comp_weighted_le {𝕜 J : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    {w : J → 𝕜} (M : ℝ) (hM0 : 0 ≤ M) (hw_le : ∀ j : J, ‖w j‖ ≤ M)
    {σ : J → J} (hσ : Function.Injective σ) (x y : lp (fun _ : J ↦ 𝕜) p)
    (hy : ∀ j : J, y j = w j * x (σ j)) : ‖y‖ ≤ M * ‖x‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (mul_nonneg hM0 (norm_nonneg x)) fun j ↦ ?_
    rw [hy j, norm_mul]
    exact mul_le_mul (hw_le j) (lp.norm_apply_le_norm hp0 x (σ j)) (norm_nonneg _) hM0
  · have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hr_pos (mul_nonneg hM0 (norm_nonneg x)) fun s ↦ ?_
    calc ∑ j ∈ s, ‖y j‖ ^ p.toReal
        ≤ ∑ j ∈ s, M ^ p.toReal * ‖x (σ j)‖ ^ p.toReal := Finset.sum_le_sum fun j _ ↦ by
            rw [hy j, norm_mul, ← Real.mul_rpow hM0 (norm_nonneg _)]
            exact Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right (hw_le j) (norm_nonneg _)) hr_pos.le
      _ = M ^ p.toReal * ∑ k ∈ s.image σ, ‖x k‖ ^ p.toReal := by
            rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ hσ h]
      _ ≤ M ^ p.toReal * ‖x‖ ^ p.toReal := by gcongr; exact lp.sum_rpow_le_norm_rpow hr_pos x _
      _ = (M * ‖x‖) ^ p.toReal := (Real.mul_rpow hM0 (norm_nonneg x)).symm

/-- Generic weighted reindexing shift operator on `lp (fun _ : J ↦ 𝕜) p` along injective `σ`. -/
noncomputable def lpCompWeightedOp {𝕜 J : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : J → 𝕜) (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖))
    (σ : J → J) (hσ : Function.Injective σ) :
    lp (fun _ : J ↦ 𝕜) p →L[𝕜] lp (fun _ : J ↦ 𝕜) p :=
  let M : ℝ := @dite _ (Nonempty J) (Classical.propDecidable _)
    (fun _ ↦ max (⨆ j : J, ‖w j‖) 0) (fun _ ↦ 0)
  have hM0 : 0 ≤ M := by
    classical
    dsimp only [M]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hw_le (j : J) : ‖w j‖ ≤ M := by
    have hne : Nonempty J := ⟨j⟩
    dsimp only [M]; rw [dite_eq_left hne]
    exact (le_ciSup hwb j).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ w j * x (σ j), memℓp_comp_weighted_of_bdd hwb hσ x⟩
      map_add' := fun x y ↦ lp.ext (funext fun j ↦ by
        change w j * (x (σ j) + y (σ j)) = w j * x (σ j) + w j * y (σ j); ring)
      map_smul' := fun c x ↦ lp.ext (funext fun j ↦ by
        change w j * (c * x (σ j)) = c * (w j * x (σ j)); ring) }
    M fun x ↦ norm_lp_comp_weighted_le M hM0 hw_le hσ x _ (fun _ ↦ rfl)

/-- Coordinatewise action of `lpCompWeightedOp`. -/
theorem lpCompWeightedOp_apply {𝕜 J : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : J → 𝕜) (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖))
    (σ : J → J) (hσ : Function.Injective σ) (x : lp (fun _ : J ↦ 𝕜) p) (j : J) :
    lpCompWeightedOp p w hwb σ hσ x j = w j * x (σ j) := by
  unfold lpCompWeightedOp; rfl

private lemma lpCompWeightedOp_eq_conj_weightedCompLpOp {𝕜 J : Type*} [RCLike 𝕜] [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (w : J → 𝕜) (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖))
    (σ : J → J) (hσ : Function.Injective σ) :
    lpCompWeightedOp p w hwb σ hσ =
      ((lpEquivLpCount 𝕜 J p).toContinuousLinearEquiv.symm :
          Lp 𝕜 p (Measure.count : Measure J) →L[𝕜] lp (fun _ : J ↦ 𝕜) p).comp
        ((weightedCompLpOp hp_top (measurable_of_countable w) (isBimeasurable_of_countable σ)
          (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)).comp
          ((lpEquivLpCount 𝕜 J p).toContinuousLinearEquiv :
            lp (fun _ : J ↦ 𝕜) p →L[𝕜] Lp 𝕜 p (Measure.count : Measure J))) := by
  ext x j
  rw [lpCompWeightedOp_apply]
  change w j * x (σ j) =
    (weightedCompLpOp hp_top (measurable_of_countable w) (isBimeasurable_of_countable σ)
      (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)
      (lpEquivLpCount 𝕜 J p x) : J → 𝕜) j
  have hae := ae_count_iff_forall.mp (weightedCompLpOp_ae_apply hp_top (measurable_of_countable w)
    (isBimeasurable_of_countable σ) (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)
    (lpEquivLpCount 𝕜 J p x))
  rw [congrFun hae j, lpEquivLpCount_apply, mul_comm]

private lemma isLiYorkeChaotic_lpCompWeightedOp_iff {𝕜 J : Type*} [RCLike 𝕜] [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (w : J → 𝕜) (hwb : BddAbove (Set.range fun j : J ↦ ‖w j‖))
    (σ : J → J) (hσ : Function.Injective σ) :
    IsLiYorkeChaotic (lpCompWeightedOp p w hwb σ hσ) ↔
      IsLiYorkeChaotic (weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top (measurable_of_countable w)
        (isBimeasurable_of_countable σ)
        (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)) := by
  rw [lpCompWeightedOp_eq_conj_weightedCompLpOp hp_top w hwb σ hσ]
  let e := (lpEquivLpCount 𝕜 J p).toContinuousLinearEquiv
  have he : (e.symm : Lp 𝕜 p (Measure.count : Measure J) →L[𝕜] lp (fun _ : J ↦ 𝕜) p).comp
      ((weightedCompLpOp hp_top (measurable_of_countable w) (isBimeasurable_of_countable σ)
        (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)).comp
        ((e.symm.symm : lp (fun _ : J ↦ 𝕜) p →L[𝕜] Lp 𝕜 p (Measure.count : Measure J)))) =
      ((lpEquivLpCount 𝕜 J p).toContinuousLinearEquiv.symm :
          Lp 𝕜 p (Measure.count : Measure J) →L[𝕜] lp (fun _ : J ↦ 𝕜) p).comp
        ((weightedCompLpOp hp_top (measurable_of_countable w) (isBimeasurable_of_countable σ)
          (lpBoundednessCondition_count_of_bddAbove hp_top hwb hσ)).comp
          ((lpEquivLpCount 𝕜 J p).toContinuousLinearEquiv :
            lp (fun _ : J ↦ 𝕜) p →L[𝕜] Lp 𝕜 p (Measure.count : Measure J))) := rfl
  rw [← he]
  exact isLiYorkeChaotic_conj_clm e.symm _

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The bounded unilateral weighted backward shift $B_w : \ell^p(\mathbb{N}, \mathbb{K}) \to_L
\ell^p(\mathbb{N}, \mathbb{K})$ defined by $(B_w x)_n = w_n x_{n+1}$. -/
noncomputable def lpUniShiftOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  lpCompWeightedOp p w hwb Nat.succ Nat.succ_injective

/-- Definitional equality for `lpUniShiftOp`. -/
theorem lpUniShiftOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    lpUniShiftOp (𝕜 := 𝕜) p w hwb = lpCompWeightedOp p w hwb Nat.succ Nat.succ_injective := by
  unfold lpUniShiftOp; rfl

/-- Coordinatewise action of `lpUniShiftOp`: $(B_w x)_n = w_n x_{n+1}$. -/
@[simp] theorem lpUniShiftOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    lpUniShiftOp p w hwb x n = w n * x (n + 1) := by
  rw [lpUniShiftOp_def, lpCompWeightedOp_apply]

/-- Iterate coordinate formula for `lpUniShiftOp`:
$((B_w^m) x)_n = \bigl(\prod_{k=0}^{m-1} w_{n+k}\bigr) x_{n+m}$. -/
theorem lpUniShiftOp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (m : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((lpUniShiftOp p w hwb ^ m) x) n = (∏ k ∈ Finset.range m, w (n + k)) * x (n + m) := by
  induction m generalizing x n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, lpUniShiftOp_apply, ih, Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range m, w (n + 1 + i) = ∏ i ∈ Finset.range m, w (n + (i + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by congr 1; omega
    rw [hprod, show n + 1 + m = n + (m + 1) by omega]; simp only [add_zero]; ring

/-- The bounded bilateral weighted backward shift $B_w : \ell^p(\mathbb{Z}, \mathbb{K}) \to_L
\ell^p(\mathbb{Z}, \mathbb{K})$ defined by $(B_w x)_n = w_n x_{n+1}$. -/
noncomputable def lpBiShiftOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  lpCompWeightedOp p w hwb (fun n : ℤ ↦ n + 1) (add_left_injective (1 : ℤ))

/-- Definitional equality for `lpBiShiftOp`. -/
theorem lpBiShiftOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    lpBiShiftOp (𝕜 := 𝕜) p w hwb =
      lpCompWeightedOp p w hwb (fun n : ℤ ↦ n + 1) (add_left_injective (1 : ℤ)) := by
  unfold lpBiShiftOp; rfl

/-- Coordinatewise action of `lpBiShiftOp`: $(B_w x)_n = w_n x_{n+1}$. -/
@[simp] theorem lpBiShiftOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (x : lp (fun _ : ℤ ↦ 𝕜) p) (n : ℤ) :
    lpBiShiftOp p w hwb x n = w n * x (n + 1) := by
  rw [lpBiShiftOp_def, lpCompWeightedOp_apply]

/-- Iterate coordinate formula for `lpBiShiftOp`:
$((B_w^m) x)_n = \bigl(\prod_{k=0}^{m-1} w_{n+k}\bigr) x_{n+m}$. -/
theorem lpBiShiftOp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ)
    (x : lp (fun _ : ℤ ↦ 𝕜) p) (n : ℤ) :
    ((lpBiShiftOp p w hwb ^ m) x) n =
      (∏ k ∈ Finset.range m, w (n + (k : ℤ))) * x (n + (m : ℤ)) := by
  induction m generalizing x n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, lpBiShiftOp_apply, ih, Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range m, w (n + 1 + (i : ℤ)) =
        ∏ i ∈ Finset.range m, w (n + ((i + 1 : ℕ) : ℤ)) :=
      Finset.prod_congr rfl fun i _ ↦ by congr 1; omega
    rw [hprod, show n + 1 + (m : ℤ) = n + ((m + 1 : ℕ) : ℤ) by omega]
    simp only [Nat.cast_zero, add_zero]; ring

/-- Action of `(lpBiShiftOp p w hwb) ^ m` on a canonical basis vector `lp.single p a 1`. -/
theorem lpBiShiftOp_pow_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    (lpBiShiftOp p w hwb ^ m) (lp.single p a (1 : 𝕜)) =
      (∏ k ∈ Finset.range m, w (a - (m : ℤ) + (k : ℤ))) •
        lp.single p (a - (m : ℤ)) (1 : 𝕜) := by
  classical
  refine lp.ext (funext fun n ↦ ?_)
  rw [lpBiShiftOp_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hn : n = a - (m : ℤ)
  · subst hn; simp
  · have hn' : n + (m : ℤ) ≠ a := by omega
    simp [hn, hn']

/-- Exact norm of `(lpBiShiftOp p w hwb ^ m) (lp.single p a 1)` as an interval product. -/
@[simp] theorem norm_lpBiShiftOp_pow_single {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    ‖(lpBiShiftOp p w hwb ^ m) (lp.single p a (1 : 𝕜))‖ =
      ∏ r ∈ Finset.Ico (a - (m : ℤ)) a, ‖w r‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1.out
  rw [lpBiShiftOp_pow_single, norm_smul, lp.norm_single hp_pos, norm_one, mul_one, norm_prod]
  have hp : ∏ k ∈ Finset.range m, w (a - (m : ℤ) + (k : ℤ)) =
      ∏ r ∈ Finset.Ico (a - (m : ℤ)) a, w r := by
    simpa only [sub_add_cancel] using prod_range_int_eq_prod_Ico_lp w (a - (m : ℤ)) m
  rw [← norm_prod, hp, norm_prod]

private lemma nnnorm_lpBiShiftOp_pow_single {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    (‖(lpBiShiftOp p w hwb ^ m) (lp.single p a (1 : 𝕜))‖₊ : ℝ≥0∞) =
      ∏ r ∈ Finset.Icc (a - (m : ℤ)) (a - 1), (‖w r‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_lpBiShiftOp_pow_single,
    int_Ico_eq_Icc_sub_one_lp, ofReal_prod_norm_eq_lp]

end LpShiftOperators

section CorLY2

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Unilateral weighted shift Li--Yorke chaos characterization on $\ell^p(\mathbb{N})$**
(`\ref{CorLY2}`): for $1 \le p < \infty$, a bounded unilateral weighted backward shift $B_w$ on
$\ell^p(\mathbb{N}, \mathbb{K})$ is Li--Yorke chaotic if and only if
$\sup\{|w_i \cdots w_j| : i \le j\} = \infty$. -/
theorem corLY2 {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (lpUniShiftOp p w hwb) ↔
      ¬ BddAbove (Set.range fun q : {q : ℕ × ℕ // q.1 ≤ q.2} ↦
        ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_top
  rw [lpUniShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℕ) hp_top, mainLY]
  constructor
  · rintro ⟨ι, _, _, B, hB_prop, _, hsup⟩ ⟨β, hβ⟩
    have hβ0 : 0 ≤ β := (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans
      (hβ ⟨⟨(0, 0), le_rfl⟩, rfl⟩)
    let C : ℝ≥0∞ := ENNReal.ofReal β
    have hC_lt : C ^ p.toReal < ⊤ := ENNReal.rpow_lt_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top
    have h_le (i : ι) (m : ℕ) :
        weightedMeasure (Measure.count : Measure ℕ) p w Nat.succ (m + 1)
            (Nat.succ^[m + 1] ⁻¹' B i) / Measure.count (B i) ≤ C ^ p.toReal := by
      have hcount_le : Measure.count (Nat.succ^[m + 1] ⁻¹' B i) ≤ Measure.count (B i) := by
        rw [← Measure.count_injective_image (Nat.succ_injective.iterate (m + 1))]
        exact measure_mono (Set.image_preimage_subset _ _)
      have hmeas_le := weightedMeasure_count_mono_prod_bound (X := ℕ) (p := p) (w := w)
        (measurable_of_countable Nat.succ) (hB_prop i).1 (C := C) (fun x _ ↦ by
          rw [enorm_wIterLp_nat_Icc, ← ofReal_prod_norm_eq_lp]
          exact ENNReal.ofReal_le_ofReal (hβ ⟨⟨(x, x + m), Nat.le_add_right x m⟩, rfl⟩))
        hr_pos.le
      refine (ENNReal.div_le_iff_le_mul (Or.inl (hB_prop i).2.1.ne')
        (Or.inl (hB_prop i).2.2.ne)).mpr ?_
      exact hmeas_le.trans (mul_le_mul_right hcount_le _)
    exact not_le_of_gt hC_lt (hsup ▸ iSup_le fun i ↦ iSup_le fun m ↦ h_le i m)
  · intro hunb
    let B : ℕ → Set ℕ := fun i ↦ ({i} : Set ℕ)
    refine ⟨ℕ, inferInstance, inferInstance, B,
      fun i ↦ ⟨measurableSet_singleton i, by simp [B], by simp [B]⟩,
      ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
        fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
    · refine tendsto_atTop_of_eventually_const (i₀ := i) fun j hj ↦ ?_
      have hempty : Nat.succ^[j + 1] ⁻¹' B i = ∅ := by
        ext x; simp only [B, Set.mem_preimage, nat_succ_iterate_lp, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; omega
      rw [hempty, weightedMeasure_apply _ _ _ _ _ MeasurableSet.empty, setLIntegral_empty]
    · refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
      have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      have hunb_rpow : ∃ (a b : ℕ), a ≤ b ∧
          c.toReal < (∏ r ∈ Finset.Icc a b, ‖w r‖) ^ p.toReal := by
        by_contra! hall
        refine hunb ⟨(max c.toReal 0) ^ (1 / p.toReal), ?_⟩
        rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        have h1 : (∏ r ∈ Finset.Icc a b, ‖w r‖) ^ p.toReal ≤ max c.toReal 0 :=
          (hall a b hab).trans (le_max_left _ _)
        have h2 := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)
          h1 (inv_nonneg.mpr hr_pos.le)
        rwa [← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
          mul_inv_cancel₀ hr_pos.ne', Real.rpow_one, ← one_div] at h2
      obtain ⟨a, b, hab, hlt⟩ := hunb_rpow
      have hmem_pre : Nat.succ^[b - a + 1] ⁻¹' B (b + 1) = ({a} : Set ℕ) := by
        ext x; simp only [B, Set.mem_preimage, nat_succ_iterate_lp, Set.mem_singleton_iff]; omega
      have hc_lt : c < weightedMeasure (Measure.count : Measure ℕ) p w Nat.succ
          ((b - a) + 1) (Nat.succ^[(b - a) + 1] ⁻¹' B (b + 1)) / Measure.count (B (b + 1)) := by
        rw [hmem_pre, weightedMeasure_apply _ _ _ _ _ (measurableSet_singleton a),
          lintegral_singleton, Measure.count_singleton, mul_one]
        simp only [B, Measure.count_singleton, div_one]
        rw [enorm_wIterLp_nat_Icc, Nat.add_sub_of_le hab, ← ofReal_prod_norm_eq_lp,
          ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hr_pos.le,
          ← ENNReal.ofReal_toReal hc.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc0 hlt)).mpr hlt
      exact hc_lt.trans_le (le_iSup_of_le (b + 1) (le_iSup_of_le (b - a) le_rfl))

/-- Extended-nonnegative supremum formulation of `corLY2`. -/
theorem corLY2_ennreal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (lpUniShiftOp p w hwb) ↔
      (⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ := by
  rw [corLY2 hp_top w hwb]
  constructor
  · intro hunb; by_contra hne
    refine hunb ⟨(⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j),
      ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)).toReal, ?_⟩
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    have hle : ENNReal.ofReal (∏ r ∈ Finset.Icc a b, ‖w r‖) ≤
        ⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞) := by
      rw [ofReal_prod_norm_eq_lp]
      exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : i ≤ j),
        ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) a b |>.trans'
          (le_iSup (fun (_ : a ≤ b) ↦ ∏ k ∈ Finset.Icc a b, (‖w k‖₊ : ℝ≥0∞)) hab)
    simpa only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)] using
      ENNReal.toReal_mono hne hle
  · rintro htop ⟨β, hβ⟩
    refine not_le_of_gt (ENNReal.ofReal_lt_top (r := max β 0))
      (htop ▸ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_)
    rw [← ofReal_prod_norm_eq_lp]
    exact ENNReal.ofReal_le_ofReal ((hβ ⟨⟨(i, j), hij⟩, rfl⟩).trans (le_max_left β 0))

end CorLY2

section CorLY3

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_lpBiShiftOp_pow_single_shift_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℤ) :
    let u : ℕ → ℝ≥0∞ := fun m ↦
      (‖(lpBiShiftOp p w hwb ^ m) (lp.single p (-k + 1) (1 : 𝕜))‖₊ : ℝ≥0∞)
    let v : ℕ → ℝ≥0∞ := fun n ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)
    (Filter.liminf u atTop = Filter.liminf v atTop ∧
      Filter.limsup u atTop = Filter.limsup v atTop) := by
  intro u v
  have huv : ∀ m : ℕ, u m = ∏ r ∈ Finset.Icc (-k + 1 - (m : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞) :=
    fun m ↦ by
      dsimp only [u]
      rw [nnnorm_lpBiShiftOp_pow_single, show (-k + 1 : ℤ) - 1 = -k by omega]
  by_cases hk : 1 ≤ k
  · have hshift : u = fun m ↦ v (m + (k - 1).toNat) := funext fun m ↦ by
      rw [huv m]; dsimp only [v]; congr 2; omega
    rw [hshift, Filter.liminf_nat_add, Filter.limsup_nat_add]; exact ⟨rfl, rfl⟩
  · have hshift : (fun n ↦ u (n + (1 - k).toNat)) = v := funext fun n ↦ by
      rw [huv]; dsimp only [v]; congr 2; omega
    have h1 := Filter.liminf_nat_add u (1 - k).toNat
    have h2 := Filter.limsup_nat_add u (1 - k).toNat
    rw [hshift] at h1 h2; exact ⟨h1.symm, h2.symm⟩

private lemma isSemiIrregularVector_lpSingle_of_liminf_eq_zero_of_pos_limsup {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℤ)
    (hinf : Filter.liminf (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop = 0)
    (hsup : 0 < Filter.limsup (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop) :
    IsSemiIrregularVector (lpBiShiftOp p w hwb) (lp.single p (-k + 1 : ℤ) (1 : 𝕜)) := by
  let ψ : lp (fun _ : ℤ ↦ 𝕜) p := lp.single p (-k + 1 : ℤ) (1 : 𝕜)
  obtain ⟨hliminf_eq, hlimsup_eq⟩ := norm_lpBiShiftOp_pow_single_shift_eq (p := p) w hwb k
  refine ⟨(mem_nullOrbitSet_iff_frequently (lpBiShiftOp p w hwb) ψ).mpr fun V hV ↦ ?_,
    fun hlim ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hlt : Filter.liminf (fun m : ℕ ↦ (‖(lpBiShiftOp p w hwb ^ m) ψ‖₊ : ℝ≥0∞)) atTop <
        ENNReal.ofReal ε := by rw [hliminf_eq, hinf]; exact ENNReal.ofReal_pos.mpr hε
    refine (Filter.frequently_lt_of_liminf_lt (h := hlt)).mono fun m hm ↦ hball ?_
    rw [Metric.mem_ball, dist_zero_right]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_
    rwa [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  · have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖(lpBiShiftOp p w hwb ^ m) ψ‖) atTop (nhds 0) := by
      simpa only [norm_zero] using hlim.norm
    have hof : Tendsto (fun m : ℕ ↦ (‖(lpBiShiftOp p w hwb ^ m) ψ‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
      simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal hnorm_lim
    have hlim_eq : Filter.limsup (fun m : ℕ ↦ (‖(lpBiShiftOp p w hwb ^ m) ψ‖₊ : ℝ≥0∞))
        atTop = 0 := hof.limsup_eq
    rw [← hlimsup_eq, hlim_eq] at hsup; exact lt_irrefl 0 hsup

private lemma tendsto_biShift_block_of_tendsto_neg_zero_lp {w : ℤ → 𝕜} (hw0 : ∀ n : ℤ, w n ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Ico (-(n : ℤ)) 0, (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0)) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Ico (k - (n : ℤ)) k, (‖w r‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
  by_cases hk : k ≤ 0
  · let c : ℝ≥0∞ := ∏ r ∈ Finset.Ico k 0, (‖w r‖₊ : ℝ≥0∞)
    have hmul : Tendsto (fun n : ℕ ↦
        (∏ r ∈ Finset.Ico (k - (n : ℤ)) k, (‖w r‖₊ : ℝ≥0∞)) * c) atTop (nhds 0) :=
      (hlim.comp (tendsto_add_atTop_nat (-k).toNat)).congr fun n ↦ by
        dsimp only [c, Function.comp_def]
        rw [prod_Ico_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk]
        rw [show -((n + (-k).toNat : ℕ) : ℤ) = k - (n : ℤ) by omega]
    exact tendsto_ennreal_of_mul_const_zero_lp hmul
      (prod_ennreal_coe_pos_lp _ fun r _ ↦ hw0 r) (prod_ennreal_coe_lt_top_lp _ _)
  · have hkpos : 0 ≤ k := by omega
    have hshift := tendsto_ennreal_mul_const_zero_lp hlim
      (prod_ennreal_coe_lt_top_lp (Finset.Ico 0 k) w)
    rw [← tendsto_add_atTop_iff_nat k.toNat]
    refine hshift.congr fun n ↦ ?_
    rw [prod_Ico_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hkpos]
    rw [show -((n : ℤ)) = k - ((n + k.toNat : ℕ) : ℤ) by omega]

private lemma exists_nonempty_of_mainLY_unb {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ι : Type} [Nonempty ι] {B : ι → Set X}
    (hB_prop : ∀ i : ι, MeasurableSet (B i) ∧ 0 < μ (B i) ∧ μ (B i) < ⊤) :
    ∃ i : ι, (B i).Nonempty := by
  let i₀ := Classical.arbitrary ι
  refine ⟨i₀, ?_⟩
  by_contra hne
  have h0 : B i₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  exact (hB_prop i₀).2.1.ne' (h0 ▸ measure_empty)

private lemma tendsto_Ico_of_weightedMeasure_tendsto {w : ℤ → 𝕜} {p : ℝ≥0∞} (hr_pos : 0 < p.toReal)
    {B : Set ℤ} (hB : MeasurableSet B) {n : ℕ → ℕ} {k : ℤ} (hkB : k ∈ B)
    (hA : Tendsto (fun j : ℕ ↦ weightedMeasure (Measure.count : Measure ℤ) p w
      (fun x : ℤ ↦ x + 1) (n j) ((fun x : ℤ ↦ x + 1)^[n j] ⁻¹' B)) atTop (nhds 0)) :
    Tendsto (fun j : ℕ ↦ ∏ r ∈ Finset.Ico (k - (n j : ℤ)) k, (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0) := by
  rw [← tendsto_ennreal_rpow_zero_iff hr_pos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ ↦ bot_le) fun j ↦ ?_
  rw [← weightedMeasure_count_int_singleton w p (n j) k,
    weightedMeasure_apply _ _ _ _ _ ((measurable_of_countable (fun x : ℤ ↦ x + 1)).iterate (n j)
      (measurableSet_singleton k)),
    weightedMeasure_apply _ _ _ _ _ ((measurable_of_countable (fun x : ℤ ↦ x + 1)).iterate (n j)
      hB)]
  exact lintegral_mono_set (Set.preimage_mono (Set.singleton_subset_iff.mpr hkB))

/-- **Bilateral weighted shift Li--Yorke chaos characterization on $\ell^p(\mathbb{Z})$ (nonzero
weights)** (`\ref{CorLY3}`): for $1 \le p < \infty$ and a bounded sequence of nonzero weights
$w : \mathbb{Z} \to \mathbb{K}$, the bilateral weighted backward shift $B_w$ on
$\ell^p(\mathbb{Z}, \mathbb{K})$ is Li--Yorke chaotic if and only if
$\liminf_{n \to \infty} |w_{-n} \cdots w_{-1}| = 0$ and
$\sup\{|w_i \cdots w_j| : i \le j\} = \infty$. -/
theorem corLY3 {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (hw0 : ∀ n : ℤ, w n ≠ 0) :
    IsLiYorkeChaotic (lpBiShiftOp p w hwb) ↔
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
        ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
          ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_top
  let aNeg : ℕ → ℝ≥0∞ := fun n ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)
  constructor
  · intro hLY
    rw [lpBiShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℤ) hp_top, mainLY] at hLY
    obtain ⟨ι, _, _, B, hB_prop, ⟨n, hn_mono, _, hA⟩, hsup⟩ := hLY
    obtain ⟨i₀, hi₀⟩ := exists_nonempty_of_mainLY_unb hB_prop
    obtain ⟨k, hkB⟩ := hi₀
    have hlim_k := tendsto_Ico_of_weightedMeasure_tendsto hr_pos (hB_prop i₀).1 hkB (hA i₀)
    have ha_inf : Filter.liminf aNeg atTop = 0 := by
      by_cases hk : k ≤ 0
      · have hm : Tendsto (fun j : ℕ ↦ n j + (-k).toNat) atTop atTop :=
          Filter.tendsto_atTop.mpr fun N ↦
            (hn_mono.tendsto_atTop.eventually_ge_atTop N).mono fun _ hj ↦
              hj.trans (Nat.le_add_right _ _)
        refine liminf_ennreal_eq_zero_of_subseq_lp hm ?_
        exact (tendsto_ennreal_mul_const_zero_lp hlim_k
          (prod_ennreal_coe_lt_top_lp (Finset.Ico k 0) w)).congr fun j ↦ by
          dsimp only [aNeg]; rw [prod_Ico_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk]
          congr 2; omega
      · have hk0 : 0 ≤ k := by omega
        obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
          (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop k.toNat))
        have hshift : Tendsto (fun j : ℕ ↦ aNeg (n (j + J) - k.toNat)) atTop (nhds 0) := by
          refine tendsto_ennreal_of_mul_const_zero_lp
            (c := ∏ r ∈ Finset.Ico 0 k, (‖w r‖₊ : ℝ≥0∞))
            ((hlim_k.comp (tendsto_add_atTop_nat J)).congr fun j ↦ ?_)
            (prod_ennreal_coe_pos_lp _ fun r _ ↦ hw0 r) (prod_ennreal_coe_lt_top_lp _ _)
          have hnj := hJ (j + J) (Nat.le_add_left J j)
          dsimp only [aNeg, Function.comp_def]
          rw [prod_Ico_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk0]; congr 2; omega
        have hm : Tendsto (fun j : ℕ ↦ n (j + J) - k.toNat) atTop atTop :=
          Filter.tendsto_atTop.mpr fun N ↦
            ((hn_mono.tendsto_atTop.comp (tendsto_add_atTop_nat J)).eventually_ge_atTop
              (N + k.toNat)).mono fun _ hj ↦ by dsimp only [Function.comp_def] at hj; omega
        exact liminf_ennreal_eq_zero_of_subseq_lp hm hshift
    refine ⟨ha_inf, fun ⟨β, hβ⟩ ↦ ?_⟩
    have hβ0 : 0 ≤ β := (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans
      (hβ ⟨⟨(0, 0), le_rfl⟩, rfl⟩)
    let C : ℝ≥0∞ := ENNReal.ofReal β
    have hC_lt : C ^ p.toReal < ⊤ := ENNReal.rpow_lt_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top
    have h_le (i : ι) (m : ℕ) :
        weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) (m + 1)
            ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) / Measure.count (B i) ≤ C ^ p.toReal := by
      have hcount_le : Measure.count ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) ≤
          Measure.count (B i) := by
        rw [← Measure.count_injective_image
          ((Equiv.addRight (1 : ℤ)).injective.iterate (m + 1))]
        exact measure_mono (Set.image_preimage_subset _ _)
      have hmeas_le := weightedMeasure_count_mono_prod_bound (X := ℤ) (p := p) (w := w)
        (measurable_of_countable (fun x : ℤ ↦ x + 1)) (hB_prop i).1 (C := C) (fun x _ ↦ by
          rw [enorm_wIterLp_int_Icc, ← ofReal_prod_norm_eq_lp]
          exact ENNReal.ofReal_le_ofReal (hβ ⟨⟨(x, x + (m : ℤ)), by omega⟩, rfl⟩)) hr_pos.le
      refine (ENNReal.div_le_iff_le_mul (Or.inl (hB_prop i).2.1.ne')
        (Or.inl (hB_prop i).2.2.ne)).mpr ?_
      exact hmeas_le.trans (mul_le_mul_right hcount_le _)
    exact not_le_of_gt hC_lt (hsup ▸ iSup_le fun i ↦ iSup_le fun m ↦ h_le i m)
  · rintro ⟨ha_inf, hunb⟩
    by_cases hsup : 0 < Filter.limsup aNeg atTop
    · have ha_inf' : Filter.liminf
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
        simpa only [aNeg, int_Ico_eq_Icc_sub_one_lp, zero_sub] using ha_inf
      have hsup' : 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), (‖w r‖₊ : ℝ≥0∞)) atTop := by
        simpa only [aNeg, int_Ico_eq_Icc_sub_one_lp, zero_sub] using hsup
      have := uncountable_of_rcLike 𝕜
      exact (isSemiIrregularVector_lpSingle_of_liminf_eq_zero_of_pos_limsup (p := p) w hwb 1
        ha_inf' hsup').isLiYorkeChaotic
    · push Not at hsup
      have hlim : Tendsto aNeg atTop (nhds 0) := ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
        (Filter.eventually_lt_of_limsup_lt (hsup.trans_lt hε)).mono fun _ h ↦ h.le
      rw [lpBiShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℤ) hp_top, mainLY]
      let B : ℤ → Set ℤ := fun i ↦ ({i} : Set ℤ)
      refine ⟨ℤ, inferInstance, inferInstance, B,
        fun i ↦ ⟨measurableSet_singleton i, by simp [B], by simp [B]⟩,
        ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
          fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
      · simp_rw [B, weightedMeasure_count_int_singleton, tendsto_ennreal_rpow_zero_iff hr_pos]
        exact (tendsto_biShift_block_of_tendsto_neg_zero_lp hw0 hlim i).comp
          (tendsto_add_atTop_nat 1)
      · refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
        have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
        have hunb_rpow : ∃ (a b : ℤ), a ≤ b ∧
            c.toReal < (∏ r ∈ Finset.Icc a b, ‖w r‖) ^ p.toReal := by
          by_contra! hall
          refine hunb ⟨(max c.toReal 0) ^ (1 / p.toReal), ?_⟩
          rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
          have h1 : (∏ r ∈ Finset.Icc a b, ‖w r‖) ^ p.toReal ≤ max c.toReal 0 :=
            (hall a b hab).trans (le_max_left _ _)
          have h2 := Real.rpow_le_rpow
            (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)
            h1 (inv_nonneg.mpr hr_pos.le)
          rwa [← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
            mul_inv_cancel₀ hr_pos.ne', Real.rpow_one, ← one_div] at h2
        obtain ⟨a, b, hab, hlt⟩ := hunb_rpow
        let m : ℕ := (b - a).toNat
        have hba : a + (m : ℤ) = b := by dsimp only [m]; omega
        have hpre : (fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B (b + 1) = ({a} : Set ℤ) := by
          ext x; simp only [B, Set.mem_preimage, int_add_one_iterate_lp, Set.mem_singleton_iff]
          omega
        have hc_lt : c < weightedMeasure (Measure.count : Measure ℤ) p w
            (fun x : ℤ ↦ x + 1) (m + 1) ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B (b + 1)) /
            Measure.count (B (b + 1)) := by
          rw [hpre, weightedMeasure_apply _ _ _ _ _ (measurableSet_singleton a),
            lintegral_singleton, Measure.count_singleton, mul_one]
          simp only [B, Measure.count_singleton, div_one]
          rw [enorm_wIterLp_int_Icc, hba, ← ofReal_prod_norm_eq_lp,
            ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hr_pos.le,
            ← ENNReal.ofReal_toReal hc.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc0 hlt)).mpr hlt
        exact hc_lt.trans_le (le_iSup_of_le (b + 1) (le_iSup_of_le m le_rfl))

/-- Real-valued `liminf` formulation of `corLY3`. -/
theorem corLY3_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (hw0 : ∀ n : ℤ, w n ≠ 0) :
    IsLiYorkeChaotic (lpBiShiftOp p w hwb) ↔
      ((∃ M : ℝ, ∃ᶠ n : ℕ in atTop, ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖ ≤ M) ∧
        Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖) atTop = 0) ∧
        ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
          ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) := by
  rw [corLY3 hp_top w hwb hw0]; refine and_congr_left fun _ ↦ ?_
  have hnonneg : ∀ n : ℕ, 0 ≤ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖ := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [← ennreal_liminf_eq_zero_iff_real_liminf hnonneg]; simp_rw [ofReal_prod_norm_eq_lp]

end CorLY3

section RemarkLY3

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma prod_Icc_le_betaNeg_lp {w : ℤ → 𝕜} {i j : ℤ} (hij : i ≤ j) (hj : j ≤ -1) :
    (∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤ betaNeg w := by
  rw [betaNeg_def]
  exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : i ≤ j) (_ : j ≤ -1),
    ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
      (le_iSup₂ (f := fun (_ : i ≤ j) (_ : j ≤ -1) ↦
        ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hij hj)

private lemma prod_Icc_le_betaPos_lp {w : ℤ → 𝕜} {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) :
    (∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤ betaPos w := by
  rw [betaPos_def]
  exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : 0 ≤ i) (_ : i ≤ j),
    ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
      (le_iSup₂ (f := fun (_ : 0 ≤ i) (_ : i ≤ j) ↦
        ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hi hij)

private lemma beta_le_max_betaNeg_betaPos_lp (w : ℤ → 𝕜) :
    (⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤
      max (betaNeg w) (max (betaPos w) (betaNeg w * betaPos w)) := by
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  by_cases hi : 0 ≤ i
  · exact (prod_Icc_le_betaPos_lp hi hij).trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases hj : j ≤ -1
    · exact (prod_Icc_le_betaNeg_lp hij hj).trans (le_max_left _ _)
    · have hi1 : i ≤ -1 := by omega
      have hj0 : 0 ≤ j := by omega
      rw [← prod_Icc_int_split_lp (fun k ↦ (‖w k‖₊ : ℝ≥0∞)) hi1 (by omega : (-1 : ℤ) ≤ j),
        show (-1 + 1 : ℤ) = 0 by omega]
      exact (mul_le_mul' (prod_Icc_le_betaNeg_lp hi1 le_rfl)
        (prod_Icc_le_betaPos_lp le_rfl hj0)).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma subset_iSup_tail_lt_top_of_betaPos_lt_top_lp {w : ℤ → 𝕜}
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (hbpos : betaPos w < ⊤) (t : ℤ) :
    (⨆ (i : ℤ) (j : ℤ) (_ : t < i) (_ : i ≤ j), ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞)) < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := hwb
  let M : ℝ≥0∞ := ENNReal.ofReal (max M₀ 1)
  have hwM : ∀ r : ℤ, (‖w r‖₊ : ℝ≥0∞) ≤ M := fun r ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal ((hM₀ ⟨r, rfl⟩).trans (le_max_left M₀ 1))
  have h1 : (1 : ℝ≥0∞) ≤ M := by
    dsimp only [M]; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right M₀ 1)
  have hbound : (⨆ (i : ℤ) (j : ℤ) (_ : t < i) (_ : i ≤ j),
      ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞)) ≤ M ^ (-t).toNat * max 1 (betaPos w) := by
    refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hti ↦ iSup_le fun hij ↦ ?_
    have hsplit : ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞) =
        (∏ r ∈ Finset.Icc i (min j (-1)), (‖w r‖₊ : ℝ≥0∞)) *
          (∏ r ∈ Finset.Icc (max i 0) j, (‖w r‖₊ : ℝ≥0∞)) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        simp only [Finset.mem_Icc] at hx₁ hx₂; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit]
    have hleft : (∏ r ∈ Finset.Icc i (min j (-1)), (‖w r‖₊ : ℝ≥0∞)) ≤ M ^ (-t).toNat := by
      calc ∏ r ∈ Finset.Icc i (min j (-1)), (‖w r‖₊ : ℝ≥0∞)
          ≤ ∏ _r ∈ Finset.Icc i (min j (-1)), M := Finset.prod_le_prod fun r _ ↦ hwM r
        _ = M ^ (Finset.Icc i (min j (-1))).card := Finset.prod_const _
        _ ≤ M ^ (-t).toNat := pow_le_pow_right₀ h1 (by rw [Int.card_Icc]; omega)
    have hright : (∏ r ∈ Finset.Icc (max i 0) j, (‖w r‖₊ : ℝ≥0∞)) ≤ max 1 (betaPos w) := by
      by_cases hmj : max i 0 ≤ j
      · exact (prod_Icc_le_betaPos_lp (le_max_right i 0) hmj).trans (le_max_right _ _)
      · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]; exact le_max_left _ _
    exact mul_le_mul' hleft hright
  exact hbound.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (max_lt ENNReal.one_lt_top hbpos))

private lemma tendsto_biShift_tail_from_k_lp {w : ℤ → 𝕜} (k : ℤ)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0)) (i : ℤ) (hi : -k < i) :
    Tendsto (fun n : ℕ ↦
      ∏ r ∈ Finset.Icc (i - (n : ℤ)) (i - 1), (‖w r‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
  let c : ℝ≥0∞ := ∏ r ∈ Finset.Icc (-k + 1) (i - 1), (‖w r‖₊ : ℝ≥0∞)
  let offset : ℕ := if 1 ≤ k then k.toNat else 1
  let N₀ : ℕ := (i + (offset : ℤ)).toNat
  have hmul : Tendsto (fun n : ℕ ↦
      (∏ r ∈ Finset.Icc (-((n + offset : ℕ) : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) * c) atTop (nhds 0) :=
    tendsto_ennreal_mul_const_zero_lp (hlim.comp (tendsto_add_atTop_nat offset))
      (prod_ennreal_coe_lt_top_lp _ _)
  rw [← tendsto_add_atTop_iff_nat N₀]; refine hmul.congr fun n ↦ ?_
  have hle : -((n + offset : ℕ) : ℤ) ≤ -k := by dsimp only [offset]; split_ifs <;> omega
  have hleft_eq : -((n + offset : ℕ) : ℤ) = i - ((n + N₀ : ℕ) : ℤ) := by
    dsimp only [N₀, offset]; split_ifs <;> omega
  dsimp only [c, Function.comp_def]
  rw [prod_Icc_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) hle (by omega), hleft_eq]

private lemma iSup_Icc_eq_top_of_mainLY_unb {w : ℤ → 𝕜} {p : ℝ≥0∞} (hr_pos : 0 < p.toReal)
    {ι : Type} {B : ι → Set ℤ} (hB_prop : ∀ i : ι, MeasurableSet (B i) ∧
      0 < Measure.count (B i) ∧ Measure.count (B i) < ⊤)
    (hsup : ⨆ (i : ι) (n : ℕ), weightedMeasure (Measure.count : Measure ℤ) p w
      (fun x : ℤ ↦ x + 1) (n + 1) ((fun x : ℤ ↦ x + 1)^[n + 1] ⁻¹' B i) /
      Measure.count (B i) = ⊤) :
    (⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ := by
  by_contra hne
  let β : ℝ≥0∞ := ⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)
  have hβ_lt : β ^ p.toReal < ⊤ := ENNReal.rpow_lt_top_of_nonneg hr_pos.le hne
  have h_le (i : ι) (m : ℕ) :
      weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) (m + 1)
          ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) / Measure.count (B i) ≤ β ^ p.toReal := by
    have hcount_le : Measure.count ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) ≤
        Measure.count (B i) := by
      rw [← Measure.count_injective_image ((Equiv.addRight (1 : ℤ)).injective.iterate (m + 1))]
      exact measure_mono (Set.image_preimage_subset _ _)
    have hmeas_le := weightedMeasure_count_mono_prod_bound (X := ℤ) (p := p) (w := w)
      (measurable_of_countable (fun x : ℤ ↦ x + 1)) (hB_prop i).1 (C := β) (fun x _ ↦ by
        rw [enorm_wIterLp_int_Icc]
        exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : i ≤ j),
          ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) x (x + (m : ℤ)) |>.trans'
            (le_iSup (fun (_ : x ≤ x + (m : ℤ)) ↦
              ∏ k ∈ Finset.Icc x (x + (m : ℤ)), (‖w k‖₊ : ℝ≥0∞)) (by omega))) hr_pos.le
    refine (ENNReal.div_le_iff_le_mul (Or.inl (hB_prop i).2.1.ne')
      (Or.inl (hB_prop i).2.2.ne)).mpr ?_
    exact hmeas_le.trans (mul_le_mul_right hcount_le _)
  exact not_le_of_gt hβ_lt (hsup ▸ iSup_le fun i ↦ iSup_le fun m ↦ h_le i m)

/-- **Full characterization of Li--Yorke chaos on $\ell^p(\mathbb{Z})$** (`\ref{RemarkLY3}`):
for $1 \le p < \infty$, without assuming nonvanishing weights, $B_w$ is Li--Yorke chaotic if and
only if either (I) $\beta^+ = \infty$ and $\liminf_{n \to \infty} |w_{-n} \cdots w_{-k}| = 0$ for
some $k \in \mathbb{Z}$, or (II) $\beta^+ < \infty$, $\beta^- = \infty$, and
$\liminf_{n \to \infty} |w_{-n} \cdots w_{-k}| = 0$ for all $k \ge 1$. -/
theorem remarkLY3 {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (lpBiShiftOp p w hwb) ↔
      (betaPos w = ⊤ ∧ ∃ k : ℤ, Filter.liminf
        (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) atTop = 0) ∨
      (betaPos w < ⊤ ∧ betaNeg w = ⊤ ∧ ∀ k : ℕ, 1 ≤ k → Filter.liminf
        (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞)) atTop = 0) := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_top
  constructor
  · intro hLY
    rw [lpBiShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℤ) hp_top, mainLY] at hLY
    obtain ⟨ι, hne, _, B, hB_prop, ⟨n, hn_mono, _, hA⟩, hsup⟩ := hLY
    let Ball : Set ℤ := ⋃ i : ι, B i
    have hNotes1 : ∀ ℓ ∈ Ball, Filter.liminf
        (fun m : ℕ ↦ ∏ r ∈ Finset.Icc (-(m : ℤ)) (-1 + ℓ), (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
      rintro ℓ hℓ; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hℓ
      have hlim_ℓ : Tendsto (fun j : ℕ ↦
          ∏ r ∈ Finset.Icc (ℓ - (n j : ℤ)) (-1 + ℓ), (‖w r‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
        simpa only [int_Ico_eq_Icc_sub_one_lp, show ℓ - 1 = -1 + ℓ by omega] using
          tendsto_Ico_of_weightedMeasure_tendsto hr_pos (hB_prop i).1 hi (hA i)
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop ℓ.toNat))
      let mSeq : ℕ → ℕ := fun j ↦ ((n (j + J) : ℤ) - ℓ).toNat
      have hmSeq : Tendsto mSeq atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun N ↦
          (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (N + ℓ.toNat))).mono
            fun j hj ↦ ?_
        have hmono := hn_mono.monotone (Nat.le_add_right j J)
        change N ≤ ((n (j + J) : ℤ) - ℓ).toNat; omega
      refine liminf_ennreal_eq_zero_of_subseq_lp hmSeq
        ((hlim_ℓ.comp (tendsto_add_atTop_nat J)).congr fun j ↦ ?_)
      have hnj := hJ (j + J) (Nat.le_add_left J j)
      dsimp only [mSeq, Function.comp_def]; congr 2; omega
    have hbeta := iSup_Icc_eq_top_of_mainLY_unb hr_pos hB_prop hsup
    obtain ⟨i_ne, ℓ₀, hℓ₀⟩ := exists_nonempty_of_mainLY_unb hB_prop
    have hBall_ne : Ball.Nonempty := ⟨ℓ₀, Set.mem_iUnion.mpr ⟨i_ne, hℓ₀⟩⟩
    by_cases hbpos : betaPos w = ⊤
    · refine Or.inl ⟨hbpos, 1 - ℓ₀, ?_⟩
      simpa only [show -(1 - ℓ₀ : ℤ) = -1 + ℓ₀ by omega] using
        hNotes1 ℓ₀ (Set.mem_iUnion.mpr ⟨i_ne, hℓ₀⟩)
    · have hbpos_lt : betaPos w < ⊤ := lt_top_iff_ne_top.mpr hbpos
      have hbneg : betaNeg w = ⊤ := by
        by_contra hbneg_ne; have hbneg_lt : betaNeg w < ⊤ := lt_top_iff_ne_top.mpr hbneg_ne
        have hlt_max : max (betaNeg w) (max (betaPos w) (betaNeg w * betaPos w)) < ⊤ :=
          max_lt hbneg_lt (max_lt hbpos_lt (ENNReal.mul_lt_top hbneg_lt hbpos_lt))
        exact not_le_of_gt hlt_max (hbeta ▸ beta_le_max_betaNeg_betaPos_lp w)
      refine Or.inr ⟨hbpos_lt, hbneg, fun k _ ↦ ?_⟩
      by_cases hbdd : BddBelow Ball
      · obtain ⟨b₀, hb₀⟩ := hbdd
        obtain ⟨m, hmB, hm_min⟩ := Int.exists_least_of_bdd ⟨b₀, fun z hz ↦ hb₀ hz⟩ hBall_ne
        have hNotes3 : ∀ t : ℤ, t < m → w t ≠ 0 := fun t htm hwt ↦ by
          let C := ⨆ (i : ℤ) (j : ℤ) (_ : t < i) (_ : i ≤ j),
            ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞)
          have hC_lt : C ^ p.toReal < ⊤ := ENNReal.rpow_lt_top_of_nonneg hr_pos.le
            (subset_iSup_tail_lt_top_of_betaPos_lt_top_lp hwb hbpos_lt t).ne
          have h_le (i : ι) (q : ℕ) :
              weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) (q + 1)
                  ((fun x : ℤ ↦ x + 1)^[q + 1] ⁻¹' B i) / Measure.count (B i) ≤
                C ^ p.toReal := by
            have hcount_le : Measure.count ((fun x : ℤ ↦ x + 1)^[q + 1] ⁻¹' B i) ≤
                Measure.count (B i) := by
              rw [← Measure.count_injective_image
                ((Equiv.addRight (1 : ℤ)).injective.iterate (q + 1))]
              exact measure_mono (Set.image_preimage_subset _ _)
            have hmeas_le := weightedMeasure_count_mono_prod_bound (X := ℤ) (p := p) (w := w)
              (measurable_of_countable (fun x : ℤ ↦ x + 1)) (hB_prop i).1 (C := C)
              (fun x hx ↦ by
                have hmk : m ≤ x + ((q + 1 : ℕ) : ℤ) := hm_min _ (Set.mem_iUnion.mpr ⟨i, by
                  simpa only [Set.mem_preimage, int_add_one_iterate_lp] using hx⟩)
                rw [enorm_wIterLp_int_Icc]
                by_cases hxt : x ≤ t
                · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hxt, by omega⟩) (by simp [hwt])]
                  exact bot_le
                · exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : t < i) (_ : i ≤ j),
                    ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞)) x (x + (q : ℤ)) |>.trans'
                      (le_iSup₂ (f := fun (_ : t < x) (_ : x ≤ x + (q : ℤ)) ↦
                        ∏ r ∈ Finset.Icc x (x + (q : ℤ)), (‖w r‖₊ : ℝ≥0∞))
                        (by omega) (by omega))) hr_pos.le
            refine (ENNReal.div_le_iff_le_mul (Or.inl (hB_prop i).2.1.ne')
              (Or.inl (hB_prop i).2.2.ne)).mpr ?_
            exact hmeas_le.trans (mul_le_mul_right hcount_le _)
          exact not_le_of_gt hC_lt (hsup ▸ iSup_le fun i ↦ iSup_le fun q ↦ h_le i q)
        have hlim_m := hNotes1 m hmB
        by_cases hmk : -1 + m ≤ -(k : ℤ)
        · have hmul := liminf_ennreal_mul_const_zero_lp hlim_m
            (prod_ennreal_coe_lt_top_lp (Finset.Icc m (-(k : ℤ))) w)
          refine (Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨(1 - m).toNat, fun n hn ↦ by
            have hsplit := prod_Icc_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
              (m := -1 + m) (b := -(k : ℤ)) (by omega) hmk
            rw [show (-1 + m + 1 : ℤ) = m by omega] at hsplit
            exact hsplit.symm⟩)).trans hmul
        · have hkm : -(k : ℤ) < -1 + m := by omega
          let c : ℝ≥0∞ := ∏ r ∈ Finset.Icc (-(k : ℤ) + 1) (-1 + m), (‖w r‖₊ : ℝ≥0∞)
          have hmul : Filter.liminf (fun n : ℕ ↦
              (∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞)) * c) atTop = 0 := by
            refine (Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)).trans
              hlim_m
            dsimp only [c]
            exact prod_Icc_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
              (m := -(k : ℤ)) (b := -1 + m) (by omega) hkm.le
          exact liminf_ennreal_of_mul_const_zero_lp hmul
            (prod_ennreal_coe_pos_lp _ fun r hr ↦
              hNotes3 r (by have := (Finset.mem_Icc.mp hr).2; omega))
            (prod_ennreal_coe_lt_top_lp _ _)
      · rw [not_bddBelow_iff] at hbdd
        obtain ⟨ℓ, hℓB, hℓ_lt⟩ := hbdd (-(k : ℤ) + 1)
        have hmul := liminf_ennreal_mul_const_zero_lp (hNotes1 ℓ hℓB)
          (prod_ennreal_coe_lt_top_lp (Finset.Icc ℓ (-(k : ℤ))) w)
        refine (Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨(1 - ℓ).toNat, fun n hn ↦ by
          have hsplit := prod_Icc_int_split_lp (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
            (m := -1 + ℓ) (b := -(k : ℤ)) (by omega) (by omega)
          rw [show (-1 + ℓ + 1 : ℤ) = ℓ by omega] at hsplit
          exact hsplit.symm⟩)).trans hmul
  · rintro (⟨hbpos, k, hinf⟩ | ⟨_, hbneg, hall⟩)
    · by_cases hsup : 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) atTop
      · have := uncountable_of_rcLike 𝕜
        exact (isSemiIrregularVector_lpSingle_of_liminf_eq_zero_of_pos_limsup (p := p) w hwb k
          hinf hsup).isLiYorkeChaotic
      · push Not at hsup
        have hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
            atTop (nhds 0) := ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
          (Filter.eventually_lt_of_limsup_lt (hsup.trans_lt hε)).mono fun _ h ↦ h.le
        rw [lpBiShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℤ) hp_top, mainLY]
        let ι : Type := {i : ℤ // -k < i}
        let B : ι → Set ℤ := fun i ↦ ({i.1} : Set ℤ)
        have hι_ne : Nonempty ι := ⟨⟨-k + 1, by omega⟩⟩
        refine ⟨ι, hι_ne, inferInstance, B,
          fun i ↦ ⟨measurableSet_singleton i.1, by simp [B], by simp [B]⟩,
          ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
            fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
        · simp_rw [B, weightedMeasure_count_int_singleton, tendsto_ennreal_rpow_zero_iff hr_pos,
            int_Ico_eq_Icc_sub_one_lp]
          exact (tendsto_biShift_tail_from_k_lp k hlim i.1 i.2).comp (tendsto_add_atTop_nat 1)
        · by_contra hne
          let C := ⨆ (i : ι) (m : ℕ), weightedMeasure (Measure.count : Measure ℤ) p w
            (fun x : ℤ ↦ x + 1) (m + 1) ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) /
            Measure.count (B i)
          have hC_lt : C < ⊤ := lt_top_iff_ne_top.mpr hne
          obtain ⟨M₀, hM₀⟩ := hwb
          let M : ℝ≥0∞ := ENNReal.ofReal (max M₀ 1)
          have hM1 : (1 : ℝ≥0∞) ≤ M := by
            dsimp only [M]; rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_max_right M₀ 1)
          have hwM (r : ℤ) : (‖w r‖₊ : ℝ≥0∞) ≤ M := by
            rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            exact ENNReal.ofReal_le_ofReal ((hM₀ ⟨r, rfl⟩).trans (le_max_left M₀ 1))
          have hbound : betaPos w ≤ max (C ^ (1 / p.toReal)) (M ^ (-k).toNat) := by
            rw [betaPos_def]; refine iSup_le fun i₀ ↦ iSup_le fun j₀ ↦ iSup_le fun hi₀ ↦
              iSup_le fun hij ↦ ?_
            by_cases hj : -k < j₀ + 1
            · let i : ι := ⟨j₀ + 1, hj⟩; let m : ℕ := (j₀ - i₀).toNat
              have hdiv_le : (∏ r ∈ Finset.Ico (i.1 - ((m + 1 : ℕ) : ℤ)) i.1,
                  (‖w r‖₊ : ℝ≥0∞)) ^ p.toReal ≤ C :=
                (le_iSup₂ (f := fun (i : ι) (m : ℕ) ↦
                  weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) (m + 1)
                    ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) / Measure.count (B i)) i m).trans_eq'
                  (by simp only [B, weightedMeasure_count_int_singleton, Measure.count_singleton,
                    div_one])
              have hpow_le := ENNReal.rpow_le_rpow hdiv_le (inv_nonneg.mpr hr_pos.le)
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one,
                ← one_div] at hpow_le
              refine le_trans (le_of_eq ?_) (hpow_le.trans (le_max_left _ _))
              rw [int_Ico_eq_Icc_sub_one_lp]; congr 2 <;> [dsimp only [i, m]; dsimp only [i]] <;>
                omega
            · calc ∏ r ∈ Finset.Icc i₀ j₀, (‖w r‖₊ : ℝ≥0∞)
                  ≤ ∏ _r ∈ Finset.Icc i₀ j₀, M := Finset.prod_le_prod fun r _ ↦ hwM r
                _ = M ^ (Finset.Icc i₀ j₀).card := Finset.prod_const _
                _ ≤ M ^ (-k).toNat := pow_le_pow_right₀ hM1 (by rw [Int.card_Icc]; omega)
                _ ≤ max (C ^ (1 / p.toReal)) (M ^ (-k).toNat) := le_max_right _ _
          have hmax_lt : max (C ^ (1 / p.toReal)) (M ^ (-k).toNat) < ⊤ :=
            max_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr_pos.le) hne)
              (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
          exact not_le_of_gt hmax_lt (hbpos ▸ hbound)
    · by_cases hsup : ∃ k : ℕ, 1 ≤ k ∧ 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞)) atTop
      · obtain ⟨k, hk1, hk_sup⟩ := hsup
        have := uncountable_of_rcLike 𝕜
        exact (isSemiIrregularVector_lpSingle_of_liminf_eq_zero_of_pos_limsup (p := p) w hwb
          (k : ℤ) (hall k hk1) hk_sup).isLiYorkeChaotic
      · push Not at hsup
        have hall_lim : ∀ k : ℕ, 1 ≤ k →
            Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞))
              atTop (nhds 0) := fun k hk1 ↦
          ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
            (Filter.eventually_lt_of_limsup_lt ((hsup k hk1).trans_lt hε)).mono fun _ h ↦ h.le
        rw [lpBiShiftOp_def, isLiYorkeChaotic_lpCompWeightedOp_iff (J := ℤ) hp_top, mainLY]
        let ι : Type := {i : ℤ // i ≤ 0}
        let B : ι → Set ℤ := fun i ↦ ({i.1} : Set ℤ)
        have hι_ne : Nonempty ι := ⟨⟨0, le_rfl⟩⟩
        refine ⟨ι, hι_ne, inferInstance, B,
          fun i ↦ ⟨measurableSet_singleton i.1, by simp [B], by simp [B]⟩,
          ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
            fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
        · simp_rw [B, weightedMeasure_count_int_singleton, tendsto_ennreal_rpow_zero_iff hr_pos,
            int_Ico_eq_Icc_sub_one_lp]
          have h1 : 1 ≤ (-i.1 + 1).toNat := by have := i.2; omega
          refine ((hall_lim (-i.1 + 1).toNat h1).comp
            (tendsto_add_atTop_nat (1 + (-i.1).toNat))).congr fun j ↦ ?_
          dsimp only [Function.comp_def]; have := i.2; congr 2 <;> omega
        · by_contra hne
          let C := ⨆ (i : ι) (m : ℕ), weightedMeasure (Measure.count : Measure ℤ) p w
            (fun x : ℤ ↦ x + 1) (m + 1) ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) /
            Measure.count (B i)
          have hbound : betaNeg w ≤ C ^ (1 / p.toReal) := by
            rw [betaNeg_def]; refine iSup_le fun i₀ ↦ iSup_le fun j₀ ↦ iSup_le fun hij ↦
              iSup_le fun hj ↦ ?_
            let i : ι := ⟨j₀ + 1, by omega⟩; let m : ℕ := (j₀ - i₀).toNat
            have hdiv_le : (∏ r ∈ Finset.Ico (i.1 - ((m + 1 : ℕ) : ℤ)) i.1,
                (‖w r‖₊ : ℝ≥0∞)) ^ p.toReal ≤ C :=
              (le_iSup₂ (f := fun (i : ι) (m : ℕ) ↦
                weightedMeasure (Measure.count : Measure ℤ) p w (fun x : ℤ ↦ x + 1) (m + 1)
                  ((fun x : ℤ ↦ x + 1)^[m + 1] ⁻¹' B i) / Measure.count (B i)) i m).trans_eq'
                (by simp only [B, weightedMeasure_count_int_singleton, Measure.count_singleton,
                  div_one])
            have hpow_le := ENNReal.rpow_le_rpow hdiv_le (inv_nonneg.mpr hr_pos.le)
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one,
              ← one_div] at hpow_le
            refine le_trans (le_of_eq ?_) hpow_le
            rw [int_Ico_eq_Icc_sub_one_lp]; congr 2 <;> [dsimp only [i, m]; dsimp only [i]] <;>
              omega
          have hC_lt : C ^ (1 / p.toReal) < ⊤ :=
            ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr_pos.le) hne
          exact not_le_of_gt hC_lt (hbneg ▸ hbound)

end RemarkLY3

section LpShiftWitnesses

private lemma bddAbove_const_norm_lp {ι : Type*} (c : ℝ) :
    BddAbove (Set.range fun _ : ι ↦ ‖c‖) := ⟨‖c‖, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- Positive unilateral witness: $w_n = 2$ yields a Li--Yorke chaotic unilateral shift on
$\ell^p(\mathbb{N}, \mathbb{R})$ for every $1 \le p < \infty$. -/
theorem exists_isLiYorkeChaotic_lpUniShiftOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ (w : ℕ → ℝ) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      IsLiYorkeChaotic (lpUniShiftOp p w hwb) := by
  refine ⟨fun _ ↦ 2, bddAbove_const_norm_lp 2, (corLY2 hp_top _ _).mpr ?_⟩
  rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
  have hle : (∏ k ∈ Finset.Icc 0 m, ‖(2 : ℝ)‖) ≤ C := hC ⟨⟨(0, m), Nat.zero_le m⟩, rfl⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
      (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
  simp only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Finset.prod_const,
    Nat.card_Icc, tsub_zero] at hle
  linarith

/-- Negative unilateral witness: $w_n = 1$ yields a non-Li--Yorke chaotic unilateral shift on
$\ell^p(\mathbb{N}, \mathbb{R})$ for every $1 \le p < \infty$. -/
theorem exists_not_isLiYorkeChaotic_lpUniShiftOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ (w : ℕ → ℝ) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      ¬ IsLiYorkeChaotic (lpUniShiftOp p w hwb) := by
  refine ⟨fun _ ↦ 1, bddAbove_const_norm_lp 1, ?_⟩
  rw [corLY2 hp_top]; push Not; exact ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩

/-- Positive bilateral witness: $w_n = 1/2$ for $n < 0$ and $w_n = 2$ for $n \ge 0$ gives
nonzero bounded weights with Li--Yorke chaos on $\ell^p(\mathbb{Z}, \mathbb{R})$. -/
theorem exists_isLiYorkeChaotic_lpBiShiftOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      (∀ n : ℤ, 0 < w n) ∧ IsLiYorkeChaotic (lpBiShiftOp p w hwb) := by
  let w : ℤ → ℝ := fun n ↦ if n < 0 then (1 / 2 : ℝ) else 2
  have hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only [w]; split_ifs <;> norm_num⟩
  have hw0 : ∀ n : ℤ, w n ≠ 0 := fun n ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hinf : Filter.liminf (fun n : ℕ ↦ ∏ r ∈ Finset.Ico (-(n : ℤ)) 0,
      (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
    have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact (hpow.congr fun n ↦ by
      rw [← ofReal_prod_norm_eq_lp]; congr 1
      have h1 : ∀ r ∈ Finset.Ico (-(n : ℤ)) 0, ‖w r‖ = 1 / 2 := fun r hr ↦ by
        have := (Finset.mem_Ico.mp hr).2
        dsimp only [w]; rw [ite_eq_left_iff.mpr (by omega)]; norm_num
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Ico, zero_sub, neg_neg,
        Int.toNat_natCast]).liminf_eq
  have hunb : ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
      ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) := by
    rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
        (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
    have hle := hC ⟨⟨(0, (m : ℤ)), by omega⟩, rfl⟩
    have hprod : ∏ r ∈ Finset.Icc (0 : ℤ) (m : ℤ), ‖w r‖ = (2 : ℝ) ^ (m + 1) := by
      have h1 : ∀ r ∈ Finset.Icc (0 : ℤ) (m : ℤ), ‖w r‖ = 2 := fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).1
        dsimp only [w]; rw [ite_eq_right_iff.mpr (by omega)]; norm_num
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc, sub_zero,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    dsimp only at hle; rw [hprod] at hle; linarith
  exact ⟨w, hwb, fun n ↦ by dsimp only [w]; split_ifs <;> positivity,
    (corLY3 hp_top w hwb hw0).mpr ⟨hinf, hunb⟩⟩

/-- Negative bilateral witness: the unweighted shift $w_n = 1$ on
$\ell^p(\mathbb{Z}, \mathbb{R})$ is not Li--Yorke chaotic. -/
theorem exists_not_isLiYorkeChaotic_lpBiShiftOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      ¬ IsLiYorkeChaotic (lpBiShiftOp p w hwb) := by
  refine ⟨fun _ ↦ 1, bddAbove_const_norm_lp 1, ?_⟩
  rw [corLY3 hp_top _ _ (fun _ ↦ one_ne_zero)]; rintro ⟨_, hunb⟩
  exact hunb ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩

/-- Zero-weight separation witness showing `hw0` in `corLY3` cannot be dropped: $w(-1) = 0$,
$w(r) = 2$ for $r \le -2$, $w(r) = 1$ for $r \ge 0$ satisfies both conditions of `corLY3` yet
`lpBiShiftOp p w hwb` is not Li--Yorke chaotic. -/
theorem exists_zero_weight_corLY3_conditions_not_liYorkeChaotic {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
        ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) ∧
      ¬ IsLiYorkeChaotic (lpBiShiftOp p w hwb) := by
  let w : ℤ → ℝ := fun r ↦ if r = -1 then 0 else if r ≤ -2 then 2 else 1
  have hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only [w]; split_ifs <;> norm_num⟩
  have hinf : Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞))
      atTop = 0 :=
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun n (hn : 1 ≤ n) ↦
      Finset.prod_eq_zero (i := (-1 : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by norm_num⟩)
        (by simp [w])).liminf_eq
  have hunb : ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
      ∏ k ∈ Finset.Icc q.1.1 q.1.2, ‖w k‖) := by
    rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
        (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
    have hle := hC ⟨⟨(-((m + 2 : ℕ) : ℤ), -2), by omega⟩, rfl⟩
    have hprod : ∏ k ∈ Finset.Icc (-((m + 2 : ℕ) : ℤ)) (-2 : ℤ), ‖w k‖ = (2 : ℝ) ^ (m + 1) := by
      have h1 : ∀ r ∈ Finset.Icc (-((m + 2 : ℕ) : ℤ)) (-2 : ℤ), ‖w r‖ = 2 := fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).2; dsimp only [w]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; norm_num
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc,
        show (-2 : ℤ) + 1 - -((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    dsimp only at hle; rw [hprod] at hle; linarith
  refine ⟨w, hwb, hinf, hunb, ?_⟩; rw [remarkLY3 hp_top w hwb]
  have hbpos : betaPos w ≤ 1 := by
    rw [betaPos_def]; refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hi ↦ iSup_le fun _ ↦ ?_
    have h1 : ∀ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞) = 1 := fun r hr ↦ by
      have hr0 : 0 ≤ r := hi.trans (Finset.mem_Icc.mp hr).1
      dsimp only [w]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp
    rw [Finset.prod_congr rfl h1, Finset.prod_const, one_pow]
  rintro (⟨hbpos_top, _⟩ | ⟨_, _, hall⟩)
  · exact ENNReal.one_lt_top.not_ge (hbpos_top ▸ hbpos)
  · have h2 := hall 2 (by norm_num)
    have hge1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
        ∏ r ∈ Finset.Icc (-(n : ℤ)) (-((2 : ℕ) : ℤ)), (‖w r‖₊ : ℝ≥0∞) := fun n ↦
      Finset.one_le_prod fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).2; dsimp only [w]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; norm_num
    have h1 : (1 : ℝ≥0∞) ≤ 0 := h2 ▸ Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall hge1)
    exact one_ne_zero (le_antisymm h1 bot_le)

end LpShiftWitnesses

end Papers.arxiv_2407_19091

