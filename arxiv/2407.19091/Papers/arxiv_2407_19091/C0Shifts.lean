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

public import Papers.arxiv_2407_19091.C0WeightedComp
public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
public import PaperLib.Analysis.SequenceSpace.ShiftHypercyclicity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Logic.Equiv.Nat
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Li--Yorke Chaotic Weighted Shifts on $C_0(\mathbb{N})$ and $C_0(\mathbb{Z})$

This module formalizes the unilateral and bilateral weighted backward shift corollaries and the
zero-weight bilateral remark from Section `\ref{Section2}` of Bernardes and Vasconcellos,
"Li-Yorke Chaotic Weighted Composition Operators" (`arXiv:2407.19091`), using only standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2407_19091.c0UniShiftOp`, `Papers.arxiv_2407_19091.c0BiShiftOp`:
  bounded unilateral and bilateral weighted backward shifts on $C_0(\mathbb{N}, \mathbb{K})$ and
  $C_0(\mathbb{Z}, \mathbb{K})$ realized as `weightedCompC0Op`.
- `Papers.arxiv_2407_19091.corLYCX1`, `Papers.arxiv_2407_19091.corLYCX1_ennreal`:
  characterization of Li--Yorke chaos for unilateral weighted shifts on $C_0(\mathbb{N})$.
- `Papers.arxiv_2407_19091.corLYCX2`, `Papers.arxiv_2407_19091.corLYCX2_real`:
  characterization of Li--Yorke chaos for bilateral weighted shifts on $C_0(\mathbb{Z})$ with
  nonzero weights.
- `Papers.arxiv_2407_19091.betaNeg`, `Papers.arxiv_2407_19091.betaPos`,
  `Papers.arxiv_2407_19091.remarkLYCX`: full characterization of Li--Yorke chaos for
  bilateral weighted shifts on $C_0(\mathbb{Z})$ without nonvanishing assumptions on the weights.
- Concrete positive, negative, and zero-weight separation witnesses.

## Source correspondence

Corresponds to `main.tex` lines 365--494 (`\ref{CorLYCX1}`,
`\ref{CorLYCX2}`, and `\ref{RemarkLYCX}`):
- `\ref{CorLYCX1}` (`\eqref{EqLYCX1}`): `corLYCX1`, `corLYCX1_ennreal`.
- `\ref{CorLYCX2}`: `corLYCX2`, `corLYCX2_real`.
- `\ref{RemarkLYCX}` (`\eqref{NotesLYCX1}`, `\eqref{NotesLYCX3}`): `betaNeg`, `betaPos`,
  `remarkLYCX`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19091

open Dynamics Filter Set Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

section Helpers

private lemma nat_succ_iterate (m k : ℕ) : (Nat.succ)^[m] k = k + m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; omega

private lemma int_add_one_iterate (m : ℕ) (x : ℤ) :
    ((fun n : ℤ ↦ n + 1))^[m] x = x + (m : ℤ) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih]; omega

private lemma prod_range_nat_eq_prod_Icc {M : Type*} [CommMonoid M] (u : ℕ → M) (x m : ℕ) :
    ∏ k ∈ Finset.range (m + 1), u (x + k) = ∏ r ∈ Finset.Icc x (x + m), u r :=
  Finset.prod_nbij' (fun k ↦ x + k) (fun r ↦ r - x)
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right x _, by
      have := Finset.mem_range.mp hk; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun _ _ ↦ Nat.add_sub_cancel_left _ _)
    (fun _ hr ↦ Nat.add_sub_cancel' (Finset.mem_Icc.mp hr).1) (fun _ _ ↦ rfl)

private lemma prod_range_int_eq_prod_Ico {M : Type*} [CommMonoid M] (u : ℤ → M) (x : ℤ)
    (m : ℕ) :
    ∏ k ∈ Finset.range m, u (x + (k : ℤ)) = ∏ r ∈ Finset.Ico x (x + (m : ℤ)), u r :=
  Finset.prod_nbij' (fun k ↦ x + (k : ℤ)) (fun r ↦ (r - x).toNat)
    (fun _ hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
    (fun _ _ ↦ by omega) (fun _ hr ↦ by have := Finset.mem_Ico.mp hr; omega) (fun _ _ ↦ rfl)

private lemma int_Ico_eq_Icc_sub_one (a b : ℤ) : Finset.Ico a b = Finset.Icc a (b - 1) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma prod_Icc_int_split {M : Type*} [CommMonoid M] (u : ℤ → M) {a m b : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (∏ r ∈ Finset.Icc a m, u r) * (∏ r ∈ Finset.Icc (m + 1) b, u r) =
      ∏ r ∈ Finset.Icc a b, u r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Icc] at hx₁ hx₂; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma prod_Ico_int_split {M : Type*} [CommMonoid M] (u : ℤ → M) {a m b : ℤ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (∏ r ∈ Finset.Ico a m, u r) * (∏ r ∈ Finset.Ico m b, u r) = ∏ r ∈ Finset.Ico a b, u r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Ico] at hx₁ hx₂; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega

private lemma coe_prod_nnnorm_eq {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → E) : ((∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞)).toReal) = ∏ r ∈ s, ‖f r‖ := by
  rw [ENNReal.toReal_prod]; simp [coe_nnNorm]

private lemma ofReal_prod_norm_eq {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → E) : ENNReal.ofReal (∏ r ∈ s, ‖f r‖) = ∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma prod_ennreal_coe_lt_top {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → E) : (∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞)) < ⊤ :=
  ENNReal.prod_lt_top fun _ _ ↦ ENNReal.coe_lt_top

private lemma prod_ennreal_coe_pos {ι 𝕜 : Type*} [NormedRing 𝕜]
    (s : Finset ι) {f : ι → 𝕜} (hf : ∀ r ∈ s, f r ≠ 0) :
    0 < ∏ r ∈ s, (‖f r‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofNNReal_finsetProd, ENNReal.coe_pos]
  exact Finset.prod_pos fun r hr ↦ nnNorm_pos.mpr (hf r hr)

private lemma coe_nnnorm_wIter_int_Ico {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (m : ℕ) (x : ℤ) :
    (‖wIter w (fun y : ℤ ↦ y + 1) m x‖₊ : ℝ≥0∞) =
      ∏ r ∈ Finset.Ico x (x + (m : ℤ)), (‖w r‖₊ : ℝ≥0∞) := by
  rw [wIter_def, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_prod]
  have hp : ∏ r ∈ Finset.range m, w (((fun y : ℤ ↦ y + 1)^[r]) x) =
      ∏ r ∈ Finset.Ico x (x + (m : ℤ)), w r := by
    simpa only [int_add_one_iterate] using prod_range_int_eq_prod_Ico w x m
  rw [← norm_prod, hp, norm_prod, ofReal_prod_norm_eq]

private lemma coe_nnnorm_wIter_int_Icc {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (m : ℕ) (x : ℤ) :
    (‖wIter w (fun y : ℤ ↦ y + 1) (m + 1) x‖₊ : ℝ≥0∞) =
      ∏ r ∈ Finset.Icc x (x + (m : ℤ)), (‖w r‖₊ : ℝ≥0∞) := by
  rw [coe_nnnorm_wIter_int_Ico, int_Ico_eq_Icc_sub_one]; congr 2; omega

private lemma subsetSupNormENNReal_int_singleton {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (m : ℕ)
    (a : ℤ) :
    subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) m)
        ((fun x : ℤ ↦ x + 1)^[m] ⁻¹' ({a} : Set ℤ)) =
      ∏ r ∈ Finset.Ico (a - (m : ℤ)) a, (‖w r‖₊ : ℝ≥0∞) := by
  have hpre : (fun x : ℤ ↦ x + 1)^[m] ⁻¹' ({a} : Set ℤ) = {a - (m : ℤ)} := by
    ext x; simp only [Set.mem_preimage, int_add_one_iterate, Set.mem_singleton_iff]; omega
  rw [hpre]; refine le_antisymm ?_ ?_
  · refine subsetSupNormENNReal_le_iff.mpr fun x hx ↦ ?_
    rw [Set.mem_singleton_iff.mp hx, coe_nnnorm_wIter_int_Ico, sub_add_cancel]
  · have hle := coe_nnnorm_le_subsetSupNormENNReal
      (φ := wIter w (fun x : ℤ ↦ x + 1) m) (B := ({a - (m : ℤ)} : Set ℤ)) (x := a - (m : ℤ)) rfl
    rwa [coe_nnnorm_wIter_int_Ico, sub_add_cancel] at hle

private lemma tendsto_ennreal_mul_const_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Tendsto u atTop (nhds 0)) (hc : c < ⊤) :
    Tendsto (fun n ↦ u n * c) atTop (nhds 0) := by
  simpa only [zero_mul] using ENNReal.Tendsto.mul hu (Or.inr hc.ne) tendsto_const_nhds
    (Or.inr ENNReal.zero_ne_top)

private lemma tendsto_ennreal_of_mul_const_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : Tendsto (fun n ↦ u n * c) atTop (nhds 0)) (hc0 : 0 < c) (hc : c < ⊤) :
    Tendsto u atTop (nhds 0) :=
  (tendsto_ennreal_mul_const_zero h (ENNReal.inv_lt_top.mpr hc0)).congr fun n ↦ by
    rw [mul_assoc, ENNReal.mul_inv_cancel hc0.ne' hc.ne, mul_one]

private lemma liminf_ennreal_eq_zero_iff {u : ℕ → ℝ≥0∞} :
    Filter.liminf u atTop = 0 ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ n in atTop, u n < ε := by
  refine ⟨fun h ε hε ↦ Filter.frequently_lt_of_liminf_lt (h := h ▸ hε), fun h ↦ ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  exact Filter.liminf_le_of_frequently_le ((h (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)).mono
    fun _ hn ↦ hn.le)

private lemma liminf_ennreal_mul_const_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Filter.liminf u atTop = 0) (hc : c < ⊤) :
    Filter.liminf (fun n ↦ u n * c) atTop = 0 := by
  rw [liminf_ennreal_eq_zero_iff] at hu ⊢; intro ε hε
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Filter.Frequently.of_forall fun _ ↦ by simpa using hε
  · refine (hu (ε / c) (ENNReal.div_pos hε.ne' hc.ne)).mono fun n hn ↦ ?_
    calc u n * c = c * u n := mul_comm _ _
      _ < c * (ε / c) := ENNReal.mul_lt_mul_right hc0 hc.ne hn
      _ ≤ ε := ENNReal.mul_div_le

private lemma liminf_ennreal_of_mul_const_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Filter.liminf (fun n ↦ u n * c) atTop = 0) (hc0 : 0 < c) (hc : c < ⊤) :
    Filter.liminf u atTop = 0 := by
  have h1 := liminf_ennreal_mul_const_zero hu (ENNReal.inv_lt_top.mpr hc0)
  rwa [Filter.liminf_congr (Filter.Eventually.of_forall fun n ↦ by
    rw [mul_assoc, ENNReal.mul_inv_cancel hc0.ne' hc.ne, mul_one])] at h1

private lemma liminf_ennreal_eq_zero_of_subseq {u : ℕ → ℝ≥0∞} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hu : Tendsto (fun j ↦ u (m j)) atTop (nhds 0)) :
    Filter.liminf u atTop = 0 := by
  rw [liminf_ennreal_eq_zero_iff]; intro ε hε
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hu.eventually (Iio_mem_nhds hε))
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hm.eventually (Filter.eventually_ge_atTop N))
  exact ⟨m (max J K), hK _ (le_max_right J K), hJ _ (le_max_left J K)⟩

/-- Characterization of `Filter.liminf ... = 0` in `ℝ≥0∞` via frequent bounds. -/
theorem ennreal_liminf_eq_zero_iff_frequently {u : ℕ → ℝ} :
    Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, u n < ε := by
  rw [liminf_ennreal_eq_zero_iff]; constructor
  · intro h ε hε
    exact (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).mono fun _ hn ↦
      (ENNReal.ofReal_lt_ofReal_iff hε).mp hn
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact Filter.Frequently.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine (h ε.toReal hpos).mono fun n hn ↦ ?_
      rw [← ENNReal.ofReal_toReal htop]; exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hn

/-- Bridge between `ℝ≥0∞`-valued `liminf = 0` and `ℝ`-valued `liminf = 0`: for a nonnegative
real sequence `u`, `liminf (ofReal ∘ u) = 0` iff `u` admits a frequent upper bound (preventing
`u → +∞` where `Real.sSup Set.univ = 0`) and `Filter.liminf u atTop = 0`. -/
theorem ennreal_liminf_eq_zero_iff_real_liminf {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop = 0 ↔
      (∃ M : ℝ, ∃ᶠ n in atTop, u n ≤ M) ∧ Filter.liminf u atTop = 0 := by
  rw [ennreal_liminf_eq_zero_iff_frequently]; constructor
  · intro h
    refine ⟨⟨1, (h 1 zero_lt_one).mono fun _ hn ↦ hn.le⟩, ?_⟩
    rw [Filter.liminf_eq]
    refine le_antisymm (csSup_le ⟨0, Filter.Eventually.of_forall hu⟩ fun a ha ↦ ?_)
      (le_csSup ?_ (Filter.Eventually.of_forall hu))
    · by_contra! ha0
      obtain ⟨n, hn1, hn2⟩ := (Filter.frequently_atTop.mp (h a ha0))
        (Filter.eventually_atTop.mp ha).choose
      exact not_lt_of_ge ((Filter.eventually_atTop.mp ha).choose_spec n hn1) hn2
    · exact ⟨1, fun a ha ↦ by
        obtain ⟨n, hn1, hn2⟩ := Filter.frequently_atTop.mp ((h 1 zero_lt_one).mono
          fun _ hk ↦ hk.le) (Filter.eventually_atTop.mp ha).choose
        exact ((Filter.eventually_atTop.mp ha).choose_spec n hn1).trans hn2⟩
  · rintro ⟨⟨M, hM⟩, hlim⟩ ε hε; by_contra! hnot
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnot
    have hbdd : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} := ⟨M, fun a ha ↦ by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ha
      obtain ⟨n, hn1, hn2⟩ := Filter.frequently_atTop.mp hM K
      exact (hK n hn1).trans hn2⟩
    have hle : ε ≤ Filter.liminf u atTop := by
      rw [Filter.liminf_eq]; exact le_csSup hbdd (Filter.eventually_atTop.mpr ⟨N, hN⟩)
    linarith

/-- Equivalence between the `¬ BddAbove` and `ℝ≥0∞`-`iSup = ⊤` formulations of unbounded
weight products on `ℕ`. -/
theorem uniShift_prod_unbounded_iff_iSup_eq_top {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜) :
    (¬ BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖)) ↔
      (⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ := by
  constructor
  · intro hunb; by_contra hne
    refine hunb ⟨(⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j),
      ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)).toReal, ?_⟩
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩; dsimp only; rw [← coe_prod_nnnorm_eq]
    exact ENNReal.toReal_mono hne (le_iSup₂ (f := fun i j ↦
      ⨆ (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
        (le_iSup (fun (_ : i ≤ j) ↦ ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hij))
  · rintro htop ⟨C, hC⟩
    refine not_le_of_gt (ENNReal.ofReal_lt_top (r := max C 0)) ?_
    rw [← htop]; refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
    rw [← ofReal_prod_norm_eq]
    exact ENNReal.ofReal_le_ofReal ((hC ⟨⟨(i, j), hij⟩, rfl⟩).trans (le_max_left C 0))

/-- Equivalence between the `¬ BddAbove` and `ℝ≥0∞`-`iSup = ⊤` formulations of unbounded
weight products on `ℤ`. -/
theorem biShift_prod_unbounded_iff_iSup_eq_top {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) :
    (¬ BddAbove (Set.range fun p : {p : ℤ × ℤ // p.1 ≤ p.2} ↦
        ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖)) ↔
      (⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ := by
  constructor
  · intro hunb; by_contra hne
    refine hunb ⟨(⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j),
      ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)).toReal, ?_⟩
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩; dsimp only; rw [← coe_prod_nnnorm_eq]
    exact ENNReal.toReal_mono hne (le_iSup₂ (f := fun i j ↦
      ⨆ (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
        (le_iSup (fun (_ : i ≤ j) ↦ ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hij))
  · rintro htop ⟨C, hC⟩
    refine not_le_of_gt (ENNReal.ofReal_lt_top (r := max C 0)) ?_
    rw [← htop]; refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
    rw [← ofReal_prod_norm_eq]
    exact ENNReal.ofReal_le_ofReal ((hC ⟨⟨(i, j), hij⟩, rfl⟩).trans (le_max_left C 0))

end Helpers

section ShiftOperators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every weight on discrete `ℕ` satisfies `Condition1` for `Nat.succ`. -/
theorem condition1_nat_succ (w : ℕ → 𝕜) : Condition1 w Nat.succ :=
  (condition1_iff w Nat.succ).mpr fun _ _ _ hK ↦
    ((hK.finite_of_discrete.preimage Nat.succ_injective.injOn).subset
      Set.inter_subset_left).isCompact

/-- The bounded unilateral weighted backward shift $B_w : C_0(\mathbb{N}, \mathbb{K}) \to_L
C_0(\mathbb{N}, \mathbb{K})$, $(B_w x)_n = w_n x_{n+1}$, realized as `weightedCompC0Op` for
`Nat.succ`. -/
noncomputable def c0UniShiftOp (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  weightedCompC0Op w continuous_of_discreteTopology hwb Nat.succ
    continuous_of_discreteTopology (condition1_nat_succ w)

/-- Definitional equality realizing `c0UniShiftOp` as `weightedCompC0Op`. -/
theorem c0UniShiftOp_def (w : ℕ → 𝕜) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    c0UniShiftOp w hwb =
      weightedCompC0Op w continuous_of_discreteTopology hwb Nat.succ
        continuous_of_discreteTopology (condition1_nat_succ w) := by
  unfold c0UniShiftOp; rfl

/-- Coordinatewise action of `c0UniShiftOp`: $(B_w x)_n = w_n x_{n+1}$. -/
@[simp] theorem c0UniShiftOp_apply (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (x : C₀(ℕ, 𝕜)) (n : ℕ) :
    c0UniShiftOp w hwb x n = w n * x (n + 1) := by
  rw [c0UniShiftOp_def, weightedCompC0Op_apply, mul_comm]

/-- Iterate coordinate formula for `c0UniShiftOp`:
$((B_w^m) x)_n = \bigl(\prod_{k=0}^{m-1} w_{n+k}\bigr) x_{n+m}$. -/
theorem c0UniShiftOp_pow_apply (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (m : ℕ) (x : C₀(ℕ, 𝕜)) (n : ℕ) :
    ((c0UniShiftOp w hwb ^ m) x) n = (∏ k ∈ Finset.range m, w (n + k)) * x (n + m) := by
  rw [c0UniShiftOp_def, weightedCompC0Op_pow_apply, wIter_def, nat_succ_iterate]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [nat_succ_iterate]

/-- Every weight on discrete `ℤ` satisfies `Condition1` for `fun n ↦ n + 1`. -/
theorem condition1_int_add_one (w : ℤ → 𝕜) : Condition1 w (fun n : ℤ ↦ n + 1) :=
  (condition1_iff w (fun n : ℤ ↦ n + 1)).mpr fun _ _ _ hK ↦
    ((hK.finite_of_discrete.preimage (Equiv.addRight (1 : ℤ)).injective.injOn).subset
      Set.inter_subset_left).isCompact

/-- The bounded bilateral weighted backward shift $B_w : C_0(\mathbb{Z}, \mathbb{K}) \to_L
C_0(\mathbb{Z}, \mathbb{K})$, $(B_w x)_n = w_n x_{n+1}$, realized as `weightedCompC0Op` for
`fun n ↦ n + 1`. -/
noncomputable def c0BiShiftOp (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜) :=
  weightedCompC0Op w continuous_of_discreteTopology hwb (fun n : ℤ ↦ n + 1)
    continuous_of_discreteTopology (condition1_int_add_one w)

/-- Definitional equality realizing `c0BiShiftOp` as `weightedCompC0Op`. -/
theorem c0BiShiftOp_def (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    c0BiShiftOp w hwb =
      weightedCompC0Op w continuous_of_discreteTopology hwb (fun n : ℤ ↦ n + 1)
        continuous_of_discreteTopology (condition1_int_add_one w) := by
  unfold c0BiShiftOp; rfl

/-- Coordinatewise action of `c0BiShiftOp`: $(B_w x)_n = w_n x_{n+1}$. -/
@[simp] theorem c0BiShiftOp_apply (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (x : C₀(ℤ, 𝕜)) (n : ℤ) :
    c0BiShiftOp w hwb x n = w n * x (n + 1) := by
  rw [c0BiShiftOp_def, weightedCompC0Op_apply, mul_comm]

/-- Iterate coordinate formula for `c0BiShiftOp`:
$((B_w^m) x)_n = \bigl(\prod_{k=0}^{m-1} w_{n+k}\bigr) x_{n+m}$. -/
theorem c0BiShiftOp_pow_apply (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (x : C₀(ℤ, 𝕜)) (n : ℤ) :
    ((c0BiShiftOp w hwb ^ m) x) n =
      (∏ k ∈ Finset.range m, w (n + (k : ℤ))) * x (n + (m : ℤ)) := by
  rw [c0BiShiftOp_def, weightedCompC0Op_pow_apply, wIter_def, int_add_one_iterate]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [int_add_one_iterate]

/-- Action of `(c0BiShiftOp w hwb) ^ m` on a canonical basis vector `single a 1`. -/
theorem c0BiShiftOp_pow_single (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    (c0BiShiftOp w hwb ^ m) (ZeroAtInftyContinuousMap.single a (1 : 𝕜)) =
      ZeroAtInftyContinuousMap.single (a - (m : ℤ))
        (∏ k ∈ Finset.range m, w (a - (m : ℤ) + (k : ℤ))) := by
  ext n; rw [c0BiShiftOp_pow_apply, ZeroAtInftyContinuousMap.single_apply,
    ZeroAtInftyContinuousMap.single_apply]
  by_cases hn : n = a - (m : ℤ)
  · subst hn; simp
  · have hn' : n + (m : ℤ) ≠ a := by omega
    simp [hn, hn']

/-- Exact norm of `(c0BiShiftOp w hwb ^ m) (single a 1)` as an interval product. -/
@[simp] theorem norm_c0BiShiftOp_pow_single (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    ‖(c0BiShiftOp w hwb ^ m) (ZeroAtInftyContinuousMap.single a (1 : 𝕜))‖ =
      ∏ r ∈ Finset.Ico (a - (m : ℤ)) a, ‖w r‖ := by
  rw [c0BiShiftOp_pow_single, ZeroAtInftyContinuousMap.norm_single, norm_prod]
  have hp : ∏ k ∈ Finset.range m, w (a - (m : ℤ) + (k : ℤ)) =
      ∏ r ∈ Finset.Ico (a - (m : ℤ)) a, w r := by
    simpa only [sub_add_cancel] using prod_range_int_eq_prod_Ico w (a - (m : ℤ)) m
  rw [← norm_prod, hp, norm_prod]

private lemma coe_nnnorm_c0BiShiftOp_pow_single (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (m : ℕ) (a : ℤ) :
    (‖(c0BiShiftOp w hwb ^ m) (ZeroAtInftyContinuousMap.single a (1 : 𝕜))‖₊ : ℝ≥0∞) =
      ∏ r ∈ Finset.Icc (a - (m : ℤ)) (a - 1), (‖w r‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_c0BiShiftOp_pow_single,
    int_Ico_eq_Icc_sub_one, ofReal_prod_norm_eq]

end ShiftOperators

section CorLYCX1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Unilateral weighted shift Li--Yorke chaos characterization** (`\ref{CorLYCX1}`): a bounded
unilateral weighted backward shift $B_w$ on $C_0(\mathbb{N}, \mathbb{K})$ is Li--Yorke chaotic
if and only if $\sup\{|w_i \cdots w_j| : i \le j\} = \infty$. -/
theorem corLYCX1 (w : ℕ → 𝕜) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (c0UniShiftOp w hwb) ↔
      ¬ BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖) := by
  rw [c0UniShiftOp_def, mainLYCX]; constructor
  · rintro ⟨B, _, _, hBunb⟩ ⟨β, hβ⟩
    have hβ_nonneg : 0 ≤ β := (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans
      (hβ ⟨⟨(0, 0), le_rfl⟩, rfl⟩)
    refine hBunb ⟨β, ?_⟩; rintro _ ⟨⟨i, m⟩, rfl⟩
    refine subsetSupNorm_le hβ_nonneg fun x _ ↦ ?_
    rw [wIter_def, show (∏ k ∈ Finset.range (m + 1), w (Nat.succ^[k] x)) =
        ∏ r ∈ Finset.Icc x (x + m), w r from by
      simpa only [nat_succ_iterate] using prod_range_nat_eq_prod_Icc w x m, norm_prod]
    exact hβ ⟨⟨(x, x + m), Nat.le_add_right x m⟩, rfl⟩
  · intro hunb
    refine ⟨fun i ↦ ({i} : Set ℕ), fun i ↦ ⟨isOpen_discrete _, ?_⟩,
      ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
        fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
    · simpa only [isClosed_singleton.closure_eq] using isCompact_singleton
    · refine tendsto_atTop_of_eventually_const (i₀ := i) fun j hj ↦ ?_
      have hempty : Nat.succ^[j + 1] ⁻¹' ({i} : Set ℕ) = ∅ := by
        ext x; simp only [Set.mem_preimage, nat_succ_iterate, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; omega
      rw [hempty, subsetSupNorm_empty]
    · rintro ⟨C, hC⟩; refine hunb ⟨C, ?_⟩; rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩; dsimp only
      have hmem : a ∈ Nat.succ^[(b - a) + 1] ⁻¹' ({b + 1} : Set ℕ) := by
        rw [Set.mem_preimage, nat_succ_iterate, Set.mem_singleton_iff]; omega
      have hnorm : ‖wIter w Nat.succ ((b - a) + 1) a‖ = ∏ r ∈ Finset.Icc a b, ‖w r‖ := by
        rw [wIter_def, show ∏ k ∈ Finset.range ((b - a) + 1), w (Nat.succ^[k] a) =
            ∏ r ∈ Finset.Icc a (a + (b - a)), w r from by
          simpa only [nat_succ_iterate] using prod_range_nat_eq_prod_Icc w a (b - a),
          Nat.add_sub_of_le hab, norm_prod]
      rw [← hnorm]
      exact (le_subsetSupNorm (subsetSupNormENNReal_wIter_lt_top hwb Nat.succ _ _)
        hmem).trans (hC ⟨⟨b + 1, b - a⟩, rfl⟩)

/-- Extended-nonnegative supremum formulation of `corLYCX1`. -/
theorem corLYCX1_ennreal (w : ℕ → 𝕜) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (c0UniShiftOp w hwb) ↔
      (⨆ (i : ℕ) (j : ℕ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ :=
  (corLYCX1 w hwb).trans (uniShift_prod_unbounded_iff_iSup_eq_top w)

end CorLYCX1

section CorLYCX2

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_c0BiShiftOp_pow_single_shift_eq (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℤ) :
    let u : ℕ → ℝ≥0∞ := fun m ↦
      (‖(c0BiShiftOp w hwb ^ m)
        (ZeroAtInftyContinuousMap.single (-k + 1) (1 : 𝕜))‖₊ : ℝ≥0∞)
    let v : ℕ → ℝ≥0∞ := fun n ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)
    (Filter.liminf u atTop = Filter.liminf v atTop ∧
      Filter.limsup u atTop = Filter.limsup v atTop) := by
  intro u v
  have huv : ∀ m : ℕ, u m = ∏ r ∈ Finset.Icc (-k + 1 - (m : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞) :=
    fun m ↦ by
      dsimp only [u]
      rw [coe_nnnorm_c0BiShiftOp_pow_single, show (-k + 1 : ℤ) - 1 = -k by omega]
  by_cases hk : 1 ≤ k
  · have hshift : u = fun m ↦ v (m + (k - 1).toNat) := funext fun m ↦ by
      rw [huv m]; dsimp only [v]; congr 2; omega
    rw [hshift, Filter.liminf_nat_add, Filter.limsup_nat_add]; exact ⟨rfl, rfl⟩
  · have hshift : (fun n ↦ u (n + (1 - k).toNat)) = v := funext fun n ↦ by
      rw [huv]; dsimp only [v]; congr 2; omega
    have h1 := Filter.liminf_nat_add u (1 - k).toNat
    have h2 := Filter.limsup_nat_add u (1 - k).toNat
    rw [hshift] at h1 h2; exact ⟨h1.symm, h2.symm⟩

private lemma isSemiIrregularVector_single_of_liminf_eq_zero_of_pos_limsup (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (k : ℤ)
    (hinf : Filter.liminf (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop = 0)
    (hsup : 0 < Filter.limsup (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop) :
    IsSemiIrregularVector (c0BiShiftOp w hwb)
      (ZeroAtInftyContinuousMap.single (-k + 1) (1 : 𝕜)) := by
  let ψ := ZeroAtInftyContinuousMap.single (-k + 1) (1 : 𝕜)
  obtain ⟨hliminf_eq, hlimsup_eq⟩ := norm_c0BiShiftOp_pow_single_shift_eq w hwb k
  refine ⟨(mem_nullOrbitSet_iff_frequently (c0BiShiftOp w hwb) ψ).mpr fun V hV ↦ ?_, fun hlim ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hlt : Filter.liminf (fun m : ℕ ↦ (‖(c0BiShiftOp w hwb ^ m) ψ‖₊ : ℝ≥0∞)) atTop <
        ENNReal.ofReal ε := by rw [hliminf_eq, hinf]; exact ENNReal.ofReal_pos.mpr hε
    refine (Filter.frequently_lt_of_liminf_lt (h := hlt)).mono fun m hm ↦ hball ?_
    rw [Metric.mem_ball, dist_zero_right]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_
    rwa [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  · have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖(c0BiShiftOp w hwb ^ m) ψ‖) atTop (nhds 0) := by
      simpa only [norm_zero] using hlim.norm
    have hof : Tendsto (fun m : ℕ ↦ (‖(c0BiShiftOp w hwb ^ m) ψ‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
      simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal hnorm_lim
    have hlim_eq : Filter.limsup (fun m : ℕ ↦ (‖(c0BiShiftOp w hwb ^ m) ψ‖₊ : ℝ≥0∞))
        atTop = 0 := hof.limsup_eq
    rw [← hlimsup_eq, hlim_eq] at hsup; exact lt_irrefl 0 hsup

private lemma tendsto_biShift_block_of_tendsto_neg_zero {w : ℤ → 𝕜} (hw0 : ∀ n : ℤ, w n ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Ico (-(n : ℤ)) 0, (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0)) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Ico (k - (n : ℤ)) k, (‖w r‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
  by_cases hk : k ≤ 0
  · let c : ℝ≥0∞ := ∏ r ∈ Finset.Ico k 0, (‖w r‖₊ : ℝ≥0∞)
    have hmul : Tendsto (fun n : ℕ ↦
        (∏ r ∈ Finset.Ico (k - (n : ℤ)) k, (‖w r‖₊ : ℝ≥0∞)) * c) atTop (nhds 0) :=
      (hlim.comp (tendsto_add_atTop_nat (-k).toNat)).congr fun n ↦ by
        dsimp only [c, Function.comp_def]
        rw [prod_Ico_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk]
        rw [show -((n + (-k).toNat : ℕ) : ℤ) = k - (n : ℤ) by omega]
    exact tendsto_ennreal_of_mul_const_zero hmul
      (prod_ennreal_coe_pos _ fun r _ ↦ hw0 r) (prod_ennreal_coe_lt_top _ _)
  · have hkpos : 0 ≤ k := by omega
    have hshift := tendsto_ennreal_mul_const_zero hlim (prod_ennreal_coe_lt_top (Finset.Ico 0 k) w)
    rw [← tendsto_add_atTop_iff_nat k.toNat]
    refine hshift.congr fun n ↦ ?_
    rw [prod_Ico_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hkpos]
    rw [show -((n : ℤ)) = k - ((n + k.toNat : ℕ) : ℤ) by omega]

private lemma exists_nonempty_of_mainLYCX_unb {w : ℤ → 𝕜} {B : ℕ → Set ℤ}
    (hBunb : (⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
      ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' B p.1)) = ⊤) : ∃ i : ℕ, (B i).Nonempty := by
  by_contra! hall
  have h0 : (⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
      ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' B p.1)) = 0 :=
    iSup_eq_bot.mpr fun p ↦ by
      rw [hall p.1, Set.preimage_empty, subsetSupNormENNReal_empty]; rfl
  rw [h0] at hBunb; exact ENNReal.zero_ne_top hBunb

private lemma tendsto_Ico_of_tendsto_preimage {w : ℤ → 𝕜} {B : Set ℤ}
    {n : ℕ → ℕ} {k : ℤ} (hkB : k ∈ B)
    (hA : Tendsto (fun j : ℕ ↦ subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (n j))
      ((fun x : ℤ ↦ x + 1)^[n j] ⁻¹' B)) atTop (nhds 0)) :
    Tendsto (fun j : ℕ ↦ ∏ r ∈ Finset.Ico (k - (n j : ℤ)) k, (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ ↦ bot_le) fun j ↦ ?_
  have hmem : k - (n j : ℤ) ∈ (fun x : ℤ ↦ x + 1)^[n j] ⁻¹' B := by
    rw [Set.mem_preimage, int_add_one_iterate]; simpa only [sub_add_cancel] using hkB
  have hle := coe_nnnorm_le_subsetSupNormENNReal (φ := wIter w (fun x : ℤ ↦ x + 1) (n j)) hmem
  rwa [coe_nnnorm_wIter_int_Ico, sub_add_cancel] at hle

/-- **Bilateral weighted shift Li--Yorke chaos characterization (nonzero weights)**
(`\ref{CorLYCX2}`): for a bounded sequence of nonzero weights $w : \mathbb{Z} \to \mathbb{K}$,
the bilateral weighted backward shift $B_w$ on $C_0(\mathbb{Z}, \mathbb{K})$ is Li--Yorke
chaotic if and only if $\liminf_{n \to \infty} |w_{-n} \cdots w_{-1}| = 0$ and
$\sup\{|w_i \cdots w_j| : i \le j\} = \infty$. -/
theorem corLYCX2 (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (hw0 : ∀ n : ℤ, w n ≠ 0) :
    IsLiYorkeChaotic (c0BiShiftOp w hwb) ↔
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
        ¬ BddAbove (Set.range fun p : {p : ℤ × ℤ // p.1 ≤ p.2} ↦
          ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖) := by
  let aNeg : ℕ → ℝ≥0∞ := fun n ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)
  constructor
  · intro hLY
    rw [c0BiShiftOp_def, mainLYCX_ennreal] at hLY
    obtain ⟨B, _, ⟨n, hn_mono, _, hA⟩, hBunb⟩ := hLY
    obtain ⟨i₀, k, hkB⟩ := exists_nonempty_of_mainLYCX_unb hBunb
    have hlim_k := tendsto_Ico_of_tendsto_preimage hkB (hA i₀)
    have ha_inf : Filter.liminf aNeg atTop = 0 := by
      by_cases hk : k ≤ 0
      · have hm : Tendsto (fun j : ℕ ↦ n j + (-k).toNat) atTop atTop :=
          Filter.tendsto_atTop.mpr fun N ↦
            (hn_mono.tendsto_atTop.eventually_ge_atTop N).mono fun _ hj ↦
              hj.trans (Nat.le_add_right _ _)
        refine liminf_ennreal_eq_zero_of_subseq hm ?_
        exact (tendsto_ennreal_mul_const_zero hlim_k
          (prod_ennreal_coe_lt_top (Finset.Ico k 0) w)).congr fun j ↦ by
          dsimp only [aNeg]; rw [prod_Ico_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk]
          congr 2; omega
      · have hk0 : 0 ≤ k := by omega
        obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
          (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop k.toNat))
        have hshift : Tendsto (fun j : ℕ ↦ aNeg (n (j + J) - k.toNat)) atTop (nhds 0) := by
          refine tendsto_ennreal_of_mul_const_zero (c := ∏ r ∈ Finset.Ico 0 k, (‖w r‖₊ : ℝ≥0∞))
            ((hlim_k.comp (tendsto_add_atTop_nat J)).congr fun j ↦ ?_)
            (prod_ennreal_coe_pos _ fun r _ ↦ hw0 r) (prod_ennreal_coe_lt_top _ _)
          have hnj := hJ (j + J) (Nat.le_add_left J j)
          dsimp only [aNeg, Function.comp_def]
          rw [prod_Ico_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (by omega) hk0]; congr 2; omega
        have hm : Tendsto (fun j : ℕ ↦ n (j + J) - k.toNat) atTop atTop :=
          Filter.tendsto_atTop.mpr fun N ↦
            ((hn_mono.tendsto_atTop.comp (tendsto_add_atTop_nat J)).eventually_ge_atTop
              (N + k.toNat)).mono fun _ hj ↦ by dsimp only [Function.comp_def] at hj; omega
        exact liminf_ennreal_eq_zero_of_subseq hm hshift
    refine ⟨ha_inf, fun ⟨β, hβ⟩ ↦ ?_⟩
    refine not_le_of_gt (ENNReal.ofReal_lt_top (r := max β 0)) (hBunb ▸ iSup_le fun p ↦ ?_)
    refine subsetSupNormENNReal_le_iff.mpr fun x _ ↦ ?_
    rw [coe_nnnorm_wIter_int_Icc, ← ofReal_prod_norm_eq]
    exact ENNReal.ofReal_le_ofReal ((hβ ⟨⟨(x, x + (p.2 : ℤ)), by omega⟩, rfl⟩).trans
      (le_max_left β 0))
  · rintro ⟨ha_inf, hunb⟩
    by_cases hsup : 0 < Filter.limsup aNeg atTop
    · have ha_inf' : Filter.liminf
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
        simpa only [aNeg, int_Ico_eq_Icc_sub_one, zero_sub] using ha_inf
      have hsup' : 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), (‖w r‖₊ : ℝ≥0∞)) atTop := by
        simpa only [aNeg, int_Ico_eq_Icc_sub_one, zero_sub] using hsup
      have hsemi := isSemiIrregularVector_single_of_liminf_eq_zero_of_pos_limsup w hwb 1
        ha_inf' hsup'
      rw [show (-1 + 1 : ℤ) = 0 by omega] at hsemi
      have := uncountable_of_rcLike 𝕜
      exact hsemi.isLiYorkeChaotic
    · push Not at hsup
      have ha_lim : Tendsto aNeg atTop (nhds 0) :=
        ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
          (Filter.eventually_lt_of_limsup_lt (hsup.trans_lt hε)).mono fun _ h ↦ h.le
      rw [c0BiShiftOp_def, mainLYCX_ennreal]
      let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
      refine ⟨fun i ↦ ({e i} : Set ℤ), fun i ↦ ⟨isOpen_discrete _, ?_⟩,
        ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
          fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
      · simpa only [isClosed_singleton.closure_eq] using isCompact_singleton
      · simp_rw [subsetSupNormENNReal_int_singleton]
        exact (tendsto_biShift_block_of_tendsto_neg_zero hw0 ha_lim (e i)).comp
          (tendsto_add_atTop_nat 1)
      · rw [biShift_prod_unbounded_iff_iSup_eq_top] at hunb; by_contra hne
        have hlt : (⨆ (a : ℤ) (b : ℤ) (_ : a ≤ b), ∏ k ∈ Finset.Icc a b, (‖w k‖₊ : ℝ≥0∞)) ≤
            ⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
              ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({e p.1} : Set ℤ)) := by
          refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
          let i := e.symm (b + 1); let m := (b - a).toNat
          have hle := le_iSup (fun p : ℕ × ℕ ↦ subsetSupNormENNReal
            (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
            ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({e p.1} : Set ℤ))) (i, m)
          rw [subsetSupNormENNReal_int_singleton, int_Ico_eq_Icc_sub_one] at hle
          refine le_trans (le_of_eq ?_) hle
          congr 2 <;> [dsimp only [i, m]; dsimp only [i]] <;>
            simp only [Equiv.apply_symm_apply] <;> omega
        exact not_le_of_gt (lt_top_iff_ne_top.mpr hne) (hunb ▸ hlt)

/-- Real-valued `Filter.liminf` formulation of `corLYCX2` (explicitly guarding against the
unbounded-to-`+∞` junk value `Real.sSup Set.univ = 0` via a frequent upper bound). -/
theorem corLYCX2_real (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (hw0 : ∀ n : ℤ, w n ≠ 0) :
    IsLiYorkeChaotic (c0BiShiftOp w hwb) ↔
      ((∃ M : ℝ, ∃ᶠ (n : ℕ) in atTop, (∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖) ≤ M) ∧
        Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖) atTop = 0) ∧
        ¬ BddAbove (Set.range fun p : {p : ℤ × ℤ // p.1 ≤ p.2} ↦
          ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖) := by
  rw [corLYCX2 w hwb hw0]; refine and_congr_left fun _ ↦ ?_
  have hnonneg : ∀ n : ℕ, 0 ≤ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, ‖w k‖ := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [← ennreal_liminf_eq_zero_iff_real_liminf hnonneg]; simp_rw [ofReal_prod_norm_eq]

end CorLYCX2

section RemarkLYCX

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The negative-index block supremum $\beta^- := \sup\{|w_i \cdots w_j| : i \le j \le -1\}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def betaNeg (w : ℤ → 𝕜) : ℝ≥0∞ :=
  ⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j) (_ : j ≤ -1), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)

/-- Definitional equality for `betaNeg`. -/
theorem betaNeg_def (w : ℤ → 𝕜) :
    betaNeg w =
      ⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j) (_ : j ≤ -1), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞) := by
  unfold betaNeg; rfl

/-- The nonnegative-index block supremum $\beta^+ := \sup\{|w_i \cdots w_j| : 0 \le i \le j\}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def betaPos (w : ℤ → 𝕜) : ℝ≥0∞ :=
  ⨆ (i : ℤ) (j : ℤ) (_ : 0 ≤ i) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)

/-- Definitional equality for `betaPos`. -/
theorem betaPos_def (w : ℤ → 𝕜) :
    betaPos w =
      ⨆ (i : ℤ) (j : ℤ) (_ : 0 ≤ i) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞) := by
  unfold betaPos; rfl

private lemma prod_Icc_le_betaNeg {w : ℤ → 𝕜} {i j : ℤ} (hij : i ≤ j) (hj : j ≤ -1) :
    (∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤ betaNeg w := by
  rw [betaNeg_def]
  exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : i ≤ j) (_ : j ≤ -1),
    ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
      (le_iSup₂ (f := fun (_ : i ≤ j) (_ : j ≤ -1) ↦
        ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hij hj)

private lemma prod_Icc_le_betaPos {w : ℤ → 𝕜} {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) :
    (∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤ betaPos w := by
  rw [betaPos_def]
  exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : 0 ≤ i) (_ : i ≤ j),
    ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) i j |>.trans'
      (le_iSup₂ (f := fun (_ : 0 ≤ i) (_ : i ≤ j) ↦
        ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) hi hij)

private lemma beta_le_max_betaNeg_betaPos (w : ℤ → 𝕜) :
    (⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) ≤
      max (betaNeg w) (max (betaPos w) (betaNeg w * betaPos w)) := by
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  by_cases hi : 0 ≤ i
  · exact (prod_Icc_le_betaPos hi hij).trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases hj : j ≤ -1
    · exact (prod_Icc_le_betaNeg hij hj).trans (le_max_left _ _)
    · have hi1 : i ≤ -1 := by omega
      have hj0 : 0 ≤ j := by omega
      rw [← prod_Icc_int_split (fun k ↦ (‖w k‖₊ : ℝ≥0∞)) hi1 (by omega : (-1 : ℤ) ≤ j),
        show (-1 + 1 : ℤ) = 0 by omega]
      exact (mul_le_mul' (prod_Icc_le_betaNeg hi1 le_rfl) (prod_Icc_le_betaPos le_rfl hj0)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

private lemma subset_iSup_tail_lt_top_of_betaPos_lt_top {w : ℤ → 𝕜}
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
      · exact (prod_Icc_le_betaPos (le_max_right i 0) hmj).trans (le_max_right _ _)
      · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]; exact le_max_left _ _
    exact mul_le_mul' hleft hright
  exact hbound.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (max_lt ENNReal.one_lt_top hbpos))

private lemma tendsto_biShift_tail_from_k {w : ℤ → 𝕜} (k : ℤ)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0)) (i : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∏ r ∈ Finset.Icc (-k + (i : ℤ) + 1 - (n : ℤ)) (-k + (i : ℤ)), (‖w r‖₊ : ℝ≥0∞))
      atTop (nhds 0) := by
  let c : ℝ≥0∞ := ∏ r ∈ Finset.Icc (-k + 1) (-k + (i : ℤ)), (‖w r‖₊ : ℝ≥0∞)
  let N₀ : ℕ := i + (1 - k).toNat + 1
  let offset : ℕ := if 1 ≤ k then k.toNat else 1
  have hmul : Tendsto (fun n : ℕ ↦
      (∏ r ∈ Finset.Icc (-((n + offset : ℕ) : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) * c) atTop (nhds 0) :=
    tendsto_ennreal_mul_const_zero (hlim.comp (tendsto_add_atTop_nat offset))
      (prod_ennreal_coe_lt_top _ _)
  rw [← tendsto_add_atTop_iff_nat N₀]; refine hmul.congr fun n ↦ ?_
  have hle : -((n + offset : ℕ) : ℤ) ≤ -k := by dsimp only [offset]; split_ifs <;> omega
  have hleft_eq : -((n + offset : ℕ) : ℤ) = -k + (i : ℤ) + 1 - ((n + N₀ : ℕ) : ℤ) := by
    dsimp only [N₀, offset]; split_ifs <;> omega
  dsimp only [c, Function.comp_def]
  rw [prod_Icc_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) hle (by omega), hleft_eq]

private lemma iSup_Icc_eq_top_of_mainLYCX_unb {w : ℤ → 𝕜} {B : ℕ → Set ℤ}
    (hBunb : (⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
      ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' B p.1)) = ⊤) :
    (⨆ (i : ℤ) (j : ℤ) (_ : i ≤ j), ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) = ⊤ := by
  by_contra hne
  refine not_le_of_gt (lt_top_iff_ne_top.mpr hne) (hBunb ▸ iSup_le fun p ↦
    subsetSupNormENNReal_le_iff.mpr fun x _ ↦ ?_)
  rw [coe_nnnorm_wIter_int_Icc]
  exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : i ≤ j),
    ∏ k ∈ Finset.Icc i j, (‖w k‖₊ : ℝ≥0∞)) x (x + (p.2 : ℤ)) |>.trans'
      (le_iSup (fun (_ : x ≤ x + (p.2 : ℤ)) ↦
        ∏ k ∈ Finset.Icc x (x + (p.2 : ℤ)), (‖w k‖₊ : ℝ≥0∞)) (by omega))

/-- **Full characterization of Li--Yorke chaos for bilateral weighted shifts on $C_0(\mathbb{Z})$**
(`\ref{RemarkLYCX}`): without assuming nonvanishing weights, $B_w$ is Li--Yorke chaotic if and
only if either (I) $\beta^+ = \infty$ and $\liminf_{n \to \infty} |w_{-n} \cdots w_{-k}| = 0$ for
some $k \in \mathbb{Z}$, or (II) $\beta^+ < \infty$, $\beta^- = \infty$, and
$\liminf_{n \to \infty} |w_{-n} \cdots w_{-k}| = 0$ for all $k \ge 1$. -/
theorem remarkLYCX (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    IsLiYorkeChaotic (c0BiShiftOp w hwb) ↔
      (betaPos w = ⊤ ∧ ∃ k : ℤ, Filter.liminf
        (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) atTop = 0) ∨
      (betaPos w < ⊤ ∧ betaNeg w = ⊤ ∧ ∀ k : ℕ, 1 ≤ k → Filter.liminf
        (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞)) atTop = 0) := by
  constructor
  · intro hLY
    rw [c0BiShiftOp_def, mainLYCX_ennreal] at hLY
    obtain ⟨B, _, ⟨n, hn_mono, _, hA⟩, hBunb⟩ := hLY
    let Ball : Set ℤ := ⋃ i : ℕ, B i
    have hNotes1 : ∀ ℓ ∈ Ball, Filter.liminf
        (fun m : ℕ ↦ ∏ r ∈ Finset.Icc (-(m : ℤ)) (-1 + ℓ), (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
      rintro ℓ hℓ; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hℓ
      have hlim_ℓ : Tendsto (fun j : ℕ ↦
          ∏ r ∈ Finset.Icc (ℓ - (n j : ℤ)) (-1 + ℓ), (‖w r‖₊ : ℝ≥0∞)) atTop (nhds 0) := by
        simpa only [int_Ico_eq_Icc_sub_one, show ℓ - 1 = -1 + ℓ by omega] using
          tendsto_Ico_of_tendsto_preimage hi (hA i)
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop ℓ.toNat))
      let mSeq : ℕ → ℕ := fun j ↦ ((n (j + J) : ℤ) - ℓ).toNat
      have hmSeq : Tendsto mSeq atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun N ↦
          (hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (N + ℓ.toNat))).mono
            fun j hj ↦ ?_
        have hmono := hn_mono.monotone (Nat.le_add_right j J)
        change N ≤ ((n (j + J) : ℤ) - ℓ).toNat; omega
      refine liminf_ennreal_eq_zero_of_subseq hmSeq ((hlim_ℓ.comp (tendsto_add_atTop_nat J)).congr
        fun j ↦ ?_)
      have hnj := hJ (j + J) (Nat.le_add_left J j)
      dsimp only [mSeq, Function.comp_def]; congr 2; omega
    have hbeta := iSup_Icc_eq_top_of_mainLYCX_unb hBunb
    obtain ⟨i_ne, ℓ₀, hℓ₀⟩ := exists_nonempty_of_mainLYCX_unb hBunb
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
        exact not_le_of_gt hlt_max (hbeta ▸ beta_le_max_betaNeg_betaPos w)
      refine Or.inr ⟨hbpos_lt, hbneg, fun k hk1 ↦ ?_⟩
      by_cases hbdd : BddBelow Ball
      · obtain ⟨b₀, hb₀⟩ := hbdd
        obtain ⟨m, hmB, hm_min⟩ := Int.exists_least_of_bdd ⟨b₀, fun z hz ↦ hb₀ hz⟩ hBall_ne
        have hNotes3 : ∀ t : ℤ, t < m → w t ≠ 0 := fun t htm hwt ↦ by
          refine not_le_of_gt (subset_iSup_tail_lt_top_of_betaPos_lt_top hwb hbpos_lt t)
            (hBunb ▸ iSup_le fun p ↦ subsetSupNormENNReal_le_iff.mpr fun x hx ↦ ?_)
          have hmk : m ≤ x + ((p.2 + 1 : ℕ) : ℤ) := hm_min _ (Set.mem_iUnion.mpr ⟨p.1, by
            simpa only [Set.mem_preimage, int_add_one_iterate] using hx⟩)
          rw [coe_nnnorm_wIter_int_Icc]
          by_cases hxt : x ≤ t
          · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hxt, by omega⟩) (by simp [hwt])]
            exact bot_le
          · exact le_iSup₂ (f := fun i j ↦ ⨆ (_ : t < i) (_ : i ≤ j),
              ∏ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞)) x (x + (p.2 : ℤ)) |>.trans'
                (le_iSup₂ (f := fun (_ : t < x) (_ : x ≤ x + (p.2 : ℤ)) ↦
                  ∏ r ∈ Finset.Icc x (x + (p.2 : ℤ)), (‖w r‖₊ : ℝ≥0∞)) (by omega) (by omega))
        have hlim_m := hNotes1 m hmB
        by_cases hmk : -1 + m ≤ -(k : ℤ)
        · have hmul := liminf_ennreal_mul_const_zero hlim_m
            (prod_ennreal_coe_lt_top (Finset.Icc m (-(k : ℤ))) w)
          refine (Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨(1 - m).toNat, fun n hn ↦ by
            have hsplit := prod_Icc_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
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
            exact prod_Icc_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
              (m := -(k : ℤ)) (b := -1 + m) (by omega) hkm.le
          exact liminf_ennreal_of_mul_const_zero hmul
            (prod_ennreal_coe_pos _ fun r hr ↦
              hNotes3 r (by have := (Finset.mem_Icc.mp hr).2; omega))
            (prod_ennreal_coe_lt_top _ _)
      · rw [not_bddBelow_iff] at hbdd
        obtain ⟨ℓ, hℓB, hℓ_lt⟩ := hbdd (-(k : ℤ) + 1)
        have hmul := liminf_ennreal_mul_const_zero (hNotes1 ℓ hℓB)
          (prod_ennreal_coe_lt_top (Finset.Icc ℓ (-(k : ℤ))) w)
        refine (Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨(1 - ℓ).toNat, fun n hn ↦ by
          have hsplit := prod_Icc_int_split (fun r ↦ (‖w r‖₊ : ℝ≥0∞)) (a := -(n : ℤ))
            (m := -1 + ℓ) (b := -(k : ℤ)) (by omega) (by omega)
          rw [show (-1 + ℓ + 1 : ℤ) = ℓ by omega] at hsplit
          exact hsplit.symm⟩)).trans hmul
  · rintro (⟨hbpos, k, hinf⟩ | ⟨_, hbneg, hall⟩)
    · by_cases hsup : 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞)) atTop
      · have := uncountable_of_rcLike 𝕜
        exact (isSemiIrregularVector_single_of_liminf_eq_zero_of_pos_limsup w hwb k
          hinf hsup).isLiYorkeChaotic
      · push Not at hsup
        have hlim : Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-k), (‖w r‖₊ : ℝ≥0∞))
            atTop (nhds 0) :=
          ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
            (Filter.eventually_lt_of_limsup_lt (hsup.trans_lt hε)).mono fun _ h ↦ h.le
        rw [c0BiShiftOp_def, mainLYCX_ennreal]
        refine ⟨fun i ↦ ({-k + (i : ℤ) + 1} : Set ℤ), fun i ↦ ⟨isOpen_discrete _, ?_⟩,
          ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
            fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
        · simpa only [isClosed_singleton.closure_eq] using isCompact_singleton
        · simp_rw [subsetSupNormENNReal_int_singleton, int_Ico_eq_Icc_sub_one, add_sub_cancel_right]
          exact (tendsto_biShift_tail_from_k k hlim i).comp (tendsto_add_atTop_nat 1)
        · by_contra hne
          let C := ⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
            ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({-k + (p.1 : ℤ) + 1} : Set ℤ))
          obtain ⟨M₀, hM₀⟩ := hwb
          let M : ℝ≥0∞ := ENNReal.ofReal (max M₀ 1)
          have hM1 : (1 : ℝ≥0∞) ≤ M := by
            dsimp only [M]; rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_max_right M₀ 1)
          have hwM : ∀ r : ℤ, (‖w r‖₊ : ℝ≥0∞) ≤ M := fun r ↦ by
            rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            exact ENNReal.ofReal_le_ofReal ((hM₀ ⟨r, rfl⟩).trans (le_max_left M₀ 1))
          have hbound : betaPos w ≤ max C (M ^ (-k).toNat) := by
            rw [betaPos_def]; refine iSup_le fun i₀ ↦ iSup_le fun j₀ ↦ iSup_le fun hi₀ ↦
              iSup_le fun hij ↦ ?_
            by_cases hj : -k ≤ j₀
            · let i := (j₀ + k).toNat; let m := (j₀ - i₀).toNat
              have hle := le_iSup (fun p : ℕ × ℕ ↦ subsetSupNormENNReal
                (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
                ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({-k + (p.1 : ℤ) + 1} : Set ℤ))) (i, m)
              rw [subsetSupNormENNReal_int_singleton, int_Ico_eq_Icc_sub_one] at hle
              refine le_trans (le_of_eq ?_) (hle.trans (le_max_left _ _))
              congr 2 <;> [dsimp only [i, m]; dsimp only [i]] <;> omega
            · calc ∏ r ∈ Finset.Icc i₀ j₀, (‖w r‖₊ : ℝ≥0∞)
                  ≤ ∏ _r ∈ Finset.Icc i₀ j₀, M := Finset.prod_le_prod fun r _ ↦ hwM r
                _ = M ^ (Finset.Icc i₀ j₀).card := Finset.prod_const _
                _ ≤ M ^ (-k).toNat := pow_le_pow_right₀ hM1 (by rw [Int.card_Icc]; omega)
                _ ≤ max C (M ^ (-k).toNat) := le_max_right _ _
          exact not_le_of_gt (max_lt (lt_top_iff_ne_top.mpr hne)
            (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (hbpos ▸ hbound)
    · by_cases hsup : ∃ k : ℕ, 1 ≤ k ∧ 0 < Filter.limsup
          (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞)) atTop
      · obtain ⟨k, hk1, hk_sup⟩ := hsup
        have := uncountable_of_rcLike 𝕜
        exact (isSemiIrregularVector_single_of_liminf_eq_zero_of_pos_limsup w hwb (k : ℤ)
          (hall k hk1) hk_sup).isLiYorkeChaotic
      · push Not at hsup
        have hall_lim : ∀ k : ℕ, 1 ≤ k →
            Tendsto (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(k : ℤ)), (‖w r‖₊ : ℝ≥0∞))
              atTop (nhds 0) := fun k hk1 ↦
          ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
            (Filter.eventually_lt_of_limsup_lt ((hsup k hk1).trans_lt hε)).mono fun _ h ↦ h.le
        rw [c0BiShiftOp_def, mainLYCX_ennreal]
        refine ⟨fun i ↦ ({-(i : ℤ)} : Set ℤ), fun i ↦ ⟨isOpen_discrete _, ?_⟩,
          ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
            fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, ?_⟩
        · simpa only [isClosed_singleton.closure_eq] using isCompact_singleton
        · simp_rw [subsetSupNormENNReal_int_singleton, int_Ico_eq_Icc_sub_one]
          refine ((hall_lim (i + 1) (by omega)).comp (tendsto_add_atTop_nat (i + 1))).congr
            fun j ↦ ?_
          dsimp only [Function.comp_def]
          rw [show -((j + (i + 1) : ℕ) : ℤ) = -(i : ℤ) - ((j + 1 : ℕ) : ℤ) by omega,
            show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 by omega]
        · by_contra hne
          let C := ⨆ p : ℕ × ℕ, subsetSupNormENNReal (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
            ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({-(p.1 : ℤ)} : Set ℤ))
          have hbound : betaNeg w ≤ C := by
            rw [betaNeg_def]; refine iSup_le fun i₀ ↦ iSup_le fun j₀ ↦ iSup_le fun hij ↦
              iSup_le fun hj ↦ ?_
            let i := (-j₀ - 1).toNat; let m := (j₀ - i₀).toNat
            have hle := le_iSup (fun p : ℕ × ℕ ↦ subsetSupNormENNReal
              (wIter w (fun x : ℤ ↦ x + 1) (p.2 + 1))
              ((fun x : ℤ ↦ x + 1)^[p.2 + 1] ⁻¹' ({-(p.1 : ℤ)} : Set ℤ))) (i, m)
            rw [subsetSupNormENNReal_int_singleton, int_Ico_eq_Icc_sub_one] at hle
            refine le_trans (le_of_eq ?_) hle
            congr 2 <;> [dsimp only [i, m]; dsimp only [i]] <;> omega
          exact not_le_of_gt (lt_top_iff_ne_top.mpr hne) (hbneg ▸ hbound)

end RemarkLYCX

section Witnesses

private lemma bddAbove_const_norm {ι : Type*} (c : ℝ) :
    BddAbove (Set.range fun _ : ι ↦ ‖c‖) := ⟨‖c‖, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- Positive unilateral witness: the constant weight $w_n = 2$ yields a Li--Yorke chaotic
unilateral shift on $C_0(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isLiYorkeChaotic_c0UniShiftOp :
    ∃ (w : ℕ → ℝ) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      IsLiYorkeChaotic (c0UniShiftOp w hwb) := by
  refine ⟨fun _ ↦ 2, bddAbove_const_norm 2, (corLYCX1 _ _).mpr ?_⟩
  rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
  have hle : (∏ k ∈ Finset.Icc 0 m, ‖(2 : ℝ)‖) ≤ C := hC ⟨⟨(0, m), Nat.zero_le m⟩, rfl⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
      (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
  simp only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Finset.prod_const,
    Nat.card_Icc, tsub_zero] at hle
  linarith

/-- Negative unilateral witness: the constant weight $w_n = 1$ yields a non-Li--Yorke chaotic
unilateral shift on $C_0(\mathbb{N}, \mathbb{R})$. -/
theorem exists_not_isLiYorkeChaotic_c0UniShiftOp :
    ∃ (w : ℕ → ℝ) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      ¬ IsLiYorkeChaotic (c0UniShiftOp w hwb) := by
  refine ⟨fun _ ↦ 1, bddAbove_const_norm 1, ?_⟩
  rw [corLYCX1]; push Not; exact ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩

private noncomputable def witnessCaseIIWeight (r : ℤ) : ℝ :=
  if 0 ≤ r then 1
  else if ∃ k ≤ (-r).toNat, (-r).toNat = 2 ^ k then (1 / 4 : ℝ) ^ (-r).toNat
  else 2

private lemma witnessCaseIIWeight_pos (r : ℤ) : 0 < witnessCaseIIWeight r := by
  dsimp only [witnessCaseIIWeight]; split_ifs
  · exact zero_lt_one
  · exact pow_pos (by norm_num) _
  · norm_num

private lemma witnessCaseIIWeight_le_two (r : ℤ) : witnessCaseIIWeight r ≤ 2 := by
  dsimp only [witnessCaseIIWeight]; split_ifs
  · norm_num
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
  · norm_num

private lemma witnessCaseIIWeight_neg_two_pow (k : ℕ) :
    ‖witnessCaseIIWeight (-((2 ^ k : ℕ) : ℤ))‖ = (1 / 4 : ℝ) ^ (2 ^ k) := by
  have hpos1 : ¬ (0 : ℤ) ≤ -((2 ^ k : ℕ) : ℤ) := by
    have := Nat.one_le_pow k 2 (by norm_num); omega
  have hnat : (-(-((2 ^ k : ℕ) : ℤ))).toNat = 2 ^ k := by rw [neg_neg, Int.toNat_natCast]
  have hex : ∃ t ≤ (-(-((2 ^ k : ℕ) : ℤ))).toNat,
      (-(-((2 ^ k : ℕ) : ℤ))).toNat = 2 ^ t :=
    ⟨k, hnat.symm ▸ (Nat.lt_two_pow_self (n := k)).le, hnat⟩
  dsimp only [witnessCaseIIWeight]
  rw [ite_eq_right_iff.mpr (by exact fun h ↦ absurd h hpos1),
    ite_eq_left_iff.mpr (by exact fun h ↦ absurd hex h), hnat,
    Real.norm_of_nonneg (by positivity)]

private lemma nat_add_one_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    calc m + 1 + 1 ≤ 2 ^ m + 1 := by omega
      _ ≤ 2 ^ m + 2 ^ m := by gcongr; exact Nat.one_le_pow m 2 (by norm_num)
      _ = 2 ^ (m + 1) := by ring

/-- Positive bilateral witness in case (I) of `remarkLYCX`: $w_n = 1/2$ for $n < 0$ and
$w_n = 2$ for $n \ge 0$ gives positive weights with $\beta^+ = \infty$ and Li--Yorke chaos. -/
theorem exists_isLiYorkeChaotic_c0BiShiftOp_caseI :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      (∀ n : ℤ, 0 < w n) ∧ betaPos w = ⊤ ∧ IsLiYorkeChaotic (c0BiShiftOp w hwb) := by
  let w : ℤ → ℝ := fun n ↦ if n < 0 then (1 / 2 : ℝ) else 2
  have hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only [w]; split_ifs <;> norm_num⟩
  have hbpos : betaPos w = ⊤ := by
    refine top_unique (le_of_forall_lt fun x hx ↦ ?_)
    rcases eq_or_ne x ⊤ with rfl | htop
    · exact absurd hx (lt_irrefl _)
    · obtain ⟨m, hm⟩ := exists_nat_gt x.toReal
      have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
          (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
      have hprod : ∏ r ∈ Finset.Icc (0 : ℤ) (m : ℤ), ‖w r‖ = (2 : ℝ) ^ (m + 1) := by
        have h1 : ∀ r ∈ Finset.Icc (0 : ℤ) (m : ℤ), ‖w r‖ = 2 := fun r hr ↦ by
          have := (Finset.mem_Icc.mp hr).1
          dsimp only [w]; rw [ite_eq_right_iff.mpr (by omega)]; norm_num
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc, sub_zero,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
      have hle : x < ∏ r ∈ Finset.Icc (0 : ℤ) (m : ℤ), (‖w r‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ofReal_prod_norm_eq, hprod]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity)
          (hm.trans hpow))).mpr (hm.trans hpow)
      exact hle.trans_le (prod_Icc_le_betaPos le_rfl (by omega))
  have hinf : Filter.liminf (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ),
      (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := by
    have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact (hpow.congr fun n ↦ by
      rw [← ofReal_prod_norm_eq]; congr 1
      have h1 : ∀ r ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), ‖w r‖ = 1 / 2 := fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).2
        dsimp only [w]; rw [ite_eq_left_iff.mpr (by omega)]; norm_num
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc]; congr 1; omega).liminf_eq
  exact ⟨w, hwb, fun n ↦ by dsimp only [w]; split_ifs <;> positivity, hbpos,
    (remarkLYCX w hwb).mpr (Or.inl ⟨hbpos, 1, hinf⟩)⟩

/-- Positive bilateral witness in case (II) of `remarkLYCX`: positive bounded weights with
$\beta^+ = 1 < \infty$, $\beta^- = \infty$, and $\liminf |w_{-n}\cdots w_{-k}| = 0$ for all
$k \ge 1$, giving a Li--Yorke chaotic bilateral shift. -/
theorem exists_isLiYorkeChaotic_c0BiShiftOp_caseII :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      (∀ n : ℤ, 0 < w n) ∧ betaPos w < ⊤ ∧ betaNeg w = ⊤ ∧
        IsLiYorkeChaotic (c0BiShiftOp w hwb) := by
  have hwb : BddAbove (Set.range fun n : ℤ ↦ ‖witnessCaseIIWeight n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only
    rw [Real.norm_of_nonneg (witnessCaseIIWeight_pos n).le]; exact witnessCaseIIWeight_le_two n⟩
  have hbpos : betaPos witnessCaseIIWeight ≤ 1 := by
    rw [betaPos_def]; refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hi ↦ iSup_le fun _ ↦ ?_
    have h1 : ∀ r ∈ Finset.Icc i j, (‖witnessCaseIIWeight r‖₊ : ℝ≥0∞) = 1 := fun r hr ↦ by
      have hr0 : 0 ≤ r := hi.trans (Finset.mem_Icc.mp hr).1
      simp [witnessCaseIIWeight, hr0]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, one_pow]
  have hbneg : betaNeg witnessCaseIIWeight = ⊤ := by
    refine top_unique (le_of_forall_lt fun x hx ↦ ?_)
    rcases eq_or_ne x ⊤ with rfl | htop
    · exact absurd hx (lt_irrefl _)
    · obtain ⟨k₀, hk₀⟩ := exists_nat_gt x.toReal
      let k : ℕ := max k₀ 2
      have hk2 : 2 ≤ k := le_max_right k₀ 2
      have hpow : (k : ℝ) < (2 : ℝ) ^ (2 ^ k - 1) := by
        have hk_le : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow hk2
        exact_mod_cast lt_of_lt_of_le (Nat.lt_two_pow_self (n := k))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hle_pow : 2 ^ k + 2 ≤ 2 ^ (k + 1) := by
        have := Nat.le_self_pow (by omega : k ≠ 0) 2; rw [pow_succ]; omega
      let i : ℤ := -((2 ^ (k + 1) - 1 : ℕ) : ℤ); let j : ℤ := -((2 ^ k + 1 : ℕ) : ℤ)
      have hprod : ∏ r ∈ Finset.Icc i j, ‖witnessCaseIIWeight r‖ = (2 : ℝ) ^ (2 ^ k - 1) := by
        have h2 : ∀ r ∈ Finset.Icc i j, ‖witnessCaseIIWeight r‖ = 2 := fun r hr ↦ by
          obtain ⟨hri, hrj⟩ := Finset.mem_Icc.mp hr
          have hr0 : ¬ 0 ≤ r := by dsimp only [j] at hrj; omega
          have hno : ¬ ∃ m ≤ (-r).toNat, (-r).toNat = 2 ^ m := by
            rintro ⟨m, _, hm⟩
            have hr_lo : 2 ^ k < (-r).toNat := by dsimp only [j] at hrj; omega
            have hr_hi : (-r).toNat < 2 ^ (k + 1) := by dsimp only [i] at hri; omega
            rcases le_or_gt m k with hmk | hmk
            · exact absurd (hm ▸ hr_lo) (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) hmk))
            · exact absurd (hm ▸ hr_hi) (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) hmk))
          simp [witnessCaseIIWeight, hr0, hno]
        rw [Finset.prod_congr rfl h2, Finset.prod_const, Int.card_Icc]
        congr 1; dsimp only [i, j]; rw [pow_succ]; omega
      have hlt : x < ∏ r ∈ Finset.Icc i j, (‖witnessCaseIIWeight r‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ofReal_prod_norm_eq, hprod]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          ((hk₀.trans_le (by exact_mod_cast le_max_left k₀ 2)).trans hpow)
      exact hlt.trans_le (prod_Icc_le_betaNeg (by dsimp only [i, j]; omega)
        (by dsimp only [j]; have := Nat.one_le_pow k 2 (by norm_num); omega))
  have hall : ∀ m : ℕ, 1 ≤ m → Filter.liminf (fun n : ℕ ↦
      ∏ r ∈ Finset.Icc (-(n : ℤ)) (-(m : ℤ)), (‖witnessCaseIIWeight r‖₊ : ℝ≥0∞)) atTop = 0 := by
    intro m hm1; rw [liminf_ennreal_eq_zero_iff]; intro ε hε; rw [Filter.frequently_atTop]; intro N
    have htend : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.lt_two_pow_self (n := n)).le⟩
    have hlim2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 ^ k))) atTop (nhds 0) := by
      have h := ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp htend)
      rwa [ENNReal.ofReal_zero] at h
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim2.eventually (Iio_mem_nhds hε))
    let k := max K (max N m)
    have hk_ge : m ≤ 2 ^ k := (le_trans (le_max_right N m) (le_max_right K _)).trans
      (Nat.lt_two_pow_self (n := k)).le
    have hkN : N ≤ 2 ^ k := (le_trans (le_max_left N m) (le_max_right K _)).trans
      (Nat.lt_two_pow_self (n := k)).le
    refine ⟨2 ^ k, hkN, lt_of_le_of_lt ?_ (hK k (le_max_left K _))⟩
    rw [← ofReal_prod_norm_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hmem : -((2 ^ k : ℕ) : ℤ) ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ)) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hrest : ∏ r ∈ (Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ))).erase (-((2 ^ k : ℕ) : ℤ)),
        ‖witnessCaseIIWeight r‖ ≤ (2 : ℝ) ^ (2 ^ k) := by
      calc ∏ r ∈ (Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ))).erase (-((2 ^ k : ℕ) : ℤ)),
            ‖witnessCaseIIWeight r‖
          ≤ ∏ _r ∈ (Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ))).erase (-((2 ^ k : ℕ) : ℤ)),
              (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ by
            rw [Real.norm_of_nonneg (witnessCaseIIWeight_pos r).le]
            exact witnessCaseIIWeight_le_two r
        _ = (2 : ℝ) ^
              ((Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ))).erase (-((2 ^ k : ℕ) : ℤ))).card :=
            Finset.prod_const _
        _ ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) (by
            rw [Finset.card_erase_of_mem hmem, Int.card_Icc]; omega)
    calc ‖witnessCaseIIWeight (-((2 ^ k : ℕ) : ℤ))‖ *
          ∏ r ∈ (Finset.Icc (-((2 ^ k : ℕ) : ℤ)) (-(m : ℤ))).erase (-((2 ^ k : ℕ) : ℤ)),
            ‖witnessCaseIIWeight r‖
        ≤ (1 / 4 : ℝ) ^ (2 ^ k) * (2 : ℝ) ^ (2 ^ k) := mul_le_mul
          (witnessCaseIIWeight_neg_two_pow k).le hrest
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 ^ k) := by rw [← mul_pow]; norm_num
  exact ⟨witnessCaseIIWeight, hwb, witnessCaseIIWeight_pos, hbpos.trans_lt ENNReal.one_lt_top,
    hbneg, (remarkLYCX witnessCaseIIWeight hwb).mpr
      (Or.inr ⟨hbpos.trans_lt ENNReal.one_lt_top, hbneg, hall⟩)⟩

/-- Negative bilateral witness: the unweighted shift ($w_n = 1$) on $C_0(\mathbb{Z}, \mathbb{R})$
is not Li--Yorke chaotic. -/
theorem exists_not_isLiYorkeChaotic_c0BiShiftOp :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      ¬ IsLiYorkeChaotic (c0BiShiftOp w hwb) := by
  refine ⟨fun _ ↦ 1, bddAbove_const_norm 1, ?_⟩
  rw [corLYCX2 _ _ (fun _ ↦ one_ne_zero)]; rintro ⟨_, hunb⟩
  exact hunb ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩

/-- Separation witness showing that the nonvanishing assumption `hw0` in `corLYCX2` cannot be
dropped: the bounded weight $w(-1) = 0$, $w(r) = 2$ for $r \le -2$, $w(r) = 1$ for $r \ge 0$
satisfies both naive conditions of `corLYCX2` yet `c0BiShiftOp w hwb` is not Li--Yorke chaotic. -/
theorem exists_zero_weight_corLYCX2_conditions_not_liYorkeChaotic :
    ∃ (w : ℤ → ℝ) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)),
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ¬ BddAbove (Set.range fun p : {p : ℤ × ℤ // p.1 ≤ p.2} ↦
        ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖) ∧
      ¬ IsLiYorkeChaotic (c0BiShiftOp w hwb) := by
  let w : ℤ → ℝ := fun r ↦ if r = -1 then 0 else if r ≤ -2 then 2 else 1
  have hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only [w]; split_ifs <;> norm_num⟩
  have hinf : Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞))
      atTop = 0 :=
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun n (hn : 1 ≤ n) ↦
      Finset.prod_eq_zero (i := (-1 : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by norm_num⟩)
        (by simp [w])).liminf_eq
  have hunb : ¬ BddAbove (Set.range fun p : {p : ℤ × ℤ // p.1 ≤ p.2} ↦
      ∏ k ∈ Finset.Icc p.1.1 p.1.2, ‖w k‖) := by
    rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
        (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
    have hle := hC ⟨⟨(-((m + 2 : ℕ) : ℤ), -2), by omega⟩, rfl⟩
    have hprod : ∏ k ∈ Finset.Icc (-((m + 2 : ℕ) : ℤ)) (-2 : ℤ), ‖w k‖ = (2 : ℝ) ^ (m + 1) := by
      have h1 : ∀ r ∈ Finset.Icc (-((m + 2 : ℕ) : ℤ)) (-2 : ℤ), ‖w r‖ = 2 := fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).2; dsimp only [w]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; norm_num
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc]; congr 1; omega
    dsimp only at hle; rw [hprod] at hle; linarith
  refine ⟨w, hwb, hinf, hunb, ?_⟩; rw [remarkLYCX w hwb]
  have hbpos : betaPos w ≤ 1 := by
    rw [betaPos_def]; refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hi ↦ iSup_le fun _ ↦ ?_
    have h1 : ∀ r ∈ Finset.Icc i j, (‖w r‖₊ : ℝ≥0∞) = 1 := fun r hr ↦ by
      have hr0 : 0 ≤ r := hi.trans (Finset.mem_Icc.mp hr).1
      dsimp only [w]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp
    rw [Finset.prod_congr rfl h1, Finset.prod_const, one_pow]
  rintro (⟨hb_top, _⟩ | ⟨_, _, hall⟩)
  · exact not_le_of_gt ENNReal.one_lt_top (hb_top ▸ hbpos)
  · have h2 : Filter.liminf (fun n : ℕ ↦ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ),
        (‖w r‖₊ : ℝ≥0∞)) atTop = 0 := hall 2 (by omega)
    have hge : 1 ≤ Filter.liminf (fun n : ℕ ↦
        ∏ r ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (‖w r‖₊ : ℝ≥0∞)) atTop := by
      refine Filter.le_liminf_of_le (by isBoundedDefault)
        (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have h1 : ∀ r ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (1 : ℝ≥0∞) ≤ (‖w r‖₊ : ℝ≥0∞) := fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).2; dsimp only [w]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; norm_num
      calc (1 : ℝ≥0∞) = ∏ _r ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (1 : ℝ≥0∞) := by simp
        _ ≤ ∏ r ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (‖w r‖₊ : ℝ≥0∞) := Finset.prod_le_prod h1
    rw [h2] at hge; exact not_le_of_gt zero_lt_one hge

end Witnesses

end Papers.arxiv_2407_19091
