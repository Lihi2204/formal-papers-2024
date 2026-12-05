module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Alon's General Inhomogeneous Connectivity Theorem

This module formalizes Alon's general inhomogeneous random graph connectivity theorem
(`MultiGraph.tex`) unconditionally in Lean
with standard axioms, independently of the finite-type exploration machinery:

1. **Restricted edge probabilities and multi-round coupling**: `restrictProb G p` restricts
   `p : Sym2 V → unitInterval` to the edges of a host simple graph `G`. A two-graph union
   convolution identity for `SimpleGraph.inhomogeneousRandomMeasure` yields by induction a
   `T`-round i.i.d. supremum coupling representing `inhomogeneousRandomMeasure V (restrictProb G p)`
   as the pushforward of a `T`-fold product measure under `⨆ t : Fin T, H t`.
2. **Per-round connected-component contraction**: for any base graph `H₀` and independent
   increment `H`, every non-isolated component of `H₀` merges with at least one other component
   in `H₀ ⊔ H`, yielding `2 * numComponents (H₀ ⊔ H) ≤ numComponents H₀ + I(H₀, H)`. Cut-empty
   cylinder bounds and Markov's inequality then give an exponential decay factor `ρ < 7 / 8 < 1`
   on the expected excess component count `numComponents - 1`.
3. **Alon's connectivity theorem and concrete witnesses**: iterating the contraction `T` times
   gives `P(G_p connected) ≥ 1 - n ^ (-b)` for a constant `c = alonConstant b > 0` depending
   only on `b > 0`. Concrete witnesses on `Fin 2`, `Fin 4`, and `Fin 1024` verify non-vacuity.

## Main declarations

- `Papers.arxiv_2411_02898.restrictProb`, `Papers.arxiv_2411_02898.restrictProb_def`,
  `Papers.arxiv_2411_02898.restrictProb_of_mem`,
  `Papers.arxiv_2411_02898.restrictProb_of_notMem`.
- `Papers.arxiv_2411_02898.alonRho`, `Papers.arxiv_2411_02898.alonRho_def`,
  `Papers.arxiv_2411_02898.alonConstant`, `Papers.arxiv_2411_02898.alonConstant_def`,
  `Papers.arxiv_2411_02898.alonConstant_pos`.
- `Papers.arxiv_2411_02898.alon_connectivity_theorem_explicit`,
  `Papers.arxiv_2411_02898.alon_connectivity_theorem`.
- `Papers.arxiv_2411_02898.exists_alon_connectivity_witness_fin_four`,
  `Papers.arxiv_2411_02898.exists_alon_connectivity_witness_fin_two`,
  `Papers.arxiv_2411_02898.exists_alon_connectivity_theorem_inhabited`.

## Source correspondence

`MultiGraph.tex`:
- `\label{alon thm}`: `Papers.arxiv_2411_02898.alon_connectivity_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Restricted edge probabilities and cut sums -/

section RestrictedProb

/-- Restrict an edge-probability assignment `p : Sym2 V → unitInterval` to the edges of a host
graph `G : SimpleGraph V`, assigning `0` outside `G.edgeSet`. -/
noncomputable def restrictProb {V : Type*} (G : SimpleGraph V) (p : Sym2 V → unitInterval)
    (e : Sym2 V) : unitInterval :=
  @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (p e) 0

/-- Definitional unfolding of `restrictProb`. -/
theorem restrictProb_def {V : Type*} (G : SimpleGraph V) (p : Sym2 V → unitInterval)
    (e : Sym2 V) :
    restrictProb G p e = @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (p e) 0 :=
  rfl

/-- Inside `G.edgeSet`, `restrictProb G p` agrees with `p`. -/
@[simp, grind =]
theorem restrictProb_of_mem {V : Type*} {G : SimpleGraph V} {p : Sym2 V → unitInterval}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : restrictProb G p e = p e := by
  rw [restrictProb_def]
  split_ifs
  rfl

/-- Outside `G.edgeSet`, `restrictProb G p` vanishes. -/
@[simp, grind =]
theorem restrictProb_of_notMem {V : Type*} {G : SimpleGraph V} {p : Sym2 V → unitInterval}
    {e : Sym2 V} (he : e ∉ G.edgeSet) : restrictProb G p e = 0 := by
  rw [restrictProb_def]
  split_ifs
  rfl

private noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (Sym2 V) :=
  (S ×ˢ Sᶜ).image fun xy : V × V ↦ s(xy.1, xy.2)

private lemma not_isDiag_of_mem_cutEdges {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {e : Sym2 V} (he : e ∈ cutEdges S) : ¬ e.IsDiag := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  rw [Finset.mem_compl] at hy
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hy (h ▸ hx)

private lemma cutEdges_injOn {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Set.InjOn (fun xy : V × V ↦ s(xy.1, xy.2))
      ((S ×ˢ Sᶜ : Finset (V × V)) : Set (V × V)) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
  obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
  rw [Finset.mem_compl] at hy₁ hy₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (hy₂ hx₁)

private lemma sum_cutEdges_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (f : Sym2 V → ℝ) :
    ∑ e ∈ cutEdges S, f e = ∑ x ∈ S, ∑ y ∈ Sᶜ, f s(x, y) := by
  rw [cutEdges, Finset.sum_image (fun x hx y hy h ↦ cutEdges_injOn S hx hy h),
    Finset.sum_product]

private lemma sum_cutEdges_restrictProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → unitInterval) (S : Finset V) :
    ∑ e ∈ cutEdges S, (restrictProb G p e : ℝ) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ with G.Adj x y, (p s(x, y) : ℝ) := by
  rw [sum_cutEdges_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : G.Adj x y
  · have hm : s(x, y) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hadj
    rw [restrictProb_of_mem hm]
    simp [hadj]
  · have hm : s(x, y) ∉ G.edgeSet := fun h ↦ hadj ((SimpleGraph.mem_edgeSet G).mp h)
    rw [restrictProb_of_notMem hm]
    simp [hadj]

end RestrictedProb

/-! ### 2. Numerical constants for the contraction argument -/

section Constants

/-- Per-round contraction factor `(5 / 8 : ℝ) + 4 * Real.exp (-3) < 7 / 8 < 1`. -/
noncomputable def alonRho : ℝ := (5 / 8 : ℝ) + 4 * Real.exp (-3)

/-- Definitional unfolding of `alonRho`. -/
theorem alonRho_def : alonRho = (5 / 8 : ℝ) + 4 * Real.exp (-3) := rfl

/-- Universal constant `c = alonConstant b` depending only on `b : ℝ`, used in Alon's
connectivity theorem. -/
noncomputable def alonConstant (b : ℝ) : ℝ :=
  3 * ((b + 1) / (-Real.log alonRho) + 2 / Real.log 2)

/-- Definitional unfolding of `alonConstant`. -/
theorem alonConstant_def (b : ℝ) :
    alonConstant b = 3 * ((b + 1) / (-Real.log alonRho) + 2 / Real.log 2) :=
  rfl

private lemma alonRho_pos : 0 < alonRho := by
  have h : 0 < 4 * Real.exp (-3) := by positivity
  rw [alonRho_def]
  linarith

private lemma exp_neg_three_lt : Real.exp (-3) < (37 / 100 : ℝ) ^ 3 := by
  have h1 : Real.exp (-1) < 37 / 100 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (-1)) ^ 3 < (37 / 100 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos (-1)).le (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  simpa [show (3 : ℕ) * (-1 : ℝ) = -3 by norm_num] using hpow

private lemma alonRho_lt_seven_eighths : alonRho < 7 / 8 := by
  have h := exp_neg_three_lt
  rw [alonRho_def]
  linarith

private lemma alonRho_lt_one : alonRho < 1 :=
  lt_trans alonRho_lt_seven_eighths (by norm_num)

private lemma neg_log_alonRho_pos : 0 < -Real.log alonRho :=
  neg_pos.mpr (Real.log_neg alonRho_pos alonRho_lt_one)

/-- For every `b > 0`, `alonConstant b` is strictly positive. -/
theorem alonConstant_pos {b : ℝ} (hb : 0 < b) : 0 < alonConstant b := by
  rw [alonConstant_def]
  have h1 : 0 < (b + 1) / (-Real.log alonRho) := div_pos (by linarith) neg_log_alonRho_pos
  have h2 : 0 < 2 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  linarith

private noncomputable def numRounds (b : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((b + 1) * Real.log (n : ℝ) / (-Real.log alonRho)) + 1

private lemma one_le_numRounds (b : ℝ) (n : ℕ) : 1 ≤ numRounds b n :=
  Nat.le_add_left 1 _

private lemma cut_ratio_ge_three {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ alonConstant b * Real.log (n : ℝ) / (numRounds b n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  set x : ℝ := (b + 1) * Real.log (n : ℝ) / (-Real.log alonRho)
  have hx_nonneg : 0 ≤ x :=
    div_nonneg (mul_nonneg (by linarith) (le_trans hlog2.le hlog_ge)) neg_log_alonRho_pos.le
  have hT_pos : (0 : ℝ) < (numRounds b n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_numRounds b n)
  have hT_lt : (numRounds b n : ℝ) < x + 2 := by
    have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have hnum : (numRounds b n : ℝ) = (Nat.ceil x : ℝ) + 1 := by
      simp [numRounds, x]
    linarith
  have hc_ge : 3 * (x + 2) ≤ alonConstant b * Real.log (n : ℝ) := by
    rw [alonConstant_def]
    have hmul : 6 ≤ (6 / Real.log 2) * Real.log (n : ℝ) := by
      calc (6 : ℝ) = (6 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (6 / Real.log 2) * Real.log (n : ℝ) := by gcongr
    have heq : 3 * ((b + 1) / (-Real.log alonRho) + 2 / Real.log 2) * Real.log (n : ℝ) =
        3 * x + (6 / Real.log 2) * Real.log (n : ℝ) := by
      dsimp [x]; ring
    linarith
  rw [le_div_iff₀ hT_pos]
  linarith

private lemma rho_pow_numRounds_mul_le {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    alonRho ^ numRounds b n * ((n : ℝ) - 1) ≤ (n : ℝ) ^ (-b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set x : ℝ := (b + 1) * Real.log (n : ℝ) / (-Real.log alonRho)
  have hx_le_T : x ≤ (numRounds b n : ℝ) := by
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hnum : (numRounds b n : ℝ) = (Nat.ceil x : ℝ) + 1 := by simp [numRounds, x]
    linarith
  have hlog_rho_neg : Real.log alonRho < 0 := Real.log_neg alonRho_pos alonRho_lt_one
  have hT_mul : (numRounds b n : ℝ) * Real.log alonRho ≤ -(b + 1) * Real.log (n : ℝ) := by
    have h1 : (numRounds b n : ℝ) * Real.log alonRho ≤ x * Real.log alonRho :=
      mul_le_mul_of_nonpos_right hx_le_T hlog_rho_neg.le
    have hne : Real.log alonRho ≠ 0 := hlog_rho_neg.ne
    have hx_eq : x * Real.log alonRho = -(b + 1) * Real.log (n : ℝ) := by
      dsimp [x]
      field_simp [hne]
    linarith
  have hpow_le : alonRho ^ numRounds b n ≤ (n : ℝ) ^ (-(b + 1)) := by
    rw [← Real.rpow_natCast alonRho (numRounds b n),
      Real.rpow_def_of_pos alonRho_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    simpa [mul_comm] using hT_mul
  calc alonRho ^ numRounds b n * ((n : ℝ) - 1)
      ≤ alonRho ^ numRounds b n * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg alonRho_pos.le _)
    _ ≤ (n : ℝ) ^ (-(b + 1)) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_right hpow_le hn_pos.le
    _ = (n : ℝ) ^ (-(b + 1)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(b + 1) + 1) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (-b) := by congr 1; ring

end Constants

/-! ### 3. Step edge probabilities and two-graph union convolution -/

section Coupling

private noncomputable def stepProb {V : Type*} (p : Sym2 V → unitInterval) (T : ℕ)
    (e : Sym2 V) : unitInterval :=
  ⟨1 - (1 - (p e : ℝ)) ^ ((1 : ℝ) / (T : ℝ)),
    sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (p e).2.2) (sub_le_self _ (p e).2.1)
      (by positivity)),
    sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (p e).2.2) _)⟩

private lemma one_sub_stepProb_pow {V : Type*} (p : Sym2 V → unitInterval) {T : ℕ}
    (hT : 1 ≤ T) (e : Sym2 V) :
    (1 - (stepProb p T e : ℝ)) ^ T = 1 - (p e : ℝ) := by
  have h1 : 1 - (stepProb p T e : ℝ) = (1 - (p e : ℝ)) ^ ((1 : ℝ) / (T : ℝ)) := by
    simp [stepProb]
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr (p e).2.2)]
  simp [hT0]

private lemma div_le_stepProb {V : Type*} (p : Sym2 V → unitInterval) {T : ℕ} (hT : 1 ≤ T)
    (e : Sym2 V) :
    (p e : ℝ) / (T : ℝ) ≤ (stepProb p T e : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hx_nonneg : 0 ≤ (p e : ℝ) := (p e).2.1
  have hx_le : (p e : ℝ) ≤ 1 := (p e).2.2
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hdiv_le : (p e : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr (hx_le.trans hT1)
  have hbern : 1 - (p e : ℝ) ≤ (1 - (p e : ℝ) / (T : ℝ)) ^ T := by
    have hge : (-1 : ℝ) ≤ 1 - (p e : ℝ) / (T : ℝ) := by linarith
    have hb := one_add_mul_sub_le_pow hge T
    have hEq : 1 + (T : ℝ) * (1 - (p e : ℝ) / (T : ℝ) - 1) = 1 - (p e : ℝ) := by
      field_simp [hT0]
      ring
    linarith
  have hpow : (1 - (stepProb p T e : ℝ)) ^ T ≤ (1 - (p e : ℝ) / (T : ℝ)) ^ T := by
    rw [one_sub_stepProb_pow p hT e]
    exact hbern
  have hroot : 1 - (stepProb p T e : ℝ) ≤ 1 - (p e : ℝ) / (T : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega : T ≠ 0) (sub_nonneg.mpr hdiv_le) hpow
  linarith

private noncomputable def unionProb {V : Type*} (q₁ q₂ : Sym2 V → unitInterval)
    (e : Sym2 V) : unitInterval :=
  ⟨1 - (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ)),
    sub_nonneg.mpr (by
      calc (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ))
          ≤ 1 * 1 := mul_le_mul (sub_le_self _ (q₁ e).2.1) (sub_le_self _ (q₂ e).2.1)
            (sub_nonneg.mpr (q₂ e).2.2) (by norm_num)
        _ = 1 := mul_one 1),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr (q₁ e).2.2) (sub_nonneg.mpr (q₂ e).2.2))⟩

private noncomputable def powProb {V : Type*} (q : Sym2 V → unitInterval) (k : ℕ)
    (e : Sym2 V) : unitInterval :=
  ⟨1 - (1 - (q e : ℝ)) ^ k,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (q e).2.2) (sub_le_self _ (q e).2.1)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr (q e).2.2) k)⟩

private lemma powProb_zero {V : Type*} (q : Sym2 V → unitInterval) :
    powProb q 0 = fun _ ↦ 0 := by
  ext e
  simp [powProb]

private lemma powProb_succ {V : Type*} (q : Sym2 V → unitInterval) (k : ℕ) :
    powProb q (k + 1) = unionProb q (powProb q k) := by
  ext e
  simp [powProb, unionProb, pow_succ']

private lemma powProb_stepProb_eq {V : Type*} (p : Sym2 V → unitInterval) {T : ℕ} (hT : 1 ≤ T) :
    powProb (stepProb p T) T = p := by
  ext e
  simp [powProb, one_sub_stepProb_pow p hT e]

private lemma measurable_sup_prod {V : Type*} :
    Measurable (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) :=
  SimpleGraph.measurable_iff_adj.mpr fun u v ↦ by
    simp only [SimpleGraph.sup_adj]
    exact (SimpleGraph.measurable_iff_adj.mp measurable_fst u v).or
      (SimpleGraph.measurable_iff_adj.mp measurable_snd u v)

private lemma iSup_fin_succ {V : Type*} {k : ℕ} (H : Fin (k + 1) → SimpleGraph V) :
    (⨆ t : Fin (k + 1), H t) = H 0 ⊔ ⨆ j : Fin k, H j.succ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ ?_
    refine Fin.cases le_sup_left (fun j ↦ le_sup_of_le_right (le_iSup (fun i ↦ H i.succ) j)) t
  · exact sup_le (le_iSup H 0) (iSup_le fun j ↦ le_iSup H j.succ)

private lemma measurable_iSup_fin {V : Type*} (k : ℕ) :
    Measurable (fun H : Fin k → SimpleGraph V ↦ ⨆ t : Fin k, H t) := by
  induction k with
  | zero =>
    have heq : (fun H : Fin 0 → SimpleGraph V ↦ ⨆ t : Fin 0, H t) = fun _ ↦ ⊥ := by
      funext H; simp
    rw [heq]
    exact measurable_const
  | succ k ih =>
    have heq : (fun H : Fin (k + 1) → SimpleGraph V ↦ ⨆ t : Fin (k + 1), H t) =
        fun H ↦ H 0 ⊔ ⨆ j : Fin k, H j.succ := funext iSup_fin_succ
    rw [heq]
    have h0 : Measurable (fun H : Fin (k + 1) → SimpleGraph V ↦ H 0) :=
      measurable_pi_apply (0 : Fin (k + 1))
    have htail : Measurable (fun H : Fin (k + 1) → SimpleGraph V ↦ fun j : Fin k ↦ H j.succ) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ
    exact measurable_sup_prod.comp (h0.prodMk (ih.comp htail))

private noncomputable def edgeFin {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  (nonDiagSym2Finset V).filter (· ∈ G.edgeSet)

private lemma mem_edgeFin_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFin G ↔ e ∈ G.edgeSet := by
  classical
  simp only [edgeFin, Finset.mem_filter, mem_nonDiagSym2Finset_iff]
  convert (⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩ :
    (¬ e.IsDiag ∧ e ∈ G.edgeSet) ↔ e ∈ G.edgeSet)

private lemma edgeFin_subset_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    edgeFin G ⊆ nonDiagSym2Finset V := fun _ he ↦
  mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp he))

private lemma edgeFin_mono {V : Type*} [Fintype V]
    {H G : SimpleGraph V} (h : H ≤ G) :
    edgeFin H ⊆ edgeFin G := fun _ he ↦
  mem_edgeFin_iff.mpr (edgeSet_mono h (mem_edgeFin_iff.mp he))

private lemma sup_eq_iff_cylinders {V : Type*} [Fintype V] [DecidableEq V]
    (G H₁ H₂ : SimpleGraph V) (hH₂ : H₂ ≤ G) :
    H₁ ⊔ H₂ = G ↔
      (∀ e ∈ edgeFin G \ edgeFin H₂, e ∈ H₁.edgeSet) ∧
        (∀ e ∈ nonDiagSym2Finset V \ edgeFin G, e ∉ H₁.edgeSet) := by
  constructor
  · intro hsup
    refine ⟨fun e he ↦ ?_, fun e he h1 ↦ ?_⟩
    · obtain ⟨heG, he2⟩ := Finset.mem_sdiff.mp he
      have heG' : e ∈ (H₁ ⊔ H₂).edgeSet := hsup ▸ (mem_edgeFin_iff.mp heG)
      rw [edgeSet_sup, Set.mem_union] at heG'
      exact heG'.resolve_right fun h ↦ he2 (mem_edgeFin_iff.mpr h)
    · obtain ⟨_, heG⟩ := Finset.mem_sdiff.mp he
      have hmem : e ∈ (H₁ ⊔ H₂).edgeSet := by simp [h1]
      rw [hsup] at hmem
      exact heG (mem_edgeFin_iff.mpr hmem)
  · rintro ⟨hA, hB⟩
    rw [← edgeSet_inj]
    ext e
    rw [edgeSet_sup, Set.mem_union]
    constructor
    · rintro (h1 | h2)
      · by_contra hnot
        have hnd : e ∈ nonDiagSym2Finset V :=
          mem_nonDiagSym2Finset_iff.mpr (H₁.not_isDiag_of_mem_edgeSet h1)
        exact hB e (Finset.mem_sdiff.mpr ⟨hnd, by simpa [mem_edgeFin_iff] using hnot⟩) h1
      · exact edgeSet_mono hH₂ h2
    · intro heG
      by_cases h2 : e ∈ H₂.edgeSet
      · exact Or.inr h2
      · exact Or.inl (hA e (Finset.mem_sdiff.mpr
          ⟨mem_edgeFin_iff.mpr heG, by simpa [mem_edgeFin_iff] using h2⟩))

private noncomputable def subgraphEquivPowerset {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    {H : SimpleGraph V // H ≤ G} ≃ (edgeFin G).powerset where
  toFun H := ⟨edgeFin H.1, Finset.mem_powerset.mpr (edgeFin_mono H.2)⟩
  invFun E := ⟨fromEdgeSet (E.1 : Set (Sym2 V)), by
    intro u v hadj
    rw [fromEdgeSet_adj] at hadj
    exact (SimpleGraph.mem_edgeSet G).mp
      (mem_edgeFin_iff.mp (Finset.mem_powerset.mp E.2 hadj.1))⟩
  left_inv H := Subtype.ext <| by
    rw [← edgeSet_inj]
    ext e
    simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, mem_edgeFin_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, H.1.not_isDiag_of_mem_edgeSet h⟩⟩
  right_inv E := Subtype.ext <| by
    ext e
    rw [mem_edgeFin_iff]
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    have heG : s(u, v) ∈ G.edgeSet := mem_edgeFin_iff.mp (Finset.mem_powerset.mp E.2 he)
    exact G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp heG)

private lemma inhomogeneousWeight_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) {G H : SimpleGraph V} (hH : H ≤ G) :
    inhomogeneousWeight q H =
      (∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q e : ℝ))) *
        ((∏ e ∈ edgeFin H, (q e : ℝ)) *
          (∏ e ∈ edgeFin G \ edgeFin H, (1 - (q e : ℝ)))) := by
  classical
  have hE_sub : edgeFin G ⊆ nonDiagSym2Finset V := edgeFin_subset_nonDiag G
  have hH_sub : edgeFin H ⊆ edgeFin G := edgeFin_mono hH
  rw [inhomogeneousWeight_def]
  have hU_split : nonDiagSym2Finset V = (nonDiagSym2Finset V \ edgeFin G) ∪ edgeFin G :=
    (Finset.sdiff_union_of_subset hE_sub).symm
  have hU_disj : Disjoint (nonDiagSym2Finset V \ edgeFin G) (edgeFin G) :=
    disjoint_sdiff_self_left
  have hE_split : edgeFin G = edgeFin H ∪ (edgeFin G \ edgeFin H) :=
    (Finset.union_sdiff_of_subset hH_sub).symm
  have hE_disj : Disjoint (edgeFin H) (edgeFin G \ edgeFin H) :=
    disjoint_sdiff_self_right
  conv_lhs => rw [hU_split, Finset.prod_union hU_disj]
  have hp1 : (∏ e ∈ nonDiagSym2Finset V \ edgeFin G,
        if e ∈ H.edgeSet then (q e : ℝ) else 1 - (q e : ℝ)) =
      ∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q e : ℝ)) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hnot : e ∉ H.edgeSet := fun h ↦
      (Finset.mem_sdiff.mp he).2 (mem_edgeFin_iff.mpr (edgeSet_mono hH h))
    simp [hnot]
  have hp2 : (∏ e ∈ edgeFin G, if e ∈ H.edgeSet then (q e : ℝ) else 1 - (q e : ℝ)) =
      (∏ e ∈ edgeFin H, (q e : ℝ)) *
        (∏ e ∈ edgeFin G \ edgeFin H, (1 - (q e : ℝ))) := by
    conv_lhs => rw [hE_split, Finset.prod_union hE_disj]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [mem_edgeFin_iff.mp he]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnot : e ∉ H.edgeSet := fun h ↦ (Finset.mem_sdiff.mp he).2 (mem_edgeFin_iff.mpr h)
      simp [hnot]
  rw [hp1, hp2]

private lemma sum_prod_sup_weight {V : Type*} [Fintype V] [DecidableEq V]
    (q₁ q₂ : Sym2 V → unitInterval) (G : SimpleGraph V)
    [Fintype {H : SimpleGraph V // H ≤ G}] :
    (∑ H₂ : {H : SimpleGraph V // H ≤ G},
      inhomogeneousWeight q₂ H₂.1 *
        ((∏ e ∈ edgeFin G \ edgeFin H₂.1, (q₁ e : ℝ)) *
          (∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q₁ e : ℝ))))) =
      inhomogeneousWeight (unionProb q₁ q₂) G := by
  let U := nonDiagSym2Finset V
  let E := edgeFin G
  have hterm : ∀ H₂ : {H : SimpleGraph V // H ≤ G},
      inhomogeneousWeight q₂ H₂.1 *
        ((∏ e ∈ edgeFin G \ edgeFin H₂.1, (q₁ e : ℝ)) *
          (∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q₁ e : ℝ)))) =
        (∏ e ∈ U \ E, (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ))) *
          ((∏ e ∈ edgeFin H₂.1, (q₂ e : ℝ)) *
            (∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ) * (1 - (q₂ e : ℝ)))) := by
    intro H₂
    rw [inhomogeneousWeight_of_le q₂ H₂.2]
    have hmul_UE : (∏ e ∈ U \ E, (1 - (q₂ e : ℝ))) * (∏ e ∈ U \ E, (1 - (q₁ e : ℝ))) =
        ∏ e ∈ U \ E, (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ mul_comm _ _
    have hmul_EB : (∏ e ∈ E \ edgeFin H₂.1, (1 - (q₂ e : ℝ))) *
          (∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ)) =
        ∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ) * (1 - (q₂ e : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ mul_comm _ _
    calc (∏ e ∈ U \ E, (1 - (q₂ e : ℝ))) *
            ((∏ e ∈ edgeFin H₂.1, (q₂ e : ℝ)) *
              (∏ e ∈ E \ edgeFin H₂.1, (1 - (q₂ e : ℝ)))) *
            ((∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ)) * (∏ e ∈ U \ E, (1 - (q₁ e : ℝ))))
        = ((∏ e ∈ U \ E, (1 - (q₂ e : ℝ))) * (∏ e ∈ U \ E, (1 - (q₁ e : ℝ)))) *
            ((∏ e ∈ edgeFin H₂.1, (q₂ e : ℝ)) *
              ((∏ e ∈ E \ edgeFin H₂.1, (1 - (q₂ e : ℝ))) *
                (∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ)))) := by ring
      _ = (∏ e ∈ U \ E, (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ))) *
            ((∏ e ∈ edgeFin H₂.1, (q₂ e : ℝ)) *
              (∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ) * (1 - (q₂ e : ℝ)))) := by
          rw [hmul_UE, hmul_EB]
  rw [Finset.sum_congr rfl fun H₂ _ ↦ hterm H₂, ← Finset.mul_sum]
  have hsum_eq : (∑ H₂ : {H : SimpleGraph V // H ≤ G},
      (∏ e ∈ edgeFin H₂.1, (q₂ e : ℝ)) *
        (∏ e ∈ E \ edgeFin H₂.1, (q₁ e : ℝ) * (1 - (q₂ e : ℝ)))) =
      ∑ B ∈ E.powerset,
        (∏ e ∈ B, (q₂ e : ℝ)) * (∏ e ∈ E \ B, (q₁ e : ℝ) * (1 - (q₂ e : ℝ))) := by
    refine (Fintype.sum_equiv (subgraphEquivPowerset G) _
      (fun B : E.powerset ↦
        (∏ e ∈ B.1, (q₂ e : ℝ)) * (∏ e ∈ E \ B.1, (q₁ e : ℝ) * (1 - (q₂ e : ℝ))))
      fun _ ↦ rfl).trans ?_
    exact Finset.sum_coe_sort E.powerset
      fun B ↦ (∏ e ∈ B, (q₂ e : ℝ)) * (∏ e ∈ E \ B, (q₁ e : ℝ) * (1 - (q₂ e : ℝ)))
  rw [hsum_eq, ← Finset.prod_add]
  have hprod_E : (∏ e ∈ E, ((q₂ e : ℝ) + (q₁ e : ℝ) * (1 - (q₂ e : ℝ)))) =
      ∏ e ∈ E, (unionProb q₁ q₂ e : ℝ) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp [unionProb]; ring
  have hprod_UE : (∏ e ∈ U \ E, (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ))) =
      ∏ e ∈ U \ E, (1 - (unionProb q₁ q₂ e : ℝ)) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp [unionProb]
  rw [hprod_E, hprod_UE]
  have hG_self := inhomogeneousWeight_of_le (unionProb q₁ q₂) (le_refl G)
  simpa [U, E] using hG_self.symm

private lemma inhomogeneousRandomMeasure_map_sup {V : Type*} [Fintype V]
    (q₁ q₂ : Sym2 V → unitInterval) :
    ((SimpleGraph.inhomogeneousRandomMeasure V q₁).prod
        (SimpleGraph.inhomogeneousRandomMeasure V q₂)).map
        (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) =
      SimpleGraph.inhomogeneousRandomMeasure V (unionProb q₁ q₂) := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph V)
  let μ₁ := SimpleGraph.inhomogeneousRandomMeasure V q₁
  let μ₂ := SimpleGraph.inhomogeneousRandomMeasure V q₂
  ext A _
  have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have hmG : MeasurableSet ({G} : Set (SimpleGraph V)) := MeasurableSet.singleton G
  have hpre : MeasurableSet ((fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) ⁻¹' {G}) :=
    measurable_sup_prod hmG
  rw [Measure.map_apply measurable_sup_prod hmG, Measure.prod_apply_symm hpre]
  have hlint : (∫⁻ H₂ : SimpleGraph V, μ₁ ((fun H₁ ↦ (H₁, H₂)) ⁻¹'
        ((fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) ⁻¹' {G})) ∂μ₂) =
      ∑ H₂ : SimpleGraph V, ENNReal.ofReal (inhomogeneousWeight q₂ H₂) *
        μ₁ {H₁ : SimpleGraph V | H₁ ⊔ H₂ = G} := by
    change ∫⁻ H₂, μ₁ {H₁ | H₁ ⊔ H₂ = G} ∂μ₂ = _
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
    rw [mul_comm, show μ₂ {H₂} = ENNReal.ofReal (inhomogeneousWeight q₂ H₂) from
      inhomogeneousRandomMeasure_singleton q₂ H₂]
  rw [hlint, inhomogeneousRandomMeasure_singleton]
  have hsum_le : (∑ H₂ : SimpleGraph V, ENNReal.ofReal (inhomogeneousWeight q₂ H₂) *
        μ₁ {H₁ : SimpleGraph V | H₁ ⊔ H₂ = G}) =
      ∑ H₂ : {H : SimpleGraph V // H ≤ G}, ENNReal.ofReal (inhomogeneousWeight q₂ H₂.1) *
        μ₁ {H₁ : SimpleGraph V | H₁ ⊔ H₂.1 = G} := by
    have hzero : ∀ H₂ : SimpleGraph V, ¬ (H₂ ≤ G) →
        ENNReal.ofReal (inhomogeneousWeight q₂ H₂) * μ₁ {H₁ | H₁ ⊔ H₂ = G} = 0 := by
      intro H₂ hnot
      have hempty : {H₁ : SimpleGraph V | H₁ ⊔ H₂ = G} = ∅ := by
        ext H₁
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hsup
        exact hnot (hsup ▸ le_sup_right)
      simp [hempty]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun H₂ ↦ H₂ ≤ G)
      (fun H₂ ↦ ENNReal.ofReal (inhomogeneousWeight q₂ H₂) * μ₁ {H₁ | H₁ ⊔ H₂ = G})]
    have hzero_sum : ∑ H₂ : {H : SimpleGraph V // ¬ H ≤ G},
        ENNReal.ofReal (inhomogeneousWeight q₂ H₂.1) * μ₁ {H₁ | H₁ ⊔ H₂.1 = G} = 0 :=
      Finset.sum_eq_zero fun H₂ _ ↦ hzero H₂.1 H₂.2
    rw [hzero_sum, add_zero]
  rw [hsum_le]
  have hterm : ∀ H₂ : {H : SimpleGraph V // H ≤ G},
      ENNReal.ofReal (inhomogeneousWeight q₂ H₂.1) * μ₁ {H₁ : SimpleGraph V | H₁ ⊔ H₂.1 = G} =
        ENNReal.ofReal (inhomogeneousWeight q₂ H₂.1 *
          ((∏ e ∈ edgeFin G \ edgeFin H₂.1, (q₁ e : ℝ)) *
            (∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q₁ e : ℝ))))) := by
    intro H₂
    have heq_set : {H₁ : SimpleGraph V | H₁ ⊔ H₂.1 = G} =
        {H₁ : SimpleGraph V |
          (∀ e ∈ edgeFin G \ edgeFin H₂.1, e ∈ H₁.edgeSet) ∧
            (∀ e ∈ nonDiagSym2Finset V \ edgeFin G, e ∉ H₁.edgeSet)} := by
      ext H₁
      exact sup_eq_iff_cylinders G H₁ H₂.1 H₂.2
    have hA_nd : ∀ e ∈ edgeFin G \ edgeFin H₂.1, ¬ e.IsDiag := fun e he ↦
      G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (Finset.mem_sdiff.mp he).1)
    have hB_nd : ∀ e ∈ nonDiagSym2Finset V \ edgeFin G, ¬ e.IsDiag := fun e he ↦
      mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp he).1
    have hdisj : Disjoint (edgeFin G \ edgeFin H₂.1) (nonDiagSym2Finset V \ edgeFin G) :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [heq_set, inhomogeneousRandomMeasure_cylinder q₁ hA_nd hB_nd hdisj,
      ENNReal.ofReal_mul (inhomogeneousWeight_nonneg q₂ H₂.1)]
  simp_rw [hterm]
  have hnonneg : ∀ H₂ : {H : SimpleGraph V // H ≤ G},
      0 ≤ inhomogeneousWeight q₂ H₂.1 *
        ((∏ e ∈ edgeFin G \ edgeFin H₂.1, (q₁ e : ℝ)) *
          (∏ e ∈ nonDiagSym2Finset V \ edgeFin G, (1 - (q₁ e : ℝ)))) := fun H₂ ↦
    mul_nonneg (inhomogeneousWeight_nonneg q₂ H₂.1)
      (mul_nonneg (Finset.prod_nonneg fun e _ ↦ (q₁ e).2.1)
        (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (q₁ e).2.2))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun H₂ _ ↦ hnonneg H₂), sum_prod_sup_weight q₁ q₂ G]

private lemma pi_inhomogeneousRandomMeasure_map_iSup {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) (k : ℕ) :
    (Measure.pi (fun _ : Fin k ↦ SimpleGraph.inhomogeneousRandomMeasure V q)).map
        (fun H : Fin k → SimpleGraph V ↦ ⨆ t : Fin k, H t) =
      SimpleGraph.inhomogeneousRandomMeasure V (powProb q k) := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  induction k with
  | zero =>
    rw [powProb_zero, inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure,
      binomialRandomMeasure_zero, Measure.pi_of_empty]
    have heq : (fun H : Fin 0 → SimpleGraph V ↦ ⨆ t : Fin 0, H t) = fun _ ↦ ⊥ := by
      funext H; simp
    rw [heq, Measure.map_dirac' measurable_const]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ SimpleGraph V) 0
    have hmp : (Measure.pi fun _ : Fin (k + 1) ↦ μ).map e =
        μ.prod (Measure.pi fun _ : Fin k ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).map_eq
    let supF : SimpleGraph V × (Fin k → SimpleGraph V) → SimpleGraph V :=
      fun z ↦ z.1 ⊔ ⨆ j : Fin k, z.2 j
    have hm_supF : Measurable supF :=
      measurable_sup_prod.comp (measurable_fst.prodMk ((measurable_iSup_fin k).comp measurable_snd))
    have hcomp : (fun H : Fin (k + 1) → SimpleGraph V ↦ ⨆ t : Fin (k + 1), H t) = supF ∘ e := by
      funext H
      exact iSup_fin_succ H
    have hsplit : supF = (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) ∘
        (Prod.map id (fun H' : Fin k → SimpleGraph V ↦ ⨆ j : Fin k, H' j)) := rfl
    have hm_prodMap : Measurable
        (Prod.map (id : SimpleGraph V → SimpleGraph V)
          (fun H' : Fin k → SimpleGraph V ↦ ⨆ j : Fin k, H' j)) :=
      measurable_id.prodMap (measurable_iSup_fin k)
    have hpm : (μ.prod (Measure.pi fun _ : Fin k ↦ μ)).map
        (Prod.map id (fun H' : Fin k → SimpleGraph V ↦ ⨆ j : Fin k, H' j)) =
        μ.prod ((Measure.pi fun _ : Fin k ↦ μ).map
          (fun H' : Fin k → SimpleGraph V ↦ ⨆ j : Fin k, H' j)) := by
      rw [← Measure.map_prod_map μ (Measure.pi fun _ : Fin k ↦ μ)
        measurable_id (measurable_iSup_fin k), Measure.map_id]
    calc (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (fun H ↦ ⨆ t, H t)
        = (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (supF ∘ e) := by rw [hcomp]
      _ = ((Measure.pi fun _ : Fin (k + 1) ↦ μ).map e).map supF :=
          (Measure.map_map hm_supF e.measurable).symm
      _ = (μ.prod (Measure.pi fun _ : Fin k ↦ μ)).map supF := by rw [hmp]
      _ = ((μ.prod (Measure.pi fun _ : Fin k ↦ μ)).map
            (Prod.map id (fun H' : Fin k → SimpleGraph V ↦ ⨆ j, H' j))).map
            (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) := by
          rw [hsplit, ← Measure.map_map measurable_sup_prod hm_prodMap]
      _ = (μ.prod ((Measure.pi fun _ : Fin k ↦ μ).map (fun H' ↦ ⨆ j, H' j))).map
            (fun p ↦ p.1 ⊔ p.2) := by rw [hpm]
      _ = (μ.prod (SimpleGraph.inhomogeneousRandomMeasure V (powProb q k))).map
            (fun p ↦ p.1 ⊔ p.2) := by rw [ih]
      _ = SimpleGraph.inhomogeneousRandomMeasure V (unionProb q (powProb q k)) :=
          inhomogeneousRandomMeasure_map_sup q (powProb q k)
      _ = SimpleGraph.inhomogeneousRandomMeasure V (powProb q (k + 1)) := by
          rw [powProb_succ]

end Coupling

/-! ### 4. Connected-component contraction and Alon's theorem -/

section Contraction

private noncomputable def numComponents {V : Type*} (H : SimpleGraph V) : ℕ :=
  Nat.card H.ConnectedComponent

private lemma one_le_numComponents {V : Type*} [Finite V] [Nonempty V] (H : SimpleGraph V) :
    1 ≤ numComponents H := by
  have hne : Nonempty H.ConnectedComponent := SimpleGraph.nonempty_connectedComponent_iff.mpr ‹_›
  exact Nat.card_pos

private lemma numComponents_le_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    numComponents H ≤ Fintype.card V := by
  rw [numComponents, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective H.connectedComponentMk Quot.mk_surjective

private lemma numComponents_mono {V : Type*} [Finite V] {H₀ H₁ : SimpleGraph V} (h : H₀ ≤ H₁) :
    numComponents H₁ ≤ numComponents H₀ :=
  Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE h)

private lemma numComponents_eq_one_iff {V : Type*} (H : SimpleGraph V) :
    numComponents H = 1 ↔ H.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

private noncomputable def compVertices {V : Type*} [Fintype V] (H₀ : SimpleGraph V)
    (C : H₀.ConnectedComponent) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun v ↦ H₀.connectedComponentMk v = C

private lemma compVertices_nonempty {V : Type*} [Fintype V] (H₀ : SimpleGraph V)
    (C : H₀.ConnectedComponent) : (compVertices H₀ C).Nonempty := by
  classical
  obtain ⟨v, hv⟩ := Quot.mk_surjective C
  change H₀.connectedComponentMk v = C at hv
  exact ⟨v, by simp [compVertices, hv]⟩

private lemma compVertices_ne_univ {V : Type*} [Fintype V] {H₀ : SimpleGraph V}
    (hr : 2 ≤ numComponents H₀) (C : H₀.ConnectedComponent) :
    compVertices H₀ C ≠ Finset.univ := by
  classical
  have hnt : Nontrivial H₀.ConnectedComponent := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have hcard : numComponents H₀ = Fintype.card H₀.ConnectedComponent := by
      rw [numComponents, Nat.card_eq_fintype_card]
    omega
  obtain ⟨C', hC'⟩ := exists_ne C
  obtain ⟨w, hw⟩ := Quot.mk_surjective C'
  change H₀.connectedComponentMk w = C' at hw
  intro heq
  have hw_mem : w ∈ compVertices H₀ C := by rw [heq]; exact Finset.mem_univ w
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
  exact hC' (hw.symm.trans hw_mem)

private def isIsolatedComp {V : Type*} (H₀ H : SimpleGraph V)
    (C : H₀.ConnectedComponent) : Prop :=
  ∀ x y : V, H₀.connectedComponentMk x = C → H₀.connectedComponentMk y ≠ C → ¬ H.Adj x y

private noncomputable def isolatedCompCount {V : Type*} [Fintype V]
    (H₀ H : SimpleGraph V) : ℕ :=
  let _ := Fintype.ofFinite H₀.ConnectedComponent
  let _ := Classical.propDecidable
  #(Finset.univ.filter fun C : H₀.ConnectedComponent ↦ isIsolatedComp H₀ H C)

private lemma two_mul_numComponents_sup_le {V : Type*} [Fintype V] (H₀ H : SimpleGraph V) :
    2 * numComponents (H₀ ⊔ H) ≤ numComponents H₀ + isolatedCompCount H₀ H := by
  classical
  let _ := Fintype.ofFinite H₀.ConnectedComponent
  let _ := Fintype.ofFinite (H₀ ⊔ H).ConnectedComponent
  let φ : H₀.ConnectedComponent → (H₀ ⊔ H).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE le_sup_left)
  have hφ_surj : Function.Surjective φ := ConnectedComponent.surjective_map_ofLE le_sup_left
  let isoSet : Finset H₀.ConnectedComponent :=
    Finset.univ.filter fun C : H₀.ConnectedComponent ↦ isIsolatedComp H₀ H C
  have hpoint : ∀ D : (H₀ ⊔ H).ConnectedComponent,
      2 ≤ #(Finset.univ.filter fun C ↦ φ C = D) +
        #(isoSet.filter fun C ↦ φ C = D) := by
    intro D
    set fib := Finset.univ.filter fun C : H₀.ConnectedComponent ↦ φ C = D
    by_cases h2 : 2 ≤ #fib
    · omega
    · obtain ⟨C₀, hC₀⟩ := hφ_surj D
      have hne : fib.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ C₀, hC₀⟩⟩
      have hcard1 : #fib = 1 := by
        have := Finset.Nonempty.card_pos hne
        omega
      obtain ⟨C, hfib⟩ := Finset.card_eq_one.mp hcard1
      have hC_iso : C ∈ isoSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ C, fun x y hx hy hadj ↦ ?_⟩
        have hadj_sup : (H₀ ⊔ H).Adj x y := Or.inr hadj
        have hmk_eq : (H₀ ⊔ H).connectedComponentMk x = (H₀ ⊔ H).connectedComponentMk y :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hadj_sup
        have hφx : φ (H₀.connectedComponentMk x) = D := by
          have hx_fib : H₀.connectedComponentMk x ∈ fib := by
            rw [hx, hfib]; exact Finset.mem_singleton_self C
          exact (Finset.mem_filter.mp hx_fib).2
        have hφy : φ (H₀.connectedComponentMk y) = D := by
          have : φ (H₀.connectedComponentMk x) = φ (H₀.connectedComponentMk y) := by
            simpa [φ] using hmk_eq
          exact this.symm.trans hφx
        have hy_fib : H₀.connectedComponentMk y ∈ fib :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφy⟩
        rw [hfib, Finset.mem_singleton] at hy_fib
        exact hy hy_fib
      have hC_mem : C ∈ isoSet.filter fun C' ↦ φ C' = D :=
        Finset.mem_filter.mpr ⟨hC_iso, by
          have hmem : C ∈ fib := by rw [hfib]; exact Finset.mem_singleton_self C
          exact (Finset.mem_filter.mp hmem).2⟩
      have hpos_iso : 1 ≤ #(isoSet.filter fun C' ↦ φ C' = D) := Finset.one_le_card.mpr ⟨C, hC_mem⟩
      omega
  have hsum : ∑ _D : (H₀ ⊔ H).ConnectedComponent, 2 ≤
      ∑ D : (H₀ ⊔ H).ConnectedComponent,
        (#(Finset.univ.filter fun C ↦ φ C = D) + #(isoSet.filter fun C ↦ φ C = D)) :=
    Finset.sum_le_sum fun D _ ↦ hpoint D
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.sum_add_distrib] at hsum
  have hfib1 : ∑ D : (H₀ ⊔ H).ConnectedComponent,
      #(Finset.univ.filter fun C ↦ φ C = D) = Fintype.card H₀.ConnectedComponent := by
    simpa [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := φ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hfib2 : ∑ D : (H₀ ⊔ H).ConnectedComponent,
      #(isoSet.filter fun C ↦ φ C = D) = #isoSet :=
    (Finset.card_eq_sum_card_fiberwise (s := isoSet) (t := Finset.univ)
      (f := φ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib1, hfib2] at hsum
  have hc1 : numComponents (H₀ ⊔ H) = Fintype.card (H₀ ⊔ H).ConnectedComponent :=
    Nat.card_eq_fintype_card
  have hc0 : numComponents H₀ = Fintype.card H₀.ConnectedComponent :=
    Nat.card_eq_fintype_card
  have hiso : isolatedCompCount H₀ H = #isoSet := by
    simp only [isolatedCompCount, isoSet]
  omega

private lemma contraction_case_le {r R iso : ℕ} (hR : 1 ≤ R) (hr : 2 ≤ r)
    (h2R : 2 * R ≤ r + iso) (hI : 4 * iso ≤ r) :
    ((R : ℝ) - 1) ≤ (5 / 8 : ℝ) * ((r : ℝ) - 1) := by
  have hnat : 8 * (R - 1) ≤ 5 * (r - 1) := by omega
  have hreal : (8 : ℝ) * ((R - 1 : ℕ) : ℝ) ≤ (5 : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hR, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hreal
  linarith

private lemma cut_isolated_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (S : Finset V) (hcut : 3 ≤ ∑ e ∈ cutEdges S, (q e : ℝ)) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {H : SimpleGraph V | ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ H.Adj x y} ≤
      Real.exp (-3) := by
  have heq : {H : SimpleGraph V | ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ H.Adj x y} =
      {H : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ H.edgeSet) ∧
        (∀ e ∈ cutEdges S, e ∉ H.edgeSet)} := by
    ext H
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, false_implies, implies_true, true_and,
      cutEdges, Finset.mem_image, Finset.mem_product, Prod.exists, forall_exists_index, and_imp]
    constructor
    · rintro h e x y hx hy rfl heH
      exact h x hx y hy ((SimpleGraph.mem_edgeSet H).mp heH)
    · intro h x hx y hy hadj
      exact h s(x, y) x y hx hy rfl ((SimpleGraph.mem_edgeSet H).mpr hadj)
  have hmeas := inhomogeneousRandomMeasure_cylinder (V := V) q (A := ∅) (B := cutEdges S)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun _ h ↦ not_isDiag_of_mem_cutEdges h)
    (Finset.disjoint_empty_left _)
  rw [heq, measureReal_def, hmeas, Finset.prod_empty, one_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (q e).2.2)]
  calc ∏ e ∈ cutEdges S, (1 - (q e : ℝ))
      ≤ ∏ e ∈ cutEdges S, Real.exp (-(q e : ℝ)) :=
        Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr (q e).2.2)
          (fun e _ ↦ by linarith [Real.add_one_le_exp (-(q e : ℝ))])
    _ = Real.exp (∑ e ∈ cutEdges S, -(q e : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ e ∈ cutEdges S, (q e : ℝ))) := by rw [Finset.sum_neg_distrib]
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)

private lemma integral_isolatedCompCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval)
    (hq_cut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      3 ≤ ∑ e ∈ cutEdges S, (q e : ℝ))
    {H₀ : SimpleGraph V} (hr : 2 ≤ numComponents H₀) :
    ∫ H : SimpleGraph V, (isolatedCompCount H₀ H : ℝ)
        ∂(SimpleGraph.inhomogeneousRandomMeasure V q) ≤
      (numComponents H₀ : ℝ) * Real.exp (-3) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let _ := Fintype.ofFinite H₀.ConnectedComponent
  have hpoint : ∀ H : SimpleGraph V,
      (isolatedCompCount H₀ H : ℝ) =
        ∑ C : H₀.ConnectedComponent,
          ({H' : SimpleGraph V | isIsolatedComp H₀ H' C}).indicator
            (fun _ ↦ (1 : ℝ)) H := by
    intro H
    have hcard : isolatedCompCount H₀ H =
        #(Finset.univ.filter fun C : H₀.ConnectedComponent ↦ isIsolatedComp H₀ H C) := by
      simp only [isolatedCompCount]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : isIsolatedComp H₀ H C <;> simp [hC]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ C : H₀.ConnectedComponent,
      ∫ H : SimpleGraph V,
        ({H' : SimpleGraph V | isIsolatedComp H₀ H' C}).indicator (fun _ ↦ (1 : ℝ)) H ∂μ ≤
        Real.exp (-3) := by
    intro C
    rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have heq_set : {H' : SimpleGraph V | isIsolatedComp H₀ H' C} =
        {H' : SimpleGraph V |
          ∀ x ∈ compVertices H₀ C, ∀ y ∈ (compVertices H₀ C)ᶜ, ¬ H'.Adj x y} := by
      ext H'
      simp only [Set.mem_ofPred_eq, isIsolatedComp, compVertices, Finset.mem_compl,
        Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun h x hx y hy ↦ h x y hx hy, fun h x y hx hy ↦ h x hx y hy⟩
    rw [heq_set]
    exact cut_isolated_prob_le q (compVertices H₀ C)
      (hq_cut (compVertices H₀ C) (compVertices_nonempty H₀ C) (compVertices_ne_univ hr C))
  calc ∑ C : H₀.ConnectedComponent,
        ∫ H : SimpleGraph V,
          ({H' : SimpleGraph V | isIsolatedComp H₀ H' C}).indicator (fun _ ↦ (1 : ℝ)) H ∂μ
      ≤ ∑ _C : H₀.ConnectedComponent, Real.exp (-3) := Finset.sum_le_sum fun C _ ↦ hterm C
    _ = (Fintype.card H₀.ConnectedComponent : ℝ) * Real.exp (-3) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = (numComponents H₀ : ℝ) * Real.exp (-3) := by
        rw [numComponents, Nat.card_eq_fintype_card]

private lemma integral_numComponents_sub_one_sup_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (q : Sym2 V → unitInterval)
    (hq_cut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      3 ≤ ∑ e ∈ cutEdges S, (q e : ℝ))
    (H₀ : SimpleGraph V) :
    ∫ H : SimpleGraph V, ((numComponents (H₀ ⊔ H) : ℝ) - 1)
        ∂(SimpleGraph.inhomogeneousRandomMeasure V q) ≤
      alonRho * ((numComponents H₀ : ℝ) - 1) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  by_cases hr : 2 ≤ numComponents H₀
  · let A : Set (SimpleGraph V) :=
      {H : SimpleGraph V | numComponents H₀ < 4 * isolatedCompCount H₀ H}
    have hmarkov_pt : ∀ H : SimpleGraph V,
        A.indicator (fun _ ↦ (numComponents H₀ : ℝ)) H ≤
          4 * (isolatedCompCount H₀ H : ℝ) := by
      intro H
      by_cases hH : H ∈ A
      · rw [Set.indicator_of_mem hH]
        have hlt : numComponents H₀ < 4 * isolatedCompCount H₀ H := hH
        exact_mod_cast hlt.le
      · rw [Set.indicator_of_notMem hH]
        positivity
    have hprob_A : μ.real A ≤ 4 * Real.exp (-3) := by
      have hint := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))
        hmarkov_pt
      rw [integral_indicator (Set.toFinite A).measurableSet, setIntegral_const, smul_eq_mul,
        integral_const_mul] at hint
      have hr_pos : (0 : ℝ) < (numComponents H₀ : ℝ) := by
        exact_mod_cast (by omega : 0 < numComponents H₀)
      have hbound : (numComponents H₀ : ℝ) * μ.real A ≤
          (numComponents H₀ : ℝ) * (4 * Real.exp (-3)) :=
        calc (numComponents H₀ : ℝ) * μ.real A
            = μ.real A * (numComponents H₀ : ℝ) := mul_comm _ _
          _ ≤ 4 * ∫ H, (isolatedCompCount H₀ H : ℝ) ∂μ := hint
          _ ≤ 4 * ((numComponents H₀ : ℝ) * Real.exp (-3)) :=
              mul_le_mul_of_nonneg_left (integral_isolatedCompCount_le q hq_cut hr) (by norm_num)
          _ = (numComponents H₀ : ℝ) * (4 * Real.exp (-3)) := by ring
      exact le_of_mul_le_mul_left hbound hr_pos
    have hpoint : ∀ H : SimpleGraph V,
        ((numComponents (H₀ ⊔ H) : ℝ) - 1) ≤
          (5 / 8 : ℝ) * ((numComponents H₀ : ℝ) - 1) +
            A.indicator (fun _ ↦ ((numComponents H₀ : ℝ) - 1)) H := by
      intro H
      have hr_ge1 : (0 : ℝ) ≤ (numComponents H₀ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (numComponents H₀ : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ numComponents H₀)
        linarith
      by_cases hH : H ∈ A
      · rw [Set.indicator_of_mem hH]
        have hmono : (numComponents (H₀ ⊔ H) : ℝ) - 1 ≤ (numComponents H₀ : ℝ) - 1 := by
          have hm : numComponents (H₀ ⊔ H) ≤ numComponents H₀ := numComponents_mono le_sup_left
          have hm' : (numComponents (H₀ ⊔ H) : ℝ) ≤ (numComponents H₀ : ℝ) := by exact_mod_cast hm
          linarith
        linarith
      · rw [Set.indicator_of_notMem hH, add_zero]
        have hI : 4 * isolatedCompCount H₀ H ≤ numComponents H₀ := not_lt.mp hH
        exact contraction_case_le (one_le_numComponents (H₀ ⊔ H)) hr
          (two_mul_numComponents_sup_le H₀ H) hI
    have hint2 := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))
      hpoint
    rw [integral_add (integrable_const _) (Integrable.of_finite (μ := μ)),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      integral_indicator (Set.toFinite A).measurableSet, setIntegral_const, smul_eq_mul] at hint2
    have hr_nonneg : 0 ≤ (numComponents H₀ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (numComponents H₀ : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ numComponents H₀)
      linarith
    calc ∫ H, ((numComponents (H₀ ⊔ H) : ℝ) - 1) ∂μ
        ≤ (5 / 8 : ℝ) * ((numComponents H₀ : ℝ) - 1) +
            μ.real A * ((numComponents H₀ : ℝ) - 1) := hint2
      _ ≤ (5 / 8 : ℝ) * ((numComponents H₀ : ℝ) - 1) +
            (4 * Real.exp (-3)) * ((numComponents H₀ : ℝ) - 1) := by gcongr
      _ = alonRho * ((numComponents H₀ : ℝ) - 1) := by rw [alonRho_def]; ring
  · have h1 : numComponents H₀ = 1 := by
      have := one_le_numComponents H₀
      omega
    have heq0 : ∀ H : SimpleGraph V, ((numComponents (H₀ ⊔ H) : ℝ) - 1) = 0 := by
      intro H
      have hge1 := one_le_numComponents (H₀ ⊔ H)
      have hle1 : numComponents (H₀ ⊔ H) ≤ 1 := (numComponents_mono le_sup_left).trans_eq h1
      have : numComponents (H₀ ⊔ H) = 1 := by omega
      simp [this]
    simp_rw [heq0, integral_zero, h1]
    simp

private lemma integral_numComponents_sub_one_pi {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : Sym2 V → unitInterval)
    (hq_cut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      3 ≤ ∑ e ∈ cutEdges S, (q e : ℝ))
    (k : ℕ) :
    ∫ H : Fin k → SimpleGraph V, ((numComponents (⨆ t : Fin k, H t) : ℝ) - 1)
        ∂(Measure.pi (fun _ : Fin k ↦ SimpleGraph.inhomogeneousRandomMeasure V q)) ≤
      alonRho ^ k * ((Fintype.card V : ℝ) - 1) := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  induction k with
  | zero =>
    rw [pow_zero, one_mul, Measure.pi_of_empty, integral_dirac]
    have hle := numComponents_le_card (⨆ t : Fin 0, (isEmptyElim (α := Fin 0) t : SimpleGraph V))
    have hle' : (numComponents (⨆ t : Fin 0, (isEmptyElim (α := Fin 0) t : SimpleGraph V)) : ℝ) ≤
        (Fintype.card V : ℝ) := by exact_mod_cast hle
    linarith
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ SimpleGraph V) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    let φ : SimpleGraph V → ℝ := fun G ↦ (numComponents G : ℝ) - 1
    let g : SimpleGraph V × (Fin k → SimpleGraph V) → ℝ := fun z ↦ φ (z.1 ⊔ ⨆ j : Fin k, z.2 j)
    have hrew : (fun H : Fin (k + 1) → SimpleGraph V ↦ φ (⨆ t : Fin (k + 1), H t)) =
        fun H ↦ g (e H) := by
      funext H
      simp only [g, e]
      rw [iSup_fin_succ H]
      rfl
    change ∫ H, φ (⨆ t : Fin (k + 1), H t) ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) ≤ _
    rw [hrew, hmp.integral_comp' g]
    dsimp [g]
    rw [integral_prod_symm _ Integrable.of_finite]
    have hstep : ∀ H' : Fin k → SimpleGraph V,
        (∫ H_new : SimpleGraph V, φ (H_new ⊔ ⨆ j : Fin k, H' j) ∂μ) ≤
          alonRho * φ (⨆ j : Fin k, H' j) := by
      intro H'
      have hcomm : (fun H_new : SimpleGraph V ↦ φ (H_new ⊔ ⨆ j : Fin k, H' j)) =
          fun H_new ↦ φ ((⨆ j : Fin k, H' j) ⊔ H_new) := funext fun H_new ↦ by rw [sup_comm]
      rw [hcomm]
      exact integral_numComponents_sub_one_sup_le q hq_cut (⨆ j : Fin k, H' j)
    calc ∫ H' : Fin k → SimpleGraph V,
          (∫ H_new : SimpleGraph V, φ (H_new ⊔ ⨆ j : Fin k, H' j) ∂μ)
          ∂(Measure.pi fun _ : Fin k ↦ μ)
        ≤ ∫ H' : Fin k → SimpleGraph V, alonRho * φ (⨆ j : Fin k, H' j)
            ∂(Measure.pi fun _ : Fin k ↦ μ) :=
          integral_mono Integrable.of_finite Integrable.of_finite hstep
      _ = alonRho * ∫ H' : Fin k → SimpleGraph V, φ (⨆ j : Fin k, H' j)
            ∂(Measure.pi fun _ : Fin k ↦ μ) := integral_const_mul _ _
      _ ≤ alonRho * (alonRho ^ k * ((Fintype.card V : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left ih alonRho_pos.le
      _ = alonRho ^ (k + 1) * ((Fintype.card V : ℝ) - 1) := by rw [pow_succ']; ring

/-- **Explicit-constant Alon connectivity bound**: for `b > 0`, taking `c = alonConstant b`, if
every nontrivial vertex cut `(S, Sᶜ)` of a finite nonempty simple graph `G` has cut-probability sum
at least `c * Real.log n`, then `G_p` is connected with probability at least `1 - n ^ (-b)`. -/
theorem alon_connectivity_theorem_explicit {b : ℝ} (hb : 0 < b)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → unitInterval)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      alonConstant b * Real.log (Fintype.card V : ℝ) ≤
        ∑ x ∈ S, ∑ y ∈ Sᶜ with G.Adj x y, (p s(x, y) : ℝ)) :
    1 - (Fintype.card V : ℝ) ^ (-b) ≤
      (SimpleGraph.inhomogeneousRandomMeasure V (restrictProb G p)).real
        {H : SimpleGraph V | H.Connected} := by
  let μG := SimpleGraph.inhomogeneousRandomMeasure V (restrictProb G p)
  by_cases hn2 : 2 ≤ Fintype.card V
  · set T : ℕ := numRounds b (Fintype.card V)
    have hT : 1 ≤ T := one_le_numRounds b (Fintype.card V)
    let q := stepProb (restrictProb G p) T
    have hq_cut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        3 ≤ ∑ e ∈ cutEdges S, (q e : ℝ) := by
      intro S hSne hSuniv
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hsum_ge : alonConstant b * Real.log (Fintype.card V : ℝ) / (T : ℝ) ≤
          ∑ e ∈ cutEdges S, (restrictProb G p e : ℝ) / (T : ℝ) := by
        rw [← Finset.sum_div, sum_cutEdges_restrictProb G p S]
        exact div_le_div_of_nonneg_right (hcut S hSne hSuniv) hT_pos.le
      have hq_ge : ∑ e ∈ cutEdges S, (restrictProb G p e : ℝ) / (T : ℝ) ≤
          ∑ e ∈ cutEdges S, (q e : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ div_le_stepProb (restrictProb G p) hT e
      exact (cut_ratio_ge_three hb hn2).trans (hsum_ge.trans hq_ge)
    have hcoupl : (Measure.pi (fun _ : Fin T ↦ SimpleGraph.inhomogeneousRandomMeasure V q)).map
          (fun H : Fin T → SimpleGraph V ↦ ⨆ t : Fin T, H t) = μG := by
      rw [pi_inhomogeneousRandomMeasure_map_iSup q T, powProb_stepProb_eq (restrictProb G p) hT]
    have hint_map :
        ∫ H : SimpleGraph V, ((numComponents H : ℝ) - 1)
            ∂((Measure.pi (fun _ : Fin T ↦ SimpleGraph.inhomogeneousRandomMeasure V q)).map
              (fun H : Fin T → SimpleGraph V ↦ ⨆ t : Fin T, H t)) =
          ∫ H : Fin T → SimpleGraph V, ((numComponents (⨆ t : Fin T, H t) : ℝ) - 1)
            ∂(Measure.pi (fun _ : Fin T ↦ SimpleGraph.inhomogeneousRandomMeasure V q)) := by
      have hae : AEStronglyMeasurable (fun H : SimpleGraph V ↦ (numComponents H : ℝ) - 1)
          ((Measure.pi (fun _ : Fin T ↦ SimpleGraph.inhomogeneousRandomMeasure V q)).map
            (fun H : Fin T → SimpleGraph V ↦ ⨆ t : Fin T, H t)) := by
        rw [hcoupl]
        exact (Integrable.of_finite (μ := μG)
          (f := fun H : SimpleGraph V ↦ (numComponents H : ℝ) - 1)).aestronglyMeasurable
      exact integral_map (measurable_iSup_fin T).aemeasurable hae
    rw [hcoupl] at hint_map
    have hint_bound : ∫ H : SimpleGraph V, ((numComponents H : ℝ) - 1) ∂μG ≤
        (Fintype.card V : ℝ) ^ (-b) := by
      rw [hint_map]
      exact (integral_numComponents_sub_one_pi q hq_cut T).trans
        (rho_pow_numRounds_mul_le hb hn2)
    have hmarkov_pt : ∀ H : SimpleGraph V,
        ({H' : SimpleGraph V | ¬ H'.Connected}).indicator (fun _ ↦ (1 : ℝ)) H ≤
          (numComponents H : ℝ) - 1 := by
      intro H
      by_cases hH : ¬ H.Connected
      · rw [Set.indicator_of_mem hH]
        have hne1 : numComponents H ≠ 1 := fun h ↦ hH ((numComponents_eq_one_iff H).mp h)
        have hge1 := one_le_numComponents H
        have hge2 : (2 : ℝ) ≤ (numComponents H : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ numComponents H)
        linarith
      · rw [Set.indicator_of_notMem hH]
        have hge1 : (1 : ℝ) ≤ (numComponents H : ℝ) := by
          exact_mod_cast one_le_numComponents H
        linarith
    have hnc_le : μG.real {H : SimpleGraph V | ¬ H.Connected} ≤ (Fintype.card V : ℝ) ^ (-b) := by
      have hint := integral_mono (Integrable.of_finite (μ := μG)) (Integrable.of_finite (μ := μG))
        hmarkov_pt
      rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul,
        mul_one] at hint
      exact hint.trans hint_bound
    have hcompl : μG.real {H : SimpleGraph V | H.Connected} =
        1 - μG.real {H : SimpleGraph V | ¬ H.Connected} := by
      have heq : {H : SimpleGraph V | H.Connected} =
          ({H : SimpleGraph V | ¬ H.Connected})ᶜ := by
        ext H; simp
      rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    linarith
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have huniv : {H : SimpleGraph V | H.Connected} = Set.univ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Connected.of_subsingleton
    have hreal : μG.real {H : SimpleGraph V | H.Connected} = 1 := by
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hn_pos : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-b) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith

/-- **Alon's connectivity theorem**: for every `b > 0`, there exists a constant `c = c(b) > 0`
(depending only on `b`) such that for any finite nonempty simple graph `G = (V, E)` on `n = |V|`
vertices and any edge probabilities `p : Sym2 V → unitInterval`, if every nontrivial vertex cut
`(S, Sᶜ)` of `G` has cut-probability sum at least `c * Real.log n`, then `G_p` is connected with
probability at least `1 - n ^ (-b)`. -/
theorem alon_connectivity_theorem {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → unitInterval),
        (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
          c * Real.log (Fintype.card V : ℝ) ≤
            ∑ x ∈ S, ∑ y ∈ Sᶜ with G.Adj x y, (p s(x, y) : ℝ)) →
        1 - (Fintype.card V : ℝ) ^ (-b) ≤
          (SimpleGraph.inhomogeneousRandomMeasure V (restrictProb G p)).real
            {H : SimpleGraph V | H.Connected} :=
  ⟨alonConstant b, alonConstant_pos hb,
    fun {_} _ _ _ G _ p hcut ↦ alon_connectivity_theorem_explicit hb G p hcut⟩

end Contraction

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

private lemma cut_card_ge_card_sub_one {N : ℕ} (S : Finset (Fin N)) (hSne : S.Nonempty)
    (hSuniv : S ≠ Finset.univ) :
    N - 1 ≤ #S * #Sᶜ := by
  have h1 : 1 ≤ #S := Finset.one_le_card.mpr hSne
  have hcompl_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    rw [Finset.compl_eq_empty_iff] at hc
    exact hSuniv hc
  have h2 : 1 ≤ #Sᶜ := Finset.one_le_card.mpr hcompl_ne
  have hsum : #S + #Sᶜ = N := by simp [Fintype.card_fin]
  zify [show 1 ≤ N by omega]
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (#S : ℤ) - 1 by omega)
    (show (0 : ℤ) ≤ (#Sᶜ : ℤ) - 1 by omega)]

private lemma cut_sum_top_uniform {N : ℕ} (q : unitInterval) (S : Finset (Fin N)) :
    ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin N)).Adj x y, (q : ℝ) =
      ((#S * #Sᶜ : ℕ) : ℝ) * (q : ℝ) := by
  have hinner : ∀ x ∈ S,
      (∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin N)).Adj x y, (q : ℝ)) = (#Sᶜ : ℝ) * (q : ℝ) := by
    intro x hx
    have hfilt : (Sᶜ.filter fun y ↦ (⊤ : SimpleGraph (Fin N)).Adj x y) = Sᶜ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_compl, SimpleGraph.top_adj, ne_eq,
        and_iff_left_iff_imp]
      intro hy heq
      exact hy (heq ▸ hx)
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Concrete witness on `Fin 4` (`K₄`) with uniform edge probability `p = 1 / 2`: every nontrivial
cut has sum at least `3 / 2 ≥ 1 * log 4`, `restrictProb ⊤ p = p`, and
`(inhomogeneousRandomMeasure (Fin 4) (restrictProb ⊤ p)).real {H | H.Connected} > 0`. -/
theorem exists_alon_connectivity_witness_fin_four :
    ∃ p : Sym2 (Fin 4) → unitInterval,
      restrictProb (⊤ : SimpleGraph (Fin 4)) p = p ∧
      (∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
        1 * Real.log (Fintype.card (Fin 4) : ℝ) ≤
          ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 4)).Adj x y, (p s(x, y) : ℝ)) ∧
      (0 : ℝ) <
        (SimpleGraph.inhomogeneousRandomMeasure (Fin 4)
          (restrictProb (⊤ : SimpleGraph (Fin 4)) p)).real
          {H : SimpleGraph (Fin 4) | H.Connected} := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Sym2 (Fin 4) → unitInterval := fun e ↦ if ¬ e.IsDiag then half else 0
  have hres : restrictProb (⊤ : SimpleGraph (Fin 4)) p = p := by
    ext e
    by_cases he : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet
    · simp [restrictProb_of_mem he]
    · rw [restrictProb_of_notMem he]
      have hdiag : e.IsDiag := by
        induction e using Sym2.ind with | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using he
      simp [p, hdiag]
  have hcut : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      1 * Real.log (Fintype.card (Fin 4) : ℝ) ≤
        ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 4)).Adj x y, (p s(x, y) : ℝ) := by
    intro S hSne hSuniv
    have hlog4 : Real.log (Fintype.card (Fin 4) : ℝ) < 3 / 2 := by
      have h2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      rw [Fintype.card_fin]
      calc Real.log ((4 : ℕ) : ℝ) = Real.log (4 : ℝ) := by norm_num
        _ = 2 * Real.log 2 := Real.log_four_eq
        _ < 2 * (7 / 10) := by linarith
        _ < 3 / 2 := by norm_num
    have hsum_eq :
        ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 4)).Adj x y, (p s(x, y) : ℝ) =
          ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 4)).Adj x y, (half : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : x ≠ y := (Finset.mem_filter.mp hy).2
      simp [p, hne]
    rw [hsum_eq, cut_sum_top_uniform]
    have hcard3 : (3 : ℝ) ≤ ((#S * #Sᶜ : ℕ) : ℝ) := by
      exact_mod_cast cut_card_ge_card_sub_one S hSne hSuniv
    have hh : (half : ℝ) = 1 / 2 := rfl
    rw [hh]
    linarith
  have hpos : (0 : ℝ) <
      (SimpleGraph.inhomogeneousRandomMeasure (Fin 4)
        (restrictProb (⊤ : SimpleGraph (Fin 4)) p)).real
        {H : SimpleGraph (Fin 4) | H.Connected} := by
    let μ := SimpleGraph.inhomogeneousRandomMeasure (Fin 4)
      (restrictProb (⊤ : SimpleGraph (Fin 4)) p)
    have hmem : (⊤ : SimpleGraph (Fin 4)) ∈ {H : SimpleGraph (Fin 4) | H.Connected} :=
      SimpleGraph.connected_top
    have hle : μ.real {(⊤ : SimpleGraph (Fin 4))} ≤
        μ.real {H : SimpleGraph (Fin 4) | H.Connected} :=
      measureReal_mono (Set.singleton_subset_iff.mpr hmem) (measure_ne_top μ _)
    have hw : 0 < inhomogeneousWeight (restrictProb (⊤ : SimpleGraph (Fin 4)) p)
        (⊤ : SimpleGraph (Fin 4)) := by
      rw [inhomogeneousWeight_pos_iff]
      refine ⟨fun e he ↦ ?_, fun e hnd hnot ↦ ?_⟩
      · have hnd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
        rw [hres]
        simp [p, hnd, half]
      · exact False.elim (hnot (by induction e using Sym2.ind with | _ u v => simpa using hnd))
    rw [inhomogeneousRandomMeasure_real_singleton] at hle
    exact lt_of_lt_of_le hw hle
  exact ⟨p, hres, hcut, hpos⟩

/-- Concrete witness on `Fin 2` (`K₂`) with uniform edge probability `p = 1 / 2`: every nontrivial
cut has sum `1 / 2`, and the connectivity probability under
`inhomogeneousRandomMeasure (Fin 2) (restrictProb ⊤ p)` is exactly `1 / 2`. -/
theorem exists_alon_connectivity_witness_fin_two :
    ∃ p : Sym2 (Fin 2) → unitInterval,
      (∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ →
        (1 / 2 : ℝ) ≤
          ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 2)).Adj x y, (p s(x, y) : ℝ)) ∧
      (SimpleGraph.inhomogeneousRandomMeasure (Fin 2)
        (restrictProb (⊤ : SimpleGraph (Fin 2)) p)).real
        {H : SimpleGraph (Fin 2) | H.Connected} = 1 / 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Sym2 (Fin 2) → unitInterval := fun _ ↦ half
  refine ⟨p, ?_, ?_⟩
  · intro S hSne hSuniv
    rw [cut_sum_top_uniform]
    have hcard1 : (1 : ℝ) ≤ ((#S * #Sᶜ : ℕ) : ℝ) := by
      exact_mod_cast cut_card_ge_card_sub_one S hSne hSuniv
    have hh : (half : ℝ) = 1 / 2 := rfl
    rw [hh]
    linarith
  · have hconn_eq : {H : SimpleGraph (Fin 2) | H.Connected} = {(⊤ : SimpleGraph (Fin 2))} := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hconn
        ext u v
        have hne : u ≠ v → H.Adj u v := fun huv ↦ by
          obtain ⟨w⟩ := hconn u v
          cases w with
          | nil => exact False.elim (huv rfl)
          | @cons _ x _ hadj w' =>
            have hx : x = v := by
              fin_cases u <;> fin_cases v <;> fin_cases x <;>
                first | exact False.elim (huv rfl) | exact False.elim (H.ne_of_adj hadj rfl) | rfl
            exact hx ▸ hadj
        exact ⟨fun hadj ↦ H.ne_of_adj hadj, hne⟩
      · rintro rfl; exact SimpleGraph.connected_top
    rw [hconn_eq, inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_def]
    have hU : nonDiagSym2Finset (Fin 2) = {s((0 : Fin 2), 1)} := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [mem_nonDiagSym2Finset_iff]
    have hmem_top : s((0 : Fin 2), 1) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := by
      simp
    rw [hU, Finset.prod_singleton]
    split_ifs
    rw [restrictProb_of_mem hmem_top]

private lemma alonConstant_one_lt : alonConstant 1 < 60 := by
  have hexp3 : Real.exp 3 < 25 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at he3
    calc Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
      _ < (272 / 100 : ℝ) ^ 3 := he3
      _ < 25 := by norm_num
  have hrho_le : alonRho ≤ 7 / 8 := alonRho_lt_seven_eighths.le
  have hrho_pos : (0 : ℝ) < alonRho := alonRho_pos
  have hlog_rho : 1 / 8 ≤ -Real.log alonRho := by
    have h1 : Real.log alonRho ≤ alonRho - 1 := Real.log_le_sub_one_of_pos hrho_pos
    linarith
  have hlog2 : 69 / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [alonConstant_def]
  have hterm1 : (1 + 1 : ℝ) / (-Real.log alonRho) ≤ 16 := by
    rw [div_le_iff₀ neg_log_alonRho_pos]
    linarith
  have hterm2 : 2 / Real.log 2 < 3 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  linarith

/-- Non-vacuity witness certifying that the hypothesis of `alon_connectivity_theorem` at `b = 1`
is genuinely inhabited by a nontrivial graph (`K₁₀₂₄` on `Fin 1024`) with interior edge
probability `3 / 4 ∈ (0, 1)`. -/
theorem exists_alon_connectivity_theorem_inhabited :
    ∃ c : ℝ, 0 < c ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → unitInterval),
        (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
          c * Real.log (Fintype.card V : ℝ) ≤
            ∑ x ∈ S, ∑ y ∈ Sᶜ with G.Adj x y, (p s(x, y) : ℝ)) →
        1 - (Fintype.card V : ℝ) ^ (-1 : ℝ) ≤
          (SimpleGraph.inhomogeneousRandomMeasure V (restrictProb G p)).real
            {H : SimpleGraph V | H.Connected}) ∧
      ∃ p : Sym2 (Fin 1024) → unitInterval,
        (∀ e, (p e : ℝ) = 3 / 4) ∧
        (∀ S : Finset (Fin 1024), S.Nonempty → S ≠ Finset.univ →
          c * Real.log (Fintype.card (Fin 1024) : ℝ) ≤
            ∑ x ∈ S, ∑ y ∈ Sᶜ with (⊤ : SimpleGraph (Fin 1024)).Adj x y, (p s(x, y) : ℝ)) := by
  refine ⟨alonConstant 1, alonConstant_pos one_pos, ?_, ?_⟩
  · intro V _ _ _ G _ p hcut
    exact alon_connectivity_theorem_explicit one_pos G p hcut
  · let threeFourths : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    refine ⟨fun _ ↦ threeFourths, fun _ ↦ rfl, fun S hSne hSuniv ↦ ?_⟩
    rw [cut_sum_top_uniform]
    have hcard : (1023 : ℝ) ≤ ((#S * #Sᶜ : ℕ) : ℝ) := by
      exact_mod_cast cut_card_ge_card_sub_one S hSne hSuniv
    have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog1024 : Real.log (Fintype.card (Fin 1024) : ℝ) < 7 := by
      rw [Fintype.card_fin, show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith
    have hc_lt : alonConstant 1 < 60 := alonConstant_one_lt
    have hlog_pos : 0 ≤ Real.log (Fintype.card (Fin 1024) : ℝ) :=
      Real.log_nonneg (by norm_num)
    have h1 : alonConstant 1 * Real.log (Fintype.card (Fin 1024) : ℝ) ≤ 60 * 7 := by
      nlinarith
    have htf : (threeFourths : ℝ) = 3 / 4 := rfl
    rw [htf]
    linarith

end Witnesses

end Papers.arxiv_2411_02898
