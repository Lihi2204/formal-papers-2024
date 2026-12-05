module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Probability.Concentration.VectorBernstein
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Hilbert-Space Bagging Stability and Finite-Bag Concentration

This module formalizes Section 4 and Appendix A of Soloff, Barber, and Willett
(`arXiv:2405.09511`) under standard Lean axioms:

1. **Set radius and Hilbert-space variance bound**: `setRadius`, Bochner integral membership
   `integral_mem_of_convex_closed_bounded` for nonempty closed bounded convex sets, and
   `integral_norm_sub_integral_sq_le_setRadius_sq`.
2. **Exchangeable indicator covariance bound**: `exchangeable_indicator_sum_norm_sq_le` for valid
   two-level resampling pairs `IsValidResamplingPair`.
3. **Derandomized Hilbert-space bagging stability** (`thm:hilbert`, `cor:eps_delta_stability`):
   `derandomizedBaggingAlg`, `thm_hilbert`, and `cor_eps_delta_stability`.
4. **Vector-valued Hoeffding/Hayes concentration and finite-`B` bagging** (`thm:hayes`,
   `cor:hilbert_finite_B`): `thm_hayes_second_moment`, the repaired tail bound
   `thm_hayes_repaired`, the Rademacher counterexample `thm_hayes_counterexample` to the un-repaired
   `1 / (2 * B)` constant, and `cor_hilbert_finite_B`.

## Main declarations

- `Papers.«arxiv-2405.09511».setRadius`
- `Papers.«arxiv-2405.09511».exchangeable_indicator_sum_norm_sq_le`
- `Papers.«arxiv-2405.09511».derandomizedBaggingAlg`
- `Papers.«arxiv-2405.09511».thm_hilbert`, `Papers.«arxiv-2405.09511».cor_eps_delta_stability`
- `Papers.«arxiv-2405.09511».thm_hayes_second_moment`,
  `Papers.«arxiv-2405.09511».thm_hayes_repaired`,
  `Papers.«arxiv-2405.09511».thm_hayes_counterexample`
- `Papers.«arxiv-2405.09511».cor_hilbert_finite_B`

## Source correspondence

- `src/body.tex`:
  - `\label{thm:hilbert}`, `\eqref{eq-beta}`: `setRadius`, `derandomizedBaggingAlg`, `thm_hilbert`.
  - `\label{cor:eps_delta_stability}`, `\eqref{eq-eps-delta}`: `cor_eps_delta_stability`.
  - `\label{thm:hayes}`: `thm_hayes_second_moment`, `thm_hayes_repaired`,
    `thm_hayes_counterexample`.
  - `\label{cor:hilbert_finite_B}`: `cor_hilbert_finite_B`.
- `src/appendix.tex`:
  - Section A (`\label{sec:appendix_hilbert}`): proofs of `thm_hilbert` and `cor_hilbert_finite_B`.
- Note on `thm:hayes` (`src/body.tex`, lines 257–265): the quoted
  tail deviation radius `C * √((1 / (2 * B)) * log(2 * e² / δ))` under `‖ŵ_b - 𝔼[ŵ_b]‖ ≤ C` a.s.
  omits a factor of `4` inside the square root (`2 / B` instead of `1 / (2 * B)` in Hayes 2005,
  Theorem 1.1). `thm_hayes_counterexample` exhibits `B = 10` i.i.d. Rademacher variables (`C = 1`,
  `δ = 1 / 100`) where the stated event has probability at most `1013 / 1024 < 99 / 100`.
  `thm_hayes_repaired` establishes the valid tail bound with radius
  `C * √((8 / B) * log(e^{1/4} / δ))`, while `thm_hayes_second_moment` and `cor_hilbert_finite_B`
  hold verbatim as stated.
-/

@[expose] public section

open MeasureTheory Finset Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2405_09511

/-! ### 1. Set Radius and Convex Bounded Bochner Expectations -/

section SetRadiusAndConvexIntegral

/-- Radius `radius_E(W) = inf_{w ∈ W} sup_{w' ∈ W} ‖w - w'‖` of a subset `W` of a normed space. -/
noncomputable def setRadius {E : Type*} [NormedAddCommGroup E] (W : Set E) : ℝ :=
  sInf {r : ℝ | ∃ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ r}

/-- Defining formula for `setRadius`. -/
lemma setRadius_def {E : Type*} [NormedAddCommGroup E] (W : Set E) :
    setRadius W = sInf {r : ℝ | ∃ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ r} :=
  rfl

/-- `setRadius W` is always nonnegative. -/
lemma setRadius_nonneg {E : Type*} [NormedAddCommGroup E] (W : Set E) : 0 ≤ setRadius W := by
  refine Real.sInf_nonneg fun r hr ↦ ?_
  rcases hr with ⟨w, hw, hle⟩
  exact (norm_nonneg (w - w)).trans (hle w hw)

/-- If `w ∈ W` has distance at most `r` to every `w' ∈ W`, then `setRadius W ≤ r`. -/
lemma setRadius_le {E : Type*} [NormedAddCommGroup E] {W : Set E} {w : E} (hw : w ∈ W) {r : ℝ}
    (hr : ∀ w' ∈ W, ‖w - w'‖ ≤ r) : setRadius W ≤ r :=
  csInf_le ⟨0, fun _ ⟨w₀, hw₀, hle⟩ ↦ (norm_nonneg _).trans (hle w₀ hw₀)⟩ ⟨w, hw, hr⟩

private lemma setRadius_set_nonempty {E : Type*} [NormedAddCommGroup E] {W : Set E}
    (hW : W.Nonempty) (hbdd : Bornology.IsBounded W) :
    {r : ℝ | ∃ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ r}.Nonempty := by
  rcases hW with ⟨w₀, hw₀⟩
  rcases hbdd.subset_closedBall w₀ with ⟨R, hR⟩
  refine ⟨R, w₀, hw₀, fun w' hw' ↦ ?_⟩
  simpa [dist_eq_norm, norm_sub_rev] using hR hw'

/-- If every `w ∈ W` admits `w' ∈ W` with `c ≤ ‖w - w'‖`, then `c ≤ setRadius W`. -/
lemma le_setRadius_of_forall {E : Type*} [NormedAddCommGroup E] {W : Set E} (hW : W.Nonempty)
    (hbdd : Bornology.IsBounded W) {c : ℝ} (hc : ∀ w ∈ W, ∃ w' ∈ W, c ≤ ‖w - w'‖) :
    c ≤ setRadius W := by
  refine le_csInf (setRadius_set_nonempty hW hbdd) fun r ⟨w, hw, hle⟩ ↦ ?_
  rcases hc w hw with ⟨w', hw', hcw⟩
  exact hcw.trans (hle w' hw')

/-- Any two elements of a nonempty bounded set `W` have distance at most `2 * setRadius W`. -/
lemma norm_sub_le_two_mul_setRadius {E : Type*} [NormedAddCommGroup E] {W : Set E}
    (hW : W.Nonempty) (hbdd : Bornology.IsBounded W) {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ‖w₁ - w₂‖ ≤ 2 * setRadius W := by
  have hle : ‖w₁ - w₂‖ / 2 ≤ setRadius W := by
    refine le_csInf (setRadius_set_nonempty hW hbdd) fun r ⟨w, hw, hr⟩ ↦ ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub w₁ w w₂, norm_sub_rev w₁ w, hr w₁ hw₁, hr w₂ hw₂]
  linarith

private lemma exists_norm_bound_of_isBounded {E : Type*} [NormedAddCommGroup E] {W : Set E}
    (hbdd : Bornology.IsBounded W) : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ W, ‖w‖ ≤ R := by
  rcases hbdd.subset_closedBall (0 : E) with ⟨R, hR⟩
  refine ⟨max R 0, le_max_right _ _, fun w hw ↦ ?_⟩
  have hwR : ‖w‖ ≤ R := by simpa [dist_eq_norm] using hR hw
  exact hwR.trans (le_max_left _ _)

private lemma integrable_of_ae_mem_bounded {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {W : Set E} (hbdd : Bornology.IsBounded W)
    {X : Ω → E} (hX_meas : AEStronglyMeasurable X P) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ W) :
    Integrable X P := by
  rcases exists_norm_bound_of_isBounded hbdd with ⟨R, _, hR⟩
  refine Integrable.of_bound hX_meas R ?_
  filter_upwards [hX_mem] with ω hω
  exact hR (X ω) hω

/-- Bochner expectation of an a.e. `W`-valued random vector on a probability space lies in `W`
when `W` is closed, convex, and bounded. -/
theorem integral_mem_of_convex_closed_bounded {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Set E} (hW_conv : Convex ℝ W) (hW_closed : IsClosed W) (hbdd : Bornology.IsBounded W)
    {X : Ω → E} (hX_meas : AEStronglyMeasurable X P) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ W) :
    (∫ ω, X ω ∂P) ∈ W :=
  hW_conv.integral_mem hW_closed hX_mem (integrable_of_ae_mem_bounded hbdd hX_meas hX_mem)

/-- In a real Hilbert space, the expected squared deviation of a `W`-valued random vector from
its Bochner mean is at most `setRadius W ^ 2`. -/
theorem integral_norm_sub_integral_sq_le_setRadius_sq {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W : Set H} (hW_ne : W.Nonempty) (hbdd : Bornology.IsBounded W)
    {X : Ω → H} (hX_meas : AEStronglyMeasurable X P) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ W) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P ≤ setRadius W ^ 2 := by
  rcases exists_norm_bound_of_isBounded hbdd with ⟨R, _, hR⟩
  have hX_int : Integrable X P := integrable_of_ae_mem_bounded hbdd hX_meas hX_mem
  set m : H := ∫ ω', X ω' ∂P
  have h_sq_int : ∀ w : H, Integrable (fun ω ↦ ‖X ω - w‖ ^ 2) P := by
    intro w
    refine Integrable.of_bound ((hX_meas.sub aestronglyMeasurable_const).norm.pow 2)
      ((R + ‖w‖) ^ 2) ?_
    filter_upwards [hX_mem] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖X ω - w‖ ≤ R + ‖w‖ := (norm_sub_le _ _).trans (add_le_add_left (hR _ hω) _)
    nlinarith [norm_nonneg (X ω - w)]
  have h_center_le : ∀ w : H,
      ∫ ω, ‖X ω - m‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - w‖ ^ 2 ∂P := by
    intro w
    have h_inner_int : Integrable (fun ω ↦ ⟪X ω - m, m - w⟫) P :=
      ((innerSL ℝ (m - w)).integrable_comp (hX_int.sub (integrable_const m))).congr
        (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    have h_inner_zero : ∫ ω, ⟪X ω - m, m - w⟫ ∂P = 0 := by
      have hm0 : ∫ ω, (X ω - m) ∂P = 0 := by
        rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ, one_smul]
        exact sub_self m
      have hcomm := (innerSL ℝ (m - w)).integral_comp_comm (hX_int.sub (integrable_const m))
      have h0 : ∫ ω, ⟪m - w, X ω - m⟫ ∂P = 0 := by
        simpa only [innerSL_apply_apply, Pi.sub_apply] using
          hcomm.trans ((congrArg (innerSL ℝ (m - w)) hm0).trans (map_zero _))
      simpa only [real_inner_comm] using h0
    have h_expand : ∀ ω : Ω,
        ‖X ω - w‖ ^ 2 = ‖X ω - m‖ ^ 2 + (2 * ⟪X ω - m, m - w⟫ + ‖m - w‖ ^ 2) := by
      intro ω
      have hsub : X ω - w = (X ω - m) + (m - w) := by abel
      rw [hsub, norm_add_sq_real]
      ring
    simp_rw [h_expand]
    rw [integral_add (f := fun ω ↦ ‖X ω - m‖ ^ 2)
        (g := fun ω ↦ 2 * ⟪X ω - m, m - w⟫ + ‖m - w‖ ^ 2)
        (h_sq_int m) ((h_inner_int.const_mul 2).add (integrable_const (‖m - w‖ ^ 2))),
      integral_add (f := fun ω ↦ 2 * ⟪X ω - m, m - w⟫) (g := fun _ ↦ ‖m - w‖ ^ 2)
        (h_inner_int.const_mul 2) (integrable_const (‖m - w‖ ^ 2)),
      integral_const_mul, h_inner_zero, mul_zero, zero_add,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [sq_nonneg ‖m - w‖]
  have h_sqrt_le : Real.sqrt (∫ ω, ‖X ω - m‖ ^ 2 ∂P) ≤ setRadius W := by
    refine le_csInf (setRadius_set_nonempty hW_ne hbdd) fun r ⟨w, hw, hr⟩ ↦ ?_
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr w hw)
    have h_ae : ∀ᵐ ω ∂P, ‖X ω - w‖ ^ 2 ≤ r ^ 2 := by
      filter_upwards [hX_mem] with ω hω
      have h1 : ‖X ω - w‖ ≤ r := by simpa [norm_sub_rev] using hr (X ω) hω
      nlinarith [norm_nonneg (X ω - w)]
    have hint_le : ∫ ω, ‖X ω - w‖ ^ 2 ∂P ≤ r ^ 2 :=
      (integral_mono_ae (h_sq_int w) (integrable_const (r ^ 2)) h_ae).trans_eq
        (by simp [probReal_univ])
    exact Real.sqrt_le_iff.mpr ⟨hr0, (h_center_le w).trans hint_le⟩
  have h_nonneg : 0 ≤ ∫ ω, ‖X ω - m‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h_sq0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_sqrt_le 2
  rwa [Real.sq_sqrt h_nonneg] at h_sq0

end SetRadiusAndConvexIntegral

/-! ### 2. Exchangeable Indicator Covariance Bound (`IsValidResamplingPair`) -/

section ExchangeableIndicatorBound

private noncomputable def pairPerm {m : ℕ} (i j i' j' : Fin m) : Equiv.Perm (Fin m) :=
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap i i'
  let j'' : Fin m := σ₁ j
  Equiv.swap j'' j' * σ₁

private lemma pairPerm_apply_left {m : ℕ} (i j i' j' : Fin m) (hij : i ≠ j) (hij' : i' ≠ j') :
    pairPerm i j i' j' i = i' := by
  change (Equiv.swap ((Equiv.swap i i') j) j') ((Equiv.swap i i') i) = i'
  rw [Equiv.swap_apply_left]
  have hi'_ne1 : i' ≠ Equiv.swap i i' j := fun h ↦ hij ((Equiv.swap i i').injective (by
    rw [Equiv.swap_apply_left]; exact h))
  exact Equiv.swap_apply_of_ne_of_ne hi'_ne1 hij'

private lemma pairPerm_apply_right {m : ℕ} (i j i' j' : Fin m) :
    pairPerm i j i' j' j = j' := by
  change (Equiv.swap ((Equiv.swap i i') j) j') ((Equiv.swap i i') j) = j'
  rw [Equiv.swap_apply_left]

/-- Under a valid resampling pair, any two distinct indices `i ≠ j` have the same joint
inclusion probability as `(0, 1)`. -/
lemma IsValidResamplingPair.measureReal_inter_eq_zero_one
    {n : ℕ} {Q_full : Measure (Bag (n + 2))} {Q_loo : Measure (Bag (n + 1))}
    (hQ : IsValidResamplingPair Q_full Q_loo)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    Q_full.real ({r : Bag (n + 2) | i ∈ r} ∩ {r : Bag (n + 2) | j ∈ r}) =
      Q_full.real ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
        {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r}) := by
  let _ := hQ.isProb_full
  have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := Fin.ne_of_val_ne (by simp)
  let σ := pairPerm i j 0 1
  have hσi : σ i = 0 := pairPerm_apply_left i j 0 1 hij h01
  have hσj : σ j = 1 := pairPerm_apply_right i j 0 1
  have hpre :
      (Bag.map σ) ⁻¹' ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
        {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r}) =
        {r : Bag (n + 2) | i ∈ r} ∩ {r : Bag (n + 2) | j ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Bag.mem_map]
    constructor
    · rintro ⟨⟨a, ha, hσa⟩, ⟨b, hb, hσb⟩⟩
      exact ⟨σ.injective (hσa.trans hσi.symm) ▸ ha, σ.injective (hσb.trans hσj.symm) ▸ hb⟩
    · rintro ⟨hi, hj⟩
      exact ⟨⟨i, hi, hσi⟩, ⟨j, hj, hσj⟩⟩
  calc Q_full.real ({r : Bag (n + 2) | i ∈ r} ∩ {r : Bag (n + 2) | j ∈ r})
      = Q_full.real ((Bag.map σ) ⁻¹' ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
          {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r})) := by rw [hpre]
    _ = (Q_full.map (Bag.map σ)).real ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
          {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r}) := by
        rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    _ = Q_full.real ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
          {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r}) := by rw [hQ.symm σ]

private lemma integrable_of_bounded_bag {n : ℕ} {P : Measure (Bag n)} [IsProbabilityMeasure P]
    (f : Bag n → ℝ) (M : ℝ) (hf : ∀ r, ‖f r‖ ≤ M) : Integrable f P :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable M
    (Filter.Eventually.of_forall hf)

private lemma integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_sum_finset t _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exchangeable centered-indicator quadratic bound in a real inner product space:
`𝔼_{r ∼ 𝒬_{n+2}}[‖∑ i, (𝟏{i ∈ r} - p) u_i‖²] ≤ ((n + 2) / (n + 1)) p (1 - p) ∑ i ‖u_i‖²`. -/
theorem exchangeable_indicator_sum_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ}
    {Q_full : Measure (Bag (n + 2))} {Q_loo : Measure (Bag (n + 1))}
    (hQ : IsValidResamplingPair Q_full Q_loo) (u : Fin (n + 2) → H) :
    ∫ r : Bag (n + 2),
        ‖∑ i : Fin (n + 2), ((if i ∈ r then (1 : ℝ) else 0) - inclusionProb Q_full) • u i‖ ^
          2 ∂Q_full ≤
      (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * inclusionProb Q_full *
        (1 - inclusionProb Q_full) * ∑ i : Fin (n + 2), ‖u i‖ ^ 2 := by
  let _ := hQ.isProb_full
  set P : Measure (Bag (n + 2)) := Q_full
  set p : ℝ := inclusionProb P
  let X : Fin (n + 2) → Bag (n + 2) → ℝ :=
    fun i r ↦ (if i ∈ r then (1 : ℝ) else 0) - p
  have hp0 : 0 ≤ p := hQ.inclusionProb_nonneg
  have hp1 : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  have hX_bdd : ∀ i r, |X i r| ≤ 1 + p := by
    intro i r
    dsimp [X]
    by_cases hr : i ∈ r
    · simp only [hr, ↓reduceIte, abs_of_pos hp1]
      linarith
    · simp only [hr, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0]
      linarith
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    integrable_of_bounded_bag (X i) (1 + p) fun r ↦ by simpa [Real.norm_eq_abs] using hX_bdd i r
  have hX_prod_int : ∀ i j, Integrable (fun r ↦ X i r * X j r) P := fun i j ↦
    integrable_of_bounded_bag _ ((1 + p) ^ 2) fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (X i r), abs_nonneg (X j r), hX_bdd i r, hX_bdd j r]
  have h_ind_int : ∀ i : Fin (n + 2),
      ∫ r, (if i ∈ r then (1 : ℝ) else 0) ∂P = p := by
    intro i
    have h_eq : (fun r : Bag (n + 2) ↦ if i ∈ r then (1 : ℝ) else 0) =
        ({r : Bag (n + 2) | i ∈ r}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; by_cases hr : i ∈ r <;> simp [hr]
    rw [h_eq, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
      mul_one, hQ.measureReal_mem_eq_inclusionProb i]
  have h_diag : ∀ i : Fin (n + 2), ∫ r, X i r * X i r ∂P = p * (1 - p) := by
    intro i
    have h_pt : ∀ r : Bag (n + 2),
        X i r * X i r = (1 - 2 * p) * (if i ∈ r then (1 : ℝ) else 0) + p ^ 2 := by
      intro r; dsimp [X]; split_ifs <;> ring
    simp_rw [h_pt]
    have h1 : Integrable (fun r : Bag (n + 2) ↦ if i ∈ r then (1 : ℝ) else 0) P :=
      integrable_of_bounded_bag _ 1 fun r ↦ by split_ifs <;> norm_num
    rw [integral_add (h1.const_mul _) (integrable_const _), integral_const_mul, h_ind_int i,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  set c : ℝ :=
    P.real ({r : Bag (n + 2) | (0 : Fin (n + 2)) ∈ r} ∩
      {r : Bag (n + 2) | (1 : Fin (n + 2)) ∈ r}) - p ^ 2
  have hc_nonpos : c ≤ 0 := by
    have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := Fin.ne_of_val_ne (by simp)
    linarith [hQ.nonpos_cov 0 1 h01]
  have h_off : ∀ {i j : Fin (n + 2)}, i ≠ j → ∫ r, X i r * X j r ∂P = c := by
    intro i j hij
    let Sij : Set (Bag (n + 2)) := {r | i ∈ r} ∩ {r | j ∈ r}
    have h_pt : ∀ r : Bag (n + 2),
        X i r * X j r =
          Sij.indicator (fun _ ↦ (1 : ℝ)) r -
            (p * (if i ∈ r then (1 : ℝ) else 0) +
              (p * (if j ∈ r then (1 : ℝ) else 0) - p ^ 2)) := by
      intro r
      dsimp [X, Sij]
      by_cases hi : i ∈ r <;> by_cases hj : j ∈ r <;> simp [hi, hj] <;> ring
    have hS_int : Integrable (Sij.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
    have hi_int : Integrable (fun r : Bag (n + 2) ↦ if i ∈ r then (1 : ℝ) else 0) P :=
      integrable_of_bounded_bag _ 1 fun r ↦ by split_ifs <;> norm_num
    have hj_int : Integrable (fun r : Bag (n + 2) ↦ if j ∈ r then (1 : ℝ) else 0) P :=
      integrable_of_bounded_bag _ 1 fun r ↦ by split_ifs <;> norm_num
    have h_tail_int : Integrable
        (fun r : Bag (n + 2) ↦
          p * (if i ∈ r then (1 : ℝ) else 0) +
            (p * (if j ∈ r then (1 : ℝ) else 0) - p ^ 2)) P :=
      (hi_int.const_mul p).add ((hj_int.const_mul p).sub (integrable_const (p ^ 2)))
    simp_rw [h_pt]
    rw [integral_sub hS_int h_tail_int,
      integral_add (f := fun r ↦ p * if i ∈ r then (1 : ℝ) else 0)
        (g := fun r ↦ (p * if j ∈ r then (1 : ℝ) else 0) - p ^ 2)
        (hi_int.const_mul p) ((hj_int.const_mul p).sub (integrable_const (p ^ 2))),
      integral_sub (f := fun r ↦ p * if j ∈ r then (1 : ℝ) else 0) (g := fun _ ↦ p ^ 2)
        (hj_int.const_mul p) (integrable_const (p ^ 2)),
      integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      integral_const_mul, integral_const_mul, h_ind_int i, h_ind_int j,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hQ.measureReal_inter_eq_zero_one hij]
    dsimp [c]; ring
  -- Lower bound on `c` from `0 ≤ 𝔼[(∑ i, X i r)^2]`
  have hc_lower : 0 ≤ p * (1 - p) + ((n + 1 : ℕ) : ℝ) * c := by
    have h_sq_nonneg : 0 ≤ ∫ r, (∑ i : Fin (n + 2), X i r) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_expand : ∀ r : Bag (n + 2),
        (∑ i : Fin (n + 2), X i r) ^ 2 =
          ∑ i : Fin (n + 2), (X i r * X i r + ∑ j ∈ Finset.univ.erase i, X i r * X j r) := by
      intro r
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp_rw [h_expand] at h_sq_nonneg
    rw [integral_sum_finset (s := Finset.univ)
      (f := fun i r ↦ X i r * X i r + ∑ j ∈ Finset.univ.erase i, X i r * X j r)
      fun i _ ↦ (hX_prod_int i i).add
        (integrable_sum_finset _ _ fun j _ ↦ hX_prod_int i j)] at h_sq_nonneg
    have h_term : ∀ i : Fin (n + 2),
        ∫ r, (X i r * X i r + ∑ j ∈ Finset.univ.erase i, X i r * X j r) ∂P =
          p * (1 - p) + ((n + 1 : ℕ) : ℝ) * c := by
      intro i
      rw [integral_add (hX_prod_int i i) (integrable_sum_finset _ _ fun j _ ↦ hX_prod_int i j),
        h_diag i, integral_sum_finset (s := Finset.univ.erase i) (f := fun j r ↦ X i r * X j r)
          fun j _ ↦ hX_prod_int i j]
      have h_erase :
          ∑ j ∈ Finset.univ.erase i, ∫ r, X i r * X j r ∂P = ((n + 1 : ℕ) : ℝ) * c := by
        have h_each : ∀ j ∈ Finset.univ.erase i, ∫ r, X i r * X j r ∂P = c :=
          fun j hj ↦ h_off (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl h_each, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      rw [h_erase]
    simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at h_sq_nonneg
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  -- Expand Hilbert norm squared
  have h_norm_expand : ∀ r : Bag (n + 2),
      ‖∑ i : Fin (n + 2), X i r • u i‖ ^ 2 =
        ∑ i : Fin (n + 2),
          ((X i r * X i r) * ‖u i‖ ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (X i r * X j r) * ⟪u i, u j⟫) := by
    intro r
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, mul_assoc]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, mul_assoc]
  have h_norm_expand_fn :
      (fun r : Bag (n + 2) ↦
          ‖∑ i : Fin (n + 2), ((if i ∈ r then (1 : ℝ) else 0) - p) • u i‖ ^ 2) =
        fun r ↦
          ∑ i : Fin (n + 2),
            ((X i r * X i r) * ‖u i‖ ^ 2 +
              ∑ j ∈ Finset.univ.erase i, (X i r * X j r) * ⟪u i, u j⟫) :=
    funext h_norm_expand
  rw [h_norm_expand_fn]
  rw [integral_sum_finset (s := Finset.univ)
    (f := fun i r ↦
      (X i r * X i r) * ‖u i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, (X i r * X j r) * ⟪u i, u j⟫)
    fun i _ ↦ ((hX_prod_int i i).mul_const _).add
      (integrable_sum_finset _ _ fun j _ ↦ (hX_prod_int i j).mul_const _)]
  have h_int_term : ∀ i : Fin (n + 2),
      ∫ r, ((X i r * X i r) * ‖u i‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (X i r * X j r) * ⟪u i, u j⟫) ∂P =
        (p * (1 - p) - c) * ‖u i‖ ^ 2 + c * ∑ j : Fin (n + 2), ⟪u i, u j⟫ := by
    intro i
    rw [integral_add ((hX_prod_int i i).mul_const _)
        (integrable_sum_finset _ _ fun j _ ↦ (hX_prod_int i j).mul_const _),
      integral_mul_const, h_diag i,
      integral_sum_finset (s := Finset.univ.erase i) (f := fun j r ↦ (X i r * X j r) * ⟪u i, u j⟫)
        fun j _ ↦ (hX_prod_int i j).mul_const _]
    have h_erase :
        ∑ j ∈ Finset.univ.erase i, ∫ r, (X i r * X j r) * ⟪u i, u j⟫ ∂P =
          c * ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_mul_const, h_off (Finset.ne_of_mem_erase hj).symm]
    rw [h_erase, ← Finset.add_sum_erase _ (fun j ↦ ⟪u i, u j⟫) (Finset.mem_univ i),
      real_inner_self_eq_norm_sq]
    ring
  simp_rw [h_int_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_sum_inner :
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ⟪u i, u j⟫ = ‖∑ i : Fin (n + 2), u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [h_sum_inner]
  have h_coeff_le :
      p * (1 - p) - c ≤ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn1_pos]
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have h_sum_norm_nonneg : 0 ≤ ∑ i : Fin (n + 2), ‖u i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_norm_sq_nonneg : 0 ≤ ‖∑ i : Fin (n + 2), u i‖ ^ 2 := sq_nonneg _
  nlinarith

end ExchangeableIndicatorBound

/-! ### 3. Derandomized Hilbert-Space Bagging Stability (`thm:hilbert`) -/

section HilbertDerandomizedStability

/-- Deterministic derandomized bagging algorithm returning `𝔼_{r ∼ 𝒬_m, ξ}[𝒜(𝒟^r; ξ)]` at
dataset size `m` (with empty-bag expectation at `m = 0`). -/
noncomputable def derandomizedBaggingAlg {𝒵 H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (A : RandomizedAlgorithm 𝒵 H)
    (Q : ∀ n : ℕ, Measure (Bag (n + 1))) : ∀ m : ℕ, (Fin m → 𝒵) → H
  | 0, D => bagConditionalMean A D ⟨[]⟩
  | k + 1, D => derandomizedBaggedEstimate A (Q k) D

/-- **Theorem `thm:hilbert`**: if `𝒜` takes values in a nonempty closed bounded convex subset `W`
of a separable real Hilbert space `H` and `(𝒬_{n+2}, 𝒬_{n+1})` is a valid resampling pair, then
derandomized bagging has mean-square stability `(setRadius W ^ 2 / (n + 1)) * (p / (1 - p))` at
sample size `n + 2`. -/
theorem thm_hilbert {𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {W : Set H} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W) (hW_closed : IsClosed W)
    (hW_bdd : Bornology.IsBounded W) {A : RandomizedAlgorithm 𝒵 H}
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n)) :
    HasMeanSquareStability (DeterministicAlgorithm.toRandomized (derandomizedBaggingAlg A Q))
      (n + 1)
      ((setRadius W ^ 2 / ((n + 1 : ℕ) : ℝ)) *
        (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1))))) := by
  intro D
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  set P : Measure (Bag (n + 2)) := Q (n + 1)
  set p : ℝ := inclusionProb P
  have hp0 : 0 ≤ p := hQ.inclusionProb_nonneg
  have hp1 : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  set wHat : H := derandomizedBaggedEstimate A P D
  let wHatLoo : Fin (n + 2) → H := fun i ↦ derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  let wHatR : Bag (n + 2) → H := fun r ↦ bagConditionalMean A D r
  have hwHatR_mem : ∀ r : Bag (n + 2), wHatR r ∈ W := fun r ↦
    integral_mem_of_convex_closed_bounded hW_conv hW_closed hW_bdd
      (A.measurable_run r.length (subsampleDataset D r)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ hAW r.length (subsampleDataset D r) ξ)
  rcases exists_norm_bound_of_isBounded hW_bdd with ⟨R, _, hR⟩
  have hint : Integrable wHatR P :=
    Integrable.of_bound (measurable_of_countable wHatR).aestronglyMeasurable R
      (Filter.Eventually.of_forall fun r ↦ hR _ (hwHatR_mem r))
  set S_norm : ℝ := ∑ i : Fin (n + 2), ‖wHat - wHatLoo i‖ ^ 2
  have hLHS :
      ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            ∫ ξ, dist ((DeterministicAlgorithm.toRandomized (derandomizedBaggingAlg A Q)).run
                (n + 2) D ξ)
              ((DeterministicAlgorithm.toRandomized (derandomizedBaggingAlg A Q)).run
                (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure =
        ((n + 2 : ℕ) : ℝ)⁻¹ * S_norm := by
    simp [derandomizedBaggingAlg, dist_eq_norm,
      probReal_univ, wHat, wHatLoo, S_norm, P]
  rw [hLHS]
  let X : Fin (n + 2) → Bag (n + 2) → ℝ := fun i r ↦ (if i ∈ r then (1 : ℝ) else 0) - p
  let u : Fin (n + 2) → H := fun i ↦ wHat - wHatLoo i
  let f : Bag (n + 2) → H := fun r ↦ ∑ i : Fin (n + 2), X i r • u i
  let g : Bag (n + 2) → H := fun r ↦ wHatR r - wHat
  have hXi_bdd : ∀ (i : Fin (n + 2)) (r : Bag (n + 2)), |X i r| ≤ 1 + p := by
    intro i r
    dsimp [X]
    by_cases hr : i ∈ r
    · simp only [hr, ↓reduceIte, abs_of_pos hp1]
      linarith
    · simp only [hr, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0]
      linarith
  have hf_bdd : ∀ r, ‖f r‖ ≤ ∑ i : Fin (n + 2), (1 + p) * ‖u i‖ := by
    intro r
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hXi_bdd i r) (norm_nonneg _)
  have hg_bdd : ∀ r, ‖g r‖ ≤ R + ‖wHat‖ := fun r ↦
    (norm_sub_le _ _).trans (add_le_add_left (hR _ (hwHatR_mem r)) _)
  have hS_eq : S_norm = (1 - p)⁻¹ * ∫ r, ⟪f r, g r⟫ ∂P := by
    have h_term : ∀ i : Fin (n + 2),
        ‖u i‖ ^ 2 = (1 - p)⁻¹ * ∫ r, ⟪X i r • u i, g r⟫ ∂P := by
      intro i
      have hdiff := hQ.derandomizedBaggedEstimate_sub_leaveOneOut A D i hint
      have hint_i : Integrable (fun r ↦ X i r • g r) P :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
          ((1 + p) * (R + ‖wHat‖)) (Filter.Eventually.of_forall fun r ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hXi_bdd i r) (hg_bdd r) (norm_nonneg _) (by positivity))
      calc ‖u i‖ ^ 2
          = ⟪u i, u i⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪u i, (1 - p)⁻¹ • ∫ r, X i r • g r ∂P⟫ := by
            dsimp [u, wHat, wHatLoo, g, wHatR, X, p, P] at hdiff ⊢
            rw [hdiff]
        _ = (1 - p)⁻¹ * ⟪u i, ∫ r, X i r • g r ∂P⟫ := inner_smul_right _ _ _
        _ = (1 - p)⁻¹ * ∫ r, ⟪u i, X i r • g r⟫ ∂P := by
            congr 1
            simpa only [innerSL_apply_apply] using
              ((innerSL ℝ (u i)).integral_comp_comm hint_i).symm
        _ = (1 - p)⁻¹ * ∫ r, ⟪X i r • u i, g r⟫ ∂P := by
            congr 2
            ext r
            rw [inner_smul_right, inner_smul_left]
            simp
    have h_int_i : ∀ i : Fin (n + 2), Integrable (fun r ↦ ⟪X i r • u i, g r⟫) P := fun i ↦
      integrable_of_bounded_bag _ ((1 + p) * ‖u i‖ * (R + ‖wHat‖)) fun r ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hXi_bdd i r) (norm_nonneg _))
          (hg_bdd r) (norm_nonneg _) (by positivity)
    calc S_norm
        = ∑ i : Fin (n + 2), ‖u i‖ ^ 2 := rfl
      _ = ∑ i : Fin (n + 2), (1 - p)⁻¹ * ∫ r, ⟪X i r • u i, g r⟫ ∂P :=
          Finset.sum_congr rfl fun i _ ↦ h_term i
      _ = (1 - p)⁻¹ * ∑ i : Fin (n + 2), ∫ r, ⟪X i r • u i, g r⟫ ∂P := by
          rw [Finset.mul_sum]
      _ = (1 - p)⁻¹ * ∫ r, ∑ i : Fin (n + 2), ⟪X i r • u i, g r⟫ ∂P := by
          rw [integral_sum_finset _ _ fun i _ ↦ h_int_i i]
      _ = (1 - p)⁻¹ * ∫ r, ⟪f r, g r⟫ ∂P := by
          congr 2; ext r; rw [sum_inner]
  -- Cauchy-Schwarz for `∫ r, ⟪f r, g r⟫ ∂P`
  set M_f : ℝ := ∑ i : Fin (n + 2), (1 + p) * ‖u i‖
  set M_g : ℝ := R + ‖wHat‖
  have hf2_int : Integrable (fun r ↦ ‖f r‖ ^ 2) P :=
    integrable_of_bounded_bag _ (M_f ^ 2) fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (f r), hf_bdd r]
  have hg2_int : Integrable (fun r ↦ ‖g r‖ ^ 2) P :=
    integrable_of_bounded_bag _ (M_g ^ 2) fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (g r), hg_bdd r]
  have hfg_int : Integrable (fun r ↦ ‖f r‖ * ‖g r‖) P :=
    integrable_of_bounded_bag _ (M_f * M_g) fun r ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hf_bdd r) (hg_bdd r) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have h_inner_int : Integrable (fun r ↦ ⟪f r, g r⟫) P :=
    integrable_of_bounded_bag _ (M_f * M_g) fun r ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf_bdd r) (hg_bdd r) (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
  set A_val : ℝ := Real.sqrt (∫ r, ‖f r‖ ^ 2 ∂P)
  set B_val : ℝ := Real.sqrt (∫ r, ‖g r‖ ^ 2 ∂P)
  have hA_sq : A_val ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B_val ^ 2 = ∫ r, ‖g r‖ ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_cs : ∫ r, ⟪f r, g r⟫ ∂P ≤ A_val * B_val := by
    refine (integral_mono h_inner_int hfg_int fun r ↦ real_inner_le_norm _ _).trans ?_
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ r, ‖f r‖ ^ 2 ∂P)) with hA0 | hA_pos
    · have hA0' : A_val = 0 := hA0.symm
      have hf0 : ∫ r, ‖f r‖ ^ 2 ∂P = 0 := by rw [← hA_sq, hA0']; ring
      have hae : (fun r ↦ ‖f r‖ ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2_int).mp hf0
      have hfg0 : (fun r ↦ ‖f r‖ * ‖g r‖) =ᵐ[P] 0 := by
        filter_upwards [hae] with r hr
        simp [sq_eq_zero_iff.mp hr]
      rw [hA0', zero_mul, integral_congr_ae hfg0]
      simp
    · rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ r, ‖g r‖ ^ 2 ∂P)) with hB0 | hB_pos
      · have hB0' : B_val = 0 := hB0.symm
        have hg0 : ∫ r, ‖g r‖ ^ 2 ∂P = 0 := by rw [← hB_sq, hB0']; ring
        have hae : (fun r ↦ ‖g r‖ ^ 2) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2_int).mp hg0
        have hfg0 : (fun r ↦ ‖f r‖ * ‖g r‖) =ᵐ[P] 0 := by
          filter_upwards [hae] with r hr
          simp [sq_eq_zero_iff.mp hr]
        rw [hB0', mul_zero, integral_congr_ae hfg0]
        simp
      · have h_amgm : ∀ r : Bag (n + 2),
            2 * (‖f r‖ * ‖g r‖) / (A_val * B_val) ≤
              ‖f r‖ ^ 2 / A_val ^ 2 + ‖g r‖ ^ 2 / B_val ^ 2 := by
          intro r
          have h0 : 0 ≤ (‖f r‖ / A_val - ‖g r‖ / B_val) ^ 2 := sq_nonneg _
          have hA_ne : A_val ≠ 0 := hA_pos.ne'
          have hB_ne : B_val ≠ 0 := hB_pos.ne'
          have hid : ‖f r‖ ^ 2 / A_val ^ 2 + ‖g r‖ ^ 2 / B_val ^ 2 -
              2 * (‖f r‖ * ‖g r‖) / (A_val * B_val) =
              (‖f r‖ / A_val - ‖g r‖ / B_val) ^ 2 := by
            field_simp; ring
          linarith
        have h_int_amgm :=
          integral_mono ((hfg_int.const_mul 2).div_const _)
            ((hf2_int.div_const _).add (hg2_int.div_const _)) h_amgm
        dsimp only [Pi.add_apply] at h_int_amgm
        rw [integral_div, integral_const_mul,
          integral_add (f := fun r ↦ ‖f r‖ ^ 2 / A_val ^ 2)
            (g := fun r ↦ ‖g r‖ ^ 2 / B_val ^ 2) (hf2_int.div_const _) (hg2_int.div_const _),
          integral_div, integral_div, ← hA_sq, ← hB_sq,
          div_self (pow_ne_zero 2 hA_pos.ne'), div_self (pow_ne_zero 2 hB_pos.ne')] at h_int_amgm
        rw [div_le_iff₀ (mul_pos hA_pos hB_pos)] at h_int_amgm
        linarith
  have hB_le : B_val ≤ setRadius W := by
    have hg_var : ∫ r, ‖g r‖ ^ 2 ∂P ≤ setRadius W ^ 2 :=
      integral_norm_sub_integral_sq_le_setRadius_sq hW_ne hW_bdd
        (measurable_of_countable wHatR).aestronglyMeasurable
        (Filter.Eventually.of_forall hwHatR_mem)
    exact Real.sqrt_le_iff.mpr ⟨setRadius_nonneg W, hg_var⟩
  have hA_le : A_val ≤
      Real.sqrt ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm) :=
    Real.sqrt_le_sqrt (exchangeable_indicator_sum_norm_sq_le hQ u)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖u i‖)
    with hS0 | hS_pos
  · have hS0' : S_norm = 0 := hS0.symm
    rw [hS0', mul_zero]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg hp0 hp1.le)
  · have hrW0 : 0 ≤ setRadius W := setRadius_nonneg W
    have h_step1 : S_norm ≤
        (1 - p)⁻¹ *
          (Real.sqrt ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm) *
            setRadius W) := by
      conv_lhs => rw [hS_eq]
      refine mul_le_mul_of_nonneg_left (h_cs.trans ?_) (inv_nonneg.mpr hp1.le)
      exact mul_le_mul hA_le hB_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h_sq : S_norm ^ 2 ≤
        ((1 - p)⁻¹) ^ 2 *
          ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm * setRadius W ^ 2) := by
      have h_rhs_nonneg : 0 ≤
          (1 - p)⁻¹ *
            (Real.sqrt ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm) *
              setRadius W) := by positivity
      have h_sq0 := pow_le_pow_left₀ hS_pos.le h_step1 2
      have h_inner_nonneg :
          0 ≤ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt h_inner_nonneg] at h_sq0
      exact h_sq0.trans_eq (by ring)
    have h1p_ne : 1 - p ≠ 0 := hp1.ne'
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h_cancel : S_norm ≤
        ((1 - p)⁻¹) ^ 2 *
          ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * setRadius W ^ 2) := by
      refine le_of_mul_le_mul_right ?_ hS_pos
      calc S_norm * S_norm = S_norm ^ 2 := (sq S_norm).symm
        _ ≤ ((1 - p)⁻¹) ^ 2 *
              ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * S_norm *
                setRadius W ^ 2) := h_sq
        _ = ((1 - p)⁻¹) ^ 2 *
              ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * setRadius W ^ 2) *
                S_norm := by ring
    calc ((n + 2 : ℕ) : ℝ)⁻¹ * S_norm
        ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
            (((1 - p)⁻¹) ^ 2 *
              ((((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * p * (1 - p) * setRadius W ^ 2)) :=
          mul_le_mul_of_nonneg_left h_cancel (by positivity)
      _ = (setRadius W ^ 2 / ((n + 1 : ℕ) : ℝ)) * (p / (1 - p)) := by
          field_simp [h1p_ne, hn1_ne, hn2_ne]

/-- **Corollary `cor:eps_delta_stability`**: tail stability `(ε, δ)` for derandomized bagging
whenever `0 < ε` and `δ * ε² ≥ (setRadius W ^ 2 / (n + 1)) * (p / (1 - p))`. -/
theorem cor_eps_delta_stability {𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {W : Set H} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W) (hW_closed : IsClosed W)
    (hW_bdd : Bornology.IsBounded W) {A : RandomizedAlgorithm 𝒵 H}
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n))
    {ε δ : ℝ} (hε : 0 < ε)
    (hδε : (setRadius W ^ 2 / ((n + 1 : ℕ) : ℝ)) *
      (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1)))) ≤ δ * ε ^ 2) :
    HasTailStability (DeterministicAlgorithm.toRandomized (derandomizedBaggingAlg A Q))
      (n + 1) ε δ :=
  (thm_hilbert hW_ne hW_conv hW_closed hW_bdd hAW n hQ).hasTailStability hε hδε
    fun _ _ ↦ by simp only [DeterministicAlgorithm.toRandomized_run]; exact integrable_const _

end HilbertDerandomizedStability

/-! ### 4. Vector Concentration and Finite-`B` Bagging Stability
(`thm:hayes`, `cor:hilbert_finite_B`) -/

section VectorHoeffdingAndFiniteBagging

/-- **Second-moment part of Theorem `thm:hayes`**: for `B ≥ 1` independent random vectors
`w_1, …, w_B` in a separable real Hilbert space `H` with `‖w_b - 𝔼[w_b]‖ ≤ C` a.s.,
`𝔼[‖B⁻¹ ∑_{b=1}^B (w_b - 𝔼[w_b])‖²] ≤ C² e² / B`. -/
theorem thm_hayes_second_moment {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {B : ℕ} (hB : 1 ≤ B) {w : Fin B → Ω → H} (h_indep : iIndepFun w P)
    (h_meas : ∀ b, AEMeasurable (w b) P) {C : ℝ}
    (h_bound : ∀ b, ∀ᵐ ω ∂P, ‖w b ω - ∫ ω', w b ω' ∂P‖ ≤ C) :
    ∫ ω, ‖(B : ℝ)⁻¹ • ∑ b : Fin B, (w b ω - ∫ ω', w b ω' ∂P)‖ ^ 2 ∂P ≤
      C ^ 2 * Real.exp 2 / (B : ℝ) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one hB
  have hC0 : 0 ≤ C := by
    obtain ⟨ω₀, hω₀⟩ := (h_bound ⟨0, hB_pos⟩).exists
    exact (norm_nonneg _).trans hω₀
  let X : Fin B → Ω → H := fun b ω ↦ w b ω - ∫ ω', w b ω' ∂P
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun b x ↦ x - ∫ ω', w b ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hX_meas : ∀ b, AEMeasurable (X b) P := fun b ↦ (h_meas b).sub aemeasurable_const
  have hX_int : ∀ b, Integrable (X b) P := fun b ↦
    Integrable.of_bound (hX_meas b).aestronglyMeasurable C (h_bound b)
  have hX_mean : ∀ b, ∫ ω, X b ω ∂P = 0 := by
    intro b
    have hw_int : Integrable (w b) P := by
      have heq : w b = fun ω ↦ X b ω + ∫ ω', w b ω' ∂P := by ext ω; dsimp [X]; abel
      rw [heq]; exact (hX_int b).add (integrable_const _)
    rw [integral_sub hw_int (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have h_ortho :=
    PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq hX_indep (s := Finset.univ)
      hX_meas (fun b _ ↦ hX_mean b) (fun b _ ↦ h_bound b)
  have h_term_sq : ∀ b : Fin B, ∫ ω, ‖X b ω‖ ^ 2 ∂P ≤ C ^ 2 := by
    intro b
    have h_sq_int : Integrable (fun ω ↦ ‖X b ω‖ ^ 2) P :=
      Integrable.of_bound ((hX_meas b).aestronglyMeasurable.norm.pow 2) (C ^ 2) (by
        filter_upwards [h_bound b] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (X b ω)])
    refine (integral_mono_ae h_sq_int (integrable_const (C ^ 2)) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [h_bound b] with ω hω; nlinarith [norm_nonneg (X b ω)]
  have h_sum_sq : ∫ ω, ‖∑ b : Fin B, X b ω‖ ^ 2 ∂P ≤ (B : ℝ) * C ^ 2 := by
    rw [h_ortho]; exact (Finset.sum_le_sum fun b _ ↦ h_term_sq b).trans_eq (by simp)
  have h_scale :
      (fun ω : Ω ↦ ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖ ^ 2) =
        fun ω ↦ ((B : ℝ)⁻¹) ^ 2 * ‖∑ b : Fin B, X b ω‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [h_scale, integral_const_mul]
  have hB_ne : (B : ℝ) ≠ 0 := by positivity
  calc ((B : ℝ)⁻¹) ^ 2 * ∫ ω, ‖∑ b : Fin B, X b ω‖ ^ 2 ∂P
      ≤ ((B : ℝ)⁻¹) ^ 2 * ((B : ℝ) * C ^ 2) := mul_le_mul_of_nonneg_left h_sum_sq (sq_nonneg _)
    _ = C ^ 2 / (B : ℝ) := by field_simp [hB_ne]
    _ ≤ C ^ 2 * Real.exp 2 / (B : ℝ) := by
        have hexp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        gcongr; nlinarith [sq_nonneg C]

/-- Counterexample to the un-repaired `1 / (2 * B)` tail constant in Theorem `thm:hayes`: for
`B = 10` i.i.d. Rademacher variables `X_b ∈ {-1, 1}` (`C = 1`) and `δ = 1 / 100`, the event
`‖10⁻¹ • ∑ b, (w_b - 𝔼[w_b])‖ ≤ √((1 / 20) * log(200 * e²))` has probability at most
`1013 / 1024 < 99 / 100`. -/
theorem thm_hayes_counterexample :
    let P : Measure (Fin 10 → ℝ) :=
      Measure.pi fun _ : Fin 10 ↦ TauCeti.Probability.rademacherMeasure
    let w : Fin 10 → (Fin 10 → ℝ) → ℝ := fun b ω ↦ ω b
    let C : ℝ := 1
    let δ : ℝ := 1 / 100
    IsProbabilityMeasure P ∧
      iIndepFun w P ∧
      (∀ b, ∫ ω, w b ω ∂P = 0) ∧
      (∀ b, ∀ᵐ ω ∂P, ‖w b ω - ∫ ω', w b ω' ∂P‖ ≤ C) ∧
      P.real {ω | ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, (w b ω - ∫ ω', w b ω' ∂P)‖ ≤
        C * Real.sqrt ((1 / (2 * (10 : ℝ))) * Real.log (2 * Real.exp 2 / δ))} < 1 - δ := by
  dsimp only
  set P : Measure (Fin 10 → ℝ) :=
    Measure.pi fun _ : Fin 10 ↦ TauCeti.Probability.rademacherMeasure
  let w : Fin 10 → (Fin 10 → ℝ) → ℝ := fun b ω ↦ ω b
  have h_indep : iIndepFun w P :=
    iIndepFun_pi (μ := fun _ : Fin 10 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ r ↦ r) fun _ ↦ measurable_id.aemeasurable
  have h_eval (b : Fin 10) :
      MeasurePreserving (fun ω : Fin 10 → ℝ ↦ ω b) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 10 ↦ TauCeti.Probability.rademacherMeasure) b
  have h_mean (b : Fin 10) : ∫ ω, w b ω ∂P = 0 := by
    calc ∫ ω, w b ω ∂P
        = ∫ r, r ∂(P.map (fun ω : Fin 10 → ℝ ↦ ω b)) :=
          (integral_map (h_eval b).measurable.aemeasurable
            measurable_id.aestronglyMeasurable).symm
      _ = ∫ r, r ∂TauCeti.Probability.rademacherMeasure := by rw [(h_eval b).map_eq]
      _ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have h_bound (b : Fin 10) : ∀ᵐ ω ∂P, ‖w b ω - ∫ ω', w b ω' ∂P‖ ≤ (1 : ℝ) := by
    rw [h_mean b]
    filter_upwards [(h_eval b).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    dsimp at hω
    rcases hω with h | h <;> simp [w, h]
  refine ⟨inferInstance, h_indep, h_mean, h_bound, ?_⟩
  simp only [w, h_mean, sub_zero]
  set t : ℝ := 1 * Real.sqrt ((1 / (2 * (10 : ℝ))) * Real.log (2 * Real.exp 2 / (1 / 100)))
  have ht_lt : t < 4 / 5 := by
    have he1_le : Real.exp 1 ≤ 3 := by
      have hq := Real.exp_le_one_add_add_sq_div_of_le (x := (1 : ℝ)) (c := (1 : ℝ))
        le_rfl (by norm_num) (by norm_num)
      linarith
    have he2_le : Real.exp 2 ≤ 9 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have he1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he11 : (2048 : ℝ) ≤ Real.exp 11 := by
      have h11 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h11]
      calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
        _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he1_ge 11
    have hlog : Real.log (2 * Real.exp 2 / (1 / 100)) ≤ 11 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      linarith
    have h_inner : (1 / (2 * (10 : ℝ))) * Real.log (2 * Real.exp 2 / (1 / 100)) < (4 / 5) ^ 2 := by
      linarith
    dsimp only [t]
    rw [one_mul, Real.sqrt_lt' (by norm_num)]
    exact h_inner
  let x₀ : Fin 10 → ℝ := fun _ ↦ 1
  let f_flip : Fin 10 → (Fin 10 → ℝ) := fun b ↦ Function.update x₀ b (-1)
  have hf_inj : Function.Injective f_flip := by
    intro b₁ b₂ h
    by_contra hne
    have hv := congrFun h b₁
    simp [f_flip, x₀, hne] at hv
    norm_num at hv
  let s : Finset (Fin 10 → ℝ) := insert x₀ (Finset.univ.image f_flip)
  have hx₀_notMem : x₀ ∉ Finset.univ.image f_flip := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro b hb
    have hv := congrFun hb b
    simp [f_flip, x₀] at hv
    norm_num at hv
  have hs_card : s.card = 11 := by
    rw [Finset.card_insert_of_notMem hx₀_notMem, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
  have hs_pm1 : ∀ ω ∈ s, ∀ b : Fin 10, ω b = -1 ∨ ω b = 1 := by
    intro ω hω b
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hω
    rcases hω with rfl | ⟨b', rfl⟩
    · exact Or.inr rfl
    · by_cases hbb' : b = b'
      · subst hbb'; exact Or.inl (by simp [f_flip])
      · exact Or.inr (by simp [f_flip, x₀, hbb'])
  have hs_disj :
      (s : Set (Fin 10 → ℝ)) ⊆ {ω | ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖ ≤ t}ᶜ := by
    intro ω hω hmem
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul] at hmem
    simp only [Finset.mem_coe, s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hω
    rcases hω with rfl | ⟨b', rfl⟩
    · have hsum : (10 : ℝ)⁻¹ * ∑ b : Fin 10, w b x₀ = 1 := by
        simp [w, x₀]
      rw [hsum, abs_one] at hmem
      linarith
    · have hsum_eq : ∑ b : Fin 10, w b (f_flip b') = 8 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b')]
        have h_other : ∑ b ∈ Finset.univ.erase b', w b (f_flip b') = 9 := by
          have h_each : ∀ b ∈ Finset.univ.erase b', w b (f_flip b') = 1 := by
            intro b hb
            simp [w, f_flip, x₀, Finset.ne_of_mem_erase hb]
          rw [Finset.sum_congr rfl h_each, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ b'), Finset.card_univ, Fintype.card_fin]
          norm_num
        rw [h_other]
        simp [w, f_flip]
        norm_num
      rw [hsum_eq] at hmem
      have habs : |(10 : ℝ)⁻¹ * 8| = 4 / 5 := by norm_num
      rw [habs] at hmem
      linarith
  have hs_meas_atom : ∀ ω ∈ s, P {ω} = ((1 / 2 : ℝ≥0∞)) ^ 10 := by
    intro ω hω
    rw [Measure.pi_singleton]
    have h_each : ∀ b : Fin 10,
        TauCeti.Probability.rademacherMeasure {ω b} = (1 / 2 : ℝ≥0∞) := by
      intro b
      rw [TauCeti.Probability.rademacherMeasure_singleton,
        ite_eq_left_iff.mpr fun h ↦ absurd (hs_pm1 ω hω b) h]
    simp [h_each]
  have hs_real : P.real (s : Set (Fin 10 → ℝ)) = 11 / 1024 := by
    rw [measureReal_def,
      show (s : Set (Fin 10 → ℝ)) = ⋃ ω ∈ s, ({ω} : Set (Fin 10 → ℝ)) by ext x; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
    have h_sum_eq : ∑ ω ∈ s, P {ω} = 11 * ((1 / 2 : ℝ≥0∞)) ^ 10 := by
      rw [Finset.sum_congr rfl hs_meas_atom, Finset.sum_const, hs_card]
      norm_num
    rw [h_sum_eq]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hcompl_eq :
      {ω : Fin 10 → ℝ | ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖ ≤ t}ᶜ =
        {ω : Fin 10 → ℝ | t < ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖} := by
    ext ω; simp
  have h_le_compl :
      (11 / 1024 : ℝ) ≤
        P.real {ω : Fin 10 → ℝ | t < ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖} := by
    rw [← hs_real, ← hcompl_eq]
    exact measureReal_mono hs_disj
  have h_prob_compl :
      P.real {ω | ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖ ≤ t} =
        1 - P.real {ω | t < ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖} := by
    have hmeas : MeasurableSet {ω : Fin 10 → ℝ | ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖ ≤ t} :=
      (by fun_prop : Continuous fun ω : Fin 10 → ℝ ↦
        ‖(10 : ℝ)⁻¹ • ∑ b : Fin 10, w b ω‖).measurable measurableSet_Iic
    rw [← hcompl_eq, probReal_compl_eq_one_sub hmeas]; ring
  linarith

/-- **Repaired tail inequality for Theorem `thm:hayes`**: for `B ≥ 1` independent random vectors
`w_1, …, w_B` in a separable real Hilbert space `H` with `‖w_b - 𝔼[w_b]‖ ≤ C` a.s., and any
`δ ∈ (0, 1]`,
`ℙ{‖B⁻¹ ∑_{b=1}^B (w_b - 𝔼[w_b])‖ ≤ C * √((8 / B) * log(exp(1 / 4) / δ))} ≥ 1 - δ`. -/
theorem thm_hayes_repaired {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {B : ℕ} (hB : 1 ≤ B) {w : Fin B → Ω → H} (h_indep : iIndepFun w P)
    (h_meas : ∀ b, AEMeasurable (w b) P) {C : ℝ}
    (h_bound : ∀ b, ∀ᵐ ω ∂P, ‖w b ω - ∫ ω', w b ω' ∂P‖ ≤ C)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ‖(B : ℝ)⁻¹ • ∑ b : Fin B, (w b ω - ∫ ω', w b ω' ∂P)‖ ≤
      C * Real.sqrt ((8 / (B : ℝ)) * Real.log (Real.exp (1 / 4) / δ))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one hB
  have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hC0 : 0 ≤ C := by
    obtain ⟨ω₀, hω₀⟩ := (h_bound ⟨0, hB_pos⟩).exists
    exact (norm_nonneg _).trans hω₀
  let X : Fin B → Ω → H := fun b ω ↦ w b ω - ∫ ω', w b ω' ∂P
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun b x ↦ x - ∫ ω', w b ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hX_meas : ∀ b, AEMeasurable (X b) P := fun b ↦ (h_meas b).sub aemeasurable_const
  have hX_int : ∀ b, Integrable (X b) P := fun b ↦
    Integrable.of_bound (hX_meas b).aestronglyMeasurable C (h_bound b)
  have hX_mean : ∀ b, ∫ ω, X b ω ∂P = 0 := by
    intro b
    have hw_int : Integrable (w b) P := by
      have heq : w b = fun ω ↦ X b ω + ∫ ω', w b ω' ∂P := by ext ω; dsimp [X]; abel
      rw [heq]
      exact (hX_int b).add (integrable_const _)
    rw [integral_sub hw_int (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have h_sq : ∀ b : Fin B, ∫ ω, ‖X b ω‖ ^ 2 ∂P ≤ C ^ 2 := by
    intro b
    have h_sq_int : Integrable (fun ω ↦ ‖X b ω‖ ^ 2) P :=
      Integrable.of_bound ((hX_meas b).aestronglyMeasurable.norm.pow 2) (C ^ 2) (by
        filter_upwards [h_bound b] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (X b ω)])
    refine (integral_mono_ae h_sq_int (integrable_const (C ^ 2)) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [h_bound b] with ω hω
    nlinarith [norm_nonneg (X b ω)]
  set t : ℝ := C * Real.sqrt ((8 / (B : ℝ)) * Real.log (Real.exp (1 / 4) / δ))
  let S : Set Ω := {ω : Ω | ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖ ≤ t}
  have hS_compl : Sᶜ = {ω : Ω | t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖} := by
    ext ω; simp [S]
  have h_tail : P.real {ω : Ω | t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖} ≤ δ := by
    by_cases ht_ge_C : C ≤ t
    · have hae : ∀ᵐ ω ∂P, ¬ (t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖) := by
        have hall : ∀ᵐ ω ∂P, ∀ b : Fin B, ‖X b ω‖ ≤ C := ae_all_iff.mpr h_bound
        filter_upwards [hall] with ω hω
        rw [not_lt]
        calc ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖
            = (B : ℝ)⁻¹ * ‖∑ b : Fin B, X b ω‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖X b ω‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (B : ℝ)⁻¹ * ∑ _ : Fin B, C :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hω b) (by positivity)
          _ = C := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hB_r_pos.ne']
          _ ≤ t := ht_ge_C
      have h0 : P {ω : Ω | t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖} = 0 := by
        rw [ae_iff] at hae
        convert hae using 2
        ext ω
        exact not_not.symm
      simp [measureReal_def, h0, hδ₀.le]
    · have ht_lt_C : t < C := not_le.mp ht_ge_C
      have hC_pos : 0 < C := lt_of_le_of_lt (by positivity) ht_lt_C
      have hlog_pos : 0 < Real.log (Real.exp (1 / 4) / δ) := by
        refine Real.log_pos ?_
        rw [one_lt_div hδ₀]
        exact lt_of_le_of_lt hδ₁ (Real.one_lt_exp_iff.mpr (by norm_num))
      have ht_pos : 0 < t := mul_pos hC_pos (Real.sqrt_pos.mpr (by positivity))
      have ht_lt_div : t < C ^ 2 / C := by
        have hsqC : C ^ 2 / C = C := by field_simp [hC_pos.ne']
        rwa [hsqC]
      have h_sub :
          {ω : Ω | t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖} ⊆
            {ω : Ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖} :=
        fun ω (h : t < ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖) ↦
          show t ≤ ‖(B : ℝ)⁻¹ • ∑ b : Fin B, X b ω‖ from le_of_lt h
      have h_vb :=
        PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le hB_pos hX_indep
          hX_meas hX_mean h_bound h_sq ht_pos ht_lt_div
      refine (measureReal_mono h_sub).trans (h_vb.trans ?_)
      have hB_ne : (B : ℝ) ≠ 0 := hB_r_pos.ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have ht_sq : t ^ 2 = C ^ 2 * ((8 / (B : ℝ)) * Real.log (Real.exp (1 / 4) / δ)) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hexp_arg :
          -(t ^ 2 * (B : ℝ)) / (8 * C ^ 2) + 1 / 4 = Real.log δ := by
        rw [ht_sq]
        have hsimpl :
            -(C ^ 2 * ((8 / (B : ℝ)) * Real.log (Real.exp (1 / 4) / δ)) * (B : ℝ)) /
              (8 * C ^ 2) = -Real.log (Real.exp (1 / 4) / δ) := by
          field_simp [hB_ne, hC_ne]
        rw [hsimpl, Real.log_div (Real.exp_ne_zero _) hδ₀.ne', Real.log_exp]
        ring
      rw [hexp_arg, Real.exp_log hδ₀]
  have huniv_le : (1 : ℝ) ≤ P.real S + P.real Sᶜ := by
    calc (1 : ℝ) = P.real (Set.univ : Set Ω) := probReal_univ.symm
      _ = P.real (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
  rw [hS_compl] at huniv_le
  change 1 - δ ≤ P.real S
  linarith

private lemma measurable_run_bagSeed {𝒵 H : Type*} [MeasurableSpace H]
    (A : RandomizedAlgorithm 𝒵 H) {m : ℕ} (D : Fin m → 𝒵) :
    Measurable fun p : Bag m × ℝ ↦ A.run p.1.length (subsampleDataset D p.1) p.2 := by
  intro s hs
  have heq :
      (fun p : Bag m × ℝ ↦ A.run p.1.length (subsampleDataset D p.1) p.2) ⁻¹' s =
        ⋃ r : Bag m, ({r} : Set (Bag m)) ×ˢ
          ((fun ξ : ℝ ↦ A.run r.length (subsampleDataset D r) ξ) ⁻¹' s) := by
    ext ⟨r, ξ⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun r ↦
    (measurableSet_singleton r).prod (A.measurable_run r.length (subsampleDataset D r) hs)

private lemma baggedEstimate_l2_error_le {𝒵 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {W : Set H} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    (hW_closed : IsClosed W) (hW_bdd : Bornology.IsBounded W)
    {A : RandomizedAlgorithm 𝒵 H}
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {m : ℕ} {Q : Measure (Bag m)} [IsProbabilityMeasure Q]
    (D : Fin m → 𝒵) {B : ℕ} (hB : 1 ≤ B) :
    let P0 : Measure (Bag m × ℝ) := Q.prod seedMeasure
    let PB : Measure (Fin B → Bag m × ℝ) := Measure.pi fun _ : Fin B ↦ P0
    ∫ ω : Fin B → Bag m × ℝ,
        ‖baggedEstimate A D B ω - derandomizedBaggedEstimate A Q D‖ ^ 2 ∂PB ≤
      4 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by
  intro P0 PB
  let w0 : Bag m × ℝ → H := fun p ↦ A.run p.1.length (subsampleDataset D p.1) p.2
  have hw0_meas : Measurable w0 := measurable_run_bagSeed A D
  have hw0_mem : ∀ p : Bag m × ℝ, w0 p ∈ W := fun p ↦ hAW p.1.length (subsampleDataset D p.1) p.2
  have hw0_int : Integrable w0 P0 :=
    integrable_of_ae_mem_bounded hW_bdd hw0_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hw0_mem)
  have hmean0 : ∫ p : Bag m × ℝ, w0 p ∂P0 = derandomizedBaggedEstimate A Q D := by
    rw [integral_prod w0 hw0_int]
    rfl
  let w : Fin B → (Fin B → Bag m × ℝ) → H := fun b ω ↦ w0 (ω b)
  have h_indep : iIndepFun w PB :=
    iIndepFun_pi (μ := fun _ : Fin B ↦ P0) (X := fun _ ↦ w0) fun _ ↦ hw0_meas.aemeasurable
  have h_eval (b : Fin B) : MeasurePreserving (fun ω : Fin B → Bag m × ℝ ↦ ω b) PB P0 :=
    measurePreserving_eval (fun _ : Fin B ↦ P0) b
  have h_meas (b : Fin B) : AEMeasurable (w b) PB :=
    (hw0_meas.comp (h_eval b).measurable).aemeasurable
  have h_mean_b (b : Fin B) : ∫ ω, w b ω ∂PB = derandomizedBaggedEstimate A Q D := by
    calc ∫ ω, w b ω ∂PB
        = ∫ p, w0 p ∂(PB.map (fun ω : Fin B → Bag m × ℝ ↦ ω b)) :=
          (integral_map (h_eval b).measurable.aemeasurable hw0_meas.aestronglyMeasurable).symm
      _ = ∫ p, w0 p ∂P0 := by rw [(h_eval b).map_eq]
      _ = derandomizedBaggedEstimate A Q D := hmean0
  have hw_tilde_mem : derandomizedBaggedEstimate A Q D ∈ W := by
    rw [← hmean0]
    exact integral_mem_of_convex_closed_bounded hW_conv hW_closed hW_bdd
      hw0_meas.aestronglyMeasurable (Filter.Eventually.of_forall hw0_mem)
  have h_bound (b : Fin B) :
      ∀ᵐ ω ∂PB, ‖w b ω - ∫ ω', w b ω' ∂PB‖ ≤ 2 * setRadius W := by
    rw [h_mean_b b]
    exact Filter.Eventually.of_forall fun ω ↦
      norm_sub_le_two_mul_setRadius hW_ne hW_bdd (hw0_mem (ω b)) hw_tilde_mem
  have h_hayes := thm_hayes_second_moment hB h_indep h_meas h_bound
  simp_rw [h_mean_b] at h_hayes
  have h_eq_fn :
      (fun ω : Fin B → Bag m × ℝ ↦
          ‖baggedEstimate A D B ω - derandomizedBaggedEstimate A Q D‖ ^ 2) =
        fun ω ↦
          ‖(B : ℝ)⁻¹ • ∑ b : Fin B, (w b ω - derandomizedBaggedEstimate A Q D)‖ ^ 2 := by
    ext ω
    have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one hB
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have hsub :
        baggedEstimate A D B ω - derandomizedBaggedEstimate A Q D =
          (B : ℝ)⁻¹ • ∑ b : Fin B, (w b ω - derandomizedBaggedEstimate A Q D) := by
      rw [baggedEstimate_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ B, smul_sub, smul_smul,
        inv_mul_cancel₀ hB_ne, one_smul]
    rw [hsub]
  rw [h_eq_fn]
  refine h_hayes.trans_eq ?_
  ring

/-- **Corollary `cor:hilbert_finite_B`**: under the hypotheses of Theorem `thm:hilbert`, for any
fixed `B ≥ 1`, finite-`B` bagging on independent draws `(r_b, ξ_b)_{b=1}^B` from `𝒬_{n+2} × [0, 1]`
and `(r'_b, ξ'_b)_{b=1}^B` from `𝒬_{n+1} × [0, 1]` satisfies the mean-square stability bound
`radius^2_ℋ(𝒲) * ((1 / (n + 1)) * (p / (1 - p)) + 16 * e^2 / B)`. -/
theorem cor_hilbert_finite_B {𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {W : Set H} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W) (hW_closed : IsClosed W)
    (hW_bdd : Bornology.IsBounded W) {A : RandomizedAlgorithm 𝒵 H}
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n))
    {B : ℕ} (hB : 1 ≤ B) (D : Fin (n + 2) → 𝒵) :
    let _ := hQ.isProb_loo
    let _ := hQ.isProb_full
    let P_full : Measure (Fin B → Bag (n + 2) × ℝ) :=
      Measure.pi fun _ : Fin B ↦ (Q (n + 1)).prod seedMeasure
    let P_loo : Measure (Fin B → Bag (n + 1) × ℝ) :=
      Measure.pi fun _ : Fin B ↦ (Q n).prod seedMeasure
    ((n + 2 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 2),
        ∫ ω : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ),
          ‖baggedEstimate A D B ω.1 - baggedEstimate A (leaveOneOut D i) B ω.2‖ ^ 2 ∂
            (P_full.prod P_loo) ≤
      setRadius W ^ 2 *
        ((1 / ((n + 1 : ℕ) : ℝ)) *
            (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1)))) +
          16 * Real.exp 2 / (B : ℝ)) := by
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  dsimp only
  set P_full : Measure (Fin B → Bag (n + 2) × ℝ) :=
    Measure.pi fun _ : Fin B ↦ (Q (n + 1)).prod seedMeasure
  set P_loo : Measure (Fin B → Bag (n + 1) × ℝ) :=
    Measure.pi fun _ : Fin B ↦ (Q n).prod seedMeasure
  set P_pair : Measure ((Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ)) :=
    P_full.prod P_loo
  set wTilde : H := derandomizedBaggedEstimate A (Q (n + 1)) D
  let wTildeLoo : Fin (n + 2) → H := fun i ↦ derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one hB
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have h_bag_mem : ∀ {m : ℕ} (D' : Fin m → 𝒵) (ω : Fin B → Bag m × ℝ),
      baggedEstimate A D' B ω ∈ W := by
    intro m D' ω
    rw [baggedEstimate_def, Finset.smul_sum]
    exact hW_conv.sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB_ne])
      fun b _ ↦ hAW (ω b).1.length (subsampleDataset D' (ω b).1) (ω b).2
  have h_bag_meas : ∀ {m : ℕ} (D' : Fin m → 𝒵),
      Measurable (baggedEstimate A D' B) := by
    intro m D'
    have h_eq : baggedEstimate A D' B =
        fun ω : Fin B → Bag m × ℝ ↦
          (B : ℝ)⁻¹ • ∑ b : Fin B, A.run (ω b).1.length (subsampleDataset D' (ω b).1) (ω b).2 :=
      funext fun ω ↦ baggedEstimate_def A D' B ω
    rw [h_eq]
    exact (Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_run_bagSeed A D').comp (measurable_pi_apply b)).const_smul _
  have hwTilde_mem : wTilde ∈ W := by
    let w0 : Bag (n + 2) × ℝ → H := fun p ↦ A.run p.1.length (subsampleDataset D p.1) p.2
    have hm0 : Measurable w0 := measurable_run_bagSeed A D
    have hmem0 : ∀ p, w0 p ∈ W := fun p ↦ hAW p.1.length (subsampleDataset D p.1) p.2
    have hint0 : Integrable w0 ((Q (n + 1)).prod seedMeasure) :=
      integrable_of_ae_mem_bounded hW_bdd hm0.aestronglyMeasurable
        (Filter.Eventually.of_forall hmem0)
    have heq : wTilde = ∫ p, w0 p ∂((Q (n + 1)).prod seedMeasure) :=
      (integral_prod w0 hint0).symm
    rw [heq]
    exact integral_mem_of_convex_closed_bounded hW_conv hW_closed hW_bdd
      hm0.aestronglyMeasurable (Filter.Eventually.of_forall hmem0)
  have hwTildeLoo_mem : ∀ i : Fin (n + 2), wTildeLoo i ∈ W := by
    intro i
    let w0 : Bag (n + 1) × ℝ → H :=
      fun p ↦ A.run p.1.length (subsampleDataset (leaveOneOut D i) p.1) p.2
    have hm0 : Measurable w0 := measurable_run_bagSeed A (leaveOneOut D i)
    have hmem0 : ∀ p, w0 p ∈ W :=
      fun p ↦ hAW p.1.length (subsampleDataset (leaveOneOut D i) p.1) p.2
    have hint0 : Integrable w0 ((Q n).prod seedMeasure) :=
      integrable_of_ae_mem_bounded hW_bdd hm0.aestronglyMeasurable
        (Filter.Eventually.of_forall hmem0)
    have heq : wTildeLoo i = ∫ p, w0 p ∂((Q n).prod seedMeasure) :=
      (integral_prod w0 hint0).symm
    rw [heq]
    exact integral_mem_of_convex_closed_bounded hW_conv hW_closed hW_bdd
      hm0.aestronglyMeasurable (Filter.Eventually.of_forall hmem0)
  have h_err_full :
      ∫ ω : Fin B → Bag (n + 2) × ℝ, ‖baggedEstimate A D B ω - wTilde‖ ^ 2 ∂P_full ≤
        4 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) :=
    baggedEstimate_l2_error_le hW_ne hW_conv hW_closed hW_bdd hAW D hB
  have h_err_loo : ∀ i : Fin (n + 2),
      ∫ ω' : Fin B → Bag (n + 1) × ℝ,
          ‖baggedEstimate A (leaveOneOut D i) B ω' - wTildeLoo i‖ ^ 2 ∂P_loo ≤
        4 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := fun i ↦
    baggedEstimate_l2_error_le hW_ne hW_conv hW_closed hW_bdd hAW (leaveOneOut D i) hB
  have h_term_i : ∀ i : Fin (n + 2),
      ∫ ω : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ),
          ‖baggedEstimate A D B ω.1 - baggedEstimate A (leaveOneOut D i) B ω.2‖ ^ 2 ∂P_pair ≤
        ‖wTilde - wTildeLoo i‖ ^ 2 + 16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by
    intro i
    let U : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ) → H :=
      fun ω ↦ baggedEstimate A D B ω.1 - wTilde
    let V : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ) → H :=
      fun ω ↦ baggedEstimate A (leaveOneOut D i) B ω.2 - wTildeLoo i
    let c : H := wTilde - wTildeLoo i
    have hU_bnd : ∀ ω, ‖U ω‖ ≤ 2 * setRadius W := fun ω ↦
      norm_sub_le_two_mul_setRadius hW_ne hW_bdd (h_bag_mem D ω.1) hwTilde_mem
    have hV_bnd : ∀ ω, ‖V ω‖ ≤ 2 * setRadius W := fun ω ↦
      norm_sub_le_two_mul_setRadius hW_ne hW_bdd (h_bag_mem (leaveOneOut D i) ω.2)
        (hwTildeLoo_mem i)
    have hU_meas : Measurable U := ((h_bag_meas D).comp measurable_fst).sub measurable_const
    have hV_meas : Measurable V :=
      ((h_bag_meas (leaveOneOut D i)).comp measurable_snd).sub measurable_const
    have hU2_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P_pair :=
      Integrable.of_bound (hU_meas.norm.pow_const 2).aestronglyMeasurable ((2 * setRadius W) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (U ω), hU_bnd ω])
    have hV2_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P_pair :=
      Integrable.of_bound (hV_meas.norm.pow_const 2).aestronglyMeasurable ((2 * setRadius W) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (V ω), hV_bnd ω])
    have hUV_int : Integrable (fun ω ↦ U ω - V ω) P_pair :=
      Integrable.of_bound (hU_meas.sub hV_meas).aestronglyMeasurable
        (2 * setRadius W + 2 * setRadius W)
        (Filter.Eventually.of_forall fun ω ↦
          (norm_sub_le _ _).trans (add_le_add (hU_bnd ω) (hV_bnd ω)))
    have hU_mean : ∫ ω, U ω ∂P_pair = 0 := by
      have hU0_int : Integrable (fun ω₁ ↦ baggedEstimate A D B ω₁ - wTilde) P_full :=
        Integrable.of_bound ((h_bag_meas D).sub measurable_const).aestronglyMeasurable
          (2 * setRadius W) (Filter.Eventually.of_forall fun ω₁ ↦
            norm_sub_le_two_mul_setRadius hW_ne hW_bdd (h_bag_mem D ω₁) hwTilde_mem)
      rw [integral_prod _ (Integrable.of_bound hU_meas.aestronglyMeasurable (2 * setRadius W)
        (Filter.Eventually.of_forall hU_bnd))]
      simp only [U, integral_const, probReal_univ, one_smul]
      rw [integral_sub ((hU0_int.add (integrable_const wTilde)).congr
          (Filter.Eventually.of_forall fun ω₁ ↦ sub_add_cancel _ _))
        (integrable_const wTilde), integral_const, probReal_univ, one_smul]
      have h_bary : ∫ ω₁, baggedEstimate A D B ω₁ ∂P_full = wTilde := by
        let w0 : Bag (n + 2) × ℝ → H :=
          fun p ↦ A.run p.1.length (subsampleDataset D p.1) p.2
        have hm0 : Measurable w0 := measurable_run_bagSeed A D
        have hint0 : Integrable w0 ((Q (n + 1)).prod seedMeasure) :=
          integrable_of_ae_mem_bounded hW_bdd hm0.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ hAW p.1.length (subsampleDataset D p.1) p.2)
        have hmean0 : ∫ p, w0 p ∂((Q (n + 1)).prod seedMeasure) = wTilde :=
          integral_prod w0 hint0
        have h_term_b : ∀ b : Fin B,
            ∫ ω₁ : Fin B → Bag (n + 2) × ℝ, w0 (ω₁ b) ∂P_full = wTilde := fun b ↦ by
          have hev := measurePreserving_eval (fun _ : Fin B ↦ (Q (n + 1)).prod seedMeasure) b
          calc ∫ ω₁ : Fin B → Bag (n + 2) × ℝ, w0 (ω₁ b) ∂P_full
              = ∫ p, w0 p ∂(P_full.map (Function.eval b)) :=
                (integral_map hev.measurable.aemeasurable hm0.aestronglyMeasurable).symm
            _ = ∫ p, w0 p ∂((Q (n + 1)).prod seedMeasure) := by rw [hev.map_eq]
            _ = wTilde := hmean0
        have h_bag_eq : (fun ω₁ : Fin B → Bag (n + 2) × ℝ ↦ baggedEstimate A D B ω₁) =
            fun ω₁ ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, w0 (ω₁ b) := rfl
        rw [h_bag_eq, integral_smul, integral_finsetSum Finset.univ
          (f := fun b (ω₁ : Fin B → Bag (n + 2) × ℝ) ↦ w0 (ω₁ b))
          (fun b _ ↦ Integrable.of_bound
            (hm0.comp (measurable_pi_apply b)).aestronglyMeasurable (2 * setRadius W + ‖wTilde‖)
            (Filter.Eventually.of_forall fun ω₁ ↦ by
              calc ‖w0 (ω₁ b)‖ = ‖(w0 (ω₁ b) - wTilde) + wTilde‖ := by abel_nf
                _ ≤ ‖w0 (ω₁ b) - wTilde‖ + ‖wTilde‖ := norm_add_le _ _
                _ ≤ 2 * setRadius W + ‖wTilde‖ :=
                    add_le_add_left
                      (norm_sub_le_two_mul_setRadius hW_ne hW_bdd
                        (hAW (ω₁ b).1.length (subsampleDataset D (ω₁ b).1) (ω₁ b).2)
                        hwTilde_mem) _))]
        simp_rw [h_term_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ B, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
      rw [h_bary, sub_self]
    have hV_mean : ∫ ω, V ω ∂P_pair = 0 := by
      rw [integral_prod _ (Integrable.of_bound hV_meas.aestronglyMeasurable (2 * setRadius W)
        (Filter.Eventually.of_forall hV_bnd))]
      simp only [V, integral_const, probReal_univ, one_smul]
      have hV0_int :
          Integrable (fun ω₂ ↦ baggedEstimate A (leaveOneOut D i) B ω₂ - wTildeLoo i) P_loo :=
        Integrable.of_bound
          ((h_bag_meas (leaveOneOut D i)).sub measurable_const).aestronglyMeasurable
          (2 * setRadius W) (Filter.Eventually.of_forall fun ω₂ ↦
            norm_sub_le_two_mul_setRadius hW_ne hW_bdd
              (h_bag_mem (leaveOneOut D i) ω₂) (hwTildeLoo_mem i))
      rw [integral_sub ((hV0_int.add (integrable_const (wTildeLoo i))).congr
          (Filter.Eventually.of_forall fun ω₂ ↦ sub_add_cancel _ _))
        (integrable_const (wTildeLoo i)), integral_const, probReal_univ, one_smul]
      have h_bary : ∫ ω₂, baggedEstimate A (leaveOneOut D i) B ω₂ ∂P_loo = wTildeLoo i := by
        let w0 : Bag (n + 1) × ℝ → H :=
          fun p ↦ A.run p.1.length (subsampleDataset (leaveOneOut D i) p.1) p.2
        have hm0 : Measurable w0 := measurable_run_bagSeed A (leaveOneOut D i)
        have hint0 : Integrable w0 ((Q n).prod seedMeasure) :=
          integrable_of_ae_mem_bounded hW_bdd hm0.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦
              hAW p.1.length (subsampleDataset (leaveOneOut D i) p.1) p.2)
        have hmean0 : ∫ p, w0 p ∂((Q n).prod seedMeasure) = wTildeLoo i :=
          integral_prod w0 hint0
        have h_term_b : ∀ b : Fin B,
            ∫ ω₂ : Fin B → Bag (n + 1) × ℝ, w0 (ω₂ b) ∂P_loo = wTildeLoo i := fun b ↦ by
          have hev := measurePreserving_eval (fun _ : Fin B ↦ (Q n).prod seedMeasure) b
          calc ∫ ω₂ : Fin B → Bag (n + 1) × ℝ, w0 (ω₂ b) ∂P_loo
              = ∫ p, w0 p ∂(P_loo.map (Function.eval b)) :=
                (integral_map hev.measurable.aemeasurable hm0.aestronglyMeasurable).symm
            _ = ∫ p, w0 p ∂((Q n).prod seedMeasure) := by rw [hev.map_eq]
            _ = wTildeLoo i := hmean0
        have h_bag_eq :
            (fun ω₂ : Fin B → Bag (n + 1) × ℝ ↦ baggedEstimate A (leaveOneOut D i) B ω₂) =
              fun ω₂ ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, w0 (ω₂ b) := rfl
        rw [h_bag_eq, integral_smul, integral_finsetSum Finset.univ
          (f := fun b (ω₂ : Fin B → Bag (n + 1) × ℝ) ↦ w0 (ω₂ b))
          (fun b _ ↦ Integrable.of_bound
            (hm0.comp (measurable_pi_apply b)).aestronglyMeasurable
            (2 * setRadius W + ‖wTildeLoo i‖)
            (Filter.Eventually.of_forall fun ω₂ ↦ by
              calc ‖w0 (ω₂ b)‖ = ‖(w0 (ω₂ b) - wTildeLoo i) + wTildeLoo i‖ := by abel_nf
                _ ≤ ‖w0 (ω₂ b) - wTildeLoo i‖ + ‖wTildeLoo i‖ := norm_add_le _ _
                _ ≤ 2 * setRadius W + ‖wTildeLoo i‖ :=
                    add_le_add_left
                      (norm_sub_le_two_mul_setRadius hW_ne hW_bdd
                        (hAW (ω₂ b).1.length
                          (subsampleDataset (leaveOneOut D i) (ω₂ b).1) (ω₂ b).2)
                        (hwTildeLoo_mem i)) _))]
        simp_rw [h_term_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ B, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
      rw [h_bary, sub_self]
    have h_inner_zero : ∫ ω, ⟪U ω - V ω, c⟫ ∂P_pair = 0 := by
      have hcomm := (innerSL ℝ c).integral_comp_comm hUV_int
      have hm0 : ∫ ω, (U ω - V ω) ∂P_pair = 0 := by
        rw [integral_sub
          (Integrable.of_bound hU_meas.aestronglyMeasurable (2 * setRadius W)
            (Filter.Eventually.of_forall hU_bnd))
          (Integrable.of_bound hV_meas.aestronglyMeasurable (2 * setRadius W)
            (Filter.Eventually.of_forall hV_bnd)),
          hU_mean, hV_mean, sub_self]
      have h0 : ∫ ω, ⟪c, U ω - V ω⟫ ∂P_pair = 0 := by
        simpa only [innerSL_apply_apply] using
          hcomm.trans ((congrArg (innerSL ℝ c) hm0).trans (map_zero _))
      simpa only [real_inner_comm] using h0
    have h_inner_int : Integrable (fun ω ↦ ⟪U ω - V ω, c⟫) P_pair :=
      ((innerSL ℝ c).integrable_comp hUV_int).congr
        (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    have h_expand_sq :
        (fun ω : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ) ↦
          ‖baggedEstimate A D B ω.1 - baggedEstimate A (leaveOneOut D i) B ω.2‖ ^ 2) =
        (fun ω ↦ ‖U ω - V ω‖ ^ 2) +
          ((fun ω ↦ 2 * ⟪U ω - V ω, c⟫) + (fun _ ↦ ‖c‖ ^ 2)) := by
      ext ω
      have hdecomp : baggedEstimate A D B ω.1 - baggedEstimate A (leaveOneOut D i) B ω.2 =
          (U ω - V ω) + c := by dsimp [U, V, c]; abel
      dsimp; rw [hdecomp, norm_add_sq_real]; ring
    have hUV2_int : Integrable (fun ω ↦ ‖U ω - V ω‖ ^ 2) P_pair :=
      Integrable.of_bound ((hU_meas.sub hV_meas).norm.pow_const 2).aestronglyMeasurable
        ((2 * setRadius W + 2 * setRadius W) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := (norm_sub_le (U ω) (V ω)).trans (add_le_add (hU_bnd ω) (hV_bnd ω))
          nlinarith [norm_nonneg (U ω - V ω)])
    have hU2_pair : ∫ ω, ‖U ω‖ ^ 2 ∂P_pair =
        ∫ ω₁, ‖baggedEstimate A D B ω₁ - wTilde‖ ^ 2 ∂P_full := by
      rw [integral_prod _ hU2_int]; simp [U, integral_const, probReal_univ]
    have hV2_pair : ∫ ω, ‖V ω‖ ^ 2 ∂P_pair =
        ∫ ω₂, ‖baggedEstimate A (leaveOneOut D i) B ω₂ - wTildeLoo i‖ ^ 2 ∂P_loo := by
      rw [integral_prod _ hV2_int]; simp [V, integral_const, probReal_univ]
    have hUV2_le : ∫ ω, ‖U ω - V ω‖ ^ 2 ∂P_pair ≤
        2 * ∫ ω, ‖U ω‖ ^ 2 ∂P_pair + 2 * ∫ ω, ‖V ω‖ ^ 2 ∂P_pair := by
      have h_pt2 : ∀ ω, ‖U ω - V ω‖ ^ 2 ≤ 2 * ‖U ω‖ ^ 2 + 2 * ‖V ω‖ ^ 2 := by
        intro ω; have htri : ‖U ω - V ω‖ ≤ ‖U ω‖ + ‖V ω‖ := norm_sub_le _ _
        nlinarith [norm_nonneg (U ω - V ω), norm_nonneg (U ω), norm_nonneg (V ω),
          sq_nonneg (‖U ω‖ - ‖V ω‖)]
      refine (integral_mono hUV2_int
        ((hU2_int.const_mul 2).add (hV2_int.const_mul 2)) h_pt2).trans_eq ?_
      change ∫ ω, (2 * ‖U ω‖ ^ 2 + 2 * ‖V ω‖ ^ 2) ∂P_pair = _
      rw [integral_add (hU2_int.const_mul 2) (hV2_int.const_mul 2), integral_const_mul,
        integral_const_mul]
    have h_rhs_int :
        Integrable (fun ω ↦ 2 * ⟪U ω - V ω, c⟫ + ‖c‖ ^ 2) P_pair :=
      (h_inner_int.const_mul 2).add (integrable_const (‖c‖ ^ 2))
    rw [h_expand_sq]
    change ∫ ω, (‖U ω - V ω‖ ^ 2 + (2 * ⟪U ω - V ω, c⟫ + ‖c‖ ^ 2)) ∂P_pair ≤ _
    rw [integral_add hUV2_int h_rhs_int,
      integral_add (h_inner_int.const_mul 2) (integrable_const (‖c‖ ^ 2)),
      integral_const_mul, h_inner_zero, mul_zero, zero_add,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_sum_errs :
        ∫ ω, ‖U ω - V ω‖ ^ 2 ∂P_pair ≤ 16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by
      rw [hU2_pair, hV2_pair] at hUV2_le
      have h16 :
          2 * (4 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ)) +
            2 * (4 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ)) =
          16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by ring
      linarith [h_err_full, h_err_loo i, h16]
    dsimp [c]
    linarith
  have h_hilb := thm_hilbert hW_ne hW_conv hW_closed hW_bdd hAW n hQ D
  have h_hilb_rew :
      ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2), ‖wTilde - wTildeLoo i‖ ^ 2 ≤
        (setRadius W ^ 2 / ((n + 1 : ℕ) : ℝ)) *
          (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1)))) := by
    have hn_cast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by norm_cast
    simpa [derandomizedBaggingAlg, dist_eq_norm,
      probReal_univ, wTilde, wTildeLoo, hn_cast] using h_hilb
  have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            ∫ ω : (Fin B → Bag (n + 2) × ℝ) × (Fin B → Bag (n + 1) × ℝ),
              ‖baggedEstimate A D B ω.1 - baggedEstimate A (leaveOneOut D i) B ω.2‖ ^ 2 ∂
                P_pair
      ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            (‖wTilde - wTildeLoo i‖ ^ 2 + 16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ)) := by
        gcongr with i _
        exact h_term_i i
    _ = ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2), ‖wTilde - wTildeLoo i‖ ^ 2 +
          16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]
        congr 1; field_simp [hn2_ne]
    _ ≤ (setRadius W ^ 2 / ((n + 1 : ℕ) : ℝ)) *
            (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1)))) +
          16 * setRadius W ^ 2 * Real.exp 2 / (B : ℝ) := by gcongr
    _ = setRadius W ^ 2 *
          ((1 / ((n + 1 : ℕ) : ℝ)) *
              (inclusionProb (Q (n + 1)) / (1 - inclusionProb (Q (n + 1)))) +
            16 * Real.exp 2 / (B : ℝ)) := by ring

end VectorHoeffdingAndFiniteBagging
end Papers.arxiv_2405_09511
