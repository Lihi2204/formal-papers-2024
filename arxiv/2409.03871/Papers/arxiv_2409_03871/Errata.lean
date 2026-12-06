module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.ExpansionErrata
public import Papers.arxiv_2409_03871.SimulationExample

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Auxiliary-Bound and Example Statement Discrepancy Counterexamples

Provides compiling counterexamples on `EuclideanSpace ℝ (Fin n)` systems satisfying all standing
and local hypotheses of `arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties
using Lie-bracket Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, Christian
Ebenbauer), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_03871.counterexample_norm_termRL1_quadratic_in_l`: refutes the quadratic
  $(l + 1)^2$ channel-count scaling in `\label{lemma:bounds:RL1}` with $L = 1$ on
  `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2409_03871.counterexample_small_L_termRT1`,
  `Papers.arxiv_2409_03871.counterexample_small_L_omegaStarVerbatim`: refute the $L^2$ scaling in
  `\label{lemma:bounds:RT1}` and `\label{eqn:def:omega-star}` for $L \in (0, 1)$ on
  `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2409_03871.counterexample_termJij_sub_one`: refutes both the pointwise and
  integrated bounds in `\label{lemma:bounds:Jij}` when $p_i + p_j < 1$ on
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2409_03871.counterexample_simulation_example_verbatim_dithers`: refutes
  exponential decay of `\label{eqn:example:lbs}` under the printed dither pair
  $(u_1, u_2) = (\sin, \cos)$ and shows $\frac{1}{2}(e^{-\bar{\beta} t_f} - 1) < 0$.

## Source correspondence

* `src/lemmata/`
  `{auxiliary-bounds-RL1,auxiliary-bounds-RT1,auxiliary-bounds-Jij,trajectory-approximation}.tex`:
  `\label{lemma:bounds:RL1}`,
  `\label{lemma:bounds:Jij}`.
* `src/sections/simulation-example/`
  `00--simulation-example.extended.tex`: `\label{sec:simulation-example}`,
  `\label{eqn:example:lbs}`.

## Formalization Notes

* Formalizes counterexamples for the $R_{L1}$, $R_{T1}$/$\omega^\star$, $J_{ij}$, and adaptive
  example discrepancies documented in `README.md#formalization-notes` (companion to
  `Papers/arxiv_2409_03871/ExpansionErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

private lemma integral_cos_primitive (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    (∫ θ in (0 : ℝ)..t, Real.cos (ω * θ)) = Real.sin (ω * t) / ω := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * θ)) θ := fun θ ↦ by
    have ha := ((Real.hasDerivAt_sin (ω * θ)).comp θ
      (((hasDerivAt_id' θ).const_mul ω).congr_deriv (by ring))).div_const ω
    refine ha.congr_deriv ?_; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

/-! ### 1. Cubic $(l + 1)^3$ channel-count scaling in `termRL1` -/

private def err3P (m : ℕ) : Fin (3 * m) → ℝ := fun _ ↦ 1 / 2

private def err3U (m : ℕ) : Fin (3 * m) → ℝ → ℝ := fun i ↦
  if i.val < m then Real.sin else if i.val < 2 * m then Real.cos else Real.sin

private def err3CLM (m : ℕ) : Fin (3 * m + 1) →
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Fin.cases 0 fun i ↦
    if i.val < m then errShiftMap (0 : Fin 4) 1
    else if i.val < 2 * m then errShiftMap (1 : Fin 4) 2
    else errShiftMap (2 : Fin 4) 3

private def err3F (m : ℕ) :
    Fin (3 * m + 1) → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fun i _t x ↦ err3CLM m i x

private lemma err3U_assumptionUi (m : ℕ) : AssumptionUi (err3U m) where
  measurable i := by
    dsimp [err3U]; split_ifs <;>
      [exact Real.continuous_sin.measurable; exact Real.continuous_cos.measurable;
        exact Real.continuous_sin.measurable]
  abs_le_one i t := by
    dsimp [err3U]; split_ifs <;>
      [exact Real.abs_sin_le_one t; exact Real.abs_cos_le_one t; exact Real.abs_sin_le_one t]
  periodic i t := by dsimp [err3U]; split_ifs <;> simp [Real.sin_add, Real.cos_add]
  integral_zero i := by dsimp [err3U]; split_ifs <;> simp [integral_sin, integral_cos]

private lemma err3F_assumptionFiWith (m : ℕ) : AssumptionFiWith (err3F m) 1 :=
  assumptionFiWith_of_clm_norm_le_one (err3CLM m) fun i ↦
    Fin.cases (by simp [err3CLM]) (fun k ↦ by
      dsimp [err3CLM]; split_ifs <;> exact norm_errShiftMap_le_one _ _) i

private lemma err3_block_counts (m : ℕ) :
    (Finset.univ.filter fun i : Fin (3 * m) ↦ i.val < m).card = m ∧
    (Finset.univ.filter fun i : Fin (3 * m) ↦ m ≤ i.val ∧ i.val < 2 * m).card = m ∧
    (Finset.univ.filter fun i : Fin (3 * m) ↦ 2 * m ≤ i.val).card = m := by
  have h1 : (Finset.univ.filter fun i : Fin (3 * m) ↦ i.val < m).card =
      (Finset.range m).card :=
    Finset.card_bij (fun (i : Fin (3 * m)) _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
        by simp [Finset.mem_range.mp hn], rfl⟩)
  have h2 : (Finset.univ.filter fun i : Fin (3 * m) ↦ m ≤ i.val ∧ i.val < 2 * m).card =
      (Finset.range m).card :=
    Finset.card_bij (fun (i : Fin (3 * m)) _ ↦ i.val - m)
      (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
      (fun _ ha _ hb h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun n hn ↦ ⟨⟨n + m, by have := Finset.mem_range.mp hn; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
           have := Finset.mem_range.mp hn; omega,
        by simp⟩)
  have h3 : (Finset.univ.filter fun i : Fin (3 * m) ↦ 2 * m ≤ i.val).card =
      (Finset.range m).card :=
    Finset.card_bij (fun (i : Fin (3 * m)) _ ↦ i.val - 2 * m)
      (fun i hi ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega))
      (fun _ ha _ hb h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun n hn ↦ ⟨⟨n + 2 * m, by have := Finset.mem_range.mp hn; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by simp⟩)
  simpa only [Finset.card_range] using And.intro h1 (And.intro h2 h3)

private lemma err3_esTrajectory {m : ℕ} (hm : 0 < m) (t : ℝ) :
    let ω₁ : ℝ := (m : ℝ) ^ 2
    let x1 : ℝ → ℝ := fun s ↦ 1 - Real.cos (ω₁ * s)
    let x2 : ℝ → ℝ := fun s ↦
      Real.sin (ω₁ * s) - (1 / 2 : ℝ) * (ω₁ * s) - (1 / 4 : ℝ) * Real.sin (2 * ω₁ * s)
    let x3 : ℝ → ℝ := fun s ↦ ω₁ * ∫ τ in (0 : ℝ)..s, Real.sin (ω₁ * τ) * x2 τ
    esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) t =
      errBasisVec (0 : Fin 4) + x1 t • errBasisVec 1 + x2 t • errBasisVec 2 +
        x3 t • errBasisVec 3 := by
  intro ω₁ x1 x2 x3
  have hM_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hω_pos : 0 < ω₁ := pow_pos hM_pos 2
  have hω_half : ω₁ ^ (1 / 2 : ℝ) = (m : ℝ) := by
    dsimp [ω₁]; rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hM_pos.le]; norm_num
  obtain ⟨hc0, hc1, hc2⟩ := err3_block_counts m
  let B0 : Finset (Fin (3 * m)) := Finset.univ.filter fun i ↦ i.val < m
  let B1 : Finset (Fin (3 * m)) := Finset.univ.filter fun i ↦ m ≤ i.val ∧ i.val < 2 * m
  let B2 : Finset (Fin (3 * m)) := Finset.univ.filter fun i ↦ 2 * m ≤ i.val
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦
    errBasisVec (0 : Fin 4) + x1 s • errBasisVec 1 + x2 s • errBasisVec 2 + x3 s • errBasisVec 3
  have hpart : ∀ g : Fin (3 * m) → EuclideanSpace ℝ (Fin 4),
      (∑ i : Fin (3 * m), g i) = (∑ i ∈ B0, g i) + (∑ i ∈ B1, g i) + (∑ i ∈ B2, g i) := fun g ↦ by
    have hdisj01 : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hdisj012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
    have huniv : B0 ∪ B1 ∪ B2 = Finset.univ := by
      ext i; simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hF : ∀ s : ℝ, esVectorField (err3F m) (err3U m) (err3P m) ω₁ s (γ s) =
      (ω₁ * Real.sin (ω₁ * s)) • errBasisVec 1 + (ω₁ * Real.cos (ω₁ * s) * x1 s) • errBasisVec 2 +
        (ω₁ * Real.sin (ω₁ * s) * x2 s) • errBasisVec 3 := fun s ↦ by
    rw [esVectorField_def]
    have h0 : err3F m 0 s (γ s) = 0 := by simp [err3F, err3CLM]
    rw [h0, zero_add, hpart]
    have hγ0 : (γ s).ofLp 0 = 1 := by simp [γ, errBasisVec_ofLp]
    have hγ1 : (γ s).ofLp 1 = x1 s := by simp [γ, errBasisVec_ofLp]
    have hγ2 : (γ s).ofLp 2 = x2 s := by simp [γ, errBasisVec_ofLp]
    have hs0 : (∑ i ∈ B0, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s)) =
        (ω₁ * Real.sin (ω₁ * s)) • errBasisVec 1 := by
      have heq : ∀ i ∈ B0, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s) =
          ((m : ℝ) * Real.sin (ω₁ * s)) • errBasisVec 1 := fun i hi ↦ by
        have hlt : i.val < m := (Finset.mem_filter.mp hi).2
        simp only [err3F, err3CLM, Fin.cases_succ, err3P, err3U, hlt, ↓reduceIte, hω_half,
          errShiftMap_apply, hγ0, one_smul]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hc0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; dsimp only [ω₁]; ring
    have hs1 : (∑ i ∈ B1, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s)) =
        (ω₁ * Real.cos (ω₁ * s) * x1 s) • errBasisVec 2 := by
      have heq : ∀ i ∈ B1, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s) =
          ((m : ℝ) * Real.cos (ω₁ * s) * x1 s) • errBasisVec 2 := fun i hi ↦ by
        obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hi).2
        have hn : ¬ i.val < m := by omega
        simp only [err3F, err3CLM, Fin.cases_succ, err3P, err3U, hn, hlt, ↓reduceIte, hω_half,
          errShiftMap_apply, hγ1, smul_smul]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hc1, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; dsimp only [ω₁]; ring
    have hs2 : (∑ i ∈ B2, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s)) =
        (ω₁ * Real.sin (ω₁ * s) * x2 s) • errBasisVec 3 := by
      have heq : ∀ i ∈ B2, (ω₁ ^ err3P m i * err3U m i (ω₁ * s)) • err3F m i.succ s (γ s) =
          ((m : ℝ) * Real.sin (ω₁ * s) * x2 s) • errBasisVec 3 := fun i hi ↦ by
        have hge : 2 * m ≤ i.val := (Finset.mem_filter.mp hi).2
        have hn1 : ¬ i.val < m := by omega
        have hn2 : ¬ i.val < 2 * m := by omega
        simp only [err3F, err3CLM, Fin.cases_succ, err3P, err3U, hn1, hn2, ↓reduceIte, hω_half,
          errShiftMap_apply, hγ2, smul_smul]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hc2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; dsimp only [ω₁]; ring
    rw [hs0, hs1, hs2]
  have hx1' : ∀ s : ℝ, HasDerivAt x1 (ω₁ * Real.sin (ω₁ * s)) s := fun s ↦ by
    have h := (((Real.hasDerivAt_cos (ω₁ * s)).comp s
      ((hasDerivAt_id' s).const_mul ω₁)).const_sub 1)
    exact h.congr_deriv (by ring)
  have hx2' : ∀ s : ℝ, HasDerivAt x2 (ω₁ * Real.cos (ω₁ * s) * x1 s) s := fun s ↦ by
    have h1 := (Real.hasDerivAt_sin (ω₁ * s)).comp s ((hasDerivAt_id' s).const_mul ω₁)
    have hmid := ((hasDerivAt_id' s).const_mul ω₁).const_mul (1 / 2 : ℝ)
    have h2 := ((Real.hasDerivAt_sin (2 * ω₁ * s)).comp s
      ((hasDerivAt_id' s).const_mul (2 * ω₁))).const_mul (1 / 4 : ℝ)
    refine ((h1.sub hmid).sub h2).congr_deriv ?_
    have hc2 : Real.cos (2 * ω₁ * s) = 2 * Real.cos (ω₁ * s) ^ 2 - 1 := by
      rw [show 2 * ω₁ * s = 2 * (ω₁ * s) by ring, Real.cos_two_mul]
    rw [hc2]; dsimp [x1]; ring
  have hc3_cont : Continuous (fun τ : ℝ ↦ Real.sin (ω₁ * τ) * x2 τ) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  have hx3' : ∀ s : ℝ, HasDerivAt x3 (ω₁ * Real.sin (ω₁ * s) * x2 s) s := fun s ↦
    ((intervalIntegral.integral_hasDerivAt_right (hc3_cont.intervalIntegrable 0 s)
      (hc3_cont.stronglyMeasurableAtFilter _ _) hc3_cont.continuousAt).const_mul ω₁).congr_deriv
      (by ring)
  have htraj : IsGlobalTrajectory (esVectorField (err3F m) (err3U m) (err3P m) ω₁) 0
      (errBasisVec (0 : Fin 4)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ, x1, x2, x3]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      have hc3_mul : Continuous (fun s : ℝ ↦ ω₁ * Real.sin (ω₁ * s) * x2 s) :=
        (hc3_cont.const_mul ω₁).congr fun τ ↦ by ring
      exact (((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).smul continuous_const).add
        (((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).mul (continuous_const.sub
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).smul
          continuous_const)).add (hc3_mul.smul continuous_const)
    · rw [hF s]
      exact ((((hasDerivAt_const s (errBasisVec (0 : Fin 4))).add
        ((hx1' s).smul_const (errBasisVec 1))).add ((hx2' s).smul_const (errBasisVec 2))).add
        ((hx3' s).smul_const (errBasisVec 3))).congr_deriv (by rw [zero_add])
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory (err3P m) (err3U_assumptionUi m)
    ⟨1, err3F_assumptionFiWith m⟩ hω_pos htraj).symm t

private lemma err3_counterexample_of_ge {m : ℕ} (hm_ge : 10000 ≤ m) :
    let ω₁ : ℝ := (m : ℝ) ^ 2
    let t₁ : ℝ := Real.pi / ω₁
    AssumptionUi (err3U m) ∧ AssumptionFiWith (err3F m) 1 ∧
      AssumptionPi (err3F m) (err3U m) (err3P m) ∧
      HasSubQuadraticTriplePowers (err3P m) ∧
      AssumptionFunctionalExpansion (err3F m) (err3U m) (err3P m) 0 t₁ ω₁ 25
        (errBasisVec (0 : Fin 4)) ∧
      t₁ - 0 ≤ ditherPeriod ω₁ ∧
      Real.pi ^ 2 * (((3 * m : ℕ) : ℝ) + 1) ^ 2 * 1 ^ 2 * 25 * ‖errBasisVec (0 : Fin 4)‖ *
          ω₁ ^ (pPrime (err3P m) - 1) * ditherPeriod ω₁ <
        ‖termRL1 (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0 t₁‖ := by
  intro ω₁ t₁
  have hm : 0 < m := by omega
  have hM_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hω_pos : 0 < ω₁ := pow_pos hM_pos 2
  have hω_ge : 1 ≤ ω₁ := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    dsimp [ω₁]; nlinarith
  have hpPrime : pPrime (err3P m) = 1 / 2 := by
    refine le_antisymm ?_ ((le_pPrime (err3P m) ⟨0, by omega⟩).trans_eq' (by simp [err3P]))
    rw [pPrime_def, Finset.fold_max_le]; exact ⟨by norm_num, fun _ _ ↦ by simp [err3P]⟩
  have hfe : AssumptionFunctionalExpansion (err3F m) (err3U m) (err3P m) 0 t₁ ω₁ 25
      (errBasisVec (0 : Fin 4)) := by
    refine ⟨div_pos Real.pi_pos hω_pos, hω_ge, by norm_num, fun t ht ↦ ?_⟩
    rw [err3_esTrajectory hm t, norm_errBasisVec, mul_one]
    set x1 : ℝ → ℝ := fun s ↦ 1 - Real.cos (ω₁ * s)
    set x2 : ℝ → ℝ := fun s ↦
      Real.sin (ω₁ * s) - (1 / 2 : ℝ) * (ω₁ * s) - (1 / 4 : ℝ) * Real.sin (2 * ω₁ * s)
    set x3 : ℝ → ℝ := fun s ↦ ω₁ * ∫ τ in (0 : ℝ)..s, Real.sin (ω₁ * τ) * x2 τ
    have hx1 : |x1 t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (ω₁ * t), Real.cos_le_one (ω₁ * t)]
    have hx2 : ∀ s, 0 ≤ s → s ≤ t₁ → |x2 s| ≤ 3 := fun s hs0 hst₁ ↦ by
      have hωs0 : 0 ≤ ω₁ * s := mul_nonneg hω_pos.le hs0
      have hωs : ω₁ * s ≤ Real.pi := by
        calc ω₁ * s ≤ ω₁ * t₁ := mul_le_mul_of_nonneg_left hst₁ hω_pos.le
          _ = Real.pi := by dsimp [t₁]; field_simp [hω_pos.ne']
      have hab : |Real.sin (ω₁ * s) - (1 / 2 : ℝ) * (ω₁ * s)| ≤ 1 + Real.pi / 2 :=
        (abs_sub _ _).trans (add_le_add (Real.abs_sin_le_one _)
          (by rw [abs_of_nonneg (by positivity)]; linarith))
      have habc : |x2 s| ≤ (1 + Real.pi / 2) + 1 / 4 :=
        (abs_sub _ _).trans (add_le_add hab (by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith [Real.abs_sin_le_one (2 * ω₁ * s)]))
      linarith [Real.pi_lt_d2]
    have hx3 : |x3 t| ≤ 3 * Real.pi := by
      dsimp [x3]; rw [abs_mul, abs_of_pos hω_pos, ← Real.norm_eq_abs]
      have hint : ‖∫ τ in (0 : ℝ)..t, Real.sin (ω₁ * τ) * x2 τ‖ ≤ 3 * (t - 0) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := (3 : ℝ)) (f := fun τ ↦ Real.sin (ω₁ * τ) * x2 τ) fun τ hτ ↦ by
            rw [Set.uIoc_of_le ht.1] at hτ
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (Real.abs_sin_le_one _)
              (hx2 τ hτ.1.le (hτ.2.trans ht.2)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
      calc ω₁ * ‖∫ τ in (0 : ℝ)..t, Real.sin (ω₁ * τ) * x2 τ‖
        _ ≤ ω₁ * (3 * (t - 0)) := mul_le_mul_of_nonneg_left hint hω_pos.le
        _ ≤ ω₁ * (3 * t₁) := by nlinarith [ht.2]
        _ = 3 * Real.pi := by dsimp [t₁]; field_simp [hω_pos.ne']
    have htri : ‖errBasisVec (0 : Fin 4) + x1 t • errBasisVec 1 + x2 t • errBasisVec 2 +
        x3 t • errBasisVec 3‖ ≤
        1 + |x1 t| + |x2 t| + |x3 t| := by
      have h1 := norm_add_le
        (errBasisVec (0 : Fin 4) + x1 t • errBasisVec 1 + x2 t • errBasisVec 2)
        (x3 t • errBasisVec 3)
      have h2 := norm_add_le (errBasisVec (0 : Fin 4) + x1 t • errBasisVec 1) (x2 t • errBasisVec 2)
      have h3 := norm_add_le (errBasisVec (0 : Fin 4)) (x1 t • errBasisVec 1)
      simp only [norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one] at h1 h2 h3; linarith
    linarith [Real.pi_lt_d2, hx2 t ht.1 ht.2]
  refine ⟨err3U_assumptionUi m, err3F_assumptionFiWith m,
    (by rw [assumptionPi_def]; intro i j h; simp [err3P] at h; norm_num at h),
    hasSubQuadraticTriplePowers_of_lt_two_thirds fun _ ↦ by simp [err3P]; norm_num, hfe,
    (by
      rw [sub_zero, ditherPeriod_def]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hω_pos.le), ?_⟩
  let B1 : Finset (Fin (3 * m)) := Finset.univ.filter fun i ↦ m ≤ i.val ∧ i.val < 2 * m
  let B2 : Finset (Fin (3 * m)) := Finset.univ.filter fun i ↦ 2 * m ≤ i.val
  have hbr : ∀ (i j : Fin (3 * m)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)), i < j →
      lieBracketField (err3F m i.succ) (err3F m j.succ) s x =
        if i ∈ B1 ∧ j ∈ B2 then errShiftMap (1 : Fin 4) 3 x
        else if i.val < m ∧ j ∈ B1 then errShiftMap (0 : Fin 4) 2 x else 0 := by
    intro i j s x hij
    rw [lieBracketField_def]
    change lieDeriv (fun _ y ↦ err3CLM m i.succ y) (fun _ y ↦ err3CLM m j.succ y) s x -
      lieDeriv (fun _ y ↦ err3CLM m j.succ y) (fun _ y ↦ err3CLM m i.succ y) s x = _
    rw [lieDeriv_clm_field (fun _ ↦ err3CLM m j.succ) (fun _ ↦ err3CLM m i.succ),
      lieDeriv_clm_field (fun _ ↦ err3CLM m i.succ) (fun _ ↦ err3CLM m j.succ)]
    simp only [err3CLM, Fin.cases_succ, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi1 : i.val < m
    · have hiB1 : ¬ (m ≤ i.val ∧ i.val < 2 * m) := by omega
      by_cases hj1 : j.val < m
      · have hjB1 : ¬ (m ≤ j.val ∧ j.val < 2 * m) := by omega
        simp [hi1, hiB1, hj1, hjB1]
      · by_cases hj2 : j.val < 2 * m
        · have hjB1 : m ≤ j.val ∧ j.val < 2 * m := ⟨by omega, hj2⟩
          simp [hi1, hiB1, hj1, hj2, hjB1, errShiftMap_apply, errBasisVec_ofLp]
        · simp [hi1, hiB1, hj1, hj2, errShiftMap_apply, errBasisVec_ofLp]
    · by_cases hi2 : i.val < 2 * m
      · have hj1 : ¬ j.val < m := by omega
        by_cases hj2 : j.val < 2 * m
        · have hjB2 : ¬ 2 * m ≤ j.val := by omega
          simp [hi1, hi2, hj1, hj2, hjB2]
        · have hiB1 : m ≤ i.val ∧ i.val < 2 * m := ⟨by omega, hi2⟩
          have hjB2 : 2 * m ≤ j.val := by omega
          simp [hi1, hi2, hj1, hj2, hiB1, hjB2, errShiftMap_apply, errBasisVec_ofLp]
      · have hj1 : ¬ j.val < m := by omega
        have hj2 : ¬ j.val < 2 * m := by omega
        simp [hi1, hi2, hj1, hj2]
  have hgam_B1B2 : ∀ i ∈ B1, ∀ j ∈ B2, gammaCoeff (err3U m) (err3P m) i j ω₁ = 1 / 2 := by
    intro i hi j hj
    rw [gammaCoeff_eq_rpow_mul_unitPeriod (err3P m) i j hω_pos]
    simp only [err3P]
    rw [show (1 / 2 : ℝ) + 1 / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
      unitPeriodIteratedIntegral_def]
    obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
    have hj2 : 2 * m ≤ j.val := (Finset.mem_filter.mp hj).2
    have hui : err3U m i = Real.cos := by
      dsimp [err3U]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hi2 h)]
    have huj : err3U m j = Real.sin := by
      dsimp [err3U]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [hui, huj]
    have hin : ∀ θ : ℝ, (∫ τ in (0 : ℝ)..θ, Real.sin θ * Real.cos τ) = Real.sin θ ^ 2 := fun θ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero, sq]
    simp_rw [hin]
    rw [integral_sin_sq, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
    field_simp [Real.pi_ne_zero]; ring
  have hrl1_eq : termRL1 (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0 t₁ =
      (-(m : ℝ) ^ 2 * (Real.pi / (2 * ω₁))) • errBasisVec (3 : Fin 4) := by
    rw [termRL1_def]
    have hsub_set : B1 ×ˢ B2 ⊆ upperPairs (3 * m) := fun ij hij ↦ by
      rw [Finset.mem_product] at hij; rw [mem_upperPairs]
      have h1 := (Finset.mem_filter.mp hij.1).2; have h2 := (Finset.mem_filter.mp hij.2).2
      exact Fin.lt_def.mpr (by omega)
    have hzero_other : ∀ ij ∈ upperPairs (3 * m), ij ∉ B1 ×ˢ B2 →
        gammaCoeff (err3U m) (err3P m) ij.1 ij.2 ω₁ •
          ∫ θ in (0 : ℝ)..t₁,
            (lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) 0
                (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0) -
              lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) θ
                (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) θ)) =
          0 := by
      intro ij hij hnot
      rw [mem_upperPairs] at hij; rw [Finset.mem_product] at hnot
      have hsub : ∀ θ : ℝ,
          lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) 0
              (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0) -
            lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) θ
              (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) θ) =
            0 := fun θ ↦ by
        rw [hbr ij.1 ij.2 0 _ hij, hbr ij.1 ij.2 θ _ hij,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        split_ifs
        · rw [errShiftMap_apply, errShiftMap_apply, err3_esTrajectory hm 0, err3_esTrajectory hm θ]
          simp [errBasisVec_ofLp]
        · exact sub_self 0
      simp_rw [hsub, intervalIntegral.integral_zero, smul_zero]
    rw [← Finset.sum_subset hsub_set hzero_other]
    have hterm : ∀ ij ∈ B1 ×ˢ B2,
        gammaCoeff (err3U m) (err3P m) ij.1 ij.2 ω₁ •
          ∫ θ in (0 : ℝ)..t₁,
            (lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) 0
                (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0) -
              lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) θ
                (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) θ)) =
          (-(Real.pi / (2 * ω₁))) • errBasisVec (3 : Fin 4) := fun ij hij ↦ by
      have hmem := Finset.mem_product.mp hij
      have hlt : ij.1 < ij.2 := mem_upperPairs.mp (hsub_set hij)
      rw [hgam_B1B2 ij.1 hmem.1 ij.2 hmem.2]
      have hfn : (fun θ : ℝ ↦
          lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) 0
              (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) 0) -
            lieBracketField (err3F m ij.1.succ) (err3F m ij.2.succ) θ
              (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec (0 : Fin 4)) θ)) =
          fun θ ↦ (-(1 - Real.cos (ω₁ * θ))) • errBasisVec (3 : Fin 4) := funext fun θ ↦ by
        rw [hbr ij.1 ij.2 0 _ hlt, hbr ij.1 ij.2 θ _ hlt,
          ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          errShiftMap_apply, errShiftMap_apply]
        have hc1 : ∀ s : ℝ,
            (esTrajectory (err3F m) (err3U m) (err3P m) ω₁ 0 (errBasisVec 0) s).ofLp 1 =
              1 - Real.cos (ω₁ * s) := fun s ↦ by
          rw [err3_esTrajectory hm s]; simp [errBasisVec_ofLp, ω₁]
        rw [hc1 0, hc1 θ, mul_zero, Real.cos_zero, sub_self, zero_smul, zero_sub, ← neg_smul]
      rw [hfn, intervalIntegral.integral_smul_const, smul_smul]
      congr 1
      have hc_cos : Continuous (fun x : ℝ ↦ Real.cos (ω₁ * x)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_sub intervalIntegrable_const (hc_cos.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, integral_cos_primitive ω₁ hω_pos.ne' t₁]
      dsimp [t₁]; rw [mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
      (err3_block_counts m).2.1, (err3_block_counts m).2.2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; push_cast; ring
  rw [hrl1_eq, norm_smul, Real.norm_eq_abs, hpPrime, ditherPeriod_def, abs_mul, abs_neg,
    abs_of_pos (pow_pos hM_pos 2), abs_of_pos (by positivity)]
  simp only [norm_errBasisVec, mul_one, one_pow]
  have hpow : ω₁ ^ ((1 / 2 : ℝ) - 1) = (m : ℝ)⁻¹ := by
    dsimp [ω₁]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hM_pos.le]; norm_num
  rw [hpow, show ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) by push_cast; ring]
  have h1 : Real.pi ^ 2 * (3 * (m : ℝ) + 1) ^ 2 * 25 * (m : ℝ)⁻¹ *
      (2 * Real.pi / ω₁) = 50 * Real.pi ^ 3 * (3 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) * ω₁) := by
    field_simp [hM_pos.ne', hω_pos.ne']; ring
  have h2 : (m : ℝ) ^ 2 * (Real.pi / (2 * ω₁)) =
      (m : ℝ) ^ 3 * Real.pi / (2 * ((m : ℝ) * ω₁)) := by
    field_simp [hM_pos.ne', hω_pos.ne']
  rw [h1, h2, div_lt_div_iff₀ (mul_pos hM_pos hω_pos) (by positivity)]
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hm_real : (10000 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have hnum : 100 * Real.pi ^ 2 * (3 * (m : ℝ) + 1) ^ 2 < (m : ℝ) ^ 3 := by
    have hlin : 1000 * (3 * (m : ℝ) + 1) ^ 2 < (m : ℝ) ^ 3 := by
      have hsub : 0 ≤ (m : ℝ) - 10000 := sub_nonneg.mpr hm_real
      nlinarith [sq_nonneg ((m : ℝ) - 10000), pow_nonneg hsub 3]
    have hpos_sq : 0 < (3 * (m : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have := mul_lt_mul_of_pos_right hnum (mul_pos Real.pi_pos (mul_pos hM_pos hω_pos))
  linarith

/-- Refutation of the quadratic $(l + 1)^2$ scaling in verbatim `termRL1` bound:
on `EuclideanSpace ℝ (Fin 4)` with $m = 10000$, $l = 3m$, $L = 1$, $p_i = 1/2$, $\omega_1 = m^2$,
$t_1 = \pi / m^2$, and $\Lambda_1 = 25$, all standing and functional-expansion assumptions hold,
yet $\|R_{L1}(0, t_1)\| > \pi^2 (l + 1)^2 L^2 \Lambda_1 \|x_0\| \omega_1^{p' - 1} T_1$. -/
theorem counterexample_norm_termRL1_quadratic_in_l :
    ∃ (l : ℕ) (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t₁ ω₁ : ℝ),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      HasSubQuadraticTriplePowers p ∧
      AssumptionFunctionalExpansion f u p 0 t₁ ω₁ 25 x₀ ∧
      t₁ - 0 ≤ ditherPeriod ω₁ ∧
      Real.pi ^ 2 * ((l : ℝ) + 1) ^ 2 * 1 ^ 2 * 25 * ‖x₀‖ *
          ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ <
        ‖termRL1 f u p ω₁ 0 x₀ 0 t₁‖ :=
  ⟨3 * 10000, err3F 10000, err3U 10000, err3P 10000, errBasisVec 0, _, _,
    err3_counterexample_of_ge le_rfl⟩

/-! ### 2. Small Lipschitz constant $L \in (0, 1)$ in `termRT1` and `omegaStarVerbatim` -/

private def err4L : ℝ := 10⁻¹ ^ 5

private def err4CLM : Fin 2 → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => err4L • ContinuousLinearMap.id ℝ _

private def err4F : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i _t x ↦ err4CLM i x

private def err4U : Fin 1 → ℝ → ℝ := fun _ ↦ Real.sin
private def err4P : Fin 1 → ℝ := fun _ ↦ 1 / 2

private lemma err4L_pos : 0 < err4L := by dsimp [err4L]; norm_num
private lemma err4L_le_one : err4L ≤ 1 := by dsimp [err4L]; norm_num

private lemma err4U_assumptionUi : AssumptionUi err4U where
  measurable _ := Real.continuous_sin.measurable
  abs_le_one _ t := Real.abs_sin_le_one t
  periodic _ t := by simp [err4U, Real.sin_add]
  integral_zero _ := by simp [err4U, integral_sin]

private lemma err4F_assumptionFiWith : AssumptionFiWith err4F err4L := by
  have hA1 : ∀ i : Fin 2, ‖err4CLM i‖ ≤ err4L := fun i ↦ by
    fin_cases i
    · simp [err4CLM, err4L_pos.le]
    · simp only [err4CLM, norm_smul, Real.norm_eq_abs, abs_of_pos err4L_pos]
      exact mul_le_of_le_one_right err4L_pos.le ContinuousLinearMap.norm_id_le
  have hA2 : ∀ i j : Fin 2, ‖(err4CLM i).comp (err4CLM j)‖ ≤ err4L := fun i j ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hA1 i) (hA1 j) (norm_nonneg _) err4L_pos.le).trans
        (by nlinarith [err4L_pos, err4L_le_one]))
  exact assumptionFiWith_of_clm_autonomous err4L_pos err4CLM hA1 hA2 fun i j m ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hA2 i j) (hA1 m) (norm_nonneg _) err4L_pos.le).trans
        (by nlinarith [err4L_pos, err4L_le_one]))

private lemma err4F_assumptionPi : AssumptionPi err4F err4U err4P := by
  rw [assumptionPi_def]; intro i j hij; simp [err4P] at hij; norm_num at hij

private lemma err4F_esTrajectory {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    esTrajectory err4F err4U err4P ω 0 (errBasisVec (0 : Fin 1)) t =
      Real.exp (err4L * ω ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (ω * t))) • errBasisVec (0 : Fin 1) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ Real.exp (err4L * ω ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (ω * s))) • errBasisVec (0 : Fin 1)
  have hrp : ω ^ (-(1 / 2 : ℝ)) * ω = ω ^ (1 / 2 : ℝ) := by
    conv_lhs => enter [2]; rw [← Real.rpow_one ω]
    rw [← Real.rpow_add hω]; norm_num
  have hF : ∀ s : ℝ, esVectorField err4F err4U err4P ω s (γ s) =
      (err4L * ω ^ (1 / 2 : ℝ) * Real.sin (ω * s) *
        Real.exp (err4L * ω ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (ω * s)))) • errBasisVec (0 : Fin 1) :=
    fun s ↦ by
      rw [esVectorField_def, Fin.sum_univ_one]
      change (0 : EuclideanSpace ℝ (Fin 1)) +
        (ω ^ (1 / 2 : ℝ) * Real.sin (ω * s)) • (err4L • γ s) = _
      simp only [zero_add, γ, smul_smul]; congr 1; ring
  have htraj : IsGlobalTrajectory (esVectorField err4F err4U err4P ω) 0
      (errBasisVec (0 : Fin 1)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))).smul continuous_const
    · rw [hF s]
      have harg : HasDerivAt (fun τ ↦ err4L * ω ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (ω * τ)))
          (err4L * ω ^ (1 / 2 : ℝ) * Real.sin (ω * s)) s := by
        have hc := ((Real.hasDerivAt_cos (ω * s)).comp s
          ((hasDerivAt_id' s).const_mul ω)).const_sub 1
        refine (hc.const_mul (err4L * ω ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
        calc err4L * ω ^ (-(1 / 2 : ℝ)) * -(-Real.sin (ω * s) * (ω * 1))
          _ = err4L * (ω ^ (-(1 / 2 : ℝ)) * ω) * Real.sin (ω * s) := by ring
          _ = err4L * ω ^ (1 / 2 : ℝ) * Real.sin (ω * s) := by rw [hrp]
      exact (harg.exp.congr_deriv (by ring)).smul_const (errBasisVec (0 : Fin 1))
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory err4P err4U_assumptionUi
    ⟨err4L, err4F_assumptionFiWith⟩ hω htraj).symm t

private lemma upperPairs_one_eq_empty : upperPairs 1 = ∅ := by
  ext ⟨i, j⟩; rw [mem_upperPairs]; fin_cases i; fin_cases j; simp

private lemma err4F_lbsTrajectory (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    lbsTrajectory err4F err4U err4P t₀ x₀ t = x₀ := by
  have hF : ∀ s x, lbsVectorField err4F err4U err4P s x = 0 := fun s x ↦ by
    rw [lbsVectorField_def, upperPairs_one_eq_empty, Finset.sum_empty, add_zero]; rfl
  exact congrFun (eq_lbsTrajectory_of_isGlobalTrajectory err4U_assumptionUi
    ⟨err4L, err4F_assumptionFiWith⟩ err4F_assumptionPi
    (isGlobalTrajectory_const fun s ↦ hF s x₀)).symm t

/-- Refutation of the $L^2$ scaling in verbatim `termRT1` bound for $L \in (0, 1)$:
on `EuclideanSpace ℝ (Fin 1)` with $l = 1$, $L = 10^{-5}$, $f_0 = 0$, $f_1(x) = L x$, $u_1 = \sin$,
$p_1 = 1/2$, $\omega_1 = 1$, $t_0 = 0$, $t_1 = \pi$, and $\Lambda_1 = 2$, all assumptions hold, yet
$\|R_{T1}(0, \pi)\| > \pi^2 (l + 1)^2 L^2 \Lambda_1 \omega_1^{p' - 1} \|x_0\|
(8(t_1 - t_0) + 12 + 6\pi)$. -/
theorem counterexample_small_L_termRT1 :
    ∃ (f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : Fin 1 → ℝ → ℝ) (p : Fin 1 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (L : ℝ),
      L ∈ Ioo (0 : ℝ) 1 ∧ AssumptionUi u ∧ AssumptionFiWith f L ∧ AssumptionPi f u p ∧
      HasSubQuadraticTriplePowers p ∧
      AssumptionFunctionalExpansion f u p 0 Real.pi 1 2 x₀ ∧
      Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 2 * L ^ 2 * 2 * (1 : ℝ) ^ (pPrime p - 1) *
          ‖x₀‖ * (8 * (Real.pi - 0) + 12 + 6 * Real.pi) <
        ‖termRT1 f u p 1 0 x₀ Real.pi‖ := by
  have hfe : AssumptionFunctionalExpansion err4F err4U err4P 0 Real.pi 1 2
      (errBasisVec (0 : Fin 1)) := by
    refine ⟨Real.pi_pos, le_rfl, by norm_num, fun t _ ↦ ?_⟩
    rw [err4F_esTrajectory zero_lt_one t, norm_smul, Real.norm_eq_abs, norm_errBasisVec,
      mul_one, mul_one,
      abs_of_pos (Real.exp_pos _), Real.one_rpow, mul_one]
    have harg : err4L * (1 - Real.cos (1 * t)) ≤ 1 / 2 := by
      dsimp [err4L]; linarith [Real.neg_one_le_cos (1 * t)]
    exact (Real.exp_le_exp.mpr harg).trans exp_half_le_two
  refine ⟨err4F, err4U, err4P, errBasisVec (0 : Fin 1), err4L,
    ⟨err4L_pos, by dsimp [err4L]; norm_num⟩,
    err4U_assumptionUi, err4F_assumptionFiWith, err4F_assumptionPi,
    hasSubQuadraticTriplePowers_of_lt_two_thirds fun _ ↦ by simp [err4P]; norm_num, hfe, ?_⟩
  have hr : periodCount 0 Real.pi 1 = 0 := by
    rw [periodCount_def, ditherPeriod_def, sub_zero, div_one]
    exact Nat.floor_eq_zero.mpr (by rw [div_lt_one Real.two_pi_pos]; linarith [Real.pi_pos])
  have hV1 : singleIntegral err4U err4P 1 1 0 Real.pi = 2 := by
    rw [singleIntegral_def]
    have hfn : scaledInput err4U err4P 1 1 = Real.sin := by
      funext s
      rw [scaledInput_def, show (1 : Fin 2) = Fin.succ 0 from rfl, extPower_succ, extInput_succ]
      simp [err4U, err4P]
    rw [hfn, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  have hx0 : esTrajectory err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 =
      errBasisVec (0 : Fin 1) := by
    rw [err4F_esTrajectory zero_lt_one 0]; simp
  have hlie1_eq : ∀ (j : Fin 2), lieDeriv (err4F j) (err4F 1) =
      fun _ y ↦ ((err4CLM 1).comp (err4CLM j)) y := fun j ↦ by
    ext s y k; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp k)
      (lieDeriv_clm_field (fun _ ↦ err4CLM 1) (fun _ ↦ err4CLM j) s y)
  have hrt_val : termRT1 err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) Real.pi =
      (2 * err4L + 2 * err4L ^ 2) • errBasisVec (0 : Fin 1) := by
    rw [termRT1_def, hr]
    simp only [Finset.range_zero, Finset.sum_empty, gridTime_zero, zero_sub]
    have hI : termI err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi = 0 := by
      rw [termI_def, upperPairs_one_eq_empty]; simp
    have hQV1 : termQV1 err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi = 0 := by
      rw [termQV1_def, Fin.sum_univ_one]
      simp_rw [Fin.succ_zero_eq_one, show err4F 1 = fun _ x ↦ err4CLM 1 x from rfl,
        timePartial_const]
      simp
    have hQV2 : termQV2 err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi = 0 := by
      rw [termQV2_def, Fin.sum_univ_one]
      simp only [Fin.succ_zero_eq_one, hlie1_eq, timePartial_const, smul_zero,
        intervalIntegral.integral_zero, Finset.sum_const_zero]
    have hQ1 : termQ1 err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi = 0 := by
      rw [termQ1_def, Fin.sum_univ_one]
      simp only [Fin.succ_zero_eq_one, hlie1_eq, err4CLM, ContinuousLinearMap.comp_zero,
        zero_apply, smul_zero]
    have hQ1T : termQ1T err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi =
        (2 * err4L ^ 2) • errBasisVec (0 : Fin 1) := by
      rw [termQ1T_def, upperPairs_one_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one]
      simp only [Fin.succ_zero_eq_one, hV1, hx0, hlie1_eq, err4CLM, ContinuousLinearMap.comp_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      congr 1; ring
    have hH : termH err4F err4U err4P 1 0 (errBasisVec (0 : Fin 1)) 0 Real.pi =
        (2 * err4L) • errBasisVec (0 : Fin 1) := by
      rw [termH_def, upperPairs_one_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
      simp only [Fin.succ_zero_eq_one, hV1, hx0, err4F, err4CLM, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [hI, hQV1, hQV2, hQ1, hQ1T, hH]
    simp only [neg_zero, add_zero, zero_add, ← add_smul]; congr 1; ring
  rw [hrt_val, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one, mul_one, Real.one_rpow,
    mul_one, abs_of_pos (by have := err4L_pos; positivity)]
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  dsimp [err4L]; nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Refutation of verbatim threshold frequency `omegaStarVerbatim` for $L \in (0, 1)$:
on the same system with $L = 10^{-5}$, $t_f = \pi$, $\bar{\Lambda} = 1$, and $D = L$, the verbatim
formula evaluates to $\omega^\star = 1$, yet at $\omega = 2 > 1$ and $t = \pi / 2 \in [0, \pi]$,
$\|x_2(\pi/2) - \bar{x}(\pi/2)\| > D \|x_0\|$. -/
theorem counterexample_small_L_omegaStarVerbatim :
    ∃ (f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : Fin 1 → ℝ → ℝ) (p : Fin 1 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (L : ℝ),
      L ∈ Ioo (0 : ℝ) 1 ∧ AssumptionUi u ∧ AssumptionFiWith f L ∧ AssumptionPi f u p ∧
      HasSubQuadraticTriplePowers p ∧
      (∀ (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
        ‖lbsTrajectory f u p t₀ y₀ t‖ ≤ 1 * ‖y₀‖) ∧
      omegaStarVerbatim p L 1 L Real.pi = 1 ∧
      Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi ∧
      L * ‖x₀‖ < ‖esTrajectory f u p 2 0 x₀ (Real.pi / 2) -
        lbsTrajectory f u p 0 x₀ (Real.pi / 2)‖ := by
  have hpStar : pStar err4P = 1 / 2 := by
    have hp1 : pPrime err4P = 1 / 2 := le_antisymm
      (by rw [pPrime_def, Finset.fold_max_le]; exact ⟨by norm_num, fun _ _ ↦ by simp [err4P]⟩)
      (by simpa [err4P] using le_pPrime err4P 0)
    have hp2 : pDoublePrime err4P = 0 := by
      have hemp : powerPairsSubOne err4P = ∅ := by
        ext ⟨i, j⟩; rw [mem_powerPairsSubOne]; simp [err4P]; norm_num
      rw [pDoublePrime_def, hemp, Finset.fold_empty]
    have hp3 : pTriplePrime err4P = 3 / 2 := le_antisymm
      (by
        rw [pTriplePrime_def, Finset.fold_max_le]
        exact ⟨by norm_num, fun _ _ ↦ by simp [err4P]; norm_num⟩)
      ((le_pTriplePrime_of_lt_two (p := err4P) (i := 0) (j := 0) (m := 0)
        (by simp [err4P]; norm_num)).trans_eq' (by simp [err4P]; norm_num))
    rw [pStar_def, hp1, hp2, hp3]; norm_num
  have homega : omegaStarVerbatim err4P err4L 1 err4L Real.pi = 1 := by
    rw [omegaStarVerbatim_def, hpStar]
    refine max_eq_left ?_
    have hLpos : 0 < err4L := err4L_pos
    have hbase_nn : 0 ≤ Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 3 * err4L ^ 2 * (1 / err4L) *
        (9 * Real.pi + 12 + 8 * Real.pi) *
        Real.exp (2 * Real.pi * (1 : ℝ) ^ 2 * err4L * Real.pi) := by positivity
    have hbase : Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 3 * err4L ^ 2 * (1 / err4L) *
        (9 * Real.pi + 12 + 8 * Real.pi) *
        Real.exp (2 * Real.pi * (1 : ℝ) ^ 2 * err4L * Real.pi) ≤ 1 := by
      have hexp : Real.exp (2 * Real.pi * (1 : ℝ) ^ 2 * err4L * Real.pi) ≤ 2 :=
        (Real.exp_le_exp.mpr (by dsimp [err4L]; nlinarith [Real.pi_lt_d2, Real.pi_pos])).trans
          exp_half_le_two
      have hfac : Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 3 * err4L ^ 2 * (1 / err4L) *
          (9 * Real.pi + 12 + 8 * Real.pi) ≤ 1 / 2 := by
        have hsimp : err4L ^ 2 * (1 / err4L) = err4L := by field_simp [hLpos.ne']
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        calc Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 3 * err4L ^ 2 * (1 / err4L) *
              (9 * Real.pi + 12 + 8 * Real.pi)
          _ = Real.pi ^ 2 * 8 * (err4L ^ 2 * (1 / err4L)) * (17 * Real.pi + 12) := by ring
          _ = Real.pi ^ 2 * 8 * err4L * (17 * Real.pi + 12) := by rw [hsimp]
          _ ≤ 1 / 2 := by dsimp [err4L]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have hnn : 0 ≤ Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 3 * err4L ^ 2 * (1 / err4L) *
          (9 * Real.pi + 12 + 8 * Real.pi) := by positivity
      exact (mul_le_mul hfac hexp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have hcast1 : (((1 : ℕ) : ℝ) + 1) ^ 3 = ((1 : ℝ) + 1) ^ 3 := by norm_num
    have hcast2 : ((1 : ℕ) : ℝ) ^ 2 = (1 : ℝ) ^ 2 := by norm_num
    rw [hcast1, hcast2]
    exact (Real.rpow_le_rpow hbase_nn hbase (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)⁻¹)).trans_eq
      (Real.one_rpow _)
  refine ⟨err4F, err4U, err4P, errBasisVec (0 : Fin 1), err4L,
    ⟨err4L_pos, by dsimp [err4L]; norm_num⟩,
    err4U_assumptionUi, err4F_assumptionFiWith, err4F_assumptionPi,
    hasSubQuadraticTriplePowers_of_lt_two_thirds fun _ ↦ by simp [err4P]; norm_num,
    fun t₀ y₀ t ↦ by rw [err4F_lbsTrajectory t₀ y₀ t, one_mul], homega,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  rw [err4F_esTrajectory zero_lt_two (Real.pi / 2),
    err4F_lbsTrajectory 0 (errBasisVec 0) (Real.pi / 2),
    norm_errBasisVec, mul_one, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi,
    show (1 : ℝ) - -1 = 2 by norm_num]
  have hsub : Real.exp (err4L * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) • errBasisVec (0 : Fin 1) -
      errBasisVec 0 =
      (Real.exp (err4L * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) - 1) • errBasisVec 0 := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one]
  have hrp2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    conv_lhs => enter [2]; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add zero_lt_two]; norm_num
  rw [mul_assoc, hrp2]
  have hsqrt2 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    nlinarith [Real.rpow_pos_of_pos zero_lt_two (1 / 2 : ℝ)]
  have hexp_gt := Real.add_one_lt_exp
    (mul_pos err4L_pos (Real.rpow_pos_of_pos zero_lt_two (1 / 2 : ℝ))).ne'
  rw [abs_of_pos (by linarith [mul_pos err4L_pos (Real.rpow_pos_of_pos zero_lt_two (1 / 2 : ℝ))])]
  nlinarith [err4L_pos]

/-! ### 3. Sub-unit pair $p_i + p_j < 1$ in `termJij` -/

private def err5CLM : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => errShiftMap (0 : Fin 2) 0
  | 2 => errShiftMap (0 : Fin 2) 1

private def err5F : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun i _t x ↦ err5CLM i x

private def err5U : Fin 2 → ℝ → ℝ := ![Real.cos, Real.sin]
private def err5P : Fin 2 → ℝ := ![1 / 4, 1 / 4]

private lemma err5U_assumptionUi : AssumptionUi err5U := assumptionUi_exampleInputRepaired

private lemma err5F_assumptionFiWith : AssumptionFiWith err5F 1 :=
  assumptionFiWith_of_clm_norm_le_one err5CLM fun i ↦ by
    fin_cases i
    · simp [err5CLM]
    · exact norm_errShiftMap_le_one 0 0
    · exact norm_errShiftMap_le_one 0 1

private lemma err5F_esTrajectory (t : ℝ) :
    esTrajectory err5F err5U err5P 1 0 (errBasisVec (0 : Fin 2)) t =
      Real.exp (Real.sin t) • errBasisVec (0 : Fin 2) +
        (∫ s in (0 : ℝ)..t, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1 := by
  let b : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin τ * Real.exp (Real.sin τ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    Real.exp (Real.sin s) • errBasisVec 0 + b s • errBasisVec 1
  have hbc : Continuous (fun τ : ℝ ↦ Real.sin τ * Real.exp (Real.sin τ)) :=
    Real.continuous_sin.mul (Real.continuous_exp.comp Real.continuous_sin)
  have hb' : ∀ s : ℝ, HasDerivAt b (Real.sin s * Real.exp (Real.sin s)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hbc.intervalIntegrable 0 s)
      (hbc.stronglyMeasurableAtFilter _ _) hbc.continuousAt
  have hF : ∀ s : ℝ, esVectorField err5F err5U err5P 1 s (γ s) =
      (Real.cos s * Real.exp (Real.sin s)) • errBasisVec (0 : Fin 2) +
        (Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1 := fun s ↦ by
    rw [esVectorField_def, Fin.sum_univ_two]
    have h0 : (γ s).ofLp 0 = Real.exp (Real.sin s) := by simp [γ, errBasisVec_ofLp]
    change (0 : EuclideanSpace ℝ (Fin 2)) +
      (((1 : ℝ) ^ (1 / 4 : ℝ) * Real.cos (1 * s)) • errShiftMap (0 : Fin 2) 0 (γ s) +
        ((1 : ℝ) ^ (1 / 4 : ℝ) * Real.sin (1 * s)) • errShiftMap (0 : Fin 2) 1 (γ s)) = _
    simp only [zero_add, Real.one_rpow, one_mul, errShiftMap_apply, h0, smul_smul]
  have htraj : IsGlobalTrajectory (esVectorField err5F err5U err5P 1) 0
      (errBasisVec (0 : Fin 2)) γ := by
    refine isGlobalTrajectory_of_hasDerivAt (by simp [γ, b]) ?_ fun s ↦ ?_
    · simp_rw [hF]
      exact ((Real.continuous_cos.mul (Real.continuous_exp.comp Real.continuous_sin)).smul
        continuous_const).add (hbc.smul continuous_const)
    · rw [hF s]
      exact (((Real.hasDerivAt_sin s).exp.congr_deriv (by ring)).smul_const (errBasisVec 0)).add
        ((hb' s).smul_const (errBasisVec 1))
  exact congrFun (eq_esTrajectory_of_isGlobalTrajectory err5P err5U_assumptionUi
    ⟨1, err5F_assumptionFiWith⟩ zero_lt_one htraj).symm t

private lemma err5F_lbsTrajectory (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lbsTrajectory err5F err5U err5P t₀ x₀ t = x₀ := by
  have hpi : AssumptionPi err5F err5U err5P := by
    rw [assumptionPi_def]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [err5P] at hij <;> norm_num at hij
  have hF : ∀ s x, lbsVectorField err5F err5U err5P s x = 0 := fun s x ↦ by
    rw [lbsVectorField_def]
    have hzero : ∀ ij ∈ upperPairs 2, lbsBracketTerm err5F err5U err5P ij.1 ij.2 s x = 0 := by
      rintro ⟨i, j⟩ _
      refine (lbsBracketTerm_of_lt_one ?_ s x).2
      fin_cases i <;> fin_cases j <;> simp [err5P] <;> norm_num
    rw [Finset.sum_eq_zero hzero, add_zero]; rfl
  exact congrFun (eq_lbsTrajectory_of_isGlobalTrajectory err5U_assumptionUi
    ⟨1, err5F_assumptionFiWith⟩ hpi (isGlobalTrajectory_const fun s ↦ hF s x₀)).symm t

/-- Refutation of both the pointwise and integrated verbatim bounds on `termJij` when
$p_i + p_j < 1$: on `EuclideanSpace ℝ (Fin 2)` with $l = 2$, $p = (1/4, 1/4)$, $u = (\cos, \sin)$,
$f_0 = 0$, $f_1(x) = (x_0, 0)$, and $f_2(x) = (0, x_0)$, all standing and functional-expansion
assumptions hold with $L = 1$, $\omega_1 = 1$, and $\Lambda_1 = 4$, yet both the pointwise bound at
$\theta = 0$ and the integrated bound on $[0, 1/100]$ fail. -/
theorem counterexample_termJij_sub_one :
    ∃ (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : Fin 2 → ℝ → ℝ) (p : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      AssumptionUi u ∧ AssumptionFiWith f 1 ∧ AssumptionPi f u p ∧
      HasSubQuadraticTriplePowers p ∧
      AssumptionFunctionalExpansion f u p 0 (1 / 100) 1 4 x₀ ∧
      2 * Real.pi * 1 * ‖esTrajectory f u p 1 0 x₀ 0 - lbsTrajectory f u p 0 x₀ 0‖ <
        ‖termJij f u p 1 0 x₀ 0 1 0‖ ∧
      2 * Real.pi * 1 *
          (∫ θ in (0 : ℝ)..(1 / 100),
            ‖esTrajectory f u p 1 0 x₀ θ - lbsTrajectory f u p 0 x₀ θ‖) <
        ∫ θ in (0 : ℝ)..(1 / 100), ‖termJij f u p 1 0 x₀ 0 1 θ‖ := by
  have hpi : AssumptionPi err5F err5U err5P := by
    rw [assumptionPi_def]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [err5P] at hij <;> norm_num at hij
  have hp3 : HasSubQuadraticTriplePowers err5P :=
    hasSubQuadraticTriplePowers_of_lt_two_thirds fun i ↦ by
      fin_cases i <;> simp [err5P] <;> norm_num
  have hfe : AssumptionFunctionalExpansion err5F err5U err5P 0 (1 / 100) 1 4
      (errBasisVec (0 : Fin 2)) :=
    ⟨by norm_num, le_rfl, by norm_num, fun t ht ↦ by
      rw [err5F_esTrajectory t, norm_errBasisVec, mul_one]
      have h1 : Real.exp (Real.sin t) ≤ 3 :=
        (Real.exp_le_exp.mpr (Real.sin_le_one t)).trans (by linarith [Real.exp_one_lt_d9])
      have h2 : |∫ s in (0 : ℝ)..t, Real.sin s * Real.exp (Real.sin s)| ≤ 3 * (t - 0) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 3)
          (f := fun s ↦ Real.sin s * Real.exp (Real.sin s)) fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he : Real.exp (Real.sin s) ≤ 3 :=
              (Real.exp_le_exp.mpr (Real.sin_le_one s)).trans (by linarith [Real.exp_one_lt_d9])
            exact (mul_le_mul (Real.abs_sin_le_one s) he (Real.exp_pos _).le zero_le_one).trans_eq
              (one_mul _)
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
      have htri := norm_add_le (Real.exp (Real.sin t) • errBasisVec (0 : Fin 2))
        ((∫ s in (0 : ℝ)..t, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1)
      simp only [norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one,
        abs_of_pos (Real.exp_pos _)] at htri
      linarith [ht.2]⟩
  have hJij : ∀ θ : ℝ, ‖termJij err5F err5U err5P 1 0 (errBasisVec (0 : Fin 2)) 0 1 θ‖ =
      (1 / 2 : ℝ) * Real.exp (Real.sin θ) := fun θ ↦ by
    rw [termJij_def]
    have hlt : err5P 0 + err5P 1 < 1 := by simp [err5P]; norm_num
    rw [(lbsBracketTerm_of_lt_one hlt θ _).2, sub_zero]
    have hgam : gammaCoeff err5U err5P 0 1 1 = 1 / 2 := by
      rw [gammaCoeff_eq_rpow_mul_unitPeriod err5P 0 1 zero_lt_one, Real.one_rpow, one_mul]
      exact unitPeriodIteratedIntegral_exampleInputRepaired
    have hbr : lieBracketField (err5F (0 : Fin 2).succ) (err5F (1 : Fin 2).succ) θ
        (esTrajectory err5F err5U err5P 1 0 (errBasisVec (0 : Fin 2)) θ) =
        Real.exp (Real.sin θ) • errBasisVec (1 : Fin 2) := by
      rw [lieBracketField_def]
      change lieDeriv (fun _ y ↦ err5CLM 1 y) (fun _ y ↦ err5CLM 2 y) θ _ -
        lieDeriv (fun _ y ↦ err5CLM 2 y) (fun _ y ↦ err5CLM 1 y) θ _ = _
      rw [lieDeriv_clm_field (fun _ ↦ err5CLM 2) (fun _ ↦ err5CLM 1),
        lieDeriv_clm_field (fun _ ↦ err5CLM 1) (fun _ ↦ err5CLM 2)]
      simp only [err5CLM, errShiftMap_apply, err5F_esTrajectory θ]
      have h0 : (Real.exp (Real.sin θ) • errBasisVec (0 : Fin 2) +
          (∫ s in (0 : ℝ)..θ, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1).ofLp 0 =
          Real.exp (Real.sin θ) := by simp [errBasisVec_ofLp]
      simp [h0, errBasisVec_ofLp]
    rw [hgam, hbr, smul_smul, norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one,
      abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
  refine ⟨err5F, err5U, err5P, errBasisVec (0 : Fin 2), err5U_assumptionUi,
    err5F_assumptionFiWith, hpi,
    hp3, hfe, ?_, ?_⟩
  · rw [err5F_esTrajectory 0, err5F_lbsTrajectory 0 (errBasisVec 0) 0, hJij 0]; simp
  · simp_rw [hJij]
    have hlb : (1 / 200 : ℝ) ≤ ∫ θ in (0 : ℝ)..(1 / 100), (1 / 2 : ℝ) * Real.exp (Real.sin θ) := by
      rw [show (1 / 200 : ℝ) = ∫ _θ in (0 : ℝ)..(1 / 100), (1 / 2 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((continuous_const.mul (Real.continuous_exp.comp Real.continuous_sin)).intervalIntegrable
          _ _) fun θ hθ ↦ ?_
      have hs : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_gt_three]⟩
      linarith [Real.one_le_exp hs]
    have hub : (∫ θ in (0 : ℝ)..(1 / 100),
          ‖esTrajectory err5F err5U err5P 1 0 (errBasisVec (0 : Fin 2)) θ -
            lbsTrajectory err5F err5U err5P 0 (errBasisVec (0 : Fin 2)) θ‖) ≤ 1 / 2500 := by
      rw [show (1 / 2500 : ℝ) = ∫ _θ in (0 : ℝ)..(1 / 100), (4 / 100 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      have hcont_diff : Continuous (fun θ ↦
          ‖esTrajectory err5F err5U err5P 1 0 (errBasisVec (0 : Fin 2)) θ -
            lbsTrajectory err5F err5U err5P 0 (errBasisVec (0 : Fin 2)) θ‖) :=
        ((continuous_esTrajectory err5P err5U_assumptionUi ⟨1, err5F_assumptionFiWith⟩
          zero_lt_one 0 (errBasisVec 0)).sub
          (continuous_lbsTrajectory err5U_assumptionUi ⟨1, err5F_assumptionFiWith⟩ hpi
            0 (errBasisVec 0))).norm
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont_diff.intervalIntegrable _ _)
        intervalIntegrable_const fun θ hθ ↦ ?_
      rw [err5F_esTrajectory θ, err5F_lbsTrajectory 0 (errBasisVec 0) θ]
      have hsplit : Real.exp (Real.sin θ) • errBasisVec (0 : Fin 2) +
          (∫ s in (0 : ℝ)..θ, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1 - errBasisVec 0 =
          (Real.exp (Real.sin θ) - 1) • errBasisVec 0 +
            (∫ s in (0 : ℝ)..θ, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1 := by
        rw [sub_smul, one_smul]; abel
      rw [hsplit]
      have htri := norm_add_le ((Real.exp (Real.sin θ) - 1) • errBasisVec (0 : Fin 2))
        ((∫ s in (0 : ℝ)..θ, Real.sin s * Real.exp (Real.sin s)) • errBasisVec 1)
      simp only [norm_smul, Real.norm_eq_abs, norm_errBasisVec, mul_one] at htri
      have hsin_le : Real.sin θ ≤ 1 / 100 := (Real.sin_le hθ.1).trans hθ.2
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_gt_three]⟩
      have hexp_sub : |Real.exp (Real.sin θ) - 1| ≤ 2 / 100 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hsin_nn))]
        have h1 : Real.exp (Real.sin θ) ≤ Real.exp (1 / 100 : ℝ) := Real.exp_le_exp.mpr hsin_le
        have h2 : Real.exp (1 / 100 : ℝ) ≤ 1 + 2 / 100 := by
          have hb := Real.exp_bound (x := (1 / 100 : ℝ)) (by norm_num) (n := 2) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
          rw [abs_le] at hb; norm_num at hb; linarith
        linarith
      have hint_b : |∫ s in (0 : ℝ)..θ, Real.sin s * Real.exp (Real.sin s)| ≤ 2 / 100 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := 2)
          (f := fun s ↦ Real.sin s * Real.exp (Real.sin s)) fun s hs ↦ by
            have hs' : s ∈ Icc (0 : ℝ) (1 / 100) := by
              rw [uIoc_of_le hθ.1] at hs; exact ⟨hs.1.le, hs.2.trans hθ.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hss : |Real.sin s| ≤ 1 / 100 := by
              rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
                ⟨hs'.1, by linarith [hs'.2, Real.pi_gt_three]⟩)]
              exact (Real.sin_le hs'.1).trans hs'.2
            have he : Real.exp (Real.sin s) ≤ 3 :=
              (Real.exp_le_exp.mpr (Real.sin_le_one s)).trans (by linarith [Real.exp_one_lt_d9])
            nlinarith [Real.exp_pos (Real.sin s)]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ.1)] at hle; linarith [hθ.2]
      linarith
    nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-! ### 4. Adaptive-control printed dither orientation and sign of $D$ -/

/-- Refutation of exponential decay for the adaptive-control `(LBS)`
under the printed dither pair $(u_1, u_2) = (\sin, \cos)$ at $(a, b, k) = (2, -3, 1/2)$: all
standing assumptions hold with $L = 2838$, yet the `(LBS)` vector field is $(13/2) x$ (not
$(-5/2) x$), the trajectory norm grows by $e^{13/2} > 1$ over $[0, 1]$, and the formula
$\frac{1}{2}(e^{-\bar{\beta} t_f} - 1)$ with $\bar{\beta} = b^2 k - a = 5/2$ and $t_f = 1$ is
strictly negative. -/
theorem counterexample_simulation_example_verbatim_dithers :
    AssumptionUi exampleInputVerbatim ∧
    AssumptionFiWith (exampleVectorField 2 (-3) (1 / 2)) 2838 ∧
    AssumptionPi (exampleVectorField 2 (-3) (1 / 2)) exampleInputVerbatim examplePowers ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      lbsVectorField (exampleVectorField 2 (-3) (1 / 2)) exampleInputVerbatim examplePowers t x =
        (13 / 2 : ℝ) • x) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 1),
      ‖lbsTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputVerbatim examplePowers 0 x₀ 1‖
        = Real.exp (13 / 2 : ℝ) * ‖x₀‖) ∧
    (∃ x₀ : EuclideanSpace ℝ (Fin 1),
      ‖x₀‖ < ‖lbsTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputVerbatim examplePowers
        0 x₀ 1‖) ∧
    (1 / 2 : ℝ) * (Real.exp (-(((-3 : ℝ) ^ 2 * (1 / 2) - 2) * 1)) - 1) < 0 := by
  have hk : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hnorm : ∀ x₀ : EuclideanSpace ℝ (Fin 1),
      ‖lbsTrajectory (exampleVectorField 2 (-3) (1 / 2)) exampleInputVerbatim examplePowers 0 x₀ 1‖
        = Real.exp (13 / 2 : ℝ) * ‖x₀‖ := fun x₀ ↦ by
    rw [norm_lbsTrajectory_exampleVerbatim 2 (-3) (1 / 2) hk 0 x₀ 1]; norm_num
  refine ⟨assumptionUi_exampleInputVerbatim, assumptionFiWith_example_numerical,
    assumptionPi_exampleVerbatim 2 (-3) (1 / 2), fun t x ↦ by
      rw [lbsVectorField_exampleVerbatim 2 (-3) (1 / 2) hk t x]; norm_num,
    hnorm, ⟨errBasisVec (0 : Fin 1), by
      rw [hnorm, norm_errBasisVec, mul_one]; exact Real.one_lt_exp_iff.mpr (by norm_num)⟩, ?_⟩
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(((-3 : ℝ) ^ 2 * (1 / 2) - 2) * 1) < 0)]

end

end Papers.arxiv_2409_03871
