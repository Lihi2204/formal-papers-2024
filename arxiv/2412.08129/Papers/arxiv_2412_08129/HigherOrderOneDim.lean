module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v1),
   https://arxiv.org/abs/2412.08129v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_08129.HigherDimSubspaces
public import Papers.arxiv_2412_08129.SecondOrderAggregation

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Projection-Aggregation Recursion and Main BSC Decoding Guarantees

This module formalizes the recursive tree good-event analysis for one-dimensional subspace
Recursive Projection-Aggregation (RPA) decoding of higher-order binary Reed–Muller codes and
establishes the main error-probability, logarithmic-order vanishing-error, and code-rate
guarantees over the binary symmetric channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of
RPA Decoding of Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v1`), proved under standard Lean
axioms.

## Main declarations

* `goodEventOneDim`, `agg_leaf_oneDim_ge`, `eq_tempagg`, `thm_Gr`, `eq_G1`: one-dimensional
  projection-aggregation tree good events $\mathcal{G}^{(j)}$, leaf-level second-order bounds,
  and downward recursive probability lower bounds across tree levels $1 \le j \le r - 2$.
* `thm_rpaerror_zero`, `thm_rpaerror`, `thm_rpaerror_closed`,
  `tendsto_rpaCodeErrorProb_fixed_order`: main block-error upper bounds for $\mathrm{RM}(m, r)$
  under one-dimensional RPA decoding, closed-endpoint limit bound at $\varepsilon = \eta(\bar{p})$,
  and fixed-order vanishing error as $m \to \infty$.
* `rhoBound`, `rpaCodeErrorProb_le_two_rpow_rhoBound`, `cor_logr`, `cor_logr_natLog`, `rmRate`,
  `rmRate_eq_finrank_div`, `tendsto_rmRate_zero`, `exists_growing_order_cor_logr`: base-$2$
  exponent bound $\rho_m(r, \delta)$, vanishing block error for logarithmically growing orders
  $r_m \le \log_2(\bar{c} m)$ with $0 < \bar{c} < c(p)$, vanishing code rate, and an explicit
  diverging order sequence witness.

## Source correspondence

* `higher-order.tex`: lines 33–35 (`agg_leaf_oneDim_ge`), 38–43
  (`\label{eq:tempagg}`, `goodEventOneDim`, `eq_tempagg`), 53–77 (`\label{thm:Gr}`, `thm_Gr`),
  and 86–100 (`eq_G1`, proof of `\label{thm:rpaerror}`).
* `main-result.tex`: lines 8–15 (`\label{thm:rpaerror}`,
  `thm_rpaerror_zero`, `thm_rpaerror`, `thm_rpaerror_closed`,
  `tendsto_rpaCodeErrorProb_fixed_order`) and 18–38 (`\label{cor:logr}`, `rhoBound`,
  `rpaCodeErrorProb_le_two_rpow_rhoBound`, `cor_logr`, `cor_logr_natLog`, `rmRate`,
  `rmRate_eq_finrank_div`, `tendsto_rmRate_zero`, `exists_growing_order_cor_logr`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

/-! ### 1. One-dimensional projection-aggregation tree good events and recursive lower bounds -/

private lemma bscMeasure_real_compl_oneDim (m : ℕ) (p : unitInterval)
    (A : Set ((Fin m → ZMod 2) → ZMod 2)) :
    (bscMeasure m p).real Aᶜ = 1 - (bscMeasure m p).real A :=
  probReal_compl_eq_one_sub (measurableSet_binaryWord m A)

private lemma measureReal_iteratedProj_oneDim {m j : ℕ} (S : SubspacePath m 1 j)
    (p : unitInterval) (T : Set ((Fin (projDim m 1 j) → ZMod 2) → ZMod 2)) :
    (bscMeasure m p).real (iteratedProj S ⁻¹' T) =
      (bscMeasure (projDim m 1 j) (pIterUnit p j)).real T := by
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    lem_ptree S p]

private lemma measureReal_iUnion_oneSubspaces_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {G : kSubspaces d 1 → Set Ω} {C : ℝ} (hB : ∀ B, μ.real (G B) ≤ C) :
    μ.real (⋃ B : kSubspaces d 1, G B) ≤ ((2 ^ d : ℝ) - 1) * C := by
  let _ : Fintype (kSubspaces d 1) := Fintype.ofFinite (kSubspaces d 1)
  refine (measureReal_iUnion_fintype_le G).trans ((Finset.sum_le_sum fun B _ ↦ hB B).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_kSubspaces, nSubspaces_one, nsmul_eq_mul,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Depth-$(j - 1)$ recursive good event $\mathcal{G}^{(j)}$ in the one-dimensional
projection-aggregation tree, requiring that `rpaDecode` recovers the zero codeword on every
one-dimensional coset projection $\mathbf{Y}_{/(S, B)}$. -/
def goodEventOneDim (m r M_iter j : ℕ) (S : SubspacePath m 1 (j - 1)) :
    Set ((Fin m → ZMod 2) → ZMod 2) :=
  goodEventHigh m r 1 M_iter j S

/-- Definitional expansion of `goodEventOneDim` as the $k = 1$ specialization of
`goodEventHigh`. -/
theorem goodEventOneDim_def (m r M_iter j : ℕ) (S : SubspacePath m 1 (j - 1)) :
    goodEventOneDim m r M_iter j S = goodEventHigh m r 1 M_iter j S := by rfl

/-- Membership in `goodEventOneDim` means every one-dimensional child projection at tree level `j`
decodes to `0` under `rpaDecode`. -/
@[simp] theorem mem_goodEventOneDim_iff {m r M_iter j : ℕ}
    {S : SubspacePath m 1 (j - 1)} {y : (Fin m → ZMod 2) → ZMod 2} :
    y ∈ goodEventOneDim m r M_iter j S ↔ ∀ B : kSubspaces (projDim m 1 (j - 1)) 1,
      rpaDecode (projDim m 1 (j - 1) - 1) (r - j) 1 M_iter
        (subspaceProj B (iteratedProj S y)) = 0 := by
  rw [goodEventOneDim_def, mem_goodEventHigh_iff, one_mul]

/-- Single-iteration recovery probability lower bound at a leaf node of the one-dimensional
projection-aggregation tree corresponding to $\mathrm{RM}(m - (r - 2), 2)$. -/
theorem agg_leaf_oneDim_ge {m r : ℕ} (hr : 3 ≤ r) (hrm : r ≤ m)
    (S : SubspacePath m 1 (r - 2)) (M_iter : ℕ) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real
        {y | rpaStep (projDim m 1 (r - 2)) 2 1 M_iter (iteratedProj S y) = 0} ≥
      1 - 32 * ((2 ^ (m - (r - 2)) : ℝ) ^ 3) *
        Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
  let d := projDim m 1 (r - 2)
  have hd : d = m - (r - 2) := by rw [show d = projDim m 1 (r - 2) from rfl, projDim_eq, one_mul]
  let T : Set ((Fin d → ZMod 2) → ZMod 2) := {w | rpaStep d 2 1 M_iter w = 0}
  rw [show {y | rpaStep d 2 1 M_iter (iteratedProj S y) = 0} = iteratedProj S ⁻¹' T from rfl,
    measureReal_iteratedProj_oneDim]
  have hp' : (pIterUnit p (r - 2) : ℝ) ∈ Set.Ioo 0 (1 / 2) := pIter_mem_Ioo hp.1 hp.2 (r - 2)
  have hbound := cor_agg (m := d) (by omega) M_iter hp' hε0 (by rwa [coe_pIterUnit])
  have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (m - (r - 2)) := by rw [hd]
  rw [hpow] at hbound
  exact hbound

/-- Union-bound lower bound on the leaf-parent good event `goodEventOneDim m r M_iter (r - 2) S`
across all one-dimensional subspaces at depth $r - 3$. -/
theorem eq_tempagg {m r M_iter : ℕ} (hr : 3 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (S : SubspacePath m 1 (r - 3)) (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real (goodEventOneDim m r M_iter (r - 2) S) ≥
      1 - 32 * ((2 ^ (m - (r - 2)) : ℝ) ^ 4) *
        Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
  let d₀ := projDim m 1 (r - 3)
  let n : ℝ := (2 ^ (m - (r - 2)) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd₀ : d₀ = (m - (r - 2)) + 1 := by
    rw [show d₀ = projDim m 1 (r - 3) from rfl, projDim_eq, one_mul]; omega
  have hchild (B : kSubspaces d₀ 1) : (bscMeasure m p).real
      {y | rpaDecode (d₀ - 1) (r - (r - 2)) 1 M_iter (subspaceProj B (iteratedProj S y)) ≠ 0} ≤
      ((16 * n ^ 2 + 8 * n) * (n - 1)) * Real.exp (-n * ε ^ 2 / 8) := by
    let S' : SubspacePath m 1 ((r - 3) + 1) := S.snoc B
    let d₁ := projDim m 1 ((r - 3) + 1)
    have hd₁ : d₁ = m - (r - 2) := by
      rw [show d₁ = projDim m 1 ((r - 3) + 1) from rfl, projDim_eq, one_mul]; omega
    let T : Set ((Fin d₁ → ZMod 2) → ZMod 2) := {w | rpaStep d₁ 2 1 M_iter w ≠ 0}
    have hsub : {y | rpaDecode (d₀ - 1) (r - (r - 2)) 1 M_iter
        (subspaceProj B (iteratedProj S y)) ≠ 0} ⊆ iteratedProj S' ⁻¹' T := fun y hy hstep ↦ by
      rw [show r - (r - 2) = 2 by omega] at hy
      exact hy (rpaDecode_eq_zero_of_first_step hM hstep)
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_iteratedProj_oneDim]
    have hp' : (pIterUnit p ((r - 3) + 1) : ℝ) ∈ Set.Ioo 0 (1 / 2) :=
      pIter_mem_Ioo hp.1 hp.2 ((r - 3) + 1)
    have hε1' : ε < eta (pIterUnit p ((r - 3) + 1) : ℝ) := by
      rw [coe_pIterUnit, show (r - 3) + 1 = r - 2 by omega]; exact hε1
    have hsharp := cor_agg_sharp (m := d₁) (by omega) M_iter hp' hε0 hε1'
    have hcompl := bscMeasure_real_compl_oneDim d₁ (pIterUnit p ((r - 3) + 1))
      {w | rpaStep d₁ 2 1 M_iter w = 0}
    have h2d₁ : (2 : ℝ) ^ d₁ = n := by dsimp [n]; rw [hd₁]
    rw [h2d₁] at hsharp
    change (bscMeasure d₁ (pIterUnit p ((r - 3) + 1))).real {w | rpaStep d₁ 2 1 M_iter w = 0}ᶜ ≤ _
    linarith
  have hcompl_eq : (goodEventOneDim m r M_iter (r - 2) S)ᶜ = ⋃ B : kSubspaces d₀ 1,
      {y | rpaDecode (d₀ - 1) (r - (r - 2)) 1 M_iter
        (subspaceProj B (iteratedProj S y)) ≠ 0} := by
    ext y
    simp only [Set.mem_compl_iff, mem_goodEventOneDim_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_forall]
    exact Iff.rfl
  have h2d₀ : (2 ^ d₀ : ℝ) - 1 = 2 * n - 1 := by rw [hd₀, pow_succ']
  have hpoly1 : (16 * n ^ 2 + 8 * n) * (n - 1) ≤ 16 * n ^ 3 := by
    have : 0 ≤ n ^ 2 := sq_nonneg n
    linarith [show 16 * n ^ 3 - (16 * n ^ 2 + 8 * n) * (n - 1) = 8 * n ^ 2 + 8 * n by ring]
  have hpoly : (2 * n - 1) * ((16 * n ^ 2 + 8 * n) * (n - 1)) ≤ 32 * n ^ 4 := by
    calc (2 * n - 1) * ((16 * n ^ 2 + 8 * n) * (n - 1))
        ≤ (2 * n) * (16 * n ^ 3) := mul_le_mul (by linarith) hpoly1
          (mul_nonneg (by positivity) (by linarith)) (by positivity)
      _ = 32 * n ^ 4 := by ring
  have hcompl : (bscMeasure m p).real (goodEventOneDim m r M_iter (r - 2) S)ᶜ ≤
      32 * n ^ 4 * Real.exp (-n * ε ^ 2 / 8) := by
    rw [hcompl_eq]
    refine (measureReal_iUnion_oneSubspaces_le _ hchild).trans ?_
    rw [h2d₀, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  linarith [bscMeasure_real_compl_oneDim m p (goodEventOneDim m r M_iter (r - 2) S)]

private lemma rpaDecode_oneDim_eq_zero_of_aggStep {d r' M_iter : ℕ} (hr' : 3 ≤ r')
    (hM : 1 ≤ M_iter) {w : (Fin d → ZMod 2) → ZMod 2}
    (hagg : aggStep w (0 : kSubspaces d 1 → (Fin (d - 1) → ZMod 2) → ZMod 2) = 0)
    (hrec : ∀ B : kSubspaces d 1, rpaDecode (d - 1) (r' - 1) 1 M_iter (subspaceProj B w) = 0) :
    rpaDecode d r' 1 M_iter w = 0 := by
  refine rpaDecode_eq_zero_of_first_step hM ?_
  have hcond : ¬ (1 = 0 ∨ r' ≤ 1 + 1) := by omega
  rw [rpaStep_def, show (fun B : kSubspaces d 1 ↦
      if 1 = 0 ∨ r' ≤ 1 + 1 then mlDecode (d - 1) (subspaceProj B w)
      else rpaDecode (d - 1) (r' - 1) 1 M_iter (subspaceProj B w)) = 0 from by
    funext B; simp only [hcond, ↓reduceIte]; exact hrec B]
  exact hagg

/-- Recursive lower bound on the probability of the level-$j$ good event `goodEventOneDim` across
the one-dimensional projection-aggregation tree for $1 \le j \le r - 2$ and
$0 < \varepsilon < \eta(p^{(r - 2)})$. -/
theorem thm_Gr {m r M_iter j : ℕ} (hrm : r ≤ m) (hM : 1 ≤ M_iter) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 2) (S : SubspacePath m 1 (j - 1)) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real (goodEventOneDim m r M_iter j S) ≥
      1 - (2 : ℝ) ^ (r + 3 - j) * ((2 ^ (m - j) : ℝ) ^ (r + 2 - j)) *
        Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
  have hr3 : 3 ≤ r := by omega
  let E : ℝ := (2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8
  have hε_bar : ε < etaBar (pIter (p : ℝ) (r - 1)) := by
    rwa [etaBar_pIter_eq, ← show (r - 2) + 1 = r - 1 by omega, ← eta_pIter_eq]
  have hmain : ∀ s j' : ℕ, 1 ≤ j' → j' + s = r - 2 → ∀ S' : SubspacePath m 1 (j' - 1),
      (bscMeasure m p).real (goodEventOneDim m r M_iter j' S')ᶜ ≤
        (2 : ℝ) ^ (r + 3 - j') * ((2 ^ (m - j') : ℝ) ^ (r + 2 - j')) * Real.exp (-E) := by
    intro s; induction s with
    | zero =>
      intro j' _ hj's S'
      have hj'_eq : j' = r - 2 := by omega
      subst hj'_eq
      have hbase := eq_tempagg hr3 hrm hM S' p hp hε0 hε1
      have hcompl := bscMeasure_real_compl_oneDim m p (goodEventOneDim m r M_iter (r - 2) S')
      rw [show r + 3 - (r - 2) = 5 by omega, show r + 2 - (r - 2) = 4 by omega]
      dsimp [E]; norm_num
      rw [show -(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8 =
        -((2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) by ring] at hbase
      linarith
    | succ s ih =>
      intro j' _ hj's S'
      obtain ⟨j₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j' ≠ 0)
      let d₀ := projDim m 1 j₀
      let d₁ := projDim m 1 (j₀ + 1)
      have hd₀ : d₀ = m - j₀ := by rw [show d₀ = projDim m 1 j₀ from rfl, projDim_eq, one_mul]
      have hd₁ : d₁ = m - (j₀ + 1) := by
        rw [show d₁ = projDim m 1 (j₀ + 1) from rfl, projDim_eq, one_mul]
      let N₁ : ℝ := (2 ^ (m - (j₀ + 1)) : ℝ)
      have hN₁_ge8 : (8 : ℝ) ≤ N₁ := by
        have h3 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        rw [h3]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ m - (j₀ + 1))
      have hchild (B : kSubspaces d₀ 1) : (bscMeasure m p).real
          {y | rpaDecode (d₀ - 1) (r - (j₀ + 1)) 1 M_iter
            (subspaceProj B (iteratedProj S' y)) ≠ 0} ≤
          4 * (N₁ ^ (r + 2 - (j₀ + 2))) * Real.exp (-E) := by
        let P₁ : SubspacePath m 1 (j₀ + 1) := S'.snoc B
        have hsub : {y | rpaDecode d₁ (r - (j₀ + 1)) 1 M_iter (iteratedProj P₁ y) ≠ 0} ⊆
            {y | aggStep (iteratedProj P₁ y)
              (0 : kSubspaces d₁ 1 → (Fin (d₁ - 1) → ZMod 2) → ZMod 2) ≠ 0} ∪
              (goodEventOneDim m r M_iter (j₀ + 2) P₁)ᶜ := fun y hy ↦ by
          by_contra hgood
          simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
            mem_goodEventOneDim_iff] at hgood
          refine hy (rpaDecode_oneDim_eq_zero_of_aggStep (by omega) hM hgood.1 ?_)
          rw [show r - (j₀ + 1) - 1 = r - (j₀ + 2) by omega]; exact hgood.2
        have hagg_prob : (bscMeasure m p).real
            {y | aggStep (iteratedProj P₁ y)
              (0 : kSubspaces d₁ 1 → (Fin (d₁ - 1) → ZMod 2) → ZMod 2) ≠ 0} ≤
            2 * N₁ * Real.exp (-E) := by
          let T_agg : Set ((Fin d₁ → ZMod 2) → ZMod 2) :=
            {w | aggStep w (0 : kSubspaces d₁ 1 → (Fin (d₁ - 1) → ZMod 2) → ZMod 2) ≠ 0}
          rw [show {y | aggStep (iteratedProj P₁ y)
            (0 : kSubspaces d₁ 1 → (Fin (d₁ - 1) → ZMod 2) → ZMod 2) ≠ 0} =
            iteratedProj P₁ ⁻¹' T_agg from rfl, measureReal_iteratedProj_oneDim]
          have hp₁ := pIter_mem_Ioo hp.1 hp.2 (j₀ + 1)
          have hε_half : ε < 1 / 2 - (pIterUnit p (j₀ + 1) : ℝ) :=
            hε_bar.trans_le (etaBar_pIter_le_half_sub_pIter' hp.1.le hp.2.le (by omega))
          have hagg_le := measureReal_aggStep_zero_ne_zero_le (m := d₁) (by omega) hp₁.2 hε0
            hε_half
          have h2d₁ : (2 : ℝ) ^ d₁ = N₁ := by dsimp [N₁]; rw [hd₁]
          rw [h2d₁] at hagg_le
          refine hagg_le.trans ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hmr : (2 ^ (m - (r - 2)) : ℝ) ≤ N₁ :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hexp_cmp : (2 ^ (m - (r - 2)) : ℝ) / 8 ≤ 2 * (N₁ - 1) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hexp_cmp (sq_nonneg ε)
          dsimp [E]; linarith
        have hih := ih (j₀ + 2) (by omega) (by omega) P₁
        have hN_half : N₁ = 2 * (2 ^ (m - (j₀ + 2)) : ℝ) := by
          dsimp [N₁]; rw [show m - (j₀ + 1) = (m - (j₀ + 2)) + 1 by omega, pow_succ']
        have hih_eq : (2 : ℝ) ^ (r + 3 - (j₀ + 2)) *
            ((2 ^ (m - (j₀ + 2)) : ℝ) ^ (r + 2 - (j₀ + 2))) =
            2 * (N₁ ^ (r + 2 - (j₀ + 2))) := by
          rw [show r + 3 - (j₀ + 2) = (r + 2 - (j₀ + 2)) + 1 by omega, pow_succ', mul_assoc,
            ← mul_pow, ← hN_half]
        have hN₁_pow : N₁ ≤ N₁ ^ (r + 2 - (j₀ + 2)) := by
          simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N₁)
            (by omega : 1 ≤ r + 2 - (j₀ + 2))
        refine (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
          (add_le_add hagg_prob hih)).trans ?_
        rw [hih_eq]
        calc 2 * N₁ * Real.exp (-E) + 2 * N₁ ^ (r + 2 - (j₀ + 2)) * Real.exp (-E)
            = (2 * N₁ + 2 * N₁ ^ (r + 2 - (j₀ + 2))) * Real.exp (-E) := by ring
          _ ≤ (4 * N₁ ^ (r + 2 - (j₀ + 2))) * Real.exp (-E) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 4 * (N₁ ^ (r + 2 - (j₀ + 2))) * Real.exp (-E) := by ring
      have hcompl_eq : (goodEventOneDim m r M_iter (j₀ + 1) S')ᶜ = ⋃ B : kSubspaces d₀ 1,
          {y | rpaDecode (d₀ - 1) (r - (j₀ + 1)) 1 M_iter
            (subspaceProj B (iteratedProj S' y)) ≠ 0} := by
        ext y; simp [d₀]
      have h2d₀ : (2 ^ d₀ : ℝ) - 1 ≤ 2 * N₁ := by
        rw [hd₀, show m - j₀ = (m - (j₀ + 1)) + 1 by omega, pow_succ']; dsimp [N₁]; linarith
      have hcoeff : (8 : ℝ) ≤ (2 : ℝ) ^ (r + 3 - (j₀ + 1)) := by
        have h3 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        rw [h3]; exact pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ r + 3 - (j₀ + 1))
      rw [hcompl_eq]
      refine (measureReal_iUnion_oneSubspaces_le _ hchild).trans ?_
      calc ((2 ^ d₀ : ℝ) - 1) * (4 * N₁ ^ (r + 2 - (j₀ + 2)) * Real.exp (-E))
          ≤ (2 * N₁) * (4 * N₁ ^ (r + 2 - (j₀ + 2)) * Real.exp (-E)) :=
            mul_le_mul_of_nonneg_right h2d₀ (by positivity)
        _ = 8 * (N₁ ^ (r + 2 - (j₀ + 1))) * Real.exp (-E) := by
            rw [show r + 2 - (j₀ + 1) = (r + 2 - (j₀ + 2)) + 1 by omega, pow_succ']; ring
        _ ≤ (2 : ℝ) ^ (r + 3 - (j₀ + 1)) * (N₁ ^ (r + 2 - (j₀ + 1))) * Real.exp (-E) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (Real.exp_pos _).le
  have hcompl := hmain (r - 2 - j) j hj1 (by omega) S
  have hexp_eq : -(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8 = -E := by dsimp [E]; ring
  rw [hexp_eq]; linarith [bscMeasure_real_compl_oneDim m p (goodEventOneDim m r M_iter j S)]

/-- Root-children specialization of `thm_Gr` at level $j = 1$ for $3 \le r \le m$. -/
theorem eq_G1 {m r M_iter : ℕ} (hr : 3 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real (goodEventOneDim m r M_iter 1 .nil) ≥
      1 - 2 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
  have h1 := thm_Gr hrm hM le_rfl (by omega : 1 ≤ r - 2) .nil p hp hε0 hε1
  have hpow : (2 : ℝ) ^ (r + 3 - 1) * ((2 ^ (m - 1) : ℝ) ^ (r + 2 - 1)) =
      2 * ((2 ^ m : ℝ) ^ (r + 1)) := by
    rw [show r + 3 - 1 = (r + 1) + 1 by omega, show r + 2 - 1 = r + 1 by omega, pow_succ',
      mul_assoc, ← mul_pow, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rwa [hpow] at h1

/-! ### 2. Main one-dimensional RPA block-error bounds and logarithmic-order vanishing error -/

private lemma exp_arg_oneDim_eq {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (ε : ℝ) :
    -(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8 =
      -(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) * ε ^ 2 := by
  have hz : (2 ^ (m - (r - 2)) : ℝ) / 8 = (2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_natCast (2 : ℝ) (m - (r - 2)),
      ← zpow_natCast (2 : ℝ) m, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 1; omega
  linear_combination -ε ^ 2 * hz

/-- All-zeros decoding error upper bound for `rpaDecode` using one-dimensional subspaces when
$2 \le r \le m$, $1 \le M_{\mathrm{iter}}$, $p \in (0, 1 / 2)$, and
$0 < \varepsilon < \eta(p^{(r - 2)})$. -/
theorem thm_rpaerror_zero {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real {y | rpaDecode m r 1 M_iter y ≠ 0} ≤
      32 * ((2 ^ m : ℝ) ^ (r + 1)) *
        Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) * ε ^ 2) := by
  rw [← exp_arg_oneDim_eq hr hrm ε]
  rcases eq_or_lt_of_le hr with rfl | hr3
  · simp only [Nat.sub_self, pIter_zero] at hε1 ⊢
    rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.sub_zero]
    have hge := cor_agg_rpaDecode (m := m) (by omega) hM hp hε0 hε1
    have hcompl := bscMeasure_real_compl_oneDim m p {y | rpaDecode m 2 1 M_iter y = 0}
    change (bscMeasure m p).real {y | rpaDecode m 2 1 M_iter y = 0}ᶜ ≤ _
    rw [hcompl]
    linarith
  · have hr3' : 3 ≤ r := hr3
    have hsub : {y | rpaDecode m r 1 M_iter y ≠ 0} ⊆
        {y | aggStep y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) ≠ 0} ∪
          (goodEventOneDim m r M_iter 1 .nil)ᶜ := fun y hy ↦ by
      by_contra hgood
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
        mem_goodEventOneDim_iff, iteratedProj_nil] at hgood
      exact hy (rpaDecode_oneDim_eq_zero_of_aggStep hr3' hM hgood.1 hgood.2)
    have hε_half : ε < 1 / 2 - (p : ℝ) := by
      have hε_bar : ε < etaBar (pIter (p : ℝ) (r - 1)) := by
        rwa [etaBar_pIter_eq, ← show (r - 2) + 1 = r - 1 by omega, ← eta_pIter_eq]
      simpa using hε_bar.trans_le (etaBar_pIter_le_half_sub_pIter' hp.1.le hp.2.le (Nat.zero_le _))
    have hagg := measureReal_aggStep_zero_ne_zero_le (m := m) (by omega) hp.2 hε0 hε_half
    have h2m_ge8 : (8 : ℝ) ≤ (2 ^ m : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ m)
    have h2m_pow : (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) ^ (r + 1) := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 ^ m) (by omega : 1 ≤ r + 1)
    have hexp_le : Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) ≤
        Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
      refine Real.exp_le_exp.mpr ?_
      have hmr : (2 ^ (m - (r - 2)) : ℝ) ≤ (2 ^ m : ℝ) :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have hcmp : (2 ^ (m - (r - 2)) : ℝ) / 8 ≤ 2 * ((2 ^ m : ℝ) - 1) := by linarith
      linarith [mul_le_mul_of_nonneg_right hcmp (sq_nonneg ε)]
    have hagg_le : (bscMeasure m p).real
        {y | aggStep y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) ≠ 0} ≤
        2 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) :=
      hagg.trans (mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity))
    have hg1c : (bscMeasure m p).real (goodEventOneDim m r M_iter 1 .nil)ᶜ ≤
        2 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by
      linarith [eq_G1 hr3' hrm hM p hp hε0 hε1,
        bscMeasure_real_compl_oneDim m p (goodEventOneDim m r M_iter 1 .nil)]
    have hpow_nonneg : (0 : ℝ) ≤ (2 ^ m : ℝ) ^ (r + 1) := by positivity
    refine (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add hagg_le hg1c)).trans ?_
    calc 2 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) +
          2 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8)
        = 4 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) := by ring
      _ ≤ 32 * ((2 ^ m : ℝ) ^ (r + 1)) * Real.exp (-(2 ^ (m - (r - 2)) : ℝ) * ε ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Uniform-codeword block error probability upper bound for $\mathrm{RM}(m, r)$ under
one-dimensional RPA decoding ($2 \le r \le m$, $1 \le M_{\mathrm{iter}}$, $p \in (0, 1 / 2)$,
$0 < \varepsilon < \eta(p^{(r - 2)})$). -/
theorem thm_rpaerror {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    rpaCodeErrorProb m r 1 M_iter p ≤
      32 * ((2 ^ m : ℝ) ^ (r + 1)) *
        Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) * ε ^ 2) := by
  rw [rpaCodeErrorProb_eq_zero le_rfl (by omega) (one_dvd _) p, rpaErrorProb_def]
  simpa only [zero_add] using thm_rpaerror_zero hr hrm hM p hp hε0 hε1

private lemma eta_pIter_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) (j : ℕ) :
    0 < eta (pIter p j) := by
  rw [eta_pIter_eq]
  have h1 : 0 < 1 - 2 * p := by linarith [hp.2]
  positivity

private lemma eta_pIter_sq_eq {p : ℝ} {r : ℕ} (hr : 2 ≤ r) :
    (eta (pIter p (r - 2))) ^ 2 = (1 - 2 * p) ^ (2 ^ r) / 4 := by
  rw [eta_pIter_eq, show (r - 2) + 1 = r - 1 by omega, div_pow, ← pow_mul,
    show 2 ^ (r - 1) * 2 = 2 ^ r by rw [mul_comm, ← pow_succ', show (r - 1) + 1 = r by omega]]
  norm_num

/-- Closed-endpoint block error probability upper bound evaluated at
$\varepsilon = \eta(p^{(r - 2)})$ by continuity of the exponential upper bound. -/
theorem thm_rpaerror_closed {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) :
    rpaCodeErrorProb m r 1 M_iter p ≤
      32 * ((2 ^ m : ℝ) ^ (r + 1)) *
        Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) *
          (eta (pIter (p : ℝ) (r - 2))) ^ 2) := by
  let E := eta (pIter (p : ℝ) (r - 2))
  have hE : 0 < E := eta_pIter_pos hp (r - 2)
  let εSeq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * E
  let B : ℝ → ℝ := fun t ↦ 32 * ((2 ^ m : ℝ) ^ (r + 1)) *
    Real.exp (-(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) * t ^ 2)
  have hstep (n : ℕ) : rpaCodeErrorProb m r 1 M_iter p ≤ B (εSeq n) := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact thm_rpaerror hr hrm hM p hp (mul_pos (by linarith) hE)
      (by dsimp [εSeq]; nlinarith)
  have htend_ε : Tendsto εSeq atTop (nhds E) := by
    have h12 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine h0.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast; ring
    simpa [εSeq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h12).mul_const E
  have hcont : Continuous B := by
    dsimp [B]; fun_prop
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend_ε) (Eventually.of_forall hstep)

/-- Base-$2$ error exponent $\rho_m(r, \delta)$ bounding
$\log_2 P_{\mathrm{err}}(\mathrm{RM}(m, r))$ for $\delta \in (0, 1)$. -/
def rhoBound (p : ℝ) (m r : ℕ) (δ : ℝ) : ℝ :=
  (m : ℝ) * ((r : ℝ) + 1) -
    (δ * Real.logb 2 (Real.exp 1) / 8) * (2 ^ (m - r) : ℝ) * (1 - 2 * p) ^ (2 ^ r) + 5

/-- Definitional expansion of `rhoBound`. -/
theorem rhoBound_def (p : ℝ) (m r : ℕ) (δ : ℝ) :
    rhoBound p m r δ = (m : ℝ) * ((r : ℝ) + 1) -
      (δ * Real.logb 2 (Real.exp 1) / 8) * (2 ^ (m - r) : ℝ) * (1 - 2 * p) ^ (2 ^ r) + 5 := by
  rfl

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma exp_eq_two_rpow_mul_logb (x : ℝ) :
    Real.exp x = (2 : ℝ) ^ (x * Real.logb 2 (Real.exp 1)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos two_pos, logb_two_exp_one]
  congr 1; field_simp [hlog2]

/-- Base-$2$ exponential upper bound $P_{\mathrm{err}}(\mathrm{RM}(m, r)) \le 2^{\rho_m(r, \delta)}$
for $2 \le r \le m$, $1 \le M_{\mathrm{iter}}$, $p \in (0, 1 / 2)$, and $\delta \in (0, 1)$. -/
theorem rpaCodeErrorProb_le_two_rpow_rhoBound {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (hM : 1 ≤ M_iter) (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    rpaCodeErrorProb m r 1 M_iter p ≤ (2 : ℝ) ^ rhoBound (p : ℝ) m r δ := by
  let E := eta (pIter (p : ℝ) (r - 2))
  have hE : 0 < E := eta_pIter_pos hp (r - 2)
  let ε := Real.sqrt δ * E
  have hε0 : 0 < ε := mul_pos (Real.sqrt_pos.mpr hδ.1) hE
  have hε1 : ε < E := by
    have hsq1 : Real.sqrt δ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hδ.2])
    dsimp [ε]; nlinarith
  refine (thm_rpaerror hr hrm hM p hp hε0 hε1).trans_eq ?_
  have hε_sq : ε ^ 2 = δ * (1 - 2 * (p : ℝ)) ^ (2 ^ r) / 4 := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt hδ.1.le, eta_pIter_sq_eq hr, mul_div_assoc]
  have h2m_split : (2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) = (2 ^ (m - r) : ℝ) / 2 := by
    rw [show (2 ^ m : ℝ) = (2 ^ (m - r) : ℝ) * (2 ^ r : ℝ) by
        rw [← pow_add, Nat.sub_add_cancel hrm],
      ← zpow_natCast (2 : ℝ) r]
    calc (2 : ℝ) ^ (-((r : ℤ) + 1)) * ((2 ^ (m - r) : ℝ) * (2 : ℝ) ^ (r : ℤ))
        = (2 ^ (m - r) : ℝ) * ((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 : ℝ) ^ (r : ℤ)) := by ring
      _ = (2 ^ (m - r) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; congr 2; omega
      _ = (2 ^ (m - r) : ℝ) / 2 := by norm_num; ring
  have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
  have hpow_mr : ((2 ^ m : ℝ) ^ (r + 1)) = (2 : ℝ) ^ ((m : ℝ) * ((r : ℝ) + 1)) := by
    rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  rw [h32, hpow_mr, exp_eq_two_rpow_mul_logb, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
    rhoBound_def]
  congr 1
  have hexp_rew : -(2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ) * ε ^ 2 =
      -(((2 : ℝ) ^ (-((r : ℤ) + 1)) * (2 ^ m : ℝ)) * ε ^ 2) := by ring
  rw [hexp_rew, h2m_split, hε_sq]; ring

private lemma rpaCodeErrorProb_nonneg (m r k M_iter : ℕ) (p : unitInterval) :
    0 ≤ rpaCodeErrorProb m r k M_iter p := by
  rw [rpaCodeErrorProb_def]
  exact div_nonneg (finsum_nonneg fun c ↦ by rw [rpaErrorProb_def]; exact measureReal_nonneg)
    (Nat.cast_nonneg _)

/-- Vanishing RPA block error probability $\lim_{m \to \infty} P_{\mathrm{err}}(\mathrm{RM}(m, r_m))
= 0$ for any order sequence satisfying $2 \le r_m \le \log_2(\bar{c} m)$ eventually with
$0 < \bar{c} < c(p)$. -/
theorem cor_logr {M_iter : ℕ} (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {cBar : ℝ} (hc0 : 0 < cBar)
    (hc1 : cBar < cParam (p : ℝ)) {r : ℕ → ℕ} (hr2 : ∀ᶠ m in atTop, 2 ≤ r m)
    (hr_log : ∀ᶠ m in atTop, (r m : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ))) :
    Tendsto (fun m ↦ rpaCodeErrorProb m (r m) 1 M_iter p) atTop (nhds 0) := by
  let x := 1 - 2 * (p : ℝ)
  have hx0 : 0 < x := by dsimp [x]; linarith [hp.2]
  have hx1 : x < 1 := by dsimp [x]; linarith [hp.1]
  have hlog_inv : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hneg_log_pos : 0 < -Real.log x := by linarith [Real.log_neg hx0 hx1]
  have hc_ineq : cBar * (-Real.log x) < Real.log 2 := by
    rw [cParam_def, show 1 - 2 * (p : ℝ) = x from rfl, hlog_inv] at hc1
    exact (lt_div_iff₀ hneg_log_pos).mp hc1
  let θ := Real.log 2 - cBar * (-Real.log x)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let R := Real.exp θ
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr hθ
  let K := (1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) / 8
  have hK : 0 < K := by
    dsimp [K]; rw [logb_two_exp_one]; have := Real.log_pos one_lt_two; positivity
  have hev_m2 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  have hev_cm1 : ∀ᶠ m : ℕ in atTop, 1 ≤ cBar * (m : ℝ) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0
    exact ht.eventually (eventually_ge_atTop 1)
  have hev_m_pow2 : ∀ᶠ m : ℕ in atTop, cBar * (m : ℝ) < (2 : ℝ) ^ m := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [ht.eventually (gt_mem_nhds (div_pos one_pos hc0))] with m hm
    simp only [pow_one] at hm
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_lt_div_iff₀ h2m hc0] at hm; linarith
  have hev_R : ∀ᶠ m : ℕ in atTop, 4 * ((m : ℝ) ^ 3) < (K / cBar) * R ^ m := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 hR1
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < (K / cBar) / 4))] with m hm
    have hRm : (0 : ℝ) < R ^ m := pow_pos (Real.exp_pos θ) m
    rw [div_lt_iff₀ hRm] at hm; linarith
  have hbound : ∀ᶠ m in atTop, rpaCodeErrorProb m (r m) 1 M_iter p ≤ (1 / 2 : ℝ) ^ m := by
    filter_upwards [hr2, hr_log, hev_m2, hev_cm1, hev_m_pow2, hev_R] with
      m hrm2 hrm_log hm2 hcm1 hcm_pow2 hmR
    have hcm_pos : 0 < cBar * (m : ℝ) := by linarith
    have h2r_le : (2 : ℝ) ^ r m ≤ cBar * (m : ℝ) := by
      rw [← Real.rpow_natCast]
      exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr hrm_log).trans_eq
        (Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hcm_pos)
    have hrm_le_m : r m ≤ m := by
      by_contra hgt; push Not at hgt
      have hpow_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ r m := pow_le_pow_right₀ (by norm_num) hgt.le
      linarith
    have hRm_eq : R ^ m = (2 ^ m : ℝ) * x ^ (cBar * (m : ℝ)) := by
      dsimp [R, θ]
      rw [← Real.exp_nat_mul, show (m : ℝ) * (Real.log 2 - cBar * -Real.log x) =
        Real.log 2 * (m : ℝ) + Real.log x * (cBar * (m : ℝ)) by ring, Real.exp_add,
        ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast, ← Real.rpow_def_of_pos hx0]
    have hx_pow_ge : x ^ (cBar * (m : ℝ)) ≤ x ^ (2 ^ r m) := by
      rw [← Real.rpow_natCast x (2 ^ r m)]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le ?_
      push_cast; exact h2r_le
    have h2mr_ge : (2 ^ m : ℝ) / (cBar * (m : ℝ)) ≤ (2 ^ (m - r m) : ℝ) := by
      rw [div_le_iff₀ hcm_pos]
      calc (2 ^ m : ℝ) = (2 ^ (m - r m) : ℝ) * (2 : ℝ) ^ r m := by
            rw [← pow_add, Nat.sub_add_cancel hrm_le_m]
        _ ≤ (2 ^ (m - r m) : ℝ) * (cBar * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h2r_le (by positivity)
    have hneg_term : 4 * ((m : ℝ) ^ 2) ≤ K * (2 ^ (m - r m) : ℝ) * x ^ (2 ^ r m) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hprod : (K / cBar) * (R ^ m / (m : ℝ)) ≤
          K * (2 ^ (m - r m) : ℝ) * x ^ (2 ^ r m) := by
        calc (K / cBar) * (R ^ m / (m : ℝ))
            = K * ((2 ^ m : ℝ) / (cBar * (m : ℝ))) * x ^ (cBar * (m : ℝ)) := by
                rw [hRm_eq]; field_simp [hc0.ne', hm_pos.ne']
          _ ≤ K * (2 ^ (m - r m) : ℝ) * x ^ (2 ^ r m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2mr_ge hK.le) hx_pow_ge
                (Real.rpow_nonneg hx0.le _) (by positivity)
      have hdiv_m : 4 * ((m : ℝ) ^ 2) < (K / cBar) * (R ^ m / (m : ℝ)) := by
        rw [mul_div_assoc', lt_div_iff₀ hm_pos]
        linarith [show 4 * (m : ℝ) ^ 2 * (m : ℝ) = 4 * (m : ℝ) ^ 3 by ring]
      linarith
    have hpos_term : (m : ℝ) * ((r m : ℝ) + 1) + 5 ≤ 3 * ((m : ℝ) ^ 2) := by
      have hrm_cast : (r m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm_le_m
      have hm2_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    have hrho_le : rhoBound (p : ℝ) m (r m) (1 / 2) ≤ -(m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [rhoBound_def]; change (m : ℝ) * ((r m : ℝ) + 1) -
        K * (2 ^ (m - r m) : ℝ) * x ^ (2 ^ r m) + 5 ≤ -(m : ℝ)
      linarith
    refine (rpaCodeErrorProb_le_two_rpow_rhoBound (δ := 1 / 2) hrm2 hrm_le_m hM p hp
      ⟨by norm_num, by norm_num⟩).trans ?_
    refine ((Real.rpow_le_rpow_left_iff one_lt_two).mpr hrho_le).trans_eq ?_
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, ← inv_pow]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (Eventually.of_forall fun m ↦ rpaCodeErrorProb_nonneg m (r m) 1 M_iter p) hbound

/-- Natural-logarithm variant of `cor_logr`: vanishing RPA block error probability whenever
$2 \le r_m \le \ln(\bar{c} m)$ eventually with $0 < \bar{c} < c(p)$. -/
theorem cor_logr_natLog {M_iter : ℕ} (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {cBar : ℝ} (hc0 : 0 < cBar)
    (hc1 : cBar < cParam (p : ℝ)) {r : ℕ → ℕ} (hr2 : ∀ᶠ m in atTop, 2 ≤ r m)
    (hr_log : ∀ᶠ m in atTop, (r m : ℝ) ≤ Real.log (cBar * (m : ℝ))) :
    Tendsto (fun m ↦ rpaCodeErrorProb m (r m) 1 M_iter p) atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hev_cm1 : ∀ᶠ m : ℕ in atTop, 1 ≤ cBar * (m : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0).eventually
      (eventually_ge_atTop 1)
  have hr_log2 : ∀ᶠ m in atTop, (r m : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ)) := by
    filter_upwards [hr_log, hev_cm1] with m hrm hcm1
    have hlog_nonneg : 0 ≤ Real.log (cBar * (m : ℝ)) := Real.log_nonneg hcm1
    refine hrm.trans ?_
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    exact mul_le_of_le_one_right hlog_nonneg hlog2_le
  exact cor_logr hM p hp hc0 hc1 hr2 hr_log2

/-- Fixed-order specialization: for any fixed $r \ge 2$, $1 \le M_{\mathrm{iter}}$, and
$p \in (0, 1 / 2)$, the block error probability $P_{\mathrm{err}}(\mathrm{RM}(m, r))$ tends to $0$
as $m \to \infty$. -/
theorem tendsto_rpaCodeErrorProb_fixed_order {r M_iter : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) :
    Tendsto (fun m ↦ rpaCodeErrorProb m r 1 M_iter p) atTop (nhds 0) := by
  have hc_pos := cParam_pos hp
  let cBar := cParam (p : ℝ) / 2
  have hc0 : 0 < cBar := half_pos hc_pos
  have hc1 : cBar < cParam (p : ℝ) := half_lt_self hc_pos
  have hr_log : ∀ᶠ m : ℕ in atTop, (r : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ)) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0
    filter_upwards [ht.eventually (eventually_ge_atTop ((2 : ℝ) ^ r))] with m hm
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [← Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_natCast,
      Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) (h2r_pos.trans_le hm)]
    exact hm
  exact cor_logr hM p hp hc0 hc1 (Eventually.of_forall fun _ ↦ hr) hr_log

/-- Explicit diverging logarithmic-order sequence $r_m = \lfloor \log_2((c(p) / 2) m) \rfloor$
witnessing the hypothesis and conclusion of `cor_logr`. -/
theorem exists_growing_order_cor_logr {M_iter : ℕ} (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ᶠ m in atTop, 2 ≤ r m) ∧
      (∀ᶠ m in atTop, (r m : ℝ) ≤ Real.logb 2 ((cParam (p : ℝ) / 2) * (m : ℝ))) ∧
      Tendsto (fun m ↦ rpaCodeErrorProb m (r m) 1 M_iter p) atTop (nhds 0) := by
  have hc_pos := cParam_pos hp
  let cBar := cParam (p : ℝ) / 2
  have hc0 : 0 < cBar := half_pos hc_pos
  have hc1 : cBar < cParam (p : ℝ) := half_lt_self hc_pos
  let r : ℕ → ℕ := fun m ↦ Nat.floor (Real.logb 2 (cBar * (m : ℝ)))
  have hge_nat (N : ℕ) : ∀ᶠ m in atTop, N ≤ r m := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0
    filter_upwards [ht.eventually (eventually_ge_atTop ((2 : ℝ) ^ N))] with m hm
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hle : (N : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ)) := by
      rw [← Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_natCast,
        Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) (h2N_pos.trans_le hm)]
      exact hm
    exact Nat.le_floor hle
  have htend : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hge_nat N)
    exact ⟨M, hM⟩
  have hr2 : ∀ᶠ m in atTop, 2 ≤ r m := hge_nat 2
  have hr_log : ∀ᶠ m in atTop, (r m : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ)) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0
    filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with m hm
    exact Nat.floor_le (Real.logb_nonneg one_lt_two hm)
  exact ⟨r, htend, hr2, hr_log, cor_logr hM p hp hc0 hc1 hr2 hr_log⟩

/-- Code rate $R_m = \frac{1}{2^m} \sum_{i=0}^r \binom{m}{i}$ of the binary Reed–Muller code
$\mathrm{RM}(m, r)$. -/
def rmRate (m r : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ)) / (2 ^ m : ℝ)

/-- Definitional expansion of `rmRate`. -/
theorem rmRate_def (m r : ℕ) :
    rmRate m r = (∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ)) / (2 ^ m : ℝ) := by rfl

/-- Equality of `rmRate m r` with $\dim_{\mathbb{F}_2} \mathrm{RM}(m, r) / 2^m$. -/
theorem rmRate_eq_finrank_div (m r : ℕ) :
    rmRate m r = (Module.finrank (ZMod 2) (rmCode m r) : ℝ) / (2 ^ m : ℝ) := by
  rw [rmRate_def, finrank_rmCode, Nat.cast_sum]

private lemma choose_le_pow_self (m : ℕ) : ∀ i : ℕ, m.choose i ≤ m ^ i
  | 0 => by simp
  | i + 1 => by
    have hrec := Nat.choose_succ_right_eq m i
    have hle : m.choose i * (m - i) ≤ m ^ (i + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (choose_le_pow_self m i) (Nat.sub_le m i)
    have hmul : m.choose (i + 1) * (i + 1) ≤ m ^ (i + 1) * (i + 1) := by
      calc m.choose (i + 1) * (i + 1) = m.choose i * (m - i) := hrec
        _ ≤ m ^ (i + 1) := hle
        _ ≤ m ^ (i + 1) * (i + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos i)

private lemma log_nat_sq_le_sixteen_mul_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (Real.log (m : ℝ)) ^ 2 ≤ 16 * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let x := Real.sqrt (Real.sqrt (m : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hx4 : x ^ 4 = (m : ℝ) := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hlog_le : Real.log (m : ℝ) ≤ 4 * x := by
    rw [← hx4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  calc (Real.log (m : ℝ)) ^ 2 ≤ (4 * x) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_le 2
    _ = 16 * (x ^ 2) := by ring
    _ = 16 * Real.sqrt (m : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

private lemma rmRate_nonneg (m r : ℕ) : 0 ≤ rmRate m r := by
  rw [rmRate_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- Vanishing code rate $\lim_{m \to \infty} R_m = 0$ whenever $r_m \le \log_2(\bar{c} m)$
eventually for any $\bar{c} > 0$. -/
theorem tendsto_rmRate_zero {cBar : ℝ} (hc0 : 0 < cBar) {r : ℕ → ℕ}
    (hr_log : ∀ᶠ m in atTop, (r m : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ))) :
    Tendsto (fun m ↦ rmRate m (r m)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B := 128 / (Real.log 2) ^ 2
  have hB : 0 < B := by positivity
  have hev_m : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  have hev_exp : ∀ᶠ m : ℕ in atTop, Real.exp 1 ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.exp 1))
  have hev_c : ∀ᶠ m : ℕ in atTop, cBar ≤ (m : ℝ) ∧ 1 ≤ cBar * (m : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop cBar),
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0).eventually
        (eventually_ge_atTop 1)] with m hm1 hm2
    exact ⟨hm1, hm2⟩
  have hev_sqrt : ∀ᶠ m : ℕ in atTop, B ^ 2 ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (B ^ 2))
  let q := Real.exp (-(Real.log 2 / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : ∀ᶠ m in atTop, rmRate m (r m) ≤ q ^ m := by
    filter_upwards [hr_log, hev_m, hev_exp, hev_c, hev_sqrt] with
      m hrm_log hm2 hm_exp ⟨hc_le, hcm1⟩ hmB
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsum_le : (∑ i ∈ Finset.range (r m + 1), (m.choose i : ℝ)) ≤
        ((r m : ℝ) + 1) * ((m : ℝ) ^ (r m)) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (m : ℝ) ^ (r m)) fun i hi ↦ ?_).trans_eq ?_
      · have hi_le : i ≤ r m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact_mod_cast (choose_le_pow_self m i).trans
          (Nat.pow_le_pow_right (by omega : 0 < m) hi_le)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hrm_le_log : (r m : ℝ) ≤ 2 * Real.log (m : ℝ) / Real.log 2 := by
      refine hrm_log.trans ?_
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      have hprod : cBar * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact (Real.log_le_log (by linarith) hprod).trans_eq (by rw [Real.log_pow]; norm_num)
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (1 / B) * (m : ℝ) := by
      have hB_le : B ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hmB
      have hmul : B * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc B * Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg _)
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hB]; linarith
    have hlog_sq : (Real.log (m : ℝ)) ^ 2 ≤ ((Real.log 2) ^ 2 / 8) * (m : ℝ) := by
      calc (Real.log (m : ℝ)) ^ 2 ≤ 16 * Real.sqrt (m : ℝ) :=
            log_nat_sq_le_sixteen_mul_sqrt (by omega)
        _ ≤ 16 * ((1 / B) * (m : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
        _ = ((Real.log 2) ^ 2 / 8) * (m : ℝ) := by dsimp [B]; field_simp [hlog2.ne']; ring
    have h1_le_logm : 1 ≤ Real.log (m : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hm_exp
    have hexp_arg_le : (r m : ℝ) * (1 + Real.log (m : ℝ)) ≤ (Real.log 2 / 2) * (m : ℝ) := by
      calc (r m : ℝ) * (1 + Real.log (m : ℝ))
          ≤ (2 * Real.log (m : ℝ) / Real.log 2) * (2 * Real.log (m : ℝ)) :=
            mul_le_mul hrm_le_log (by linarith) (by positivity) (by positivity)
        _ = 4 * (Real.log (m : ℝ)) ^ 2 / Real.log 2 := by ring
        _ ≤ 4 * (((Real.log 2) ^ 2 / 8) * (m : ℝ)) / Real.log 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (by norm_num))
              hlog2.le
        _ = (Real.log 2 / 2) * (m : ℝ) := by field_simp [hlog2.ne']; ring
    have hnum_exp : ((r m : ℝ) + 1) * ((m : ℝ) ^ (r m)) ≤
        Real.exp ((Real.log 2 / 2) * (m : ℝ)) := by
      have hr1_exp : (r m : ℝ) + 1 ≤ Real.exp (r m : ℝ) := Real.add_one_le_exp (r m : ℝ)
      have hpow_exp : (m : ℝ) ^ (r m) = Real.exp ((r m : ℝ) * Real.log (m : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
      calc ((r m : ℝ) + 1) * ((m : ℝ) ^ (r m))
          ≤ Real.exp (r m : ℝ) * Real.exp ((r m : ℝ) * Real.log (m : ℝ)) :=
            mul_le_mul hr1_exp hpow_exp.le (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((r m : ℝ) * (1 + Real.log (m : ℝ))) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((Real.log 2 / 2) * (m : ℝ)) := Real.exp_le_exp.mpr hexp_arg_le
    have h2m_exp : (2 ^ m : ℝ) = Real.exp (Real.log 2 * (m : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    have hq_pow : Real.exp ((Real.log 2 / 2) * (m : ℝ)) / (2 ^ m : ℝ) = q ^ m := by
      rw [h2m_exp, ← Real.exp_sub, show (Real.log 2 / 2) * (m : ℝ) - Real.log 2 * (m : ℝ) =
        (m : ℝ) * (-(Real.log 2 / 2)) by ring, Real.exp_nat_mul]
    rw [rmRate_def, ← hq_pow]
    exact div_le_div_of_nonneg_right (hsum_le.trans hnum_exp) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    (Eventually.of_forall fun m ↦ rmRate_nonneg m (r m)) hbound

end Papers.arxiv_2412_08129

end
