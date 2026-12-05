module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Midpoint-Normalized BV Step Functions and Stieltjes Vector Measures

Midpoint-$BV$ normalization and piecewise-constant step-function profiles from Section 2 of
Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on general real normed spaces under standard Lean axioms.

## Main declarations

* `bvMidpoint`, `IsBVMidpointNormalized`, `heavisideMidpoint`,
  `isBVMidpointNormalized_heavisideMidpoint`, `eVariationOn_heavisideMidpoint_univ`,
  `boundedVariationOn_heavisideMidpoint`.
* `piecewiseStepSum`, `piecewiseFromLevels`, `rightLim_piecewiseStepSum`,
  `leftLim_piecewiseStepSum`, `isBVMidpointNormalized_piecewiseStepSum`,
  `eVariationOn_piecewiseStepSum_le`, `boundedVariationOn_piecewiseStepSum`,
  `vectorMeasure_piecewiseStepSum`.
* `piecewiseFromLevels_of_btwn`, `piecewiseFromLevels_of_lt_first`,
  `piecewiseFromLevels_of_gt_last`, `eVariationOn_piecewiseFromLevels`.
* `comp_piecewiseFromLevels_of_notMem_range`, `comp_piecewiseFromLevels_ae_eq`,
  `rightLim_comp_piecewiseFromLevels`, `leftLim_comp_piecewiseFromLevels`,
  `boundedVariationOn_comp_piecewiseFromLevels`, `vectorMeasure_comp_piecewiseFromLevels`.

## Source correspondence

* Midpoint-$BV$ normalization (`\eqref{bvm}`): `bvMidpoint`, `IsBVMidpointNormalized`,
  `heavisideMidpoint`, `isBVMidpointNormalized_heavisideMidpoint`,
  `isBVMidpointNormalized_piecewiseStepSum`.
* Piecewise-constant step profiles (`\eqref{pwc}`), total variation, and Dirac-sum Stieltjes
  measures: `piecewiseStepSum`, `piecewiseFromLevels`, `eVariationOn_piecewiseFromLevels`,
  `vectorMeasure_piecewiseStepSum`, `boundedVariationOn_comp_piecewiseFromLevels`,
  `vectorMeasure_comp_piecewiseFromLevels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

section MidpointBV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Midpoint average $\frac{1}{2}(g(x^+) + g(x^-))$ of the one-sided limits of $g$. -/
noncomputable def bvMidpoint (g : ℝ → E) (x : ℝ) : E :=
  (2 : ℝ)⁻¹ • (Function.rightLim g x + Function.leftLim g x)

/-- Definitional formula for `bvMidpoint`. -/
theorem bvMidpoint_def (g : ℝ → E) (x : ℝ) :
    bvMidpoint g x = (2 : ℝ)⁻¹ • (Function.rightLim g x + Function.leftLim g x) := by
  rw [bvMidpoint]

/-- Midpoint-normalization predicate $g(x) = \frac{1}{2}(g(x^+) + g(x^-))$ for all $x$. -/
@[expose]
def IsBVMidpointNormalized (g : ℝ → E) : Prop :=
  ∀ x : ℝ, g x = bvMidpoint g x

/-- Midpoint-normalized Heaviside step function $H(x)$ with $H(0) = 1/2$. -/
noncomputable def heavisideMidpoint (x : ℝ) : ℝ :=
  if x < 0 then 0 else if 0 < x then 1 else 2⁻¹

@[simp, grind =]
theorem heavisideMidpoint_of_neg {x : ℝ} (hx : x < 0) : heavisideMidpoint x = 0 := by
  simp [heavisideMidpoint, hx]

@[simp, grind =]
theorem heavisideMidpoint_zero : heavisideMidpoint 0 = 2⁻¹ := by
  simp [heavisideMidpoint]

@[simp, grind =]
theorem heavisideMidpoint_of_pos {x : ℝ} (hx : 0 < x) : heavisideMidpoint x = 1 := by
  simp [heavisideMidpoint, hx, not_lt.mpr hx.le]

/-- `heavisideMidpoint` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_heavisideMidpoint : Monotone heavisideMidpoint := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [hx, hy]
  · norm_num [heavisideMidpoint_of_neg hx, heavisideMidpoint_zero]
  · norm_num [heavisideMidpoint_of_neg hx, heavisideMidpoint_of_pos hy]
  · linarith
  · rfl
  · norm_num [heavisideMidpoint_zero, heavisideMidpoint_of_pos hy]
  · linarith
  · linarith
  · simp [hx, hy]

private lemma tendsto_heaviside_sub_right (c x : ℝ) :
    Tendsto (fun y ↦ heavisideMidpoint (y - c)) (𝓝[>] x) (𝓝 (if x < c then (0 : ℝ) else 1)) := by
  split_ifs with hxc
  · exact tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hxc) fun y hy ↦
        (heavisideMidpoint_of_neg (sub_neg.mpr hy.2)).symm
  · exact tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (heavisideMidpoint_of_pos (sub_pos.mpr (lt_of_le_of_lt (not_lt.mp hxc) hy))).symm

private lemma tendsto_heaviside_sub_left (c x : ℝ) :
    Tendsto (fun y ↦ heavisideMidpoint (y - c)) (𝓝[<] x) (𝓝 (if c < x then (1 : ℝ) else 0)) := by
  split_ifs with hcx
  · exact tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hcx) fun y hy ↦
        (heavisideMidpoint_of_pos (sub_pos.mpr hy.1)).symm
  · exact tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (heavisideMidpoint_of_neg (sub_neg.mpr (lt_of_lt_of_le hy (not_lt.mp hcx)))).symm

@[simp]
theorem rightLim_heavisideMidpoint (x₀ : ℝ) :
    Function.rightLim heavisideMidpoint x₀ = if x₀ < 0 then 0 else 1 :=
  rightLim_eq_of_tendsto (by simpa only [sub_zero] using tendsto_heaviside_sub_right 0 x₀)

@[simp]
theorem leftLim_heavisideMidpoint (x₀ : ℝ) :
    Function.leftLim heavisideMidpoint x₀ = if 0 < x₀ then 1 else 0 :=
  leftLim_eq_of_tendsto (by simpa only [sub_zero] using tendsto_heaviside_sub_left 0 x₀)

/-- `heavisideMidpoint` is midpoint-normalized at every point. -/
theorem isBVMidpointNormalized_heavisideMidpoint : IsBVMidpointNormalized heavisideMidpoint := by
  intro x
  rw [bvMidpoint_def, rightLim_heavisideMidpoint, leftLim_heavisideMidpoint]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, not_lt.mpr hx.le]
  · simp
  · simp only [heavisideMidpoint_of_pos hx, hx, not_lt.mpr hx.le, ↓reduceIte]; norm_num

/-- The total variation of `heavisideMidpoint` on $\mathbb{R}$ equals $1$. -/
@[simp]
theorem eVariationOn_heavisideMidpoint_univ : eVariationOn heavisideMidpoint Set.univ = 1 := by
  refine le_antisymm ?_ (by
    simpa [edist_dist] using
      eVariationOn.edist_le heavisideMidpoint (mem_univ (-1 : ℝ)) (mem_univ 1))
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [mem_univ, true_and, iSup_le_iff, Prod.forall]
  intro a b _
  rw [univ_inter, ← univ_inter (Icc a b),
    (monotone_heavisideMidpoint.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)]
  have h0 : 0 ≤ heavisideMidpoint a := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [ha]
    · norm_num [heavisideMidpoint_zero]
    · simp [ha]
  have h1 : heavisideMidpoint b ≤ 1 := by
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [hb]
    · norm_num [heavisideMidpoint_zero]
    · simp [hb]
  exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)

/-- `heavisideMidpoint` has bounded variation on $\mathbb{R}$. -/
theorem boundedVariationOn_heavisideMidpoint : BoundedVariationOn heavisideMidpoint Set.univ := by
  rw [BoundedVariationOn, eVariationOn_heavisideMidpoint_univ]; exact ENNReal.one_ne_top

private lemma eVariationOn_heaviside_sub (c : ℝ) :
    eVariationOn (fun x ↦ heavisideMidpoint (x - c)) Set.univ = 1 := by
  have himg : (fun x : ℝ ↦ x - c) '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y + c, mem_univ _, add_sub_cancel_right y c⟩⟩
  have h := eVariationOn.comp_eq_of_monotoneOn (t := Set.univ) heavisideMidpoint (fun x ↦ x - c)
    (fun _ _ _ _ h ↦ sub_le_sub_right h c)
  simpa [Function.comp_def, himg] using h

/-- Finite step sum $x \mapsto u_0 + \sum_{i=1}^m H(x - \xi_i)\, j_i$. -/
noncomputable def piecewiseStepSum {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E)
    (x : ℝ) : E :=
  u₀ + ∑ i : Fin m, heavisideMidpoint (x - ξ i) • jump i

/-- Definitional formula for `piecewiseStepSum`. -/
theorem piecewiseStepSum_def {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E) (x : ℝ) :
    piecewiseStepSum u₀ ξ jump x = u₀ + ∑ i : Fin m, heavisideMidpoint (x - ξ i) • jump i := by
  rw [piecewiseStepSum]

/-- Piecewise-constant step function from $m+1$ state levels and $m$ jump positions. -/
noncomputable def piecewiseFromLevels {m : ℕ} (uLevel : Fin (m + 1) → E) (ξ : Fin m → ℝ)
    (x : ℝ) : E :=
  piecewiseStepSum (uLevel 0) ξ (fun i ↦ uLevel i.succ - uLevel i.castSucc) x

/-- Definitional formula for `piecewiseFromLevels`. -/
theorem piecewiseFromLevels_def {m : ℕ} (uLevel : Fin (m + 1) → E) (ξ : Fin m → ℝ) (x : ℝ) :
    piecewiseFromLevels uLevel ξ x =
      uLevel 0 + ∑ i : Fin m, heavisideMidpoint (x - ξ i) •
        (uLevel i.succ - uLevel i.castSucc) := by
  rw [piecewiseFromLevels, piecewiseStepSum]

/-- Right limit of `piecewiseStepSum` at $x \in \mathbb{R}$. -/
theorem rightLim_piecewiseStepSum {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E) (x : ℝ) :
    Function.rightLim (piecewiseStepSum u₀ ξ jump) x =
      u₀ + ∑ i : Fin m, (if x < ξ i then (0 : ℝ) else 1) • jump i :=
  rightLim_eq_of_tendsto <| tendsto_const_nhds.add <|
    tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_heaviside_sub_right (ξ i) x).smul_const _

/-- Left limit of `piecewiseStepSum` at $x \in \mathbb{R}$. -/
theorem leftLim_piecewiseStepSum {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E) (x : ℝ) :
    Function.leftLim (piecewiseStepSum u₀ ξ jump) x =
      u₀ + ∑ i : Fin m, (if ξ i < x then (1 : ℝ) else 0) • jump i :=
  leftLim_eq_of_tendsto <| tendsto_const_nhds.add <|
    tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_heaviside_sub_left (ξ i) x).smul_const _

/-- Every `piecewiseStepSum` is midpoint-normalized. -/
theorem isBVMidpointNormalized_piecewiseStepSum {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ)
    (jump : Fin m → E) : IsBVMidpointNormalized (piecewiseStepSum u₀ ξ jump) := by
  intro x
  rw [bvMidpoint_def, rightLim_piecewiseStepSum, leftLim_piecewiseStepSum, piecewiseStepSum_def]
  have hsum : (∑ i : Fin m, (if x < ξ i then (0 : ℝ) else 1) • jump i) +
      (∑ i : Fin m, (if ξ i < x then (1 : ℝ) else 0) • jump i) =
      ∑ i : Fin m, ((2 : ℝ) * heavisideMidpoint (x - ξ i)) • jump i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]; congr 1
    rcases lt_trichotomy x (ξ i) with h | rfl | h
    · simp [h, not_lt.mpr h.le, sub_neg.mpr h]
    · simp
    · simp only [h, not_lt.mpr h.le, heavisideMidpoint_of_pos (sub_pos.mpr h), ↓reduceIte]
      norm_num
  rw [show (u₀ + ∑ i : Fin m, (if x < ξ i then (0 : ℝ) else 1) • jump i) +
      (u₀ + ∑ i : Fin m, (if ξ i < x then (1 : ℝ) else 0) • jump i) =
      (2 : ℝ) • u₀ + ∑ i : Fin m, ((2 : ℝ) * heavisideMidpoint (x - ξ i)) • jump i by
        rw [two_smul, ← hsum]; abel,
    smul_add, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0), Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Total-variation upper bound for `piecewiseStepSum`. -/
theorem eVariationOn_piecewiseStepSum_le {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E) :
    eVariationOn (piecewiseStepSum u₀ ξ jump) Set.univ ≤ ∑ i : Fin m, ‖jump i‖ₑ := by
  have hconst : eVariationOn (fun _ : ℝ ↦ u₀) Set.univ = 0 :=
    eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  have hsum : ∀ s : Finset (Fin m),
      eVariationOn (fun x ↦ ∑ i ∈ s, heavisideMidpoint (x - ξ i) • jump i) Set.univ ≤
        ∑ i ∈ s, ‖jump i‖ₑ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact (eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)).le
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hlip : LipschitzWith ‖jump a‖₊ (fun r : ℝ ↦ r • jump a) :=
        LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm,
            coe_nnNorm]
      have hterm : eVariationOn (fun x ↦ heavisideMidpoint (x - ξ a) • jump a) Set.univ ≤
          ‖jump a‖ₑ := by
        have hc := hlip.lipschitzOnWith.comp_eVariationOn_le
          (g := fun x ↦ heavisideMidpoint (x - ξ a)) (s := Set.univ) (mapsTo_univ _ _)
        simpa [Function.comp_def, eVariationOn_heaviside_sub, eNorm_eq_nnNorm] using hc
      exact eVariationOn.add_le.trans (add_le_add hterm ih)
  exact eVariationOn.add_le.trans (by rw [hconst, zero_add]; exact hsum Finset.univ)

/-- Every `piecewiseStepSum` has bounded variation on $\mathbb{R}$. -/
theorem boundedVariationOn_piecewiseStepSum {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ) (jump : Fin m → E) :
    BoundedVariationOn (piecewiseStepSum u₀ ξ jump) Set.univ :=
  ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
    (eVariationOn_piecewiseStepSum_le u₀ ξ jump)

private lemma vectorMeasure_sum_apply {X F : Type*} [MeasurableSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {ι : Type*} (s : Finset ι)
    (μ : ι → VectorMeasure X F) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The Stieltjes vector measure of `piecewiseStepSum` is $\sum_i \delta_{\xi_i} \otimes j_i$. -/
theorem vectorMeasure_piecewiseStepSum [CompleteSpace E] {m : ℕ} (u₀ : E) (ξ : Fin m → ℝ)
    (jump : Fin m → E) :
    (boundedVariationOn_piecewiseStepSum u₀ ξ jump).vectorMeasure =
      ∑ i : Fin m, VectorMeasure.dirac (ξ i) (jump i) := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [BoundedVariationOn.vectorMeasure_Icc _ hab, rightLim_piecewiseStepSum,
    leftLim_piecewiseStepSum, vectorMeasure_sum_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ξ i ∈ Icc a b
  · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Icc hi]
    simp [not_lt.mpr hi.2, not_lt.mpr hi.1]
  · rw [VectorMeasure.dirac_apply_of_notMem hi]
    rcases not_and_or.mp hi with h | h
    · have ha : ξ i < a := not_le.mp h
      simp [ha, not_lt.mpr (ha.le.trans hab)]
    · have hb : b < ξ i := not_le.mp h
      simp [hb, not_lt.mpr (hab.trans hb.le)]

private lemma sum_sub_telescoping {m : ℕ} (uLevel : Fin (m + 1) → E) (k : Fin (m + 1)) :
    uLevel 0 + ∑ i : Fin m, (if i.val < k.val then (1 : ℝ) else 0) •
      (uLevel i.succ - uLevel i.castSucc) = uLevel k := by
  have hsum : ∀ n (hn : n ≤ m),
      uLevel 0 + ∑ i : Fin m, (if i.val < n then (1 : ℝ) else 0) •
        (uLevel i.succ - uLevel i.castSucc) = uLevel ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      let j₀ : Fin m := ⟨n, hn⟩
      have h1 := (Finset.add_sum_erase (s := Finset.univ)
        (f := fun i : Fin m ↦ (if i.val < n + 1 then (1 : ℝ) else 0) •
          (uLevel i.succ - uLevel i.castSucc)) (Finset.mem_univ j₀)).symm
      have h2 := (Finset.add_sum_erase (s := Finset.univ)
        (f := fun i : Fin m ↦ (if i.val < n then (1 : ℝ) else 0) •
          (uLevel i.succ - uLevel i.castSucc)) (Finset.mem_univ j₀)).symm
      have hrest : ∑ i ∈ Finset.univ.erase j₀,
          (if i.val < n + 1 then (1 : ℝ) else 0) • (uLevel i.succ - uLevel i.castSucc) =
          ∑ i ∈ Finset.univ.erase j₀,
            (if i.val < n then (1 : ℝ) else 0) • (uLevel i.succ - uLevel i.castSucc) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i.val ≠ n := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [show i.val < n + 1 ↔ i.val < n by omega]
      rw [h1, hrest, show (if j₀.val < n + 1 then (1 : ℝ) else 0) •
          (uLevel j₀.succ - uLevel j₀.castSucc) = uLevel j₀.succ - uLevel j₀.castSucc by simp [j₀]]
      have h3 : (∑ i ∈ Finset.univ.erase j₀, (if i.val < n then (1 : ℝ) else 0) •
          (uLevel i.succ - uLevel i.castSucc)) =
          ∑ i : Fin m, (if i.val < n then (1 : ℝ) else 0) •
            (uLevel i.succ - uLevel i.castSucc) := by rw [h2]; simp [j₀]
      rw [h3, add_comm (uLevel j₀.succ - uLevel j₀.castSucc), ← add_assoc,
        ih (Nat.le_of_succ_le hn)]
      change uLevel j₀.castSucc + (uLevel j₀.succ - uLevel j₀.castSucc) = _
      rw [add_sub_cancel]; rfl
  simpa using hsum k.val (Nat.le_of_lt_succ k.isLt)

/-- Evaluation of `piecewiseFromLevels` strictly between consecutive jumps. -/
theorem piecewiseFromLevels_of_btwn {m : ℕ} (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    {k : Fin (m + 1)} {x : ℝ} (hlo : ∀ i : Fin m, i.val < k.val → ξ i < x)
    (hhi : ∀ i : Fin m, k.val ≤ i.val → x < ξ i) :
    piecewiseFromLevels uLevel ξ x = uLevel k := by
  rw [piecewiseFromLevels_def]
  have hcongr : ∑ i : Fin m, heavisideMidpoint (x - ξ i) • (uLevel i.succ - uLevel i.castSucc) =
      ∑ i : Fin m, (if i.val < k.val then (1 : ℝ) else 0) •
        (uLevel i.succ - uLevel i.castSucc) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hik : i.val < k.val
      · simp [hik, heavisideMidpoint_of_pos (sub_pos.mpr (hlo i hik))]
      · simp [hik, heavisideMidpoint_of_neg (sub_neg.mpr (hhi i (not_lt.mp hik)))]
  rw [hcongr, sum_sub_telescoping]

/-- Evaluation of `piecewiseFromLevels` strictly to the left of all jumps. -/
theorem piecewiseFromLevels_of_lt_first {m : ℕ} (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    {x : ℝ} (hx : ∀ i : Fin m, x < ξ i) : piecewiseFromLevels uLevel ξ x = uLevel 0 :=
  piecewiseFromLevels_of_btwn uLevel (k := 0) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (fun i _ ↦ hx i)

/-- Evaluation of `piecewiseFromLevels` strictly to the right of all jumps. -/
theorem piecewiseFromLevels_of_gt_last {m : ℕ} (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    {x : ℝ} (hx : ∀ i : Fin m, ξ i < x) : piecewiseFromLevels uLevel ξ x = uLevel (Fin.last m) :=
  piecewiseFromLevels_of_btwn uLevel (k := Fin.last m) (fun i _ ↦ hx i)
    (fun i hi ↦ absurd hi (not_le.mpr i.isLt))

/-- Exact total variation of `piecewiseFromLevels` when jump positions are strictly increasing. -/
theorem eVariationOn_piecewiseFromLevels {m : ℕ} (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    (hξ : StrictMono ξ) :
    eVariationOn (piecewiseFromLevels uLevel ξ) Set.univ =
      ∑ i : Fin m, ‖uLevel i.succ - uLevel i.castSucc‖ₑ := by
  refine le_antisymm (eVariationOn_piecewiseStepSum_le _ _ _) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let pts : Fin (m + 1) → ℝ := fun k ↦
    if hk0 : k.val = 0 then ξ ⟨0, hm⟩ - 1
    else if hkm : k.val = m then ξ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + 1
    else (ξ ⟨k.val - 1, by omega⟩ + ξ ⟨k.val, by omega⟩) / 2
  have hpts_btwn : ∀ k : Fin (m + 1),
      (∀ i : Fin m, i.val < k.val → ξ i < pts k) ∧
      (∀ i : Fin m, k.val ≤ i.val → pts k < ξ i) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · refine ⟨fun i hi ↦ by omega, fun i _ ↦ ?_⟩
      simp only [pts, hk0, ↓reduceDIte]
      have h0 : (⟨0, hm⟩ : Fin m) ≤ i := Nat.zero_le _
      linarith [hξ.monotone h0]
    · by_cases hkm : k.val = m
      · refine ⟨fun i _ ↦ ?_, fun i hi ↦ by omega⟩
        simp only [pts, hkm, hm.ne', ↓reduceDIte]
        have hm1 : i ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by rw [Fin.le_def]; dsimp; omega
        linarith [hξ.monotone hm1]
      · have hlt : ξ ⟨k.val - 1, by omega⟩ < ξ ⟨k.val, by omega⟩ :=
          hξ (by rw [Fin.lt_def]; dsimp; omega)
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [pts, hk0, hkm, ↓reduceDIte]
          have h1 : i ≤ ⟨k.val - 1, by omega⟩ := by rw [Fin.le_def]; dsimp; omega
          linarith [hξ.monotone h1]
        · simp only [pts, hk0, hkm, ↓reduceDIte]
          have h2 : ⟨k.val, by omega⟩ ≤ i := hi
          linarith [hξ.monotone h2]
  have hpts_val : ∀ k : Fin (m + 1), piecewiseFromLevels uLevel ξ (pts k) = uLevel k := fun k ↦
    piecewiseFromLevels_of_btwn uLevel (hpts_btwn k).1 (hpts_btwn k).2
  have hpts_mono : Monotone pts := fun a b hab ↦ by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · linarith [(hpts_btwn a).2 ⟨a.val, by omega⟩ le_rfl, (hpts_btwn b).1 ⟨a.val, by omega⟩ hlt]
  let u : ℕ → ℝ := fun n ↦ if hn : n < m + 1 then pts ⟨n, hn⟩ else pts (Fin.last m)
  have hu_mono : Monotone u := fun a b hab ↦ by
    by_cases ha : a < m + 1 <;> by_cases hb : b < m + 1
    · simp only [u, ha, hb, ↓reduceDIte]; exact hpts_mono hab
    · simp only [u, ha, hb, ↓reduceDIte]; exact hpts_mono (Nat.le_of_lt_succ ha)
    · omega
    · simp only [u, ha, hb, ↓reduceDIte, le_rfl]
  have hle := eVariationOn.sum_le (f := piecewiseFromLevels uLevel ξ) (s := Set.univ)
    (n := m) hu_mono (fun _ ↦ mem_univ _)
  have hsum_eq : ∑ i ∈ Finset.range m,
      edist (piecewiseFromLevels uLevel ξ (u (i + 1))) (piecewiseFromLevels uLevel ξ (u i)) =
      ∑ i : Fin m, ‖uLevel i.succ - uLevel i.castSucc‖ₑ := by
    have hfin : ∑ i : Fin m, ‖uLevel i.succ - uLevel i.castSucc‖ₑ =
        ∑ k ∈ Finset.range m, if hk : k < m then
          ‖uLevel ⟨k + 1, Nat.succ_lt_succ hk⟩ - uLevel ⟨k, Nat.lt_succ_of_lt hk⟩‖ₑ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.isLt, ↓reduceDIte]; rfl
    rw [hfin]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    simp only [u, Nat.succ_lt_succ him, Nat.lt_succ_of_lt him, him, ↓reduceDIte, hpts_val,
      eDist_eq_eNorm_sub]
  exact hsum_eq ▸ hle

/-- Off `Set.range ξ`, any map $F : E \to F'$ commutes pointwise with `piecewiseFromLevels`
when `StrictMono ξ`. -/
theorem comp_piecewiseFromLevels_of_notMem_range {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    (hξ : StrictMono ξ) {x : ℝ} (hx : x ∉ Set.range ξ) :
    F (piecewiseFromLevels uLevel ξ x) = piecewiseFromLevels (F ∘ uLevel) ξ x := by
  classical
  let s := Finset.univ.filter fun i : Fin m ↦ ξ i < x
  let k : Fin (m + 1) := ⟨s.card, Nat.lt_succ_of_le ((Finset.card_le_univ s).trans (by simp))⟩
  have hcard_lt : ∀ n ≤ m, (Finset.univ.filter fun j : Fin m ↦ j.val < n).card = n := fun n hn ↦ by
    have heq : (Finset.univ.filter fun j : Fin m ↦ j.val < n) = (Finset.range n).attach.image
        fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hn⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ ↦ hja ▸ ha⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)]; simp
  have hlo : ∀ i : Fin m, i.val < k.val → ξ i < x := fun i hi ↦ by
    by_contra hnot
    have hsub : s ⊆ Finset.univ.filter fun j : Fin m ↦ j.val < i.val := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        hξ.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans_le (not_lt.mp hnot))⟩
    have hc : s.card ≤ i.val := (Finset.card_le_card hsub).trans (hcard_lt i.val i.isLt.le).le
    change i.val < s.card at hi; omega
  have hhi : ∀ i : Fin m, k.val ≤ i.val → x < ξ i := fun i hi ↦ by
    by_contra hnot
    have hlt : ξ i < x := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hx ⟨i, h⟩
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val < i.val + 1) ⊆ s := fun j hj ↦ by
      have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hξ.monotone hji).trans_lt hlt⟩
    have hc : i.val + 1 ≤ s.card := (hcard_lt (i.val + 1) i.isLt) ▸ Finset.card_le_card hsub
    change s.card ≤ i.val at hi; omega
  rw [piecewiseFromLevels_of_btwn uLevel hlo hhi,
    piecewiseFromLevels_of_btwn (F ∘ uLevel) hlo hhi, Function.comp_apply]

/-- Almost everywhere on $\mathbb{R}$, any map commutes with `piecewiseFromLevels`. -/
theorem comp_piecewiseFromLevels_ae_eq {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ} (hξ : StrictMono ξ) :
    (fun x ↦ F (piecewiseFromLevels uLevel ξ x)) =ᵐ[volume]
      piecewiseFromLevels (F ∘ uLevel) ξ := by
  filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range ξ).measure_zero volume)] with x hx
  exact comp_piecewiseFromLevels_of_notMem_range F uLevel hξ hx

/-- Right limit of $F \circ \mathrm{piecewiseFromLevels}(u, \xi)$ equals that of
$\mathrm{piecewiseFromLevels}(F \circ u, \xi)$ at every $x \in \mathbb{R}$. -/
theorem rightLim_comp_piecewiseFromLevels {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ} (hξ : StrictMono ξ) (x : ℝ) :
    Function.rightLim (F ∘ piecewiseFromLevels uLevel ξ) x =
      Function.rightLim (piecewiseFromLevels (F ∘ uLevel) ξ) x := by
  have hev : ∀ᶠ y in 𝓝[>] x, y ∉ Set.range ξ := by
    have hcl : IsClosed (Set.range ξ \ {x}) := ((Set.finite_range ξ).sdiff).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl),
      self_mem_nhdsWithin] with y hy hxy hmem
    exact hy ⟨hmem, ne_of_gt hxy⟩
  have hdef : piecewiseFromLevels (F ∘ uLevel) ξ =
      piecewiseStepSum ((F ∘ uLevel) 0) ξ (fun i ↦ (F ∘ uLevel) i.succ - (F ∘ uLevel) i.castSucc) :=
    rfl
  have htend : Tendsto (piecewiseFromLevels (F ∘ uLevel) ξ) (𝓝[>] x)
      (𝓝 (Function.rightLim (piecewiseFromLevels (F ∘ uLevel) ξ) x)) := by
    rw [hdef, rightLim_piecewiseStepSum]
    exact tendsto_const_nhds.add <| tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_heaviside_sub_right (ξ i) x).smul_const _
  exact rightLim_eq_of_tendsto <| htend.congr' <|
    hev.mono fun y hy ↦ (comp_piecewiseFromLevels_of_notMem_range F uLevel hξ hy).symm

/-- Left limit of $F \circ \mathrm{piecewiseFromLevels}(u, \xi)$ equals that of
$\mathrm{piecewiseFromLevels}(F \circ u, \xi)$ at every $x \in \mathbb{R}$. -/
theorem leftLim_comp_piecewiseFromLevels {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ} (hξ : StrictMono ξ) (x : ℝ) :
    Function.leftLim (F ∘ piecewiseFromLevels uLevel ξ) x =
      Function.leftLim (piecewiseFromLevels (F ∘ uLevel) ξ) x := by
  have hev : ∀ᶠ y in 𝓝[<] x, y ∉ Set.range ξ := by
    have hcl : IsClosed (Set.range ξ \ {x}) := ((Set.finite_range ξ).sdiff).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl),
      self_mem_nhdsWithin] with y hy hxy hmem
    exact hy ⟨hmem, ne_of_lt hxy⟩
  have hdef : piecewiseFromLevels (F ∘ uLevel) ξ =
      piecewiseStepSum ((F ∘ uLevel) 0) ξ (fun i ↦ (F ∘ uLevel) i.succ - (F ∘ uLevel) i.castSucc) :=
    rfl
  have htend : Tendsto (piecewiseFromLevels (F ∘ uLevel) ξ) (𝓝[<] x)
      (𝓝 (Function.leftLim (piecewiseFromLevels (F ∘ uLevel) ξ) x)) := by
    rw [hdef, leftLim_piecewiseStepSum]
    exact tendsto_const_nhds.add <| tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_heaviside_sub_left (ξ i) x).smul_const _
  exact leftLim_eq_of_tendsto <| htend.congr' <|
    hev.mono fun y hy ↦ (comp_piecewiseFromLevels_of_notMem_range F uLevel hξ hy).symm

/-- Composition $F \circ \mathrm{piecewiseFromLevels}(u, \xi)$ has bounded variation. -/
theorem boundedVariationOn_comp_piecewiseFromLevels {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E) {ξ : Fin m → ℝ}
    (hξ : StrictMono ξ) :
    BoundedVariationOn (F ∘ piecewiseFromLevels uLevel ξ) Set.univ := by
  let g := piecewiseFromLevels (F ∘ uLevel) ξ
  let h := F ∘ piecewiseFromLevels uLevel ξ - g
  have hsupp : ∀ x, x ∉ Set.range ξ → h x = 0 := fun x hx ↦ by
    simp [h, g, comp_piecewiseFromLevels_of_notMem_range F uLevel hξ hx]
  have hbv_h : BoundedVariationOn h Set.univ := by
    have hle : eVariationOn h Set.univ ≤ 2 * ∑ j : Fin m, ‖h (ξ j)‖ₑ := by
      rw [eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
      have hbd : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ n) →
          ∑ k ∈ s, ‖h (u k)‖ₑ ≤ ∑ j : Fin m, ‖h (ξ j)‖ₑ := fun s hs ↦ by
        classical
        let s' := s.filter fun k ↦ u k ∈ Set.range ξ
        have hf : ∑ k ∈ s, ‖h (u k)‖ₑ = ∑ k ∈ s', ‖h (u k)‖ₑ := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : u k ∈ Set.range ξ <;> simp [hk, hsupp _]
        rw [hf, ← Finset.sum_image (f := fun y ↦ ‖h y‖ₑ)
          (hu_mono.injOn.mono fun k hk ↦ hs k (Finset.mem_filter.mp hk).1)]
        refine (Finset.sum_le_sum_of_subset fun y hy ↦ ?_).trans
          (Finset.sum_image (f := fun y ↦ ‖h y‖ₑ) fun _ _ _ _ h ↦ hξ.injective h).le
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have h1 : ∑ k ∈ Finset.range n, ‖h (u (k + 1))‖ₑ ≤ ∑ j : Fin m, ‖h (ξ j)‖ₑ := by
        rw [← Finset.sum_image (f := fun k ↦ ‖h (u k)‖ₑ) fun _ _ _ _ h ↦ Nat.succ.inj h]
        exact hbd _ fun k hk ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have h2 := hbd (Finset.range n) fun k hk ↦ (Finset.mem_range.mp hk).le
      calc ∑ k ∈ Finset.range n, edist (h (u (k + 1))) (h (u k))
        _ ≤ (∑ k ∈ Finset.range n, ‖h (u (k + 1))‖ₑ) + ∑ k ∈ Finset.range n, ‖h (u k)‖ₑ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k _ ↦ by rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
        _ ≤ (∑ j : Fin m, ‖h (ξ j)‖ₑ) + ∑ j : Fin m, ‖h (ξ j)‖ₑ := add_le_add h1 h2
        _ = 2 * ∑ j : Fin m, ‖h (ξ j)‖ₑ := (two_mul _).symm
    exact ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)).ne hle
  exact (show F ∘ piecewiseFromLevels uLevel ξ = h + g by ext x; simp [h]) ▸
    hbv_h.add (boundedVariationOn_piecewiseStepSum _ _ _)

/-- Stieltjes vector measure of $F \circ \mathrm{piecewiseFromLevels}(u, \xi)$ is the Dirac sum
$\sum_i \delta_{\xi_i} \otimes (F(u_{i+1}) - F(u_i))$. -/
theorem vectorMeasure_comp_piecewiseFromLevels {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] {m : ℕ} (F : E → F') (uLevel : Fin (m + 1) → E)
    {ξ : Fin m → ℝ} (hξ : StrictMono ξ) :
    (boundedVariationOn_comp_piecewiseFromLevels F uLevel hξ).vectorMeasure =
      ∑ i : Fin m, VectorMeasure.dirac (ξ i) (F (uLevel i.succ) - F (uLevel i.castSucc)) := by
  have heq : (boundedVariationOn_comp_piecewiseFromLevels F uLevel hξ).vectorMeasure =
      (boundedVariationOn_piecewiseStepSum (F (uLevel 0)) ξ
        (fun i ↦ F (uLevel i.succ) - F (uLevel i.castSucc))).vectorMeasure :=
    VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ by
      rw [BoundedVariationOn.vectorMeasure_Icc _ hab, BoundedVariationOn.vectorMeasure_Icc _ hab,
        rightLim_comp_piecewiseFromLevels F uLevel hξ b,
        leftLim_comp_piecewiseFromLevels F uLevel hξ a]; rfl
  exact heq.trans (vectorMeasure_piecewiseStepSum _ _ _)

end MidpointBV

end Papers.arxiv_2411_09086
