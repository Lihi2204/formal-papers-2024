module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2405_11195.ClosedForm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Continuity, $C^1$ Regularity, and Single-Class / KL Specializations of Target Distance

Single-class target distances ($W = \emptyset$ or $U = \emptyset$), KL-divergence specialization,
boundary agreement identities across Boundaries 1–4, closed-cover continuity, explicit coordinate
partial derivatives, global $C^1$ differentiability on $\mathbb{R}^\iota$, and open
positive-simplex $C^1$ differentiability (specializing to KL divergence) for `closedForm2D` and
`closedFormDist`.

## Main declarations

- `Papers.arxiv_2405_11195.targetDistance_desirableClassTarget`,
  `Papers.arxiv_2405_11195.realTargetDistance_desirableClassTarget`,
  `Papers.arxiv_2405_11195.targetDistance_undesirableClassTarget`,
  `Papers.arxiv_2405_11195.realTargetDistance_undesirableClassTarget`: closed-form target
  distances for single desirable-class and single undesirable-class target sets.
- `Papers.arxiv_2405_11195.targetDistance_kl_eq_sInf_klDiv`,
  `Papers.arxiv_2405_11195.targetDistance_kl_eq_ofReal_closedFormDist`,
  `Papers.arxiv_2405_11195.realTargetDistance_kl_eq_closedFormDist`: specialization of
  `targetDistance` and `realTargetDistance` to Kullback–Leibler divergence `t ↦ t * Real.log t`.
- `Papers.arxiv_2405_11195.closedForm2D_boundary1`,
  `Papers.arxiv_2405_11195.closedForm2D_boundary2`,
  `Papers.arxiv_2405_11195.closedForm2D_boundary3`,
  `Papers.arxiv_2405_11195.closedForm2D_boundary4`,
  `Papers.arxiv_2405_11195.closedForm2D_corner`: boundary agreement of `closedForm2D`.
- `Papers.arxiv_2405_11195.continuous_closedForm2D`,
  `Papers.arxiv_2405_11195.continuousOn_closedForm2D_simplex`,
  `Papers.arxiv_2405_11195.continuous_closedFormDist`,
  `Papers.arxiv_2405_11195.continuous_closedFormDist_stdSimplex`,
  `Papers.arxiv_2405_11195.continuousOn_closedFormDist_simplex`,
  `Papers.arxiv_2405_11195.continuous_closedFormDist_kl`: continuity on $\mathbb{R} \times
  \mathbb{R}$, on the probability simplex, and for KL divergence.
- `Papers.arxiv_2405_11195.closedForm2DPartialW`,
  `Papers.arxiv_2405_11195.closedForm2DPartialU`, `Papers.arxiv_2405_11195.posMass2D`,
  `Papers.arxiv_2405_11195.closedForm2DPartialW_boundary1`,
  `Papers.arxiv_2405_11195.closedForm2DPartialW_boundary3`,
  `Papers.arxiv_2405_11195.closedForm2DPartialW_boundary4`,
  `Papers.arxiv_2405_11195.closedForm2DPartialW_corner`,
  `Papers.arxiv_2405_11195.closedForm2DPartialU_boundary2`,
  `Papers.arxiv_2405_11195.closedForm2DPartialU_boundary3`,
  `Papers.arxiv_2405_11195.closedForm2DPartialU_boundary4`,
  `Papers.arxiv_2405_11195.closedForm2DPartialU_corner`: explicit partial derivatives from
  Eqs. (21)–(22), boundary agreement, and open positive-mass locus.
- `Papers.arxiv_2405_11195.hasFDerivAt_closedForm2D`,
  `Papers.arxiv_2405_11195.contDiff_closedForm2D`,
  `Papers.arxiv_2405_11195.hasFDerivAt_closedFormDist`,
  `Papers.arxiv_2405_11195.contDiff_closedFormDist`,
  `Papers.arxiv_2405_11195.hasDerivAt_closedFormDist_desirable`,
  `Papers.arxiv_2405_11195.hasDerivAt_closedFormDist_undesirable`,
  `Papers.arxiv_2405_11195.hasDerivAt_closedFormDist_neutral`: global Fréchet and coordinate
  differentiability and $C^1$ regularity.
- `Papers.arxiv_2405_11195.hasFDerivAt_closedFormDist_of_pos`,
  `Papers.arxiv_2405_11195.contDiffOn_closedFormDist_of_pos`,
  `Papers.arxiv_2405_11195.contDiffOn_closedFormDist_kl`: open positive-simplex $C^1$ theorem
  for generators $C^1$ on $(0, \infty)$ and KL divergence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`):
- Section 2, lines 210, 216, and Theorem `\label{theorem_closedform}`
  (lines 250–267): single-class target sets, KL specialization, continuity, and $C^1$ regularity.
- Appendix `\label{APP:stat_dist}`, lines 526, 686–843, and Equations `\label{desirable_derivative}`
  and `\label{undesirable_derivative}`: boundary continuity and continuous partial derivatives.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Single-Class Target Sets (`W = ∅` or `U = ∅`) and KL Specialization -/

section SingleClassAndKL

private lemma nonempty_compl_singleton {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    (u : ι) : (({u} : Finset ι)ᶜ).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact ⟨v, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hv)⟩

private lemma classMass_compl_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι) (y : StdSimplex ℝ ι) :
    classMass (({u} : Finset ι)ᶜ) y.weights = 1 - y.weights u := by
  have h := Finset.sum_add_sum_compl ({u} : Finset ι) y.weights
  rw [Finset.sum_singleton, y.total_of_fintype, ← classMass_def] at h
  linarith

private lemma binary_branch_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ a * f (s / a) + (1 - a) * f ((1 - s) / (1 - a)) := by
  have ha1' : 0 < 1 - a := sub_pos.mpr ha1
  have hcomb : a • (s / a) + (1 - a) • ((1 - s) / (1 - a)) = (1 : ℝ) := by
    simp only [smul_eq_mul]
    rw [mul_div_cancel₀ _ ha0.ne', mul_div_cancel₀ _ ha1'.ne']
    ring
  have hineq := hf_cvx.2 (mem_Ici.mpr (div_nonneg hs0 ha0.le))
    (mem_Ici.mpr (div_nonneg (sub_nonneg.mpr hs1) ha1'.le)) ha0.le ha1'.le (by ring)
  rw [hcomb, hf1] at hineq
  simpa [smul_eq_mul] using hineq

/-- Extended-real closed-form distance to a single desirable-class target `{z | p ≤ z_w}`. -/
theorem targetDistance_desirableClassTarget {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι) (y : StdSimplex ℝ ι) :
    targetDistance f y (desirableClassTarget w p) =
      ENNReal.ofReal (if p ≤ y.weights w then 0
        else p * f (y.weights w / p) + (1 - p) * f ((1 - y.weights w) / (1 - p))) := by
  let q : ℝ := (1 - p) / 2
  have hq0 : 0 < q := half_pos (sub_pos.mpr hp1)
  have hpq : p + q < 1 := by dsimp [q]; linarith
  have hWU : ∀ i, i ∈ ({w} : Finset ι) → i ∈ (∅ : Finset ι) → False := fun _ _ h ↦ by simp at h
  rw [desirableClassTarget_eq_targetSet w p hq0.le,
    targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU (Finset.singleton_nonempty w)
      hp0 hq0 hpq y]
  congr 1
  rw [closedFormDist_def, closedForm2D_def, classMass_singleton, classMass_empty]
  by_cases hpw : p ≤ y.weights w
  · simp [hpw, hq0.le]
  · have hlt : y.weights w < p := lt_of_not_ge hpw
    have hnn : (0 : ℝ) ≤ (1 - y.weights w) * (q / (1 - p)) :=
      mul_nonneg (by linarith) (div_nonneg hq0.le (sub_pos.mpr hp1).le)
    rw [ite_eq_right (not_and_of_not_left _ hpw), ite_eq_left ⟨hlt, hnn⟩, ite_eq_right hpw]

/-- Real-valued closed-form distance to a single desirable-class target `{z | p ≤ z_w}`. -/
theorem realTargetDistance_desirableClassTarget {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι) (y : StdSimplex ℝ ι) :
    realTargetDistance f y (desirableClassTarget w p) =
      if p ≤ y.weights w then 0
      else p * f (y.weights w / p) + (1 - p) * f ((1 - y.weights w) / (1 - p)) := by
  rw [realTargetDistance_def,
    targetDistance_desirableClassTarget hf_cvx hf1 hf0 hp0 hp1 w y, ENNReal.toReal_ofReal]
  split_ifs
  · exact le_rfl
  · exact binary_branch_nonneg hf_cvx hf1 hp0 hp1 (y.weights_nonneg w) (y.weights_apply_le_one w)

/-- Extended-real closed-form distance to a single undesirable-class target `{z | z_u ≤ q}`. -/
theorem targetDistance_undesirableClassTarget {ι : Type*} [Fintype ι] [Nontrivial ι]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u : ι) (y : StdSimplex ℝ ι) :
    targetDistance f y (undesirableClassTarget u q) =
      ENNReal.ofReal (if y.weights u ≤ q then 0
        else q * f (y.weights u / q) + (1 - q) * f ((1 - y.weights u) / (1 - q))) := by
  classical
  let W : Finset ι := ({u} : Finset ι)ᶜ
  let p' : ℝ := 1 - q
  let q' : ℝ := q / 2
  have hp'0 : 0 < p' := sub_pos.mpr hq1
  have hq'0 : 0 < q' := half_pos hq0
  have hpq' : p' + q' < 1 := by dsimp [p', q']; linarith
  have hWU : ∀ i, i ∈ W → i ∈ (∅ : Finset ι) → False := fun _ _ h ↦ by simp at h
  have hset : undesirableClassTarget u q = targetSet W ∅ p' q' := by
    ext z
    rw [mem_undesirableClassTarget_iff, mem_targetSet_iff, classMass_compl_singleton,
      classMass_empty]
    exact ⟨fun hzu ↦ ⟨by dsimp [p']; linarith, hq'0.le⟩, fun hz ↦ by dsimp [p'] at hz; linarith⟩
  rw [hset, targetDistance_eq_ofReal_closedFormDist hf_cvx hf1 hf0 hWU
    (nonempty_compl_singleton u) hp'0 hq'0 hpq' y]
  congr 1
  rw [closedFormDist_def, closedForm2D_def, classMass_compl_singleton, classMass_empty]
  by_cases hqu : y.weights u ≤ q
  · have hA : p' ≤ 1 - y.weights u ∧ (0 : ℝ) ≤ q' := ⟨by dsimp [p']; linarith, hq'0.le⟩
    rw [ite_eq_left hA, ite_eq_left hqu]
  · have hlt : 1 - y.weights u < p' := by dsimp [p']; linarith [not_le.mp hqu]
    have hnn : (0 : ℝ) ≤ (1 - (1 - y.weights u)) * (q' / (1 - p')) :=
      mul_nonneg (by linarith [y.weights_nonneg u])
        (div_nonneg hq'0.le (by dsimp [p']; linarith))
    rw [ite_eq_right (not_and_of_not_left _ (not_le.mpr hlt)), ite_eq_left ⟨hlt, hnn⟩,
      ite_eq_right hqu]
    simp only [p', sub_sub_cancel]
    ring

/-- Real-valued closed-form distance to a single undesirable-class target `{z | z_u ≤ q}`. -/
theorem realTargetDistance_undesirableClassTarget {ι : Type*} [Fintype ι] [Nontrivial ι]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (u : ι) (y : StdSimplex ℝ ι) :
    realTargetDistance f y (undesirableClassTarget u q) =
      if y.weights u ≤ q then 0
      else q * f (y.weights u / q) + (1 - q) * f ((1 - y.weights u) / (1 - q)) := by
  rw [realTargetDistance_def,
    targetDistance_undesirableClassTarget hf_cvx hf1 hf0 hq0 hq1 u y, ENNReal.toReal_ofReal]
  split_ifs
  · exact le_rfl
  · exact binary_branch_nonneg hf_cvx hf1 hq0 hq1 (y.weights_nonneg u) (y.weights_apply_le_one u)

/-- Specialization of `targetDistance` to Kullback–Leibler divergence `InformationTheory.klDiv`.
-/
theorem targetDistance_kl_eq_sInf_klDiv {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (y : StdSimplex ℝ ι) (T : Set (StdSimplex ℝ ι)) :
    targetDistance (fun t ↦ t * Real.log t) y T =
      sInf ((fun z : StdSimplex ℝ ι ↦
        klDiv (simplexToPMF y).toMeasure (simplexToPMF z).toMeasure) '' T) := by
  rw [targetDistance_def]
  exact congrArg sInf (Set.image_congr fun z _ ↦ pmfFDiv_mul_log_eq_klDiv_toMeasure _ _)

/-- Closed-form extended-real KL target distance on `Convexity.StdSimplex ℝ ι`. -/
theorem targetDistance_kl_eq_ofReal_closedFormDist {ι : Type*} [Fintype ι]
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    targetDistance (fun t ↦ t * Real.log t) y (targetSet W U p q) =
      ENNReal.ofReal (closedFormDist (fun t ↦ t * Real.log t) W U p q y.weights) := by
  refine targetDistance_eq_ofReal_closedFormDist Real.convexOn_mul_log (by norm_num) ?_
    hWU hW hp0 hq0 hpq y
  simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Closed-form real-valued KL target distance on `Convexity.StdSimplex ℝ ι`. -/
theorem realTargetDistance_kl_eq_closedFormDist {ι : Type*} [Fintype ι]
    {W U : Finset ι} (hWU : ∀ i, i ∈ W → i ∈ U → False) (hW : W.Nonempty)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : StdSimplex ℝ ι) :
    realTargetDistance (fun t ↦ t * Real.log t) y (targetSet W U p q) =
      closedFormDist (fun t ↦ t * Real.log t) W U p q y.weights := by
  refine realTargetDistance_eq_closedFormDist Real.convexOn_mul_log (by norm_num) ?_
    hWU hW hp0 hq0 hpq y
  simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

end SingleClassAndKL

/-! ### 2. Closed Cover, Boundaries 1–4, and Continuity -/

section ContinuityAndBoundaries

private def clA (p q : ℝ) : Set (ℝ × ℝ) := {v | p ≤ v.1 ∧ v.2 ≤ q}

private def clB (p q : ℝ) : Set (ℝ × ℝ) :=
  {v | v.1 ≤ p ∧ v.2 ≤ (1 - v.1) * (q / (1 - p))}

private def clC (p q : ℝ) : Set (ℝ × ℝ) :=
  {v | q ≤ v.2 ∧ (1 - v.2) * (p / (1 - q)) ≤ v.1}

private def clD (p q : ℝ) : Set (ℝ × ℝ) :=
  {v | (1 - v.1) * (q / (1 - p)) ≤ v.2 ∧ v.1 ≤ (1 - v.2) * (p / (1 - q))}

private def cl4 (p q : ℝ) : Fin 4 → Set (ℝ × ℝ)
  | 0 => clA p q
  | 1 => clB p q
  | 2 => clC p q
  | 3 => clD p q

private lemma isClosed_cl4 (p q : ℝ) (k : Fin 4) : IsClosed (cl4 p q k) := by
  fin_cases k
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_snd continuous_const)
  · exact (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd ((continuous_const.sub continuous_fst).mul continuous_const))
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le ((continuous_const.sub continuous_snd).mul continuous_const) continuous_fst)
  · exact (isClosed_le ((continuous_const.sub continuous_fst).mul continuous_const)
        continuous_snd).inter
      (isClosed_le continuous_fst ((continuous_const.sub continuous_snd).mul continuous_const))

private lemma clA_union_B_union_C_union_D {p q : ℝ} (hp1 : p < 1) (hq0 : 0 < q) :
    clA p q ∪ clB p q ∪ clC p q ∪ clD p q = Set.univ := by
  ext ⟨sw, su⟩
  simp only [mem_union, mem_univ, iff_true]
  by_cases hA : p ≤ sw ∧ su ≤ q; · exact Or.inl (Or.inl (Or.inl hA))
  by_cases hB : sw ≤ p ∧ su ≤ (1 - sw) * (q / (1 - p)); · exact Or.inl (Or.inl (Or.inr hB))
  by_cases hC : q ≤ su ∧ (1 - su) * (p / (1 - q)) ≤ sw; · exact Or.inl (Or.inr hC)
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  refine Or.inr ⟨?_, ?_⟩
  · by_contra hlt
    have hle : su ≤ (1 - sw) * (q / (1 - p)) := (not_le.mp hlt).le
    have hsw : p < sw := lt_of_not_ge fun h ↦ hB ⟨h, hle⟩
    have hbound : (1 - sw) * (q / (1 - p)) ≤ q := by
      calc (1 - sw) * (q / (1 - p))
          ≤ (1 - p) * (q / (1 - p)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_pos hq0 hp1').le
        _ = q := mul_div_cancel₀ q hp1'.ne'
    exact hA ⟨hsw.le, hle.trans hbound⟩
  · by_contra hlt
    have hle : (1 - su) * (p / (1 - q)) ≤ sw := (not_le.mp hlt).le
    have hsu : su < q := lt_of_not_ge fun h ↦ hC ⟨h, hle⟩
    have hsw : sw < p := lt_of_not_ge fun h ↦ hA ⟨h, hsu.le⟩
    have hq_lt : q < (1 - sw) * (q / (1 - p)) := by
      simpa [div_mul_eq_mul_div, mul_div_assoc] using
        mul_lt_mul_of_pos_right ((one_lt_div hp1').mpr (by linarith)) hq0
    exact hB ⟨hsw.le, hsu.le.trans hq_lt.le⟩

private lemma mem_iUnion_cl4 {p q : ℝ} (hp1 : p < 1) (hq0 : 0 < q) (v : ℝ × ℝ) :
    v ∈ ⋃ k, cl4 p q k := by
  have hv : v ∈ clA p q ∪ clB p q ∪ clC p q ∪ clD p q := by
    rw [clA_union_B_union_C_union_D hp1 hq0]; trivial
  rcases hv with ((hA | hB) | hC) | hD
  · exact mem_iUnion.mpr ⟨0, hA⟩
  · exact mem_iUnion.mpr ⟨1, hB⟩
  · exact mem_iUnion.mpr ⟨2, hC⟩
  · exact mem_iUnion.mpr ⟨3, hD⟩

private lemma not_lt_B_and_C {p q sw su : ℝ} (hpq : p + q < 1) (hp0 : 0 < p) (hq0 : 0 < q)
    (hB2 : su ≤ (1 - sw) * (q / (1 - p))) (hC1 : q < su)
    (hC2 : (1 - su) * (p / (1 - q)) ≤ sw) : False := by
  have h1 : su * (1 - p) ≤ (1 - sw) * q :=
    (le_div_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hB2)
  have h2 : (1 - su) * p ≤ sw * (1 - q) :=
    (div_le_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hC2)
  nlinarith

private lemma eq_corner_of_clA_clD {p q sw su : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hA : (sw, su) ∈ clA p q) (hD : (sw, su) ∈ clD p q) :
    sw = p ∧ su = q := by
  have h1 : (1 - sw) * q ≤ su * (1 - p) :=
    (div_le_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hD.1)
  have h2 : sw * (1 - q) ≤ (1 - su) * p :=
    (le_div_iff₀ (by linarith)).mp (by simpa [mul_div_assoc] using hD.2)
  have h1' : (q - su) * (1 - p) ≤ (sw - p) * q := by linarith
  have h2' : (sw - p) * (1 - q) ≤ (q - su) * p := by linarith
  have hmul : (sw - p) * ((1 - q) * (1 - p)) ≤ (sw - p) * (p * q) := by
    calc (sw - p) * ((1 - q) * (1 - p))
        = (sw - p) * (1 - q) * (1 - p) := by ring
      _ ≤ (q - su) * p * (1 - p) := mul_le_mul_of_nonneg_right h2' (by linarith)
      _ = (q - su) * (1 - p) * p := by ring
      _ ≤ (sw - p) * q * p := mul_le_mul_of_nonneg_right h1' hp0.le
      _ = (sw - p) * (p * q) := by ring
  have hsw_le : sw - p ≤ 0 := nonpos_of_mul_nonpos_left (b := 1 - p - q) (by linarith) (by linarith)
  have hsw : sw = p := by linarith [hA.1]
  have hq_np : (q - su) * (1 - p) ≤ 0 := by rw [hsw] at h1'; linarith
  have hsu_le : q - su ≤ 0 := nonpos_of_mul_nonpos_left (b := 1 - p) hq_np (by linarith)
  exact ⟨hsw, by linarith [hA.2]⟩

private def piecewise4D (gA gB gC gD : ℝ → ℝ → ℝ) (p q sw su : ℝ) : ℝ :=
  if p ≤ sw ∧ su ≤ q then gA sw su
  else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then gB sw su
  else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then gC sw su
  else gD sw su

private lemma piecewise4D_eqOn_clA (gA gB gC gD : ℝ → ℝ → ℝ) {p q : ℝ} :
    ∀ v ∈ clA p q, piecewise4D gA gB gC gD p q v.1 v.2 = gA v.1 v.2 := fun v hv ↦ by
  change p ≤ v.1 ∧ v.2 ≤ q at hv
  rw [piecewise4D, ite_eq_left hv]

private lemma piecewise4D_eqOn_clB (gA gB gC gD : ℝ → ℝ → ℝ) {p q : ℝ} (hp1 : p < 1)
    (h1 : ∀ su, gB p su = gA p su) :
    ∀ v ∈ clB p q, piecewise4D gA gB gC gD p q v.1 v.2 = gB v.1 v.2 := by
  rintro ⟨sw, su⟩ ⟨hsw, hsu⟩
  rcases eq_or_lt_of_le hsw with rfl | hlt
  · have hq : su ≤ q := by rwa [mul_div_cancel₀ q (sub_pos.mpr hp1).ne'] at hsu
    rw [piecewise4D, ite_eq_left ⟨le_rfl, hq⟩, h1]
  · rw [piecewise4D, ite_eq_right (not_and_of_not_left _ (not_le_of_gt hlt)),
      ite_eq_left ⟨hlt, hsu⟩]

private lemma piecewise4D_eqOn_clC (gA gB gC gD : ℝ → ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (h2 : ∀ sw, gC sw q = gA sw q) :
    ∀ v ∈ clC p q, piecewise4D gA gB gC gD p q v.1 v.2 = gC v.1 v.2 := by
  rintro ⟨sw, su⟩ ⟨hsu, hsw⟩
  rcases eq_or_lt_of_le hsu with rfl | hlt
  · have hp : p ≤ sw := by rwa [mul_div_cancel₀ p (sub_pos.mpr (by linarith : q < 1)).ne'] at hsw
    rw [piecewise4D, ite_eq_left ⟨hp, le_rfl⟩, h2]
  · have hnotA : ¬ (p ≤ sw ∧ su ≤ q) := fun h ↦ not_lt_of_ge h.2 hlt
    have hnotB : ¬ (sw < p ∧ su ≤ (1 - sw) * (q / (1 - p))) :=
      fun h ↦ not_lt_B_and_C hpq hp0 hq0 h.2 hlt hsw
    rw [piecewise4D, ite_eq_right hnotA, ite_eq_right hnotB, ite_eq_left ⟨hlt, hsw⟩]

private lemma piecewise4D_eqOn_clD (gA gB gC gD : ℝ → ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (h1 : ∀ su, gB p su = gA p su)
    (h3 : ∀ sw, gD sw ((1 - sw) * (q / (1 - p))) = gB sw ((1 - sw) * (q / (1 - p))))
    (h4 : ∀ su, gD ((1 - su) * (p / (1 - q))) su = gC ((1 - su) * (p / (1 - q))) su) :
    ∀ v ∈ clD p q, piecewise4D gA gB gC gD p q v.1 v.2 = gD v.1 v.2 := by
  rintro ⟨sw, su⟩ hD
  rw [piecewise4D]
  split_ifs with hA hB hC
  · obtain ⟨rfl, rfl⟩ := eq_corner_of_clA_clD hp0 hq0 hpq hA hD
    have hq_eq : (1 - sw) * (su / (1 - sw)) = su := by
      have : 1 - sw ≠ 0 := by linarith
      field_simp
    calc gA sw su = gB sw su := (h1 su).symm
      _ = gD sw su := by simpa [hq_eq] using (h3 sw).symm
  · have hsu : su = (1 - sw) * (q / (1 - p)) := le_antisymm hB.2 hD.1
    rw [hsu, h3]
  · have hsw : sw = (1 - su) * (p / (1 - q)) := le_antisymm hD.2 hC.2
    rw [hsw, h4]
  · rfl

private lemma continuousOn_cl4 {p q : ℝ} (hp1 : p < 1) (hq0 : 0 < q) {s : Set (ℝ × ℝ)}
    {G : (ℝ × ℝ) → ℝ} (h0 : ContinuousOn G (s ∩ clA p q))
    (h1 : ContinuousOn G (s ∩ clB p q)) (h2 : ContinuousOn G (s ∩ clC p q))
    (h3 : ContinuousOn G (s ∩ clD p q)) : ContinuousOn G s := by
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  let D : Fin 4 → Set ↥s := fun k ↦ Subtype.val ⁻¹' cl4 p q k
  have hD_closed : ∀ k, IsClosed (D k) := fun k ↦
    (isClosed_cl4 p q k).preimage continuous_subtype_val
  have hD_union : (Set.univ : Set ↥s) = ((D 0 ∪ D 1) ∪ (D 2 ∪ D 3)) := by
    ext ⟨x, _⟩
    simp only [mem_univ, mem_union, mem_preimage, true_iff, D]
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (mem_iUnion_cl4 hp1 hq0 x)
    fin_cases k <;> tauto
  have hD_cont : ∀ k, ContinuousOn (s.domRestrict G) (D k) := fun k ↦ by
    have hk : ContinuousOn G (s ∩ cl4 p q k) := by
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact hk.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨x.2, hx⟩
  rw [hD_union]
  exact ((hD_cont 0).union_of_isClosed (hD_cont 1) (hD_closed 0) (hD_closed 1)).union_of_isClosed
    ((hD_cont 2).union_of_isClosed (hD_cont 3) (hD_closed 2) (hD_closed 3))
    ((hD_closed 0).union (hD_closed 1)) ((hD_closed 2).union (hD_closed 3))

private lemma boundary3_neutral_arg {p q sw : ℝ} (hp1 : 1 - p ≠ 0) (hpq1 : 1 - p - q ≠ 0) :
    (1 - sw - (1 - sw) * (q / (1 - p))) / (1 - p - q) = (1 - sw) / (1 - p) := by
  field_simp [hp1, hpq1]

private lemma boundary4_neutral_arg {p q su : ℝ} (hq1 : 1 - q ≠ 0) (hpq1 : 1 - p - q ≠ 0) :
    (1 - (1 - su) * (p / (1 - q)) - su) / (1 - p - q) = (1 - su) / (1 - q) := by
  field_simp [hq1, hpq1]
  ring

/-- **Boundary 1 agreement (`S_W = p`)**: the Region $B$ formula vanishes along `sw = p`,
matching Region $A$. -/
theorem closedForm2D_boundary1 {f : ℝ → ℝ} (hf1 : f 1 = 0) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * f (p / p) + (1 - p) * f ((1 - p) / (1 - p)) = 0 := by
  rw [div_self hp0.ne', div_self (sub_pos.mpr hp1).ne', hf1, mul_zero, mul_zero, add_zero]

/-- **Boundary 2 agreement (`S_U = q`)**: the Region $C$ formula vanishes along `su = q`,
matching Region $A$. -/
theorem closedForm2D_boundary2 {f : ℝ → ℝ} (hf1 : f 1 = 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q * f (q / q) + (1 - q) * f ((1 - q) / (1 - q)) = 0 := by
  rw [div_self hq0.ne', div_self (sub_pos.mpr hq1).ne', hf1, mul_zero, mul_zero, add_zero]

/-- **Boundary 3 agreement (`S_U = (1 - S_W) * (q / (1 - p))`)**: Region $D$ agrees with Region
$B$. -/
theorem closedForm2D_boundary3 (f : ℝ → ℝ) {p q : ℝ} (hq0 : 0 < q) (hpq : p + q < 1) (sw : ℝ) :
    p * f (sw / p) + q * f (((1 - sw) * (q / (1 - p))) / q) +
        (1 - p - q) * f ((1 - sw - (1 - sw) * (q / (1 - p))) / (1 - p - q)) =
      p * f (sw / p) + (1 - p) * f ((1 - sw) / (1 - p)) := by
  have hp1 : 1 - p ≠ 0 := by linarith
  have hpq1 : 1 - p - q ≠ 0 := by linarith
  have hq_arg : ((1 - sw) * (q / (1 - p))) / q = (1 - sw) / (1 - p) := by
    field_simp [hq0.ne', hp1]
  rw [hq_arg, boundary3_neutral_arg hp1 hpq1]
  ring

/-- **Boundary 4 agreement (`S_W = (1 - S_U) * (p / (1 - q))`)**: Region $D$ agrees with Region
$C$. -/
theorem closedForm2D_boundary4 (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hpq : p + q < 1) (su : ℝ) :
    p * f (((1 - su) * (p / (1 - q))) / p) + q * f (su / q) +
        (1 - p - q) * f ((1 - (1 - su) * (p / (1 - q)) - su) / (1 - p - q)) =
      q * f (su / q) + (1 - q) * f ((1 - su) / (1 - q)) := by
  have hq1 : 1 - q ≠ 0 := by linarith
  have hpq1 : 1 - p - q ≠ 0 := by linarith
  have hp_arg : ((1 - su) * (p / (1 - q))) / p = (1 - su) / (1 - q) := by
    field_simp [hp0.ne', hq1]
  rw [hp_arg, boundary4_neutral_arg hq1 hpq1]
  ring

/-- **Corner agreement at `(p, q)`**: all four branch formulas vanish and equal `closedForm2D`. -/
theorem closedForm2D_corner {f : ℝ → ℝ} (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) :
    closedForm2D f p q p q = 0 ∧
      p * f (p / p) + (1 - p) * f ((1 - p) / (1 - p)) = 0 ∧
      q * f (q / q) + (1 - q) * f ((1 - q) / (1 - q)) = 0 ∧
      p * f (p / p) + q * f (q / q) + (1 - p - q) * f ((1 - p - q) / (1 - p - q)) = 0 := by
  refine ⟨by rw [closedForm2D_def, ite_eq_left ⟨le_rfl, le_rfl⟩],
    closedForm2D_boundary1 hf1 hp0 (by linarith),
    closedForm2D_boundary2 hf1 hq0 (by linarith), ?_⟩
  rw [div_self hp0.ne', div_self hq0.ne', div_self (by linarith : 1 - p - q ≠ 0), hf1]
  ring

private lemma closedForm2D_eq_piecewise4D (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2D f p q sw su = piecewise4D (fun _ _ ↦ 0)
      (fun x _ ↦ p * f (x / p) + (1 - p) * f ((1 - x) / (1 - p)))
      (fun _ y ↦ q * f (y / q) + (1 - q) * f ((1 - y) / (1 - q)))
      (fun x y ↦ p * f (x / p) + q * f (y / q) +
        (1 - p - q) * f ((1 - x - y) / (1 - p - q))) p q sw su := by
  rw [closedForm2D_def, piecewise4D]

private lemma closedForm2D_eqOn_clA (f : ℝ → ℝ) (p q : ℝ) :
    ∀ v ∈ clA p q, closedForm2D f p q v.1 v.2 = 0 := fun v hv ↦ by
  rw [closedForm2D_eq_piecewise4D]; exact piecewise4D_eqOn_clA _ _ _ _ v hv

private lemma closedForm2D_eqOn_clB {f : ℝ → ℝ} (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∀ v ∈ clB p q, closedForm2D f p q v.1 v.2 =
      p * f (v.1 / p) + (1 - p) * f ((1 - v.1) / (1 - p)) := fun v hv ↦ by
  rw [closedForm2D_eq_piecewise4D]
  exact piecewise4D_eqOn_clB _ _ _ _ hp1 (fun _ ↦ closedForm2D_boundary1 hf1 hp0 hp1) v hv

private lemma closedForm2D_eqOn_clC {f : ℝ → ℝ} (hf1 : f 1 = 0) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clC p q, closedForm2D f p q v.1 v.2 =
      q * f (v.2 / q) + (1 - q) * f ((1 - v.2) / (1 - q)) := fun v hv ↦ by
  rw [closedForm2D_eq_piecewise4D]
  exact piecewise4D_eqOn_clC _ _ _ _ hp0 hq0 hpq
    (fun _ ↦ closedForm2D_boundary2 hf1 hq0 (by linarith)) v hv

private lemma closedForm2D_eqOn_clD {f : ℝ → ℝ} (hf1 : f 1 = 0) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clD p q, closedForm2D f p q v.1 v.2 =
      p * f (v.1 / p) + q * f (v.2 / q) + (1 - p - q) * f ((1 - v.1 - v.2) / (1 - p - q)) :=
  fun v hv ↦ by
    rw [closedForm2D_eq_piecewise4D]
    exact piecewise4D_eqOn_clD _ _ _ _ hp0 hq0 hpq
      (fun _ ↦ closedForm2D_boundary1 hf1 hp0 (by linarith))
      (closedForm2D_boundary3 f hq0 hpq) (closedForm2D_boundary4 f hp0 hpq) v hv

/-- Global continuity of `closedForm2D` on `ℝ × ℝ` whenever `f` is continuous with `f 1 = 0`. -/
theorem continuous_closedForm2D {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : f 1 = 0)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) := by
  rw [← continuousOn_univ]
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2D_eqOn_clA f p q v hv.2)
    (((continuous_const.mul (hf_cont.comp (continuous_fst.div_const p))).add
      (continuous_const.mul (hf_cont.comp ((continuous_const.sub continuous_fst).div_const
        (1 - p))))).continuousOn.congr fun v hv ↦
      closedForm2D_eqOn_clB hf1 hp0 (by linarith) v hv.2)
    (((continuous_const.mul (hf_cont.comp (continuous_snd.div_const q))).add
      (continuous_const.mul (hf_cont.comp ((continuous_const.sub continuous_snd).div_const
        (1 - q))))).continuousOn.congr fun v hv ↦ closedForm2D_eqOn_clC hf1 hp0 hq0 hpq v hv.2)
    ((((continuous_const.mul (hf_cont.comp (continuous_fst.div_const p))).add
      (continuous_const.mul (hf_cont.comp (continuous_snd.div_const q)))).add
      (continuous_const.mul (hf_cont.comp
        (((continuous_const.sub continuous_fst).sub continuous_snd).div_const (1 - p - q))))
      ).continuousOn.congr fun v hv ↦ closedForm2D_eqOn_clD hf1 hp0 hq0 hpq v hv.2)

/-- Continuity of `closedForm2D` on `{v : ℝ × ℝ | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ 1}` when
`ContinuousOn f (Set.Ici 0)` and `f 1 = 0`. -/
theorem continuousOn_closedForm2D_simplex {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContinuousOn (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2)
      {v : ℝ × ℝ | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ 1} := by
  let S₂ : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ 1}
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2D_eqOn_clA f p q v hv.2) ?_ ?_ ?_
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ f (v.1 / p)) (S₂ ∩ clB p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦ mem_Ici.mpr (div_nonneg hv.1.1 hp0.le)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ f ((1 - v.1) / (1 - p))) (S₂ ∩ clB p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦
        mem_Ici.mpr (div_nonneg (by linarith [hv.1.2.1, hv.1.2.2]) (by linarith))
    exact ((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).congr
      fun v hv ↦ closedForm2D_eqOn_clB hf1 hp0 (by linarith) v hv.2
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ f (v.2 / q)) (S₂ ∩ clC p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦ mem_Ici.mpr (div_nonneg hv.1.2.1 hq0.le)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ f ((1 - v.2) / (1 - q))) (S₂ ∩ clC p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦
        mem_Ici.mpr (div_nonneg (by linarith [hv.1.1, hv.1.2.2]) (by linarith))
    exact ((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).congr
      fun v hv ↦ closedForm2D_eqOn_clC hf1 hp0 hq0 hpq v hv.2
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ f (v.1 / p)) (S₂ ∩ clD p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦ mem_Ici.mpr (div_nonneg hv.1.1 hp0.le)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ f (v.2 / q)) (S₂ ∩ clD p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦ mem_Ici.mpr (div_nonneg hv.1.2.1 hq0.le)
    have h3 : ContinuousOn (fun v : ℝ × ℝ ↦ f ((1 - v.1 - v.2) / (1 - p - q)))
        (S₂ ∩ clD p q) :=
      hf_cont.comp (by fun_prop) fun v hv ↦
        mem_Ici.mpr (div_nonneg (by linarith [hv.1.2.2]) (by linarith))
    exact (((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).add
      (continuousOn_const.mul h3)).congr fun v hv ↦ closedForm2D_eqOn_clD hf1 hp0 hq0 hpq v hv.2

/-- Global continuity of `closedFormDist f W U p q` on `ι → ℝ` when `Continuous f` and `f 1 = 0`.
-/
theorem continuous_closedFormDist {ι : Type*} {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : f 1 = 0)
    (W U : Finset ι) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (closedFormDist f W U p q) := by
  have hmass : Continuous (fun y : ι → ℝ ↦ (classMass W y, classMass U y)) := by
    rw [show (fun y : ι → ℝ ↦ (classMass W y, classMass U y)) =
        ⇑((classMassCLM W).prod (classMassCLM U)) from
      funext fun y ↦ Prod.ext (classMassCLM_apply W y).symm (classMassCLM_apply U y).symm]
    exact ((classMassCLM W).prod (classMassCLM U)).continuous
  rw [show closedFormDist f W U p q =
      (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) ∘ fun y ↦ (classMass W y, classMass U y) from
    funext fun y ↦ closedFormDist_def f W U p q y]
  exact (continuous_closedForm2D hf_cont hf1 hp0 hq0 hpq).comp hmass

/-- Continuity of `closedFormDist` restricted to the probability simplex `Convexity.StdSimplex ℝ ι`
when `ContinuousOn f (Set.Ici 0)`, `f 1 = 0`, and `W` and `U` are disjoint. -/
theorem continuous_closedFormDist_stdSimplex {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (fun y : StdSimplex ℝ ι ↦ closedFormDist f W U p q y.weights) := by
  cases nonempty_fintype ι
  have hcont2 := continuousOn_closedForm2D_simplex hf_cont hf1 hp0 hq0 hpq
  have hweights : Continuous (fun y : StdSimplex ℝ ι ↦ (y.weights : ι → ℝ)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  have hpair : Continuous (fun y : StdSimplex ℝ ι ↦
      (classMass W y.weights, classMass U y.weights)) := by
    rw [show (fun y : StdSimplex ℝ ι ↦ (classMass W y.weights, classMass U y.weights)) =
        ⇑((classMassCLM W).prod (classMassCLM U)) ∘ fun y ↦ (y.weights : ι → ℝ) from
      funext fun y ↦ Prod.ext (classMassCLM_apply W _).symm (classMassCLM_apply U _).symm]
    exact ((classMassCLM W).prod (classMassCLM U)).continuous.comp hweights
  rw [show (fun y : StdSimplex ℝ ι ↦ closedFormDist f W U p q y.weights) =
      (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) ∘
        fun y : StdSimplex ℝ ι ↦ (classMass W y.weights, classMass U y.weights) from
    funext fun y ↦ closedFormDist_def f W U p q y.weights]
  refine hcont2.comp_continuous hpair fun y ↦ ?_
  exact ⟨classMass_nonneg_of_simplex W y, classMass_nonneg_of_simplex U y, by
    linarith [simplex_mass_partition hWU y,
      classMass_nonneg_of_simplex (neutralClasses W U) y, neutralMass_def W U y.weights]⟩

/-- Continuity of `closedFormDist` on the embedded probability simplex range in `ι → ℝ`. -/
theorem continuousOn_closedFormDist_simplex {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContinuousOn (closedFormDist f W U p q)
      (Set.range (fun y : StdSimplex ℝ ι ↦ (y.weights : ι → ℝ))) := by
  cases nonempty_fintype ι
  have hcont2 := continuousOn_closedForm2D_simplex hf_cont hf1 hp0 hq0 hpq
  have hpair : Continuous (fun y : ι → ℝ ↦ (classMass W y, classMass U y)) := by
    rw [show (fun y : ι → ℝ ↦ (classMass W y, classMass U y)) =
        ⇑((classMassCLM W).prod (classMassCLM U)) from
      funext fun y ↦ Prod.ext (classMassCLM_apply W y).symm (classMassCLM_apply U y).symm]
    exact ((classMassCLM W).prod (classMassCLM U)).continuous
  rw [show closedFormDist f W U p q =
    (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) ∘ fun y ↦ (classMass W y, classMass U y) from
      funext fun y ↦ closedFormDist_def f W U p q y]
  refine hcont2.comp hpair.continuousOn ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨classMass_nonneg_of_simplex W y, classMass_nonneg_of_simplex U y, by
    linarith [simplex_mass_partition hWU y,
      classMass_nonneg_of_simplex (neutralClasses W U) y, neutralMass_def W U y.weights]⟩

/-- Global continuity of `closedFormDist` for KL divergence `t ↦ t * Real.log t`. -/
theorem continuous_closedFormDist_kl {ι : Type*} (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (closedFormDist (fun t : ℝ ↦ t * Real.log t) W U p q) :=
  continuous_closedFormDist Real.continuous_mul_log (by norm_num) W U hp0 hq0 hpq

end ContinuityAndBoundaries

/-! ### 3. Partial Derivatives (Eqs. 21–22) and Continuous Differentiability (Theorem 2.2) -/

section PartialDerivativesAndC1

/-- Partial derivative of `closedForm2D` with respect to desirable mass `sw` (Eq. 21). -/
def closedForm2DPartialW (f : ℝ → ℝ) (p q sw su : ℝ) : ℝ :=
  if p ≤ sw ∧ su ≤ q then 0
  else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then
    deriv f (sw / p) - deriv f ((1 - sw) / (1 - p))
  else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then 0
  else deriv f (sw / p) - deriv f ((1 - sw - su) / (1 - p - q))

/-- Definitional expansion of `closedForm2DPartialW`. -/
theorem closedForm2DPartialW_def (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2DPartialW f p q sw su =
      if p ≤ sw ∧ su ≤ q then 0
      else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then
        deriv f (sw / p) - deriv f ((1 - sw) / (1 - p))
      else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then 0
      else deriv f (sw / p) - deriv f ((1 - sw - su) / (1 - p - q)) := by rfl

/-- Partial derivative of `closedForm2D` with respect to undesirable mass `su` (Eq. 22). -/
def closedForm2DPartialU (f : ℝ → ℝ) (p q sw su : ℝ) : ℝ :=
  if p ≤ sw ∧ su ≤ q then 0
  else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then 0
  else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then
    deriv f (su / q) - deriv f ((1 - su) / (1 - q))
  else deriv f (su / q) - deriv f ((1 - sw - su) / (1 - p - q))

/-- Definitional expansion of `closedForm2DPartialU`. -/
theorem closedForm2DPartialU_def (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2DPartialU f p q sw su =
      if p ≤ sw ∧ su ≤ q then 0
      else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then 0
      else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then
        deriv f (su / q) - deriv f ((1 - su) / (1 - q))
      else deriv f (su / q) - deriv f ((1 - sw - su) / (1 - p - q)) := by rfl

/-- Open positive-mass interior `{(sw, su) | 0 < sw ∧ 0 < su ∧ sw + su < 1}`. -/
def posMass2D : Set (ℝ × ℝ) :=
  {v | 0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 < 1}

/-- Definitional expansion of `posMass2D`. -/
theorem posMass2D_def :
    posMass2D = {v : ℝ × ℝ | 0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 < 1} := by rfl

theorem isOpen_posMass2D : IsOpen posMass2D :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

/-- Boundary 1 (`S_W = p`) agreement for `closedForm2DPartialW`. -/
theorem closedForm2DPartialW_boundary1 (f : ℝ → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv f (p / p) - deriv f ((1 - p) / (1 - p)) = 0 := by
  rw [div_self hp0.ne', div_self (sub_pos.mpr hp1).ne', sub_self]

/-- Boundary 3 (`S_U = (1 - S_W) * (q / (1 - p))`) agreement for `closedForm2DPartialW`. -/
theorem closedForm2DPartialW_boundary3 (f : ℝ → ℝ) {p q : ℝ} (hq0 : 0 < q) (hpq : p + q < 1)
    (sw : ℝ) :
    deriv f (sw / p) - deriv f ((1 - sw - (1 - sw) * (q / (1 - p))) / (1 - p - q)) =
      deriv f (sw / p) - deriv f ((1 - sw) / (1 - p)) := by
  rw [boundary3_neutral_arg (by linarith) (by linarith)]

/-- Boundary 4 (`S_W = (1 - S_U) * (p / (1 - q))`) agreement for `closedForm2DPartialW`. -/
theorem closedForm2DPartialW_boundary4 (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hpq : p + q < 1)
    (su : ℝ) :
    deriv f (((1 - su) * (p / (1 - q))) / p) -
        deriv f ((1 - (1 - su) * (p / (1 - q)) - su) / (1 - p - q)) = 0 := by
  have hq1 : 1 - q ≠ 0 := by linarith
  have hp_arg : ((1 - su) * (p / (1 - q))) / p = (1 - su) / (1 - q) := by
    field_simp [hp0.ne', hq1]
  rw [hp_arg, boundary4_neutral_arg hq1 (by linarith), sub_self]

/-- Corner `(p, q)` agreement for `closedForm2DPartialW`. -/
theorem closedForm2DPartialW_corner (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) :
    closedForm2DPartialW f p q p q = 0 ∧
      deriv f (p / p) - deriv f ((1 - p) / (1 - p)) = 0 ∧
      deriv f (p / p) - deriv f ((1 - p - q) / (1 - p - q)) = 0 := by
  refine ⟨by rw [closedForm2DPartialW_def, ite_eq_left ⟨le_rfl, le_rfl⟩],
    closedForm2DPartialW_boundary1 f hp0 (by linarith), ?_⟩
  rw [div_self hp0.ne', div_self (by linarith : 1 - p - q ≠ 0), sub_self]

/-- Boundary 2 (`S_U = q`) agreement for `closedForm2DPartialU`. -/
theorem closedForm2DPartialU_boundary2 (f : ℝ → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deriv f (q / q) - deriv f ((1 - q) / (1 - q)) = 0 := by
  rw [div_self hq0.ne', div_self (sub_pos.mpr hq1).ne', sub_self]

/-- Boundary 3 (`S_U = (1 - S_W) * (q / (1 - p))`) agreement for `closedForm2DPartialU`. -/
theorem closedForm2DPartialU_boundary3 (f : ℝ → ℝ) {p q : ℝ} (hq0 : 0 < q) (hpq : p + q < 1)
    (sw : ℝ) :
    deriv f (((1 - sw) * (q / (1 - p))) / q) -
        deriv f ((1 - sw - (1 - sw) * (q / (1 - p))) / (1 - p - q)) = 0 := by
  have hp1 : 1 - p ≠ 0 := by linarith
  have hq_arg : ((1 - sw) * (q / (1 - p))) / q = (1 - sw) / (1 - p) := by
    field_simp [hq0.ne', hp1]
  rw [hq_arg, boundary3_neutral_arg hp1 (by linarith), sub_self]

/-- Boundary 4 (`S_W = (1 - S_U) * (p / (1 - q))`) agreement for `closedForm2DPartialU`. -/
theorem closedForm2DPartialU_boundary4 (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hpq : p + q < 1)
    (su : ℝ) :
    deriv f (su / q) - deriv f ((1 - (1 - su) * (p / (1 - q)) - su) / (1 - p - q)) =
      deriv f (su / q) - deriv f ((1 - su) / (1 - q)) := by
  rw [boundary4_neutral_arg (by linarith) (by linarith)]

/-- Corner `(p, q)` agreement for `closedForm2DPartialU`. -/
theorem closedForm2DPartialU_corner (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) :
    closedForm2DPartialU f p q p q = 0 ∧
      deriv f (q / q) - deriv f ((1 - q) / (1 - q)) = 0 ∧
      deriv f (q / q) - deriv f ((1 - p - q) / (1 - p - q)) = 0 := by
  refine ⟨by rw [closedForm2DPartialU_def, ite_eq_left ⟨le_rfl, le_rfl⟩],
    closedForm2DPartialU_boundary2 f hq0 (by linarith), ?_⟩
  rw [div_self hq0.ne', div_self (by linarith : 1 - p - q ≠ 0), sub_self]

private lemma closedForm2DPartialW_eq_piecewise4D (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2DPartialW f p q sw su = piecewise4D (fun _ _ ↦ 0)
      (fun x _ ↦ deriv f (x / p) - deriv f ((1 - x) / (1 - p))) (fun _ _ ↦ 0)
      (fun x y ↦ deriv f (x / p) - deriv f ((1 - x - y) / (1 - p - q))) p q sw su := by
  rw [closedForm2DPartialW_def, piecewise4D]

private lemma closedForm2DPartialU_eq_piecewise4D (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2DPartialU f p q sw su = piecewise4D (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ y ↦ deriv f (y / q) - deriv f ((1 - y) / (1 - q)))
      (fun x y ↦ deriv f (y / q) - deriv f ((1 - x - y) / (1 - p - q))) p q sw su := by
  rw [closedForm2DPartialU_def, piecewise4D]

private lemma closedForm2DPartialW_eqOn_clA (f : ℝ → ℝ) (p q : ℝ) :
    ∀ v ∈ clA p q, closedForm2DPartialW f p q v.1 v.2 = 0 := fun v hv ↦ by
  rw [closedForm2DPartialW_eq_piecewise4D]; exact piecewise4D_eqOn_clA _ _ _ _ v hv

private lemma closedForm2DPartialW_eqOn_clB (f : ℝ → ℝ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ v ∈ clB p q, closedForm2DPartialW f p q v.1 v.2 =
      deriv f (v.1 / p) - deriv f ((1 - v.1) / (1 - p)) := fun v hv ↦ by
  rw [closedForm2DPartialW_eq_piecewise4D]
  exact piecewise4D_eqOn_clB _ _ _ _ hp1 (fun _ ↦ closedForm2DPartialW_boundary1 f hp0 hp1) v hv

private lemma closedForm2DPartialW_eqOn_clC (f : ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clC p q, closedForm2DPartialW f p q v.1 v.2 = 0 := fun v hv ↦ by
  rw [closedForm2DPartialW_eq_piecewise4D]
  exact piecewise4D_eqOn_clC _ _ _ _ hp0 hq0 hpq (fun _ ↦ rfl) v hv

private lemma closedForm2DPartialW_eqOn_clD (f : ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clD p q, closedForm2DPartialW f p q v.1 v.2 =
      deriv f (v.1 / p) - deriv f ((1 - v.1 - v.2) / (1 - p - q)) := fun v hv ↦ by
  rw [closedForm2DPartialW_eq_piecewise4D]
  exact piecewise4D_eqOn_clD _ _ _ _ hp0 hq0 hpq
    (fun _ ↦ closedForm2DPartialW_boundary1 f hp0 (by linarith))
    (closedForm2DPartialW_boundary3 f hq0 hpq) (closedForm2DPartialW_boundary4 f hp0 hpq) v hv

private lemma closedForm2DPartialU_eqOn_clA (f : ℝ → ℝ) (p q : ℝ) :
    ∀ v ∈ clA p q, closedForm2DPartialU f p q v.1 v.2 = 0 := fun v hv ↦ by
  rw [closedForm2DPartialU_eq_piecewise4D]; exact piecewise4D_eqOn_clA _ _ _ _ v hv

private lemma closedForm2DPartialU_eqOn_clB (f : ℝ → ℝ) {p q : ℝ} (hp1 : p < 1) :
    ∀ v ∈ clB p q, closedForm2DPartialU f p q v.1 v.2 = 0 := fun v hv ↦ by
  rw [closedForm2DPartialU_eq_piecewise4D]
  exact piecewise4D_eqOn_clB _ _ _ _ hp1 (fun _ ↦ rfl) v hv

private lemma closedForm2DPartialU_eqOn_clC (f : ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clC p q, closedForm2DPartialU f p q v.1 v.2 =
      deriv f (v.2 / q) - deriv f ((1 - v.2) / (1 - q)) := fun v hv ↦ by
  rw [closedForm2DPartialU_eq_piecewise4D]
  exact piecewise4D_eqOn_clC _ _ _ _ hp0 hq0 hpq
    (fun _ ↦ closedForm2DPartialU_boundary2 f hq0 (by linarith)) v hv

private lemma closedForm2DPartialU_eqOn_clD (f : ℝ → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ v ∈ clD p q, closedForm2DPartialU f p q v.1 v.2 =
      deriv f (v.2 / q) - deriv f ((1 - v.1 - v.2) / (1 - p - q)) := fun v hv ↦ by
  rw [closedForm2DPartialU_eq_piecewise4D]
  exact piecewise4D_eqOn_clD _ _ _ _ hp0 hq0 hpq (fun _ ↦ rfl)
    (closedForm2DPartialU_boundary3 f hq0 hpq) (closedForm2DPartialU_boundary4 f hp0 hpq) v hv

/-- Global continuity of `closedForm2DPartialW` when `Continuous (deriv f)`. -/
theorem continuous_closedForm2DPartialW {f : ℝ → ℝ} (hf' : Continuous (deriv f))
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (fun v : ℝ × ℝ ↦ closedForm2DPartialW f p q v.1 v.2) := by
  rw [← continuousOn_univ]
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialW_eqOn_clA f p q v hv.2)
    (((hf'.comp (continuous_fst.div_const p)).sub
      (hf'.comp ((continuous_const.sub continuous_fst).div_const (1 - p)))).continuousOn.congr
      fun v hv ↦ closedForm2DPartialW_eqOn_clB f hp0 (by linarith) v hv.2)
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialW_eqOn_clC f hp0 hq0 hpq v hv.2)
    (((hf'.comp (continuous_fst.div_const p)).sub
      (hf'.comp (((continuous_const.sub continuous_fst).sub continuous_snd).div_const
        (1 - p - q)))).continuousOn.congr fun v hv ↦
      closedForm2DPartialW_eqOn_clD f hp0 hq0 hpq v hv.2)

/-- Global continuity of `closedForm2DPartialU` when `Continuous (deriv f)`. -/
theorem continuous_closedForm2DPartialU {f : ℝ → ℝ} (hf' : Continuous (deriv f))
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    Continuous (fun v : ℝ × ℝ ↦ closedForm2DPartialU f p q v.1 v.2) := by
  rw [← continuousOn_univ]
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialU_eqOn_clA f p q v hv.2)
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialU_eqOn_clB f (by linarith) v hv.2)
    (((hf'.comp (continuous_snd.div_const q)).sub
      (hf'.comp ((continuous_const.sub continuous_snd).div_const (1 - q)))).continuousOn.congr
      fun v hv ↦ closedForm2DPartialU_eqOn_clC f hp0 hq0 hpq v hv.2)
    (((hf'.comp (continuous_snd.div_const q)).sub
      (hf'.comp (((continuous_const.sub continuous_fst).sub continuous_snd).div_const
        (1 - p - q)))).continuousOn.congr fun v hv ↦
      closedForm2DPartialU_eqOn_clD f hp0 hq0 hpq v hv.2)

/-- Continuity of `closedForm2DPartialW` on `posMass2D` when `ContinuousOn (deriv f) (Set.Ioi 0)`.
-/
theorem continuousOn_closedForm2DPartialW_pos {f : ℝ → ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioi 0))
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContinuousOn (fun v : ℝ × ℝ ↦ closedForm2DPartialW f p q v.1 v.2) posMass2D := by
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialW_eqOn_clA f p q v hv.2) ?_
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialW_eqOn_clC f hp0 hq0 hpq v hv.2) ?_
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f (v.1 / p)) (posMass2D ∩ clB p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos hv.1.1 hp0)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f ((1 - v.1) / (1 - p)))
        (posMass2D ∩ clB p q) :=
      hf'.comp (by fun_prop) fun v hv ↦
        mem_Ioi.mpr (div_pos (by linarith [hv.1.2.1, hv.1.2.2]) (by linarith))
    exact (h1.sub h2).congr fun v hv ↦ closedForm2DPartialW_eqOn_clB f hp0 (by linarith) v hv.2
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f (v.1 / p)) (posMass2D ∩ clD p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos hv.1.1 hp0)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f ((1 - v.1 - v.2) / (1 - p - q)))
        (posMass2D ∩ clD p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos (by linarith [hv.1.2.2]) (by linarith))
    exact (h1.sub h2).congr fun v hv ↦ closedForm2DPartialW_eqOn_clD f hp0 hq0 hpq v hv.2

/-- Continuity of `closedForm2DPartialU` on `posMass2D` when `ContinuousOn (deriv f) (Set.Ioi 0)`.
-/
theorem continuousOn_closedForm2DPartialU_pos {f : ℝ → ℝ}
    (hf' : ContinuousOn (deriv f) (Set.Ioi 0))
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContinuousOn (fun v : ℝ × ℝ ↦ closedForm2DPartialU f p q v.1 v.2) posMass2D := by
  refine continuousOn_cl4 (by linarith) hq0
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialU_eqOn_clA f p q v hv.2)
    (continuousOn_const.congr fun v hv ↦ closedForm2DPartialU_eqOn_clB f (by linarith) v hv.2) ?_ ?_
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f (v.2 / q)) (posMass2D ∩ clC p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos hv.1.2.1 hq0)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f ((1 - v.2) / (1 - q)))
        (posMass2D ∩ clC p q) :=
      hf'.comp (by fun_prop) fun v hv ↦
        mem_Ioi.mpr (div_pos (by linarith [hv.1.1, hv.1.2.2]) (by linarith))
    exact (h1.sub h2).congr fun v hv ↦ closedForm2DPartialU_eqOn_clC f hp0 hq0 hpq v hv.2
  · have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f (v.2 / q)) (posMass2D ∩ clD p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos hv.1.2.1 hq0)
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ deriv f ((1 - v.1 - v.2) / (1 - p - q)))
        (posMass2D ∩ clD p q) :=
      hf'.comp (by fun_prop) fun v hv ↦ mem_Ioi.mpr (div_pos (by linarith [hv.1.2.2]) (by linarith))
    exact (h1.sub h2).congr fun v hv ↦ closedForm2DPartialU_eqOn_clD f hp0 hq0 hpq v hv.2

/-- Closed-cover Fréchet differentiability pasting helper: if finitely many closed sets `C k`
cover a neighborhood of `x`, `G = g k` on `C k`, `G' x = g' k x` whenever `x ∈ C k`, and
`HasFDerivAt (g k) (g' k x) x` whenever `x ∈ C k`, then `HasFDerivAt G (G' x) x`. -/
private lemma hasFDerivAt_of_closed_cover {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {ι : Type*} [Finite ι] {C : ι → Set E} (hC_closed : ∀ k, IsClosed (C k))
    {x : E} (hC_cover : (⋃ k, C k) ∈ 𝓝 x)
    {G : E → F'} {G' : E → E →L[ℝ] F'} {g : ι → E → F'} {g' : ι → E → E →L[ℝ] F'}
    (hG : ∀ k, ∀ y ∈ C k, G y = g k y)
    (hG' : ∀ k, x ∈ C k → G' x = g' k x)
    (hg : ∀ k, x ∈ C k → HasFDerivAt (g k) (g' k x) x) :
    HasFDerivAt G (G' x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hbranch : ∀ k : ι, ∀ᶠ y in 𝓝 x,
      x ∈ C k → ‖g k y - g k x - g' k x (y - x)‖ ≤ c * ‖y - x‖ := fun k ↦ by
    by_cases hx : x ∈ C k
    · filter_upwards [(hg k hx).isLittleO.bound hc] with y hy _ using hy
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hx
  have hnot : ∀ k : ι, ∀ᶠ y in 𝓝 x, x ∉ C k → y ∉ C k := fun k ↦ by
    by_cases hx : x ∈ C k
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hx h
    · filter_upwards [(hC_closed k).isOpen_compl.mem_nhds hx] with y hy _ using hy
  filter_upwards [hC_cover, Filter.eventually_all.2 hbranch, Filter.eventually_all.2 hnot] with
    y hy_cov hy_b hy_n
  obtain ⟨k, hyk⟩ := mem_iUnion.mp hy_cov
  have hxk : x ∈ C k := by_contra fun hnx ↦ hy_n k hnx hyk
  simpa [hG k y hyk, hG k x hxk, hG' k hxk] using hy_b k hxk

private lemma hasDerivAt_scaled_f {f : ℝ → ℝ} {a x : ℝ} (ha : a ≠ 0)
    (hf : DifferentiableAt ℝ f (x / a)) :
    HasDerivAt (fun t : ℝ ↦ a * f (t / a)) (deriv f (x / a)) x := by
  have hcomp := (hf.hasDerivAt.comp x ((hasDerivAt_id x).div_const a)).const_mul a
  have hderiv : a * (deriv f (x / a) * (1 / a)) = deriv f (x / a) := by field_simp [ha]
  simpa only [Function.comp_def, id_eq, hderiv] using hcomp

private lemma hasDerivAt_scaled_one_sub {f : ℝ → ℝ} {c x : ℝ} (hc : c ≠ 0)
    (hf : DifferentiableAt ℝ f ((1 - x) / c)) :
    HasDerivAt (fun t : ℝ ↦ c * f ((1 - t) / c)) (-deriv f ((1 - x) / c)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (1 - t) / c) (-(1 / c)) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub 1).div_const c
  have hcomp := (hf.hasDerivAt.comp x harg).const_mul c
  have hderiv : c * (deriv f ((1 - x) / c) * -(1 / c)) = -deriv f ((1 - x) / c) := by
    field_simp [hc]
  simpa only [Function.comp_def, hderiv] using hcomp

private lemma hasFDerivAt_branchB {f : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ × ℝ} (hf1 : DifferentiableAt ℝ f (v.1 / p))
    (hf2 : DifferentiableAt ℝ f ((1 - v.1) / (1 - p))) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ p * f (w.1 / p) + (1 - p) * f ((1 - w.1) / (1 - p)))
      ((deriv f (v.1 / p) - deriv f ((1 - v.1) / (1 - p))) • ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
  have h1d := (hasDerivAt_scaled_f hp0.ne' hf1).add
    (hasDerivAt_scaled_one_sub (sub_pos.mpr hp1).ne' hf2)
  have hf := h1d.comp_hasFDerivAt v (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rwa [← sub_eq_add_neg] at hf

private lemma hasFDerivAt_branchC {f : ℝ → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {v : ℝ × ℝ} (hf1 : DifferentiableAt ℝ f (v.2 / q))
    (hf2 : DifferentiableAt ℝ f ((1 - v.2) / (1 - q))) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ q * f (w.2 / q) + (1 - q) * f ((1 - w.2) / (1 - q)))
      ((deriv f (v.2 / q) - deriv f ((1 - v.2) / (1 - q))) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  have h1d := (hasDerivAt_scaled_f hq0.ne' hf1).add
    (hasDerivAt_scaled_one_sub (sub_pos.mpr hq1).ne' hf2)
  have hf := h1d.comp_hasFDerivAt v (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rwa [← sub_eq_add_neg] at hf

private lemma hasFDerivAt_branchD {f : ℝ → ℝ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) {v : ℝ × ℝ} (hfw : DifferentiableAt ℝ f (v.1 / p))
    (hfu : DifferentiableAt ℝ f (v.2 / q))
    (hfn : DifferentiableAt ℝ f ((1 - v.1 - v.2) / (1 - p - q))) :
    HasFDerivAt (fun w : ℝ × ℝ ↦
        p * f (w.1 / p) + q * f (w.2 / q) + (1 - p - q) * f ((1 - w.1 - w.2) / (1 - p - q)))
      ((deriv f (v.1 / p) - deriv f ((1 - v.1 - v.2) / (1 - p - q))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv f (v.2 / q) - deriv f ((1 - v.1 - v.2) / (1 - p - q))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  have hw := (hasDerivAt_scaled_f hp0.ne' hfw).comp_hasFDerivAt v
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hu := (hasDerivAt_scaled_f hq0.ne' hfu).comp_hasFDerivAt v
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hfn' : DifferentiableAt ℝ f ((1 - (v.1 + v.2)) / (1 - p - q)) := by
    simpa [sub_sub] using hfn
  have hL : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 + w.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) v :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hn := (hasDerivAt_scaled_one_sub (by linarith : 1 - p - q ≠ 0) hfn').comp_hasFDerivAt v hL
  have hfun : ((fun t ↦ p * f (t / p)) ∘ Prod.fst + (fun t ↦ q * f (t / q)) ∘ Prod.snd +
      (fun t ↦ (1 - p - q) * f ((1 - t) / (1 - p - q))) ∘ fun w : ℝ × ℝ ↦ w.1 + w.2) =
      fun w : ℝ × ℝ ↦ p * f (w.1 / p) + q * f (w.2 / q) +
        (1 - p - q) * f ((1 - w.1 - w.2) / (1 - p - q)) := by
    ext w; simp [Function.comp_def, sub_sub]
  have hder : deriv f (v.1 / p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv f (v.2 / q) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (-deriv f ((1 - (v.1 + v.2)) / (1 - p - q))) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (deriv f (v.1 / p) - deriv f ((1 - v.1 - v.2) / (1 - p - q))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv f (v.2 / q) - deriv f ((1 - v.1 - v.2) / (1 - p - q))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dw, du⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, sub_sub]
    ring
  rw [← hfun, ← hder]
  exact (hw.add hu).add hn

private def branchFn (f : ℝ → ℝ) (p q : ℝ) (k : Fin 4) : (ℝ × ℝ) → ℝ :=
  match k.val with
  | 0 => fun _ ↦ 0
  | 1 => fun w ↦ p * f (w.1 / p) + (1 - p) * f ((1 - w.1) / (1 - p))
  | 2 => fun w ↦ q * f (w.2 / q) + (1 - q) * f ((1 - w.2) / (1 - q))
  | _ => fun w ↦ p * f (w.1 / p) + q * f (w.2 / q) +
      (1 - p - q) * f ((1 - w.1 - w.2) / (1 - p - q))

private def branchFDeriv (f : ℝ → ℝ) (p q : ℝ) (k : Fin 4) : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ :=
  match k.val with
  | 0 => fun _ ↦ 0
  | 1 => fun w ↦ (deriv f (w.1 / p) - deriv f ((1 - w.1) / (1 - p))) •
      ContinuousLinearMap.fst ℝ ℝ ℝ
  | 2 => fun w ↦ (deriv f (w.2 / q) - deriv f ((1 - w.2) / (1 - q))) •
      ContinuousLinearMap.snd ℝ ℝ ℝ
  | _ => fun w ↦ (deriv f (w.1 / p) - deriv f ((1 - w.1 - w.2) / (1 - p - q))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (deriv f (w.2 / q) - deriv f ((1 - w.1 - w.2) / (1 - p - q))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_closedForm2D_core {f : ℝ → ℝ} (hf1 : f 1 = 0)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {v : ℝ × ℝ}
    (hfw : DifferentiableAt ℝ f (v.1 / p)) (hfw1 : DifferentiableAt ℝ f ((1 - v.1) / (1 - p)))
    (hfu : DifferentiableAt ℝ f (v.2 / q)) (hfu1 : DifferentiableAt ℝ f ((1 - v.2) / (1 - q)))
    (hfn : DifferentiableAt ℝ f ((1 - v.1 - v.2) / (1 - p - q))) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
      (closedForm2DPartialW f p q v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        closedForm2DPartialU f p q v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  have hcov : (⋃ k, cl4 p q k) = Set.univ :=
    eq_univ_iff_forall.mpr (mem_iUnion_cl4 (by linarith) hq0)
  refine hasFDerivAt_of_closed_cover (isClosed_cl4 p q) (by rw [hcov]; exact Filter.univ_mem)
    (G := fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
    (G' := fun w : ℝ × ℝ ↦ closedForm2DPartialW f p q w.1 w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      closedForm2DPartialU f p q w.1 w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (g := branchFn f p q) (g' := branchFDeriv f p q)
    (fun k w hw ↦ by
      fin_cases k <;> dsimp [branchFn]
      · exact closedForm2D_eqOn_clA f p q w hw
      · exact closedForm2D_eqOn_clB hf1 hp0 (by linarith) w hw
      · exact closedForm2D_eqOn_clC hf1 hp0 hq0 hpq w hw
      · exact closedForm2D_eqOn_clD hf1 hp0 hq0 hpq w hw)
    (fun k hk ↦ by
      fin_cases k <;> dsimp [branchFDeriv]
      · rw [closedForm2DPartialW_eqOn_clA f p q v hk, closedForm2DPartialU_eqOn_clA f p q v hk]
        simp
      · rw [closedForm2DPartialW_eqOn_clB f hp0 (by linarith) v hk,
          closedForm2DPartialU_eqOn_clB f (by linarith) v hk]
        simp
      · rw [closedForm2DPartialW_eqOn_clC f hp0 hq0 hpq v hk,
          closedForm2DPartialU_eqOn_clC f hp0 hq0 hpq v hk]
        simp
      · rw [closedForm2DPartialW_eqOn_clD f hp0 hq0 hpq v hk,
          closedForm2DPartialU_eqOn_clD f hp0 hq0 hpq v hk]
        rfl)
    (fun k _ ↦ by
      fin_cases k <;> dsimp [branchFn, branchFDeriv]
      · exact hasFDerivAt_const (0 : ℝ) v
      · exact hasFDerivAt_branchB hp0 (by linarith) hfw hfw1
      · exact hasFDerivAt_branchC hq0 (by linarith) hfu hfu1
      · exact hasFDerivAt_branchD hp0 hq0 hpq hfw hfu hfn)

/-- Global Fréchet differentiability of `closedForm2D` when `Differentiable ℝ f` and `f 1 = 0`. -/
theorem hasFDerivAt_closedForm2D {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : f 1 = 0)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (v : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
      (closedForm2DPartialW f p q v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        closedForm2DPartialU f p q v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) v :=
  hasFDerivAt_closedForm2D_core hf1 hp0 hq0 hpq (hf _) (hf _) (hf _) (hf _) (hf _)

/-- Global $C^1$ regularity of `closedForm2D` when `ContDiff ℝ 1 f` and `f 1 = 0`. -/
theorem contDiff_closedForm2D {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf1 : f 1 = 0)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiff ℝ 1 (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) := by
  rw [contDiff_one_iff_hasFDerivAt]
  have hf_diff : Differentiable ℝ f := hf.differentiable_one
  have hf_cont : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  refine ⟨fun v ↦ closedForm2DPartialW f p q v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      closedForm2DPartialU f p q v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_,
    hasFDerivAt_closedForm2D hf_diff hf1 hp0 hq0 hpq⟩
  exact ((continuous_closedForm2DPartialW hf_cont hp0 hq0 hpq).smul continuous_const).add
    ((continuous_closedForm2DPartialU hf_cont hp0 hq0 hpq).smul continuous_const)

/-- Fréchet differentiability of `closedForm2D` on `posMass2D` when `DifferentiableOn ℝ f
(Set.Ioi 0)` and `f 1 = 0`. -/
theorem hasFDerivAt_closedForm2D_of_pos {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {v : ℝ × ℝ} (hv : v ∈ posMass2D) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
      (closedForm2DPartialW f p q v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        closedForm2DPartialU f p q v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  rw [posMass2D_def] at hv
  have hd : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ f t :=
    fun ht ↦ (hf _ ht).differentiableAt (Ioi_mem_nhds ht)
  exact hasFDerivAt_closedForm2D_core hf1 hp0 hq0 hpq
    (hd (div_pos hv.1 hp0)) (hd (div_pos (by linarith [hv.2.1, hv.2.2]) (by linarith)))
    (hd (div_pos hv.2.1 hq0)) (hd (div_pos (by linarith [hv.1, hv.2.2]) (by linarith)))
    (hd (div_pos (by linarith [hv.2.2]) (by linarith)))

/-- $C^1$ regularity of `closedForm2D` on `posMass2D` when `ContDiffOn ℝ 1 f (Set.Ioi 0)` and
`f 1 = 0`. -/
theorem contDiffOn_closedForm2D_of_pos {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf1 : f 1 = 0) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiffOn ℝ 1 (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) posMass2D := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn isOpen_posMass2D.uniqueDiffOn]
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf.differentiableOn_one
  have hf_cont : ContinuousOn (deriv f) (Set.Ioi 0) :=
    hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  refine ⟨by simp,
    fun v ↦ closedForm2DPartialW f p q v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      closedForm2DPartialU f p q v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_,
    fun v hv ↦ (hasFDerivAt_closedForm2D_of_pos hf_diff hf1 hp0 hq0 hpq hv).hasFDerivWithinAt⟩
  rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
  exact ((continuousOn_closedForm2DPartialW_pos hf_cont hp0 hq0 hpq).smul continuousOn_const).add
    ((continuousOn_closedForm2DPartialU_pos hf_cont hp0 hq0 hpq).smul continuousOn_const)

private lemma hasFDerivAt_closedFormDist_of_2D {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    {W U : Finset ι} {p q : ℝ} {y : ι → ℝ}
    (h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (classMass W y, classMass U y)) :
    HasFDerivAt (closedFormDist f W U p q)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U) y := by
  cases nonempty_fintype ι
  let L : (ι → ℝ) →L[ℝ] ℝ × ℝ := (classMassCLM W).prod (classMassCLM U)
  have hLy : L y = (classMass W y, classMass U y) :=
    Prod.ext (classMassCLM_apply W y) (classMassCLM_apply U y)
  have h2' : HasFDerivAt (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (L y) := by rwa [hLy]
  have hcomp := h2'.comp y L.hasFDerivAt
  have hfun : (fun w : ℝ × ℝ ↦ closedForm2D f p q w.1 w.2) ∘ L = closedFormDist f W U p q := by
    ext z; simp [L, closedFormDist_def]
  have hder : (closedForm2DPartialW f p q (classMass W y) (classMass U y) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      closedForm2DPartialU f p q (classMass W y) (classMass U y) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) ∘SL L =
      closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U := by
    apply ContinuousLinearMap.ext; intro z; simp [L]
  rwa [hfun, hder] at hcomp

/-- Global Fréchet differentiability of `closedFormDist f W U p q` on `ι → ℝ` when
`Differentiable ℝ f` and `f 1 = 0`. -/
theorem hasFDerivAt_closedFormDist {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf1 : f 1 = 0) (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (y : ι → ℝ) :
    HasFDerivAt (closedFormDist f W U p q)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U) y :=
  hasFDerivAt_closedFormDist_of_2D
    (hasFDerivAt_closedForm2D hf hf1 hp0 hq0 hpq (classMass W y, classMass U y))

/-- Global $C^1$ regularity of `closedFormDist f W U p q` on `ι → ℝ` when `ContDiff ℝ 1 f` and
`f 1 = 0`. -/
theorem contDiff_closedFormDist {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : f 1 = 0) (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiff ℝ 1 (closedFormDist f W U p q) := by
  rw [show closedFormDist f W U p q =
    (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) ∘ ((classMassCLM W).prod (classMassCLM U)) from
      funext fun y ↦ by simp [closedFormDist_def]]
  exact (contDiff_closedForm2D hf hf1 hp0 hq0 hpq).comp_continuousLinearMap

/-- **Theorem 2.2 (Part 2, global $C^2$-generator case)**: if `f` is twice continuously
differentiable (`ContDiff ℝ 2 f`) with `f 1 = 0`, then `closedFormDist f W U p q` is $C^1$ on all
of `ι → ℝ`. -/
theorem contDiff_closedFormDist_of_contDiff_two {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf1 : f 1 = 0) (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiff ℝ 1 (closedFormDist f W U p q) :=
  contDiff_closedFormDist (hf.of_le (by norm_num)) hf1 W U hp0 hq0 hpq

private lemma hasDerivAt_update {ι : Type*} [Finite ι] [DecidableEq ι] (y : ι → ℝ) (i : ι) :
    HasDerivAt (Function.update y i) (Pi.single i (1 : ℝ)) (y i) := by
  cases nonempty_fintype ι
  have hfun : (fun t : ℝ ↦ (t - y i) • Pi.single i (1 : ℝ) + y) = Function.update y i := by
    ext t j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hder :=
    (((hasDerivAt_id (y i)).sub_const (y i)).smul_const (Pi.single i (1 : ℝ))).add_const y
  rw [one_smul] at hder
  dsimp only [id_eq] at hder
  rwa [hfun] at hder

private lemma classMassCLM_single {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    classMassCLM S (Pi.single i (1 : ℝ)) = if i ∈ S then 1 else 0 := by
  rw [classMassCLM_apply, classMass_def]
  simp

private lemma hasDerivAt_closedFormDist_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} {W U : Finset ι} {p q : ℝ} {y : ι → ℝ} (i : ι)
    (hf : HasFDerivAt (closedFormDist f W U p q)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U) y) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t))
      ((if i ∈ W then closedForm2DPartialW f p q (classMass W y) (classMass U y) else 0) +
       (if i ∈ U then closedForm2DPartialU f p q (classMass W y) (classMass U y) else 0))
      (y i) := by
  cases nonempty_fintype ι
  have hcomp := hf.comp_hasDerivAt_of_eq (y i) (hasDerivAt_update y i)
    (Function.update_eq_self i y).symm
  have hval : (closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
      closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U)
      (Pi.single i (1 : ℝ)) =
      (if i ∈ W then closedForm2DPartialW f p q (classMass W y) (classMass U y) else 0) +
      (if i ∈ U then closedForm2DPartialU f p q (classMass W y) (classMass U y) else 0) := by
    rw [add_apply, smul_apply, smul_apply, classMassCLM_single, classMassCLM_single]
    simp
  rwa [hval] at hcomp

/-- Coordinate partial derivative of `closedFormDist` with respect to a desirable class `i ∈ W`
(Eq. 21). -/
theorem hasDerivAt_closedFormDist_desirable {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (y : ι → ℝ) {i : ι} (hi : i ∈ W) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t))
      (closedForm2DPartialW f p q (classMass W y) (classMass U y)) (y i) := by
  have hiU : i ∉ U := fun h ↦ hWU i hi h
  simpa [hi, hiU] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist hf hf1 W U hp0 hq0 hpq y)

/-- Coordinate partial derivative of `closedFormDist` with respect to an undesirable class `i ∈ U`
(Eq. 22). -/
theorem hasDerivAt_closedFormDist_undesirable {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (y : ι → ℝ) {i : ι} (hi : i ∈ U) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t))
      (closedForm2DPartialU f p q (classMass W y) (classMass U y)) (y i) := by
  have hiW : i ∉ W := fun h ↦ hWU i h hi
  simpa [hi, hiW] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist hf hf1 W U hp0 hq0 hpq y)

/-- Coordinate partial derivative of `closedFormDist` with respect to a neutral class `i ∈
neutralClasses W U` vanishes identically. -/
theorem hasDerivAt_closedFormDist_neutral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : f 1 = 0) {W U : Finset ι}
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (y : ι → ℝ) {i : ι} (hi : i ∈ neutralClasses W U) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t)) 0 (y i) := by
  obtain ⟨hiW, hiU⟩ := mem_neutralClasses_iff.mp hi
  simpa [hiW, hiU] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist hf hf1 W U hp0 hq0 hpq y)

/-- Fréchet differentiability of `closedFormDist` on the open positive-mass locus when `f` is
differentiable on `(0, ∞)` with `f 1 = 0`. -/
theorem hasFDerivAt_closedFormDist_of_pos {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0) (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {y : ι → ℝ}
    (hy : y ∈ {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧
      classMass W y + classMass U y < 1}) :
    HasFDerivAt (closedFormDist f W U p q)
      (closedForm2DPartialW f p q (classMass W y) (classMass U y) • classMassCLM W +
        closedForm2DPartialU f p q (classMass W y) (classMass U y) • classMassCLM U) y :=
  hasFDerivAt_closedFormDist_of_2D
    (hasFDerivAt_closedForm2D_of_pos hf hf1 hp0 hq0 hpq (v := (classMass W y, classMass U y)) hy)

/-- Coordinate partial derivative of `closedFormDist` on the open positive-mass locus for `i ∈ W`
when `DifferentiableOn ℝ f (Set.Ioi 0)` and `f 1 = 0`. -/
theorem hasDerivAt_closedFormDist_desirable_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {y : ι → ℝ}
    (hy : y ∈ {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧
      classMass W y + classMass U y < 1})
    {i : ι} (hi : i ∈ W) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t))
      (closedForm2DPartialW f p q (classMass W y) (classMass U y)) (y i) := by
  have hiU : i ∉ U := fun h ↦ hWU i hi h
  simpa [hi, hiU] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist_of_pos hf hf1 W U hp0 hq0 hpq hy)

/-- Coordinate partial derivative of `closedFormDist` on the open positive-mass locus for `i ∈ U`
when `DifferentiableOn ℝ f (Set.Ioi 0)` and `f 1 = 0`. -/
theorem hasDerivAt_closedFormDist_undesirable_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0) {W U : Finset ι}
    (hWU : ∀ j, j ∈ W → j ∈ U → False) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {y : ι → ℝ}
    (hy : y ∈ {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧
      classMass W y + classMass U y < 1})
    {i : ι} (hi : i ∈ U) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t))
      (closedForm2DPartialU f p q (classMass W y) (classMass U y)) (y i) := by
  have hiW : i ∉ W := fun h ↦ hWU i h hi
  simpa [hi, hiW] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist_of_pos hf hf1 W U hp0 hq0 hpq hy)

/-- Coordinate partial derivative of `closedFormDist` on the open positive-mass locus for neutral
classes `i ∈ neutralClasses W U`. -/
theorem hasDerivAt_closedFormDist_neutral_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0) {W U : Finset ι}
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {y : ι → ℝ}
    (hy : y ∈ {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧
      classMass W y + classMass U y < 1})
    {i : ι} (hi : i ∈ neutralClasses W U) :
    HasDerivAt (fun t ↦ closedFormDist f W U p q (Function.update y i t)) 0 (y i) := by
  obtain ⟨hiW, hiU⟩ := mem_neutralClasses_iff.mp hi
  simpa [hiW, hiU] using
    hasDerivAt_closedFormDist_coord i (hasFDerivAt_closedFormDist_of_pos hf hf1 W U hp0 hq0 hpq hy)

/-- **Open positive-simplex $C^1$ theorem**: whenever `ContDiffOn ℝ 1 f (Set.Ioi 0)` and
`f 1 = 0`, `closedFormDist f W U p q` is $C^1$ (`ContDiffOn ℝ 1`) on the open set
`{y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1}`. -/
theorem contDiffOn_closedFormDist_of_pos {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf1 : f 1 = 0) (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiffOn ℝ 1 (closedFormDist f W U p q)
      {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1} := by
  have hpre : ((classMassCLM W).prod (classMassCLM U)) ⁻¹' posMass2D =
      {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1} := by
    ext y
    simp [posMass2D_def]
  rw [← hpre, show closedFormDist f W U p q =
    (fun v : ℝ × ℝ ↦ closedForm2D f p q v.1 v.2) ∘ ((classMassCLM W).prod (classMassCLM U)) from
      funext fun y ↦ by simp [closedFormDist_def]]
  exact (contDiffOn_closedForm2D_of_pos hf hf1 hp0 hq0 hpq).comp_continuousLinearMap _

/-- **Open positive-simplex $C^1$ regularity for KL divergence**: for `f(t) = t * Real.log t`,
`closedFormDist f W U p q` is $C^1$ (`ContDiffOn ℝ 1`) on the open positive-mass locus
`{y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1}`. -/
theorem contDiffOn_closedFormDist_kl {ι : Type*} [Fintype ι] (W U : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ContDiffOn ℝ 1 (closedFormDist (fun t : ℝ ↦ t * Real.log t) W U p q)
      {y : ι → ℝ | 0 < classMass W y ∧ 0 < classMass U y ∧ classMass W y + classMass U y < 1} := by
  have hf : ContDiffOn ℝ 1 (fun t : ℝ ↦ t * Real.log t) (Set.Ioi 0) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  exact contDiffOn_closedFormDist_of_pos hf (by norm_num) W U hp0 hq0 hpq

/-- Concrete three-class witness confirming joint satisfiability of the open positive-simplex
$C^1$ KL regularity theorem on `Convexity.StdSimplex ℝ (Fin 3)`. -/
theorem exists_fin_three_contDiffAt_closedFormDist_kl :
    ∃ y : StdSimplex ℝ (Fin 3),
      0 < classMass ({0} : Finset (Fin 3)) y.weights ∧
      0 < classMass ({1} : Finset (Fin 3)) y.weights ∧
      classMass ({0} : Finset (Fin 3)) y.weights +
        classMass ({1} : Finset (Fin 3)) y.weights < 1 ∧
      ContDiffAt ℝ 1 (closedFormDist (fun t : ℝ ↦ t * Real.log t) {0} {1} (1 / 2) (1 / 4))
        y.weights := by
  let p_vec : Fin 3 → ℝ := ![1 / 8, 1 / 2, 3 / 8]
  have hp_prob : IsProbDist p_vec := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p_vec], by norm_num [p_vec]⟩
  let y := probDistToSimplex hp_prob
  have hy_mem : (y.weights : Fin 3 → ℝ) ∈
      {z : Fin 3 → ℝ | 0 < classMass ({0} : Finset (Fin 3)) z ∧
        0 < classMass ({1} : Finset (Fin 3)) z ∧
        classMass ({0} : Finset (Fin 3)) z + classMass ({1} : Finset (Fin 3)) z < 1} := by
    rw [mem_ofPred_eq, coe_weights_probDistToSimplex, classMass_singleton, classMass_singleton]
    norm_num [p_vec]
  have hopen : IsOpen {z : Fin 3 → ℝ | 0 < classMass ({0} : Finset (Fin 3)) z ∧
      0 < classMass ({1} : Finset (Fin 3)) z ∧
      classMass ({0} : Finset (Fin 3)) z + classMass ({1} : Finset (Fin 3)) z < 1} := by
    have hpre : ((classMassCLM ({0} : Finset (Fin 3))).prod (classMassCLM {1})) ⁻¹' posMass2D =
        {z : Fin 3 → ℝ | 0 < classMass ({0} : Finset (Fin 3)) z ∧
          0 < classMass ({1} : Finset (Fin 3)) z ∧
          classMass ({0} : Finset (Fin 3)) z + classMass ({1} : Finset (Fin 3)) z < 1} := by
      ext z; simp [posMass2D_def]
    rw [← hpre]
    exact isOpen_posMass2D.preimage ((classMassCLM _).prod (classMassCLM _)).continuous
  exact ⟨y, hy_mem.1, hy_mem.2.1, hy_mem.2.2,
    (contDiffOn_closedFormDist_kl ({0} : Finset (Fin 3)) {1} (by norm_num) (by norm_num)
      (by norm_num)).contDiffAt (hopen.mem_nhds hy_mem)⟩

end PartialDerivativesAndC1

end Papers.arxiv_2405_11195
