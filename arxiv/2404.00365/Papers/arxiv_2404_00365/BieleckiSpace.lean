module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bielecki Weighted Function Space and Causal Lipschitz Information

This module formalizes Appendix 1 (completeness of the compact age-time continuous function space
under Bielecki's exponentially weighted supremum metric and the closed nonnegative epidemic domain)
and the causal Lipschitz information functional condition used in Section 3.3 of Ghosh, Banerjee,
and Volpert, *"An age-distributed immuno-epidemiological model with information-based vaccination
decision"* (`arXiv:2404.00365v1`).

## Main declarations

* Compact age-time domain and Bielecki weighted continuous map space:
  `AgeTimeDomain`, `WeightedContinuousMap`, `WeightedContinuousMap.eval`,
  `WeightedContinuousMap.eval_def`, `WeightedContinuousMap.eval_of_mem`,
  `WeightedContinuousMap.continuous_eval`, `WeightedContinuousMap.continuousOn_eval`,
  `WeightedContinuousMap.ofContinuousOn`, `WeightedContinuousMap.ofContinuousOn_eval`,
  `WeightedContinuousMap.ext_eval`, `weightedEquivContinuousMap`.
* Metric estimates, metric equivalence, and completeness:
  `exp_neg_mul_abs_sub_le_dist`, `abs_sub_le_exp_mul_dist`, `dist_le_of_exp_neg_mul_abs_sub_le`,
  `exp_neg_mul_abs_sub_eval_le_dist`, `abs_sub_eval_le_exp_mul_dist`,
  `dist_le_of_exp_neg_mul_abs_sub_eval_le`, `dist_eq_sSup`, `dist_eq_sSup_eval`,
  `dist_le_dist_toContinuousMap`, `exp_neg_mul_dist_toContinuousMap_le_dist`.
* Closed epidemic domain:
  `EpidemicDomain`, `epidemicDomain_def`, `epidemicDomain_iff`, `isClosed_epidemicDomain`,
  `completeSpace_epidemicDomain`, `nonempty_epidemicDomain`, `nonempty_epidemicDomain_of_nonneg`.
* Causal Lipschitz information functional:
  `IsCausalLipschitzInfo`, `isCausalLipschitzInfo_def`, `isCausalLipschitzInfo_iff`,
  `IsCausalLipschitzInfo.nonneg`, `IsCausalLipschitzInfo.continuousOn`,
  `IsCausalLipschitzInfo.lipschitz`, `IsCausalLipschitzInfo.congr`,
  `isCausalLipschitzInfo_pointwise`, `IsCausalLipschitzInfo.abs_sub_le_exp_mul_dist`.

## Source correspondence

* Appendix 1: completeness of `(M, d)` (`WeightedContinuousMap`, `EpidemicDomain`,
  `dist_le_dist_toContinuousMap`, `exp_neg_mul_dist_toContinuousMap_le_dist`,
  `completeSpace_epidemicDomain`).
* Section 3.3 (`\eqref{eqn_mt}`, `\eqref{lipschitz_11}`–`\eqref{lipschitz_2}`):
  `IsCausalLipschitzInfo`, `isCausalLipschitzInfo_pointwise`,
  `IsCausalLipschitzInfo.abs_sub_le_exp_mul_dist`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2404_00365

/-! ### Appendix 1: Bielecki Weighted Continuous Function Space -/

section WeightedSpace

/-- Compact age-time domain `[0, A_max] × [0, T]`. -/
abbrev AgeTimeDomain (A_max T : ℝ) : Type := ↥(Set.Icc 0 A_max ×ˢ Set.Icc 0 T)

local instance instCompactSpaceAgeTimeDomain (A_max T : ℝ) :
    CompactSpace (AgeTimeDomain A_max T) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

/-- Continuous real-valued functions on `[0, A_max] × [0, T]` equipped with the Bielecki
exponentially weighted supremum metric `sup_{(a,t)} exp (-δ * t) * |f(a,t) - g(a,t)|`. -/
@[ext]
structure WeightedContinuousMap (A_max T δ : ℝ) where
  /-- Underlying continuous map on the compact age-time rectangle. -/
  toContinuousMap : C(AgeTimeDomain A_max T, ℝ)

/-- Function coercion for `WeightedContinuousMap` via its underlying `ContinuousMap`. -/
instance instCoeFunWeightedContinuousMap (A_max T δ : ℝ) :
    CoeFun (WeightedContinuousMap A_max T δ) fun _ ↦ AgeTimeDomain A_max T → ℝ where
  coe f := f.toContinuousMap

/-- Zero element of `WeightedContinuousMap`. -/
instance instZeroWeightedContinuousMap (A_max T δ : ℝ) :
    Zero (WeightedContinuousMap A_max T δ) where
  zero := ⟨0⟩

@[simp]
theorem WeightedContinuousMap.zero_apply {A_max T δ : ℝ} (p : AgeTimeDomain A_max T) :
    (0 : WeightedContinuousMap A_max T δ) p = 0 :=
  rfl

/-- Totalized evaluation of a `WeightedContinuousMap` on `ℝ × ℝ` via metric projection onto
`[0, A_max] × [0, T]`, avoiding junk values outside the domain. -/
noncomputable def WeightedContinuousMap.eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f : WeightedContinuousMap A_max T δ) (a t : ℝ) : ℝ :=
  f.toContinuousMap ⟨(Set.projIcc 0 A_max hA a, Set.projIcc 0 T hT t),
    ⟨(Set.projIcc 0 A_max hA a).2, (Set.projIcc 0 T hT t).2⟩⟩

/-- Definitional equality for `WeightedContinuousMap.eval`. -/
theorem WeightedContinuousMap.eval_def {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f : WeightedContinuousMap A_max T δ) (a t : ℝ) :
    f.eval hA hT a t =
      f.toContinuousMap ⟨(Set.projIcc 0 A_max hA a, Set.projIcc 0 T hT t),
        ⟨(Set.projIcc 0 A_max hA a).2, (Set.projIcc 0 T hT t).2⟩⟩ :=
  rfl

/-- Evaluation of `WeightedContinuousMap.eval` at points inside `[0, A_max] × [0, T]`. -/
@[simp]
theorem WeightedContinuousMap.eval_of_mem {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f : WeightedContinuousMap A_max T δ) {a t : ℝ}
    (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    f.eval hA hT a t = f ⟨(a, t), ⟨ha, ht⟩⟩ := by
  simp [WeightedContinuousMap.eval, Set.projIcc_of_mem hA ha, Set.projIcc_of_mem hT ht]

@[simp]
theorem WeightedContinuousMap.zero_eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (a t : ℝ) :
    (0 : WeightedContinuousMap A_max T δ).eval hA hT a t = 0 :=
  rfl

/-- Joint continuity on `ℝ × ℝ` of `WeightedContinuousMap.eval`. -/
theorem WeightedContinuousMap.continuous_eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f : WeightedContinuousMap A_max T δ) :
    Continuous (Function.uncurry (f.eval hA hT)) := by
  let projMap : ℝ × ℝ → AgeTimeDomain A_max T := fun p ↦
    ⟨(Set.projIcc 0 A_max hA p.1, Set.projIcc 0 T hT p.2),
      ⟨(Set.projIcc 0 A_max hA p.1).2, (Set.projIcc 0 T hT p.2).2⟩⟩
  have hproj : Continuous projMap :=
    (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)).subtype_mk _
  exact f.toContinuousMap.continuous.comp hproj

/-- Joint continuity on `[0, A_max] × [0, T]` of `WeightedContinuousMap.eval`. -/
theorem WeightedContinuousMap.continuousOn_eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f : WeightedContinuousMap A_max T δ) :
    ContinuousOn (Function.uncurry (f.eval hA hT)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  (f.continuous_eval hA hT).continuousOn

/-- Construct a `WeightedContinuousMap` from a function jointly continuous on
`[0, A_max] × [0, T]`. -/
noncomputable def WeightedContinuousMap.ofContinuousOn {A_max T : ℝ} (δ : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) :
    WeightedContinuousMap A_max T δ :=
  ⟨⟨fun p ↦ g p.1.1 p.1.2, hg.comp_continuous continuous_subtype_val fun p ↦ p.2⟩⟩

/-- Evaluation of `WeightedContinuousMap.ofContinuousOn` at interior/boundary domain points. -/
theorem WeightedContinuousMap.ofContinuousOn_eval {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (δ : ℝ) {g : ℝ → ℝ → ℝ} (hg : ContinuousOn g.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    (WeightedContinuousMap.ofContinuousOn δ hg).eval hA hT a t = g a t := by
  rw [WeightedContinuousMap.eval_of_mem hA hT _ ha ht]
  rfl

/-- Extensionality for `WeightedContinuousMap` via `eval` on `[0, A_max] × [0, T]`. -/
theorem WeightedContinuousMap.ext_eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {f g : WeightedContinuousMap A_max T δ}
    (h : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, f.eval hA hT a t = g.eval hA hT a t) :
    f = g := by
  ext ⟨⟨a, t⟩, ha, ht⟩
  simpa [ha, ht] using h a ha t ht

/-- Equivalence between `WeightedContinuousMap A_max T δ` and `C(AgeTimeDomain A_max T, ℝ)` via
multiplication by the Bielecki exponential weight `exp (-δ * t)`. -/
noncomputable def weightedEquivContinuousMap (A_max T δ : ℝ) :
    WeightedContinuousMap A_max T δ ≃ C(AgeTimeDomain A_max T, ℝ) where
  toFun f :=
    { toFun := fun p ↦ Real.exp (-δ * p.1.2) * f p
      continuous_toFun :=
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_snd.comp continuous_subtype_val))).mul f.toContinuousMap.continuous }
  invFun g :=
    ⟨{ toFun := fun p ↦ Real.exp (δ * p.1.2) * g p
       continuous_toFun :=
         (Real.continuous_exp.comp (continuous_const.mul
           (continuous_snd.comp continuous_subtype_val))).mul g.continuous }⟩
  left_inv f := by
    ext p
    dsimp
    have hsum : δ * p.1.2 + -δ * p.1.2 = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul]
  right_inv g := by
    ext p
    dsimp
    have hsum : -δ * p.1.2 + δ * p.1.2 = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul]

/-- Bielecki exponentially weighted supremum metric on `WeightedContinuousMap`. -/
noncomputable instance instMetricSpaceWeightedContinuousMap (A_max T δ : ℝ) :
    MetricSpace (WeightedContinuousMap A_max T δ) :=
  MetricSpace.induced (weightedEquivContinuousMap A_max T δ)
    (weightedEquivContinuousMap A_max T δ).injective inferInstance

private lemma dist_weighted_eq {A_max T δ : ℝ} (f g : WeightedContinuousMap A_max T δ) :
    dist f g = dist (weightedEquivContinuousMap A_max T δ f)
      (weightedEquivContinuousMap A_max T δ g) :=
  rfl

private lemma dist_weighted_apply_eq {A_max T δ : ℝ} (f g : WeightedContinuousMap A_max T δ)
    (p : AgeTimeDomain A_max T) :
    dist (weightedEquivContinuousMap A_max T δ f p)
      (weightedEquivContinuousMap A_max T δ g p) =
      Real.exp (-δ * p.1.2) * |f p - g p| := by
  rw [Real.dist_eq]
  dsimp [weightedEquivContinuousMap]
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Pointwise weighted difference bound by the Bielecki distance. -/
theorem exp_neg_mul_abs_sub_le_dist {A_max T δ : ℝ}
    (f g : WeightedContinuousMap A_max T δ) (p : AgeTimeDomain A_max T) :
    Real.exp (-δ * p.1.2) * |f p - g p| ≤ dist f g := by
  rw [← dist_weighted_apply_eq, dist_weighted_eq]
  exact ContinuousMap.dist_apply_le_dist p

/-- Pointwise difference bound in terms of the Bielecki distance and exponential growth factor. -/
theorem abs_sub_le_exp_mul_dist {A_max T δ : ℝ}
    (f g : WeightedContinuousMap A_max T δ) (p : AgeTimeDomain A_max T) :
    |f p - g p| ≤ Real.exp (δ * p.1.2) * dist f g := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_abs_sub_le_dist f g p)
    (Real.exp_pos (δ * p.1.2)).le
  have hsum : δ * p.1.2 + -δ * p.1.2 = 0 := by ring
  rwa [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul] at h

/-- Upper bound on the Bielecki distance from a uniform pointwise weighted estimate. -/
theorem dist_le_of_exp_neg_mul_abs_sub_le {A_max T δ : ℝ}
    {f g : WeightedContinuousMap A_max T δ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : AgeTimeDomain A_max T, Real.exp (-δ * p.1.2) * |f p - g p| ≤ C) :
    dist f g ≤ C := by
  rw [dist_weighted_eq, ContinuousMap.dist_le hC]
  intro p
  rw [dist_weighted_apply_eq]
  exact h p

/-- Pointwise weighted difference bound using `WeightedContinuousMap.eval`. -/
theorem exp_neg_mul_abs_sub_eval_le_dist {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f g : WeightedContinuousMap A_max T δ) {a t : ℝ}
    (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    Real.exp (-δ * t) * |f.eval hA hT a t - g.eval hA hT a t| ≤ dist f g := by
  rw [f.eval_of_mem hA hT ha ht, g.eval_of_mem hA hT ha ht]
  exact exp_neg_mul_abs_sub_le_dist f g ⟨(a, t), ⟨ha, ht⟩⟩

/-- Pointwise difference bound using `WeightedContinuousMap.eval`. -/
theorem abs_sub_eval_le_exp_mul_dist {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f g : WeightedContinuousMap A_max T δ) {a t : ℝ}
    (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    |f.eval hA hT a t - g.eval hA hT a t| ≤ Real.exp (δ * t) * dist f g := by
  rw [f.eval_of_mem hA hT ha ht, g.eval_of_mem hA hT ha ht]
  exact abs_sub_le_exp_mul_dist f g ⟨(a, t), ⟨ha, ht⟩⟩

/-- Upper bound on the Bielecki distance from a pointwise weighted estimate via `eval`. -/
theorem dist_le_of_exp_neg_mul_abs_sub_eval_le {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    {f g : WeightedContinuousMap A_max T δ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
      Real.exp (-δ * t) * |f.eval hA hT a t - g.eval hA hT a t| ≤ C) :
    dist f g ≤ C :=
  dist_le_of_exp_neg_mul_abs_sub_le hC fun ⟨⟨a, t⟩, ha, ht⟩ ↦ by
    simpa [ha, ht] using h a ha t ht

/-- Supremum characterization of the Bielecki distance on `WeightedContinuousMap`. -/
theorem dist_eq_sSup {A_max T δ : ℝ} (f g : WeightedContinuousMap A_max T δ) :
    dist f g =
      sSup (Set.range fun p : AgeTimeDomain A_max T ↦
        Real.exp (-δ * p.1.2) * |f p - g p|) := by
  rw [dist_weighted_eq, ContinuousMap.dist_eq_iSup]
  simp only [dist_weighted_apply_eq, iSup]

/-- Supremum characterization of the Bielecki distance via `WeightedContinuousMap.eval`. -/
theorem dist_eq_sSup_eval {A_max T δ : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T)
    (f g : WeightedContinuousMap A_max T δ) :
    dist f g =
      sSup {r : ℝ | ∃ a ∈ Set.Icc 0 A_max, ∃ t ∈ Set.Icc 0 T,
        r = Real.exp (-δ * t) * |f.eval hA hT a t - g.eval hA hT a t|} := by
  rw [dist_eq_sSup]
  congr 1
  ext r
  simp only [Set.mem_range, Subtype.exists, Set.mem_prod, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, t, ⟨ha, ht⟩, rfl⟩
    exact ⟨a, ha, t, ht, by simp [ha, ht]⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨a, t, ⟨ha, ht⟩, by simp [ha, ht]⟩

/-- Comparison between the Bielecki weighted metric and the uniform metric (`d ≤ d_sup`). -/
theorem dist_le_dist_toContinuousMap {A_max T δ : ℝ} (hδ : 0 ≤ δ)
    (f g : WeightedContinuousMap A_max T δ) :
    dist f g ≤ dist f.toContinuousMap g.toContinuousMap := by
  refine dist_le_of_exp_neg_mul_abs_sub_le dist_nonneg fun p ↦ ?_
  have hexp : Real.exp (-δ * p.1.2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) p.2.2.1)
  have hdist : |f p - g p| ≤ dist f.toContinuousMap g.toContinuousMap := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap)
      (g := g.toContinuousMap) p
  calc
    Real.exp (-δ * p.1.2) * |f p - g p|
        ≤ 1 * dist f.toContinuousMap g.toContinuousMap :=
          mul_le_mul hexp hdist (abs_nonneg _) zero_le_one
    _ = dist f.toContinuousMap g.toContinuousMap := one_mul _

/-- Comparison between the uniform metric and the Bielecki weighted metric
(`exp (-δ * T) * d_sup ≤ d`). -/
theorem exp_neg_mul_dist_toContinuousMap_le_dist {A_max T δ : ℝ} (hδ : 0 ≤ δ)
    (f g : WeightedContinuousMap A_max T δ) :
    Real.exp (-δ * T) * dist f.toContinuousMap g.toContinuousMap ≤ dist f g := by
  have hsup : dist f.toContinuousMap g.toContinuousMap ≤ Real.exp (δ * T) * dist f g := by
    rw [ContinuousMap.dist_le (mul_nonneg (Real.exp_pos _).le dist_nonneg)]
    intro p
    rw [Real.dist_eq]
    have hexp : Real.exp (δ * p.1.2) ≤ Real.exp (δ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left p.2.2.2 hδ)
    exact (abs_sub_le_exp_mul_dist f g p).trans
      (mul_le_mul_of_nonneg_right hexp dist_nonneg)
  have hmul := mul_le_mul_of_nonneg_left hsup (Real.exp_pos (-δ * T)).le
  have hsum : -δ * T + δ * T = 0 := by ring
  rwa [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul] at hmul

/-- Completeness of `WeightedContinuousMap` under the Bielecki weighted metric. -/
instance instCompleteSpaceWeightedContinuousMap (A_max T δ : ℝ) :
    CompleteSpace (WeightedContinuousMap A_max T δ) := by
  have : CompleteSpace C(AgeTimeDomain A_max T, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (AgeTimeDomain A_max T) ℝ).completeSpace
  have hunif : IsUniformInducing (weightedEquivContinuousMap A_max T δ) := ⟨rfl⟩
  rw [completeSpace_iff_isComplete_range hunif,
    (weightedEquivContinuousMap A_max T δ).surjective.range_eq]
  exact isComplete_univ

/-- Closed domain `M` of nonnegative continuous functions bounded above by `S₀(a) + I₀(a)`. -/
def EpidemicDomain {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ) (S₀ I₀ : ℝ → ℝ) :
    Set (WeightedContinuousMap A_max T δ) :=
  {Φ | ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
    0 ≤ Φ.eval hA hT a t ∧ Φ.eval hA hT a t ≤ S₀ a + I₀ a}

/-- Definitional equality for `EpidemicDomain`. -/
theorem epidemicDomain_def {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    (S₀ I₀ : ℝ → ℝ) :
    EpidemicDomain hA hT δ S₀ I₀ =
      {Φ | ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        0 ≤ Φ.eval hA hT a t ∧ Φ.eval hA hT a t ≤ S₀ a + I₀ a} :=
  rfl

/-- Unfolding lemma for `EpidemicDomain`. -/
@[simp, grind =]
theorem epidemicDomain_iff {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    (S₀ I₀ : ℝ → ℝ) (Φ : WeightedContinuousMap A_max T δ) :
    Φ ∈ EpidemicDomain hA hT δ S₀ I₀ ↔
      ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T,
        0 ≤ Φ.eval hA hT a t ∧ Φ.eval hA hT a t ≤ S₀ a + I₀ a :=
  Iff.rfl

/-- `EpidemicDomain` is closed in `WeightedContinuousMap A_max T δ`. -/
theorem isClosed_epidemicDomain {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    (S₀ I₀ : ℝ → ℝ) :
    IsClosed (EpidemicDomain hA hT δ S₀ I₀) := by
  have heq : EpidemicDomain hA hT δ S₀ I₀ =
      ⋂ a ∈ Set.Icc 0 A_max, ⋂ t ∈ Set.Icc 0 T,
        {Φ : WeightedContinuousMap A_max T δ |
          Φ.eval hA hT a t ∈ Set.Icc 0 (S₀ a + I₀ a)} := by
    ext Φ
    simp only [epidemicDomain_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [heq]
  refine isClosed_biInter fun a ha ↦ isClosed_biInter fun t ht ↦ ?_
  let p : AgeTimeDomain A_max T := ⟨(a, t), ⟨ha, ht⟩⟩
  have heval_cont : Continuous fun Φ : WeightedContinuousMap A_max T δ ↦ Φ.eval hA hT a t := by
    have h1 : Continuous fun Φ : WeightedContinuousMap A_max T δ ↦
        weightedEquivContinuousMap A_max T δ Φ p :=
      (LipschitzWith.of_dist_le_mul (K := 1) (f := fun f : C(AgeTimeDomain A_max T, ℝ) ↦ f p)
        fun f g ↦ by
          rw [NNReal.coe_one, one_mul]
          exact ContinuousMap.dist_apply_le_dist p).continuous.comp continuous_induced_dom
    have h2 : Continuous fun Φ : WeightedContinuousMap A_max T δ ↦
        Real.exp (δ * t) * weightedEquivContinuousMap A_max T δ Φ p :=
      continuous_const.mul h1
    refine h2.congr fun Φ ↦ ?_
    dsimp [weightedEquivContinuousMap, p]
    have hsum : δ * t + -δ * t = 0 := by ring
    rw [Φ.eval_of_mem hA hT ha ht, ← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul]
  exact isClosed_Icc.preimage heval_cont

/-- `EpidemicDomain` is a complete metric space. -/
theorem completeSpace_epidemicDomain {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    (S₀ I₀ : ℝ → ℝ) :
    CompleteSpace ↥(EpidemicDomain hA hT δ S₀ I₀) :=
  (isClosed_epidemicDomain hA hT δ S₀ I₀).completeSpace_coe

/-- `CompleteSpace` instance for `EpidemicDomain`. -/
instance instCompleteSpaceEpidemicDomain {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    (S₀ I₀ : ℝ → ℝ) :
    CompleteSpace ↥(EpidemicDomain hA hT δ S₀ I₀) :=
  completeSpace_epidemicDomain hA hT δ S₀ I₀

/-- `EpidemicDomain` is nonempty whenever `0 ≤ S₀(a) + I₀(a)` on `[0, A_max]`. -/
theorem nonempty_epidemicDomain {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {S₀ I₀ : ℝ → ℝ} (hSI₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a + I₀ a) :
    (EpidemicDomain hA hT δ S₀ I₀).Nonempty :=
  ⟨0, fun a ha _ _ ↦ ⟨le_rfl, hSI₀ a ha⟩⟩

/-- `EpidemicDomain` is nonempty when `S₀` and `I₀` are nonnegative on `[0, A_max]`. -/
theorem nonempty_epidemicDomain_of_nonneg {A_max T : ℝ} (hA : 0 ≤ A_max) (hT : 0 ≤ T) (δ : ℝ)
    {S₀ I₀ : ℝ → ℝ} (hS₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ S₀ a)
    (hI₀ : ∀ a ∈ Set.Icc 0 A_max, 0 ≤ I₀ a) :
    (EpidemicDomain hA hT δ S₀ I₀).Nonempty :=
  nonempty_epidemicDomain hA hT δ fun a ha ↦ add_nonneg (hS₀ a ha) (hI₀ a ha)

end WeightedSpace

/-! ### Causal Lipschitz Information Functional -/

section CausalInfo

/-- Causal Lipschitz continuity and continuity preservation on `[0, A_max] × [0, T]` for an
information functional `m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ`. -/
def IsCausalLipschitzInfo (A_max T K_m : ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ K_m ∧
  (∀ Φ : ℝ → ℝ → ℝ, ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
    ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) ∧
  (∀ Φ₁ Φ₂ : ℝ → ℝ → ℝ,
    ContinuousOn Φ₁.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
    ContinuousOn Φ₂.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
    ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, ∀ B : ℝ,
      (∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t, |Φ₁ y ξ - Φ₂ y ξ| ≤ B) →
      |m Φ₁ a t - m Φ₂ a t| ≤ K_m * B)

/-- Definitional equality for `IsCausalLipschitzInfo`. -/
theorem isCausalLipschitzInfo_def (A_max T K_m : ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) :
    IsCausalLipschitzInfo A_max T K_m m ↔
      0 ≤ K_m ∧
      (∀ Φ : ℝ → ℝ → ℝ, ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) ∧
      (∀ Φ₁ Φ₂ : ℝ → ℝ → ℝ,
        ContinuousOn Φ₁.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ContinuousOn Φ₂.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, ∀ B : ℝ,
          (∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t, |Φ₁ y ξ - Φ₂ y ξ| ≤ B) →
          |m Φ₁ a t - m Φ₂ a t| ≤ K_m * B) :=
  Iff.rfl

/-- Unfolding lemma for `IsCausalLipschitzInfo`. -/
@[simp, grind =]
theorem isCausalLipschitzInfo_iff (A_max T K_m : ℝ) (m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) :
    IsCausalLipschitzInfo A_max T K_m m ↔
      0 ≤ K_m ∧
      (∀ Φ : ℝ → ℝ → ℝ, ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) ∧
      (∀ Φ₁ Φ₂ : ℝ → ℝ → ℝ,
        ContinuousOn Φ₁.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ContinuousOn Φ₂.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) →
        ∀ a ∈ Set.Icc 0 A_max, ∀ t ∈ Set.Icc 0 T, ∀ B : ℝ,
          (∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t, |Φ₁ y ξ - Φ₂ y ξ| ≤ B) →
          |m Φ₁ a t - m Φ₂ a t| ≤ K_m * B) :=
  Iff.rfl

/-- Nonnegativity of the Lipschitz constant `K_m` of a causal Lipschitz information functional. -/
theorem IsCausalLipschitzInfo.nonneg {A_max T K_m : ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m) : 0 ≤ K_m :=
  hm.1

/-- Continuity preservation under a causal Lipschitz information functional. -/
theorem IsCausalLipschitzInfo.continuousOn {A_max T K_m : ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn Φ.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (m Φ)) (Set.Icc 0 A_max ×ˢ Set.Icc 0 T) :=
  hm.2.1 Φ hΦ

/-- Causal Lipschitz bound on `[0, A_max] × [0, t]`. -/
theorem IsCausalLipschitzInfo.lipschitz {A_max T K_m : ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m) {Φ₁ Φ₂ : ℝ → ℝ → ℝ}
    (hΦ₁ : ContinuousOn Φ₁.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hΦ₂ : ContinuousOn Φ₂.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) {B : ℝ}
    (hB : ∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t, |Φ₁ y ξ - Φ₂ y ξ| ≤ B) :
    |m Φ₁ a t - m Φ₂ a t| ≤ K_m * B :=
  hm.2.2 Φ₁ Φ₂ hΦ₁ hΦ₂ a ha t ht B hB

/-- Causality congruence: if `Φ₁` and `Φ₂` agree on `[0, A_max] × [0, t]`, then
`m Φ₁ a t = m Φ₂ a t`. -/
theorem IsCausalLipschitzInfo.congr {A_max T K_m : ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m) {Φ₁ Φ₂ : ℝ → ℝ → ℝ}
    (hΦ₁ : ContinuousOn Φ₁.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hΦ₂ : ContinuousOn Φ₂.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T)
    (h_eq : ∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t, Φ₁ y ξ = Φ₂ y ξ) :
    m Φ₁ a t = m Φ₂ a t := by
  have hle : |m Φ₁ a t - m Φ₂ a t| ≤ K_m * 0 :=
    hm.lipschitz hΦ₁ hΦ₂ ha ht fun y hy ξ hξ ↦ by rw [h_eq y hy ξ hξ, sub_self, abs_zero]
  rw [mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- A pointwise Lipschitz function `m₀ : ℝ → ℝ` induces a causal Lipschitz information
functional `fun Φ a t ↦ m₀ (Φ a t)`. -/
theorem isCausalLipschitzInfo_pointwise (A_max T : ℝ) {K_m : ℝ} {m₀ : ℝ → ℝ}
    (hK : 0 ≤ K_m) (hm₀ : ∀ x y : ℝ, |m₀ x - m₀ y| ≤ K_m * |x - y|) :
    IsCausalLipschitzInfo A_max T K_m (fun Φ a t ↦ m₀ (Φ a t)) := by
  have hm₀_cont : Continuous m₀ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨K_m, hK⟩) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact hm₀ x y).continuous
  refine ⟨hK, fun Φ hΦ ↦ hm₀_cont.comp_continuousOn hΦ, ?_⟩
  intro Φ₁ Φ₂ _ _ a ha t ht B hB
  exact (hm₀ (Φ₁ a t) (Φ₂ a t)).trans
    (mul_le_mul_of_nonneg_left (hB a ha t ⟨ht.1, le_rfl⟩) hK)

/-- Exponentially weighted Bielecki Lipschitz estimate for a causal Lipschitz information
functional. -/
theorem IsCausalLipschitzInfo.abs_sub_le_exp_mul_dist
    {A_max T K_m : ℝ} {m : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hm : IsCausalLipschitzInfo A_max T K_m m)
    (hA : 0 ≤ A_max) (hT : 0 ≤ T) {δ : ℝ} (hδ : 0 ≤ δ)
    (Φ₁ Φ₂ : WeightedContinuousMap A_max T δ)
    {a t : ℝ} (ha : a ∈ Set.Icc 0 A_max) (ht : t ∈ Set.Icc 0 T) :
    |m (Φ₁.eval hA hT) a t - m (Φ₂.eval hA hT) a t| ≤
      K_m * Real.exp (δ * t) * dist Φ₁ Φ₂ := by
  have hB : ∀ y ∈ Set.Icc 0 A_max, ∀ ξ ∈ Set.Icc 0 t,
      |Φ₁.eval hA hT y ξ - Φ₂.eval hA hT y ξ| ≤ Real.exp (δ * t) * dist Φ₁ Φ₂ := by
    intro y hy ξ hξ
    have hξT : ξ ∈ Set.Icc 0 T := ⟨hξ.1, hξ.2.trans ht.2⟩
    have hexp : Real.exp (δ * ξ) ≤ Real.exp (δ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ.2 hδ)
    exact (abs_sub_eval_le_exp_mul_dist hA hT Φ₁ Φ₂ hy hξT).trans
      (mul_le_mul_of_nonneg_right hexp dist_nonneg)
  simpa [mul_assoc] using hm.lipschitz (Φ₁.continuousOn_eval hA hT)
    (Φ₂.continuousOn_eval hA hT) ha ht hB

end CausalInfo

end Papers.arxiv_2404_00365
