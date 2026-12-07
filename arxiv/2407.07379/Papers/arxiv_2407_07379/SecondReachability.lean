module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2407_07379.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Reachability and Existence of Lorentzian Maximizers for the Second Problem

Complete description of the reachable set `reachableSet2` and unconditional existence of Lorentzian
length maximizers `IsLorentzianMaximizer2` for the second left-invariant Lorentzian optimal control
problem on the three-dimensional Heisenberg group `ℝ × ℝ × ℝ`.

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `lorentzBoost2`, `reflYZ2`: Lorentz boosts in the `(x, y)`-plane and reflection
  `(x, y, z) ↦ (x, -y, -z)` preserving `IsAdmissible2` and `lorentzianLength2`.
* `reachableSet2_zero_eq`, `reachableSet2_zero_eq_simple`, `reachableSet2_eq_image_symmLeftMul`:
  exact formula for `reachableSet2 (0, 0, 0)` and left-translated reachable sets `reachableSet2 q₀`.
* `notMem_reachableSet2_zero_neg_two`, `mem_reachableSet2_self_notMem_zero_formula`: counterexamples
  documenting the missing future-pointing condition `|y| ≤ x` and missing left-translation by `q₀`
  in the literal set formula of Section 3.4.
* `lorentzianDist2_lt_top`, `exists_isLorentzianMaximizer2_zero`, `exists_isLorentzianMaximizer2`,
  `not_exists_isLorentzianMaximizer2_one_zero`: finiteness of `lorentzianDist2`, existence of
  Lorentzian length maximizers whenever `q₁ ∈ reachableSet2 q₀`, and counterexample for the
  literal statement `q₁ ∈ reachableSet2 (0, 0, 0)` when `q₀ ≠ (0, 0, 0)`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08):
  - Section 3.4 (lines 588–596, reachability theorem for Eqs. (11)–(12)):
    `reachableSet2_zero_eq`, `reachableSet2_zero_eq_simple`, `reachableSet2_eq_image_symmLeftMul`.
  - Section 3.4 (lines 598–603, existence of Lorentzian length maximizers):
    `exists_isLorentzianMaximizer2`, `exists_isLorentzianMaximizer2_zero`, `lorentzianDist2_lt_top`.

## Formalization Notes

* Section 3.4, lines 589–593 (`arXiv:2407.07379`, 2025-07-08): in the formula for
  `\mathcal{A}_{q_0}`, the first union branch omits the future-cone condition `x ≥ |y|` (allowing
  points with `x ≤ -|y|`, refuted by `notMem_reachableSet2_zero_neg_two`), and the right-hand side
  is written in coordinates at the identity `(0, 0, 0)` without left translation by `q_0` (refuted
  for `q_0 = (-1, 0, 0)` by `mem_reachableSet2_self_notMem_zero_formula`). Repaired in
  `reachableSet2_zero_eq` and `reachableSet2_eq_image_symmLeftMul`.
* Section 3.4, lines 598–600 (`arXiv:2407.07379`, 2025-07-08): the existence statement writes
  `q_1 ∈ \mathcal{A}_0` instead of `q_1 ∈ \mathcal{A}_{q_0}` (`q_0⁻¹ · q_1 ∈ \mathcal{A}_0`), which
  fails for `q_0 = (1, 0, 0)` and `q_1 = (0, 0, 0) ∈ \mathcal{A}_0`
  (`not_exists_isLorentzianMaximizer2_one_zero`). Repaired in `exists_isLorentzianMaximizer2`.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_07379
open Filter MeasureTheory Set Topology Heisenberg
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Lorentz Boosts and Reflections for the Second Problem -/

section Symmetries2

/-- Planar Lorentz boost `(x, y, z) ↦ (x cosh β + y sinh β, x sinh β + y cosh β, z)` preserving
the symplectic form `dx ∧ dy` and the second Lorentzian metric on the Heisenberg group. -/
def lorentzBoost2 (β : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * Real.cosh β + q.2.1 * Real.sinh β, q.1 * Real.sinh β + q.2.1 * Real.cosh β, q.2.2)

lemma lorentzBoost2_def (β : ℝ) (q : ℝ × ℝ × ℝ) :
    lorentzBoost2 β q =
      (q.1 * Real.cosh β + q.2.1 * Real.sinh β, q.1 * Real.sinh β + q.2.1 * Real.cosh β, q.2.2) :=
  by rw [lorentzBoost2]

@[simp, grind =] lemma lorentzBoost2_fst (β : ℝ) (q : ℝ × ℝ × ℝ) :
    (lorentzBoost2 β q).1 = q.1 * Real.cosh β + q.2.1 * Real.sinh β := by rw [lorentzBoost2]
@[simp, grind =] lemma lorentzBoost2_snd_fst (β : ℝ) (q : ℝ × ℝ × ℝ) :
    (lorentzBoost2 β q).2.1 = q.1 * Real.sinh β + q.2.1 * Real.cosh β := by rw [lorentzBoost2]
@[simp, grind =] lemma lorentzBoost2_snd_snd (β : ℝ) (q : ℝ × ℝ × ℝ) :
    (lorentzBoost2 β q).2.2 = q.2.2 := by rw [lorentzBoost2]

/-- Reflection `(x, y, z) ↦ (x, -y, -z)` preserving the second Lorentzian control system. -/
def reflYZ2 (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, -q.2.1, -q.2.2)

lemma reflYZ2_def (q : ℝ × ℝ × ℝ) : reflYZ2 q = (q.1, -q.2.1, -q.2.2) := by rw [reflYZ2]
@[simp, grind =] lemma reflYZ2_fst (q : ℝ × ℝ × ℝ) : (reflYZ2 q).1 = q.1 := by rw [reflYZ2]
@[simp, grind =] lemma reflYZ2_snd_fst (q : ℝ × ℝ × ℝ) : (reflYZ2 q).2.1 = -q.2.1 := by rw [reflYZ2]
@[simp, grind =] lemma reflYZ2_snd_snd (q : ℝ × ℝ × ℝ) : (reflYZ2 q).2.2 = -q.2.2 := by rw [reflYZ2]
@[simp] lemma reflYZ2_zero : reflYZ2 (0, 0, 0) = (0, 0, 0) := by ext <;> simp
@[simp] lemma reflYZ2_reflYZ2 (q : ℝ × ℝ × ℝ) : reflYZ2 (reflYZ2 q) = q := by ext <;> simp
@[simp] lemma lorentzBoost2_zero_apply (β : ℝ) : lorentzBoost2 β (0, 0, 0) = (0, 0, 0) := by
  ext <;> simp
@[simp] lemma lorentzBoost2_zero (q : ℝ × ℝ × ℝ) : lorentzBoost2 0 q = q := by ext <;> simp

/-- Composition law `lorentzBoost2 β₁ (lorentzBoost2 β₂ q) = lorentzBoost2 (β₁ + β₂) q`. -/
theorem lorentzBoost2_lorentzBoost2 (β₁ β₂ : ℝ) (q : ℝ × ℝ × ℝ) :
    lorentzBoost2 β₁ (lorentzBoost2 β₂ q) = lorentzBoost2 (β₁ + β₂) q := by
  ext <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

@[simp] lemma lorentzBoost2_neg_cancel (β : ℝ) (q : ℝ × ℝ × ℝ) :
    lorentzBoost2 (-β) (lorentzBoost2 β q) = q := by
  rw [lorentzBoost2_lorentzBoost2, neg_add_cancel, lorentzBoost2_zero]
@[simp] lemma lorentzBoost2_cancel_neg (β : ℝ) (q : ℝ × ℝ × ℝ) :
    lorentzBoost2 β (lorentzBoost2 (-β) q) = q := by
  rw [lorentzBoost2_lorentzBoost2, add_neg_cancel, lorentzBoost2_zero]

/-- `lorentzBoost2 β` is a Lie group automorphism of `(ℝ × ℝ × ℝ, symmMul)`. -/
theorem lorentzBoost2_symmMul (β : ℝ) (p q : ℝ × ℝ × ℝ) :
    lorentzBoost2 β (symmMul p q) = symmMul (lorentzBoost2 β p) (lorentzBoost2 β q) := by
  ext; · simp; ring
  · simp; ring
  · simp only [lorentzBoost2_snd_snd, symmMul_snd_snd, lorentzBoost2_fst, lorentzBoost2_snd_fst]
    linear_combination (p.1 * q.2.1 - q.1 * p.2.1) / 2 * (Real.cosh_sq_sub_sinh_sq β).symm

/-- `reflYZ2` is a Lie group automorphism of `(ℝ × ℝ × ℝ, symmMul)`. -/
theorem reflYZ2_symmMul (p q : ℝ × ℝ × ℝ) :
    reflYZ2 (symmMul p q) = symmMul (reflYZ2 p) (reflYZ2 q) := by ext <;> simp <;> ring

private def projX2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def projY2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def projZ2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def lorentzBoost2CLM (β : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (Real.cosh β • projX2 + Real.sinh β • projY2).prod
    ((Real.sinh β • projX2 + Real.cosh β • projY2).prod projZ2)
private lemma lorentzBoost2CLM_apply (β : ℝ) (q : ℝ × ℝ × ℝ) :
    lorentzBoost2CLM β q = lorentzBoost2 β q := by
  ext <;> simp [lorentzBoost2CLM, projX2, projY2, projZ2, mul_comm]
private def reflYZ2CLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := projX2.prod ((-projY2).prod (-projZ2))
private lemma reflYZ2CLM_apply (q : ℝ × ℝ × ℝ) : reflYZ2CLM q = reflYZ2 q := by
  ext <;> simp [reflYZ2CLM, projX2, projY2, projZ2]

private lemma coframe_lorentzBoost2 (β : ℝ) (p v : ℝ × ℝ × ℝ) :
    (frameEquiv12 (lorentzBoost2 β p)).symm (lorentzBoost2 β v) =
      lorentzBoost2 β ((frameEquiv12 p).symm v) := by
  ext; · simp
  · simp
  · simp only [frameEquiv12_symm_snd_snd, lorentzBoost2_fst, lorentzBoost2_snd_fst,
      lorentzBoost2_snd_snd]
    linear_combination (p.2.1 * v.1 / 2 - p.1 * v.2.1 / 2) * Real.cosh_sq_sub_sinh_sq β

private lemma coframe_reflYZ2 (p v : ℝ × ℝ × ℝ) :
    (frameEquiv12 (reflYZ2 p)).symm (reflYZ2 v) = reflYZ2 ((frameEquiv12 p).symm v) := by
  ext <;> simp; ring

/-- `lorentzBoost2 β` preserves the quadratic form `lorentzQuad23`. -/
theorem lorentzQuad23_lorentzBoost2 (β : ℝ) (u : ℝ × ℝ × ℝ) :
    lorentzQuad23 (lorentzBoost2 β u) = lorentzQuad23 u := by
  simp only [lorentzQuad23_def, lorentzBoost2_fst, lorentzBoost2_snd_fst, lorentzBoost2_snd_snd]
  linear_combination (-u.1 ^ 2 + u.2.1 ^ 2) * Real.cosh_sq_sub_sinh_sq β

/-- `reflYZ2` preserves the quadratic form `lorentzQuad23`. -/
theorem lorentzQuad23_reflYZ2 (u : ℝ × ℝ × ℝ) : lorentzQuad23 (reflYZ2 u) = lorentzQuad23 u := by
  simp only [lorentzQuad23_def, reflYZ2_fst, reflYZ2_snd_fst, reflYZ2_snd_snd]; ring

/-- `lorentzBoost2 β` maps `controlSet2` into itself. -/
theorem lorentzBoost2_mem_controlSet2 {u : ℝ × ℝ × ℝ} (β : ℝ) (hu : u ∈ controlSet2) :
    lorentzBoost2 β u ∈ controlSet2 := by
  rcases mem_controlSet2_iff.mp hu with ⟨hq, hu1⟩; rw [mem_controlSet2_iff]
  have h := lorentzQuad23_lorentzBoost2 β u; rw [lorentzQuad23_def, lorentzQuad23_def] at h
  refine ⟨by linarith, ?_⟩; simp only [lorentzBoost2_fst]
  have habs_u2 : |u.2.1| ≤ u.1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have habs_sh : |Real.sinh β| ≤ Real.cosh β := abs_le.mpr
    ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq β, Real.cosh_pos β],
      by nlinarith [Real.cosh_sq_sub_sinh_sq β, Real.cosh_pos β]⟩
  have hprod : |u.2.1 * Real.sinh β| ≤ u.1 * Real.cosh β := by
    rw [abs_mul]; exact mul_le_mul habs_u2 habs_sh (abs_nonneg _) hu1
  linarith [neg_abs_le (u.2.1 * Real.sinh β)]

/-- `reflYZ2` maps `controlSet2` into itself. -/
theorem reflYZ2_mem_controlSet2 {u : ℝ × ℝ × ℝ} (hu : u ∈ controlSet2) :
    reflYZ2 u ∈ controlSet2 := by
  rcases mem_controlSet2_iff.mp hu with ⟨hq, hu1⟩; rw [mem_controlSet2_iff]
  exact ⟨by simp only [reflYZ2_fst, reflYZ2_snd_fst, reflYZ2_snd_snd]; linarith, hu1⟩

private lemma isAdmissible2_linearMap {L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)}
    {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} (hf : ∀ q, L q = f q)
    (hf_cf : ∀ p v, (frameEquiv12 (f p)).symm (f v) = f ((frameEquiv12 p).symm v))
    (hf_U : ∀ u ∈ controlSet2, f u ∈ controlSet2)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (hγ : IsAdmissible2 γ q₀ q₁ t₁) :
    IsAdmissible2 (fun t ↦ f (γ t)) (f q₀) (f q₁) t₁ := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ q₀ q₁ t₁).mp hγ with
    ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hfun : (fun t ↦ f (γ t)) = L ∘ γ := funext fun t ↦ (hf (γ t)).symm
  refine (isAdmissibleTraj_def frameEquiv12 controlSet2 _ _ _ t₁).mpr
    ⟨ht₁, ⟨‖L‖₊ * K, hfun ▸ L.lipschitzWith.lipschitzOnWith.comp hLip (mapsTo_univ _ _)⟩,
      by simp [h0], by simp [h1], ?_⟩
  filter_upwards [hae, ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip] with t hu hd
  have hder : HasDerivAt (fun s ↦ f (γ s)) (f (deriv γ t)) t := by
    rw [hfun, ← hf (deriv γ t)]; exact L.hasFDerivAt.comp_hasDerivAt t hd.1.hasDerivAt
  rw [hder.deriv, hf_cf]; exact hf_U _ hu

private lemma lorentzianLength2_linearMap {L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)}
    {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} (hf : ∀ q, L q = f q)
    (hf_g : ∀ p v w, v = f w →
      lorentzQuad23 ((frameEquiv12 (f p)).symm v) = lorentzQuad23 ((frameEquiv12 p).symm w))
    {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hLip : LipschitzOnWith K γ (Icc 0 t₁)) :
    lorentzianLength2 (fun t ↦ f (γ t)) t₁ = lorentzianLength2 γ t₁ := by
  change lorentzianLength lorentzMetric2 (fun t ↦ f (γ t)) t₁ =
    lorentzianLength lorentzMetric2 γ t₁
  rw [lorentzianLength_def, lorentzianLength_def]; refine intervalIntegral.integral_congr_ae ?_
  have hdiff := ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip
  rw [ae_restrict_iff' measurableSet_Icc] at hdiff
  filter_upwards [hdiff] with t hd hmem; rw [uIoc_of_le ht₁] at hmem
  have hfun : (fun s ↦ f (γ s)) = L ∘ γ := funext fun s ↦ (hf (γ s)).symm
  have hder : HasDerivAt (fun s ↦ f (γ s)) (f (deriv γ t)) t := by
    rw [hfun, ← hf (deriv γ t)]
    exact L.hasFDerivAt.comp_hasDerivAt t (hd (Ioc_subset_Icc_self hmem)).1.hasDerivAt
  refine congrArg (fun r ↦ √|r|) ?_
  let v1 : ℝ × ℝ × ℝ := deriv (fun s ↦ f (γ s)) t; let v2 : ℝ × ℝ × ℝ := deriv γ t
  have hm1 := lorentzMetric2_apply (f (γ t)) v1 v1; have hm2 := lorentzMetric2_apply (γ t) v2 v2
  change ((lorentzMetric2 (f (γ t))) v1) v1 = ((lorentzMetric2 (γ t)) v2) v2
  rw [hm1, hm2, lorentzBilin23_self, lorentzBilin23_self]; exact hf_g _ _ _ hder.deriv

/-- `lorentzBoost2 β` preserves admissibility for the second Lorentzian problem. -/
theorem isAdmissible2_lorentzBoost2 {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible2 γ q₀ q₁ t₁) (β : ℝ) :
    IsAdmissible2 (fun t ↦ lorentzBoost2 β (γ t))
      (lorentzBoost2 β q₀) (lorentzBoost2 β q₁) t₁ :=
  isAdmissible2_linearMap (lorentzBoost2CLM_apply β) (coframe_lorentzBoost2 β)
    (fun _ ↦ lorentzBoost2_mem_controlSet2 β) hγ

/-- `reflYZ2` preserves admissibility for the second Lorentzian problem. -/
theorem isAdmissible2_reflYZ2 {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible2 γ q₀ q₁ t₁) :
    IsAdmissible2 (fun t ↦ reflYZ2 (γ t)) (reflYZ2 q₀) (reflYZ2 q₁) t₁ :=
  isAdmissible2_linearMap reflYZ2CLM_apply coframe_reflYZ2 (fun _ ↦ reflYZ2_mem_controlSet2) hγ

/-- `lorentzBoost2 β` preserves the Lorentzian length `lorentzianLength2` of Lipschitz curves. -/
theorem lorentzianLength2_lorentzBoost2 {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) (β : ℝ) :
    lorentzianLength2 (fun t ↦ lorentzBoost2 β (γ t)) t₁ = lorentzianLength2 γ t₁ :=
  lorentzianLength2_linearMap (lorentzBoost2CLM_apply β) (fun p v w hv ↦ by
    subst hv; rw [coframe_lorentzBoost2, lorentzQuad23_lorentzBoost2]) ht₁ hLip

/-- `reflYZ2` preserves the Lorentzian length `lorentzianLength2` of Lipschitz curves. -/
theorem lorentzianLength2_reflYZ2 {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁)) :
    lorentzianLength2 (fun t ↦ reflYZ2 (γ t)) t₁ = lorentzianLength2 γ t₁ :=
  lorentzianLength2_linearMap reflYZ2CLM_apply (fun p v w hv ↦ by
    subst hv; rw [coframe_reflYZ2, lorentzQuad23_reflYZ2]) ht₁ hLip

end Symmetries2

/-! ### 2. Reachable Set of the Second Problem -/

section ReachableSet2

private lemma lipschitz_coord_ftc {γ : ℝ → ℝ × ℝ × ℝ} {K : NNReal} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (hLip : LipschitzOnWith K γ (Icc 0 t₁))
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    IntervalIntegrable (deriv (L ∘ γ)) volume t₀ t₁ ∧
      (∫ t in t₀..t₁, deriv (L ∘ γ) t) = L (γ t₁) - L (γ t₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv (L ∘ γ) t = L (deriv γ t) := by
  have hLipComp : LipschitzOnWith (‖L‖₊ * K) (L ∘ γ) (Icc t₀ t₁) :=
    (L.lipschitzWith.lipschitzOnWith.comp hLip (mapsTo_univ _ _)).mono (Icc_subset_Icc ht₀ le_rfl)
  have hac : AbsolutelyContinuousOnInterval (L ∘ γ) t₀ t₁ :=
    (show LipschitzOnWith (‖L‖₊ * K) (L ∘ γ) (uIcc t₀ t₁) by rwa [uIcc_of_le ht])
      |>.absolutelyContinuousOnInterval
  refine ⟨hac.intervalIntegrable_deriv, hac.integral_deriv_eq_sub, ?_⟩
  filter_upwards [ae_differentiableAt_of_lipschitzOnWith_Icc (ht₀.trans ht) hLip] with t hd
  exact (L.hasFDerivAt.comp_hasDerivAt t hd.1.hasDerivAt).deriv

private lemma abs_y_sub_le_x_sub_of_isAdmissible2 {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ}
    {t₁ a b : ℝ} (hγ : IsAdmissible2 γ q₀ q₁ t₁) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t₁) :
    |(γ b).2.1 - (γ a).2.1| ≤ (γ b).1 - (γ a).1 := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ q₀ q₁ t₁).mp hγ with
    ⟨_, ⟨K, hLip⟩, _, _, hae⟩
  have hLipb := hLip.mono (Icc_subset_Icc_right hb)
  have hae_nonneg : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ),
      (∀ u ∈ controlSet2, 0 ≤ L u) → (∀ p v, L v = L ((frameEquiv12 p).symm v)) →
      0 ≤ L (γ b) - L (γ a) := fun L hLU hLF ↦ by
    have hf := lipschitz_coord_ftc ha hab hLipb L
    rw [← hf.2.1]; rw [ae_restrict_iff' measurableSet_Icc] at hae
    have hd := hf.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hd
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    change ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ deriv (L ∘ γ) t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae, hd] with t htU htd htmem
    rw [htd ⟨ha.trans htmem.1, htmem.2⟩, hLF (γ t) (deriv γ t)]
    exact hLU _ (htU ⟨ha.trans htmem.1, htmem.2.trans hb⟩)
  have h1 := hae_nonneg (projX2 - projY2) (fun u hu ↦ by
    rcases mem_controlSet2_iff.mp hu with ⟨hq, hu1⟩
    have : |u.2.1| ≤ u.1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    simp only [sub_apply, projX2, projY2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    linarith [le_abs_self u.2.1]) (fun _ _ ↦ by simp [projX2, projY2])
  have h2 := hae_nonneg (projX2 + projY2) (fun u hu ↦ by
    rcases mem_controlSet2_iff.mp hu with ⟨hq, hu1⟩
    have : |u.2.1| ≤ u.1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    simp only [add_apply, projX2, projY2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    linarith [neg_abs_le u.2.1]) (fun _ _ ↦ by simp [projX2, projY2])
  simp only [sub_apply, add_apply, projX2, projY2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma z_eq_zero_of_isAdmissible2_zero_y_eq_x {γ : ℝ → ℝ × ℝ × ℝ} {x₁ z₁ t₁ : ℝ}
    (hγ : IsAdmissible2 γ (0, 0, 0) (x₁, x₁, z₁) t₁) : z₁ = 0 := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ (0, 0, 0) (x₁, x₁, z₁) t₁).mp hγ with
    ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hminus := lipschitz_coord_ftc le_rfl ht₁ hLip (projX2 - projY2)
  have hint0 : ∫ t in (0 : ℝ)..t₁, deriv ((projX2 - projY2) ∘ γ) t = 0 := by
    rw [hminus.2.1, h0, h1]; simp [projX2, projY2]
  have hnn_Ioc : 0 ≤ᵐ[volume.restrict (Ioc 0 t₁)] deriv ((projX2 - projY2) ∘ γ) := by
    have hd := hminus.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hae hd
    change ∀ᵐ t ∂(volume.restrict (Ioc 0 t₁)), 0 ≤ deriv ((projX2 - projY2) ∘ γ) t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae, hd] with t htU htd htmem
    have hc := Ioc_subset_Icc_self htmem; rw [htd hc]
    rcases mem_controlSet2_iff.mp (htU hc) with ⟨hq, hu1⟩
    have habs : |((frameEquiv12 (γ t)).symm (deriv γ t)).2.1| ≤
        ((frameEquiv12 (γ t)).symm (deriv γ t)).1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst] at habs
    simp only [sub_apply, projX2, projY2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    linarith [le_abs_self ((deriv γ t).2.1)]
  have hae_zero : ∀ᵐ t ∂(volume.restrict (Ioc 0 t₁)), deriv ((projX2 - projY2) ∘ γ) t = 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ht₁ hnn_Ioc hminus.1).mp hint0
  rw [ae_restrict_iff' measurableSet_Ioc] at hae_zero
  have hxy_eq : ∀ t ∈ Icc 0 t₁, (γ t).1 = (γ t).2.1 := fun t ht ↦ by
    have hftc := (lipschitz_coord_ftc le_rfl ht.1
      (hLip.mono (Icc_subset_Icc_right ht.2)) (projX2 - projY2)).2.1
    have hsub0 : ∫ s in (0 : ℝ)..t, deriv ((projX2 - projY2) ∘ γ) s = 0 := by
      rw [intervalIntegral.integral_of_le ht.1]; refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae_zero] with s hs hsmem; exact hs ⟨hsmem.1, hsmem.2.trans ht.2⟩
    rw [hsub0, h0] at hftc
    linarith [(by simpa [projX2, projY2] using hftc : (0 : ℝ) = ((γ t).1 - (γ t).2.1) - 0)]
  have hz_ftc := lipschitz_coord_ftc le_rfl ht₁ hLip projZ2
  have hz_zero : ∫ t in (0 : ℝ)..t₁, deriv (projZ2 ∘ γ) t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hdm := hminus.2.2; have hdz := hz_ftc.2.2
    rw [ae_restrict_iff' measurableSet_Icc] at hae hdm hdz
    filter_upwards [hae, hdm, hdz, hae_zero] with t htU hdm' hdz' hmz htmem
    rw [uIoc_of_le ht₁] at htmem; have hc := Ioc_subset_Icc_self htmem
    have hdiff0 : (deriv γ t).1 - (deriv γ t).2.1 = 0 := by
      have hm := hmz htmem; rw [hdm' hc] at hm; simpa [projX2, projY2] using hm
    set u := (frameEquiv12 (γ t)).symm (deriv γ t)
    have hu12 : u.1 = u.2.1 := by
      simp only [u, frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst]; linarith
    rcases mem_controlSet2_iff.mp (htU hc) with ⟨hq, _⟩
    have hu3 : u.2.2 = 0 := by nlinarith
    have hs := frameEquiv12_symm_snd_snd (γ t) (deriv γ t)
    rw [hdz' hc]; change (deriv γ t).2.2 = 0
    have hz_val : (deriv γ t).2.2 = -(γ t).2.1 * u.1 / 2 + (γ t).1 * u.2.1 / 2 + u.2.2 := by
      change u.2.2 = (deriv γ t).2.2 + (γ t).2.1 * (deriv γ t).1 / 2 -
        (γ t).1 * (deriv γ t).2.1 / 2 at hs
      rw [show (deriv γ t).1 = u.1 from (frameEquiv12_symm_fst (γ t) (deriv γ t)).symm,
        show (deriv γ t).2.1 = u.2.1 from (frameEquiv12_symm_snd_fst (γ t) (deriv γ t)).symm] at hs
      linarith
    rw [hz_val, hxy_eq t hc, hu12, hu3]; ring
  rw [hz_ftc.2.1, h0, h1] at hz_zero
  linarith [(by simpa [projZ2] using hz_zero : z₁ - 0 = 0)]

private lemma z_bound_algebra {x y dx dy dz ch sh u1 u2 u3 : ℝ}
    (hv1 : dx = u1) (hv2 : dy = u2) (hv3 : dz = -y * u1 / 2 + x * u2 / 2 + u3)
    (hUt : 0 < y + ch + (x - sh)) (hVt : 0 < y + ch - (x - sh))
    (ha : 0 ≤ u1 + u2) (hb : 0 ≤ u1 - u2) (hu3 : u3 ≤ √((u1 + u2) * (u1 - u2))) :
    dz - (sh * dy + ch * dx) / 2 ≤
      (((dy + dx) / (y + ch + (x - sh)) - (dy - dx) / (y + ch - (x - sh))) / 4) := by
  set U := y + ch + (x - sh); set V := y + ch - (x - sh); set a := u1 + u2; set b := u1 - u2
  have hlhs : dz - (sh * dy + ch * dx) / 2 = -(U * b + V * a) / 4 + u3 := by
    rw [hv1, hv2, hv3]; dsimp only [U, V, a, b]; ring
  have hrhs : ((dy + dx) / U - (dy - dx) / V) / 4 = (a / U + b / V) / 4 := by
    rw [hv1, hv2]; dsimp only [a, b]; ring
  rw [hlhs, hrhs]; have hUV_pos : 0 < U * V := mul_pos hUt hVt
  have hsum : (a / U + b / V) / 4 + (U * b + V * a) / 4 =
      (a * V + b * U + U * V * (a * V + b * U)) / (4 * U * V) := by
    field_simp [hUt.ne', hVt.ne']; ring
  have hamgm1 : 2 * √(U * V) ≤ 1 + U * V := by
    nlinarith [Real.sq_sqrt hUV_pos.le, sq_nonneg (1 - √(U * V))]
  have hamgm2 : 2 * √(a * b * (U * V)) ≤ a * V + b * U := by
    have haV : 0 ≤ a * V := mul_nonneg ha hVt.le; have hbU : 0 ≤ b * U := mul_nonneg hb hUt.le
    have h3 : √(a * V) * √(b * U) = √(a * b * (U * V)) := by
      rw [← Real.sqrt_mul haV]; congr 1; ring
    nlinarith [Real.sq_sqrt haV, Real.sq_sqrt hbU, sq_nonneg (√(a * V) - √(b * U))]
  have hprod_sqrt : √(U * V) * √(a * b * (U * V)) = U * V * √(a * b) := by
    rw [Real.sqrt_mul (mul_nonneg ha hb)]
    calc √(U * V) * (√(a * b) * √(U * V)) = (√(U * V) * √(U * V)) * √(a * b) := by ring
      _ = U * V * √(a * b) := by rw [Real.mul_self_sqrt hUV_pos.le]
  have hmul : 4 * (U * V * √(a * b)) ≤ (1 + U * V) * (a * V + b * U) := by
    calc 4 * (U * V * √(a * b)) = (2 * √(U * V)) * (2 * √(a * b * (U * V))) := by
          rw [← hprod_sqrt]; ring
      _ ≤ (1 + U * V) * (a * V + b * U) :=
          mul_le_mul hamgm1 hamgm2 (by positivity) (by positivity)
  have hkey : √(a * b) ≤ (a / U + b / V) / 4 + (U * b + V * a) / 4 := by
    rw [hsum, le_div_iff₀ (by positivity)]; linarith
  linarith

private lemma sinh_half_arcosh {L : ℝ} (hL : 0 < L) :
    Real.sinh (Real.arcosh ((L ^ 2 + 2) / 2) / 2) = L / 2 := by
  set τ := Real.arcosh ((L ^ 2 + 2) / 2)
  have h1lt : 1 < (L ^ 2 + 2) / 2 := by nlinarith
  have hcosh_τ : Real.cosh τ = (L ^ 2 + 2) / 2 := Real.cosh_arcosh h1lt.le
  have hdouble : Real.cosh τ = 2 * Real.sinh (τ / 2) ^ 2 + 1 := by
    have h1 := Real.cosh_two_mul (τ / 2); have h2 := Real.cosh_sq_sub_sinh_sq (τ / 2)
    rw [show 2 * (τ / 2) = τ by ring] at h1; linarith
  have hpos : 0 ≤ Real.sinh (τ / 2) := Real.sinh_nonneg_iff.mpr (by linarith [Real.arcosh_pos h1lt])
  nlinarith [sq_nonneg (Real.sinh (τ / 2) - L / 2)]

private lemma lorentzBoost2_neg_arsinh {q : ℝ × ℝ × ℝ} (hlt : |q.2.1| < q.1) :
    let L := √(q.1 ^ 2 - q.2.1 ^ 2)
    0 < L ∧ L ^ 2 = q.1 ^ 2 - q.2.1 ^ 2 ∧
      lorentzBoost2 (-Real.arsinh (q.2.1 / L)) q = (L, 0, q.2.2) := by
  dsimp only; set L := √(q.1 ^ 2 - q.2.1 ^ 2)
  have hdiff_pos : 0 < q.1 ^ 2 - q.2.1 ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero; rw [sq_abs] at hsq; linarith
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hdiff_pos
  have hL_sq : L ^ 2 = q.1 ^ 2 - q.2.1 ^ 2 := Real.sq_sqrt hdiff_pos.le
  refine ⟨hL_pos, hL_sq, ?_⟩
  have hcosh : Real.cosh (-Real.arsinh (q.2.1 / L)) = q.1 / L := by
    rw [Real.cosh_neg, Real.cosh_arsinh,
      show 1 + (q.2.1 / L) ^ 2 = (q.1 / L) ^ 2 by field_simp [hL_pos.ne']; linarith [hL_sq],
      Real.sqrt_sq (div_nonneg ((abs_nonneg _).trans hlt.le) hL_pos.le)]
  ext
  · simp only [lorentzBoost2_fst, hcosh, Real.sinh_neg, Real.sinh_arsinh]
    field_simp [hL_pos.ne']; linarith [hL_sq]
  · simp only [lorentzBoost2_snd_fst, hcosh, Real.sinh_neg, Real.sinh_arsinh]; ring
  · simp

private lemma z_le_of_isAdmissible2_zero_L {γ : ℝ → ℝ × ℝ × ℝ} {L z₁ t₁ : ℝ}
    (hL : 0 < L) (hγ : IsAdmissible2 γ (0, 0, 0) (L, 0, z₁) t₁) :
    z₁ ≤ (Real.arcosh ((L ^ 2 + 2) / 2) + Real.sinh (Real.arcosh ((L ^ 2 + 2) / 2))) / 2 := by
  set τ := Real.arcosh ((L ^ 2 + 2) / 2)
  have hsinh_half : Real.sinh (τ / 2) = L / 2 := sinh_half_arcosh hL
  have hsinh_τ : Real.sinh τ = 2 * Real.sinh (τ / 2) * Real.cosh (τ / 2) := by
    simpa [show 2 * (τ / 2) = τ by ring] using Real.sinh_two_mul (τ / 2)
  set sh := Real.sinh (τ / 2); set ch := Real.cosh (τ / 2)
  have hch_sub_sh : ch - sh = Real.exp (-(τ / 2)) := by
    linarith [Real.cosh_neg (τ / 2), Real.sinh_neg (τ / 2), Real.cosh_add_sinh (-(τ / 2))]
  have hch_add_sh : ch + sh = Real.exp (τ / 2) := Real.cosh_add_sinh (τ / 2)
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ (0, 0, 0) (L, 0, z₁) t₁).mp hγ with
    ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  let fU : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1 + ch + (q.1 - sh)
  let fV : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1 + ch - (q.1 - sh)
  have hU_pos : ∀ t ∈ Icc 0 t₁, 0 < fU (γ t) := fun t ht ↦ by
    have habs := abs_y_sub_le_x_sub_of_isAdmissible2 hγ le_rfl ht.1 ht.2; rw [h0] at habs
    change 0 < (γ t).2.1 + ch + ((γ t).1 - sh)
    linarith [(abs_le.mp habs).1, Real.exp_pos (-(τ / 2))]
  have hV_pos : ∀ t ∈ Icc 0 t₁, 0 < fV (γ t) := fun t ht ↦ by
    have habs := abs_y_sub_le_x_sub_of_isAdmissible2 hγ ht.1 ht.2 le_rfl; rw [h1] at habs
    change 0 < (γ t).2.1 + ch - ((γ t).1 - sh)
    linarith [(abs_le.mp habs).2, Real.exp_pos (-(τ / 2)), hsinh_half]
  let gLog : ℝ × ℝ × ℝ → ℝ := fun q ↦ (Real.log (fU q) - Real.log (fV q)) / 4
  let Vopen : Set (ℝ × ℝ × ℝ) := {q | 0 < fU q ∧ 0 < fV q}
  have hVopen : IsOpen Vopen :=
    (isOpen_lt continuous_const (((continuous_fst.comp continuous_snd).add continuous_const).add
      (continuous_fst.sub continuous_const))).inter
      (isOpen_lt continuous_const (((continuous_fst.comp continuous_snd).add continuous_const).sub
        (continuous_fst.sub continuous_const)))
  have hgLog_cd : ContDiffOn ℝ 1 gLog Vopen := by
    have hfU_cd : ContDiff ℝ 1 fU :=
      ((contDiff_fst.comp contDiff_snd).add contDiff_const).add (contDiff_fst.sub contDiff_const)
    have hfV_cd : ContDiff ℝ 1 fV :=
      ((contDiff_fst.comp contDiff_snd).add contDiff_const).sub (contDiff_fst.sub contDiff_const)
    have hU : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.log (fU q)) Vopen :=
      Real.contDiffOn_log.comp hfU_cd.contDiffOn fun q hq ↦ hq.1.ne'
    have hV : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.log (fV q)) Vopen :=
      Real.contDiffOn_log.comp hfV_cd.contDiffOn fun q hq ↦ hq.2.ne'
    exact (hU.sub hV).div_const 4
  have hLog_ftc := lipschitzOnWith_comp_contDiffOn ht₁ hLip hVopen hgLog_cd
    fun t ht ↦ ⟨hU_pos t ht, hV_pos t ht⟩
  let gArea : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 - (sh * q.2.1 + ch * q.1) / 2
  have hgArea_cd : ContDiff ℝ 1 gArea :=
    (contDiff_snd.comp contDiff_snd).sub
      (((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
        (contDiff_const.mul contDiff_fst)).div_const 2)
  have hArea_ftc := lipschitzOnWith_comp_contDiff ht₁ hLip hgArea_cd
  have hArea_sub : gArea (γ t₁) - gArea (γ 0) = z₁ - sh * ch := by
    rw [h0, h1]; simp only [gArea, show L = 2 * sh by linarith [hsinh_half]]; ring
  have hLog_sub : gLog (γ t₁) - gLog (γ 0) = τ / 2 := by
    rw [h0, h1]; simp only [gLog, fU, fV]
    rw [show 0 + ch + (L - sh) = Real.exp (τ / 2) by linarith,
      show 0 + ch - (L - sh) = Real.exp (-(τ / 2)) by linarith,
      show 0 + ch + (0 - sh) = Real.exp (-(τ / 2)) by linarith,
      show 0 + ch - (0 - sh) = Real.exp (τ / 2) by linarith, Real.log_exp, Real.log_exp]; ring
  have hae_le : deriv (gArea ∘ γ) ≤ᵐ[volume.restrict (Icc 0 t₁)] deriv (gLog ∘ γ) := by
    have hdiff := ae_differentiableAt_of_lipschitzOnWith_Icc ht₁ hLip
    rw [ae_restrict_iff' measurableSet_Icc] at hae hdiff
    change ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), deriv (gArea ∘ γ) t ≤ deriv (gLog ∘ γ) t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae, hdiff] with t htU htd htmem
    have hUt : 0 < fU (γ t) := hU_pos t htmem; have hVt : 0 < fV (γ t) := hV_pos t htmem
    have hγd : HasDerivAt γ (deriv γ t) t := (htd htmem).1.hasDerivAt
    have hdx : HasDerivAt (fun s ↦ (γ s).1) (deriv γ t).1 t := hγd.fst
    have hdy : HasDerivAt (fun s ↦ (γ s).2.1) (deriv γ t).2.1 t := hγd.snd.fst
    have hdz : HasDerivAt (fun s ↦ (γ s).2.2) (deriv γ t).2.2 t := hγd.snd.snd
    have hdArea : HasDerivAt (gArea ∘ γ)
        ((deriv γ t).2.2 - (sh * (deriv γ t).2.1 + ch * (deriv γ t).1) / 2) t := by
      change HasDerivAt (fun s ↦ (γ s).2.2 - (sh * (γ s).2.1 + ch * (γ s).1) / 2) _ t
      exact hdz.sub (((hdy.const_mul sh).add (hdx.const_mul ch)).div_const 2)
    have hdLog : HasDerivAt (gLog ∘ γ)
        ((((deriv γ t).2.1 + (deriv γ t).1) / fU (γ t) -
          ((deriv γ t).2.1 - (deriv γ t).1) / fV (γ t)) / 4) t := by
      change HasDerivAt (fun s ↦ (Real.log (fU (γ s)) - Real.log (fV (γ s))) / 4) _ t
      have h1 := (((hdy.add_const ch).add (hdx.sub_const sh)).log hUt.ne').sub
        (((hdy.add_const ch).sub (hdx.sub_const sh)).log hVt.ne')
      simpa [div_eq_mul_inv, mul_comm] using h1.div_const 4
    rw [hdArea.deriv, hdLog.deriv]
    set u := (frameEquiv12 (γ t)).symm (deriv γ t)
    rcases mem_controlSet2_iff.mp (htU htmem) with ⟨hu_quad, hu1_nn⟩
    have hv1 : (deriv γ t).1 = u.1 := (frameEquiv12_symm_fst (γ t) (deriv γ t)).symm
    have hv2 : (deriv γ t).2.1 = u.2.1 := (frameEquiv12_symm_snd_fst (γ t) (deriv γ t)).symm
    have hv3 : (deriv γ t).2.2 = -(γ t).2.1 * u.1 / 2 + (γ t).1 * u.2.1 / 2 + u.2.2 := by
      have hs := frameEquiv12_symm_snd_snd (γ t) (deriv γ t); rw [← hv1, ← hv2]; linarith
    have hab_abs : |u.2.1| ≤ u.1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hu3_le : u.2.2 ≤ √((u.1 + u.2.1) * (u.1 - u.2.1)) :=
      (le_abs_self u.2.2).trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith))
    exact z_bound_algebra hv1 hv2 hv3 hUt hVt
      (by linarith [(abs_le.mp hab_abs).1]) (by linarith [(abs_le.mp hab_abs).2]) hu3_le
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht₁
    hArea_ftc.2.2.1 hLog_ftc.2.2.1 hae_le
  rw [hArea_ftc.2.2.2.1, hLog_ftc.2.2.2.1, hArea_sub, hLog_sub] at hint_le
  linarith [hsinh_τ]

private lemma mem_reachableSet2_zero_imp {q : ℝ × ℝ × ℝ} (hq : q ∈ reachableSet2 (0, 0, 0)) :
    |q.2.1| ≤ q.1 ∧
      |q.2.2| ≤ (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) +
        Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2))) / 2 := by
  rcases (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mp hq with ⟨t₁, γ, hγ⟩
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ (0, 0, 0) q t₁).mp hγ with
    ⟨ht₁, _, h0, h1, _⟩
  have habs_y : |q.2.1| ≤ q.1 := by
    have h := abs_y_sub_le_x_sub_of_isAdmissible2 hγ le_rfl ht₁ le_rfl; rw [h0, h1] at h
    simpa using h
  refine ⟨habs_y, ?_⟩
  rcases eq_or_lt_of_le habs_y with heq | hlt
  · have hz0 : q.2.2 = 0 := by
      rcases abs_cases q.2.1 with ⟨hval, _⟩ | ⟨hval, _⟩
      · exact z_eq_zero_of_isAdmissible2_zero_y_eq_x
          ((show q = (q.1, q.1, q.2.2) from Prod.ext rfl (Prod.ext (by linarith) rfl)) ▸ hγ)
      · have hγr := isAdmissible2_reflYZ2 hγ
        rw [reflYZ2_zero, show reflYZ2 q = (q.1, q.1, -q.2.2) from
          Prod.ext rfl (Prod.ext (by simp; linarith) rfl)] at hγr
        linarith [z_eq_zero_of_isAdmissible2_zero_y_eq_x hγr]
    rw [hz0, abs_zero, show q.1 ^ 2 - q.2.1 ^ 2 = 0 by rw [← sq_abs q.2.1, heq, sub_self]]; norm_num
  · obtain ⟨hL_pos, hL_sq, hboost_q⟩ := lorentzBoost2_neg_arsinh hlt
    set L := √(q.1 ^ 2 - q.2.1 ^ 2)
    have hγb := isAdmissible2_lorentzBoost2 hγ (-Real.arsinh (q.2.1 / L))
    rw [lorentzBoost2_zero_apply, hboost_q] at hγb; rw [← hL_sq]
    refine abs_le.mpr ⟨?_, z_le_of_isAdmissible2_zero_L hL_pos hγb⟩
    have hγbr := isAdmissible2_reflYZ2 hγb
    rw [reflYZ2_zero, show reflYZ2 (L, 0, q.2.2) = (L, 0, -q.2.2) by ext <;> simp] at hγbr
    linarith [z_le_of_isAdmissible2_zero_L hL_pos hγbr]

private lemma line_mem_reachableSet2_zero {x₁ y₁ : ℝ} (hxy : |y₁| ≤ x₁) :
    (x₁, y₁, 0) ∈ reachableSet2 (0, 0, 0) := by
  refine (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
    ⟨1, fun t ↦ (t * x₁, t * y₁, 0), ?_⟩
  refine (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 (u := fun _ ↦ (x₁, y₁, 0))
    zero_le_one (by ext <;> simp) (by ext <;> simp) continuousOn_const
    (fun _ _ ↦ ?_) (fun t _ ↦ ?_)).1
  · rw [mem_controlSet2_iff]
    have hsq : y₁ ^ 2 ≤ x₁ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg y₁) hxy 2; rwa [sq_abs] at h
    exact ⟨by nlinarith, (abs_nonneg y₁).trans hxy⟩
  · have hdx : HasDerivAt (fun s : ℝ ↦ s * x₁) x₁ t := by simpa using (hasDerivAt_id t).mul_const x₁
    have hdy : HasDerivAt (fun s : ℝ ↦ s * y₁) y₁ t := by simpa using (hasDerivAt_id t).mul_const y₁
    have hd := hdx.prodMk (hdy.prodMk (hasDerivAt_const t (0 : ℝ)))
    rwa [show frameEquiv12 (t * x₁, t * y₁, 0) (x₁, y₁, 0) = (x₁, y₁, 0) by ext <;> simp; ring]

private lemma hypArc_isAdmissible2 {s : ℝ} (hs : 0 ≤ s) :
    IsAdmissible2
      (fun t ↦ (Real.sinh (t - s / 2) + Real.sinh (s / 2),
        Real.cosh (t - s / 2) - Real.cosh (s / 2), (t + Real.sinh t) / 2))
      (0, 0, 0) (2 * Real.sinh (s / 2), 0, (s + Real.sinh s) / 2) s := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (Real.sinh (t - s / 2) + Real.sinh (s / 2),
      Real.cosh (t - s / 2) - Real.cosh (s / 2), (t + Real.sinh t) / 2)
  let u : ℝ → ℝ × ℝ × ℝ := fun t ↦ (Real.cosh (t - s / 2), Real.sinh (t - s / 2), 1)
  have h0 : γ 0 = (0, 0, 0) := by ext <;> simp [γ, Real.sinh_neg, Real.cosh_neg]
  have h1 : γ s = (2 * Real.sinh (s / 2), 0, (s + Real.sinh s) / 2) := by
    have hsub : s - s / 2 = s / 2 := by ring
    ext <;> simp [γ, hsub]; ring
  have hu_cont : ContinuousOn u (Icc 0 s) :=
    ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).prodMk
      ((Real.continuous_sinh.comp (continuous_id.sub continuous_const)).prodMk
        continuous_const)).continuousOn
  refine (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 hs h0 h1 hu_cont
    (fun t _ ↦ ?_) (fun t _ ↦ ?_)).1
  · rw [mem_controlSet2_iff]
    exact ⟨by simp only [u]; linarith [Real.cosh_sq_sub_sinh_sq (t - s / 2)], (Real.cosh_pos _).le⟩
  · have hdt : HasDerivAt (fun r : ℝ ↦ r - s / 2) 1 t := (hasDerivAt_id t).sub_const (s / 2)
    have hdx : HasDerivAt (fun r ↦ Real.sinh (r - s / 2) + Real.sinh (s / 2))
        (Real.cosh (t - s / 2)) t := by
      simpa using ((Real.hasDerivAt_sinh (t - s / 2)).comp t hdt).add_const (Real.sinh (s / 2))
    have hdy : HasDerivAt (fun r ↦ Real.cosh (r - s / 2) - Real.cosh (s / 2))
        (Real.sinh (t - s / 2)) t := by
      simpa using ((Real.hasDerivAt_cosh (t - s / 2)).comp t hdt).sub_const (Real.cosh (s / 2))
    have hdz : HasDerivAt (fun r ↦ (r + Real.sinh r) / 2) ((1 + Real.cosh t) / 2) t :=
      ((hasDerivAt_id t).add (Real.hasDerivAt_sinh t)).div_const 2
    have hframe : frameEquiv12 (γ t) (u t) =
        (Real.cosh (t - s / 2), Real.sinh (t - s / 2), (1 + Real.cosh t) / 2) := by
      ext <;> simp [u]; simp only [γ]
      have hch := Real.cosh_add (t - s / 2) (s / 2)
      rw [show t - s / 2 + s / 2 = t by ring] at hch
      linarith [Real.cosh_sq_sub_sinh_sq (t - s / 2)]
    rw [hframe]; exact hdx.prodMk (hdy.prodMk hdz)

/-- Simplified exact description of the reachable set `reachableSet2 (0, 0, 0)` from the identity
for the second Lorentzian problem on the Heisenberg group. -/
theorem reachableSet2_zero_eq_simple :
    reachableSet2 (0, 0, 0) =
      {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.1 ∧
        |q.2.2| ≤ (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) +
          Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2))) / 2} := by
  ext q; constructor
  · exact mem_reachableSet2_zero_imp
  · rintro ⟨hxy, hz⟩
    by_cases hz0 : q.2.2 = 0
    · rw [show q = (q.1, q.2.1, 0) from Prod.ext rfl (Prod.ext rfl hz0)]
      exact line_mem_reachableSet2_zero hxy
    · have hlt : |q.2.1| < q.1 := by
        rcases eq_or_lt_of_le hxy with heq | hlt
        · rw [show q.1 ^ 2 - q.2.1 ^ 2 = 0 by rw [← sq_abs q.2.1, heq, sub_self]] at hz
          exact absurd (abs_nonpos_iff.mp (by simpa using hz)) hz0
        · exact hlt
      obtain ⟨hL_pos, hL_sq, hboost_q⟩ := lorentzBoost2_neg_arsinh hlt
      set L := √(q.1 ^ 2 - q.2.1 ^ 2)
      set τ := Real.arcosh ((L ^ 2 + 2) / 2)
      have hτ_nn : 0 ≤ τ := Real.arcosh_nonneg (by nlinarith)
      have hsinh_half : Real.sinh (τ / 2) = L / 2 := sinh_half_arcosh hL_pos
      have hz_bound : |q.2.2| ≤ (τ + Real.sinh τ) / 2 := by
        rwa [show τ = Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) by dsimp only [τ]; rw [hL_sq]]
      rcases intermediate_value_Icc hτ_nn
          (((continuous_id.add Real.continuous_sinh).div_const 2).continuousOn)
          (⟨by simp [abs_nonneg], hz_bound⟩ :
            |q.2.2| ∈ Icc ((0 + Real.sinh 0) / 2) ((τ + Real.sinh τ) / 2)) with
        ⟨s, ⟨hs0, hsτ⟩, hs_eq⟩
      have hℓ_le : 2 * Real.sinh (s / 2) ≤ L := by
        linarith [Real.sinh_le_sinh.mpr (show s / 2 ≤ τ / 2 by linarith), hsinh_half]
      rcases (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mp
          (line_mem_reachableSet2_zero (x₁ := L - 2 * Real.sinh (s / 2)) (y₁ := 0)
            (by simp; linarith)) with ⟨t_a, γ_a, hγ_a⟩
      have hγ_b := (hypArc_isAdmissible2 hs0).symmLeftMul frameEquiv12_symm_fderiv_symmLeftMul
        (L - 2 * Real.sinh (s / 2), 0, 0)
      have hmul0 : symmLeftMul (L - 2 * Real.sinh (s / 2), 0, 0) (0, 0, 0) =
          (L - 2 * Real.sinh (s / 2), 0, 0) := by rw [symmLeftMul_def]; ext <;> simp
      have hs_eq' : (s + Real.sinh s) / 2 = |q.2.2| := hs_eq
      have hmul1 : symmLeftMul (L - 2 * Real.sinh (s / 2), 0, 0)
          (2 * Real.sinh (s / 2), 0, (s + Real.sinh s) / 2) = (L, 0, |q.2.2|) := by
        rw [symmLeftMul_def, hs_eq']; ext <;> simp
      rw [hmul0, hmul1] at hγ_b
      have hL_abs : (L, 0, |q.2.2|) ∈ reachableSet2 (0, 0, 0) :=
        (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
          ⟨t_a + s, _, hγ_a.concat hγ_b⟩
      have hL_z : (L, 0, q.2.2) ∈ reachableSet2 (0, 0, 0) := by
        rcases le_or_gt 0 q.2.2 with hznn | hzneg
        · rwa [abs_of_nonneg hznn] at hL_abs
        · rw [abs_of_neg hzneg] at hL_abs
          rcases (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mp hL_abs with
            ⟨t_c, γ_c, hγ_c⟩
          have hγ_cr := isAdmissible2_reflYZ2 hγ_c
          rw [reflYZ2_zero, show reflYZ2 (L, 0, -q.2.2) = (L, 0, q.2.2) by ext <;> simp] at hγ_cr
          exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨t_c, _, hγ_cr⟩
      rcases (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mp hL_z with
        ⟨t_d, γ_d, hγ_d⟩
      have hγ_db := isAdmissible2_lorentzBoost2 hγ_d (Real.arsinh (q.2.1 / L))
      have hboost_L : lorentzBoost2 (Real.arsinh (q.2.1 / L)) (L, 0, q.2.2) = q := by
        rw [← hboost_q, lorentzBoost2_cancel_neg]
      rw [lorentzBoost2_zero_apply, hboost_L] at hγ_db
      exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨t_d, _, hγ_db⟩

/-- Exact two-branch description of the reachable set `reachableSet2 (0, 0, 0)` from the identity,
matching the union decomposition in Section 3.4 with the future-cone condition `|y| ≤ x` restored
on the `z ≠ 0` branch. -/
theorem reachableSet2_zero_eq :
    reachableSet2 (0, 0, 0) =
      {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.1 ∧ 0 < |q.2.2| ∧
        |q.2.2| ≤ (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2) +
          Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2))) / 2} ∪
      {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.1 ∧ q.2.2 = 0} := by
  rw [reachableSet2_zero_eq_simple]; ext q; simp only [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hxy, hz⟩
    by_cases hz0 : q.2.2 = 0
    · exact Or.inr ⟨hxy, hz0⟩
    · exact Or.inl ⟨hxy, abs_pos.mpr hz0, hz⟩
  · rintro (⟨hxy, _, hz⟩ | ⟨hxy, hz0⟩)
    · exact ⟨hxy, hz⟩
    · refine ⟨hxy, ?_⟩; rw [hz0, abs_zero]
      have h1le : 1 ≤ (q.1 ^ 2 - q.2.1 ^ 2 + 2) / 2 := by
        have hsq : q.2.1 ^ 2 ≤ q.1 ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg q.2.1) hxy 2; rwa [sq_abs] at h
        linarith
      linarith [Real.sinh_nonneg_iff.mpr (Real.arcosh_nonneg h1le), Real.arcosh_nonneg h1le]

/-- Left-translation formula `reachableSet2 q₀ = symmLeftMul q₀ '' reachableSet2 (0, 0, 0)` for the
reachable set from an arbitrary initial point `q₀ : ℝ × ℝ × ℝ`. -/
theorem reachableSet2_eq_image_symmLeftMul (q₀ : ℝ × ℝ × ℝ) :
    reachableSet2 q₀ = symmLeftMul q₀ '' reachableSet2 (0, 0, 0) := by
  ext q
  have hmul0 : symmLeftMul q₀ (0, 0, 0) = q₀ := by rw [symmLeftMul_def]; exact symmMul_zero q₀
  constructor
  · intro hq
    refine ⟨symmLeftMul (symmInv q₀) q, ?_, symmLeftMul_cancel_inv q₀ q⟩
    have hiff := mem_causalFuture_symmLeftMul_iff (U := controlSet2)
      frameEquiv12_symm_fderiv_symmLeftMul q₀ (0, 0, 0) (symmLeftMul (symmInv q₀) q)
    rw [hmul0, symmLeftMul_cancel_inv] at hiff; exact hiff.mp hq
  · rintro ⟨r, hr, rfl⟩
    have hiff := mem_causalFuture_symmLeftMul_iff (U := controlSet2)
      frameEquiv12_symm_fderiv_symmLeftMul q₀ (0, 0, 0) r
    rw [hmul0] at hiff; exact hiff.mpr hr

/-- Counterexample showing that `(-2, 0, 1 / 2)` satisfies the unguarded inequality
`|z| ≤ (t + sinh t) / 2` with `t = arcosh ((x² - y² + 2) / 2)` and `0 < |z|`, yet does not belong
to `reachableSet2 (0, 0, 0)` because `x < 0`. -/
theorem notMem_reachableSet2_zero_neg_two :
    ((-2 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∉ reachableSet2 (0, 0, 0) ∧
      1 ≤ ((-2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 + 2) / 2 ∧
      0 < |(1 / 2 : ℝ)| ∧
      |(1 / 2 : ℝ)| ≤ (Real.arcosh (((-2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 + 2) / 2) +
        Real.sinh (Real.arcosh (((-2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 + 2) / 2))) / 2 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [reachableSet2_zero_eq_simple]; simp only [mem_ofPred_eq, abs_zero]; norm_num
  · have h3 : ((-2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 + 2) / 2 = 3 := by norm_num
    rw [h3, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have harc_nn : 0 ≤ Real.arcosh 3 := Real.arcosh_nonneg (by norm_num)
    have hsinh : Real.sinh (Real.arcosh 3) = √((3 : ℝ) ^ 2 - 1) := Real.sinh_arcosh (by norm_num)
    have hsqrt : (2 : ℝ) ≤ √((3 : ℝ) ^ 2 - 1) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith

/-- Counterexample showing that `(-1, 0, 0)` belongs to `reachableSet2 (-1, 0, 0)` (at zero time)
but does not belong to `reachableSet2 (0, 0, 0)`, witnessing that `reachableSet2 q₀` depends on the
initial point `q₀` via left translation. -/
theorem mem_reachableSet2_self_notMem_zero_formula :
    ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ reachableSet2 (-1, 0, 0) ∧
      ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ reachableSet2 (0, 0, 0) := by
  refine ⟨?_, ?_⟩
  · exact (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
      ⟨0, fun _ ↦ (-1, 0, 0), isAdmissibleTraj_zero frameEquiv12 zero_mem_controlSet2 (-1, 0, 0)⟩
  · rw [reachableSet2_zero_eq_simple]; simp only [mem_ofPred_eq, abs_zero]; norm_num

end ReachableSet2

/-! ### 3. Finiteness of Lorentzian Distance and Existence of Optimal Trajectories -/

section Maximizers2

private lemma integrable_control_sqrt {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible2 γ q₀ q₁ t₁) :
    IntervalIntegrable
      (fun t ↦ √(((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.2 ^ 2)) volume 0 t₁ := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ q₀ q₁ t₁).mp hγ with
    ⟨ht₁, ⟨_, hLip⟩, _, _, hae⟩
  have hint_g := intervalIntegrable_sqrt_abs_metric lorentzMetric2 ht₁ hLip
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁] at hint_g ⊢
  refine hint_g.congr ?_
  filter_upwards [hae] with t hu
  rcases mem_controlSet2_iff.mp hu with ⟨hq, _⟩
  let f : ℝ × ℝ × ℝ := deriv γ t; have hm := lorentzMetric2_apply (γ t) f f
  change √|((lorentzMetric2 (γ t)) f) f| = _
  rw [hm, lorentzBilin23_self, lorentzQuad23_def, abs_of_nonpos hq]; congr 1; ring

private lemma lorentzianLength2_le_fst_sub {γ : ℝ → ℝ × ℝ × ℝ} {q₀ q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hγ : IsAdmissible2 γ q₀ q₁ t₁) : lorentzianLength2 γ t₁ ≤ q₁.1 - q₀.1 := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ q₀ q₁ t₁).mp hγ with
    ⟨ht₁, ⟨K, hLip⟩, h0, h1, hae⟩
  have hx_ftc := lipschitz_coord_ftc le_rfl ht₁ hLip projX2
  have hae_le : (fun t ↦ √(((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.2 ^ 2)) ≤ᵐ[volume.restrict (Icc 0 t₁)]
      deriv (projX2 ∘ γ) := by
    have hdx := hx_ftc.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hae hdx
    change ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), _ ≤ deriv (projX2 ∘ γ) t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae, hdx] with t htU htd htmem
    rcases mem_controlSet2_iff.mp (htU htmem) with ⟨_, hu1⟩; rw [htd htmem]
    have hle : ((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.1 ^ 2 -
        ((frameEquiv12 (γ t)).symm (deriv γ t)).2.2 ^ 2 ≤
        ((frameEquiv12 (γ t)).symm (deriv γ t)).1 ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq hu1]; simp [projX2])
  have hint_mono := intervalIntegral.integral_mono_ae_restrict ht₁
    (integrable_control_sqrt hγ) hx_ftc.1 hae_le
  rw [← lorentzianLength2_eq_control hγ, hx_ftc.2.1, h0, h1] at hint_mono
  simpa [projX2] using hint_mono

/-- The Lorentzian distance `lorentzianDist2 q₀ q₁` for the second problem is finite for every pair
of points `q₀, q₁ : ℝ × ℝ × ℝ`. -/
theorem lorentzianDist2_lt_top (q₀ q₁ : ℝ × ℝ × ℝ) : lorentzianDist2 q₀ q₁ < ⊤ := by
  have hle : lorentzianDist2 q₀ q₁ ≤ ENNReal.ofReal (q₁.1 - q₀.1) := by
    change lorentzianDist frameEquiv12 controlSet2 lorentzMetric2 q₀ q₁ ≤
      ENNReal.ofReal (q₁.1 - q₀.1)
    rw [lorentzianDist_def]
    exact iSup_le fun ⟨⟨_, _⟩, hγ⟩ ↦ ENNReal.ofReal_le_ofReal (lorentzianLength2_le_fst_sub hγ)
  exact hle.trans_lt ENNReal.ofReal_lt_top

private def IsUnitDiskPair (y w : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ w 0 = 0 ∧ ∀ a b : ℝ, (y b - y a) ^ 2 + (w b - w a) ^ 2 ≤ (b - a) ^ 2

private lemma lipschitzWith_of_isUnitDiskPair {y w : ℝ → ℝ} (h : IsUnitDiskPair y w) :
    LipschitzWith 1 y ∧ LipschitzWith 1 w := by
  have haux : ∀ f : ℝ → ℝ, (∀ a b, (f b - f a) ^ 2 ≤ (b - a) ^ 2) → LipschitzWith 1 f :=
    fun f hf ↦ LipschitzWith.mk_one fun b a ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      have hsq : |f b - f a| ^ 2 ≤ |b - a| ^ 2 := by rw [sq_abs, sq_abs]; exact hf a b
      nlinarith [abs_nonneg (f b - f a), abs_nonneg (b - a)]
  exact ⟨haux y fun a b ↦ by linarith [h.2.2 a b, sq_nonneg (w b - w a)],
    haux w fun a b ↦ by linarith [h.2.2 a b, sq_nonneg (y b - y a)]⟩

private def xGraphTraj (y w : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (s, y s, s * y s / 2 + w s - ∫ r in (0 : ℝ)..s, y r)

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun t ↦ ∫ r in (0 : ℝ)..t, f r) (f s) s :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable 0 s)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).hasDerivAt

private lemma contDiff_one_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (fun t ↦ ∫ r in (0 : ℝ)..t, f r) :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_integral_of_continuous hf s).differentiableAt,
    by simpa [show deriv (fun t ↦ ∫ r in (0 : ℝ)..t, f r) = f from
      funext fun s ↦ (hasDerivAt_integral_of_continuous hf s).deriv] using hf⟩

private lemma deriv_sq_add_sq_le_one {y w : ℝ → ℝ} (h : IsUnitDiskPair y w) {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hw : DifferentiableAt ℝ w s) :
    deriv y s ^ 2 + deriv w s ^ 2 ≤ 1 := by
  have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hy.hasDerivAt).pow 2).add
    ((hasDerivAt_iff_tendsto_slope_zero.mp hw.hasDerivAt).pow 2)
  refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
  have h1 := h.2.2 s (s + t); rw [add_sub_cancel_left] at h1
  rw [show (t⁻¹ • (y (s + t) - y s)) ^ 2 + (t⁻¹ • (w (s + t) - w s)) ^ 2 =
      ((y (s + t) - y s) ^ 2 + (w (s + t) - w s) ^ 2) / t ^ 2 by
    simp only [smul_eq_mul]; field_simp [ht], div_le_one (pow_two_pos_of_ne_zero ht)]
  exact h1

private lemma xGraphTraj_coframe_ae {L : ℝ} (hL : 0 ≤ L) {y w : ℝ → ℝ} (hyw : IsUnitDiskPair y w) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      (frameEquiv12 (xGraphTraj y w s)).symm (deriv (xGraphTraj y w) s) =
        (1, deriv y s, deriv w s) ∧ deriv y s ^ 2 + deriv w s ^ 2 ≤ 1 := by
  obtain ⟨hy_lip, hw_lip⟩ := lipschitzWith_of_isUnitDiskPair hyw
  have hLip_aux : LipschitzOnWith 1 (fun s : ℝ ↦ (s, y s, w s)) (Icc 0 L) := by
    simpa using LipschitzWith.id.lipschitzOnWith.prodMk
      (hy_lip.lipschitzOnWith.prodMk hw_lip.lipschitzOnWith)
  filter_upwards [ae_differentiableAt_of_lipschitzOnWith_Icc hL hLip_aux] with s hd
  have hdz : HasDerivAt (fun t ↦ t * y t / 2 + w t - ∫ r in (0 : ℝ)..t, y r)
      ((1 * y s + s * deriv y s) / 2 + deriv w s - y s) s :=
    ((((hasDerivAt_id s).mul hd.1.snd.fst.hasDerivAt).div_const 2).add
      hd.1.snd.snd.hasDerivAt).sub (hasDerivAt_integral_of_continuous hy_lip.continuous s)
  have hdγ : HasDerivAt (xGraphTraj y w)
      (1, deriv y s, (1 * y s + s * deriv y s) / 2 + deriv w s - y s) s :=
    (hasDerivAt_id s).prodMk (hd.1.snd.fst.hasDerivAt.prodMk hdz)
  refine ⟨by rw [hdγ.deriv]; ext <;> simp [xGraphTraj]; ring,
    deriv_sq_add_sq_le_one hyw hd.1.snd.fst hd.1.snd.snd⟩

private lemma xGraphTraj_admissible_and_length {L : ℝ} (hL : 0 ≤ L) {y w : ℝ → ℝ}
    (hyw : IsUnitDiskPair y w) :
    IsAdmissible2 (xGraphTraj y w) (0, 0, 0) (xGraphTraj y w L) L ∧
      lorentzianLength2 (xGraphTraj y w) L =
        ∫ s in (0 : ℝ)..L, √(1 - deriv y s ^ 2 - deriv w s ^ 2) := by
  obtain ⟨hy_lip, hw_lip⟩ := lipschitzWith_of_isUnitDiskPair hyw
  have hLip_aux : LipschitzOnWith 1 (fun s : ℝ ↦ (s, y s, w s)) (Icc 0 L) := by
    simpa using LipschitzWith.id.lipschitzOnWith.prodMk
      (hy_lip.lipschitzOnWith.prodMk hw_lip.lipschitzOnWith)
  have hfz_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.1 / 2 + q.2.2 -
      ∫ r in (0 : ℝ)..q.1, y r) :=
    (((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).div_const 2).add
      (contDiff_snd.comp contDiff_snd)).sub
      ((contDiff_one_integral_of_continuous hy_lip.continuous).comp contDiff_fst)
  obtain ⟨Kz, hLip_z⟩ := (lipschitzOnWith_comp_contDiff hL hLip_aux hfz_cd).1
  have hLip_yw : LipschitzOnWith (max 1 (max 1 Kz)) (xGraphTraj y w) (Icc 0 L) :=
    LipschitzWith.id.lipschitzOnWith.prodMk (hy_lip.lipschitzOnWith.prodMk hLip_z)
  have hae_coframe := xGraphTraj_coframe_ae hL hyw
  have hadm : IsAdmissible2 (xGraphTraj y w) (0, 0, 0) (xGraphTraj y w L) L := by
    refine (isAdmissibleTraj_def frameEquiv12 controlSet2 _ _ _ L).mpr
      ⟨hL, ⟨_, hLip_yw⟩, by simp [xGraphTraj, hyw.1, hyw.2.1], rfl, ?_⟩
    filter_upwards [hae_coframe] with s ⟨heq, hsq⟩
    rw [heq, mem_controlSet2_iff]; exact ⟨by simp; linarith, zero_le_one⟩
  refine ⟨hadm, ?_⟩
  rw [lorentzianLength2_eq_control hadm]; refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae_coframe
  filter_upwards [hae_coframe] with s hs hsmem
  rw [uIoc_of_le hL] at hsmem; rw [(hs (Ioc_subset_Icc_self hsmem)).1]; simp

private lemma minkowski_integral_ineq {a b : ℝ} (hab : a ≤ b) {u1 u2 u3 : ℝ → ℝ}
    (hi1 : IntervalIntegrable u1 volume a b) (hi2 : IntervalIntegrable u2 volume a b)
    (hi3 : IntervalIntegrable u3 volume a b)
    (hiL : IntervalIntegrable (fun r ↦ √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)) volume a b)
    (hcone : ∀ᵐ r ∂(volume.restrict (Icc a b)), u2 r ^ 2 + u3 r ^ 2 ≤ u1 r ^ 2 ∧ 0 ≤ u1 r) :
    (∫ r in a..b, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)) ^ 2 +
        (∫ r in a..b, u2 r) ^ 2 + (∫ r in a..b, u3 r) ^ 2 ≤
      (∫ r in a..b, u1 r) ^ 2 := by
  set I := ∫ r in a..b, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)
  set dy := ∫ r in a..b, u2 r; set dw := ∫ r in a..b, u3 r; set dx := ∫ r in a..b, u1 r
  set S := √(I ^ 2 + dy ^ 2 + dw ^ 2)
  have hS_sq : S ^ 2 = I ^ 2 + dy ^ 2 + dw ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hS0 : S = 0
  · rw [← hS_sq, hS0]; norm_num; exact sq_nonneg dx
  · have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
    set b1 := I / S; set b2 := dy / S; set b3 := dw / S
    have hb_norm : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1 := by
      dsimp only [b1, b2, b3]; field_simp [hS_pos.ne']; linarith [hS_sq]
    have hae_cs : (fun r ↦ b1 * √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2) + b2 * u2 r + b3 * u3 r)
        ≤ᵐ[volume.restrict (Icc a b)] u1 := by
      change ∀ᵐ r ∂(volume.restrict (Icc a b)), _ ≤ u1 r
      filter_upwards [hcone] with r ⟨hq, hu1_nn⟩
      set A1 := √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)
      have hA1_sq : A1 ^ 2 = u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2 := Real.sq_sqrt (by linarith)
      have hdiff : (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * (A1 ^ 2 + u2 r ^ 2 + u3 r ^ 2) -
          (b1 * A1 + b2 * u2 r + b3 * u3 r) ^ 2 =
          (b1 * u2 r - b2 * A1) ^ 2 + (b1 * u3 r - b3 * A1) ^ 2 +
            (b2 * u3 r - b3 * u2 r) ^ 2 := by ring
      have hlag : (b1 * A1 + b2 * u2 r + b3 * u3 r) ^ 2 ≤ u1 r ^ 2 := by
        nlinarith [sq_nonneg (b1 * u2 r - b2 * A1), sq_nonneg (b1 * u3 r - b3 * A1),
          sq_nonneg (b2 * u3 r - b3 * u2 r)]
      nlinarith [sq_nonneg (b1 * A1 + b2 * u2 r + b3 * u3 r + u1 r)]
    have hmono := intervalIntegral.integral_mono_ae_restrict hab
      (((hiL.const_mul b1).add (hi2.const_mul b2)).add (hi3.const_mul b3)) hi1 hae_cs
    rw [intervalIntegral.integral_add ((hiL.const_mul b1).add (hi2.const_mul b2))
        (hi3.const_mul b3),
      intervalIntegral.integral_add (hiL.const_mul b1) (hi2.const_mul b2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have heval : b1 * I + b2 * dy + b3 * dw = S := by
      dsimp only [b1, b2, b3]; field_simp [hS_pos.ne']; linarith [hS_sq]
    rw [heval] at hmono; rw [← hS_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hmono 2

private def dyadicPt (L : ℝ) (m j : ℕ) : ℝ := (j : ℝ) * L / (2 ^ m : ℝ)

private lemma dyadicPt_mem_Icc {L : ℝ} (hL : 0 ≤ L) (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicPt L m j ∈ Icc 0 L := by
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨by dsimp [dyadicPt]; positivity, ?_⟩
  dsimp [dyadicPt]; rw [div_le_iff₀ hpow]; nlinarith [show (j : ℝ) ≤ 2 ^ m by exact_mod_cast hj]

private lemma dyadicPt_mono (L : ℝ) (m j : ℕ) (hL : 0 ≤ L) :
    dyadicPt L m j ≤ dyadicPt L m (j + 1) := by dsimp [dyadicPt]; gcongr; exact_mod_cast j.le_succ

private lemma sum_integral_dyadicPt {L : ℝ} (hL : 0 ≤ L) (m : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 L) :
    ∑ j ∈ Finset.range (2 ^ m), ∫ s in dyadicPt L m j..dyadicPt L m (j + 1), f s =
      ∫ s in (0 : ℝ)..L, f s := by
  have h0 : dyadicPt L m 0 = 0 := by simp [dyadicPt]
  have hN : dyadicPt L m (2 ^ m) = L := by
    simp only [dyadicPt, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  simpa [h0, hN] using intervalIntegral.sum_integral_adjacent_intervals (a := dyadicPt L m)
    (n := 2 ^ m) (f := f) fun j hj ↦ hf.mono_set (by
      rw [uIcc_of_le (dyadicPt_mono L m j hL), uIcc_of_le hL]
      exact Icc_subset_Icc (dyadicPt_mem_Icc hL m hj.le).1 (dyadicPt_mem_Icc hL m hj).2)

private def dyadicSum (L : ℝ) (m : ℕ) (y w : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ m),
    √((dyadicPt L m (j + 1) - dyadicPt L m j) ^ 2 -
      (y (dyadicPt L m (j + 1)) - y (dyadicPt L m j)) ^ 2 -
      (w (dyadicPt L m (j + 1)) - w (dyadicPt L m j)) ^ 2)

private lemma xGraphTraj_length_le_dyadicSum {L : ℝ} (hL : 0 < L) {y w : ℝ → ℝ}
    (hyw : IsUnitDiskPair y w) (m : ℕ) :
    lorentzianLength2 (xGraphTraj y w) L ≤ dyadicSum L m y w := by
  obtain ⟨hadm, hlen_eq⟩ := xGraphTraj_admissible_and_length hL.le hyw
  obtain ⟨hy_lip, hw_lip⟩ := lipschitzWith_of_isUnitDiskPair hyw
  have hint_sq : IntervalIntegrable (fun s ↦ √(1 ^ 2 - deriv y s ^ 2 - deriv w s ^ 2))
      volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp
      (integrable_control_sqrt hadm)).congr ?_
    filter_upwards [xGraphTraj_coframe_ae hL.le hyw] with s ⟨hco, _⟩; rw [hco]
  rw [hlen_eq, show (∫ s in (0 : ℝ)..L, √(1 - deriv y s ^ 2 - deriv w s ^ 2)) =
      ∫ s in (0 : ℝ)..L, √(1 ^ 2 - deriv y s ^ 2 - deriv w s ^ 2) by simp only [one_pow],
    ← sum_integral_dyadicPt hL.le m hint_sq, dyadicSum]
  refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  set a := dyadicPt L m j; set b := dyadicPt L m (j + 1)
  have hab : a ≤ b := dyadicPt_mono L m j hL.le
  have hsub_uIcc : uIcc a b ⊆ uIcc 0 L := by
    rw [uIcc_of_le hab, uIcc_of_le hL.le]
    exact Icc_subset_Icc (dyadicPt_mem_Icc hL.le m hj.le).1 (dyadicPt_mem_Icc hL.le m hj).2
  have hac_y_ab := (hy_lip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hac_w_ab := (hw_lip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hLip_aux0 : LipschitzOnWith 1 (fun s : ℝ ↦ (s, y s, w s)) (Icc 0 L) := by
    simpa using LipschitzWith.id.lipschitzOnWith.prodMk
      (hy_lip.lipschitzOnWith.prodMk hw_lip.lipschitzOnWith)
  have hdiff_aux := ae_differentiableAt_of_lipschitzOnWith_Icc hL.le hLip_aux0
  rw [ae_restrict_iff' measurableSet_Icc] at hdiff_aux
  have hcone_ab : ∀ᵐ s ∂(volume.restrict (Icc a b)),
      deriv y s ^ 2 + deriv w s ^ 2 ≤ (1 : ℝ) ^ 2 ∧ 0 ≤ (1 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hdiff_aux] with s hds hs_ab
    have hs_0L : s ∈ Icc 0 L := ⟨(dyadicPt_mem_Icc hL.le m hj.le).1.trans hs_ab.1,
      hs_ab.2.trans (dyadicPt_mem_Icc hL.le m hj).2⟩
    exact ⟨by simpa using deriv_sq_add_sq_le_one hyw (hds hs_0L).1.snd.fst (hds hs_0L).1.snd.snd,
      zero_le_one⟩
  have hineq := minkowski_integral_ineq hab intervalIntegrable_const
    hac_y_ab.intervalIntegrable_deriv hac_w_ab.intervalIntegrable_deriv
    (hint_sq.mono_set hsub_uIcc) hcone_ab
  rw [hac_y_ab.integral_deriv_eq_sub, hac_w_ab.integral_deriv_eq_sub,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at hineq
  simp only [one_pow] at hineq ⊢; exact Real.le_sqrt_of_sq_le (by linarith)

private def dyadicIdx (L : ℝ) (m : ℕ) (s : ℝ) : ℕ := ⌊s * (2 ^ m : ℝ) / L⌋₊

private def dyadicStep (L : ℝ) (y w : ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  let j := dyadicIdx L m s; let a := dyadicPt L m j; let b := dyadicPt L m (j + 1)
  √(1 - ((y b - y a) / (b - a)) ^ 2 - ((w b - w a) / (b - a)) ^ 2)

private lemma tendsto_dyadic_quotient {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo 0 L) (hf : DifferentiableAt ℝ f s) :
    Tendsto (fun m : ℕ ↦
      let j := dyadicIdx L m s
      (f (dyadicPt L m (j + 1)) - f (dyadicPt L m j)) /
        (dyadicPt L m (j + 1) - dyadicPt L m j)) atTop (𝓝 (deriv f s)) := by
  have hdf := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hf.hasDerivAt)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hdf (half_pos hε))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) :
      Tendsto (fun m : ℕ ↦ L / (2 ^ m : ℝ)) atTop (𝓝 0)) δ hδ
  refine ⟨N, fun m hm ↦ ?_⟩
  set j := dyadicIdx L m s; set a := dyadicPt L m j; set b := dyadicPt L m (j + 1)
  have hpow_pos : (0 : ℝ) < 2 ^ m := by positivity
  have hba_eq : b - a = L / (2 ^ m : ℝ) := by dsimp only [a, b, dyadicPt]; push_cast; ring
  have hba_pos : 0 < b - a := by rw [hba_eq]; positivity
  have hba_lt : b - a < δ := by
    have h := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h; rwa [hba_eq]
  have has : a ≤ s := by
    dsimp only [a, dyadicPt, j, dyadicIdx]; rw [div_le_iff₀ hpow_pos, ← le_div_iff₀ hL]
    exact Nat.floor_le (div_nonneg (mul_nonneg hs.1.le hpow_pos.le) hL.le)
  have hsb : s < b := by
    dsimp only [b, dyadicPt, j, dyadicIdx]
    have hlt := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (s * (2 ^ m : ℝ) / L))
    exact (lt_div_iff₀ hpow_pos).mpr (by push_cast; exact hlt)
  have ha_err : |f a - f s - (a - s) * deriv f s| ≤ (ε / 2) * (s - a) := by
    simpa [Real.norm_eq_abs, smul_eq_mul, abs_of_nonpos (sub_nonpos.mpr has)] using
      hball (show dist a s < δ by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  have hb_err : |f b - f s - (b - s) * deriv f s| ≤ (ε / 2) * (b - s) := by
    simpa [Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.mpr hsb)] using
      hball (show dist b s < δ by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq, show (f b - f a) / (b - a) - deriv f s =
      ((f b - f s - (b - s) * deriv f s) - (f a - f s - (a - s) * deriv f s)) / (b - a) by
    field_simp [hba_pos.ne']; ring, abs_div, abs_of_pos hba_pos, div_lt_iff₀ hba_pos]
  nlinarith [abs_sub (f b - f s - (b - s) * deriv f s) (f a - f s - (a - s) * deriv f s)]

private lemma measurable_dyadicStep (L : ℝ) (y w : ℝ → ℝ) (m : ℕ) :
    Measurable (dyadicStep L y w m) := by
  let g : ℕ → ℝ := fun j ↦
    √(1 - ((y (dyadicPt L m (j + 1)) - y (dyadicPt L m j)) /
        (dyadicPt L m (j + 1) - dyadicPt L m j)) ^ 2 -
      ((w (dyadicPt L m (j + 1)) - w (dyadicPt L m j)) /
        (dyadicPt L m (j + 1) - dyadicPt L m j)) ^ 2)
  exact (measurable_from_nat (f := g)).comp
    (Nat.measurable_floor.comp ((measurable_id.mul_const _).div_const L))

private lemma dyadicStep_norm_le_one (L : ℝ) (y w : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    ‖dyadicStep L y w m s‖ ≤ 1 := by
  change ‖√(1 - _ ^ 2 - _ ^ 2)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [sq_nonneg ((y (dyadicPt L m (dyadicIdx L m s + 1)) -
      y (dyadicPt L m (dyadicIdx L m s))) /
        (dyadicPt L m (dyadicIdx L m s + 1) - dyadicPt L m (dyadicIdx L m s))),
    sq_nonneg ((w (dyadicPt L m (dyadicIdx L m s + 1)) -
      w (dyadicPt L m (dyadicIdx L m s))) /
        (dyadicPt L m (dyadicIdx L m s + 1) - dyadicPt L m (dyadicIdx L m s)))]

private lemma integral_dyadicStep_eq_dyadicSum {L : ℝ} (hL : 0 < L) (y w : ℝ → ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..L, dyadicStep L y w m s = dyadicSum L m y w := by
  have hint : IntervalIntegrable (dyadicStep L y w m) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
    exact Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1))
      (measurable_dyadicStep L y w m).aestronglyMeasurable
      (Eventually.of_forall (dyadicStep_norm_le_one L y w m))
  rw [← sum_integral_dyadicPt hL.le m hint, dyadicSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  set a := dyadicPt L m j; set b := dyadicPt L m (j + 1)
  have hab : a ≤ b := dyadicPt_mono L m j hL.le
  have hba_pos : 0 < b - a := by
    rw [show b - a = L / (2 ^ m : ℝ) by dsimp [a, b, dyadicPt]; push_cast; ring]; positivity
  have hcongr : ∫ s in a..b, dyadicStep L y w m s =
      ∫ _ in a..b, √(1 - ((y b - y a) / (b - a)) ^ 2 - ((w b - w a) / (b - a)) ^ 2) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (dyadicPt_mem_Icc hL.le m hj.le).1.trans hs.1.le
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    have hidx : dyadicIdx L m s = j := by
      dsimp only [dyadicIdx]
      rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg hs0 hpow.le) hL.le)]
      refine ⟨by rw [le_div_iff₀ hL, ← div_le_iff₀ hpow]; exact hs.1.le, ?_⟩
      have h2 : s < ((j : ℝ) + 1) * L / (2 ^ m : ℝ) := by
        have := hs.2; dsimp only [b, dyadicPt] at this; push_cast at this ⊢; exact this
      rw [div_lt_iff₀ hL, ← lt_div_iff₀ hpow]; linarith
    simp only [dyadicStep, hidx, a, b]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
    ← Real.sqrt_sq hba_pos.le, ← Real.sqrt_mul (sq_nonneg (b - a))]
  congr 1; field_simp [hba_pos.ne']; rw [Real.sq_sqrt (sq_nonneg _)]

private lemma tendsto_dyadicStep_ae {L : ℝ} (hL : 0 < L) {y w : ℝ → ℝ}
    (hyw : IsUnitDiskPair y w) :
    ∀ᵐ s ∂volume, s ∈ uIoc 0 L →
      Tendsto (fun m ↦ dyadicStep L y w m s) atTop
        (𝓝 √(1 - deriv y s ^ 2 - deriv w s ^ 2)) := by
  obtain ⟨hy_lip, hw_lip⟩ := lipschitzWith_of_isUnitDiskPair hyw
  have hy_bv := (hy_lip.lipschitzOnWith (s := uIcc 0 L)).absolutelyContinuousOnInterval
    |>.boundedVariationOn
  have hw_bv := (hw_lip.lipschitzOnWith (s := uIcc 0 L)).absolutelyContinuousOnInterval
    |>.boundedVariationOn
  filter_upwards [hy_bv.ae_differentiableAt_of_mem_uIcc,
    hw_bv.ae_differentiableAt_of_mem_uIcc, Measure.ae_ne volume L] with s hsy hsw hsL hsmem
  rw [uIoc_of_le hL.le] at hsmem; rw [uIcc_of_le hL.le] at hsy hsw
  have hc := Ioc_subset_Icc_self hsmem; have hs' : s ∈ Ioo 0 L := ⟨hsmem.1, hsmem.2.lt_of_ne hsL⟩
  exact ((tendsto_const_nhds.sub ((tendsto_dyadic_quotient hL hs' (hsy hc)).pow 2)).sub
    ((tendsto_dyadic_quotient hL hs' (hsw hc)).pow 2)).sqrt

private lemma tendsto_dyadicSum_length {L : ℝ} (hL : 0 < L) {y w : ℝ → ℝ}
    (hyw : IsUnitDiskPair y w) :
    Tendsto (fun m ↦ dyadicSum L m y w) atTop (𝓝 (lorentzianLength2 (xGraphTraj y w) L)) := by
  obtain ⟨_, hlen_eq⟩ := xGraphTraj_admissible_and_length hL.le hyw; rw [hlen_eq]
  have hconv := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun m ↦ (measurable_dyadicStep L y w m).aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ Eventually.of_forall fun s _ ↦ dyadicStep_norm_le_one L y w m s)
    intervalIntegrable_const (tendsto_dyadicStep_ae hL hyw)
  rwa [show (fun m ↦ ∫ s in (0 : ℝ)..L, dyadicStep L y w m s) = fun m ↦ dyadicSum L m y w from
    funext (integral_dyadicStep_eq_dyadicSum hL y w)] at hconv

private lemma exists_unitDiskPair_of_isAdmissible2 {L : ℝ} (hL : 0 < L)
    {γ : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {T : ℝ}
    (hq₁x : q₁.1 = L) (hγ : IsAdmissible2 γ (0, 0, 0) q₁ T) :
    ∃ y w : ℝ → ℝ, IsUnitDiskPair y w ∧ (∀ s, |y s| ≤ L ∧ |w s| ≤ L) ∧
      xGraphTraj y w L = q₁ ∧ lorentzianLength2 γ T ≤ lorentzianLength2 (xGraphTraj y w) L := by
  rcases (isAdmissibleTraj_def frameEquiv12 controlSet2 γ (0, 0, 0) q₁ T).mp hγ with
    ⟨hT, ⟨K, hLip⟩, h0, h1, hae⟩
  let u1 : ℝ → ℝ := fun r ↦ ((frameEquiv12 (γ r)).symm (deriv γ r)).1
  let u2 : ℝ → ℝ := fun r ↦ ((frameEquiv12 (γ r)).symm (deriv γ r)).2.1
  let u3 : ℝ → ℝ := fun r ↦ ((frameEquiv12 (γ r)).symm (deriv γ r)).2.2
  have hcoord_int : ∀ (P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (g : ℝ → ℝ),
      (∀ r, P (deriv γ r) = g r) → IntervalIntegrable g volume 0 T := fun P g hPg ↦ by
    have hf := lipschitz_coord_ftc le_rfl hT hLip P
    refine hf.1.congr_ae ?_
    have hd := hf.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hd
    change ∀ᵐ r ∂(volume.restrict (uIoc 0 T)), deriv (P ∘ γ) r = g r
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hd] with r hr hrmem
    rw [uIoc_of_le hT] at hrmem; rw [hr (Ioc_subset_Icc_self hrmem), hPg]
  have hu1_int : IntervalIntegrable u1 volume 0 T :=
    hcoord_int projX2 u1 (fun r ↦ (frameEquiv12_symm_fst (γ r) (deriv γ r)).symm)
  have hu2_int : IntervalIntegrable u2 volume 0 T :=
    hcoord_int projY2 u2 (fun r ↦ (frameEquiv12_symm_snd_fst (γ r) (deriv γ r)).symm)
  have hu3_int : IntervalIntegrable u3 volume 0 T := by
    have hz_ftc := lipschitz_coord_ftc le_rfl hT hLip projZ2
    have hγ_c : ContinuousOn γ (uIcc 0 T) := by rw [uIcc_of_le hT]; exact hLip.continuousOn
    have hcx := continuous_fst.comp_continuousOn hγ_c
    have hcy := (continuous_fst.comp continuous_snd).comp_continuousOn hγ_c
    have hterm2 : IntervalIntegrable (fun r ↦ (γ r).2.1 * u1 r / 2) volume 0 T :=
      ((hu1_int.continuousOn_mul hcy).congr fun r _ ↦ by simp).div_const 2
    have hterm3 : IntervalIntegrable (fun r ↦ (γ r).1 * u2 r / 2) volume 0 T :=
      ((hu2_int.continuousOn_mul hcx).congr fun r _ ↦ by simp).div_const 2
    refine ((hz_ftc.1.add hterm2).sub hterm3).congr_ae ?_
    have hdz := hz_ftc.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hdz
    change ∀ᵐ r ∂(volume.restrict (uIoc 0 T)),
      deriv (projZ2 ∘ γ) r + (γ r).2.1 * u1 r / 2 - (γ r).1 * u2 r / 2 = u3 r
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hdz] with r hr hrmem
    rw [uIoc_of_le hT] at hrmem; rw [hr (Ioc_subset_Icc_self hrmem)]
    simp only [projZ2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', u1, u2, u3,
      frameEquiv12_symm_fst, frameEquiv12_symm_snd_fst, frameEquiv12_symm_snd_snd]
  have huL_int := integrable_control_sqrt hγ
  let wγ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, u3 r
  have hwγ0 : wγ 0 = 0 := intervalIntegral.integral_same
  have hsub_ineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∫ r in a..b, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)) ^ 2 +
        ((γ b).2.1 - (γ a).2.1) ^ 2 + (wγ b - wγ a) ^ 2 ≤ ((γ b).1 - (γ a).1) ^ 2 := by
    intro a b ha hab hb
    have hsub_uIcc : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha hb
    have hcone_ab : ∀ᵐ r ∂(volume.restrict (Icc a b)),
        u2 r ^ 2 + u3 r ^ 2 ≤ u1 r ^ 2 ∧ 0 ≤ u1 r := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
      filter_upwards [hae] with r hr hrmem
      rcases mem_controlSet2_iff.mp (hr ⟨ha.trans hrmem.1, hrmem.2.trans hb⟩) with ⟨hq, hu1_nn⟩
      exact ⟨by dsimp only [u1, u2, u3]; linarith, hu1_nn⟩
    have hineq := minkowski_integral_ineq hab (hu1_int.mono_set hsub_uIcc)
      (hu2_int.mono_set hsub_uIcc) (hu3_int.mono_set hsub_uIcc) (huL_int.mono_set hsub_uIcc)
      hcone_ab
    have hcoord_ab : ∀ (P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (g : ℝ → ℝ),
        (∀ r, P (deriv γ r) = g r) → ∫ r in a..b, g r = P (γ b) - P (γ a) := fun P g hPg ↦ by
      have hf := lipschitz_coord_ftc ha hab (hLip.mono (Icc_subset_Icc_right hb)) P
      have hcongr : ∫ r in a..b, g r = ∫ r in a..b, deriv (P ∘ γ) r := by
        refine intervalIntegral.integral_congr_ae ?_
        have hd := hf.2.2; rw [ae_restrict_iff' measurableSet_Icc] at hd
        filter_upwards [hd] with r hr hrmem
        rw [uIoc_of_le hab] at hrmem; rw [hr ⟨ha.trans hrmem.1.le, hrmem.2⟩, hPg]
      rw [hcongr, hf.2.1]
    have hx_ab : ∫ r in a..b, u1 r = (γ b).1 - (γ a).1 :=
      hcoord_ab projX2 u1 (fun r ↦ (frameEquiv12_symm_fst (γ r) (deriv γ r)).symm)
    have hy_ab : ∫ r in a..b, u2 r = (γ b).2.1 - (γ a).2.1 :=
      hcoord_ab projY2 u2 (fun r ↦ (frameEquiv12_symm_snd_fst (γ r) (deriv γ r)).symm)
    have hw_ab : ∫ r in a..b, u3 r = wγ b - wγ a := by
      dsimp only [wγ]
      have h0b := hu3_int.mono_set
        (by rw [uIcc_of_le (ha.trans hab), uIcc_of_le hT]; exact Icc_subset_Icc_right hb)
      have h0a := hu3_int.mono_set
        (by rw [uIcc_of_le ha, uIcc_of_le hT]; exact Icc_subset_Icc_right (hab.trans hb))
      exact (intervalIntegral.integral_interval_sub_left h0b h0a).symm
    rwa [hx_ab, hy_ab, hw_ab] at hineq
  have hyw_le_x (a) (ha : a ∈ Icc 0 T) (b) (hb : b ∈ Icc 0 T) :
      ((γ b).2.1 - (γ a).2.1) ^ 2 + (wγ b - wγ a) ^ 2 ≤ ((γ b).1 - (γ a).1) ^ 2 := by
    rcases le_total a b with hab | hba
    · linarith [hsub_ineq a b ha.1 hab hb.2,
        sq_nonneg (∫ r in a..b, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2))]
    · have h := hsub_ineq b a hb.1 hba ha.2
      have hnn := sq_nonneg (∫ r in b..a, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)); nlinarith
  have hx_mem : ∀ t ∈ Icc 0 T, (γ t).1 ∈ Icc 0 L := fun t ht ↦ by
    have h0t := abs_y_sub_le_x_sub_of_isAdmissible2 hγ le_rfl ht.1 ht.2
    have htT := abs_y_sub_le_x_sub_of_isAdmissible2 hγ ht.1 ht.2 le_rfl
    rw [h0] at h0t; rw [h1, hq₁x] at htT
    exact ⟨by linarith [abs_nonneg ((γ t).2.1 - 0)],
      by linarith [abs_nonneg (q₁.2.1 - (γ t).2.1)]⟩
  have hx_cont : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hLip.continuousOn
  have hsurj : ∀ s : Icc 0 L, ∃ t ∈ Icc 0 T, (γ t).1 = s.1 := fun s ↦
    intermediate_value_Icc hT hx_cont (by rw [h0, h1, hq₁x]; exact s.2)
  choose τ hτ_mem hτ_eq using hsurj
  let clamp : ℝ → Icc 0 L := fun s ↦
    ⟨max 0 (min L s), ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩⟩
  have hclamp_eq : ∀ s ∈ Icc 0 L, (clamp s).1 = s := fun s hs ↦ by
    change max 0 (min L s) = s; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hclamp_lip : LipschitzWith 1 (fun s ↦ (clamp s).1) :=
    (LipschitzWith.id.const_min L).const_max 0
  let y : ℝ → ℝ := fun s ↦ (γ (τ (clamp s))).2.1
  let w : ℝ → ℝ := fun s ↦ wγ (τ (clamp s))
  have hy_of_t : ∀ t ∈ Icc 0 T, y ((γ t).1) = (γ t).2.1 ∧ w ((γ t).1) = wγ t := fun t ht ↦ by
    set s0 : Icc 0 L := ⟨(γ t).1, hx_mem t ht⟩
    have hcs : clamp ((γ t).1) = s0 := Subtype.ext (hclamp_eq _ s0.2)
    dsimp only [y, w]; rw [hcs]
    have hle := hyw_le_x t ht (τ s0) (hτ_mem s0); rw [hτ_eq s0, sub_self] at hle
    exact ⟨by nlinarith [sq_nonneg (wγ (τ s0) - wγ t)],
      by nlinarith [sq_nonneg ((γ (τ s0)).2.1 - (γ t).2.1)]⟩
  have hyw_unit : IsUnitDiskPair y w := by
    have hyw0 := hy_of_t 0 ⟨le_rfl, hT⟩; rw [h0] at hyw0
    refine ⟨hyw0.1, hyw0.2.trans hwγ0, fun a b ↦ ?_⟩
    have h1 := hyw_le_x (τ (clamp a)) (hτ_mem _) (τ (clamp b)) (hτ_mem _); rw [hτ_eq, hτ_eq] at h1
    have h2 : |(clamp b).1 - (clamp a).1| ≤ |b - a| := by
      simpa [Real.dist_eq] using hclamp_lip.dist_le_mul b a
    exact h1.trans (by have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs, sq_abs] at this)
  have hyw_bdd : ∀ s, |y s| ≤ L ∧ |w s| ≤ L := fun s ↦ by
    have hcs : (clamp s).1 ∈ Icc 0 L := (clamp s).2
    have h1 := hyw_le_x (τ (clamp 0)) (hτ_mem _) (τ (clamp s)) (hτ_mem _)
    rw [hτ_eq, hτ_eq, hclamp_eq 0 ⟨le_rfl, hL.le⟩, sub_zero] at h1
    have hc0 : (γ (τ (clamp 0))).2.1 = 0 := by simpa [y] using hyw_unit.1
    have hw0 : wγ (τ (clamp 0)) = 0 := by simpa [w] using hyw_unit.2.1
    rw [hc0, hw0, sub_zero, sub_zero] at h1
    have hsL : (clamp s).1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hcs.1 hcs.2 2
    exact ⟨abs_le.mpr ⟨by nlinarith [hL], by nlinarith [hL]⟩,
      abs_le.mpr ⟨by nlinarith [hL], by nlinarith [hL]⟩⟩
  have h_end : xGraphTraj y w L = q₁ := by
    obtain ⟨hy_lip, _⟩ := lipschitzWith_of_isUnitDiskPair hyw_unit
    have hyT := hy_of_t T ⟨hT, le_rfl⟩; rw [h1, hq₁x] at hyT
    let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, y r
    have hF_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ F q.1) :=
      (contDiff_one_integral_of_continuous hy_lip.continuous).comp contDiff_fst
    let gZ : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 - q.1 * q.2.1 / 2 + F q.1
    have hgZ_cd : ContDiff ℝ 1 gZ :=
      ((contDiff_snd.comp contDiff_snd).sub
        ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).div_const 2)).add hF_cd
    have hgZ_ftc := lipschitzOnWith_comp_contDiff hT hLip hgZ_cd
    have hgZ_int : ∫ t in (0 : ℝ)..T, deriv (gZ ∘ γ) t = wγ T := by
      dsimp only [wγ]; refine intervalIntegral.integral_congr_ae ?_
      have hdiff := ae_differentiableAt_of_lipschitzOnWith_Icc hT hLip
      rw [ae_restrict_iff' measurableSet_Icc] at hdiff
      filter_upwards [hdiff] with t htd htmem
      rw [uIoc_of_le hT] at htmem; have hc := Ioc_subset_Icc_self htmem
      have hγd : HasDerivAt γ (deriv γ t) t := (htd hc).1.hasDerivAt
      have hdx : HasDerivAt (fun s ↦ (γ s).1) (deriv γ t).1 t := hγd.fst
      have hdy : HasDerivAt (fun s ↦ (γ s).2.1) (deriv γ t).2.1 t := hγd.snd.fst
      have hdz : HasDerivAt (fun s ↦ (γ s).2.2) (deriv γ t).2.2 t := hγd.snd.snd
      have hdF_γ : HasDerivAt (fun s ↦ F (γ s).1) (y (γ t).1 * (deriv γ t).1) t := by
        change HasDerivAt ((fun r ↦ ∫ s in (0 : ℝ)..r, y s) ∘ fun s ↦ (γ s).1) _ t
        exact (hasDerivAt_integral_of_continuous hy_lip.continuous (γ t).1).comp t hdx
      have hdgZ : HasDerivAt (gZ ∘ γ)
          ((deriv γ t).2.2 - ((deriv γ t).1 * (γ t).2.1 + (γ t).1 * (deriv γ t).2.1) / 2 +
            y (γ t).1 * (deriv γ t).1) t := by
        change HasDerivAt (fun s ↦ (γ s).2.2 - (γ s).1 * (γ s).2.1 / 2 + F (γ s).1) _ t
        exact (hdz.sub ((hdx.mul hdy).div_const 2)).add hdF_γ
      rw [hdgZ.deriv, (hy_of_t t hc).1]; simp only [u3, frameEquiv12_symm_snd_snd]; ring
    rw [hgZ_ftc.2.2.2.1, h0, h1] at hgZ_int
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hz_diff : (q₁.2.2 - q₁.1 * q₁.2.1 / 2 + F q₁.1) - (0 - 0 * 0 / 2 + F 0) = wγ T :=
      hgZ_int
    rw [hq₁x, hF0] at hz_diff
    have hz_eq : L * y L / 2 + w L - F L = q₁.2.2 := by rw [hyT.1, hyT.2]; linarith
    exact Prod.ext hq₁x.symm (Prod.ext hyT.1 hz_eq)
  have hle_dyadic : ∀ m, lorentzianLength2 γ T ≤ dyadicSum L m y w := fun m ↦ by
    let St : ℕ → ℝ := fun k ↦ if k = 0 then 0 else
      if hk : k < 2 ^ m then τ ⟨dyadicPt L m k, dyadicPt_mem_Icc hL.le m hk.le⟩ else T
    have hSt_mem : ∀ k ≤ 2 ^ m, St k ∈ Icc 0 T := fun k _ ↦ by
      dsimp only [St]; split_ifs; · exact ⟨le_rfl, hT⟩
      · exact hτ_mem _
      · exact ⟨hT, le_rfl⟩
    have hSt_val : ∀ k ≤ 2 ^ m, (γ (St k)).1 = dyadicPt L m k := fun k hk ↦ by
      dsimp only [St]; split_ifs with hk0 hlt
      · simp [hk0, h0, dyadicPt]
      · exact hτ_eq _
      · have hN : dyadicPt L m (2 ^ m) = L := by
          simp only [dyadicPt, Nat.cast_pow, Nat.cast_ofNat]; field_simp
        rw [h1, hq₁x, le_antisymm hk (not_lt.mp hlt), hN]
    rw [lorentzianLength2_eq_control hγ]
    have hsum_int : ∑ k ∈ Finset.range (2 ^ m),
        ∫ r in St k..St (k + 1), √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2) =
        ∫ r in (0 : ℝ)..T, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := St) (n := 2 ^ m)
        (f := fun r ↦ √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2)) fun k hk ↦ huL_int.mono_set (by
          rw [uIcc_of_le hT]
          exact Icc_subset_Icc (le_min (hSt_mem k hk.le).1 (hSt_mem (k + 1) hk).1)
            (max_le (hSt_mem k hk.le).2 (hSt_mem (k + 1) hk).2))
      have hSt0 : St 0 = 0 := by simp [St]
      have hStN : St (2 ^ m) = T := by simp [St]
      simpa [hSt0, hStN] using h
    change ∫ r in (0 : ℝ)..T, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2) ≤ dyadicSum L m y w
    rw [← hsum_int, dyadicSum]; refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rcases le_total (St k) (St (k + 1)) with hab | hba
    · have hineq := hsub_ineq (St k) (St (k + 1)) (hSt_mem k hk.le).1 hab (hSt_mem (k + 1) hk).2
      have hxk := hSt_val k hk.le; have hxk1 := hSt_val (k + 1) hk
      have hywk := hy_of_t (St k) (hSt_mem k hk.le)
      have hywk1 := hy_of_t (St (k + 1)) (hSt_mem (k + 1) hk)
      rw [hxk] at hywk; rw [hxk1] at hywk1
      rw [hxk, hxk1, ← hywk.1, ← hywk1.1, ← hywk.2, ← hywk1.2] at hineq
      exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ r in St (k + 1)..St k, √(u1 r ^ 2 - u2 r ^ 2 - u3 r ^ 2) :=
        intervalIntegral.integral_nonneg hba fun r _ ↦ Real.sqrt_nonneg _
      linarith [Real.sqrt_nonneg ((dyadicPt L m (k + 1) - dyadicPt L m k) ^ 2 -
        (y (dyadicPt L m (k + 1)) - y (dyadicPt L m k)) ^ 2 -
        (w (dyadicPt L m (k + 1)) - w (dyadicPt L m k)) ^ 2)]
  refine ⟨y, w, hyw_unit, hyw_bdd, h_end,
    ge_of_tendsto (tendsto_dyadicSum_length hL hyw_unit) (Eventually.of_forall hle_dyadic)⟩

/-- Every point `q₁` in the reachable set `reachableSet2 (0, 0, 0)` from the identity is attained
by a Lorentzian length maximizer `IsLorentzianMaximizer2`. -/
theorem exists_isLorentzianMaximizer2_zero {q₁ : ℝ × ℝ × ℝ}
    (hq₁ : q₁ ∈ reachableSet2 (0, 0, 0)) :
    ∃ t₁ γ, IsLorentzianMaximizer2 γ (0, 0, 0) q₁ t₁ := by
  have hdist_ne_top : lorentzianDist2 (0, 0, 0) q₁ ≠ ⊤ := (lorentzianDist2_lt_top _ _).ne
  set D := (lorentzianDist2 (0, 0, 0) q₁).toReal
  have hofReal_D : ENNReal.ofReal D = lorentzianDist2 (0, 0, 0) q₁ :=
    ENNReal.ofReal_toReal hdist_ne_top
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ D) with hD0 | hD_pos
  · rcases (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mp hq₁ with ⟨t₁, γ, hγ⟩
    refine ⟨t₁, γ, (isLorentzianMaximizer_def frameEquiv12 controlSet2 lorentzMetric2
      γ (0, 0, 0) q₁ t₁).mpr ⟨hγ, ?_⟩⟩
    change ENNReal.ofReal (lorentzianLength2 γ t₁) = lorentzianDist2 (0, 0, 0) q₁
    have hD0' : D = 0 := hD0.symm; rw [← hofReal_D, hD0', ENNReal.ofReal_zero]
    exact le_antisymm (by
      have hle := le_lorentzianDist_of_isAdmissibleTraj (g := lorentzMetric2) hγ
      change ENNReal.ofReal (lorentzianLength2 γ t₁) ≤ lorentzianDist2 (0, 0, 0) q₁ at hle
      rwa [← hofReal_D, hD0', ENNReal.ofReal_zero] at hle) (by simp)
  · set L := q₁.1
    have hL_pos : 0 < L := by
      have hle : lorentzianDist2 (0, 0, 0) q₁ ≤ ENNReal.ofReal L := by
        change lorentzianDist frameEquiv12 controlSet2 lorentzMetric2 (0, 0, 0) q₁ ≤ _
        rw [lorentzianDist_def]
        exact iSup_le fun ⟨⟨_, _⟩, hγ⟩ ↦
          ENNReal.ofReal_le_ofReal (by simpa using lorentzianLength2_le_fst_sub hγ)
      rw [← hofReal_D] at hle; by_contra hnot; push Not at hnot
      rw [ENNReal.ofReal_eq_zero.mpr hnot, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      exact hD_pos.not_ge hle
    have hex_seq : ∀ k : ℕ, ∃ y w : ℝ → ℝ, IsUnitDiskPair y w ∧
        (∀ s, |y s| ≤ L ∧ |w s| ≤ L) ∧ xGraphTraj y w L = q₁ ∧
        D - 1 / (k + 1 : ℝ) ≤ lorentzianLength2 (xGraphTraj y w) L := fun k ↦ by
      have hlt : ENNReal.ofReal (D - 1 / (k + 1 : ℝ)) < lorentzianDist2 (0, 0, 0) q₁ := by
        rw [← hofReal_D]; have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (by linarith)
      change ENNReal.ofReal (D - 1 / (k + 1 : ℝ)) <
        lorentzianDist frameEquiv12 controlSet2 lorentzMetric2 (0, 0, 0) q₁ at hlt
      rw [lorentzianDist_def] at hlt; obtain ⟨⟨⟨Tk, γk⟩, hγk⟩, hlen_gt⟩ := lt_iSup_iff.mp hlt
      have hlen_ge : D - 1 / (k + 1 : ℝ) ≤ lorentzianLength2 γk Tk := by
        by_contra hnot; push Not at hnot
        exact not_le_of_gt hlen_gt (ENNReal.ofReal_le_ofReal hnot.le)
      obtain ⟨y, w, hyw_unit, hyw_bdd, hend, hlen_yw⟩ :=
        exists_unitDiskPair_of_isAdmissible2 hL_pos rfl hγk
      exact ⟨y, w, hyw_unit, hyw_bdd, hend, hlen_ge.trans hlen_yw⟩
    choose yk wk hyk_unit hyk_bdd hyk_end hyk_len using hex_seq
    let v : ℕ → ℝ → ℝ × ℝ := fun k s ↦ (yk k s, wk k s)
    let Kbox : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L
    have hK_cpt : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hv_edist : ∀ k s t, edist (v k s) (v k t) ≤ edist s t := fun k s t ↦ by
      obtain ⟨hyl, hwl⟩ := lipschitzWith_of_isUnitDiskPair (hyk_unit k)
      have hvp : LipschitzWith 1 (v k) := by simpa using hyl.prodMk hwl
      simpa using hvp s t
    obtain ⟨ψ, hψ, u_lim, hu_tend, _⟩ :=
      TauCeti.tendsto_subseq_of_limsup_edist_le (l := 𝓝) (K := fun _ ↦ Kbox)
        (fun _ _ _ _ h1 h2 ↦ (h1.edist h2).liminf_eq.ge)
        (fun k s ↦ ⟨abs_le.mp (hyk_bdd k s).1, abs_le.mp (hyk_bdd k s).2⟩)
        (fun _ w hw ↦ by obtain ⟨a, _, φ, hφ, ha⟩ := hK_cpt.isSeqCompact hw; exact ⟨a, φ, hφ, ha⟩)
        (fun s t ↦ limsup_le_of_le (by isBoundedDefault)
          (Eventually.of_forall fun k ↦ hv_edist k s t))
        (fun t ↦ by
          have hc : Continuous (fun s : ℝ ↦ edist t s) := continuous_const.edist continuous_id
          simpa [edist_self] using hc.tendsto t)
    let y_inf : ℝ → ℝ := fun s ↦ (u_lim s).1; let w_inf : ℝ → ℝ := fun s ↦ (u_lim s).2
    have hy_tend : ∀ s, Tendsto (fun n ↦ yk (ψ n) s) atTop (𝓝 (y_inf s)) := fun s ↦
      (continuous_fst.tendsto (u_lim s)).comp (hu_tend s)
    have hw_tend : ∀ s, Tendsto (fun n ↦ wk (ψ n) s) atTop (𝓝 (w_inf s)) := fun s ↦
      (continuous_snd.tendsto (u_lim s)).comp (hu_tend s)
    have hyw_inf_unit : IsUnitDiskPair y_inf w_inf :=
      ⟨tendsto_nhds_unique (hy_tend 0) (by simp [(hyk_unit _).1]),
        tendsto_nhds_unique (hw_tend 0) (by simp [(hyk_unit _).2.1]),
        fun a b ↦ le_of_tendsto
          ((((hy_tend b).sub (hy_tend a)).pow 2).add (((hw_tend b).sub (hw_tend a)).pow 2))
          (Eventually.of_forall fun n ↦ (hyk_unit (ψ n)).2.2 a b)⟩
    have hend_inf : xGraphTraj y_inf w_inf L = q₁ := by
      have hyL : y_inf L = q₁.2.1 := tendsto_nhds_unique (hy_tend L) (by
        have heq : ∀ n, yk (ψ n) L = q₁.2.1 := fun n ↦ by
          simpa [xGraphTraj] using congrArg (fun p ↦ p.2.1) (hyk_end (ψ n))
        simp [heq])
      have hint_tend : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..L, yk (ψ n) r) atTop
          (𝓝 (∫ r in (0 : ℝ)..L, y_inf r)) :=
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
          (Eventually.of_forall fun n ↦
            (lipschitzWith_of_isUnitDiskPair (hyk_unit (ψ n))).1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun r _ ↦ by
            rw [Real.norm_eq_abs]; exact (hyk_bdd (ψ n) r).1)
          intervalIntegrable_const (Eventually.of_forall fun r _ ↦ hy_tend r)
      have hz_const : ∀ n, L * yk (ψ n) L / 2 + wk (ψ n) L -
          (∫ r in (0 : ℝ)..L, yk (ψ n) r) = q₁.2.2 := fun n ↦ by
        simpa [xGraphTraj] using congrArg (fun p ↦ p.2.2) (hyk_end (ψ n))
      have hzL : L * y_inf L / 2 + w_inf L - (∫ r in (0 : ℝ)..L, y_inf r) = q₁.2.2 :=
        tendsto_nhds_unique (((((hy_tend L).const_mul L).div_const 2).add (hw_tend L)).sub
          hint_tend) (by simp [hz_const])
      exact Prod.ext rfl (Prod.ext hyL hzL)
    have hD_le_dyadic : ∀ m : ℕ, D ≤ dyadicSum L m y_inf w_inf := fun m ↦ by
      have hdyad_tend : Tendsto (fun n ↦ dyadicSum L m (yk (ψ n)) (wk (ψ n))) atTop
          (𝓝 (dyadicSum L m y_inf w_inf)) := by
        dsimp only [dyadicSum]; refine tendsto_finsetSum _ fun j _ ↦ ?_
        have h1 := (hy_tend (dyadicPt L m (j + 1))).sub (hy_tend (dyadicPt L m j))
        have h2 := (hw_tend (dyadicPt L m (j + 1))).sub (hw_tend (dyadicPt L m j))
        exact Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub (h1.pow 2)).sub (h2.pow 2))
      have hlow_tend : Tendsto (fun n ↦ D - 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 D) := by
        have hnat : Tendsto (fun n : ℕ ↦ ((ψ n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)
      refine le_of_tendsto_of_tendsto hlow_tend hdyad_tend (Eventually.of_forall fun n ↦ ?_)
      exact (hyk_len (ψ n)).trans (xGraphTraj_length_le_dyadicSum hL_pos (hyk_unit (ψ n)) m)
    have hD_le_len := ge_of_tendsto (tendsto_dyadicSum_length hL_pos hyw_inf_unit)
      (Eventually.of_forall hD_le_dyadic)
    obtain ⟨hadm_inf, _⟩ := xGraphTraj_admissible_and_length hL_pos.le hyw_inf_unit
    rw [hend_inf] at hadm_inf
    refine ⟨L, xGraphTraj y_inf w_inf, (isLorentzianMaximizer_def frameEquiv12 controlSet2
      lorentzMetric2 _ (0, 0, 0) q₁ L).mpr ⟨hadm_inf, le_antisymm
        (le_lorentzianDist_of_isAdmissibleTraj hadm_inf) ?_⟩⟩
    change lorentzianDist2 (0, 0, 0) q₁ ≤ ENNReal.ofReal _
    rw [← hofReal_D]; exact ENNReal.ofReal_le_ofReal hD_le_len

/-- Every point `q₁` in the reachable set `reachableSet2 q₀` from an arbitrary initial point
`q₀ : ℝ × ℝ × ℝ` is attained by a Lorentzian length maximizer `IsLorentzianMaximizer2`. -/
theorem exists_isLorentzianMaximizer2 (q₀ : ℝ × ℝ × ℝ) {q₁ : ℝ × ℝ × ℝ}
    (hq₁ : q₁ ∈ reachableSet2 q₀) :
    ∃ t₁ γ, IsLorentzianMaximizer2 γ q₀ q₁ t₁ := by
  rw [reachableSet2_eq_image_symmLeftMul] at hq₁; rcases hq₁ with ⟨r, hr, rfl⟩
  obtain ⟨t₁, γ, hmax⟩ := exists_isLorentzianMaximizer2_zero hr
  refine ⟨t₁, fun t ↦ symmLeftMul q₀ (γ t), ?_⟩
  have hmul0 : symmLeftMul q₀ (0, 0, 0) = q₀ := by rw [symmLeftMul_def]; exact symmMul_zero q₀
  have hmax' := (isLorentzianMaximizer2_symmLeftMul_iff q₀).mpr hmax; rwa [hmul0] at hmax'

/-- Counterexample showing that `(0, 0, 0) ∈ reachableSet2 (0, 0, 0)`, yet no Lorentzian length
maximizer connects `q₀ = (1, 0, 0)` to `q₁ = (0, 0, 0)`, witnessing that the existence theorem
requires `q₁ ∈ reachableSet2 q₀` rather than `q₁ ∈ reachableSet2 (0, 0, 0)`. -/
theorem not_exists_isLorentzianMaximizer2_one_zero :
    (0, 0, 0) ∈ reachableSet2 (0, 0, 0) ∧
      ¬ ∃ t₁ γ, IsLorentzianMaximizer2 γ (1, 0, 0) (0, 0, 0) t₁ := by
  refine ⟨(mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr
    ⟨0, fun _ ↦ (0, 0, 0), isAdmissibleTraj_zero frameEquiv12 zero_mem_controlSet2 (0, 0, 0)⟩, ?_⟩
  rintro ⟨t₁, γ, hmax⟩
  have hmem : (0, 0, 0) ∈ reachableSet2 (1, 0, 0) :=
    (mem_causalFuture_iff (F := frameEquiv12) (U := controlSet2)).mpr ⟨t₁, γ,
      ((isLorentzianMaximizer_def frameEquiv12 controlSet2 lorentzMetric2 _ _ _ _).mp hmax).1⟩
  rw [reachableSet2_eq_image_symmLeftMul] at hmem; rcases hmem with ⟨r, hr, hmul⟩
  rw [reachableSet2_zero_eq_simple] at hr
  have h := congrArg Prod.fst hmul; rw [symmLeftMul_def, symmMul_fst] at h
  linarith [abs_nonneg r.2.1, hr.1]

end Maximizers2
end Papers.arxiv_2407_07379
end
