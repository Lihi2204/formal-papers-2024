module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Formulation, Partial-Localization Neighborhoods, and Minimizers

This module formalizes the problem setup, partial-localization trust-region neighborhoods, and
local/global minimizer concepts for mixed-integer nonlinear programming under standard Lean axioms.

## Main declarations

- Restriction map `contCoords`, partial-localization norms `PLNorm` on continuous coordinates
  together with continuity, coordinate lower bounds, canonical $\ell_\infty$, $\ell_1$, and
  $\ell_2$ instances (`plNormSup`, `plNormL1`, `plNormL2`), and partial-localization balls
  `plBall`.
- Mixed-integer nonlinear programming template `MixedIntegerNLP`, feasible and mixed-integer sets,
  blanket assumptions (`IsWellPosed`, `IsSmooth`, `IsIntegerBounded`, `IsStandardMINLP`),
  compactness of `mixedIntSet ∩ plBall`, and integer-coordinate isolation radius
  `exists_plRadius_eq_intCoords_of_fiberIsolated`.
- Local and global minimizers (`IsLocalMinimizer`, `IsGlobalMinimizer`) and their equivalence on
  purely integer programs.

## Source correspondence

- Problem `\eqref{eq:P}` (`main.tex:126-149`, `arXiv:2406.12436`) and Blanket Assumption 1.1
  `\label{ass:P}` (`main.tex:156-166`): `MixedIntegerNLP`, `MixedIntegerNLP.mixedIntSet`,
  `MixedIntegerNLP.IsFeasible`, `MixedIntegerNLP.feasibleSet`, `MixedIntegerNLP.IsWellPosed`,
  `MixedIntegerNLP.IsSmooth`, `MixedIntegerNLP.IsIntegerBounded`,
  `MixedIntegerNLP.IsStandardMINLP`.
- Section 2.1 partial-localization norms and PL-balls (`main.tex:276-306`): `contCoords`,
  `PLNorm`, `continuous_plNorm`, `exists_pos_le_plNorm`, `plNormSup`, `plNormL1`, `plNormL2`,
  `plBall`, `MixedIntegerNLP.isCompact_mixedIntSet_inter_plBall`,
  `MixedIntegerNLP.exists_plRadius_eq_intCoords_of_fiberIsolated`.
- Definition 2.1 `\label{def:minimizer}` (`main.tex:310-322`): `MixedIntegerNLP.IsLocalMinimizer`,
  `MixedIntegerNLP.IsGlobalMinimizer`, `MixedIntegerNLP.isGlobalMinimizer_iff_forall_delta`,
  `MixedIntegerNLP.isLocalMinimizer_iff_isGlobalMinimizer_of_intVars_eq_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient

/-! ### Partial-localization norms and neighborhoods -/

/-- Linear projection from $\mathbb{R}^n$ onto the coordinates outside the integer index set $I$. -/
def contCoords {n : ℕ} (I : Set (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ({i : Fin n // i ∉ I} → ℝ) where
  toFun x i := x i.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Unapplied functional characterization of `contCoords`. -/
lemma contCoords_def {n : ℕ} (I : Set (Fin n)) :
    (contCoords I : EuclideanSpace ℝ (Fin n) → ({i : Fin n // i ∉ I} → ℝ)) =
      fun x i ↦ x i.1 := by rfl

/-- Coordinate evaluation of `contCoords`. -/
@[simp, grind =]
lemma contCoords_apply {n : ℕ} (I : Set (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∉ I}) : contCoords I x i = x i.1 := by
  rw [contCoords_def]

/-- Continuity of the continuous-coordinate projection `contCoords`. -/
lemma continuous_contCoords {n : ℕ} (I : Set (Fin n)) : Continuous (contCoords I) :=
  continuous_pi fun i ↦ (continuous_apply i.1).comp (PiLp.continuous_ofLp 2 _)

/-- A partial-localization operator on $\mathbb{R}^n$ induced by an arbitrary vector-space norm on
the continuous coordinates `{i : Fin n // i ∉ I} → ℝ`. -/
structure PLNorm (n : ℕ) (I : Set (Fin n)) where
  /-- Underlying vector-space seminorm on the continuous coordinates. -/
  toSeminorm : Seminorm ℝ ({i : Fin n // i ∉ I} → ℝ)
  /-- Definiteness of the seminorm on the continuous coordinates. -/
  eq_zero_of_map_eq_zero' : ∀ u, toSeminorm u = 0 → u = 0

namespace PLNorm

instance instFunLike {n : ℕ} {I : Set (Fin n)} :
    FunLike (PLNorm n I) (EuclideanSpace ℝ (Fin n)) ℝ where
  coe N x := N.toSeminorm (contCoords I x)
  coe_injective N₁ N₂ h := by
    classical
    cases N₁; cases N₂; congr 1; ext u
    let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if hi : i ∉ I then u ⟨i, hi⟩ else 0
    have hx : contCoords I x = u := by ext ⟨i, hi⟩; simp [x, hi]
    simpa [hx] using congr_fun h x

/-- Extensionality for partial-localization norms via evaluation on $\mathbb{R}^n$. -/
@[ext]
lemma ext {n : ℕ} {I : Set (Fin n)} {N₁ N₂ : PLNorm n I}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), N₁ x = N₂ x) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h

/-- Evaluation of a partial-localization norm in terms of `toSeminorm` and `contCoords`. -/
lemma apply_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) :
    N x = N.toSeminorm (contCoords I x) := by rfl

/-- Evaluation of a constructed `PLNorm` at a vector `x`. -/
@[simp, grind =]
lemma mk_apply {n : ℕ} {I : Set (Fin n)} (p : Seminorm ℝ ({i : Fin n // i ∉ I} → ℝ))
    (hp : ∀ u, p u = 0 → u = 0) (x : EuclideanSpace ℝ (Fin n)) :
    (PLNorm.mk p hp) x = p (contCoords I x) := by
  rw [apply_def]

/-- A partial-localization norm maps zero to zero. -/
@[simp]
lemma map_zero {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I) :
    N (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [apply_def, LinearMap.map_zero, _root_.map_zero]

/-- Nonnegativity of a partial-localization norm. -/
lemma apply_nonneg {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ N x := by
  rw [apply_def]; exact NonnegHomClass.apply_nonneg N.toSeminorm (contCoords I x)

/-- Negation invariance of a partial-localization norm. -/
@[simp]
lemma map_neg {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) : N (-x) = N x := by
  rw [apply_def, LinearMap.map_neg, map_neg_eq_map, ← apply_def]

/-- Subadditivity of a partial-localization norm. -/
lemma map_add_le_add {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x y : EuclideanSpace ℝ (Fin n)) : N (x + y) ≤ N x + N y := by
  rw [apply_def, LinearMap.map_add, apply_def, apply_def]
  exact SubadditiveHomClass.map_add_le_add N.toSeminorm (contCoords I x) (contCoords I y)

/-- Triangle inequality for differences under a partial-localization norm. -/
lemma map_sub_le_add {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x y : EuclideanSpace ℝ (Fin n)) : N (x - y) ≤ N x + N y := by
  simpa [sub_eq_add_neg] using N.map_add_le_add x (-y)

/-- Symmetry of distance under a partial-localization norm. -/
lemma map_sub_rev {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x y : EuclideanSpace ℝ (Fin n)) : N (x - y) = N (y - x) := by
  rw [← neg_sub, N.map_neg]

/-- Absolute homogeneity of a partial-localization norm. -/
lemma map_smul_eq_mul {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : N (c • x) = |c| * N x := by
  rw [apply_def, LinearMap.map_smul, SeminormClass.map_smul_eq_mul, Real.norm_eq_abs, ← apply_def]

/-- Vectors agreeing on all continuous coordinates have equal partial-localization norm. -/
lemma congr_cont {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i ∉ I, x i = y i) : N x = N y := by
  rw [apply_def, apply_def]; congr 1; ext ⟨i, hi⟩; simp [h i hi]

/-- A partial-localization norm vanishes if and only if all continuous coordinates vanish. -/
@[simp, grind =]
lemma eq_zero_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    {x : EuclideanSpace ℝ (Fin n)} : N x = 0 ↔ ∀ i ∉ I, x i = 0 := by
  rw [apply_def]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun (N.eq_zero_of_map_eq_zero' (contCoords I x) h) ⟨i, hi⟩
  · have hu : contCoords I x = 0 := by ext ⟨i, hi⟩; simp [h i hi]
    rw [hu, _root_.map_zero]

end PLNorm

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) : p (∑ j ∈ s, f j) ≤ ∑ j ∈ s, p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (SubadditiveHomClass.map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma continuous_seminorm_cont {n : ℕ} {I : Set (Fin n)}
    (p : Seminorm ℝ ({i : Fin n // i ∉ I} → ℝ)) : Continuous p := by
  classical
  let C : ℝ := ∑ j : {i : Fin n // i ∉ I}, p (Pi.single j 1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ apply_nonneg p _
  have hBound : ∀ u : {i : Fin n // i ∉ I} → ℝ, p u ≤ C * ‖u‖ := fun u ↦ by
    have hu : u = ∑ j : {i : Fin n // i ∉ I}, u j • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    calc
      p u = p (∑ j : {i : Fin n // i ∉ I}, u j • Pi.single j (1 : ℝ)) := by rw [← hu]
      _ ≤ ∑ j : {i : Fin n // i ∉ I}, p (u j • Pi.single j (1 : ℝ)) :=
        seminorm_sum_le p Finset.univ _
      _ ≤ ∑ j : {i : Fin n // i ∉ I}, ‖u‖ * p (Pi.single j (1 : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [SeminormClass.map_smul_eq_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u j) (apply_nonneg p _)
      _ = C * ‖u‖ := by rw [← Finset.mul_sum, mul_comm]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun u v ↦ ?_).continuous
  rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  exact (Seminorm.norm_sub_map_le_sub p u v).trans (hBound (u - v))

/-- Every partial-localization norm on $\mathbb{R}^n$ is continuous. -/
theorem continuous_plNorm {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I) : Continuous N :=
  (continuous_seminorm_cont N.toSeminorm).comp (continuous_contCoords I)

/-- Every partial-localization norm dominates a positive multiple of the absolute value of each
continuous coordinate. -/
theorem exists_pos_le_plNorm {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I) :
    ∃ c > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n), i ∉ I → c * |x i| ≤ N x := by
  classical
  let J := {i : Fin n // i ∉ I}
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    let S : Set (J → ℝ) := Metric.sphere 0 1
    have hSne : S.Nonempty := ⟨Pi.single j₀ (1 : ℝ), by simp [S, Pi.norm_single]⟩
    obtain ⟨u₀, hu₀S, hu₀Min⟩ := (isCompact_sphere (0 : J → ℝ) 1).exists_isMinOn hSne
      (continuous_seminorm_cont N.toSeminorm).continuousOn
    have hu₀Ne : u₀ ≠ 0 := by
      intro h0; have h1 : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      simp [h0] at h1
    have hcPos : 0 < N.toSeminorm u₀ := lt_of_le_of_ne (apply_nonneg N.toSeminorm u₀) fun h0 ↦
      hu₀Ne (N.eq_zero_of_map_eq_zero' u₀ h0.symm)
    refine ⟨N.toSeminorm u₀, hcPos, fun x i hi ↦ ?_⟩
    let v : J → ℝ := contCoords I x
    have hBound : N.toSeminorm u₀ * ‖v‖ ≤ N.toSeminorm v := by
      by_cases hv : v = 0
      · simp [hv]
      · have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hwS : ‖v‖⁻¹ • v ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hvPos.ne']
        have hle : N.toSeminorm u₀ ≤ N.toSeminorm (‖v‖⁻¹ • v) := hu₀Min hwS
        rw [SeminormClass.map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hvPos] at hle
        exact mul_comm ‖v‖ (N.toSeminorm u₀) ▸ (le_inv_mul_iff₀ hvPos).mp hle
    have hCoord : |x i| ≤ ‖v‖ := by simpa [v] using norm_le_pi_norm v ⟨i, hi⟩
    exact (mul_le_mul_of_nonneg_left hCoord hcPos.le).trans (hBound.trans_eq (N.apply_def x).symm)
  · exact ⟨1, zero_lt_one, fun _ i hi ↦ False.elim (hJ ⟨⟨i, hi⟩⟩)⟩

/-- Canonical $\ell_\infty$ partial-localization norm $\max_{i \notin I} |v_i|$. -/
noncomputable def plNormSup (n : ℕ) (I : Set (Fin n)) : PLNorm n I :=
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  { toSeminorm := normSeminorm ℝ ({i : Fin n // i ∉ I} → ℝ)
    eq_zero_of_map_eq_zero' := fun _ hu ↦ norm_eq_zero.mp hu }

/-- Evaluation of `plNormSup` as the supremum of $|x_i|$ over continuous coordinates $i \notin I$.
-/
@[simp, grind =]
theorem plNormSup_apply (n : ℕ) (I : Set (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    plNormSup n I x = sSup ((fun i : Fin n ↦ |x i|) '' Iᶜ) := by
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  change ‖contCoords I x‖ = sSup ((fun i : Fin n ↦ |x i|) '' Iᶜ)
  by_cases hI : Iᶜ.Nonempty
  · have hBdd : BddAbove ((fun i : Fin n ↦ |x i|) '' Iᶜ) := (Set.toFinite _).bddAbove
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))]
      rintro ⟨i, hi⟩
      simpa using le_csSup hBdd ⟨i, hi, rfl⟩
    · rw [csSup_le_iff hBdd (hI.image _)]
      rintro _ ⟨i, hi, rfl⟩
      simpa using norm_le_pi_norm (contCoords I x) ⟨i, hi⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    have hEmpty : IsEmpty {i : Fin n // i ∉ I} :=
      ⟨fun ⟨i, hi⟩ ↦ by
        have : i ∈ (∅ : Set (Fin n)) := hI ▸ hi
        exact this⟩
    rw [hI, Set.image_empty, Real.sSup_empty]
    have hZero : contCoords I x = 0 := Subsingleton.elim _ _
    simp [hZero]

/-- Coordinatewise characterization of upper bounds on `plNormSup`. -/
lemma plNormSup_le_iff {n : ℕ} {I : Set (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) : plNormSup n I x ≤ Δ ↔ ∀ i ∉ I, |x i| ≤ Δ := by
  rw [plNormSup_apply]
  by_cases hI : Iᶜ.Nonempty
  · rw [csSup_le_iff ((Set.toFinite _).bddAbove) (hI.image _), Set.forall_mem_image]
    rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    have hNot : ∀ i : Fin n, ¬ i ∉ I := fun i hi ↦ by
      have : i ∈ (∅ : Set (Fin n)) := hI ▸ hi; exact this
    simp [hI, hΔ, hNot]

/-- When $i_0$ is the unique continuous coordinate, `plNormSup` reduces to $|x_{i_0}|$. -/
lemma plNormSup_eq_abs_of_unique {n : ℕ} {I : Set (Fin n)} {i₀ : Fin n}
    (hI : ∀ i, i ∉ I ↔ i = i₀) (x : EuclideanSpace ℝ (Fin n)) :
    plNormSup n I x = |x i₀| := by
  have hCompl : Iᶜ = {i₀} := by ext i; exact hI i
  rw [plNormSup_apply, hCompl, Set.image_singleton, csSup_singleton]

/-- Canonical $\ell_1$ partial-localization norm $\sum_{i \notin I} |v_i|$. -/
noncomputable def plNormL1 (n : ℕ) (I : Set (Fin n)) : PLNorm n I :=
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  { toSeminorm :=
      { toFun := fun u ↦ ∑ i : {i : Fin n // i ∉ I}, |u i|
        map_zero' := by simp
        add_le' := fun u v ↦
          (Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)).trans_eq Finset.sum_add_distrib
        neg' := fun u ↦ by simp
        smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, ← Finset.mul_sum] }
    eq_zero_of_map_eq_zero' := fun u hu ↦ by
      change ∑ i : {i : Fin n // i ∉ I}, |u i| = 0 at hu
      ext i
      exact abs_eq_zero.mp
        (((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (u j)).mp hu) i
          (Finset.mem_univ i)) }

/-- Evaluation of `plNormL1` as the finite sum of absolute continuous coordinates. -/
@[simp, grind =]
theorem plNormL1_apply (n : ℕ) (I : Set (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    plNormL1 n I x = ∑ᶠ i : {i : Fin n // i ∉ I}, |x i.1| := by
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  rw [finsum_eq_sum_of_fintype]
  rfl

/-- Canonical $\ell_2$ partial-localization norm $\sqrt{\sum_{i \notin I} v_i^2}$. -/
noncomputable def plNormL2 (n : ℕ) (I : Set (Fin n)) : PLNorm n I :=
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  { toSeminorm :=
      (normSeminorm ℝ (EuclideanSpace ℝ {i : Fin n // i ∉ I})).comp
        (WithLp.linearEquiv 2 ℝ ({i : Fin n // i ∉ I} → ℝ)).symm.toLinearMap
    eq_zero_of_map_eq_zero' := fun u hu ↦
      congr_arg WithLp.ofLp
        (norm_eq_zero.mp hu : (WithLp.toLp 2 u : EuclideanSpace ℝ {i : Fin n // i ∉ I}) = 0) }

/-- Evaluation of `plNormL2` as the Euclidean norm on the continuous-coordinate subspace. -/
@[simp, grind =]
theorem plNormL2_apply (n : ℕ) (I : Set (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    plNormL2 n I x = √(∑ᶠ i : {i : Fin n // i ∉ I}, x i.1 ^ 2) := by
  let _ : Fintype {i : Fin n // i ∉ I} := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  rw [finsum_eq_sum_of_fintype]
  change ‖(WithLp.toLp 2 (contCoords I x) : EuclideanSpace ℝ {i : Fin n // i ∉ I})‖ = _
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Without integer-constrained variables, `plNormL2` coincides with the ambient Euclidean norm. -/
theorem plNormL2_empty_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    plNormL2 m ∅ x = ‖x‖ := by
  rw [plNormL2_apply, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun j _ ↦ ⟨⟨j, by simp⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Partial-localization closed ball
$\{w \in \mathbb{R}^n \mid \|w - x\|_{\mathrm{PL}} \le \Delta\}$ centered at $x$ with radius
$\Delta$. -/
def plBall {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | N (w - x) ≤ Δ}

/-- Set-comprehension definition of `plBall`. -/
lemma plBall_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : plBall N x Δ = {w | N (w - x) ≤ Δ} := by rfl

/-- Membership characterization for `plBall`. -/
@[simp, grind =]
lemma mem_plBall_iff {n : ℕ} {I : Set (Fin n)} {N : PLNorm n I}
    {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} : w ∈ plBall N x Δ ↔ N (w - x) ≤ Δ := by
  rw [plBall_def]; rfl

/-- Symmetry of membership in a partial-localization ball. -/
lemma mem_plBall_comm {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x w : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : w ∈ plBall N x Δ ↔ x ∈ plBall N w Δ := by
  rw [mem_plBall_iff, mem_plBall_iff, N.map_sub_rev]

/-- The center belongs to its partial-localization ball whenever the radius is nonnegative. -/
lemma self_mem_plBall {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 ≤ Δ) : x ∈ plBall N x Δ := by simp [hΔ]

/-- Every partial-localization ball is closed in $\mathbb{R}^n$. -/
theorem isClosed_plBall {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : IsClosed (plBall N x Δ) := by
  rw [plBall_def]
  exact isClosed_le ((continuous_plNorm N).comp (continuous_id.sub continuous_const))
    continuous_const

/-- Every partial-localization ball is convex in $\mathbb{R}^n$. -/
theorem convex_plBall {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : Convex ℝ (plBall N x Δ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_plBall_iff] at hw₁ hw₂ ⊢
  have hSub : a • w₁ + b • w₂ - x = a • (w₁ - x) + b • (w₂ - x) := by
    calc
      a • w₁ + b • w₂ - x = a • w₁ + b • w₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (w₁ - x) + b • (w₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc
    N (a • w₁ + b • w₂ - x) = N (a • (w₁ - x) + b • (w₂ - x)) := by rw [hSub]
    _ ≤ N (a • (w₁ - x)) + N (b • (w₂ - x)) := N.map_add_le_add _ _
    _ = a * N (w₁ - x) + b * N (w₂ - x) := by
      rw [N.map_smul_eq_mul, N.map_smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Δ + b * Δ :=
      add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
    _ = Δ := by rw [← add_mul, hab, one_mul]

/-- Monotonicity of `plBall` with respect to the radius. -/
lemma plBall_mono {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (x : EuclideanSpace ℝ (Fin n)) {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    plBall N x Δ₁ ⊆ plBall N x Δ₂ := fun _ hw ↦ (mem_plBall_iff.mp hw).trans h

/-- When all variables are integer-constrained, any partial-localization ball of nonnegative radius
is the whole ambient space. -/
theorem plBall_univ_of_intVars_eq_univ {n : ℕ} {I : Set (Fin n)} (hI : I = Set.univ)
    (N : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    plBall N x Δ = Set.univ := by
  ext w; simp only [mem_plBall_iff, Set.mem_univ, iff_true]
  have hZero : N (w - x) = 0 := N.eq_zero_iff.mpr fun i hi ↦ False.elim (hi (hI ▸ Set.mem_univ i))
  linarith

/-- Without integer-constrained variables, the `plNormL2` ball coincides with the Euclidean closed
ball. -/
theorem plBall_plNormL2_empty {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) :
    plBall (plNormL2 m ∅) x Δ = Metric.closedBall x Δ := by
  ext w; rw [mem_plBall_iff, plNormL2_empty_apply, Metric.mem_closedBall, dist_eq_norm]

/-! ### Mixed-integer nonlinear programming template and blanket assumptions -/

/-- Closedness of $\{x \in \mathbb{R}^n \mid \forall i \in I,\, x_i \in \mathbb{Z}\}$. -/
lemma isClosed_mixedIntPoints_ofLp {n : ℕ} (I : Set (Fin n)) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ mixedIntPoints I} := by
  have hEq : {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ mixedIntPoints I} =
      ⋂ i ∈ I, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [mem_mixedIntPoints_iff]
  rw [hEq]
  exact isClosed_biInter fun i _ ↦
    Real.isClosed_range_intCast.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- Mixed-integer nonlinear optimization problem minimizing `obj x` over `x` in the mixed-integer
polyhedral set `polySet ∩ {x | x.ofLp ∈ mixedIntPoints intVars}` subject to `constr x ∈ constrSet`.
-/
structure MixedIntegerNLP (n m : ℕ) where
  /-- Objective function $f : \mathbb{R}^n \to \mathbb{R}$. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonlinear constraint mapping $c : \mathbb{R}^n \to \mathbb{R}^m$. -/
  constr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Ambient convex polyhedral set $\overline{\mathcal{X}} \subseteq \mathbb{R}^n$. -/
  polySet : Set (EuclideanSpace ℝ (Fin n))
  /-- Subset of coordinate indices $\mathcal{I}$ constrained to take integer values. -/
  intVars : Set (Fin n)
  /-- Target constraint set $\mathcal{C} \subseteq \mathbb{R}^m$. -/
  constrSet : Set (EuclideanSpace ℝ (Fin m))
  /-- Convex polyhedrality of `polySet`. -/
  isConvexPolyhedron_polySet : TauCeti.IsConvexPolyhedron polySet
  /-- Nonemptiness of the mixed-integer linear constraint set. -/
  mixedIntSet_nonempty : (polySet ∩ {x | x.ofLp ∈ mixedIntPoints intVars}).Nonempty
  /-- Nonemptiness of the target constraint set `constrSet`. -/
  constrSet_nonempty : constrSet.Nonempty
  /-- Closedness of the target constraint set `constrSet`. -/
  isClosed_constrSet : IsClosed constrSet
  /-- Convexity of the target constraint set `constrSet`. -/
  convex_constrSet : Convex ℝ constrSet

namespace MixedIntegerNLP

/-- Mixed-integer linear constraint set $\mathcal{X}$. -/
def mixedIntSet {n m : ℕ} (P : MixedIntegerNLP n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  P.polySet ∩ {x | x.ofLp ∈ mixedIntPoints P.intVars}

/-- Definitional equality for `mixedIntSet`. -/
lemma mixedIntSet_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.mixedIntSet = P.polySet ∩ {x | x.ofLp ∈ mixedIntPoints P.intVars} := by rfl

/-- Membership characterization for `mixedIntSet`. -/
@[simp, grind =]
lemma mem_mixedIntSet_iff {n m : ℕ} (P : MixedIntegerNLP n m) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.mixedIntSet ↔ x ∈ P.polySet ∧ x.ofLp ∈ mixedIntPoints P.intVars := by
  rw [mixedIntSet_def]; rfl

/-- Nonemptiness of `P.mixedIntSet`. -/
lemma mixedIntSet_nonempty' {n m : ℕ} (P : MixedIntegerNLP n m) : P.mixedIntSet.Nonempty := by
  rw [mixedIntSet_def]; exact P.mixedIntSet_nonempty

/-- Closedness of the polyhedral set `P.polySet`. -/
theorem isClosed_polySet {n m : ℕ} (P : MixedIntegerNLP n m) : IsClosed P.polySet :=
  P.isConvexPolyhedron_polySet.isClosed

/-- Convexity of the polyhedral set `P.polySet`. -/
theorem convex_polySet {n m : ℕ} (P : MixedIntegerNLP n m) : Convex ℝ P.polySet :=
  P.isConvexPolyhedron_polySet.convex

/-- Closedness of the mixed-integer linear set `P.mixedIntSet`. -/
theorem isClosed_mixedIntSet {n m : ℕ} (P : MixedIntegerNLP n m) : IsClosed P.mixedIntSet := by
  rw [mixedIntSet_def]; exact P.isClosed_polySet.inter (isClosed_mixedIntPoints_ofLp P.intVars)

/-- Feasibility predicate $x \in \mathcal{X} \wedge c(x) \in \mathcal{C}$. -/
def IsFeasible {n m : ℕ} (P : MixedIntegerNLP n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.mixedIntSet ∧ P.constr x ∈ P.constrSet

/-- Definitional equality for `IsFeasible`. -/
lemma isFeasible_def {n m : ℕ} (P : MixedIntegerNLP n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (x ∈ P.mixedIntSet ∧ P.constr x ∈ P.constrSet) := by rfl

/-- Equivalence characterization for `IsFeasible`. -/
@[simp, grind =]
lemma isFeasible_iff {n m : ℕ} (P : MixedIntegerNLP n m) {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ x ∈ P.mixedIntSet ∧ P.constr x ∈ P.constrSet := by rw [isFeasible_def]

/-- Feasible region $\{x \in \mathbb{R}^n \mid x \in \mathcal{X} \wedge c(x) \in \mathcal{C}\}$. -/
def feasibleSet {n m : ℕ} (P : MixedIntegerNLP n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

/-- Definitional equality for `feasibleSet`. -/
lemma feasibleSet_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {n m : ℕ} (P : MixedIntegerNLP n m) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by rw [feasibleSet_def]; rfl

/-- Well-posedness: nonemptiness of the feasible set and finite objective lower bound. -/
def IsWellPosed {n m : ℕ} (P : MixedIntegerNLP n m) : Prop :=
  P.feasibleSet.Nonempty ∧ BddBelow (P.obj '' P.feasibleSet)

/-- Definitional equality for `IsWellPosed`. -/
lemma isWellPosed_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsWellPosed = (P.feasibleSet.Nonempty ∧ BddBelow (P.obj '' P.feasibleSet)) := by rfl

/-- Equivalence characterization for `IsWellPosed`. -/
@[simp, grind =]
lemma isWellPosed_iff {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsWellPosed ↔ P.feasibleSet.Nonempty ∧ BddBelow (P.obj '' P.feasibleSet) := by
  rw [isWellPosed_def]

/-- Continuous differentiability ($C^1$) of both objective and constraint mappings. -/
def IsSmooth {n m : ℕ} (P : MixedIntegerNLP n m) : Prop :=
  ContDiff ℝ 1 P.obj ∧ ContDiff ℝ 1 P.constr

/-- Definitional equality for `IsSmooth`. -/
lemma isSmooth_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsSmooth = (ContDiff ℝ 1 P.obj ∧ ContDiff ℝ 1 P.constr) := by rfl

/-- Equivalence characterization for `IsSmooth`. -/
@[simp, grind =]
lemma isSmooth_iff {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsSmooth ↔ ContDiff ℝ 1 P.obj ∧ ContDiff ℝ 1 P.constr := by rw [isSmooth_def]

/-- `C¹` regularity of `P.obj` from `P.IsSmooth`. -/
lemma IsSmooth.contDiff_obj {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    ContDiff ℝ 1 P.obj := (P.isSmooth_iff.mp h).1

/-- `C¹` regularity of `P.constr` from `P.IsSmooth`. -/
lemma IsSmooth.contDiff_constr {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    ContDiff ℝ 1 P.constr := (P.isSmooth_iff.mp h).2

/-- Differentiability of `P.obj` from `P.IsSmooth`. -/
lemma IsSmooth.differentiable_obj {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Differentiable ℝ P.obj := h.contDiff_obj.differentiable one_ne_zero

/-- Differentiability of `P.constr` from `P.IsSmooth`. -/
lemma IsSmooth.differentiable_constr {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Differentiable ℝ P.constr := h.contDiff_constr.differentiable one_ne_zero

/-- Continuity of `P.obj` from `P.IsSmooth`. -/
lemma IsSmooth.continuous_obj {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Continuous P.obj := h.contDiff_obj.continuous

/-- Continuity of `P.constr` from `P.IsSmooth`. -/
lemma IsSmooth.continuous_constr {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Continuous P.constr := h.contDiff_constr.continuous

/-- Continuity of `∇ P.obj` from `P.IsSmooth`. -/
lemma IsSmooth.continuous_gradient_obj {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Continuous (∇ P.obj) := h.contDiff_obj.continuous_gradient one_ne_zero

/-- Continuity of `fderiv ℝ P.constr` from `P.IsSmooth`. -/
lemma IsSmooth.continuous_fderiv_constr {n m : ℕ} {P : MixedIntegerNLP n m} (h : P.IsSmooth) :
    Continuous (fderiv ℝ P.constr) := h.contDiff_constr.continuous_fderiv one_ne_zero

/-- Boundedness of admissible values for every integer-constrained coordinate over `P.mixedIntSet`.
-/
def IsIntegerBounded {n m : ℕ} (P : MixedIntegerNLP n m) : Prop :=
  ∀ i ∈ P.intVars, BddBelow {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)} ∧
    BddAbove {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)}

/-- Definitional equality for `IsIntegerBounded`. -/
lemma isIntegerBounded_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsIntegerBounded = (∀ i ∈ P.intVars,
      BddBelow {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)} ∧
        BddAbove {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)}) := by rfl

/-- Equivalence characterization for `IsIntegerBounded`. -/
@[simp, grind =]
lemma isIntegerBounded_iff {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsIntegerBounded ↔ ∀ i ∈ P.intVars,
      BddBelow {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)} ∧
        BddAbove {a : ℤ | ∃ x ∈ P.mixedIntSet, x i = (a : ℝ)} := by rw [isIntegerBounded_def]

/-- Combined standing assumptions: well-posedness, $C^1$ smoothness, and integer boundedness. -/
def IsStandardMINLP {n m : ℕ} (P : MixedIntegerNLP n m) : Prop :=
  P.IsWellPosed ∧ P.IsSmooth ∧ P.IsIntegerBounded

/-- Definitional equality for `IsStandardMINLP`. -/
lemma isStandardMINLP_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsStandardMINLP = (P.IsWellPosed ∧ P.IsSmooth ∧ P.IsIntegerBounded) := by rfl

/-- Equivalence characterization for `IsStandardMINLP`. -/
@[simp, grind =]
lemma isStandardMINLP_iff {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.IsStandardMINLP ↔ P.IsWellPosed ∧ P.IsSmooth ∧ P.IsIntegerBounded := by
  rw [isStandardMINLP_def]

/-- Well-posedness projection from `IsStandardMINLP`. -/
lemma IsStandardMINLP.isWellPosed {n m : ℕ} {P : MixedIntegerNLP n m}
    (h : P.IsStandardMINLP) : P.IsWellPosed := (P.isStandardMINLP_iff.mp h).1

/-- Smoothness projection from `IsStandardMINLP`. -/
lemma IsStandardMINLP.isSmooth {n m : ℕ} {P : MixedIntegerNLP n m}
    (h : P.IsStandardMINLP) : P.IsSmooth := (P.isStandardMINLP_iff.mp h).2.1

/-- Integer-boundedness projection from `IsStandardMINLP`. -/
lemma IsStandardMINLP.isIntegerBounded {n m : ℕ} {P : MixedIntegerNLP n m}
    (h : P.IsStandardMINLP) : P.IsIntegerBounded := (P.isStandardMINLP_iff.mp h).2.2

/-- Under integer boundedness, the intersection of `P.mixedIntSet` with any partial-localization
ball is compact in $\mathbb{R}^n$. -/
theorem isCompact_mixedIntSet_inter_plBall {n m : ℕ} (P : MixedIntegerNLP n m)
    (hInt : P.IsIntegerBounded) (N : PLNorm n P.intVars)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsCompact (P.mixedIntSet ∩ plBall N x Δ) := by
  classical
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨P.isClosed_mixedIntSet.inter (isClosed_plBall N x Δ), ?_⟩
  obtain ⟨c, hcPos, hcBound⟩ := exists_pos_le_plNorm N
  have hCoordBound :
      ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ P.mixedIntSet ∩ plBall N x Δ, |w i| ≤ M := fun i ↦ by
    by_cases hi : i ∈ P.intVars
    · obtain ⟨⟨L, hL⟩, ⟨U, hU⟩⟩ := P.isIntegerBounded_iff.mp hInt i hi
      refine ⟨max |(L : ℝ)| |(U : ℝ)|, le_max_of_le_left (abs_nonneg _), fun w hw ↦ ?_⟩
      obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp hw.1).2 i hi
      have hwL : (L : ℝ) ≤ w i := by rw [← hz]; exact_mod_cast hL ⟨w, hw.1, hz.symm⟩
      have hwU : w i ≤ (U : ℝ) := by rw [← hz]; exact_mod_cast hU ⟨w, hw.1, hz.symm⟩
      exact abs_le_max_abs_abs hwL hwU
    · refine ⟨|x i| + max (Δ / c) 0, add_nonneg (abs_nonneg _) (le_max_right _ _), fun w hw ↦ ?_⟩
      have hDiv : |w i - x i| ≤ Δ / c :=
        (le_div_iff₀' hcPos).mpr ((hcBound (w - x) i hi).trans (mem_plBall_iff.mp hw.2))
      calc
        |w i| = |(w i - x i) + x i| := by ring_nf
        _ ≤ |w i - x i| + |x i| := abs_add_le _ _
        _ ≤ |x i| + max (Δ / c) 0 := by linarith [le_max_left (Δ / c) 0]
  choose M _ hM using hCoordBound
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(∑ i : Fin n, M i ^ 2), fun w hw ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM i w hw) 2

/-- Nonemptiness of `P.mixedIntSet ∩ plBall N x Δ` whenever `x ∈ P.mixedIntSet` and `0 ≤ Δ`. -/
lemma mixedIntSet_inter_plBall_nonempty {n m : ℕ} (P : MixedIntegerNLP n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.mixedIntSet)
    (N : PLNorm n P.intVars) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (P.mixedIntSet ∩ plBall N x Δ).Nonempty :=
  ⟨x, hx, self_mem_plBall N x hΔ⟩

/-- If `xStar ∈ P.mixedIntSet` is the unique point of `P.mixedIntSet` with its continuous
coordinates, then under integer boundedness there is a positive partial-localization radius `r₀ > 0`
within which every point of `P.mixedIntSet` shares the integer coordinates of `xStar`. -/
theorem exists_plRadius_eq_intCoords_of_fiberIsolated {n m : ℕ} (P : MixedIntegerNLP n m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ P.mixedIntSet)
    (hInt : P.IsIntegerBounded) (N : PLNorm n P.intVars)
    (hIso : ∀ w ∈ P.mixedIntSet, (∀ i ∉ P.intVars, w i = xStar i) → w = xStar) :
    ∃ r₀ > 0, ∀ w ∈ P.mixedIntSet ∩ plBall N xStar r₀, ∀ i ∈ P.intVars, w i = xStar i := by
  by_contra! hContra
  choose w hw iSeq hiSeq hneSeq using
    fun k : ℕ ↦ hContra (1 / (k + 1 : ℝ)) (by positivity)
  have hwMem1 : ∀ k : ℕ, w k ∈ P.mixedIntSet ∩ plBall N xStar 1 := fun k ↦ by
    refine ⟨(hw k).1, plBall_mono N xStar ?_ (hw k).2⟩
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    exact div_le_one_of_le₀ hk (by positivity)
  obtain ⟨wBar, hwBarMem, φ, hφMono, hφLim⟩ :=
    (P.isCompact_mixedIntSet_inter_plBall hInt N xStar 1).tendsto_subseq hwMem1
  have hNormLim := ((continuous_plNorm N).tendsto (wBar - xStar)).comp (hφLim.sub_const xStar)
  have hInvZero : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (φ k + 1 : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφMono.tendsto_atTop
  have hNormEqZero : N (wBar - xStar) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto hNormLim hInvZero
      (Filter.Eventually.of_forall fun k ↦ mem_plBall_iff.mp (hw (φ k)).2))
    (N.apply_nonneg _)
  have hwBarEq : wBar = xStar := hIso wBar hwBarMem.1 fun i hi ↦
    sub_eq_zero.mp ((N.eq_zero_iff.mp hNormEqZero) i hi)
  rw [hwBarEq] at hφLim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφLim 1 zero_lt_one
  have hkNorm : ‖w (φ k) - xStar‖ < 1 := by simpa [dist_eq_norm] using hk k le_rfl
  obtain ⟨a, ha⟩ :=
    mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp (hw (φ k)).1).2 (iSeq (φ k)) (hiSeq (φ k))
  obtain ⟨b, hb⟩ :=
    mem_mixedIntPoints_iff.mp (P.mem_mixedIntSet_iff.mp hx).2 (iSeq (φ k)) (hiSeq (φ k))
  have hCoordLt : |(a : ℝ) - (b : ℝ)| < 1 := by
    rw [ha, hb]
    have hLe := PiLp.norm_apply_le (w (φ k) - xStar) (iSeq (φ k))
    simpa [Real.norm_eq_abs] using hLe.trans_lt hkNorm
  have habInt : |(a - b : ℤ)| < (1 : ℤ) := by exact_mod_cast hCoordLt
  rw [abs_lt] at habInt
  have habEq : a = b := by omega
  exact hneSeq (φ k) (by rw [← ha, ← hb, habEq])

/-! ### Local and global minimizers -/

/-- Local optimality with respect to `N`: feasibility together with optimality over all feasible
points in some positive-radius partial-localization ball around `xBar`. -/
def IsLocalMinimizer {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xBar ∧ ∃ Δ > 0, ∀ x ∈ plBall N xBar Δ, P.IsFeasible x → P.obj xBar ≤ P.obj x

/-- Definitional equality for `IsLocalMinimizer`. -/
lemma isLocalMinimizer_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : P.IsLocalMinimizer N xBar =
      (P.IsFeasible xBar ∧
        ∃ Δ > 0, ∀ x ∈ plBall N xBar Δ, P.IsFeasible x → P.obj xBar ≤ P.obj x) := by rfl

/-- Equivalence characterization for `IsLocalMinimizer`. -/
@[simp, grind =]
lemma isLocalMinimizer_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    {xBar : EuclideanSpace ℝ (Fin n)} : P.IsLocalMinimizer N xBar ↔
      P.IsFeasible xBar ∧
        ∃ Δ > 0, ∀ x ∈ plBall N xBar Δ, P.IsFeasible x → P.obj xBar ≤ P.obj x := by
  rw [isLocalMinimizer_def]

/-- Feasibility of a local minimizer. -/
lemma IsLocalMinimizer.isFeasible {n m : ℕ} {P : MixedIntegerNLP n m} {N : PLNorm n P.intVars}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : P.IsLocalMinimizer N xBar) : P.IsFeasible xBar :=
  ((P.isLocalMinimizer_iff N).mp h).1

/-- Global optimality: feasibility together with optimality over all feasible points. -/
def IsGlobalMinimizer {n m : ℕ} (P : MixedIntegerNLP n m)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xBar ∧ ∀ x, P.IsFeasible x → P.obj xBar ≤ P.obj x

/-- Definitional equality for `IsGlobalMinimizer`. -/
lemma isGlobalMinimizer_def {n m : ℕ} (P : MixedIntegerNLP n m)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsGlobalMinimizer xBar = (P.IsFeasible xBar ∧ ∀ x, P.IsFeasible x → P.obj xBar ≤ P.obj x) :=
  by rfl

/-- Equivalence characterization for `IsGlobalMinimizer`. -/
@[simp, grind =]
lemma isGlobalMinimizer_iff {n m : ℕ} (P : MixedIntegerNLP n m)
    {xBar : EuclideanSpace ℝ (Fin n)} :
    P.IsGlobalMinimizer xBar ↔ P.IsFeasible xBar ∧ ∀ x, P.IsFeasible x → P.obj xBar ≤ P.obj x := by
  rw [isGlobalMinimizer_def]

/-- Feasibility of a global minimizer. -/
lemma IsGlobalMinimizer.isFeasible {n m : ℕ} {P : MixedIntegerNLP n m}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : P.IsGlobalMinimizer xBar) : P.IsFeasible xBar :=
  (P.isGlobalMinimizer_iff.mp h).1

/-- Global optimality is equivalent to optimality over partial-localization balls of every positive
radius $\Delta > 0$. -/
theorem isGlobalMinimizer_iff_forall_delta {n m : ℕ} (P : MixedIntegerNLP n m)
    (N : PLNorm n P.intVars) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsGlobalMinimizer xBar ↔ P.IsFeasible xBar ∧
      ∀ Δ > 0, ∀ x ∈ plBall N xBar Δ, P.IsFeasible x → P.obj xBar ≤ P.obj x := by
  rw [isGlobalMinimizer_iff]
  refine ⟨fun ⟨hFeas, hGlob⟩ ↦ ⟨hFeas, fun _ _ x _ hx ↦ hGlob x hx⟩, fun ⟨hFeas, hAll⟩ ↦ ?_⟩
  refine ⟨hFeas, fun x hx ↦ ?_⟩
  have hPos : 0 < N (x - xBar) + 1 := add_pos_of_nonneg_of_pos (N.apply_nonneg _) zero_lt_one
  exact hAll (N (x - xBar) + 1) hPos x (by simp) hx

/-- Every global minimizer is a local minimizer for any partial-localization norm. -/
lemma IsGlobalMinimizer.isLocalMinimizer {n m : ℕ} {P : MixedIntegerNLP n m}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : P.IsGlobalMinimizer xBar)
    (N : PLNorm n P.intVars) : P.IsLocalMinimizer N xBar := by
  obtain ⟨hFeas, hGlob⟩ := P.isGlobalMinimizer_iff.mp h
  exact (P.isLocalMinimizer_iff N).mpr ⟨hFeas, 1, zero_lt_one, fun x _ hx ↦ hGlob x hx⟩

/-- For purely integer programs (`P.intVars = Set.univ`), local optimality with respect to any
partial-localization norm coincides with global optimality. -/
theorem isLocalMinimizer_iff_isGlobalMinimizer_of_intVars_eq_univ {n m : ℕ}
    (P : MixedIntegerNLP n m) (hI : P.intVars = Set.univ) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsLocalMinimizer N xBar ↔ P.IsGlobalMinimizer xBar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isLocalMinimizer N⟩
  obtain ⟨hFeas, Δ, hΔ, hLoc⟩ := (P.isLocalMinimizer_iff N).mp h
  refine P.isGlobalMinimizer_iff.mpr ⟨hFeas, fun x hx ↦ hLoc x ?_ hx⟩
  rw [plBall_univ_of_intVars_eq_univ hI N xBar hΔ.le]; exact Set.mem_univ x

end MixedIntegerNLP

end Papers.arxiv_2406_12436
